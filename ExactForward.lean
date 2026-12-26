/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import SharpGaps

namespace PowerfulGaps.Forward

/-! No limiting loss is necessary for the forward cube-full case.
    Substitute s=32x+24 into the quintic and the three quadratic factors. -/

private def P (x : ℕ) :=
  26214400*x^5+98304000*x^4+147507200*x^3+110707200*x^2+41558445*x+6242422
private def S (x : ℕ) := 5120*x^2 + 7680*x + 2883
private def Q (x : ℕ) := 5120*x^2 + 7840*x + 3008
private def R (x : ℕ) := 320*x^2 + 470*x + 173

private theorem factor_identity {x y : ℕ} (h : P x = 16*y) :
    256*R y = S x ^ 3 * Q x * R x := by
  calc
    _ = 320*(16*y)^2+7520*(16*y)+44288 := by unfold R; ring
    _ = _ := by rw [← h]; unfold P S Q R; ring

private theorem end_identity (x : ℕ) : 64*R x = 5*(64*x+47)^2 + 27 := by
  unfold R
  ring

private theorem permutes (n x y : ℕ) :
    P x ≡ P y [MOD 16^n] ↔ x ≡ y [MOD 16^n] := by
  let D := 26214400*(x^4+x^3*y+x^2*y^2+x*y^3+y^4) +
    98304000*(x^3+x^2*y+x*y^2+y^3) + 147507200*(x^2+x*y+y^2) +
    110707200*(x+y)+41558445
  have he : P x + y*D = P y + x*D := by unfold P D; ring
  have hc : (16^n : ℕ).Coprime D := by
    have h2 : (2:ℕ).Coprime D := (Nat.coprime_two_right.mpr (by unfold D; rw [Nat.odd_iff]; omega)).symm
    exact (h2.pow_left 4).pow_left n
  constructor
  · intro h
    have h' : y*D ≡ x*D [MOD 16^n] := h.add_left_cancel (by rw [he])
    exact (Nat.ModEq.cancel_right_of_coprime hc h').symm
  · intro h
    have h' : y*D + P x ≡ x*D + P y [MOD 16^n] := by
      rw [add_comm _ (P x), he, add_comm]
    exact (h.symm.mul_right D).add_left_cancel h'

private theorem preimage (n y : ℕ) : ∃ x < 16^n, P x ≡ y [MOD 16^n] := by
  have hn : 0 < (16:ℕ)^n := by positivity
  let f : Fin (16^n) → Fin (16^n) := fun x => ⟨P x % 16^n, Nat.mod_lt _ hn⟩
  have hf : Function.Injective f := by
    intro x y he
    have hxy : P x ≡ P y [MOD 16^n] := congrArg Fin.val he
    exact Fin.ext (((permutes n x y).mp hxy).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf ⟨y % 16^n, Nat.mod_lt _ hn⟩
  exact ⟨x,x.isLt,congrArg Fin.val hx⟩

private theorem step {x y : ℕ} (h : P x = 16*y) :
    ∃ q : ℕ, 2 ≤ q ∧ R y = S x ^ 3 * q * R x ∧
      256*q*(x+1)*(y+2) ≤ S x*(x+2)*(y+1) := by
  have hx : x ≡ 2 [MOD 16] := (permutes 1 x 2).mp (by
    rw [h]; change (16*y)%16=P 2%16; rw [Nat.mul_mod_right]; decide)
  have hq : 256 ∣ Q x := by
    have hxx : x % 16 = 2 := hx
    unfold Q
    omega
  obtain ⟨q,hq⟩ := hq
  have hy : 2*x+2 ≤ y := by unfold P at h; omega
  have hi := factor_identity h
  rw [hq] at hi
  refine ⟨q,by unfold Q at hq; omega,?_,?_⟩
  · apply Nat.mul_left_cancel (by decide : 0 < (256:ℕ))
    rw [hi]
    ring
  · rw [← hq]
    have hs : 2*((160*x+125)*(x+1)) ≤ S x := by unfold S; nlinarith
    have h1 := Nat.mul_le_mul hs (show y+2 ≤ 2*(y-x) by omega)
    have h2 : ((160*x+125)*(x+1))*(y+2) ≤ S x*(y-x) := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (2:ℕ))
      rw [← mul_assoc 2 ((160*x+125)*(x+1)) (y+2)]
      refine h1.trans_eq ?_
      ring
    have h3 := Nat.sub_add_cancel (by omega : x ≤ y)
    rw [show Q x = S x + (160*x+125) by unfold S Q; ring]
    calc
      _ = S x*(x+1)*(y+2) + (160*x+125)*(x+1)*(y+2) := by ring
      _ ≤ S x*(x+1)*(y+2) + S x*(y-x) := Nat.add_le_add_left h2 _
      _ = _ := by
        calc
          _ = S x*((x+1)*y+x+2+(y-x+x)) := by ring
          _ = _ := by rw [h3]; ring

private theorem fixed {x y : ℕ} (h : P x = 16*y) (hx : x ≡ 25 [MOD 27]) :
    y ≡ 25 [MOD 27] ∧ y ≡ 2 [MOD 5] := by
  have hh : P x ≡ P 25 [MOD 27] := by
    exact ((((((hx.pow 5).mul_left 26214400).add ((hx.pow 4).mul_left 98304000)).add
      ((hx.pow 3).mul_left 147507200)).add ((hx.pow 2).mul_left 110707200)).add
      (hx.mul_left 41558445)).add (Nat.ModEq.refl 6242422)
  constructor
  · rw [h] at hh
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27 16 = 1)
      (hh.trans (by decide : P 25 ≡ 16*25 [MOD 27]))
  · unfold P at h
    change y % 5 = 2
    omega

/-- Lift the initial congruence one step at a time. The weight (x+2)/(x+1)
    telescopes, so the bound is uniform in the number of steps. -/
private theorem chain (n : ℕ) :
    ∃ r < 16^n, ∀ x : ℕ, x ≡ r [MOD 16^n] → ∃ v U T : ℕ,
      R v = U^3*T*R x ∧ 2^n ≤ T ∧ 256^n*T*(x+1) ≤ U*(x+2) ∧
      (x ≡ 25 [MOD 27] → v ≡ 25 [MOD 27] ∧
        (0 < n ∨ x ≡ 2 [MOD 5] → v ≡ 2 [MOD 5])) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,fun x _ => ⟨x,1,1,by simp,by decide,by simp,fun hx => ⟨hx,by simp⟩⟩⟩
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨r',hr',hh⟩ := preimage (n+1) (16*r)
    refine ⟨r',hr',?_⟩
    intro x hx
    have hg := ((permutes (n+1) x r').mpr hx).trans hh
    rw [pow_succ'] at hg
    have hd : 16 ∣ P x := (hg.dvd_iff (Nat.dvd_mul_right _ _)).mpr (Nat.dvd_mul_right _ _)
    obtain ⟨y,hy⟩ := hd
    rw [hy] at hg
    obtain ⟨v,U,T,hv,hT,hb,hf⟩ := h y (Nat.ModEq.mul_left_cancel' (by decide : (16:ℕ) ≠ 0) hg)
    obtain ⟨q,hq,hi,hb'⟩ := step hy
    refine ⟨v,U*S x,T*q,?_,?_,?_,?_⟩
    · rw [hv, hi]
      ring
    · rw [pow_succ]
      exact Nat.mul_le_mul hT hq
    · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < (y+2))
      calc
        _ = 256^n*T*(256*q*(x+1)*(y+2)) := by rw [pow_succ]; ring
        _ ≤ 256^n*T*(S x*(x+2)*(y+1)) := Nat.mul_le_mul_left _ hb'
        _ = 256^n*T*(y+1)*(S x*(x+2)) := by ring
        _ ≤ U*(y+2)*(S x*(x+2)) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring

    · intro hx'
      obtain ⟨hy', hy5⟩ := fixed hy hx'
      obtain ⟨hv', hv5⟩ := hf hy'
      exact ⟨hv', fun _ => hv5 (Or.inr hy5)⟩

/-- A square with a preceding constant coefficient and a cubic part with remainder
    bounded by a fixed multiple of its base. -/
theorem consecutive_shapes (n : ℕ) :
    ∃ v U T : ℕ, 2^n ≤ T ∧ T ≤ 1926*U ∧
      64 * U^3 * T = 5*(64*v+47)^2 + 27 := by
  obtain ⟨x,hx,hh⟩ := chain n
  obtain ⟨v,U,T,hr,ht,hb,_⟩ := hh x (Nat.ModEq.refl x)
  have hR : R x ≤ 963*256^n := by
    have hl : 1 ≤ (16:ℕ)^n := by exact one_le_pow₀ (by decide)
    have h1 : (16:ℕ)^n ≤ (16^n)^2 := by nlinarith
    have h2 := Nat.pow_le_pow_left hx.le 2
    rw [show (256:ℕ) = 16^2 by rfl, ← pow_mul, mul_comm 2 n, pow_mul]
    unfold R
    omega
  have hb' : 256^n*T ≤ 2*U := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x+1)
    refine hb.trans ?_
    nlinarith
  refine ⟨v,U,T*R x,?_,?_,?_⟩
  · have hh' : 1 ≤ R x := by unfold R; omega
    exact ht.trans (by simpa using Nat.mul_le_mul_left T hh')
  · calc
      _ ≤ T*(963*256^n) := Nat.mul_le_mul_left _ hR
      _ = 963*(256^n*T) := by ring
      _ ≤ 963*(2*U) := Nat.mul_le_mul_left _ hb'
      _ = _ := by ring
  · rw [mul_assoc, ← mul_assoc (U^3), ← hr, end_identity]

#print axioms consecutive_shapes

/-- An exact unit gap. The powerful predecessor is always 15^3 times a square.
    Its successor has a cubed divisor Z³ with complementary factor at most 2700 Z. -/
theorem unit_family (H : ℕ) :
    ∃ Z T w : ℕ, H < T ∧ T ≤ 2700*Z ∧ 0 < w ∧ Z^3*T = 15^3*w^2+1 := by
  let n := H+1
  obtain ⟨r,_,hh⟩ := chain n
  have hc : (16^n : ℕ).Coprime 27 := (by decide : Nat.Coprime 16 27).pow_left n
  let x : ℕ := Nat.chineseRemainder hc r 25
  have hx : x < 16^n*27 := Nat.chineseRemainder_lt_mul hc r 25 (by positivity) (by decide)
  have hx' := (Nat.chineseRemainder hc r 25).property
  obtain ⟨v,U,T,hr,ht,hb,hf⟩ := hh x hx'.1
  obtain ⟨hv,hv'⟩ := hf hx'.2
  have hv5 := hv' (Or.inl (by unfold n; omega))
  have hd : 135 ∣ 64*v+47 := by
    change v % 27 = 25 at hv
    change v % 5 = 2 at hv5
    omega
  have hR : 27 ∣ R x := by
    have hg : x ≡ 25 [MOD 27] := hx'.2
    have he : R x ≡ R 25 [MOD 27] := (((hg.pow 2).mul_left 320).add (hg.mul_left 470)).add
      (Nat.ModEq.refl 173)
    exact (he.dvd_iff (dvd_refl _)).mpr (by decide)
  obtain ⟨w,hw⟩ := hd
  obtain ⟨c,hc'⟩ := hR
  have hc1 : 1 ≤ c := by unfold R at hc'; omega
  refine ⟨4*U,T*c,w,?_,?_,by omega,?_⟩
  · have hh' : H < 2^n := (Nat.lt_succ_self H).trans Nat.lt_two_pow_self
    exact hh'.trans_le (ht.trans (by simpa using Nat.mul_le_mul_left T hc1))
  · have hr' : R x*(x+2) ≤ 400*(x+1)^2*(x+1) := by
      unfold R
      nlinarith [Nat.zero_le (x^3)]
    have hb' : (x+1)^2 ≤ 256^n*27^2 := by
      have ht' := Nat.pow_le_pow_left (by omega : x+1 ≤ 16^n*27) 2
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul] at ht'
      exact ht'
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 27*(256^n*(x+1)))
    calc
      _ = 256^n*T*(x+1)*R x := by rw [hc']; ring
      _ ≤ U*(x+2)*R x := Nat.mul_le_mul_right _ hb
      _ = U*(R x*(x+2)) := by ring
      _ ≤ U*(400*(x+1)^2*(x+1)) := Nat.mul_le_mul_left U hr'
      _ ≤ U*(400*(256^n*27^2)*(x+1)) := Nat.mul_le_mul_left U
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb'))
      _ = _ := by ring
  · have he := end_identity v
    rw [hr,hc',hw] at he
    apply Nat.mul_left_cancel (by decide : 0 < (27:ℕ))
    calc
      _ = 64*(U^3*T*(27*c)) := by ring
      _ = _ := by rw [he]; ring

#print axioms unit_family
/-- A sharp unit-gap construction, with M an actual perfect cube. -/
theorem sharp_unit_lower (H : ℕ) :
    ∃ N M : ℕ, H < N ∧ Full 2 N ∧ (∃ w : ℕ, N=15^3*w^2) ∧
      (∃ Z : ℕ, M=Z^3) ∧ Full 3 M ∧ M ∣ N+1 ∧ (N+1)^3 ≤ 2700^3*M^4 := by
  obtain ⟨Z,T,w,hT,ht,_,h⟩ := unit_family (H+1)
  have hz : 0 < Z := by omega
  have hn : H < 15^3*w^2 := by
    have hh : T ≤ Z^3*T := by simpa using Nat.mul_le_mul_right T (one_le_pow₀ hz : 1 ≤ Z^3)
    omega
  refine ⟨15^3*w^2,Z^3,hn,full_mul (full_pow 15 (by decide)) (full_pow w le_rfl),
    ⟨w,rfl⟩,⟨Z,rfl⟩,full_pow Z le_rfl,⟨T,h.symm⟩,?_⟩
  rw [← h]
  calc
    _ ≤ (Z^3*(2700*Z))^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _
    _ = _ := by ring

/-- At perfect cube gaps the 7/3 forward exponent is attained with a fixed constant. -/
theorem exact_cube_gap (H : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^3) ∧
      B+K=A ∧ Full 3 A ∧ Full 2 B ∧ Full 3 K ∧ K^7 ≤ 2700^9*A^3 := by
  obtain ⟨Z,T,w,hT,ht,hw,h⟩ := unit_family H
  have hz : 0 < Z := by omega
  have hp : 0 < T := by omega
  have hk : H < T^3 := hT.trans_le (by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3))
  refine ⟨T^4*Z^3,T^3*(15^3*w^2),T^3,by positivity,by positivity,hk,⟨T,rfl⟩,?_,
    full_mul (full_pow T (by decide)) (full_pow Z le_rfl),
    full_mul (full_pow T (by decide)) (full_mul (full_pow 15 (by decide)) (full_pow w le_rfl)),
    full_pow T le_rfl,?_⟩
  · rw [← mul_add_one, ← h]
    ring
  · calc
      _ = T^9*T^12 := by ring
      _ ≤ (2700*Z)^9*T^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = _ := by ring

#print axioms sharp_unit_lower
#print axioms exact_cube_gap

open UniqueFactorizationMonoid

private theorem unit_radical {k N M : ℕ} (hk : 1 ≤ k) (hn : 0 < N) (hn2 : Full 2 N)
    (hm : Full k M) (hd : M ∣ N+1) :
    M^(2*(k-1)) * radical (N*(N+1))^(2*k) ≤ (N+1)^(3*k) := by
  obtain ⟨D,hD⟩ := hd
  have hp : 0 < M := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hD; omega)
  have hdp : 0 < D := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hD; omega)
  have hr : radical (N*(N+1)) ≤ radical N * (radical M * D) := by
    rw [hD]
    exact Nat.le_of_dvd (by positivity) (radical_mul_dvd.trans
      (Nat.mul_dvd_mul_left _ (radical_mul_dvd.trans (Nat.mul_dvd_mul_left _ radical_dvd_self))))
  have hN : radical N ^ 2 ≤ N+1 := (Nat.le_of_dvd hn (rad_pow_dvd hn2)).trans (by omega)
  have hM : radical M ^ k ≤ M := Nat.le_of_dvd hp (rad_pow_dvd hm)
  calc
    _ ≤ M^(2*(k-1)) * (radical N * (radical M * D))^(2*k) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = M^(2*(k-1)) * (((radical N)^2)^k * (((radical M)^k)^2 * D^(2*k))) := by
      rw [mul_pow, mul_pow, pow_mul _ 2 k, pow_mul' (radical M)]
    _ ≤ M^(2*(k-1)) * ((N+1)^k * (M^2 * D^(2*k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hN _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _)))
    _ = (N+1)^k * ((M^(2*(k-1))*M^2) * D^(2*k)) := by ring
    _ = _ := by
      rw [← pow_add, show 2*(k-1)+2=2*k by omega, ← mul_pow, ← hD, ← pow_add]
      congr 1
      omega

/-- An explicit bound for every k-full divisor of the successor of a powerful number. -/
theorem unit_upper (n : ℕ) {k N M : ℕ} (hk : 1 ≤ k) (hn : 0 < N)
    (hn2 : Full 2 N) (hm : Full k M) (hd : M ∣ N+1) :
    (M:ℝ)^(2*(k-1)*(n+6)) ≤ (C n ^ (n+5))^(2*k) *
      (↑(N+1 : ℕ) : ℝ)^(k*(n+8)) := by
  let X := (↑(N+1 : ℕ) : ℝ)
  let W := (↑(radical (N*(N+1)) : ℕ) : ℝ)
  have hx : 0 < X := by unfold X; positivity
  have hw : 0 < W := by unfold W; positivity
  have hC : 0 < C n := Real.exp_pos _
  have hr : (M:ℝ)^(2*(k-1)) * W^(2*k) ≤ X^(3*k) := by
    unfold X W
    exact_mod_cast unit_radical hk hn hn2 hm hd
  have habc : X^(n+5) ≤ C n ^ (n+5) * W^(n+6) := by
    have hh := abc_n n hn (by decide : 0 < (1:ℕ)) (by simp) rfl
    rwa [mul_one] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hx ((n+5)*(2*k)))
  calc
    _ = (X^(n+5))^(2*k) * ((M:ℝ)^(2*(k-1)))^(n+6) := by
      rw [pow_mul X, pow_mul (M:ℝ) (2*(k-1))]
    _ ≤ (C n ^ (n+5) * W^(n+6))^(2*k) * ((M:ℝ)^(2*(k-1)))^(n+6) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) habc _) (by positivity)
    _ = (C n ^ (n+5))^(2*k) * ((M:ℝ)^(2*(k-1)) * W^(2*k))^(n+6) := by
      rw [mul_pow, mul_pow _ _ (n+6), ← pow_mul W, pow_mul' W]
      ring
    _ ≤ (C n ^ (n+5))^(2*k) * (X^(3*k))^(n+6) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    _ = _ := by
      change _ = X^((n+5)*(2*k))*(_*X^(k*(n+8)))
      rw [← pow_mul X, mul_left_comm (X^_), ← pow_add]
      ring_nf

#print axioms unit_upper
/-- Uniform asymptotic upper rate, valid for any k-full divisor and every k ≥ 2. -/
theorem unit_upper_eps {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ N M : ℕ, H < N → Full 2 N → Full k M → M ∣ N+1 →
      Real.log M / Real.log (N+1 : ℕ) < (k:ℝ) / (2*↑(k-1 : ℕ)) + ε := by
  let r : ℝ := ↑(k-1 : ℕ)
  have hr : 0 < r := by unfold r; exact_mod_cast (by omega : 0 < k-1)
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(k:ℝ)/(2*r*ε))
  have he : 0 < 2*r*ε*(↑n+6)-2*(k:ℝ) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*r*ε)).mp hn
    have hp : 0 < 2*r*ε := by positivity
    linarith
  let D := (C n ^ (n+5))^(2*k)
  have hC : 0 < C n := Real.exp_pos _
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨H,hH⟩ := log_absorbed D he
  refine ⟨H, ?_⟩
  intro N M hN hn2 hm hd
  have hn' : 0 < N := by omega
  have hp : 0 < M := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨h1,h2⟩ := hH (N+1) (by omega)
  have hh := Real.log_le_log (by positivity) (unit_upper n (by omega) hn' hn2 hm hd)
  rw [Real.log_pow, Real.log_mul hD.ne' (by positivity), Real.log_pow _ (k*(n+8))] at hh
  apply (div_lt_iff₀ (Real.log_pos h1)).mpr
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2*r*((n:ℝ)+6))).mp
  have hhh : 2*r*((n:ℝ)+6)*Real.log M ≤
      Real.log D + (k:ℝ)*((n:ℝ)+8)*Real.log (N+1 : ℕ) := by
    unfold r
    push_cast at hh ⊢
    exact hh
  refine hhh.trans_lt ((add_lt_add_left h2 _).trans_eq ?_)
  change _ = 2*r*((n:ℝ)+6)*(((k:ℝ)/(2*r)+ε)*Real.log (N+1 : ℕ))
  field_simp
  ring

/-- Sharp exponent 3/4 at a unit gap in the order of Erdős #366.
    Every cube-full divisor of the successor has upper rate 3/4.
    A perfect cube divisor attains the lower rate, even with N = 15^3 times a square. -/
theorem sharp_unit_rate {ε : ℝ} (hε : 0 < ε) :
    (∃ H : ℕ, ∀ N M : ℕ, H < N → Full 2 N → Full 3 M → M ∣ N+1 →
      Real.log M / Real.log (N+1 : ℕ) < 3/4 + ε) ∧
    (∀ H : ℕ, ∃ N M : ℕ, H < N ∧ Full 2 N ∧ (∃ w : ℕ, N=15^3*w^2) ∧
      (∃ Z : ℕ, M=Z^3) ∧ Full 3 M ∧ M ∣ N+1 ∧
      3/4 - ε < Real.log M / Real.log (N+1 : ℕ)) := by
  constructor
  · simpa only [show ((3:ℕ):ℝ) / (2*↑(3-1 : ℕ)) = 3/4 by norm_num] using
      unit_upper_eps (by decide : 2 ≤ (3:ℕ)) hε
  · intro H
    obtain ⟨H',hH'⟩ := log_absorbed ((2700:ℝ)^3) (by positivity : 0 < 4*ε)
    obtain ⟨N,M,hN,h2,hw,hz,h3,hd,h⟩ := sharp_unit_lower (max H H')
    obtain ⟨h1,hb⟩ := hH' (N+1) (by omega)
    have hp : 0 < M := Nat.pos_of_dvd_of_pos hd (by omega)
    have hx : (↑(N+1 : ℕ) : ℝ)^3 ≤ (2700:ℝ)^3 * (M:ℝ)^4 := by exact_mod_cast h
    have hh := Real.log_le_log (by positivity) hx
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow _ 4] at hh
    norm_num only [Nat.cast_ofNat] at hh hb
    refine ⟨N,M,by omega,h2,hw,hz,h3,hd,?_⟩
    apply (lt_div_iff₀ (Real.log_pos h1)).mpr
    linarith only [hb,hh]

#print axioms unit_upper_eps
#print axioms sharp_unit_rate

end PowerfulGaps.Forward
