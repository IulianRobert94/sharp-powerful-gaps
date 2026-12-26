/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Theorems.Abc

open UniqueFactorizationMonoid

namespace PowerfulGaps

/-- Each prime dividing the number occurs at least k times. -/
def Full (k a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p^k ∣ a

private theorem dvd_rad {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (h : p ∣ a) :
    p ∣ radical a := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, h, ha.ne'⟩)

theorem rad_pow_dvd {a b k : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p^k ∣ b) : radical a ^ k ∣ b := by
  rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
  suffices ∀ s : Finset ℕ, s ⊆ a.primeFactors → (∏ p ∈ s, p ^ k) ∣ b from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    intro hs
    have hs' : s ⊆ a.primeFactors := Finset.insert_subset_iff.mp hs |>.2
    have hp := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hps]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.prod_right (fun q hq => ?_)) (h p hp.1 hp.2.1) (ih hs')
    have hq' := Nat.mem_primeFactors.mp (hs' hq)
    exact ((Nat.coprime_primes hp.1 hq'.1).mpr (by rintro rfl; contradiction)).pow k k

private theorem full_div {p g u k : ℕ} (hp : p.Prime) (h : Full k (g*u))
    (hpg : ¬ p ∣ g) (hu : p ∣ u) : p^k ∣ u := by
  exact ((hp.coprime_iff_not_dvd.mpr hpg).pow_left k).dvd_of_dvd_mul_left
    (h p hp (dvd_mul_of_dvd_right hu _))

/-- Dividing both entries by g can only introduce defects over primes of the gap.
    A prime over the reduced gap receives six copies. Other gap primes need at most four. -/
private theorem local_bound {g u v l : ℕ} (hg : 0 < g) (hl : 0 < l)
    (hu : Full 3 (g*u)) (hv : Full 2 (g*v)) :
    radical (u*v*l)^6 ∣ u^2*v^3 * (radical l ^ 2 * radical (g*l) ^ 4) := by
  apply rad_pow_dvd
  intro p hp h
  rcases hp.dvd_mul.mp h with huv | hpl
  · by_cases hpg : p ∣ g
    · have hpr : p ∣ radical (g*l) := dvd_rad hp (by positivity) (dvd_mul_of_dvd_left hpg _)
      have hd : p^2 ∣ u^2*v^3 := by
        rcases hp.dvd_mul.mp huv with hpu | hpv
        · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpu 2) _
        · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hpv 2).trans
            (pow_dvd_pow v (by decide : 2 ≤ 3))) _
      rw [show (6:ℕ) = 2+4 by rfl, pow_add]
      exact Nat.mul_dvd_mul hd (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpr 4) _)
    · apply dvd_mul_of_dvd_left
      rcases hp.dvd_mul.mp huv with hpu | hpv
      · have hd := pow_dvd_pow_of_dvd (full_div hp hu hpg hpu) 2
        rw [← pow_mul] at hd
        exact dvd_mul_of_dvd_left hd _
      · have hd := pow_dvd_pow_of_dvd (full_div hp hv hpg hpv) 3
        rw [← pow_mul] at hd
        exact dvd_mul_of_dvd_right hd _
  · have hpr := dvd_rad hp hl hpl
    have hpr' : p ∣ radical (g*l) := dvd_rad hp (by positivity) (dvd_mul_of_dvd_right hpl _)
    rw [show (6:ℕ) = 2+4 by rfl, pow_add]
    exact dvd_mul_of_dvd_right
      (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hpr 2) (pow_dvd_pow_of_dvd hpr' 4)) _

/-- The constant in the rational abc theorem at exponent 1 + 1/(n+5). -/
noncomputable def C (n : ℕ) : ℝ := Real.exp (2 ^ 2 ^ (12 * (n+4) + 89))

theorem abc_n (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : a+b=c) :
    (c : ℝ)^(n+5) ≤ C n ^ (n+5) * (↑(radical (a*b*c) : ℕ) : ℝ)^(n+6) := by
  have hn : (↑(n+4 : ℕ) : ℝ) + 1 = ↑(n+5 : ℕ) := by push_cast; ring
  have he : (1 + 1 / (↑(n+4 : ℕ) + 1 : ℝ)) * ↑(n+5 : ℕ) = (↑(n+6 : ℕ) : ℝ) := by
    rw [hn, add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    push_cast
    ring
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (Theorems.abc_explicit (n+4) ha hb hab h) (n+5)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), he, Real.rpow_natCast] at hh
  exact hh

private theorem abc_diff (n : ℕ) {u v l : ℕ} (hu : 0 < u) (hv : 0 < v) (hl : 0 < l)
    (hc : u.Coprime v) (h : u+l=v ∨ v+l=u) :
    (↑(max u v) : ℝ)^(n+5) ≤ C n ^ (n+5) * (↑(radical (u*v*l) : ℕ) : ℝ)^(n+6) := by
  rcases h with h | h
  · have hc' : u.Coprime l := Nat.coprime_add_self_right.mp (by rwa [add_comm, h])
    rw [max_eq_right (by omega : u ≤ v), mul_right_comm u v l]
    exact abc_n n hu hl hc' h
  · have hc' : v.Coprime l := Nat.coprime_add_self_right.mp (by rw [add_comm, h]; exact hc.symm)
    rw [max_eq_left (by omega : v ≤ u), mul_comm u v, mul_right_comm v u l]
    exact abc_n n hv hl hc' h

private theorem cancel_abc {n : ℕ} {m t w : ℝ} (hm : 0 < m)
    (_ht : 0 ≤ t) (habc : m^(n+5) ≤ C n ^ (n+5) * t^(n+6)) (h : t^6 ≤ m^5*w) :
    m^n ≤ C n ^ (6*(n+5)) * w^(n+6) := by
  apply le_of_mul_le_mul_left _ (pow_pos hm (5*(n+6)))
  calc
    m^(5*(n+6))*m^n = (m^(n+5))^6 := by rw [← pow_add, ← pow_mul]; ring_nf
    _ ≤ (C n ^ (n+5) * t^(n+6))^6 := pow_le_pow_left₀ (by positivity) habc _
    _ = C n ^ (6*(n+5)) * (t^6)^(n+6) := by rw [mul_pow, pow_mul', ← pow_mul t, pow_mul']
    _ ≤ C n ^ (6*(n+5)) * (m^5*w)^(n+6) := by
      have hC : 0 < C n := Real.exp_pos _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = m^(5*(n+6)) * (C n ^ (6*(n+5)) * w^(n+6)) := by
      rw [mul_pow, ← pow_mul, mul_left_comm]

private theorem reduced_estimate (n : ℕ) {g u v l : ℕ} (hg : 0 < g) (hu : 0 < u)
    (hv : 0 < v) (hl : 0 < l) (hc : u.Coprime v) (h : u+l=v ∨ v+l=u)
    (hA : Full 3 (g*u)) (hB : Full 2 (g*v)) :
    (↑(max u v) : ℝ)^n ≤ C n ^ (6*(n+5)) *
      (↑(radical l ^ 2 * radical (g*l) ^ 4 : ℕ) : ℝ)^(n+6) := by
  have hd := local_bound hg hl hA hB
  have hT : radical (u*v*l)^6 ≤ (max u v)^5 * (radical l ^ 2 * radical (g*l) ^ 4) := by
    refine (Nat.le_of_dvd (by positivity) hd).trans (Nat.mul_le_mul_right _ ?_)
    rw [show (5:ℕ) = 2+3 by rfl, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left u v) _)
      (Nat.pow_le_pow_left (le_max_right u v) _)
  apply cancel_abc (by positivity) (by positivity) (abc_diff n hu hv hl hc h)
  exact_mod_cast hT

private theorem absorb_gap (n : ℕ) {g l : ℕ} (hg : 0 < g) (hl : 0 < l) :
    (radical l ^ 2 * radical (g*l) ^ 4 : ℕ)^(n+6) ≤
      l^n * radical (g*l)^(5*n+36) := by
  let R := radical (g*l)
  let W := radical l ^ 2 * R ^ 4
  have hr : radical l ≤ R := Nat.le_of_dvd (Nat.radical_pos _)
    (radical_dvd_radical (Nat.dvd_mul_left l g) (by positivity))
  have hrl : radical l ≤ l := Nat.radical_le_self_iff.mpr hl.ne'
  have hw : W ≤ l * R^5 := by
    calc
      W = radical l * radical l * R^4 := by rw [← sq]
      _ ≤ l * R * R^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hrl hr)
      _ = _ := by ring
  have hw' : W ≤ R^6 := by
    calc
      W ≤ R^2 * R^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
      _ = _ := by ring
  change W^(n+6) ≤ l^n * R^(5*n+36)
  rw [pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hw n) (Nat.pow_le_pow_left hw' 6)).trans ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]

/-- The factor left over after dividing out the gcd is controlled by the radical
    of the reduced gap. Any prime shared by g and l divides g at least cubically. -/
theorem weighted_gap (n : ℕ) {A B K : ℕ} (ha : 0 < A) (hb : 0 < B) (hk : 0 < K)
    (hd : A+K=B ∨ B+K=A) (hA : Full 3 A) (hB : Full 2 B) :
    ∃ g l : ℕ, 0 < g ∧ 0 < l ∧ g*l=K ∧
      (∀ p : ℕ, p.Prime → p ∣ g → p ∣ l → p^3 ∣ g) ∧
      (↑(max A B) : ℝ)^n ≤ C n ^ (6*(n+5)) * (g:ℝ)^n *
        (↑(radical l ^ 2 * radical (g*l)^4 : ℕ) : ℝ)^(n+6) := by
  let g := A.gcd B
  let u := A / g
  let v := B / g
  let l := K / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B ha
  have ga : g ∣ A := Nat.gcd_dvd_left A B
  have gb : g ∣ B := Nat.gcd_dvd_right A B
  have gk : g ∣ K := by
    rcases hd with hd | hd
    · have h := Nat.dvd_sub gb ga
      rwa [← hd, Nat.add_sub_cancel_left] at h
    · have h := Nat.dvd_sub ga gb
      rwa [← hd, Nat.add_sub_cancel_left] at h
  have gu : g*u=A := Nat.mul_div_cancel' ga
  have gv : g*v=B := Nat.mul_div_cancel' gb
  have gl : g*l=K := Nat.mul_div_cancel' gk
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha ga) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hb gb) hg
  have hl : 0 < l := Nat.div_pos (Nat.le_of_dvd hk gk) hg
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hs : u+l=v ∨ v+l=u := by
    rcases hd with hd | hd
    · exact Or.inl (Nat.mul_left_cancel hg (by rw [mul_add, gu, gv, gl, hd]))
    · exact Or.inr (Nat.mul_left_cancel hg (by rw [mul_add, gu, gv, gl, hd]))
  have h := reduced_estimate n hg hu hv hl hc hs (by rwa [gu]) (by rwa [gv])
  have hx : g*max u v = max A B := by rw [mul_max_of_nonneg _ _ (Nat.zero_le g), gu, gv]
  refine ⟨g,l,hg,hl,gl,?_,?_⟩
  · intro p hp hpg hpl
    have hu' : u.Coprime l := by
      rcases hs with hs | hs
      · exact Nat.coprime_add_self_right.mp (by rwa [add_comm, hs])
      · rw [show l = u-v by omega, Nat.coprime_self_sub_right (by omega)]; exact hc
    have hpu := hu'.symm.of_dvd_left hpl
    exact (hpu.pow_left 3).dvd_of_dvd_mul_right
      (by rw [gu]; exact hA p hp (gu ▸ dvd_mul_of_dvd_left hpg u))
  · rw [← hx, Nat.cast_mul, mul_pow, mul_comm (C n ^ _) ((g:ℝ)^n), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Sharp exponent for arbitrary gaps. For every integer n≥1, the inequality has the
    form X^n ≤ C(n)^(6(n+5)) K^n rad(K)^(5n+36), where C is explicit. -/
theorem sharp_gap (n : ℕ) {A B K : ℕ} (ha : 0 < A) (hb : 0 < B) (hk : 0 < K)
    (hd : A+K=B ∨ B+K=A) (hA : Full 3 A) (hB : Full 2 B) :
    (↑(max A B) : ℝ)^n ≤ C n ^ (6*(n+5)) * (K : ℝ)^n *
      (↑(radical K : ℕ) : ℝ)^(5*n+36) := by
  obtain ⟨g,l,hg,hl,gl,_,h⟩ := weighted_gap n ha hb hk hd hA hB
  have hw : (↑(radical l ^ 2 * radical (g*l)^4 : ℕ) : ℝ)^(n+6) ≤
      (l : ℝ)^n * (↑(radical (g*l) : ℕ) : ℝ)^(5*n+36) := by
    exact_mod_cast absorb_gap n hg hl
  have hC : 0 < C n := Real.exp_pos _
  refine (h.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans ?_
  rw [← gl, Nat.cast_mul, mul_pow]
  exact le_of_eq (by ring)

/-- Uniform in the gap K, including common factors of A and B. -/
theorem sharp_gap_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {A B K : ℕ}, 0 < A → 0 < B → 0 < K →
    (A+K=B ∨ B+K=A) → Full 3 A → Full 2 B →
    (↑(max A B) : ℝ) ≤ D * K * (↑(radical K : ℕ) : ℝ)^((5:ℝ)+ε) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((36:ℝ) / ε)
  have hn' : 0 < n := by exact_mod_cast lt_trans (by positivity : 0 < (36:ℝ) / ε) hn
  have he : (↑(5*n+36 : ℕ) : ℝ) ≤ (5+ε)*↑n := by
    have := (div_lt_iff₀ hε).mp hn
    push_cast
    nlinarith
  let D := C n ^ (6*(n+5))
  have hC : 1 ≤ C n := Real.one_le_exp_iff.mpr (by positivity)
  have hD : 1 ≤ D := one_le_pow₀ hC
  refine ⟨D, lt_of_lt_of_le zero_lt_one hD, ?_⟩
  intro A B K ha hb hk hd hA hB
  have hr : 1 ≤ (↑(radical K : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos K
  apply le_of_pow_le_pow_left₀ hn'.ne' (by positivity)
  have h := sharp_gap n ha hb hk hd hA hB
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have he' := Real.rpow_le_rpow_of_exponent_le hr he
  rw [Real.rpow_natCast] at he'
  have hD' : D ≤ D^n := by simpa using pow_le_pow_right₀ hD hn'
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hD' (by positivity)) he'
    (by positivity) (by positivity))

/-- The gap itself being k-full forces exponent at most 1+5/k in the limit. -/
theorem full_gap (n k : ℕ) {A B K : ℕ} (ha : 0 < A) (hb : 0 < B) (hk : 0 < K)
    (hd : A+K=B ∨ B+K=A) (hA : Full 3 A) (hB : Full 2 B) (hK : Full k K) :
    (↑(max A B) : ℝ)^(n*k) ≤ (C n ^ (6*(n+5)))^k * (K : ℝ)^((k+5)*n+36) := by
  have h := pow_le_pow_left₀ (by positivity) (sharp_gap n ha hb hk hd hA hB) k
  have hr : (↑(radical K : ℕ) : ℝ)^k ≤ (K : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hk (rad_pow_dvd hK)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul (K : ℝ), ← pow_mul (↑(radical K : ℕ) : ℝ), pow_mul' _ (5*n+36) k] at h
  have hh := pow_le_pow_left₀ (by positivity) hr (5*n+36)
  have hc : 0 < C n := Real.exp_pos _
  refine (h.trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  rw [mul_assoc, ← pow_add, show n*k+(5*n+36) = (k+5)*n+36 by ring]

/-- At gap one this explicit upper bound is far too large to decide Erdős #366. -/
theorem unit_gap {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hd : A+1=B ∨ B+1=A) (hA : Full 3 A) (hB : Full 2 B) :
    (↑(max A B) : ℝ) ≤ C 1 ^ 36 := by
  have h := sharp_gap 1 ha hb (by decide : 0 < (1:ℕ)) hd hA hB
  rw [pow_one, Nat.cast_one, one_pow, mul_one, Nat.radical_eq_one_iff.mpr (by decide),
    Nat.cast_one, one_pow, mul_one] at h
  exact h

#print axioms sharp_gap
#print axioms sharp_gap_eps
#print axioms full_gap
#print axioms unit_gap

/-! Matching constructions at perfect kth-power gaps. -/

private theorem pell_large (H : ℕ) :
    ∃ z w : ℕ, H ≤ z ∧ 0 < w ∧ z^2+1=5*w^2 := by
  induction H with
  | zero => exact ⟨2, 1, by decide, by decide, by decide⟩
  | succ H ih =>
    obtain ⟨z, w, hz, hw, h⟩ := ih
    refine ⟨9*z+20*w, 4*z+9*w, by omega, by omega, ?_⟩
    nlinarith only [h]

private theorem danilov {t w : ℤ} (h : t^2+1=5*w^2) :
    (25*w*(t^2+9*t+19))^2 = (5*(t^2+6*t+4))^3 + 3375*(2*t+11) := by
  linear_combination -125 * (t^2+9*t+19)^2 * h

/-- The same Pell recursion gives arbitrarily large gaps in both orientations. -/
theorem cubes_and_squares (forward : Bool) (H : ℕ) :
    ∃ u v h : ℕ, H < h ∧ 0 < u ∧ 0 < v ∧
      (if forward then v^2+h=u^3 else u^3+h=v^2) ∧ h^6 ≤ 11000^6*u^3 := by
  obtain ⟨z,w,hz,hw,he⟩ := pell_large (H+20)
  let t : ℤ := if forward then -(z:ℤ) else (z:ℤ)
  let U := 5*(t^2+6*t+4)
  let V := 25*(w:ℤ)*(t^2+9*t+19)
  let J := 3375*(if forward then -(2*t+11) else 2*t+11)
  have he' : (z:ℤ)^2+1 = 5*(w:ℤ)^2 := by exact_mod_cast he
  have ht : t^2 = (z:ℤ)^2 := by unfold t; split <;> ring
  have hD : V^2 = U^3 + 3375*(2*t+11) := danilov (by rw [ht, he'])
  have ht' : 20 ≤ t ∨ t ≤ -20 := by unfold t; split <;> omega
  have hu : (z:ℤ)^2 ≤ U := by
    rw [← ht]
    unfold U
    rcases ht' with h | h <;> nlinarith
  have hv : 0 < V := by
    have hq : 0 < t^2+9*t+19 := by rcases ht' with h | h <;> nlinarith
    unfold V
    positivity
  have hj : (z:ℤ) ≤ J ∧ J ≤ 11000*(z:ℤ) := by
    unfold J t
    split <;> omega
  have hz' : 0 < z := by omega
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hu' : z^2 ≤ U.toNat := by
    zify
    simpa only [Int.toNat_of_nonneg hU.le] using hu
  have hju : J.toNat ≤ 11000*z := by omega
  refine ⟨U.toNat, V.toNat, J.toNat, by omega, by omega, by omega, ?_, ?_⟩
  · have hh : 0 ≤ J := by omega
    split
    · rename_i hf
      have hh' : V^2 + J = U^3 := by unfold J; rw [ite_eq_left hf, hD]; ring
      zify
      simpa only [Int.toNat_of_nonneg hU.le, Int.toNat_of_nonneg hv.le,
        Int.toNat_of_nonneg hh] using hh'
    · rename_i hf
      have hh' : U^3 + J = V^2 := by unfold J; rw [ite_eq_right hf, hD]
      zify
      simpa only [Int.toNat_of_nonneg hU.le, Int.toNat_of_nonneg hv.le,
        Int.toNat_of_nonneg hh] using hh'
  · calc
      _ ≤ (11000*z)^6 := Nat.pow_le_pow_left hju _
      _ = 11000^6 * (z^2)^3 := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu' _)

#print axioms cubes_and_squares
theorem full_pow {r k : ℕ} (a : ℕ) (h : r ≤ k) : Full r (a^k) := by
  intro p hp hpa
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpa) r).trans (pow_dvd_pow a h)

theorem full_mul {r a b : ℕ} (ha : Full r a) (hb : Full r b) : Full r (a*b) := by
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (ha p hp h) _
  · exact dvd_mul_of_dvd_right (hb p hp h) _

/-- Sharp lower bound for arbitrarily large kth-power gaps in both orientations. -/
theorem full_gap_lower (forward : Bool) {k : ℕ} (hk : 4 ≤ k) (H : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
      (if forward then B+K=A else A+K=B) ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧
      K^(k+5) ≤ (11000^6*max A B)^k := by
  obtain ⟨u,v,h,hh,hu,hv,hd,hx⟩ := cubes_and_squares forward H
  have hp : 0 < h := by omega
  let G := h^(k-1)
  have he : G*h=h^k := by unfold G; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hg : 0 < G := by unfold G; positivity
  have hK : H < h^k := by
    refine hh.trans_le ?_
    simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ k)
  refine ⟨G*u^3, G*v^2, h^k, by positivity, by positivity, hK, ⟨h,rfl⟩, ?_,
    full_mul (full_pow h (by omega)) (full_pow u le_rfl),
    full_mul (full_pow h (by omega)) (full_pow v le_rfl), full_pow h le_rfl, ?_⟩
  · split at hd <;> rename_i hf
    · rw [ite_eq_left hf, ← he, ← mul_add, hd]
    · rw [ite_eq_right hf, ← he, ← mul_add, hd]
  · rw [← pow_mul, mul_comm k (k+5), pow_mul]
    apply Nat.pow_le_pow_left
    calc
      h^(k+5) = G*h^6 := by unfold G; rw [← pow_add]; congr 1; omega
      _ ≤ G*(11000^6*u^3) := Nat.mul_le_mul_left _ hx
      _ = 11000^6*(G*u^3) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)

#print axioms full_gap_lower

theorem log_absorbed (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ K : ℕ, H < K → 1 < (K:ℝ) ∧ Real.log D < ε * Real.log K := by
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 (Real.exp (Real.log D / ε)))
  refine ⟨H, fun K hK => ?_⟩
  have hh := max_lt_iff.mp (hH.trans (by exact_mod_cast hK : (H:ℝ) < K))
  refine ⟨hh.1, ?_⟩
  have h := (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one hh.1)).mpr hh.2
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp h

/-- Exact limsup in the epsilon formulation. In each orientation all large k-full gaps
    obey the upper rate. Arbitrarily large perfect kth-power gaps attain the lower rate. -/
theorem sharp_full_gap_rate (forward : Bool) {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    (∃ H : ℕ, ∀ A B K : ℕ, 0 < A → 0 < B → H < K →
        (A+K=B ∨ B+K=A) → Full 3 A → Full 2 B → Full k K →
        Real.log (max A B : ℕ) / Real.log K < 1 + 5 / (k:ℝ) + ε) ∧
    (∀ H : ℕ, ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
        (if forward then B+K=A else A+K=B) ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧
        1 + 5 / (k:ℝ) - ε < Real.log (max A B : ℕ) / Real.log K) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  constructor
  · obtain ⟨D,hD,hd⟩ := sharp_gap_eps (by positivity : 0 < (k:ℝ)*ε/2)
    obtain ⟨H,hH⟩ := log_absorbed D (half_pos hε)
    refine ⟨H, ?_⟩
    intro A B K ha hb hh he hA hB hK
    have hkp : 0 < K := by omega
    obtain ⟨h1,h2⟩ := hH K hh
    let r : ℝ := ↑(radical K : ℕ)
    have hr : 0 < r := by unfold r; positivity
    have hrk : r^k ≤ (K:ℝ) := by
      unfold r
      exact_mod_cast Nat.le_of_dvd hkp (rad_pow_dvd hK)
    have hrlog : Real.log r ≤ Real.log K / k := by
      have hh := Real.log_le_log (by positivity) hrk
      rw [Real.log_pow, mul_comm] at hh
      exact (le_div_iff₀ hk').mpr hh
    have hh' := Real.log_le_log (by positivity) (hd ha hb hkp he hA hB)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hD.ne' (by positivity),
      Real.log_rpow hr] at hh'
    apply (div_lt_iff₀ (Real.log_pos h1)).mpr
    calc
      _ ≤ _ := hh'
      _ < ε/2 * Real.log K + Real.log K + (5+(k:ℝ)*ε/2) * (Real.log K / k) :=
        add_lt_add_of_lt_of_le (add_lt_add_left h2 _)
          (mul_le_mul_of_nonneg_left hrlog (by positivity))
      _ = _ := by field_simp; ring
  · intro H
    obtain ⟨N,hN⟩ := log_absorbed ((11000:ℝ)^6) hε
    obtain ⟨A,B,K,ha,hb,hh,hp,hd,hA,hB,hK,hx⟩ :=
      full_gap_lower forward hk (max H N)
    obtain ⟨h1,h2⟩ := hN K (by omega)
    refine ⟨A,B,K,ha,hb,by omega,hp,hd,hA,hB,hK,?_⟩
    have hkr : (0:ℝ) < K := zero_lt_one.trans h1
    have hx' : (K:ℝ)^(k+5) ≤ ((11000:ℝ)^6 * ↑(max A B : ℕ))^k := by
      exact_mod_cast hx
    have hh' := Real.log_le_log (by positivity) hx'
    rw [Real.log_pow, Real.log_pow _ k, Real.log_mul (by positivity) (by positivity)] at hh'
    have hrate : (1+5/(k:ℝ))*Real.log K ≤ Real.log ((11000:ℝ)^6) + Real.log (max A B : ℕ) := by
      apply (mul_le_mul_iff_right₀ hk').mp
      refine le_trans (le_of_eq ?_) hh'
      push_cast
      field_simp
    apply (lt_div_iff₀ (Real.log_pos h1)).mpr
    rw [sub_mul, sub_lt_iff_lt_add, add_comm (Real.log _)]
    exact hrate.trans_lt (add_lt_add_left h2 _)

#print axioms sharp_full_gap_rate

private theorem small_weight {g l k : ℕ} (hg : 0 < g) (hl : 0 < l)
    (h : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ l → p^3 ∣ g)
    (hk : k=2 ∨ k=3) (hK : Full k (g*l)) :
    (radical l ^ 2 * radical (g*l)^4 : ℕ)^k ∣ l^k * (g*l)^4 := by
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  have hgl : 0 < g*l := by positivity
  by_cases hp : p.Prime
  · rw [Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpk : p ∣ g*l
    · have h1 := (hp.pow_dvd_iff_le_factorization hgl.ne').mp (hK p hp hpk)
      have hr := Nat.factorization_eq_one_of_squarefree squarefree_radical hp (dvd_rad hp hgl hpk)
      by_cases hpl : p ∣ l
      · have h2 := (hp.dvd_iff_one_le_factorization hl.ne').mp hpl
        have hs := Nat.factorization_eq_one_of_squarefree squarefree_radical hp (dvd_rad hp hl hpl)
        rw [hr,hs]
        by_cases hpg : p ∣ g
        · have h3 := (hp.pow_dvd_iff_le_factorization hg.ne').mp (h p hp hpg hpl)
          rw [Nat.factorization_mul hg.ne' hl.ne', Finsupp.add_apply]
          rcases hk with rfl|rfl <;> omega
        · rw [Nat.factorization_mul hg.ne' hl.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hpg] at h1 ⊢
          rcases hk with rfl|rfl <;> omega
      · have hs : ¬ p ∣ radical l := fun hd => hpl (hd.trans radical_dvd_self)
        rw [hr, Nat.factorization_eq_zero_of_not_dvd hs]
        rcases hk with rfl|rfl <;> omega
    · have hs : ¬ p ∣ radical l := fun hd =>
        hpk (dvd_mul_of_dvd_right (hd.trans radical_dvd_self) g)
      have hr : ¬ p ∣ radical (g*l) := fun hd => hpk (hd.trans radical_dvd_self)
      rw [Nat.factorization_eq_zero_of_not_dvd hs, Nat.factorization_eq_zero_of_not_dvd hr]
      simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

#print axioms weighted_gap
/-- For k = 2 or 3 the exponent improves from 1 + 5/k to 1 + 4/k. -/
theorem small_full_gap (n : ℕ) {k : ℕ} (hk : k=2 ∨ k=3) {A B K : ℕ} (ha : 0 < A)
    (hb : 0 < B) (hkp : 0 < K) (hd : A+K=B ∨ B+K=A) (hA : Full 3 A)
    (hB : Full 2 B) (hK : Full k K) :
    (↑(max A B) : ℝ)^(n*k) ≤ (C n ^ (6*(n+5)))^k * (K : ℝ)^((k+4)*(n+6)) := by
  obtain ⟨g,l,hg,hl,gl,hs,h⟩ := weighted_gap n ha hb hkp hd hA hB
  have hw := Nat.le_of_dvd (by positivity)
    (small_weight hg hl hs hk (by rwa [gl]))
  let W : ℝ := ↑(radical l ^ 2 * radical (g*l)^4 : ℕ)
  have hw' : W^k ≤ (l:ℝ)^k * (K:ℝ)^4 := by
    unfold W
    rw [← gl]
    exact_mod_cast hw
  have hC : 0 < C n := Real.exp_pos _
  have hgw : (g:ℝ)^k * W^k ≤ (K:ℝ)^(k+4) := by
    refine (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (g:ℝ)^k)).trans ?_
    rw [← mul_assoc, ← mul_pow, ← Nat.cast_mul, gl, pow_add]
  have hw0 : 0 ≤ W := by unfold W; positivity
  have hgn : (g:ℝ)^n ≤ (g:ℝ)^(n+6) :=
    pow_le_pow_right₀ (by exact_mod_cast hg : 1 ≤ (g:ℝ)) (by omega)
  calc
    _ = ((↑(max A B) : ℝ)^n)^k := by rw [pow_mul]
    _ ≤ (C n ^ (6*(n+5)) * (g:ℝ)^n * W^(n+6))^k :=
      pow_le_pow_left₀ (by positivity) h _
    _ ≤ (C n ^ (6*(n+5)) * (g:ℝ)^(n+6) * W^(n+6))^k := by gcongr
    _ = (C n ^ (6*(n+5)))^k * ((g:ℝ)^k * W^k)^(n+6) := by
      rw [mul_assoc, ← mul_pow, mul_pow, ← pow_mul ((g:ℝ)*W), pow_mul' ((g:ℝ)*W), mul_pow (g:ℝ)]
    _ ≤ _ := by
      rw [pow_mul (K:ℝ)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgw _) (by positivity)

#print axioms small_full_gap

private theorem pell_reverse (H : ℕ) :
    ∃ u w : ℕ, H ≤ u ∧ 0 < w ∧ w^2=3*u^2+2*u+1 := by
  induction H with
  | zero => exact ⟨0, 1, by decide, by decide, by decide⟩
  | succ H ih =>
    obtain ⟨u,w,hu,hw,h⟩ := ih
    refine ⟨7*u+2+4*w, 12*u+4+7*w, by omega, by omega, ?_⟩
    nlinarith only [h]

/-- At perfect square and cube gaps the reverse orientation attains 1 + 4/k. -/
theorem reverse_small_lower {k : ℕ} (hk : k=2 ∨ k=3) (H : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
      A+K=B ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧ K^(k+4) ≤ (27*A)^k := by
  obtain ⟨u,w,hu,hw,h⟩ := pell_reverse (H+5)
  let r := 3*u-4
  let v := (u-1)*w
  have hr : H < r := by unfold r; omega
  have hr' : 0 < r := by omega
  have hv : 0 < v := Nat.mul_pos (by omega) hw
  have hu' : 0 < u := by omega
  have hk' : 1 ≤ k := by omega
  have hK : H < r^k := hr.trans_le (by simpa using Nat.pow_le_pow_right hr' hk')
  have hid : r*u^3+1=v^2 := by
    unfold r v
    zify [show 4 ≤ 3*u by omega, show 1 ≤ u by omega]
    have h' : (w:ℤ)^2=3*(u:ℤ)^2+2*(u:ℤ)+1 := by exact_mod_cast h
    rw [mul_pow, h']
    ring
  refine ⟨r^(k+1)*u^3, r^k*v^2, r^k, by positivity, by positivity, hK,
    ⟨r,rfl⟩, ?_, full_mul (full_pow r (by omega)) (full_pow u le_rfl),
    full_mul (full_pow r (by omega)) (full_pow v le_rfl), full_pow r le_rfl, ?_⟩
  · rw [pow_succ, mul_assoc, ← hid, mul_add, mul_one]
  · rw [← pow_mul, mul_comm k (k+4), pow_mul]
    apply Nat.pow_le_pow_left
    have hr3 : r^3 ≤ (3*u)^3 := Nat.pow_le_pow_left (by unfold r; omega) _
    calc
      r^(k+4) = r^(k+1)*r^3 := by rw [← pow_add]
      _ ≤ r^(k+1)*(3*u)^3 := Nat.mul_le_mul_left _ hr3
      _ = _ := by ring

private theorem pell_forward (H : ℕ) :
    ∃ a b : ℕ, H < b ∧ 0 < a ∧ b^2=3*a^2+1 := by
  induction H with
  | zero => exact ⟨1, 2, by decide, by decide, by decide⟩
  | succ H ih =>
    obtain ⟨a,b,hb,ha,h⟩ := ih
    refine ⟨b+2*a, 2*b+3*a, by omega, by omega, ?_⟩
    nlinarith only [h]

/-- Exact cubes above exact squares with square gap attain exponent 3. -/
theorem forward_square_lower (H : ℕ) :
    ∃ x y b : ℕ, 0 < x ∧ 0 < y ∧ H < b^2 ∧ y^2+b^2=x^3 ∧ (b^2)^3 ≤ x^3 := by
  obtain ⟨a,b,hb,ha,h⟩ := pell_forward H
  have hb' : 0 < b := by omega
  refine ⟨a^2+b^2, 8*a^3+3*a, b, by positivity, by positivity,
    hb.trans_le (by simpa using Nat.pow_le_pow_right hb' (by decide : 1 ≤ 2)), ?_,
    Nat.pow_le_pow_left (Nat.le_add_left _ _) 3⟩
  rw [h]
  ring

#print axioms reverse_small_lower
#print axioms forward_square_lower

private theorem small_gap_lower (forward : Bool) {k : ℕ} (hk : k=2 ∨ k=3)
    (ho : forward = true → k=2) (H : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
      (if forward then B+K=A else A+K=B) ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧
      K^(k+4) ≤ (27*A)^k := by
  cases forward
  · exact reverse_small_lower hk H
  · have := ho rfl
    subst k
    obtain ⟨x,y,b,hx,hy,hb,hd,hh⟩ := forward_square_lower H
    refine ⟨x^3,y^2,b^2,by positivity,by positivity,hb,⟨b,rfl⟩,hd,full_pow x le_rfl,
      full_pow y le_rfl,full_pow b le_rfl,?_⟩
    rw [show (2:ℕ)+4 = 3*2 by rfl, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _

/-- Exact limsup 3 at square-full gaps in either orientation, and 7/3 at cube-full gaps
    in the reverse orientation. The 7/3 upper rate holds in both orientations. -/
theorem sharp_small_gap_rate (forward : Bool) {k : ℕ} (hk : k=2 ∨ k=3)
    (ho : forward = true → k=2) {ε : ℝ} (hε : 0 < ε) :
    (∃ H : ℕ, ∀ A B K : ℕ, 0 < A → 0 < B → H < K →
        (A+K=B ∨ B+K=A) → Full 3 A → Full 2 B → Full k K →
        Real.log (max A B : ℕ) / Real.log K < 1 + 4 / (k:ℝ) + ε) ∧
    (∀ H : ℕ, ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
        (if forward then B+K=A else A+K=B) ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧
        1 + 4 / (k:ℝ) - ε < Real.log (max A B : ℕ) / Real.log K) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  constructor
  · obtain ⟨n,hn⟩ := exists_nat_gt (6*((k:ℝ)+4)/(ε*k))
    have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
    have he : 0 < ε*k*n-6*((k:ℝ)+4) := by
      have hh := (div_lt_iff₀ (by positivity : 0 < ε*k)).mp hn
      rw [mul_comm (n:ℝ)] at hh
      exact sub_pos.mpr hh
    let D := (C n ^ (6*(n+5)))^k
    have hC : 0 < C n := Real.exp_pos _
    have hD : 0 < D := by unfold D; positivity
    obtain ⟨H,hH⟩ := log_absorbed D he
    refine ⟨H, ?_⟩
    intro A B K ha hb hh he hA hB hK
    have hkp : 0 < K := by omega
    obtain ⟨h1,h2⟩ := hH K hh
    have hh' := Real.log_le_log (by positivity) (small_full_gap n hk ha hb hkp he hA hB hK)
    rw [Real.log_pow, Real.log_mul hD.ne' (by positivity), Real.log_pow _ ((k+4)*(n+6))] at hh'
    apply (div_lt_iff₀ (Real.log_pos h1)).mpr
    apply (mul_lt_mul_iff_right₀ (by rw [Nat.cast_mul]; exact mul_pos hn' hk' : 0 < (↑(n*k : ℕ) : ℝ))).mp
    refine hh'.trans_lt ((add_lt_add_left h2 _).trans_eq ?_)
    push_cast
    field_simp
    ring
  · intro H
    obtain ⟨N,hN⟩ := log_absorbed (27:ℝ) hε
    obtain ⟨A,B,K,ha,hb,hh,hp,hd,hA,hB,hK,hx⟩ :=
      small_gap_lower forward hk ho (max H N)
    obtain ⟨h1,h2⟩ := hN K (by omega)
    refine ⟨A,B,K,ha,hb,by omega,hp,hd,hA,hB,hK,?_⟩
    have hkr : (0:ℝ) < K := zero_lt_one.trans h1
    have hx' : (K:ℝ)^(k+4) ≤ ((27:ℝ) * ↑(max A B : ℕ))^k := by
      exact_mod_cast hx.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 27 (le_max_left A B)) _)
    have hh' := Real.log_le_log (by positivity) hx'
    rw [Real.log_pow, Real.log_pow _ k, Real.log_mul (by positivity) (by positivity)] at hh'
    have hrate : (1+4/(k:ℝ))*Real.log K ≤ Real.log 27 + Real.log (max A B : ℕ) := by
      apply (mul_le_mul_iff_right₀ hk').mp
      refine le_trans (le_of_eq ?_) hh'
      push_cast
      field_simp
    apply (lt_div_iff₀ (Real.log_pos h1)).mpr
    rw [sub_mul, sub_lt_iff_lt_add, add_comm (Real.log _)]
    exact hrate.trans_lt (add_lt_add_left h2 _)

#print axioms sharp_small_gap_rate

end PowerfulGaps
