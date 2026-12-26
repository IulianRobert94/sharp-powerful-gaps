/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import SharpGaps

namespace PowerfulGaps

namespace Forward

private def d (b : ℕ) := 8*b^5
private def z (a b : ℕ) := 45*a^5+10*a^3*b^2+a*b^4
private def s (a b : ℕ) := 15*a^2+b^2
private def q (a b : ℕ) := 45*a^2+15*a*b+8*b^2

private theorem identity {a b R : ℕ} (h : R+15*a*b = 45*a^2+8*b^2) :
    s a b ^ 3 * q a b * R = d b ^ 2 + 15^3 * z a b ^ 2 := by
  have hh : s a b ^ 3 * q a b * R + s a b ^ 3 * q a b * (15*a*b) =
      d b ^ 2 + 15^3 * z a b ^ 2 + s a b ^ 3 * q a b * (15*a*b) := by
    rw [← mul_add, h]
    unfold s q d z
    ring
  exact Nat.add_right_cancel hh

private theorem q_bounds (a b : ℕ) : s a b ≤ q a b ∧ q a b ≤ 15 * s a b := by
  unfold s q
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ((b:ℤ)-2*a)]

private theorem next_identity {a b U T : ℕ} (h : U^3*T = d b ^ 2 + 15^3 * z a b ^ 2) :
    let A := d b + 135*z a b
    let B := 6*d b
    (s A B * U)^3 * (243 * q A B * T) = d B ^ 2 + 15^3 * z A B ^ 2 := by
  let A := d b + 135*z a b
  let B := 6*d b
  have hR : 243*(U^3*T)+15*A*B = 45*A^2+8*B^2 := by
    rw [h]
    unfold A B
    ring
  exact (show (s A B * U)^3 * (243 * q A B * T) = s A B ^ 3 * q A B * (243*(U^3*T))
    by ring).trans (identity hR)

/-- At fixed depth the denominator d stays bounded in t, and each step contributes
    at least t^2 to U while T/U grows by a bounded factor. -/
private theorem chain (n : ℕ) :
    ∃ C : ℕ, ∀ t : ℕ, 1 ≤ t → ∃ a b U T : ℕ,
      d b ≤ C ∧ t ≤ a ∧ 0 < b ∧ t^(2*n+2) ≤ U ∧ U ≤ T ∧ T ≤ C*t^2*U ∧
      U^3*T = d b ^ 2 + 15^3 * z a b ^ 2 := by
  induction n with
  | zero =>
    refine ⟨2500, ?_⟩
    intro t ht
    let a := t+1
    let R := 45*t^2+75*t+38
    have hr : 1 ≤ R := by unfold R; omega
    have hr' : R ≤ 158*t^2 := by unfold R; nlinarith
    have hq := q_bounds a 1
    refine ⟨a,1,s a 1,q a 1*R,by decide,by unfold a; omega,by decide,?_,?_,?_,?_⟩
    · change t^2 ≤ s a 1
      unfold s a
      nlinarith
    · exact hq.1.trans (by simpa using Nat.mul_le_mul_left (q a 1) hr)
    · calc
        q a 1*R ≤ 15*s a 1*(158*t^2) := Nat.mul_le_mul hq.2 hr'
        _ = 2370*t^2*s a 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    · rw [← mul_assoc]
      exact identity (by unfold R a; ring)
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨8*(6*C)^5+3645*C, ?_⟩
    intro t ht
    obtain ⟨a,b,U,T,hd,ha,hb,hU,hT,hT',hi⟩ := hC t ht
    let A := d b + 135*z a b
    let B := 6*d b
    have hA : t ≤ A := by
      have hh : a ≤ a*b^4 := by simpa using Nat.mul_le_mul_left a (one_le_pow₀ hb : 1 ≤ b^4)
      unfold A z
      omega
    have hB : 0 < B := by unfold B d; positivity
    have hq := q_bounds A B
    have hs : t^2 ≤ s A B := (Nat.pow_le_pow_left hA 2).trans (by unfold s; omega)
    refine ⟨A,B,s A B*U,243*q A B*T,?_,hA,hB,?_,?_,?_,next_identity hi⟩
    · exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hd) 5)).trans
        (Nat.le_add_right _ _)
    · rw [show 2*(n+1)+2=2+(2*n+2) by omega, pow_add]
      exact Nat.mul_le_mul hs hU
    · exact Nat.mul_le_mul (hq.1.trans (by omega)) hT
    · calc
        _ ≤ 243*(15*s A B)*(C*t^2*U) := Nat.mul_le_mul (Nat.mul_le_mul_left 243 hq.2) hT'
        _ = 3645*C*t^2*(s A B*U) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

private theorem rate {d T U C t : ℕ} (hd : d ≤ C) (hT : T ≤ C*t^2*U)
    (ht : C^27 ≤ t) :
    ((d*T)^3)^7 ≤ t^19 * (d*T^4*U^3)^3 := by
  calc
    _ = d^18*T^9*(d^3*T^12) := by ring
    _ ≤ C^18*(C*t^2*U)^9*(d^3*T^12) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_left hT _))
    _ = C^27*(t^18*(d*T^4*U^3)^3) := by ring
    _ ≤ t*(t^18*(d*T^4*U^3)^3) := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

private theorem full_pow {r k : ℕ} (a : ℕ) (h : r ≤ k) : Full r (a^k) := by
  intro p hp hpa
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpa) r).trans (pow_dvd_pow a h)

private theorem full_mul {r a b : ℕ} (ha : Full r a) (hb : Full r b) : Full r (a*b) := by
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (ha p hp h) _
  · exact dvd_mul_of_dvd_right (hb p hp h) _

/-- For every precision m and threshold H, a cube-full A above a powerful B,
    with a perfect cube gap K > H and K^(7m) < K A^(3m). -/
theorem cube_family (m H : ℕ) :
    ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^3) ∧
      B+K=A ∧ Full 3 A ∧ Full 2 B ∧ Full 3 K ∧ K^(7*m) < K*A^(3*m) := by
  obtain ⟨C,hC⟩ := chain (4*m)
  let t := C^27 + H + 2
  have ht : 1 < t := by unfold t; omega
  have ht' : C^27 ≤ t := by unfold t; omega
  obtain ⟨a,b,U,T,hd,ha,hb,hU,hT,hT',hi⟩ := hC t ht.le
  let A := d b*T^4*U^3
  let B := 15^3*d b*T^3*z a b^2
  let K := (d b*T)^3
  have hp : 0 < t := by omega
  have hdp : 0 < d b := by unfold d; positivity
  have hUp : 0 < U := lt_of_lt_of_le (pow_pos hp _) hU
  have hTp : 0 < T := by omega
  have hAp : 0 < A := by unfold A; positivity
  have hap : 0 < a := by omega
  have hBp : 0 < B := by unfold B z; positivity
  have hK : t^((2*(4*m)+2)*3) ≤ K := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((hU.trans hT).trans
      (by simpa using Nat.mul_le_mul_right T hdp)) 3
  have hKt : H < K := by
    have hh : H < t := by unfold t; omega
    refine hh.trans_le (le_trans ?_ hK)
    simpa using Nat.pow_le_pow_right hp (by omega : 1 ≤ (2*(4*m)+2)*3)
  have hK' : t^(19*m) < K := (Nat.pow_lt_pow_right ht (by omega : 19*m < (2*(4*m)+2)*3)).trans_le hK
  have hdf : Full 3 (d b) := full_mul (full_pow 2 le_rfl) (full_pow b (by decide))
  have hdf' : Full 2 (d b) := full_mul (full_pow 2 (by decide : 2 ≤ 3)) (full_pow b (by decide))
  refine ⟨A,B,K,hAp,hBp,hKt,⟨d b*T,rfl⟩,?_,?_,?_,full_pow _ le_rfl,?_⟩
  · unfold A B K
    calc
      _ = d b*T^3*(d b^2+15^3*z a b^2) := by ring
      _ = _ := by rw [← hi]; ring
  · exact full_mul (full_mul hdf (full_pow T (by decide))) (full_pow U le_rfl)
  · exact full_mul (full_mul (full_mul (full_pow 15 (by decide)) hdf')
      (full_pow T (by decide))) (full_pow _ le_rfl)
  · calc
      K^(7*m) = (K^7)^m := pow_mul _ _ _
      _ ≤ (t^19*A^3)^m := Nat.pow_le_pow_left (rate hd hT' ht') _
      _ = t^(19*m)*A^(3*m) := by rw [mul_pow, pow_mul t, pow_mul A]
      _ < K*A^(3*m) := Nat.mul_lt_mul_of_pos_right hK' (by positivity)

#print axioms cube_family
end Forward
/-- For either orientation and any k ≥ 2, the exact limsup of log X / log K along
    k-full gaps is 1+4/k for k ≤ 3 and 1+5/k for k ≥ 4. The lower rate is attained
    along perfect kth powers. This states the limsup by its two epsilon inequalities. -/
theorem sharp_gap_rate (forward : Bool) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let E := 1 + (if k ≤ 3 then 4 else 5) / (k:ℝ)
    (∃ H : ℕ, ∀ A B K : ℕ, 0 < A → 0 < B → H < K →
        (A+K=B ∨ B+K=A) → Full 3 A → Full 2 B → Full k K →
        Real.log (max A B : ℕ) / Real.log K < E + ε) ∧
    (∀ H : ℕ, ∃ A B K : ℕ, 0 < A ∧ 0 < B ∧ H < K ∧ (∃ h : ℕ, K = h^k) ∧
        (if forward then B+K=A else A+K=B) ∧ Full 3 A ∧ Full 2 B ∧ Full k K ∧
        E - ε < Real.log (max A B : ℕ) / Real.log K) := by
  dsimp only
  by_cases hk' : k ≤ 3
  · rw [ite_eq_left hk']
    have h23 : k=2 ∨ k=3 := by omega
    by_cases ho : forward = true → k=2
    · exact sharp_small_gap_rate forward h23 ho hε
    push Not at ho
    obtain ⟨rfl,hk2⟩ := ho
    have hk3 : k=3 := by omega
    subst k
    refine ⟨(sharp_small_gap_rate false h23 (by simp) hε).1, ?_⟩
    intro H
    obtain ⟨m, hm⟩ := exists_nat_gt (1/(3*ε))
    have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
    have he := (div_lt_iff₀ (by positivity : 0 < 3*ε)).mp hm
    obtain ⟨A,B,K,ha,hb,hkH,hpow,hgap,hA,hB,hK,hl⟩ :=
      Forward.cube_family m (max H 1)
    refine ⟨A,B,K,ha,hb,by omega,hpow,hgap,hA,hB,hK,?_⟩
    have hkr : (1:ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    have hkp : (0:ℝ) < K := zero_lt_one.trans hkr
    have hl' : (K:ℝ)^(7*m) < K*(A:ℝ)^(3*m) := by exact_mod_cast hl
    have hh := Real.log_lt_log (by positivity) hl'
    rw [Real.log_pow, Real.log_mul hkp.ne' (by positivity), Real.log_pow] at hh
    push_cast at hh
    rw [max_eq_left (by omega : B ≤ A)]
    apply (lt_div_iff₀ (Real.log_pos hkr)).mpr
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (3:ℝ)*m)).mp
    have hlt := mul_lt_mul_of_pos_right he (Real.log_pos hkr)
    push_cast
    linarith only [hlt,hh]
  · rw [ite_eq_right hk']
    exact sharp_full_gap_rate forward (by omega) hε

#print axioms sharp_gap_rate

end PowerfulGaps
