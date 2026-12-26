/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import ForwardCube
import ExactForward

/-!
# Sharp exponents for the neighbors of powerful numbers

The unit-gap statement bounds the largest cube-full divisor of N + 1 when
N is powerful. It does not assert that this divisor equals N + 1.
The variable-gap statement allows the gap to be k-full for any k ≥ 2.
-/

#check PowerfulGaps.Full
#print PowerfulGaps.Full
#check PowerfulGaps.Forward.unit_family
#check PowerfulGaps.Forward.sharp_unit_lower
#check PowerfulGaps.Forward.unit_upper_eps
#check PowerfulGaps.Forward.sharp_unit_rate
#check PowerfulGaps.Forward.exact_cube_gap
#check PowerfulGaps.sharp_gap_eps
#check PowerfulGaps.sharp_gap_rate
#print axioms Theorems.abc_explicit
#print axioms PowerfulGaps.Forward.unit_family
#print axioms PowerfulGaps.Forward.sharp_unit_lower
#print axioms PowerfulGaps.Forward.unit_upper_eps
#print axioms PowerfulGaps.Forward.exact_cube_gap
#print axioms PowerfulGaps.sharp_gap_eps
/-- info: 'PowerfulGaps.Forward.sharp_unit_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PowerfulGaps.Forward.sharp_unit_rate
/-- info: 'PowerfulGaps.sharp_gap_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PowerfulGaps.sharp_gap_rate
#print axioms PowerfulGaps.Forward.sharp_unit_rate
#print axioms PowerfulGaps.sharp_gap_rate
