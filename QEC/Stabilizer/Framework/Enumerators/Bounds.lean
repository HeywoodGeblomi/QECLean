module

public import QEC.Stabilizer.Framework.Enumerators.MacWilliams

/-!
# Nonexistence from the enumerators: no `[[4, 1, 3]]` stabilizer code

The linear programming method on a small case, carried out in the kernel: the
weight enumerators of an `[[4, 1, d]]` stabilizer code with `d ≥ 3` cannot
exist, so no such code does.

For a code `C` on `n = 4` qubits with `k = 1`, `|S| = 2^(n-k) = 8`. Write
`A_j`, `B_j` for its enumerators. Then

* `A_0 = 1` (`enumA_zero`) and `A_0 + ⋯ + A_4 = 8` (`sum_enumA`);
* the integer MacWilliams identity (`enumB_mul_card`) for `i = 1, 2` reads
  `8 B_1 = 12 + 8 A_1 + 4 A_2 - 4 A_4` and
  `8 B_2 = 54 + 18 A_1 - 2 A_2 - 6 A_3 + 6 A_4`;
* distance `d ≥ 3` forces `A_1 = B_1` and `A_2 = B_2`
  (`hasCodeDistance_iff_enumerators`).

Eliminating `A_3` and `A_4` gives `A_2 = -6 - 3 A_1 < 0`, a contradiction.
Only these counting facts enter; nothing is computed about any particular group.

* `hasCodeDistance_le_two_of_four_one`: every `[[4, 1]]` code has distance `≤ 2`;
* `not_hasCodeDistance_four_one_three`: no `[[4, 1]]` code has distance `3`;
* `isEmpty_stabilizerCodeWithDistance_four_one`: the type
  `StabilizerCodeWithDistance 4 1 d` is empty for `d ≥ 3`, in particular for
  `[[4, 1, 3]]` (the smallest distance-3 code on one logical qubit is the
  `[[5, 1, 3]]` code).
-/

@[expose] public section

namespace Quantum.Enumerators
open Quantum Quantum.StabilizerGroup

/-- **Every `[[4, 1]]` stabilizer code has distance at most `2`.** Proved from
the enumerators alone: `A_0 = 1`, `∑ A_j = 8`, the MacWilliams identity at
`i = 1, 2` and `A_j = B_j` for `j < d`. -/
theorem hasCodeDistance_le_two_of_four_one (C : StabilizerCode 4 1) {d : ℕ}
    (h : HasCodeDistance C d) : d ≤ 2 := by
  obtain ⟨-, hlow, -⟩ := (hasCodeDistance_iff_enumerators C d).1 h
  by_contra hd
  have e1 := hlow 1 (by omega)
  have e2 := hlow 2 (by omega)
  have a0 := enumA_zero C.toStabilizerGroup
  have hs := sum_enumA C
  have m1 := enumB_mul_card C.toStabilizerGroup 1
  have m2 := enumB_mul_card C.toStabilizerGroup 2
  rw [card_stabFinset_code] at m1 m2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs m1 m2
  rw [← e1] at m1
  rw [← e2] at m2
  rw [show kraw 4 1 0 = 12 by decide, show kraw 4 1 1 = 8 by decide,
    show kraw 4 1 2 = 4 by decide, show kraw 4 1 3 = 0 by decide,
    show kraw 4 1 4 = -4 by decide] at m1
  rw [show kraw 4 2 0 = 54 by decide, show kraw 4 2 1 = 18 by decide,
    show kraw 4 2 2 = -2 by decide, show kraw 4 2 3 = -6 by decide,
    show kraw 4 2 4 = 6 by decide] at m2
  rw [a0] at hs m1 m2
  norm_num at hs m1 m2
  omega

/-- **There is no `[[4, 1, 3]]` stabilizer code.** -/
theorem not_hasCodeDistance_four_one_three (C : StabilizerCode 4 1) :
    ¬ HasCodeDistance C 3 := fun h =>
  absurd (hasCodeDistance_le_two_of_four_one C h) (by norm_num)

/-- **No `[[4, 1, d]]` stabilizer code with `d ≥ 3`**: the type
`StabilizerCodeWithDistance 4 1 d` is empty. -/
theorem isEmpty_stabilizerCodeWithDistance_four_one {d : ℕ} (hd : 3 ≤ d) :
    IsEmpty (StabilizerCodeWithDistance 4 1 d) :=
  ⟨fun C => absurd (hasCodeDistance_le_two_of_four_one C.toStabilizerCode C.hasDistance)
    (by omega)⟩

/-- **`StabilizerCodeWithDistance 4 1 3` is empty.** -/
instance : IsEmpty (StabilizerCodeWithDistance 4 1 3) :=
  isEmpty_stabilizerCodeWithDistance_four_one le_rfl

end Quantum.Enumerators
