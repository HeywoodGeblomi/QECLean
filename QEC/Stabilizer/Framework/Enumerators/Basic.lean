module

public import QEC.Stabilizer.Framework.Core
public import Mathlib.Data.Set.Card
public import QEC.Stabilizer.Framework.Enumerators.Krawtchouk

/-!
# Shor–Laflamme enumerators of a QECLean stabilizer group (counting form)

For a stabilizer code with stabilizer group `G` and normalizer `N(G)`, the
Shor–Laflamme enumerators of Definition 6 of arXiv:2601.19848 (eqs. (108),
(109), (116)) reduce to counts:

* `A_j = |{ g ∈ G : wt g = j }|`                       (eq. (16)/(116));
* `B_j = |{ P ∈ 𝒫̂_n : wt P = j, P commutes with G }|`  (phase-free Paulis in `N(G)`).

Both are defined on `QECLean`'s `StabilizerGroup n` directly, so every
`Code[[n, k, d]]` (= `StabilizerCodeWithDistance n k d`) gets them by dot
notation via `toStabilizerGroup`.

Phase bookkeeping. `A_j` counts *group elements* (which carry a phase in
QECLean); it agrees with the phase-free count because `-I ∉ G` forces the
operator part to be injective on `G` (cf. QECLean's
`eq_one_of_mem_stabilizer_and_is_scalar`). `B_j` counts *phase-free
operators* `op` with `ofOperator op ∈ centralizer G`; phases are central, so
this matches the trace definition `B_j = K⁻¹ ∑_{wt P = j} Tr(PΠPΠ)`.
-/

@[expose] public section

namespace Quantum.Enumerators
open Quantum Quantum.StabilizerGroup

variable {n k d : ℕ}

/-! ## Finiteness and weight bounds -/

/-- `NQubitPauliOperator n` is a plain `def` for `Fin n → PauliOperator`, so the
`Fintype` instance has to be transferred explicitly. -/
instance instFintypeNQubitPauliOperator (n : ℕ) : Fintype (NQubitPauliOperator n) :=
  inferInstanceAs (Fintype (Fin n → PauliOperator))

/-- The weight of a Pauli element is at most `n`. -/
theorem weight_le_n (g : NQubitPauliGroupElement n) :
    NQubitPauliGroupElement.weight g ≤ n := by
  unfold NQubitPauliGroupElement.weight NQubitPauliOperator.weight
  simpa using Finset.card_le_univ (NQubitPauliOperator.support g.operators)

/-! ## The enumerators -/

/-- Shor–Laflamme `A_j` of a stabilizer group: number of elements of weight `j`. -/
noncomputable def enumA (S : StabilizerGroup n) (j : ℕ) : ℕ :=
  Set.ncard {g : NQubitPauliGroupElement n |
    g ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight g = j}

/-- Shor–Laflamme `B_j` of a stabilizer group: number of phase-free Pauli strings
of weight `j` in the centralizer (= normalizer, for Pauli stabilizer groups). -/
noncomputable def enumB (S : StabilizerGroup n) (j : ℕ) : ℕ :=
  Set.ncard {op : NQubitPauliOperator n |
    NQubitPauliOperator.weight op = j ∧ NQubitPauliGroupElement.ofOperator op ∈ centralizer S}

/-- The enumerator data of a code, as rational vectors indexed by `Fin (n+1)`. -/
structure EnumeratorData (n : ℕ) where
  A : Fin (n + 1) → ℚ
  B : Fin (n + 1) → ℚ

/-- Package `A`, `B` of a stabilizer group. -/
noncomputable def enumerators (S : StabilizerGroup n) : EnumeratorData n where
  A j := (enumA S j : ℚ)
  B j := (enumB S j : ℚ)

/-! ## Basic facts -/

/-- `A_0 = 1`: the only weight-0 stabilizer is `I` (uses QECLean's
`eq_one_of_mem_stabilizer_and_is_scalar`). -/
theorem enumA_zero (S : StabilizerGroup n) : enumA S 0 = 1 := by
  unfold enumA
  have : {g : NQubitPauliGroupElement n |
      g ∈ S.toSubgroup ∧ NQubitPauliGroupElement.weight g = 0} = {1} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hg, hw⟩
      exact eq_one_of_mem_stabilizer_and_is_scalar S g hg
        ((NQubitPauliGroupElement.weight_eq_zero_iff g).mp hw)
    · rintro rfl
      exact ⟨S.toSubgroup.one_mem, by simp [NQubitPauliGroupElement.weight]⟩
  rw [this, Set.ncard_singleton]


end Quantum.Enumerators
