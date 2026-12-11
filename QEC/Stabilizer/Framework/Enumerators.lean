module

public import QEC.Stabilizer.Framework.Enumerators.Krawtchouk
public import QEC.Stabilizer.Framework.Enumerators.Basic
public import QEC.Stabilizer.Framework.Enumerators.Bridge
public import QEC.Stabilizer.Framework.Enumerators.Projector
public import QEC.Stabilizer.Framework.Enumerators.MacWilliams
public import QEC.Stabilizer.Framework.Enumerators.Shadow
public import QEC.Stabilizer.Framework.Enumerators.Bounds

/-!
# Enumerators

Shor–Laflamme weight enumerators of stabilizer codes, for arbitrary `n`, `k`, `d`:

- `Krawtchouk`: quaternary Krawtchouk polynomials and the MacWilliams and
  shadow matrices.
- `Basic`: the enumerators `A_j`, `B_j` of a stabilizer group as counts.
- `Bridge`: character sums, `∑ A_j = 2^(n-k)`, `A_j ≤ B_j`, and the code
  distance read off the enumerators.
- `Projector`: the trace-form enumerators of the code projector and their
  agreement with the counting form.
- `MacWilliams`: the quantum MacWilliams identity `B = (2^k / 2^n) M A`.
- `Shadow`: Rains' shadow enumerator and its nonnegativity.
- `Bounds`: nonexistence from the enumerators: no `[[4, 1, 3]]` code.
-/
