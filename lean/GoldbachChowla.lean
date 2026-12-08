import GoldbachChowla.HAdicLattice
import GoldbachChowla.MajorArcAndSiegel
import GoldbachChowla.LichtmanCore
import GoldbachChowla.VerifiedHarvest

/-!
# Goldbach-Chowla Formalization Root Module

Re-exports all verified core, harvested analytic, and 3-stage reduction modules:
- `GoldbachChowla.HAdicLattice`: $H$-adic sublattice $\Lambda_\alpha$ and reduced basis $\widetilde{G}_H$.
- `GoldbachChowla.MajorArcAndSiegel`: Option-2 major arcs, conductor-$8$ engine, and Siegel-zero barrier.
- `GoldbachChowla.LichtmanCore`: Lichtman/LWW determinant core identities adapted to `H - n`.
- `GoldbachChowla.VerifiedHarvest`: Complete formalization of all 15 tasks of the single-point
  binary Goldbach–Chowla blueprint — unconditional Stage-3 $H$-adic minor-arc closure
  (`chowla_minor_arc_determinant`) and end-to-end main theorems (`binary_chowla_moebius_of_grh`,
  `binary_chowla_liouville_of_grh`) under explicit `DirichletGRH` with standard axioms only.
-/
