import GoldbachChowla

/-!
# Axiom Audit for `GoldbachChowla`

Verifies that every structural theorem, unconditional Stage-3 minor-arc pillar, GRH major-arc /
Type I pillar, and end-to-end single-point binary Goldbach–Chowla main theorem (`μ` and `λ`)
depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms GoldbachChowla.goldbach_cofactor_eq_det
#print axioms GoldbachChowla.option2_mod_H_parseval
#print axioms GoldbachChowla.siegel_zero_perturbation_bound
#print axioms GoldbachChowla.goldbach_chowla_conditional_assembly

#print axioms GoldbachChowla.chowla_reflected_exceptional_pairs
#print axioms GoldbachChowla.chowla_hadic_fiber_equidistribution
#print axioms GoldbachChowla.chowla_hadic_bad_state_removal
#print axioms GoldbachChowla.chowla_hadic_moment_transfer
#print axioms GoldbachChowla.chowla_relative_unlinked_operator_norm
#print axioms GoldbachChowla.chowla_relative_moment_contraction
#print axioms GoldbachChowla.chowla_minor_arc_determinant

#print axioms GoldbachChowla.chowla_major_arc_rough_moebius_of_grh
#print axioms GoldbachChowla.moebius_shifted_primes_large_shift_of_quasi_rh
#print axioms GoldbachChowla.chowla_reflected_type_i_of_grh
#print axioms GoldbachChowla.chowla_major_arc_bilinear_of_grh
#print axioms GoldbachChowla.chowla_reflected_type_ii_of_grh
#print axioms GoldbachChowla.chowla_typical_moebius_of_grh
#print axioms GoldbachChowla.chowla_typical_liouville_of_grh

#print axioms GoldbachChowla.binary_chowla_moebius_of_five_leaves
#print axioms GoldbachChowla.binary_chowla_liouville_of_five_leaves
#print axioms GoldbachChowla.binary_chowla_moebius_of_grh
#print axioms GoldbachChowla.binary_chowla_liouville_of_grh
