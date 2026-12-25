import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Purity

namespace Specs.JointGeometry.Accounting

open Residual
universe u

/-- The starting residual has degree one. -/
def initialDegreeType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (G : List (S K n)),
    degree (Ideal.Quotient.mkₐ K (I G 0)) = 1

/-- The regular degree-`d` cut multiplies the degree by `d`. -/
def cutDegreeType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : 0 < d) (_ : Admissible d V G)
    (j : Fin G.length) (_ : j.val < n),
    degree (Ideal.Quotient.mkₐ K (cutIdeal G j)) =
      d * degree (Ideal.Quotient.mkₐ K (I G j.val))

/-- The isolated primary components on the hyperplane are killed by
the chart coordinate raised to their combined degree. -/
def powerMemQType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : Admissible d V G)
    (j : Fin G.length) (_ : j.val < n)
    (s : Finset (Ideal (B G j))) (_ : IsDecomposition (cutIdeal G j) s),
    (Ideal.Quotient.mk (cutIdeal G j) (t K n)) ^ k (cutIdeal G j) s ∈
      Q (Ideal.Quotient.mk (cutIdeal G j) (t K n)) s

/-- The two families of isolated components account for the entire degree.
The additive form also records the bound on the removed degree. -/
def residualDegreeType : Prop :=
  ∀ {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
    {G : List (S K n)} (_ : 0 < d) (_ : Admissible d V G)
    (j : Fin G.length) (_ : j.val < n)
    (s : Finset (Ideal (B G j))) (_ : IsDecomposition (cutIdeal G j) s),
    degree (Ideal.Quotient.mkₐ K (I G (j.val + 1))) + k (cutIdeal G j) s =
      d * degree (Ideal.Quotient.mkₐ K (I G j.val))

end Specs.JointGeometry.Accounting
