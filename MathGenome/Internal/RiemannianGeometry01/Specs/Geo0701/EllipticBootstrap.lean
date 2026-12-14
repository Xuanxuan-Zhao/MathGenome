import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2

namespace Geo0701.EllipticBootstrap.Spec

open P201Specs P201Specs.InteriorH2
open scoped ContDiff

/-- The homogeneous equation on a global H¹ class gives the local formulation
on every relatively compact open subset. -/
def localWeakEquationOfWeakEquation : Prop :=
  ∀ {n : ℕ} {Ω : Domain n} {A : Space n → Space n →L[ℝ] Space n} {u : H ℝ Ω 1},
    WeakEquation Ω A u (fun _ => 0) →
    LocallyH Ω 1 (hUnderlying Ω 1 u) ∧
      LocalWeakEquation Ω A (hUnderlying Ω 1 u) (fun _ => 0)

/-- Smooth locally uniformly elliptic coefficients give all local Sobolev orders
for a real homogeneous weak solution. This applies in particular to Euclidean balls. -/
def ellipticBootstrap : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n}
    {A : Space n → Space n →L[ℝ] Space n} {u : Space n → ℝ},
    ContDiffOn ℝ (⊤ : ℕ∞) A Ω → LocallyUniformlyElliptic Ω A →
    LocallyH Ω 1 u → LocalWeakEquation Ω A u (fun _ => 0) →
    ∀ m : ℕ, LocallyH Ω m u

/-- The same bootstrap for a global H¹ solution given by the compact-test identity. -/
def ellipticBootstrapOfWeakEquation : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Domain n}
    {A : Space n → Space n →L[ℝ] Space n} {u : H ℝ Ω 1},
    ContDiffOn ℝ (⊤ : ℕ∞) A Ω → LocallyUniformlyElliptic Ω A →
    WeakEquation Ω A u (fun _ => 0) →
    ∀ m : ℕ, LocallyH Ω m (hUnderlying Ω 1 u)

end Geo0701.EllipticBootstrap.Spec
