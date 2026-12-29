import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace A056.SmoothSurface
variable {N m : ℕ} {U : Set (E N)}

/-- A graph in an ambient open window. Use a smooth extension of the graph
function to the whole base (shrink the window and cut off the height).
The tangent representative need only agree almost everywhere. -/
def Patch (M W : Set (E N)) (T : E N → G N m)
    (F : E m → E N) (p : E N →L[ℝ] E m) : Prop :=
  IsOpen W ∧ ContDiff ℝ ∞ F ∧ Function.LeftInverse p F ∧
  M ∩ W = Set.range F ∩ W ∧
  ∀ᵐ x ∂(H m).restrict (M ∩ W),
    planeSubspace (T x) = (fderiv ℝ F (p x)).range

/-- J times the ambient vector of ith contravariant gradient components
of the inclusion. The metric is DF* DF. -/
def flux (F : E m → E N) (i : Fin m) (u : E m) : E N :=
  let A := fderiv ℝ F u
  let g := (ContinuousLinearMap.adjoint A).comp A
  columnJacobian A • A (g.inverse (EuclideanSpace.single i 1))

def laplace (F : E m → E N) (u : E m) : E N :=
  (columnJacobian (fderiv ℝ F u))⁻¹ •
    ∑ i, fderiv ℝ (flux F i) u (EuclideanSpace.single i 1)

end A056.SmoothSurface

namespace A056.SmoothMeanCurvatureSpec
open SmoothSurface
variable {N m : ℕ} {U : Set (E N)}

def PatchType := ∀ {N m : ℕ}, Set (E N) → Set (E N) → (E N → G N m) → (E m → E N) → (E N →L[ℝ] E m) → Prop
def PatchValue : PatchType := @SmoothSurface.Patch

def fluxType := ∀ {N m : ℕ}, (E m → E N) → Fin m → E m → E N
def fluxValue : fluxType := @SmoothSurface.flux

def laplaceType := ∀ {N m : ℕ}, (E m → E N) → E m → E N
def laplaceValue : laplaceType := @SmoothSurface.laplace

def localVariation : Prop :=
  ∀ {N m : ℕ} {U M W : Set (E N)} {T : E N → G N m} {c : ℝ}
    {V : Varifold U m} {F : E m → E N} {p : E N →L[ℝ] E m},
    1 ≤ m → 0 < c → V.Represents M (fun _ => c) T →
    Patch M W T F p → ∀ X : VariationTest U, tsupport X.val ⊆ W →
      V.firstVariation X =
        -(∫ x, ⟪laplace F (p x.val), X.val x.val⟫_ℝ ∂V.weight)

def curvature : Prop :=
  ∀ {N m : ℕ} {U M : Set (E N)} {T : E N → G N m} {c : ℝ}
    {V : Varifold U m} {h : U → E N},
    1 ≤ m → 0 < c → V.Represents M (fun _ => c) T →
    V.HasGeneralizedMeanCurvature h →
    (∀ {W F p}, Patch M W T F p →
      ∀ᵐ x ∂V.weight, x.val ∈ W → h x = laplace F (p x.val)) ∧
    (∀ D : E N → E N,
      (∀ x ∈ M, ∃ W F p, x ∈ W ∧ Patch M W T F p ∧
        ∀ y ∈ M ∩ W, D y = laplace F (p y)) →
      ∀ᵐ x ∂V.weight, h x = D x.val)

end A056.SmoothMeanCurvatureSpec
