import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
open scoped InnerProductSpace
open Filter
namespace A056.GraphTrace
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

def gram (A : V →ₗ[ℝ] W) : Module.End ℝ V :=
  LinearMap.id + (LinearMap.adjoint A).comp A

def pair (A D : V →ₗ[ℝ] W) : ℝ :=
  LinearMap.trace ℝ V ((LinearMap.adjoint A).comp D)

def hs (A : V →ₗ[ℝ] W) : ℝ := Real.sqrt (pair A A)

variable {N m : ℕ}
def lift (U : Submodule ℝ (E N)) (A : U →ₗ[ℝ] Uᗮ) : U →ₗ[ℝ] E N :=
  U.subtype + Uᗮ.subtype.comp A

def graph (U : Submodule ℝ (E N)) (f : U → Uᗮ) (x : U) : E N :=
  x.val + (f x).val

def estimates : Prop :=
  ∀ (m : ℕ) (L : ℝ), ∃ C : ℝ, 0 < C ∧
  ∀ {N : ℕ} (P : G N m) (A : planeSubspace P →ₗ[ℝ] (planeSubspace P)ᗮ),
    ∃ B : Module.End ℝ (planeSubspace P),
      B.comp (gram A) = LinearMap.id ∧ (gram A).comp B = LinearMap.id ∧
      (∀ S : G N m, planeSubspace S = LinearMap.range (lift (planeSubspace P) A) →
        projectionGapSq S P / 2 =
          LinearMap.trace ℝ (↥(planeSubspace P)ᗮ) ((A.comp B).comp (LinearMap.adjoint A)) ∧
        (‖A.toContinuousLinearMap‖ ≤ L → hs A ^ 2 ≤ C * projectionGapSq S P)) ∧
      (‖A.toContinuousLinearMap‖ ≤ L →
        hs (Real.sqrt (gram A).det • A.comp B - A) ≤ C * hs A ^ 3)

-- Local equality along the graph suffices, including vertical cutoff tests.
def variation : Prop :=
  ∀ {N m : ℕ} (P S : G N m) (f φ : planeSubspace P → (planeSubspace P)ᗮ)
    (X : E N → E N) (x : planeSubspace P),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ φ x →
    DifferentiableAt ℝ X (graph (planeSubspace P) f x) →
    (X ∘ graph (planeSubspace P) f) =ᶠ[nhds x] (fun y => (φ y).val) →
    let A := (fderiv ℝ f x).toLinearMap
    planeSubspace S = LinearMap.range (lift (planeSubspace P) A) →
    ∀ B : Module.End ℝ (planeSubspace P), B.comp (gram A) = LinearMap.id →
      columnJacobianAt (graph (planeSubspace P) f) x =
        Real.sqrt (gram A).det ∧
      columnJacobianAt (graph (planeSubspace P) f) x *
        tangentialDiv S X (graph (planeSubspace P) f x) =
        pair (Real.sqrt (gram A).det • A.comp B) (fderiv ℝ φ x).toLinearMap
end A056.GraphTrace
