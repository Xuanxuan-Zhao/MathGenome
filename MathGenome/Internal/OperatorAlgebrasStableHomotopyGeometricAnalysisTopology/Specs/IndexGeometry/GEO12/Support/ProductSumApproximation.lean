import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalizationTools

noncomputable section
namespace IndexGeometry.GEO12.ProductSumApproximation
open CompactProduct LiftBundleGeometry

variable {M : Manifold} {D T : SmoothBundle M ℂ}

def SmoothMap (f : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) : Prop :=
  ∀ a b u i, ScalarOn M (T.patch a ∩ D.patch b)
    (fun x => T.coord a x (f x ((D.coord b x).symm u)) i)

structure SmoothSum (S : SumBundle D T) : Prop where
  inl : SmoothMap (D := D) (T := S.bundle) fun x =>
    (S.fiber x).toLinearMap.comp (LinearMap.inl ℂ _ _)
  inr : SmoothMap (D := T) (T := S.bundle) fun x =>
    (S.fiber x).toLinearMap.comp (LinearMap.inr ℂ _ _)
  fst : SmoothMap (D := S.bundle) (T := D) fun x =>
    (LinearMap.fst ℂ _ _).comp (S.fiber x).symm.toLinearMap
  snd : SmoothMap (D := S.bundle) (T := T) fun x =>
    (LinearMap.snd ℂ _ _).comp (S.fiber x).symm.toLinearMap

namespace Spec
def SmoothSumType := {M : Manifold} → {D T : SmoothBundle M ℂ} → SumBundle D T → Prop
def SmoothSumValue : SmoothSumType := @SmoothSum

def existsSum : Prop := ∀ {M : Manifold}, Closed M → ∀ D T : SmoothBundle M ℂ,
  ∃ S : SumBundle D T, SmoothSum S

def approximation : Prop := ∀ {d : BundleData} {c : Corners d} (p : Grid c)
    (S : SumBundle d.D.total c.fourth.total) (T : SumBundle d.H.total d.W.total),
    SmoothSum S → SmoothSum T → ∃ Q a, Approximation (p.operator S T) (p.path S T 0) Q a
end Spec
end IndexGeometry.GEO12.ProductSumApproximation
