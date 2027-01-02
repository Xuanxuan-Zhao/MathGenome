import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
open JointGeometry.Spectra.Specs IndexGeometry.AN10
open scoped OnePoint ZeroAtInfty unitInterval
namespace IndexGeometry.TOP05.PointCompact.Spec
universe u

def pair : Prop := ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : Set X) (h : IsClosed A),
    ∃ e : BundleKSpec.pairSpace A h ≃ₜ OnePoint ↥(Aᶜ),
      e (BundleKSpec.pairSpace A h).point = ∞ ∧
      ∃ q : C(X, BundleKSpec.pairSpace A h),
        (∀ x ∈ A, q x = (BundleKSpec.pairSpace A h).point) ∧
        ∀ x : ↥(Aᶜ), e (q x.val) = ↑x

def augmented : Prop := ∀ (U : Type u) [TopologicalSpace U] [LocallyCompactSpace U] [T2Space U],
    ∃ e : Star.Spec.ForcedUnitization C₀(U, ℂ) ≃⋆ₐ[ℂ] C(OnePoint U, ℂ),
      (∀ f, e f ∞ = Star.Spec.augmentation _ f) ∧
      ∀ f x, e (Star.Spec.inclusion _ f) (x : U) = f x

/-- Reduced suspension is the smash with the interval circle. -/
def cylinder : Prop := ∃ t : ℝ → I, StrictMono t ∧ Topology.IsOpenEmbedding t ∧
    Set.range t = Set.Ioo 0 1 ∧
    ∀ (U : Type u) [TopologicalSpace U] [LocallyCompactSpace U] [T2Space U],
    let B := BundleKSpec.compactification U
    (∃ e : suspension B ≃ₜ OnePoint (U × ℝ),
      e (suspension B).point = ∞ ∧
      ∀ (x : U) r, e (suspMk B (t r) (↑x : OnePoint U)) = ↑(x,r)) ∧
    ∃ F : Suspension.Spec.SA C₀(U, ℂ) →⋆ₙₐ[ℂ] C₀(U × ℝ, ℂ),
      Function.Bijective F ∧ ∀ f x r, F f (x,r) = f.val (t r) x

end IndexGeometry.TOP05.PointCompact.Spec
