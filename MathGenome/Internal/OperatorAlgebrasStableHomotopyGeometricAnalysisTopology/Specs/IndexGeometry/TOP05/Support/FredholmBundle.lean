import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Fredholm

noncomputable section
open ExpandedFA.Fredholm
namespace IndexGeometry.TOP05.FredholmBundle
variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def augment (T : E →L[ℂ] F) (V : Submodule ℂ F) : (E × V) →L[ℂ] F :=
  T.coprod V.subtypeL

structure KernelBundle (D : X → (E →L[ℂ] F)) where
  bundle : PlaneBundle ℂ X
  equiv : ∀ x, bundle.Fiber x ≃ₗ[ℂ] (D x).ker
  embedding : Topology.IsEmbedding (fun p : bundle.Total =>
    (bundle.proj p, (equiv (bundle.proj p) (bundle.vector p)).val))
  rank_eq : ∀ x, bundle.rank x = Module.finrank ℂ (D x).ker

namespace Spec
universe u v w
def stabilization : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → (E →L[ℂ] F)), Continuous T → (∀ x, IsFredholm (T x)) →
    ∃ V : Submodule ℂ F, FiniteDimensional ℂ V ∧ ∀ x, Function.Surjective (augment (T x) V)

def kernels : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : X → (E →L[ℂ] F)), Continuous T → (∀ x, IsFredholm (T x)) →
    ∀ V : Submodule ℂ F, FiniteDimensional ℂ V →
    (∀ x, Function.Surjective (augment (T x) V)) →
    Nonempty (KernelBundle (fun x => augment (T x) V)) ∧
    ∀ a : X, ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∃ R : X → (F →L[ℂ] (E × V)), ContinuousOn R U ∧
        ∀ x ∈ U, Function.RightInverse (R x) (augment (T x) V)

def pointIndex : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (h : IsFredholm T) (V : Submodule ℂ F) [FiniteDimensional ℂ V],
    Function.Surjective (augment T V) →
    FiniteDimensional ℂ (augment T V).ker ∧
      (Module.finrank ℂ (augment T V).ker : ℤ) - Module.finrank ℂ V = fredholmIndex T h
end Spec
end IndexGeometry.TOP05.FredholmBundle
