import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.Sard
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryRegularLevels

/-! P104-M04.01, including the separate test on the intrinsic boundary. -/
namespace JointTopology.Contracts.DSard
open SmoothManifolds ModelData MapClassData SardData BoundaryRegularLevelData
universe u v

def criticalValues_chartType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (f : M → N), IsSmooth S T f →
    ∀ d ∈ T.smoothStructure.val,
      MeasureTheory.volume ((fun y => (d y).val) '' (criticalValues S T f ∩ d.source)) = 0

def regularValues_denseType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (f : M → N), IsSmooth S T f →
    Dense {y | IsRegularValue S T f y}

def regularValues_zeroType : Prop :=
  ∀ {m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold 0 b N) (f : M → N), IsSmooth S T f →
    ∀ y, IsRegularValue S T f y

def boundary_sardType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (f : M → N), IsSmooth S T f →
    (∃ B : Manifold (m - 1) .euclidean (boundary S), IsNaturalBoundaryStructure S B) ∧
    ∀ B : Manifold (m - 1) .euclidean (boundary S), IsNaturalBoundaryStructure S B →
      let g : boundary S → N := fun x => f x.val
      IsSmooth B T g ∧ IsNull T (criticalValues B T g) ∧ Dense {y | IsRegularValue B T g y}

end JointTopology.Contracts.DSard
