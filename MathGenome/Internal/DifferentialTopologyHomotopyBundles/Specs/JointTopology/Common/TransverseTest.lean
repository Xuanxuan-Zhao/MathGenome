import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryRegularLevels
import Mathlib.LinearAlgebra.Quotient.Defs

namespace JointTopology
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.BoundaryRegularLevelData
universe u v

section
variable {m n k : ℕ} {a b c : ModelKind}
  {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  (A : Manifold m a M) (T : Manifold n b N)
  {s : Set N} (R : Manifold k c s) (f : M → N)

/-- For smooth f and a smooth embedding of s by inclusion. Both differentials
use the same target fiber. The image of the inclusion differential is the
tangent subspace to s. The source fiber includes all normal directions. -/
def IsTransverseAt (x : M) : Prop :=
  ∀ h : f x ∈ s,
    ∃ (F : FiberModel A.smoothStructure.val x)
      (G : FiberModel T.smoothStructure.val (f x))
      (H : FiberModel R.smoothStructure.val ⟨f x, h⟩),
      letI := F.group
      letI := F.module
      letI := G.group
      letI := G.module
      letI := H.group
      letI := H.module
      ∃ (L : Tangent A x →ₗ[ℝ] Tangent T (f x))
        (I : Tangent R ⟨f x, h⟩ →ₗ[ℝ] Tangent T (f x)),
        HasDifferential A T f x F G L ∧
        HasDifferential R T Subtype.val ⟨f x, h⟩ H G I ∧
        Function.Surjective ((LinearMap.range I).mkQ.comp L)

def IsTransverseOn (C : Set M) : Prop :=
  ∀ x ∈ C, IsTransverseAt A T R f x

def IsTransverse : Prop :=
  ∀ x, IsTransverseAt A T R f x

/-- At a boundary point take the differential of the boundary restriction
in the natural face atlas. Interior points impose no boundary condition. -/
def IsBoundaryTransverseAt (x : M) : Prop :=
  ∀ hx : x ∈ boundary A,
    ∀ B : Manifold (m - 1) .euclidean (boundary A), IsNaturalBoundaryStructure A B →
      IsTransverseAt B T R (fun p => f p.val) ⟨x, hx⟩

def IsBoundaryTransverseOn (C : Set M) : Prop :=
  ∀ x ∈ C, IsBoundaryTransverseAt A T R f x

def IsBoundaryTransverse : Prop :=
  ∀ x, IsBoundaryTransverseAt A T R f x

end

namespace Contracts

def IsTransverseAtType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → M → Prop

def IsTransverseAtValue : IsTransverseAtType := @IsTransverseAt

def IsTransverseOnType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → Set M → Prop

def IsTransverseOnValue : IsTransverseOnType := @IsTransverseOn

def IsTransverseType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → Prop

def IsTransverseValue : IsTransverseType := @IsTransverse

def IsBoundaryTransverseAtType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → M → Prop

def IsBoundaryTransverseAtValue : IsBoundaryTransverseAtType := @IsBoundaryTransverseAt

def IsBoundaryTransverseOnType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → Set M → Prop

def IsBoundaryTransverseOnValue : IsBoundaryTransverseOnType := @IsBoundaryTransverseOn

def IsBoundaryTransverseType :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N],
    Manifold m a M → Manifold n b N → ∀ {s : Set N}, Manifold k c s → (M → N) → Prop

def IsBoundaryTransverseValue : IsBoundaryTransverseType := @IsBoundaryTransverse

end Contracts
end JointTopology
