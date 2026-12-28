import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularLevels

namespace JointTopology.DContracts

open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.BoundaryData SmoothManifolds.SliceData SmoothManifolds.InteriorRankData
universe u v

def p104AtType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → ∀ x,
    IsTransverseAt A T R f x ↔ ∀ h : f x ∈ s,
      TransversePreimageData.IsTransverseAt A T R f x h

def p104OnType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → ∀ C : Set M,
    IsTransverseOn A T R f C ↔ ∀ x ∈ C, ∀ h : f x ∈ s,
      TransversePreimageData.IsTransverseAt A T R f x h

def p104Type : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → 
    (IsTransverse A T R f ↔ TransversePreimageData.IsTransverse A T R f)

def boundaryP104AtType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → ∀ x,
    IsBoundaryTransverseAt A T R f x ↔ ∀ hx : x ∈ boundary A,
      ∀ B : Manifold (m - 1) .euclidean (boundary A), IsNaturalBoundaryStructure A B →
        ∀ h : f x ∈ s, TransversePreimageData.IsTransverseAt B T R
          (fun q => f q.val) ⟨x,hx⟩ h

def boundaryP104OnType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → ∀ C : Set M,
    IsBoundaryTransverseOn A T R f C ↔ ∀ x ∈ C, ∀ hx : x ∈ boundary A,
      ∀ B : Manifold (m - 1) .euclidean (boundary A), IsNaturalBoundaryStructure A B →
        ∀ h : f x ∈ s, TransversePreimageData.IsTransverseAt B T R
          (fun q => f q.val) ⟨x,hx⟩ h

def boundaryP104Type : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → 
    (IsBoundaryTransverse A T R f ↔
      ∀ B : Manifold (m - 1) .euclidean (boundary A), IsNaturalBoundaryStructure A B →
        TransversePreimageData.IsTransverse B T R (fun q => f q.val))

def chartTestType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsSmoothEmbedding R T Subtype.val → 
    ∀ (x : M) (h : f x ∈ s)
      (e : ModelChart m a M) (d : ModelChart n b N) (r : ModelChart k c s),
    e ∈ A.smoothStructure.val → d ∈ T.smoothStructure.val → r ∈ R.smoothStructure.val →
    x ∈ e.source → f x ∈ d.source → (⟨f x,h⟩ : s) ∈ r.source →
    let L := (chartDerivative e d f x).toLinearMap
    let I := (chartDerivative r d Subtype.val ⟨f x,h⟩).toLinearMap
    (IsTransverseAt A T R f x ↔ LinearMap.range L ⊔ LinearMap.range I = ⊤) ∧
    (IsTransverseAt A T R f x ↔
      Module.finrank ℝ (LinearMap.range ((LinearMap.range I).mkQ.comp L)) = n - k) ∧
    ∀ P : Euclidean n →ₗ[ℝ] Euclidean (n-k),
      Function.Surjective P → LinearMap.ker P = LinearMap.range I →
      (IsTransverseAt A T R f x ↔ Function.Surjective (P.comp L))

def sliceType : Prop :=
  ∀ {n k : ℕ} {b c : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : Manifold n b N) {s : Set N} (R : Manifold k c s),
    IsBoundaryless T → IsBoundaryless R → IsSmoothEmbedding R T Subtype.val →
    ∀ p ∈ s, ∃ d : ModelChart n .euclidean N,
      CompatibleChart T d ∧ p ∈ d.source ∧ IsSliceChart s k .euclidean d

def definingSubmersionType : Prop :=
  Specs.SmoothManifolds.Ch03.RegularLevels.local_defining_submersionType.{u,v}

def submersionTestType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) (f : M → N), IsSmooth A T f →
    ∀ (x : M) (e : ModelChart m a M) (d : ModelChart n b N),
    e ∈ A.smoothStructure.val → d ∈ T.smoothStructure.val →
    x ∈ e.source → f x ∈ d.source →
    (MapClassData.IsSubmersionAt A T f x ↔ Function.Surjective (chartDerivative e d f x)) ∧
    (x ∈ manifoldInterior A → f x ∈ manifoldInterior T →
      MapClassData.IsSubmersionAt A T f x → n ≤ m ∧ NormalForm ⊤ A T f x n)

def corestrictType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (g : M → s), IsSmoothEmbedding R T Subtype.val →
    (IsSmooth A R g ↔ IsSmooth A T (fun x => (g x).val))

end JointTopology.DContracts
