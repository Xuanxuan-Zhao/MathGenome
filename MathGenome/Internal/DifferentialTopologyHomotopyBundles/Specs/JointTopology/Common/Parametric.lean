import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.ParametricTransversality

namespace JointTopology.ParametricContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.SardData MeasureTheory
universe u v

/-- Supply the structures used to state the two tests for any boundaryless parameter. -/
def productsType : Prop :=
  ∀ {r m : ℕ} {a b : ModelKind} {P M : Type u}
    [TopologicalSpace P] [TopologicalSpace M]
    (A : Manifold r a P) (S : Manifold m b M), IsBoundaryless A →
    ∃ (E : Manifold r .euclidean P) (B : Manifold (m-1) .euclidean (boundary S))
      (C : ProductCoordinates r .euclidean m b (productKind r .euclidean m b))
      (Q : Manifold (r+m) (productKind r .euclidean m b) (P × M))
      (CB : ProductCoordinates r .euclidean (m-1) .euclidean .euclidean)
      (QB : Manifold (r+(m-1)) .euclidean (P × boundary S)),
      IsSmooth A E id ∧ IsSmooth E A id ∧ IsNaturalBoundaryStructure S B ∧
      Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C E.smoothStructure.val S.smoothStructure.val) ∧
      QB.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas CB E.smoothStructure.val B.smoothStructure.val)

/-- P104-M04.07. Smoothness and the two tests use the actual product structures. -/
def slicesType : Prop :=
  ∀ {r m n k : ℕ} {a b c d q : ModelKind} {P M N : Type u}
    [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold r a P) (E : Manifold r .euclidean P)
    (S : Manifold m b M) (T : Manifold n c N) {s : Set N} (R : Manifold k d s)
    (B : Manifold (m-1) .euclidean (boundary S))
    (C : ProductCoordinates r .euclidean m b q) (Q : Manifold (r+m) q (P × M))
    (CB : ProductCoordinates r .euclidean (m-1) .euclidean .euclidean)
    (QB : Manifold (r+(m-1)) .euclidean (P × boundary S)) (F : P × M → N),
    IsBoundaryless A → IsSmooth A E id → IsSmooth E A id → IsNaturalBoundaryStructure S B →
    Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C E.smoothStructure.val S.smoothStructure.val) →
    QB.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas CB E.smoothStructure.val B.smoothStructure.val) →
    IsBoundaryless T → IsBoundaryless R → IsSmoothEmbedding R T Subtype.val →
    IsSmooth Q T F → IsTransverse Q T R F →
    IsTransverse QB T R (fun z => F (z.1,z.2.val)) →
    ∃ bad : Set P, IsNull A bad ∧ (r = 0 → bad = ∅) ∧ ∀ p, p ∉ bad →
      IsSmooth S T (fun x => F (p,x)) ∧ IsTransverse S T R (fun x => F (p,x)) ∧
      IsBoundaryTransverse S T R (fun x => F (p,x))

/-- A global coordinate chart identifies an open Euclidean parameter domain,
including its subtype or a universe lift, with its actual coordinates. -/
def coordinatesType : Prop :=
  ∀ {r : ℕ} {P : Type u} [TopologicalSpace P] (A : Manifold r .euclidean P)
    (e : ModelChart r .euclidean P), e ∈ A.smoothStructure.val → e.source = Set.univ →
    ∀ bad : Set P, IsNull A bad → volume ((fun p => (e p).val) '' bad) = 0

/-- Tests may have different geometric data and share only the parameter domain. -/
def simultaneousType : Prop :=
  ∀ {r : ℕ} {ι : Type v} [Countable ι] (U : Set (Euclidean r)), IsOpen U →
    ∀ (x : Euclidean r), x ∈ U → ∀ good : ι → Euclidean r → Prop,
    (∀ i, volume {p ∈ U | ¬ good i p} = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ p ∈ U, dist p x < ε ∧ ∀ i, good i p

end JointTopology.ParametricContracts
