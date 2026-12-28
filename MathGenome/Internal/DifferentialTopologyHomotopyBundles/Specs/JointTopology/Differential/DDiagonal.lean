import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DTransversality

namespace JointTopology.Diagonal
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.FiniteRegularityData LinearMap
noncomputable section
universe u v w
variable {m n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Product atlas after passing to equivalent Euclidean presentations. -/
def Product (A : Manifold m a X) (B : Manifold n b Y)
    (P : Manifold (m+n) .euclidean (X × Y)) : Prop :=
  ∃ (U : Manifold m .euclidean X) (V : Manifold n .euclidean Y),
    IsSmooth A U _root_.id ∧ IsSmooth U A _root_.id ∧ IsSmooth B V _root_.id ∧ IsSmooth V B _root_.id ∧
    ∃ C : ProductCoordinates m .euclidean n .euclidean .euclidean,
      P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C U.smoothStructure.val V.smoothStructure.val)

def productsType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold m a X) (B : Manifold n b Y), IsBoundaryless A → IsBoundaryless B →
    ∃ P, Product A B P ∧ IsBoundaryless P

abbrev point (z : Z) : Set.diagonal Z := ⟨(z,z),rfl⟩

def Structure (T : Manifold k c Z) (Q : Manifold (k+k) .euclidean (Z × Z))
    (R : Manifold k .euclidean (Set.diagonal Z)) : Prop :=
  IsBoundaryless R ∧ IsSmoothEmbedding R Q Subtype.val ∧ IsSmooth T R point

def embeddedType : Prop :=
  ∀ {k : ℕ} {c : ModelKind} {Z : Type w} [TopologicalSpace Z]
    (T : Manifold k c Z), IsBoundaryless T →
    IsClosed (Set.diagonal Z) ∧ ∀ Q, Product T T Q → ∃ R, Structure T Q R

def normalType : Prop :=
  ∀ {k : ℕ} {c : ModelKind} {Z : Type w} [TopologicalSpace Z]
    (T : Manifold k c Z) Q R, Product T T Q → Structure T Q R →
    ∀ (z : Z) (F : FiberModel T.smoothStructure.val z)
      (G : FiberModel Q.smoothStructure.val (z,z))
      (H : FiberModel R.smoothStructure.val (point z)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    letI := H.group; letI := H.module
    ∀ I, HasDifferential R Q Subtype.val (point z) H G I →
    ∃ E : Tangent Q (z,z) ≃ₗ[ℝ] Tangent T z × Tangent T z,
      HasDifferential Q T Prod.fst (z,z) G F ((fst ℝ _ _).comp E.toLinearMap) ∧
      HasDifferential Q T Prod.snd (z,z) G F ((snd ℝ _ _).comp E.toLinearMap) ∧
      ∃ D : (Tangent Q (z,z) ⧸ range I) ≃ₗ[ℝ] Tangent T z,
        ∀ v, D ((range I).mkQ v) = (E v).1 - (E v).2

abbrev Fiber (T : Manifold k c Z) (z : Z) := FiberModel T.smoothStructure.val z

abbrev move (T : Manifold k c Z) {z t : Z} (h : z = t) (F : Fiber T z) : Fiber T t :=
  h ▸ F

def back (T : Manifold k c Z) {z t : Z} (h : z = t) (F : Fiber T z) :
    letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    Tangent T t ≃ₗ[ℝ] Tangent T z := by
  letI := F.group; letI := F.module
  subst t
  exact LinearEquiv.refl ℝ _

def SumAt (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z)
    (f : X → Z) (g : Y → Z) (x : X) (y : Y) : Prop :=
  ∀ h : f x = g y, ∃ (U : Fiber A x) (V : Fiber B y) (F : Fiber T (f x)),
    letI := U.group; letI := U.module; letI := V.group; letI := V.module
    letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    ∃ L K, HasDifferential A T f x U F L ∧ HasDifferential B T g y V (move T h F) K ∧
      range L ⊔ range ((back T h F).toLinearMap.comp K) = ⊤

def testType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Manifold m a X) (B : Manifold n b Y) (T : Manifold k c Z) P Q R,
    Product A B P → Product T T Q → Structure T Q R →
    ∀ (f : X → Z) (g : Y → Z), IsSmooth A T f → IsSmooth B T g →
      IsSmooth P Q (Prod.map f g) ∧
      (∀ x y, IsTransverseAt P Q R (Prod.map f g) (x,y) ↔ SumAt A B T f g x y) ∧
      (IsTransverse P Q R (Prod.map f g) ↔ ∀ x y, SumAt A B T f g x y)
end
end JointTopology.Diagonal
