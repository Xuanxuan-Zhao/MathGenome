import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_2
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Products

namespace JointTopology.Whitney.Cone
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.ProductData
open Set
noncomputable section
universe u
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def rays (L : Set (E n)) : Set (E n) :=
  {x | ∃ r : ℝ, 0 < r ∧ ∃ u ∈ L, x = r • u}

def closedCone (L : Set (E n)) := insert 0 (rays L)

def Pieces {m : ℕ} {M : Type u} [TopologicalSpace M]
    (T : Manifold m .euclidean M) (X A B : Set M) (a b : ℕ) : Prop :=
  ∃ (ι : Type) (D : Stratification T X ι), IsWhitney D ∧
    (∀ i, ((D.piece i).carrier = A ∧ (D.piece i).dim = a) ∨
          ((D.piece i).carrier = B ∧ (D.piece i).dim = b)) ∧
    (A.Nonempty → ∃ i, (D.piece i).carrier = A) ∧
    (B.Nonempty → ∃ i, (D.piece i).carrier = B)

/-- The link is given as an embedded submanifold of Euclidean space
contained in the sphere. The ambient chart is the standard linear chart. -/
def coneType : Prop :=
  ∀ {n d : ℕ} (T : Manifold n .euclidean (E n))
    (c : ModelChart n .euclidean (E n)), c ∈ T.smoothStructure.val →
    c.source = univ → (∀ x, coords c x = x) →
    ∀ (L : Set (E n)), IsClosed L → (∀ x ∈ L, ‖x‖ = 1) →
    ∀ {j : ModelKind} (S : Manifold d j L), IsBoundaryless S →
    IsSmoothEmbedding S T Subtype.val →
    IsClosed (closedCone L) ∧ Pieces T (closedCone L) {0} (rays L) 0 (1+d) ∧
    ∀ {m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
      (R : Manifold m k M), IsBoundaryless R →
      ∃ (F : Manifold m .euclidean M), IsSmooth R F id ∧ IsSmooth F R id ∧
      ∃ (C : ProductCoordinates m .euclidean n .euclidean .euclidean)
        (P : Manifold (m+n) .euclidean (M × E n)),
        P.smoothStructure.val = AtlasData.maximalExtension ⊤
          (productAtlas C F.smoothStructure.val T.smoothStructure.val) ∧
        Pieces P (univ ×ˢ closedCone L) (univ ×ˢ ({0} : Set (E n)))
          (univ ×ˢ rays L) m (m+(1+d))

def rayTangentType : Prop :=
  ∀ {n : ℕ} {T : Manifold n .euclidean (E n)}
    (c : ModelChart n .euclidean (E n)), c ∈ T.smoothStructure.val →
    c.source = univ → (∀ x, coords c x = x) →
    ∀ (U B : Stratum T), (∀ x ∈ U.carrier, ‖x‖ = 1) →
    B.carrier = rays U.carrier →
    ∀ (u : U.carrier) (b : B.carrier) (r : ℝ), 0 < r → b.val = r • u.val →
      tangentPlane c B b = Submodule.span ℝ {u.val} ⊔ tangentPlane c U u

end
end JointTopology.Whitney.Cone
