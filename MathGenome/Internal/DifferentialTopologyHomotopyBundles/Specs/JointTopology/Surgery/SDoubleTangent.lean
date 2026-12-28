import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Tangent

noncomputable section
namespace JointTopology.DoubleTangent
open HandleData GlueData SmoothManifolds ModelData TangentData DifferentialData Set Filter Topology
universe u
variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {a b : ModelKind}

/-- The canonical map to the pulled-back tangent bundle. In each pair of
tangent frames both matrices extend smoothly, even at the boundary. -/
def SmoothDifferential (S : Manifold n a X) (T : Manifold n b Y) (f : X → Y)
    (L : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace T (f x)) : Prop :=
    (∀ x, IsDifferential S T f x (L x).toLinearMap) ∧
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
    ∀ x ∈ c.source, f x ∈ d.source →
    ∃ A B : Euclidean n → Euclidean n →L[ℝ] Euclidean n,
      ContDiffAt ℝ (⊤ : ℕ∞) A (c x).val ∧ ContDiffAt ℝ (⊤ : ℕ∞) B (c x).val ∧
      ∀ᶠ y in 𝓝 x, ∀ E F, IsChartCoordinates S y c E → IsChartCoordinates T (f y) d F →
        (∀ v, F (L y v) = A (c y).val (E v)) ∧
        ∀ w, E ((L y).symm w) = B (c y).val (F w)

def Restricts (S : Manifold n a X) (T : Manifold n b Y) (f : X → Y) : Prop :=
  IsSmooth S T f ∧ ∃ L, SmoothDifferential S T f L

def copiesType : Prop := ∀ {n : ℕ} (D : Input.{u} n) (Q : Space D),
  ∃ (k : ModelKind) (S : Manifold (n+1) k Q.Y),
    IsSmoothEmbedding D.M.smooth S Q.i ∧ IsSmoothEmbedding D.N.smooth S Q.j ∧
    (∀ x ∉ range D.F.map, matchesAt (charts D.M.smooth) (charts S) Q.i x) ∧
    (∀ y ∉ range D.G.map, matchesAt (charts D.N.smooth) (charts S) Q.j y) ∧
    openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Q.seam ∧
    boundary S = Q.i '' (boundary D.M.smooth \ range D.F.map) ∪
      Q.j '' (boundary D.N.smooth \ range D.G.map) ∧
    Restricts D.M.smooth S Q.i ∧ Restricts D.N.smooth S Q.j

def zeroType : Prop := ∀ (W : Body.{u} 0), CompactSpace W.X →
  ∃ S : Manifold 0 .euclidean (W.X ⊕ W.X), IsBoundaryless S ∧
    Restricts W.smooth S Sum.inl ∧ Restricts W.smooth S Sum.inr

open BoundaryOrientationData in
def doubleType : Prop := ∀ {n : ℕ} (W : Body.{u} (n+1)), CompactSpace W.X →
  ∀ (B : Manifold n .euclidean (boundary W.smooth)), IsNaturalBoundary W.smooth B →
  ∀ J : Collar B W Subtype.val,
  ∃ (Y : Body.{u} (n+1)) (l r : W.X → Y.X)
    (s : boundary W.smooth × Ioo (-J.width) J.width → Y.X),
    IsClosedManifold Y.smooth ∧ IsQuotientMap (Sum.elim l r) ∧
    (∀ x y, l x = r y ↔ x = y ∧ x ∈ boundary W.smooth) ∧
    IsSmoothEmbedding W.smooth Y.smooth l ∧ IsSmoothEmbedding W.smooth Y.smooth r ∧
    openProduct (pair (charts B) (ambient Subtype.val)) (charts Y.smooth) s ∧
    (∀ z : boundary W.smooth × Ioo (-J.width) J.width, ∀ (hz : z.2.val ≤ 0), s z =
      l (J.j (z.1, ⟨-z.2.val, neg_nonneg.mpr hz, by simpa using neg_lt_neg z.2.property.1⟩))) ∧
    (∀ z : boundary W.smooth × Ioo (-J.width) J.width, ∀ (hz : 0 ≤ z.2.val), s z = r (J.j (z.1, ⟨z.2.val,hz,z.2.property.2⟩))) ∧
    Restricts W.smooth Y.smooth l ∧ Restricts W.smooth Y.smooth r

/-- Use a closed subcollar with time rescaled by r. The first factor of
the splitting has identity matrix in the product tangent charts below.
The second is exactly the differential of the subcollar (Restricts).
Time one in the product tangent fiber therefore gives r times the
original collar velocity. -/
def splitType : Prop := ∀ {n : ℕ} {X : Type u} [TopologicalSpace X]
    (B : Manifold n .euclidean X) (W : Body.{u} (n+1)) (i : X → W.X)
    (J : Collar B W i),
  ∃ (r : ℝ) (g : unitInterval → Ico (0 : ℝ) J.width)
    (S : Manifold (n+1) .halfSpace (X × unitInterval)),
    0 < r ∧ (∀ t, (g t).val = r * t.val) ∧
    let f := fun p : X × unitInterval => J.j (p.1,g p.2)
    let z := fun x : X => (x,(0 : unitInterval))
    IsSmooth B S z ∧ IsSmooth S W.smooth f ∧
    ∃ L, SmoothDifferential S W.smooth f L ∧
    ∃ P : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace S (z x),
      (∀ x, IsDifferential B S z x ((P x).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
      (∃ (e : f ∘ z = i) (D : ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth (i x)),
        D = e ▸ (show ∀ x, (TangentSpace B x × ℝ) ≃ₗ[ℝ] TangentSpace W.smooth ((f ∘ z) x)
          from fun x => (P x).trans (L (z x))) ∧
        ∀ x, IsDifferential B W.smooth i x ((D x).toLinearMap.comp (LinearMap.inl ℝ _ _))) ∧
      ∀ c ∈ B.smoothStructure.val, ∃ d ∈ S.smoothStructure.val,
        (∀ p : X × unitInterval, p.1 ∈ c.source → p.2.val < 1 → p ∈ d.source) ∧
        (∀ p ∈ d.source, (∀ j : Fin n, (d p).val j.castSucc = (c p.1).val j) ∧
          (d p).val (Fin.last n) = p.2.val) ∧
        ∀ x ∈ c.source, ∀ E F, IsChartCoordinates B x c E →
          IsChartCoordinates S (z x) d F → ∀ v t,
          (∀ j : Fin n, F (P x (v,t)) j.castSucc = E v j) ∧
          F (P x (v,t)) (Fin.last n) = t

end JointTopology.DoubleTangent
