import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialAxisInclusion
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.AttachedCellPresentations
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.HomotopicAttachments

/-! Presentations of the fundamental group with its oriented geometric generators. -/

noncomputable section

open CategoryTheory Opposite Set
open scoped Simplicial Topology unitInterval

universe u v

namespace KTheoryFoundations.EdgePresentationSpec

open TopologyModelSpec P202.Cellular

/-- The endpoints of an arrow in the underlying directed multigraph. -/
def nerveEndpoints (D : Type u) [Category.{v} D] :
    EdgeEndpoints D (Σ a b : D, a ⟶ b) :=
  ⟨Sigma.fst, fun e ↦ e.2.1⟩

/-- A composable pair imposes the relation that the composite is the product
with the later arrow on the left, as in the source's multiplication convention. -/
def nerveRelators (D : Type u) [Category.{v} D] (T : Set (Σ a b : D, a ⟶ b)) :
    Set (FreeGroup (Σ a b : D, a ⟶ b)) :=
  FreeGroup.of '' T ∪
  Set.range (fun a : D ↦ FreeGroup.of (⟨a, a, 𝟙 a⟩ : Σ a b : D, a ⟶ b)) ∪
  {w | ∃ (a b c : D) (f : a ⟶ b) (g : b ⟶ c),
      w = FreeGroup.of ⟨b, c, g⟩ * FreeGroup.of ⟨a, b, f⟩ *
        (FreeGroup.of ⟨a, c, f ≫ g⟩)⁻¹}

/-- For a spanning tree, the comparison sends an arrow to its positively
oriented realized edge, with travel to and from the root in the tree. -/
def nerveEdgePresentation : Prop :=
  ∀ (D : Type u) [Category.{v} D] (r : D) (T : Set (Σ a b : D, a ⟶ b)),
    (nerveEndpoints D).IsSpanningTree T →
    ∃ (p : ∀ a : D, Path (classifyingVertex r) (classifyingVertex a))
      (e : PresentedGroup (nerveRelators D T) ≃*
        FundamentalGroup (classifyingSpace.obj (Cat.of D)) (classifyingVertex r)),
      (∀ a t, p a t ∈ Set.range (classifyingVertex (D := D)) ∪
        ⋃ f : T, Set.range (edgePathMap (nerve.edgeMk f.val.2.2))) ∧
      ∀ (a b : D) (f : a ⟶ b),
        ∃ q : Path (classifyingVertex a) (classifyingVertex b),
          (∀ t : I, q t = edgePathMap (nerve.edgeMk f) (ULift.up t)) ∧
          e (PresentedGroup.of ⟨a, b, f⟩) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (((p a).trans q).trans (p b).symm))

export BisimplicialAxisSpec (BiSimplex horizontalFace verticalFace BiEdge biEndpoints
  horizontalDegeneracy verticalDegeneracy biDiagonalEdge biRelators)

/-- Presentation by the total two-skeleton, on the adopted diagonal realization. -/
def bisimplicialEdgePresentation : Prop :=
  ∀ (X : BisimplicialSet.{u}) (r : BiSimplex X 0 0) (T : Set (BiEdge X)),
    (biEndpoints X).IsSpanningTree T →
    let V : BiSimplex X 0 0 → (bisimplicialRealization.obj X) :=
      fun a ↦ vertex (X := bisimplicialDiagonal.obj X) a
    ∃ (p : ∀ a, Path (V r) (V a))
      (e : PresentedGroup (biRelators X T) ≃*
        FundamentalGroup (bisimplicialRealization.obj X) (V r)),
      (∀ a t, p a t ∈ Set.range V ∪
        ⋃ f : T, Set.range (edgePathMap (SSet.Edge.mk' (biDiagonalEdge X f.val)))) ∧
      ∀ a : BiEdge X,
        ∃ q : Path (V ((biEndpoints X).source a)) (V ((biEndpoints X).target a)),
          (∀ t : I, q t = edgePathMap (SSet.Edge.mk' (biDiagonalEdge X a)) (ULift.up t)) ∧
          e (PresentedGroup.of a) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (((p ((biEndpoints X).source a)).trans q).trans
              (p ((biEndpoints X).target a)).symm))

open P202Specs.Topology P202.Attachments

/-- Adjunction of an arbitrary family of disks. The relators are the images
of the attaching spheres, transported to the chosen basepoint. -/
def attachedDiskFamily : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {J : Type v}
    (n : J → ℕ) (_hn : ∀ j, 2 ≤ n j) (a : ∀ j, C(Sphere (n j), X)) (x : X)
    (z : ∀ j, Sphere (n j)) (d : ∀ j, Path x (a j (z j))),
    ∃ e : Pi1 X x ⧸ Subgroup.normalClosure
        (⋃ j, Set.range (DiskAttachment.attachingHom (a j) (z j) (d j))) ≃*
        Pi1 (Attached n a) (P202.Attachments.inclusion n a x),
      ∀ g : Pi1 X x, e (QuotientGroup.mk g) =
        (PointedMap.mk (P202.Attachments.inclusion n a) rfl).induced g

/-- For two-cells, one based turn around each boundary circle is the relator.
The sphere coordinate may be chosen in either orientation. -/
def attachedTwoCellFamily : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {J : Type v}
    (a : J → C(Sphere 2, X)) (x : X) (z : Sphere 2)
    (d : ∀ j, Path x (a j z))
    (η : Pi1 (Sphere 2) z ≃* Multiplicative ℤ),
    let n : J → ℕ := fun _ ↦ 2
    ∃ e : Pi1 X x ⧸ Subgroup.normalClosure
        (Set.range (fun j ↦ DiskAttachment.attachingHom (a j) z (d j)
          (η.symm (Multiplicative.ofAdd 1)))) ≃*
        Pi1 (Attached n a) (P202.Attachments.inclusion n a x),
      ∀ g : Pi1 X x, e (QuotientGroup.mk g) =
        (PointedMap.mk (P202.Attachments.inclusion n a) rfl).induced g

/-- The unit-speed positive turn in the boundary of the Euclidean two-disk. -/
def twoDiskBoundaryPoint (t : ℝ) : Sphere 2 :=
  ⟨(SurfacePolygon.boundaryPoint t).val, by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖Complex.orthonormalBasisOneI.repr
      (P202Specs.Topology.BasicFundamentalGroups.circleCover t : ℂ)‖ = 1
    rw [Complex.orthonormalBasisOneI.repr.norm_map]
    exact Circle.norm_coe _⟩

/-- Prescribed based loops give actual disk attaching maps, with the
inclusion inducing the quotient by the normal closure of their classes. -/
def attachedBasedLoopFamily : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {J : Type v}
    (x : X) (p : J → Path x x),
    let n : J → ℕ := fun _ ↦ 2
    ∃ a : J → C(Sphere 2, X),
      (∀ j (t : I), a j (twoDiskBoundaryPoint t) = p j t) ∧
      ∃ e : Pi1 X x ⧸ Subgroup.normalClosure (Set.range fun j ↦ loopClass (p j)) ≃*
          Pi1 (Attached n a) (P202.Attachments.inclusion n a x),
        ∀ g : Pi1 X x, e (QuotientGroup.mk g) =
          (PointedMap.mk (P202.Attachments.inclusion n a) rfl).induced g

/-- Attaching any family of higher cells preserves the fundamental group
via the actual inclusion of the old space. -/
def attachedHigherCellFamily : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {J : Type v}
    (n : J → ℕ) (_hn : ∀ j, 3 ≤ n j) (a : ∀ j, C(Sphere (n j), X)) (x : X),
    ∃ e : Pi1 X x ≃* Pi1 (Attached n a) (P202.Attachments.inclusion n a x),
      ∀ g, e g = (PointedMap.mk (P202.Attachments.inclusion n a) rfl).induced g

/-- Higher skeleta introduce no relations or generators, including when
there are arbitrarily many cells or no bound on their dimensions. -/
def twoSkeletonFundamentalGroup : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (x : skeletonLT X 3),
    ∃ e : Pi1 (skeletonLT X 3) x ≃* Pi1 X x.val,
      ∀ g, e g = (PointedMap.mk
        (⟨Subtype.val, continuous_subtype_val⟩ : C(skeletonLT X 3, X)) rfl).induced g

end KTheoryFoundations.EdgePresentationSpec
