import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse

namespace JointGeometry.PTCollapse.NeatEnds.Specs

open JointGeometry.PTCollapse.Specs JointGeometry.Smooth
open _root_.Specs.JointGeometry.GEO13_Bordism (HasBordism onePiece)
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.MapData (ManifoldSmoothAt)
open SmoothManifolds.CollarData (SmoothCollar CollarTime)
open Set Topology

/-- A smooth parametrization of a clopen boundary piece, with smooth inverse
on that piece. The inverse condition is pointwise, so it applies to empty ends. -/
def IsSmoothEnd {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold d .euclidean X) (B : Manifold d .euclidean Y) (p : X → Y) : Prop :=
  ∃ hp : IsOpenEmbedding p,
    IsClosed (range p) ∧ IsSmoothMap A B p ∧
    ∀ x : X, letI : Nonempty X := ⟨x⟩
      ManifoldSmoothAt B.smoothStructure.val A.smoothStructure.val
        (hp.toOpenPartialHomeomorph p).symm (p x)

/-- Prescribed embedded ends extend to a neat slab embedding after adding
zero horizontal coordinates. Each end has the specified product collar. -/
def neatBordismOfEmbeddedEndsType : Prop :=
  ∀ {d n : ℕ} (E F : Embedded d n),
    HasBordism d (onePiece E.manifold) (onePiece F.manifold) →
    ∃ (W : Type) (t : TopologicalSpace W) (a : ModelKind)
      (S : @Manifold (d + 1) a W t),
      letI : TopologicalSpace W := t
      CompactSpace W ∧
      ∃ (B : Manifold d .euclidean (boundary S))
        (H : E.carrier ⊕ F.carrier ≃ₜ boundary S)
        (k : ℕ) (T : Manifold (d + n + k + 1) .euclidean (Euclidean (d + n + k + 1)))
        (c : SmoothCollar S) (ε : ℝ) (j : W → Euclidean (d + n + k + 1)),
        HasInducedBoundaryCharts (d + 1) S B ∧
        euclideanChart (d + n + k + 1) ∈ T.smoothStructure.val ∧ IsSmoothEmbedding S T j ∧
        0 < ε ∧ ε < 1 ∧
        (∀ p, j p (Fin.last (d + n + k)) ∈ Icc (0 : ℝ) 1) ∧
        (∀ p, j p (Fin.last (d + n + k)) = 0 ↔ ∃ x, (H (.inl x)).val = p) ∧
        (∀ p, j p (Fin.last (d + n + k)) = 1 ↔ ∃ x, (H (.inr x)).val = p) ∧
        (∀ (x : E.carrier) (u : CollarTime), u.val < ε →
          j (c.toHomeomorph (H (.inl x), u)).val =
            Fin.snoc (Fin.append x.val (0 : Euclidean k)) u.val) ∧
        (∀ (x : F.carrier) (u : CollarTime), u.val < ε →
          j (c.toHomeomorph (H (.inr x), u)).val =
            Fin.snoc (Fin.append x.val (0 : Euclidean k)) (1 - u.val)) ∧
        IsSmoothEnd E.manifold B (H ∘ Sum.inl) ∧
        IsSmoothEnd F.manifold B (H ∘ Sum.inr)

end JointGeometry.PTCollapse.NeatEnds.Specs
