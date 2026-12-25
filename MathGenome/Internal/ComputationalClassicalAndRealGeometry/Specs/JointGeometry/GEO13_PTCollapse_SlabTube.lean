import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_Closed

/-! Normal addition for a compact, neatly embedded bordism in the unit slab. -/

namespace JointGeometry.PTCollapse.SlabTube.Specs

open JointGeometry.PTCollapse.Specs JointGeometry.Smooth JointGeometry.UniversalBundle
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.CollarData (SmoothCollar CollarTime)
open Set
open scoped unitInterval

/-- Prescribed collared end embeddings with the extra horizontal coordinates
set to zero. The last ambient coordinate is the slab coordinate. -/
structure NeatSlab {d n : ℕ} (E F : Embedded d n) {W : Type} [TopologicalSpace W]
    {a : ModelKind} (S : Manifold (d + 1) a W) (k : ℕ) where
  boundaryAtlas : Manifold d .euclidean (boundary S)
  induced : HasInducedBoundaryCharts (d + 1) S boundaryAtlas
  ends : E.carrier ⊕ F.carrier ≃ₜ boundary S
  leftSmooth : IsSmoothMap E.manifold boundaryAtlas (ends ∘ Sum.inl)
  rightSmooth : IsSmoothMap F.manifold boundaryAtlas (ends ∘ Sum.inr)
  ambient : Manifold (d + n + k + 1) .euclidean (Euclidean (d + n + k + 1))
  standard : euclideanChart (d + n + k + 1) ∈ ambient.smoothStructure.val
  embedding : W → Euclidean (d + n + k + 1)
  smoothEmbedding : IsSmoothEmbedding S ambient embedding
  collar : SmoothCollar S
  width : ℝ
  width_pos : 0 < width
  width_lt : width < 1
  height_mem : ∀ p, embedding p (Fin.last (d + n + k)) ∈ Icc (0 : ℝ) 1
  height_zero : ∀ p, embedding p (Fin.last (d + n + k)) = 0 ↔
    ∃ x, (ends (.inl x)).val = p
  height_one : ∀ p, embedding p (Fin.last (d + n + k)) = 1 ↔
    ∃ x, (ends (.inr x)).val = p
  left_product : ∀ (x : E.carrier) (u : CollarTime), u.val < width →
    embedding (collar.toHomeomorph (ends (.inl x), u)).val =
      Fin.snoc (Fin.append x.val (0 : Euclidean k)) u.val
  right_product : ∀ (x : F.carrier) (u : CollarTime), u.val < width →
    embedding (collar.toHomeomorph (ends (.inr x), u)).val =
      Fin.snoc (Fin.append x.val (0 : Euclidean k)) (1 - u.val)

noncomputable abbrev NormalTotal {m q : ℕ} {W : Type} [TopologicalSpace W]
    {a : ModelKind} (S : Manifold m a W) (j : W → Euclidean q) :=
  {p : W × Euclidean q // p.2 ∈ normalFiber S j p.1}

/-- An open slab tube of radius `r`. Its closed subdisks of strictly smaller
radius have the same end formulas. -/
def neat_normal_diskType : Prop :=
  ∀ {d n k : ℕ} {E F : Embedded d n} {W : Type} [TopologicalSpace W] [CompactSpace W]
    {a : ModelKind} {S : Manifold (d + 1) a W} (J : NeatSlab E F S k),
    ∃ G : C(W, Grassmannian (n + k) (d + n + k + 1)),
      (∀ p, plane (G p) = normalFiber S J.embedding p) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < J.width ∧
        (∀ (x : E.carrier) (u : CollarTime), u.val < δ →
          ∀ v : Euclidean (d + n + k + 1),
            let p := (J.collar.toHomeomorph (J.ends (.inl x), u)).val
            v ∈ normalFiber S J.embedding p ↔
              ∃ (w : Euclidean (d + n)) (b : Euclidean k),
                w ∈ normalFiber E.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w b) 0) ∧
        (∀ (x : F.carrier) (u : CollarTime), u.val < δ →
          ∀ v : Euclidean (d + n + k + 1),
            let p := (J.collar.toHomeomorph (J.ends (.inr x), u)).val
            v ∈ normalFiber S J.embedding p ↔
              ∃ (w : Euclidean (d + n)) (b : Euclidean k),
                w ∈ normalFiber F.manifold Subtype.val x ∧ v = Fin.snoc (Fin.append w b) 0) ∧
        ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ r < R ∧
          let D := {z : NormalTotal S J.embedding | squaredLength z.val.2 < r ^ 2}
          let add := fun z : D => J.embedding z.val.val.1 + z.val.val.2
          ∃ h : ∀ z : D, add z (Fin.last (d + n + k)) ∈ Icc (0 : ℝ) 1,
            Topology.IsOpenEmbedding (fun z : D =>
              ((⟨add z (Fin.last (d + n + k)), h z⟩ : I),
               Fin.init (add z))) ∧
            ∀ z : D, ∀ t ∈ ({0, 1} : Set ℝ),
              add z (Fin.last (d + n + k)) = t ↔
                J.embedding z.val.val.1 (Fin.last (d + n + k)) = t

end JointGeometry.PTCollapse.SlabTube.Specs
