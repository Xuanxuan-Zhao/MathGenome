import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Embedding

namespace Specs.JointGeometry.GEO13_RelativeEmbedding

open _root_.JointGeometry.Smooth
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData (Euclidean)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.CollarData (SmoothCollar CollarTime)

universe u

/-- The given boundary map occupies the first coordinates, the added horizontal
coordinates vanish on the product collar, and the last coordinate is height. -/
def neatEmbeddingType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold n a W) (B : Manifold (n - 1) .euclidean (boundary S))
    (_hB : HasInducedBoundaryCharts n S B)
    (E : Manifold q .euclidean (Euclidean q)) (_hE : euclideanChart q ∈ E.smoothStructure.val)
    (e : boundary S → Euclidean q), IsSmoothEmbedding B E e →
    ∃ (k : ℕ) (T : Manifold (q + k + 1) .euclidean (Euclidean (q + k + 1)))
      (c : SmoothCollar S) (ε : ℝ) (j : W → Euclidean (q + k + 1)),
      euclideanChart (q + k + 1) ∈ T.smoothStructure.val ∧
      IsSmoothEmbedding S T j ∧ 0 < ε ∧ ε < 1 ∧
      (∀ p, 0 ≤ j p (Fin.last (q + k))) ∧
      (∀ p, j p (Fin.last (q + k)) = 0 ↔ p ∈ boundary S) ∧
      ∀ (b : boundary S) (t : CollarTime), t.val < ε →
        j (c.toHomeomorph (b, t)).val =
          Fin.snoc (Fin.append (e b) (0 : Euclidean k)) t.val

/-- The two clopen parts of the boundary occur at heights zero and one.
The incoming and outgoing boundary maps may have overlapping images in the
original horizontal space. In this case the prescribed map on the full
boundary need only be a smooth immersion and injective on each part. -/
def bordismEmbeddingType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold n a W) (B : Manifold (n - 1) .euclidean (boundary S))
    (_hB : HasInducedBoundaryCharts n S B)
    (E : Manifold q .euclidean (Euclidean q)) (_hE : euclideanChart q ∈ E.smoothStructure.val)
    (e : boundary S → Euclidean q) (side : boundary S → Bool),
    IsSmoothMap B E e → _root_.SmoothManifolds.MapClassData.IsImmersion B E e →
    Continuous side → (∀ x y, side x = side y → e x = e y → x = y) →
    ∃ (k : ℕ) (T : Manifold (q + k + 1) .euclidean (Euclidean (q + k + 1)))
      (c : SmoothCollar S) (ε : ℝ) (j : W → Euclidean (q + k + 1)),
      euclideanChart (q + k + 1) ∈ T.smoothStructure.val ∧
      IsSmoothEmbedding S T j ∧ 0 < ε ∧ ε < 1 ∧
      (∀ p, j p (Fin.last (q + k)) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, j p (Fin.last (q + k)) = 0 ↔ ∃ b : boundary S, b.val = p ∧ side b = false) ∧
      (∀ p, j p (Fin.last (q + k)) = 1 ↔ ∃ b : boundary S, b.val = p ∧ side b = true) ∧
      ∀ (b : boundary S) (t : CollarTime), t.val < ε →
        j (c.toHomeomorph (b, t)).val =
          Fin.snoc (Fin.append (e b) (0 : Euclidean k))
            (if side b then 1 - t.val else t.val)

end Specs.JointGeometry.GEO13_RelativeEmbedding
