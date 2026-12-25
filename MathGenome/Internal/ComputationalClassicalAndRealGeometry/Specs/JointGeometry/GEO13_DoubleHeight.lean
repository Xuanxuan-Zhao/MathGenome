import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine

namespace Specs.JointGeometry.GEO13_DoubleHeight

open Set
open _root_.JointGeometry.Smooth
open _root_.SmoothManifolds.ModelData (Euclidean)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.MapClassData (IsImmersionAt IsRegularValue)
open _root_.SmoothManifolds.MapData (ManifoldSmoothAt)
open _root_.SmoothManifolds.CollarData (SmoothCollar)
open Specs.Geo06.CollarDouble

universe u

/-- The two boundary pieces of the bordism are the false and true fibers of
`onP`. On the true fiber `p` identifies the boundary piece with the given
embedded algebraic locus. Values of `p` on the false fiber are immaterial. -/
def doubleHeightType : Prop :=
  ∀ {d q : ℕ} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold (d + 1) .halfSpace W)
    (B : Manifold d .euclidean (boundary S)), HasInducedBoundaryCharts (d + 1) S B →
    ∀ (P : Set (Euclidean q)),
    IsCompact P →
    _root_.Specs.JointGeometry.RealAffine.isAlgebraic P →
    _root_.Specs.JointGeometry.RealAffine.isNonsingular P →
    ∀ (E : Manifold q .euclidean (Euclidean q)), euclideanChart q ∈ E.smoothStructure.val →
    ∀ (onP : boundary S → Bool), Continuous onP →
    ∀ (p : boundary S → Euclidean q),
      p '' {b | onP b = true} = P →
      InjOn p {b | onP b = true} →
      (∀ b, onP b = true →
        ManifoldSmoothAt B.smoothStructure.val E.smoothStructure.val p b ∧
        IsImmersionAt B E p b) →
    ∃ (r k : ℕ)
      (c : SmoothCollar S) (j : SignedCollar c)
      (D : Manifold (d + 1) .euclidean (Double S))
      (T : Manifold (q + r + k + 1) .euclidean (Euclidean (q + r + k + 1)))
      (L : Manifold 1 .euclidean (Euclidean 1))
      (F : Double S → Euclidean (q + r + k + 1))
      (e : boundary S → Euclidean (q + r)) (ε : ℝ),
      d + 1 < q + r + k + 1 ∧
      IsClosedManifold D ∧ IsDoubleAtlas j D ∧
      euclideanChart (q + r + k + 1) ∈ T.smoothStructure.val ∧
      euclideanChart 1 ∈ L.smoothStructure.val ∧
      IsSmoothEmbedding D T F ∧
      0 < ε ∧ ε < 1 ∧
      (∀ x, F x (Fin.last (q + r + k)) = 0 ↔ x ∈ seam S) ∧
      (∀ w ∉ boundary S, 0 < F (copy S true w) (Fin.last (q + r + k))) ∧
      (∀ w ∉ boundary S, F (copy S false w) (Fin.last (q + r + k)) < 0) ∧
      IsRegularValue D L (fun x _ => F x (Fin.last (q + r + k))) 0 ∧
      (∀ b, onP b = true → e b = Fin.append (p b) (0 : Euclidean r)) ∧
      ∀ b t, |t.val| < ε →
        F (j.toHomeomorph (b, t)).val =
          Fin.snoc (Fin.append (e b) (0 : Euclidean k)) t.val

end Specs.JointGeometry.GEO13_DoubleHeight
