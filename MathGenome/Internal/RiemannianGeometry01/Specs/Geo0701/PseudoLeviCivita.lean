import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoKoszul

/-! The Levi–Civita connection and its Koszul formula for arbitrary signature. -/

namespace Geo0701.PseudoLeviCivita.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita ofRiemannian sharp)
open Geo0701.PseudoKoszul.Specs (koszulRHS)

universe u

/-- There is a unique torsion-free metric connection on the actual tangent bundle. -/
def exists_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S),
    ∃! C : Connection (tangentBundle S), IsLeviCivita g C

/-- Every torsion-free metric connection satisfies the lowered Koszul formula. -/
def koszul_formulaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X Y Z : Field S) (p : M),
      2 * g.form p ((C.cov X Y).val p) (Z.val p) = koszulRHS g X Y Z p

/-- The covariant derivative is obtained by raising the Koszul covector. -/
def cov_eq_sharpType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X Y : Field S) (ω : Section (cotangentBundle S)),
      (∀ (Z : Field S) (p : M), ω.val p (Z.val p) =
        (1 / 2 : ℝ) * koszulRHS g X Y Z p) →
      ∀ p, (C.cov X Y).val p = sharp g p (ω.val p)

/-- For positive metrics the Levi–Civita predicate agrees with P202's, and the
lowered curvature uses the same tensor with the last two slots exchanged. -/
def positive_specializationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    (IsLeviCivita (ofRiemannian g) C ↔ P202.LeviCivitaData.IsLeviCivita g C) ∧
    ∀ (p : M) (x y z t : TangentSpace S p),
      Geo0701.PseudoMetricData.Specs.curvatureForm (ofRiemannian g) C p ![x, y, z, t] =
        P202.CurvatureData.curvatureForm g
          (P202.Geometry.CurvatureAlgebra.curvatureTensor C) p x y t z

end Geo0701.PseudoLeviCivita.Specs
