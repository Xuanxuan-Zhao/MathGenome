import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData

/-! The Koszul covector of a smooth nondegenerate metric of arbitrary signature. -/

namespace Geo0701.PseudoKoszul.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.TorsionMetricData
open Geo0701.PseudoMetricData.Specs (PseudoMetric)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The six terms in the lowered Koszul formula, before multiplication by (1/2). -/
noncomputable def koszulRHS (g : PseudoMetric S) (X Y Z : Field S) (p : M) : ℝ :=
  scalarDerivative S (fun q => g.form q (Y.val q) (Z.val q)) p (X.val p) +
  scalarDerivative S (fun q => g.form q (Z.val q) (X.val q)) p (Y.val p) -
  scalarDerivative S (fun q => g.form q (X.val q) (Y.val q)) p (Z.val p) -
  g.form p (X.val p) ((bracket Y Z).val p) +
  g.form p (Y.val p) ((bracket Z X).val p) +
  g.form p (Z.val p) ((bracket X Y).val p)

/-- Real bilinearity is carried by the two linear-map slots. The two
smooth-function rules are stated in the actual cotangent fibers. -/
def exists_koszulCovectorType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S),
    ∃ β : Field S →ₗ[ℝ] Field S →ₗ[ℝ] Section (cotangentBundle S),
      (∀ X Y Z p, (β X Y).val p (Z.val p) = (1 / 2 : ℝ) * koszulRHS g X Y Z p) ∧
      (∀ (f : GlobalSmooth S) X Y, β (mulSection f X) Y = mulSection f (β X Y)) ∧
      (∀ (f : GlobalSmooth S) X Y p, (β X (mulSection f Y)).val p =
        f.val p • (β X Y).val p + (act S X f).val p • g.form p (Y.val p)) ∧
      (∀ X Y (ω : Section (cotangentBundle S)),
        (∀ Z p, ω.val p (Z.val p) = (1 / 2 : ℝ) * koszulRHS g X Y Z p) → ω = β X Y)

end Geo0701.PseudoKoszul.Specs
