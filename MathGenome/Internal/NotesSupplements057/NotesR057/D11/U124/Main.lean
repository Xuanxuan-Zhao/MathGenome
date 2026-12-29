import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U124.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

open MeasureTheory
open scoped ENNReal
open Specs.D11.Ch10.QuotientConstruction
open D11.Ch10.QuotientConstruction D11.Ch10.FiniteMeasureInclusion

noncomputable section
namespace NotesR057.D11.U124

local notation "δ" => Measure.dirac ()

variable (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- R057-D11-124. Evaluation descends because the point has full mass. -/
private def evaluate (p : ℝ≥0∞) : QuotientLp (𝕜 := 𝕜) δ p → 𝕜 :=
  Quotient.lift (fun f : Raw (𝕜 := 𝕜) δ p => f.val ()) (by
    intro f g h
    have he := (nullRelation_iff_native δ p f g).mp h
    change ∀ᵐ x ∂δ, f.val x = g.val x at he
    rw [ae_dirac_eq] at he
    exact he)

/-- R057-D11-124. The norm calculation includes the essential supremum. -/
private def scalarEquiv (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    QuotientLp (𝕜 := 𝕜) δ p ≃ₗᵢ[𝕜] 𝕜 where
  toFun := evaluate 𝕜 p
  invFun c := classOf (μ := δ) (p := p) ⟨fun _ => c, measurable_const, memLp_const c⟩
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f => rfl
  right_inv := fun _ => rfl
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ f =>
      induction y using Quotient.inductionOn with
      | _ g =>
        change evaluate 𝕜 p (classOf f + classOf g) = _
        rw [← classOf_add]
        rfl
  map_smul' := by
    intro c x
    induction x using Quotient.inductionOn with
    | _ f =>
      change evaluate 𝕜 p (c • classOf f) = _
      rw [← classOf_smul]
      rfl
  norm_map' := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f =>
      change ‖f.val ()‖ = ‖classOf f‖
      rw [norm_classOf, D11.Ch10.QuotientConstruction.sourceNorm_bridge δ p hp.out f,
        eLpNorm_dirac _ _ (zero_lt_one.trans_le hp.out).ne', toReal_enorm]

/-- R057-D11-124. Lowering the exponent preserves the scalar coordinate. -/
theorem onePoint : Specs.NotesR057.D11.U124.onePoint := by
  intro K _ _ _
  refine ⟨scalarEquiv K, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro p q hp hpq
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hp.trans hpq.le⟩
  let i := inclusion (𝕜 := K) δ p q (measure_lt_top _ _) hpq.le
  have h (x) : scalarEquiv K p (i x) = scalarEquiv K q x := by
    induction x using Quotient.inductionOn with
    | _ f => rfl
  refine ⟨h, ?_, ?_⟩
  · intro y
    refine ⟨(scalarEquiv K q).symm (scalarEquiv K p y), (scalarEquiv K p).injective ?_⟩
    exact (h _).trans ((scalarEquiv K q).apply_symm_apply _)
  · intro x y
    change edist (i x) (i y) = edist x y
    rw [← (scalarEquiv K p).isometry.edist_eq (i x) (i y), h, h,
      (scalarEquiv K q).isometry.edist_eq]

end NotesR057.D11.U124
