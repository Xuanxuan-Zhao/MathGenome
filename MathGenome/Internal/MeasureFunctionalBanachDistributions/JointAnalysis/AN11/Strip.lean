import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Strip
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RealCouple

noncomputable section
open scoped ENNReal
namespace JointAnalysis.AN11.RealCouple

abbrev methodStripSum := @StripSum
abbrev methodSumValue := @sumValue
abbrev methodStrip := @Strip
abbrev methodBoundaryNorm := @boundaryNorm
abbrev methodComplexSpace := @complexSpace
abbrev methodComplexNorm := @complexNorm

variable {V X₀ X₁ : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁)

theorem sumValue_injective : Function.Injective C.sumValue :=
  Subtype.val_injective.comp C.sumMap.quotKerEquivRange.injective

@[simp] theorem sumValue_mk (p : WithLp 1 (X₀ × X₁)) :
    C.sumValue (Submodule.Quotient.mk p) = C.left p.fst + C.right p.snd :=
  C.sumMap.quotKerEquivRange_apply_mk p

theorem range_sumValue : LinearMap.range C.sumValue = C.sumSpace := by
  ext x
  rw [mem_sumSpace_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl, _⟩ := Submodule.Quotient.norm_mk_lt q zero_lt_one
    exact ⟨p.fst, p.snd, (C.sumValue_mk p).symm⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, C.sumValue_mk (WithLp.toLp 1 (a,b))⟩

theorem stripSum_complete [CompleteSpace X₀] [CompleteSpace X₁] :
    CompleteSpace C.StripSum := inferInstance

omit [NormedSpace ℂ X₀] [NormedSpace ℂ X₁] in
private theorem cost_one (p : WithLp 1 (X₀ × X₁)) :
    ‖p.fst‖ₑ + ENNReal.ofReal 1 * ‖p.snd‖ₑ = ENNReal.ofReal ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L1, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  simp

theorem methodSumK (x : C.StripSum) : ‖x‖ₑ = C.K 1 (C.sumValue x) := by
  rw [← ofReal_norm]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨a,b,h,rfl⟩
    let p := WithLp.toLp 1 (a,b)
    have hp : (Submodule.Quotient.mk p : C.StripSum) = x :=
      C.sumValue_injective ((C.sumValue_mk p).trans h)
    refine le_trans ?_ (cost_one p).ge
    apply ENNReal.ofReal_le_ofReal
    exact hp ▸ Submodule.Quotient.norm_mk_le (LinearMap.ker C.sumMap) p
  · have hf : C.K 1 (C.sumValue x) ≠ ∞ :=
      ((C.K_lt_top_iff _ _).2 (by rw [← C.range_sumValue]; exact ⟨x,rfl⟩)).ne
    apply (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (norm_nonneg _)]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨p, hp, hlt⟩ := Submodule.Quotient.norm_mk_lt x hε
    have h := (C.K_le_cost 1 p.fst p.snd).trans_eq (cost_one p)
    rw [← C.sumValue_mk, hp] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal (norm_nonneg _)).le.trans hlt.le)

theorem trace₀_le_boundaryNorm (F : C.Strip) (t : ℝ) :
    ‖F.trace₀ t‖ ≤ C.boundaryNorm F :=
  le_max_of_le_left (le_ciSup F.bounded₀ t)

theorem trace₁_le_boundaryNorm (F : C.Strip) (t : ℝ) :
    ‖F.trace₁ t‖ ≤ C.boundaryNorm F :=
  le_max_of_le_right (le_ciSup F.bounded₁ t)

theorem boundaryNorm_nonneg (F : C.Strip) : 0 ≤ C.boundaryNorm F :=
  (norm_nonneg _).trans (C.trace₀_le_boundaryNorm F 0)

theorem complexNorm_le {θ : ℝ} (x : C.complexSpace θ) (F : C.Strip)
    (h : C.sumValue (F.map θ) = x.val) : C.complexNorm θ x ≤ C.boundaryNorm F := by
  unfold complexNorm
  refine csInf_le ?_ ⟨F,h,rfl⟩
  use 0
  rintro _ ⟨G,_,rfl⟩
  exact C.boundaryNorm_nonneg G

theorem le_complexNorm {θ : ℝ} (x : C.complexSpace θ) {a : ℝ}
    (h : ∀ F : C.Strip, C.sumValue (F.map θ) = x.val → a ≤ C.boundaryNorm F) :
    a ≤ C.complexNorm θ x := by
  obtain ⟨F,hF⟩ := x.property.2
  unfold complexNorm
  refine le_csInf ⟨C.boundaryNorm F, F,hF,rfl⟩ ?_
  rintro _ ⟨G,hG,rfl⟩
  exact h G hG

end JointAnalysis.AN11.RealCouple
