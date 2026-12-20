import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitCircle
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false

namespace Geo0702.Spin.UnitCircle

open Set Function
open _root_.SmoothManifolds.ModelData
open _root_.Specs.Geo0702.Spin.UnitCircle
open scoped Manifold ContDiff

noncomputable section

def circleAtlas : CircleAtlasType := circleAtlasValue

def unitExp : UnitExpType := unitExpValue

theorem unitExp_formula : UnitExpFormula := by
  intro t
  simp [unitExpValue, Circle.coe_exp]

theorem unitExp_add : UnitExpAdd := by
  intro x y
  simp only [unitExpValue, mul_add, Circle.exp_add]

private theorem twoPi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt Real.two_pi_pos

private def angularScale : ℝ ≃ₜ ℝ :=
  Homeomorph.mulLeft₀ (2 * Real.pi) twoPi_ne_zero

theorem unitExp_covering : UnitExpCovering := by
  exact Circle.isCoveringMap_exp.comp_homeomorph angularScale

theorem unitExp_kernel : UnitExpKernel := by
  intro t
  change Circle.exp (2 * Real.pi * t) = 1 ↔ _
  rw [Circle.exp_eq_one]
  apply exists_congr
  intro k
  rw [mul_comm (k : ℝ), mul_right_inj' twoPi_ne_zero]

theorem unitExp_smooth : UnitExpSmooth :=
  contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t))

theorem smooth_mul : SmoothMul := contMDiff_mul (𝓡 1) ∞

theorem smooth_inv : SmoothInv := contMDiff_inv (𝓡 1) ∞

private theorem smooth_circle_coe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  let := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) := contMDiff_coe_sphere
  exact h

theorem smooth_complexAction : SmoothComplexAction := by
  unfold SmoothComplexAction
  have hmul : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun z : ℂ × ℂ => z.1 * z.2) := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
  simpa only [Circle.smul_def, smul_eq_mul, Function.comp_def] using
    hmul.comp ((smooth_circle_coe.comp (contMDiff_fst :
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ (Prod.fst : Circle × ℂ → Circle))).prodMk
      contMDiff_snd)

private abbrev EuclideanLine := EuclideanSpace ℝ (Fin 1)

private def coordLinear : EuclideanLine ≃L[ℝ] Euclidean 1 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem circleAtlas_covers :
    _root_.SmoothManifolds.AtlasData.IsAtlas circleAtlasValue := by
  intro p
  let c := chartAt EuclideanLine p
  refine ⟨c.trans coordinates.toOpenPartialHomeomorph, ⟨c, chart_mem_atlas _ _, rfl⟩, ?_⟩
  simp [c, mem_chart_source]

private theorem transportedTransition_smooth
    (e : OpenPartialHomeomorph EuclideanLine EuclideanLine)
    (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source) :
    _root_.SmoothManifolds.AtlasData.ContDiffOnModel (⊤ : ℕ∞)
      ((coordinates.symm.toOpenPartialHomeomorph.trans e).trans
        coordinates.toOpenPartialHomeomorph)
      ((coordinates.symm.toOpenPartialHomeomorph.trans e).trans
        coordinates.toOpenPartialHomeomorph).source := by
  have hsource : ∀ y : ModelSpace 1 .euclidean,
      y ∈ ((coordinates.symm.toOpenPartialHomeomorph.trans e).trans
        coordinates.toOpenPartialHomeomorph).source ↔ coordLinear.symm y.val ∈ e.source := by
    intro y
    simp
    rfl
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (coordLinear ∘ e ∘ coordLinear.symm) (coordLinear.symm ⁻¹' e.source) :=
    coordLinear.contDiff.contDiffOn.comp
      (he.comp coordLinear.symm.contDiff.contDiffOn (fun _ h => h)) (mapsTo_univ _ _)
  intro x hx
  exact ⟨_, e.open_source.preimage coordLinear.symm.continuous, (hsource x).mp hx,
    _, hcomp, fun _ _ _ => rfl⟩

private theorem circleAtlas_compatible :
    _root_.SmoothManifolds.AtlasData.IsContDiffAtlas (⊤ : ℕ∞) circleAtlasValue := by
  refine ⟨circleAtlas_covers, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
  have h := (contDiffGroupoid (∞ : ℕ∞ω) (𝓡 1)).compatible hc hd
  change (c.symm.trans d) ∈ (contDiffPregroupoid (∞ : ℕ∞ω) (𝓡 1)).groupoid at h
  obtain ⟨hcd, hdc⟩ := mem_groupoid_of_pregroupoid.mp h
  have hchange (a b : OpenPartialHomeomorph Circle EuclideanLine) :
      (a.trans coordinates.toOpenPartialHomeomorph).symm.trans
        (b.trans coordinates.toOpenPartialHomeomorph) =
      (coordinates.symm.toOpenPartialHomeomorph.trans (a.symm.trans b)).trans
        coordinates.toOpenPartialHomeomorph := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ← Homeomorph.symm_toOpenPartialHomeomorph]
    simp only [OpenPartialHomeomorph.trans_assoc]
  constructor
  · rw [hchange]
    apply transportedTransition_smooth
    simpa [contDiffPregroupoid, ModelWithCorners.range_eq_univ] using hcd
  · rw [← OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, hchange]
    apply transportedTransition_smooth
    simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      ModelWithCorners.range_eq_univ] using hdc

theorem circleManifold : CircleManifold := by
  exact ⟨⟨⟨inferInstance, inferInstance, circleAtlasValue, circleAtlas_covers⟩,
    ⟨_, _root_.SmoothManifolds.maximalExtension_isMaximal circleAtlas_compatible⟩⟩, rfl, rfl⟩

private theorem smooth_arg_at {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have hlog := (Complex.contDiffAt_log (n := ∞) hz).restrict_scalars ℝ
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
    Complex.imCLM.contDiff.contDiffAt.comp z hlog

theorem unitExp_localDiffeomorph : UnitExpLocalDiffeomorph := by
  change IsLocalDiffeomorph (𝓘(ℝ, ℝ)) (𝓡 1) ∞ unitExpValue
  intro x
  obtain ⟨e, hx, he⟩ := (show IsCoveringMap unitExpValue from
    unitExp_covering).isLocalHomeomorph x
  let angle : ℝ → ℝ := fun t => 2 * Real.pi * t
  let U := (fun t => angle t - angle x) ⁻¹' Ioo (-Real.pi) Real.pi
  have hU : IsOpen U := isOpen_Ioo.preimage
    ((continuous_const.mul continuous_id).sub continuous_const)
  let p := e.restrOpen U hU
  let rotate : Circle → ℂ := fun w => ((w / unitExpValue x : Circle) : ℂ)
  have hrotate : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ rotate := by
    have hmul : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w * (unitExpValue x)⁻¹) :=
      contMDiff_mul_right
    simpa only [rotate, div_eq_mul_inv, Function.comp_def] using smooth_circle_coe.comp hmul
  let branch : Circle → ℝ := fun w => (Complex.arg (rotate w) + angle x) / (2 * Real.pi)
  have hbranch : ∀ w ∈ p.target, rotate w ∈ Complex.slitPlane ∧ branch w = p.symm w := by
    intro w hw
    have ht := (p.map_target hw).2
    change angle (p.symm w) - angle x ∈ Ioo (-Real.pi) Real.pi at ht
    have hright : unitExpValue (p.symm w) = w := by
      rw [he]
      exact p.right_inv hw
    have harg : Complex.arg (rotate w) = angle (p.symm w) - angle x := by
      rw [show rotate w = (Circle.exp (angle (p.symm w) - angle x) : ℂ) by
        dsimp only [rotate]
        rw [Circle.exp_sub]
        exact congrArg (fun v : Circle => ((v / unitExpValue x : Circle) : ℂ)) hright.symm]
      exact Circle.arg_exp ht.1 ht.2.le
    refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨?_, Circle.coe_ne_zero _⟩, ?_⟩
    · rw [harg]
      exact ne_of_lt ht.2
    · dsimp only [branch]
      rw [harg, sub_add_cancel]
      exact mul_div_cancel_left₀ _ twoPi_ne_zero
  have hinv : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ p.symm p.target := by
    apply ContMDiffOn.congr (f := branch)
    · have haffine : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun a : ℝ => (a + angle x) / (2 * Real.pi)) :=
        ((contDiff_id.add contDiff_const).div_const _).contMDiff
      intro w hw
      have h := (smooth_arg_at (hbranch w hw).1).contMDiffAt.comp w (hrotate w)
      exact ((haffine _).comp w h).contMDiffWithinAt
    · exact fun w hw => (hbranch w hw).2.symm
  refine ⟨{ toPartialEquiv := p.toPartialEquiv
            open_source := p.open_source
            open_target := p.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := hinv }, ⟨hx, ?_⟩, ?_⟩
  · change ContMDiffOn _ _ ∞ e p.source
    rw [← he]
    exact (show ContMDiff _ _ ∞ unitExpValue from unitExp_smooth).contMDiffOn
  · change angle x - angle x ∈ Ioo (-Real.pi) Real.pi
    simpa using And.intro (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  · exact fun t _ => congrFun he t

private theorem unitExp_surjective : Surjective unitExpValue :=
  Circle.exp_surjective.comp angularScale.surjective

private theorem unitExp_half_sq (t : ℝ) : unitExpValue (t / 2) ^ 2 = unitExpValue t := by
  rw [pow_two, ← unitExp_add, add_halves]

theorem smooth_localSquareRoots : SmoothLocalSquareRoots := by
  constructor
  · intro w
    obtain ⟨t, rfl⟩ := unitExp_surjective w
    exact ⟨_, unitExp_half_sq t⟩
  · intro z
    obtain ⟨t, rfl⟩ := unitExp_surjective z
    have hsq : unitExpValue t ^ 2 = unitExpValue (t + t) := by
      rw [unitExp_add, pow_two]
    rw [hsq]
    have h := (show IsLocalDiffeomorph _ _ ∞ unitExpValue from
      unitExp_localDiffeomorph) (t + t)
    refine ⟨h.localInverse.source, h.localInverse_open_source, h.localInverse_mem_source,
      fun w => unitExpValue (h.localInverse w / 2), ?_, ?_, ?_⟩
    · have hhalf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x / 2) :=
        (contDiff_id.div_const _).contMDiff
      exact (show ContMDiff _ _ ∞ unitExpValue from unitExp_smooth).comp_contMDiffOn
        (hhalf.comp_contMDiffOn h.contMDiffOn_localInverse)
    · change unitExpValue (h.localInverse (unitExpValue (t + t)) / 2) = unitExpValue t
      rw [h.localInverse_left_inv h.localInverse_mem_target, add_self_div_two]
    · intro w hw
      change unitExpValue (h.localInverse w / 2) ^ 2 = w
      rw [unitExp_half_sq, h.localInverse_right_inv hw]

end

end Geo0702.Spin.UnitCircle
