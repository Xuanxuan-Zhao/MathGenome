import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Lie
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApExpVariation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApAdjoint
import Mathlib.Analysis.ODE.ExistUnique
import Batteries.Tactic.OpenPrivate

open Set Metric Filter
open scoped ContDiff Manifold Topology
open OrdinaryV89

set_option linter.checkUnivs false
universe u v w u' v' w'

namespace ShiftLimits.Classical.Lie

noncomputable abbrev directionalDerivative : LieSpec.directionalDerivativeType :=
  ApVectorFields.directionalDerivative

theorem bracketInCoordinates : LieSpec.bracketInCoordinates.{u, v} :=
  ApVectorFields.bracketInCoordinates

theorem commutator : LieSpec.commutator.{u, v} := ApVectorFields.commutator

theorem bracketNaturality : LieSpec.bracketNaturality.{u, v, w, u', v', w'} := ApVectorFields.bracketNaturality

theorem jacobi : LieSpec.jacobi.{u, v, w} := ApVectorFields.jacobi

noncomputable abbrev leftTrivialization : LieSpec.leftTrivializationType :=
  ApVectorFields.leftTrivialization

theorem invariantBracket : LieSpec.invariantBracket.{u, v, w} := ApVectorFields.invariantBracket

noncomputable abbrev leftVelocity : LieSpec.leftVelocityType := ApMaurerCartan.leftVelocity

open private invariant_leftVelocity chartForm differentiable_chartForm velocity_in_chart from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMaurerCartan

set_option backward.isDefEq.respectTransparency false in
theorem velocityInFrame : LieSpec.velocityInFrame := by
  intro E G ι _ _ _ _ _ _ _ e z p v
  let a := leftVelocity (E := E) z v p
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun g : G ↦ z p * g) 1
  change mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) z p v = ∑ i, e.repr a i • L (e i)
  calc
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) z p v = L a :=
      (invariant_leftVelocity (E := E) _ _).symm
    _ = L (∑ i, e.repr a i • e i) := congrArg L (e.sum_repr a).symm
    _ = ∑ i, e.repr a i • L (e i) := by simp only [map_sum, map_smul]

theorem surfaceVelocityDifferentiable : LieSpec.surfaceVelocityDifferentiable := by
  intro E G _ _ _ _ _ _ z p v hz
  let f := extChartAt 𝓘(ℝ, E) (z p) ∘ z
  have hf : ContDiffAt ℝ ∞ f p := (contMDiffAt_extChartAt.comp p hz).contDiffAt
  have hForm : DifferentiableAt ℝ (chartForm (E := E) (z p) ∘ f) p :=
    (differentiable_chartForm (E := E) (z p)).comp p (hf.differentiableAt (by simp))
  have hPartial : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q v) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  exact (hForm.clm_apply hPartial).congr_of_eventuallyEq (velocity_in_chart hz v)

theorem surfaceIdentity : LieSpec.surfaceIdentity.{u, v, w} := ApMaurerCartan.surfaceIdentity

theorem picardIteration : LieSpec.picardIteration := ApPicard.localSolution

theorem smoothIntegralSolution : LieSpec.smoothIntegralSolution := ApVariation.smoothLocalSolution

private theorem hasDerivAt_of_integral_equation {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {x g : ℝ → E} {c : E}
    (hg : ContinuousOn g (Icc (-T) T))
    (hx : ∀ t ∈ Icc (-T) T, x t = c + ∫ s in (0 : ℝ)..t, g s)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) : HasDerivAt x (g t) t := by
  have hI : Icc (-T) T ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  have hg' := (hg t (mem_of_mem_nhds hI)).continuousAt hI
  have hInt : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (hg.mono (uIcc_subset_Icc ⟨by linarith, hT.le⟩ (mem_of_mem_nhds hI))).intervalIntegrable
  exact ((intervalIntegral.integral_hasDerivAt_right hInt
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) t ht) hg').const_add c).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hI, hx⟩)

theorem smoothLocalODE : LieSpec.smoothLocalODE := by
  intro E _ _ _ V W f x₀ u₀ K hV hz hf hW hu₀ hx₀ hK
  let c := x₀ u₀
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hu₀)
  have hK' : c ∈ interior (K ∩ ball c R) :=
    mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp hK) (ball_mem_nhds c hR))
  obtain ⟨r, ρ₀, T, hr, hρ₀, hT, hBK, x, hx, hxEq, hwSol⟩ :=
    smoothIntegralSolution f x₀ u₀ (K ∩ ball c R)
      ⟨V, hV, hz, hf⟩ ⟨W, hW, hu₀, hx₀⟩ hK'
  let ρ := min (min ρ₀ R) η / 2
  let U := ball u₀ ρ
  let A := closedBall u₀ ρ
  let B := closedBall c r
  let I := Icc (-T) T
  let J := Ioo (-T) T
  have hρ : 0 < ρ := half_pos (lt_min (lt_min hρ₀ hR) hη)
  have hρlt : ρ < min (min ρ₀ R) η :=
    half_lt_self (lt_min (lt_min hρ₀ hR) hη)
  have hAU₀ : A ⊆ ball u₀ ρ₀ := closedBall_subset_ball
    (hρlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hUA : U ⊆ A := ball_subset_closedBall
  have hUV : B ×ˢ U ⊆ V := by
    apply Subset.trans _ hRV
    rw [← ball_prod_same]
    exact prod_mono (hBK.trans inter_subset_right)
      (ball_subset_ball (hρlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hUW : U ⊆ W := (ball_subset_ball (hρlt.le.trans (min_le_right _ _))).trans hηW
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith, hT⟩
  have h0I : (0 : ℝ) ∈ I := Ioo_subset_Icc_self h0
  refine ⟨r, ρ, T, hr, hρ, hT, hBK.trans inter_subset_left, hUV, hUW, x,
    hx.mono (prod_mono (hUA.trans hAU₀) Subset.rfl), ?_, ?_⟩
  · obtain ⟨L, hL⟩ := (hx.mono (prod_mono hAU₀ Subset.rfl)).exists_lipschitzOnWith
      (by simp) ((convex_closedBall _ _).prod (convex_Icc _ _))
      ((isCompact_closedBall u₀ ρ).prod isCompact_Icc)
    refine ⟨L, fun u hu v hv t ht ↦ ?_⟩
    simpa [Prod.dist_eq] using hL.dist_le_mul (u, t) ⟨hUA hu, ht⟩ (v, t) ⟨hUA hv, ht⟩
  intro u hu
  have hu₀' := hAU₀ (hUA hu)
  obtain ⟨hmap, hxInt⟩ := hxEq u hu₀'
  have hxInit : x u 0 = x₀ u := by simpa using hxInt 0 h0I
  have hpath : ContinuousOn (fun t ↦ (x u t, u)) I := by
    have hc : ContinuousOn (x u) I :=
      hx.continuousOn.comp' (f := fun t : ℝ ↦ (u, t)) (by fun_prop) (fun _ ht ↦ ⟨hu₀', ht⟩)
    exact hc.prodMk continuousOn_const
  have hpathV : MapsTo (fun t ↦ (x u t, u)) I V := fun _ ht ↦ hUV ⟨hmap ht, hu⟩
  have hxDeriv (t : ℝ) (ht : t ∈ J) : HasDerivAt (x u) (f (x u t, u)) t :=
    hasDerivAt_of_integral_equation hT (hf.continuousOn.comp hpath hpathV) hxInt ht
  have hUnique (y : ℝ → E) (hy : ContinuousOn y I) (hyB : MapsTo y I B)
      (hy0 : y 0 = x₀ u) (hy' : ∀ t ∈ J, HasDerivAt y (f (y t, u)) t) : EqOn y (x u) I := by
    have hslice : ContDiffOn ℝ ∞ (fun p ↦ f (p, u)) B :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp ↦ hUV ⟨hp, hu⟩)
    obtain ⟨L, hL⟩ := hslice.exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall c r)
    exact ODE_solution_unique_of_mem_Icc (v := fun _ p ↦ f (p, u)) (s := fun _ ↦ B)
      (fun _ _ ↦ hL) h0 hy hy' (fun _ ht ↦ hyB (Ioo_subset_Icc_self ht))
      hpath.fst hxDeriv (fun _ ht ↦ hmap (Ioo_subset_Icc_self ht)) (hy0.trans hxInit.symm)
  refine ⟨hmap, hxInit, hxInt, hxDeriv, hUnique, ?_, ?_, ?_⟩
  · intro y hy hyB hyInt
    have hFy : ContinuousOn (fun t ↦ f (y t, u)) I :=
      hf.continuousOn.comp (hy.prodMk continuousOn_const) (fun _ ht ↦ hUV ⟨hyB ht, hu⟩)
    exact hUnique y hy hyB (by simpa using hyInt 0 h0I)
      (fun _ ht ↦ hasDerivAt_of_integral_equation hT hFy hyInt ht)
  · intro y hy0 hy'
    have hInitial : (x₀ u, u) ∈ V := hxInit ▸ hpathV h0I
    have hf₀ : ContDiffAt ℝ 1 (fun p ↦ f (p, u)) (x₀ u) :=
      (((hf _ hInitial).contDiffAt (hV.mem_nhds hInitial)).comp (x₀ u)
        (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp)
    obtain ⟨L, S, hS, hL⟩ := hf₀.exists_lipschitzOnWith
    have hyS : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ S :=
      hy'.self_of_nhds.continuousAt (hy0.symm ▸ hS)
    have hxS : ∀ᶠ t in 𝓝 (0 : ℝ), x u t ∈ S :=
      (hxDeriv 0 h0).continuousAt (hxInit.symm ▸ hS)
    have hx' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (x u) (f (x u t, u)) t :=
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ J from isOpen_Ioo.mem_nhds h0).mono hxDeriv
    exact ODE_solution_unique_of_eventually (v := fun _ p ↦ f (p, u)) (s := fun _ ↦ S)
      (Eventually.of_forall fun _ ↦ hL) (hy'.and hyS) (hx'.and hxS) (hy0.trans hxInit.symm)
  let w : ℝ → E := fun t ↦ deriv (fun a ↦ x a t) u
  let D : ℝ → (E × ℝ →L[ℝ] E) := fun t ↦ fderiv ℝ f (x u t, u)
  obtain ⟨hw, -, hwEq, -⟩ := hwSol u hu₀' (1 : ℝ)
  simp only [← fderiv_apply_one_eq_deriv] at hw hwEq ⊢
  change ContinuousOn w I at hw
  change ∀ t ∈ I, w t = deriv x₀ u + ∫ s in (0 : ℝ)..t, D s (w s, 1) at hwEq
  have hD : ContinuousOn D I :=
    (hf.continuousOn_fderiv_of_isOpen hV (by simp)).comp hpath hpathV
  have hwc : ContinuousOn (fun t ↦ D t (w t, 1)) I :=
    hD.clm_apply (hw.prodMk continuousOn_const)
  change w 0 = deriv x₀ u ∧ _
  refine ⟨by simpa using hwEq 0 h0I, fun t ht ↦ ?_⟩
  have hwt := hasDerivAt_of_integral_equation hT hwc hwEq ht
  have hfAt : HasFDerivAt f (D t) (x u t, u) :=
    (((hf _ (hpathV (Ioo_subset_Icc_self ht))).contDiffAt
      (hV.mem_nhds (hpathV (Ioo_subset_Icc_self ht)))).differentiableAt (by simp)).hasFDerivAt
  have hFx := (hfAt.comp (x u t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (x u t) u)).fderiv
  have hFu := (hfAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x u t) u)).fderiv
  change fderiv ℝ (fun p ↦ f (p, u)) (x u t) = _ at hFx
  change fderiv ℝ (fun p ↦ f (x u t, p)) u = _ at hFu
  rw [hFx, hFu]
  change HasDerivAt w (D t (w t, 0) + D t (0, 1)) t
  simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using hwt

set_option linter.overlappingInstances false in
theorem globalFlow : LieSpec.globalFlow.{u, v} := ApGroupFlow.globalFlow

theorem nilpotentFlow : LieSpec.nilpotentFlow.{u, v} := ApGroupFlow.nilpotentFlow

theorem timeVelocity : LieSpec.timeVelocity.{u, v} := ApExpVariation.timeVelocity

theorem initialParameterVelocity : LieSpec.initialParameterVelocity.{u, v} :=
  ApExpVariation.initialParameterVelocity

theorem exponentialVariationODE : LieSpec.exponentialVariationODE.{u, v} := ApExpVariation.variationODE

theorem exponentialVariationSeries : LieSpec.exponentialVariationSeries.{u, v} :=
  ApExpVariation.variationSeries

theorem exponentialVariationIntegral : LieSpec.exponentialVariationIntegral.{u, v} :=
  ApExpVariation.variationIntegral

theorem exponentialVariationAtOne : LieSpec.exponentialVariationAtOne.{u, v} :=
  ApExpVariation.timeOne

theorem logarithmicDerivative : LieSpec.logarithmicDerivative.{u, v} :=
  ApExpVariation.logarithmicDerivative

noncomputable abbrev adjointCurve : LieSpec.adjointCurveType := ApAdjoint.adjointCurve

theorem adjointCurveAdd : LieSpec.adjointCurveAdd.{u, v} := ApAdjoint.adjointCurveAdd

theorem adjointCurveDerivative : LieSpec.adjointCurveDerivative.{u, v} := ApAdjoint.adjointCurveDerivative

theorem adjointCurveExponential : LieSpec.adjointCurveExponential.{u, v} := ApAdjoint.adjointCurveExponential

theorem adjointCurveFiniteExponential : LieSpec.adjointCurveFiniteExponential.{u, v} :=
  ApAdjoint.adjointCurveFiniteExponential

theorem exponentialConjugation : LieSpec.exponentialConjugation.{u, v} := ApAdjoint.exponentialConjugation

end ShiftLimits.Classical.Lie
