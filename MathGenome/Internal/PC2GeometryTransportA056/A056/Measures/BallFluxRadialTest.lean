import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFluxRadialTest
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace A056.BallFlux
variable {n : ℕ}

private lemma outward {Ω s : Set (E n)} (ho : IsOpen Ω)
    (hs : HasLocallyFinitePerimeter Ω s) {μ : Measure Ω} {ν : Ω → E n}
    (hp : IsOutwardPolar s μ ν) {X} (hX : IsBVTest Ω X) :
    (∫ y, ⟪X y.val, ν y⟫ ∂μ) = ∫ y in s, divergence X y ∂euclideanVolume n := by
  obtain ⟨ha,hb,D,hD,rfl,he⟩ := hp
  haveI := ho.locallyCompactSpace
  let σ := fun y => -(ha.mk ν y)
  have hm : Measurable σ := ha.measurable_mk.neg
  have hu : ∀ᵐ y ∂D.variation, ‖σ y‖ = 1 := by
    filter_upwards [ha.ae_eq_mk,hb] with y hy h
    simp [σ,← hy,h]
  have hd : ∀ W, D.val W = (D.variation.restrict W.val).withDensityᵥ σ := by
    intro W
    haveI : IsFiniteMeasure (D.variation.restrict W.val) := by
      rw [D.variation_restrict]
      exact D.property.1 W
    ext1 A hA
    rw [he W A hA,withDensityᵥ_apply (BV.unitInt hm (ae_restrict_of_ae hu)) hA,
      Measure.restrict_restrict hA,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ha.ae_eq_mk] with y hy
    exact congrArg Neg.neg hy
  let f := BV.testOf ho hX
  obtain ⟨U,hU,hsub,hc⟩ :=
    exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
  let W : RCOpen Ω := ⟨U,hU,hc⟩
  have eq := BV.polarPair hm hu hd f.val W hsub
  have hw : (Subtype.val ⁻¹' tsupport X : Set Ω) ⊆ W.val := by
    rw [← BV.suppEq ho]
    exact hsub
  have hg := hD.2 X hX W hw
  change (∫ᵛ y, f.val y ∂[innerSL ℝ; D.val W]) = _ at hg
  rw [eq,distributionalGradient,BV.action_eq _ hX.2.2,BV.action] at hg
  have hi : (fun y => characteristic s y * divergence X y) = s.indicator (divergence X) := by
    funext y
    by_cases hy : y ∈ s <;> simp [characteristic,hy]
  rw [hi,integral_indicator₀ hs.2.1] at hg
  apply neg_injective
  rw [← hg,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ha.ae_eq_mk] with y hy
  change -⟪X y.val,ν y⟫ = ⟪X y.val,-ha.mk ν y⟫
  rw [inner_neg_right,hy]

private lemma cutoff (x : E n) (φ : ℝ → ℝ) (h : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    let G := fun y : E n => ∫ r in Ioi (dist y x), φ r
    ContDiff ℝ 1 G ∧ ∀ y v, fderiv ℝ G y v =
      -φ (dist y x) * ⟪v, (dist y x)⁻¹ • (y - x)⟫ := by
  intro G
  let F := fun t : ℝ => ∫ r in Ioi t, φ r
  have hi := h.integrable_of_hasCompactSupport hc (μ := volume)
  have he : ∀ t, F 0 - F t = ∫ r in (0 : ℝ)..t, φ r :=
    fun t => intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn
  have hd (t : ℝ) : HasDerivAt F (-φ t) t := by
    have e : F = fun b => F 0 - ∫ r in (0 : ℝ)..b, φ r := by
      funext b
      rw [← he,sub_sub_cancel]
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_sub _
  have hf : ContDiff ℝ 1 F := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩
    rw [show deriv F = fun t => -φ t from funext fun t => (hd t).deriv]
    exact h.neg
  have hz : (0 : ℝ) ∉ tsupport φ := fun h0 => (lt_irrefl (0 : ℝ)) (hs h0)
  have hl : G =ᶠ[𝓝 x] fun _ => F 0 := by
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz)
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    apply Eq.symm
    apply sub_eq_zero.mp
    change F 0 - F (dist y x) = _
    rw [he,intervalIntegral.integral_of_le dist_nonneg]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_lt hy
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = x
    · subst y
      exact contDiffAt_const.congr_of_eventuallyEq hl
    have hn : ContDiffAt ℝ 1 (fun z => dist z x) y := by
      simp only [dist_eq_norm]
      exact (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hy)
    exact hf.contDiffAt.comp y hn
  · intro y v
    by_cases hy : y = x
    · subst y
      rw [hl.fderiv_eq, fderiv_const_apply]
      simp
    have hn := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))
    simp only [id_eq,Real.sqrt_sq dist_nonneg,← dist_eq_norm] at hn
    have hg := (hd (dist y x)).comp_hasFDerivAt y hn
    change fderiv ℝ (F ∘ fun z => dist z x) y v = _
    rw [hg.fderiv]
    rw [real_inner_smul_right, real_inner_comm (y - x) v]
    simp [inner_sub_left]
    left
    ring

private lemma divProduct {G : E n → ℝ} {X : E n → E n}
    (hg : ContDiff ℝ 1 G) (hx : ContDiff ℝ 1 X) (y : E n) :
    divergence (G • X) y = G y * divergence X y + fderiv ℝ G y (X y) := by
  have hd := ((hg.differentiable one_ne_zero y).hasFDerivAt).smul
    ((hx.differentiable one_ne_zero y).hasFDerivAt)
  unfold divergence
  rw [hd.fderiv]
  change LinearMap.trace ℝ (E n) (G y • (fderiv ℝ X y).toLinearMap +
    (fderiv ℝ G y).toLinearMap.smulRight (X y)) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  rfl

private lemma divInt {Ω : Set (E n)} {X : E n → E n} (hx : IsBVTest Ω X) :
    Integrable (divergence X) (euclideanVolume n) := by
  apply (BV.divCont hx.1).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hx.2.1.isCompact
  exact fun _ h => Classical.byContradiction fun hn => h (BV.divZero hn)

theorem radialTest : radialTestSpec := by
  intro n _ Ω s ho hs μ ν hp x _ X hx φ hφ hc ht F
  let G := fun y : E n => F (dist y x)
  obtain ⟨hg,hd⟩ := cutoff x φ hφ.continuous hc ht
  change ContDiff ℝ 1 G at hg
  change ∀ y v, fderiv ℝ G y v = _ at hd
  have hy : IsBVTest Ω (G • X) :=
    ⟨hg.smul hx.1,hx.2.1.smul_left,(tsupport_smul_subset_right G X).trans hx.2.2⟩
  have eq := outward ho hs hp hy
  have el : (fun y : Ω => ⟪(G • X) y.val, ν y⟫) =
      (fun y : Ω => G y.val * ⟪X y.val, ν y⟫) := by
    funext y
    exact real_inner_smul_left _ _ _
  rw [el] at eq
  refine eq.trans ?_
  let A := fun y => G y * divergence X y
  have ha : Integrable A (euclideanVolume n) := by
    apply (hg.continuous.mul (BV.divCont hx.1)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hx.2.1.isCompact
    intro y h
    by_contra hn
    exact h (by simp [BV.divZero hn])
  have eb : (fun y => φ (dist y x) * ⟪X y,(dist y x)⁻¹ • (y - x)⟫) =
      fun y => A y - divergence (G • X) y := by
    funext y
    rw [divProduct hg hx.1, hd]
    dsimp [A]
    ring
  rw [eb,integral_sub ha.integrableOn (divInt hy).integrableOn]
  change _ = (∫ y in s, A y ∂euclideanVolume n) - _
  rw [sub_sub_cancel]

end A056.BallFlux
