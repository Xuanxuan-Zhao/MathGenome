import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPullback
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullRegular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenExp

open private ae_precomp component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private countable_critical_points from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
open private l1Dist l1Dist_nonneg l1Dist_triangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullRegular

theorem pullback_locallyL1_of_conformal :
    Specs.YeChenExp.CPullback.pullback_locallyL1_of_conformal_type := by
  intro ι l _ O W D V G g ν μ hG hd hV hm hν K hK hKD
  exact pullback_locallyL1_on_regular l O W D V G g ν μ hG hV hm hν hK
    (fun z hz => ⟨hKD hz, hd z (hKD hz)⟩)

theorem inverse_pullback_locallyL1 :
    Specs.YeChenExp.CPullback.inverse_pullback_locallyL1_type := by
  intro ι l _ O W D V G g ν μ z hG hz hd hV hzV hν
  obtain ⟨r, s, hr, hs, hsub, k, K, hgu, hk, hright, hkz, he, hconv, _⟩ :=
    regularInverseGermConvergence l O D G g z V hG hz hd hV hzV
  refine ⟨r, s, hr, hs, hsub, k, K, hgu, hk, hright, hkz, he, hconv, ?_⟩
  refine pullback_locallyL1_of_conformal l _ W _ V K k ν μ hconv ?_ hV
    (fun w hw => (hsub (ball_subset_closedBall (hk hw))).2) hν
  intro w hw hzero
  have heq : g ∘ k =ᶠ[𝓝 w] id :=
    Eventually.mono (isOpen_ball.mem_nhds hw) fun x hx => hright hx
  have hder := deriv_comp w (hgu.1.2 _ (hk hw)) (hconv.1.2 _ hw)
  rw [heq.deriv_eq, deriv_id, hzero, mul_zero] at hder
  exact one_ne_zero hder

theorem coordinate_invariance : Specs.YeChenExp.CPullback.coordinate_invariance_type :=
  pullback_conjugacy

/-- Norm bounds pass to an L¹ limit by integrating the excess over one. -/
private theorem ae_norm_le_one_of_L1 {ι : Type} {l : Filter ι} [l.NeBot]
    {T : Set ℂ} {ν : ι → ℂ → ℂ} {μ : ℂ → ℂ} (hT : IsCompact T)
    (hμ : IntegrableOn μ T planeArea)
    (hν : ∀ᶠ i in l, IntegrableOn (ν i) T planeArea ∧
      ∀ᵐ w ∂planeArea.restrict T, ‖ν i w‖ ≤ 1)
    (hc : Tendsto (fun i => ∫ w in T, ‖ν i w - μ w‖ ∂planeArea) l (𝓝 0)) :
    ∀ᵐ w ∂planeArea.restrict T, ‖μ w‖ ≤ 1 := by
  let : IsFiniteMeasure (planeArea.restrict T) := ⟨by simpa using hT.measure_lt_top (μ := planeArea)⟩
  let e (w : ℂ) := max (‖μ w‖ - 1) 0
  have hei : Integrable e (planeArea.restrict T) :=
    (hμ.norm.sub (integrable_const 1)).sup (integrable_const 0)
  have hen : ∀ w, 0 ≤ e w := fun _ => le_max_right _ _
  have hle : ∀ᶠ i in l, (∫ w in T, e w ∂planeArea) ≤ ∫ w in T, ‖ν i w - μ w‖ ∂planeArea := by
    filter_upwards [hν] with i hi
    apply integral_mono_ae hei (hi.1.sub hμ).norm
    filter_upwards [hi.2] with w hw
    refine max_le ?_ (norm_nonneg _)
    change ‖μ w‖ - 1 ≤ ‖ν i w - μ w‖
    linarith [norm_sub_norm_le (μ w) (ν i w), norm_sub_rev (μ w) (ν i w)]
  have he0 : (∫ w in T, e w ∂planeArea) = 0 :=
    le_antisymm (ge_of_tendsto hc hle) (integral_nonneg hen)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hen hei).mp he0] with w hw
  have h := le_max_left (‖μ w‖ - 1) 0
  change e w = 0 at hw
  change ‖μ w‖ - 1 ≤ e w at h
  linarith

/-- A holomorphic map may be constant on some components. The total pullback
vanishes wherever the derivative is zero, so only the regular locus needs
the almost-everywhere change of variables. -/
private theorem bounded_pullback_on_compact {K U T : Set ℂ} {f a : ℂ → ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : D12Complex.HolomorphicOn U f)
    (hT : IsCompact T) (hm : MapsTo f U T) (ha : IntegrableOn a T planeArea)
    (hb : ∀ᵐ w ∂planeArea.restrict T, ‖a w‖ ≤ 1) :
    IntegrableOn (pullback f a) K planeArea ∧ ∀ᵐ x ∂planeArea.restrict K, ‖pullback f a x‖ ≤ 1 := by
  let R := {x ∈ U | deriv f x ≠ 0}
  have hd : DifferentiableOn ℂ f U := fun x hx => (hf.2 x hx).differentiableWithinAt
  have hR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hc := ((hd.deriv hf.1).continuousOn x hx.1).continuousAt (hf.1.mem_nhds hx.1)
    exact inter_mem (hf.1.mem_nhds hx.1)
      (hc (isOpen_ne.mem_nhds hx.2))
  have hfR : D12Complex.HolomorphicOn R f := ⟨hR, fun x hx => hf.2 x hx.1⟩
  have hn := component_nonconstant hR (f := f) (fun x hx => hx.2)
  have hmR : MapsTo f R T := fun x hx => hm hx.1
  have haR := aemeasurable_pullback R T f a hfR hn hT.measurableSet.nullMeasurableSet hmR
    ha.aemeasurable
  have hzero {x : ℂ} (hx : x ∈ U) (hxR : x ∉ R) : pullback f a x = 0 := by
    have hdx : deriv f x = 0 := by
      by_contra h
      exact hxR ⟨hx, h⟩
    simp [Specs.YeChenExp.Field.pullback, hdx]
  have hmK : AEMeasurable (pullback f a) (planeArea.restrict K) := by
    apply ((aemeasurable_indicator_iff hR.measurableSet).mpr haR).restrict.congr
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    by_cases hxR : x ∈ R
    · exact indicator_of_mem hxR _
    · rw [indicator_of_notMem hxR, hzero (hKU hx) hxR]
  have hbR : ∀ᵐ x ∂planeArea.restrict R, ‖a (f x)‖ ≤ 1 :=
    ae_precomp hfR hn hT.measurableSet.nullMeasurableSet hmR hb
  have hbK : ∀ᵐ x ∂planeArea.restrict K, ‖pullback f a x‖ ≤ 1 := by
    have hp := (ae_restrict_iff' hR.measurableSet).mp hbR
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hK.measurableSet] with x hx hxK
    by_cases hxR : x ∈ R
    · rw [norm_pullback f a x hxR.2]
      exact hx hxR
    · simp [hzero (hKU hxK) hxR]
  let : IsFiniteMeasure (planeArea.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := planeArea)⟩
  exact ⟨(integrable_const (1 : ℝ)).mono' hmK.aestronglyMeasurable hbK, hbK⟩

private theorem bounded_pullback_pair {ι : Type} {l : Filter ι} [l.NeBot]
    {O W : ι → Set ℂ} {D V K : Set ℂ} {G ν : ι → ℂ → ℂ} {g μ : ℂ → ℂ}
    (hG : HolomorphicConvergesOn l O D G g) (hV : IsOpen V) (hm : MapsTo g D V)
    (hν : LocallyL1ConvergesOn l W V ν μ)
    (hb : ∀ᶠ i in l, ∀ᵐ w ∂planeArea.restrict (W i), ‖ν i w‖ ≤ 1)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    (IntegrableOn (pullback g μ) K planeArea ∧ ∀ᵐ x ∂planeArea.restrict K, ‖pullback g μ x‖ ≤ 1) ∧
    ∀ᶠ i in l, K ⊆ O i ∧ IntegrableOn (pullback (G i) (ν i)) K planeArea ∧
      ∀ᵐ x ∂planeArea.restrict K, ‖pullback (G i) (ν i) x‖ ≤ 1 := by
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open hG.1.1 hKD
  let L := cthickening r K
  let U := thickening r K
  have hL : IsCompact L := hK.cthickening
  have hUL : U ⊆ L := thickening_subset_cthickening _ _
  have hKU : K ⊆ U := self_subset_thickening hr _
  have hS : IsCompact (g '' L) :=
    hL.image_of_continuousOn (fun x hx => (hG.1.2 x (hrD hx)).continuousAt.continuousWithinAt)
  obtain ⟨s, hs, hsV⟩ := hS.exists_cthickening_subset_open hV (image_subset_iff.mpr (hm.mono_left hrD))
  let T := cthickening s (g '' L)
  have hT : IsCompact T := hS.cthickening
  have hνT := hν hT hsV
  have hbT : ∀ᶠ i in l, IntegrableOn (ν i) T planeArea ∧ ∀ᵐ w ∂planeArea.restrict T, ‖ν i w‖ ≤ 1 := by
    filter_upwards [hνT.2.1, hb] with i hi hbi
    exact ⟨hi.2, ae_restrict_of_ae_restrict_of_subset hi.1 hbi⟩
  have hμT := ae_norm_le_one_of_L1 hT hνT.1 hbT hνT.2.2
  have hGT := hG.2.2 hL hrD
  refine ⟨bounded_pullback_on_compact hK hKU
    ⟨isOpen_thickening, fun x hx => hG.1.2 x (hrD (hUL hx))⟩ hT
    (fun x hx => self_subset_cthickening _ (mem_image_of_mem _ (hUL hx))) hνT.1 hμT, ?_⟩
  filter_upwards [hGT.1, hG.2.1, hbT, Metric.tendstoUniformlyOn_iff.mp hGT.2 s hs]
    with i hi hhi hbi hclose
  have hUi : U ⊆ O i := hUL.trans hi
  refine ⟨hKU.trans hUi, bounded_pullback_on_compact hK hKU
    ⟨isOpen_thickening, fun x hx => hhi.2 x (hUi hx)⟩ hT ?_ hbi.1 hbi.2⟩
  intro x hx
  exact thickening_subset_cthickening s _ (mem_thickening_iff.mpr
    ⟨g x, mem_image_of_mem _ (hUL hx), by simpa [dist_comm] using hclose x (hUL hx)⟩)

theorem pullback_locallyL1 : Specs.YeChenExp.CPullback.pullback_locallyL1_type := by
  intro ι l _ O W D V G g ν μ hD hnc hG hV hm hν hb K hK hKD
  have hcrit : planeArea {z ∈ D | deriv g z = 0} = 0 := by
    apply Set.Countable.measure_zero
    refine countable_critical_points hD.2.1
      (fun z hz => (hG.1.2 z hz).differentiableWithinAt) ?_
    intro z hz
    rw [hD.2.2.connectedComponentIn hz]
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    by_cases h : g x = g z
    · exact ⟨y, hy, fun he => hxy (h.trans he.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨⟨hgi, hgb⟩, hGi⟩ := bounded_pullback_pair hG hV hm hν hb hK hKD
  refine ⟨hgi, hGi.mono (fun i hi => ⟨hi.1, hi.2.1⟩), ?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨N, hcn, hN, hNμ⟩ := ({z ∈ D | deriv g z = 0} : Set ℂ).exists_isOpen_lt_of_lt
    (ENNReal.ofReal (ε / 4)) (by rw [hcrit]; exact ENNReal.ofReal_pos.mpr (by positivity))
  let S := K \ N
  let T := K ∩ N
  have hS : IsCompact S := hK.diff hN
  have hT : MeasurableSet T := hK.measurableSet.inter hN.measurableSet
  have hTμ : planeArea T < ENNReal.ofReal (ε / 4) :=
    (measure_mono inter_subset_right).trans_lt hNμ
  have hTS : K \ T = S := by
    ext x
    simp [S, T]
  have hSr : S ⊆ {z ∈ D | deriv g z ≠ 0} := fun z hz =>
    ⟨hKD hz.1, fun h => hz.2 (hcn ⟨hKD hz.1, h⟩)⟩
  have hconv := (pullback_locallyL1_on_regular l O W D V G g ν μ hG hV hm hν hS hSr).2.2
  filter_upwards [hGi, (Metric.tendsto_nhds.mp hconv) (ε / 2) (by positivity)] with i hi hiS
  let e (z : ℂ) := ‖pullback (G i) (ν i) z - pullback g μ z‖
  have hei : IntegrableOn e K planeArea := (hi.2.1.sub hgi).norm
  have hsplit := setIntegral_sdiff hT hei (show T ⊆ K from inter_subset_left)
  rw [hTS] at hsplit
  have hTfin : planeArea T < ∞ := hTμ.trans ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (planeArea.restrict T) := ⟨by simpa using hTfin⟩
  have hsmall : (∫ z in T, e z ∂planeArea) < ε / 2 := by
    calc
      (∫ z in T, e z ∂planeArea) ≤ ∫ _ in T, (2 : ℝ) ∂planeArea := by
        apply integral_mono_ae (hei.mono_set inter_subset_left) (integrable_const _)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hi.2.2,
          ae_restrict_of_ae_restrict_of_subset inter_subset_left hgb] with z hz h'z
        exact (norm_sub_le _ _).trans (by linarith)
      _ < ε / 2 := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
        have hreal := (ENNReal.toReal_lt_toReal hTfin.ne ENNReal.ofReal_ne_top).2 hTμ
        rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4)] at hreal
        linarith
  have hnonneg : 0 ≤ ∫ z in K, e z ∂planeArea := integral_nonneg (fun _ => norm_nonneg _)
  have hSnonneg : 0 ≤ ∫ z in S, e z ∂planeArea := integral_nonneg (fun _ => norm_nonneg _)
  change dist (∫ z in S, e z ∂planeArea) 0 < ε / 2 at hiS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hSnonneg] at hiS
  change dist (∫ z in K, e z ∂planeArea) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

theorem ae_invariance_of_locallyL1 : Specs.YeChenExp.CPullback.ae_invariance_of_locallyL1_type := by
  intro ι l _ O W D V G g ν μ hD hDV hν hp heq
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨S, hSc, hSD⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := D)).mpr inferInstance
  rw [← hSD]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  let K := S n
  have hKD : K ⊆ D := hSD ▸ subset_iUnion S n
  obtain ⟨hμ, hνi, hconvν⟩ := hν (hSc n) (hKD.trans hDV)
  obtain ⟨hpg, hpi, hconvp⟩ := hp (hSc n) hKD
  let a := pullback g μ
  have hle : ∀ᶠ i in l, l1Dist K a μ ≤
      l1Dist K (pullback (G i) (ν i)) a + l1Dist K (ν i) μ := by
    filter_upwards [hνi, hpi, heq] with i hi h'i hiEq
    have he := ae_restrict_of_ae_restrict_of_subset (subset_inter h'i.1 hi.1) hiEq
    have ht := l1Dist_triangle hpg h'i.2 hμ
    have hc : l1Dist K (pullback (G i) (ν i)) μ = l1Dist K (ν i) μ :=
      integral_congr_ae (he.mono fun z hz => congrArg (fun b => ‖b - μ z‖) hz)
    rw [hc] at ht
    have hsymm : l1Dist K a (pullback (G i) (ν i)) = l1Dist K (pullback (G i) (ν i)) a :=
      integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)
    rw [hsymm] at ht
    exact ht
  have ht : Tendsto
      (fun i => l1Dist K (pullback (G i) (ν i)) a + l1Dist K (ν i) μ) l (𝓝 0) := by
    have h := hconvp.add hconvν
    rw [zero_add] at h
    exact h
  have hz : l1Dist K a μ = 0 := le_antisymm (ge_of_tendsto ht hle) (l1Dist_nonneg _ _ _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg (a z - μ z))
    (hpg.sub hμ).norm).mp hz] with z h
  exact sub_eq_zero.mp (norm_eq_zero.mp h)

end YeChenExp
