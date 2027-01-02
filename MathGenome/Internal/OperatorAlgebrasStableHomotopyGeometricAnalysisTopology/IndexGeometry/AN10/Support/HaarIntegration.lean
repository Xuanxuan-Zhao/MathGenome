import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HaarIntegration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Haar
import MathGenome.Internal.RealAnalysis.D11.Ch21.LeftRightDensity
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace IndexGeometry.AN10.HaarIntegration
open MeasureTheory D11.Ch21 ModularWeightRadon Haar
open scoped ENNReal
universe u v w

local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

theorem changes : Spec.changes.{u,v} := by
  intro G _ _ _ _ _ μ hμ E _ _ _ f
  refine ⟨fun s => ?_, fun s => ?_, ?_⟩
  · exact (integral_map_equiv (μ := μ) (Homeomorph.mulLeft s).toMeasurableEquiv f).symm.trans
      (congrArg (fun ν => ∫ x, f x ∂ν)
        (HaarTranslationIntegral.map_left_translation_eq_self μ hμ s))
  · refine (integral_map_equiv (μ := μ)
      (Homeomorph.mulRight s⁻¹).toMeasurableEquiv f).symm.trans ?_
    change (∫ x, f x ∂ModularFunction.rightTranslatedMeasure μ s) = _
    rw [((ModularFunction.factor_iff_measure_eq μ s _).mp
      (ModularFunction.modularFunction_spec μ hμ s)).2,
      integral_smul_measure, ENNReal.toReal_ofReal (ModularProperties.positive μ hμ s).le]
  · refine (integral_map_equiv (μ := μ) (MeasurableEquiv.inv G) f).symm.trans ?_
    change (∫ x, f x ∂HaarInversion.inversionMeasure μ) = _
    have he : HaarInversion.inversionMeasure μ = weightedMeasure μ :=
      LeftRightDensity.inversion_eq_weightedMeasure μ hμ
    rw [he]
    refine (integral_withDensity_eq_integral_toReal_smul (μ := μ)
      (weight_properties μ hμ).1.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal ((weight_properties μ hμ).2 x).le]
    exact congrArg (fun r : ℝ => r • f x) (ModularProperties.map_inv μ hμ x)

theorem vectorIntegral : Spec.vectorIntegral.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ E _ _ _ f hf hc
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) hc
  exact ⟨hi, norm_integral_le_integral_norm _, fun L => (L.integral_comp_comm hi).symm⟩

private theorem sections {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : X × Y → E) (hf : Continuous f) (hc : HasCompactSupport f) :
    (∀ x, Integrable (fun y => f (x,y)) ν) ∧ Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
  have hz (x : X) (y : Y) (hy : y ∉ Prod.snd '' tsupport f) : f (x,y) = 0 := by
    by_contra hn
    exact hy ⟨(x,y), subset_tsupport f hn, rfl⟩
  constructor
  · intro x
    exact (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hc.image continuous_snd) (hz x))
  · have hcont : Continuous (fun x => ∫ y, f (x,y) ∂ν) :=
      continuousOn_univ.mp (continuousOn_integral_of_compact_support
        (f := fun x y => f (x,y)) (hc.image continuous_snd) hf.continuousOn
        (fun x y _ => hz x y))
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro x hx
    have hzero (y : Y) : f (x,y) = 0 := by
      by_contra hn
      exact hx ⟨(x,y), subset_tsupport f hn, rfl⟩
    simp only [hzero, integral_zero]

theorem fubini : Spec.fubini.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ K _ _ _ _ _ ν hν E _ _ _ f hf hc
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let := (D11.Ch18.isRadon_iff_regular ν).mp hν.2.1
  have a := sections μ ν f hf hc
  have b := sections ν μ (f ∘ Prod.swap) (hf.comp continuous_swap)
    (hc.comp_homeomorph (Homeomorph.prodComm K G))
  exact ⟨a.1, b.1, a.2, b.2,
    integral_integral_swap_of_hasCompactSupport (f := fun x y => f (x,y)) hf hc⟩

theorem scalarDense : Spec.scalarDense.{u} := by
  intro G _ _ _ _ _ μ hμ p _ hp f
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hd, hlt⟩ := exists_between hε
  have approx : ∃ g : G → ℂ, eLpNorm (⇑f - g) p μ ≤ δ ∧ Continuous g ∧ HasCompactSupport g := by
    apply (Lp.memLp f).induction_dense hp _ _ _ hd.ne'
    · intro c t ht htμ ε hε
      obtain ⟨r, hr, hsum⟩ := exists_Lp_half ℂ μ p hε
      obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c hr.ne'
      have hpos : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.mpr hη
      obtain ⟨s, st, hs, hsc, hts⟩ :=
        ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hpos.ne'
      obtain ⟨V, sv, hv, _, hvs⟩ :=
        hsc.measurableSet.exists_isOpen_sdiff_lt ((measure_mono st).trans_lt htμ).ne hpos.ne'
      obtain ⟨g, gs, gv, hc, hg⟩ := exists_continuous_one_zero_of_isCompact hs
        hv.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr sv)
      let a : G → ℂ := fun x => g x • c
      have ha : Continuous a := g.continuous.smul continuous_const
      have hac : HasCompactSupport a := hc.smul_right (f' := fun _ : G => c)
      have h₁ : eLpNorm (s.indicator (fun _ => c) - t.indicator (fun _ => c)) p μ ≤ r := by
        rw [← eLpNorm_neg, neg_sub, ← Set.indicator_sdiff st]
        exact hsmall _ hts.le (ht.diff hsc.measurableSet).nullMeasurableSet
      have h₂ : eLpNorm (a - s.indicator (fun _ => c)) p μ ≤ r := by
        have hm : MemLp a p μ := ha.memLp_of_hasCompactSupport hac
        refine (eLpNorm_mono (hm.aestronglyMeasurable.sub
          (aestronglyMeasurable_const.indicator hsc.measurableSet)) ?_).trans
          (hsmall _ hvs.le (hv.measurableSet.diff hsc.measurableSet).nullMeasurableSet)
        intro x
        by_cases h : x ∈ s
        · simp [a, h, gs h]
        by_cases h' : x ∈ V
        · simp only [Pi.sub_apply, Set.indicator_of_notMem h, sub_zero,
            Set.indicator_of_mem (show x ∈ V \ s from ⟨h', h⟩), a, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (hg x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg x).2
        · simp [a, gv h', h, h']
      refine ⟨a, ?_, ha, hac⟩
      simpa only [sub_add_sub_cancel] using (hsum _ _ h₂ h₁).le
    · rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
      exact ⟨ha.add hb, hca.add hcb⟩
  obtain ⟨g, he, hg, hc⟩ := approx
  have hm : MemLp g p μ := hg.memLp_of_hasCompactSupport hc
  refine ⟨hm.toLp g, ⟨⟨⟨g, hg⟩, hc⟩, hm.coeFn_toLp⟩, ?_⟩
  rw [Lp.edist_def, eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hm.coeFn_toLp)]
  exact he.trans_lt hlt

theorem tensorDense : Spec.tensorDense.{u,v} := by
  intro G _ _ _ _ _ μ hμ H _ _ _
  let S := Submodule.span ℂ {f : Lp H 2 μ | ∃ (g : Cc G) (ξ : H),
      f =ᵐ[μ] fun x => g x • ξ}
  refine Lp.induction (p := 2) (by simp) (fun f => f ∈ S.topologicalClosure)
    ?_ (fun _ _ _ _ _ => S.topologicalClosure.add_mem) S.isClosed_topologicalClosure
  intro c s hs hμs
  let L := ContinuousLinearMap.toSpanSingleton ℂ c
  have he : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp H 2 μ) =
      L.compLpL 2 μ (indicatorConstLp 2 hs hμs.ne (1 : ℂ)) := by
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_
      (L.coeFn_compLpL _).symm)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne)
      (c := (1 : ℂ))] with x hx
    by_cases h : x ∈ s <;> simp [hx, h, L]
  rw [he]
  apply map_mem_closure (L.compLpL 2 μ).continuous
    (scalarDense μ hμ 2 (by simp) (indicatorConstLp 2 hs hμs.ne (1 : ℂ)))
  rintro f ⟨g, hg⟩
  apply Submodule.subset_span
  refine ⟨g, c, (L.coeFn_compLpL f).trans ?_⟩
  filter_upwards [hg] with x hx
  rw [hx]
  rfl

end IndexGeometry.AN10.HaarIntegration
