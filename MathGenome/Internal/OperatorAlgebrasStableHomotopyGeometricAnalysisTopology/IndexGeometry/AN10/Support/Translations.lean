import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Translations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HaarIntegration

noncomputable section
namespace IndexGeometry.AN10.Translations
open MeasureTheory Haar D11.Ch21 Filter
open scoped ENNReal Topology
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

include hμ in
private theorem orbit (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (ht : p ≠ ∞)
    (T : G → ScalarLp μ p → ScalarLp μ p) (hi : ∀ t, Isometry (T t))
    (A B : G × G → G) (ha : Continuous A) (hb : Continuous B)
    (hba : ∀ t x, B (t,A (t,x)) = x)
    (c : G → ℝ) (hc : Continuous c)
    (he : ∀ (f : ScalarLp μ p) (g : Cc G), ⇑f =ᵐ[μ] ⇑g →
      ∀ t, ⇑(T t f) =ᵐ[μ] fun x => c t • g (A (t,x))) :
    ∀ f, Continuous (fun t => T t f) := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  suffices Continuous (fun z : ScalarLp μ p × G => T z.2 z.1) from
    fun f => this.comp (continuous_const.prodMk continuous_id)
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1
    (HaarIntegration.scalarDense μ hμ p ht) ?_ (fun t => (hi t).lipschitzWith)
  rintro f ⟨g,hg⟩
  change Continuous (fun t => T t f)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp.out).ne'
  have hpos := ENNReal.toReal_pos hp0 ht
  let F : G → G → ℂ := fun t x => c t • g (A (t,x))
  have hf : Continuous (Function.uncurry F) :=
    (hc.comp continuous_fst).smul (g.continuous.comp ha)
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨K,hkc,hK⟩ := exists_compact_mem_nhds t
  let S := B '' (K ×ˢ tsupport g)
  have hs : IsCompact S := (hkc.prod g.hasCompactSupport).image hb
  have hz (r x : G) (hr : r ∈ K) (hx : x ∉ S) : F r x = 0 := by
    have : g (A (r,x)) = 0 := by
      by_contra hn
      exact hx ⟨(r,A (r,x)), ⟨hr,subset_tsupport g hn⟩, hba r x⟩
    simp [F,this]
  let D := fun r x => ‖F r x - F t x‖ ^ p.toReal
  have hd : Continuous (Function.uncurry D) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm.rpow_const
      (fun _ => Or.inr hpos.le)
  have hI := continuousOn_integral_of_compact_support (μ := μ) (s := K)
    (f := D) hs hd.continuousOn (by
      intro r x hr hx
      simp [D,hz r x hr hx,hz t x (mem_of_mem_nhds hK) hx,Real.zero_rpow hpos.ne'])
  have hdist (r : G) :
      dist (T r f) (T t f) = (∫ x, D r x ∂μ) ^ p.toReal⁻¹ := by
    rw [dist_eq_norm, Lp.norm_def, (Lp.memLp _).eLpNorm_eq_integral_rpow_norm hp0 ht,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (T r f) (T t f), he f g hg r, he f g hg t] with x hx hy hw
    simp only [hx,Pi.sub_apply,hy,hw,D,F]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh : ContinuousAt (fun r => dist (T r f) (T t f)) t := by
    simp_rw [hdist]
    exact (hI.continuousAt hK).rpow_const (Or.inr (by positivity))
  simpa using hh.tendsto

theorem leftOrbits : Spec.leftOrbits.{u} := by
  intro G _ _ _ _ _ μ hμ p _ ht
  have hi := fun t => (leftTranslation μ hμ p t).isometry
  refine ⟨hi, orbit μ hμ p ht (fun t => leftTranslation μ hμ p t) hi
    (fun z => z.1⁻¹ * z.2) (fun z => z.1 * z.2)
    (continuous_fst.inv.mul continuous_snd) (continuous_fst.mul continuous_snd)
    (by intros; simp) (fun _ => 1) continuous_const ?_⟩
  intro f g hg t
  have hm : MeasurePreserving (fun x => t⁻¹ * x) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  simp only [one_smul]
  exact (leftTranslation_ae μ hμ p t f).trans (hm.quasiMeasurePreserving.ae_eq_comp hg)

omit [Group G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem l1dist (f g : ScalarLp μ 1) :
    dist f g = ∫ x, ‖f x - g x‖ ∂μ := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub f g).fun_comp norm)

theorem rightOrbits : Spec.rightOrbits.{u} := by
  intro G _ _ _ _ _ μ hμ
  have hi (t : G) : Isometry (rightTranslation μ hμ t) := by
    apply Isometry.of_dist_eq
    intro f g
    have hp := (delta_spec μ hμ t).1
    rw [l1dist, l1dist]
    calc
      _ = ∫ x, (delta μ t)⁻¹ * ‖f (x * t⁻¹) - g (x * t⁻¹)‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [rightTranslation_ae μ hμ t f, rightTranslation_ae μ hμ t g]
          with x hf hg
        rw [hf, hg, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      _ = _ := by
        rw [integral_const_mul, (HaarIntegration.changes μ hμ
          (fun x => ‖f x - g x‖)).2.1 t, smul_eq_mul, inv_mul_cancel_left₀ hp.ne']
  refine ⟨hi, orbit μ hμ 1 ENNReal.one_ne_top (rightTranslation μ hμ) hi
    (fun z => z.2 * z.1⁻¹) (fun z => z.2 * z.1)
    (continuous_snd.mul continuous_fst.inv) (continuous_snd.mul continuous_fst)
    (by intros; simp) (fun t => (delta μ t)⁻¹)
    ((ModularProperties.continuous μ hμ).inv₀ (fun t => (delta_spec μ hμ t).1.ne')) ?_⟩
  intro f g hg t
  have hm : QuasiMeasurePreserving (fun x => x * t⁻¹) μ μ := by
    refine ⟨(continuous_id.mul_const t⁻¹).measurable, ?_⟩
    change ModularFunction.rightTranslatedMeasure μ t ≪ μ
    rw [((ModularFunction.factor_iff_measure_eq μ t _).mp
      (ModularFunction.modularFunction_spec μ hμ t)).2]
    exact Measure.smul_absolutelyContinuous
  exact (rightTranslation_ae μ hμ t f).trans
    ((hm.ae_eq_comp hg).fun_comp (fun z => (delta μ t)⁻¹ • z))

theorem cutoffs : Spec.cutoffs.{u} := by
  intro G _ _ _ _ _ μ hμ
  refine Classical.axiomOfChoice (r := fun (V : OrderDual {W : Set G // W ∈ 𝓝 (1 : G)}) (f : Cc G) =>
    tsupport f ⊆ (OrderDual.ofDual V).val ∧ (∀ x, ∃ r : ℝ, 0 ≤ r ∧ f x = (r : ℂ)) ∧
    (∫ x, f x ∂μ) = 1) ?_
  intro V
  obtain ⟨U,hUV,hU,h1⟩ := mem_nhds_iff.mp (OrderDual.ofDual V).property
  obtain ⟨g,hg,hk,hs,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := (1 : G))) hU (Set.singleton_subset_iff.mpr h1)
  have hne : (⟨g,hk⟩ : D11.Ch19.Cc G ℝ) ≠ 0 := by
    intro he
    have he' : g 1 = 0 := congrArg (fun f : D11.Ch19.Cc G ℝ => f 1) he
    exact one_ne_zero ((hg (Set.mem_singleton (1 : G))).symm.trans he')
  let a := ∫ x, g x ∂μ
  have ha : 0 < a := (HaarPositiveOpen.integral_pos μ (.inl hμ) ⟨g,hk⟩
    (fun x => (hb x).1) hne).2
  let f : G → ℂ := fun x => ↑(a⁻¹ * g x)
  have hf : Continuous f := Complex.continuous_ofReal.comp (continuous_const.mul g.continuous)
  have hsub : tsupport f ⊆ tsupport g :=
    tsupport_comp_subset (g := fun y : ℝ => (↑(a⁻¹ * y) : ℂ)) (by simp) g
  refine ⟨⟨⟨f,hf⟩, hk.of_isClosed_subset (isClosed_tsupport _) hsub⟩,
    hsub.trans (hs.trans hUV), fun x => ⟨_, mul_nonneg (inv_pos.mpr ha).le (hb x).1, rfl⟩, ?_⟩
  change (∫ x, (↑(a⁻¹ * g x) : ℂ) ∂μ) = 1
  rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one]

end IndexGeometry.AN10.Translations
