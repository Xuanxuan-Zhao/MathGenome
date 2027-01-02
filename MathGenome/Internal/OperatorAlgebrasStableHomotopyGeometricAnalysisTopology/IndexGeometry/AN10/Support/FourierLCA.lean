import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FourierLCA
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PontryaginDuality
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.PlancherelAndInversion
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.FourierLCA
open MeasureTheory Haar HaarIntegration Filter FourierAN06.LCA
open scoped ZeroAtInfty ComplexConjugate InnerProductSpace Topology
open private conv kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Convolution
open private construct compactInt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private lemma mulNorm {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (m : Measure X) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (a : C₀(X, ℂ)) (M : ScalarLp m 2 →L[ℂ] ScalarLp m 2)
    (h : ∀ y, ⇑(M y) =ᵐ[m] fun χ => a χ * y χ) : ‖M‖ = ‖a‖ := by
  apply le_antisymm
  · apply M.opNorm_le_bound (norm_nonneg _)
    intro y
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h y] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (a.toBCF.norm_coe_le_norm x) (norm_nonneg _)
  change ‖a.toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  change ‖a x‖ ≤ _
  by_contra! hx
  obtain ⟨r,hr,hrx⟩ := exists_between hx
  obtain ⟨K,hK,hxK,hs⟩ := exists_compact_subset
    (isOpen_lt (continuous_const (y := r)) a.continuous.norm) (show x ∈ _ from hrx)
  have hp : 0 < m K := (isOpen_interior.measure_pos m ⟨x,hxK⟩).trans_le
    (measure_mono interior_subset)
  have hf : m K ≠ ⊤ := hK.measure_lt_top.ne
  let y := indicatorConstLp 2 hK.measurableSet hf (1 : ℂ)
  have hy : 0 < ‖y‖ := by
    unfold y
    rw [norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _
  have le : ‖r • y‖ ≤ ‖M y‖ := by
    have e : ⇑y =ᵐ[m] K.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [e,h y,Lp.coeFn_smul r y] with t ht hm he
    rw [hm,he,Pi.smul_apply,norm_smul,Real.norm_of_nonneg ((norm_nonneg _).trans hr.le),
      norm_mul]
    by_cases htK : t ∈ K
    · exact mul_le_mul_of_nonneg_right (le_of_lt (show r < ‖a t‖ from hs htK)) (norm_nonneg _)
    · simp [ht,htK]
  rw [norm_smul, Real.norm_of_nonneg ((norm_nonneg _).trans hr.le)] at le
  exact (mul_lt_mul_of_pos_right hr hy).not_ge (le.trans (M.le_opNorm y))

private lemma regCont : StronglyContinuous (leftRegular μ hμ) :=
  (Translations.leftOrbits μ hμ 2 (by simp)).2

private lemma regConv (f g : Cc G) (x b : ScalarLp μ 2)
    (hx : ⇑x =ᵐ[μ] ⇑g) (hb : ⇑b =ᵐ[μ] ⇑(conv μ hμ f g)) :
    (∫ t, f t • leftRegular μ hμ t x ∂μ) = b := by
  apply ext_inner_left ℂ
  intro z
  induction z using (scalarDense μ hμ 2 (by simp)).induction with
  | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | mem z hz =>
    obtain ⟨k,hk⟩ := hz
    let A := fun p : G × G => (f p.2 * g (p.2⁻¹*p.1)) * conj (k p.1)
    have ha : Continuous A :=
      ((f.continuous.comp continuous_snd).mul
        (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).mul
        (k.continuous.comp continuous_fst).star
    have hs := kernel f g A (fun s t h => by simp [A,h])
    have swap := (fubini μ hμ μ hμ A ha hs).2.2.2.2
    have e := (innerSL ℂ z).integral_comp_comm
      (compactInt μ hμ _ (regCont μ hμ) f x)
    refine e.symm.trans (Eq.trans ?_ (swap.symm.trans ?_))
    · apply integral_congr_ae
      filter_upwards with t
      rw [innerSL_apply_apply, inner_smul_right, L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      have ht := leftTranslation_ae μ hμ 2 t x
      have ht' : ⇑(leftRegular μ hμ t x) =ᵐ[μ] fun s => g (t⁻¹*s) :=
        ht.trans ((show MeasurePreserving (fun s => t⁻¹*s) μ μ from
          ⟨(continuous_const_mul _).measurable,
          D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩).quasiMeasurePreserving.ae hx)
      filter_upwards [ht',hk] with s h1 h2
      simp [A,h1,h2, RCLike.inner_apply, mul_assoc]
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hb,hk] with s h1 h2
      rw [h1,h2, RCLike.inner_apply]
      exact integral_mul_const (μ := μ) (conj (k s)) (fun t => f t * g (t⁻¹*s))

private lemma pass {X : Type u} [TopologicalSpace X] {m : Measure X}
    {a : ℕ → C₀(X, ℂ)} {b c : ℕ → ScalarLp m 2}
    {A : C₀(X, ℂ)} {B C : ScalarLp m 2}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ n, ⇑(c n) =ᵐ[m] fun t => a n t * b n t) :
    ⇑C =ᵐ[m] fun t => A t * B t := by
  obtain ⟨i,hi,ei⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  obtain ⟨j,hj,ej⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hc.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [ei,ej,ae_all_iff.mpr h] with t h1 h2 h3
  have he : LipschitzWith 1 (fun a : C₀(X, ℂ) => a t) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := x.toBCF) (g := y.toBCF) t
  have ht := ((he.continuous.continuousAt.tendsto.comp ha).comp
    (hi.tendsto_atTop.comp hj.tendsto_atTop)).mul (h1.comp hj.tendsto_atTop)
  exact tendsto_nhds_unique h2 (ht.congr (fun n => (h3 (i (j n))).symm))

private lemma compactCase [μ.IsHaarMeasure] [μ.Regular]
    {m : Measure (PontryaginDual G)} (T : ScalarLp μ 2 ≃ₗᵢ[ℂ] ScalarLp m 2)
    (ht : Specs.FourierAN06.LCA.agreesWithFourierIntegral μ m T.toLinearIsometry)
    (f g : Cc G) (x : ScalarLp μ 2) (hx : ⇑x =ᵐ[μ] ⇑g) :
    ⇑(T (∫ t, f t • leftRegular μ hμ t x ∂μ)) =ᵐ[m]
      fun χ => fourierIntegral μ f χ * T x χ := by
  let b := conv μ hμ f g
  have mem (a : Cc G) : MemLp a 2 μ :=
    a.continuous.memLp_of_hasCompactSupport a.hasCompactSupport
  have xg : x = (mem g).toLp g := Lp.ext (hx.trans (mem g).coeFn_toLp.symm)
  rw [regConv μ hμ f g x _ hx (mem b).coeFn_toLp,xg]
  have hab : convolution μ ((f.integrable (μ := μ)).toL1 f)
      ((g.integrable (μ := μ)).toL1 g) =ᵐ[μ] ⇑b :=
    ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.convolution_ae_of_continuous_compact
      μ f.continuous f.hasCompactSupport g.continuous g.hasCompactSupport
  have prod (χ : PontryaginDual G) :
      fourierIntegral μ b χ = fourierIntegral μ f χ * fourierIntegral μ g χ := by
    exact (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ hab) χ).symm.trans
      ((fourier_convolution μ χ _ _).trans (congrArg₂ (· * ·)
        (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ (f.integrable (μ := μ)).coeFn_toL1) χ)
        (congrFun (AN06.Groups.fourier_eq_of_ae_eq _ (g.integrable (μ := μ)).coeFn_toL1) χ)))
  refine (ht b b.integrable (mem b)).trans ?_
  have hg : ⇑(T ((mem g).toLp g)) =ᵐ[m] fourierIntegral μ g := ht g g.integrable (mem g)
  filter_upwards [hg] with χ hχ
  rw [hχ]
  exact prod χ

private lemma transfer [μ.IsHaarMeasure] [μ.Regular]
    {m : Measure (PontryaginDual G)} (T : ScalarLp μ 2 ≃ₗᵢ[ℂ] ScalarLp m 2)
    (ht : Specs.FourierAN06.LCA.agreesWithFourierIntegral μ m T.toLinearIsometry)
    (R : ScalarLp μ 1 →L[ℂ] ScalarLp μ 2 →L[ℂ] ScalarLp μ 2)
    (hr : ∀ f x, R f x = ∫ t, f t • leftRegular μ hμ t x ∂μ)
    (f : ScalarLp μ 1) (x : ScalarLp μ 2) :
    ⇑(T (R f x)) =ᵐ[m] fun χ => fourierC0 μ f χ * T x χ := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp (scalarDense μ hμ 1 (by simp) f)
  obtain ⟨b,hb,tb⟩ := mem_closure_iff_seq_limit.mp (scalarDense μ hμ 2 (by simp) x)
  have hc : Continuous (fun p : ScalarLp μ 1 × ScalarLp μ 2 => T (R p.1 p.2)) := by fun_prop
  refine pass (((fourierC0 μ).continuous.tendsto f).comp ta)
    ((T.continuous.tendsto x).comp tb)
    ((hc.tendsto (f,x)).comp (ta.prodMk_nhds tb)) ?_
  intro n
  obtain ⟨g,hg⟩ := ha n
  obtain ⟨k,hk⟩ := hb n
  change ⇑(T (R (a n) (b n))) =ᵐ[m] fun χ => fourierC0 μ (a n) χ * T (b n) χ
  have e : R (a n) (b n) = ∫ t, g t • leftRegular μ hμ t (b n) ∂μ := by
    rw [hr]
    apply integral_congr_ae
    filter_upwards [hg] with t h
    rw [h]
  rw [e]
  have ef : ⇑(fourierC0 μ (a n)) = fourierIntegral μ g :=
    AN06.Groups.fourier_eq_of_ae_eq _ hg
  simp only [ef]
  exact compactCase μ hμ T ht g k _ hk

theorem coordinates : Spec.coordinates.{u} := by
  refine ⟨pontryaginDuality, bidualHaarNormalization, plancherelAndInversion, ?_⟩
  intro G _ _ _ _ _ μ hμ
  let : μ.Regular := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let : μ.IsHaarMeasure := {
    map_mul_left_eq_self := D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ
    open_pos := fun U ho hn => (D11.Ch21.HaarPositiveOpen.positive_open μ (.inl hμ) U ho hn).ne'
  }
  obtain ⟨m,hm,_⟩ := existsUnique_compatibleDualHaar μ
  let : m.IsHaarMeasure := hm.1
  obtain ⟨T,ht,_⟩ := (plancherelAndInversion μ m hm).1
  obtain ⟨R,hr,_⟩ := construct μ hμ _ (regCont μ hμ)
  refine ⟨inferInstance,inferInstance,m,hm,T,fourierC0 μ,R,ht,denseRange_fourierC0 μ,
    norm_fourierC0_le μ,fun _ _ => rfl,hr,?_⟩
  intro f
  have he := transfer μ hμ T ht R hr f
  let M := T.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((R f).comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have eq (y : ScalarLp m 2) : M y = T (R f (T.symm y)) := rfl
  have eq' (x : ScalarLp μ 2) : T (R f x) = M (T x) := by rw [eq,T.symm_apply_apply]
  have mul (y : ScalarLp m 2) : ⇑(M y) =ᵐ[m] fun χ => fourierC0 μ f χ * y χ := by
    rw [eq]
    simpa only [T.apply_symm_apply] using he (T.symm y)
  have hn := mulNorm m (fourierC0 μ f) M mul
  refine ⟨he, Eq.trans ?_ hn, M, mul, eq', hn⟩
  apply le_antisymm
  · apply (R f).opNorm_le_bound (norm_nonneg _)
    intro x
    rw [← T.norm_map (R f x), eq']
    simpa only [T.norm_map] using M.le_opNorm (T x)
  · apply M.opNorm_le_bound (norm_nonneg _)
    intro y
    rw [eq,T.norm_map]
    simpa only [T.symm.norm_map] using (R f).le_opNorm (T.symm y)

end IndexGeometry.AN10.FourierLCA
