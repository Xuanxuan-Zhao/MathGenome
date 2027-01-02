import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TomitaInclusion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Resolvent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.Integral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.WeightedUniqueness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant

noncomputable section
open Complex MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
open UnboundedNormalSpectralTheorem SpectralRepresentation
namespace IndexGeometry.AN10.D03
open Modular.Spec PositivePowers FormEquation.Spec ScalarStripIntegral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

private lemma root_resolvent (hE : E (Set.Iic 0) = 0) {θ : ℝ} (ht : |θ| < Real.pi)
    {x y : H} (hx : (x,y - exp (I*θ) • x) ∈ (measurableIntegral C ofReal).graph) :
    (x,C.integral (multiplier θ) y) ∈ (power C (1/2)).graph := by
  let l := exp (I*θ)
  let k : ℝ → ℂ := fun _ => l
  have hk : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable k :=
    ⟨measurable_const, ‖l‖, fun _ => le_rfl⟩
  have hc : C.integral k = l • 1 := by
    have h1 : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (fun _ : ℝ => (1 : ℂ)) :=
      ⟨measurable_const, ‖(1:ℂ)‖, fun _ => le_rfl⟩
    rw [show k = l • (fun _ : ℝ => (1 : ℂ)) by ext; simp [k], C.smul _ _ h1, C.one]
  have hy : (x,y) ∈ (measurableIntegral C (ofReal + k)).graph := by
    apply LinearPMap.le_graph_of_le (SpectralProductAndSumDomains.sum_le C measurable_ofReal hk.1)
    rw [RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C k hk, hc]
    obtain ⟨hd,he⟩ := (ExpandedFA.Unbounded.mem_graph_iff _ _).mp hx
    apply (ExpandedFA.Unbounded.mem_graph_iff _ _).mpr
    refine ⟨⟨hd, trivial⟩, ?_⟩
    change measurableIntegral C ofReal ⟨x,hd⟩ + l • x = y
    rw [he]
    exact sub_add_cancel _ _
  have hm := multiplier_bm ht
  have heq : power C (1/2) = measurableIntegral C (multiplier θ * (ofReal + k)) := by
    apply C.measurableIntegral_congr_ae _ _ (symbol_measurable _) (hm.1.mul (measurable_ofReal.add hk.1))
    intro v
    have hp : ∀ᵐ d ∂C.measure v, 0 < d := by
      rw [ae_iff]
      simp only [not_lt]
      exact (C.measure_apply v (Set.Iic 0) measurableSet_Iic).trans (by simp [hE])
    filter_upwards [hp] with d hd
    have hn : (d : ℂ) + l ≠ 0 := by
      intro h
      have e := eq_neg_of_add_eq_zero_left h
      have h1 := congrArg norm e
      simp [l, norm_exp, abs_of_pos hd] at h1
      have h2 := congrArg re e
      simp [l, exp_re] at h2
      have ht' := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl ht
      rw [Real.cos_abs, Real.cos_pi] at ht'
      linarith
    change symbol (1/2) d = (↑(Real.sqrt d) / ((d:ℂ) + l)) * ((d:ℂ) + l)
    rw [div_mul_cancel₀ _ hn, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd, ofReal_exp]
    simp [symbol, logSymbol, mul_comm]
  rw [heq]
  apply ((SpectralProductAndSumDomains.product_graph C hm.1 (measurable_ofReal.add hk.1) x _).mp ?_).2
  apply (mem_product_graph_iff _ _ _ _).mpr
  refine ⟨y,hy,?_⟩
  rw [RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C _ hm]
  exact (LinearPMap.mem_graph_iff _).mpr ⟨⟨y,trivial⟩,rfl,rfl⟩

private abbrev U (t : ℝ) := C.integral (symbol (I*t))

private lemma U_norm (t : ℝ) (x : H) : ‖U C t x‖ = ‖x‖ :=
  spectralOperator_norm (C.map Real.log Real.measurable_log) t x

private lemma U_cont (x : H) : Continuous (fun t => U C t x) :=
  continuous_spectralOperator (C.map Real.log Real.measurable_log) x

private lemma U_neg_cont {g : ℝ → H} (hg : Continuous g) :
    Continuous (fun t => U C (-t) (g t)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have ha := ((U_cont C (g s)).comp continuous_neg).tendsto s
  have hb : Filter.Tendsto (fun t => U C (-t) (g t - g s)) (nhds s) (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, U_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hg.tendsto s)
  simpa only [ContinuousAt, Function.comp_def, map_sub, sub_add_cancel, zero_add] using hb.add ha

private lemma compare_orbits (b a : H →L[ℂ] H) (v w : H)
    (he : ∀ θ : ℝ, |θ| < Real.pi →
      Integrable (conjugationKernel C θ b v) ∧
      (∫ t, conjugationKernel C θ b v t) = a (∫ t, vectorKernel C θ w t)) (t : ℝ) :
    U C (-t) (b (U C t v)) = a (U C (-t) w) := by
  let f := fun s => U C (-s) (b (U C s v)) - a (U C (-s) w)
  have hf : Continuous f := (U_neg_cont C (b.continuous.comp (U_cont C v))).sub
    (a.continuous.comp ((U_cont C w).comp continuous_neg))
  have hb : ∃ K : ℝ, ∀ s, ‖f s‖ ≤ K := by
    refine ⟨‖b‖ * ‖v‖ + ‖a‖ * ‖w‖, fun s => (norm_sub_le _ _).trans ?_⟩
    rw [U_norm]
    exact add_le_add (by simpa only [U_norm] using b.le_opNorm (U C s v))
      (by simpa only [U_norm] using a.le_opNorm (U C (-s) w))
  apply sub_eq_zero.mp
  refine weightedUniqueness f hf hb ?_ t
  intro θ ht
  obtain ⟨hi,eq⟩ := he θ ht
  have hv := vector_int C ht w
  have hfun : (fun s => weight θ s • f s) =
      fun s => conjugationKernel C θ b v s - a (vectorKernel C θ w s) := by
    funext s
    simp only [f, U, conjugationKernel, vectorKernel, ofReal_neg, mul_neg,
      smul_sub, map_smul]
    simp only [Complex.coe_smul]
  change (∫ s, weight θ s • f s) = 0
  rw [hfun, integral_sub hi (a.integrable_comp hv), a.integral_comp_comm hv, eq, sub_self]

private def sandwich (J : H ≃ₗᵢ⋆[ℂ] H) (a : H →L[ℂ] H) : H →L[ℂ] H :=
  (J.toContinuousLinearEquiv.arrowCongrSL J.toContinuousLinearEquiv) a

omit [CompleteSpace H] in
private lemma sandwich_apply (J : H ≃ₗᵢ⋆[ℂ] H) (ji : Function.Involutive J)
    (a : H →L[ℂ] H) (x : H) : sandwich J a x = J (a (J x)) := by
  change J (a (J.symm x)) = _
  rw [show J.symm x = J x from J.injective ((J.apply_symm_apply x).trans (ji x).symm)]

theorem tomitaInclusion : Spec.tomitaInclusion.{u} := by
  intro H _ _ _ M Ω h E C J D hE hd hs hp hi hj ha b hb t
  have ji := hj.2.2.2.1
  let T := sandwich J (U C (-t) * b * U C t)
  have hT (v : H) : T v = J (U C (-t) (b (U C t (J v)))) :=
    sandwich_apply J ji _ _
  have orbit (c : H →L[ℂ] H) (hc : c ∈ Set.centralizer (M : Set (Star.Spec.Operator H))) :
      T (c Ω) = c (J (U C (-t) (b Ω))) := by
    rw [hT]
    suffices Hc : U C (-t) (b (U C t (J (c Ω)))) = sandwich J c (U C (-t) (b Ω)) by
      rw [Hc, sandwich_apply J ji, ji]
    apply compare_orbits
    intro θ ht
    obtain ⟨hl,hr⟩ := abs_lt.mp ht
    obtain ⟨x,hx,hy⟩ := resolvent H M Ω h θ hl hr b hb
    obtain ⟨Y,hY,hyf⟩ := hy E C J hj ha
    obtain ⟨_,op,_,_,vec⟩ := spectralIntegral D C θ ⟨hs,hp,hi,rfl,ht⟩
    obtain ⟨hint,hop⟩ := (op b Y hyf).2 (J (c Ω))
    refine ⟨hint,?_⟩
    have hxS : (x.val Ω,star x.val Ω) ∈ S H M Ω := subset_closure ⟨x,rfl⟩
    rw [hj.2.2.2.2.2.2.2.2] at hxS
    obtain ⟨⟨u,v⟩,hu,he⟩ := hxS
    change (u,J v) = (x.val Ω,star x.val Ω) at he
    obtain ⟨rfl,hv⟩ := Prod.mk.inj he
    rw [hd] at hx
    have hv' := (power C (1/2)).mem_graph_snd_inj hu (root_resolvent C hE ht hx) rfl
    have comm : star x.val (c Ω) = c (star x.val Ω) :=
      congrArg (fun A : H →L[ℂ] H => A Ω)
        (Set.mem_centralizer_iff.mp hc _ (star_mem (s := M) x.property))
    apply smul_right_injective H (Complex.exp_ne_zero (-I * θ / 2))
    dsimp only
    rw [← hop, ← map_smul, ← (vec (b Ω)).2, hY, ji, comm, sandwich_apply J ji, ← hv', hv]
  have hmem : T ∈ (M : Set (Star.Spec.Operator H)) := by
    rw [(C05.isVonNeumann_iff_bicommutant H M).mp h.1, Set.mem_centralizer_iff]
    intro d hd'
    have dense := (polar H M Ω h).2.2.2.1
    apply ContinuousLinearMap.ext
    intro z
    exact congrFun (Continuous.ext_on dense (d*T).continuous (T*d).continuous (by
      rintro _ ⟨c,hc,rfl⟩
      change d (T (c Ω)) = T ((d*c) Ω)
      rw [orbit c hc, orbit (d*c) (Set.mul_mem_centralizer hd' hc)]
      rfl)) z
  refine ⟨⟨T,hmem⟩,fun v => ?_⟩
  simpa only [U, ofReal_neg, mul_neg] using hT v

end IndexGeometry.AN10.D03
