import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_06
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Semigroups.Stone ExpandedFA.Unbounded
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open Set Filter Topology
open scoped NNReal
namespace FourVolumeAnalysis.AN09
open CoordinateOrbitSpec

private def datum (r : ℝ) : ℂ := ((1 + |r|)⁻¹ : ℝ)

private lemma datum_norm (r : ℝ) : ‖datum r‖ = (1 + |r|)⁻¹ := by
  rw [datum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma datum_mem : MemLp datum 2 volume := by
  have hc : Continuous datum := by
    unfold datum
    exact Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_id.abs).inv₀ (fun r => by simp; positivity))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have hi : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  apply hi.congr
  filter_upwards [] with r
  rw [datum_norm, Real.norm_eq_abs, Real.rpow_neg (by positivity),
    Real.rpow_two, inv_pow]

private lemma datum_out (x : Space) (hx : ⇑x =ᵐ[volume] datum) :
    ¬ MemLp (fun r : ℝ => (r : ℂ) * x r) 2 volume := by
  intro h
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) 2 volume := by
    apply ((Lp.memLp x).norm.add h.norm).ae_eq
    filter_upwards [hx] with r hr
    simp only [Pi.add_apply, hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, datum_norm]
    field_simp
  simpa using (memLp_const_iff (by norm_num) (by norm_num)).mp hone

private lemma phase_peak (t : ℝ) (ht : t ≠ 0) :
    ‖exponentialSymbol t (Real.pi / t) - 1‖ = 2 := by
  have eq : Complex.I * (t : ℂ) * ((Real.pi / t : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr ht)
  rw [exponentialSymbol, eq, Complex.exp_pi_mul_I]
  rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, norm_neg]
  norm_num

private lemma phase_distance (V : Space ≃ₗᵢ[ℂ] Space) (t : ℝ) (ht : t ≠ 0)
    (hv : ∀ f : Space, ⇑(V f) =ᵐ[volume] fun r => exponentialSymbol t r * f r) :
    ‖V.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ Space‖ = 2 := by
  let A := V.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ Space
  change ‖A‖ = 2
  apply le_antisymm
  · apply A.opNorm_le_bound (by norm_num)
    intro f
    change ‖V f - f‖ ≤ _
    simpa [two_mul] using norm_sub_le (V f) f
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have cp := (norm_nonneg A).trans hc.le
  have ho := isOpen_lt (continuous_const (y := c)) ((continuous_exponentialSymbol t).sub
    (continuous_const (y := (1 : ℂ)))).norm
  obtain ⟨a,b,hp,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (show c < ‖exponentialSymbol t (Real.pi / t) - 1‖ by
      rw [phase_peak t ht]; exact hc'))
  have fin : volume (Ioo a b) ≠ ⊤ := measure_Ioo_lt_top.ne
  let f : Space := indicatorConstLp 2 measurableSet_Ioo fin 1
  have rep := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
    (hμs := fin) (c := (1 : ℂ))
  have hf : f ≠ 0 := by
    intro he
    have he' : indicatorConstLp 2 measurableSet_Ioo fin (1 : ℂ) =
        indicatorConstLp 2 MeasurableSet.empty (by simp) (1 : ℂ) := by simpa [f] using he
    have hae := (indicatorConstLp_inj measurableSet_Ioo fin MeasurableSet.empty
      (by simp) one_ne_zero).mp he'
    exact (isOpen_Ioo.measure_pos volume ⟨_, hp⟩).ne' (ae_eq_empty.mp hae)
  have lower : ‖c • f‖ ≤ ‖A f‖ := by
    change ‖c • f‖ ≤ ‖V f - f‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_sub (V f) f, hv f, rep] with r hs hd he hi
    rw [hs, hd, Pi.sub_apply, Pi.smul_apply, he, ← sub_one_mul, norm_smul,
      norm_mul, Real.norm_eq_abs, abs_of_nonneg cp]
    by_cases hr : r ∈ Ioo a b
    · exact mul_le_mul_of_nonneg_right (le_of_lt (hab hr)) (norm_nonneg _)
    · change f r = _ at hi
      simp [hi, hr]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cp] at lower
  exact (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hf)).not_ge
    (lower.trans (A.le_opNorm f))

private lemma orbit_domain (U : UnitaryGroup Space) (Q : Operator ℂ Space Space)
    (hg : U.infinitesimalGenerator = Complex.I • Q) :
    (∀ (t : ℝ) (f : Space), U.operators t f ∈ Q.domain ↔ f ∈ Q.domain) ∧
    (∀ (t : ℝ) (f : Q.domain) (h : U.operators t f.val ∈ Q.domain),
      ‖GraphSpec.graphPoint Q ⟨U.operators t f.val, h⟩‖ = ‖GraphSpec.graphPoint Q f‖) := by
  have hm := U.orbit_mem_generator_domain
  have he := U.generator_orbit
  rw [hg] at hm he
  constructor
  · intro t f
    refine ⟨fun h => ?_, fun h => hm ⟨f, h⟩ t⟩
    change f ∈ (Complex.I • Q).domain
    simpa only [UnitaryGroup.neg_apply_cancel] using hm ⟨U.operators t f, h⟩ (-t)
  · intro t f h
    have hn := congrArg norm (he f t h)
    change ‖Complex.I • Q ⟨U.operators t f.val, h⟩‖ =
      ‖U.operators t (Complex.I • Q f)‖ at hn
    simp only [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul] at hn
    rw [graphNormLaw Q, graphNormLaw Q, hn, LinearIsometryEquiv.norm_map]

private lemma orbit_solutions (U : UnitaryGroup Space) (x : Space) (b : ℝ≥0) (hb : 0 < b) :
    MildSpec.IsMildSolution U.positive b x 0 (fun t => U.operators t x) ∧
    MildSpec.IsWeakSolution U.positive b x 0 (fun t => U.operators t x) := by
  have hz : IntegrableOn (0 : ℝ → Space) (Icc 0 (b : ℝ)) := integrableOn_zero
  have he : EqOn (fun t => U.operators t x) (MildSpec.duhamel U.positive x 0)
      (Icc 0 (b : ℝ)) := by
    intro t ht
    simp [MildSpec.duhamel, Real.coe_toNNReal t ht.1]
  exact ⟨⟨hb, hz, (U.continuous_orbit x).continuousOn, he⟩,
    ((duhamel_solution_concepts U.positive b hb x 0 hz).2.2.1 _).mpr he⟩

theorem coordinateOrbit : CoordinateOrbitSpec.statement := by
  let E := coordinatePVM (M := ℂ) (volume : Measure ℝ)
  let Q := PVMSpec.pvmIntegralValue E Complex.ofReal
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws E
  have hQ : measurableIntegral C Complex.ofReal = Q :=
    (hc C).2.2 _ Complex.measurable_ofReal
  have hs : SymmetricSpec.selfAdjoint Q := by
    rw [← hQ]
    exact ⟨measurableIntegral_dense C Complex.measurable_ofReal,
      (measurableIntegral_selfAdjoint C Complex.measurable_ofReal (fun _ => rfl)).symm⟩
  let U := spectralGroup C
  have hf : SpectralExponential Q U := ⟨E, C, hQ, fun _ => rfl⟩
  have hd := spectral_derivative Space Q U hs hf
  have hg := generator_eq_of_derivativeGraph U Q hd
  have hp (t : ℝ) (f : Space) :
      ⇑(U.operators t f) =ᵐ[volume] fun r => exponentialSymbol t r * f r :=
    bounded_integral_representative volume C _ (bounded_exponentialSymbol t) f
  obtain ⟨hm, hn⟩ := orbit_domain U Q hg
  obtain ⟨dom, act⟩ := multiplicationIntegralAction volume Complex.ofReal Complex.measurable_ofReal
  let x := datum_mem.toLp datum
  have hx : ⇑x =ᵐ[volume] datum := datum_mem.coeFn_toLp
  have hout : x ∉ Q.domain := fun h => datum_out x hx ((dom x).mp h)
  refine ⟨hs, dom, act, U, (stoneFormula_iff Q U).mpr hf, ⟨hd, hg⟩, U.continuous_orbit,
    hp, hm, hn, fun t ht => phase_distance _ t ht (hp t), x, hx, hout, orbit_solutions U x, ?_⟩
  rintro ⟨y, hy⟩
  exact hout ((mem_graph_iff _ _).mp ((hd x y).mp hy)).1

end FourVolumeAnalysis.AN09
