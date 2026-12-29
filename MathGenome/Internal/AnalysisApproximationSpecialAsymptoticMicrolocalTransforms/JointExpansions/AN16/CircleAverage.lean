import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CircleAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PeriodicFourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
open MeasureTheory AN06.Fourier
namespace JointExpansions.AN16.Geodesic
variable {n : ℕ}

local notation "ν" => (@AddCircle.haarAddCircle period periodPos)
local notation "μ" => (haar period n)

lemma orbit_cont (v : Frequency n) : Continuous (orbit v) :=
  continuous_pi fun i => continuous_zsmul (v i)

theorem geometry : Expected.geometry := by
  intro n _ v hv
  let p := (orbit v).rangeRestrict
  have hp : Continuous p := (orbit_cont v).subtype_mk _
  refine ⟨?_, isCompact_range (orbit_cont v),
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance, ?_⟩
  · intro t
    have h : orbit v (t : Param) = 0 ↔ (t : Param) = 0 := by
      constructor
      · intro ht
        have hd : addOrderOf (t : Param) ∣ 1 := by
          unfold Primitive at hv
          rw [← hv]
          exact Finset.dvd_gcd fun i _ => Int.natCast_dvd.mp
            (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (congrFun ht i))
        simpa [Nat.dvd_one.mp hd] using addOrderOf_nsmul_eq_zero (t : Param)
      · intro ht
        rw [ht, map_zero]
    rw [h, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, eq_comm]
  · constructor
    rintro ⟨_, t, rfl⟩
    change ((ν).map p).map (fun y => p t + y) = (ν).map p
    have hm : Measurable (fun y => p t + y) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hm hp.measurable]
    have he : (fun y => p t + y) ∘ p = p ∘ (fun y => t + y) := by
      ext1 y
      simp
    rw [he, ← Measure.map_map hp.measurable (measurePreserving_add_left ν t).measurable,
      (measurePreserving_add_left ν t).map_eq]

def travel (v : Frequency n) (z : X n × Param) := z.1 + orbit v z.2

lemma travel_mp (v : Frequency n) : MeasurePreserving (travel v) ((μ).prod ν) μ := by
  have hm : Measurable (travel v) :=
    (continuous_fst.add ((orbit_cont v).comp continuous_snd)).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  have eq (t : Param) : μ ((fun x => (x,t)) ⁻¹' (travel v ⁻¹' s)) = μ s :=
    (measurePreserving_add_right μ (orbit v t)).measure_preimage hs.nullMeasurableSet
  simp_rw [eq]
  simp

abbrev K (n : ℕ) := Lp ℂ 2 ((haar period n).prod ν)
def liftBase : H n →ₗᵢ[ℂ] K n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_fst
def liftTravel (v : Frequency n) : H n →ₗᵢ[ℂ] K n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (travel_mp v)

def avg (v : Frequency n) : H n →L[ℂ] H n :=
  (ContinuousLinearMap.adjoint liftBase.toContinuousLinearMap).comp
    (liftTravel v).toContinuousLinearMap

lemma contraction (v : Frequency n) (f : H n) : ‖avg v f‖ ≤ ‖f‖ := by
  refine le_trans ((ContinuousLinearMap.adjoint liftBase.toContinuousLinearMap).le_opNorm
    (liftTravel v f)) ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) liftBase.norm_toContinuousLinearMap_le

lemma fiber (v : Frequency n) (f : H n) (g : X n → ℂ) (hg : g =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, Integrable (fun t => g (x + orbit v t)) ν ∧
      avg v f x = ∫ t, g (x + orbit v t) ∂ν := by
  have hi : Integrable (g ∘ travel v) ((μ).prod ν) :=
    (travel_mp v).integrable_comp_of_integrable
      (((Lp.memLp f).integrable (by norm_num)).congr hg.symm)
  refine hi.prod_right_ae.and ?_
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((Lp.memLp (avg v f)).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => hi.integral_prod_left.integrableOn)
  intro s hs hfin
  let a : H n := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
  have ha : (a : X n → ℂ) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have he : inner ℂ a (avg v f) = ∫ x in s, avg v f x ∂μ := by
    simpa [a, RCLike.inner_apply'] using
      L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ (avg v f) hs (1 : ℂ) hfin.ne
  rw [← he, avg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (liftBase a) (liftTravel v f) = _
  rw [L2.inner_def, ← integral_indicator hs]
  have hm : MeasurePreserving (@Prod.fst (X n) Param) ((μ).prod ν) μ := measurePreserving_fst
  have hs' : MeasurableSet ((@Prod.fst (X n) Param) ⁻¹' s) := measurable_fst hs
  trans ∫ z, (Prod.fst ⁻¹' s).indicator (g ∘ travel v) z ∂(μ).prod ν
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving a hm,
      Lp.coeFn_compMeasurePreserving f (travel_mp v), hm.quasiMeasurePreserving.ae_eq_comp ha,
      (travel_mp v).quasiMeasurePreserving.ae_eq_comp hg] with z h1 h2 h3 h4
    change inner ℂ (liftBase a z) (liftTravel v f z) = _
    change liftBase a z = a z.1 at h1
    change liftTravel v f z = f (travel v z) at h2
    change a z.1 = _ at h3
    change g (travel v z) = f (travel v z) at h4
    rw [h1, h2, h3, ← h4]
    by_cases hz : z.1 ∈ s <;> simp [Set.indicator, hz]
  · rw [integral_prod _ (hi.indicator hs')]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, travel]

lemma interval (v : Frequency n) (f : H n) (g : X n → ℂ) (hg : g =ᵐ[μ] f) :
    ∀ᵐ x ∂μ,
      IntervalIntegrable (fun t : ℝ => g (x + orbit v (t : Param))) volume 0 period ∧
      avg v f x = period⁻¹ • ∫ t in (0 : ℝ)..period, g (x + orbit v (t : Param)) := by
  filter_upwards [fiber v f g hg] with x hx
  let b : Param → ℂ := fun t => g (x + orbit v t)
  have hi : Integrable b volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hx.1.smul_measure ENNReal.ofReal_ne_top
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le periodPos.out.le]
    simpa only [zero_add] using! (AddCircle.measurePreserving_mk period 0).integrable_comp_of_integrable hi
  · rw [hx.2, AddCircle.integral_haarAddCircle]
    congr 1
    simpa only [zero_add] using (AddCircle.intervalIntegral_preimage period 0 b).symm

lemma character (k v : Frequency n) (x : X n) (t : Param) :
    mode period n k (x + orbit v t) =
      mode period n k x * fourier (∑ i, k i * v i) t := by
  change (∏ i, fourier (k i) (x i + v i • t)) =
    (∏ i, fourier (k i) (x i)) * _
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib, ← mul_smul]
  congr 1
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, add_smul, AddCircle.toCircle_add,
      Circle.coe_mul]

lemma char_int (m : ℤ) :
    (∫ t : Param, fourier m t ∂ν) = if m = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := period) m) 0
  simpa [fourierCoeff, fourier_zero, -fourier_apply, Pi.single_apply, eq_comm] using h

lemma eigen (k v : Frequency n) :
    avg v (modeL2 period n k) =
      (if ∑ i, k i * v i = 0 then (1 : ℂ) else 0) • modeL2 period n k := by
  have he : (modeL2 period n k : X n → ℂ) =ᵐ[μ] mode period n k :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (mode period n k)
  apply Lp.ext
  filter_upwards [fiber v _ _ he.symm, he,
    Lp.coeFn_smul (if ∑ i, k i * v i = 0 then (1 : ℂ) else 0) (modeL2 period n k)]
    with x h h1 h2
  rw [h.2, h2, Pi.smul_apply, h1, smul_eq_mul]
  simp_rw [character]
  rw [integral_const_mul, char_int, mul_comm]

lemma diagonal (v : Frequency n) (f : H n) (k : Frequency n) :
    coefficient period n (avg v f) k =
      if ∑ i, k i * v i = 0 then coefficient period n f k else 0 := by
  let a : Frequency n → ℂ := fun l => if ∑ i, l i * v i = 0 then 1 else 0
  let b := modeL2 period n
  let c : H n →L[ℂ] ℂ := innerSL ℂ (b k)
  let d := c.comp (avg v)
  have agree (l : Frequency n) : d (b l) = (a k • c) (b l) := by
    change inner ℂ (b k) (avg v (modeL2 period n l)) =
      a k * inner ℂ (b k) (b l)
    rw [eigen, inner_smul_right]
    change a l * inner ℂ (b k) (b l) = _
    by_cases hl : k = l
    · rw [hl]
    · have ho : inner ℂ (b k) (b l) = 0 := (orthonormal_modeL2 period n).2 hl
      rw [ho, mul_zero, mul_zero]
  have hs := hasSum_torusFourierSeries period n f
  have he : d f = (a k • c) f := by
    apply (hs.mapL d).unique
    convert hs.mapL (a k • c) using 1
    funext l
    simp only [Function.comp_apply, map_smul, show modeL2 period n l = b l from rfl, agree]
  change inner ℂ (modeL2 period n k) (avg v f) =
    a k * inner ℂ (modeL2 period n k) f at he
  rw [AN19.Periodic.coeff_inner, AN19.Periodic.coeff_inner, he]
  simp [a, ite_mul]

theorem average : Expected.average := by
  intro n _ v _
  exact ⟨avg v, contraction v, interval v, diagonal v⟩

end JointExpansions.AN16.Geodesic
