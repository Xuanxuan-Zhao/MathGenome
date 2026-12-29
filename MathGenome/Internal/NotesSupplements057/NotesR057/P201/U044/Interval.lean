import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.Interval
import MathGenome.Internal.LinearPDE.P201.Potential.GreenRepresentation
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! R057-P2-01-044. Complex Green representation on an interval. -/
open Set MeasureTheory Filter Topology P201Specs.GreenConstruction
noncomputable section
namespace NotesR057.P201.U044

private theorem extendDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {u v : ℝ → E}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (d : ∀ y ∈ Ioo a b, HasDerivAt u (v y) y) :
    ∀ y ∈ Icc a b, HasDerivWithinAt u (v y) (Icc a b) y := by
  intro y hy
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hab.ne]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) (convex_Ioo a b) isOpen_Ioo
  · rw [closure_Ioo hab.ne]
    exact fun z hz => (hu z hz).mono Ioo_subset_Icc_self
  · have h := (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous
    apply (h.continuousAt.tendsto.comp ((hv y hy).mono Ioo_subset_Icc_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (d z hz).hasFDerivAt.fderiv.symm

private theorem closedJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {u v w : ℝ → E}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (d : ∀ y ∈ Ioo a b, HasDerivAt u (v y) y)
    (e : ∀ y ∈ Ioo a b, HasDerivAt v (w y) y) :
    ContDiffOn ℝ 2 u (Icc a b) ∧ EqOn (derivWithin u (Icc a b)) v (Icc a b) ∧
      EqOn (derivWithin v (Icc a b)) w (Icc a b) := by
  have D := extendDeriv hab hu hv d
  have H := extendDeriv hab hv hw e
  have U := uniqueDiffOn_Icc hab
  have p : EqOn (derivWithin u (Icc a b)) v (Icc a b) :=
    fun y hy => (D y hy).derivWithin (U y hy)
  have q : EqOn (derivWithin v (Icc a b)) w (Icc a b) :=
    fun y hy => (H y hy).derivWithin (U y hy)
  refine ⟨(contDiffOn_succ_iff_derivWithin (n := 1) U).2
    ⟨fun y hy => (D y hy).differentiableWithinAt, by simp, ?_⟩, p, q⟩
  exact ((contDiffOn_one_iff_derivWithin U).2
    ⟨fun y hy => (H y hy).differentiableWithinAt, hw.congr q⟩).congr p

open P201.GreenConstruction

private theorem endpointSigns {a b x : ℝ} (ha : a < x) (hb : x < b) :
    outward a b x a = -(b-x)/(b-a) ∧ outward a b x b = -(x-a)/(b-a) := by
  have hab := ha.trans hb
  have U := uniqueDiffOn_Icc hab
  have l : HasDerivAt (intervalKernel a b x) ((b-x)/(b-a)) a := by
    have h := (((hasDerivAt_id' a).sub_const a).mul_const (b-x)).div_const (b-a)
    rw [one_mul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with y hy using intervalKernel_left hy.le
  have r : HasDerivAt (intervalKernel a b x) (-(x-a)/(b-a)) b := by
    have h := (((hasDerivAt_const b b).sub (hasDerivAt_id' b)).const_mul (x-a)).div_const (b-a)
    rw [zero_sub, mul_neg, mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hb] with y hy using intervalKernel_right hy.le
  simp [outward, hab.ne', l.hasDerivWithinAt.derivWithin (U a (left_mem_Icc.mpr hab.le)),
    r.hasDerivWithinAt.derivWithin (U b (right_mem_Icc.mpr hab.le))]
  ring

private theorem countPair {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) :
    IntegrableOn f ({a,b} : Set ℝ) Measure.count ∧
    (∫ y in ({a,b} : Set ℝ), f y ∂Measure.count) = f a + f b := by
  have h : IntegrableOn f ({a,b} : Set ℝ) Measure.count := by
    rw [← singleton_union]
    exact (integrableOn_singleton (hx := by simp)).union (integrableOn_singleton (hx := by simp))
  refine ⟨h, ?_⟩
  have e : ({a,b} : Set ℝ) = ↑({a,b} : Finset ℝ) := by simp
  rw [e] at h ⊢
  rw [setIntegral_finset _ h]
  simp [measureReal_def, hab.ne]

theorem interval : IntervalStatement := by
  intro a b x ha hb u v w hu hv hw d e F B
  have hab := ha.trans hb
  obtain ⟨c,p,q⟩ := closedJet hab hu hv hw d e
  obtain ⟨l,r⟩ := endpointSigns ha hb
  obtain ⟨bi,be⟩ := countPair hab B
  have fi : IntegrableOn F (Ioo a b) volume := by
    have fc : ContinuousOn F (Icc a b) :=
      (Complex.continuous_ofReal.comp (intervalKernel_continuous a b x)).continuousOn.mul hw.neg
    exact fc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨c,p,q,l,r,fi,bi,?_⟩
  rw [be]
  unfold B
  rw [l,r]
  have component (L : ℂ →L[ℝ] ℝ) :
      L (u x) = L ((∫ y in Ioo a b, F y) -
        (u a * ↑(-(b-x)/(b-a)) + u b * ↑(-(x-a)/(b-a)))) := by
    obtain ⟨cd,du,dv⟩ := closedJet hab (L.continuous.comp_continuousOn hu)
      (L.continuous.comp_continuousOn hv) (L.continuous.comp_continuousOn hw)
      (fun y hy => L.hasFDerivAt.comp_hasDerivAt y (d y hy))
      (fun y hy => L.hasFDerivAt.comp_hasDerivAt y (e y hy))
    have h := (_root_.P201.GreenRepresentation.interval a b x ha hb _ cd).2
    rw [map_sub, map_add, ← L.integral_comp_comm fi, mul_comm (u a), mul_comm (u b),
      ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm _ (L (u a)), mul_comm _ (L (u b))]
    refine h.trans (congrArg (· - _) ?_)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy' := Ioo_subset_Icc_self hy
    dsimp only
    rw [derivWithin_congr du (du hy'), dv hy']
    simp [F, ← Complex.real_smul]
  have repr : u x = (∫ y in Ioo a b, F y) -
      (u a * ↑(-(b-x)/(b-a)) + u b * ↑(-(x-a)/(b-a))) := by
    apply Complex.ext
    · exact component Complex.reCLM
    · exact component Complex.imCLM
  refine ⟨repr, repr.trans ?_⟩
  simp only [Complex.ofReal_div, Complex.ofReal_neg]
  ring

end NotesR057.P201.U044
