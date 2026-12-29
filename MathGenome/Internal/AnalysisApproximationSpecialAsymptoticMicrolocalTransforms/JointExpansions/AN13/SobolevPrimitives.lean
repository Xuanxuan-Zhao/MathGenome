import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SobolevPrimitives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace JointExpansions.AN13.Sobolev

variable {a b : ℝ} {f g u : ℝ → ℝ} {n : ℕ}

private lemma transfer (he : EqOn u f (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt f (g t) t) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (g t) t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd ⊢
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht h
  exact ht.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds h.1 h.2)
    fun _ hz => he hz)

private lemma remainder {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ t in a..x, ((x - t)^n / (Nat.factorial n : ℝ)) * g t) =
      ∫ t in Icc a b, kernel (n+1) x t * g t := by
  rw [intervalIntegral.integral_of_le hx.1, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← setIntegral_congr_set Ico_ae_eq_Icc]
  trans ∫ t in Ico a x, kernel (n+1) x t * g t
  · apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    cases n with
    | zero => simp [kernel, ht.2]
    | succ n => simp [kernel, max_eq_left (sub_nonneg.mpr ht.2.le)]
  · symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (show Ico a x ⊆ Icc a b from fun t ht => ⟨ht.1, ht.2.le.trans hx.2⟩)
    intro t ht
    have hn : ¬t < x := fun h => ht.2 ⟨ht.1.1, h⟩
    cases n with
    | zero => simp [kernel, hn]
    | succ n => simp [kernel, max_eq_right (sub_nonpos.mpr (le_of_not_gt hn))]

private lemma expandAt (hab : a < b) (h : Regular a b n f g)
    {x : ℝ} (hx : x ∈ Icc a b) (hax : a < x) :
    f x - taylorWithinEval f n (Icc a b) a x =
      ∫ t in a..x, ((x - t)^n / (Nat.factorial n : ℝ)) * g t := by
  have sub : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  have eqD (j : ℕ) (hj : j ≤ n) :
      EqOn (iteratedDerivWithin j f (uIcc a x)) (iteratedDerivWithin j f (Icc a b))
        (uIcc a x) := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset sub (uniqueDiffOn_uIcc hax.ne) (uniqueDiffOn_Icc hab)
        (h.1.of_le (m := (j : WithTop ℕ∞)) (by exact_mod_cast hj)) hy]
  have ac := (h.2.1.mono (show uIcc a x ⊆ uIcc a b by
    rw [uIcc_of_le hab.le]; exact sub)).congr (eqD n le_rfl).symm
  have t := taylor_integral_remainder_of_absolutelyContinuous (h.1.mono sub) ac
  have pol : taylorWithinEval f n (Icc a b) a x = taylorWithinEval f n (uIcc a x) a x := by
    rw [taylor_within_apply, taylor_within_apply]
    exact Finset.sum_congr rfl fun j hj => by
      rw [eqD j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) left_mem_uIcc]
  rw [pol, t, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have e := eqD n le_rfl
  rw [uIcc_of_le hx.1] at e ⊢
  have d := transfer e (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hx.2) h.2.2)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at d ⊢
  apply integral_congr_ae
  filter_upwards [d, ae_restrict_mem measurableSet_Ioo] with y dy hy
  simp only [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2), dy.deriv]

theorem expansion : expansionSpec := by
  intro a b hab n p hp f g hg h x hx
  rw [← remainder hx]
  have he : f x - taylorWithinEval f n (Icc a b) a x =
      ∫ t in a..x, ((x - t)^n / (Nat.factorial n : ℝ)) * g t := by
    rcases hx.1.eq_or_lt with rfl | ha
    · simp [taylorWithinEval_self]
    exact expandAt hab h hx ha
  rw [sub_eq_iff_eq_add.mp he, add_comm, taylor_within_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_eq_mul, div_eq_mul_inv, mul_comm ((Nat.factorial j : ℝ)⁻¹)]

private def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, f t

private lemma primitiveDeriv (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    DifferentiableOn ℝ (primitive a f) (Icc a b) ∧
    EqOn (derivWithin (primitive a f) (Icc a b)) f (Icc a b) := by
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (primitive a f) (f x) (Icc a b) x := by
    let _ : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hi : IntervalIntegrable f volume a x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact hf.mono (Icc_subset_Icc le_rfl hx.2)
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)
  exact ⟨fun x hx => (hd x hx).differentiableWithinAt,
    fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx)⟩

private lemma primitiveSmooth (hab : a < b) (hf : ContDiffOn ℝ n f (Icc a b)) :
    ContDiffOn ℝ (n+1 : ℕ) (primitive a f) (Icc a b) := by
  obtain ⟨hd, he⟩ := primitiveDeriv hab hf.continuousOn
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨hd, by simp, hf.congr (fun _ hx => he hx)⟩

private lemma primitiveJet (hab : a < b) (hf : ContinuousOn f (Icc a b)) (j : ℕ) :
    EqOn (iteratedDerivWithin (j+1) (primitive a f) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) (Icc a b) := by
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr (primitiveDeriv hab hf).2

theorem realization : realizationSpec := by
  intro a b hab n p hp g hg
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  induction n with
  | zero =>
    have hi : IntervalIntegrable g volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (hg.integrable hp)
    have ac : AbsolutelyContinuousOnInterval (primitive a g) a b :=
      hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    refine ⟨primitive a g, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_zero, contDiffOn_zero, uIcc_of_le hab.le] using ac.continuousOn
    · simpa only [iteratedDerivWithin_zero] using ac
    · rw [iteratedDerivWithin_zero, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hi.ae_hasDerivAt_integral] with x hx h
      exact hx (by rwa [uIcc_of_le hab.le]) a left_mem_uIcc
    · intro j hj
      simp [Nat.eq_zero_of_le_zero hj, primitive]
    · intro hc
      have h0 : ContDiffOn ℝ (0 : ℕ) g (Icc a b) := by simpa using hc
      refine ⟨primitiveSmooth hab h0, ?_⟩
      simpa only [zero_add, iteratedDerivWithin_one] using (primitiveDeriv hab hc).2
  | succ n ih =>
    obtain ⟨f, hf, hz, hs⟩ := ih
    have he := primitiveJet hab hf.1.continuousOn
    refine ⟨primitive a f, ⟨primitiveSmooth hab hf.1, ?_, transfer (he n) hf.2.2⟩, ?_, ?_⟩
    · apply hf.2.1.congr
      rw [uIcc_of_le hab.le]
      exact (he n).symm
    · intro j hj
      cases j with
      | zero => simp [primitive]
      | succ j => exact (he j ha).trans (hz j (Nat.le_of_succ_le_succ hj))
    · intro hc
      exact ⟨primitiveSmooth hab (hs hc).1, (he (n+1)).trans (hs hc).2⟩

end JointExpansions.AN13.Sobolev
