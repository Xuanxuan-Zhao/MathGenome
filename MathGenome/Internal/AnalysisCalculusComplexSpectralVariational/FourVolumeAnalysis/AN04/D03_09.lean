import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_09
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_08
open D12Complex D12Complex.LocalQuotientsArithmetic

namespace FourVolumeAnalysis.Nevanlinna
open Expected

private theorem expTranscendental :
    _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«TranscendentalMeromorphic» (fun z => sphereFinite (Complex.exp z)) := by
  have inj : Function.Injective sphereFinite := OnePoint.coe_injective
  have diff : Complex.exp 0 ≠ Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_zero, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨⟨?_, 0, Real.pi * Complex.I, fun h => diff (inj h)⟩, ?_⟩
  · have he : fill Complex.exp = fun z => sphereFinite (Complex.exp z) :=
      funext fun _ => fill_of_analyticAt analyticAt_cexp
    rw [← he]
    exact scalarMeromorphicOn_fill _ isOpen_univ _ fun _ _ => analyticAt_cexp.meromorphicAt
  rintro ⟨P, Q, hQ, h⟩
  have eval (z : ℂ) (hz : Q.eval z ≠ 0) : Complex.exp z = P.eval z / Q.eval z := by
    have e := congrFun h z
    rw [fill_of_analyticAt (f := fun w => P.eval w / Q.eval w) ((P.differentiable.analyticAt z).div
      (Q.differentiable.analyticAt z) hz)] at e
    exact inj e
  have many (b : ℂ) : Set.Infinite {z : ℂ | Complex.exp z = Complex.exp b ∧ Q.eval z ≠ 0} := by
    let t : ℂ := 2 * Real.pi * Complex.I
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hi : Function.Injective (fun n : ℤ => b + n * t) := by
      intro n m e
      exact_mod_cast mul_right_cancel₀ ht (add_left_cancel e)
    apply ((Set.infinite_range_of_injective hi).sdiff
      (Polynomial.finite_setOfPred_isRoot hQ)).mono
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact ⟨Complex.exp_periodic.int_mul n b, hn⟩
  have pq : P = Q := by
    apply P.eq_of_infinite_eval_eq Q
    apply (many 0).mono
    rintro z ⟨he, hz⟩
    exact (div_eq_one_iff_eq hz).mp ((eval z hz).symm.trans (he.trans Complex.exp_zero))
  obtain ⟨z, he, hz⟩ := (many (Real.pi * Complex.I)).nonempty
  apply diff
  rw [← he, eval z hz, pq, div_self hz, Complex.exp_zero]

theorem exponentialDefects_conditional (relation : Expected.defectRelation) :
    Expected.exponentialDefects := by
  classical
  let F : Map := fun z => sphereFinite (Complex.exp z)
  obtain ⟨bounds, _, total, omitted, _⟩ := relation F expTranscendental
  have full (a : RiemannSphere) (ha : a ∉ Set.range F) :
      _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«defect» F a = 1 ∧ _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«reducedDefect» F a = 1 := by
    have h := omitted a ha
    obtain ⟨_, hle, hu⟩ := bounds a
    exact ⟨h, le_antisymm hu (h ▸ hle)⟩
  have zero := full (sphereFinite 0) (by
    rintro ⟨z, hz⟩
    exact Complex.exp_ne_zero z (OnePoint.coe_injective hz))
  have inf := full sphereInfty (by
    rintro ⟨z, hz⟩
    exact OnePoint.coe_ne_infty (Complex.exp z) hz)
  refine ⟨zero, inf, ?_⟩
  intro a ha hi
  have disj : sphereFinite 0 ≠ sphereInfty := OnePoint.coe_ne_infty (0 : ℂ)
  have hs : (∑ x ∈ ({a, sphereFinite 0, sphereInfty} : Finset RiemannSphere),
      _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«reducedDefect» F x) ≤ 2 :=
    (le_iSup (fun s : Finset RiemannSphere => ∑ x ∈ s, _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«reducedDefect» F x)
      {a, sphereFinite 0, sphereInfty}).trans total
  rw [Finset.sum_insert (by simp [ha, hi]), Finset.sum_insert (by simp [disj]),
    Finset.sum_singleton, zero.2, inf.2, one_add_one_eq_two] at hs
  have hu : _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«reducedDefect» F a ≤ 0 := by
    by_contra! hp
    have h := EReal.add_lt_add_right_coe hp (1 + 1)
    have bad : (2 : EReal) < _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«reducedDefect» F a + 2 := by
      rw [EReal.coe_add, EReal.coe_one, one_add_one_eq_two, zero_add] at h
      exact h
    exact bad.not_ge hs
  obtain ⟨hl, hm, _⟩ := bounds a
  exact ⟨le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩

end FourVolumeAnalysis.Nevanlinna

theorem _root_.«FourVolumeAnalysis».«Nevanlinna».«exponentialDefects» : _root_.«FourVolumeAnalysis».«Nevanlinna».«Expected».«exponentialDefects» :=
  @_root_.«FourVolumeAnalysis».«Nevanlinna».«exponentialDefects_conditional» (@_root_.«FourVolumeAnalysis».«Nevanlinna».«defectRelation»)
