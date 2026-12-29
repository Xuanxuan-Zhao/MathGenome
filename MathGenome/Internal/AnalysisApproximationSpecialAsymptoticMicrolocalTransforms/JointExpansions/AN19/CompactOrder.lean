import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
namespace JointExpansions.AN19.CompactOrder

lemma weightedMemLp {n : ℕ} {f : E n → ℂ} (hf : Continuous f)
    {C M N : ℝ} (hb : ∀ ξ, ‖f ξ‖ ≤ C * rho ξ ^ M)
    (hN : M + n / 2 < N) :
    MemLp (sobolevWeight (-N) f) 2 (euclideanVolume n) := by
  have hc : Continuous (sobolevWeight (-N) f) := by
    unfold sobolevWeight rho
    exact Continuous.smul (Continuous.rpow_const (by fun_prop)
      (fun x => Or.inl (by positivity))) hf
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hd : (Module.finrank ℝ (E n) : ℝ) < 2 * (N - M) := by
    simp only [E, finrank_euclideanSpace, Fintype.card_fin]
    linarith
  unfold euclideanVolume
  refine ((integrable_rpow_neg_one_add_norm_sq (μ := volume) hd).const_mul (C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hx : 0 < rho x := by unfold rho; positivity
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (C * rho x ^ (-N + M)) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [sobolevWeight, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
        Real.rpow_add hx, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hb x) (Real.rpow_nonneg hx.le _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.rpow_div_two_eq_sqrt _ (by positivity)]
      rw [show (-N + M) * (↑(2 : ℕ) : ℝ) = -(2 * (N - M)) by push_cast; ring]
      <;> rfl

theorem compact : Expected.compact := by
  intro n u h C M hb
  obtain ⟨T, ht, _, hi, _, hs, _⟩ := CompactTransform.compact u h
  refine ⟨T, ht, fun N hN => ?_⟩
  have hr : isSobolevRepresentative (-N) T (compactFourier u h) :=
    ⟨weightedMemLp hs.continuous hb hN, hi⟩
  exact ⟨hr, _, hr⟩

theorem localized : Expected.localized := by
  intro n Ω u χ
  obtain ⟨_, _, T, ht, hi, _, hs, M, hg⟩ := CompactTransform.localized u χ
  obtain ⟨C, _, hb⟩ := hg []
  have bound : ∀ ξ, ‖localizedFourier u χ ξ‖ ≤ C * rho ξ ^ (M : ℝ) := by
    simpa only [P102.U4.partialWord, Real.rpow_natCast] using hb
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) + n / 2)
  refine ⟨K, T, ht, fun N hN => ?_⟩
  have hr : isSobolevRepresentative (-N) T (localizedFourier u χ) :=
    ⟨weightedMemLp hs.continuous bound (hK.trans_le hN), hi⟩
  exact ⟨hr, _, hr⟩

theorem patches : Expected.patches := by
  intro ι inst n Ω u χ
  classical
  let _ := Fintype.ofFinite ι
  choose K h using fun i => localized (u i) (χ i)
  refine ⟨Finset.univ.sup K, fun i => ?_⟩
  obtain ⟨T, ht, hs⟩ := h i
  refine ⟨T, ht, fun N hN => hs N (le_trans ?_ hN)⟩
  exact Nat.cast_le.mpr (Finset.le_sup (f := K) (Finset.mem_univ i))

end JointExpansions.AN19.CompactOrder
