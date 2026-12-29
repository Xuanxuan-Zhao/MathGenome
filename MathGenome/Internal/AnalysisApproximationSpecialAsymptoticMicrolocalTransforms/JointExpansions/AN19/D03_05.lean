import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TorusEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PoissonScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DistributionData

noncomputable section
namespace JointExpansions.AN19.Circle
open Spectral Spectral.TorusEmbedding MeasureTheory
open Specs.AN06.Fourier.PoissonSummation (latticePoint)

abbrev TimeTest := TestSpace (n := 1) ⊤
abbrev Mode := Fin 1 → ℤ

private def phase (L : ℝ) (k : Mode) (t : E 1) :=
  Complex.exp (-Complex.I * (dot t ((2 * Real.pi / L) • latticePoint k) : ℂ))

private def coeff (L : ℝ) (φ : TimeTest) (k : Mode) :=
  fourier φ ((2 * Real.pi / L) • latticePoint k)

private lemma phase_eq (L : ℝ) (k : Mode) (t : E 1) :
    phase L k t = Complex.exp (-↑(t 0 * Periodic.freq L 1 k 0) * Complex.I) := by
  unfold phase
  congr 1
  rw [neg_mul, neg_mul, mul_comm Complex.I]
  congr 2
  simp [dot, PiLp.inner_apply, latticePoint, Periodic.freq, RCLike.inner_apply]
  ring

private lemma term_eq (L : ℝ) (φ : TimeTest) (k : Mode) :
    term L φ k = (coeff L φ (-k) + coeff L φ k) / 2 := by
  have hi (j : Mode) : Integrable (fun t => phase L j t * φ t) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold phase dot
      fun_prop
    · exact φ.hasCompactSupport.mul_left
  change _ = ((∫ t, phase L (-k) t * φ t) + (∫ t, phase L k t * φ t)) / 2
  rw [← integral_add (hi _) (hi _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  have hs : Real.sqrt (squareFreq L k) = |Periodic.freq L 1 k 0| := by
    simp [squareFreq, Real.sqrt_sq_eq_abs]
  have hc : Real.cos (t 0 * |Periodic.freq L 1 k 0|) =
      Real.cos (t 0 * Periodic.freq L 1 k 0) := by
    rcases le_total 0 (Periodic.freq L 1 k 0) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have hn : Periodic.freq L 1 (-k) 0 = -Periodic.freq L 1 k 0 := by
    simp [Periodic.freq, neg_div]
  rw [hs, hc, Complex.ofReal_cos, Complex.cos, phase_eq, phase_eq, hn, mul_neg,
    Complex.ofReal_neg, neg_neg]
  ring

private lemma paired (L : ℝ) (hL : 0 < L) (φ : TimeTest) :
    Summable (fun k => ‖term L φ k‖) ∧
    Summable (fun j => ‖φ (sample L j)‖) ∧
    (L : ℂ) * (∑' j, φ (sample L j)) = ∑' k, term L φ k := by
  let b := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  obtain ⟨hs, hf, he⟩ := PoissonScale.poisson_scale (n := 1) le_rfl b L hL
  let e := (Equiv.funUnique (Fin 1) ℤ).symm
  have ev (j : ℤ) : b (L • latticePoint (e j)) = φ (sample L j) := rfl
  have hf' : Summable (coeff L φ) := hf.of_norm
  have hn : Summable (fun k => coeff L φ (-k)) :=
    (Equiv.neg Mode).summable_iff.mpr hf'
  simp_rw [term_eq]
  refine ⟨((hn.add hf').div_const (2 : ℂ)).norm, ?_, ?_⟩
  · exact e.summable_iff.mpr hs
  · rw [tsum_div_const, hn.tsum_add hf', show (∑' k, coeff L φ (-k)) = ∑' k, coeff L φ k from (Equiv.neg Mode).tsum_eq (coeff L φ)]
    simp_rw [← ev]
    rw [e.tsum_eq (fun k => b (L • latticePoint k)), he, pow_one, Complex.real_smul,
      Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
    change (∑' k, coeff L φ k) = _
    ring

private def comb (L : ℝ) (hL : 0 < L) : DistributionSpace (n := 1) ⊤ :=
  TestFunction.mkCLM ℂ (fun φ : TimeTest => ∑' j, φ (sample L j))
    (by
      intro f g
      exact ((paired L hL f).2.1.of_norm.tsum_add (paired L hL g).2.1.of_norm))
    (by
      intro c f
      exact tsum_mul_left)
    (by
      intro K hK
      have hc := K.isCompact.image (show Continuous (fun t : E 1 => t 0 / L) by fun_prop)
      obtain ⟨a, ha⟩ := hc.bddBelow
      obtain ⟨b, hb⟩ := hc.bddAbove
      let s := Finset.Icc ⌊a⌋ ⌈b⌉
      refine Continuous.congr (f := fun f => ∑ j ∈ s,
        (TestFunction.ofSupportedInCLM ℂ hK f : TimeTest) (sample L j))
        (by fun_prop) ?_
      intro f
      symm
      apply tsum_eq_sum
      intro j hj
      by_contra h
      have hm : sample L j ∈ (K : Set (E 1)) := f.support_subset h
      have hi : (j : ℝ) ∈ (fun t : E 1 => t 0 / L) '' (K : Set (E 1)) :=
        ⟨_, hm, by change L * (j : ℝ) / L = _; field_simp⟩
      apply hj
      exact Finset.mem_Icc.mpr ⟨Int.cast_le.mp ((Int.floor_le a).trans (ha hi)),
        Int.cast_le.mp ((hb hi).trans (Int.le_ceil b))⟩)

theorem waveTrace : Expected.waveTrace := by
  intro L hL P
  obtain ⟨b, hg, _, _, he⟩ := embedding (n := 1) le_rfl L 1 hL one_pos
    (fun _ => 0) continuous_const (fun _ _ => rfl)
  refine ⟨⟨b, hg, fun k => ?_⟩, (L : ℂ) • comb L hL, fun φ => ?_⟩
  · simpa only [one_pow, one_mul, zero_add] using he 0 (fun _ => rfl) k
  · obtain ⟨hs, hj, heq⟩ := paired L hL φ
    exact ⟨hs, hj, heq, rfl⟩

end JointExpansions.AN19.Circle
