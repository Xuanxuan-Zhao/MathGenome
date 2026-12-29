import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DualLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FourVolumes.EQ01

theorem continuousReaction :
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (_ : 1 < q) (_ : q ≠ ∞)
    {v : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (_ : Tendsto v atTop (𝓝 u))
    {F : ℝ → ℝ} (_ : Continuous F)
    (hv : ∀ n, MemLp (F ∘ v n) q μ)
    {M : ℝ} (_ : ∀ n, ‖(hv n).toLp (F ∘ v n)‖ ≤ M),
    ∃ hu : MemLp (F ∘ u) q μ, ‖hu.toLp (F ∘ u)‖ ≤ M ∧
      ∀ L : Lp ℝ q μ →L[ℝ] ℝ,
        Tendsto (fun n => L ((hv n).toLp (F ∘ v n))) atTop (𝓝 (L (hu.toLp (F ∘ u)))) := by
  intro α _ μ _ q _ hq ht v u hlim F hF hv M hM
  have sub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, ∃ hu : MemLp (F ∘ u) q μ, ‖hu.toLp (F ∘ u)‖ ≤ M ∧
        ∀ L : Lp ℝ q μ →L[ℝ] ℝ,
          Tendsto (fun n => L ((hv (φ (ψ n))).toLp (F ∘ v (φ (ψ n)))))
            atTop (𝓝 (L (hu.toLp (F ∘ u)))) := by
    obtain ⟨ψ, _, hψ⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hlim.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨ψ, dualLimit hq ht (fun n => hv (φ (ψ n))) (fun n => hM (φ (ψ n))) ?_⟩
    filter_upwards [hψ] with x hx
    exact (hF.tendsto (u x)).comp hx
  obtain ⟨_, hu, hb, _⟩ := sub id strictMono_id
  refine ⟨hu, hb, fun L => ?_⟩
  by_contra hn
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ, hφ, hout⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, _, hconv⟩ := sub φ hφ
  obtain ⟨n, hn⟩ := ((hconv L).eventually (eventually_mem_set.mpr hs)).exists
  exact hout (ψ n) hn

theorem reactionGrowth :
  ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℕ} (_ : 1 ≤ p) {F : ℝ → ℝ} (_ : Continuous F)
    {C : ℝ} (_ : ∀ s : ℝ, |F s| ≤ C * (1 + |s| ^ (2*p-1)))
    {v : ℕ → α → ℝ} (_ : ∀ n, MemLp (v n) (↑(2*p : ℕ)) μ)
    {B : ℝ≥0∞} (_ : B ≠ ∞) (_ : ∀ n, eLpNorm (v n) (↑(2*p : ℕ)) μ ≤ B),
    let q : ℝ≥0∞ := ↑(2*p : ℕ) / ↑(2*p-1 : ℕ)
    1 < q ∧ q ≠ ∞ ∧
      ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ n, MemLp (F ∘ v n) q μ ∧ eLpNorm (F ∘ v n) q μ ≤ K := by
  intro α _ μ _ p hp F hF C hC v hv B hB hbound q
  let d := 2*p-1
  have hd : 0 < d := by unfold d; omega
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hq : 1 < q := by
    apply (ENNReal.lt_div_iff_mul_lt (.inl hd0) (.inl hdt)).2
    rw [one_mul]
    exact_mod_cast (show d < 2*p by unfold d; omega)
  let a : α → ℝ := fun _ => 1
  let K := ‖C‖ₑ * (eLpNorm a q μ + B ^ (d : ℝ))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top enorm_ne_top (ENNReal.add_ne_top.mpr
    ⟨(memLp_const (μ := μ) (p := q) (1 : ℝ)).eLpNorm_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hB⟩)
  refine ⟨hq, ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hd0, K, hK, fun n => ?_⟩
  have hm : AEStronglyMeasurable (F ∘ v n) μ :=
    hF.comp_aestronglyMeasurable (hv n).aestronglyMeasurable
  let g := fun x => ‖v n x‖ ^ (d : ℝ)
  have hg : eLpNorm g q μ ≤ B ^ (d : ℝ) := by
    unfold g q
    rw [eLpNorm_norm_rpow _ (hv n).aestronglyMeasurable (show 0 < (d : ℝ) by exact_mod_cast hd), ENNReal.ofReal_natCast,
      ENNReal.div_mul_cancel hd0 hdt]
    exact ENNReal.rpow_le_rpow (hbound n) (by positivity)
  have hle : eLpNorm (F ∘ v n) q μ ≤ K := by
    calc
      _ ≤ eLpNorm (C • (a + g)) q μ := by
        apply eLpNorm_mono_real hm
        intro x
        simpa [a, g, d, Real.norm_eq_abs, Real.rpow_natCast] using hC (v n x)
      _ ≤ K := by
        rw [eLpNorm_const_smul]
        exact mul_le_mul_right (le_trans (eLpNorm_add_le hq.le) (add_le_add le_rfl hg)) _
  exact ⟨lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hK), hle⟩

end FourVolumes.EQ01
