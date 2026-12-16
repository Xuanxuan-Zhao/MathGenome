import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Sampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators MeasureTheory

namespace ShiftLimits.Coding.Sampling

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingCodeSpec
open OrdinaryV89.CodingObservableSpec OrdinaryV89.CodingDescentSpec
open OrdinaryV89.CodingRowsSpec OrdinaryV89.CodingSampleSpec
open ShiftLimits.Coding.SamplingSpec (phasesStatement RowWeightHypotheses pairedSamplingStatement)

noncomputable section
universe u

theorem phases : phasesStatement.{u} := OrdinaryV89.CodingSample.phases

private theorem slot_of_offset {Ω : Type*} [MeasurableSpace Ω]
    (P : PrefixModel Ω) {N s : ℕ+} (i : Fin N.val) (x : Ω) :
    offset P s i x / s.val = i.val := by
  let : NeZero s.val := ⟨s.ne_zero⟩
  change ((phase s.val (P.z x)).val + s.val * i.val) / s.val = i.val
  calc
    ((phase s.val (P.z x)).val + s.val * i.val) / s.val =
        (phase s.val (P.z x)).val / s.val + i.val :=
      Nat.add_mul_div_left (phase s.val (P.z x)).val i.val s.property
    _ = i.val := by rw [Nat.div_eq_of_lt (phase s.val (P.z x)).isLt, zero_add]

open private offset_measurable hitLaw_probability secondMoment_ge_one real_version measurePreserving_uncomplete
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample
open private phase_mass_ne_zero
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDescent

private def padWeight {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (p s : ℕ+) {F : Finset Nat.Primes}
    (w : Fin N.val → Ω → (F → Bool) → ℝ) (i : Fin N.val) (x : Ω) (b : F → Bool) : ℝ :=
  if offset P s i x < N.val * p.val then w i x b else 1

private theorem padWeight_hypotheses {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {N : ℕ+} (D : Block P N) (p s : ℕ+) (F : Finset Nat.Primes)
    (d : ℝ) (w : Fin N.val → Ω → (F → Bool) → ℝ) (hw : RowWeightHypotheses D p s F d w) :
    WeightHypotheses D p s F d (padWeight (P := P) p s w) := by
  classical
  let : NeZero s.val := ⟨s.ne_zero⟩
  let i₀ : Fin N.val := ⟨0, N.property⟩
  let α₀ : Fin s.val := ⟨0, s.property⟩
  let := hitLaw_probability F
  have hd : 1 ≤ d := by
    have hphase := phase_mass_ne_zero D p s α₀
    have hex : ∃ x ∈ phaseEvent P s α₀, ∀ i, offset P s i x < N.val * p.val →
        (∀ b, 0 ≤ w i x b) ∧ (∫ b, w i x b ∂hitLaw F) = 1 ∧
          (∫ b, (w i x b)^2 ∂hitLaw F) ≤ d := by
      by_contra hn
      apply hphase
      apply measure_mono_null (t := {x | ¬ ∀ i, offset P s i x < N.val * p.val →
        (∀ b, 0 ≤ w i x b) ∧ (∫ b, w i x b ∂hitLaw F) = 1 ∧
          (∫ b, (w i x b)^2 ∂hitLaw F) ≤ d}) (fun x hx hGood => hn ⟨x, hx, hGood⟩)
      exact ae_iff.mp hw.2
    obtain ⟨x, hx, hm⟩ := hex
    have hα : (phase s.val (P.z x)).val = 0 := congrArg Fin.val hx
    have hi : offset P s i₀ x < N.val * p.val := by
      simp [offset, i₀, hα]
    exact (secondMoment_ge_one (hitLaw F) _ (hm i₀ hi).2.1).trans (hm i₀ hi).2.2
  refine ⟨fun i b => ?_, ?_⟩
  · exact (hw.1 i b).ite ((offset_measurable P s i) (Set.to_countable {n : ℕ | n < N.val * p.val}).measurableSet)
      measurable_const
  · filter_upwards [hw.2] with x hx i
    by_cases hi : offset P s i x < N.val * p.val
    · simpa [padWeight, hi] using hx i hi
    · simpa [padWeight, hi] using hd

private def clip (r : ℝ) : ℝ := max (-2) (min r 2)

private theorem clip_bound (r : ℝ) : |clip r| ≤ 2 :=
  abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

private theorem clip_eq {r : ℝ} (hr : |r| ≤ 2) : clip r = r := by
  rcases abs_le.mp hr with ⟨hl, hu⟩
  simp [clip, min_eq_left hu, max_eq_right hl]

theorem sampling : SamplingSpec.samplingStatement := by
  classical
  intro Ω X mΩ mX P N D p s c F hF hps hsc hpr ν hν y hy d w hw k C hC f hf hfBound K' hK'
  let : NeZero s.val := ⟨s.ne_zero⟩
  let : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.ne_zero p.ne_zero⟩
  choose g hg hfg using fun i v => real_version (P.M (scaleCutoff p D.T))
    (background P N s) (f i v) (hf i v)
  have hy₀ := (measurePreserving_uncomplete (P.M (scaleCutoff p D.T))).comp hy
  have hfg' : ∀ᵐ x ∂ν, ∀ i v, f i v (y x) = g i v (y x) :=
    hy₀.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i => ae_all_iff.mpr (hfg i))
  let f₀ (i : Fin N.val) (v : Fin k) (x : Ω) := clip (g i v x)
  have hf₀ (i : Fin N.val) (v : Fin k) : Measurable[background P N s] (f₀ i v) :=
    measurable_const.max ((hg i v).min measurable_const)
  have hbound := OrdinaryV89.CodingSample.sampling D p s c F hF hps hsc hpr
    ν y hy d _ (padWeight_hypotheses D p s F d w hw) C hC
    f₀ hf₀ (fun i v x => clip_bound (g i v x)) K' hK'
  refine le_trans (le_of_eq ?_) hbound
  apply integral_congr_ae
  filter_upwards [hfBound, hfg'] with x hx hfgx
  dsimp only [rowAverage]
  rw [Nat.cast_mul]
  rw [← OrdinaryV89.CodingSample.sum_offsets P N p s hps (y x)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : offset P s i (y x) < N.val * p.val
  · have hslot := slot_of_offset P (s := s) i (y x)
    simp [hi, envelope, padWeight, hslot, f₀, ← hfgx i (C x), clip_eq (hx i hi)]
  · simp [hi, envelope]

theorem pairedSampling : pairedSamplingStatement := by
  classical
  intro Ω X mΩ mX P N D O p s c F hF hps hsc hpr ν hν y₁ y₂ hy₁ hy₂ hShare d w hw
  let : NeZero s.val := ⟨s.ne_zero⟩
  let : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.ne_zero p.ne_zero⟩
  have hbound := OrdinaryV89.CodingSample.pairedSampling D O p s c F hF hps hsc hpr
    ν y₁ y₂ hy₁ hy₂ hShare d _ (padWeight_hypotheses D p s F d w hw)
  refine le_trans (le_of_eq ?_) hbound
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [rowAverage]
  rw [Nat.cast_mul]
  rw [← OrdinaryV89.CodingSample.sum_offsets P N p s hps (y₁ x)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : offset P s i (y₁ x) < N.val * p.val
  · have hslot := slot_of_offset P (s := s) i (y₁ x)
    simp [hi, envelope, padWeight, hslot]
  · simp [hi]

end
end ShiftLimits.Coding.Sampling
