import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.AtomicCharacterization
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.HardyLevelDifferences
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Interval
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.HardyLevelDifferences
/-! Telescoping the Whitney level differences and taking the infimum over expansions. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace FourierAN06.Hardy.AtomicCharacterization

open Specs.FourierAN06.Hardy.AtomicCharacterization
open Specs.FourierAN06.Hardy.HardyLevelDifferences
open Specs.FourierAN06.Hardy.RealHardyDefinitions
open FourierAN06.Hardy.AtomicSynthesis
open FourierAN06.Hardy.HardyLevelDecomposition

open private coefficient_summable from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis

/-- An unconditionally summable family of successive differences has sum equal
to the difference of the endpoint limits. -/
private theorem hasSum_successive_differences {u : ℤ → ℂ} {z : ℂ}
    (hbot : Tendsto u atBot (𝓝 0)) (htop : Tendsto u atTop (𝓝 z))
    (hs : Summable (fun k => u (k + 1) - u k)) :
    HasSum (fun k => u (k + 1) - u k) z := by
  have hlimit : Tendsto (fun n : ℕ => u (n : ℤ) - u (-(n : ℤ))) atTop (𝓝 z) := by
    simpa only [Function.comp_def, sub_zero] using (htop.comp tendsto_natCast_atTop_atTop).sub
      (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have htel (n : ℕ) :
      (∑ k ∈ Finset.Ico (-(n : ℤ)) (n : ℤ), (u (k + 1) - u k)) =
        u (n : ℤ) - u (-(n : ℤ)) := by
    simpa only [← Finset.sum_neg_distrib, neg_sub] using
      congrArg Neg.neg (Finset.sum_Ico_int_sub n u)
  have hs' := hs.hasSum.comp (Finset.tendsto_Ico_neg (R := ℤ))
  have heq : (∑' k, (u (k + 1) - u k)) = z :=
    tendsto_nhds_unique hs' (hlimit.congr fun n => (htel n).symm)
  exact heq ▸ hs.hasSum

/-- Enumerate the countable family using zero coefficients at unused indices.
Absolute convergence against each test justifies grouping by the integer level. -/
private theorem flatten_level_series {d : ℕ} {p : ℝ} {r : ℝ≥0∞}
    (hd : 0 < d) (hp : 0 < p) (hp₁ : p ≤ 1) (hr : r = 2 ∨ r = ⊤)
    {β : ℤ → Type} [∀ k, Countable (β k)]
    {c : ∀ k, β k → ℂ} {a : ∀ k, β k → Euclidean d → ℂ}
    {g : ℤ → Tempered d} {f : Tempered d}
    (hatom : ∀ k j, ∃ I : AN06.Geometry.Cube d, IsAtom p r (cancellationOrder d p) I (a k j))
    (hcoeff : (∑' k, ∑' j : β k, ‖c k j‖ₑ ^ p) < ⊤)
    (hrow : ∀ k (v : Schwartz d),
      HasSum (fun j => c k j * (∫ x, v x * a k j x ∂volume)) ((g (k + 1) - g k) v))
    (hbot : Tendsto g atBot (𝓝 0)) (htop : Tendsto g atTop (𝓝 f)) :
    ∃ (c' : ℕ → ℂ) (a' : ℕ → Euclidean d → ℂ),
      IsAtomicExpansion p r (cancellationOrder d p) c' a' f ∧
      coefficientPSum p c' = ∑' k, ∑' j : β k, ‖c k j‖ₑ ^ p := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat (Σ k, β k)
  let cFlat (i : Σ k, β k) := c i.1 i.2
  let aFlat (i : Σ k, β k) := a i.1 i.2
  let cNat := Function.extend e cFlat 0
  let aNat := Function.extend e aFlat 0
  have hc (i : Σ k, β k) : cNat (e i) = cFlat i := he.extend_apply _ _ _
  have ha (i : Σ k, β k) : aNat (e i) = aFlat i := he.extend_apply _ _ _
  have hsum : coefficientPSum p cNat = ∑' k, ∑' j : β k, ‖c k j‖ₑ ^ p := by
    change (∑' n, ‖cNat n‖ₑ ^ p) = _
    rw [← ENNReal.tsum_sigma]
    apply HasSum.tsum_eq
    apply (he.hasSum_iff (f := fun n => ‖cNat n‖ₑ ^ p) ?_).mp
    · simpa only [Function.comp_def, hc, cFlat] using
        (ENNReal.summable (f := fun i : Σ k, β k => ‖c i.1 i.2‖ₑ ^ p)).hasSum
    · intro n hn
      rw [show cNat n = 0 from Function.extend_apply' _ _ _ hn]
      simp [ENNReal.zero_rpow_of_pos hp]
  have hfinite : coefficientPSum p cNat < ⊤ := by
    rw [hsum]
    exact hcoeff
  have habs := coefficient_summable hp hp₁ hfinite
  have habsFlat : Summable (fun i : Σ k, β k => ‖cFlat i‖) := by
    simpa only [Function.comp_def, hc] using habs.comp_injective he
  refine ⟨cNat, aNat, ⟨?_, hfinite, ?_⟩, hsum⟩
  · intro n
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [ha i]
      exact hatom i.1 i.2
    · rw [show aNat n = 0 from Function.extend_apply' _ _ _ hn]
      refine ⟨(0, ⟨1, zero_lt_one⟩), hr, ?_, MemLp.zero, ?_, ?_⟩
      · exact Filter.Eventually.of_forall fun _ _ => rfl
      · simp
      · intro α hα
        simp
  · intro v
    obtain ⟨S, _, hS⟩ := atomPairingBound hd hp hp₁
    let term (i : Σ k, β k) := cFlat i * (∫ x, v x * aFlat i x ∂volume)
    have ht : Summable term := by
      apply (habsFlat.mul_right (S v)).of_norm_bounded
      intro i
      obtain ⟨I, hI⟩ := hatom i.1 i.2
      rw [show term i = cFlat i * (∫ x, v x * aFlat i x ∂volume) from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_left (hS hI v) (norm_nonneg _)
    let u (k : ℤ) := g k v
    have hrows (k : ℤ) : HasSum (fun j => term ⟨k, j⟩) (u (k + 1) - u k) := by
      exact hrow k v
    have hlimits : HasSum (fun k => u (k + 1) - u k) (f v) :=
      hasSum_successive_differences
        ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hbot) v)
        ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp htop) v)
        (ht.hasSum.sigma hrows).summable
    have hflat : HasSum term (f v) := hlimits.sigma_of_hasSum hrows ht
    have hn : HasSum (fun n => cNat n * (∫ x, v x * aNat n x ∂volume)) (f v) := by
      apply (he.hasSum_iff ?_).mp
      · simpa only [Function.comp_def, hc, ha, term] using hflat
      · intro n hn
        rw [show cNat n = 0 from Function.extend_apply' _ _ _ hn, zero_mul]
    exact hn.tendsto_sum_nat

/-- The level difference atoms yield the Hardy to atomic bound. The synthesis
estimate holds for every expansion and therefore also for the infimum. -/
theorem atomic_characterization_conditional
    (levelAtoms : LevelDifferenceAtoms) : HardyAtomicEquivalence := by
  intro d p N had
  have hp := had.2.1
  have hp' : 0 < p⁻¹ := inv_pos.mpr hp
  obtain ⟨L, M, H, _, _, hM, _, hH, hlevel⟩ := levelAtoms d p N had
  obtain ⟨C, hC⟩ := atomicSeriesHardyBound had
  let K := M ^ p * H
  have hK : K < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le hM.ne) hH
  have hK' : K ^ p⁻¹ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp'.le hK.ne
  let C₁ : ℝ≥0 := C + 1
  let C₂ : ℝ≥0 := (K ^ p⁻¹).toNNReal + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₁' : (C₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC₁.ne'
  have hC₂' : (C₂ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC₂.ne'
  have hCC₁ : (C : ℝ≥0∞) ≤ C₁ := by simp [C₁]
  have hKC₂ : K ^ p⁻¹ ≤ C₂ := by
    rw [← ENNReal.coe_toNNReal hK'.ne]
    simp [C₂]
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro r hr f
  have hexpand (hf : IsHardy p N f) :
      ∃ (c' : ℕ → ℂ) (a' : ℕ → Euclidean d → ℂ),
        IsAtomicExpansion p r (cancellationOrder d p) c' a' f ∧
        coefficientPSum p c' ^ p⁻¹ ≤ (C₂ : ℝ≥0∞) * hardyENorm p N f := by
    obtain ⟨c, C, b, A, J, W, B, G, coeff, a, ha, hrow, _, hquant, hbot, htop⟩ :=
      hlevel f hf
    have (k : ℤ) : Countable (W.partition k).cubes := (W.estimates k).countable
    have hatom (k : ℤ) (Q : (W.partition k).cubes) :
        ∃ I : AN06.Geometry.Cube d, IsAtom p r (cancellationOrder d p) I (a k Q) := by
      obtain ⟨I, _, hinf, htwo, _⟩ := ha k Q
      rcases hr with rfl | rfl
      · exact ⟨I, htwo⟩
      · exact ⟨I, hinf⟩
    have hf' : hardyENorm p N f < ⊤ := hf
    have hupper : K * hardyENorm p N f ^ p < ⊤ :=
      ENNReal.mul_lt_top hK (ENNReal.rpow_lt_top_of_nonneg hp.le hf'.ne)
    have hfinite : (∑' k, ∑' Q : (W.partition k).cubes, ‖coeff k Q‖ₑ ^ p) < ⊤ :=
      hquant.trans_lt hupper
    obtain ⟨c', a', hca, hsum⟩ :=
      flatten_level_series (β := fun k => (W.partition k).cubes) (c := coeff) (a := a)
        (g := fun k => ofBounded (G.good k)) (f := f) had.1 hp had.2.2.1 hr
        hatom hfinite hrow hbot htop
    refine ⟨c', a', hca, ?_⟩
    calc
      coefficientPSum p c' ^ p⁻¹ ≤ (K * hardyENorm p N f ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow (by rw [hsum]; exact hquant) hp'.le
      _ = K ^ p⁻¹ * hardyENorm p N f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ENNReal.rpow_rpow_inv hp.ne']
      _ ≤ (C₂ : ℝ≥0∞) * hardyENorm p N f := mul_le_mul_left hKC₂ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hf
    obtain ⟨c', a', hca, _⟩ := hexpand hf
    exact ⟨c', a', hca⟩
  · rintro ⟨c', a', hca⟩
    exact (hC hca).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp'.le hca.2.1.ne))
  · unfold Specs.FourierAN06.Hardy.RealHardyDefinitions.atomicENorm
    simp_rw [ENNReal.mul_iInf_of_ne hC₁' ENNReal.coe_ne_top]
    exact le_iInf fun c' => le_iInf fun a' => le_iInf fun hca =>
      (hC hca).trans (mul_le_mul_left hCC₁ _)
  · by_cases hf : IsHardy p N f
    · obtain ⟨c', a', hca, hb⟩ := hexpand hf
      refine le_trans ?_ hb
      exact iInf_le_of_le c' (iInf_le_of_le a' (iInf_le _ hca))
    · have htop : hardyENorm p N f = ⊤ := top_unique (not_lt.mp hf)
      rw [htop, ENNReal.mul_top hC₂']
      exact le_top

/-- Compare the grand maximal quasi-norms through their common atomic infimum. -/
theorem admissible_orders_equivalent_conditional
    (levelAtoms : LevelDifferenceAtoms) : AdmissibleOrdersEquivalent := by
  intro d p N₁ N₂ h₁ h₂
  obtain ⟨A₁, B₁, hA₁, hB₁, hb₁⟩ := atomic_characterization_conditional levelAtoms d p N₁ h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hb₂⟩ := atomic_characterization_conditional levelAtoms d p N₂ h₂
  refine ⟨A₁ * B₂, A₂ * B₁, mul_pos hA₁ hB₂, mul_pos hA₂ hB₁, ?_⟩
  intro f
  obtain ⟨he₁, hs₁, hd₁⟩ := hb₁ ⊤ (Or.inr rfl) f
  obtain ⟨he₂, hs₂, hd₂⟩ := hb₂ ⊤ (Or.inr rfl) f
  refine ⟨he₁.trans he₂.symm, ?_, ?_⟩
  · simpa only [ENNReal.coe_mul, mul_assoc] using hs₁.trans (mul_le_mul_right hd₂ _)
  · simpa only [ENNReal.coe_mul, mul_assoc] using hs₂.trans (mul_le_mul_right hd₁ _)

end FourierAN06.Hardy.AtomicCharacterization

theorem _root_.«FourierAN06».«Hardy».«AtomicCharacterization».«admissible_orders_equivalent» : _root_.«Specs».«FourierAN06».«Hardy».«AtomicCharacterization».«AdmissibleOrdersEquivalent» :=
  @_root_.«FourierAN06».«Hardy».«AtomicCharacterization».«admissible_orders_equivalent_conditional» (@_root_.«FourierAN06».«Hardy».«HardyLevelDifferences».«exists_level_difference_atoms»)
theorem _root_.«FourierAN06».«Hardy».«AtomicCharacterization».«atomic_characterization» : _root_.«Specs».«FourierAN06».«Hardy».«AtomicCharacterization».«HardyAtomicEquivalence» :=
  @_root_.«FourierAN06».«Hardy».«AtomicCharacterization».«atomic_characterization_conditional» (@_root_.«FourierAN06».«Hardy».«HardyLevelDifferences».«exists_level_difference_atoms»)
