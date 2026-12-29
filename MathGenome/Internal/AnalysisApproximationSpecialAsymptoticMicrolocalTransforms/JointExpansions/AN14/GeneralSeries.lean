import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GeneralSeries
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN14.GeneralSeries
open FormalMultilinearSeries Complex Filter Topology
open private Complex.multiset_prod_div_multiset_prod_mul
  Complex.tendsto_multiset_prod_div_multiset_prod_mul from Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric


variable {p q : ℕ}

private lemma map_prod (a : Fin p → ℂ) (f : ℂ → ℂ) :
    ((parameters a).map f).prod = ∏ i, f (a i) := by
  unfold parameters
  rw [Multiset.map_map]
  rfl

private lemma card (a : Fin p → ℂ) : (parameters a).card = p := by
  simp [parameters]

private lemma good (a : Fin p → ℂ) (ha : ∀ i, allowed (a i)) :
    ∀ x ∈ parameters a, ∀ k : ℕ, x ≠ -↑k := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  exact ha i

theorem regularization (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ j, allowed (b j)) (n : ℕ) :
    generalCoeff a b n = (∏ j, Gamma (b j)) *
      regularizedHGFunCoeff (parameters a) (parameters b) n := by
  have h (j : Fin q) : rising (b j) n = Gamma (b j + n) / Gamma (b j) :=
    (Gamma_add_nat_div_Gamma_eq _ (hb j)).symm
  unfold generalCoeff regularizedHGFunCoeff
  simp_rw [h]
  rw [Finset.prod_div_distrib, map_prod, map_prod, ← mul_div_assoc, div_div_eq_mul_div]
  unfold rising
  ring

private lemma radius_eq (a : Fin p → ℂ) (b : Fin q → ℂ) (hb : ∀ j, allowed (b j)) :
    (ofScalars ℂ (generalCoeff a b)).radius =
    (regularizedHGFunSeries (parameters a) (parameters b)).radius := by
  have h : generalCoeff a b = (∏ j, Gamma (b j)) •
      regularizedHGFunCoeff (parameters a) (parameters b) := funext (regularization a b hb)
  rw [h, ofScalars_smul, radius_smul_eq _ (Finset.prod_ne_zero_iff.mpr
    (fun j _ => Gamma_ne_zero (hb j)))]
  rfl

theorem termination : Expected.termination := by
  intro p q a b i m hi
  have h (n : ℕ) (hn : m < n) : generalCoeff a b n = 0 := by
    have hz : rising (a i) n = 0 := by
      rw [rising_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp [hi])
    unfold generalCoeff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_div]
  refine ⟨h, fun z => hasSum_sum_of_ne_finset_zero fun n hn => ?_⟩
  simp only [Finset.mem_range] at hn
  rw [h n (by omega), zero_mul]

theorem atZero : Expected.atZero := by
  intro p q a b
  simpa [generalCoeff, rising] using
    (hasSum_single (f := fun n => generalCoeff a b n * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [zero_pow hn]))

theorem radiusOne : Expected.radiusOne := by
  intro p q a b ha hb hp
  rw [radius_eq a b hb]
  exact radius_regularizedHGFunSeries_eq_one (by simpa [card]) (good a ha)

theorem entire : Expected.entire := by
  intro p q a b hb hp
  have hr : (ofScalars ℂ (generalCoeff a b)).radius = ⊤ := by
    rw [radius_eq a b hb]
    exact radius_regularizedHGFunSeries_eq_top (by simpa [card])
  refine ⟨hr, ?_, fun z => ?_⟩
  · have he : generalSeries a b = (ofScalars ℂ (generalCoeff a b)).sum := by
      funext z
      exact (ofScalars_sum_eq (generalCoeff a b) z).symm
    rw [he]
    simpa [hr] using (ofScalars ℂ (generalCoeff a b)).analyticOnNhd
  · have hs := (ofScalars ℂ (generalCoeff a b)).summable (x := z) (by simp [hr])
    rw [ofScalars_apply_eq'] at hs
    exact hs.hasSum

private theorem regularized_radius_zero (a b : Multiset ℂ)
    (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -↑k) (hp : b.card + 1 < a.card) :
    (regularizedHGFunSeries a b).radius = 0 := by
  apply ofScalars_radius_eq_zero_of_tendsto
  have ht : Tendsto (fun n : ℕ => ‖(n : ℂ) ^ ((a.card : ℤ) - b.card - 1)‖)
      atTop atTop := by
    have h : (a.card : ℤ) - b.card - 1 = ((a.card - (b.card + 1) : ℕ) : ℤ) := by omega
    simp only [h, zpow_natCast, norm_pow, Complex.norm_natCast]
    exact (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
  have hu := (Complex.tendsto_multiset_prod_div_multiset_prod_mul a b).norm
  rw [norm_one] at hu
  apply (ht.atTop_mul_pos zero_lt_one hu).congr'
  filter_upwards [eventually_atTop_regularizedHGFunCoeff_ne_zero b ha,
    eventually_ne_atTop 0] with n hn hn'
  rw [← norm_div, regularizedHGFunCoeff_add_one_div_self hn,
    Complex.multiset_prod_div_multiset_prod_mul a b hn', mul_div_assoc, norm_mul]

theorem radiusZero : Expected.radiusZero := by
  intro p q a b ha hb hp
  have hr : (ofScalars ℂ (generalCoeff a b)).radius = 0 := by
    rw [radius_eq a b hb]
    exact regularized_radius_zero _ _ (good a ha) (by simpa [card])
  refine ⟨hr, ?_⟩
  intro z hz ht
  have h := (ofScalars ℂ (generalCoeff a b)).le_radius_of_tendsto
    (r := ‖z‖₊) (l := 0) (by simpa [ofScalars_norm, norm_mul, norm_pow] using ht.norm)
  rw [hr] at h
  exact hz (by simpa using h)

abbrev generalCoeff := @AN14.generalCoeff
abbrev generalSeries := @AN14.generalSeries
abbrev parameters := @AN14.parameters
abbrev eulerCoeff := AN14.eulerCoeff
end JointExpansions.AN14.GeneralSeries
