import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Inertia
import MathGenome.Internal.MultivariableAnalysis.D04.C05.Morse

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C05.Morse (NormalForm)

open Specs.FourVolumeAnalysis.AN02 (subspaceDims)

namespace FourVolumeAnalysis.AN02

theorem morse_finite :
  ∀ {n : ℕ} (r : ℕ), 1 ≤ r → ∀ (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ (↑(r + 2 : ℕ)) f U → fderiv ℝ f a = 0 →
    (∀ v, (∀ u, higherDifferential 2 f a ![v,u] = 0) → v = 0) →
    ∃ p q : ℕ,
      IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f a ![v,v])) p ∧
      IsGreatest (subspaceDims (fun v => higherDifferential 2 f a ![v,v] < 0)) q ∧
      p + q = n ∧ NormalForm r U f a p := by
  intro n r hr U f a hU ha hf hc hnd
  have h₂ : ContDiffOn ℝ 2 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 2 r)
  have hs := D04.hessian_symmetric U f a (finite_pointwise 2 U f hU h₂ a ha)
  have hd := (hessian_nondegenerate_iff U f a hU ha h₂).mp hnd
  obtain ⟨hp, hq⟩ := hessian_indices U f a hU ha h₂
  have hsum := hessian_indices_sum U f a hU ha h₂ hd
  refine ⟨_, _, hp, hq, hsum, ?_⟩
  exact D04.Morse.morse_finite r hr U f a _ _ hU ha
    ((D04.crOn_iff_contDiffOn (r + 2) U f hU).mpr hf) hc hs hd rfl rfl hsum

theorem morse_smooth :
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f a = 0 →
    (∀ v, (∀ u, higherDifferential 2 f a ![v,u] = 0) → v = 0) →
    ∃ p q : ℕ,
      IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f a ![v,v])) p ∧
      IsGreatest (subspaceDims (fun v => higherDifferential 2 f a ![v,v] < 0)) q ∧
      p + q = n ∧ NormalForm ∞ U f a p := by
  intro n U f a hU ha hf hc hnd
  have h₂ : ContDiffOn ℝ 2 f U := hf.of_le (by simp)
  have hs := D04.hessian_symmetric U f a (finite_pointwise 2 U f hU h₂ a ha)
  have hd := (hessian_nondegenerate_iff U f a hU ha h₂).mp hnd
  obtain ⟨hp, hq⟩ := hessian_indices U f a hU ha h₂
  have hsum := hessian_indices_sum U f a hU ha h₂ hd
  refine ⟨_, _, hp, hq, hsum, ?_⟩
  exact D04.Morse.morse_smooth U f a _ _ hU ha
    ((D04.smoothOn_iff_contDiffOn U f hU).mpr hf) hc hs hd rfl rfl hsum

end FourVolumeAnalysis.AN02
