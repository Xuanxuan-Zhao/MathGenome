import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedNullSets
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CompactDensity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D02_04

open Set MeasureTheory
open scoped ENNReal Function

namespace FourVolumes.AN01

theorem acCompactStieltjes :
  ∀ {a b : ℝ} (hab : a < b) (F : ℝ → ℝ), BV F a b → RightContinuousOn F a b →
    let m := volume.restrict (Icc a b)
    let μ := dF F a b
    let represents := fun h : ℝ → ℝ => IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t
    (AC F a b ↔ μ.totalVariation ≪ m) ∧
    (AC F a b ↔ ∃ h, represents h) ∧
    ((∀ s : Set ℝ, s ⊆ Icc a b → MeasurableSet s → volume s = 0 → μ s = 0) ↔
      μ.totalVariation ≪ m) ∧
    (μ.totalVariation ≪ m →
      ∃ (S : Set ℝ → ℝ) (V : Set ℝ → ℝ≥0∞),
        (∀ s t : Set ℝ, MeasurableSet t → s =ᵐ[m] t →
          S s = μ t ∧ V s = μ.totalVariation t) ∧
        (∀ s : Set ℝ, m s = 0 → S s = 0 ∧ V s = 0) ∧
        (∀ g : ℕ → Set ℝ, (∀ n, NullMeasurableSet (g n) m) →
          Pairwise (Disjoint on g) →
          HasSum (fun n => S (g n)) (S (⋃ n, g n)) ∧
          V (⋃ n, g n) = ∑' n, V (g n))) ∧
    (∀ h, represents h →
      μ = m.withDensityᵥ h ∧
      μ.totalVariation = m.withDensity (fun x => ENNReal.ofReal |h x|) ∧
      (∀ᵐ x ∂m, HasDerivAt F (h x) x) ∧ h =ᵐ[m] deriv F) ∧
    (AC F a b → ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      let J := ∫ t in a..b, f t * deriv F t
      IntegrableOn (fun t => f t * deriv F t) (Icc a b) ∧
      (∫ᵛ x, f x ∂•μ) = J ∧
      D02_10.MeshLimit hab f F J ∧ D02_10.RefinementLimit hab f F J)
    := by
  intro a b hab F hb hc m μ represents
  have supp := (compactStieltjes F a b hab hb hc).1.1
  refine ⟨?_, ac_iff_primitive hab, signedNullSets_iff μ a b supp,
    signedCompletion μ a b, ?_, ?_⟩
  · constructor
    · intro ha
      obtain ⟨h, hi, hr⟩ := (ac_iff_primitive hab).mp ha
      have hv := (compactDensity F a b hab hb hc h hi hr).2.1
      unfold μ
      rw [hv]
      exact withDensity_absolutelyContinuous _ _
    · intro hm
      rw [totalVariation_eq_variation] at hm
      have line : μ.variation ≪ volume :=
        hm.trans Measure.restrict_le_self.absolutelyContinuous
      apply (D11.Ch12.AcStieltjesEquivalence.compactNormalization_ac_iff F hab.le).mpr
      exact (D11.Ch12.AcStieltjesEquivalence.global_real (compactNormalization F a b)
        (compactNormalization_nbv F a b hab hb hc)).1.mpr line
  · intro h hr
    obtain ⟨he, hv, _⟩ := compactDensity F a b hab hb hc h hr.1 hr.2
    have hd := hasDerivAt_of_representation hab hr.1 hr.2
    exact ⟨he, hv, hd, hd.mono fun _ hx => hx.deriv.symm⟩
  · intro ha f hf J
    obtain ⟨_, hi, hr⟩ := (D11.Ch12.AcFtc.ftc_real F hab).2.1.mp ha
    have he := (compactDensity F a b hab hb hc (deriv F) hi hr).2.2 f hf
    obtain ⟨_, _, mesh, ref⟩ := continuousTaggedStieltjes hab F hb hc f hf
    exact ⟨IntegrableOn.continuousOn_mul hf hi isCompact_Icc, he,
      (mesh J).mpr he.symm, (ref J).mpr he.symm⟩

end FourVolumes.AN01
