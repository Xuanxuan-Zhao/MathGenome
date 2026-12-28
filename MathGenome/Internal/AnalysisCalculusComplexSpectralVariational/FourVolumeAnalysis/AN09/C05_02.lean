import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.SpectralProductAndSumDomains

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded OperatorDomainsSpec MeasureTheory
open SpectralProductAndSumDomains
namespace FourVolumeAnalysis.AN09
universe u v

variable {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem dense_inter (E : ProjectionValuedMeasure Ω H) {f g : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    Dense (↑((pvmIntegral E f).domain ⊓ (pvmIntegral E g).domain) : Set H) := by
  obtain ⟨hd, hden, _⟩ := truncationLaws E _ (measurable_commonSize hf hg)
  apply hden.mono
  intro x hx
  have hm := (hd x).mp hx
  exact ⟨((truncationLaws E f hf).1 x).mpr (lt_of_le_of_lt (lintegral_mono fun s =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (commonSize_bounds f g s).1 2)) hm),
    ((truncationLaws E g hg).1 x).mpr (lt_of_le_of_lt (lintegral_mono fun s =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (commonSize_bounds f g s).2.1 2)) hm)⟩

theorem sumsProducts : PVMSpec.sumsProducts.{u,v} := by
  intro Ω H _ _ _ _ E f g hf hg T S P
  obtain ⟨⟨C⟩, h⟩ := realizationLaws E
  have he := (h C).2.2
  have hs := sum_le C hf hg
  have hsc := sum_closure C f g hf hg
  have hp := product_rule C f g hf hg
  have hpc := product_closure C f g hf hg
  rw [he f hf, he g hg, he _ (hf.add hg)] at hs hsc
  rw [he f hf, he g hg, he _ (hf.mul hg)] at hp hpc
  refine ⟨rfl, hs, hsc.1, hsc.2, dense_inter E hf hg, hp.1, hp.2, hpc.1, hpc.2, ?_, ?_⟩
  · dsimp only [P, T]
    rw [hp.1]
    exact dense_inter E hg (hf.mul hg)
  · intro hb
    apply LinearPMap.eq_of_le_of_domain_eq hp.2
    exact hp.1.trans (inf_eq_right.mpr (by
      rw [show PVMSpec.pvmIntegralValue E g = _ from pvmIntegral_bounded E g ⟨hg, hb⟩]
      exact le_top))

private theorem full_product (E : ProjectionValuedMeasure Ω H) {f g k : Ω → ℂ}
    (hf : Measurable f) (hg : Measurable g) (he : f * g = k)
    (hd : (pvmIntegral E k).domain ≤ (pvmIntegral E g).domain) :
    productValue (pvmIntegral E f) (pvmIntegral E g) = pvmIntegral E k := by
  obtain ⟨_, _, _, _, _, hdom, hle, _⟩ := sumsProducts E f g hf hg
  rw [he] at hdom hle
  exact LinearPMap.eq_of_le_of_domain_eq hle (hdom.trans (inf_eq_right.mpr hd))

theorem adjointProducts : PVMSpec.adjointProducts.{u,v} := by
  intro Ω H _ _ _ _ E f hf A B
  let k := fun s => (‖f s‖ : ℂ) ^ 2
  have hk : Measurable k := hf.norm.complex_ofReal.pow_const 2
  have hc : Measurable (star f) :=
    (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hf
  have hd (x : H) : x ∈ B.domain ↔
      (∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 4) ∂E.diagonalMeasure x) < ⊤ := by
    have he (s : Ω) : ‖k s‖ ^ 2 = ‖f s‖ ^ 4 := by
      rw [show k s = (‖f s‖ : ℂ) ^ 2 from rfl, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), ← pow_mul]
    simpa only [he] using (truncationLaws E k hk).1 x
  have h2 (x : H) (hx : x ∈ B.domain) :
      (∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) ∂E.diagonalMeasure x) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun s =>
      (1 : ENNReal) + ENNReal.ofReal (‖f s‖ ^ 4)) fun s => ?_) ?_
    · have h : ‖f s‖ ^ 2 ≤ 1 + ‖f s‖ ^ 4 := by
        nlinarith [sq_nonneg (‖f s‖ ^ 2 - 1)]
      simpa only [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
        (by positivity : 0 ≤ ‖f s‖ ^ 4), ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
    · rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, (hd x).mp hx⟩
  refine ⟨?_, ?_, hd⟩
  · dsimp only [A]
    rw [(truncationLaws E f hf).2.2.2.1]
    exact full_product E hc hf (k := k) (funext fun s => Complex.conj_mul' (f s))
      (fun x hx => ((truncationLaws E f hf).1 x).mpr (h2 x hx))
  · dsimp only [A]
    rw [(truncationLaws E f hf).2.2.2.1]
    apply full_product E hf hc (k := k) (funext fun s => Complex.mul_conj' (f s))
    intro x hx
    apply ((truncationLaws E _ hc).1 x).mpr
    simpa only [Pi.star_apply, norm_star] using h2 x hx

end FourVolumeAnalysis.AN09
