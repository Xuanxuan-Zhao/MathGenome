import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CompactResolventDifference
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GraphFredholm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_04
import Mathlib.Analysis.Normed.Operator.Banach

open Complex
namespace FourVolumeAnalysis.AN09.CompactResolventDifference
open GraphFredholm

theorem graphIso : Spec.graphIso := by
  intro H _ _ _ C hC
  have hc : C.IsClosed := by
    have he : C = C.adjoint := hC.2
    rw [he]
    exact adjoint_closed C hC.1
  let := graphComplete C hc
  obtain ⟨R, hl, hr, _⟩ := nonreal_inverse C hC I (by simp)
  have hi : Function.Injective (shift C I) := by
    intro p q hp
    obtain ⟨x, rfl⟩ := (graphTests C).1.2 p
    obtain ⟨y, rfl⟩ := (graphTests C).1.2 q
    apply congrArg (graphPoint C)
    exact Subtype.ext ((hl x).symm.trans ((congrArg R hp).trans (hl y)))
  have hs : Function.Surjective (shift C I) := by
    intro y
    obtain ⟨x, _, hx⟩ := hr y
    exact ⟨graphPoint C x, hx⟩
  refine ⟨inferInstance, ContinuousLinearEquiv.ofBijective (shift C I)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs), ?_⟩
  ext
  rfl

theorem fredholmIff : Spec.fredholmIff := by
  intro H _ _ _ C hC R hR z
  obtain ⟨hc, e, he⟩ := graphIso C hC
  let T := ContinuousLinearMap.id ℂ H + (I - z) • R
  have hf : shift C z = T.comp e.toContinuousLinearMap := by
    rw [he]
    ext p
    obtain ⟨x, rfl⟩ := (graphTests C).1.2 p
    change C x - z • (x : H) = C x - I • (x : H) + (I - z) • R (C x - I • (x : H))
    rw [hR, sub_smul]
    abel
  change C02_02.IsFredholm (shift C z) ↔ C02_02.IsFredholm T
  rw [hf]
  exact (transportLaw T e).2.2

theorem essentialSpectrumEq : Spec.essentialSpectrumEq := by
  intro H _ _ _ A B hA hB R S hR hS hk
  ext z
  apply not_congr
  refine (fredholmIff A hA R hR z).trans (Iff.trans ?_ (fredholmIff B hB S hS z).symm)
  let T := ContinuousLinearMap.id ℂ H + (I - z) • S
  let K := (I - z) • (R - S)
  have hK : IsCompactOperator K := hk.smul (I - z)
  have he : T + K = ContinuousLinearMap.id ℂ H + (I - z) • R := by
    dsimp only [T, K]
    rw [smul_sub]
    abel
  rw [← he]
  exact (C02_04.compactPerturbation T K hK).1

end FourVolumeAnalysis.AN09.CompactResolventDifference
