import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_04
import Mathlib.Analysis.Normed.Operator.Banach

namespace FourVolumeAnalysis.AN09.FredholmShift
open FourVolumeAnalysis.AN09.C02_02

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

theorem indexZero (K : X →L[𝕜] X) (hK : IsCompactOperator K) (a : 𝕜) (ha : a ≠ 0) :
    ∃ h : IsFredholm (a • (1 : X →L[𝕜] X) - K),
      fredholmIndex (a • (1 : X →L[𝕜] X) - K) h = 0 := by
  let A := a • (1 : X →L[𝕜] X)
  have hb : Function.Bijective A := by
    change Function.Bijective (fun x : X => a • x)
    exact ⟨(show Function.LeftInverse (fun x : X => a⁻¹ • x) (fun x => a • x)
      from fun x => inv_smul_smul₀ ha x).injective, fun x => ⟨a⁻¹ • x, smul_inv_smul₀ ha x⟩⟩
  have hf : IsFredholm A := by
    obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
    rw [← hu]
    exact ExpandedFA.Fredholm.isFredholm_of_native (ContinuousLinearEquiv.ofUnit u).isFredholm
  have hz : fredholmIndex A hf = 0 := LinearMap.index_of_bijective (f := A.toLinearMap) hb
  obtain ⟨h, he⟩ := (C02_04.compactPerturbation A (-K) hK.neg).2 hf
  rw [sub_eq_add_neg]
  exact ⟨h, he.trans hz⟩

theorem invertibility (K : X →L[𝕜] X) (hK : IsCompactOperator K) (a : 𝕜) (ha : a ≠ 0) :
    let T := a • (1 : X →L[𝕜] X) - K
    (IsUnit T ↔ T.ker = ⊥) ∧ (IsUnit T ↔ Function.Injective T) ∧
      (IsUnit T ↔ Function.Surjective T) := by
  intro T
  obtain ⟨h, hz⟩ := indexZero K hK a ha
  have : FiniteDimensional 𝕜 T.ker := h.2.1
  have : FiniteDimensional 𝕜 (X ⧸ T.range) := h.2.2
  change (Module.finrank 𝕜 T.ker : ℤ) - (Module.finrank 𝕜 (X ⧸ T.range) : ℤ) = 0 at hz
  have hd : Module.finrank 𝕜 T.ker = Module.finrank 𝕜 (X ⧸ T.range) :=
    Int.ofNat_inj.mp (sub_eq_zero.mp hz)
  have hk : T.ker = ⊥ ↔ Function.Injective T := LinearMap.ker_eq_bot (f := T.toLinearMap)
  have hr : T.range = ⊤ ↔ Function.Surjective T := LinearMap.range_eq_top (f := T.toLinearMap)
  have hi : Function.Injective T ↔ Function.Surjective T := by
    rw [← hk, ← hr, ← Submodule.subsingleton_iff_eq_bot, ← Submodule.Quotient.subsingleton_iff,
      ← Module.finrank_zero_iff (R := 𝕜), ← Module.finrank_zero_iff (R := 𝕜), hd]
  have hu : IsUnit T ↔ Function.Injective T :=
    ContinuousLinearMap.isUnit_iff_bijective.trans ⟨fun b => b.1, fun i => ⟨i, hi.mp i⟩⟩
  exact ⟨hu.trans hk.symm, hu, hu.trans hi⟩

end FourVolumeAnalysis.AN09.FredholmShift
