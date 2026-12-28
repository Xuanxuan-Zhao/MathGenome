import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmShift
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.CompactNonzeroSpectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace FourVolumeAnalysis.AN09.C02_05
open Filter Module.End
open FourVolumeAnalysis.AN09.C02_02

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

theorem indexZero (K : X →L[𝕜] X) (hK : IsCompactOperator K) (a : 𝕜) (ha : a ≠ 0) :
    ∃ h : IsFredholm (a • (1 : X →L[𝕜] X) - K),
      fredholmIndex (a • (1 : X →L[𝕜] X) - K) h = 0 :=
  FredholmShift.indexZero K hK a ha

theorem invertibility (K : X →L[𝕜] X) (hK : IsCompactOperator K) (a : 𝕜) (ha : a ≠ 0) :
    let T := a • (1 : X →L[𝕜] X) - K
    (IsUnit T ↔ T.ker = ⊥) ∧ (IsUnit T ↔ Function.Injective T) ∧
      (IsUnit T ↔ Function.Surjective T) :=
  FredholmShift.invertibility K hK a ha

omit [CompleteSpace X] in
private lemma genEqKer (T : Module.End 𝕜 X) (z : 𝕜) (m : ℕ) :
    T.genEigenspace z m = LinearMap.ker ((z • LinearMap.id - T) ^ m) := by
  rw [genEigenspace_nat]
  change _ = LinearMap.ker ((z • (1 : Module.End 𝕜 X) - T) ^ m)
  rw [← neg_sub T]
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_pow]
  · rw [h.neg_pow, LinearMap.ker_neg]

theorem compactSpectrum :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (K : X →L[ℂ] X), IsCompactOperator K →
    (∀ ε : ℝ, 0 < ε → {z : ℂ | z ∈ spectrum ℂ K ∧ ε ≤ ‖z‖}.Finite) ∧
    (∀ z : ℂ, AccPt z (𝓟 (spectrum ℂ K)) → z = 0) ∧
    ∀ z : ℂ, z ≠ 0 → z ∈ spectrum ℂ K →
      (∃ x : X, x ≠ 0 ∧ K x = z • x) ∧
      ¬ AccPt z (𝓟 (spectrum ℂ K)) ∧
      FiniteDimensional ℂ (Module.End.maxGenEigenspace K.toLinearMap z) ∧
      0 < Module.finrank ℂ (Module.End.maxGenEigenspace K.toLinearMap z) ∧
      ∃ p : ℕ, 1 ≤ p ∧ ∀ m : ℕ, p ≤ m →
        Module.End.genEigenspace K.toLinearMap z m = Module.End.maxGenEigenspace K.toLinearMap z := by

  intro X _ _ _ K hK
  obtain ⟨heig, hgen, hfinite, _, hacc⟩ :=
    ExpandedFA.Fredholm.compact_nonzero_spectral_conclusion K ((compact_iff_unitBall K).mp hK)
  refine ⟨hfinite, hacc, ?_⟩
  intro z hz hs
  obtain ⟨x, hx, he⟩ := (heig z hz).mp hs
  refine ⟨⟨x, hx, he⟩, fun h => hz (hacc z h), ?_⟩
  obtain ⟨p, hp, hf, hstable, _⟩ := hgen z hz
  let T : Module.End ℂ X := K.toLinearMap
  have hstep (m : ℕ) (hm : p ≤ m) : T.genEigenspace z m = T.genEigenspace z p := by
    rw [genEqKer, genEqKer]
    exact hstable m hm
  have hmax : T.maxGenEigenspace z = T.genEigenspace z p := by
    apply le_antisymm _ (genEigenspace_le_maximal T z p)
    rw [← iSup_genEigenspace_eq]
    refine iSup_le fun m => ?_
    rcases le_total m p with h | h
    · exact (T.genEigenspace z).monotone (by exact_mod_cast h)
    · exact (hstep m h).le
  have hfd : FiniteDimensional ℂ (T.maxGenEigenspace z) := by
    rw [hmax, genEqKer]
    exact hf
  refine ⟨hfd, ?_, p, hp, fun m hm => (hstep m hm).trans hmax.symm⟩
  have hxmem : x ∈ T.maxGenEigenspace z := by
    rw [mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr he
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x, hxmem⟩, fun h => hx (congrArg Subtype.val h)⟩

end FourVolumeAnalysis.AN09.C02_05
