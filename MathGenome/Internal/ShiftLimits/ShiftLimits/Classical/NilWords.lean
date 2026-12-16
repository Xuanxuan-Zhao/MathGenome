import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.NilWords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FiniteInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NilOrbitEntropy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Entropy
import Batteries.Tactic.OpenPrivate

open Set LocalUniformity
open OrdinaryV89.NilOrbitEntropy OrdinaryV89.ShiftClosure

namespace ShiftLimits.Classical.NilWords

open private fixedBounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NilOrbitEntropy

theorem detect : Spec.detection := by
  classical
  intro s hs δ hδ hhalf
  obtain ⟨c, m₀, hc, hm₀, L, tests, hdetect⟩ :=
    OrdinaryV89.FiniteInverse.detect s hs δ hδ hhalf
  choose B hB using fun i : Fin L => fixedBounds (tests i).basis (tests i).observable
  let bound (i : Fin L) : ℕ := max (tests i).dim ⌈B i⌉₊
  let R := max 2 ((Finset.univ.sup bound : ℕ) : ℝ)
  refine ⟨c, m₀, hc, hm₀, L, tests, R, le_max_left _ _, ?_, hdetect⟩
  intro i
  have hbound : (bound i : ℝ) ≤ R :=
    (Nat.cast_le.mpr (Finset.le_sup (f := bound) (Finset.mem_univ i))).trans (le_max_right _ _)
  have hBR : B i ≤ R :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hbound)
  refine ⟨(Nat.cast_le.mpr (le_max_left _ _)).trans hbound, ?_, (hB i).2.2.trans hBR⟩
  intro j l t
  obtain ⟨q, hq, hheight⟩ := (hB i).2.1 j l t
  exact ⟨q, hq, hheight.trans hBR⟩

theorem translatePolynomial.{u,v} : Spec.translation.{u,v} := by
  intro N k d M B g a
  obtain ⟨q, hq⟩ := OrdinaryV89.NilOrbitEntropy.translatePolynomial B g a
  exact ⟨q, funext hq⟩

theorem shiftInvariant.{u,v} : Spec.shiftInvariance.{u,v} := by
  intro N k d M B F hF
  let S := range (nilWord F hF.2.2)
  have shiftWord (g : M.AdaptedPolynomial) (a : ℝ) :
      ∃ q : M.AdaptedPolynomial,
        ∀ j : ℕ, (nilWord F hF.2.2 q j : ℂ) =
          F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((j : ℝ) + a))) := by
    obtain ⟨q, hq⟩ := translatePolynomial B g a
    refine ⟨q, fun j => ?_⟩
    simp [nilWord, AtomSpec.nilsequence, congrFun hq]
  have hS : leftShift '' S = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      obtain ⟨q, hq⟩ := shiftWord g 1
      refine ⟨q, funext fun j => Subtype.ext ?_⟩
      rw [hq]
      simp [leftShift, nilWord, AtomSpec.nilsequence]
    · rintro ⟨g, rfl⟩
      obtain ⟨q, hq⟩ := shiftWord g (-1)
      refine ⟨nilWord F hF.2.2 q, mem_range_self q, funext fun j => Subtype.ext ?_⟩
      change (nilWord F hF.2.2 q (j + 1) : ℂ) = _
      rw [hq]
      simp [nilWord, AtomSpec.nilsequence]
  change leftShift '' S = S ∧ leftShift '' closure S = closure S
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · simpa only [hS] using image_closure_subset_closure_image (s := S) continuous_leftShift
  · apply closure_minimal _ (isClosed_closure.isCompact.image continuous_leftShift).isClosed
    simpa only [hS] using image_mono (f := leftShift) (subset_closure (s := S))

theorem polynomialCovers.{u,v} : Spec.polynomialCovers.{u,v} :=
  OrdinaryV89.NilOrbitEntropy.polynomialCovers

theorem orbitEntropy.{u,v} : Spec.orbitEntropy.{u,v} := by
  obtain ⟨m, _, hdist, h⟩ := OrdinaryV89.NilOrbitEntropy.orbitEntropy.{u,v}
  have hm : m = wordMetric := MetricSpace.ext (congrArg Dist.mk (funext fun x => funext (hdist x)))
  subst m
  refine ⟨wordMetric, rfl, fun _ _ => rfl, ?_⟩
  intro N k d M B F hF
  obtain ⟨hne, hcompact, T, hshift, hcont, hentropy, hcoord, hrealize⟩ := h B F hF
  let Y := ClosedWords (range (nilWord F hF.2.2))
  have huniform : (inferInstance : MetricSpace Y).toPseudoMetricSpace.toUniformSpace =
      (inferInstance : UniformSpace Y) :=
    @unique_uniformity_of_compact Y _ hcompact _ _ rfl rfl
  have hcover := (@LocalUniformity.orbitBallEntropy_iff_coverEntropy Y _
    hcompact hne T hcont).mp hentropy
  change @Dynamics.coverEntropy Y
    (inferInstance : MetricSpace Y).toPseudoMetricSpace.toUniformSpace T univ = 0 at hcover
  rw [huniform] at hcover
  exact ⟨hne, hcompact, T, hshift, hcont, hentropy, hcover, hcoord, hrealize⟩

end ShiftLimits.Classical.NilWords
