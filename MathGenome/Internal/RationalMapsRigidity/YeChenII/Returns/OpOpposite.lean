import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpOpposite
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtImprovement
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtInitialMarks
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtMinimum
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtImprovement
open Filter MeasureTheory Set
open scoped Topology

namespace YeChenII

open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull)
open DiskSpec (UnitPhase planeArea)
open RatdefsSpec (Rat)
open RtOppDataSpec
open private closed_square_compact from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtInitialMarks

/-- Choose indices meeting the eventual chart conditions and all convergence tests
needed by the improvement theorem. The field error on the whole square controls
the errors on its compact subsets. -/
private theorem selectOppositeInitialSequence
    {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    {l : Filter ℕ} {ν : UnitPhase} {I : ℕ → OppositeInitialData}
    (h : OppositeInitialSequence hd f μ l ν I) :
    ∃ k : ℕ → ℕ, OppositeInitialSequence hd f μ atTop ν (I ∘ k) := by
  obtain ⟨hl, hμ, hI, hb, hη, hgood, harea, hfield⟩ := h
  let _ : l.NeBot := hl
  let Q := closedCoordinateSquare 5
  have hQ : IsCompact Q := closed_square_compact 5
  let pull (n : ℕ) (z : ℂ) := planeSphereBeltramiPull (I n).chart μ z
  let err (n : ℕ) (z : ℂ) := ‖pull n z - (ν : ℂ)‖
  let error (n : ℕ) := ∫ z in Q, err n z ∂planeArea
  obtain ⟨hconst, hint, herr⟩ := hfield.2 Q hQ Subset.rfl
  have hdomain := hfield.1 Q hQ Subset.rfl
  let good := {n | IsOppositeInitialData f μ ν (I n) ∧
    Q ⊆ (I n).domain ∧ IntegrableOn (pull n) Q planeArea}
  let values (n : ℕ) :=
    ((I n).b₀, (I n).η, (I n).goodError, planeArea.real (I n).exceptional, error n)
  let L := comap values (𝓝 (0, 0, 0, 0, 0)) ⊓ 𝓟 good
  have hvalues : Tendsto values l (𝓝 (0, 0, 0, 0, 0)) :=
    hb.prodMk_nhds (hη.prodMk_nhds (hgood.prodMk_nhds (harea.prodMk_nhds herr)))
  have hle : l ≤ L := by
    apply le_inf
    · exact tendsto_iff_comap.mp hvalues
    · exact le_principal_iff.mpr (hI.and (hdomain.and hint))
  let _ : L.NeBot := neBot_of_le hle
  obtain ⟨k, hk⟩ := L.exists_seq_tendsto
  obtain ⟨hkval, hkgood⟩ := tendsto_inf.mp hk
  have hv := tendsto_comap_iff.mp hkval
  have hg := tendsto_principal.mp hkgood
  have hg' : ∀ᶠ n in atTop, IsOppositeInitialData f μ ν (I (k n)) ∧
      Q ⊆ (I (k n)).domain ∧ IntegrableOn (pull (k n)) Q planeArea := hg
  refine ⟨k, inferInstance, hμ, hg'.mono (fun _ hn => hn.1),
    hv.fst_nhds, hv.snd_nhds.fst_nhds, hv.snd_nhds.snd_nhds.fst_nhds,
    hv.snd_nhds.snd_nhds.snd_nhds.fst_nhds, ?_, ?_⟩
  · intro K _ hKQ
    exact hg'.mono fun _ hn => hKQ.trans hn.2.1
  · intro K _ hKQ
    refine ⟨hconst.mono_set hKQ, hg'.mono (fun _ hn => hn.2.2.mono_set hKQ), ?_⟩
    change Tendsto (fun n => ∫ z in K, err (k n) z ∂planeArea) atTop (𝓝 0)
    have hzero : Tendsto (error ∘ k) atTop (𝓝 0) :=
      hv.snd_nhds.snd_nhds.snd_nhds.snd_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      integral_nonneg fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [hg'] with n hn
    exact setIntegral_mono_set ((hn.2.2.sub hconst).norm)
      (Eventually.of_forall fun _ => norm_nonneg _) hKQ.eventuallyLE

theorem oppositeTranslationsImpossible_conditional
    (improve : RtImprovementSpec.improveOppositeChoice_type) :
    OpOppositeSpec.oppositeTranslationsImpossible_type := by
  classical
  intro d hd f μ l D P ν jMinus jPlus a b hpair
  obtain ⟨_, _, _, _, I, _, _, hI, _, _⟩ :=
    initialMarks hd f μ l D P ν jMinus jPlus a b hpair
  obtain ⟨k, hseq⟩ := selectOppositeInitialSequence hI
  let data := I ∘ k
  let minimizes (n : ℕ) (A : OppositeChoice) :=
    IsMarkedDisplacementMinimum f (data n) A ∧
      ∃ hret : (data n).cStar ∈
          chartReturnDomain f A.exactTime (data n).domain (data n).chart,
        A.a / 2 ≤ markedDisplacement f (data n) A.exactTime hret ∧
        markedDisplacement f (data n) A.exactTime hret ≤ 2 * A.a
  have hmin : ∀ᶠ n in atTop, ∃ A, minimizes n A :=
    eventuallyMarkedDisplacementMinimum f hd μ atTop ν data hseq
  let A (n : ℕ) : OppositeChoice :=
    if h : ∃ A, minimizes n A then h.choose
    else ⟨0, 0, 1, univ, id, 0, 0, 0, 0⟩
  have hA : ∀ᶠ n in atTop, minimizes n (A n) := by
    filter_upwards [hmin] with n hn
    simpa only [A, dite_eq_left hn] using hn.choose_spec
  have hB := improve hseq (hA.mono fun _ hn => hn.1.1)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hA, hB] with n hAn hBn
    obtain ⟨⟨_, hretA, hminimal⟩, ⟨_, hlower, _⟩⟩ := hAn
    obtain ⟨B, hBadm, _, _, _, _, _, hretB, hupper, hstrict⟩ := hBn
    obtain ⟨_, hle⟩ := hminimal B hBadm
    exact (not_lt_of_ge (hlower.trans (hle.trans hupper))) hstrict
  exact hfalse.exists.elim (fun _ h => h)

end YeChenII

theorem _root_.«YeChenII».«oppositeTranslationsImpossible» : _root_.«YeChenII».«OpOppositeSpec».«oppositeTranslationsImpossible_type» :=
  @_root_.«YeChenII».«oppositeTranslationsImpossible_conditional» (@_root_.«YeChenII».«improveOppositeChoice»)
