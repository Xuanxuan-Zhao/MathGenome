import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain

/-! A simultaneous binary absorber and center meets every descendant in a strong chain. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
  {w : S.Symbol}

/-- Restrict the witness to a smaller parent that it meets. -/
private theorem restrict_simultaneous {E H G : Set A}
    {hE : IsSubuniverse M E} {hH : IsSubuniverse M H}
    (hM : IsStrongAmbient M w) (hHE : H ⊆ E) (hGH : (G ∩ H).Nonempty)
    (hG : IsSimultaneous w hE G) :
    IsSimultaneous w hH (G ∩ H) := by
  let f : Hom hH.algebra hE.algebra :=
    ⟨fun x => ⟨x.val, hHE x.property⟩, fun _ _ => rfl⟩
  have hpre : f ⁻¹' subsetIn G E = subsetIn (G ∩ H) H := by
    ext x
    exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
  have hne : (f ⁻¹' subsetIn G E).Nonempty := by
    obtain ⟨x, hxG, hxH⟩ := hGH
    exact ⟨⟨x, hxH⟩, hxG⟩
  obtain ⟨hclosed, _, t, ht⟩ := hG.1.2
  have hBA : IsBinaryAbsorber hH.algebra (f ⁻¹' subsetIn G E) := by
    obtain ⟨hclosed', hne', ht'⟩ := binaryAbsorption_preimage f hclosed ht hne
    exact ⟨hclosed', hne', t, ht'⟩
  have hAmbient := hM.subuniverse hH
  have hC : IsCenter hH.algebra w (f ⁻¹' subsetIn G E) :=
    isCenter_preimage f (fun k => (hAmbient.1 k).2) hAmbient.2 hG.2.2 (Or.inl hne)
  rw [hpre] at hBA hC
  exact ⟨⟨Set.inter_subset_right, hBA⟩, ⟨Set.inter_subset_right, hC⟩⟩

/-- A binary absorber of the parent meets the block selected by a dividing step. -/
private theorem inter_nonempty_of_dividingStep {H L U : Set A}
    {hH : IsSubuniverse M H} {σ : Congruence M}
    (hU : IsBinaryAbsorber hH.algebra (subsetIn U H))
    (hstep : IsDividingStep w .D σ L H) : (U ∩ L).Nonempty := by
  obtain ⟨hDivides, _, hL, q, hq⟩ := hstep
  obtain ⟨_, _, _, _, _, hFree, _⟩ := hDivides
  let f := quotientImageMap σ hH
  obtain ⟨hclosed, hne, t, ht⟩ := hU
  obtain ⟨hclosed', hne', ht'⟩ :=
    binaryAbsorption_image f (quotientImageMap_surjective σ hH) hclosed hne ht
  have hfull : f '' subsetIn U H = Set.univ :=
    hFree _ ⟨hclosed', hne', t, ht'⟩
  obtain ⟨y, hy⟩ := hL
  rw [hq] at hy
  have himage : f ⟨y, hy.1⟩ ∈ f '' subsetIn U H := by
    rw [hfull]
    exact Set.mem_univ _
  obtain ⟨x, hx, hxy⟩ := himage
  refine ⟨x.val, hx, ?_⟩
  rw [hq]
  refine ⟨x.property, ?_⟩
  change σ.quotientMap x.val = q
  exact (congrArg Subtype.val hxy).trans hy.2

private theorem inter_nonempty_of_isStep {H L U : Set A} {hH : IsSubuniverse M H}
    {T : StepType M} (hU : IsSimultaneous w hH U)
    (hT : StepsSpec.isChainType T) (hstep : IsStep w T L H) : (U ∩ L).Nonempty := by
  have hBA := hU.1.2
  have hCenter := hU.2.2
  cases T with
  | BA =>
    obtain ⟨_, _, _, _, hL⟩ := hstep
    obtain ⟨x, hxL, hxU⟩ := binaryAbsorber_inter_center_nonempty hL hCenter hBA.2.1
    exact ⟨x.val, hxU, hxL⟩
  | C =>
    obtain ⟨_, hproper, _, hLH, hL⟩ := hstep
    obtain ⟨y, hy⟩ := hproper.1.2
    have hLne : (subsetIn L H).Nonempty := ⟨⟨y, hLH hy⟩, hy⟩
    obtain ⟨x, hxU, hxL⟩ := binaryAbsorber_inter_center_nonempty hBA hL hLne
    exact ⟨x.val, hxU, hxL⟩
  | S =>
    obtain ⟨_, _, _, K, hKL, hK⟩ := hstep
    obtain ⟨x, hxK, hxU⟩ :=
      binaryAbsorber_inter_center_nonempty hK.1.2 hCenter hBA.2.1
    exact ⟨x.val, hxU, hKL hxK⟩
  | D _ => exact inter_nonempty_of_dividingStep hBA hstep
  | L _ | PC _ | multiple _ => exact False.elim hT

/-- A nonempty simultaneous binary absorber and center of `E` meets every subset
strong relative to `E` in the fixed ambient algebra. -/
theorem IsSimultaneous.inter_nonempty_of_isStrongIn {E C G : Set A}
    {hE : IsSubuniverse M E} (hG : IsSimultaneous w hE G)
    (hC : IsStrongIn M w C E) : (G ∩ C).Nonempty := by
  obtain ⟨chain⟩ := hC
  have meets : ∀ i, chain.domain i ⊆ E ∧ (G ∩ chain.domain i).Nonempty := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [chain.first]
      obtain ⟨x, hx⟩ := hG.1.isNonemptySubalgebra.2
      exact ⟨Set.Subset.rfl, ⟨x, hx, hG.1.1 hx⟩⟩
    | succ i ih =>
      have hstep : IsStep w (chain.label i) (chain.domain i.succ)
          (chain.domain i.castSucc) := chain.step i
      have hG' := restrict_simultaneous (hH := (chain.subalgebra i.castSucc).1)
        chain.ambient ih.1 ih.2 hG
      obtain ⟨x, hxG, hxL⟩ := inter_nonempty_of_isStep hG' (chain.chainType i) hstep
      exact ⟨hstep.properSubalgebra.2.le.trans ih.1, ⟨x, hxG.1, hxL⟩⟩
  rw [← chain.last]
  exact (meets _).2

end TopicsUA.CSP.Strong
