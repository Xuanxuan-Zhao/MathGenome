import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_07
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.FragmentTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Deduction
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CHFragments
open FirstOrder FirstOrder.Language
open JointFoundations.FND03
open Specs.JointFoundations.FND02.CHFragments
open Specs.JointFoundations.FND02.C06_07
universe w

namespace JointFoundations.FND02.C06_07
open private asMembership from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.FragmentTransfer

theorem grounds_conditional (h : fragments_type.{w}) : grounds_type.{w} := by
  intro Φ hΦ b
  obtain ⟨T, ht, build⟩ := h Φ hΦ b
  refine ⟨T, ht, ?_⟩
  intro A _ E hz
  obtain ⟨⟨U, hu⟩, extend⟩ := build E hz
  exact ⟨U, hu, extend U hu⟩

/-- Erase the added sentence before asking for a ground. The generic itself
provides a member of the extension, even for the empty target fragment. -/
private theorem transferSign (h : grounds_type.{0}) (hc : Core.Con Core.ZFC)
    (b : Bool) : Core.Con (insert (if b then Core.CH else Core.CH.not) Core.ZFC) := by
  classical
  let s := if b then Core.CH else Core.CH.not
  apply fragmentTransfer Core.ZFC _ hc
  intro Φ hΦ
  have sub : (↑(Φ.erase s) : L.Theory) ⊆ Core.ZFC := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact (Set.mem_insert_iff.mp (hΦ hm)).resolve_left hne
  obtain ⟨_, _, build⟩ := h (Φ.erase s) sub b
  apply Theory.models_sentence_iff.mpr
  intro M
  have hz : ∀ p ∈ Core.ZFC, M ⊨ p := fun p hp => Theory.Model.realize_of_mem p hp
  obtain ⟨E, he⟩ := asMembership M.struc
  rw [he] at hz ⊢
  obtain ⟨U, _, P, R, top, G, W, N, _, _, _, _, _, _, _, hg, hw, hs⟩ := build E hz
  apply (fragmentSentence_iff E Φ).mpr
  refine ⟨W, ⟨G, hg⟩, ?_⟩
  intro p hp
  by_cases e : p = s
  · subst p
    exact hs
  · exact hw p (Finset.mem_erase.mpr ⟨e, hp⟩)

theorem relativeConsistency_conditional (h : fragments_type.{0}) :
    relativeConsistency_type := by
  intro hc
  have g := grounds_conditional h
  exact ⟨transferSign g hc true, transferSign g hc false⟩

private theorem bothSigns (T : L.Theory) (s : L.Sentence) :
    (Core.Con (insert s T) ∧ Core.Con (insert s.not T)) ↔
      (¬ Proves T s) ∧ (¬ Proves T s.not) := by
  constructor
  · rintro ⟨pos, neg⟩
    constructor
    · intro d
      have dn : Derives (insert s.not T) (asNamed s).not :=
        Proves.premise (Set.mem_insert s.not T)
      exact neg (dn.mp (Extension.mono (Set.subset_insert _ _) d))
    · intro d
      have dn : Derives (insert s T) (asNamed s).not :=
        Extension.mono (Set.subset_insert _ _) d
      exact pos (dn.mp (Proves.premise (Set.mem_insert s T)))
  · rintro ⟨noPos, noNeg⟩
    constructor
    · intro refute
      exact noNeg (deduction s refute)
    · intro refute
      have dne : Derives T ((asNamed s).not.not.imp (asNamed s)) :=
        ⟨.taut (k := 1) (.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0))
          (fun _ => asNamed s) (fun _ => Classical.byContradiction)⟩
      exact noPos (dne.mp (deduction s.not refute))

theorem equivalence_conditional : equivalence_type :=
  bothSigns Core.ZFC Core.CH

theorem independence_conditional (h : fragments_type.{0}) : independence_type :=
  fun hc => (bothSigns Core.ZFC Core.CH).mp (relativeConsistency_conditional h hc)

end JointFoundations.FND02.C06_07

universe v8_closure_38c1a2c124c011ac_u0
theorem _root_.«JointFoundations».«FND02».«C06_07».«equivalence» : _root_.«Specs».«JointFoundations».«FND02».«C06_07».«equivalence_type» :=
  @_root_.«JointFoundations».«FND02».«C06_07».«equivalence_conditional»
theorem _root_.«JointFoundations».«FND02».«C06_07».«grounds» : _root_.«Specs».«JointFoundations».«FND02».«C06_07».«grounds_type».{v8_closure_38c1a2c124c011ac_u0} :=
  @_root_.«JointFoundations».«FND02».«C06_07».«grounds_conditional».{v8_closure_38c1a2c124c011ac_u0} (@_root_.«JointFoundations».«FND02».«CHFragments».«fragments».{v8_closure_38c1a2c124c011ac_u0})
theorem _root_.«JointFoundations».«FND02».«C06_07».«independence» : _root_.«Specs».«JointFoundations».«FND02».«C06_07».«independence_type» :=
  @_root_.«JointFoundations».«FND02».«C06_07».«independence_conditional» (@_root_.«JointFoundations».«FND02».«CHFragments».«fragments».{0})
theorem _root_.«JointFoundations».«FND02».«C06_07».«relativeConsistency» : _root_.«Specs».«JointFoundations».«FND02».«C06_07».«relativeConsistency_type» :=
  @_root_.«JointFoundations».«FND02».«C06_07».«relativeConsistency_conditional» (@_root_.«JointFoundations».«FND02».«CHFragments».«fragments».{0})
