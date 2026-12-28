import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AmbientSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_01

open FirstOrder FirstOrder.Language
universe u
namespace JointFoundations.FND02
open Core (kuratowski graphValue graphOn twoSet)


private theorem ambientPair (x y z : ZFSet.{u}) :
    kuratowski (fun x y : ZFSet.{u} => x ∈ y) x y z ↔ z = ZFSet.pair x y := by
  constructor
  · rintro ⟨s, hs, p, hp, hz⟩
    have es : s = {x} := ZFSet.ext fun t =>
      (hs t).trans (or_self_iff.trans ZFSet.mem_singleton.symm)
    have ep : p = {x, y} := ZFSet.ext fun t => (hp t).trans ZFSet.mem_pair.symm
    subst s p
    exact ZFSet.ext fun t => (hz t).trans ZFSet.mem_pair.symm
  · rintro rfl
    exact ⟨{x}, fun _ => ZFSet.mem_singleton.trans or_self_iff.symm,
      {x, y}, fun _ => ZFSet.mem_pair, fun _ => ZFSet.mem_pair⟩

private theorem ambientGraph (I : ZFSet.{u}) (g : I → ZFSet.{u}) :
    ∃ f, graphOn (fun x y : ZFSet.{u} => x ∈ y) f I ∧ ∀ i : I, graphValue (fun x y : ZFSet.{u} => x ∈ y) f i.val (g i) := by
  let f := ZFSet.range fun i : I => ZFSet.pair i.val (g i)
  have val (i : I) : graphValue (fun x y : ZFSet.{u} => x ∈ y) f i.val (g i) :=
    ⟨_, ZFSet.mem_range_self (f := fun j : I => ZFSet.pair j.val (g j)) i,
      (ambientPair _ _ _).mpr rfl⟩
  have entry (x y) (h : graphValue (fun x y : ZFSet.{u} => x ∈ y) f x y) : ∃ i : I, i.val = x ∧ g i = y := by
    obtain ⟨z, hz, hp⟩ := h
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hz
    exact ⟨i, ZFSet.pair_inj.mp (hi.trans ((ambientPair _ _ _).mp hp))⟩
  refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩, val⟩
  · intro x
    constructor
    · exact fun hx => ⟨_, val ⟨x, hx⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨i, rfl, _⟩ := entry x y hy
      exact i.property
  · intro x hx
    refine ⟨_, val ⟨x, hx⟩, ?_⟩
    intro y hy
    obtain ⟨i, hi, rfl⟩ := entry x y hy
    exact congrArg g (Subtype.ext hi)
  · intro z hz
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hz
    exact ⟨i.val, i.property, g i, (ambientPair _ _ _).mpr hi.symm⟩

private def emptyAssignment (M : Type*) : Empty → M := default

private theorem toSentence {M : Type*} [Nonempty M] (R : M → M → Prop) (σ : L.Sentence)
    (h : Core.satisfies R σ (emptyAssignment M)) :
    letI := Core.interpret R
    M ⊨ σ := h

attribute [local irreducible] Core.satisfies

private theorem ambientChoice : satisfies (fun x y : ZFSet.{u} => x ∈ y) choiceAx (emptyAssignment _) := by
  exact (choiceSemantics (fun x y : ZFSet.{u} => x ∈ y)).mpr (by
    rintro I A ⟨hA, hn⟩
    have pick (i : I) : ∃ x, ∀ y, graphValue (fun x y : ZFSet.{u} => x ∈ y) A i.val y → x ∈ y := by
      obtain ⟨y, hy, hu⟩ := hA.1.2 i.val i.property
      obtain ⟨x, hx⟩ := hn i.val i.property y hy
      exact ⟨x, fun z hz => (hu z hz).symm ▸ hx⟩
    obtain ⟨f, hf, hv⟩ := ambientGraph I (fun i => Classical.choose (pick i))
    exact ⟨f, hf, fun i hi y hy =>
      ⟨_, Classical.choose_spec (pick ⟨i, hi⟩) y hy, hv ⟨i, hi⟩⟩⟩)

private theorem ambientImage (a : ZFSet.{u}) (P : ZFSet.{u} → ZFSet.{u} → Prop)
    (h : ∀ t, t ∈ a → ∃! y, P t y) :
    ∃ b : ZFSet.{u}, ∀ y, y ∈ b ↔ ∃ t, t ∈ a ∧ P t y := by
  let g (t : a) := Classical.choose (h t.val t.property).exists
  have hg (t : a) : P t.val (g t) := Classical.choose_spec (h t.val t.property).exists
  refine ⟨ZFSet.range g, fun y => ZFSet.mem_range.trans ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, t.property, hg t⟩
  · rintro ⟨t, ht, hy⟩
    exact ⟨⟨t, ht⟩, (h t ht).unique (hg ⟨t, ht⟩) hy⟩

theorem ambientZFC :
    letI := Core.interpret (fun x y : ZFSet.{u} => x ∈ y)
    ZFSet.{u} ⊨ Core.ZFC := by
  let E := fun x y : ZFSet.{u} => x ∈ y
  let _ := Core.interpret E
  refine Theory.Model.mk ?_
  intro σ hσ
  refine toSentence E σ ?_
  rcases (memZFC σ).mp hσ with rfl | h
  · exact ambientChoice
  rcases (memZF σ).mp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨n, φ, rfl⟩ | ⟨n, ψ, rfl⟩
  · exact (extensionalitySemantics E).mpr fun _ _ => ZFSet.ext
  · exact (emptySetSemantics E).mpr ⟨∅, ZFSet.notMem_empty⟩
  · exact (pairingSemantics E).mpr fun a b => ⟨{a,b}, fun _ => ZFSet.mem_pair⟩
  · exact (unionSemantics E).mpr fun a => ⟨ZFSet.sUnion a, fun _ => ZFSet.mem_sUnion⟩
  · exact (powerSetSemantics E).mpr fun a => ⟨a.powerset, fun _ =>
      ZFSet.mem_powerset.trans ZFSet.subset_def⟩
  · exact (infinitySemantics E).mpr ⟨ZFSet.omega,
      ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩, fun t ht =>
        ⟨insert t t, ZFSet.omega_succ ht, fun _ => ZFSet.mem_insert_iff.trans or_comm⟩⟩
  · refine (foundationSemantics E).mpr ?_
    rintro a ⟨x, hx⟩
    obtain ⟨t, ht, he⟩ := ZFSet.regularity a (by
      intro ha
      subst a
      exact ZFSet.notMem_empty x hx)
    refine ⟨t, ht, fun y hy ha => ZFSet.notMem_empty y ?_⟩
    rw [← he]
    exact ZFSet.mem_inter.mpr ⟨ha, hy⟩
  · exact (separationSemantics E φ).mpr fun a v =>
      ⟨ZFSet.sep (fun t => satisfies E φ (fun i => i.elim t v)) a, fun _ => ZFSet.mem_sep⟩
  · exact (replacementSemantics E ψ).mpr fun a v =>
      ambientImage a (fun t y => satisfies E ψ (fun i => i.elim y (fun j => j.elim t v)))

end JointFoundations.FND02
