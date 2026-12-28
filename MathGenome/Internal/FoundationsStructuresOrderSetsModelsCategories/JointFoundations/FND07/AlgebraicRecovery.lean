import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.WayRules
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.IdealCompletion

universe u

namespace JointFoundations.FND07

variable {A : Type u} [PartialOrder A]

theorem compactBelowCofinal (h : IsAlgebraicDcpo A) (x : A) :
    compactBelow x ⊆ wayBelowSet x ∧
    ∀ a ∈ wayBelowSet x, ∃ k ∈ compactBelow x, a ≤ k := by
  constructor
  · intro k hk
    exact wayBelow_mono h.1 le_rfl hk.1 hk.2
  · intro a ha
    exact ha _ (h.2 x).1 x (h.2 x).2 le_rfl

theorem continuousOfAlgebraic (h : IsAlgebraicDcpo A) : IsContinuousDcpo A := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨hd, hj⟩ := h.2 x
  obtain ⟨sub, cof⟩ := compactBelowCofinal h x
  refine ⟨⟨hd.1.mono sub, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a ha b hb
    obtain ⟨k, hk, hak⟩ := cof a ha
    obtain ⟨l, hl, hbl⟩ := cof b hb
    obtain ⟨m, hm, hkm, hlm⟩ := hd.2 k hk l hl
    exact ⟨m, sub hm, hak.trans hkm, hbl.trans hlm⟩
  · exact fun _ ha => le_of_wayBelow h.1 ha
  · exact fun _ hu => hj.2 (fun _ hk => hu (sub hk))

private def compactIdeal (h : IsAlgebraicDcpo A) (x : A) :
    OrderIdeal {k : A // OrderCompact k} where
  carrier := {k | k.val ≤ x}
  lower' := by
    intro b a hab hb
    exact le_trans (show a.val ≤ b.val from hab) hb
  nonempty' := by
    obtain ⟨k, hk⟩ := (h.2 x).1.1
    exact ⟨⟨k, hk.1⟩, hk.2⟩
  directed' := by
    intro a ha b hb
    obtain ⟨k, hk, hak, hbk⟩ := (h.2 x).1.2 a.val ⟨a.property, ha⟩ b.val ⟨b.property, hb⟩
    exact ⟨⟨k, hk.1⟩, hk.2, hak, hbk⟩

private theorem idealValuesDirected (I : OrderIdeal {k : A // OrderCompact k}) :
    Dir (Subtype.val '' (I : Set {k : A // OrderCompact k})) := by
  refine ⟨I.nonempty.image Subtype.val, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := I.directed a ha b hb
  exact ⟨c.val, ⟨c, hc, rfl⟩, hac, hbc⟩

theorem algebraicIdealIso (h : IsAlgebraicDcpo A) :
    ∃ e : A ≃o OrderIdeal {k : A // OrderCompact k},
      (∀ x k, k ∈ e x ↔ k.val ≤ x) ∧
      ∀ I : OrderIdeal {k : A // OrderCompact k},
        IsJoin (Subtype.val '' (I : Set {k : A // OrderCompact k})) (e.symm I) := by
  let f := compactIdeal h
  have ord : ∀ x y : A, f x ≤ f y ↔ x ≤ y := by
    intro x y
    constructor
    · intro hxy
      apply (h.2 x).2.2
      intro k hk
      exact hxy (show (⟨k, hk.1⟩ : {k : A // OrderCompact k}) ∈ f x from hk.2)
    · intro hxy k hk
      exact le_trans (show k.val ≤ x from hk) hxy
  let g := fun I : OrderIdeal {k : A // OrderCompact k} =>
    (h.1 _ (idealValuesDirected I)).choose
  have hg := fun I : OrderIdeal {k : A // OrderCompact k} =>
    (h.1 _ (idealValuesDirected I)).choose_spec
  have right : Function.RightInverse g f := by
    intro I
    apply le_antisymm
    · intro k hk
      obtain ⟨_, ⟨i, hi, rfl⟩, hki⟩ :=
        k.property _ (idealValuesDirected I) (g I) (hg I) hk
      exact I.lower (show k ≤ i from hki) hi
    · intro k hk
      exact (hg I).1 (show k.val ∈ Subtype.val '' (I : Set {k : A // OrderCompact k})
        from ⟨k, hk, rfl⟩)
  have left : Function.LeftInverse g f := by
    intro x
    exact le_antisymm ((ord _ _).mp (right (f x)).le) ((ord _ _).mp (right (f x)).ge)
  exact ⟨{ toFun := f, invFun := g, left_inv := left, right_inv := right,
           map_rel_iff' := ord _ _ }, fun _ _ => Iff.rfl, hg⟩

end JointFoundations.FND07
