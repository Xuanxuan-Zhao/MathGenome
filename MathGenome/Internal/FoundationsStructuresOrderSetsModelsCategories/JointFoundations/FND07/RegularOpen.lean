import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.RegularOpen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FixedFrame
import Mathlib.Topology.Order.DenselyOrdered

open TopologicalSpace

namespace JointFoundations.FND07

theorem realOpenNucleus_apply (U : Opens ℝ) :
    (realOpenNucleus U : Set ℝ) = interior (closure (U : Set ℝ)) := by
  change (↑(Uᶜᶜ) : Set ℝ) = _
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
    (show interior (U : Set ℝ)ᶜ = (closure (U : Set ℝ))ᶜ from interior_compl), compl_compl]

theorem realRegularOpen_iff (U : Opens ℝ) :
    U ∈ Set.range realOpenNucleus ↔
    (U : Set ℝ) = interior (closure (U : Set ℝ)) := by
  rw [nucleusFixed, ← realOpenNucleus_apply, Opens.coe_inj, eq_comm]

private theorem bot_val : (⊥ : RealRegularOpen).val = ⊥ := by
  rw [← map_bot realOpenNucleus.restrict]
  change (⊥ : Opens ℝ)ᶜᶜ = ⊥
  simp

theorem realRegularBounds :
    ((⊥ : RealRegularOpen).val : Set ℝ) = ∅ ∧
    ((⊤ : RealRegularOpen).val : Set ℝ) = Set.univ ∧
    (⊥ : RealRegularOpen) ≠ ⊤ := by
  have ht : (⊤ : RealRegularOpen).val = ⊤ := by
    rw [← map_top realOpenNucleus.restrict]
    exact map_top realOpenNucleus
  refine ⟨by rw [bot_val, Opens.coe_bot], by rw [ht, Opens.coe_top], ?_⟩
  intro h
  exact bot_ne_top (bot_val.symm.trans ((congrArg Subtype.val h).trans ht))

private theorem regularCompl (U : RealRegularOpen) :
    ∃ V : RealRegularOpen, (V.val : Set ℝ) = (closure (U.val : Set ℝ))ᶜ ∧ IsCompl U V := by
  let V : RealRegularOpen := ⟨U.valᶜ, Nucleus.mem_range.mpr (compl_compl_compl _)⟩
  refine ⟨V, ?_, IsCompl.of_eq ?_ ?_⟩
  · change (↑(U.valᶜ) : Set ℝ) = _
    rw [Opens.coe_compl_eq_interior_compl, interior_compl]
  · apply Subtype.ext
    rw [bot_val]
    exact inf_compl_self U.val
  · have fix (A : RealRegularOpen) : realOpenNucleus.restrict A.val = A :=
      Subtype.ext (Nucleus.mem_range.mp A.property)
    calc
      U ⊔ V = realOpenNucleus.restrict (U.val ⊔ V.val) := by rw [map_sup, fix, fix]
      _ = realOpenNucleus.restrict ⊤ := by
        apply Subtype.ext
        change (U.val ⊔ U.valᶜ)ᶜᶜ = (⊤ : Opens ℝ)ᶜᶜ
        rw [compl_sup_distrib, inf_compl_self, compl_top]
      _ = ⊤ := map_top _

theorem realRegularBoolean :
    ComplementedLattice RealRegularOpen ∧
    ∀ U : RealRegularOpen, ∃ V : RealRegularOpen,
      (V.val : Set ℝ) = (closure (U.val : Set ℝ))ᶜ ∧ IsCompl U V := by
  refine ⟨⟨fun U => ?_⟩, regularCompl⟩
  obtain ⟨V, _, h⟩ := regularCompl U
  exact ⟨V, h⟩

private theorem regularInterval {a b : ℝ} (hab : a < b) :
    ∃ V : RealRegularOpen, (V.val : Set ℝ) = Set.Ioo a b ∧ V ≠ ⊥ := by
  let O : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  have ho : O ∈ Set.range realOpenNucleus := by
    apply (realRegularOpen_iff O).mpr
    change Set.Ioo a b = interior (closure (Set.Ioo a b))
    rw [closure_Ioo hab.ne, interior_Icc]
  refine ⟨⟨O, ho⟩, rfl, ?_⟩
  intro h
  have he : Set.Ioo a b = ∅ :=
    (congrArg (fun A : RealRegularOpen => (A.val : Set ℝ)) h).trans realRegularBounds.1
  obtain ⟨x, hx, hy⟩ := exists_between hab
  exact (show (Set.Ioo a b).Nonempty from ⟨x, hx, hy⟩).ne_empty he

theorem realRegularIntervals (U : RealRegularOpen) (hu : U ≠ ⊥) :
    ∃ (a x b : ℝ) (V W : RealRegularOpen), a < x ∧ x < b ∧
      (V.val : Set ℝ) = Set.Ioo a x ∧ (W.val : Set ℝ) = Set.Ioo x b ∧
      V ≠ ⊥ ∧ W ≠ ⊥ ∧ V < U ∧ W < U ∧ Disjoint V W := by
  have hn : (U.val : Set ℝ).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    exact hu (Subtype.ext ((Opens.coe_eq_empty.mp h).trans bot_val.symm))
  obtain ⟨x, hx⟩ := hn
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (U.val.isOpen.mem_nhds hx)
  obtain ⟨V, hv, nv⟩ := regularInterval ha
  obtain ⟨W, hw, nw⟩ := regularInterval hb
  refine ⟨a, x, b, V, W, ha, hb, hv, hw, nv, nw, ?_, ?_, ?_⟩
  · change (V.val : Set ℝ) ⊂ (U.val : Set ℝ)
    rw [hv]
    exact ⟨fun _ h => hs ⟨h.1, h.2.trans hb⟩, fun h => lt_irrefl x (h hx).2⟩
  · change (W.val : Set ℝ) ⊂ (U.val : Set ℝ)
    rw [hw]
    exact ⟨fun _ h => hs ⟨ha.trans h.1, h.2⟩, fun h => lt_irrefl x (h hx).1⟩
  · apply disjoint_iff_inf_le.mpr
    change (V.val : Set ℝ) ∩ (W.val : Set ℝ) ⊆ _
    rw [hv, hw]
    exact fun _ h => False.elim (lt_asymm h.1.2 h.2.1)

theorem realRegularAtomless (U : RealRegularOpen) : ¬ IsAtom U := by
  intro h
  obtain ⟨_, _, _, V, _, _, _, _, _, nv, _, hv, _⟩ := realRegularIntervals U h.1
  exact nv (h.2 V hv)

end JointFoundations.FND07
