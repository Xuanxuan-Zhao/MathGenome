import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Generics
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Posets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02.Forcing
open Core

theorem countableDenseFilter :
  ∀ {M : Type w} (P : Set M) (r : M → M → Prop),
    (∀ x ∈ P, r x x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, r x y → r y z → r x z) →
    ∀ (F : Set (Set M)), F.Countable →
    (∀ D ∈ F, D ⊆ P ∧ ∀ x ∈ P, ∃ y ∈ D, r y x) →
    ∀ p ∈ P, ∃ G : Set M, G ⊆ P ∧ p ∈ G ∧
      (∀ x ∈ G, ∀ y ∈ P, r x y → y ∈ G) ∧
      (∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, r z x ∧ r z y) ∧
      ∀ D ∈ F, ∃ x ∈ G, x ∈ D := by
  intro M P r refl trans F hc hd p hp
  -- Padding by P makes the enumeration total even for the empty family.
  obtain ⟨d, onto⟩ := (hc.insert P).exists_surjective ⟨P, Set.mem_insert _ _⟩
  have step (n : ℕ) (x : P) : ∃ y : P, y.val ∈ (d n).val ∧ r y.val x.val := by
    rcases Set.mem_insert_iff.mp (d n).property with h | h
    · exact ⟨x, h.symm ▸ x.property, refl _ x.property⟩
    obtain ⟨y, hy, hr⟩ := (hd _ h).2 _ x.property
    exact ⟨⟨y, (hd _ h).1 hy⟩, hy, hr⟩
  choose next spec using step
  let a : ℕ → P := Nat.rec ⟨p, hp⟩ next
  have down (i j : ℕ) (h : i ≤ j) : r (a j).val (a i).val := by
    induction h with
    | refl => exact refl _ (a i).property
    | @step j _ ih =>
      exact trans _ (a (j+1)).property _ (a j).property _ (a i).property
        (spec j (a j)).2 ih
  let G : Set M := {x | x ∈ P ∧ ∃ n, r (a n).val x}
  have hit (n : ℕ) : (a n).val ∈ G :=
    ⟨(a n).property, n, refl _ (a n).property⟩
  refine ⟨G, fun _ h => h.1, hit 0, ?_, ?_, ?_⟩
  · rintro x ⟨hx, i, hi⟩ y hy h
    exact ⟨hy, i, trans _ (a i).property x hx y hy hi h⟩
  · rintro x ⟨hx, i, hi⟩ y ⟨hy, j, hj⟩
    refine ⟨_, hit (max i j), ?_, ?_⟩
    · exact trans _ (a (max i j)).property _ (a i).property _ hx (down i _ (le_max_left _ _)) hi
    · exact trans _ (a (max i j)).property _ (a j).property _ hy (down j _ (le_max_right _ _)) hj
  · intro D hD
    obtain ⟨i, hi⟩ := onto ⟨D, Set.mem_insert_of_mem _ hD⟩
    have h : (a (i+1)).val ∈ (d i).val := (spec i (a i)).1
    rw [hi] at h
    exact ⟨_, hit (i+1), h⟩

theorem existsGenericThrough :
  ∀ {M : Type w} [Countable M] (E : M → M → Prop) (P R one p : M),
    isForcing E P R one → E p P → ∃ G : Set M, genericOver E P R G ∧ p ∈ G := by
  intro M inst E P R one p h hp
  let members := fun D => {x | E x D}
  let S := {D | dense E P R D}
  have hc := (Set.to_countable S).image members
  obtain ⟨G, sub, pg, up, dir, meet⟩ := countableDenseFilter (members P) (stronger E R)
    h.1.1.2.2.1 (fun x hx y hy z hz => h.1.1.2.2.2 x y z hx hy hz)
    _ hc (by
      rintro _ ⟨D, hD, rfl⟩
      exact ⟨fun {x} hx => hD.1 x hx, hD.2⟩) p hp
  exact ⟨G, ⟨⟨fun _ hx => sub hx, ⟨p, pg⟩, up, dir⟩,
    fun D hD => meet _ ⟨D, hD, rfl⟩⟩, pg⟩

open FirstOrder FirstOrder.Language
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem genericMeetsBelow :
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (P R one p D : M) (G : Set M),
    modelsZF E → isForcing E P R one → genericOver E P R G → p ∈ G →
    denseBelow E P R D p → ∃ q ∈ G, E q D ∧ stronger E R q p := by
  intro M inst E P R one p D G H h gen pg hd
  -- Separate (D ∩ ↓p) ∪ {x | x is incompatible with p} inside M.
  let φ : Form (Option (Fin 4)) :=
    (Core.mem none (some 0) ⊓ Core.eval (some 1) none (some 2)) ⊔
      (Core.bex (some 3) (Core.eval (some (some 1)) none (some none) ⊓
        Core.eval (some (some 1)) none (some (some 2)))).not
  let v : Fin 4 → M := fun i =>
    if i = 0 then D else if i = 1 then R else if i = 2 then p else P
  obtain ⟨B, hb⟩ := cut H P
    (fun x => (E x D ∧ stronger E R x p) ∨ incompatible E P R x p) φ v (by
      intro x
      let _ := Core.interpret E
      simp only [Core.satisfies, φ, Core.bex, existClause, Formula.realize_not,
        Formula.realize_sup, Formula.realize_inf, memReal, realEval, Option.elim]
      exact Iff.rfl)
  have tr := h.1.1.2.2.2
  have db : dense E P R B := by
    refine ⟨fun x hx => ((hb x).mp hx).1, ?_⟩
    intro x hx
    by_cases hc : compatible E P R x p
    · obtain ⟨y, hy, yx, yp⟩ := hc
      obtain ⟨z, hz, zy⟩ := hd.2.2 y hy yp
      have zP := hd.1 z hz
      exact ⟨z, (hb z).mpr ⟨zP, Or.inl ⟨hz, tr z y p zP hy hd.2.1 zy yp⟩⟩,
        tr z y x zP hy hx zy yx⟩
    · exact ⟨x, (hb x).mpr ⟨hx, Or.inr hc⟩, h.1.1.2.2.1 x hx⟩
  obtain ⟨x, xg, xb⟩ := gen.2 B db
  obtain ⟨y, yg, yx, yp⟩ := gen.1.2.2.2 x xg p pg
  exact ⟨x, xg, ((hb x).mp xb).2.resolve_right
    (fun hi => hi ⟨y, gen.1.1 y yg, yx, yp⟩)⟩

end JointFoundations.FND02.Forcing
