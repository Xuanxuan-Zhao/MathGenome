import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PrimeCharacteristic

universe u
namespace JointFoundations.FND07
open OrderDual

abbrev PrimeIdeal (L : Type u) [Lattice L] := Specs.JointFoundations.FND07.PrimeIdeal L
abbrev PrimeFilter (L : Type u) [Lattice L] := Specs.JointFoundations.FND07.PrimeFilter L

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

private def buildIdeal (p : L → Prop) (hb : p ⊥) (ht : ¬ p ⊤)
    (hs : ∀ x y, p (x ⊔ y) ↔ p x ∧ p y)
    (hi : ∀ x y, p (x ⊓ y) ↔ p x ∨ p y) : PrimeIdeal L := by
  let I : OrderIdeal L := {
    carrier := {x | p x}
    lower' := by
      intro y x h hy
      exact ((hs x y).mp (by rwa [sup_eq_right.mpr h])).1
    nonempty' := ⟨⊥, hb⟩
    directed' := fun x hx y hy =>
      ⟨x ⊔ y, (hs x y).mpr ⟨hx, hy⟩, le_sup_left, le_sup_right⟩ }
  exact ⟨I, Order.Ideal.isProper_of_notMem (I := I) (p := ⊤) ht, fun x y => (hi x y).mp⟩

omit [BoundedOrder L] in
private theorem infTest (I : PrimeIdeal L) (x y : L) :
    x ⊓ y ∈ I.val ↔ x ∈ I.val ∨ y ∈ I.val :=
  ⟨I.property.2 x y, Or.rec (I.val.lower inf_le_left) (I.val.lower inf_le_right)⟩

private def complementIdeal (I : PrimeIdeal L) : PrimeIdeal Lᵒᵈ :=
  buildIdeal (L := Lᵒᵈ) (fun x => ofDual x ∉ I.val)
    I.property.1.top_notMem (fun h => h I.val.bot_mem)
    (fun x y => (not_congr (infTest I (ofDual x) (ofDual y))).trans not_or)
    (fun x y => by
      change ofDual x ⊔ ofDual y ∉ I.val ↔ _
      rw [Order.Ideal.sup_mem_iff]
      exact not_and_or)

theorem primeComplement (L : Type u) [DistribLattice L] [BoundedOrder L] :
    ∃ e : PrimeFilter L ≃ PrimeIdeal L,
      (∀ F x, x ∈ (e F).val ↔ toDual x ∉ F.val) ∧
      (∀ I x, toDual x ∈ (e.symm I).val ↔ x ∉ I.val) := by
  refine ⟨⟨complementIdeal (L := Lᵒᵈ), complementIdeal (L := L), ?_, ?_⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  all_goals
    intro I
    apply Subtype.ext
    apply SetLike.ext
    intro x
    exact not_not

private theorem boolSup (a b : Bool) : a ⊔ b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem boolInf (a b : Bool) : a ⊓ b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private def fiber (f : BoundedLatticeMap L Bool) : PrimeFilter L :=
  buildIdeal (L := Lᵒᵈ) (fun x => f (ofDual x) = true)
    (map_top f) (by change f ⊥ ≠ true; rw [map_bot]; decide)
    (fun x y => by
      change f (ofDual x ⊓ ofDual y) = true ↔ _
      rw [map_inf, boolInf])
    (fun x y => by
      change f (ofDual x ⊔ ofDual y) = true ↔ _
      rw [map_sup, boolSup])

private theorem boolExt {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

open Classical in
noncomputable def primeIndicator (F : PrimeFilter L) : BoundedLatticeMap L Bool where
  toFun x := decide (toDual x ∈ F.val)
  map_top' := decide_eq_true F.val.bot_mem
  map_bot' := decide_eq_false F.property.1.top_notMem
  map_sup' x y := by
    apply boolExt
    rw [boolSup, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact infTest (L := Lᵒᵈ) F (toDual x) (toDual y)
  map_inf' x y := by
    apply boolExt
    rw [boolInf, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact Order.Ideal.sup_mem_iff (I := F.val) (x := toDual x) (y := toDual y)

theorem primeIndicator_eq_true (F : PrimeFilter L) (x : L) :
    primeIndicator F x = true ↔ toDual x ∈ F.val := by
  classical
  exact decide_eq_true_eq.to_iff

theorem primeCharacteristic (L : Type u) [DistribLattice L] [BoundedOrder L] :
    ∃ e : PrimeFilter L ≃ BoundedLatticeMap L Bool,
      (∀ F x, e F x = true ↔ toDual x ∈ F.val) ∧
      (∀ f x, toDual x ∈ (e.symm f).val ↔ f x = true) := by
  refine ⟨⟨primeIndicator, fiber, ?_, ?_⟩, primeIndicator_eq_true, fun _ _ => Iff.rfl⟩
  · intro F
    apply Subtype.ext
    apply SetLike.ext
    intro x
    exact primeIndicator_eq_true F (ofDual x)
  · intro f
    apply DFunLike.ext
    intro x
    exact boolExt (primeIndicator_eq_true (fiber f) x)

end JointFoundations.FND07
