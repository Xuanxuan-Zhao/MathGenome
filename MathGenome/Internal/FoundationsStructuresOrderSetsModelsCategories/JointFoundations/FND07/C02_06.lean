import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PrimeCharacteristic
import Mathlib.Order.Preorder.Finite

universe u
namespace JointFoundations.FND07
open OrderDual

private theorem finiteBounds (L : Type u) [Lattice L] [Finite L] [Nonempty L] :
    Nonempty (BoundedOrder L) := by
  obtain ⟨t, _, ht⟩ := (Set.univ : Set L).toFinite.exists_maximal Set.univ_nonempty
  obtain ⟨b, _, hb⟩ := (Set.univ : Set L).toFinite.exists_minimal Set.univ_nonempty
  exact ⟨{ top := t
           le_top := fun x => le_sup_right.trans (ht (Set.mem_univ (t ⊔ x)) le_sup_left)
           bot := b
           bot_le := fun x => (hb (Set.mem_univ (b ⊓ x)) inf_le_left).trans inf_le_right }⟩

variable {L : Type u} [DistribLattice L] [Finite L] [Nonempty L]

theorem finitePrimeSeparation (I : OrderIdeal L) (F : OrderFilter L)
    (h : ∀ x : L, x ∈ I → toDual x ∉ F) :
    ∃ (J : PrimeIdeal L) (G : PrimeFilter L), I ≤ J.val ∧
      (∀ x : L, x ∈ J.val → toDual x ∉ F) ∧
      (∀ x : L, toDual x ∈ G.val ↔ x ∉ J.val) := by
  obtain ⟨bounds⟩ := finiteBounds L
  let _ := bounds
  obtain ⟨i, hi, hmax⟩ := (I : Set L).toFinite.exists_maximal I.nonempty
  have hig : ∀ x ∈ I, x ≤ i :=
    fun x hx => le_sup_right.trans (hmax (Order.Ideal.sup_mem hi hx) le_sup_left)
  let S : Set L := {x | toDual x ∉ F}
  obtain ⟨j, hij, hj, hm⟩ := S.toFinite.exists_le_maximal (a := i) (h i hi)
  have avoid (x : L) (hx : x ≤ j) : toDual x ∉ F :=
    fun hf => hj (F.lower (show toDual j ≤ toDual x from hx) hf)
  have force (x : L) (hx : ¬ x ≤ j) : toDual (j ⊔ x) ∈ F := by
    by_contra hn
    exact hx (le_sup_right.trans (hm (show j ⊔ x ∈ S from hn) le_sup_left))
  have prime (x y : L) (hxy : x ⊓ y ≤ j) : x ≤ j ∨ y ≤ j := by
    by_cases hx : x ≤ j
    · exact Or.inl hx
    right
    by_contra hy
    have hf : toDual ((j ⊔ x) ⊓ (j ⊔ y)) ∈ F :=
      Order.Ideal.sup_mem (force x hx) (force y hy)
    rw [← sup_inf_left, sup_eq_left.mpr hxy] at hf
    exact hj hf
  have proper : (Order.Ideal.principal j).IsProper :=
    Order.Ideal.isProper_of_notMem (p := ⊤) (fun hx => avoid ⊤ hx F.bot_mem)
  let J : PrimeIdeal L := ⟨Order.Ideal.principal j, proper, prime⟩
  obtain ⟨e, _, he⟩ := primeComplement L
  exact ⟨J, e.symm J, fun {x} hx => (hig x hx).trans hij, avoid, he J⟩

theorem finitePointSeparation (a b : L) (hab : ¬ a ≤ b) :
    ∃ G : PrimeFilter L, toDual a ∈ G.val ∧ toDual b ∉ G.val ∧
      ∃ bounds : BoundedOrder L, letI := bounds;
        ∃ f : BoundedLatticeMap L Bool, f a = true ∧ f b = false ∧
          ∀ x, f x = true ↔ toDual x ∈ G.val := by
  obtain ⟨J, G, hJ, hd, hc⟩ := finitePrimeSeparation (L := L)
    (Order.Ideal.principal b) (Order.Ideal.principal (toDual a))
    (fun x hx hy => hab (le_trans (show a ≤ x from hy) hx))
  have ha := (hc a).mpr (fun h => hd a h le_rfl)
  have hb : toDual b ∉ G.val := fun h => (hc b).mp h (hJ Order.Ideal.mem_principal_self)
  obtain ⟨bounds⟩ := finiteBounds L
  let _ := bounds
  obtain ⟨e, he, _⟩ := primeCharacteristic L
  refine ⟨G, ha, hb, bounds, e G, (he G a).mpr ha, ?_, he G⟩
  exact Bool.eq_false_iff.mpr (fun h => hb ((he G b).mp h))

end JointFoundations.FND07
