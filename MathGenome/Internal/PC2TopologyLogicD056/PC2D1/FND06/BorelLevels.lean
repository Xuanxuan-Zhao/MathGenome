import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels
import Mathlib.Topology.Metrizable.Basic

namespace PC2D1.FND06.BorelLevels
open Ordinal TopologicalSpace Set
universe u v
namespace Realization
abbrev Additive := @PC2D1.FND06.BorelLevels.Additive.{u}
abbrev Multiplicative := @PC2D1.FND06.BorelLevels.Multiplicative.{u}
abbrev Ambiguous := @PC2D1.FND06.BorelLevels.Ambiguous.{u}
end Realization
variable {X : Type u} [TopologicalSpace X] {ξ η : Ordinal.{0}} {s t : Set X}

theorem additive_one : Additive 1 s ↔ IsOpen s := by
  rw [Additive]
  simp

theorem additive_iff (h : 1 < ξ) : Additive ξ s ↔
    ∃ a : ℕ → Set X, (∀ n, ∃ η, 1 ≤ η ∧ η < ξ ∧ Multiplicative η (a n)) ∧
      (⋃ n, a n) = s := by
  rw [Additive]
  simp [h, h.ne', Multiplicative]

theorem additive_iUnion (h : 1 ≤ ξ) (a : ℕ → Set X) (ha : ∀ n, Additive ξ (a n)) :
    Additive ξ (⋃ n, a n) := by
  rcases h.eq_or_lt with rfl | h
  · exact additive_one.mpr (isOpen_iUnion fun i => additive_one.mp (ha i))
  choose b hb eb using fun i => (additive_iff h).mp (ha i)
  refine (additive_iff h).mpr ⟨fun k => b k.unpair.1 k.unpair.2,
    fun k => hb _ _, ?_⟩
  ext x
  simp only [mem_iUnion, ← eb]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,_,hk⟩
  · rintro ⟨i,j,hij⟩
    exact ⟨Nat.pair i j, by simpa using hij⟩

theorem additive_union (h : 1 ≤ ξ) (hs : Additive ξ s) (ht : Additive ξ t) :
    Additive ξ (s ∪ t) := by
  let a := fun n : ℕ => if n = 0 then s else t
  have e : (⋃ n, a n) = s ∪ t := by
    ext x
    rw [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n,hn⟩
      by_cases h : n = 0
      · exact Or.inl (by simpa [a,h] using hn)
      · exact Or.inr (by simpa [a,h] using hn)
    · rintro (hx | hx)
      · exact ⟨0,hx⟩
      · exact ⟨1,hx⟩
  rw [← e]
  apply additive_iUnion h
  intro n
  unfold a
  split <;> assumption

theorem multiplicative_inter (h : 1 ≤ ξ) (hs : Multiplicative ξ s)
    (ht : Multiplicative ξ t) : Multiplicative ξ (s ∩ t) := by
  unfold Multiplicative
  rw [compl_inter]
  exact additive_union h hs ht

theorem of_lower_mult (h : 1 ≤ ξ) (e : ξ < η) (hs : Multiplicative ξ s) :
    Additive η s :=
  (additive_iff (h.trans_lt e)).mpr ⟨fun _ => s, fun _ => ⟨ξ,h,e,hs⟩, iUnion_const _⟩

section Metric
variable [MetrizableSpace X]

theorem additive_raise (h : 1 ≤ ξ) (e : ξ < η) (hs : Additive ξ s) :
    Additive η s := by
  apply (additive_iff (h.trans_lt e)).mpr
  rcases h.eq_or_lt with rfl | h
  · obtain ⟨a,ha,ea⟩ := (additive_one.mp hs).isClosed_compl.isGδ.eq_iInter_nat
    refine ⟨fun n => (a n)ᶜ, fun n => ⟨1,le_rfl,e,?_⟩, ?_⟩
    · simpa [Multiplicative, additive_one] using ha n
    · simpa [compl_iInter] using (congrArg compl ea).symm
  obtain ⟨a,ha,ea⟩ := (additive_iff h).mp hs
  refine ⟨a,fun n => ?_,ea⟩
  obtain ⟨i,hi,hi',hmi⟩ := ha n
  exact ⟨i,hi,hi'.trans e,hmi⟩

theorem higher {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    {ξ η : Ordinal.{0}} {s : Set X} (h : 1 ≤ ξ) (e : ξ < η) (hs : Additive ξ s ∨ Multiplicative ξ s) :
    Ambiguous η s := by
  rcases hs with hs | hs
  · exact ⟨additive_raise h e hs, of_lower_mult h e (by simpa [Multiplicative])⟩
  · exact ⟨of_lower_mult h e hs, additive_raise h e hs⟩

theorem additive_inter (h : 1 ≤ ξ) (hs : Additive ξ s) (ht : Additive ξ t) :
    Additive ξ (s ∩ t) := by
  rcases h.eq_or_lt with rfl | h
  · exact additive_one.mpr ((additive_one.mp hs).inter (additive_one.mp ht))
  obtain ⟨a,ha,rfl⟩ := (additive_iff h).mp hs
  obtain ⟨b,hb,rfl⟩ := (additive_iff h).mp ht
  rw [iUnion_inter]
  apply additive_iUnion h.le
  intro i
  rw [inter_iUnion]
  apply additive_iUnion h.le
  intro j
  obtain ⟨k,hk,ek,ak⟩ := ha i
  obtain ⟨l,hl,el,bl⟩ := hb j
  rcases lt_trichotomy k l with e | rfl | e
  · exact of_lower_mult hl el (multiplicative_inter hl (higher hk e (.inr ak)).2 bl)
  · exact of_lower_mult hk ek (multiplicative_inter hk ak bl)
  · exact of_lower_mult hk ek (multiplicative_inter hk ak (higher hl e (.inr bl)).2)

theorem closure : Expected.closure.{u} := by
  intro Y _ _ i h
  have hu : Additive i (univ : Set Y) := by
    rcases h.eq_or_lt with rfl | h
    · exact additive_one.mpr isOpen_univ
    · exact additive_raise le_rfl h (additive_one.mpr isOpen_univ)
  refine ⟨additive_iUnion h,hu,fun _ _ => additive_inter h,?_,?_,?_⟩
  · intro a ha
    unfold Multiplicative
    rw [compl_iInter]
    exact additive_iUnion h _ ha
  · simpa [Multiplicative] using hu
  · intro s t hs ht
    unfold Multiplicative
    rw [compl_union]
    exact additive_inter h hs ht
end Metric

open MeasurableSpace

theorem additive_borel (hs : Additive ξ s) : @MeasurableSet X (borel X) s := by
  change GenerateMeasurable {u : Set X | IsOpen u} s
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    rw [Additive] at hs
    rcases hs with ⟨_,ho⟩ | ⟨_,a,ha,rfl⟩
    · exact .basic _ ho
    apply GenerateMeasurable.iUnion
    intro n
    obtain ⟨j,_,e,hj⟩ := ha n
    simpa using GenerateMeasurable.compl _ (ih j e hj)

theorem exhaustion [MetrizableSpace X] (s : Set X) :
    @MeasurableSet X (borel X) s ↔ ∃ ξ : Ordinal.{0}, 1 ≤ ξ ∧ ξ < ω₁ ∧ Additive ξ s := by
  constructor
  · intro hs
    change GenerateMeasurable {u : Set X | IsOpen u} s at hs
    have ho : (1 : Ordinal.{0}) < ω₁ := one_lt_omega0.trans omega0_lt_omega_one
    induction hs with
    | basic u hu => exact ⟨1,le_rfl,ho,additive_one.mpr hu⟩
    | empty => exact ⟨1,le_rfl,ho,additive_one.mpr isOpen_empty⟩
    | compl t _ ih =>
      obtain ⟨i,hi,ei,ht⟩ := ih
      exact ⟨Order.succ i, hi.trans (Order.lt_succ i).le,
        (Cardinal.isSuccLimit_omega 1).succ_lt ei, (higher hi (Order.lt_succ i) (.inl ht)).2⟩
    | iUnion a _ ih =>
      choose i hi ei ha using ih
      have h := (hi 0).trans (Ordinal.le_iSup i 0)
      refine ⟨_,h,Ordinal.iSup_lt_omega_one ei,additive_iUnion h a ?_⟩
      intro n
      rcases (Ordinal.le_iSup i n).eq_or_lt with e | e
      · exact e ▸ ha n
      · exact additive_raise (hi n) e (ha n)
  · rintro ⟨i,_,_,hs⟩
    exact additive_borel hs

theorem additive_preimage {Y : Type v} [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {s : Set Y} (hs : Additive ξ s) : Additive ξ (f ⁻¹' s) := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    rw [Additive] at hs
    rcases hs with ⟨rfl,ho⟩ | ⟨h,a,ha,rfl⟩
    · exact additive_one.mpr (ho.preimage hf)
    refine (additive_iff h).mpr ⟨fun n => f ⁻¹' a n,fun n => ?_,(preimage_iUnion).symm⟩
    obtain ⟨j,hj,e,hj'⟩ := ha n
    exact ⟨j,hj,e,ih j e hj'⟩

theorem preimages : Expected.preimages.{u,v} := by
  intro X _ Y _ f hf s i
  exact ⟨additive_preimage hf, fun h => additive_preimage hf h,
    fun h => ⟨additive_preimage hf h.1,additive_preimage hf h.2⟩⟩

theorem additive_extend {D : Set X} {s : Set D} (hs : Additive ξ s) :
    ∃ t : Set X, Additive ξ t ∧ Subtype.val ⁻¹' t = s := by
  induction ξ using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    rw [Additive] at hs
    rcases hs with ⟨rfl,ho⟩ | ⟨h,a,ha,rfl⟩
    · obtain ⟨t,ht,et⟩ := isOpen_induced_iff.mp ho
      exact ⟨t,additive_one.mpr ht,et⟩
    have pieces (n : ℕ) : ∃ t : Set X,
        (∃ j, 1 ≤ j ∧ j < i ∧ Multiplicative j t) ∧ (Subtype.val : D → X) ⁻¹' t = a n := by
      obtain ⟨j,hj,e,hj'⟩ := ha n
      obtain ⟨t,ht,et⟩ := ih j e hj'
      refine ⟨tᶜ,⟨j,hj,e,by simpa [Multiplicative] using ht⟩,?_⟩
      rw [preimage_compl,et,compl_compl]
    choose t ht et using pieces
    exact ⟨⋃ n, t n,(additive_iff h).mpr ⟨t,ht,rfl⟩,by simp only [preimage_iUnion,et]⟩

theorem traces : Expected.traces.{u} := by
  intro X _ D s i
  refine ⟨⟨additive_extend,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨t,ht,rfl⟩
    exact additive_preimage continuous_subtype_val ht
  · intro hs
    obtain ⟨t,ht,et⟩ := additive_extend hs
    exact ⟨tᶜ,by simpa [Multiplicative] using ht,by rw [preimage_compl,et,compl_compl]⟩
  · rintro ⟨t,ht,rfl⟩
    exact additive_preimage continuous_subtype_val ht

end PC2D1.FND06.BorelLevels
