import Mathlib.Data.Set.Finite.Lattice
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PrimeWorld
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_01

namespace PC2D1.FND04.Intuitionistic.C06_02
open PrimeWorld
universe u v
variable {P : Type u}

private theorem self_mem (A : Formula P) : A ∈ parts A := by
  cases A <;> simp [parts]

private theorem partsFinite (A : Formula P) : (parts A).Finite := by
  induction A with
  | atom | bot => simp [parts]
  | conj A B ha hb | disj A B ha hb | imp A B ha hb =>
    rw [parts]
    exact (ha.union hb).insert _

private theorem nested {A B : Formula P} (h : A ∈ parts B) : parts A ⊆ parts B := by
  induction B with
  | atom | bot =>
    simp only [parts, Set.mem_singleton_iff] at h
    subst A
    exact Set.Subset.rfl
  | conj B C hb hc | disj B C hb hc | imp B C hb hc =>
    rw [parts] at h ⊢
    rcases h with rfl | h | h
    · rw [parts]
    · exact fun _ ha => .inr (.inl (hb h ha))
    · exact fun _ ha => .inr (.inr (hc h ha))

private theorem closed (Γ : Set (Formula P)) (C : Formula P) :
    SubformulaClosed (subformulas Γ C) := by
  have sub : ∀ D ∈ subformulas Γ C, parts D ⊆ subformulas Γ C := by
    intro D hd
    obtain ⟨E,he,h⟩ := Set.mem_iUnion₂.mp hd
    exact fun _ ha => Set.mem_iUnion₂.mpr ⟨E,he,nested h ha⟩
  intro A B h
  rcases h with h | h | h <;>
    have s := sub _ h <;> rw [parts] at s <;>
    exact ⟨s (.inr (.inl (self_mem A))),s (.inr (.inr (self_mem B)))⟩

section Cone
variable {W : Type v} [Preorder W] [Nonempty W] (V : Valuation P W) (r : W)
local instance coneNonempty : Nonempty {w : W // r ≤ w} := ⟨⟨r,le_rfl⟩⟩

private def restrict : Valuation P {w : W // r ≤ w} where
  atoms p := {w | w.val ∈ V.atoms p}
  upward p _ _ h ha := V.upward p h ha

private theorem restrict_iff (A : Formula P) (w : {w : W // r ≤ w}) :
    w ∈ forcing (restrict V r) A ↔ w.val ∈ forcing V A := by
  induction A generalizing w with
  | atom | bot => rfl
  | conj A B ha hb | disj A B ha hb =>
    simp only [forcing, Set.mem_inter_iff, Set.mem_union, ha, hb]
  | imp A B ha hb =>
    rw [forcing, forcing]
    constructor
    · intro h x hx ax
      let y : {w : W // r ≤ w} := ⟨x, le_trans w.property hx⟩
      exact (hb y).mp (h y hx ((ha y).mpr ax))
    · intro h x hx ax
      exact (hb x).mpr (h x.val hx ((ha x).mp ax))
end Cone

theorem small {Γ : Set (Formula P)} {C : Formula P} (hg : Γ.Finite) (hn : ¬ Derives Γ C) :
  ∃ (W : Type u) (_ : PartialOrder W) (_ : Nonempty W) (V : Valuation P W) (r : W),
    Finite W ∧ Nat.card W ≤ 2 ^ (subformulas Γ C).ncard ∧
    (∀ w, r ≤ w) ∧ (∀ A ∈ Γ, r ∈ forcing V A) ∧ r ∉ forcing V C := by
  let F := subformulas Γ C
  have hf : F.Finite := (hg.insert C).biUnion (fun A _ => partsFinite A)
  have hc := closed Γ C
  have incl : insert C Γ ⊆ F := fun A ha => Set.mem_iUnion₂.mpr ⟨A,ha,self_mem A⟩
  have hs : Γ ⊆ F := (Set.subset_insert _ _).trans incl
  have he : C ∈ F := incl (Set.mem_insert _ _)
  obtain ⟨w,hw,nw⟩ := extension hf hc hs he hn
  let : Nonempty (World F) := ⟨w⟩
  let W := {v : World F // w ≤ v}
  let r : W := ⟨w,le_rfl⟩
  let : Nonempty W := ⟨r⟩
  let f : W → ↥(𝒫 F) := fun x => ⟨x.val.val,x.val.property.1⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(𝒫 F) => z.val) h))
  let : Finite ↥(𝒫 F) := hf.powerset
  refine ⟨W,inferInstance,inferInstance,restrict (valuation F) w,r,
    Finite.of_injective f inj,?_,fun v => v.property,?_,?_⟩
  · exact (Nat.card_le_card_of_injective f inj).trans_eq (Set.ncard_powerset F hf)
  · intro A ha
    exact (restrict_iff (valuation F) w A r).mpr ((truth hf hc A (hs ha) w).mpr (hw ha))
  · intro h
    have hm := (truth hf hc C he w).mp ((restrict_iff (valuation F) w C r).mp h)
    exact nw ⟨[(0,C)],by simp [hm],by simp [Deductions.Distinct,embedContext],
      _,.hyp (List.Mem.head _)⟩

theorem chain (p : P) :
    let A := Formula.atom p
    ∃ V : Valuation P (Fin 2), V.atoms p = {1} ∧
      0 ∉ forcing V (A.disj A.neg) ∧ 0 ∈ forcing V A.neg.neg ∧
      0 ∉ forcing V (A.neg.neg.imp A) ∧
      ¬ Derives ∅ (A.disj A.neg) ∧ ¬ Derives ∅ (A.neg.neg.imp A) := by
  let A := Formula.atom p
  let V : Valuation P (Fin 2) := {
    atoms := fun _ => {1}
    upward := by
      intro _ i j hij hi
      change i = 1 at hi
      change j = 1
      omega }
  have top : (1 : Fin 2) ∈ forcing V A := by
    change (1 : Fin 2) = 1
    rfl
  have base : (0 : Fin 2) ∉ forcing V A := by
    change (0 : Fin 2) ≠ 1
    decide
  have noNeg (i : Fin 2) : i ∉ forcing V A.neg :=
    fun h => h 1 (by omega) top
  have nn : (0 : Fin 2) ∈ forcing V A.neg.neg :=
    fun i _ h => (noNeg i h).elim
  have em : (0 : Fin 2) ∉ forcing V (A.disj A.neg) :=
    fun h => Or.elim h base (noNeg 0)
  have dne : (0 : Fin 2) ∉ forcing V (A.neg.neg.imp A) :=
    fun h => base (h 0 le_rfl nn)
  have fail {B : Formula P} (h : (0 : Fin 2) ∉ forcing V B) : ¬ Derives ∅ B :=
    fun d => h (C06_01.sound V d 0 (by simp))
  exact ⟨V,rfl,em,nn,dne,fail em,fail dne⟩

end PC2D1.FND04.Intuitionistic.C06_02
