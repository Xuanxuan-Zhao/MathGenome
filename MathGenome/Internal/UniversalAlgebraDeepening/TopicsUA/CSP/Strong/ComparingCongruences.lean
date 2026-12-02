import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ComparingCongruences
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.CongruenceBridge
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedLinking

/-! Comparing ambient congruences on a strong subalgebra (SA13). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open ChainIntersectionSpec (dividingMeet)
open ChainSaturationSpec (earlierDividingMeet)
open Bridges.Spec (congruenceGraph quotientPairMap)
open private dividingMeet_rel from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe s u

section Compare

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
  {B : Set A}

/-- A final dividing step extends the given chain and preserves its earlier labels. -/
private def appendDividingStep (chain : Chain M () B Set.univ)
    {σ : Congruence M} {C : Set A} (step : IsDividingStep () .D σ C B) :
    Chain M () C Set.univ where
  ambient := chain.ambient
  length := chain.length + 1
  domain := Fin.snoc chain.domain C
  first := (Fin.snoc_castSucc _ _ 0).trans chain.first
  last := Fin.snoc_last _ _
  subalgebra i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact step.properSubalgebra.1
    · rw [Fin.snoc_castSucc]
      exact chain.subalgebra j
  label := Fin.snoc chain.label (.D σ)
  chainType i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      trivial
    · rw [Fin.snoc_castSucc]
      exact chain.chainType j
  step i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change StepsSpec.isStep ()
        (Fin.snoc (α := fun _ => StepType M) chain.label (.D σ) (Fin.last chain.length))
        (Fin.snoc (α := fun _ => Set A) chain.domain C (Fin.last (chain.length + 1)))
        (Fin.snoc (α := fun _ => Set A) chain.domain C (Fin.last chain.length).castSucc)
      simp only [Fin.snoc_last, Fin.snoc_castSucc, chain.last]
      exact step
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact chain.step j

private theorem earlierMeet_appendDividingStep (chain : Chain M () B Set.univ)
    {σ : Congruence M} {C : Set A} (step : IsDividingStep () .D σ C B) :
    earlierDividingMeet (appendDividingStep chain step) (Fin.last chain.length) =
      dividingMeet chain := by
  unfold earlierDividingMeet dividingMeet
  congr 1
  ext η
  change (∃ i : Fin (chain.length + 1), i < Fin.last chain.length ∧
      Fin.snoc (α := fun _ => StepType M) chain.label (.D σ) i = .D η) ↔
      ∃ j : Fin chain.length, chain.label j = .D η
  constructor
  · rintro ⟨i, hi, hlabel⟩
    let j : Fin chain.length := i.castLT hi
    have hj : j.castSucc = i := Fin.ext rfl
    refine ⟨j, ?_⟩
    rw [← hj, Fin.snoc_castSucc] at hlabel
    exact hlabel
  · rintro ⟨j, hj⟩
    exact ⟨j.castSucc, j.castSucc_lt_last, (Fin.snoc_castSucc _ _ _).trans hj⟩

omit [Finite A] in
private theorem full_quotient_image_iff (σ δ : Congruence M) :
    quotientPairMap σ σ '' (congruenceGraph δ ∩ (B ×ˢ B)) =
        quotientImage σ B ×ˢ quotientImage σ B ↔
      ∀ q q' : quotientImage σ B, ∃ a ∈ B, ∃ b ∈ B,
        σ.quotientMap a = q.val ∧ σ.quotientMap b = q'.val ∧ δ a b := by
  constructor
  · intro h q q'
    have hmem : (q.val, q'.val) ∈ quotientPairMap σ σ ''
        (congruenceGraph δ ∩ (B ×ˢ B)) := h.symm ▸ ⟨q.property, q'.property⟩
    obtain ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, hpair⟩ := hmem
    exact ⟨a, ha, b, hb, congrArg Prod.fst hpair, congrArg Prod.snd hpair, hab⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a, b⟩, ⟨_, ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨q, q'⟩ ⟨hq, hq'⟩
      obtain ⟨a, ha, b, hb, heqa, heqb, hab⟩ := h ⟨q, hq⟩ ⟨q', hq'⟩
      exact ⟨(a, b), ⟨hab, ha, hb⟩, Prod.ext heqa heqb⟩

/-- A missing pair of classes gives the singleton case of strong-chain saturation
at the step selecting the first class. -/
private theorem inf_dividingMeet_le (chain : Chain M () B Set.univ)
    {σ δ : Congruence M} (hσ : Divides () σ B)
    (hnonfull : ¬ ∀ q q' : quotientImage σ B, ∃ a ∈ B, ∃ b ∈ B,
        σ.quotientMap a = q.val ∧ σ.quotientMap b = q'.val ∧ δ a b) :
    δ ⊓ dividingMeet chain ≤ σ := by
  classical
  obtain ⟨q, hq⟩ := not_forall.mp hnonfull
  obtain ⟨q', hmiss⟩ := not_forall.mp hq
  let C := B ∩ σ.quotientMap ⁻¹' {q.val}
  have hC : C.Nonempty := by
    obtain ⟨a, ha, heq⟩ := q.property
    exact ⟨a, ha, heq⟩
  have hstep : IsDividingStep () .D σ C B :=
    ⟨hσ, hσ.2.1, hC, ⟨q.val, rfl⟩⟩
  let extended := appendDividingStep chain hstep
  have hlabel : extended.label (Fin.last chain.length) = .D σ :=
    Fin.snoc_last (α := fun _ => StepType M) (.D σ) chain.label
  have hparent : extended.domain (Fin.last chain.length).castSucc = B :=
    (Fin.snoc_castSucc (α := fun _ => Set A) C chain.domain
      (Fin.last chain.length)).trans chain.last
  have hchild : extended.domain (Fin.last chain.length).succ = C := extended.last
  have hmeet : earlierDividingMeet extended (Fin.last chain.length) = dividingMeet chain :=
    earlierMeet_appendDividingStep chain hstep
  have h := strongChainSaturation extended (Fin.last chain.length) hlabel δ
  dsimp only at h
  erw [hparent, hchild, hmeet] at h
  apply h.2
  refine h.1.resolve_left ?_
  intro hfull
  have hq'mem : q'.val ∈ StepsSpec.quotientImage σ (StepsSpec.saturation δ C ∩ B) :=
    hfull.symm ▸ q'.property
  obtain ⟨b, ⟨hbSat, hb⟩, heqb⟩ := hq'mem
  obtain ⟨a, ha, hab⟩ := (mem_saturation_iff δ C b).mp hbSat
  exact hmiss ⟨a, ha.1, b, hb, ha.2, heqb, hab⟩

omit [Finite A] in
private theorem leftLinking_composite_iff (δ α : Congruence M) {a b : A} :
    leftLinking {p : A × A | Relation.Comp δ α p.1 p.2} a b ↔ (δ ⊔ α) a b := by
  let Q : Set (A × A) := {p | Relation.Comp δ α p.1 p.2}
  have hedge {x y : A} (h : (x, y) ∈ Q) : (δ ⊔ α) x y := by
    obtain ⟨z, hxz, hzy⟩ := h
    exact (δ ⊔ α).toSetoid.trans'
      ((le_sup_left : δ ≤ δ ⊔ α) hxz) ((le_sup_right : α ≤ δ ⊔ α) hzy)
  have hcommon {x y : A} (h : ∃ z, (x, z) ∈ Q ∧ (y, z) ∈ Q) : (δ ⊔ α) x y := by
    obtain ⟨z, hxz, hyz⟩ := h
    exact (δ ⊔ α).toSetoid.trans' (hedge hxz) ((δ ⊔ α).toSetoid.symm' (hedge hyz))
  have hdiag (x : A) : (x, x) ∈ Q := ⟨x, δ.toSetoid.refl' x, α.toSetoid.refl' x⟩
  constructor
  · intro h
    induction h with
    | single h => exact hcommon h
    | tail _ h ih => exact (δ ⊔ α).toSetoid.trans' ih (hcommon h)
  · intro h
    have hpath := (Congruence.sup_rel_iff δ α a b).mp h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with heq | hpath
    · subst b
      exact .single ⟨a, hdiag a, hdiag a⟩
    refine Relation.TransGen.mono (fun x y hxy => ⟨y, ?_, hdiag y⟩) a b hpath
    rcases hxy with hd | hα
    · exact ⟨y, hd, α.toSetoid.refl' y⟩
    · exact ⟨x, δ.toSetoid.refl' x, hα⟩

/-- SA13 for a congruence whose restricted image omits a pair of classes. -/
theorem compareCongruences : ComparingCongruencesSpec.compareCongruences.{u} := by
  classical
  intro n A _ M B chain σ δ hσ hnonfull
  dsimp only
  let ω := dividingMeet chain
  let α := σ ⊓ ω
  let δ' := δ ⊔ α
  have hδ : δ ⊓ ω ≤ σ :=
    inf_dividingMeet_le chain hσ (fun h => hnonfull ((full_quotient_image_iff σ δ).mpr h))
  have hω {a b : A} (ha : a ∈ B) (hb : b ∈ B) : ω a b :=
    dividingMeet_rel chain ha hb
  have hδ' : δ' ⊓ ω ≤ σ := by
    apply inf_dividingMeet_le chain hσ
    intro hfull
    let Q : Set (A × A) := {p | Relation.Comp δ α p.1 p.2}
    have hQ : IsCompatibleRelation M M Q := by
      intro f p hp
      exact (δ.compatible.comp α.compatible) f (fun i => (p i).1) (fun i => (p i).2) hp
    have hdiag (a : A) : (a, a) ∈ Q := ⟨a, δ.toSetoid.refl' a, α.toSetoid.refl' a⟩
    have hsub : IsSubdirect Q :=
      (isSubdirect_iff Q).mpr ⟨fun a => ⟨a, hdiag a⟩, fun a => ⟨a, hdiag a⟩⟩
    have hne : (Q ∩ (B ×ˢ B)).Nonempty := by
      obtain ⟨a, ha⟩ : B.Nonempty := chain.last ▸ (chain.subalgebra (Fin.last chain.length)).2
      exact ⟨(a, a), hdiag a, ha, ha⟩
    obtain ⟨hB, hnontrivial, hBA, hCenter⟩ := hσ.2.2.2
    have hlink (q q' : quotientImage σ B) : ∃ a ∈ B, ∃ b ∈ B,
        σ.quotientMap a = q.val ∧ σ.quotientMap b = q'.val ∧ leftLinking Q a b := by
      obtain ⟨a, ha, b, hb, hqa, hqb, hab⟩ := hfull q q'
      exact ⟨a, ha, b, hb, hqa, hqb, (leftLinking_composite_iff δ α).mpr hab⟩
    have hretained :=
      retainedLinking σ hB hQ hsub ⟨chain⟩ ⟨chain⟩ hne hBA hCenter hlink
    have hedge {a c : A} (h : (a, c) ∈ Q ∩ (B ×ˢ B)) : σ a c := by
      obtain ⟨⟨b, hab, hbc⟩, ha, hc⟩ := h
      have hbc' := (Congruence.inf_rel_iff σ ω b c).mp hbc
      have habω := ω.toSetoid.trans' (hω ha hc) (ω.toSetoid.symm' hbc'.2)
      exact σ.toSetoid.trans' (hδ ((Congruence.inf_rel_iff δ ω a b).mpr ⟨hab, habω⟩)) hbc'.1
    have hcommon {a b : A}
        (h : ∃ c, (a, c) ∈ Q ∩ (B ×ˢ B) ∧ (b, c) ∈ Q ∩ (B ×ˢ B)) : σ a b := by
      obtain ⟨c, hac, hbc⟩ := h
      exact σ.toSetoid.trans' (hedge hac) (σ.toSetoid.symm' (hedge hbc))
    have hstays {a b : A} (h : leftLinking (Q ∩ (B ×ˢ B)) a b) : σ a b := by
      induction h with
      | single h => exact hcommon h
      | tail _ h ih => exact σ.toSetoid.trans' ih (hcommon h)
    obtain ⟨q, q', hqq'⟩ := hnontrivial.exists_pair_ne
    obtain ⟨a, _, b, _, hqa, hqb, hab⟩ := hretained q q'
    have hab' := (σ.quotientMap_eq_iff a b).mpr (hstays hab)
    exact hqq' (Subtype.ext (hqa.symm.trans (hab'.trans hqb)))
  have heq : δ' ⊓ ω = α :=
    le_antisymm (le_inf hδ' inf_le_right) (le_inf le_sup_right inf_le_right)
  refine ⟨hδ, heq, ?_, ?_⟩
  · intro a b hab
    exact hδ ((Congruence.inf_rel_iff δ ω _ _).mpr ⟨hab, hω a.property b.property⟩)
  · intro a b
    have habω := hω a.property b.property
    exact ⟨fun hab => hδ' ((Congruence.inf_rel_iff δ' ω _ _).mpr ⟨hab, habω⟩),
      fun hab => (le_sup_right : α ≤ δ') ((Congruence.inf_rel_iff σ ω _ _).mpr ⟨hab, habω⟩)⟩

end Compare

/-- The independent bridge assertion of SA13. -/
theorem exists_bridge_with_composite_diagonal :
    ComparingCongruencesSpec.bridgeDiagonal.{s, u} :=
  @exists_bridge_of_inf_eq

end TopicsUA.CSP.Strong
