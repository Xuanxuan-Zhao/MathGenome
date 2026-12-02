import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.BridgeTypeTransport
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.PairObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.BridgeTypeTransport
namespace TopicsUA.CSP.Strong

open UniversalAlgebra Bridges
open OperationIdentitiesSpec (signature)
open ChainIntersectionSpec (dividingMeet)
open private strongIn_appendWeakStep dividingMeet_rel
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private memDividingClassOfEq liftThroughRestriction
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation
open private appendDividingStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences

universe u

private theorem exists_designated_operation {n : ℕ} {A : Type u}
    (M : Algebra (signature n) A) :
    ∃ w, M = OperationIdentitiesSpec.algebra w := by
  refine ⟨M.op (), ?_⟩
  cases M
  congr

private abbrev Individual {n : ℕ} {A : Type u} {M : Algebra (signature n) A} :
    StepType M → Prop
  | .BA | .C | .S | .L _ | .PC _ => True
  | .D _ | .multiple _ => False

variable {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}

private theorem strong_of_individual_step {B C : Set A} {T : StepType M}
    (hB : IsStrong M () B) (ht : Individual T) (hs : IsStep () T C B) :
    IsStrong M () C := by
  cases T with
  | BA => exact strongIn_appendWeakStep (T := .BA) hB trivial (Or.inr hs)
  | C => exact strongIn_appendWeakStep (T := .C) hB trivial (Or.inr hs)
  | S => exact strongIn_appendWeakStep (T := .S) hB trivial (Or.inr hs)
  | D σ => exact ht.elim
  | multiple t => exact ht.elim
  | L σ | PC σ =>
    exact strongIn_appendWeakStep (T := .D σ) hB trivial
      (Or.inr ⟨hs.1, hs.1.2.1, hs.2.2⟩)

private theorem restrict_incompatible_step {B D C E : Set A} {T U : StepType M}
    (hB : IsStrong M () B) (hD : IsStrong M () D)
    (hC : IsStep () T C B) (hE : IsStep () U E D)
    (hdis : Disjoint C E) (hCD : (C ∩ D).Nonempty) (hBE : (B ∩ E).Nonempty) :
    IsStep () T (C ∩ D) (B ∩ D) := by
  rcases restrictStrongStep hB hD hC with hempty | ⟨heq, _, _⟩ | hstep
  · exact (hCD.ne_empty hempty).elim
  · obtain ⟨x, hxB, hxE⟩ := hBE
    have hx : x ∈ C ∩ D := heq.symm ▸ ⟨hxB, hE.properSubalgebra.2.le hxE⟩
    exact (Set.disjoint_left.mp hdis hx.1 hxE).elim
  · exact hstep

private theorem binary_center_meet {B C E : Set A}
    (hC : IsBAStep M () C B) (hE : IsCenterStep M () E B) :
    (C ∩ E).Nonempty := by
  obtain ⟨_, _, hB, hba⟩ := hC
  obtain ⟨_, ⟨⟨_, e, he⟩, _⟩, _, hc⟩ := hE
  obtain ⟨x, hxC, hxE⟩ := binaryAbsorber_inter_center_nonempty hba.2 hc.2
    ⟨⟨e, hc.1 he⟩, he⟩
  exact ⟨x.val, hxC, hxE⟩

private theorem dividing_meets_restriction {B C E : Set A} {σ : Congruence M}
    {t : DividingType}
    (hE : IsDividingStep () t σ E B)
    (hC : ∃ hB : IsSubuniverse M B, C ⊆ B ∧
      (IsBinaryAbsorber hB.algebra (subsetIn C B) ∨ IsCenter hB.algebra () (subsetIn C B)))
    (hne : C.Nonempty) :
    (C ∩ E).Nonempty := by
  have hEB := hE.properSubalgebra.2.le
  obtain ⟨hdiv, _, ⟨a, ha⟩, hclass⟩ := hE
  obtain ⟨hm, _, _, hB, _, hba, hc⟩ := hdiv
  obtain ⟨_, hCB, hrestrict⟩ := hC
  let f := quotientImageMap σ hB
  let q : quotientImage σ B := ⟨σ.quotientMap a, a, hEB ha, rfl⟩
  have hhit : ∃ x : B, ∀ _ : Unit, Hom.id hB.algebra x ∈ subsetIn C B := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hCB hx⟩, fun _ => hx⟩
  obtain ⟨x, hxq, hxC⟩ := liftThroughRestriction f (fun _ : Unit => Hom.id hB.algebra)
    (quotientImageMap_surjective σ hB) (hm.quotientImage σ hB).2 (hm.subuniverse hB).2
    ⟨hba, hc⟩ hrestrict hhit q
  have heq : σ.quotientMap x.val = σ.quotientMap a := congrArg Subtype.val hxq
  exact ⟨x.val, hxC (), memDividingClassOfEq hclass x.property ha heq⟩

private theorem binary_dividing_meet {B C E : Set A} {σ : Congruence M}
    {t : DividingType} (hC : IsBAStep M () C B) (hE : IsDividingStep () t σ E B) :
    (C ∩ E).Nonempty := by
  obtain ⟨_, hproper, hB, habs⟩ := hC
  exact dividing_meets_restriction hE ⟨hB, habs.1, Or.inl habs.2⟩ hproper.1.2

private theorem center_dividing_meet {B C E : Set A} {σ : Congruence M}
    {t : DividingType} (hC : IsCenterStep M () C B) (hE : IsDividingStep () t σ E B) :
    (C ∩ E).Nonempty := by
  obtain ⟨_, hproper, hB, hc⟩ := hC
  exact dividing_meets_restriction hE ⟨hB, hc.1, Or.inr hc.2⟩ hproper.1.2

private theorem dividingMeet_le_append {B E : Set A} {τ : Congruence M}
    (b : Chain M () B Set.univ) (hE : IsDividingStep () .D τ E B) :
    dividingMeet b ⊓ τ ≤ dividingMeet (appendDividingStep b hE) := by
  apply le_sInf
  rintro η ⟨i, hi⟩
  change Fin.snoc (α := fun _ => StepType M) b.label (.D τ) i = .D η at hi
  refine Fin.lastCases ?_ (fun j => ?_) i hi
  · intro h
    rw [Fin.snoc_last] at h
    cases h
    exact inf_le_right
  · intro h
    rw [Fin.snoc_castSucc] at h
    exact inf_le_left.trans (sInf_le ⟨j, h⟩)

private theorem meet_le_of_incompatible_classes
    {B D C E : Set A} {σ τ : Congruence M} {t₁ t₂ : DividingType}
    (b : Chain M () B Set.univ) (d : Chain M () D Set.univ)
    (hC : IsDividingStep () t₁ σ C B) (hE : IsDividingStep () t₂ τ E D)
    (hdis : Disjoint C E) (hBE : (B ∩ E).Nonempty) :
    (dividingMeet b ⊓ dividingMeet d) ⊓ τ ≤ σ := by
  let step : IsDividingStep () .D τ E D := ⟨hE.1, hE.1.2.1, hE.2.2⟩
  have h := intersectionDividingImage b (appendDividingStep d step) hC.1 hBE
  rcases h with hfull | ⟨_, hle⟩
  · obtain ⟨x, hx⟩ := hC.2.2.1
    have hxq : σ.quotientMap x ∈ StepsSpec.quotientImage σ B :=
      ⟨x, hC.properSubalgebra.2.le hx, rfl⟩
    rw [← hfull] at hxq
    obtain ⟨y, ⟨hyB, hyE⟩, hyx⟩ := hxq
    exact (Set.disjoint_left.mp hdis (memDividingClassOfEq hC.2.2.2 hyB hx hyx) hyE).elim
  · rw [inf_assoc]
    exact (inf_le_inf_left _ (dividingMeet_le_append d step)).trans hle

private theorem bridge_of_incompatible_classes
    {B D C E : Set A} {σ τ : Congruence M} {t₁ t₂ : DividingType}
    (hB : IsStrong M () B) (hD : IsStrong M () D)
    (hC : IsDividingStep () t₁ σ C B) (hE : IsDividingStep () t₂ τ E D)
    (hdis : Disjoint C E) (hCD : (C ∩ D).Nonempty) (hBE : (B ∩ E).Nonempty) :
    ∃ R : Set ((A × A) × (A × A)),
      IsBridge σ τ R ∧ diagonal R = {p | Relation.Comp σ τ p.1 p.2} := by
  obtain ⟨b⟩ := hB
  obtain ⟨d⟩ := hD
  let ω := dividingMeet b ⊓ dividingMeet d
  have hτ : ω ⊓ τ ≤ σ := meet_le_of_incompatible_classes b d hC hE hdis hBE
  have hσ : ω ⊓ σ ≤ τ := by
    simpa only [inf_comm (dividingMeet d) (dividingMeet b)] using
      meet_le_of_incompatible_classes d b hE hC hdis.symm
        (Set.inter_comm C D ▸ hCD)
  apply exists_bridge_of_inf_eq hC.1.2.1 hE.1.2.1
    (le_antisymm (le_inf inf_le_left hσ) (le_inf inf_le_left hτ))
  intro heq
  obtain ⟨x, hxC, hxD⟩ := hCD
  obtain ⟨y, hyB, hyE⟩ := hBE
  have hxy : ω y x := (Congruence.inf_rel_iff _ _ _ _).mpr
    ⟨dividingMeet_rel b hyB (hC.properSubalgebra.2.le hxC),
      dividingMeet_rel d (hE.properSubalgebra.2.le hyE) hxD⟩
  have hxy' : (ω ⊓ σ) y x := heq.symm ▸ hxy
  have hyC := memDividingClassOfEq hC.2.2.2 hyB hxC
    ((σ.quotientMap_eq_iff _ _).mpr ((Congruence.inf_rel_iff _ _ _ _).mp hxy').2)
  exact Set.disjoint_left.mp hdis hyC hyE

private theorem bridge_type_agreement
    (transport : BridgeTypeTransportSpec.bridge_preserves_type.{u, u})
    {σ τ : Congruence M} {R : Set ((A × A) × (A × A))}
    (hw : IsStrongAmbient M ()) (hσ : IsIrreducible σ) (hτ : IsIrreducible τ)
    (hR : IsBridge σ τ R) :
    (IsLinear σ ↔ IsLinear τ) ∧ (IsPolynomialType σ ↔ IsPolynomialType τ) := by
  obtain ⟨w, rfl⟩ := exists_designated_operation M
  exact transport hw.2 hw.2 hσ hτ hR

private theorem polynomial_eq_of_bridge
    (quotientIso : BridgeTypeTransportSpec.bridge_polynomial_quotient_iso.{u, u})
    {σ τ : Congruence M} {R : Set ((A × A) × (A × A))}
    (hw : IsStrongAmbient M ()) (hσ : IsIrreducible σ) (hτ : IsPolynomialType τ)
    (hR : IsBridge σ τ R) (hdiag : diagonal R = {p | Relation.Comp σ τ p.1 p.2}) :
    σ = τ := by
  obtain ⟨w, rfl⟩ := exists_designated_operation M
  obtain ⟨e, he, _⟩ := quotientIso hw.2 hw.2 hσ hτ hR
  have hcomm (a : A) : τ.quotientMap a = e (σ.quotientMap a) := by
    have ha : (a, a) ∈ diagonal R := by
      rw [hdiag]
      exact ⟨a, σ.toSetoid.refl' a, τ.toSetoid.refl' a⟩
    have hq : (σ.quotientMap a, τ.quotientMap a) ∈
        Spec.diagonal (Spec.quotientBridgeMap σ τ '' R) :=
      ⟨((a, a), (a, a)), ha, rfl⟩
    exact (Set.ext_iff.mp he _).mp hq
  apply le_antisymm
  · intro a b hab
    apply (τ.quotientMap_eq_iff _ _).mp
    rw [hcomm a, hcomm b, (σ.quotientMap_eq_iff _ _).mpr hab]
  · intro a b hab
    apply (σ.quotientMap_eq_iff _ _).mp
    apply e.injective
    rw [← hcomm a, ← hcomm b]
    exact (τ.quotientMap_eq_iff _ _).mpr hab

/-- The two-step obstruction, conditional on the two bridge type assertions of V216. -/
theorem strongPairObstruction_conditional
    (quotientIso : BridgeTypeTransportSpec.bridge_polynomial_quotient_iso.{u, u})
    (transport : BridgeTypeTransportSpec.bridge_preserves_type.{u, u}) :
    PairObstructionSpec.strongPairObstruction.{u} := by
  intro n A _ M B₁ B₂ C₁ C₂ T₁ T₂ individual ht₁ ht₂ hB₁ hB₂ hs₁ hs₂ hnone h12 h21 hasBridge
  have hdis : Disjoint C₁ C₂ := Set.disjoint_iff_inter_eq_empty.mpr hnone
  have h21' : (C₂ ∩ B₁).Nonempty := Set.inter_comm B₁ C₂ ▸ h21
  have h12' : (B₂ ∩ C₁).Nonempty := Set.inter_comm C₁ B₂ ▸ h12
  have hnS₁ : T₁ ≠ .S := by
    rintro rfl
    obtain ⟨_, _, _, G, hG, hsim⟩ := hs₁
    obtain ⟨x, hxG, hxC⟩ := simultaneousMeetsStrong hB₁
      (strong_of_individual_step hB₂ ht₂ hs₂) h21 hsim
    exact Set.disjoint_left.mp hdis (hG hxG) hxC
  have hnS₂ : T₂ ≠ .S := by
    rintro rfl
    obtain ⟨_, _, _, G, hG, hsim⟩ := hs₂
    obtain ⟨x, hxG, hxC⟩ := simultaneousMeetsStrong hB₂
      (strong_of_individual_step hB₁ ht₁ hs₁) h12' hsim
    exact Set.disjoint_left.mp hdis hxC (hG hxG)
  have hr₁ := restrict_incompatible_step hB₁ hB₂ hs₁ hs₂ hdis h12 h21
  have hr₂ := restrict_incompatible_step hB₂ hB₁ hs₂ hs₁ hdis.symm h21' h12'
  rw [Set.inter_comm B₂ B₁] at hr₂
  have hrestricted : ¬ ((C₁ ∩ B₂) ∩ (C₂ ∩ B₁)).Nonempty :=
    fun ⟨_, hx, hy⟩ => Set.disjoint_left.mp hdis hx.1 hy.1
  have hrestricted' : ¬ ((C₂ ∩ B₁) ∩ (C₁ ∩ B₂)).Nonempty :=
    fun ⟨_, hy, hx⟩ => Set.disjoint_left.mp hdis hx.1 hy.1
  have hbridge {σ τ : Congruence M} {t₁ t₂ : DividingType}
      (h₁ : IsDividingStep () t₁ σ C₁ B₁) (h₂ : IsDividingStep () t₂ τ C₂ B₂) :
      hasBridge σ τ :=
    bridge_of_incompatible_classes hB₁ hB₂ h₁ h₂ hdis h12 h21
  cases T₁ <;> cases T₂
  all_goals try contradiction
  all_goals try first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact (hrestricted (binary_center_meet hr₁ hr₂)).elim
    | exact (hrestricted' (binary_center_meet hr₂ hr₁)).elim
    | exact (hrestricted (binary_dividing_meet hr₁ hr₂)).elim
    | exact (hrestricted' (binary_dividing_meet hr₂ hr₁)).elim
    | exact (hrestricted (center_dividing_meet hr₁ hr₂)).elim
    | exact (hrestricted' (center_dividing_meet hr₂ hr₁)).elim
  case L.L σ τ =>
    exact Or.inr (Or.inr (Or.inl ⟨σ, τ, rfl, rfl, hbridge (t₁ := .L) (t₂ := .L) hs₁ hs₂⟩))
  case PC.PC σ τ =>
    obtain ⟨R, hR, hdiag⟩ := hbridge (t₁ := .PC) (t₂ := .PC) hs₁ hs₂
    exact Or.inr (Or.inr (Or.inr ⟨σ, τ, rfl, rfl, ⟨R, hR, hdiag⟩,
      polynomial_eq_of_bridge quotientIso hs₁.1.1 hs₁.1.2.1 hs₂.2.1 hR hdiag⟩))
  case L.PC =>
    obtain ⟨_, hR, _⟩ := hbridge (t₁ := .L) (t₂ := .PC) hs₁ hs₂
    have he := (bridge_type_agreement transport hs₁.1.1 hs₁.1.2.1 hs₂.1.2.1 hR).1
    exact (hs₂.2.1.2 (he.mp hs₁.2.1).2).elim
  case PC.L =>
    obtain ⟨_, hR, _⟩ := hbridge (t₁ := .PC) (t₂ := .L) hs₁ hs₂
    have he := (bridge_type_agreement transport hs₁.1.1 hs₁.1.2.1 hs₂.1.2.1 hR).1
    exact (hs₁.2.1.2 (he.mpr hs₂.2.1).2).elim

end TopicsUA.CSP.Strong

universe v8_closure_1d3300ea0d0d9509_u0
theorem _root_.«TopicsUA».«CSP».«Strong».«strongPairObstruction» : _root_.«TopicsUA».«CSP».«Strong».«PairObstructionSpec».«strongPairObstruction».{v8_closure_1d3300ea0d0d9509_u0} :=
  @_root_.«TopicsUA».«CSP».«Strong».«strongPairObstruction_conditional».{v8_closure_1d3300ea0d0d9509_u0} (@_root_.«TopicsUA».«CSP».«Bridges».«bridge_polynomial_quotient_iso».{v8_closure_1d3300ea0d0d9509_u0, v8_closure_1d3300ea0d0d9509_u0}) (@_root_.«TopicsUA».«CSP».«Bridges».«bridge_preserves_type».{v8_closure_1d3300ea0d0d9509_u0, v8_closure_1d3300ea0d0d9509_u0})
