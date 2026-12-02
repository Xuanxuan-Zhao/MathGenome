import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BinaryProducts
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.BridgeTypeTransport
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.SingleStepImage
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.BridgeTypeTransport
/-! Images of individual strong steps (SA03). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Bridges.Spec (congruenceGraph quotientPairMap)
open Bridges.BridgeTypeTransportSpec (bridge_polynomial_quotient_iso bridge_preserves_type)
open ChainIntersectionSpec (dividingMeet)
open private full_quotient_image_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences
open private dividingMeet_rel from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private binaryAbsorber_preimage eq_univ_of_preimage_eq_univ
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SurjectivePreimages

universe u v

variable {n : ℕ} {A : Type u} {A' : Type v} [Finite A] [Finite A']
  {M : Algebra (signature n) A} {N : Algebra (signature n) A'}

private def imageHom (f : Hom M N) {B : Set A} (hB : IsSubuniverse M B) :
    Hom hB.algebra (f.isSubuniverse_image hB).algebra where
  toFun b := ⟨f b.val, ⟨b.val, b.property, rfl⟩⟩
  map_op' s a := Subtype.ext (f.map_op s (fun i => (a i).val))

omit [Finite A] [Finite A'] in
private theorem imageHom_surjective (f : Hom M N) {B : Set A} (hB : IsSubuniverse M B) :
    Function.Surjective (imageHom f hB) := by
  rintro ⟨_, b, hb, rfl⟩
  exact ⟨⟨b, hb⟩, rfl⟩

omit [Finite A] [Finite A'] in
private theorem imageHom_image (f : Hom M N) {C B : Set A} (hB : IsSubuniverse M B)
    (hCB : C ⊆ B) :
    imageHom f hB '' subsetIn C B = subsetIn (f '' C) (f '' B) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hCB hx⟩, hx, Subtype.ext hxy⟩

omit [Finite A] [Finite A'] in
private theorem binaryAbsorbsIn_image (f : Hom M N) {C B : Set A}
    {hB : IsSubuniverse M B} (h : BinaryAbsorbsIn hB C) :
    BinaryAbsorbsIn (f.isSubuniverse_image hB) (f '' C) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rw [← imageHom_image f hB h.1]
  obtain ⟨hcl, hne, t, ht⟩ := h.2
  obtain ⟨hcl', hne', ht'⟩ := binaryAbsorption_image
    (imageHom f hB) (imageHom_surjective f hB) hcl hne ht
  exact ⟨hcl', hne', t, ht'⟩

private theorem centerIn_image (f : Hom M N) {C B : Set A}
    {hB : IsSubuniverse M B} (hN : IsStrongAmbient N ())
    (h : CenterIn () hB C) (hne : C.Nonempty) :
    CenterIn () (f.isSubuniverse_image hB) (f '' C) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rw [← imageHom_image f hB h.1]
  obtain ⟨x, hx⟩ := hne
  exact isOneOperationCenter_image (w := hB.algebra.op ())
    (v := (f.isSubuniverse_image hB).algebra.op ())
    (imageHom f hB) (imageHom_surjective f hB)
    (hN.subuniverse (f.isSubuniverse_image hB)).2 h.2 ⟨⟨x, h.1 hx⟩, hx⟩

omit [Finite A] [Finite A'] in
private theorem image_properSubalgebra (f : Hom M N) {C B : Set A}
    (h : IsProperSubalgebraOf M C B) (hne : f '' C ≠ f '' B) :
    IsProperSubalgebraOf N (f '' C) (f '' B) :=
  ⟨⟨f.isSubuniverse_image h.1.1, h.1.2.image f⟩,
    (Set.image_mono h.2.le).ssubset_of_ne hne⟩

/-- When all left pairs share a right neighbor, subdirectness connects every vertex. -/
private theorem linked_of_common_neighbors {X : Type u} {Y : Type v} [Nonempty X]
    {R : Set (X × Y)} (hsub : IsSubdirect R)
    (h : ∀ a a' : X, ∃ b : Y, (a, b) ∈ R ∧ (a', b) ∈ R) : IsLinked R := by
  let x : X := Classical.choice ‹Nonempty X›
  let G := AbsorptionSpec.bipartiteGraph R
  have hedge {a : X} {b : Y} (hab : (a, b) ∈ R) :
      G.Adj (Sum.inl a) (Sum.inr b) := hab
  have hleft (a : X) : G.Reachable (Sum.inl x) (Sum.inl a) := by
    obtain ⟨b, hxb, hab⟩ := h x a
    exact (hedge hxb).reachable.trans (hedge hab).reachable.symm
  have hall (z : X ⊕ Y) : G.Reachable (Sum.inl x) z := by
    cases z with
    | inl a => exact hleft a
    | inr b =>
      obtain ⟨a, hab⟩ := ((isSubdirect_iff R).mp hsub).2 b
      exact (hleft a).trans (hedge hab).reachable
  change G.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨Sum.inl x, hall⟩

/-- Two surjective images of the same algebra with the same kernel are isomorphic. -/
private theorem quotient_properties_of_same_kernel
    {X : Type u} {P : Type u} {Q : Type v} [Finite P] [Finite Q]
    {K : Algebra (signature n) X} {L : Algebra (signature n) P}
    {J : Algebra (signature n) Q}
    (p : Hom K L) (q : Hom K J) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hker : ∀ a b, p a = p b ↔ q a = q b)
    (hL : IsStrongAmbient L ()) [Nontrivial P]
    (hBA : HasNoProperBinaryAbsorber L) (hC : HasNoProperCenter L ()) :
    Nontrivial Q ∧ HasNoProperBinaryAbsorber J ∧ HasNoProperCenter J () := by
  have hrel : ∀ a b, p.ker a b → q a = q b :=
    fun a b h => (hker a b).mp ((p.ker_iff a b).mp h)
  let g := (p.ker.quotientLift q hrel).comp (p.quotientKerIsoOfSurjective hp).symm.toHom
  have hg (a : X) : g (p a) = q a := by
    change p.ker.quotientLift q hrel ((p.quotientKerIsoOfSurjective hp).toEquiv.symm (p a)) =
      q a
    rw [← p.quotientKerIsoOfSurjective_apply hp a]
    exact congrArg (p.ker.quotientLift q hrel)
      ((p.quotientKerIsoOfSurjective hp).toEquiv.symm_apply_apply (p.ker.quotientMap a))
  have hsurj : Function.Surjective g := by
    intro b
    obtain ⟨a, rfl⟩ := hq b
    exact ⟨p a, hg a⟩
  have hinj : Function.Injective g := by
    intro a b hab
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    rw [hg, hg] at hab
    exact (hker x y).mpr hab
  refine ⟨hinj.nontrivial, ?_, ?_⟩
  · intro U hU
    exact eq_univ_of_preimage_eq_univ hsurj (hBA _ (binaryAbsorber_preimage g hsurj hU))
  · intro U hU hne
    exact eq_univ_of_preimage_eq_univ hsurj (hC _
      (isCenter_preimage g (fun s => (hL.1 s).2) hL.2 hU (Or.inr hsurj))
      (g.preimage_nonempty hsurj hne))

omit [Finite A] in
private theorem quotientImageMap_eq_iff (σ : Congruence M) {B : Set A}
    (hB : IsSubuniverse M B) (a b : B) :
    quotientImageMap σ hB a = quotientImageMap σ hB b ↔ σ a.val b.val :=
  ⟨fun h => (σ.quotientMap_eq_iff _ _).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((σ.quotientMap_eq_iff _ _).mpr h)⟩

omit [Finite A] [Finite A'] in
/-- Descend a congruence through a surjection when it contains the kernel. -/
private theorem exists_comap_eq (f : Hom M N) (hf : Function.Surjective f)
    (τ : Congruence M) (hτ : f.ker ≤ τ) :
    ∃ η : Congruence N, Congruence.comap f η = τ := by
  let e := f.quotientKerIsoOfSurjective hf
  let η := Congruence.comap e.symm.toHom (f.ker.quotientCongruence τ hτ)
  have he (a : A) : e.symm.toHom (f a) = f.ker.quotientMap a := by
    change e.toEquiv.symm (f a) = _
    rw [← f.quotientKerIsoOfSurjective_apply hf a]
    exact e.toEquiv.symm_apply_apply _
  refine ⟨η, Congruence.ext fun a b => ?_⟩
  change f.ker.quotientCongruence τ hτ (e.symm.toHom (f a)) (e.symm.toHom (f b)) ↔ τ a b
  rw [he a, he b]
  exact f.ker.quotientCongruence_apply τ hτ a b

private theorem divides_image (f : Hom M N) (hf : Function.Surjective f)
    {η : Congruence N} {B : Set A} (h : Divides () (Congruence.comap f η) B) :
    Divides () η (f '' B) := by
  let τ := Congruence.comap f η
  obtain ⟨hM, hirr, hpairs, hB, hnt, hBA, hC⟩ := h
  have hN := hM.of_surjective f hf
  let hB' := f.isSubuniverse_image hB
  refine ⟨hN, (isIrreducible_comap_iff f hf η).mp hirr, ?_, hB', ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    have h := hpairs (show (a, b) ∈ B ×ˢ B from ⟨ha, hb⟩)
    rw [leastExtension_comap f hf η] at h
    exact h
  let p := quotientImageMap τ hB
  let q := (quotientImageMap η hB').comp (imageHom f hB)
  let := hnt
  apply quotient_properties_of_same_kernel p q (quotientImageMap_surjective τ hB)
    ((quotientImageMap_surjective η hB').comp (imageHom_surjective f hB))
    ?_ (hM.quotientImage τ hB) hBA hC
  intro a b
  exact (quotientImageMap_eq_iff τ hB a b).trans
    (quotientImageMap_eq_iff η hB' (imageHom f hB a) (imageHom f hB b)).symm

omit [Finite A] [Finite A'] in
private theorem dividingClass_image (f : Hom M N) {σ : Congruence M}
    {η : Congruence N} {C B : Set A} (hne : C.Nonempty) (hC : IsDividingClass σ C B)
    (hrel : ∀ a b : B, η (f a.val) (f b.val) ↔ σ a.val b.val) :
    IsDividingClass η (f '' C) (f '' B) := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨q, rfl⟩ := hC
  obtain ⟨hcB, hcq⟩ := hc
  have hcq' : σ.quotientMap c = q := hcq
  refine ⟨η.quotientMap (f c), ?_⟩
  ext y
  constructor
  · rintro ⟨a, ⟨haB, haq⟩, rfl⟩
    have haq' : σ.quotientMap a = q := haq
    refine ⟨⟨a, haB, rfl⟩, (η.quotientMap_eq_iff _ _).mpr ?_⟩
    exact (hrel ⟨a, haB⟩ ⟨c, hcB⟩).mpr
      ((σ.quotientMap_eq_iff _ _).mp (haq'.trans hcq'.symm))
  · rintro ⟨⟨a, haB, rfl⟩, haq⟩
    have he : η.quotientMap (f a) = η.quotientMap (f c) := haq
    have h := (hrel ⟨a, haB⟩ ⟨c, hcB⟩).mp ((η.quotientMap_eq_iff _ _).mp he)
    exact ⟨a, ⟨haB, ((σ.quotientMap_eq_iff _ _).mpr h).trans hcq'⟩, rfl⟩

private theorem dividingType_of_bridge
    (htype : bridge_preserves_type.{u, u}) {t : DividingType}
    {σ τ : Congruence M} {R : Set ((A × A) × (A × A))}
    (hM : IsStrongAmbient M ()) (hσ : Bridges.Spec.IsIrreducible σ)
    (hτ : Bridges.Spec.IsIrreducible τ) (hR : Bridges.Spec.IsBridge σ τ R)
    (ht : IsOfDividingType t σ) : IsOfDividingType t τ := by
  have h := htype (w := M.op ()) (v := M.op ()) (σ := σ) (τ := τ)
    hM.2 hM.2 hσ hτ hR
  cases t
  · exact hτ
  · exact h.1.mp ht
  · exact h.2.mp ht

/-- In the unlinked case, SA13 gives the restricted kernel inclusion and
provides the bridge to a dividing congruence containing the full kernel. -/
private theorem dividingStep_image_of_nonfull
    (htype : bridge_preserves_type.{u, u}) (f : Hom M N) (hf : Function.Surjective f)
    {C B : Set A} (chain : Chain M () B Set.univ)
    {t : DividingType} {σ : Congruence M} (h : IsDividingStep () t σ C B)
    (hnonfull : quotientPairMap σ σ '' (congruenceGraph f.ker ∩ (B ×ˢ B)) ≠
      quotientImage σ B ×ˢ quotientImage σ B) :
    (∃ η : Congruence N, IsDividingStep () t η (f '' C) (f '' B)) ∧
      ∀ a b : B, f.ker a.val b.val → σ a.val b.val := by
  let ω := dividingMeet chain
  let δ₀ := f.ker ⊔ (σ ⊓ ω)
  obtain ⟨hdiv, ht, hne, hclass⟩ := h
  have hdiv' := hdiv
  obtain ⟨hM, hσ, -, hB, hnt, hBA, hC⟩ := hdiv'
  obtain ⟨-, -, hker, hrestrict⟩ := compareCongruences chain hdiv hnonfull
  let := hnt
  have hprops := quotient_properties_of_same_kernel
    (quotientImageMap σ hB) (quotientImageMap δ₀ hB)
    (quotientImageMap_surjective σ hB) (quotientImageMap_surjective δ₀ hB)
    (fun a b => (quotientImageMap_eq_iff σ hB a b).trans
      ((hrestrict a b).symm.trans (quotientImageMap_eq_iff δ₀ hB a b).symm))
    (hM.quotientImage σ hB) hBA hC
  obtain ⟨τ, hle, hτ⟩ :=
    exists_dividingCongruence hB δ₀ ⟨chain⟩ hprops.1 hprops.2.1 hprops.2.2
  have hστ (a b : B) (hab : σ a.val b.val) : τ a.val b.val :=
    hle ((hrestrict a b).mpr hab)
  obtain ⟨hBτ, hntτ, -, -⟩ := hτ.2.2.2
  obtain ⟨q, q', hqq'⟩ := hntτ.exists_pair_ne
  obtain ⟨a, rfl⟩ := quotientImageMap_surjective τ hBτ q
  obtain ⟨b, rfl⟩ := quotientImageMap_surjective τ hBτ q'
  have habτ : ¬ τ a.val b.val := fun hab =>
    hqq' ((quotientImageMap_eq_iff τ hBτ a b).mpr hab)
  have hnonfullτ : quotientPairMap σ σ '' (congruenceGraph τ ∩ (B ×ˢ B)) ≠
      quotientImage σ B ×ˢ quotientImage σ B := by
    intro hfull
    obtain ⟨x, hx, y, hy, hxa, hyb, hxy⟩ := (full_quotient_image_iff σ τ).mp hfull
      (quotientImageMap σ hB a) (quotientImageMap σ hB b)
    have hax := hστ a ⟨x, hx⟩ ((σ.quotientMap_eq_iff _ _).mp hxa.symm)
    have hyb' := hστ ⟨y, hy⟩ b ((σ.quotientMap_eq_iff _ _).mp hyb)
    exact habτ (τ.toSetoid.trans' hax (τ.toSetoid.trans' hxy hyb'))
  obtain ⟨hτinf, -, hτσ, -⟩ := compareCongruences chain hdiv hnonfullτ
  have heq : ω ⊓ σ = ω ⊓ τ := by
    rw [inf_comm ω σ, inf_comm ω τ]
    exact le_antisymm (le_inf (le_trans le_sup_right hle) inf_le_right)
      (le_inf hτinf inf_le_right)
  have hstrict : ω ⊓ σ ≠ ω := by
    intro he
    have hab : (ω ⊓ σ) a.val b.val := he.symm ▸ dividingMeet_rel chain a.property b.property
    exact habτ (hστ a b ((Congruence.inf_rel_iff ω σ _ _).mp hab).2)
  obtain ⟨R, hR, -⟩ := exists_bridge_with_composite_diagonal hσ hτ.2.1 heq hstrict
  have htτ := dividingType_of_bridge htype hM hσ hτ.2.1 hR ht
  obtain ⟨η, hη⟩ := exists_comap_eq f hf τ (le_trans le_sup_left hle)
  refine ⟨⟨η, ?_⟩, hker⟩
  refine ⟨divides_image f hf (hη.symm ▸ hτ), (isOfDividingType_comap_iff f hf t η).mp
    (hη.symm ▸ htτ), hne.image f, dividingClass_image f hne hclass ?_⟩
  intro x y
  change (Congruence.comap f η) x.val y.val ↔ σ x.val y.val
  rw [hη]
  exact ⟨hτσ x y, hστ x y⟩

private theorem dividingStep_image
    (htype : bridge_preserves_type.{u, u}) (f : Hom M N) (hf : Function.Surjective f)
    {C B : Set A} (chain : Chain M () B Set.univ)
    {t : DividingType} {σ : Congruence M} (h : IsDividingStep () t σ C B)
    (hproper : f '' C ≠ f '' B) :
    IsSStep N () (f '' C) (f '' B) ∨
      ((∃ η : Congruence N, IsDividingStep () t η (f '' C) (f '' B)) ∧
        ∀ a b : B, f.ker a.val b.val → σ a.val b.val) := by
  classical
  obtain ⟨hB, hnt, hBA, hC⟩ := h.1.2.2.2
  let hB' := f.isSubuniverse_image hB
  let p := quotientImageMap σ hB
  let g := imageHom f hB
  let R := Set.range (p.prodLift g)
  have hR : IsCompatibleRelation (quotientImageAlgebra σ hB) hB'.algebra R :=
    (p.prodLift g).isSubuniverse_range
  have hsub : IsSubdirect R := by
    apply (isSubdirect_iff R).mpr
    constructor
    · intro q
      obtain ⟨a, rfl⟩ := quotientImageMap_surjective σ hB q
      exact ⟨g a, a, rfl⟩
    · intro b
      obtain ⟨a, rfl⟩ := imageHom_surjective f hB b
      exact ⟨p a, a, rfl⟩
  let := hnt
  by_cases hlink : IsLinked R
  · left
    have hM := h.1.1
    have hN := hM.of_surjective f hf
    have hleft := hM.quotientImage σ hB
    have hright := hN.subuniverse hB'
    let : Nonempty (f '' B : Set A') := (h.properSubalgebra.1.2.image f).mono
      (Set.image_mono h.properSubalgebra.2.le) |>.to_subtype
    obtain ⟨-, hcolBA, hcolC⟩ := linked_fullColumns (fun s => (hleft.1 s).2)
      (fun s => (hright.1 s).2) hleft.2 hright.2 hBA hC hR hsub hlink
    let U : Set (f '' B : Set A') := {b | ∀ q, (q, b) ∈ R}
    let G : Set A' := Subtype.val '' U
    have hGB : G ⊆ f '' B := by
      rintro _ ⟨b, _, rfl⟩
      exact b.property
    have hGU : subsetIn G (f '' B) = U := by
      ext y
      constructor
      · rintro ⟨z, hz, he⟩
        exact (Subtype.ext he : z = y) ▸ hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    have hGC : G ⊆ f '' C := by
      obtain ⟨c, hc⟩ := h.2.2.1
      obtain ⟨q, hq⟩ := h.2.2.2
      have hcB : c ∈ B := h.properSubalgebra.2.le hc
      have hcq : σ.quotientMap c = q := (hq ▸ hc).2
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha⟩ := hb (p ⟨c, hcB⟩)
      have hap : p a = p ⟨c, hcB⟩ := congrArg Prod.fst ha
      have hag : f a.val = b.val := congrArg (fun z => z.2.val) ha
      have haq : σ.quotientMap a.val = q := (congrArg Subtype.val hap).trans hcq
      exact ⟨a.val, hq.symm ▸ ⟨a.property, haq⟩, hag⟩
    refine ⟨hN, image_properSubalgebra f h.properSubalgebra hproper, hB', G, hGC,
      ⟨hGB, ?_⟩, ⟨hGB, ?_⟩⟩
    · rwa [hGU]
    · rwa [hGU]
  · right
    apply dividingStep_image_of_nonfull htype f hf chain h
    intro hfull
    apply hlink (linked_of_common_neighbors hsub ?_)
    intro q q'
    obtain ⟨a, ha, b, hb, hqa, hqb, hab⟩ :=
      (full_quotient_image_iff σ f.ker).mp hfull q q'
    have hg : g ⟨a, ha⟩ = g ⟨b, hb⟩ := Subtype.ext ((f.ker_iff a b).mp hab)
    refine ⟨g ⟨a, ha⟩, ⟨⟨a, ha⟩, Prod.ext (Subtype.ext hqa) rfl⟩,
      ⟨⟨b, hb⟩, Prod.ext (Subtype.ext hqb) hg.symm⟩⟩

/-- The single-step image assertion, conditional on the two V216 propositions. -/
theorem single_step_image_conditional.{u₁, v₁}
    (_quotient_iso : bridge_polynomial_quotient_iso.{u₁, u₁})
    (preserves_type : bridge_preserves_type.{u₁, u₁}) : SingleStepImageSpec.singleStepImage.{u₁, v₁} := by
  classical
  intro n A A' _ _ M N f hf B C T hIndividual hB hStep
  obtain ⟨chain⟩ := hB
  have hN := (show IsStrongAmbient M () from chain.ambient).of_surjective f hf
  by_cases hEq : f '' C = f '' B
  · exact Or.inl hEq
  right
  have hProper := image_properSubalgebra f (IsStep.properSubalgebra hStep) hEq
  cases T with
  | BA =>
    have h : IsBAStep M () C B := hStep
    obtain ⟨_, _, hB, hBA⟩ := h
    exact Or.inr ⟨⟨hN, hProper, f.isSubuniverse_image hB, binaryAbsorbsIn_image f hBA⟩,
      fun σ hσ => by cases hσ⟩
  | C =>
    have h : IsCenterStep M () C B := hStep
    obtain ⟨_, hproper, hB, hCenter⟩ := h
    exact Or.inr ⟨⟨hN, hProper, f.isSubuniverse_image hB,
      centerIn_image f hN hCenter hproper.1.2⟩, fun σ hσ => by cases hσ⟩
  | S =>
    have h : IsSStep M () C B := hStep
    obtain ⟨_, _, hB, G, hGC, hG⟩ := h
    exact Or.inl ⟨hN, hProper, f.isSubuniverse_image hB, f '' G, Set.image_mono hGC,
      binaryAbsorbsIn_image f hG.1,
      centerIn_image f hN hG.2 hG.1.isNonemptySubalgebra.2⟩
  | D σ =>
    obtain h | ⟨h, hker⟩ := dividingStep_image preserves_type f hf chain
      (show IsDividingStep () .D σ C B from hStep) hEq
    · exact Or.inl h
    · exact Or.inr ⟨h, fun _ hσ => by cases hσ; exact hker⟩
  | L σ =>
    obtain h | ⟨h, hker⟩ := dividingStep_image preserves_type f hf chain
      (show IsDividingStep () .L σ C B from hStep) hEq
    · exact Or.inl h
    · exact Or.inr ⟨h, fun _ hσ => by cases hσ; exact hker⟩
  | PC σ =>
    obtain h | ⟨h, hker⟩ := dividingStep_image preserves_type f hf chain
      (show IsDividingStep () .PC σ C B from hStep) hEq
    · exact Or.inl h
    · exact Or.inr ⟨h, fun _ hσ => by cases hσ; exact hker⟩
  | multiple t => exact (hIndividual t rfl).elim

end TopicsUA.CSP.Strong

universe v8_closure_cd5291860b82e071_u0 v8_closure_cd5291860b82e071_u1
theorem _root_.«TopicsUA».«CSP».«Strong».«single_step_image» : _root_.«TopicsUA».«CSP».«Strong».«SingleStepImageSpec».«singleStepImage».{v8_closure_cd5291860b82e071_u0, v8_closure_cd5291860b82e071_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«single_step_image_conditional».{v8_closure_cd5291860b82e071_u0, v8_closure_cd5291860b82e071_u1} (@_root_.«TopicsUA».«CSP».«Bridges».«bridge_polynomial_quotient_iso».{v8_closure_cd5291860b82e071_u0, v8_closure_cd5291860b82e071_u0}) (@_root_.«TopicsUA».«CSP».«Bridges».«bridge_preserves_type».{v8_closure_cd5291860b82e071_u0, v8_closure_cd5291860b82e071_u0})
