import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.MultipleRestrictions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RectangularClosureBlocks
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainCongruenceSaturation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.PairObstruction

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions
/-! The two individual blocks in the rectangular-closure argument (SA08). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open ChainIntersectionSpec (dividingMeet)
open RectangularClosureBlocksSpec (rectangularClosure)
open private strongInOfChainIndices sameClassOfDividingClass
  memDividingClassOfEq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation
open private bottom_subset_domain meet_le_label dividingMeet_rel strongIn_appendWeakStep
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private prodAmbient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedColumns
open private full_quotient_image_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ComparingCongruences
open private commonNeighbors compatible_commonNeighbors
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors
open private leftLinkingCongruence from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ExistenceOfDividingStep
open private Individual from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.PairObstruction

universe u v

variable {n : ℕ} {A : Type u} {B : Type v} [Finite A] [Finite B]
  {M : Algebra (signature n) A} {N : Algebra (signature n) B}
  {R : Set (A × B)} {E C : Set A} {D : Set B} {σ : Congruence M}

omit [Finite A] [Finite B] in
private theorem subset_saturation_block (α : Congruence M) (U : Set A) :
    U ⊆ saturation α U :=
  fun a ha => (mem_saturation_iff α U a).2 ⟨a, ha, α.refl a⟩

private theorem saturated_block_relation (c : Chain M () E Set.univ)
    (hs : IsDividingStep () .D σ C E) {a b : A}
    (ha : a ∈ saturation (σ ⊓ dividingMeet c) C)
    (hb : b ∈ saturation (σ ⊓ dividingMeet c) C) :
    (σ ⊓ dividingMeet c) a b := by
  obtain ⟨x, hx, hxa⟩ := (mem_saturation_iff _ _ _).1 ha
  obtain ⟨y, hy, hyb⟩ := (mem_saturation_iff _ _ _).1 hb
  have hxy : (σ ⊓ dividingMeet c) x y :=
    (Congruence.inf_rel_iff _ _ _ _).2
      ⟨sameClassOfDividingClass hs.2.2.2 hx hy,
        dividingMeet_rel c (hs.properSubalgebra.2.le hx) (hs.properSubalgebra.2.le hy)⟩
  exact (σ ⊓ dividingMeet c).trans ((σ ⊓ dividingMeet c).symm hxa)
    ((σ ⊓ dividingMeet c).trans hxy hyb)

private theorem saturated_block_strong (sat : ChainCongruenceSaturationSpec.strongChainSaturation.{u})
    (divSat : ChainCongruenceSaturationSpec.dividingStepSaturation.{u})
    (c : Chain M () E Set.univ) (hs : IsDividingStep () .D σ C E) :
    let α := σ ⊓ dividingMeet c
    IsStrong M () (saturation α E) ∧ IsStrong M () (saturation α C) ∧
      IsDividingStep () .D σ (saturation α C) (saturation α E) := by
  intro α
  have huniv : IsStrong M () Set.univ :=
    IsStrongIn.refl c.ambient (c.first ▸ c.subalgebra 0)
  have hsUniv : saturation α Set.univ = Set.univ :=
    Set.eq_univ_of_univ_subset (subset_saturation_block α Set.univ)
  obtain ⟨d, _⟩ := sat α huniv c
  have hE : IsStrong M () (saturation α E) := ⟨hsUniv ▸ d⟩
  have hstep : IsDividingStep () .D σ (saturation α C) (saturation α E) :=
    divSat (C := C) (B := E) (t := .D) (show α ≤ σ from inf_le_left) hs
  exact ⟨hE, strongIn_appendWeakStep (T := .D σ) hE trivial (Or.inr hstep), hstep⟩

private theorem incompatible_step_is_dividing {T : StepType M}
    {E' C' : Set A} (ht : StepsSpec.isChainType T)
    (hE : IsStrong M () E) (hE' : IsStrong M () E')
    (hC : IsDividingStep () .D σ C E) (hC' : IsStep () T C' E')
    (hmiss : C ∩ C' = ∅) (hmixed : (C ∩ E').Nonempty)
    (hmixed' : (E ∩ C').Nonempty) :
    ∃ η, T = .D η := by
  by_contra! hnot
  have hind : Individual T := by
    cases T with
    | BA | C | S => trivial
    | D η => exact (hnot η rfl).elim
    | L _ | PC _ | multiple _ => exact ht.elim
  rcases isLinear_or_isPolynomialType hC.1.2.1 with hL | hP
  · have h := strongPairObstruction (T₁ := .L σ) (T₂ := T) trivial hind hE hE'
      ⟨hC.1, hL, hC.2.2⟩ hC' hmiss hmixed hmixed'
    rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩
    · cases he
    · cases he
    · rw [he] at ht
      exact ht.elim
    · cases he
  · have h := strongPairObstruction (T₁ := .PC σ) (T₂ := T) trivial hind hE hE'
      ⟨hC.1, hP, hC.2.2⟩ hC' hmiss hmixed hmixed'
    rcases h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩
    · cases he
    · cases he
    · cases he
    · rw [he] at ht
      exact ht.elim

/-- An omission witness outside the selected set rules out equality when
restricting an individual step by a strong set. -/
private theorem restrict_step_with_witness {U V W : Set A} {T : StepType M}
    (hV : IsStrong M () V) (hW : IsStrong M () W) (hs : IsStep () T U V)
    (hne : (U ∩ W).Nonempty) (hout : ∃ x ∈ V ∩ W, x ∉ U) :
    IsStep () T (U ∩ W) (V ∩ W) := by
  rcases restrictStrongStep hV hW hs with he | ⟨he, _, _⟩ | hs'
  · exact (hne.ne_empty he).elim
  · obtain ⟨x, hx, hn⟩ := hout
    exact (hn (show x ∈ U ∩ W from he.symm ▸ hx).1).elim
  · exact hs'

/-- A fixed strong restriction on the right does not obstruct returning
from the saturated left block to its original parent chain. -/
private theorem meet_original_left
    (hR : AbsorptionSpec.compatible M N R) (hsub : AbsorptionSpec.subdirect R)
    (c : Chain M () E Set.univ) (hD : IsStrong N () D)
    (hs : IsDividingStep () .D σ C E)
    (hEs : IsStrong M () (saturation (σ ⊓ dividingMeet c) E))
    (hs' : IsDividingStep () .D σ (saturation (σ ⊓ dividingMeet c) C)
      (saturation (σ ⊓ dividingMeet c) E))
    (hmixed : (R ∩ (E ×ˢ D)).Nonempty)
    (hstart : (R ∩ (saturation (σ ⊓ dividingMeet c) C ×ˢ D)).Nonempty) :
    (R ∩ (C ×ˢ D)).Nonempty := by
  let α := σ ⊓ dividingMeet c
  let Es := saturation α E
  let Cs := saturation α C
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hf : Function.Surjective f := hsub.1
  have hg : Function.Surjective g := hsub.2
  obtain ⟨d⟩ := hD
  have hRamb := (prodAmbient c.ambient d.ambient).subuniverse hR
  let W := g ⁻¹' D
  have hW : IsStrong hR.algebra () W := IsStrong.preimage g hg hRamb ⟨d⟩
  have hCS := IsStep.preimage f hf hRamb (T := .D σ) hs'
  have hES := IsStrong.preimage f hf hRamb hEs
  obtain ⟨p₀, hp₀, hp₀E, hp₀D⟩ := hmixed
  let z₀ : R := ⟨p₀, hp₀⟩
  have hz₀E : f z₀ ∈ E := hp₀E
  have hz₀W : z₀ ∈ W := hp₀D
  have hkeep (j : Fin (c.length + 1)) :
      ∃ z : R, f z ∈ Cs ∧ z ∈ W ∧ f z ∈ c.domain j := by
    induction j using Fin.induction with
    | zero =>
      obtain ⟨p, hp, ha, hb⟩ := hstart
      exact ⟨⟨p, hp⟩, ha, hb, c.first.symm ▸ Set.mem_univ _⟩
    | succ i ih =>
      by_contra! hno
      obtain ⟨z, hzC, hzW, hzH⟩ := ih
      let H := c.domain i.castSucc
      let L := c.domain i.succ
      let T := c.label i
      have hHL : IsStep () T L H := c.step i
      have hH : IsStrong M () H := by
        have h := strongInOfChainIndices c (Fin.zero_le i.castSucc)
        rwa [c.first] at h
      have hL0 : f z₀ ∈ L := bottom_subset_domain c i.succ hz₀E
      have hE0 : f z₀ ∈ Es := subset_saturation_block α E hz₀E
      have hH0 : f z₀ ∈ H := hHL.properSubalgebra.2.le hL0
      have hz₀nC : f z₀ ∉ Cs := fun h => hno z₀ h hz₀W hL0
      have hZ : f z ∉ L := hno z hzC hzW
      have hzE : f z ∈ Es := hs'.properSubalgebra.2.le hzC
      have hHS := IsStrong.preimage f hf hRamb hH
      have hLS := IsStep.preimage f hf hRamb hHL
      have hfirst := restrict_step_with_witness hES hW hCS
        ⟨z, hzC, hzW⟩ ⟨z₀, ⟨hE0, hz₀W⟩, hz₀nC⟩
      have hsecond := restrict_step_with_witness hHS hW hLS
        ⟨z₀, hL0, hz₀W⟩ ⟨z, ⟨hzH, hzW⟩, hZ⟩
      have hfirstParent := hES.inter hW ⟨z₀, hE0, hz₀W⟩
      have hsecondParent := hHS.inter hW ⟨z, hzH, hzW⟩
      have ht : StepsSpec.isChainType (stepTypeComap f T) := by
        have hi := c.chainType i
        cases h : c.label i <;>
          simp_all [T, SurjectivePreimagesSpec.stepTypeComap, StepsSpec.isChainType]
      have hmiss : ((f ⁻¹' Cs ∩ W) ∩ (f ⁻¹' L ∩ W)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hno x hx.1.1 hx.1.2 hx.2.1)
      obtain ⟨η, hη⟩ := incompatible_step_is_dividing ht hfirstParent hsecondParent
        hfirst hsecond hmiss ⟨z, ⟨hzC, hzW⟩, hzH, hzW⟩
          ⟨z₀, ⟨hE0, hz₀W⟩, hL0, hz₀W⟩
      have horig : ∃ θ, c.label i = .D θ := by
        cases h : c.label i <;>
          simp_all [T, SurjectivePreimagesSpec.stepTypeComap]
      obtain ⟨θ, hθ⟩ := horig
      have hθL : IsDividingStep () .D θ L H := by
        rw [show T = .D θ from hθ] at hHL
        exact hHL
      have hle : α ≤ θ := inf_le_right.trans (meet_le_label c hθ)
      obtain ⟨a, ha, haz⟩ := (mem_saturation_iff α C (f z)).1 hzC
      have haL := bottom_subset_domain c i.succ (hs.properSubalgebra.2.le ha)
      exact hZ (memDividingClassOfEq hθL.2.2.2 hzH haL
        ((θ.quotientMap_eq_iff _ _).2 (θ.symm (hle haz))))
  obtain ⟨z, hzC, hzW, hzE⟩ := hkeep (Fin.last c.length)
  rw [c.last] at hzE
  obtain ⟨a, ha, haz⟩ := (mem_saturation_iff α C (f z)).1 hzC
  have hz : f z ∈ C := memDividingClassOfEq hs.2.2.2 hzE ha
    ((σ.quotientMap_eq_iff _ _).2 (σ.symm ((inf_le_left : α ≤ σ) haz)))
  exact ⟨z.val, z.property, hz, hzW⟩

omit [Finite A] [Finite B] in
private theorem nonempty_swap {U : Set A} {V : Set B} :
    (R ∩ (U ×ˢ V)).Nonempty ↔
      ((Prod.swap ⁻¹' R) ∩ (V ×ˢ U)).Nonempty := by
  constructor <;> rintro ⟨⟨a, b⟩, hab, ha, hb⟩ <;> exact ⟨(b, a), hab, hb, ha⟩

omit [Finite A] [Finite B] in
private theorem compatible_swap (hR : AbsorptionSpec.compatible M N R) :
    AbsorptionSpec.compatible N M (Prod.swap ⁻¹' R) := by
  intro s p hp
  exact hR s (fun i => (p i).swap) hp

omit [Finite A] [Finite B] in
private theorem subdirect_swap (hsub : AbsorptionSpec.subdirect R) :
    AbsorptionSpec.subdirect (Prod.swap ⁻¹' R) := by
  constructor
  · intro b
    obtain ⟨⟨⟨a, b'⟩, hab⟩, rfl⟩ := hsub.2 b
    exact ⟨⟨(b', a), hab⟩, rfl⟩
  · intro a
    obtain ⟨⟨⟨a', b⟩, hab⟩, rfl⟩ := hsub.1 a
    exact ⟨⟨(b, a'), hab⟩, rfl⟩

private def saturateTable (α : Congruence M) (β : Congruence N) (R : Set (A × B)) :
    Set (A × B) :=
  {p | ∃ a b, (a, b) ∈ R ∧ α a p.1 ∧ β b p.2}

omit [Finite A] [Finite B] in
private theorem subset_saturateTable (α : Congruence M) (β : Congruence N) :
    R ⊆ saturateTable α β R :=
  fun p hp => ⟨p.1, p.2, hp, α.refl p.1, β.refl p.2⟩

omit [Finite A] [Finite B] in
private theorem compatible_saturateTable (α : Congruence M) (β : Congruence N)
    (hR : AbsorptionSpec.compatible M N R) :
    AbsorptionSpec.compatible M N (saturateTable α β R) := by
  classical
  intro s p hp
  have hwitness (i : Fin ((signature n).arity s)) :
      ∃ a b, (a, b) ∈ R ∧ α a (p i).1 ∧ β b (p i).2 := hp i
  choose a b hab ha hb using hwitness
  exact ⟨M.op s a, N.op s b, hR s (fun i => (a i, b i)) hab,
    α.compatible s a _ ha, β.compatible s b _ hb⟩

omit [Finite A] [Finite B] in
private theorem subdirect_saturateTable (α : Congruence M) (β : Congruence N)
    (hsub : AbsorptionSpec.subdirect R) :
    AbsorptionSpec.subdirect (saturateTable α β R) := by
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).1 hsub
  exact (isSubdirect_iff _).2
    ⟨fun a => (hleft a).imp (fun _ h => subset_saturateTable α β h),
      fun b => (hright b).imp (fun _ h => subset_saturateTable α β h)⟩

omit [Finite A] [Finite B] in
private theorem no_saturated_edges (α : Congruence M) (β : Congruence N)
    (hno : ¬ (R ∩ (saturation α C ×ˢ saturation β D)).Nonempty) :
    ¬ (saturateTable α β R ∩ (saturation α C ×ˢ saturation β D)).Nonempty := by
  rintro ⟨⟨x, y⟩, ⟨a, b, hab, hax, hby⟩, hx, hy⟩
  obtain ⟨c, hc, hcx⟩ := (mem_saturation_iff α C x).1 hx
  obtain ⟨d, hd, hdy⟩ := (mem_saturation_iff β D y).1 hy
  exact hno ⟨(a, b), hab,
    (mem_saturation_iff α C a).2 ⟨c, hc, α.trans hcx (α.symm hax)⟩,
    (mem_saturation_iff β D b).2 ⟨d, hd, β.trans hdy (β.symm hby)⟩⟩

omit [Finite A] [Finite B] in
/-- On a subdirect table the left linking relation is an ambient congruence. -/
private theorem exists_left_linking_congruence
    (hR : AbsorptionSpec.compatible M N R) (hsub : AbsorptionSpec.subdirect R) :
    ∃ δ : Congruence M, ∀ a b, δ a b ↔ leftLinking R a b := by
  let Q := commonNeighbors R
  have hdiag (a : A) : (a, a) ∈ Q := by
    obtain ⟨b, hab⟩ := ((isSubdirect_iff R).1 hsub).1 a
    exact ⟨b, hab, hab⟩
  refine ⟨leftLinkingCongruence (compatible_commonNeighbors hR) hdiag, ?_⟩
  intro a b
  change leftLinking Q a b ↔ leftLinking R a b
  constructor
  · apply Relation.TransGen.closed
    intro x y
    rintro ⟨z, ⟨r, hxr, hzr⟩, ⟨s, hys, hzs⟩⟩
    exact (Relation.TransGen.single ⟨r, hxr, hzr⟩).tail ⟨s, hzs, hys⟩
  · exact Relation.TransGen.mono
      (fun x y hxy => ⟨y, (show (x, y) ∈ Q from hxy), hdiag y⟩) a b

omit [Finite A] [Finite B] in
private theorem left_linking_of_closure {S : Set (A × B)} (hRS : R ⊆ S)
    (hsub : AbsorptionSpec.subdirect S) {a a' : A} {b : B}
    (hab : (a, b) ∈ rectangularClosure R) (ha'b : (a', b) ∈ S) :
    leftLinking S a a' := by
  classical
  choose neighbor hn using ((isSubdirect_iff S).1 hsub).2
  let f : A ⊕ B → A := Sum.elim id neighbor
  let P := fun x y : A => ∃ z : B, (x, z) ∈ S ∧ (y, z) ∈ S
  have hmap : ∀ x y, (AbsorptionSpec.bipartiteGraph R).Adj x y → P (f x) (f y) := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h.elim
      | inr y => exact ⟨y, hRS h, hn y⟩
    | inr x =>
      cases y with
      | inl y => exact ⟨x, hn x, hRS h⟩
      | inr y => exact h.elim
  have hw := ((AbsorptionSpec.bipartiteGraph R).reachable_iff_reflTransGen
    (.inl a) (.inr b)).1 hab
  have hpath : Relation.ReflTransGen P a (neighbor b) :=
    Relation.ReflTransGen.lift f hmap (.inl a) (.inr b) hw
  exact Relation.TransGen.tail' hpath ⟨b, hn b, ha'b⟩

omit [Finite A] [Finite B] in
private theorem left_linking_has_edge {S : Set (A × B)} {a a' : A}
    (h : leftLinking S a a') : ∃ b, (a, b) ∈ S := by
  induction h with
  | single h =>
    obtain ⟨b, hab, _⟩ := h
    exact ⟨b, hab⟩
  | tail _ _ ih => exact ih

private theorem link_saturated_blocks
    {F : Set B} {τ : Congruence N}
    (hR : AbsorptionSpec.compatible M N R) (hsub : AbsorptionSpec.subdirect R)
    (c : Chain M () E Set.univ) (d : Chain N () F Set.univ)
    (hτ : IsDividingStep () .D τ D F)
    (hEs : IsStrong M () (saturation (σ ⊓ dividingMeet c) E))
    (hDs : IsStrong N () (saturation (τ ⊓ dividingMeet d) D))
    (hCs : IsDividingStep () .D σ (saturation (σ ⊓ dividingMeet c) C)
      (saturation (σ ⊓ dividingMeet c) E))
    (hmixed : (R ∩ (E ×ˢ D)).Nonempty)
    (hclosure : (rectangularClosure R ∩ (C ×ˢ D)).Nonempty) :
    (R ∩ (saturation (σ ⊓ dividingMeet c) C ×ˢ
      saturation (τ ⊓ dividingMeet d) D)).Nonempty := by
  classical
  by_contra hno
  let α := σ ⊓ dividingMeet c
  let β := τ ⊓ dividingMeet d
  let Es := saturation α E
  let Cs := saturation α C
  let Ds := saturation β D
  let S := saturateTable α β R
  have hRS : R ⊆ S := subset_saturateTable α β
  have hS := compatible_saturateTable α β hR
  have hSsub := subdirect_saturateTable α β hsub
  obtain ⟨δ, hLink⟩ := exists_left_linking_congruence hS hSsub
  obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hclosure
  obtain ⟨⟨a', b'⟩, ha'b', ha'E, hb'D⟩ := hmixed
  have haCs : a ∈ Cs := subset_saturation_block α C ha
  have haEs : a ∈ Es := hCs.properSubalgebra.2.le haCs
  have ha'Es : a' ∈ Es := subset_saturation_block α E ha'E
  have hb'Ds : b' ∈ Ds := subset_saturation_block β D hb'D
  have hnoS : ¬ (S ∩ (Cs ×ˢ Ds)).Nonempty := no_saturated_edges α β hno
  by_cases hfull : Bridges.Spec.quotientPairMap σ σ ''
      (Bridges.Spec.congruenceGraph δ ∩ (Es ×ˢ Es)) =
      quotientImage σ Es ×ˢ quotientImage σ Es
  · obtain ⟨hEsClosed, _, hBA, hCenter⟩ := hCs.1.2.2.2
    have hfull' (q q' : quotientImage σ Es) :
        ∃ x ∈ Es, ∃ y ∈ Es,
          σ.quotientMap x = q.val ∧ σ.quotientMap y = q'.val ∧ leftLinking S x y := by
      obtain ⟨x, hx, y, hy, hqx, hqy, hxy⟩ :=
        (full_quotient_image_iff (B := Es) σ δ).1 hfull q q'
      exact ⟨x, hx, y, hy, hqx, hqy, (hLink _ _).1 hxy⟩
    let q : quotientImage σ Es := ⟨σ.quotientMap a, a, haEs, rfl⟩
    obtain ⟨x, hx, y, hy, hqx, hqy, hxy⟩ := retainedLinking σ hEsClosed
      hS hSsub hEs hDs ⟨(a', b'), hRS ha'b', ha'Es, hb'Ds⟩ hBA hCenter hfull' q q
    obtain ⟨z, hz⟩ := left_linking_has_edge hxy
    exact hnoS ⟨(x, z), hz.1, memDividingClassOfEq hCs.2.2.2 hx haCs hqx, hz.2.2⟩
  · obtain ⟨e⟩ := hEs
    have hcompare := compareCongruences e hCs.1 hfull
    have hbb' : β b' b := saturated_block_relation d hτ hb'Ds
      (subset_saturation_block β D hb)
    have ha'b : (a', b) ∈ S := ⟨a', b', ha'b', α.refl a', hbb'⟩
    have hlink := left_linking_of_closure hRS hSsub hab ha'b
    have haa' : σ a a' := hcompare.2.2.1 ⟨a, haEs⟩ ⟨a', ha'Es⟩ ((hLink _ _).2 hlink)
    have ha'Cs : a' ∈ Cs := memDividingClassOfEq hCs.2.2.2 ha'Es haCs
      ((σ.quotientMap_eq_iff _ _).2 (σ.symm haa'))
    exact hnoS ⟨(a', b'), hRS ha'b', ha'Cs, hb'Ds⟩

/-- The individual mixed-step case, conditional on the ordered SA14 interfaces. -/
theorem rectangularClosureSingleBlocks_conditional.{u', v'}
    (_ : MultipleRestrictionsSpec.multipleStepChain.{u'})
    (_ : MultipleRestrictionsSpec.relationMultipleSteps.{u', v'})
    (_ : MultipleRestrictionsSpec.relationStrongChains.{u', v'})
    (divSat : MultipleRestrictionsSpec.dividingStepSaturation.{u'})
    (sat : MultipleRestrictionsSpec.strongChainSaturation.{u'}) :
    RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{u', v'} := by
  intro n A B _ _ M N R E C F D σ τ hR hsub hE hF hC hD hCF hED hclosure
  obtain ⟨c⟩ := hE
  obtain ⟨d⟩ := hF
  obtain ⟨hEs, _, hCs⟩ := saturated_block_strong sat divSat c hC
  obtain ⟨hFs, hDs, hDsStep⟩ :=
    saturated_block_strong strong_chain_saturation dividing_step_saturation d hD
  have hsat := link_saturated_blocks hR hsub c d hD hEs hDs hCs hED hclosure
  have hCDs := meet_original_left hR hsub c hDs hC hEs hCs
    (hED.mono (fun _ h => ⟨h.1, h.2.1, subset_saturation_block _ _ h.2.2⟩)) hsat
  have hCstrong := strongIn_appendWeakStep (T := .D σ) (Nonempty.intro c) trivial (Or.inr hC)
  exact nonempty_swap.mpr (meet_original_left (compatible_swap hR) (subdirect_swap hsub)
    d hCstrong hD hFs hDsStep (nonempty_swap.mp hCF) (nonempty_swap.mp hCDs))

end TopicsUA.CSP.Strong

universe v8_closure_aea84981e4ca0c15_u0 v8_closure_aea84981e4ca0c15_u1
theorem _root_.«TopicsUA».«CSP».«Strong».«rectangularClosureSingleBlocks» : _root_.«TopicsUA».«CSP».«Strong».«RectangularClosureBlocksSpec».«rectangularClosureSingleBlocks».{v8_closure_aea84981e4ca0c15_u0, v8_closure_aea84981e4ca0c15_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«rectangularClosureSingleBlocks_conditional».{v8_closure_aea84981e4ca0c15_u0, v8_closure_aea84981e4ca0c15_u1} (@_root_.«TopicsUA».«CSP».«Strong».«multiple_step_chain».{v8_closure_aea84981e4ca0c15_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«relation_multiple_steps».{v8_closure_aea84981e4ca0c15_u0, v8_closure_aea84981e4ca0c15_u1}) (@_root_.«TopicsUA».«CSP».«Strong».«relation_strong_chains».{v8_closure_aea84981e4ca0c15_u0, v8_closure_aea84981e4ca0c15_u1}) (@_root_.«TopicsUA».«CSP».«Strong».«saturate_dividing_step».{v8_closure_aea84981e4ca0c15_u0}) (@_root_.«TopicsUA».«CSP».«Strong».«saturate_strong_chain».{v8_closure_aea84981e4ca0c15_u0})
