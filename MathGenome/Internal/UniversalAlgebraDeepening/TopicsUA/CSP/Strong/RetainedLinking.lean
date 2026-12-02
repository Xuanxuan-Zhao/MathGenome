import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RetainedLinking
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedColumns

/-! Linking modulo a congruence persists under two strong restrictions (SA05). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open private commonNeighbors commonNeighbors_symm compatible_commonNeighbors
  iteratedCommonNeighbors iteratedCommonNeighbors_refl
  fullColumns_nonempty_of_commonNeighbors center_fullColumns
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.LinkedFullNeighbors

universe u v

abbrev leftLinking := @RetainedLinkingSpec.leftLinking

variable {n : ℕ} {A : Type u} {B : Type v}
  {M : Algebra (signature n) A} {N : Algebra (signature n) B}
  {R : Set (A × B)} {C : Set A}

/-- Restrict the left coordinate to the given subalgebra and take its quotient image. -/
private def quotientLeftRelation (σ : Congruence M) (hC : IsSubuniverse M C)
    (R : Set (A × B)) : Set (quotientImage σ C × B) :=
  {p | ∃ a : C, quotientImageMap σ hC a = p.1 ∧ (a.val, p.2) ∈ R}

private theorem compatible_quotientLeftRelation (σ : Congruence M)
    (hC : IsSubuniverse M C) (hR : IsCompatibleRelation M N R) :
    IsCompatibleRelation (quotientImageAlgebra σ hC) N (quotientLeftRelation σ hC R) := by
  classical
  intro s p hp
  have hw (i : Fin ((signature n).arity s)) :
      ∃ a : C, quotientImageMap σ hC a = (p i).1 ∧ (a.val, (p i).2) ∈ R :=
    hp i
  choose a ha hR' using hw
  refine ⟨hC.algebra.op s a, ?_, hR s (fun i => ((a i).val, (p i).2)) hR'⟩
  exact ((quotientImageMap σ hC).map_op s a).trans
    (congrArg ((quotientImageAlgebra σ hC).op s) (funext ha))

/-- Restrict both coordinates to the given subalgebra and take their quotient images. -/
private def quotientSquareRelation (σ : Congruence M) (hC : IsSubuniverse M C)
    (T : Set (A × A)) : Set (quotientImage σ C × quotientImage σ C) :=
  {p | ∃ a b : C, quotientImageMap σ hC a = p.1 ∧ quotientImageMap σ hC b = p.2 ∧
    (a.val, b.val) ∈ T}

private theorem compatible_quotientSquareRelation (σ : Congruence M)
    (hC : IsSubuniverse M C) {T : Set (A × A)} (hT : IsCompatibleRelation M M T) :
    IsCompatibleRelation (quotientImageAlgebra σ hC) (quotientImageAlgebra σ hC)
      (quotientSquareRelation σ hC T) := by
  classical
  intro s p hp
  have hw (i : Fin ((signature n).arity s)) :
      ∃ a b : C, quotientImageMap σ hC a = (p i).1 ∧
        quotientImageMap σ hC b = (p i).2 ∧ (a.val, b.val) ∈ T :=
    hp i
  choose a b ha hb hT' using hw
  refine ⟨hC.algebra.op s a, hC.algebra.op s b, ?_, ?_,
    hT s (fun i => ((a i).val, (b i).val)) hT'⟩
  · exact ((quotientImageMap σ hC).map_op s a).trans
      (congrArg ((quotientImageAlgebra σ hC).op s) (funext ha))
  · exact ((quotientImageMap σ hC).map_op s b).trans
      (congrArg ((quotientImageAlgebra σ hC).op s) (funext hb))

private theorem fullColumn_of_quotient_pairs [Finite A] [Finite B]
    (σ : Congruence M) (hC : IsSubuniverse M C) [Nonempty (quotientImage σ C)]
    (hU : IsStrongAmbient (quotientImageAlgebra σ hC) ())
    (hN : IsStrongAmbient N ())
    (hBA : HasNoProperBinaryAbsorber (quotientImageAlgebra σ hC))
    (hCenter : HasNoProperCenter (quotientImageAlgebra σ hC) ())
    (hR : IsCompatibleRelation M N R)
    (hpairs : ∀ q q' : quotientImage σ C,
      (q, q') ∈ quotientSquareRelation σ hC (commonNeighbors R)) :
    ∃ b : B, ∀ q : quotientImage σ C, ∃ a ∈ C,
      σ.quotientMap a = q.val ∧ (a, b) ∈ R := by
  let T := quotientLeftRelation σ hC R
  have hpair (q q' : quotientImage σ C) : ∃ b : B, (q, b) ∈ T ∧ (q', b) ∈ T := by
    obtain ⟨a, a', ha, ha', b, hab, ha'b⟩ := hpairs q q'
    exact ⟨b, ⟨a, ha, hab⟩, ⟨a', ha', ha'b⟩⟩
  obtain ⟨b, hb⟩ := fullColumns_nonempty_of_commonNeighbors
    (fun s => (hU.1 s).2) hU.2 hN.2 hBA hCenter
    (compatible_quotientLeftRelation σ hC hR) hpair
  refine ⟨b, fun q => ?_⟩
  obtain ⟨a, heq, ha⟩ := hb q
  exact ⟨a.val, a.property, congrArg Subtype.val heq, ha⟩

theorem retainedLinking : RetainedLinkingSpec.retainedLinking := by
  classical
  intro n A B _ _ M N R C D σ hC hR hsub hCstrong hDstrong hne hBA hCenter hlink
  obtain ⟨leftChain⟩ := hCstrong
  obtain ⟨rightChain⟩ := hDstrong
  obtain ⟨⟨a₀, b₀⟩, ha₀b₀, ha₀, hb₀⟩ := hne
  let U := quotientImage σ C
  let : Nonempty U := ⟨quotientImageMap σ hC ⟨a₀, ha₀⟩⟩
  have hM : IsStrongAmbient M () := leftChain.ambient
  have hN : IsStrongAmbient N () := rightChain.ambient
  have hU := hM.quotientImage σ hC

  -- Repeatedly taking common neighbors doubles the length of the left walks.
  let P := commonNeighbors R
  let Q := iteratedCommonNeighbors P
  have hleft := ((isSubdirect_iff R).mp hsub).1
  have hrefl (k : ℕ) (a : A) : (a, a) ∈ Q k :=
    iteratedCommonNeighbors_refl hleft k a
  have hsymm (k : ℕ) (a b : A) : (a, b) ∈ Q k → (b, a) ∈ Q k := by
    cases k <;> exact commonNeighbors_symm a b
  have hmono : Monotone Q :=
    monotone_nat_of_le_succ (fun k p hp => ⟨p.2, hp, hrefl k p.2⟩)
  have hstage {a a' : A} (h : leftLinking R a a') : ∃ k, (a, a') ∈ Q k := by
    induction h with
    | single h => exact ⟨0, h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, b, hk, hsymm k b c (hmono (Nat.zero_le k) hbc)⟩
  have hcompat (k : ℕ) : IsCompatibleRelation M M (Q k) := by
    induction k with
    | zero => exact compatible_commonNeighbors hR
    | succ k ih => exact compatible_commonNeighbors ih

  let Full (T : Set (A × A)) := ∀ q q' : U, (q, q') ∈ quotientSquareRelation σ hC T
  have hfullStage : ∃ k, Full (Q k) := by
    have hw (p : U × U) :
        ∃ k, p ∈ quotientSquareRelation σ hC (Q k) := by
      obtain ⟨a, ha, b, hb, heqa, heqb, hab⟩ := hlink p.1 p.2
      obtain ⟨k, hk⟩ := hstage hab
      exact ⟨k, ⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext heqa, Subtype.ext heqb, hk⟩
    choose index hindex using hw
    let : Fintype U := Fintype.ofFinite U
    refine ⟨Finset.univ.sup index, fun q q' => ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hindex (q, q')
    exact ⟨a, b, ha, hb, hmono (Finset.le_sup (Finset.mem_univ (q, q'))) hab⟩

  -- A full image at one stage implies a full image at the preceding stage.
  have hdescend (k : ℕ) : Full (Q k) → Full P := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      apply ih
      have hcol := fullColumn_of_quotient_pairs σ hC hU hM hBA hCenter (hcompat k) hk
      have hsubQ : IsSubdirect (Q k) :=
        (isSubdirect_iff _).mpr ⟨fun a => ⟨a, hrefl k a⟩, fun a => ⟨a, hrefl k a⟩⟩
      have hneQ : (Q k ∩ (C ×ˢ C)).Nonempty :=
        ⟨(a₀, a₀), hrefl k a₀, ha₀, ha₀⟩
      obtain ⟨b, hb, hbcol⟩ :=
        retainedFullColumn σ hC (hcompat k) hsubQ ⟨leftChain⟩ ⟨leftChain⟩
          hneQ hBA hCenter hcol
      let T := quotientSquareRelation σ hC (Q k)
      have hdiag (q : U) : (q, q) ∈ T := by
        obtain ⟨a, rfl⟩ := quotientImageMap_surjective σ hC q
        exact ⟨a, a, rfl, rfl, hrefl k a.val⟩
      have hsubT : IsSubdirect T :=
        (isSubdirect_iff _).mpr ⟨fun q => ⟨q, hdiag q⟩, fun q => ⟨q, hdiag q⟩⟩
      have hcolT : ({z : U | ∀ q : U, (q, z) ∈ T} : Set U).Nonempty := by
        refine ⟨quotientImageMap σ hC ⟨b, hb⟩, fun q => ?_⟩
        obtain ⟨a, ha, heq, hab⟩ := hbcol q
        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext heq, rfl, hab⟩
      have hcenterT := center_fullColumns
        (fun s => (hU.1 s).2) hU.2 hU.2 hBA
        (compatible_quotientSquareRelation σ hC (hcompat k)) hsubT
      have hall := hCenter _ hcenterT hcolT
      intro q q'
      have hq' : q' ∈ ({z : U | ∀ x : U, (x, z) ∈ T} : Set U) :=
        hall ▸ Set.mem_univ q'
      exact hq' q

  obtain ⟨k, hk⟩ := hfullStage
  have hcol := fullColumn_of_quotient_pairs σ hC hU hN hBA hCenter hR (hdescend k hk)
  have hne' : (R ∩ (C ×ˢ D)).Nonempty := ⟨(a₀, b₀), ha₀b₀, ha₀, hb₀⟩
  obtain ⟨b, hb, hbcol⟩ :=
    retainedFullColumn σ hC hR hsub ⟨leftChain⟩ ⟨rightChain⟩ hne' hBA hCenter hcol
  intro q q'
  obtain ⟨a, ha, heqa, hab⟩ := hbcol q
  obtain ⟨a', ha', heqa', ha'b⟩ := hbcol q'
  exact ⟨a, ha, a', ha', heqa, heqa', .single
    ⟨b, ⟨hab, ha, hb⟩, ⟨ha'b, ha', hb⟩⟩⟩

end TopicsUA.CSP.Strong
