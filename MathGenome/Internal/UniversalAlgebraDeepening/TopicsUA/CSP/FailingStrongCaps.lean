import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Preorder.Finite
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FailingStrongCaps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MinimalObstructions

namespace TopicsUA.CSP.FailingStrongCaps

open UniversalAlgebra FailingStrongCapsSpec
open Strong.StepsSpec OperationIdentitiesSpec

open private chainDomain_mono strongInOfChainIndices from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation

theorem reindexRelationProperties : FailingStrongCapsSpec.reindexRelationProperties := by
  intro ι κ A S M R parent hR hs
  let f : Hom (Algebra.pi M) (Algebra.pi (fun k => M (parent k))) :=
    ⟨fun r k => r (parent k), fun _ _ => rfl⟩
  refine ⟨f.isSubuniverse_image hR, fun k a => ?_⟩
  obtain ⟨r, hr, hra⟩ := hs (parent k) a
  exact ⟨f r, ⟨r, hr, rfl⟩, hra⟩

theorem duplicateCoordinateCaps : FailingStrongCapsSpec.duplicateCoordinateCaps := by
  intro ι A R i C D
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
    exact ⟨r, hr, fun j => h (some j), h none⟩
  · rintro ⟨r, hr, hC, hD⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    rintro (_ | j)
    · exact hD
    · exact hC j

theorem maximalFailingStages : FailingStrongCapsSpec.maximalFailingStages := by
  classical
  intro ι _ n A _ M U R chain fixed p _ hfail hfixed
  let P : Set (Stages chain) :=
    {k | (∀ i ∈ fixed, k i = p i) ∧ ¬ Meets R (caps chain k)}
  have hinit : initialStages chain fixed p ∈ P :=
    ⟨fun i hi => ite_eq_left hi, hfail⟩
  obtain ⟨k, hk, hmin⟩ := (Set.toFinite P).exists_minimal ⟨_, hinit⟩
  have hminimal (l : Stages chain) (hl : l ∈ P) (hle : l ≤ k) : l = k :=
    le_antisymm hle (hmin hl hle)
  refine ⟨k, hk.1, hk.2, fun l hl hle hn => hminimal l ⟨hl, hn⟩ hle, ?_⟩
  intro i
  by_cases hi : i.val ∈ fixed
  · obtain ⟨r, hr, hparent, hcaps⟩ := hfixed i.val hi
    refine ⟨r, hr, ?_, fun j hj => ?_⟩
    · simpa only [upperCap, upperStage, hk.1 i.val hi] using hparent
    · apply chainDomain_mono (chain j) (j := initialStages chain fixed p j) ?_ (hcaps j hj)
      by_cases h : j ∈ fixed
      · rw [hk.1 j h]
        exact le_of_eq (ite_eq_left h).symm
      · exact (show k j ≤ if j ∈ fixed then p j else Fin.last (chain j).length by
          rw [ite_eq_right h]
          exact Fin.le_last _)
  · let prev := upperStage chain k i.val
    let l := Function.update k i.val prev
    have hprev : prev < k i.val := by
      have hpos : 0 < (k i.val).val := Nat.pos_of_ne_zero (fun hz => i.property (Fin.ext hz))
      exact Nat.sub_lt hpos (by decide)
    have hsame (j : ι) (hj : j ≠ i.val) : l j = k j := Function.update_of_ne hj _ _
    have hchanged : l i.val = prev := Function.update_self ..
    have hle : l ≤ k := by
      intro j
      by_cases hj : j = i.val
      · subst j
        rw [hchanged]
        exact hprev.le
      · rw [hsame j hj]
    have hl : Meets R (caps chain l) := by
      by_contra hn
      have hp : l ∈ P :=
        ⟨fun j hj => (hsame j (fun he => hi (he ▸ hj))).trans (hk.1 j hj), hn⟩
      exact hprev.ne (hchanged.symm.trans (congrFun (hminimal l hp hle) i.val))
    obtain ⟨r, hr, hc⟩ := hl
    refine ⟨r, hr, ?_, fun j hj => ?_⟩
    · have h := hc i.val
      rwa [caps, hchanged] at h
    · simpa only [caps, hsame j hj] using hc j

theorem liftedGraphIsBridge : FailingStrongCapsSpec.liftedGraphIsBridge := by
  intro S A B M N σ τ e hσ hτ
  let f : Hom M τ.quotientAlgebra := e.toHom.comp σ.quotientMap
  let g : Hom N τ.quotientAlgebra := τ.quotientMap
  have hf : Function.Surjective f := e.toEquiv.surjective.comp σ.quotientMap_surjective
  have hg : Function.Surjective g := τ.quotientMap_surjective
  have leftFull : Bridges.Spec.leftProjection (liftedGraphBridge σ τ e) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨c, hc⟩ := hg (f p.1)
    obtain ⟨d, hd⟩ := hg (f p.2)
    exact ⟨(p, (c, d)), ⟨hc.symm, hd.symm⟩, rfl⟩
  have rightFull : Bridges.Spec.rightProjection (liftedGraphBridge σ τ e) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨a, ha⟩ := hf (g q.1)
    obtain ⟨b, hb⟩ := hf (g q.2)
    exact ⟨((a, b), q), ⟨ha, hb⟩, rfl⟩
  refine ⟨⟨hσ, hτ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro o x hx
    constructor
    · change f (M.op o (fun i => (x i).1.1)) = g (N.op o (fun i => (x i).2.1))
      rw [f.map_op, g.map_op]
      exact congrArg (τ.quotientAlgebra.op o) (funext fun i => (hx i).1)
    · change f (M.op o (fun i => (x i).1.2)) = g (N.op o (fun i => (x i).2.2))
      rw [f.map_op, g.map_op]
      exact congrArg (τ.quotientAlgebra.op o) (funext fun i => (hx i).2)
  · intro a b a' b' c d c' d' ha hb hc hd hab
    obtain ⟨h₁, h₂⟩ := hab
    change e (σ.quotientMap a') = τ.quotientMap c' ∧
      e (σ.quotientMap b') = τ.quotientMap d'
    rw [← (σ.quotientMap_eq_iff _ _).2 ha, ← (σ.quotientMap_eq_iff _ _).2 hb,
      ← (τ.quotientMap_eq_iff _ _).2 hc, ← (τ.quotientMap_eq_iff _ _).2 hd]
    exact ⟨h₁, h₂⟩
  · rw [leftFull]
    exact lt_of_le_of_ne (Set.subset_univ _) hσ
  · rw [rightFull]
    exact lt_of_le_of_ne (Set.subset_univ _) hτ
  · intro p q h
    obtain ⟨h₁, h₂⟩ := h
    change e (σ.quotientMap p.1) = τ.quotientMap q.1 at h₁
    change e (σ.quotientMap p.2) = τ.quotientMap q.2 at h₂
    rw [← σ.quotientMap_eq_iff, ← τ.quotientMap_eq_iff, ← h₁, ← h₂]
    exact e.toEquiv.injective.eq_iff.symm
  · ext p
    change (_ ∧ _) ↔ p ∈ liftedGraph σ τ e
    exact ⟨And.left, fun h => ⟨h, h⟩⟩

private theorem resolveStep {n : ℕ} {A : Type*} [Finite A]
    {M : Algebra (signature n) A} {U : Set A}
    (c : Chain M () U Set.univ) (j : Fin c.length) :
    ∃ T : StepType M, Resolves (c.label j) T ∧ Strong.MinimalObstructionsSpec.individual T ∧
      isStep () T (c.domain j.succ) (c.domain j.castSucc) := by
  have hchain := c.chainType j
  have hstep := c.step j
  cases h : c.label j with
  | BA => exact ⟨.BA, rfl, trivial, h ▸ hstep⟩
  | C => exact ⟨.C, rfl, trivial, h ▸ hstep⟩
  | S => exact ⟨.S, rfl, trivial, h ▸ hstep⟩
  | D σ =>
    rw [h] at hstep
    obtain ⟨hdiv, _, hne, hclass⟩ := hstep
    by_cases hlin : hasStrictDiagonalSelfBridge σ
    · exact ⟨.L σ, Or.inl rfl, trivial, hdiv, ⟨hdiv.2.1, hlin⟩, hne, hclass⟩
    · exact ⟨.PC σ, Or.inr rfl, trivial, hdiv, ⟨hdiv.2.1, hlin⟩, hne, hclass⟩
  | L σ => rw [h] at hchain; exact False.elim hchain
  | PC σ => rw [h] at hchain; exact False.elim hchain
  | multiple t => rw [h] at hchain; exact False.elim hchain

theorem activeStrongObstruction : FailingStrongCapsSpec.activeStrongObstruction := by
  classical
  intro ι _ n A _ M U R chain k hR hsub hfail hrestore
  dsimp only
  let J := Active chain k
  let R' := reindexRelation R (Subtype.val : J → ι)
  let C (i : J) := caps chain k i.val
  obtain ⟨hR', hsub'⟩ := reindexRelationProperties (Subtype.val : J → ι) hR hsub
  have hfail' : ¬ Meets R' C := by
    rintro ⟨_, ⟨r, hr, rfl⟩, hc⟩
    refine hfail ⟨r, hr, fun i => ?_⟩
    by_cases hi : k i = 0
    · rw [caps, hi, (chain i).first]
      exact Set.mem_univ _
    · exact hc ⟨i, hi⟩
  have hrestore' (i : J) : Restores R' C i (upperCap chain k i.val) := by
    obtain ⟨r, hr, hu, hc⟩ := hrestore i
    refine ⟨_, ⟨r, hr, rfl⟩, hu, fun j hj => ?_⟩
    exact hc j.val (fun h => hj (Subtype.ext h))
  refine ⟨hR', hsub', hfail', hrestore', ?_⟩
  let stepIndex := activeStepIndex chain k
  have hstage (i : J) : (stepIndex i).succ = k i.val := by
    apply Fin.ext
    change (k i.val).val - 1 + 1 = (k i.val).val
    have hp : (k i.val).val ≠ 0 := fun hz => i.property (Fin.ext hz)
    omega
  have hex (i : J) := resolveStep (chain i.val) (stepIndex i)
  choose T hrefine hind hstep using hex
  have hstep' (i : J) : isStep () (T i) (caps chain k i.val) (upperCap chain k i.val) := by
    change isStep () (T i) ((chain i.val).domain (k i.val))
      ((chain i.val).domain (stepIndex i).castSucc)
    simpa only [hstage i] using hstep i
  have hstrong (i : J) : isStrong (M i.val) () (upperCap chain k i.val) := by
    have hs := strongInOfChainIndices (chain i.val)
      (i := 0) (j := (stepIndex i).castSucc) (Fin.zero_le _)
    rw [(chain i.val).first] at hs
    exact hs
  refine ⟨T, hrefine, fun i => ⟨hstrong i, hstep' i⟩, ?_⟩
  let _ : Finite J := Finite.of_injective (fun i : J => i.val) Subtype.val_injective
  let _ : Fintype J := Fintype.ofFinite J
  let e : Fin (Nat.card J) ≃ J :=
    (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let parent (i : Fin (Nat.card J)) := (e i).val
  let Rfin := reindexRelation R parent
  obtain ⟨hRfin, hsubfin⟩ := reindexRelationProperties parent hR hsub
  have hsurj (i : Fin (Nat.card J)) :
      Function.Surjective (Strong.SurjectivePreimagesSpec.relationProjection hRfin i) := by
    intro a
    obtain ⟨r, hr, heq⟩ := hsubfin i a
    exact ⟨⟨r, hr⟩, heq⟩
  have hfailfin : ¬ ∃ r ∈ Rfin, ∀ i, r i ∈ caps chain k (parent i) := by
    rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
    refine hfail' ⟨_, ⟨r, hr, rfl⟩, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h j
  have hrestorefin (i : Fin (Nat.card J)) :
      ∃ r ∈ Rfin, r i ∈ upperCap chain k (parent i) ∧
        ∀ j, j ≠ i → r j ∈ caps chain k (parent j) := by
    obtain ⟨_, ⟨r, hr, rfl⟩, hu, hc⟩ := hrestore' (e i)
    refine ⟨_, ⟨r, hr, rfl⟩, hu, fun j hji => ?_⟩
    exact hc (e j) (fun h => hji (e.injective h))
  rcases Strong.minimalSubdirectObstruction hRfin hsurj
    (fun i => hind (e i)) (fun i => hstrong (e i)) (fun i => hstep' (e i))
    hfailfin hrestorefin with hBA | ⟨θ, hL, hbridge⟩ | ⟨hcard, hC⟩ | ⟨hcard, θ, hPC, hiso⟩
  · exact Or.inl (fun i => by obtain ⟨j, rfl⟩ := e.surjective i; exact hBA j)
  · right
    left
    let σ := Equiv.piCongrLeft (fun i : J => Congruence (M i.val)) e θ
    refine ⟨σ, ?_, ?_⟩
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa only [σ, Equiv.piCongrLeft_apply_apply] using hL j
    · intro i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      obtain ⟨Q, hQ, hd⟩ := hbridge i j
      refine ⟨Q, ?_, ?_⟩
      · simpa only [σ, Equiv.piCongrLeft_apply_apply] using hQ
      · rintro _ ⟨r, hr, rfl⟩
        rw [hd]
        exact ⟨_, ⟨r, hr, rfl⟩, (θ i).refl _, (θ j).refl _⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hcard, fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      exact hC j⟩))
  · right
    right
    right
    let σ := Equiv.piCongrLeft (fun i : J => Congruence (M i.val)) e θ
    have htype (i : J) : T i = .PC (σ i) := by
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa only [σ, Equiv.piCongrLeft_apply_apply] using hPC j
    have hproper (i : J) : Bridges.Spec.ProperCongruence (σ i) := by
      have h := hstep' i
      rw [htype i] at h
      exact h.1.2.1.1
    refine ⟨hcard, σ, htype, fun i j => ?_⟩
    have hex : ∃ f : AlgIso (σ i).quotientAlgebra (σ j).quotientAlgebra,
        ∀ a b, f a = b ↔ ∃ r ∈ R,
          (σ i).quotientMap (r i.val) = a ∧ (σ j).quotientMap (r j.val) = b := by
      by_cases hij : i = j
      · subst j
        let f : AlgIso (σ i).quotientAlgebra (σ i).quotientAlgebra :=
          ⟨Equiv.refl _, fun _ _ => rfl⟩
        refine ⟨f, fun a b => ?_⟩
        change a = b ↔ _
        constructor
        · rintro rfl
          obtain ⟨c, rfl⟩ := (σ i).quotientMap_surjective a
          obtain ⟨r, hr, heq⟩ := hsub i.val c
          exact ⟨r, hr, congrArg (σ i).quotientMap heq, congrArg (σ i).quotientMap heq⟩
        · rintro ⟨r, hr, ha, hb⟩
          exact ha.symm.trans hb
      · obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        obtain ⟨f, hf⟩ := hiso i j (fun h => hij (congrArg e h))
        have hσ (l : Fin (Nat.card J)) : σ (e l) = θ l :=
          Equiv.piCongrLeft_apply_apply _ _ _ _
        rw [hσ i, hσ j]
        refine ⟨f, fun a b => (hf a b).trans ?_⟩
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, ha, hb⟩
          exact ⟨r, hr, ha, hb⟩
        · rintro ⟨r, hr, ha, hb⟩
          exact ⟨_, ⟨r, hr, rfl⟩, ha, hb⟩
    obtain ⟨f, hf⟩ := hex
    obtain ⟨hb, hd⟩ := liftedGraphIsBridge (σ i) (σ j) f (hproper i) (hproper j)
    refine ⟨f, hf, hb, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rw [hd]
    exact (hf _ _).2 ⟨r, hr, rfl, rfl⟩

end TopicsUA.CSP.FailingStrongCaps
