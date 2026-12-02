import Mathlib.Data.Fintype.Powerset
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! Elementary rules for absorption in a common signature. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v w

variable {S : Signature.{s}} {A : Type u} {B : Type v} {I : Type w}
variable {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
variable {U V : Set A} {W : Set B}

private theorem eval_block_mem {m n : Nat} (q : Term S (Fin n))
    (hU : IsSubuniverse M U) {k : Fin (m * n)} {a : Fin (m * n) → A}
    (ha : ∀ l ≠ k, a l ∈ U) {r : Fin m} (hr : r ≠ (finProdFinEquiv.symm k).1) :
    q.eval M (fun j => a (finProdFinEquiv (r, j))) ∈ U := by
  apply hU.eval_mem
  intro j
  apply ha
  intro he
  apply hr
  simpa only [Equiv.symm_apply_apply] using
    congrArg (fun x => (finProdFinEquiv.symm x).1) he

private theorem eval_absorbing_block {m n : Nat} {q : Term S (Fin n)}
    (hq : AbsorbsWith M U q) {k : Fin (m * n)} {a : Fin (m * n) → A}
    (ha : ∀ l ≠ k, a l ∈ U) (r : Fin m) :
    q.eval M (fun j => a (finProdFinEquiv (r, j))) ∈ U := by
  apply hq.2 (finProdFinEquiv.symm k).2
  intro j hj
  apply ha
  intro he
  apply hj
  simpa only [Equiv.symm_apply_apply] using
    congrArg (fun x => (finProdFinEquiv.symm x).2) he

/-- If the outer term absorbs, the composite absorbs into the same subuniverse. -/
theorem AbsorbsWith.blockCompose_left {m n : Nat} {p : Term S (Fin m)} (q : Term S (Fin n))
    (hp : AbsorbsWith M U p) (hU : IsSubuniverse M U) (hn : 0 < n) :
    AbsorbsWith M U (blockComposeTerm p q) := by
  refine ⟨Nat.mul_pos hp.1 hn, ?_⟩
  intro k a ha
  rw [eval_blockComposeTerm, blockCompose]
  exact hp.2 (finProdFinEquiv.symm k).1 _ (fun _ hr => eval_block_mem q hU ha hr)

/-- If the inner term absorbs, each block takes values in the subuniverse. -/
theorem AbsorbsWith.blockCompose_right {m n : Nat} (p : Term S (Fin m)) {q : Term S (Fin n)}
    (hq : AbsorbsWith M U q) (hU : IsSubuniverse M U) (hm : 0 < m) :
    AbsorbsWith M U (blockComposeTerm p q) := by
  refine ⟨Nat.mul_pos hm hq.1, ?_⟩
  intro k a ha
  rw [eval_blockComposeTerm, blockCompose]
  exact hU.eval_mem p _ (eval_absorbing_block hq ha)

/-- Pull back an absorber along a homomorphism when its preimage is nonempty. -/
theorem Absorbs.comap (hW : Absorbs N W) (f : Hom M N) (hne : (f ⁻¹' W).Nonempty) :
    Absorbs M (f ⁻¹' W) := by
  obtain ⟨hW, _, n, t, ht⟩ := hW
  refine ⟨f.isSubuniverse_preimage hW, hne, n, t, ht.1, ?_⟩
  intro k a ha
  change f (t.eval M a) ∈ W
  rw [f.map_eval]
  exact ht.2 k (f ∘ a) ha

/-- A surjective homomorphism sends absorbers to absorbers with the same witness. -/
theorem Absorbs.map (hU : Absorbs M U) (f : Hom M N) (hf : Function.Surjective f) :
    Absorbs N (f '' U) := by
  classical
  obtain ⟨hU, hne, n, t, ht⟩ := hU
  refine ⟨f.isSubuniverse_image hU, hne.image f, n, t, ht.1, ?_⟩
  intro k b hb
  have lift (j : Fin n) : ∃ a, f a = b j ∧ (j ≠ k → a ∈ U) := by
    by_cases hj : j = k
    · obtain ⟨a, ha⟩ := hf (b j)
      exact ⟨a, ha, fun h => (h hj).elim⟩
    · obtain ⟨a, ha, hab⟩ := hb j hj
      exact ⟨a, hab, fun _ => ha⟩
  choose a hab ha using lift
  refine ⟨t.eval M a, ht.2 k a ha, ?_⟩
  rw [f.map_eval, show f ∘ a = b from funext hab]

/-- The image of an absorber absorbs the range of any homomorphism. -/
theorem Absorbs.map_toRange (hU : Absorbs M U) (f : Hom M N) :
    Absorbs f.rangeAlgebra (f.toRange '' U) :=
  hU.map f.toRange f.toRange_surjective

theorem Absorbs.trans (hU : IsSubuniverse M U) {V : Set U}
    (hOuter : Absorbs M U) (hInner : Absorbs hU.algebra V) :
    Absorbs M (Subtype.val '' V) := by
  classical
  obtain ⟨_, _, n, q, hq⟩ := hOuter
  obtain ⟨hV, hne, m, p, hp⟩ := hInner
  have hClosed : IsSubuniverse M (Subtype.val '' V) := hU.inclusion.isSubuniverse_image hV
  refine ⟨hClosed, hne.image Subtype.val, m * n, blockComposeTerm p q,
    Nat.mul_pos hp.1 hq.1, ?_⟩
  intro k a ha
  let i := (finProdFinEquiv.symm k).1
  let inner (r : Fin m) := q.eval M (fun j => a (finProdFinEquiv (r, j)))
  have hgood (r : Fin m) (hr : r ≠ i) : inner r ∈ Subtype.val '' V :=
    eval_block_mem q hClosed ha hr
  have hmem (r : Fin m) : inner r ∈ U := by
    apply eval_absorbing_block hq (k := k) _ r
    intro l hl
    obtain ⟨x, _, hx⟩ := ha l hl
    exact hx ▸ x.property
  let x (r : Fin m) : U := ⟨inner r, hmem r⟩
  have hx (r : Fin m) (hr : r ≠ i) : x r ∈ V := by
    obtain ⟨y, hy, hyx⟩ := hgood r hr
    have : y = x r := Subtype.ext hyx
    exact this ▸ hy
  rw [eval_blockComposeTerm, blockCompose]
  exact ⟨p.eval hU.algebra x, hp.2 i x hx, hU.inclusion.map_eval x p⟩

theorem Absorbs.restrict (hV : IsSubuniverse M V) (hU : Absorbs M U)
    (hne : (Subtype.val ⁻¹' U : Set V).Nonempty) :
    Absorbs hV.algebra (Subtype.val ⁻¹' U) :=
  hU.comap hV.inclusion hne

theorem Absorbs.inter (hU : Absorbs M U) (hV : Absorbs M V) (hne : (U ∩ V).Nonempty) :
    Absorbs M (U ∩ V) := by
  have hpre : (Subtype.val ⁻¹' U : Set V).Nonempty := by
    obtain ⟨a, ha, hb⟩ := hne
    exact ⟨⟨a, hb⟩, ha⟩
  have himage : Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U ∩ V := by
    ext a
    constructor
    · rintro ⟨⟨_, hb⟩, ha, rfl⟩
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨a, hb⟩, ha, rfl⟩
  rw [← himage]
  exact Absorbs.trans hV.1 hV (hU.restrict hV.1 hpre)

/-- A finite family of absorbers in a common signature has one simultaneous witness. -/
theorem exists_common_absorbing_term [Finite I] {C : I → Type u}
    {M : ∀ i, Algebra S (C i)} {U : ∀ i, Set (C i)} (h : ∀ i, Absorbs (M i) (U i)) :
    ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧ ∀ i, AbsorbsWith (M i) (U i) t := by
  classical
  let := Fintype.ofFinite I
  suffices aux : ∀ F : Finset I,
      ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧ ∀ i ∈ F, AbsorbsWith (M i) (U i) t by
    obtain ⟨n, t, hn, ht⟩ := aux Finset.univ
    exact ⟨n, t, hn, fun i => ht i (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1, .var 0, Nat.zero_lt_one, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert j F _ ih =>
    obtain ⟨m, p, hm, hp⟩ := ih
    obtain ⟨_, _, n, q, hq⟩ := h j
    refine ⟨m * n, blockComposeTerm p q, Nat.mul_pos hm hq.1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq.blockCompose_right p (h i).1 hm
    · exact (hp i hi).blockCompose_left q (h i).1 hq.1

theorem absorbs_sInter_of_finite {F : Set (Set A)} [Finite F]
    (h : ∀ U ∈ F, Absorbs M U) (hne : (⋂₀ F).Nonempty) :
    Absorbs M (⋂₀ F) := by
  obtain ⟨n, t, hn, ht⟩ := exists_common_absorbing_term
    (I := F) (M := fun _ => M) (U := fun U => U.val) (fun U => h U U.property)
  refine ⟨IsSubuniverse.sInter F (fun U hU => (h U hU).1), hne, n, t, hn, ?_⟩
  intro k a ha
  exact Set.mem_sInter.mpr fun U hU =>
    (ht ⟨U, hU⟩).2 k a fun j hj => Set.mem_sInter.mp (ha j hj) U hU

theorem absorbs_sInter [Finite A] {M : Algebra S A} {F : Set (Set A)}
    (h : ∀ U ∈ F, Absorbs M U) (hne : (⋂₀ F).Nonempty) :
    Absorbs M (⋂₀ F) :=
  absorbs_sInter_of_finite h hne

private theorem rightNeighbors_eq_image (hR : IsCompatibleRelation M N R) :
    rightNeighbors R U =
      ((Hom.prodSnd M N).comp hR.inclusion) ''
        (((Hom.prodFst M N).comp hR.inclusion) ⁻¹' U) := by
  ext b
  constructor
  · rintro ⟨a, ha, hab⟩
    exact ⟨⟨(a, b), hab⟩, ha, rfl⟩
  · rintro ⟨⟨⟨a, _⟩, hab⟩, ha, rfl⟩
    exact ⟨a, ha, hab⟩

private theorem leftNeighbors_eq_image (hR : IsCompatibleRelation M N R) :
    leftNeighbors R W =
      ((Hom.prodFst M N).comp hR.inclusion) ''
        (((Hom.prodSnd M N).comp hR.inclusion) ⁻¹' W) := by
  ext a
  constructor
  · rintro ⟨b, hb, hab⟩
    exact ⟨⟨(a, b), hab⟩, hb, rfl⟩
  · rintro ⟨⟨⟨_, b⟩, hab⟩, hb, rfl⟩
    exact ⟨b, hb, hab⟩

theorem isSubuniverse_rightNeighbors (hR : IsCompatibleRelation M N R) (hU : IsSubuniverse M U) :
    IsSubuniverse N (rightNeighbors R U) := by
  rw [rightNeighbors_eq_image hR]
  exact ((Hom.prodSnd M N).comp hR.inclusion).isSubuniverse_image
    (((Hom.prodFst M N).comp hR.inclusion).isSubuniverse_preimage hU)

theorem isSubuniverse_leftNeighbors (hR : IsCompatibleRelation M N R) (hW : IsSubuniverse N W) :
    IsSubuniverse M (leftNeighbors R W) := by
  rw [leftNeighbors_eq_image hR]
  exact ((Hom.prodFst M N).comp hR.inclusion).isSubuniverse_image
    (((Hom.prodSnd M N).comp hR.inclusion).isSubuniverse_preimage hW)

theorem rightNeighbors_subalgebra (hR : IsCompatibleRelation M N R) (hU : IsSubuniverse M U)
    (hne : (rightNeighbors R U).Nonempty) :
    IsSubuniverse N (rightNeighbors R U) ∧ (rightNeighbors R U).Nonempty :=
  ⟨isSubuniverse_rightNeighbors hR hU, hne⟩

theorem leftNeighbors_subalgebra (hR : IsCompatibleRelation M N R) (hW : IsSubuniverse N W)
    (hne : (leftNeighbors R W).Nonempty) :
    IsSubuniverse M (leftNeighbors R W) ∧ (leftNeighbors R W).Nonempty :=
  ⟨isSubuniverse_leftNeighbors hR hW, hne⟩

theorem Absorbs.rightNeighbors (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    (hU : Absorbs M U) : Absorbs N (CSP.rightNeighbors R U) := by
  rw [rightNeighbors_eq_image hR]
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hf : Function.Surjective f := hsub.1
  exact (hU.comap f (hf.nonempty_preimage.mpr hU.2.1)).map g hsub.2

theorem Absorbs.leftNeighbors (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    (hW : Absorbs N W) : Absorbs M (CSP.leftNeighbors R W) := by
  rw [leftNeighbors_eq_image hR]
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hg : Function.Surjective g := hsub.2
  exact (hW.comap g (hg.nonempty_preimage.mpr hW.2.1)).map f hsub.1

theorem absorbs_product_restrict [Finite I] {C : I → Type u} {M : ∀ i, Algebra S (C i)}
    {R : Set (∀ i, C i)} (hR : IsSubuniverse (Algebra.pi M) R)
    (J : Set I) (U : ∀ j : J, Set (C j)) (h : ∀ j : J, Absorbs (M j) (U j))
    (hne : {r : R | ∀ j : J, r.val j ∈ U j}.Nonempty) :
    Absorbs hR.algebra {r : R | ∀ j : J, r.val j ∈ U j} := by
  let f (j : J) := (Hom.piProj M j.val).comp hR.inclusion
  obtain ⟨n, t, hn, ht⟩ := exists_common_absorbing_term (M := fun j : J => M j) h
  refine ⟨?_, hne, n, t, hn, ?_⟩
  · intro σ a ha j
    exact ((f j).isSubuniverse_preimage (h j).1) σ a (fun k => ha k j)
  · intro k a ha j
    change f j (t.eval hR.algebra a) ∈ U j
    rw [(f j).map_eval]
    exact (ht j).2 k (f j ∘ a) fun l hl => ha l hl j

/-- Restrict both coordinates of a compatible binary relation to absorbers. -/
theorem absorbs_binary_restrict (hR : IsCompatibleRelation M N R)
    (hU : Absorbs M U) (hW : Absorbs N W)
    (hne : {r : R | r.val.1 ∈ U ∧ r.val.2 ∈ W}.Nonempty) :
    Absorbs hR.algebra {r : R | r.val.1 ∈ U ∧ r.val.2 ∈ W} := by
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hf : (f ⁻¹' U).Nonempty := hne.mono fun _ h => h.1
  have hg : (g ⁻¹' W).Nonempty := hne.mono fun _ h => h.2
  exact (hU.comap f hf).inter (hW.comap g hg) hne

theorem Absorbs.projection {C : I → Type u} {M : ∀ i, Algebra S (C i)}
    {R : Set (∀ i, C i)} (hR : IsSubuniverse (Algebra.pi M) R) {U : Set R}
    (hU : Absorbs hR.algebra U) (i : I) :
    let f := (Hom.piProj M i).comp hR.inclusion
    Absorbs f.rangeAlgebra (f.toRange '' U) :=
  hU.map_toRange ((Hom.piProj M i).comp hR.inclusion)

end TopicsUA.CSP
