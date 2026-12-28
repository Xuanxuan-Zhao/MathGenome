import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.BackForth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DirectLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SmallSat

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w z t i
namespace JointFoundations.FND03
namespace SmallSat
variable {L : Language.{u,v}} {T : L.Theory}

lemma emptyGood (h : T.IsComplete) (M : Type w) (N : Type z)
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] :
    BF.Good L (∅ : Set (M × N)) := by
  intro n a b hab φ
  let g : Fin n → Empty := fun j => False.elim (hab j)
  have e := elementarilyEquivalent_iff.mp (h.models_elementarily_equivalent M N) (φ.relabel g)
  rw [Sentence.Realize, Sentence.Realize, Formula.realize_relabel, Formula.realize_relabel] at e
  have : IsEmpty (Fin n) := ⟨fun j => (g j).elim⟩
  convert e using 2

lemma satSmall (h : T.IsComplete) (M : Theory.ModelType.{u,v,w} T)
    (c : #M = ℵ₀) (s : IsSaturated L M (ℵ₀ : Cardinal.{0})) (n : ℕ) : Countable (TypeSpace T n) := by
  have : Countable M := mk_le_aleph0_iff.mp c.le
  apply Function.Surjective.countable (f := T.typeOf (M := M) (α := Fin n))
  intro p
  obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  obtain ⟨R,b,hR,_,hb⟩ := BF.Good.many s a (emptyGood h P M) (by simp [BF.Below, aleph0_pos])
  refine ⟨b, SetLike.ext fun φ => ?_⟩
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  exact (hR a b hb _).symm

/-- Encode a named type by the joint type of the parameters and one more coordinate. -/
lemma namedCount (h : ∀ n, Countable (TypeSpace T n))
    (M : Theory.ModelType.{u,v,w} T) (A : Set M) (hA : A.Finite) :
    Countable (TypesOver L A 1) := by
  classical
  let := hA.fintype
  let e := Fintype.equivFin (A ⊕ Fin 1)
  have enc : ∀ p : TypesOver L A 1, ∃ q : TypeSpace T (Fintype.card (A ⊕ Fin 1)),
      ∀ φ : L[[A]].Formula (Fin 1), Formula.equivSentence φ ∈ p ↔
        Formula.equivSentence (Formula.relabel e (BoundedFormula.constantsVarsEquiv φ)) ∈ q := by
    intro p
    obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
    let := (L.lhomWithConstants A).reduct P
    have : P ⊨ T := by
      constructor
      intro σ hσ
      apply ((L.lhomWithConstants A).realize_onSentence P σ).mp
      apply Theory.realize_sentence_of_mem (namedTheory L A)
      exact ((L.lhomWithConstants A).realize_onSentence M σ).mpr (T.realize_sentence_of_mem hσ)
    let b := Sum.elim (fun i : A => (L.con i : P)) a
    refine ⟨T.typeOf (b ∘ e.symm), fun φ => ?_⟩
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
      Formula.realize_relabel, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact (namesToVariables (L := L) a default φ).symm
  choose f hf using enc
  have := h (Fintype.card (A ⊕ Fin 1))
  apply Function.Injective.countable (f := f)
  intro p q hpq
  refine SetLike.ext fun σ => ?_
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [hf, hf, hpq]

variable {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N]
  {P : Type i} [L.Structure P]

/-- Every one-type over a finite subset of the domain is realized along this embedding. -/
def Step (e : M ↪ₑ[L] N) : Prop :=
  ∀ (A : Set M), A.Finite → ∀ p : TypesOver L A 1, ∃ b : Fin 1 → N,
    ∀ φ : L[[A]].Formula (Fin 1), Formula.equivSentence φ ∈ p →
      Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
        (Sum.elim (fun x : A => e x.val) b)

omit [Nonempty M] in
lemma stepComp {e : M ↪ₑ[L] N} (h : Step e) (f : N ↪ₑ[L] P) : Step (f.comp e) := by
  intro A ha p
  obtain ⟨b,hb⟩ := h A ha p
  refine ⟨f ∘ b, fun φ hp => ?_⟩
  have g := (f.map_formula _ _).mpr (hb φ hp)
  rw [Sum.comp_elim] at g
  exact g

/-- Keep both the old model and the selected witnesses in a countable set for downward Löwenheim–Skolem. -/
lemma largeStep (h : ∀ A : Set M, A.Finite → Countable (TypesOver L A 1)) [Countable M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (D : Set N), D.Countable ∧ range e ⊆ D ∧
      ∀ (A : Set M), A.Finite → ∀ p : TypesOver L A 1, ∃ b : Fin 1 → N,
        range b ⊆ D ∧ ∀ φ : L[[A]].Formula (Fin 1), Formula.equivSentence φ ∈ p →
          Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
            (Sum.elim (fun x : A => e x.val) b) := by
  classical
  let I := Σ A : Finset M, TypesOver L (A : Set M) 1
  have : ∀ A : Finset M, Countable (TypesOver L (A : Set M) 1) := fun A => h _ A.finite_toSet
  have : Countable I := by unfold I; infer_instance
  let A : I → Set M := fun i => i.1
  let s := fun i : I => {φ : L[[A i]].Formula (Fin 1) | Formula.equivSentence φ ∈ i.2}
  have hs : ∀ i, IsPartialTypeOver L (A i) (s i) := by
    intro i
    apply i.2.isMaximal.1.mono
    apply union_subset i.2.subset
    rintro _ ⟨φ,hφ,rfl⟩
    exact hφ
  obtain ⟨N,S,ne,e,a,ha⟩ := realizeFamily L A (fun _ => Fin 1) s hs
  let D := range e ∪ range (fun x : I × Fin 1 => a x.1 x.2)
  refine ⟨N,S,ne,e,D,(countable_range _).union (countable_range _),subset_union_left,?_⟩
  intro B hB
  obtain ⟨F,rfl⟩ : ∃ F : Finset M, (F : Set M) = B := ⟨_,hB.coe_toFinset⟩
  intro p
  let j : I := ⟨F,p⟩
  refine ⟨a j, ?_, fun φ hp => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact Or.inr ⟨(j,x),rfl⟩
  · let := constantsOn.structure (fun x : A j => e x.val)
    exact (namesToVariables (L := L) (a j) default φ).mpr (ha j φ hp)

lemma nextModel (hL : L.card ≤ ℵ₀) (M : Theory.ModelType.{u,v,w} T)
    (c : #M = ℵ₀) (h : ∀ A : Set M, A.Finite → Countable (TypesOver L A 1)) :
    ∃ N : Theory.ModelType.{u,v,w} T, #N = ℵ₀ ∧ ∃ e : M ↪ₑ[L] N, Step e := by
  have : Countable M := mk_le_aleph0_iff.mp c.le
  have : Infinite M := aleph0_le_mk_iff.mp c.ge
  obtain ⟨N,S,ne,e,D,hD,he,hr⟩ := largeStep h
  have : Infinite N := Infinite.of_injective _ e.injective
  have : Countable D := hD.to_subtype
  obtain ⟨U,hu,hc⟩ := downwardExact D (ℵ₀ : Cardinal.{0}) le_rfl
    (by simpa using lift_le.{max u v w}.mpr hL)
    (by simp) (by simp)
  have cu : #U = ℵ₀ := by simpa using hc
  have : Countable U := mk_le_aleph0_iff.mp cu.le
  have : Infinite U := aleph0_le_mk_iff.mp cu.ge
  let f : M ↪ₑ[L] U := {
    toFun := fun x => ⟨e x,hu (he ⟨x,rfl⟩)⟩
    map_formula' := by
      intro n φ a
      rw [← U.subtype.map_formula]
      exact e.map_formula φ a }
  have hf : Step f := by
    intro A ha p
    obtain ⟨b,hb,hp⟩ := hr A ha p
    refine ⟨fun j => ⟨b j,hu (hb ⟨j,rfl⟩)⟩, fun φ hφ => ?_⟩
    rw [← U.subtype.map_formula, Sum.comp_elim]
    exact hp φ hφ
  have modU : U ⊨ T := (f.theory_model_iff T).mp inferInstance
  let E := equivShrink.{w} U
  let Q := Theory.ModelType.equivInduced (M := modU.bundled) E
  let g : U ≃[L] Q := E.inducedStructureEquiv
  have : Countable Q := g.surjective.countable
  have : Infinite Q := Infinite.of_injective _ g.injective
  exact ⟨Q,mk_eq_aleph0 _,_,stepComp hf g.toElementaryEmbedding⟩

section Chain
variable (G : ℕ → Type w) [∀ n, L.Structure (G n)]
  (d : ∀ n, G n ↪ₑ[L] G (n+1))

def along (i j : ℕ) (h : i ≤ j) : G i ↪ₑ[L] G j :=
  Nat.leRec (motive := fun j _ => G i ↪ₑ[L] G j) (ElementaryEmbedding.refl L _)
    (fun k _ f => (d k).comp f) h

lemma along_self (i : ℕ) (x : G i) : along G d i i le_rfl x = x := by
  rw [along, Nat.leRec_self]; rfl

lemma along_succ {i j : ℕ} (h : i ≤ j) (x : G i) :
    along G d i (j+1) (Nat.le_succ_of_le h) x = d j (along G d i j h x) := by
  unfold along
  rw [Nat.leRec_succ _ _ h]; rfl

lemma directed : DirectedSystem G (fun i j h => (along G d i j h).toEmbedding) := by
  constructor
  · exact fun {_} x => along_self G d _ x
  · intro k j i hij hjk x
    simp only [ElementaryEmbedding.coe_toEmbedding]
    induction k, hjk using Nat.le_induction with
    | base => rw [along_self]
    | succ k hk ih => rw [along_succ G d hk, along_succ G d (hij.trans hk), ih]
end Chain

omit [Nonempty M] in
/-- Pull names back to the stage, then relabel formulas using a section of the map on names. -/
lemma realizeAt [Nonempty N] {e : M ↪ₑ[L] N} (step : Step e)
    (A : Set N) (ha : A.Finite) (he : A ⊆ range e) (p : TypesOver L A 1) :
    ∃ b : Fin 1 → N, (namedTheory L A).typeOf b = p := by
  classical
  obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let := (L.lhomWithConstants A).reduct P
  let B := e ⁻¹' A
  let r : B → A := fun x => ⟨e x.val,x.property⟩
  have sur : Function.Surjective r := by
    intro x
    obtain ⟨y,hy⟩ := he x.property
    exact ⟨⟨y,show e y ∈ A from hy.symm ▸ x.property⟩,Subtype.ext hy⟩
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let c : B → P := fun x => (L.con (r x) : P)
  have H := BF.named (L := L) (M := P) (A := A)
  let := constantsOn.structure c
  have : P ⊨ namedTheory L B := by
    constructor
    intro σ hσ
    apply (Formula.realize_equivSentence_symm_con P σ).mp
    apply (H.all c (fun x => e x.val) (fun x => ⟨r x,rfl⟩) _).mpr
    exact (e.map_formula _ (Subtype.val : B → M)).mpr
      ((Formula.realize_equivSentence_symm_con M σ).mpr hσ)
  obtain ⟨b,hb⟩ := step B (ha.preimage e.injective.injOn) ((namedTheory L B).typeOf a)
  have sub : ∀ σ, σ ∈ (namedTheory L A).typeOf a → σ ∈ (namedTheory L A).typeOf b := by
    intro σ
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
    intro hp
    let ψ : L.Formula (B ⊕ Fin 1) :=
      Formula.relabel (Sum.map s id) (BoundedFormula.constantsVarsEquiv φ)
    let θ : L[[B]].Formula (Fin 1) := BoundedFormula.constantsVarsEquiv.symm ψ
    have ht : θ.Realize a := by
      apply (variablesToNames (L := L) a default ψ).mpr
      change ψ.Realize (Sum.elim c a)
      unfold ψ
      rw [Formula.realize_relabel, show Sum.elim c a ∘ Sum.map s (id : Fin 1 → Fin 1) =
          Sum.elim (fun x : A => (L.con x : P)) a from by
            funext j
            cases j with
            | inl x => change (L.con (r (s x)) : P) = _; rw [hs x]; rfl
            | inr => rfl]
      exact (namesToVariables (L := L) a default φ).mpr hp
    have hh := hb θ (Theory.CompleteType.formula_mem_typeOf.mpr ht)
    unfold θ at hh
    rw [Equiv.apply_symm_apply] at hh
    unfold ψ at hh
    rw [Formula.realize_relabel, show Sum.elim (fun x : B => e x.val) b ∘
        Sum.map s (id : Fin 1 → Fin 1) = Sum.elim (Subtype.val : A → N) b from by
          funext j
          cases j with
          | inl x => exact congrArg Subtype.val (hs x)
          | inr => rfl] at hh
    exact (namesToVariables (L := L) b default φ).mp hh
  refine ⟨b, SetLike.ext fun σ => ⟨fun h => ?_,sub σ⟩⟩
  by_contra hn
  exact (Theory.CompleteType.not_mem_iff _ σ).mp
    (sub _ ((Theory.CompleteType.not_mem_iff _ σ).mpr hn)) h

lemma chainLimit (G : ℕ → Type w) [∀ n, L.Structure (G n)] [∀ n, Nonempty (G n)]
    [∀ n, G n ⊨ T] (c : ∀ n, #(G n) = ℵ₀) (d : ∀ n, G n ↪ₑ[L] G (n+1))
    (hd : ∀ n, Step (d n)) :
    ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated L M (ℵ₀ : Cardinal.{0}) := by
  let f := along G d
  let g := fun i j h => (f i j h).toEmbedding
  have : DirectedSystem G (fun i j h => g i j h) := directed G d
  let D := Language.DirectLimit G g
  obtain ⟨ne,emb⟩ := directLimitElementary G f
  choose e he using emb
  have compat : ∀ i j (h : i ≤ j) (x : G i), e j (f i j h x) = e i x := by
    intro i j h x
    rw [he, he]
    exact Language.DirectLimit.of_f (f := g)
  have cover : ∀ y : D, ∃ i x, e i x = y := by
    intro y
    obtain ⟨i,x,rfl⟩ := Language.DirectLimit.exists_of y
    exact ⟨i,x,he i x⟩
  have : ∀ n, Countable (G n) := fun n => mk_le_aleph0_iff.mp (c n).le
  have : Countable D := by
    apply Function.Surjective.countable (f := fun a : Σ i, G i => e a.1 a.2)
    intro y
    obtain ⟨i,x,rfl⟩ := cover y
    exact ⟨⟨i,x⟩,rfl⟩
  have : Infinite (G 0) := aleph0_le_mk_iff.mp (c 0).ge
  have : Infinite D := Infinite.of_injective _ (e 0).injective
  have m : D ⊨ T := ((e 0).theory_model_iff T).mp inferInstance
  refine ⟨m.bundled,mk_eq_aleph0 D,le_rfl,?_⟩
  intro A ha p
  have fa : Finite A := mk_lt_aleph0_iff.mp (by simpa using ha)
  choose k x hx using fun a : A => cover a.val
  obtain ⟨n,hn⟩ := Finite.bddAbove_range k
  have sub : A ⊆ range (e n) := by
    intro y hy
    let a : A := ⟨y,hy⟩
    exact ⟨f _ n (hn (mem_range_self a)) (x a), (compat _ _ _ _).trans (hx a)⟩
  have eq : (e (n+1)).comp (d n) = e n := by
    ext y
    have h := compat n (n+1) (Nat.le_succ n) y
    unfold f at h
    rw [along_succ G d (le_refl n), along_self] at h
    exact h
  have st := stepComp (hd n) (e (n+1))
  rw [eq] at st
  exact realizeAt st A (finite_coe_iff.mp fa) sub p

lemma build (hL : L.card ≤ ℵ₀) (hi : ∃ M : Theory.ModelType.{u,v,t} T, Infinite M)
    (h : ∀ (M : Theory.ModelType.{u,v,w} T) (A : Set M), A.Finite → Countable (TypesOver L A 1)) :
    ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated L M (ℵ₀ : Cardinal.{0}) := by
  obtain ⟨M,c⟩ := modelExact T hi (ℵ₀ : Cardinal.{w}) le_rfl (by simpa using lift_le.{w}.mpr hL)
  let C := {Q : Theory.ModelType.{u,v,w} T // #Q = ℵ₀}
  have next : ∀ X : C, ∃ Y : C, ∃ e : X.val ↪ₑ[L] Y.val, Step e := by
    intro X
    obtain ⟨Y,cy,hy⟩ := nextModel hL X.val X.property (h X.val)
    exact ⟨⟨Y,cy⟩,hy⟩
  choose F d hd using next
  let X : ℕ → C := Nat.rec ⟨M,c⟩ (fun _ => F)
  exact chainLimit (T := T) (fun n => (X n).val) (fun n => (X n).property)
    (fun n => d (X n)) (fun n => hd (X n))
end SmallSat
open SmallSat

theorem smallSat :
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsComplete → L.card ≤ ℵ₀ →
    (∃ M : Theory.ModelType.{u,v,t} T, Infinite M) →
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∀ (M : Theory.ModelType.{u,v,w} T) (A : Set M), A.Finite → Countable (TypesOver L A 1)) ∧
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated L M (ℵ₀ : Cardinal.{0})) ∧
    (∀ (M : Theory.ModelType.{u,v,w} T) (N : Theory.ModelType.{u,v,z} T),
      #M = ℵ₀ → #N = ℵ₀ → IsSaturated L M (ℵ₀ : Cardinal.{0}) → IsSaturated L N (ℵ₀ : Cardinal.{0}) →
      Nonempty (M ≃[L] N)) := by
  intro L T h hL hi
  have back : (∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated L M (ℵ₀ : Cardinal.{0})) →
      ∀ n, Countable (TypeSpace T n) := by
    rintro ⟨M,c,s⟩
    exact satSmall h M c s
  refine ⟨⟨fun a => namedCount a, fun b => back (build hL hi b)⟩,
    ⟨fun a => build hL hi (namedCount a), back⟩, ?_⟩
  intro M N cm cn sm sn
  let f : (∅ : Set M) → N := fun x => False.elim x.property
  have hf : IsPartialElementary L ∅ f := by
    intro n a φ
    exact emptyGood h M N _ _ (fun j => False.elim (a j).property) φ
  obtain ⟨e,_⟩ := IsPartialElementary.extendEquiv sm sn (by simp [cm]) (by simp [cn])
    hf (by simp [aleph0_pos])
  exact ⟨e⟩
end JointFoundations.FND03
