import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteArity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TT
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}

private theorem basicWitness {A : Set M} {φ : L[[A]].Formula (Fin n)}
    (h : (typeBasic (namedTheory L A) φ).Nonempty) :
    ∃ a : Fin n → M, φ.Realize a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨P,a,rfl⟩ := (namedTheory L A).exists_modelType_is_realized_in p
  have ha := (typeOf_mem_typeBasic _ a φ).mp hp
  let := constantsOn.structure a
  have hc : M ⊨ φ.exClosure :=
    (realize_iff_of_model_completeTheory M P _).mp
      (Formula.realize_exClosure_of_realize_equivSentence
        ((Formula.realize_equivSentence P φ).mpr ha))
  obtain ⟨b,hb⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hc
  let := constantsOn.structure b
  exact ⟨b,(Formula.realize_equivSentence M φ).mp hb⟩

private theorem basicMono {A : Set M} {φ ψ : L[[A]].Formula (Fin n)}
    (h : ∀ a : Fin n → M, φ.Realize a → ψ.Realize a) :
    typeBasic (namedTheory L A) φ ⊆ typeBasic (namedTheory L A) ψ := by
  intro p hp
  by_contra hn
  have he := typeBasic_boolean (namedTheory L A) ψ ψ
  have hw : (typeBasic (namedTheory L A) (φ ⊓ ψ.not)).Nonempty := by
    rw [(typeBasic_boolean _ _ _).1, he.2.1]
    exact ⟨p,hp,hn⟩
  obtain ⟨a,ha⟩ := basicWitness hw
  rw [Formula.realize_inf, Formula.realize_not] at ha
  exact ha.2 (h a ha.1)


theorem treeBranches {X : List Bool → Set (Fin n → M)} (ht : IsDefinableBinaryTree L X) :
    ∃ (A : Set M) (φ : List Bool → L[[A]].Formula (Fin n))
      (p : (ℕ → Bool) ↪ TypesOver L A n), A.Countable ∧
      (∀ s, X s = Set.ofPred (φ s).Realize) ∧
      ∀ b k, p b ∈ typeBasic (namedTheory L A) (φ (List.ofFn fun i : Fin k => b i.val)) := by
  classical
  choose D hD using fun s => Set.definable_iff_finitely_definable.mp (ht s).2.1
  let A : Set M := ⋃ s, (D s : Set M)
  have hA : A.Countable := Set.countable_iUnion fun s => (D s).countable_toSet
  have hd (s) : A.Definable L (X s) := (hD s).2.mono (subset_iUnion (fun t => (D t : Set M)) s)
  unfold Set.Definable at hd
  choose φ hφ using hd
  let U := fun s => typeBasic (namedTheory L A) (φ s)
  have hm (s) (a : Fin n → M) : a ∈ X s ↔ (φ s).Realize a := by rw [hφ]; rfl
  have sub (s) (i : Bool) : U (s ++ [i]) ⊆ U s := by
    apply basicMono
    intro a ha
    have hx := (hm _ a).mpr ha
    apply (hm s a).mp
    cases i
    · exact (ht s).2.2.1 hx
    · exact (ht s).2.2.2.1 hx
  have sep (s) : Disjoint (U (s ++ [false])) (U (s ++ [true])) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hw : (typeBasic (namedTheory L A)
        (φ (s ++ [false]) ⊓ φ (s ++ [true]))).Nonempty := by
      rw [(typeBasic_boolean _ _ _).1]
      exact ⟨p,hp,hq⟩
    obtain ⟨a,ha⟩ := basicWitness hw
    rw [Formula.realize_inf] at ha
    exact Set.disjoint_left.mp (ht s).2.2.2.2 ((hm _ a).mpr ha.1) ((hm _ a).mpr ha.2)
  let node (b : ℕ → Bool) (k : ℕ) := List.ofFn fun i : Fin k => b i.val
  have step (b k) : node b (k+1) = node b k ++ [b k] := by
    unfold node
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have ex (b) : ∃ p, ∀ k, p ∈ U (node b k) := by
    have cl (k) : IsClosed (U (node b k)) := (typeBasic_clopen _ _).isClosed
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => U (node b k)) (fun k => by rw [step]; exact sub _ _) (fun k => by
        obtain ⟨a,ha⟩ := (ht (node b k)).1
        exact ⟨(namedTheory L A).typeOf a, (typeOf_mem_typeBasic _ _ _).mpr ((hm _ a).mp ha)⟩)
      (cl 0).isCompact cl
    exact ⟨p,mem_iInter.mp hp⟩
  choose p hp using ex
  refine ⟨A,φ,⟨p,?_⟩,hA,hφ,hp⟩
  intro b c he
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq : node b k = node c k := congrArg List.ofFn (funext fun i : Fin k => ih i.val i.isLt)
    have hb := hp b (k+1)
    have hc := hp c (k+1)
    rw [step,eq,he] at hb
    rw [step] at hc
    cases eb : b k <;> cases ec : c k <;> try rfl
    · rw [eb] at hb
      rw [ec] at hc
      exact False.elim (Set.disjoint_left.mp (sep _) hb hc)
    · rw [eb] at hb
      rw [ec] at hc
      exact False.elim (Set.disjoint_left.mp (sep _) hc hb)

omit [L.Structure M] [Nonempty M] in
private theorem formulaBound {κ : Cardinal.{max u v w}} (hl : lift.{w} (tau L) ≤ κ)
    {B : Set M} (hb : lift.{max u v} (#B) ≤ κ) (n : ℕ) :
    #(L[[B]].Formula (Fin n)) ≤ κ := by
  unfold tau at hl
  rw [lift_max,lift_aleph0,max_le_iff] at hl
  have add {a b : Cardinal.{max u v w}} (ha : a ≤ κ) (hb : b ≤ κ) : a+b ≤ κ :=
    (add_le_add ha hb).trans (Cardinal.add_eq_self hl.2).le
  have h := BoundedFormula.card_le (L := L[[B]]) (α := Fin n)
  simp only [lift_uzero, card_withConstants, mk_fin, lift_natCast] at h
  exact (mk_le_of_injective (f := fun φ : L[[B]].Formula (Fin n) =>
    (⟨0,φ⟩ : Σ m, L[[B]].BoundedFormula (Fin n) m))
    (fun _ _ he => eq_of_heq (Sigma.mk.inj he).2)).trans
    (h.trans (max_le hl.2 (add ((natCast_lt_aleph0 (n := n)).le.trans hl.2)
      (add hl.1 hb))))

private theorem outsideSmall {α : Type w} {κ : Cardinal.{w}} {s t : Set α}
    (hs : κ < #s) (ht : #t ≤ κ) : ∃ a ∈ s, a ∉ t := by
  by_contra! h
  exact hs.not_ge ((mk_le_mk_of_subset h).trans ht)

private theorem wideSplit {T : L.Theory} {κ : Cardinal.{max u v}} (hk : ℵ₀ ≤ κ)
    (hf : #(L.Formula (Fin n)) ≤ κ)
    (φ : L.Formula (Fin n)) (hφ : κ < #(typeBasic T φ)) :
    ∃ ψ : L.Formula (Fin n), κ < #(typeBasic T (φ ⊓ ψ)) ∧
      κ < #(typeBasic T (φ ⊓ ψ.not)) := by
  let I := {ψ : L.Formula (Fin n) // #(typeBasic T ψ) ≤ κ}
  let S := ⋃ i : I, typeBasic T i.val
  have hS : #S ≤ κ := by
    refine (mk_iUnion_le (fun i : I => typeBasic T i.val)).trans
      ((mul_le_mul' ((mk_subtype_le _).trans hf) ?_).trans (Cardinal.mul_eq_self hk).le)
    exact ciSup_le' fun i => i.property
  have wide (p) (hp : p ∉ S) (ψ : L.Formula (Fin n)) (hm : p ∈ typeBasic T ψ) :
      κ < #(typeBasic T ψ) :=
    lt_of_not_ge fun h => hp (mem_iUnion.mpr ⟨⟨ψ,h⟩,hm⟩)
  obtain ⟨p,hp,hps⟩ := outsideSmall hφ hS
  have hsp : #↥(S ∪ {p}) ≤ κ := by
    refine (mk_union_le _ _).trans ((add_le_add hS ?_).trans (Cardinal.add_eq_self hk).le)
    simpa using one_lt_aleph0.le.trans hk
  obtain ⟨q,hq,hqs⟩ := outsideSmall hφ hsp
  obtain ⟨ψ,h1,h2,_⟩ := typeBasic_separates p q (fun h => hqs (Or.inr h.symm))
  refine ⟨ψ, wide p hps _ ?_, wide q (fun h => hqs (Or.inl h)) _ ?_⟩
  · rw [(typeBasic_boolean _ _ _).1]
    exact ⟨hp,h1⟩
  · rw [(typeBasic_boolean _ _ _).1]
    exact ⟨hq,h2⟩

theorem typesBoundOfTT (ht : IsTotallyTranscendental L M)
    {κ : Cardinal.{max u v w}} (hl : lift.{w} (tau L) ≤ κ)
    (B : Set M) (hb : lift.{max u v} (#B) ≤ κ) (m : ℕ) :
    #(TypesOver L B m) ≤ κ := by
  classical
  by_contra! h
  have hk : ℵ₀ ≤ κ := by
    apply le_trans _ hl
    simpa using lift_le.{w}.mpr (show ℵ₀ ≤ tau L from le_max_right _ _)
  let T := namedTheory L B
  let W := {φ : L[[B]].Formula (Fin m) // κ < #(typeBasic T φ)}
  have root : κ < #(typeBasic T (⊤ : L[[B]].Formula (Fin m))) := by
    rw [(typeBasic_boolean T (⊤ : L[[B]].Formula (Fin m)) ⊤).2.2.2.1, mk_univ]
    exact h
  choose ψ hψ using fun x : W => wideSplit hk (formulaBound hl hb m) x.val x.property
  let child (x : W) : Bool → W
    | false => ⟨x.val ⊓ ψ x, (hψ x).1⟩
    | true => ⟨x.val ⊓ (ψ x).not, (hψ x).2⟩
  let f (s : List Bool) := s.foldl child (⟨⊤,root⟩ : W)
  let X (s : List Bool) := Set.ofPred (fun a : Fin m → M => (f s).val.Realize a)
  apply ht m X
  intro s
  have ne : (typeBasic T (f s).val).Nonempty := by
    exact mk_set_ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt (f s).property))
  have hd : B.Definable L (X s) := ⟨(f s).val,rfl⟩
  refine ⟨basicWitness ne,hd.mono (subset_univ _),?_,?_,?_⟩
  · intro a ha
    simp only [X,mem_ofPred_eq,f,List.foldl_append,List.foldl_cons,List.foldl_nil,
      child,Formula.realize_inf] at ha
    exact ha.1
  · intro a ha
    simp only [X,mem_ofPred_eq,f,List.foldl_append,List.foldl_cons,List.foldl_nil,
      child,Formula.realize_inf] at ha
    exact ha.1
  · apply Set.disjoint_left.mpr
    intro a ha hb'
    simp only [X,mem_ofPred_eq,f,List.foldl_append,List.foldl_cons,List.foldl_nil,
      child,Formula.realize_inf,Formula.realize_not] at ha hb'
    exact hb'.2 ha.2

theorem ttIffOmegaStable {T : L.Theory} (hT : CompleteWithInfiniteModel T)
    (hl : L.card ≤ ℵ₀) :
    (∀ M : Theory.ModelType.{u,v,max u v} T, IsTotallyTranscendental L M) ↔
      OmegaStable T := by
  have ht : tau L ≤ ℵ₀ := max_le hl le_rfl
  constructor
  · intro h
    refine ⟨lift_le.mpr ht, fun N A ha => ?_⟩
    apply typesBoundOfTT (h N) (lift_le.mpr ht) A _ 1
    simpa using ha
  · intro h N m X hX
    obtain ⟨A,_,p,hA,_⟩ := treeBranches hX
    have ha : #A ≤ ℵ₀ := mk_le_aleph0_iff.mpr hA.to_subtype
    have hb := StabilityCardinal.finiteArity hT h N A (by simpa using ha) m
    rw [lift_aleph0] at hb
    have := mk_le_aleph0_iff.mp hb
    have hd : #(ℕ → Bool) ≤ ℵ₀ := mk_le_aleph0_iff.mpr p.injective.countable
    simp only [mk_arrow,mk_bool,mk_nat,lift_id] at hd
    exact (cantor ℵ₀).not_ge hd

/-- A tree in any universe already occurs in a model in the language universe.
Take the Skolem hull of its parameters and one witness at each node. -/
theorem smallTreeModel {T : L.Theory} [M ⊨ T] {X : List Bool → Set (Fin n → M)}
    (h : IsDefinableBinaryTree L X) :
    ∃ (N : Theory.ModelType.{u,v,max u v} T) (Y : List Bool → Set (Fin n → N)),
      IsDefinableBinaryTree L Y := by
  classical
  obtain ⟨A,φ,_,ha,hφ,_⟩ := treeBranches h
  choose a ha' using fun s => (h s).1
  let D := A ∪ ⋃ s, range (a s)
  have hd : D.Countable := ha.union (Set.countable_iUnion fun s => countable_range _)
  have : Countable D := hd.to_subtype
  let S := (Substructure.closure (L.sum L.skolem₁) D).elementarySkolem₁Reduct
  have hs : D ⊆ S := Substructure.subset_closure
  have : Small.{max u v} S := by
    unfold S
    rw [Substructure.coeSort_elementarySkolem₁Reduct]
    infer_instance
  let N := (equivShrink S).bundledInduced L
  let e : N ↪ₑ[L] M := S.subtype.comp (Equiv.bundledInducedEquiv L _).symm.toElementaryEmbedding
  have he (x) (hx : x ∈ D) : ∃ y : N, e y = x := by
    refine ⟨(Equiv.bundledInducedEquiv L (equivShrink S)) ⟨x,hs hx⟩,?_⟩
    change S.subtype ((Equiv.bundledInducedEquiv L (equivShrink S)).symm
      ((Equiv.bundledInducedEquiv L (equivShrink S)) ⟨x,hs hx⟩)) = x
    rw [FirstOrder.Language.Equiv.symm_apply_apply]
    rfl
  have : Nonempty N := Nonempty.map (equivShrink S) (inferInstance : Nonempty S)
  have : N ⊨ T := (e.theory_model_iff T).mpr inferInstance
  let Y (s) := {b : Fin n → N | e ∘ b ∈ X s}
  refine ⟨Theory.ModelType.of T N,Y,fun s => ⟨?_,?_,fun _ hx => (h s).2.2.1 hx,
    fun _ hx => (h s).2.2.2.1 hx,Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (h s).2.2.2.2 hx hy⟩⟩
  · choose b hb using fun i => he (a s i) (Or.inr (mem_iUnion.mpr ⟨s, i,rfl⟩))
    exact ⟨b,show e ∘ b ∈ X s by rw [show e ∘ b = a s from funext hb]; exact ha' s⟩
  · choose g hg using fun x : A => he x.val (Or.inl x.property)
    have hd' : A.Definable L (X s) := ⟨φ s,hφ s⟩
    obtain ⟨ψ,hψ⟩ := Set.definable_iff_exists_formula_sum.mp hd'
    change (univ : Set N).Definable L (Y s)
    apply Set.definable_iff_exists_formula_sum.mpr
    let r : A ⊕ Fin n → (univ : Set N) ⊕ Fin n :=
      Sum.map (fun x => ⟨g x,mem_univ _⟩) id
    refine ⟨ψ.relabel r,?_⟩
    ext b
    change e ∘ b ∈ X s ↔ (ψ.relabel r).Realize (Sum.elim Subtype.val b)
    rw [hψ, mem_ofPred, Formula.realize_relabel, ← e.map_formula]
    have eq : e ∘ (Sum.elim Subtype.val b ∘ r) = Sum.elim Subtype.val (e ∘ b) := by
      funext i
      cases i with
      | inl x => exact hg x
      | inr i => rfl
    rw [eq]

theorem OmegaStable.totallyTranscendental {T : L.Theory} (h : OmegaStable T)
    (hT : CompleteWithInfiniteModel T) (P : Type w) [L.Structure P] [Nonempty P] [P ⊨ T] :
    IsTotallyTranscendental L P := by
  intro m X ht
  obtain ⟨N,Y,hY⟩ := smallTreeModel (T := T) ht
  have hl : L.card ≤ ℵ₀ := (le_max_left _ _).trans (lift_le.mp h.1)
  exact (ttIffOmegaStable hT hl).mpr h N m Y hY

end JointFoundations.FND03
