import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Avoid
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TypeSpace
import Mathlib.Topology.Baire.Lemmas

open FirstOrder FirstOrder.Language Theory
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {β : Type} [DecidableEq β] {n : ℕ}
  {M : Type w} [L.Structure M] [Nonempty M]

private def route (φ : L.Formula (ℕ ⊕ β)) (i : φ.freeVarFinset) :
    β ⊕ φ.freeVarFinset :=
  match i.val with
  | .inl _ => .inr i
  | .inr j => .inl j

private noncomputable def projectNames (φ : L.Formula (ℕ ⊕ β)) : L.Formula β :=
  Formula.iExs φ.freeVarFinset (φ.restrictFreeVar (route φ))

private theorem projectNames_iff (φ : L.Formula (ℕ ⊕ β)) (a : β → M) :
    (projectNames φ).Realize a ↔ ∃ b : ℕ → M, φ.Realize (Sum.elim b a) := by
  rw [projectNames, Formula.realize_iExs]
  constructor
  · rintro ⟨c, hc⟩
    let b := fun i : ℕ => if h : Sum.inl i ∈ φ.freeVarFinset then c ⟨_,h⟩
      else Classical.choice (inferInstance : Nonempty M)
    refine ⟨b, (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := route φ)
      (v := Sum.elim a c) (Sum.elim b a) ?_).mp hc⟩
    rintro ⟨i, hi⟩
    cases i <;> simp [route, b, hi]
  · rintro ⟨b, hb⟩
    let c := fun i : φ.freeVarFinset => Sum.elim b a i.val
    refine ⟨c, (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := route φ)
      (v := Sum.elim a c) (Sum.elim b a) ?_).mpr hb⟩
    rintro ⟨i, hi⟩
    cases i <;> rfl

private noncomputable def graphCondition (σ : L[[ℕ]].Sentence)
    (t : Fin n → L[[ℕ]].Term Empty) : L[[ℕ]].Formula (Fin n) :=
  Formula.relabel Empty.elim σ ⊓ Formula.iInf fun i =>
    (Term.var i).equal ((t i).relabel Empty.elim)

omit [Nonempty M] in
private theorem graph_iff (σ : L[[ℕ]].Sentence) (t : Fin n → L[[ℕ]].Term Empty)
    (a : Fin n → M) (b : ℕ → M) :
    Formula.Realize (BoundedFormula.constantsVarsEquiv (graphCondition σ t) : L.Formula (ℕ ⊕ Fin n))
      (Sum.elim b a) ↔
    let _ := constantsOn.structure b
    M ⊨ σ ∧ ∀ i, a i = (t i).realize (default : Empty → M) := by
  let _ := constantsOn.structure b
  refine (BoundedFormula.realize_constantsVarsEquiv (φ := graphCondition σ t) (v := a)
    (xs := default)).trans ?_
  change (graphCondition σ t).Realize a ↔ _
  simp only [graphCondition, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Term.realize_relabel]
  have e : a ∘ (Empty.elim : Empty → Fin n) = default := funext fun i => nomatch i
  rw [e]
  rfl

omit [Nonempty M] in
theorem realize_atTerms [L[[ℕ]].Structure M] [(L.lhomWithConstants ℕ).IsExpansionOn M]
    (η : TupleFormula L n) (t : Fin n → L[[ℕ]].Term Empty) :
    M ⊨ atTerms η t ↔ η.Realize fun i => (t i).realize (default : Empty → M) :=
  BoundedFormula.realize_subst.trans ((L.lhomWithConstants ℕ).realize_onFormula η (v := fun i => (t i).realize (default : Empty → M)))

private theorem avoidOne (T : L.Theory) (S : Set (TypeSpace T n)) (hS : IsNowhereDense S)
    (σ : L[[ℕ]].Sentence) (p : T.CompleteType ℕ) (hp : σ ∈ p)
    (t : Fin n → L[[ℕ]].Term Empty) :
    ∃ η : TupleFormula L n, (typeBasic T η).Nonempty ∧ Disjoint (typeBasic T η) S ∧
      ∃ q : T.CompleteType ℕ, σ ∈ q ∧ atTerms η t ∈ q := by
  let χ := projectNames (L := L) (β := Fin n) (BoundedFormula.constantsVarsEquiv (graphCondition σ t))
  have hn : (typeBasic T χ).Nonempty := by
    obtain ⟨N, b, rfl⟩ := T.exists_modelType_is_realized_in p
    let _ := constantsOn.structure b
    let a := fun i => (t i).realize (default : Empty → N)
    exact ⟨T.typeOf a, (typeOf_mem_typeBasic T a χ).2
      ((projectNames_iff _ a).2 ⟨b, (graph_iff σ t a b).2 ⟨hp, fun _ => rfl⟩⟩)⟩
  have hd : Dense (closure S)ᶜ := interior_eq_empty_iff_dense_compl.mp hS
  obtain ⟨x, hx⟩ := hd.inter_open_nonempty _ (typeBasic_clopen T χ).isOpen hn
  obtain ⟨_, ⟨η, rfl⟩, hη, hs⟩ := (typeBasic_basis T n).exists_subset_of_mem_open hx
    ((typeBasic_clopen T χ).isOpen.inter isClosed_closure.isOpen_compl)
  refine ⟨η, ⟨x,hη⟩, Set.disjoint_left.mpr (fun _ h h' => (hs h).2 (subset_closure h')), ?_⟩
  obtain ⟨N, a, rfl⟩ := T.exists_modelType_is_realized_in x
  obtain ⟨b, hb⟩ := (projectNames_iff _ a).1 ((typeOf_mem_typeBasic T a χ).1 (hs hη).1)
  obtain ⟨hσ, he⟩ := (graph_iff σ t a b).1 hb
  let _ := constantsOn.structure b
  refine ⟨T.typeOf b, hσ, (realize_atTerms (M := N) η t).2 ?_⟩
  rw [← funext he]
  exact (typeOf_mem_typeBasic T a η).1 hη

theorem finiteAvoidance :
  ∀ {L : Language.{u,v}} (T : L.Theory) {n : ℕ} (S : Set (TypeSpace T n)),
    IsNowhereDense S → ∀ (Δ : Finset L[[ℕ]].Sentence),
    ((L.lhomWithConstants ℕ).onTheory T ∪ (Δ : L[[ℕ]].Theory)).IsSatisfiable →
    ∀ t : Fin n → L[[ℕ]].Term Empty, ∃ η : TupleFormula L n,
      (typeBasic T η).Nonempty ∧ Disjoint (typeBasic T η) S ∧
      (insert (atTerms η t) ((L.lhomWithConstants ℕ).onTheory T ∪
        (Δ : L[[ℕ]].Theory))).IsSatisfiable := by
  intro L T n S hS Δ hΔ t
  obtain ⟨N⟩ := hΔ
  have h := model_iff_subset_completeTheory.mp N.is_model
  let p : T.CompleteType ℕ := ⟨_, Set.Subset.trans Set.subset_union_left h,
    completeTheory.isMaximal _ N⟩
  obtain ⟨η, hn, hd, q, hq, ht⟩ := avoidOne T S hS _ p
    ((Theory.CompleteType.toList_foldr_inf_mem (t := Δ)).2
      (Set.Subset.trans Set.subset_union_right h)) t
  exact ⟨η, hn, hd, q.isMaximal.1.mono (Set.insert_subset_iff.mpr
    ⟨ht, Set.union_subset q.subset (Theory.CompleteType.toList_foldr_inf_mem.mp hq)⟩)⟩

private def supportNames {m : ℕ} (p : L[[ℕ]].BoundedFormula Empty m) : Finset ℕ :=
  (BoundedFormula.constantsVarsEquiv p).freeVarFinset.image (Sum.elim id Empty.elim)

private theorem update_iff {m : ℕ} (p : L[[ℕ]].BoundedFormula Empty m)
    (b : ℕ → M) (j : ℕ) (hj : j ∉ supportNames p) (d : M) (xs : Fin m → M) :
    (letI := constantsOn.structure b
     p.Realize (default : Empty → M) xs) ↔
    (letI := constantsOn.structure (Function.update b j d)
     p.Realize (default : Empty → M) xs) := by
  have e (v : ℕ → M) :
      (BoundedFormula.constantsVarsEquiv p).Realize (Sum.elim v default) xs ↔
      (letI := constantsOn.structure v
       p.Realize (default : Empty → M) xs) := by
    let _ := constantsOn.structure v
    exact BoundedFormula.realize_constantsVarsEquiv (φ := p) (v := default) (xs := xs)
  refine (e b).symm.trans (Iff.trans ?_ (e _))
  apply formulaLocal
  rintro (i | i) hi
  · have hij : i ≠ j := by
      rintro rfl
      exact hj (Finset.mem_image.mpr ⟨Sum.inl i, hi, rfl⟩)
    simp [hij]
  · cases i

private theorem witnessOne (T : L.Theory) (p : L[[ℕ]].BoundedFormula Empty 1)
    (σ : L[[ℕ]].Sentence) (q : T.CompleteType ℕ) (hq : σ ∈ q) :
    ∃ r : T.CompleteType ℕ, σ ∈ r ∧ ∃ c, Hilbert.witnessAxiom p c ∈ r := by
  obtain ⟨N,b,rfl⟩ := T.exists_modelType_is_realized_in q
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (supportNames σ ∪ supportNames p)
  simp only [Finset.mem_union, not_or] at hj
  let _ := constantsOn.structure b
  have hw : ∃ d : N, (∃ x : N, p.Realize default (Fin.snoc default x)) →
      p.Realize default (Fin.snoc default d) := by
    by_cases h : ∃ x : N, p.Realize default (Fin.snoc default x)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨b j, fun e => (h e).elim⟩
  obtain ⟨d,hd⟩ := hw
  let b' := Function.update b j d
  let _ := constantsOn.structure b'
  refine ⟨T.typeOf b', (update_iff σ b j hj.1 d default).mp hq, L.con j, ?_⟩
  change N ⊨ Hilbert.witnessAxiom p (L.con j)
  rw [Hilbert.witnessAxiom, Sentence.realize_imp]
  intro hex
  obtain ⟨x,hx⟩ := BoundedFormula.realize_ex.mp hex
  have h := (update_iff p b j hj.2 d (Fin.snoc default d)).mp
    (hd ⟨x, (update_iff p b j hj.2 d _).mpr hx⟩)
  apply BoundedFormula.realize_subst.mpr
  apply (BoundedFormula.realize_toFormula p _).mpr
  have he : (fun _ : Empty ⊕ Fin 1 => (L.con j).term.realize (default : Empty → N)) =
      fun _ => d := by
    funext i
    rw [Term.realize_constants]
    exact Function.update_self j d b
  rw [he]
  convert h using 1
  · funext i
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    rw [hi, Fin.snoc_last]
    rfl

private theorem cover {X : Type*} [TopologicalSpace X] {Q : Set X} (h : IsMeagre Q) :
    ∃ S : ℕ → Set X, (∀ k, IsNowhereDense (S k)) ∧ Q ⊆ ⋃ k, S k := by
  obtain ⟨A,hA,hc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
  obtain ⟨S,e⟩ := (hc.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨S, fun k => ?_, hs.trans ?_⟩
  · have hk : S k ∈ insert ∅ A := e.symm ▸ (Set.mem_range_self k : S k ∈ Set.range S)
    rcases hk with h | h
    · rw [h]
      exact isNowhereDense_empty
    · exact hA _ h
  · rw [← Set.sUnion_range, ← e]
    exact Set.sUnion_mono (Set.subset_insert _ _)

private theorem meetRequests {ι : Type*} [Countable ι] (T : L.Theory)
    (R : ι → L[[ℕ]].Theory)
    (step : ∀ i (σ : L[[ℕ]].Sentence) (p : T.CompleteType ℕ), σ ∈ p →
      ∃ q : T.CompleteType ℕ, σ ∈ q ∧ ∃ τ ∈ R i, τ ∈ q) :
    Dense {p : T.CompleteType ℕ | ∀ i, ∃ τ ∈ R i, τ ∈ p} := by
  let U := fun i => ⋃ τ ∈ R i, T.typesWith τ
  have ho : ∀ i, IsOpen (U i) := fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => _root_.CompleteType.isOpen_typesWith _
  have hd : ∀ i, Dense (U i) := by
    intro i
    apply dense_iff_inter_open.mpr
    rintro V hV ⟨p,hp⟩
    obtain ⟨_,⟨σ,rfl⟩,hσ,hs⟩ :=
      _root_.CompleteType.isTopologicalBasis_range_typesWith.exists_subset_of_mem_open hp hV
    obtain ⟨q,hq,τ,hτ,h⟩ := step i σ p hσ
    exact ⟨q, hs hq, Set.mem_iUnion₂.mpr ⟨τ,hτ,h⟩⟩
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro p hp i
  obtain ⟨τ,ht,h⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hp i)
  exact ⟨τ,ht,h⟩

theorem avoidingExtension :
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsSatisfiable →
    ∀ Q : ∀ n, Set (TypeSpace T n), (∀ n, IsMeagre (Q n)) →
    ∃ S : ∀ n, ℕ → Set (TypeSpace T n), (∀ n k, IsNowhereDense (S n k)) ∧
      (∀ n, Q n ⊆ ⋃ k, S n k) ∧
      ∃ U : L[[ℕ]].Theory, (L.lhomWithConstants ℕ).onTheory T ⊆ U ∧
        U.IsMaximal ∧ Hilbert.Henkin U ∧
        ∀ n k (t : Fin n → L[[ℕ]].Term Empty), ∃ η : TupleFormula L n,
          Disjoint (typeBasic T η) (S n k) ∧ atTerms η t ∈ U := by
  intro L hL T hT Q hQ
  choose S hS hc using fun n => cover (hQ n)
  refine ⟨S,hS,hc,?_⟩
  let W := L[[ℕ]].BoundedFormula Empty 1
  have : Countable W := Function.Injective.countable
    (f := fun p : W => (⟨1,p⟩ : Σ m, L[[ℕ]].BoundedFormula Empty m)) sigma_mk_injective
  let A := Σ n : ℕ, ℕ × (Fin n → L[[ℕ]].Term Empty)
  let R : W ⊕ A → L[[ℕ]].Theory := Sum.elim
    (fun p => Set.range (Hilbert.witnessAxiom p))
    (fun a => {τ | ∃ η : TupleFormula L a.1, Disjoint (typeBasic T η) (S a.1 a.2.1) ∧
      atTerms η a.2.2 = τ})
  have : Nonempty (T.CompleteType ℕ) := Theory.CompleteType.nonempty_iff.mpr hT
  have hd := meetRequests T R (by
    rintro (p | ⟨n,k,t⟩) σ q hq
    · obtain ⟨r,hr,c,h⟩ := witnessOne T p σ q hq
      exact ⟨r,hr,_,⟨c,rfl⟩,h⟩
    · obtain ⟨η,_,he,r,hr,h⟩ := avoidOne T _ (hS n k) σ q hq t
      exact ⟨r,hr,_,⟨η,he,rfl⟩,h⟩)
  obtain ⟨p,hp⟩ := hd.nonempty
  refine ⟨p.toTheory,p.subset,p.isMaximal,?_,?_⟩
  · intro φ
    obtain ⟨_,⟨c,rfl⟩,h⟩ := hp (.inl φ)
    exact ⟨c,h⟩
  · intro n k t
    obtain ⟨_,⟨η,he,rfl⟩,h⟩ := hp (.inr ⟨n,k,t⟩)
    exact ⟨η,he,h⟩

end JointFoundations.FND03
