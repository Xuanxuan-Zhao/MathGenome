import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set Filter
universe u v w t z
namespace JointFoundations.FND03
open private instF realizeInst from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A B C D : Set M} {α : Type t} {a : α → M} {n : ℕ}
  {φ : L.Formula (α ⊕ Fin n)} {b : Fin n → M}

omit [Nonempty M] in
lemma instance_mem_typeOf {X : Type z} [L[[B]].Structure X] [L.Structure X]
    [(L.lhomWithConstants B).IsExpansionOn X] [Nonempty X] [X ⊨ namedTheory L B]
    (ψ : L.Formula (α ⊕ Fin n)) (d : Fin n → B) (x : α → X) :
    instanceSentence ψ d ∈ (namedTheory L B).typeOf x ↔
      ψ.Realize (Sum.elim x fun i => (L.con (d i) : X)) :=
  Theory.CompleteType.formula_mem_typeOf.trans (realizeInst ψ d x)

lemma forks_typeOf_iff :
    TypeForksOver L κ A ((namedTheory L B).typeOf a) ↔
    ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
      (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ ForksOver L κ A φ b := by
  constructor
  · rintro ⟨n,ψ,c,h,f⟩
    exact ⟨n,ψ,fun i => (c i).val,fun i => (c i).property,(instance_mem_typeOf ψ c a).mp h,f⟩
  · rintro ⟨n,ψ,c,h,r,f⟩
    exact ⟨n,ψ,fun i => ⟨c i,h i⟩,(instance_mem_typeOf ψ _ a).mpr r,f⟩

theorem independent_mono (h : IndependentOver L κ A a B) (hd : D ⊆ B)
    {β : Type z} (j : β → α) : IndependentOver L κ A (a ∘ j) D := by
  intro m k hf
  obtain ⟨n,ψ,c,hc,r,f⟩ := forks_typeOf_iff.mp hf
  exact h m (j ∘ k) (forks_typeOf_iff.mpr ⟨n,ψ,c,fun i =>
    union_subset_union_right A hd (hc i),r,f⟩)

theorem independent_finite : IndependentOver L κ A a B ↔
    ∀ (n : ℕ) (j : Fin n → α) (D : Set M), D.Finite → D ⊆ B →
      IndependentOver L κ A (a ∘ j) D := by
  refine ⟨fun h _ j _ _ hd => independent_mono h hd j, ?_⟩
  intro h m k hf
  obtain ⟨n,ψ,c,hc,r,f⟩ := forks_typeOf_iff.mp hf
  apply h m k (range c ∩ B) ((finite_range c).inter_of_left _) inter_subset_right m id
  exact forks_typeOf_iff.mpr ⟨n,ψ,c,fun i => (hc i).imp_right fun hi => ⟨⟨i,rfl⟩,hi⟩,r,f⟩

omit [Nonempty M] in
private lemma mapSum (e : M ≃[L] M) (ψ : L.Formula (α ⊕ Fin n)) (x : α → M) (c : Fin n → M) :
    ψ.Realize (Sum.elim (e ∘ x) (e ∘ c)) ↔ ψ.Realize (Sum.elim x c) := by
  rw [show Sum.elim (e ∘ x) (e ∘ c) = e ∘ Sum.elim x c by funext i; cases i <;> rfl]
  exact StrongHomClass.realize_formula e ψ

lemma DividesOver.transport (h : DividesOver L κ A φ b) (e : M ≃[L] M)
    (hd : D ⊆ e '' A) : DividesOver L κ D φ (e ∘ b) := by
  rcases h with ⟨I,o,inf,hi,s,i,hmin,rfl,hs,k,hk,hu⟩
  refine ⟨I,o,inf,hi,fun j => e ∘ s j,i,hmin,rfl,?_,k,hk,?_⟩
  · intro m x y hx hy
    choose g hg he using fun d : D => hd d.property
    let f : D → A := fun d => ⟨g d,hg d⟩
    apply SetLike.ext
    intro σ
    obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective σ
    let θ : L.Formula (D ⊕ (Fin m × Fin n)) := BoundedFormula.constantsVarsEquiv ψ
    let χ : L[[A]].Formula (Fin m × Fin n) :=
      BoundedFormula.constantsVarsEquiv.symm (θ.relabel (Sum.map f id))
    have test (z : Fin m → I) :
        ψ.Realize (subtuple (fun j => e ∘ s j) z) ↔ χ.Realize (subtuple s z) := by
      unfold Formula.Realize χ
      rw [← BoundedFormula.realize_constantsVarsEquiv, ← BoundedFormula.realize_constantsVarsEquiv
        (φ := BoundedFormula.constantsVarsEquiv.symm _), Equiv.apply_symm_apply]
      refine Iff.trans ?_ ((StrongHomClass.realize_formula e θ (v :=
        Sum.elim (fun d => (f d).val) (subtuple s z))).trans ?_)
      · apply iff_of_eq
        change θ.Realize _ = θ.Realize _
        congr 1
        funext j
        cases j with
        | inl d => exact (he d).symm
        | inr => rfl
      · apply Iff.symm
        apply Formula.realize_relabel.trans
        apply iff_of_eq
        congr 1
        funext j; cases j <;> rfl
    rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
      test,test, ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A),
      ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L A), hs m x y hx hy]
  · rintro j hj ⟨x,hx⟩
    refine hu j hj ⟨e.symm ∘ x,fun r => (mapSum e φ _ _).mp ?_⟩
    simpa [Function.comp_def] using hx r

lemma ForksOver.transport (h : ForksOver L κ A φ b) (e : M ≃[L] M)
    (hd : D ⊆ e '' A) : ForksOver L κ D φ (e ∘ b) := by
  rcases h with ⟨d,m,ψ,c,hc,h⟩
  refine ⟨d,m,ψ,fun i => e ∘ c i,fun i => (hc i).transport e hd,?_⟩
  intro x hx
  have eq : e ∘ (e.symm ∘ x) = x := by funext i; simp
  obtain ⟨i,hi⟩ := h (e.symm ∘ x) ((mapSum e φ _ _).mp (by rw [eq]; exact hx))
  exact ⟨i,by simpa only [eq] using (mapSum e (ψ i) _ _).mpr hi⟩

theorem independent_base (h : IndependentOver L κ A a B) (ha : A ⊆ D) (hd : D ⊆ A ∪ B) :
    IndependentOver L κ D a B := by
  intro m k hf
  obtain ⟨n,ψ,c,hc,r,f⟩ := forks_typeOf_iff.mp hf
  exact h m k (forks_typeOf_iff.mpr ⟨n,ψ,c,fun i => union_subset hd subset_union_right (hc i),
    r,f.transport (Language.Equiv.refl L M) (fun x hx => ⟨x,ha hx,rfl⟩)⟩)

private lemma reflectIndependent (e : M ≃[L] M)
    (h : IndependentOver L κ (e '' A) (e ∘ a) (e '' B)) : IndependentOver L κ A a B := by
  intro m k hf
  obtain ⟨n,ψ,c,hc,r,f⟩ := forks_typeOf_iff.mp hf
  apply h m k
  refine forks_typeOf_iff.mpr ⟨n,ψ,e ∘ c,?_,(mapSum e ψ _ _).mpr r,f.transport e Subset.rfl⟩
  intro i
  rw [← image_union]
  exact mem_image_of_mem e (hc i)

theorem independent_map (e : M ≃[L] M) :
    IndependentOver L κ A a B ↔ IndependentOver L κ (e '' A) (e ∘ a) (e '' B) := by
  refine ⟨fun h => reflectIndependent e.symm ?_, reflectIndependent e⟩
  simpa [← image_comp, Function.comp_def] using h

lemma restrict_typeOf (h : B ⊆ C) (x : α → M) :
    restrictParameters h ((namedTheory L C).typeOf x) = (namedTheory L B).typeOf x := by
  let := constantsOn.structure x
  let f := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants α
  exact SetLike.ext fun σ => f.realize_onSentence M σ

lemma ultralimit_type {I : Type z} (K : Language.{u,v}) [K.Structure M] (U : Ultrafilter I) (x : I → α → M) :
    ∃ q : (K.completeTheory M).CompleteType α, ∀ σ,
      σ ∈ q ↔ ∀ᶠ i in U, σ ∈ (K.completeTheory M).typeOf (x i) := by
  let N := Filter.Product (U : Filter I) (fun _ => M)
  let : Nonempty N := ⟨((fun _ : I => Classical.arbitrary M) : N)⟩
  have : N ⊨ K.completeTheory M := by
    apply (Theory.model_iff _).mpr
    intro σ h
    exact (Ultraproduct.sentence_realize (u := U) (M := fun _ => M) σ).mpr
      (Eventually.of_forall fun _ => h)
  let y : α → N := fun j => ((fun i => x i j) : N)
  refine ⟨(K.completeTheory M).typeOf y,fun σ => ?_⟩
  rw [Theory.CompleteType.mem_typeOf (M := N)]
  simp only [Theory.CompleteType.mem_typeOf]
  exact Ultraproduct.realize_formula_cast (L := K) (u := U) (M := fun _ => M) (Formula.equivSentence.symm σ) (fun j i => x i j)

private structure Bad (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (κ : Cardinal.{w}) (A : Set M) (α : Type t) where
  n : ℕ
  ψ : L.Formula (α ⊕ Fin n)
  c : Fin n → M
  div : DividesOver L κ A ψ c

theorem complete_nonforking (h : B ⊆ C) (s : Set (L[[B]].Formula α))
    (avoid : ∀ (F : Finset s) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) :
    ∃ q : (namedTheory L C).CompleteType α,
      (∀ φ ∈ s, Formula.equivSentence φ ∈ restrictParameters h q) ∧ ¬ TypeForksOver L κ A q := by
  classical
  let I := Finset s × Finset (Bad L κ A α)
  have step (i : I) : ∃ a : α → M, (∀ φ ∈ i.1, φ.val.Realize a) ∧
      ∀ b ∈ i.2, ¬ b.ψ.Realize (Sum.elim a b.c) := by
    let e := Fintype.equivFin i.2
    obtain ⟨a,ha,hh⟩ := avoid i.1 _ (fun j => (e.symm j).val.n)
      (fun j => (e.symm j).val.ψ) (fun j => (e.symm j).val.c) (fun j => (e.symm j).val.div)
    refine ⟨a,ha,fun b hb => ?_⟩
    have ht := hh (e ⟨b,hb⟩)
    rw [e.symm_apply_apply] at ht
    exact ht
  choose x hx using step
  let U := Ultrafilter.of (atTop : Filter I)
  obtain ⟨q,hq⟩ := ultralimit_type L[[C]] U x
  refine ⟨q,?_,?_⟩
  · intro φ hφ
    let f := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants α
    apply (hq (f.onSentence (Formula.equivSentence φ))).mpr
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (({⟨φ,hφ⟩},∅) : I)] with i hi
    change Formula.equivSentence φ ∈ restrictParameters h ((namedTheory L C).typeOf (x i))
    rw [restrict_typeOf,Theory.CompleteType.formula_mem_typeOf]
    exact (hx i).1 ⟨φ,hφ⟩ (hi.1 (Finset.mem_singleton_self _))
  · rintro ⟨n,φ,b,hb,d,m,ψ,c,hd,cover⟩
    have neg : ∀ᶠ i in U, ∀ j, ¬ (ψ j).Realize (Sum.elim (x i) (c j)) := by
      apply eventually_all.mpr
      intro j
      let bad : Bad L κ A α := ⟨_,ψ j,c j,hd j⟩
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      filter_upwards [eventually_ge_atTop ((∅,{bad}) : I)] with i hi
      exact (hx i).2 bad (hi.2 (Finset.mem_singleton_self _))
    obtain ⟨i,hp,hn⟩ := (((hq _).mp hb).and neg).exists
    obtain ⟨j,hj⟩ := cover (x i) ((instance_mem_typeOf φ b _).mp hp)
    exact hn j hj

-- Enumerate just the parameter names occurring in a formula.
private lemma finiteNames {Y : Type w} (θ : L.Formula (Y ⊕ α)) [DecidableEq (Y ⊕ α)] :
    ∃ (n : ℕ) (b : Fin n → Y) (f : θ.freeVarFinset → α ⊕ Fin n),
      ∀ i, Sum.elim Sum.inr (Sum.inl ∘ b) (f i) = i.val := by
  classical
  let e := Fintype.equivFin θ.freeVarFinset.toLeft
  let b := fun j => (e.symm j).val
  have aux (i : θ.freeVarFinset) : ∃ j : α ⊕ Fin _, Sum.elim Sum.inr (Sum.inl ∘ b) j = i.val := by
    rcases i with ⟨y|x,hi⟩
    · exact ⟨Sum.inr (e ⟨y,Finset.mem_toLeft.mpr hi⟩),by simp [b]⟩
    · exact ⟨Sum.inl x,rfl⟩
  choose f hf using aux
  exact ⟨_,b,f,hf⟩

private lemma finiteNamesRealize {Y : Type w} (θ : L.Formula (Y ⊕ α)) [DecidableEq (Y ⊕ α)]
    {b : Fin n → Y} {f : θ.freeVarFinset → α ⊕ Fin n}
    (hf : ∀ i, Sum.elim Sum.inr (Sum.inl ∘ b) (f i) = i.val)
    {X : Type z} [L.Structure X] (y : Y → X) (x : α → X) :
    Formula.Realize (θ.restrictFreeVar f) (Sum.elim x (y ∘ b)) ↔ θ.Realize (Sum.elim y x) := by
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  rw [← hf i]
  cases f i <;> rfl

theorem extend_nonforking (h : B ⊆ C) (p : (namedTheory L B).CompleteType α)
    (hp : ¬ TypeForksOver L κ A p) :
    ∃ q : (namedTheory L C).CompleteType α, restrictParameters h q = p ∧ ¬ TypeForksOver L κ A q := by
  classical
  let s := Formula.equivSentence ⁻¹' p.toTheory
  suffices ∃ q : (namedTheory L C).CompleteType α,
      (∀ φ ∈ s, Formula.equivSentence φ ∈ restrictParameters h q) ∧ ¬ TypeForksOver L κ A q by
    obtain ⟨q,hq,hn⟩ := this
    have sub (σ) (hσ : σ ∈ p) : σ ∈ restrictParameters h q := by
      obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
      exact hq φ hσ
    exact ⟨q, SetLike.ext fun σ => ⟨fun ht => (p.mem_or_not_mem σ).resolve_right fun hn' =>
      ((restrictParameters h q).not_mem_iff σ).mp (sub _ hn') ht, sub σ⟩,hn⟩
  apply complete_nonforking
  intro F d m ψ c hd
  let χ := Formula.iInf (fun i : F => i.val.val)
  let θ : L.Formula (B ⊕ α) := BoundedFormula.constantsVarsEquiv χ
  obtain ⟨n,b,f,hf⟩ := finiteNames θ
  let φ : L.Formula (α ⊕ Fin n) := θ.restrictFreeVar f
  by_contra bad
  apply hp
  refine ⟨n,φ,b,?_,d,m,ψ,c,hd,?_⟩
  · obtain ⟨P,x,hx⟩ := Theory.exists_modelType_is_realized_in _ p
    let := (L.lhomWithConstants B).reduct P
    rw [← hx,instance_mem_typeOf]
    apply (finiteNamesRealize θ hf (fun y : B => (L.con y : P)) x).mpr
    apply BoundedFormula.realize_constantsVarsEquiv.mpr
    apply Formula.realize_iInf.mpr
    intro i
    rw [← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L B),hx]
    exact i.val.property
  · intro x hx
    have hr : χ.Realize x := BoundedFormula.realize_constantsVarsEquiv.mp
      ((finiteNamesRealize θ hf (Subtype.val : B → M) x).mp hx)
    by_contra hn
    exact bad ⟨x,fun i hi => Formula.realize_iInf.mp hr ⟨i,hi⟩,fun i hi => hn ⟨i,hi⟩⟩

omit [Nonempty M] in
lemma relabelSumRealize {β : Type z} (j : α → β) (ψ : L.Formula (α ⊕ Fin n))
    (x : β → M) (c : Fin n → M) :
    (ψ.relabel (Sum.map j id)).Realize (Sum.elim x c) ↔ ψ.Realize (Sum.elim (x ∘ j) c) := by
  apply Formula.realize_relabel.trans
  apply iff_of_eq
  congr 1
  funext i; cases i <;> rfl

lemma ForksOver.reindex (h : ForksOver L κ A φ b) {β : Type z} (j : α → β) :
    ForksOver L κ A (φ.relabel (Sum.map j id)) b := by
  rcases h with ⟨d,m,ψ,c,hd,cover⟩
  refine ⟨d,m,fun i => (ψ i).relabel (Sum.map j id),c,?_,?_⟩
  · intro i
    obtain ⟨I,o,inf,hi,s,r,hr,eq,hs,k,hk,hu⟩ := hd i
    refine ⟨I,o,inf,hi,s,r,hr,eq,hs,k,hk,?_⟩
    rintro l hl ⟨x,hx⟩
    exact hu l hl ⟨x ∘ j,fun r => (relabelSumRealize j _ _ _).mp (hx r)⟩
  · intro x hx
    obtain ⟨i,hi⟩ := cover _ ((relabelSumRealize j _ _ _).mp hx)
    exact ⟨i,(relabelSumRealize j _ _ _).mpr hi⟩

private lemma retractFinite (S : Finset α) :
    ∃ (m : ℕ) (j : Fin m → α) (r : α → Fin m), ∀ i ∈ S, j (r i) = i := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨0,Fin.elim0,isEmptyElim,fun i => isEmptyElim i⟩
  | inr h =>
    let x := Classical.choice h
    let T := insert x S
    let e := Fintype.equivFin T
    let f : α → T := fun i => if hi : i ∈ T then ⟨i,hi⟩ else ⟨x,by simp [T]⟩
    refine ⟨_,Subtype.val ∘ e.symm,e ∘ f,fun i hi => ?_⟩
    have ht : i ∈ T := Finset.mem_insert_of_mem hi
    simp [f,ht]

theorem independent_iff_nonforking :
    IndependentOver L κ A a B ↔ ¬ TypeForksOver L κ A ((namedTheory L (A ∪ B)).typeOf a) := by
  classical
  constructor
  · intro h hf
    obtain ⟨n,ψ,c,hc,hr,f⟩ := forks_typeOf_iff.mp hf
    obtain ⟨m,j,r,hj⟩ := retractFinite ψ.freeVarFinset.toLeft
    apply h m j
    refine forks_typeOf_iff.mpr ⟨n,_,c,hc,(relabelSumRealize r ψ _ c).mpr ?_,f.reindex r⟩
    let v : ψ.freeVarFinset → M := fun i => Sum.elim a c i.val
    have test (x : α → M) (hx : ∀ i ∈ ψ.freeVarFinset.toLeft, x i = a i) :
        Formula.Realize (ψ.restrictFreeVar id) v ↔ ψ.Realize (Sum.elim x c) := by
      apply BoundedFormula.realize_restrictFreeVar
      rintro ⟨i|i,hi⟩
      · exact (hx i (Finset.mem_toLeft.mpr hi)).symm
      · rfl
    exact (test _ (fun i hi => congrArg a (hj i hi))).mp ((test a (fun _ _ => rfl)).mpr hr)
  · intro h m j hf
    obtain ⟨n,ψ,c,hc,hr,f⟩ := forks_typeOf_iff.mp hf
    exact h (forks_typeOf_iff.mpr ⟨n,_,c,hc,(relabelSumRealize j ψ a c).mpr hr,f.reindex j⟩)

open BF in
theorem IsSaturated.realizeSmallTuple (hs : IsSaturated L M κ)
    (hb : #B < κ) (ha : lift.{w} (#α) < lift.{t} κ) (p : (namedTheory L B).CompleteType α) :
    ∃ x : α → M, (namedTheory L B).typeOf x = p := by
  obtain ⟨P,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let := (L.lhomWithConstants B).reduct P
  have hB : Below κ B := lift_lt.mpr hb
  have hα : Below κ α := ha
  obtain ⟨S,hS,sub,_,cov⟩ := Ambient.extendLeft (BF.named (L := L) (A := B) (M := P))
    hs (hB.rng _) (range a) (hα.rng a)
  choose x hx using fun i => cov (a i) (mem_range_self i)
  refine ⟨x,SetLike.ext fun σ => ?_⟩
  obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
  apply Iff.symm
  refine (namesToVariables (L := L) a default ψ).symm.trans (Iff.trans ?_
    (namesToVariables (L := L) x default ψ))
  apply hS.all
  rintro (i|i)
  · exact sub ⟨i,rfl⟩
  · exact hx i

theorem independent_extension (hs : IsSaturated L M κ) (hb : #(A ∪ (B ∪ C) : Set M) < κ)
    (ha : lift.{w} (#α) < lift.{t} κ) (h : IndependentOver L κ A a B) :
    ∃ b : α → M, (namedTheory L (A ∪ B)).typeOf b = (namedTheory L (A ∪ B)).typeOf a ∧
      IndependentOver L κ A b (B ∪ C) := by
  have sub : A ∪ B ⊆ A ∪ (B ∪ C) := union_subset_union_right A subset_union_left
  obtain ⟨q,hq,hn⟩ := extend_nonforking sub _ (independent_iff_nonforking.mp h)
  obtain ⟨x,rfl⟩ := hs.realizeSmallTuple hb ha q
  exact ⟨x,(restrict_typeOf sub x).symm.trans hq, independent_iff_nonforking.mpr hn⟩

end JointFoundations.FND03
