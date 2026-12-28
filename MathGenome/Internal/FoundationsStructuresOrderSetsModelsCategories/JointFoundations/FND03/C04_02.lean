import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Field.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.QE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_02
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.Field.Rat
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
namespace JointFoundations.FND03.StrictOrder
universe w

variable {M N : Type w} [L.Structure M] [L.Structure N]
def lt (x y : M) := RelMap R ![x,y]

theorem linear_iff : M ⊨ linear ↔ IsStrictTotalOrder M lt := by
  simp only [linear, Theory.model_insert_iff, Theory.model_singleton_iff,
    Relations.realize_irreflexive, Relations.realize_transitive]
  simp only [compareAx,
    Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂, BoundedFormula.realize_bdEqual]
  exact ⟨fun h => { toIrrefl := h.1, toIsTrans := h.2.1, trichotomous := h.2.2 },
    fun h => ⟨h.toIrrefl, h.toIsTrans, h.trichotomous⟩⟩

theorem dlo_iff : M ⊨ dlo ↔ M ⊨ linear ∧
    (∀ a : M, ∃ b, lt a b) ∧ (∀ a : M, ∃ b, lt b a) ∧
    ∀ a b : M, lt a b → ∃ c, lt a c ∧ lt c b := by
  simp only [dlo, Theory.model_union_iff, Theory.model_insert_iff, Theory.model_singleton_iff,
    above, below, dense, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂]
  rfl

@[instance_reducible] def interpret (A : Type w) [LT A] : L.Structure A where
  funMap := fun f => nomatch f
  RelMap := fun r => match r with | Symbol.lt => fun x => x 0 < x 1

theorem models (A : Type w) [LinearOrder A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] :
    letI := interpret A
    A ⊨ dlo := by
  let := interpret A
  exact dlo_iff.mpr ⟨linear_iff.mpr (inferInstanceAs (IsStrictTotalOrder A (· < ·))),
    exists_gt, exists_lt, fun _ _ => exists_between⟩

variable {I : Type*}
def Match (x : I → M) (y : I → N) : Prop :=
  ∀ i j, lt (x i) (x j) ↔ lt (y i) (y j)

variable [Nonempty M] [Nonempty N] [hm : M ⊨ dlo] [hn : N ⊨ dlo]

omit [Nonempty M] in
theorem extend [Fintype I] {x : I → M} {y : I → N} (h : Match x y) (a : M) :
    ∃ b : N, ∀ i, (lt (x i) a ↔ lt (y i) b) ∧ (lt a (x i) ↔ lt b (y i)) := by
  classical
  have := linear_iff.mp (dlo_iff.mp hm).1
  have := linear_iff.mp (dlo_iff.mp hn).1
  let := linearOrderOfSTO (@lt M _)
  let := linearOrderOfSTO (@lt N _)
  have hd : DenselyOrdered N := ⟨(dlo_iff.mp hn).2.2.2⟩
  have hu : NoMaxOrder N := ⟨(dlo_iff.mp hn).2.1⟩
  have hl : NoMinOrder N := ⟨(dlo_iff.mp hn).2.2.1⟩
  let S := (Set.finite_range x).toFinset
  have mem (i : I) : x i ∈ S := by simp [S]
  have rep (s : S) : ∃ i, x i = s.val := (Set.finite_range x).mem_toFinset.mp s.property
  choose r hr using rep
  let f : S ↪o N := OrderEmbedding.ofStrictMono (fun s => y (r s)) (by
    intro s t e
    apply (h _ _).mp
    rw [hr, hr]
    exact e)
  have hf (i : I) : f ⟨x i, mem i⟩ = y i := by
    let s : S := ⟨x i, mem i⟩
    have hs : x (r s) = x i := hr s
    apply (linear_iff.mp (dlo_iff.mp hn).1).trichotomous
    · exact fun e => (lt_irrefl (x i)) (hs ▸ (h (r s) i).mpr e)
    · exact fun e => (lt_irrefl (x i)) (hs ▸ (h i (r s)).mpr e)
  obtain ⟨g,hg⟩ := Order.exists_orderEmbedding_insert S f a
  let A : (insert a S : Finset M) := ⟨a, by simp⟩
  refine ⟨g A, fun i => ?_⟩
  let B : (insert a S : Finset M) := ⟨x i, Finset.mem_insert_of_mem (mem i)⟩
  have e : g B = y i := (congrFun hg ⟨x i, mem i⟩).trans (hf i)
  rw [← e]
  exact ⟨(g.lt_iff_lt (a := B) (b := A)).symm, (g.lt_iff_lt (a := A) (b := B)).symm⟩

omit [Nonempty M] in
theorem snocMatch [Fintype I] {n : ℕ} {u : I → M} {v : I → N}
    {x : Fin n → M} {y : Fin n → N} (h : Match (Sum.elim u x) (Sum.elim v y)) (a : M) :
    ∃ b : N, Match (Sum.elim u (Fin.snoc x a)) (Sum.elim v (Fin.snoc y b)) := by
  obtain ⟨b,hb⟩ := extend h a
  let X := Sum.elim u (Fin.snoc x a)
  let Y := Sum.elim v (Fin.snoc y b)
  have split (i : I ⊕ Fin (n+1)) :
      (∃ j, X i = Sum.elim u x j ∧ Y i = Sum.elim v y j) ∨ (X i = a ∧ Y i = b) := by
    rcases i with i|i
    · exact .inl ⟨.inl i,rfl,rfl⟩
    · cases i using Fin.lastCases with
      | last => right; simp [X,Y]
      | cast i => left; exact ⟨.inr i, by simp [X,Y]⟩
  refine ⟨b, fun i j => ?_⟩
  change lt (X i) (X j) ↔ lt (Y i) (Y j)
  rcases split i with ⟨k,e,f⟩ | ⟨e,f⟩ <;> rw [e,f] <;>
    rcases split j with ⟨l,g,d⟩ | ⟨g,d⟩ <;> rw [g,d]
  · exact h k l
  · exact (hb k).1
  · exact (hb l).2
  · exact iff_of_false ((linear_iff.mp (dlo_iff.mp hm).1).irrefl a)
      ((linear_iff.mp (dlo_iff.mp hn).1).irrefl b)

omit [Nonempty M] hm in
theorem vector (x : Fin 2 → M) : RelMap R x ↔ lt (x 0) (x 1) := by
  unfold lt
  have e : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  rw [e]

theorem agree [Fintype I] {n : ℕ} (p : L.BoundedFormula I n) {u : I → M} {v : I → N}
    {x : Fin n → M} {y : Fin n → N} (h : Match (Sum.elim u x) (Sum.elim v y)) :
    p.Realize u x ↔ p.Realize v y := by
  classical
  induction p with
  | falsum => rfl
  | equal s t =>
    cases s with
    | func f => cases f
    | var i =>
      cases t with
      | func f => cases f
      | var j =>
        have := linear_iff.mp (dlo_iff.mp hm).1
        have := linear_iff.mp (dlo_iff.mp hn).1
        let := linearOrderOfSTO (@lt M _)
        let := linearOrderOfSTO (@lt N _)
        simp only [BoundedFormula.Realize, Term.realize_var, le_antisymm_iff, ← not_lt]
        exact and_congr (not_congr (h j i)) (not_congr (h i j))
  | rel r ts =>
    cases r with
    | lt =>
      simp only [BoundedFormula.Realize]
      refine (vector (fun i => (ts i).realize (Sum.elim u x))).trans (Iff.trans ?_
        (vector (fun i => (ts i).realize (Sum.elim v y))).symm)
      have hv {m : ℕ} (t : L.Term (I ⊕ Fin m)) : ∃ i, t = Term.var i := by
        cases t with
        | var i => exact ⟨i,rfl⟩
        | func f => cases f
      obtain ⟨i,hi⟩ := hv (ts 0)
      obtain ⟨j,hj⟩ := hv (ts 1)
      rw [hi,hj]
      exact h i j
  | imp _ _ i j => exact imp_congr (i h) (j h)
  | all p ih =>
    constructor
    · intro f b
      obtain ⟨a,ha⟩ := snocMatch (u := v) (v := u) (x := y) (y := x)
        (fun i j => (h i j).symm) b
      exact (ih (x := Fin.snoc x a) (y := Fin.snoc y b) (fun i j => (ha i j).symm)).mp (f a)
    · intro f a
      obtain ⟨b,hb⟩ := snocMatch h a
      exact (ih hb).mpr (f b)

theorem formulaAgree {u : I → M} {v : I → N} (h : Match u v) (p : L.Formula I) :
    p.Realize u ↔ p.Realize v := by
  classical
  let s := p.freeVarFinset
  let x : s → M := fun i => u i
  let y : s → N := fun i => v i
  unfold Formula.Realize
  rw [← BoundedFormula.realize_restrictFreeVar (f := id) (v := x) u (fun _ => rfl),
      ← BoundedFormula.realize_restrictFreeVar (f := id) (v := y) v (fun _ => rfl)]
  apply agree
  rintro (i|i) (j|j) <;> try exact h i j
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j

theorem qe : EliminatesQuantifiers dlo := by
  apply qeOfTypes
  intro A B n x y h
  apply formulaAgree
  intro i j
  have e := h (R.formula ![Term.var i, Term.var j]) (BoundedFormula.IsAtomic.rel _ _).isQF
  rw [Formula.realize_rel, Formula.realize_rel, vector, vector] at e
  exact e

theorem complete : dlo.IsComplete := by
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  constructor
  · let := interpret ℚ
    have := models ℚ
    exact Theory.Model.isSatisfiable ℚ
  · intro A B
    apply elementarilyEquivalent_iff.mpr
    intro p
    exact formulaAgree (u := (default : Empty → A)) (v := (default : Empty → B))
      (fun i => nomatch i) p

theorem lexExtension (A : Theory.ModelType.{0,0,w} linear) :
    ∃ B : Theory.ModelType.{0,0,w} dlo, Nonempty (A ↪[L] B) := by
  classical
  have := linear_iff.mp A.is_model
  let := linearOrderOfSTO (@lt A _)
  let := interpret (A ×ₗ ℚ)
  have := models (A ×ₗ ℚ)
  let f : A → A ×ₗ ℚ := fun a => toLex (a,0)
  refine ⟨Theory.ModelType.of dlo (A ×ₗ ℚ), ⟨{
    toFun := f
    inj' := fun _ _ h => congrArg (fun z => (ofLex z).1) h
    map_fun' := by intro n F; cases F
    map_rel' := ?_ }⟩⟩
  intro n r x
  cases r with
  | lt =>
    refine Iff.trans ?_ (vector x).symm
    change toLex (x 0, (0 : ℚ)) < toLex (x 1, (0 : ℚ)) ↔ x 0 < x 1
    simp [Prod.Lex.toLex_lt_toLex]

section Named
variable {C : Type w} [L[[C]].Structure M] [L[[C]].Structure N]
  [(L.lhomWithConstants C).IsExpansionOn M] [(L.lhomWithConstants C).IsExpansionOn N]

def param {n : ℕ} : C ⊕ Fin n → L[[C]].Term (Fin n) :=
  Sum.elim (fun c => (L.con c).term) Term.var

omit hm [Nonempty M] [L.Structure M] [(L.lhomWithConstants C).IsExpansionOn M] in
theorem evalParam {n : ℕ} (x : Fin n → M) (i : C ⊕ Fin n) :
    (param i).realize x = Sum.elim (fun c => (L.con c : M)) x i := by
  cases i <;> simp [param]

theorem namedAgree {n : ℕ} (x : Fin n → M) (y : Fin n → N)
    (h : SameQF (L := L[[C]]) x y) (p : L[[C]].Formula (Fin n)) :
    p.Realize x ↔ p.Realize y := by
  refine BoundedFormula.realize_constantsVarsEquiv.symm.trans (Iff.trans ?_
    BoundedFormula.realize_constantsVarsEquiv)
  apply formulaAgree
  intro i j
  have e := h (((L.lhomWithConstants C).onRelation R).formula ![param i, param j])
    (BoundedFormula.IsAtomic.rel _ _).isQF
  simp only [Formula.realize_rel, LHom.map_onRelation, vector, Matrix.cons_val_zero,
    Matrix.cons_val_one, evalParam] at e
  exact e
end Named

theorem namedQE (C : Type w) :
    EliminatesQuantifiers ((L.lhomWithConstants C).onTheory dlo) := by
  apply qeOfTypes
  intro A B n x y h
  let := (L.lhomWithConstants C).reduct A
  let := (L.lhomWithConstants C).reduct B
  have := ((L.lhomWithConstants C).onTheory_model dlo).mp A.is_model
  have := ((L.lhomWithConstants C).onTheory_model dlo).mp B.is_model
  exact namedAgree x y h

open private liftNames from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_02

theorem diagramComplete (A : Theory.ModelType.{0,0,w} linear) :
    Complete ((L.lhomWithConstants A).onTheory dlo ∪ atomicDiagram (L := L) A) := by
  let φ := L.lhomWithConstants A
  let T := φ.onTheory dlo
  let D := atomicDiagram (L := L) A
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  constructor
  · obtain ⟨B,⟨f⟩⟩ := lexExtension A
    let := constantsOn.structure (f : A → B)
    have h : B.Carrier ⊨ T ∪ D := Theory.model_union_iff.mpr
      ⟨(φ.onTheory_model dlo).mpr B.is_model,
        (atomicDiagramIff L A B).mpr ⟨f, fun a => rfl⟩⟩
    exact Theory.Model.isSatisfiable B
  · have test (B : Theory.ModelType.{w,0,w} (T ∪ D)) (p : L[[A]].Formula (Fin 0))
        (hp : p.IsQF) : p.Realize (default : Fin 0 → B) ↔ p.Realize (default : Fin 0 → A) := by
      let := φ.reduct B
      obtain ⟨f,hf⟩ := (atomicDiagramIff L A B).mp (Theory.model_union_iff.mp B.is_model).2
      obtain ⟨g⟩ := liftNames L A B f hf
      have e := hp.realize_embedding g (v := default) (xs := default)
      rw [Unique.eq_default (g ∘ (default : Fin 0 → A))] at e
      exact e
    intro B C
    apply elementarilyEquivalent_iff.mpr
    intro σ
    obtain ⟨q,hq,e⟩ := namedQE A 0 (Formula.relabel Empty.elim σ)
    have eq (U : Theory.ModelType.{w,0,w} (T ∪ D)) :
        U.Carrier ⊨ σ ↔ q.Realize (default : Fin 0 → A) := by
      have ht : U.Carrier ⊨ T := (Theory.model_union_iff.mp U.is_model).1
      refine Iff.trans ?_ (test U q hq)
      refine Iff.trans ?_ e.realize_iff
      rw [Formula.realize_relabel, Unique.eq_default ((default : Fin 0 → U) ∘ Empty.elim)]
      rfl
    exact (eq B).trans (eq C).symm

theorem strictOrderResult : dlo.IsComplete ∧ EliminatesQuantifiers dlo ∧
    ModelCompletion.{0,0,w} linear dlo :=
  ⟨complete, qe, Set.subset_union_left, modelCompleteOfQE qe, lexExtension, diagramComplete⟩

end JointFoundations.FND03.StrictOrder
