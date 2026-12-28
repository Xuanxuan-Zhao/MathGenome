import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteLogic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LocalSyntax

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 (ballStructure)
universe u v w
namespace JointFoundations.FND03
noncomputable section
namespace LocalSyntax
variable (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
  {M : Type w} [L.Structure M] [Finite M] [Nonempty M]

open Term (var)
def edge {α : Type} (x y : α) : L.Formula α :=
  ((var x).equal (var y)).not ⊓
    Formula.iSup fun R : Σ n, L.Relations n =>
      Formula.iExs (Fin R.1) (
        R.2.formula (fun i => var (Sum.inr i)) ⊓
        (Formula.iSup fun i : Fin R.1 => (var (Sum.inr i)).equal (var (Sum.inl x))) ⊓
        (Formula.iSup fun i : Fin R.1 => (var (Sum.inr i)).equal (var (Sum.inl y))))

theorem edge_iff {α : Type} (x y : α) (s : α → M) :
    (edge L x y).Realize s ↔ (gaifmanGraph L M).Adj (s x) (s y) := by
  simp only [edge, Formula.realize_inf, Formula.realize_iSup, Formula.realize_iExs,
    Formula.realize_rel, Formula.realize_not, Formula.realize_equal, Term.realize,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨h,⟨n,R⟩,t,⟨ht,hx⟩,hy⟩
    exact ⟨h,n,R,t,ht,hx,hy⟩
  · rintro ⟨h,n,R,t,ht,hx,hy⟩
    exact ⟨h,⟨n,R⟩,t,⟨ht,hx⟩,hy⟩

def near : ℕ → L.Formula Bool
  | 0 => (var false).equal (var true)
  | r+1 => (var false).equal (var true) ⊔
    Formula.iExs Unit (edge L (.inl false) (.inr ()) ⊓
      (near r).relabel (fun b => if b then .inl true else .inr ()))

theorem near_iff (r : ℕ) (s : Bool → M) :
    (near L r).Realize s ↔ s true ∈ gaifmanBall L (s false) r := by
  induction r generalizing s with
  | zero =>
    rw [near, Formula.realize_equal, mem_gaifmanBall]
    change s false = s true ↔ _
    constructor
    · intro h
      rw [h]
      exact ⟨.nil, le_rfl⟩
    · rintro ⟨p,h⟩
      exact p.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  | succ r ih =>
    simp only [near, Formula.realize_sup, Formula.realize_equal, Term.realize,
      Formula.realize_iExs, Formula.realize_inf, edge_iff, Formula.realize_relabel, ih,
      Function.comp_apply, Bool.false_eq_true, ite_false, ite_true, Sum.elim_inl, Sum.elim_inr,
      mem_gaifmanBall]
    constructor
    · rintro (h | ⟨t,e,p,h⟩)
      · rw [h]
        exact ⟨.nil, Nat.zero_le _⟩
      · exact ⟨.cons e p, Nat.succ_le_succ h⟩
    · rintro ⟨p,h⟩
      generalize s false = x, s true = y at *
      cases p with
      | nil => exact .inl rfl
      | cons e p => exact .inr ⟨fun _ => _,e,p,Nat.le_of_succ_le_succ h⟩

def guardAt (r n : ℕ) : L.BoundedFormula (Fin 1) (n+1) :=
  BoundedFormula.relabel (fun b : Bool => if b then Sum.inr (Fin.last n) else Sum.inl 0)
    (near L r)

theorem guard_iff (r n : ℕ) (s : Fin 1 → M) (t : Fin n → M) (a : M) :
    (guardAt L r n).Realize s (Fin.snoc t a) ↔ a ∈ gaifmanBall L (s 0) r := by
  rw [guardAt, BoundedFormula.realize_relabel]
  rw [Subsingleton.elim (Fin.snoc t a ∘ Fin.natAdd (n+1) : Fin 0 → M) default,
    ← Formula.Realize, near_iff]
  simp

variable {L}
def restrictBall (r : ℕ) : ∀ {n}, L.BoundedFormula (Fin 1) n → L.BoundedFormula (Fin 1) n
  | _, .falsum => .falsum
  | _, .equal t u => .equal t u
  | _, .rel R ts => .rel R ts
  | _, .imp p q => .imp (restrictBall r p) (restrictBall r q)
  | n, .all p => .all (.imp (guardAt L r n) (restrictBall r p))

variable (L)
theorem restrict_iff (r : ℕ) (x : M) (S : L.Substructure M)
    (hS : ∀ a, a ∈ S ↔ a ∈ gaifmanBall L x r)
    (s : Fin 1 → S) (hs : (s 0).val = x)
    {n : ℕ} (p : L.BoundedFormula (Fin 1) n) (t : Fin n → S) :
    (restrictBall r p).Realize (S.subtype ∘ s) (S.subtype ∘ t) ↔ p.Realize s t := by
  induction p with
  | falsum => rfl
  | equal =>
    simp only [restrictBall, BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
      EmbeddingLike.apply_eq_iff_eq S.subtype]
  | rel =>
    simp only [restrictBall, BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
    exact StrongHomClass.map_rel S.subtype _ _
  | imp _ _ ih iq => rw [restrictBall, BoundedFormula.realize_imp, ih, iq, BoundedFormula.realize_imp]
  | all p ih =>
    rw [restrictBall, BoundedFormula.realize_all, BoundedFormula.realize_all]
    have hx : (S.subtype ∘ s) 0 = x := hs
    simp only [BoundedFormula.realize_imp, guard_iff, hx, ← hS]
    constructor
    · intro h a
      rw [← ih, Fin.comp_snoc]
      exact h a a.property
    · intro h a ha
      have hh := (ih (Fin.snoc t ⟨a,ha⟩)).2 (h ⟨a,ha⟩)
      rw [Fin.comp_snoc] at hh
      exact hh

def localTest (r : ℕ) (ψ : TupleFormula L 1) : TupleFormula L 1 :=
  restrictBall r ψ

theorem localTest_iff (r : ℕ) (ψ : TupleFormula L 1) (a : M) :
    (localTest L r ψ).Realize (fun _ => a) ↔
      ∃ x : ballStructure L a r, x.val = a ∧ ψ.Realize (fun _ => x) := by
  have ha : a ∈ gaifmanBall L a r := (mem_gaifmanBall L a a r).2 ⟨.nil,Nat.zero_le _⟩
  let c : ballStructure L a r := ⟨a,ha⟩
  have h := restrict_iff L r a (ballStructure L a r) (fun _ => Iff.rfl)
    (fun _ => c) rfl ψ default
  rw [Subsingleton.elim ((ballStructure L a r).subtype ∘ (default : Fin 0 → ballStructure L a r))
    default] at h
  change (localTest L r ψ).Realize (fun _ => a) ↔ ψ.Realize (fun _ => c) at h
  rw [h]
  constructor
  · exact fun hp => ⟨c,rfl,hp⟩
  · rintro ⟨x,hx,hp⟩
    have he : x = c := Subtype.ext hx
    rwa [he] at hp

def basic (r k : ℕ) (ψ : TupleFormula L 1) : L.Sentence :=
  Formula.iExs (Fin k) (
    (Formula.iInf fun ij : {p : Fin k × Fin k // p.1 < p.2} =>
      ((near L (2*r)).relabel (fun b => Sum.inr (if b then ij.val.2 else ij.val.1))).not) ⊓
    (Formula.iInf fun i : Fin k => (localTest L r ψ).relabel (fun _ => Sum.inr i)))

end LocalSyntax
open LocalSyntax

theorem basicLocalSentence :
    ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (r k : ℕ) (ψ : TupleFormula L 1), ∃ σ : L.Sentence,
    ∀ (M : Type w) [L.Structure M] [Finite M] [Nonempty M],
      M ⊨ σ ↔ ∃ a : Fin k → M,
        (∀ i j, i < j → a j ∉ gaifmanBall L (a i) (2*r)) ∧
        ∀ i, ∃ x : ballStructure L (a i) r, x.val = a i ∧ ψ.Realize (fun _ => x) := by
  intro L _ _ r k ψ
  refine ⟨basic L r k ψ, ?_⟩
  intro M _ _ _
  rw [Sentence.Realize, basic, Formula.realize_iExs]
  apply exists_congr
  intro a
  rw [Formula.realize_inf]
  apply and_congr
  · simp only [Formula.realize_iInf, Formula.realize_not, Formula.realize_relabel,
      near_iff, Function.comp_apply, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨fun h i j hij => h ⟨(i,j),hij⟩, fun h ij => h _ _ ij.property⟩
  · rw [Formula.realize_iInf]
    apply forall_congr'
    intro i
    rw [Formula.realize_relabel]
    exact localTest_iff L r ψ (a i)

end
end JointFoundations.FND03
