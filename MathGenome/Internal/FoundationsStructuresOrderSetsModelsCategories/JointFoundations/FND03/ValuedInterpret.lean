
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

noncomputable section
set_option linter.style.haveILetI false
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Interpret
open ValuedSyntax RingTranslation
universe u v w z i k l
variable {K : Language.{u,v}} {L : Language.{0,0}} {d n : ℕ} {α : Type i} {β : Type k}
    {M : Type w} [K.Structure M] {N : Type z} [L.Structure N]
    {C : (Fin d → M) → N → Prop}

namespace Code
variable (c : Code K L d)

def bindArgs (g : Fin n → K.Formula ((α × Fin d) ⊕ Fin d)) (r : α × Fin d → β)
    (q : K.Formula (β ⊕ (Fin n × Fin d))) : K.Formula β :=
  Formula.iExs _ (Formula.iInf (fun j => (g j).relabel
    (Sum.elim (Sum.inl ∘ r) (fun l => Sum.inr (j,l)))) ⊓ q)

def graph : L.Term α → K.Formula ((α × Fin d) ⊕ Fin d)
  | .var a => (c.dom.relabel Sum.inr) ⊓
      c.eq.relabel (Sum.elim (fun j => Sum.inl (a,j)) Sum.inr)
  | .func f t => bindArgs (fun j => graph (t j)) Sum.inl
      ((c.dom.relabel (Sum.inl ∘ Sum.inr)) ⊓
        (c.op f).relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))

variable {c}
lemma unique (h : Presents c C) {x a b} (ha : C x a) (hb : C x b) : a = b :=
  (h.equal ha hb).mp ((h.equal ha ha).mpr rfl)

lemma bindArgs_spec (h : Presents c C)
    (g : Fin n → K.Formula ((α × Fin d) ⊕ Fin d)) (r : α × Fin d → β)
    (q : K.Formula (β ⊕ (Fin n × Fin d))) (v : β → M) (a : Fin n → N)
    (ih : ∀ j y, (g j).Realize (Sum.elim (v ∘ r) y) ↔ C y (a j))
    {P : Prop} (hq : ∀ x : Fin n → Fin d → M, (∀ j, C (x j) (a j)) →
      (q.Realize (Sum.elim v (Function.uncurry x)) ↔ P)) :
    (bindArgs g r q).Realize v ↔ P := by
  rw [bindArgs, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel]
  have aux (x : Fin n × Fin d → M) (j : Fin n) :
      Sum.elim v x ∘ Sum.elim (Sum.inl ∘ r) (fun l => Sum.inr (j,l)) =
        Sum.elim (v ∘ r) (fun l => x (j,l)) := by funext b; cases b <;> rfl
  simp only [aux, ih]
  constructor
  · rintro ⟨x,hx,hq'⟩
    exact (hq (Function.curry x) hx).mp hq'
  · intro hp
    choose x hx using fun j => h.onto (a j)
    exact ⟨Function.uncurry x, hx, (hq x hx).mpr hp⟩

lemma graph_spec (h : Presents c C) (x : α → Fin d → M) (a : α → N)
    (hx : ∀ j, C (x j) (a j)) (t : L.Term α) (y : Fin d → M) :
    (c.graph t).Realize (Sum.elim (Function.uncurry x) y) ↔ C y (t.realize a) := by
  induction t generalizing y with
  | var j =>
    rw [graph, Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    have e : Sum.elim (Function.uncurry x) y ∘
        Sum.elim (fun l => Sum.inl (j,l)) Sum.inr = Sum.elim (x j) y := by
      funext l; cases l <;> rfl
    rw [e, Sum.elim_comp_inr, h.domain]
    constructor
    · rintro ⟨⟨b,hb⟩,he⟩
      rwa [Term.realize_var, (h.equal (hx j) hb).mp he]
    · exact fun hy => ⟨⟨_,hy⟩,(h.equal (hx j) hy).mpr rfl⟩
  | func f t ih =>
    rw [graph, Term.realize_func]
    apply bindArgs_spec h _ _ _ _ (fun j => (t j).realize a) ih
    intro b hb
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
    have e : Sum.elim (Sum.elim (Function.uncurry x) y) (Function.uncurry b) ∘
        Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim (Function.uncurry b) y := by
      funext l; cases l <;> rfl
    rw [e]
    change c.dom.Realize y ∧ _ ↔ _
    rw [h.domain]
    constructor
    · rintro ⟨⟨z,hz⟩,he⟩
      rwa [(h.func f b _ hb hz).mp he]
    · exact fun hy => ⟨⟨_,hy⟩,(h.func f b _ hb hy).mpr rfl⟩

def splitLast : ((α ⊕ Fin (n+1)) × Fin d) → ((α ⊕ Fin n) × Fin d) ⊕ Fin d
  | (.inl j,l) => .inl (.inl j,l)
  | (.inr j,l) => Fin.lastCases (.inr l) (fun k => .inl (.inr k,l)) j

def bd (c : Code K L d) : ∀ {n}, L.BoundedFormula α n → K.Formula ((α ⊕ Fin n) × Fin d)
  | _, .falsum => ⊥
  | _, .equal t r => bindArgs (n := 2) (fun j => c.graph (![t,r] j)) id
      (c.eq.relabel (Sum.elim (fun l => Sum.inr (0,l)) (fun l => Sum.inr (1,l))))
  | _, .rel r t => bindArgs (fun j => c.graph (t j)) id ((c.rel r).relabel Sum.inr)
  | _, .imp p q => (c.bd p).imp (c.bd q)
  | _, .all p => Formula.iAlls _ ((c.dom.relabel Sum.inr).imp ((c.bd p).relabel splitLast))

lemma bd_spec (h : Presents c C) (x : α → Fin d → M) (a : α → N)
    (hx : ∀ j, C (x j) (a j)) (p : L.BoundedFormula α n)
    (y : Fin n → Fin d → M) (b : Fin n → N) (hy : ∀ j, C (y j) (b j)) :
    (c.bd p).Realize (Function.uncurry (Sum.elim x y)) ↔ p.Realize a b := by
  have aux {n} {y : Fin n → Fin d → M} {b : Fin n → N} (hy : ∀ j, C (y j) (b j)) :
      ∀ j, C (Sum.elim x y j) (Sum.elim a b j) := by
    rintro (j|j); exact hx j; exact hy j
  induction p with
  | falsum => rfl
  | equal t r =>
    rw [bd]
    apply bindArgs_spec h _ _ _ _ (fun j : Fin 2 => (![t,r] j).realize (Sum.elim a b))
      (fun j => graph_spec h _ _ (aux hy) (![t,r] j))
    intro l hl
    rw [Formula.realize_relabel]
    have e : Sum.elim (Function.uncurry (Sum.elim x y)) (Function.uncurry l) ∘
        Sum.elim (fun i => Sum.inr (0,i)) (fun i => Sum.inr (1,i)) = Sum.elim (l 0) (l 1) := by
      funext j; cases j <;> rfl
    rw [e]
    exact h.equal (hl 0) (hl 1)
  | rel r t =>
    rw [bd]
    apply bindArgs_spec h _ _ _ _ (fun j => (t j).realize (Sum.elim a b))
      (fun j => graph_spec h _ _ (aux hy) (t j))
    intro l hl
    rw [Formula.realize_relabel, Sum.elim_comp_inr]
    exact h.relation r l _ hl
  | imp p q ip iq =>
    rw [bd, Formula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ip y b hy) (iq y b hy)
  | @all m p ih =>
    rw [bd, Formula.realize_iAlls, BoundedFormula.realize_all]
    simp only [Formula.realize_imp, Formula.realize_relabel, Sum.elim_comp_inr, h.domain]
    have step (l : Fin d → M) (z : N) (hl : C l z) :
        (c.bd p).Realize (Sum.elim (Function.uncurry (Sum.elim x y)) l ∘ splitLast) ↔
          p.Realize a (Fin.snoc b z) := by
      have e : Sum.elim (Function.uncurry (Sum.elim x y)) l ∘ splitLast =
          Function.uncurry (Sum.elim x (Fin.snoc y l)) := by
        funext j
        rcases j with ⟨j|j,k⟩
        · rfl
        · cases j using Fin.lastCases <;> simp [splitLast, Function.uncurry]
      rw [e]
      apply ih
      intro j
      cases j using Fin.lastCases <;> simp [hl,hy]
    constructor
    · intro H z
      obtain ⟨l,hl⟩ := h.onto z
      exact (step l z hl).mp (H l ⟨z,hl⟩)
    · rintro H l ⟨z,hl⟩
      exact (step l z hl).mpr (H z)

def formula (c : Code K L d) (p : L.Formula α) : K.Formula (α × Fin d) :=
  (c.bd p).relabel (fun j => (Sum.elim id Fin.elim0 j.1,j.2))

lemma formula_spec (h : Presents c C) (p : L.Formula α)
    (x : α → Fin d → M) (a : α → N) (hx : ∀ j, C (x j) (a j)) :
    (c.formula p).Realize (Function.uncurry x) ↔ p.Realize a := by
  rw [formula, Formula.realize_relabel]
  have e : Function.uncurry x ∘ (fun j : (α ⊕ Fin 0) × Fin d =>
      (Sum.elim id Fin.elim0 j.1,j.2)) = Function.uncurry (Sum.elim x Fin.elim0) := by
    funext j
    rcases j with ⟨j|j,k⟩
    · rfl
    · exact j.elim0
  rw [e]
  exact bd_spec h x a hx p _ _ (fun j => j.elim0)
end Code

theorem translate : translateType.{u,v,w,z,i} := by
  intro K L d c α p
  exact ⟨c.formula p, fun h x a hx => Code.formula_spec h p x a hx⟩

open Valued hiding divLanguage divStructure signature threeSorted denefPas
namespace Atoms
abbrev T (α : Type*) := divLanguage.Term α
abbrev Z : T α := .func ringFunc.zero Fin.elim0
abbrev O : T α := .func ringFunc.one Fin.elim0
abbrev mul (x y : T α) : T α := .func ringFunc.mul ![x,y]
abbrev add (x y : T α) : T α := .func ringFunc.add ![x,y]
abbrev neg (x : T α) : T α := .func ringFunc.neg (fun _ => x)
def dv (x y : T α) : divLanguage.Formula α := Relations.formula₂ (L := divLanguage) Binary.symbol x y
def ve (x y : T α) := dv x y ⊓ dv y x
def re (x y : T α) := (dv (add x (neg y)) O).not
abbrev arg (j : Fin n) : T ((Fin n × Fin 1) ⊕ Fin 1) := .var (.inl (j,0))
abbrev out : T ((Fin n × Fin 1) ⊕ Fin 1) := .var (.inr 0)
abbrev lhs : T (Fin 1 ⊕ Fin 1) := .var (.inl 0)
abbrev rhs : T (Fin 1 ⊕ Fin 1) := .var (.inr 0)

def gc : Code divLanguage orderedGroup 1 where
  dom := ((Term.var 0).equal Z).not
  eq := ve lhs rhs
  op := fun {n} f => match n,f with
    | _, .zero => ve O out
    | _, .add => ve (mul (arg 0) (arg 1)) out
    | _, .neg => ve (mul (arg 0) out) O
  rel := fun {n} r => match n,r with
    | _, .symbol => dv (.var (0,0)) (.var (1,0))

def rc : Code divLanguage pureRing 1 where
  dom := dv O (.var 0)
  eq := re lhs rhs
  op := fun {n} f => match n,f with
    | _, .zero => re Z out
    | _, .one => re O out
    | _, .add => re (add (arg 0) (arg 1)) out
    | _, .mul => re (mul (arg 0) (arg 1)) out
    | _, .neg => re (neg (arg 0)) out
  rel := fun r => Empty.elim r

def uc : Code divLanguage pureGroup 1 where
  dom := ve O (.var 0)
  eq := lhs.equal rhs
  op := fun {n} f => match n,f with
    | _, .zero => O.equal out
    | _, .add => (mul (arg 0) (arg 1)).equal out
    | _, .neg => (mul (arg 0) out).equal O
  rel := fun r => Empty.elim r

variable {F : Type w} [Field F] (A : ValuationSubring F)

lemma dv_iff (x y : T α) (v : α → F) :
    letI := divStructure A
    (dv x y).Realize v ↔ Valued.value A (x.realize v) ≤ Valued.value A (y.realize v) :=
  by letI := divStructure A; rw [dv, Formula.realize_rel₂]; exact divides_iff_value_le A (x.realize v) (y.realize v)

lemma ve_iff (x y : T α) (v : α → F) :
    letI := divStructure A
    (ve x y).Realize v ↔ Valued.value A (x.realize v) = Valued.value A (y.realize v) := by
  letI := divStructure A
  rw [ve, Formula.realize_inf, dv_iff, dv_iff, le_antisymm_iff]

lemma re_iff (x y : T α) (v : α → F)  :
    letI := divStructure A
    x.realize v ∈ A → y.realize v ∈ A →
    ((re x y).Realize v ↔ Valued.residue A (x.realize v) = Valued.residue A (y.realize v)) := by
  letI := divStructure A
  intro hx hy
  rw [re, Formula.realize_not, dv_iff, not_le]
  change Valued.value A 1 < Valued.value A (x.realize v + - y.realize v) ↔ _ 
  rw [value_one, ← sub_eq_add_neg]
  exact (residue_eq_iff A ⟨_,hx⟩ ⟨_,hy⟩).symm

lemma gammaCode :
    letI := divStructure A
    letI := orderedModel (Valued.Gamma A)
    Presents gc (gammaRep A) := by
  letI := divStructure A
  letI := orderedModel (Valued.Gamma A)
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := finiteValue_surjective A a
    exact ⟨fun _ => x, value_unit A x⟩
  · intro x
    change x 0 ≠ 0 ↔ ∃ a : Valued.Gamma A, Valued.value A (x 0) = ↑a
    rw [Ne, ← value_eq_top_iff A]
    cases Valued.value A (x 0) <;> simp
  · intro x y a b ha hb
    rw [show gc.eq = ve lhs rhs from rfl, ve_iff]
    change Valued.value A (x 0) = Valued.value A (y 0) ↔ _
    rw [show Valued.value A (x 0) = ↑a from ha, show Valued.value A (y 0) = ↑b from hb, WithTop.coe_eq_coe]
  · intro n f x a y b hx hy
    change GroupOp n at f
    unfold gammaRep at hx hy
    cases f with
    | zero =>
      refine (ve_iff A O out _).trans ?_
      change Valued.value A 1 = Valued.value A (y 0) ↔ (0 : Valued.Gamma A) = b
      rw [value_one, hy, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    | add =>
      refine (ve_iff A (mul (arg 0) (arg 1)) out _).trans ?_
      change Valued.value A (x 0 0 * x 1 0) = Valued.value A (y 0) ↔ a 0 + a 1 = b
      rw [value_mul, hx, hx, hy, ← WithTop.coe_add, WithTop.coe_eq_coe]
    | neg =>
      refine (ve_iff A (mul (arg 0) out) O _).trans ?_
      change Valued.value A (x 0 0 * y 0) = Valued.value A 1 ↔ -a 0 = b
      rw [value_mul, hx, hy, value_one, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_eq_coe, neg_eq_iff_add_eq_zero]
  · intro n r x a hx
    change Binary n at r
    cases r
    change Valued.Divides A (x 0 0) (x 1 0) ↔ a 0 ≤ a 1
    unfold gammaRep at hx
    rw [divides_iff_value_le, hx, hx, WithTop.coe_le_coe]

lemma residueCode :
    letI := divStructure A
    letI := pureModel (Valued.Residue A)
    Presents rc (residueRep A) := by
  letI := divStructure A
  letI := pureModel (Valued.Residue A)
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
    exact ⟨fun _ => x, x.property, residue_integral A x⟩
  · intro x
    change Valued.Divides A 1 (x 0) ↔ ∃ a, x 0 ∈ A ∧ Valued.residue A (x 0) = a
    simp [divides_iff_value_le, mem_iff_value_nonneg]
  · intro x y a b ha hb
    refine (re_iff A lhs rhs (Sum.elim x y) ha.1 hb.1).trans ?_
    exact iff_of_eq (congrArg₂ Eq ha.2 hb.2)
  · intro n f x a y b hx hy
    let l (j : Fin n) : A := ⟨x j 0,(hx j).1⟩
    have hl (j : Fin n) : Valued.residue A (l j) = a j := (hx j).2
    obtain ⟨hz,ho,har⟩ := residue_arithmetic A
    change ringFunc n at f
    cases f with
    | zero =>
      refine (re_iff A Z out (Sum.elim (Function.uncurry x) y) A.zero_mem hy.1).trans ?_
      exact iff_of_eq (congrArg₂ Eq hz hy.2)
    | one =>
      refine (re_iff A O out (Sum.elim (Function.uncurry x) y) A.one_mem hy.1).trans ?_
      exact iff_of_eq (congrArg₂ Eq ho hy.2)
    | add =>
      refine (re_iff A (add (arg 0) (arg 1)) out (Sum.elim (Function.uncurry x) y)
        (A.add_mem _ _ (hx 0).1 (hx 1).1) hy.1).trans ?_
      exact iff_of_eq (congrArg₂ Eq ((har (l 0) (l 1)).1.trans
        (congrArg₂ (· + ·) (hl 0) (hl 1))) hy.2)
    | mul =>
      refine (re_iff A (mul (arg 0) (arg 1)) out (Sum.elim (Function.uncurry x) y)
        (A.mul_mem _ _ (hx 0).1 (hx 1).1) hy.1).trans ?_
      exact iff_of_eq (congrArg₂ Eq ((har (l 0) (l 1)).2.1.trans
        (congrArg₂ (· * ·) (hl 0) (hl 1))) hy.2)
    | neg =>
      refine (re_iff A (neg (arg 0)) out (Sum.elim (Function.uncurry x) y) (A.neg_mem _ (hx 0).1) hy.1).trans ?_
      exact iff_of_eq (congrArg₂ Eq ((har (l 0) (l 0)).2.2.trans
        (congrArg Neg.neg (hl 0))) hy.2)
  · intro _ r
    exact Empty.elim r

lemma unitsCode :
    letI := divStructure A
    letI := groupModel Aˣ
    Presents uc (unitRep A) := by
  letI := divStructure A
  letI := groupModel Aˣ
  have inj (x y : Aˣ) : (x : F) = (y : F) ↔ x = y :=
    ⟨fun e => Units.ext (Subtype.ext e),fun e => by rw [e]⟩
  constructor
  · exact fun a => ⟨fun _ => a,rfl⟩
  · intro x
    refine (ve_iff A O (.var 0) x).trans ?_
    change Valued.value A 1 = Valued.value A (x 0) ↔ ∃ a : Aˣ, x 0 = (a : F)
    rw [value_one, eq_comm]
    constructor
    · intro h
      let z : A := ⟨x 0,(mem_iff_value_nonneg A _).mpr h.ge⟩
      obtain ⟨a,ha⟩ := (unitTest A z).mpr h
      exact ⟨a,congrArg (fun v : A => (v : F)) ha.symm⟩
    · rintro ⟨a,e⟩
      rw [e]
      exact (unitTest A _).mp a.isUnit
  · intro x y a b hx hy
    change x 0 = y 0 ↔ a = b
    unfold unitRep at hx hy
    rw [hx,hy,inj]
  · intro n f x a y b hx hy
    unfold unitRep at hx hy
    change GroupOp n at f
    cases f with
    | zero =>
      change (1 : F) = y 0 ↔ (1 : Aˣ) = b
      rw [hy]
      exact inj 1 b
    | add =>
      change x 0 0 * x 1 0 = y 0 ↔ a 0 * a 1 = b
      rw [hx,hx,hy]
      exact inj (a 0 * a 1) b
    | neg =>
      change x 0 0 * y 0 = 1 ↔ (a 0)⁻¹ = b
      rw [hx,hy, inv_eq_iff_mul_eq_one]
      exact inj (a 0 * b) 1
  · intro _ r
    exact Empty.elim r
end Atoms
open Atoms

theorem quotients : quotientsType.{w} :=
  ⟨gc,rc,uc,fun A => ⟨gammaCode A,residueCode A,unitsCode A⟩⟩

section Transfer
variable {M' : Type u} {N' : Type v} {J : Language.{0,0}}
    [J.Structure M] [J.Structure M'] [L.Structure N'] {c : Code J L d}
    {D : (Fin d → M') → N' → Prop}

lemma sideSentence (h : Presents c C) (p : L.Sentence) :
    M ⊨ (c.formula p).relabel (fun j => (j.1 : Empty)) ↔ N ⊨ p := by
  change Formula.Realize _ (default : Empty → M) ↔ Formula.Realize p default
  rw [Formula.realize_relabel]
  have e : (default : Empty → M) ∘ (fun j : Empty × Fin d => j.1) =
      Function.uncurry (fun j : Empty => j.elim : Empty → Fin d → M) := by
    funext j; exact j.1.elim
  rw [e]
  exact Code.formula_spec h p _ _ (fun j => j.elim)

lemma sideEquiv (h : Presents c C) (h' : Presents c D) (e : M ≅[J] M') :
    N ≅[L] N' := by
  apply elementarilyEquivalent_iff.mpr
  intro p
  let q := (c.formula p).relabel (fun j => (j.1 : Empty))
  exact (sideSentence h p).symm.trans ((elementarilyEquivalent_iff.mp e q).trans (sideSentence h' p))

lemma sideMap (h : Presents c C) (h' : Presents c D) {f : M → M'} (e : Preserves J f)
    (g : N → N') (hg : ∀ x a, C x a → D (f ∘ x) (g a)) : Preserves L g := by
  intro n p a
  choose x hx using fun j => h.onto (a j)
  let E := Fintype.equivFin (Fin n × Fin d)
  have he := e _ ((c.formula p).relabel E) (Function.uncurry x ∘ E.symm)
  simp only [Formula.realize_relabel, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id] at he
  exact (Code.formula_spec h p x a hx).symm.trans
    (he.trans (Code.formula_spec h' p (fun j => f ∘ x j) (g ∘ a) (fun j => hg _ _ (hx j))))
end Transfer

theorem transfer : transferType.{w,z} := by
  intro F _ A E _ B
  letI := divStructure A
  letI := divStructure B
  letI := orderedModel (Valued.Gamma A)
  letI := orderedModel (Valued.Gamma B)
  letI := pureModel (Valued.Residue A)
  letI := pureModel (Valued.Residue B)
  refine ⟨fun e => ⟨sideEquiv (gammaCode A) (gammaCode B) e,
    sideEquiv (residueCode A) (residueCode B) e⟩, ?_⟩
  intro f h e
  obtain ⟨_,_,_,_,_,_,hv,hr⟩ := side_embeddings h
  constructor
  · apply sideMap (gammaCode A) (gammaCode B) e
    intro x a ha
    unfold gammaRep at *
    rw [Function.comp_apply, ← hv, ha]
    rfl
  · apply sideMap (residueCode A) (residueCode B) e
    intro x a ha
    exact ⟨(h.mem_iff _).mp ha.1,(hr _).symm.trans (congrArg _ ha.2)⟩

open Filter Set FirstOrder.Language.Structure
open private finiteWitness from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes

lemma tupleLimit [Nonempty M] {κ : Cardinal.{l}} (hs : IsSaturated K M κ)
    (b : α → M) (hb : HasCardinalLT α κ) (U : Ultrafilter β) (x : β → Fin d → M) :
    ∃ y : Fin d → M, ∀ p : K.Formula (α ⊕ Fin d),
      p.Realize (Sum.elim b y) ↔ ∀ᶠ j in U.toFilter, p.Realize (Sum.elim b (x j)) := by
  let A := Set.range b
  let D := fun _ : β => M
  let Y := U.toFilter.Product D
  let : K[[A]].Structure Y := Ultraproduct.«structure» (L := K[[A]]) (u := U) (M := D)
  have ha : HasCardinalLT A κ := hb.of_surjective (rangeFactorization b)
    rangeFactorization_surjective
  have : Y ⊨ namedTheory K A := by
    constructor
    intro p hp
    exact (Ultraproduct.sentence_realize (M := D) (u := U) p).mpr (Eventually.of_forall fun _ => hp)
  let a : Fin d → Y := fun i => Sorted.classOf U.toFilter (D := D) (fun j => x j i)
  obtain ⟨y,hy⟩ := hs.realizeTuple A ha d ((namedTheory K A).typeOf a)
  refine ⟨y, fun p => ?_⟩
  let r : α ⊕ Fin d → A ⊕ Fin d := Sum.map (rangeFactorization b) id
  let q : K[[A]].Formula (Fin d) := BoundedFormula.constantsVarsEquiv.symm (p.relabel r)
  have aux (t : Fin d → M) : q.Realize t ↔ p.Realize (Sum.elim b t) := by
    refine (variablesToNames (L := K) t default (p.relabel r)).trans ?_
    refine Formula.realize_relabel.trans ?_
    have E : Sum.elim (fun j : A => (↑(K.con j) : M)) t ∘ r = Sum.elim b t := by
      funext j; cases j <;> rfl
    rw [E]
  rw [← aux y, ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory K A), hy,
    Theory.CompleteType.formula_mem_typeOf]
  exact (Ultraproduct.realize_formula_cast (u := U) (M := D) q (fun i j => x j i)).trans
    (eventually_congr (Eventually.of_forall fun i => aux (x i)))

lemma presentationLimit [Nonempty M] [Nonempty N] {κ : Cardinal.{i}} (hs : IsSaturated K M κ)
    (P : Set M) (hp : HasCardinalLT P κ) {c : Code K[[P]] L d} (h : Presents c C)
    (A : Set N) (ha : HasCardinalLT A κ) (U : Ultrafilter β) (x : β → Fin 1 → N) :
    ∃ y : Fin 1 → N, ∀ p : L[[A]].Formula (Fin 1),
      p.Realize y ↔ ∀ᶠ j in U.toFilter, p.Realize (x j) := by
  choose r hr using h.onto
  let b : P ⊕ (A × Fin d) → M := Sum.elim Subtype.val (fun j => r j.1.val j.2)
  have hb : HasCardinalLT (P ⊕ (A × Fin d)) κ :=
    (hasCardinalLT_sum_iff _ _ _ hs.1).mpr
      ⟨hp,hasCardinalLT_prod hs.1 ha (hasCardinalLT_of_finite _ _ hs.1)⟩
  obtain ⟨t,ht⟩ := tupleLimit hs b hb U (fun j => r (x j 0))
  have lim {γ : Type z} (q : K[[P]].Formula γ) (s : γ → (A × Fin d) ⊕ Fin d) :
      q.Realize (Sum.elim (fun j : A × Fin d => r j.1.val j.2) t ∘ s) ↔
      ∀ᶠ j in U.toFilter, q.Realize
        (Sum.elim (fun j : A × Fin d => r j.1.val j.2) (r (x j 0)) ∘ s) := by
    let g : P ⊕ γ → (P ⊕ (A × Fin d)) ⊕ Fin d :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ s)
    let ψ : K.Formula (P ⊕ γ) := BoundedFormula.constantsVarsEquiv q
    have aux (w : Fin d → M) : (ψ.relabel g).Realize (Sum.elim b w) ↔
        q.Realize (Sum.elim (fun j : A × Fin d => r j.1.val j.2) w ∘ s) := by
      rw [Formula.realize_relabel]
      have e : Sum.elim b w ∘ g = Sum.elim (fun a : P => a.val)
          (Sum.elim (fun j : A × Fin d => r j.1.val j.2) w ∘ s) := by
        funext i
        rcases i with i|i
        · rfl
        · simp only [g, Function.comp_apply, Sum.elim_inr]
          cases s i <;> rfl
      rw [e]
      exact namesToVariables (L := K) _ default q
    exact (aux t).symm.trans ((ht _).trans (eventually_congr (Eventually.of_forall fun _ => aux _)))
  have hd : c.dom.Realize t := by
    have l := lim (c.dom.relabel (Sum.inr : Fin d → (A × Fin d) ⊕ Fin d)) id
    simp only [Formula.realize_relabel, Function.comp_def, id_eq, Sum.elim_inr] at l
    exact l.mpr (Eventually.of_forall fun j => (h.domain _).mpr ⟨_,hr (x j 0)⟩)
  obtain ⟨a,ha'⟩ := (h.domain _).mp hd
  refine ⟨fun _ => a,fun p => ?_⟩
  let ψ : L.Formula (A ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv p
  let g : ((A ⊕ Fin 1) × Fin d) → (A × Fin d) ⊕ Fin d :=
    fun j => Sum.elim (fun l => Sum.inl (l,j.2)) (fun _ => Sum.inr j.2) j.1
  have aux (y : Fin 1 → N) (w : Fin d → M) (hw : C w (y 0)) :
      (c.formula ψ).Realize (Sum.elim (fun j : A × Fin d => r j.1.val j.2) w ∘ g) ↔
        p.Realize y := by
    let l : A ⊕ Fin 1 → Fin d → M := Sum.elim (fun i => r i.val) (fun _ => w)
    have e : Sum.elim (fun j : A × Fin d => r j.1.val j.2) w ∘ g = Function.uncurry l := by
      funext j; rcases j with ⟨j|j,k⟩ <;> rfl
    rw [e]
    refine (Code.formula_spec h ψ l (Sum.elim Subtype.val y) ?_).trans
      (namesToVariables (L := L) y default p)
    rintro (j|j)
    · exact hr _
    · rw [Subsingleton.elim j 0]; exact hw
  exact (aux _ t ha').symm.trans ((lim _ g).trans
    (eventually_congr (Eventually.of_forall fun j => aux _ _ (hr (x j 0)))))

theorem definable : definableType.{u,v,w,z,i} := by
  intro K M _ _ κ hs P hp L N _ _ d c C h
  change IsSaturated K M κ at hs
  refine ⟨hs.1, ?_⟩
  intro A ha p
  let s := Formula.equivSentence ⁻¹' p.toTheory
  have hsat : IsPartialTypeOver L A s := by
    apply p.isMaximal.1.mono
    exact Set.union_subset p.subset (Set.image_preimage_subset _ _)
  choose x hx using finiteWitness L[[A]] N s hsat
  obtain ⟨y,hy⟩ := presentationLimit hs P hp h A ha (Ultrafilter.of atTop) x
  have sub : p.toTheory ⊆ ((namedTheory L A).typeOf y).toTheory := by
    intro φ hφ
    obtain ⟨q,rfl⟩ := Formula.equivSentence.surjective φ
    apply Theory.CompleteType.formula_mem_typeOf.mpr
    exact (hy q).mpr ((Sorted.eventual_mem (⟨q,hφ⟩ : s)).mono fun i hi => hx i _ hi)
  refine ⟨y,SetLike.ext fun φ => ⟨fun hφ => ?_, fun hφ => sub hφ⟩⟩
  by_contra hn
  exact ((((namedTheory L A).typeOf y).not_mem_iff φ).mp
    (sub ((p.not_mem_iff φ).mpr hn))) hφ

lemma saturatedPresentation [Nonempty M] [Nonempty N] {κ : Cardinal.{i}}
    (hs : IsSaturated K M κ) {c : Code K L d} (h : Presents c C) :
    IsSaturated L N κ := by
  let P : Set M := ∅
  let j := K.lhomWithConstants P
  let c' : Code K[[P]] L d := ⟨j.onFormula c.dom,j.onFormula c.eq,
    fun f => j.onFormula (c.op f),fun r => j.onFormula (c.rel r)⟩
  have h' : Presents c' C := by
    refine ⟨h.onto,fun x => ?_, fun hx hy => ?_,fun {_} f x a {_ _} hx hy => ?_,fun r x a hx => ?_⟩
    · exact (j.realize_onFormula _).trans (h.domain x)
    · exact (j.realize_onFormula _).trans (h.equal hx hy)
    · exact (j.realize_onFormula _).trans (h.func f x a hx hy)
    · exact (j.realize_onFormula _).trans (h.relation r x a hx)
  exact definable hs P (hasCardinalLT_of_finite _ _ hs.1) h'

theorem saturation : saturationType.{w,i} := by
  intro F _ A κ
  letI := divStructure A
  letI := orderedModel (Valued.Gamma A)
  letI := pureModel (Valued.Residue A)
  letI := groupModel Aˣ
  intro hs
  change IsSaturated divLanguage F κ at hs
  exact ⟨saturatedPresentation hs (gammaCode A),saturatedPresentation hs (residueCode A),
    saturatedPresentation hs (unitsCode A)⟩

namespace Axioms
open FirstOrder.Ring
variable {F : Type w}

def close (p : divLanguage.Formula (Fin n)) : divLanguage.Sentence :=
  (BoundedFormula.relabel Sum.inr p).alls

lemma close_iff [divLanguage.Structure F] (p : divLanguage.Formula (Fin n)) :
    F ⊨ close p ↔ ∀ x : Fin n → F, p.Realize x := by
  simp only [close, Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr p

def laws : divLanguage.Formula (Fin 2) :=
  let x : T (Fin 2) := .var 0
  let y : T (Fin 2) := .var 1
  dv O Z ⊓ (dv O O ⊓ ((dv O x ⊓ dv O y).imp (dv O (add x y) ⊓ dv O (mul x y)) ⊓
    ((dv O x).imp (dv O (neg x)) ⊓ ((dv O x ⊔ dv x O) ⊓
    ((dv Z y).iff (y.equal Z) ⊓ (x.equal Z).not.imp ((dv x (mul x y)).iff (dv O y)))))))

def nontriv : divLanguage.Sentence := (close (dv O (.var (0 : Fin 1)))).not

def pairRel (R : Interpretation Binary F) (x y : F) := R Binary.symbol ![x,y]

def Rules [Field F] (D : F → F → Prop) :=
  ∀ x y, D 1 0 ∧ D 1 1 ∧ (D 1 x ∧ D 1 y → D 1 (x+y) ∧ D 1 (x*y)) ∧
    (D 1 x → D 1 (-x)) ∧ (D 1 x ∨ D x 1) ∧ (D 0 y ↔ y = 0) ∧
    (x ≠ 0 → (D x (x*y) ↔ D 1 y))

lemma laws_iff [Field F] (R : Interpretation Binary F) :
    letI := model R
    F ⊨ close laws ↔ Rules (pairRel R) := by
  letI := model R
  rw [close_iff]
  simp only [laws, Formula.realize_inf, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_iff, Formula.realize_equal, Formula.realize_not, dv, Formula.realize_rel₂]
  exact ⟨fun h x y => h ![x,y],fun h x => h (x 0) (x 1)⟩

lemma valuationRules [Field F] (A : ValuationSubring F) : Rules (Valued.Divides A) := by
  have mem (x : F) : Valued.Divides A 1 x ↔ x ∈ A := by
    rw [divides_iff_value_le,value_one,mem_iff_value_nonneg]
  intro x y
  simp only [mem]
  refine ⟨A.zero_mem,A.one_mem,fun ⟨a,b⟩ => ⟨A.add_mem _ _ a b,A.mul_mem _ _ a b⟩,
    A.neg_mem _, ?_,zeroDivides A y,fun hx => ?_⟩
  · by_cases h : x = 0
    · exact .inl (h.symm ▸ A.zero_mem)
    · rw [divides_iff_div_mem h,one_div]
      exact A.mem_or_inv_mem x
  · rw [divides_iff_div_mem hx,mul_div_cancel_left₀ _ hx]

lemma recover [Field F] {D : F → F → Prop} (h : Rules D) :
    ∃ A : ValuationSubring F, ∀ x y, D x y ↔ Valued.Divides A x y := by
  let A : ValuationSubring F := {
    carrier := {x | D 1 x}
    zero_mem' := (h 0 0).1
    one_mem' := (h 0 0).2.1
    add_mem' := fun {x y} a b => ((h x y).2.2.1 ⟨a,b⟩).1
    mul_mem' := fun {x y} a b => ((h x y).2.2.1 ⟨a,b⟩).2
    neg_mem' := fun {x} => (h x x).2.2.2.1
    mem_or_inv_mem' := by
      intro x
      by_cases hx : x = 0
      · subst x; exact .inl (h 0 0).1
      · refine ((h x x).2.2.2.2.1).imp_right fun e => ?_
        apply ((h x x⁻¹).2.2.2.2.2.2 hx).mp
        rwa [mul_inv_cancel₀ hx] }
  refine ⟨A,fun x y => ?_⟩
  by_cases hx : x = 0
  · subst x; rw [zeroDivides]; exact (h 0 y).2.2.2.2.2.1
  · rw [divides_iff_div_mem hx]
    change D x y ↔ D 1 (y/x)
    simpa only [mul_div_cancel₀ _ hx, mul_div_cancel_left₀ _ hx, mul_div_assoc',
      mul_comm x y] using (h x (y/x)).2.2.2.2.2.2 hx

def fieldPart := (inclusion Binary).onTheory Theory.field

lemma asField [S : divLanguage.Structure F] (h : F ⊨ fieldPart) :
    ∃ (_ : Field F) (R : Interpretation Binary F), S = model R := by
  letI := (inclusion Binary).reduct F
  have : F ⊨ Theory.field := ((inclusion Binary).onTheory_model _).mp h
  letI := FirstOrder.Field.fieldOfModelField F
  letI := FirstOrder.Field.compatibleRingOfModelField F
  refine ⟨inferInstance,@S.RelMap,?_⟩
  apply Structure.ext
  · funext n f x
    change ringFunc n at f
    cases f
    · exact CompatibleRing.funMap_add x
    · exact CompatibleRing.funMap_mul x
    · exact CompatibleRing.funMap_neg x
    · exact CompatibleRing.funMap_zero x
    · exact CompatibleRing.funMap_one x
  · rfl

def vf := fieldPart ∪ {close laws}
def roots := (inclusion Binary).onTheory
  (FirstOrder.Field.genericMonicPolyHasRoot '' {n | 0 < n})
def acvf := vf ∪ (roots ∪ {nontriv})

lemma canonicalField [Field F] (A : ValuationSubring F) :
    letI := divStructure A
    F ⊨ vf := by
  letI := divStructure A
  letI := compatibleRingOfRing F
  have : (inclusion Binary).IsExpansionOn F := ⟨fun _ _ => rfl,fun r => Empty.elim r⟩
  apply Theory.model_union_iff.mpr
  refine ⟨((inclusion Binary).onTheory_model _).mpr inferInstance,?_⟩
  rw [Theory.model_iff]
  rintro _ (rfl : _ = _)
  exact (laws_iff (divRel A.valuation)).mpr (valuationRules A)

lemma vf_iff [S : divLanguage.Structure F] :
    F ⊨ vf ↔ ∃ (_ : Field F) (A : ValuationSubring F), S = divStructure A := by
  constructor
  · intro h
    obtain ⟨H,R,e⟩ := asField (Theory.model_union_iff.mp h).1
    subst S
    letI := model R
    obtain ⟨A,hA⟩ := recover ((laws_iff R).mp
      ((Theory.model_union_iff.mp h).2.realize_of_mem _ (Set.mem_singleton _)))
    refine ⟨H,A,?_⟩
    apply Structure.ext
    · rfl
    · funext n r x
      change Binary n at r
      cases r
      have e : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
      have hr := hA (x 0) (x 1)
      unfold pairRel at hr
      rw [e] at hr
      exact propext hr
  · rintro ⟨H,A,rfl⟩
    exact canonicalField A

lemma ac_iff [Field F] (A : ValuationSubring F) :
    letI := divStructure A
    F ⊨ acvf ↔ IsAlgClosed F ∧ ∃ x : F, x ∉ A := by
  letI := divStructure A
  letI := compatibleRingOfRing F
  have : (inclusion Binary).IsExpansionOn F := ⟨fun _ _ => rfl,fun r => Empty.elim r⟩
  rw [acvf,Theory.model_union_iff, and_iff_right (canonicalField A), Theory.model_union_iff,
    roots, LHom.onTheory_model]
  apply and_congr
  · simp only [Theory.model_iff, mem_image, forall_exists_index, and_imp, mem_ofPred_eq]
    constructor
    · intro h
      apply IsAlgClosed.of_exists_root
      intro p hm hi
      exact (FirstOrder.Field.realize_genericMonicPolyHasRoot _).mp
        (h _ _ (Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_irreducible hi)) rfl) ⟨p,hm,rfl⟩
    · intro H _ n hn e
      subst_vars
      apply (FirstOrder.Field.realize_genericMonicPolyHasRoot n).mpr
      rintro ⟨p,_,rfl⟩
      exact IsAlgClosed.exists_root p (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hn))
  · simp only [Theory.model_iff, Set.mem_singleton_iff, forall_eq, nontriv,
      Sentence.realize_not, close_iff, not_forall]
    have aux (x : Fin 1 → F) : (dv O (.var (0 : Fin 1))).Realize x ↔ x 0 ∈ A := by
      rw [dv_iff]
      change Valued.value A 1 ≤ Valued.value A (x 0) ↔ _
      rw [value_one,mem_iff_value_nonneg]
    simp only [aux]
    exact ⟨fun ⟨x,hx⟩ => ⟨_,hx⟩,fun ⟨x,hx⟩ => ⟨fun _ => x,hx⟩⟩
end Axioms
open Axioms

theorem fieldTheory : fieldTheoryType.{w} := by
  refine ⟨vf,acvf,fun F _ S => ⟨vf_iff,?_⟩⟩
  constructor
  · intro h
    obtain ⟨H,A,e⟩ := vf_iff.mp (Theory.model_union_iff.mp h).1
    subst S
    exact ⟨H,A,rfl,(ac_iff A).mp h⟩
  · rintro ⟨H,A,rfl,h⟩
    exact (ac_iff A).mpr h

namespace HenselScheme
open Polynomial
variable {R : Type*} [CommRing R]

def poly : ∀ n, (Fin (n+1) → R) → Polynomial R
  | 0, a => Polynomial.C (a 0)
  | n+1,a => X * poly n (a ∘ Fin.succ) + Polynomial.C (a 0)

lemma degree (a : Fin (n+1) → R) : (poly n a).natDegree ≤ n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_X_le (ih _)).trans
        (by rw [Nat.add_comm]))
    · simp

lemma represent (p : Polynomial R) (h : p.natDegree ≤ n) : ∃ a, poly n a = p := by
  induction n generalizing p with
  | zero => exact ⟨fun _ => p.coeff 0,(eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    refine ⟨Fin.cons (p.coeff 0) a,?_⟩
    rw [poly,show Fin.cons (p.coeff 0) a ∘ Fin.succ = a by funext i; simp,ha,
      Fin.cons_zero, X_mul_divX_add]

def horner (x : T α) : ∀ n, (Fin (n+1) → T α) → T α × T α
  | 0,a => (a 0,Z)
  | n+1,a =>
    let q := horner x n (a ∘ Fin.succ)
    (add (mul x q.1) (a 0),add q.1 (mul x q.2))

variable {F : Type w} [Field F] (A : ValuationSubring F)

lemma horner_eval (x : T α) (a : Fin (n+1) → T α) (v : α → F)
    (y : A) (b : Fin (n+1) → A) :
    letI := divStructure A
    x.realize v = (y : F) → (∀ j, (a j).realize v = (b j : F)) →
    (horner x n a).1.realize v = ↑((poly n b).eval y : A) ∧
    (horner x n a).2.realize v = ↑((derivative (poly n b)).eval y : A) := by
  letI := divStructure A
  intro hx ha
  induction n with
  | zero =>
    rw [horner,poly,eval_C,derivative_C,eval_zero]
    exact ⟨ha 0,rfl⟩
  | succ n ih =>
    obtain ⟨e,f⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun j => ha _)
    rw [horner,poly,derivative_add,derivative_mul,derivative_X,derivative_C,one_mul,add_zero,
      eval_add,eval_mul,eval_X,eval_C,eval_add,eval_mul,eval_X]
    exact ⟨congrArg₂ (· + ·) (congrArg₂ (· * ·) hx e) (ha 0),
      congrArg₂ (· + ·) e (congrArg₂ (· * ·) hx f)⟩

abbrev Vars (n : ℕ) := Fin (n+1) ⊕ Unit
def liftFormula (n : ℕ) : divLanguage.Formula (Vars n ⊕ Unit) :=
  let y : T (Vars n ⊕ Unit) := .var (.inr ())
  let a := fun j => Term.var (Sum.inl (Sum.inl j))
  dv O y ⊓ (re y (.var (.inl (.inr ()))) ⊓ (horner y n a).1.equal Z)

def test (n : ℕ) : divLanguage.Formula (Vars n) :=
  let x : T (Vars n) := .var (.inr ())
  let q := horner x n (fun j => .var (.inl j))
  (dv O x ⊓ Formula.iInf (fun j : Fin (n+1) => dv O (.var (.inl j)))).imp
    ((re q.1 Z ⊓ (re q.2 Z).not).imp ((liftFormula n).iExs Unit))

def ax (n : ℕ) : divLanguage.Sentence :=
  Formula.iAlls (Vars n) ((test n).relabel Sum.inr)

lemma integral (x : T α) (v : α → F) :
    letI := divStructure A
    (dv O x).Realize v ↔ x.realize v ∈ A := by
  letI := divStructure A
  rw [dv_iff,mem_iff_value_nonneg]
  change Valued.value A 1 ≤ _ ↔ _
  rw [value_one]

lemma lift_iff (v : Vars n → F) (x : A) (a : Fin (n+1) → A)
    (hx : v (.inr ()) = x) (ha : ∀ j, v (.inl j) = a j) :
    letI := divStructure A
    ((liftFormula n).iExs Unit).Realize v ↔ ∃ y : A,
      IsLocalRing.residue A y = IsLocalRing.residue A x ∧ (poly n a).eval y = 0 := by
  letI := divStructure A
  rw [Formula.realize_iExs]
  have aux (w : Unit → F) (y : A) (hy : w () = y) :
      (liftFormula n).Realize (Sum.elim v w) ↔
        IsLocalRing.residue A y = IsLocalRing.residue A x ∧ (poly n a).eval y = 0 := by
    have e := (horner_eval (α := Vars n ⊕ Unit) A (.var (.inr ())) (fun j => .var (.inl (.inl j)))
      (Sum.elim v w) y a hy ha).1
    rw [liftFormula,Formula.realize_inf,Formula.realize_inf,integral,Formula.realize_equal,e]
    have h : w () ∈ A := hy.symm ▸ y.property
    have h' : v (.inr ()) ∈ A := hx.symm ▸ x.property
    rw [re_iff (α := Vars n ⊕ Unit) A (.var (.inr ())) (.var (.inl (.inr ()))) (Sum.elim v w) h h']
    change w () ∈ A ∧ Valued.residue A (w ()) = Valued.residue A (v (.inr ())) ∧
      ↑((poly n a).eval y : A) = (0 : F) ↔ _
    rw [and_iff_right h,hy,hx,residue_integral,residue_integral]
    exact and_congr_right fun _ => ⟨fun e => Subtype.ext e,fun e => by rw [e];rfl⟩
  constructor
  · rintro ⟨w,hw⟩
    have h : w () ∈ A := (integral A _ _).mp (Formula.realize_inf.mp hw).1
    exact ⟨⟨_,h⟩,(aux w ⟨_,h⟩ rfl).mp hw⟩
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => y,(aux _ y rfl).mpr hy⟩

lemma test_iff (v : Vars n → F) (x : A) (a : Fin (n+1) → A)
    (hx : v (.inr ()) = x) (ha : ∀ j, v (.inl j) = a j) :
    letI := divStructure A
    (test n).Realize v ↔
      ((poly n a).map (IsLocalRing.residue A)).eval (IsLocalRing.residue A x) = 0 →
      (derivative ((poly n a).map (IsLocalRing.residue A))).eval (IsLocalRing.residue A x) ≠ 0 →
      ∃ y : A, IsLocalRing.residue A y = IsLocalRing.residue A x ∧ (poly n a).eval y = 0 := by
  letI := divStructure A
  have e := horner_eval (α := Vars n) A (.var (.inr ())) (fun j => .var (.inl j)) v x a hx ha
  have z (t : T (Vars n)) (b : A) (h : t.realize v = (b : F)) :
      (re t Z).Realize v ↔ IsLocalRing.residue A b = 0 := by
    rw [re_iff A t Z v (h.symm ▸ b.property) A.zero_mem,h,residue_integral]
    change _ = Valued.residue A 0 ↔ _
    rw [(residue_arithmetic A).1]
  rw [test,Formula.realize_imp,Formula.realize_inf,Formula.realize_iInf,Formula.realize_imp,
    Formula.realize_inf,Formula.realize_not,z _ _ e.1,z _ _ e.2,lift_iff A v x a hx ha,
    derivative_map,eval_map,eval_map,eval₂_at_apply,eval₂_at_apply]
  have h : v (.inr ()) ∈ A ∧ ∀ j, v (.inl j) ∈ A :=
    ⟨hx.symm ▸ x.property,fun j => (ha j).symm ▸ (a j).property⟩
  simp only [integral, Term.realize_var, h, forall_const, true_and, and_imp, ne_eq]

lemma ax_iff (n : ℕ) :
    letI := divStructure A
    F ⊨ ax n ↔ LiftThrough A n := by
  letI := divStructure A
  simp only [ax, Sentence.Realize, Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr]
  constructor
  · intro h p hp a
    obtain ⟨b,rfl⟩ := represent p hp
    obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
    let v : Vars n → F := Sum.elim (fun j => b j) (fun _ => x)
    exact (test_iff A v x b rfl (fun _ => rfl)).mp (h v)
  · intro h v
    by_cases e : v (.inr ()) ∈ A ∧ ∀ j, v (.inl j) ∈ A
    · let b : Fin (n+1) → A := fun j => ⟨_,e.2 j⟩
      exact (test_iff A v ⟨_,e.1⟩ b rfl (fun _ => rfl)).mpr (h _ (degree b) _)
    · rw [test,Formula.realize_imp]
      simp only [Formula.realize_inf,Formula.realize_iInf,integral,Term.realize_var]
      exact fun u => (e u).elim
end HenselScheme

theorem hensel : henselType.{w} := by
  refine ⟨HenselScheme.ax,?_⟩
  intro F _ A
  letI := divStructure A
  refine ⟨HenselScheme.ax_iff A,?_⟩
  rw [Theory.model_iff]
  constructor
  · intro h p
    exact (HenselScheme.ax_iff A _).mp (h _ (Set.mem_range_self p.natDegree)) p le_rfl
  · rintro h _ ⟨n,rfl⟩
    exact (HenselScheme.ax_iff A n).mpr (fun p _ => h p)

namespace Side
open Sorted VFSort
variable {flag : Bool} {s : VFSort} {V W : Type} {τ : V → VFSort} {σ : W → VFSort}
  {Γ : List VFSort}
abbrev Sig := ValuedSyntax.signature
abbrev ST (flag : Bool) (τ : V → VFSort) (s : VFSort) := Sorted.Term (Sig flag) τ s
abbrev SF (flag : Bool) (τ : V → VFSort) (Γ : List VFSort) :=
  Sorted.BFormula (Sig flag) τ Γ
abbrev ctx (flag : Bool) (τ : V → VFSort) (Γ : List VFSort) :=
  Sorted.context (L := Sig flag) τ Γ

structure View (flag : Bool) (L : Language.{0,0}) (s : VFSort) where
  func : ∀ {n}, L.Functions n → Func flag n (fun _ => s) s
  rel : ∀ {n}, L.Relations n → Rel n (fun _ => s)
  omitPoint : Option (Func flag 0 (fun _ => s) s)

def guard (D : View flag L s) (x : ST flag (ctx flag τ Γ) s) : SF flag τ Γ :=
  match D.omitPoint with
  | none => .top
  | some f => (Sorted.BFormula.eq x (.app f (fun j => Fin.elim0 j))).neg

def Inside (D : View flag L s) (B : Model (Sig flag)) (x : B.D s) :=
  ∀ f, D.omitPoint = some f → x ≠ B.func f (fun j => Fin.elim0 j)

structure Acts (D : View flag L s) (B : Model (Sig flag)) (e : N → B.D s) : Prop where
  inj : Function.Injective e
  image : ∀ x, Inside D B x ↔ ∃ y, x = e y
  func : ∀ {n} (f : L.Functions n) (v : Fin n → N),
    B.func (D.func f) (fun j => e (v j)) = e (Structure.funMap f v)
  rel : ∀ {n} (r : L.Relations n) (v : Fin n → N),
    B.rel (D.rel r) (fun j => e (v j)) ↔ Structure.RelMap r v

variable {D : View flag L s} {B : Model (Sig flag)} {e : N → B.D s}
lemma guard_iff (x : ST flag (ctx flag τ Γ) s) (a : Assignment B τ) (b : Bound B Γ) :
    Satisfies B a (guard D x) b ↔ Inside D B (eval B (env B a b) x) := by
  unfold guard Inside
  cases D.omitPoint <;> simp [Sorted.BFormula.top, Sorted.BFormula.neg,Satisfies,eval]
  apply not_congr; apply iff_of_eq; congr 2; funext j; exact j.elim0

lemma pure_guard (x : ST flag (ctx flag τ Γ) s) (hx : PureTerm s x) :
    Pure s (guard D x) := by
  unfold guard
  cases D.omitPoint <;> simp [Sorted.BFormula.top, Sorted.BFormula.neg,Pure,PureTerm,hx]

lemma pure_rename (r : Ren (L := Sig flag) τ σ) {t : (Sig flag).S} (x : Sorted.Term (Sig flag) τ t)
    (h : PureTerm s x) : PureTerm s (r.term x) := by
  induction x with
  | var j =>
    have aux {t} (p : σ (r.idx j) = t) : t = s →
        PureTerm s (p ▸ (Sorted.Term.var (r.idx j) : ST flag σ (σ (r.idx j))) : ST flag σ t) := by
      subst t; exact fun h => h
    exact aux (r.sort j) h
  | app f x ih =>
    rw [PureTerm] at h
    rw [Ren.term,PureTerm]
    exact ⟨h.1, fun j => ih j (h.2 j)⟩

def tm (D : View flag L s) (x : W → ST flag τ s) : L.Term W → ST flag τ s
  | .var j => x j
  | .func f t => .app (D.func f) (fun j => tm D x (t j))

lemma pure_tm (x : W → ST flag τ s) (hx : ∀ j, PureTerm s (x j)) (t : L.Term W) :
    PureTerm s (tm D x t) := by
  induction t with
  | var j => exact hx j
  | func f t ih => rw [tm,PureTerm]; exact ⟨rfl,ih⟩

lemma eval_tm (h : Acts D B e) (x : W → ST flag τ s) (a : Assignment B τ)
    (v : W → N) (hx : ∀ j, eval B a (x j) = e (v j)) (t : L.Term W) :
    eval B a (tm D x t) = e (t.realize v) := by
  induction t with
  | var j => exact hx j
  | func f t ih =>
    simp only [tm,eval,ih,Term.realize_func]
    exact h.func f _

def up (τ : V → VFSort) (Γ : List VFSort) (s : VFSort) :
    Ren (L := Sig flag) (ctx flag τ Γ) (ctx flag τ (s::Γ)) :=
  ⟨shift V _,shift_sort (L := Sig flag) (τ := τ) (Γ := Γ) s⟩

def fresh (flag : Bool) (τ : V → VFSort) (Γ : List VFSort) (s : VFSort) :
    ST flag (ctx flag τ (s::Γ)) s :=
  Sorted.Term.var (L := Sig flag) (τ := ctx flag τ (s::Γ)) (Sum.inr 0)

def more (x : W ⊕ Fin n → ST flag (ctx flag τ Γ) s) :
    W ⊕ Fin (n+1) → ST flag (ctx flag τ (s::Γ)) s :=
  Sum.elim (fun j => (up τ Γ s).term (x (.inl j)))
    (Fin.lastCases (motive := fun _ : Fin (n+1) => ST flag (ctx flag τ (s::Γ)) s) (fresh flag τ Γ s) (fun j => (up τ Γ s).term (x (.inr j))))

def tr (D : View flag L s) : ∀ {n} (_ : L.BoundedFormula W n) {Γ},
    (W ⊕ Fin n → ST flag (ctx flag τ Γ) s) → SF flag τ Γ
  | _, .falsum, _, _ => .bot
  | _, .equal t r, _, x => .eq (tm D x t) (tm D x r)
  | _, .rel r t, _, x => .rel (D.rel r) (fun j => tm D x (t j))
  | _, .imp p q, _, x => .imp (tr D p x) (tr D q x)
  | _, .all p, _, x => .all s ((guard D (fresh flag τ _ s)).imp (tr D p (more x)))

lemma pure_tr (p : L.BoundedFormula W n) (x : W ⊕ Fin n → ST flag (ctx flag τ Γ) s)
    (hx : ∀ j, PureTerm s (x j)) : Pure s (tr D p x) := by
  induction p generalizing Γ with
  | falsum => trivial
  | equal t r => exact ⟨pure_tm _ hx t,pure_tm _ hx r⟩
  | rel r t => exact fun j => pure_tm _ hx (t j)
  | imp p q ip iq => exact ⟨ip x hx,iq x hx⟩
  | all p ih =>
    rw [tr,Sorted.BFormula.all,Sorted.BFormula.neg,Sorted.BFormula.neg]
    simp only [Pure,and_true, true_and]
    refine ⟨pure_guard _ rfl,ih _ ?_⟩
    rintro (j|j)
    · exact pure_rename _ _ (hx (.inl j))
    · cases j using Fin.lastCases
      · erw [more,Sum.elim_inr,Fin.lastCases_last]; rfl
      · erw [more,Sum.elim_inr,Fin.lastCases_castSucc]; exact pure_rename _ _ (hx _)

lemma sat_all (p : SF flag τ (s::Γ)) (a : Assignment B τ) (b : Bound B Γ) :
    Satisfies B a (Sorted.BFormula.all s p) b ↔
    ∀ x : B.D s, Satisfies B a p (cons B x b) := by
  simp [Sorted.BFormula.all,Sorted.BFormula.neg,Satisfies]

lemma sat_tr (h : Acts D B e) (p : L.BoundedFormula W n)
    (x : W ⊕ Fin n → ST flag (ctx flag τ Γ) s)
    (a : Assignment B τ) (b : Bound B Γ) (v : W → N) (w : Fin n → N)
    (hx : ∀ j, eval B (env B a b) (x j) = e (Sum.elim v w j)) :
    Satisfies B a (tr D p x) b ↔ p.Realize v w := by
  induction p generalizing Γ with
  | falsum => rfl
  | equal t r =>
    rw [tr,Satisfies,eval_tm h _ _ _ hx,eval_tm h _ _ _ hx,h.inj.eq_iff]
    rfl
  | rel r t =>
    simp only [tr,Satisfies,eval_tm h _ _ _ hx]
    exact h.rel r _
  | imp p q ip iq => exact imp_congr (ip x b w hx) (iq x b w hx)
  | all p ih =>
    rw [tr,sat_all,BoundedFormula.realize_all]
    simp only [Satisfies]
    have g (y : B.D s) : Satisfies B a (guard D (fresh flag τ Γ s)) (cons B y b) ↔ Inside D B y :=
      guard_iff (D := D) (fresh flag τ Γ s) a (cons B y b)
    simp only [g]
    have step (y : N) :
        Satisfies B a (tr D p (more x)) (cons B (e y) b) ↔ p.Realize v (Fin.snoc w y) := by
      apply ih
      have he : (up (flag := flag) τ Γ s).OK (env B a b) (env B a (cons B (e y) b)) :=
        shift_env a b (e y)
      rintro (j|j)
      · exact (Ren.eval he _).trans (hx (.inl j))
      · cases j using Fin.lastCases
        · erw [more,Sum.elim_inr,Fin.lastCases_last,Sum.elim_inr,Fin.snoc_last]; rfl
        · erw [more,Sum.elim_inr,Fin.lastCases_castSucc,Sum.elim_inr,Fin.snoc_castSucc,Ren.eval he]
          exact hx (.inr _)
    constructor
    · intro H y
      exact (step y).mp (H (e y) ((h.image _).mpr ⟨y,rfl⟩))
    · intro H y hy
      obtain ⟨l,rfl⟩ := (h.image y).mp hy
      exact (step l).mpr (H l)

def free (flag : Bool) (V : Type) (s : VFSort) :
    V ⊕ Fin 0 → ST flag (ctx flag (fun _ : V => s) []) s :=
  Sum.elim (fun i => Sorted.Term.var (L := Sig flag)
    (τ := ctx flag (fun _ : V => s) []) (.inl i)) Fin.elim0

def lift (D : View flag L s) (p : L.Formula V) :
    Sorted.Formula (Sig flag) (fun _ : V => s) := tr D p (free _ _ _)

lemma pure_lift (p : L.Formula V) : Pure s (lift D p) := by
  apply pure_tr
  rintro (j|j)
  · rfl
  · exact j.elim0

lemma lift_iff (h : Acts D B e) (p : L.Formula V) (v : V → N) :
    Holds B (lift D p) (fun j => e (v j)) ↔ p.Realize v := by
  apply sat_tr h
  rintro (j|j)
  · rfl
  · exact j.elim0

def rf (flag : Bool) : View flag pureRing residueField :=
  ⟨fun f => .rf f,fun r => Empty.elim r,none⟩

def vf (flag : Bool) : View flag pureRing field :=
  ⟨fun f => .vf f,fun r => Empty.elim r,none⟩

def vg (flag : Bool) : View flag orderedGroup group where
  func := fun {n} f => match n,f with
    | _, .zero => .zero
    | _, .add => .add
    | _, .neg => .neg
  rel := fun {n} r => match n,r with
    | _, .symbol => .le
  omitPoint := some .infinity

variable {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A)
lemma rfActs :
    letI := pureModel (Valued.Residue A)
    Acts (rf flag) (structureOf A c) (fun x : Valued.Residue A => x) := by
  letI := pureModel (Valued.Residue A)
  exact ⟨Function.injective_id,fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ _ h => nomatch h⟩,
    fun _ _ => rfl,fun r => Empty.elim r⟩

lemma vgActs :
    letI := orderedModel (Valued.Gamma A)
    Acts (vg flag) (structureOf A c) (fun x : Valued.Gamma A => (x : WithTop _)) := by
  letI := orderedModel (Valued.Gamma A)
  constructor
  · exact WithTop.coe_injective
  · intro x
    constructor
    · intro h
      have hx : (x : WithTop (Valued.Gamma A)) ≠ (⊤ : WithTop (Valued.Gamma A)) := h _ rfl
      exact WithTop.ne_top_iff_exists.mp hx |>.imp fun _ he => he.symm
    · rintro ⟨y,rfl⟩ f hf
      change some (Func.infinity (flag := flag)) = some f at hf
      cases Option.some.inj hf
      exact WithTop.coe_ne_top
  · intro n f x
    change GroupOp n at f
    cases f with
    | zero => exact WithTop.coe_zero.symm
    | add => exact (WithTop.coe_add _ _).symm
    | neg => rfl
  · intro n r x
    change Binary n at r
    cases r
    exact WithTop.coe_le_coe

def selection (flag : Bool) : Selection (Sig flag) :=
  fun _ a => {q | ((∀ j, a j = residueField) ∧ Pure residueField q) ∨
    ((∀ j, a j = group) ∧ Pure group q)}
end Side

theorem morley : morleyType.{w} := by
  intro flag
  refine ⟨Side.selection flag,Sorted.expansionTheory _,?_,?_,fun _ _ _ h => h⟩
  · intro n p
    refine ⟨Side.lift (Side.rf flag) p,.inl ⟨fun _ => rfl,Side.pure_lift _⟩,?_⟩
    intro F _ A c x
    letI := pureModel (Valued.Residue A)
    exact Side.lift_iff (Side.rfActs A c) p x
  · intro n p
    refine ⟨Side.lift (Side.vg flag) p,.inr ⟨fun _ => rfl,Side.pure_lift _⟩,?_⟩
    intro F _ A c x
    letI := orderedModel (Valued.Gamma A)
    exact Side.lift_iff (Side.vgActs A c) p x

namespace SortedVF
open Sorted VFSort Side
open private termMap envMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic

lemma iso_truth {J : Signature.{0,0}} {B E : Model.{0,0,w} J}
    (f : Sorted.Map B E) (hf : Embeds f) (hs : ∀ s, Function.Surjective (f s))
    (p : Sorted.Sentence J) :
    Holds B p (fun j => j.elim) ↔ Holds E p (fun j => j.elim) := by
  let τ := fun j : Empty => (j.elim : J.S)
  let a : Assignment B τ := fun j => j.elim
  have aux {Γ} (q : Sorted.BFormula J τ Γ) (b : Bound B Γ) :
      Satisfies B a q b ↔ Satisfies E (fun j => f _ (a j)) q (fun i => f _ (b i)) := by
    induction q with
    | bot => rfl
    | eq t r => simp only [Satisfies,envMap,← termMap f hf,(hf.1 _).eq_iff]
    | rel R t =>
      simp only [Satisfies,envMap,← termMap f hf]
      exact hf.2.2 _ _
    | imp _ _ ip iq => exact imp_congr (ip b) (iq b)
    | ex s q ih =>
      rw [Satisfies,Satisfies,(hs s).exists]
      apply exists_congr
      intro x
      have h := ih (cons B x b)
      have e : (fun i => f _ (cons B x b i)) =
          cons E (Γ := _) (f s x) (fun i => f _ (b i)) := by
        funext j; cases j using Fin.cases <;> rfl
      rwa [e] at h
  have h := aux p (fun i => i.elim0)
  unfold Holds
  refine h.trans ?_
  apply iff_of_eq
  congr 1 <;> funext j <;> first | exact Empty.elim j | exact Fin.elim0 j

variable {flag : Bool}
abbrev Mod (flag : Bool) := Model.{0,0,w} (Sig flag)
def common (flag : Bool) : Sorted.Theory (Sig flag) :=
  {p | ∀ {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A),
    Holds (structureOf A c) p (fun j => j.elim)}

variable (B : Mod.{w} flag)
abbrev Kf := B.D field
abbrev Gr := B.D group
abbrev Rf := B.D residueField

@[instance_reducible] def reduct : pureRing.Structure (Kf B) where
  funMap := fun f => B.func (Func.vf f)
  RelMap := fun r => Empty.elim r

def ringSentence (flag : Bool) (p : pureRing.Sentence) : Sorted.Sentence (Sig flag) :=
  tr (Side.vf flag) p (Sum.elim (fun j => j.elim) Fin.elim0)

lemma ringSentence_iff (p : pureRing.Sentence) :
    letI := reduct B
    Holds B (ringSentence flag p) (fun j => j.elim) ↔ Kf B ⊨ p := by
  letI := reduct B
  have h : Acts (Side.vf flag) B (id : Kf B → Kf B) :=
    ⟨Function.injective_id,fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ _ h => nomatch h⟩,
      fun _ _ => rfl,fun r => Empty.elim r⟩
  apply sat_tr h
  rintro (j|j)
  · exact j.elim
  · exact j.elim0

def RingOK [Field (Kf B)] := ∀ {n} (f : ringFunc n) (x : Fin n → Kf B),
  B.func (Func.vf f) x = (pureModel (Kf B)).funMap f x

lemma getField (h : Models B (common.{w} flag)) : ∃ _ : Field (Kf B), RingOK B := by
  letI := reduct B
  have : Kf B ⊨ Theory.field := by
    constructor
    intro p hp
    apply (ringSentence_iff B p).mp
    apply h
    intro F _ A c
    apply (ringSentence_iff _ p).mpr
    letI := FirstOrder.Ring.compatibleRingOfRing F
    have e : reduct (structureOf A c) = pureModel F := by
      apply Structure.ext
      · rfl
      · funext n r; exact Empty.elim r
    rw [e]
    exact Theory.Model.realize_of_mem (M := F) (T := Theory.field) _ hp
  letI := FirstOrder.Field.fieldOfModelField (Kf B)
  letI := FirstOrder.Field.compatibleRingOfModelField (Kf B)
  refine ⟨inferInstance,?_⟩
  intro n f x
  cases f
  · exact FirstOrder.Ring.CompatibleRing.funMap_add x
  · exact FirstOrder.Ring.CompatibleRing.funMap_mul x
  · exact FirstOrder.Ring.CompatibleRing.funMap_neg x
  · exact FirstOrder.Ring.CompatibleRing.funMap_zero x
  · exact FirstOrder.Ring.CompatibleRing.funMap_one x

def val (x : Kf B) : Gr B := B.func Func.val (fun _ => x)
def res (x : Kf B) : Rf B := B.func Func.res (fun _ => x)
def ac (e : flag = true) (x : Kf B) : Rf B := B.func (Func.ac e) (fun _ => x)
def le (x y : Gr B) := B.rel Rel.le ![x,y]
def divs (x y : Kf B) := le B (val B x) (val B y)
def gzero : Gr B := B.func Func.zero Fin.elim0
def ginf : Gr B := B.func Func.infinity Fin.elim0
def gneg (x : Gr B) : Gr B := B.func Func.neg (fun _ => x)
def gadd (x y : Gr B) : Gr B := B.func Func.add ![x,y]
def rz : Rf B := B.func (Func.rf .zero) Fin.elim0
def ro : Rf B := B.func (Func.rf .one) Fin.elim0
def rn (x : Rf B) : Rf B := B.func (Func.rf .neg) (fun _ => x)
def ra (x y : Rf B) : Rf B := B.func (Func.rf .add) ![x,y]
def rm (x y : Rf B) : Rf B := B.func (Func.rf .mul) ![x,y]

namespace Syntax
abbrev noVars := fun j : Empty => (j.elim : VFSort)
abbrev Q (flag : Bool) := SF flag noVars [field,field]
abbrev Exp (flag : Bool) := ST flag (ctx flag noVars [field,field])
abbrev X : Exp flag field :=
  Sorted.Term.var (L := Sig flag) (τ := ctx flag noVars [field,field]) (.inr 1)
abbrev Y : Exp flag field :=
  Sorted.Term.var (L := Sig flag) (τ := ctx flag noVars [field,field]) (.inr 0)
def con {s} (f : Func flag 0 (fun _ => s) s) : Exp flag s := .app f Fin.elim0
def un {s t} (f : Func flag 1 (fun _ => s) t) (x : Exp flag s) : Exp flag t :=
  .app f (fun _ => x)
def bin {s} (f : Func flag 2 (fun _ => s) s) (x y : Exp flag s) : Exp flag s :=
  .app f ![x,y]
abbrev z : Exp flag field := con (.vf .zero)
abbrev o : Exp flag field := con (.vf .one)
abbrev V (x : Exp flag field) := un Func.val x
abbrev R (x : Exp flag field) := un Func.res x
def D (x y : Exp flag field) : Q flag := .rel Rel.le ![V x,V y]
def both (p q : Q flag) : Q flag := .conj p q
def either (p q : Q flag) : Q flag := p.neg.imp q
def bi (p q : Q flag) : Q flag := both (p.imp q) (q.imp p)
def eq {s} (x y : Exp flag s) : Q flag := .eq x y

variable (x y : Kf B)
def assignment : Bound B [field,field] :=
  cons B y (cons B x (Γ := []) (fun j => j.elim0))
def sat (p : Q flag) := Satisfies B (fun j => j.elim) p (assignment B x y)
def ev {s} (t : Exp flag s) : B.D s :=
  eval B (env B (τ := noVars) (fun j => j.elim) (assignment B x y)) t
lemma sat_both (p q : Q flag) : sat B x y (both p q) ↔ sat B x y p ∧ sat B x y q := by
  simp [sat,both,Sorted.BFormula.conj,Sorted.BFormula.neg,Satisfies]
lemma sat_bi (p q : Q flag) : sat B x y (bi p q) ↔ (sat B x y p ↔ sat B x y q) := by
  rw [bi,sat_both,iff_iff_implies_and_implies (a := sat B x y p)]
  rfl
lemma sat_either (p q : Q flag) : sat B x y (either p q) ↔ sat B x y p ∨ sat B x y q := by
  simp [sat,either,Sorted.BFormula.neg,Satisfies,imp_iff_not_or]
lemma sat_imp (p q : Q flag) : sat B x y (p.imp q) ↔ (sat B x y p → sat B x y q) := Iff.rfl
lemma sat_neg (p : Q flag) : sat B x y p.neg ↔ ¬sat B x y p := Iff.rfl
lemma sat_eq {s} (t u : Exp flag s) : sat B x y (eq t u) ↔ ev B x y t = ev B x y u := Iff.rfl
lemma sat_D (t u : Exp flag field) : sat B x y (D t u) ↔ divs B (ev B x y t) (ev B x y u) := by
  apply iff_of_eq
  change B.rel Rel.le _ = B.rel Rel.le _
  congr 1; funext j; fin_cases j <;> rfl

lemma ev_con {s} (f : Func flag 0 (fun _ => s) s) :
    ev B x y (con f) = B.func f Fin.elim0 := by
  unfold ev con; rw [eval]; congr 1; funext j; exact j.elim0
lemma ev_un {s t} (f : Func flag 1 (fun _ => s) t) (a : Exp flag s) :
    ev B x y (un f a) = B.func f (fun _ => ev B x y a) := rfl
lemma ev_bin {s} (f : Func flag 2 (fun _ => s) s) (a b : Exp flag s) :
    ev B x y (bin f a b) = B.func f ![ev B x y a,ev B x y b] := by
  unfold ev bin; rw [eval]; congr 1; funext j; fin_cases j <;> rfl
lemma ev_X : ev B x y X = x := rfl
lemma ev_Y : ev B x y Y = y := rfl

lemma two (h : Models B (common.{w} flag)) (p : Q flag)
    (hp : ∀ {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A)
      (x y : F), sat (structureOf A c) x y p) : ∀ x y, sat B x y p := by
  let q : Sorted.Sentence (Sig flag) := .all field (.all field p)
  have aux (M : Mod.{w} flag) : Holds M q (fun j => j.elim) ↔ ∀ x y, sat M x y p := by
    simp only [q,Holds,sat_all]
    rfl
  apply (aux B).mp
  apply h
  intro F _ A c
  exact (aux _).mpr (hp A c)

def ruleQ (flag : Bool) : Q flag :=
  both (D o z) (both (D o o)
    (both ((both (D o X) (D o Y)).imp
      (both (D o (bin (.vf .add) X Y)) (D o (bin (.vf .mul) X Y))))
    (both ((D o X).imp (D o (un (.vf .neg) X)))
    (both (either (D o X) (D X o))
    (both (bi (D z Y) (eq Y z))
      ((eq X z).neg.imp (bi (D X (bin (.vf .mul) X Y)) (D o Y))))))))

lemma ruleQ_iff [Field (Kf B)] (hr : RingOK B) :
    (∀ x y, sat B x y (ruleQ flag)) ↔ Rules (divs B) := by
  unfold RingOK at hr
  simp only [ruleQ,sat_both,sat_either,sat_neg,sat_imp,sat_bi,sat_eq,sat_D,
    z,o,ev_con,ev_bin,ev_un,ev_X,ev_Y,hr]
  rfl

def valQ (flag : Bool) : Q flag :=
  both (eq (V z) (con .infinity)) (both (eq (V o) (con .zero))
  (both (bi (eq (V X) (V Y)) (both (D X Y) (D Y X)))
  (both (eq (V (bin (.vf .mul) X Y)) (bin .add (V X) (V Y)))
    ((either (eq (bin (.vf .mul) X Y) o) (both (eq X z) (eq Y z))).imp
      (eq (V Y) (un .neg (V X)))))))

def resQ (flag : Bool) : Q flag :=
  both (eq (R z) (con (.rf .zero))) (both (eq (R o) (con (.rf .one)))
  (both ((D o X).neg.imp (eq (R X) (R z)))
    ((both (D o X) (D o Y)).imp
      (both (bi (eq (R X) (R Y)) (D (bin (.vf .add) X (un (.vf .neg) Y)) o).neg)
      (both (eq (R (bin (.vf .add) X Y)) (bin (.rf .add) (R X) (R Y)))
      (both (eq (R (bin (.vf .mul) X Y)) (bin (.rf .mul) (R X) (R Y)))
        (eq (R (un (.vf .neg) X)) (un (.rf .neg) (R X)))))))))

def acQ (e : flag = true) : Q flag :=
  let a := un (Func.ac e)
  both (eq (a z) (R z)) (both ((eq (V X) (V o)).imp (eq (a X) (R X)))
    ((both (eq X z).neg (eq Y z).neg).imp
      (eq (a (bin (.vf .mul) X Y)) (bin (.rf .mul) (a X) (a Y)))))

variable [Field (Kf B)]
def ValLaws := ∀ x y : Kf B,
    val B 0 = ginf B ∧ val B 1 = gzero B ∧
    (val B x = val B y ↔ divs B x y ∧ divs B y x) ∧
    val B (x*y) = gadd B (val B x) (val B y) ∧
    (x*y = 1 ∨ x = 0 ∧ y = 0 → val B y = gneg B (val B x))

def ResLaws := ∀ x y : Kf B,
    res B 0 = rz B ∧ res B 1 = ro B ∧
    (¬divs B 1 x → res B x = res B 0) ∧
    (divs B 1 x ∧ divs B 1 y →
      (res B x = res B y ↔ ¬divs B (x + -y) 1) ∧
      res B (x+y) = ra B (res B x) (res B y) ∧
      res B (x*y) = rm B (res B x) (res B y) ∧
      res B (-x) = rn B (res B x))

def AcLaws (e : flag = true) := ∀ x y : Kf B,
    ac B e 0 = res B 0 ∧ (val B x = val B 1 → ac B e x = res B x) ∧
    (x ≠ 0 ∧ y ≠ 0 → ac B e (x*y) = rm B (ac B e x) (ac B e y))

lemma valQ_iff (hr : RingOK B) : (∀ x y, sat B x y (valQ flag)) ↔ ValLaws B := by
  unfold RingOK at hr
  simp only [valQ,sat_both,sat_either,sat_imp,sat_bi,sat_eq,sat_D,
    V,z,o,ev_con,ev_bin,ev_un,ev_X,ev_Y,hr]
  rfl

lemma resQ_iff (hr : RingOK B) : (∀ x y, sat B x y (resQ flag)) ↔ ResLaws B := by
  unfold RingOK at hr
  simp only [resQ,sat_both,sat_neg,sat_imp,sat_bi,sat_eq,sat_D,
    R,z,o,ev_con,ev_bin,ev_un,ev_X,ev_Y,hr]
  rfl

lemma acQ_iff (hr : RingOK B) (e : flag = true) :
    (∀ x y, sat B x y (acQ e)) ↔ AcLaws B e := by
  unfold RingOK at hr
  simp only [acQ,sat_both,sat_neg,sat_imp,sat_eq,V,R,z,o,ev_con,ev_bin,ev_un,ev_X,ev_Y,hr]
  rfl
end Syntax
open Syntax

section Canon
variable {F : Type w} [Field F] (A : ValuationSubring F) (c : flag = true → Angular A)
local instance standardField : Field (Kf (structureOf A c)) := inferInstanceAs (Field F)

lemma standardRing : RingOK (structureOf A c) := fun _ _ => rfl

lemma standardVal : ValLaws (structureOf A c) := by
  intro x y
  change F at x y
  refine ⟨value_zero A,value_one A,(le_antisymm_iff (a := Valued.value A x) (b := Valued.value A y)),value_mul A x y,?_⟩
  change x*y = 1 ∨ x = 0 ∧ y = 0 → Valued.value A y = -Valued.value A x
  rintro (h|⟨rfl,rfl⟩)
  · rw [← inv_eq_of_mul_eq_one_right h,value_inv]
  · exact (congrArg (Valued.value A) (inv_zero (G₀ := F)).symm).trans (value_inv A _)

lemma standardRes : ResLaws (structureOf A c) := by
  intro x y
  change F at x y
  obtain ⟨hz,ho,har⟩ := residue_arithmetic A
  refine ⟨hz,ho,?_,?_⟩
  · change ¬Valued.value A 1 ≤ Valued.value A x → Valued.residue A x = Valued.residue A 0
    rw [value_one,← mem_iff_value_nonneg,hz]
    exact residue_nonintegral A x
  · intro h
    change Valued.value A 1 ≤ Valued.value A x ∧ Valued.value A 1 ≤ Valued.value A y at h
    rw [value_one,← mem_iff_value_nonneg,
      ← mem_iff_value_nonneg] at h
    refine ⟨?_,har ⟨x,h.1⟩ ⟨y,h.2⟩⟩
    change Valued.residue A x = Valued.residue A y ↔ ¬Valued.value A (x + -y) ≤ Valued.value A 1
    rw [value_one,not_le,← sub_eq_add_neg]
    exact residue_eq_iff A ⟨_,h.1⟩ ⟨_,h.2⟩

lemma standardAc (e : flag = true) : AcLaws (structureOf A c) e := by
  classical
  intro x y
  change F at x y
  refine ⟨(c e).property.2.2.trans (residue_arithmetic A).1.symm,?_,
    fun h => (c e).property.1 x y h.1 h.2⟩
  change Valued.value A x = Valued.value A 1 → (c e).val x = Valued.residue A x
  rw [value_one,residueAngular A (c e)]
  intro h; rw [ite_eq_left h]
end Canon

lemma getRules [Field (Kf B)] (hr : RingOK B) (h : Models B (common.{w} flag)) :
    Rules (divs B) ∧ ValLaws B ∧ ResLaws B ∧ ∀ e, AcLaws B e := by
  refine ⟨(ruleQ_iff B hr).mp (two B h _ ?_),
    (valQ_iff B hr).mp (two B h _ ?_),
    (resQ_iff B hr).mp (two B h _ ?_),fun e => (acQ_iff B hr e).mp (two B h _ ?_)⟩
  · intro F _ A c
    letI : Field (Kf (structureOf A c)) := standardField A c
    apply (ruleQ_iff _ (standardRing A c)).mpr
    have e : divs (structureOf A c) = Valued.Divides A := by
      funext x y; exact propext (value_le_iff A x y)
    rw [e]
    exact valuationRules A
  · intro F _ A c
    letI : Field (Kf (structureOf A c)) := standardField A c
    exact (valQ_iff _ (standardRing A c)).mpr (standardVal A c)
  · intro F _ A c
    letI : Field (Kf (structureOf A c)) := standardField A c
    exact (resQ_iff _ (standardRing A c)).mpr (standardRes A c)
  · intro F _ A c
    letI : Field (Kf (structureOf A c)) := standardField A c
    exact (acQ_iff _ (standardRing A c) _).mpr (standardAc A c _)

def surjSentence (s : VFSort) (f : Func flag 1 (fun _ => field) s) :
    Sorted.Sentence (Sig flag) :=
  let τ := ctx flag noVars [field,s]
  .all s (.ex field (.eq (.app f (fun _ =>
    Sorted.Term.var (L := Sig flag) (τ := τ) (.inr 0)))
    (Sorted.Term.var (L := Sig flag) (τ := τ) (.inr 1))))

lemma surj_iff (s : VFSort) (f : Func flag 1 (fun _ => field) s) :
    Holds B (surjSentence s f) (fun j => j.elim) ↔
      Function.Surjective (fun x : Kf B => B.func f (fun _ => x)) := by
  rw [Holds,surjSentence,sat_all]
  apply forall_congr'
  intro x
  rw [Satisfies]
  apply exists_congr
  intro y
  rfl

lemma valueSurj {F : Type w} [Field F] (A : ValuationSubring F) :
    Function.Surjective (Valued.value A) := by
  intro g
  cases g with
  | top => exact ⟨0,value_zero A⟩
  | coe g =>
    obtain ⟨x,rfl⟩ := finiteValue_surjective A g
    exact ⟨x,value_unit A x⟩

lemma getSurj (h : Models B (common.{w} flag)) :
    Function.Surjective (val B) ∧ Function.Surjective (res B) := by
  constructor
  · apply (surj_iff B group .val).mp
    apply h
    intro F _ A c
    exact (surj_iff _ _ _).mpr (valueSurj A)
  · apply (surj_iff B residueField .res).mp
    apply h
    intro F _ A c
    exact (surj_iff _ _ _).mpr (residue_surj A)

lemma compare {I X Y : Type*} (a : I → X) (b : I → Y)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ x y, a x = a y ↔ b x = b y) :
    ∃ e : X ≃ Y, ∀ i, e (a i) = b i := by
  choose r hr using ha
  let f := b ∘ r
  have hf (i : I) : f (a i) = b i := (h _ _).mp (hr _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact (hr x).symm.trans (((h _ _).mpr e).trans (hr y))
    · intro y
      obtain ⟨x,rfl⟩ := hb y
      exact ⟨_,hf x⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

variable [Field (Kf B)] (A : ValuationSubring (Kf B))
structure Data where
  ring : RingOK B
  div : ∀ x y, divs B x y ↔ Valued.Divides A x y
  vl : ValLaws B
  rl : ResLaws B
  al : ∀ e, AcLaws B e
  g : WithTop (Valued.Gamma A) ≃ Gr B
  r : Valued.Residue A ≃ Rf B
  vg : ∀ x, g (Valued.value A x) = val B x
  rr : ∀ x, r (Valued.residue A x) = res B x

lemma integral_iff (hd : ∀ x y, divs B x y ↔ Valued.Divides A x y) (x : Kf B) :
    divs B 1 x ↔ x ∈ A := by
  rw [hd,divides_iff_value_le,value_one,mem_iff_value_nonneg]

lemma getData (h : Models B (common.{w} flag)) (hr : RingOK B) :
    ∃ A : ValuationSubring (Kf B), Nonempty (Data B A) := by
  obtain ⟨rules,vl,rl,al⟩ := getRules B hr h
  obtain ⟨A,hd⟩ := recover rules
  obtain ⟨hv,hs⟩ := getSurj B h
  obtain ⟨g,hg⟩ := compare _ _ (valueSurj A) hv (by
    intro x y
    rw [(vl x y).2.2.1,hd,hd,divides_iff_value_le,divides_iff_value_le,le_antisymm_iff])
  have rep (x : Kf B) : ∃ y : A, Valued.residue A x = Valued.residue A y ∧ res B x = res B y := by
    by_cases hx : x ∈ A
    · exact ⟨⟨x,hx⟩,rfl,rfl⟩
    · exact ⟨0,(residue_nonintegral A x hx).trans (residue_arithmetic A).1.symm,
        (rl x x).2.2.1 (mt (integral_iff B A hd x).mp hx)⟩
  obtain ⟨r,hr'⟩ := compare _ _ (residue_surj A) hs (by
    intro x y
    obtain ⟨u,hu,hu'⟩ := rep x
    obtain ⟨v,hv,hv'⟩ := rep y
    have eq := ((rl u v).2.2.2 ⟨(integral_iff B A hd _).mpr u.property,
      (integral_iff B A hd _).mpr v.property⟩).1
    rw [hu,hv,hu',hv',eq,hd,divides_iff_value_le,value_one,not_le,← sub_eq_add_neg,
      residue_eq_iff])
  exact ⟨A,⟨⟨hr,hd,vl,rl,al,g,r,hg,hr'⟩⟩⟩

namespace Data
variable {B A} (d : Data B A)

lemma res_zero : d.r 0 = rz B := by
  rw [← (residue_arithmetic A).1,d.rr]
  exact (d.rl 0 0).1

lemma res_one : d.r 1 = ro B := by
  rw [← (residue_arithmetic A).2.1,d.rr]
  exact (d.rl 0 0).2.1

lemma arithmetic (a b : Valued.Residue A) :
    d.r (a+b) = ra B (d.r a) (d.r b) ∧ d.r (a*b) = rm B (d.r a) (d.r b) ∧
    d.r (-a) = rn B (d.r a) := by
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨ha,hm,hn⟩ := (residue_arithmetic A).2.2 x y
  rw [← residue_integral,← residue_integral,← ha,← hm,← hn]
  simp only [d.rr]
  exact ((d.rl x y).2.2.2 ⟨(integral_iff B A d.div _).mpr x.property,
    (integral_iff B A d.div _).mpr y.property⟩).2

def angular (e : flag = true) : Angular A := by
  refine ⟨fun x => d.r.symm (ac B e x),?_,?_,?_⟩
  · intro x y hx hy
    apply d.r.injective
    rw [(d.arithmetic _ _).2.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (d.al e x y).2.2 ⟨hx,hy⟩
  · intro x
    apply d.r.injective
    rw [Equiv.apply_symm_apply,← residue_integral,d.rr]
    apply (d.al e _ 0).2.1
    rw [← d.vg,← d.vg,value_one,(unitTest A _).mp x.isUnit]
  · apply d.r.injective
    rw [Equiv.apply_symm_apply,d.res_zero,(d.al e 0 0).1,(d.rl 0 0).1]

lemma group_add (x y : WithTop (Valued.Gamma A)) :
    d.g (x+y) = gadd B (d.g x) (d.g y) := by
  obtain ⟨a,rfl⟩ := valueSurj A x
  obtain ⟨b,rfl⟩ := valueSurj A y
  rw [← value_mul,d.vg,d.vg,d.vg]
  exact (d.vl a b).2.2.2.1

lemma group_neg (x : WithTop (Valued.Gamma A)) : d.g (-x) = gneg B (d.g x) := by
  obtain ⟨a,rfl⟩ := valueSurj A x
  rw [← value_inv,d.vg,d.vg]
  apply (d.vl a a⁻¹).2.2.2.2
  by_cases h : a = 0
  · exact .inr ⟨h,by rw [h,inv_zero]⟩
  · exact .inl (mul_inv_cancel₀ h)

lemma group_le (x y : WithTop (Valued.Gamma A)) :
    x ≤ y ↔ le B (d.g x) (d.g y) := by
  obtain ⟨a,rfl⟩ := valueSurj A x
  obtain ⟨b,rfl⟩ := valueSurj A y
  rw [d.vg,d.vg,← divides_iff_value_le]
  exact (d.div _ _).symm

def maps : Sorted.Map (structureOf A d.angular) B
  | field => id
  | group => d.g
  | residueField => d.r

lemma bijective (s : VFSort) : Function.Bijective (d.maps s) := by
  cases s
  · exact Function.bijective_id
  · exact d.r.bijective
  · exact d.g.bijective

lemma map_ring {n : ℕ} (f : ringFunc n) (x : Fin n → Valued.Residue A) :
    d.r ((pureModel (Valued.Residue A)).funMap f x) =
      B.func (Func.rf f) (fun j => d.r (x j)) := by
  cases f with
  | zero =>
    refine d.res_zero.trans ?_
    unfold rz; congr 1; funext j; exact j.elim0
  | one =>
    refine d.res_one.trans ?_
    unfold ro; congr 1; funext j; exact j.elim0
  | add =>
    refine (d.arithmetic (x 0) (x 1)).1.trans ?_
    unfold ra; congr 1; funext j; fin_cases j <;> rfl
  | mul =>
    refine (d.arithmetic (x 0) (x 1)).2.1.trans ?_
    unfold rm; congr 1; funext j; fin_cases j <;> rfl
  | neg =>
    refine (d.arithmetic (x 0) 0).2.2.trans ?_
    unfold rn; congr 1; funext j; fin_cases j; rfl

lemma embeds : Embeds d.maps := by
  refine ⟨fun s => (d.bijective s).1,?_,?_⟩
  · intro n a s f x
    change Func flag n a s at f
    cases f with
    | vf f => exact (d.ring f x).symm
    | rf f => exact d.map_ring f x
    | zero =>
      have h : d.g 0 = gzero B := by rw [← value_one A,d.vg]; exact (d.vl 0 0).2.1
      refine h.trans ?_
      unfold gzero; congr 1; funext j; exact j.elim0
    | infinity =>
      have h : d.g ⊤ = ginf B := by rw [← value_zero A,d.vg]; exact (d.vl 0 0).1
      refine h.trans ?_
      unfold ginf; congr 1; funext j; exact j.elim0
    | add =>
      refine (d.group_add (x 0) (x 1)).trans ?_
      unfold gadd; congr 1; funext j; fin_cases j <;> rfl
    | neg =>
      refine (d.group_neg (x 0)).trans ?_
      unfold gneg; congr 1; funext j; fin_cases j; rfl
    | val =>
      refine (d.vg (x 0)).trans ?_
      unfold val; congr 1; funext j; fin_cases j; rfl
    | res =>
      refine (d.rr (x 0)).trans ?_
      unfold res; congr 1; funext j; fin_cases j; rfl
    | ac e =>
      refine (d.r.apply_symm_apply (ac B e (x 0))).trans ?_
      unfold ac; congr 1; funext j; fin_cases j; rfl
  · intro n a r x
    change Rel n a at r
    cases r
    refine (d.group_le (x 0) (x 1)).trans ?_
    apply iff_of_eq
    unfold le; congr 1; funext j; fin_cases j <;> rfl
end Data
end SortedVF

open SortedVF in
theorem sortedTheory : sortedTheoryType.{w} := by
  intro flag
  refine ⟨common.{w} flag,fun B => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨H,hr⟩ := getField B h
    obtain ⟨A,⟨d⟩⟩ := getData B h hr
    exact ⟨Kf B,H,A,d.angular,d.maps,d.embeds,fun s => (d.bijective s).2⟩
  · rintro ⟨F,H,A,c,f,hf,hs⟩ p hp
    exact (iso_truth f hf hs p).mp (hp A c)

end JointFoundations.FND03.Interpret
