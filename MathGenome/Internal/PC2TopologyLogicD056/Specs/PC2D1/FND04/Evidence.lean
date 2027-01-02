import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

/-! FND-04 C05. Named representatives. The head of the list is the
last declaration of the printed context, so extension is cons. -/
namespace PC2D1.FND04.Evidence
open PC2D1.FND04.Binding
universe u

inductive Ty (Atom : Type u) where
  | atom (a : Atom)
  | one
  | prod (A B : Ty Atom)
  | arr (A B : Ty Atom)

structure Ctx (Atom : Type u) where
  entries : List (Nat × Ty Atom)
  distinct : (entries.map Prod.fst).Nodup

variable {Atom : Type u}

def Ctx.empty : Ctx Atom := ⟨[], .nil⟩

def Ctx.Fresh (Γ : Ctx Atom) (x : Nat) : Prop := x ∉ Γ.entries.map Prod.fst

def Ctx.extend (Γ : Ctx Atom) (x : Nat) (A : Ty Atom) (h : Γ.Fresh x) : Ctx Atom :=
  ⟨(x,A) :: Γ.entries, List.nodup_cons.mpr ⟨h, Γ.distinct⟩⟩

/-- Rule trees. Even a rule with no premises has its full end context. -/
inductive Deduction : Ctx Atom → Ty Atom → Type u where
  | hyp {Γ A} (x : Nat) (mem : (x,A) ∈ Γ.entries) : Deduction Γ A
  | truth {Γ} : Deduction Γ .one
  | introProd {Γ A B} : Deduction Γ A → Deduction Γ B → Deduction Γ (.prod A B)
  | left {Γ A B} : Deduction Γ (.prod A B) → Deduction Γ A
  | right {Γ A B} : Deduction Γ (.prod A B) → Deduction Γ B
  | introArr {Γ B} (x : Nat) (A : Ty Atom) (h : Γ.Fresh x) :
      Deduction (Γ.extend x A h) B → Deduction Γ (.arr A B)
  | elimArr {Γ A B} : Deduction Γ (.arr A B) → Deduction Γ A → Deduction Γ B

/-- Only the lambda domain is explicitly annotated in the written evidence. -/
inductive Expr (Atom : Type u) where
  | var (x : Nat)
  | star
  | pair (s t : Expr Atom)
  | fst (p : Expr Atom)
  | snd (p : Expr Atom)
  | lam (x : Nat) (A : Ty Atom) (body : Expr Atom)
  | app (f a : Expr Atom)

inductive Label (Atom : Type u) where
  | star | pair | fst | snd | lam (A : Ty Atom) | app

abbrev Tree (Atom : Type u) := Raw Unit (Label Atom)

def binary (l : Label Atom) (s t : Tree Atom) : Tree Atom :=
  .node () l (b := 0) (n := 2) Fin.elim0 (fun _ => Fin.elim0)
    (fun i => if i.val = 0 then s else t)

def Expr.raw : Expr Atom → Tree Atom
  | .var x => .var ((),x)
  | .star => .node () .star (b := 0) (n := 0) Fin.elim0 Fin.elim0 Fin.elim0
  | .pair s t => binary .pair s.raw t.raw
  | .fst p => .node () .fst (b := 0) (n := 1) Fin.elim0 (fun _ => Fin.elim0) (fun _ => p.raw)
  | .snd p => .node () .snd (b := 0) (n := 1) Fin.elim0 (fun _ => Fin.elim0) (fun _ => p.raw)
  | .lam x A u => .node () (.lam A) (b := 1) (n := 1) (fun _ => ((),x))
      (fun _ _ => true) (fun _ => u.raw)
  | .app f a => binary .app f.raw a.raw

def Expr.Alpha (s t : Expr Atom) : Prop := s.raw.Alpha t.raw

/-- Intrinsic well-typed evidence. Implicit indices record all checked types.
The rules do not allow any change of formula by conversion. -/
inductive Tm : Ctx Atom → Ty Atom → Type u where
  | var {Γ A} (x : Nat) (mem : (x,A) ∈ Γ.entries) : Tm Γ A
  | star {Γ} : Tm Γ .one
  | pair {Γ A B} : Tm Γ A → Tm Γ B → Tm Γ (.prod A B)
  | fst {Γ A B} : Tm Γ (.prod A B) → Tm Γ A
  | snd {Γ A B} : Tm Γ (.prod A B) → Tm Γ B
  | lam {Γ B} (x : Nat) (A : Ty Atom) (h : Γ.Fresh x) :
      Tm (Γ.extend x A h) B → Tm Γ (.arr A B)
  | app {Γ A B} : Tm Γ (.arr A B) → Tm Γ A → Tm Γ B

variable {Γ Δ : Ctx Atom} {A B : Ty Atom}

def Tm.expr {Γ : Ctx Atom} {A : Ty Atom} : Tm Γ A → Expr Atom
  | .var x _ => .var x
  | .star => .star
  | .pair s t => .pair s.expr t.expr
  | .fst p => .fst p.expr
  | .snd p => .snd p.expr
  | .lam x D _ t => .lam x D t.expr
  | .app f a => .app f.expr a.expr

def HasType (Γ : Ctx Atom) (e : Expr Atom) (A : Ty Atom) : Prop :=
  ∃ t : Tm Γ A, t.expr.Alpha e

def Deduction.term {Γ : Ctx Atom} {A : Ty Atom} : Deduction Γ A → Tm Γ A
  | .hyp x h => .var x h
  | .truth => .star
  | .introProd s t => .pair s.term t.term
  | .left p => .fst p.term
  | .right p => .snd p.term
  | .introArr x D h t => .lam x D h t.term
  | .elimArr f a => .app f.term a.term

def Tm.Alpha (s t : Tm Γ A) : Prop := s.expr.Alpha t.expr

def Deduction.Alpha (s t : Deduction Γ A) : Prop := s.term.Alpha t.term

def Tm.alphaSetoid (Γ : Ctx Atom) (A : Ty Atom) : Setoid (Tm Γ A) :=
  ⟨Tm.Alpha, fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

def Deduction.alphaSetoid (Γ : Ctx Atom) (A : Ty Atom) : Setoid (Deduction Γ A) :=
  ⟨Deduction.Alpha, fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

abbrev EvidenceClass (Γ : Ctx Atom) (A : Ty Atom) := Quotient (Tm.alphaSetoid Γ A)
abbrev DeductionClass (Γ : Ctx Atom) (A : Ty Atom) := Quotient (Deduction.alphaSetoid Γ A)

/-- A tuple from Δ to Γ, indexed by the named declarations of Γ. -/
def Assignment (Δ Γ : Ctx Atom) :=
  ∀ (x : Nat) (A : Ty Atom), (x,A) ∈ Γ.entries → Tm Δ A

open Classical in
/-- Extend by identity. The type chosen for a declared name is unique by
distinctness. The images are rooted before grafting under any binder. -/
noncomputable def Assignment.image (σ : Assignment Δ Γ) (v : Var Unit) : Ptr Unit (Label Atom) :=
  if h : ∃ D, (v.2,D) ∈ Γ.entries then
    (σ v.2 h.choose h.choose_spec).expr.raw.pointers
  else .free v

/-- Graph on typed representatives. Any fresh spelling of the result works. -/
def Substitutes (σ : Assignment Δ Γ) (s : Tm Γ A) (t : Tm Δ A) : Prop :=
  t.expr.raw.pointers = s.expr.raw.pointers.graft σ.image

def Instantiates {x : Nat} {h : Γ.Fresh x} (u : Tm (Γ.extend x A h) B)
    (a : Tm Γ A) (t : Tm Γ B) : Prop :=
  t.expr.raw.pointers = u.expr.raw.pointers.graft
    (fun v => if v.2 = x then a.expr.raw.pointers else .free v)

/-- One contraction at any depth, allowing changes of representative
on either side. In particular alpha alone is not a step. -/
inductive Beta : {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Tm Γ A → Prop where
  | fstPair {Γ : Ctx Atom} {A B : Ty Atom} (s : Tm Γ A) (t : Tm Γ B) : Beta (.fst (.pair s t)) s
  | sndPair {Γ : Ctx Atom} {A B : Ty Atom} (s : Tm Γ A) (t : Tm Γ B) : Beta (.snd (.pair s t)) t
  | applyLam {Γ : Ctx Atom} {A B : Ty Atom} {x : Nat} {h : Γ.Fresh x} {u : Tm (Γ.extend x A h) B}
      {a : Tm Γ A} {t : Tm Γ B} : Instantiates u a t → Beta (.app (.lam x A h u) a) t
  | pairLeft {Γ : Ctx Atom} {A B : Ty Atom} {s s' : Tm Γ A} (t : Tm Γ B) : Beta s s' → Beta (.pair s t) (.pair s' t)
  | pairRight {Γ : Ctx Atom} {A B : Ty Atom} (s : Tm Γ A) {t t' : Tm Γ B} : Beta t t' → Beta (.pair s t) (.pair s t')
  | fst {Γ : Ctx Atom} {A B : Ty Atom} {p q : Tm Γ (.prod A B)} : Beta p q → Beta (.fst p) (.fst q)
  | snd {Γ : Ctx Atom} {A B : Ty Atom} {p q : Tm Γ (.prod A B)} : Beta p q → Beta (.snd p) (.snd q)
  | lam {Γ : Ctx Atom} {A B : Ty Atom} {x : Nat} {h : Γ.Fresh x} {s t : Tm (Γ.extend x A h) B} :
      Beta s t → Beta (.lam x A h s) (.lam x A h t)
  | appLeft {Γ : Ctx Atom} {A B : Ty Atom} {f g : Tm Γ (.arr A B)} (a : Tm Γ A) : Beta f g → Beta (.app f a) (.app g a)
  | appRight {Γ : Ctx Atom} {A B : Ty Atom} (f : Tm Γ (.arr A B)) {a b : Tm Γ A} : Beta a b → Beta (.app f a) (.app f b)
  | alpha {Γ : Ctx Atom} {A : Ty Atom} {s u v t : Tm Γ A} : s.Alpha u → Beta u v → v.Alpha t → Beta s t

/-- Least typed congruence. In arrow eta, g is a representative of f
in the extended context, so its internal binders may have been freshened. -/
inductive Equiv : {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Tm Γ A → Prop where
  | alpha {Γ : Ctx Atom} {A : Ty Atom} {s t : Tm Γ A} : s.Alpha t → Equiv s t
  | symm {Γ : Ctx Atom} {A : Ty Atom} {s t : Tm Γ A} : Equiv s t → Equiv t s
  | trans {Γ : Ctx Atom} {A : Ty Atom} {s t r : Tm Γ A} : Equiv s t → Equiv t r → Equiv s r
  | beta {Γ : Ctx Atom} {A : Ty Atom} {s t : Tm Γ A} : Beta s t → Equiv s t
  | prodEta {Γ : Ctx Atom} {A B : Ty Atom} (p : Tm Γ (.prod A B)) : Equiv (.pair (.fst p) (.snd p)) p
  | arrEta {Γ : Ctx Atom} {A B : Ty Atom} (f : Tm Γ (.arr A B)) (x : Nat) (h : Γ.Fresh x)
      (g : Tm (Γ.extend x A h) (.arr A B)) (same : g.expr.Alpha f.expr)
      (fresh : ¬ f.expr.raw.pointers.FV ((),x)) :
      Equiv (.lam x A h (.app g (.var x List.mem_cons_self))) f
  | unit {Γ : Ctx Atom} (t : Tm Γ .one) : Equiv t .star
  | pair {Γ : Ctx Atom} {A B : Ty Atom} {s s' : Tm Γ A} {t t' : Tm Γ B} :
      Equiv s s' → Equiv t t' → Equiv (.pair s t) (.pair s' t')
  | fst {Γ : Ctx Atom} {A B : Ty Atom} {p q : Tm Γ (.prod A B)} : Equiv p q → Equiv (.fst p) (.fst q)
  | snd {Γ : Ctx Atom} {A B : Ty Atom} {p q : Tm Γ (.prod A B)} : Equiv p q → Equiv (.snd p) (.snd q)
  | lam {Γ : Ctx Atom} {A B : Ty Atom} {x : Nat} {h : Γ.Fresh x} {s t : Tm (Γ.extend x A h) B} :
      Equiv s t → Equiv (.lam x A h s) (.lam x A h t)
  | app {Γ : Ctx Atom} {A B : Ty Atom} {f g : Tm Γ (.arr A B)} {a b : Tm Γ A} :
      Equiv f g → Equiv a b → Equiv (.app f a) (.app g b)

def equationSetoid (Γ : Ctx Atom) (A : Ty Atom) : Setoid (Tm Γ A) :=
  ⟨Equiv, fun _ => .alpha rfl, Equiv.symm, Equiv.trans⟩
namespace Expected
def TyType := Type u → Type u
def TyValue := @Ty
def CtxType := Type u → Type u
def CtxValue := @Ctx
def Ctx_emptyType := {Atom : Type u} → Ctx Atom
def Ctx_FreshType := {Atom : Type u} → Ctx Atom → Nat → Prop
def Ctx_extendType := {Atom : Type u} → (Γ : Ctx Atom) → (x : Nat) → Ty Atom → Γ.Fresh x → Ctx Atom
def DeductionType := {Atom : Type u} → Ctx Atom → Ty Atom → Type u
def DeductionValue := @Deduction
def ExprType := Type u → Type u
def ExprValue := @Expr
def Expr_rawType := {Atom : Type u} → Expr Atom → Tree Atom
def Expr_AlphaType := {Atom : Type u} → Expr Atom → Expr Atom → Prop
def TmType := {Atom : Type u} → Ctx Atom → Ty Atom → Type u
def TmValue := @Tm
def Tm_exprType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Expr Atom
def HasTypeType := {Atom : Type u} → Ctx Atom → Expr Atom → Ty Atom → Prop
def Deduction_termType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Deduction Γ A → Tm Γ A
def Tm_AlphaType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Tm Γ A → Prop
def Deduction_AlphaType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Deduction Γ A → Deduction Γ A → Prop
def EvidenceClassType := {Atom : Type u} → (Γ : Ctx Atom) → (A : Ty Atom) → Type u
def EvidenceClassValue := @EvidenceClass
def DeductionClassType := {Atom : Type u} → (Γ : Ctx Atom) → (A : Ty Atom) → Type u
def DeductionClassValue := @DeductionClass
def AssignmentType := {Atom : Type u} → Ctx Atom → Ctx Atom → Type u
def AssignmentValue := @Assignment
def Assignment_imageType := {Atom : Type u} → {Γ Δ : Ctx Atom} → Assignment Δ Γ → Var Unit → Ptr Unit (Label Atom)
def SubstitutesType := {Atom : Type u} → {Γ Δ : Ctx Atom} → {A : Ty Atom} → Assignment Δ Γ → Tm Γ A → Tm Δ A → Prop
def InstantiatesType := {Atom : Type u} → {Γ : Ctx Atom} → {A B : Ty Atom} → {x : Nat} → {h : Γ.Fresh x} → Tm (Γ.extend x A h) B → Tm Γ A → Tm Γ B → Prop
def BetaType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Tm Γ A → Prop
def BetaValue := @Beta
def EquivType := {Atom : Type u} → {Γ : Ctx Atom} → {A : Ty Atom} → Tm Γ A → Tm Γ A → Prop
def EquivValue := @Equiv
def equationSetoidType := {Atom : Type u} → (Γ : Ctx Atom) → (A : Ty Atom) → Setoid (Tm Γ A)
end Expected
end PC2D1.FND04.Evidence
