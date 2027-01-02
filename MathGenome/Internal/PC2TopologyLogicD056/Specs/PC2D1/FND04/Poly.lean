import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

/-! FND-04, chapter 2. Binding pointers specialized to the two grammars.
Distances count enclosing binders of the same sort, nearest first. The two
depths track only scope, never typing. At depth zero these trees are raw
alpha classes, with arbitrary free names. O is the stock of inert atoms
(take Empty for none). Only comparisons of atoms need DecidableEq O. -/
namespace PC2D1.FND04.Poly
universe u

inductive Name (n : Nat) where
  | free (x : Nat)
  | bound (i : Fin n)
  deriving DecidableEq

inductive TypeTree (O : Type u) : Nat → Type u where
  | atom {n} (o : O) : TypeTree O n
  | var {n} (x : Name n) : TypeTree O n
  | arr {n} (A B : TypeTree O n) : TypeTree O n
  | all {n} (A : TypeTree O (n+1)) : TypeTree O n
  deriving DecidableEq

/-- Type depth first, term depth second. -/
inductive TermTree (O : Type u) : Nat → Nat → Type u where
  | var {n m} (x : Name m) : TermTree O n m
  | lam {n m} (A : TypeTree O n) (M : TermTree O n (m+1)) : TermTree O n m
  | app {n m} (M N : TermTree O n m) : TermTree O n m
  | tabs {n m} (M : TermTree O (n+1) m) : TermTree O n m
  | tapp {n m} (M : TermTree O n m) (A : TypeTree O n) : TermTree O n m
  deriving DecidableEq

abbrev Ty (O : Type u) := TypeTree O 0
abbrev Tm (O : Type u) := TermTree O 0 0
abbrev Delta := List Nat
abbrev Gamma (O : Type u) := List (Nat × Ty O)

variable {O : Type u} {n m k l : Nat}

def Name.shift : Name n → Name (n+1)
  | .free x => .free x
  | .bound i => .bound i.succ

def Name.lift (f : Name n → Name k) : Name (n+1) → Name (k+1)
  | .free x => (f (.free x)).shift
  | .bound i => Fin.cases (.bound 0) (fun j => (f (.bound j)).shift) i

def Name.embed : Name 0 → Name n
  | .free x => .free x
  | .bound i => Fin.elim0 i

def Name.close (x : Nat) : Name 0 → Name 1
  | .free y => if y = x then .bound 0 else .free y
  | .bound i => Fin.elim0 i

def TypeTree.rename {n k : Nat} (f : Name n → Name k) : TypeTree O n → TypeTree O k
  | .atom o => .atom o
  | .var x => .var (f x)
  | .arr A B => .arr (A.rename f) (B.rename f)
  | .all A => .all (A.rename (Name.lift f))

def TermTree.rename {n m k l : Nat} (f : Name n → Name k) (g : Name m → Name l) :
    TermTree O n m → TermTree O k l
  | .var x => .var (g x)
  | .lam A M => .lam (A.rename f) (M.rename f (Name.lift g))
  | .app M N => .app (M.rename f g) (N.rename f g)
  | .tabs M => .tabs (M.rename (Name.lift f) g)
  | .tapp M A => .tapp (M.rename f g) (A.rename f)

def Ty.forallTy (X : Nat) (A : Ty O) : Ty O := .all (A.rename (Name.close X))
def Tm.abs (x : Nat) (A : Ty O) (M : Tm O) : Tm O :=
  .lam A (M.rename id (Name.close x))
def Tm.typeAbs (X : Nat) (M : Tm O) : Tm O :=
  .tabs (M.rename (Name.close X) id)

/-- Graft independently scoped images at free leaves only. -/
def TypeTree.subst {n : Nat} (θ : Nat → Ty O) : TypeTree O n → TypeTree O n
  | .atom o => .atom o
  | .var (.free X) => (θ X).rename Name.embed
  | .var (.bound i) => .var (.bound i)
  | .arr A B => .arr (A.subst θ) (B.subst θ)
  | .all A => .all (A.subst θ)

def TermTree.subst {n m : Nat} (θ : Nat → Ty O) (σ : Nat → Tm O) : TermTree O n m → TermTree O n m
  | .var (.free x) => (σ x).rename Name.embed Name.embed
  | .var (.bound i) => .var (.bound i)
  | .lam A M => .lam (A.subst θ) (M.subst θ σ)
  | .app M N => .app (M.subst θ σ) (N.subst θ σ)
  | .tabs M => .tabs (M.subst θ σ)
  | .tapp M A => .tapp (M.subst θ σ) (A.subst θ)

def tyOne (X : Nat) (B : Ty O) (Y : Nat) : Ty O :=
  if Y = X then B else .var (.free Y)
def tmOne (x : Nat) (N : Tm O) (y : Nat) : Tm O :=
  if y = x then N else .var (.free y)

inductive Fragment where
  | simple | poly
  deriving DecidableEq

def TypeTree.Formed {n : Nat} (s : Fragment) (Δ : Delta) : TypeTree O n → Prop
  | .atom _ => True
  | .var (.free X) => X ∈ Δ
  | .var (.bound _) => True
  | .arr A B => A.Formed s Δ ∧ B.Formed s Δ
  | .all A => s = .poly ∧ A.Formed s Δ

def Context (s : Fragment) (Δ : Delta) (Γ : Gamma O) : Prop :=
  Δ.Nodup ∧ (Γ.map Prod.fst).Nodup ∧ ∀ p ∈ Γ, p.2.Formed s Δ

/-- New declarations are at the head. The outer context check on tabs
ensures the newly bound type variable cannot occur free in Γ. -/
inductive HasType (s : Fragment) : Delta → Gamma O → Tm O → Ty O → Prop where
  | lookup {Δ Γ x A} : Context s Δ Γ → (x,A) ∈ Γ →
      HasType s Δ Γ (.var (.free x)) A
  | lam {Δ Γ x A M B} : Context s Δ Γ → x ∉ Γ.map Prod.fst → A.Formed s Δ →
      HasType s Δ ((x,A)::Γ) M B → HasType s Δ Γ (Tm.abs x A M) (.arr A B)
  | app {Δ Γ M N A B} : HasType s Δ Γ M (.arr A B) → HasType s Δ Γ N A →
      HasType s Δ Γ (.app M N) B
  | tabs {Δ Γ X M A} : s = .poly → Context s Δ Γ → X ∉ Δ →
      HasType s (X::Δ) Γ M A → HasType s Δ Γ (Tm.typeAbs X M) (Ty.forallTy X A)
  | tapp {Δ Γ X M A B} : s = .poly → X ∉ Δ →
      HasType s Δ Γ M (Ty.forallTy X A) → B.Formed s Δ →
      HasType s Δ Γ (.tapp M B) (A.subst (tyOne X B))

inductive Step : Tm O → Tm O → Prop where
  | beta (x A M N) : Step (.app (Tm.abs x A M) N)
      (M.subst (fun X => .var (.free X)) (tmOne x N))
  | typeBeta (X M B) : Step (.tapp (Tm.typeAbs X M) B)
      (M.subst (tyOne X B) (fun x => .var (.free x)))
  | lam (x A) {M M'} : Step M M' → Step (Tm.abs x A M) (Tm.abs x A M')
  | left {M M'} (N) : Step M M' → Step (.app M N) (.app M' N)
  | right (M) {N N'} : Step N N' → Step (.app M N) (.app M N')
  | tabs (X) {M M'} : Step M M' → Step (Tm.typeAbs X M) (Tm.typeAbs X M')
  | tapp {M M'} (B) : Step M M' → Step (.tapp M B) (.tapp M' B)

def TypeTree.Simple {n : Nat} : TypeTree O n → Prop
  | .atom _ | .var _ => True
  | .arr A B => A.Simple ∧ B.Simple
  | .all _ => False

def TermTree.Simple {n m : Nat} : TermTree O n m → Prop
  | .var _ => True
  | .lam A M => A.Simple ∧ M.Simple
  | .app M N => M.Simple ∧ N.Simple
  | .tabs _ | .tapp _ _ => False

def SimpleStep (M N : Tm O) : Prop := M.Simple ∧ N.Simple ∧ Step M N

def SN (M : Tm O) : Prop :=
  ¬ ∃ r : Nat → Tm O, r 0 = M ∧ ∀ i, Step (r i) (r (i+1))

def Neutral : Tm O → Prop
  | .var _ | .app _ _ | .tapp _ _ => True
  | .lam _ _ | .tabs _ => False

namespace Expected
def NameType := Nat → Type
def NameValue := @PC2D1.FND04.Poly.Name
def TypeTreeType := Type u → Nat → Type u
def TypeTreeValue := @PC2D1.FND04.Poly.TypeTree
def TermTreeType := Type u → Nat → Nat → Type u
def TermTreeValue := @PC2D1.FND04.Poly.TermTree
def TyType := Type u → Type u
def TmType := Type u → Type u
def DeltaType := Type
def GammaType := Type u → Type u
def Name_shiftType := {n : Nat} → Name n → Name (n+1)
def Name_liftType := {n k : Nat} → (Name n → Name k) → Name (n+1) → Name (k+1)
def Name_embedType := {n : Nat} → Name 0 → Name n
def Name_closeType := Nat → Name 0 → Name 1
def TypeTree_renameType := {O : Type u} → {n k : Nat} → (Name n → Name k) → TypeTree O n → TypeTree O k
def TermTree_renameType := {O : Type u} → {n m k l : Nat} → (Name n → Name k) → (Name m → Name l) → TermTree O n m → TermTree O k l
def Ty_forallTyType := {O : Type u} → Nat → Ty O → Ty O
def Tm_absType := {O : Type u} → Nat → Ty O → Tm O → Tm O
def Tm_typeAbsType := {O : Type u} → Nat → Tm O → Tm O
def TypeTree_substType := {O : Type u} → {n : Nat} → (Nat → Ty O) → TypeTree O n → TypeTree O n
def TermTree_substType := {O : Type u} → {n m : Nat} → (Nat → Ty O) → (Nat → Tm O) → TermTree O n m → TermTree O n m
def tyOneType := {O : Type u} → Nat → Ty O → Nat → Ty O
def tmOneType := {O : Type u} → Nat → Tm O → Nat → Tm O
def FragmentType := Type
def FragmentValue := @PC2D1.FND04.Poly.Fragment
def TypeTree_FormedType := {O : Type u} → {n : Nat} → Fragment → Delta → TypeTree O n → Prop
def ContextType := {O : Type u} → Fragment → Delta → Gamma O → Prop
def HasTypeType := {O : Type u} → Fragment → Delta → Gamma O → Tm O → Ty O → Prop
def HasTypeValue := @PC2D1.FND04.Poly.HasType
def StepType := {O : Type u} → Tm O → Tm O → Prop
def StepValue := @PC2D1.FND04.Poly.Step
def TypeTree_SimpleType := {O : Type u} → {n : Nat} → TypeTree O n → Prop
def TermTree_SimpleType := {O : Type u} → {n m : Nat} → TermTree O n m → Prop
def SimpleStepType := {O : Type u} → Tm O → Tm O → Prop
def SNType := {O : Type u} → Tm O → Prop
def NeutralType := {O : Type u} → Tm O → Prop
end Expected
end PC2D1.FND04.Poly
