import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_01

open CategoryTheory
universe u
namespace PC2D1.FND04.GInterpret
open GContext GCodes TheoryT TheoryT.Syntax
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

inductive Ty (κ : Cardinal.{u}) (G : Context.{u+1}) where
  | big (F : Family G)
  | small (X : Codes κ G)

variable {κ : Cardinal.{u}} {G H : Context.{u+1}}
def Ty.fam : Ty κ G → Family G
  | .big F => F
  | .small X => El X

def Ty.sub (r : H ⥤ G) : Ty κ G → Ty κ H
  | .big F => .big (reindex F r)
  | .small X => .small (r ⋙ X)

abbrev Tm (A : Ty κ G) := Section A.fam
abbrev Ty.ext (A : Ty κ G) := extend A.fam
abbrev Ty.Dep (A : Ty κ G) := Ty κ A.ext
abbrev Ty.U (κ : Cardinal.{u}) (G : Context.{u+1}) : Ty κ G := .big (universeFamily κ G)
abbrev Ty.el (X : Codes κ G) : Ty κ G := .small X
abbrev arg {A : Ty κ G} (a : Tm A) : G ⥤ A.ext := GProducts.argument a
abbrev Ty.atArg {A : Ty κ G} (B : A.Dep) (a : Tm A) := B.sub (arg a)

theorem Ty.sub_fam (A : Ty κ G) (r : H ⥤ G) : (A.sub r).fam = reindex A.fam r := by
  cases A <;> rfl

def pull {A : Ty κ G} (a : Tm A) (r : H ⥤ G) : Tm (A.sub r) :=
  cast (congrArg Section (A.sub_fam r).symm) (restrict a r)

def generic (A : Ty κ G) : Tm (A.sub (H := A.ext) (proj A.fam)) :=
  cast (congrArg Section (A.sub_fam (H := A.ext) (proj A.fam)).symm) (GIdentity.variableTerm A.fam)

/-- A representation change is required to act by the displayed
isomorphism on both components of each section. -/
structure Rep (κ : Cardinal.{u}) (F : Family G) where
  ty : Ty κ G
  iso : F ≅ ty.fam
  terms : Section F ≃ Tm ty
  conjugate : ∀ s, terms s = (GProducts.Change.push (C := F) (D := ty.fam)
    ⟨𝟭 G,iso.hom⟩ s)

structure Model (κ : Cardinal.{u}) where
  code : ∀ {G : Context.{u+1}}, Codes κ G ≃ Tm (Ty.U κ G)
  code_obj : ∀ {G : Context.{u+1}} (X : Codes κ G) x, (code X).obj x = X.obj x
  code_map : ∀ {G : Context.{u+1}} (X : Codes κ G) {x y : G} (f : x ⟶ y),
    (code X).map f ≍ X.map f
  strict : GProducts.Strict.{u+1}
  abs : GProducts.Abstraction strict
  laws : ∀ {G : Context.{u+1}} (F : Family G) (D : Family (extend F)), GSums.Laws F D
  pack : ∀ {G : Context.{u+1}} (F : Family G) (D : Family (extend F)),
    GSums.Pairs F D ≃ Section (GSums.sum F D (laws F D))
  packed : ∀ {G : Context.{u+1}} (F : Family G) (D : Family (extend F)) p,
    GSums.Packed F D (laws F D) p (pack F D p)
  prod : ∀ {G : Context.{u+1}} (A : Ty κ G) (B : A.Dep),
    Rep κ (GProducts.product strict (A := A.fam) B.fam)
  sum : ∀ {G : Context.{u+1}} (A : Ty κ G) (B : A.Dep),
    Rep κ (GSums.sum A.fam B.fam (laws _ _))
  path : ∀ {G : Context.{u+1}} (A : Ty κ G) (a b : Tm A), Rep κ (GIdentity.identity a b)
  cp : ∀ {G : Context.{u+1}} (X : Codes κ G), Dep X → Codes κ G
  cs : ∀ {G : Context.{u+1}} (X : Codes κ G), Dep X → Codes κ G
  ci : ∀ {G : Context.{u+1}} (X : Codes κ G), Section (El X) → Section (El X) → Codes κ G
  dp : ∀ {G : Context.{u+1}} (X : Codes κ G) (Y : Dep X),
    (prod (.small X) (.small Y)).ty = .small (cp X Y)
  ds : ∀ {G : Context.{u+1}} (X : Codes κ G) (Y : Dep X),
    (sum (.small X) (.small Y)).ty = .small (cs X Y)
  di : ∀ {G : Context.{u+1}} (X : Codes κ G) (a b : Section (El X)),
    (path (.small X) a b).ty = .small (ci X a b)

abbrev Env (κ : Cardinal.{u}) (G : Context.{u+1}) := List (Σ A : Ty κ G, Tm A)
def res (ρ : Env κ G) (r : H ⥤ G) : Env κ H :=
  ρ.map fun p => ⟨p.1.sub r, pull p.2 r⟩
def bind (ρ : Env κ G) (A : Ty κ G) : Env κ A.ext :=
  ⟨_,generic A⟩ :: res ρ (proj A.fam)

namespace Model
variable (M : Model κ) {A : Ty κ G}
abbrev curry (A : Ty κ G) (B : A.Dep) :=
  (M.abs.curry (A := A.fam) B.fam).trans (M.prod A B).terms
abbrev pairs (A : Ty κ G) (B : A.Dep) :=
  (M.pack A.fam B.fam).trans (M.sum A B).terms
def motiveEnv (ρ : Env κ G) (a : Tm A) : Env κ (GIdentity.Based a) :=
  let r : A.ext ⥤ G := proj A.fam
  let s : GIdentity.Based a ⥤ A.ext := proj (GIdentity.paths a)
  let t := (M.path ((A.sub r).sub s) (pull (pull a r) s) (pull (generic A) s)).terms
  ⟨_, t (by cases A <;> exact GIdentity.variableTerm _)⟩ :: res (bind ρ A) s
end Model

def retag (A : Ty κ G) (r : H ⥤ G) (s : Section (reindex A.fam r)) : Tm (A.sub r) :=
  cast (congrArg Section (A.sub_fam r).symm) (s)
def untag (A : Ty κ G) (r : H ⥤ G) (s : Tm (A.sub r)) : Section (reindex A.fam r) :=
  cast (congrArg Section (A.sub_fam r)) s

inductive Val (κ : Cardinal.{u}) (G : Context.{u+1}) where
  | type (A : Ty κ G)
  | term (A : Ty κ G) (a : Tm A)

def Val.sub (r : H ⥤ G) : Val κ G → Val κ H
  | .type A => .type (A.sub r)
  | .term A a => .term (A.sub r) (pull a r)

open Val
inductive Eval (M : Model κ) : {G : Context.{u+1}} → Env κ G → Expr → Val κ G → Prop where
  | var {G : Context.{u+1}} {ρ : Env κ G} {i A a} : ρ[i]? = some ⟨A,a⟩ → Eval M ρ (.var i) (term A a)
  | univ {G : Context.{u+1}} {ρ : Env κ G} : Eval M ρ univ (type (Ty.U κ G))
  | el {G : Context.{u+1}} {ρ : Env κ G} {x} {X : Codes κ G} :
      Eval M ρ x (term (Ty.U κ G) (M.code X)) → Eval M ρ (el x) (type (.small X))
  | pi {G : Context.{u+1}} {ρ : Env κ G} {x y} {A : Ty κ G} {B : A.Dep} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ (pi x y) (type (M.prod A B).ty)
  | sigma {G : Context.{u+1}} {ρ : Env κ G} {x y} {A : Ty κ G} {B : A.Dep} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ (sigma x y) (type (M.sum A B).ty)
  | lam {G : Context.{u+1}} {ρ : Env κ G} {x y t} {A : Ty κ G} {B : A.Dep} {b : Tm B} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) → Eval M (bind ρ A) t (term B b) →
      Eval M ρ (lam x y t) (term (M.prod A B).ty (M.curry A B b))
  | app {G : Context.{u+1}} {ρ : Env κ G} {x y t v} {A : Ty κ G} {B : A.Dep} {f : Tm (M.prod A B).ty} {a : Tm A} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ t (term (M.prod A B).ty f) → Eval M ρ v (term A a) →
      Eval M ρ (app x y t v) (term (Ty.atArg (A := A) B a) (pull ((M.curry A B).symm f) (arg a)))
  | pair {G : Context.{u+1}} {ρ : Env κ G} {x y v w} {A : Ty κ G} {B : A.Dep} {a : Tm A} {b : Tm (Ty.atArg (A := A) B a)} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ v (term A a) → Eval M ρ w (term (Ty.atArg (A := A) B a) b) →
      Eval M ρ (Syntax.pair x y v w) (term (M.sum A B).ty (M.pairs A B ⟨a,untag B (arg a) b⟩))
  | fst {G : Context.{u+1}} {ρ : Env κ G} {x y v} {A : Ty κ G} {B : A.Dep} {p : Tm (M.sum A B).ty} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ v (term (M.sum A B).ty p) →
      Eval M ρ (fst x y v) (term A ((M.pairs A B).symm p).1)
  | snd {G : Context.{u+1}} {ρ : Env κ G} {x y v} {A : Ty κ G} {B : A.Dep} {p : Tm (M.sum A B).ty} :
      Eval M ρ x (type A) → Eval M (bind ρ A) y (type B) →
      Eval M ρ v (term (M.sum A B).ty p) →
      Eval M ρ (snd x y v) (let q := (M.pairs A B).symm p
        term (Ty.atArg (A := A) B q.1) (retag B (arg q.1) q.2))
  | ident {G : Context.{u+1}} {ρ : Env κ G} {x v w} {A : Ty κ G} {a b : Tm A} :
      Eval M ρ x (type A) → Eval M ρ v (term A a) → Eval M ρ w (term A b) →
      Eval M ρ (ident x v w) (type (M.path A a b).ty)
  | refl {G : Context.{u+1}} {ρ : Env κ G} {x v} {A : Ty κ G} {a : Tm A} :
      Eval M ρ x (type A) → Eval M ρ v (term A a) →
      Eval M ρ (refl x v) (term (M.path A a a).ty ((M.path A a a).terms (GIdentity.reflTerm a)))
  | based {G : Context.{u+1}} {ρ : Env κ G} {x v y t w u'} {A : Ty κ G} {a b : Tm A}
      {D : Ty κ (GIdentity.Based a)} {d : Tm (D.sub (GIdentity.incl a))}
      {p : Tm (M.path A a b).ty} :
      Eval M ρ x (type A) → Eval M ρ v (term A a) →
      Eval M (M.motiveEnv ρ a) y (type D) → Eval M ρ t (term (D.sub (GIdentity.incl a)) d) →
      Eval M ρ w (term A b) → Eval M ρ u' (term (M.path A a b).ty p) →
      Eval M ρ (based x v y t w u') (let q := (M.path A a b).terms.symm p
        let r := GIdentity.atPath a b q
        term (D.sub r) (retag D r (GIdentity.J a D.fam (untag D (GIdentity.incl a) d) b q)))
  | cPi {G : Context.{u+1}} {ρ : Env κ G} {x y} {X : Codes κ G} {Y : Dep X} :
      Eval M ρ x (term (Ty.U κ G) (M.code X)) →
      Eval M (bind ρ (.small X)) y (term (Ty.U κ _) (M.code Y)) →
      Eval M ρ (cPi x y) (term (Ty.U κ G) (M.code (M.cp X Y)))
  | cSigma {G : Context.{u+1}} {ρ : Env κ G} {x y} {X : Codes κ G} {Y : Dep X} :
      Eval M ρ x (term (Ty.U κ G) (M.code X)) →
      Eval M (bind ρ (.small X)) y (term (Ty.U κ _) (M.code Y)) →
      Eval M ρ (cSigma x y) (term (Ty.U κ G) (M.code (M.cs X Y)))
  | cId {G : Context.{u+1}} {ρ : Env κ G} {x v w} {X : Codes κ G} {a b : Section (El X)} :
      Eval M ρ x (term (Ty.U κ G) (M.code X)) →
      Eval M ρ v (term (.small X) a) → Eval M ρ w (term (.small X) b) →
      Eval M ρ (cId x v w) (term (Ty.U κ G) (M.code (M.ci X a b)))

inductive Fits (M : Model κ) {G : Context.{u+1}} : Ctx → Env κ G → Prop where
  | nil : Fits M [] []
  | cons {Γ ρ x A a} : Fits M Γ ρ → Eval M ρ x (type A) → Fits M (x :: Γ) (⟨A,a⟩ :: ρ)

inductive Generic (M : Model κ) : Ctx → {G : Context.{u+1}} → Env κ G → Prop where
  | nil : Generic M [] (G := empty) []
  | cons {Γ} {G : Context.{u+1}} {ρ : Env κ G} {x A} : Generic M Γ ρ → Eval M ρ x (type A) →
      Generic M (x :: Γ) (bind ρ A)

variable (M : Model κ)
def Classifies (ρ : Env κ G) : Option Expr → Val κ G → Prop
  | none, .type _ => True
  | some x, .term A _ => Eval M ρ x (type A)
  | _, _ => False

def Sound : Judgment → Prop
  | .valid Γ => ∃ (G : Context.{u+1}) (ρ : Env κ G), Generic M Γ ρ
  | .has Γ e C => ∀ {G : Context.{u+1}} (ρ : Env κ G), Fits M Γ ρ →
      ∃ v, Eval M ρ e v ∧ Classifies M ρ C v
  | .equal Γ e f C => ∀ {G : Context.{u+1}} (ρ : Env κ G), Fits M Γ ρ →
      ∃ v, Eval M ρ e v ∧ Eval M ρ f v ∧ Classifies M ρ C v

def Acts (ρ : Env κ G) (δ : Env κ H) (r : H ⥤ G) (σ : Nat → Expr) :=
  ∀ i A a, ρ[i]? = some ⟨A,a⟩ → Eval M δ (σ i) ((term A a).sub r)

abbrev fragment := TCodes.Alphabet.fragment

structure Interpretation : Prop where
  unique : ∀ {G : Context.{u+1}} {ρ : Env κ G} {e v w},
    Eval M ρ e v → Eval M ρ e w → v = w
  substitution : ∀ {G H : Context.{u+1}} {ρ : Env κ G} {δ : Env κ H} {r : H ⥤ G} {σ e v},
    Acts M ρ δ r σ → Eval M ρ e v → Eval M δ (subst σ e) (v.sub r)
  rules : ∀ j, Provable fragment j → Sound M j
  genericFits : ∀ {G : Context.{u+1}} {ρ : Env κ G} {Γ}, Generic M Γ ρ → Fits M Γ ρ
  represent : ∀ {G H : Context.{u+1}} {ρ : Env κ G} {δ : Env κ H} {Γ},
    Generic M Γ ρ → Fits M Γ δ → ∃! r : H ⥤ G, res ρ r = δ
  actuals : ∀ {G H : Context.{u+1}} {ρ : Env κ G} {δ : Env κ H} {Γ Δ σ},
    Generic M Γ ρ → Fits M Δ δ → TypedSub fragment Δ Γ σ →
    ∃! r : H ⥤ G, Acts M ρ δ r (env 0 σ)

def Expected.soundness : Prop := ∀ (κ : Cardinal.{u}), κ.IsInaccessible →
  ∃ M : Model κ, Interpretation M

end
end PC2D1.FND04.GInterpret
