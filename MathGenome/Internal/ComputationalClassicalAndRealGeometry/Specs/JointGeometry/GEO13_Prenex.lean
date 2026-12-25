import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace Specs.GEO13_Prenex

open JointGeometry.OrderedRing

universe u v w

variable {A : Type u} {B : Type v} {R : Type w} {n m : ℕ}

/-- A prefix of last-coordinate binders followed by a quantifier-free matrix. -/
inductive PrenexShape {A : Type u} : {n : ℕ} → Formula A n → Prop where
  | matrix {n : ℕ} {φ : Formula A n} : φ.IsQF → PrenexShape φ
  | ex {n : ℕ} {φ : Formula A (n + 1)} : PrenexShape φ → PrenexShape (.ex φ)
  | all {n : ℕ} {φ : Formula A (n + 1)} : PrenexShape φ → PrenexShape (.all φ)

def join (conjunction : Bool) (φ ψ : Formula A n) : Formula A n :=
  if conjunction then .conj φ ψ else .disj φ ψ

/-- Pull the right prefix out of a Boolean combination, weakening the left operand. -/
def pullRight (conjunction : Bool) : {n : ℕ} → Formula A n → Formula A n → Formula A n
  | _, φ, .ex ψ => .ex (pullRight conjunction (φ.rename Fin.castSucc) ψ)
  | _, φ, .all ψ => .all (pullRight conjunction (φ.rename Fin.castSucc) ψ)
  | _, φ, ψ => join conjunction φ ψ
termination_by structural _ _φ ψ => ψ

/-- Pull the left prefix first, weakening the right operand under each fresh binder. -/
def pull (conjunction : Bool) : {n : ℕ} → Formula A n → Formula A n → Formula A n
  | _, .ex φ, ψ => .ex (pull conjunction φ (ψ.rename Fin.castSucc))
  | _, .all φ, ψ => .all (pull conjunction φ (ψ.rename Fin.castSucc))
  | _, φ, ψ => pullRight conjunction φ ψ
termination_by structural _ φ _ψ => φ

/-- Negating a prefix exchanges its quantifiers, then negates the matrix. -/
def negate : {n : ℕ} → Formula A n → Formula A n
  | _, .ex φ => .all (negate φ)
  | _, .all φ => .ex (negate φ)
  | _, φ => .neg φ

def convert : {n : ℕ} → Formula A n → Formula A n
  | _, .neg φ => negate (convert φ)
  | _, .conj φ ψ => pull true (convert φ) (convert ψ)
  | _, .disj φ ψ => pull false (convert φ) (convert ψ)
  | _, .ex φ => .ex (convert φ)
  | _, .all φ => .all (convert φ)
  | _, φ => φ

def PrenexType := ∀ {A : Type u} {n : ℕ}, Formula A n → Prop
def PrenexValue : PrenexType := @PrenexShape

def ConversionType := ∀ {A : Type u} {n : ℕ}, Formula A n → Formula A n

def ConversionShape : Prop :=
  ∀ {A : Type u} {n : ℕ} (φ : Formula A n), PrenexShape (convert φ)

def InterpretConversion : Prop :=
  ∀ {A : Type u} {R : Type w} {n : ℕ} [Ring R] [LT R]
    (φ : Formula A n) (c : A → R) (x : Fin n → R),
    (convert φ).interpret c x ↔ φ.interpret c x

def RealizeConversion : Prop :=
  ∀ {A : Type u} {R : Type w} {n : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (ι : A →+* R) (x : Fin n → R),
    (convert φ).realize ι x ↔ φ.realize ι x

def PrenexReplace : Prop :=
  ∀ {A : Type u} {B : Type v} {n m : ℕ} (φ : Formula A n)
    (c : A → Term B m) (s : Fin n → Term B m),
    PrenexShape φ → PrenexShape (φ.replace c s)

def RealizeConversionSubst : Prop :=
  ∀ {A : Type u} {R : Type w} {n m : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (s : Fin n → Term A m) (ι : A →+* R) (x : Fin m → R),
    (convert (φ.subst s)).realize ι x ↔
      φ.realize ι (fun i => (s i).eval ι x)

def RealizeConversionRename : Prop :=
  ∀ {A : Type u} {R : Type w} {n m : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (r : Fin n → Fin m) (ι : A →+* R) (x : Fin m → R),
    (convert (φ.rename r)).realize ι x ↔ φ.realize ι (x ∘ r)

def RealizeVacuousBinders : Prop :=
  ∀ {A : Type u} {R : Type w} {n : ℕ} [CommRing A] [Ring R] [LT R]
    (φ : Formula A n) (ι : A →+* R) (x : Fin n → R),
    (((φ.rename Fin.castSucc).ex).realize ι x ↔ φ.realize ι x) ∧
    (((φ.rename Fin.castSucc).all).realize ι x ↔ φ.realize ι x)

end Specs.GEO13_Prenex
