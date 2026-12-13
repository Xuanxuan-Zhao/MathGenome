import Mathlib.AlgebraicGeometry.Morphisms.Separated
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace GeoVolumeTwo.Differential

abbrev Space := SchemeOverRing ℂ

def SmoothVariety (X : Space) : Prop :=
  Smooth X.hom ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

variable {X : Space}

abbrev Op (X : Space) (U : X.left.Opens) :=
  ∀ V : Set.Iic U, AddMonoid.End Γ(X.left, V.val)

def res {U V : X.left.Opens} (h : V ≤ U) (P : Op X U) : Op X V :=
  fun W => P ⟨W.val, W.property.trans h⟩

def mult {U : X.left.Opens} (f : Γ(X.left, U)) : Op X U :=
  fun V => AddMonoidHom.mulLeft (X.left.presheaf.map (homOfLE V.property).op f)

def constant (X : Space) (V : X.left.Opens) (c : ℂ) : Γ(X.left, V) :=
  X.left.presheaf.map (homOfLE le_top).op
    (X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))

def SheafEnd {U : X.left.Opens} (P : Op X U) : Prop :=
  ∀ V (h : V ≤ U) (f : Γ(X.left, V)),
    (∀ c : ℂ, P ⟨V, h⟩ (constant X V c * f) = constant X V c * P ⟨V, h⟩ f) ∧
    ∀ W (k : W ≤ V), X.left.presheaf.map (homOfLE k).op (P ⟨V, h⟩ f) =
      P ⟨W, k.trans h⟩ (X.left.presheaf.map (homOfLE k).op f)

/-- Index k tests order strictly less than k. -/
def commTest : ℕ → ∀ {U : X.left.Opens}, Op X U → Prop
  | 0, _, P => P = 0
  | k+1, U, P => ∀ V (h : V ≤ U) (f : Γ(X.left, V)),
      commTest k (res h P * mult f - mult f * res h P)

def orderLE {U : X.left.Opens} (m : ℤ) (P : Op X U) : Prop :=
  SheafEnd P ∧ commTest (m+1).toNat P

def operators (X : Space) (U : X.left.Opens) : Set (Op X U) :=
  {P | ∃ m : ℕ, orderLE m P}


/-- Zero extension outside D gives a total evaluation on representatives. -/
structure LeftModule (X : Space) where
  M : X.left.Modules
  act : ∀ {U : X.left.Opens}, Op X U → AddMonoid.End Γ(M, U)
  outside : ∀ {U} (P : Op X U), P ∉ operators X U → act P = 0
  add : ∀ {U} (P Q : Op X U), P ∈ operators X U → Q ∈ operators X U →
    act (P + Q) = act P + act Q
  comp : ∀ {U} (P Q : Op X U), P ∈ operators X U → Q ∈ operators X U →
    act (P * Q) = act P * act Q
  functions : ∀ {U} (f : Γ(X.left, U)) (s : Γ(M, U)), act (mult f) s = f • s
  natural : ∀ {U V} (h : V ≤ U) (P : Op X U), P ∈ operators X U →
    ∀ s : Γ(M, U), M.presheaf.map (homOfLE h).op (act P s) =
      act (res h P) (M.presheaf.map (homOfLE h).op s)

abbrev Sections (L : LeftModule X) (U : X.left.Opens) := ↥Γ(L.M, U)

def rest (L : LeftModule X) {U V : X.left.Opens} (h : V ≤ U)
    (s : Sections L U) : Sections L V := L.M.presheaf.map (homOfLE h).op s

/-- The sheaf conditions on the steps are imposed on the open in question.
Indices outside this open can be ignored. -/
abbrev Steps (L : LeftModule X) :=
  ∀ U : X.left.Opens, ℤ → Submodule Γ(X.left, U) Γ(L.M, U)

variable {L : LeftModule X}

def Compatible (F : Steps L) (B : X.left.Opens) : Prop :=
  (∀ U, U ≤ B → Monotone (F U)) ∧
  (∀ U, U ≤ B → ∀ i s, s ∈ F U i → ∀ V (h : V ≤ U), rest L h s ∈ F V i) ∧
  (∀ U, U ≤ B → ∀ i s, (∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧
    rest L h s ∈ F V i) → s ∈ F U i) ∧
  (∀ U, U ≤ B → ∀ s : Sections L U, ∃ i, s ∈ F U i) ∧
  (∀ x ∈ B, ∃ U, U ≤ B ∧ x ∈ U ∧ ∃ i, ∀ V, V ≤ U → F V i = ⊥) ∧
  ∀ U, U ≤ B → ∀ i j (P : Op X U), orderLE i P →
    ∀ s ∈ F U j, L.act P s ∈ F U (i+j)

/-- Representatives and the zero-class tests for homogeneous sections.
For ordinary coherence all degrees are ignored. -/
structure Layers (L : LeftModule X) where
  coeff : ∀ {U}, ℤ → Op X U → Prop
  lower : ∀ {U}, ℤ → Op X U → Prop
  vec : ∀ {U}, ℤ → Sections L U → Prop
  van : ∀ {U}, ℤ → Sections L U → Prop

def ordinary (L : LeftModule X) : Layers L where
  coeff := fun {_} _ P => P ∈ operators X _
  lower := fun _ P => P = 0
  vec := fun _ _ => True
  van := fun _ s => s = 0

def associatedGraded (F : Steps L) : Layers L where
  coeff := orderLE
  lower := fun i => orderLE (i-1)
  vec := fun {U} i s => s ∈ F U i
  van := fun {U} i s => s ∈ F U (i-1)

variable {U : X.left.Opens} {n : ℕ}

/-- A tuple of coefficients of total degree t in a shifted free module
maps to zero precisely when its image is zero in the indicated quotient. -/
def Relation (G : Layers L) (d : Fin n → ℤ) (v : Fin n → Sections L U)
    {V : X.left.Opens} (h : V ≤ U) (t : ℤ) (a : Fin n → Op X V) : Prop :=
  (∀ i, G.coeff (t - d i) (a i)) ∧
  G.van t (∑ i, L.act (a i) (rest L h (v i)))

def Generates (G : Layers L) (d : Fin n → ℤ) (v : Fin n → Sections L U) : Prop :=
  ∀ V (h : V ≤ U) t (s : Sections L V), G.vec t s →
    ∀ x ∈ V, ∃ W, ∃ k : W ≤ V, x ∈ W ∧ ∃ a : Fin n → Op X W,
      (∀ i, G.coeff (t - d i) (a i)) ∧
      G.van t (rest L k s - ∑ i, L.act (a i) (rest L (k.trans h) (v i)))

def FiniteKernel (G : Layers L) (d : Fin n → ℤ) (v : Fin n → Sections L U) : Prop :=
  ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, x ∈ V ∧ ∃ r : ℕ, ∃ e : Fin r → ℤ,
    ∃ b : Fin r → Fin n → Op X V,
      (∀ j, Relation G d v h (e j) (b j)) ∧
      ∀ W (k : W ≤ V) t a, Relation G d v (k.trans h) t a →
        ∀ y ∈ W, ∃ Z, ∃ l : Z ≤ W, y ∈ Z ∧ ∃ c : Fin r → Op X Z,
          (∀ j, G.coeff (t - e j) (c j)) ∧
          ∀ i, G.lower (t - d i)
            (res l (a i) - ∑ j, c j * res (l.trans k) (b j i))

/-- Test coherence on homogeneous free maps, allowing all shifts.
Sections of each quotient locally lift, so the tests use local representatives. -/
def CoherentOn (G : Layers L) (B : X.left.Opens) : Prop :=
  (∀ x ∈ B, ∃ V, V ≤ B ∧ x ∈ V ∧ ∃ r : ℕ, ∃ d : Fin r → ℤ,
    ∃ v : Fin r → Sections L V, (∀ i, G.vec (d i) (v i)) ∧ Generates G d v) ∧
  ∀ V, V ≤ B → ∀ r : ℕ, ∀ d : Fin r → ℤ, ∀ v : Fin r → Sections L V,
    (∀ i, G.vec (d i) (v i)) → FiniteKernel G d v

def Coherent (L : LeftModule X) : Prop := CoherentOn (ordinary L) ⊤

def Good (F : Steps L) (B : X.left.Opens) : Prop :=
  Compatible F B ∧ CoherentOn (associatedGraded F) B

/-- A field-valued point of the relative symbol spectrum over x. Values
on homogeneous symbols specify evaluation on finite sums by additivity.
The base map is local at x. Field extensions allow arbitrary primes. -/
structure SymbolPoint (X : Space) (K : Type*) [Field K] where
  x : X.left
  eval : ∀ {U : X.left.Opens}, x ∈ U → ℤ → Op X U → K
  invalid : ∀ {U} (h : x ∈ U) i (P : Op X U), ¬ orderLE i P → eval h i P = 0
  lower : ∀ {U} (h : x ∈ U) i (P : Op X U), orderLE (i-1) P → eval h i P = 0
  add : ∀ {U} (h : x ∈ U) i (P Q : Op X U), orderLE i P → orderLE i Q →
    eval h i (P+Q) = eval h i P + eval h i Q
  mul : ∀ {U} (h : x ∈ U) i j (P Q : Op X U), orderLE i P → orderLE j Q →
    eval h (i+j) (P*Q) = eval h i P * eval h j Q
  one : ∀ {U} (h : x ∈ U), eval h 0 1 = 1
  natural : ∀ {U V} (k : V ≤ U) (h : x ∈ V) i (P : Op X U), orderLE i P →
    eval h i (res k P) = eval (k h) i P
  base : ∀ {U} (h : x ∈ U) (f : Γ(X.left, U)), eval h 0 (mult f) ≠ 0 ↔
    ∃ V, ∃ k : V ≤ U, x ∈ V ∧ IsUnit (X.left.presheaf.map (homOfLE k).op f)

/-- Nonvanishing after localization. A homogeneous germ survives iff no
homogeneous symbol outside the prime kills it (annihilators of homogeneous
elements are homogeneous). Shrinking accounts for equality of germs. -/
def symbolSupport (F : Steps L) (B : X.left.Opens) (K : Type*) [Field K] :
    Set (SymbolPoint X K) :=
  {p | ∃ U, U ≤ B ∧ p.x ∈ U ∧ ∃ j, ∃ s ∈ F U j,
    ∀ V (k : V ≤ U) (h : p.x ∈ V) i (P : Op X V), orderLE i P →
      L.act P (rest L k s) ∈ F V (i+j-1) → p.eval h i P = 0}

abbrev Letter (n : ℕ) := Fin n ⊕ Fin n
abbrev Words (n : ℕ) := FreeAlgebra ℂ (Letter n)

def Xgen (i : Fin n) : Words n := FreeAlgebra.ι ℂ (.inl i)
def Dgen (i : Fin n) : Words n := FreeAlgebra.ι ℂ (.inr i)

inductive WeylRel (n : ℕ) : Words n → Words n → Prop
  | xx (i j : Fin n) : WeylRel n (Xgen i * Xgen j) (Xgen j * Xgen i)
  | dd (i j : Fin n) : WeylRel n (Dgen i * Dgen j) (Dgen j * Dgen i)
  | dx (i j : Fin n) : WeylRel n (Dgen i * Xgen j - Xgen j * Dgen i)
      (if i = j then 1 else 0)

abbrev Weyl (n : ℕ) := RingQuot (WeylRel n)

def letter (a : Letter n) : Weyl n :=
  RingQuot.mkAlgHom ℂ (WeylRel n) (FreeAlgebra.ι ℂ a)

def coord (i : Fin n) : Weyl n := letter (.inl i)
def deriv (i : Fin n) : Weyl n := letter (.inr i)

inductive Weight
  | order
  | total

def degree (w : Weight) (a : Letter n) : ℤ :=
  a.elim (fun _ => match w with | .order => 0 | .total => 1) (fun _ => 1)

def weylStep (n : ℕ) (w : Weight) (m : ℤ) : Submodule ℂ (Weyl n) :=
  Submodule.span ℂ {P | ∃ l : List (Letter n), (l.map (degree w)).sum ≤ m ∧
    P = (l.map letter).prod}

def deltaIdeal (n : ℕ) : Submodule (Weyl n) (Weyl n) :=
  Submodule.span (Weyl n) (Set.range coord)

abbrev Delta (n : ℕ) := Weyl n ⧸ deltaIdeal n

/-- Finite homogeneous generation of gr F written in representatives.
The scalar tower requires the complex structure to be the one induced
from the Weyl action. -/
def WeylGood (n : ℕ) (w : Weight) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (Weyl n) M] [IsScalarTower ℂ (Weyl n) M]
    (F : ℤ → Submodule ℂ M) : Prop :=
  Monotone F ∧ (∀ s : M, ∃ i, s ∈ F i) ∧ (∃ i, F i = ⊥) ∧
  (∀ i j, ∀ P ∈ weylStep n w i, ∀ s ∈ F j, P • s ∈ F (i+j)) ∧
  ∃ r : ℕ, ∃ d : Fin r → ℤ, ∃ v : Fin r → M, (∀ i, v i ∈ F (d i)) ∧
    ∀ t, ∀ s ∈ F t, ∃ a : Fin r → Weyl n,
      (∀ i, a i ∈ weylStep n w (t - d i)) ∧
      s - ∑ i, a i • v i ∈ F (t-1)

end GeoVolumeTwo.Differential

namespace Specs.GeoVolumeTwo.DopData
open _root_.GeoVolumeTwo.Differential
universe u

def SmoothVarietyType := Space → Prop
def OpType := ∀ X : Space, X.left.Opens → Type
def SheafEndType := ∀ {X : Space} {U : X.left.Opens}, Op X U → Prop
def commTestType := ∀ {X : Space}, ℕ → ∀ {U : X.left.Opens}, Op X U → Prop
def orderLEType := ∀ {X : Space} {U : X.left.Opens}, ℤ → Op X U → Prop
def operatorsType := ∀ (X : Space) (U : X.left.Opens), Set (Op X U)
def LeftModuleType := Space → Type 1
def StepsType := ∀ {X : Space}, LeftModule X → Type
def CompatibleType := ∀ {X : Space} {L : LeftModule X}, Steps L → X.left.Opens → Prop
def ordinaryType := ∀ {X : Space} (L : LeftModule X), Layers L
def associatedGradedType := ∀ {X : Space} {L : LeftModule X}, Steps L → Layers L
def CoherentOnType := ∀ {X : Space} {L : LeftModule X}, Layers L → X.left.Opens → Prop
def CoherentType := ∀ {X : Space}, LeftModule X → Prop
def GoodType := CompatibleType
def SymbolPointType := Space → ∀ K : Type u, [Field K] → Type u
def symbolSupportType := ∀ {X : Space} {L : LeftModule X}, Steps L → X.left.Opens →
  ∀ K : Type u, [Field K] → Set (SymbolPoint X K)
def WeylRelType := ∀ n : ℕ, Words n → Words n → Prop
def WeylType := ℕ → Type
def coordType := ∀ {n : ℕ}, Fin n → Weyl n
def derivType := coordType
def WeightType := Type
def degreeType := ∀ {n : ℕ}, Weight → Letter n → ℤ
def weylStepType := ∀ n : ℕ, Weight → ℤ → Submodule ℂ (Weyl n)
def deltaIdealType := ∀ n : ℕ, Submodule (Weyl n) (Weyl n)
def DeltaType := ℕ → Type
def WeylGoodType := ∀ (n : ℕ), Weight → ∀ (M : Type u) [AddCommGroup M] [Module ℂ M]
  [Module (Weyl n) M] [IsScalarTower ℂ (Weyl n) M], (ℤ → Submodule ℂ M) → Prop

def LeftModuleValue := @GeoVolumeTwo.Differential.LeftModule
def SymbolPointValue := @GeoVolumeTwo.Differential.SymbolPoint
def WeylRelValue := @GeoVolumeTwo.Differential.WeylRel
def WeightValue := @GeoVolumeTwo.Differential.Weight
end Specs.GeoVolumeTwo.DopData
