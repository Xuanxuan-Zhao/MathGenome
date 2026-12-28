import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanTest
import Mathlib.CategoryTheory.SmallObject.Construction
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

open CategoryTheory Limits SmallObject
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.HornStages
universe u
abbrev Index := Σ n : ℕ, Fin (n+2)
abbrev hornMap (j : Index) := HornInclusion.{u} (j.1+1) j.2
variable {A B : SSet.{u}} (f : A ⟶ B)

def stage : ℕ → (Σ X : SSet.{u}, (X ⟶ B)) :=
  Nat.rec ⟨A,f⟩ (fun _ s => ⟨_, πFunctorObj hornMap s.2⟩)

abbrev step (n : ℕ) : (stage f n).1 ⟶ (stage f (n+1)).1 :=
  ιFunctorObj hornMap (stage f n).2

def diagram : ℕ ⥤ SSet.{u} := Functor.ofSequence (step f)
abbrev Z := colimit (diagram f)
abbrev inc (n : ℕ) : (stage f n).1 ⟶ Z f := colimit.ι (diagram f) n
abbrev i : A ⟶ Z f := inc f 0
abbrev Problem (n : ℕ) := FunctorObjIndex hornMap (stage f n).2
abbrev cell (n : ℕ) (x : Problem f n) : Δ[x.i.1+1] ⟶ Z f :=
  Sigma.ι (functorObjTgtFamily hornMap (stage f n).2) x ≫
    ρFunctorObj hornMap (stage f n).2 ≫ inc f (n+1)

def Retain (U V : (Z f).Subcomplex) : Prop :=
  ∃ (n : ℕ) (x : Problem f n) (h : U ≤ V)
    (a : (Λ[x.i.1+1,x.i.2] : SSet) ⟶ U) (b : Δ[x.i.1+1] ⟶ V),
    b ≫ V.ι = cell f n x ∧ IsPushout a (hornMap x.i) (SSet.Subcomplex.homOfLE h) b

def FiniteSupport : Prop :=
  ∀ K : (Z f).Subcomplex, K.toSSet.Finite →
    ∃ (C : A.Subcomplex) (D : (Z f).Subcomplex),
      C.toSSet.Finite ∧ D.toSSet.Finite ∧ K ≤ D ∧
      Relation.ReflTransGen (Retain f) (SSet.Subcomplex.range (C.ι ≫ i f)) D

def result : Prop :=
  ∀ {A B : SSet.{u}} (f : A ⟶ B), IsKanComplex B →
    (∀ n, Mono (inc f n)) ∧
    (∃ p : Z f ⟶ B, i f ≫ p = f ∧ (∀ n, inc f n ≫ p = (stage f n).2) ∧
      IsKanFibration p) ∧ IsKanComplex (Z f) ∧
    (∀ L : SSet.{u}, IsKanComplex L → IsTrivialKanFibration (ExponentialPrecomp (i f) L)) ∧
    KanTest (i f) ∧ FiniteSupport f
end Specs.JointFoundations.FND08.HornStages
