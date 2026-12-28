import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.NatAlgebra

open Constructor
universe u v w

abbrev Obj (U : Type u) := Unit ⊕ U

def map {U : Type u} {V : Type v} (f : U → V) : Obj U → Obj V :=
  Sum.map id f

abbrev Algebra (U : Type u) := Obj U → U

def standard : Algebra Nat := Sum.elim (fun _ => 0) Nat.succ

def branches {U : Type u} (a : Algebra U) : U × (U → U) :=
  (a (.inl ()), fun x => a (.inr x))

def IsInitial {U : Type u} (a : Algebra U) : Prop :=
  ∀ (V : Type u) (b : Algebra V), ∃! f : U → V, Intertwines map a b f

def mapIdType : Prop := ∀ (U : Type u), map (id : U → U) = id

def mapCompType : Prop :=
  ∀ {U : Type u} {V : Type v} {W : Type w} (f : U → V) (g : V → W),
    map (g ∘ f) = map g ∘ map f

def branchesBijectiveType : Prop :=
  ∀ (U : Type u), Function.Bijective (branches (U := U))

def equationsType : Prop :=
  ∀ {V : Type u} (b : Algebra V) (f : Nat → V),
    Intertwines map standard b f ↔
      f 0 = (branches b).1 ∧ ∀ n, f (Nat.succ n) = (branches b).2 (f n)

def initialType : Prop :=
  ∀ (V : Type u) (b : Algebra V), ∃! f : Nat → V, Intertwines map standard b f

def uniqueIsoType : Prop :=
  ∀ {V : Type u} (b : Algebra V), IsInitial b →
    ∃! e : Nat ≃ V, Intertwines map standard b e ∧ Intertwines map b standard e.symm

end JointFoundations.FND01.NatAlgebra
