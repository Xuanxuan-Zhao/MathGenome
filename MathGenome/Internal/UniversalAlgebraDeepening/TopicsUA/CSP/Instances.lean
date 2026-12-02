import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances

namespace TopicsUA.CSP

universe u v w

namespace Instance

variable {L : Signature.{u}} (I : Instance L) (D : Template.{u, v} L)

/-- An assignment gives a value to each listed variable. -/
abbrev Assignment := Fin I.numVars → D.Carrier

/-- Every constraint scope, evaluated under the assignment, belongs to its relation.
For arity zero this tests membership of the empty tuple. -/
def Satisfies (a : I.Assignment D) : Prop :=
  ∀ c ∈ I.constraints, a ∘ c.2 ∈ D.Rel c.1

/-- An instance is satisfiable if it admits a satisfying assignment. -/
def Satisfiable : Prop :=
  ∃ a : I.Assignment D, I.Satisfies D a

end Instance

namespace RelStructure

variable {L : Signature.{u}} (A : RelStructure.{u, v} L) (B : RelStructure.{u, w} L)

/-- A relational homomorphism preserves membership in each basic relation. -/
def IsHom (f : A.Carrier → B.Carrier) : Prop :=
  ∀ s (x : Fin (L.arity s) → A.Carrier), x ∈ A.Rel s → f ∘ x ∈ B.Rel s

/-- A map together with its relation-preservation property. -/
abbrev Hom := {f : A.Carrier → B.Carrier // A.IsHom B f}

/-- In the relational power, a tuple belongs to the relation if all of its
coordinate tuples belong to the original relation. -/
def power (n : Nat) : RelStructure.{u, v} L where
  Carrier := Fin n → A.Carrier
  Rel s := {x | ∀ i : Fin n, (fun j => x j i) ∈ A.Rel s}

end RelStructure
end TopicsUA.CSP
