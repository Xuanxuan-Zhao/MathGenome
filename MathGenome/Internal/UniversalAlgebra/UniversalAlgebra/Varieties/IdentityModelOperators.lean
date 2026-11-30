import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe s x u

namespace UniversalAlgebra.Varieties

variable {S : Signature.{s}} {X : Type x}

/-- An identity holds in a class when it holds in every member of the class. -/
def SatisfiesIdentity (K : Set (NonemptyAlg.{s, u} S)) (p q : Term S X) : Prop :=
  ∀ A ∈ K, A.val.algebra.SatisfiesIdentity p q

/-- The finite-context identities valid in every member of a class. -/
def Id (K : Set (NonemptyAlg.{s, u} S)) : Set (ContextualIdentity S) :=
  {e | ∀ A ∈ K, A.val.algebra.SatisfiesContextualIdentity e}

/-- The class of all nonempty algebras satisfying the given set of identities. -/
def Mod (E : Set (ContextualIdentity S)) : Set (NonemptyAlg.{s, u} S) :=
  {A | A.val.algebra.SatisfiesIdentities E}

end UniversalAlgebra.Varieties

namespace UniversalAlgebra.SetAlgClass

universe w

variable {S : Signature.{s}} {X : Type x}

/-- A named identity holds in a class if it holds in each of its set-coded members. -/
def SatisfiesIdentity (K : SetAlgClass.{s, w} S) (p q : Term S X) : Prop :=
  ∀ A, K A → A.algebra.SatisfiesIdentity p q

/-- The finite-context identities valid in every member of a set-coded class. -/
def Id (K : SetAlgClass.{s, w} S) : Set (ContextualIdentity S) :=
  {e | ∀ A, K A → A.algebra.SatisfiesContextualIdentity e}

/-- All nonempty set-algebras satisfying the given identities. -/
def Mod (E : Set (ContextualIdentity S)) : SetAlgClass.{s, w} S :=
  fun A => A.algebra.SatisfiesIdentities E

end UniversalAlgebra.SetAlgClass
