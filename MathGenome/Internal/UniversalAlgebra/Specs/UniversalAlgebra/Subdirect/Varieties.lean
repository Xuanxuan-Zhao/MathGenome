import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s w

namespace UniversalAlgebra.SubdirectVarietySpec

open SetVarietyOperatorSpec

/-- The original members of a coded class that are nontrivial and
subdirectly irreducible. -/
def subdirectlyIrreducibleValue : OperatorType.{s, w} := fun V A =>
  V A ∧ @SubdirectClassificationSpec.subdirectlyIrreducibleValue
    _ A.Carrier A.nonempty A.algebra

/-- A variety consists of isomorphic copies of subalgebras of set-indexed
products of its subdirectly irreducible members, including the empty product. -/
def EqISP : Prop :=
  ∀ {sig : Signature.{s}} (V : SetAlgClass.{s, w} sig), varietyValue V →
    V = isoValue (subalgebraValue (productValue (subdirectlyIrreducibleValue V)))

/-- A variety is the least variety containing its subdirectly irreducible members. -/
def IsLeastVariety : Prop :=
  ∀ {sig : Signature.{s}} (V : SetAlgClass.{s, w} sig), varietyValue V →
    IsLeast {W : SetAlgClass.{s, w} sig |
      varietyValue W ∧ Set.Subset (subdirectlyIrreducibleValue V) W} V

/-- Varieties of one signature with identical subdirectly irreducible classes coincide. -/
def EqOfSameSubdirectlyIrreducible : Prop :=
  ∀ {sig : Signature.{s}} {V W : SetAlgClass.{s, w} sig},
    varietyValue V → varietyValue W →
    subdirectlyIrreducibleValue V = subdirectlyIrreducibleValue W → V = W

/-- A variety has no subdirectly irreducible members exactly when it
consists of all one-element algebras. -/
def EqEmptyIffTrivial : Prop :=
  ∀ {sig : Signature.{s}} (V : SetAlgClass.{s, w} sig), varietyValue V →
    (subdirectlyIrreducibleValue V = (∅ : Set (SetAlg.{s, w} sig)) ↔
      V = {A | Subsingleton A.Carrier})

end UniversalAlgebra.SubdirectVarietySpec
