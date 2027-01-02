import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes

/-! Transparent aliases for the shared numerical string operations. -/
namespace PC2D1.FND05.StringCodes.Impl

abbrev cons : Nat → Nat → Nat := StringCodes.cons
abbrev code : List Nat → Nat := StringCodes.code
abbrev head : Nat → Nat := StringCodes.head
abbrev tail : Nat → Nat := StringCodes.tail
abbrev tails : Nat → Nat → Nat := StringCodes.tails
abbrev read : Nat → Nat → Nat := StringCodes.read
abbrev length : Nat → Nat := StringCodes.length
abbrev decode : Nat → List Nat := StringCodes.decode
abbrev replace : Nat → Nat → Nat → Nat := StringCodes.replace
abbrev concat : Nat → Nat → Nat := StringCodes.concat

end PC2D1.FND05.StringCodes.Impl
