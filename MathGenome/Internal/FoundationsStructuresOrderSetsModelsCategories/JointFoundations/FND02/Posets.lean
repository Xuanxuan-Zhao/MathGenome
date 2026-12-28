import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets

namespace JointFoundations.FND02.Forcing

-- Re-export the shared predicates for use in forcing arguments.
universe w
abbrev stronger {M : Type w} := @Core.Forcing.stronger M
abbrev isPreorder {M : Type w} := @Core.Forcing.isPreorder M
abbrev isPoset {M : Type w} := @Core.Forcing.isPoset M
abbrev greatest {M : Type w} := @Core.Forcing.greatest M
abbrev isForcing {M : Type w} := @Core.Forcing.isForcing M
abbrev compatible {M : Type w} := @Core.Forcing.compatible M
abbrev incompatible {M : Type w} := @Core.Forcing.incompatible M
abbrev antichain {M : Type w} := @Core.Forcing.antichain M
abbrev atMostCountable {M : Type w} := @Core.Forcing.atMostCountable M
abbrev ccc {M : Type w} := @Core.Forcing.ccc M
abbrev denseBelow {M : Type w} := @Core.Forcing.denseBelow M
abbrev dense {M : Type w} := @Core.Forcing.dense M
abbrev predenseBelow {M : Type w} := @Core.Forcing.predenseBelow M
abbrev predense {M : Type w} := @Core.Forcing.predense M
abbrev isOpen {M : Type w} := @Core.Forcing.isOpen M
abbrev filterOn {M : Type w} := @Core.Forcing.filterOn M
abbrev isFilter {M : Type w} := @Core.Forcing.isFilter M
abbrev genericOver {M : Type w} := @Core.Forcing.genericOver M
abbrev isGeneric {M : Type w} := @Core.Forcing.isGeneric M
abbrev descending {M : Type w} := @Core.Forcing.descending M
abbrev lowerBound {M : Type w} := @Core.Forcing.lowerBound M
abbrev countablyClosed {M : Type w} := @Core.Forcing.countablyClosed M

end JointFoundations.FND02.Forcing
