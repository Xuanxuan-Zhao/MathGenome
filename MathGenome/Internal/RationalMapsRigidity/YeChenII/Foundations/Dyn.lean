import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.NormalDefs

namespace YeChenII

def iterateFamily : DynSpec.iterateFamily_type := fun f =>
  Set.range (ratIterate f)

@[inherit_doc DynSpec.fatouSet]
def fatouSet : DynSpec.dynamicalSet_type := fun f =>
  ⋃₀ {U | NormalOn U (iterateFamily f)}

def juliaSet : DynSpec.dynamicalSet_type := fun f => (fatouSet f)ᶜ

@[inherit_doc DynSpec.fatouComponent]
noncomputable def fatouComponent : DynSpec.orbit_type := fun f x =>
  connectedComponentIn (fatouSet f) x

@[inherit_doc DynSpec.forwardOrbit]
def forwardOrbit : DynSpec.orbit_type := fun f x => Set.range (fun n => ratIterate f n x)

@[inherit_doc DynSpec.backwardOrbit]
def backwardOrbit : DynSpec.orbit_type := fun f x => {y | ∃ n : ℕ, ratIterate f n y = x}

@[inherit_doc DynSpec.HasExactPeriod]
def HasExactPeriod : DynSpec.exactPeriod_type := fun f x n =>
  0 < n ∧ ratIterate f n x = x ∧
    ∀ m : ℕ, 0 < m → m < n → ratIterate f m x ≠ x

def IsPeriodic : DynSpec.pointPredicate_type := fun f x => ∃ n : ℕ, HasExactPeriod f x n

@[inherit_doc DynSpec.IsPreperiodic]
def IsPreperiodic : DynSpec.pointPredicate_type := fun f x => ∃ n : ℕ, IsPeriodic f (ratIterate f n x)

end YeChenII
