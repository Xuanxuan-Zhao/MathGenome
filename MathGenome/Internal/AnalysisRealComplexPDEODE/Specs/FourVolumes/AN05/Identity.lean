import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Topology.Order.LocalExtr

namespace FourVolumes.AN05.Expected

def identityOnDomain : Prop :=
  ∀ {n : ℕ} {U V : Set (Cn n)} {f g : Cn n → ℂ},
    IsOpen U → IsConnected U → HolomorphicOn f U → HolomorphicOn g U →
    IsOpen V → V.Nonempty → V ⊆ U → Set.EqOn f g V → Set.EqOn f g U

def maximumModulus : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ} {a : Cn n},
    IsOpen U → IsConnected U → HolomorphicOn f U → a ∈ U →
    IsLocalMaxOn (fun z => ‖f z‖) U a → ∀ z ∈ U, f z = f a

end FourVolumes.AN05.Expected
