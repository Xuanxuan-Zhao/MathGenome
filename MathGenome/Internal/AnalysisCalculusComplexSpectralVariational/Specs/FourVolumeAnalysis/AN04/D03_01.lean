import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.Meromorphic
import Mathlib.Data.Set.Card

namespace Specs.FourVolumeAnalysis.AN04
open _root_.D12Complex

def entireLittlePicard_type : Prop :=
  ∀ f : ℂ → ℂ, HolomorphicOn Set.univ f →
    (¬ ∃ c : ℂ, ∀ z, f z = c) → (Set.range f)ᶜ.encard ≤ 1

def meromorphicLittlePicard_type : Prop :=
  ∀ F : ℂ → RiemannSphere, ScalarMeromorphicOn Set.univ F →
    (¬ ∃ c : RiemannSphere, ∀ z, F z = c) → (Set.range F)ᶜ.encard ≤ 2

end Specs.FourVolumeAnalysis.AN04
