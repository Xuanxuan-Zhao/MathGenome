import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Rayleigh
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution

namespace Specs.NotesR057.P201.U061
open _root_.P201 P201Specs.Dirichlet Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060

/-- R057-P2-01-061. The first k+1 complex modes attain the upper bound. -/
def upperType : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)) (A : MatrixField (m + 1))
    (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (ev : ℕ → ℝ) (v : ℕ → Vℂ Ω),
    Monotone ev → EnergyIdentityC Ω A e ev → (∀ i, Jℂ Ω (v i) = e i) →
    ∀ k : ℕ, Module.finrank ℂ (Wₖ Ω v k) = k + 1 ∧ MaximumC Ω A (Wₖ Ω v k) (ev k)

end Specs.NotesR057.P201.U061
