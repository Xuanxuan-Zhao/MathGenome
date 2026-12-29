import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Rayleigh

open P201 P201Specs.Dirichlet Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060
namespace Specs.NotesR057.P201.U061

/-- R057-P2-01-061. The lower bound uses only the energy expansion and
monotonicity, so no further restrictions on the matrix field are needed. -/
def lowerStatement : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m + 1)) (A : MatrixField (m + 1))
    (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (ev : ℕ → ℝ),
    Monotone ev → EnergyIdentityC Ω A e ev →
    ∀ (k : ℕ) (W : Submodule ℂ (Vℂ Ω)), Module.finrank ℂ W = k + 1 →
      ∃ u ∈ W, u ≠ 0 ∧ (∀ i : ℕ, i < k → coeffC Ω e i (Jℂ Ω u) = 0) ∧
        ev k ≤ Q Ω A u

end Specs.NotesR057.P201.U061
