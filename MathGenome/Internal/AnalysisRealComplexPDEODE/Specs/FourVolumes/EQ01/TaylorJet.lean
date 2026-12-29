import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols

noncomputable section
namespace FourVolumes.EQ01.TaylorJet.Spec
open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Symbols.Spec

abbrev polynomialType := {n N m : ℕ} → Space n → Jet ℝ n N m → Space n → Fin N → ℝ
def polynomial : polynomialType :=
  fun {n _ m} p c x j => ∑ a : Index n m,
    c a j * (∏ i : Fin n, (x i - p i) ^ a.2.val.count i) / (multiFactorial a.2.val : ℝ)

def realizesType : Prop :=
  ∀ {n N m : ℕ} (p : Space n) (c : Jet ℝ n N m), jet m (polynomial p c) p = c

end FourVolumes.EQ01.TaylorJet.Spec
