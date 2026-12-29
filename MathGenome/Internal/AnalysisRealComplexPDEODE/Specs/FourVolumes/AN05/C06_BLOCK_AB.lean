import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockGenerators

namespace FourVolumes.AN05.BlockAB
open BlockGenerators

/-- Generation by neighborhood germs and positive-degree vanishing for
all rectangular and planar products, with the closed polydisc specialization. -/
def statement : Prop :=
  (∀ d : ℕ, CartanAt d true) ∧
  ∀ {m : ℕ} (a : Cn m) (r : Polyradius m), ∃ d, ProductDim (closedPolydisc a r) d

end FourVolumes.AN05.BlockAB
