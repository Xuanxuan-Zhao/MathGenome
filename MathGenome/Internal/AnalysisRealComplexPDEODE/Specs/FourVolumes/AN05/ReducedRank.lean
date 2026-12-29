import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ

open Filter Topology
namespace FourVolumes.AN05

/-- Local generation written in representatives of holomorphic germs. -/
def GeneratesReducedAt {n s : ℕ} (Z : Set (Cn n)) (G : Cn n → Cn s) (x : Cn n) : Prop :=
  (∀ᶠ z in 𝓝 x, z ∈ Z → G z = 0) ∧
  ∀ (h : Cn n → ℂ) (V : Set (Cn n)), IsOpen V → x ∈ V → HolomorphicOn h V →
    (∀ᶠ z in 𝓝 x, z ∈ Z → h z = 0) →
    ∃ (W : Set (Cn n)) (c : Cn n → Cn s), x ∈ W ∧ HolomorphicMapOn c W ∧
      ∀ᶠ z in 𝓝 x, h z = ∑ i, c z i * G z i

/-- Coordinates centered at the germ. The test holds throughout a neighborhood
on the given representative, with the full reduced ideal generated at each stalk. -/
def Expected.reducedRank : Prop :=
  ∀ {n d s : ℕ} {U Z : Set (Cn n)} (S : OriginGerm n) (G : Cn n → Cn s),
    (0 : Cn n) ∈ U → IsAnalyticSubset U Z → RepresentsGerm S Z →
    PureGermDimension S d → HolomorphicMapOn G U →
    (∀ x ∈ Z, GeneratesReducedAt Z G x) →
    ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z →
      ((∃ k, ReducedRegularAt Z x k) ↔
        Module.finrank ℂ (LinearMap.range (fderiv ℂ G x).toLinearMap) = n - d)

end FourVolumes.AN05
