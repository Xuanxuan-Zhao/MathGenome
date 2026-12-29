import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Expected

def holomorphicLimit : Prop :=
  ∀ {n : ℕ} {ι : Type} {p : Filter ι} [p.NeBot] {U : Set (Cn n)}
    {F : ι → Cn n → ℂ} {f : Cn n → ℂ}, IsOpen U →
    (∀ i, HolomorphicOn (F i) U) → TendstoCompactOpenOn F f p U →
    HolomorphicOn f U ∧ ∀ α : MultiIndex n,
      TendstoCompactOpenOn (fun i => mixedDeriv α (F i)) (mixedDeriv α f) p U

end FourVolumes.AN05.Expected
