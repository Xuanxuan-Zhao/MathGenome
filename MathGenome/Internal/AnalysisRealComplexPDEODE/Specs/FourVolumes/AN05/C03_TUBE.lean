import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull

namespace FourVolumes.AN05.Expected

def uniformTubes : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    ∀ {r : ℝ} (hr : 0 < r),
    let R : Polyradius n := ⟨fun _ => r, fun _ => hr⟩
    (∀ x ∈ K, closedPolydisc x R ⊆ D) →
    ∀ a ∈ holomorphicHull D K, ∀ h : Cn n → ℂ, HolomorphicOn h D →
      ∃ g : Cn n → ℂ,
        HasPolydiscSeries g (fun α => mixedDeriv α h a / (multiFactorial α : ℂ)) a R ∧
        Set.EqOn g h (connectedComponentIn (polydisc a R ∩ D) a)

end FourVolumes.AN05.Expected
