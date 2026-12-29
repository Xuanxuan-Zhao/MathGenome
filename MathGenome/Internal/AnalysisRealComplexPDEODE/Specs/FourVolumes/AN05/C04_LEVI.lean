import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LogPSH

namespace FourVolumes.AN05.Specs

def smoothLevi : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ}, IsOpen D → ContDiffOn ℝ 2 u D →
    (IsPlurisubharmonicOn D (fun z => (u z : EReal)) ↔
      ∀ z ∈ D, ∀ v, (leviForm u z v).im = 0 ∧ 0 ≤ (leviForm u z v).re)

def strictLevi : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ}, IsOpen D → ContDiffOn ℝ 2 u D →
    (IsStrictlyPlurisubharmonicOn D (fun z => (u z : EReal)) ↔
      ∀ z ∈ D, ∀ v, v ≠ 0 → (leviForm u z v).im = 0 ∧ 0 < (leviForm u z v).re)

def leviLog : Prop := logPSH

end FourVolumes.AN05.Specs
