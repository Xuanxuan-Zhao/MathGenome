import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.FenchelMax

namespace FourVolumeAnalysis.AN17.Specs

universe u v

/-- The two alternative qualifications of Theorem 2.3. -/
def qualifiedFenchelDuality : Prop :=
  fenchelMaxBanach.{u,v} ∧ fenchelMaxFinite.{u,v}

/-- Real witnesses name the four finite values. No qualification or optimality
assumption is needed for the gap formula. -/
def fenchelGap : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (f : X → WithTop ℝ) (g : Y → WithTop ℝ),
    Proper f → IsConvex f → Proper g → IsConvex g →
    ∀ (x : X) (q : Y →L[ℝ] ℝ) (a b c d : ℝ),
    f x = a → g (A x) = b →
    conjugate f (-(q.comp A)) = c → conjugate g q = d →
    let F := a + c - (-(q.comp A)) x
    let G := b + d - q (A x)
    let total := a + b - (-c - d)
    0 ≤ F ∧ 0 ≤ G ∧ total = F + G ∧
      (total = 0 ↔ -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x))

end FourVolumeAnalysis.AN17.Specs
