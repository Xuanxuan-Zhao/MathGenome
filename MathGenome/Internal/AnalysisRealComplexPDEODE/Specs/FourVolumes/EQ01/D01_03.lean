import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series

open FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.D01_03.Spec

def firstOrderType : Prop :=
  ∀ {d N : ℕ} (x : Fin d → ℝ) (F : FirstRhs d N ℝ) (g : FirstData d N ℝ),
    FirstAnalytic x F g →
    ∃ u, FirstSolution x F g u ∧
      ∀ v, FirstSolution x F g v → SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u

def holomorphicFirstOrderType : Prop :=
  ∀ {d N : ℕ} (x : Fin d → ℂ) (F : FirstRhs d N ℂ) (g : FirstData d N ℂ),
    FirstAnalytic x F g →
    ∃ u, FirstSolution x F g u ∧
      ∀ v, FirstSolution x F g v → SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u

noncomputable section
open Filter Topology
open scoped Classical

abbrev CValues (N : ℕ) := Fin N → ℂ
abbrev RealST (d : ℕ) := Option (Fin d) → ℝ
abbrev CArgs (d N : ℕ) := RealST d × CValues N × (Fin d → CValues N)

variable {d N : ℕ}

def cInitial (x : Fin d → ℝ) (g : (Fin d → ℝ) → CValues N) : CArgs d N :=
  (fun i => i.elim 0 x, g x, fun j => fderiv ℝ g x (Pi.single j 1))

def cJet (u : RealST d → CValues N) (y : RealST d) : CArgs d N :=
  (y, u y, fun j => fderiv ℝ u y (Pi.single (some j) 1))

def CSolution (x : Fin d → ℝ) (F : CArgs d N → CValues N)
    (g : (Fin d → ℝ) → CValues N) (u : RealST d → CValues N) : Prop :=
  let a : RealST d := fun i => i.elim 0 x
  AnalyticAt ℝ u a ∧
    (∀ᶠ z in 𝓝 x, u (fun i => i.elim 0 z) = g z) ∧
    ∀ᶠ y in 𝓝 a, fderiv ℝ u y (Pi.single none 1) = F (cJet u y)

def complexFirstOrderType : Prop :=
  ∀ {d N : ℕ} (x : Fin d → ℝ) (F : CArgs d N → CValues N)
    (g : (Fin d → ℝ) → CValues N),
    AnalyticAt ℝ g x → AnalyticAt ℝ F (cInitial x g) →
    ∃ u, CSolution x F g u ∧
      ∀ v, CSolution x F g v → SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u

end
end FourVolumes.EQ01.D01_03.Spec
