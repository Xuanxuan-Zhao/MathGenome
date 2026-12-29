import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open Set Filter Topology
namespace FourVolumes.AN05.Collar
variable {n : ℕ}

def RegularDefining (D : Set (Cn n)) (ρ : Cn n → ℝ) : Prop :=
  ∀ p ∈ frontier D, ContDiffAt ℝ 3 ρ p ∧ fderiv ℝ ρ p ≠ 0 ∧ ρ p = 0 ∧
    ∀ᶠ x in 𝓝 p, (x ∈ D ↔ ρ x < 0) ∧ (x ∈ frontier D ↔ ρ x = 0)

def dz (u : Cn n → ℝ) (p v : Cn n) : ℂ :=
  ∑ j, partialZ j (fun x => (u x : ℂ)) p * v j

def Tube (D : Set (Cn n)) (r : ℝ) : Set (Cn n) :=
  {x | ∃ p ∈ frontier D, euclideanDist x p < r}

def NormalCoordinates (D : Set (Cn n)) (r : ℝ) (N P : Cn n → Cn n)
    (δ : Cn n → ℝ) : Prop :=
  IsOpen (Tube D r) ∧
  (∀ p ∈ frontier D, ContDiffAt ℝ 2 N p ∧ euclideanLength (N p) = 1 ∧
    ∀ s : ℝ, |s| < r → let x := p + s • N p;
                        x ∈ Tube D r ∧ P x = p ∧ δ x = s) ∧
  ∀ x ∈ Tube D r, ContDiffAt ℝ 2 P x ∧ ContDiffAt ℝ 3 δ x ∧
    P x ∈ frontier D ∧ |δ x| < r ∧ x = P x + δ x • N (P x) ∧
    (x ∈ D ↔ δ x < 0) ∧ euclideanDist x (P x) = |δ x| ∧
    (∀ q ∈ frontier D, q ≠ P x → |δ x| < euclideanDist x q) ∧
    ∀ v : Cn n, fderiv ℝ δ x v =
      ∑ j, ((star (N (P x) j)) * v j).re

def Expected : Prop :=
  ∀ {n : ℕ} (D : Set (Cn n)) (ρ : Cn n → ℝ), IsDomain D →
    Bornology.IsBounded D → RegularDefining D ρ →
    ∃ (r : ℝ) (N P : Cn n → Cn n) (δ a : Cn n → ℝ), 0 < r ∧
      NormalCoordinates D r N P δ ∧
      (∀ x ∈ Tube D r, ContDiffAt ℝ 2 a x ∧ 0 < a x ∧ ρ x = a x * δ x) ∧
      ∀ p ∈ frontier D, ∀ v : Cn n,
        (dz ρ p v = 0 ↔ dz δ p v = 0) ∧
        (dz δ p v = 0 → leviForm ρ p v = (a p : ℂ) * leviForm δ p v)
end FourVolumes.AN05.Collar
