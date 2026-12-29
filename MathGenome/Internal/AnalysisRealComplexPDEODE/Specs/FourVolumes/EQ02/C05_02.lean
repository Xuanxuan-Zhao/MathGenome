import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open Set Matrix
namespace FourVolumes.EQ02.C05_02
noncomputable section
variable {K : Type} [RCLike K] {n : ℕ}
abbrev V (K : Type) [RCLike K] (n : ℕ) := EuclideanSpace K (Fin n)
abbrev Mat (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
def domain (K : Type) [RCLike K] (n : ℕ) : Set (ℝ × V K n) := Ici 0 ×ˢ univ
def test (A : Mat K n) (a : ℝ) : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue (toLinAlgEquiv' (complexMatrix A)) z →
    z.re ≤ -a ∧ (z.re = -a → SemisimpleEigenvalue A z)
def rate (f : ℝ → V K n → V K n) (s a : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ExponentialEstimateAt (domain K n) f s r C a
def criteria (A : Mat K n) (f : ℝ → V K n → V K n) (s : ℝ) : Prop :=
  (StableAt (domain K n) f s ↔ test A 0) ∧
  (AsymptoticallyStableAt (domain K n) f s ↔ Hurwitz A) ∧
  (LocallyExponentiallyStableAt (domain K n) f s ↔ Hurwitz A) ∧
  (∀ a : ℝ, 0 < a → (rate f s a ↔ test A a)) ∧
  (Hurwitz A → (n = 0 → ∀ a : ℝ, 0 < a → rate f s a) ∧
    (n ≠ 0 → ∃ γ : ℝ, 0 < γ ∧
      IsGreatest (Complex.re '' {z | Module.End.HasEigenvalue
        (toLinAlgEquiv' (complexMatrix A)) z}) (-γ) ∧
      (∀ a : ℝ, 0 < a → a < γ → rate f s a) ∧
      (rate f s γ ↔ ∀ z : ℂ, Module.End.HasEigenvalue
        (toLinAlgEquiv' (complexMatrix A)) z → z.re = -γ → SemisimpleEigenvalue A z)))

def statement : Prop :=
  ∀ {K : Type} [RCLike K] {n : ℕ} (A : Mat K n) (s : ℝ), 0 ≤ s →
    criteria A (fun _ => toEuclideanLin A) s ∧
    ∀ b : ℝ → V K n, ContinuousOn b (Ici 0) →
      let f := fun t x => toEuclideanLin A x + b t
      (∀ p, criteria A (ErrorField f p) s) ∧
      ∀ p, ClassicalSolution (domain K n) f (Ici 0) p →
        ∀ I x, ClassicalSolution (domain K n) f I x ↔
          ClassicalSolution (domain K n) (ErrorField f p) I (ReferenceError p x)
end
end FourVolumes.EQ02.C05_02
