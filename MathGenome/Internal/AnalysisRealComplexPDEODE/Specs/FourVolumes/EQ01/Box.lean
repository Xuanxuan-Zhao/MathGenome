import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FaceBasis
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HarmonicMaximum

noncomputable section
open Set Real
open P102.U4 (partialWord)
open scoped ContDiff
namespace FourVolumes.EQ01.Box
open Spatial.Spec FaceBasis
variable {D : ℕ} {𝕜 : Type} [RCLike 𝕜]

-- The normal coordinate is first.
def base (x : Space (D+1)) : Space D := WithLp.toLp 2 (fun i : Fin D => x i.succ)
def lengths (A : Fin D → ℝ) (L : ℝ) : Fin (D+1) → ℝ := Fin.cons L A
def closedBox (B : Fin D → ℝ) : Set (Space D) := {x | ∀ i, x i ∈ Icc 0 (B i)}

def kernel (A : Fin D → ℝ) (L : ℝ) (p : Mode D) (x : Space (D+1)) :=
  wave A p (base x) * (Real.sinh (frequency A p * x 0) / Real.sinh (frequency A p * L))

def term (A : Fin D → ℝ) (L : ℝ) (d : Space D → 𝕜) (p : Mode D) (x : Space (D+1)) :=
  kernel A L p x • coeff A p d

def extension (A : Fin D → ℝ) (L : ℝ) (d : Space D → 𝕜) (x : Space (D+1)) :=
  ∑' p, term A L d p x

def solves (A : Fin D → ℝ) (L : ℝ) (d : Space D → 𝕜) (u : Space (D+1) → 𝕜) : Prop :=
  ContinuousOn u (closedBox (lengths A L)) ∧ ContDiffOn ℝ 2 u (face (lengths A L)) ∧
  (∀ x ∈ face (lengths A L), laplacian u x = 0) ∧
  (∀ x ∈ closedBox (lengths A L), x 0 = L → u x = d (base x)) ∧
  (∀ x ∈ closedBox (lengths A L), x 0 = 0 ∨ base x ∉ face A → u x = 0)

def affine (L : ℝ) (a b : 𝕜) (z : ℝ) := (1-z/L) • a + (z/L) • b

namespace Spec
def series : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∀ A : Fin D → ℝ, (∀ i, 0 < A i) → ∀ L : ℝ, 0 < L →
  ∀ {𝕜 : Type} [RCLike 𝕜] (d : Space D → 𝕜), ContDiff ℝ ∞ d →
  HasCompactSupport d → tsupport d ⊆ face A →
  ∀ w : List (Fin (D+1)),
    (∀ N : ℕ, w.length + D < 2*N →
      ∃ C : ℝ, 0 ≤ C ∧
        Summable (fun p => C / frequency A p ^ (2*N - w.length)) ∧
        ∀ p x, x ∈ closedBox (lengths A L) →
          ‖partialWord (term A L d p) w x‖ ≤ C / frequency A p ^ (2*N - w.length)) ∧
    ∃ g : Space (D+1) → 𝕜, ContinuousOn g (closedBox (lengths A L)) ∧
      EqOn g (partialWord (extension A L d) w) (face (lengths A L)) ∧
      ∀ x ∈ closedBox (lengths A L), HasSum (fun p => partialWord (term A L d p) w x) (g x)

def dirichlet : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∀ A : Fin D → ℝ, (∀ i, 0 < A i) → ∀ L : ℝ, 0 < L →
  ∀ {𝕜 : Type} [RCLike 𝕜] (d : Space D → 𝕜), ContDiff ℝ ∞ d →
  HasCompactSupport d → tsupport d ⊆ face A →
    solves A L d (extension A L d) ∧
    ∀ u, solves A L d u → EqOn u (extension A L d) (closedBox (lengths A L))

def doubleSine : Prop :=
  ∀ A B L : ℝ, 0 < A → 0 < B → 0 < L →
  ∀ {𝕜 : Type} [RCLike 𝕜] (d : Space 2 → 𝕜) (x : Space 3),
  extension ![A,B] L d x =
    ∑' p : ℕ+ × ℕ+,
      let μ := π * √(((p.1 : ℝ) / A)^2 + ((p.2 : ℝ) / B)^2)
      (2 / √(A*B) * sin ((p.1 : ℝ)*π/A*x 1) * sin ((p.2 : ℝ)*π/B*x 2) *
        (Real.sinh (μ*x 0) / Real.sinh (μ*L))) • coeff ![A,B] ![p.1,p.2] d

def interval : Prop :=
  ∀ L : ℝ, 0 < L → ∀ {𝕜 : Type} [RCLike 𝕜] (a b : 𝕜),
  let solution := fun u : ℝ → 𝕜 => ContinuousOn u (Icc 0 L) ∧ u 0 = a ∧ u L = b ∧
    DifferentiableOn ℝ u (Ioo 0 L) ∧ ∀ z ∈ Ioo 0 L, HasDerivAt (deriv u) 0 z
  solution (affine L a b) ∧ ∀ u, solution u → EqOn u (affine L a b) (Icc 0 L)

end Spec
end FourVolumes.EQ01.Box
