import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
namespace IndexGeometry.GEO12.Heat.Spectrum
open Sobolev Set
variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E)

/-- A shift strictly above one plus a uniform operator norm bound. -/
def Shift (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ 1 + c < a ∧ ∀ x v,
    Real.sqrt (A.h.h x (A.V x v) (A.V x v)).re ≤ c * Real.sqrt (A.h.h x v v).re

def localEntry (s : E.sections) (p : M) (i : Fin E.rank) (z : X M) : ℂ :=
  let x := (Sobolev.chart p).symm z
  E.coord p x (s.val x) i

def Estimates {ι : Type} (e : ι → ℝ) (φ : ι → E.sections) (a : ℝ) : Prop :=
  (∀ j, 1 ≤ e j + a) ∧
  (∀ m : ℕ, M.dim < 4 * m → Summable (fun j => ((e j + a) ^ (2*m))⁻¹)) ∧
  ∀ p i B, IsCompact B → B ⊆ domain E p univ → ∀ k : ℕ,
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ j z, z ∈ B →
      ‖iteratedFDeriv ℝ k (localEntry (φ j) p i) z‖ ≤ C * (e j + a)^N

def Spec : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E),
    (∃ a, Shift A a) ∧
    ∀ (μ : Volume A.g) (P : Partition E univ)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (Q : Presentation A μ H),
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
      (φ : ι → E.sections), Diagonalizes A μ Q P b e ∧
      (∀ j, Represents A μ (φ j).val (Q.dist (b j)).val ∧
        L A (φ j).val = (e j : ℂ) • (φ j).val) ∧
      (∀ R : ℝ, {j | e j ≤ R}.Finite) ∧
      ∀ a, Shift A a → Estimates e φ a

end IndexGeometry.GEO12.Heat.Spectrum
