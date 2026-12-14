import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Smooth separation of column variables in the Eisenstein estimates.
The input points are already normalized by their column scales. -/

noncomputable section

open scoped BigOperators ContDiff

namespace LocalUniformity.Eisenstein.SeparationSpec

/-- A fixed compact sampling range and an open larger range for smooth cutoffs. -/
structure Window (V : Type) [TopologicalSpace V] where
  core : Set V
  outer : Set V
  compact_core : IsCompact core
  open_outer : IsOpen outer
  core_subset : core ⊆ outer

abbrev Joint (V W : Type) := WithLp 2 (V × W)

def join {V W : Type} (x : V) (y : W) : Joint V W := WithLp.toLp 2 (x, y)

def jointOuter {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    (A : Window V) (B : Window W) : Set (Joint V W) :=
  WithLp.ofLp ⁻¹' (A.outer ×ˢ B.outer)

def rowNorm {ι : Type} (rows : Finset ι) (f : ι → ℂ) : ℝ :=
  Real.sqrt (∑ h ∈ rows, ‖f h‖ ^ 2)

def columnSum {ι β : Type} (cols : Finset β) (a : ι → β → ℂ)
    {V : Type} (x : β → V) (test : V → ℂ) (h : ι) : ℂ :=
  ∑ b ∈ cols, a h b * test (x b)

/-- The same test is used in every row, and is supported in the larger range. -/
def SmoothRows {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Window V) (j : ℕ) {ι β : Type} (rows : Finset ι) (cols : Finset β)
    (a : ι → β → ℂ) (x : β → V) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ test : V → ℂ, ContDiff ℝ ∞ test → tsupport test ⊆ A.outer →
    HasCjBound j Set.univ test 1 → rowNorm rows (columnSum cols a x test) ≤ L

def bilinearStatement : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : Window V) (B : Window W) (j s : ℕ),
    Module.finrank ℝ V + Module.finrank ℝ W + 2*j < s →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι β γ : Type} (rows : Finset ι) (cols₁ : Finset β) (cols₂ : Finset γ)
        (a : ι → β → ℂ) (b : ι → γ → ℂ) (x : β → V) (y : γ → W)
        (K : ι → Joint V W → ℂ) (U L R : ℝ),
        0 ≤ U → (∀ i ∈ cols₁, x i ∈ A.core) → (∀ i ∈ cols₂, y i ∈ B.core) →
        (∀ h ∈ rows, HasCjBound s (jointOuter A B) (K h) U) →
        SmoothRows A j rows cols₁ a x L → SmoothRows B j rows cols₂ b y R →
        (∑ h ∈ rows, ‖∑ i ∈ cols₁, ∑ k ∈ cols₂, a h i * b h k * K h (join (x i) (y k))‖)
          ≤ C * U * L * R

def linearStatement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Window V) (j s : ℕ),
    Module.finrank ℝ V + j < s →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι β : Type} (rows : Finset ι) (cols : Finset β)
        (a : ι → β → ℂ) (x : β → V) (K : ι → V → ℂ) (U L : ℝ),
        0 ≤ U → (∀ i ∈ cols, x i ∈ A.core) →
        (∀ h ∈ rows, HasCjBound s A.outer (K h) U) → SmoothRows A j rows cols a x L →
        rowNorm rows (fun h => ∑ i ∈ cols, a h i * K h (x i)) ≤ C * U * L

def MatrixRows {ι β : Type} (rows : Finset ι) (cols : Finset β)
    (a : ι → β → ℂ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ z : β → ℂ,
    rowNorm rows (fun h => ∑ i ∈ cols, a h i * z i) ≤ L * rowNorm cols z

def divisorSum {β δ : Type} (divs : β → Finset δ) (w : β → δ → ℂ)
    (i : β) : ℝ :=
  ∑ d ∈ divs i, ‖w i d‖

/-- The two coordinates on each side can be the column size and the size of a
divisor. Arbitrary incidence families include the case of a single term per
column. Unit-bounded divisor weights give at most the corresponding divisor count. -/
def divisorStatement : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : Window V) (B : Window W) (s : ℕ),
    Module.finrank ℝ V + Module.finrank ℝ W < s →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι β γ δ ε : Type} (rows : Finset ι) (cols₁ : Finset β) (cols₂ : Finset γ)
        (divs₁ : β → Finset δ) (divs₂ : γ → Finset ε)
        (a : ι → β → ℂ) (b : ι → γ → ℂ) (z : β → ℂ) (z' : γ → ℂ)
        (w : β → δ → ℂ) (w' : γ → ε → ℂ)
        (x : β → δ → V) (y : γ → ε → W)
        (K : ι → Joint V W → ℂ) (U L R : ℝ),
        0 ≤ U → (∀ i ∈ cols₁, ∀ d ∈ divs₁ i, x i d ∈ A.core) →
        (∀ k ∈ cols₂, ∀ e ∈ divs₂ k, y k e ∈ B.core) →
        (∀ h ∈ rows, HasCjBound s (jointOuter A B) (K h) U) →
        MatrixRows rows cols₁ a L → MatrixRows rows cols₂ b R →
        (∑ h ∈ rows, ‖∑ i ∈ cols₁, ∑ k ∈ cols₂, ∑ d ∈ divs₁ i, ∑ e ∈ divs₂ k,
          (a h i * z i * w i d) * (b h k * z' k * w' k e) * K h (join (x i d) (y k e))‖) ≤
          C * U * (L * rowNorm cols₁ (fun i => z i * (divisorSum divs₁ w i : ℂ))) *
            (R * rowNorm cols₂ (fun k => z' k * (divisorSum divs₂ w' k : ℂ)))

end LocalUniformity.Eisenstein.SeparationSpec
