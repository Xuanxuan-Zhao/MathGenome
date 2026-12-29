import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StartControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_05

open Set Filter MeasureTheory Metric
open scoped Topology
namespace FourVolumes.EQ02.VaryingLimit
open StartControl
universe u v
variable {E : Type u} [NormedAddCommGroup E]

def LocalRates (g : ℕ → ℝ → E → E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ J, ∃ a b r : ℝ, 0 < r ∧ Icc a b ∈ 𝓝 t ∧
    ∃ l : ℝ → ℝ, IntegrableOn l (Icc a b) ∧ ∀ j,
      ∀ᵐ q ∂volume.restrict (Icc a b), ∀ y ∈ closedBall (x t) r,
        ∀ z ∈ closedBall (x t) r, ‖g j q y - g j q z‖ ≤ l q * ‖y - z‖

def Rates (g : ℕ → ℝ → E → E) (J : Set ℝ) (x : ℝ → E) (l : ℕ → ℝ → ℝ) : Prop :=
  (∀ j, IntegrableOn (l j) J) ∧ (∃ C : ℝ, ∀ j, (∫ t in J, l j t) ≤ C) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ᵐ t ∂volume.restrict J, ∀ j, 0 ≤ l j t ∧
    ∀ y ∈ closedBall (x t) r, ∀ z ∈ closedBall (x t) r,
      ‖g j t y - g j t z‖ ≤ l j t * ‖y - z‖

def Residual (g : ℕ → ℝ → E → E) (f : ℝ → E → E) (J : Set ℝ) (x : ℝ → E) : Prop :=
  Tendsto (fun j => ∫ t in J, ‖g j t (x t) - f t (x t)‖) atTop (𝓝 0)

def commonType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] {g : ℕ → ℝ → E → E}
    {I : Set ℝ} {x : ℝ → E} {a b : ℝ}, IsOpen I → ContinuousOn x I →
    Icc a b ⊆ I → a ≤ b → LocalRates g (Icc a b) x →
    ∃ l, Rates g (Icc a b) x (fun _ => l)

def varyingType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {a b s : ℝ}
    {U : ℕ → Set (ℝ × E)} {g : ℕ → ℝ → E → E} {l : ℕ → ℝ → ℝ},
    IsOpen I → ACSolution V f I x → Icc a b ⊆ I → s ∈ Icc a b →
    (∀ j, LocalCaratheodory (U j) (g j)) → CommonSpeed U g (Icc a b) x →
    Rates g (Icc a b) x l → Residual g f (Icc a b) x →
    ∀ (τ : ℕ → ℝ) (ξ : ℕ → E), Tendsto τ atTop (𝓝 s) → Tendsto ξ atTop (𝓝 (x s)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∃ K y, MaximalACSolution (U j) (g j) K y ∧ BasedAt K y (τ j) (ξ j)) ∧
      ∀ K y, MaximalACSolution (U j) (g j) K y → BasedAt K y (τ j) (ξ j) →
        Icc a b ⊆ K ∧ ∀ t ∈ Icc a b, dist (y t) (x t) < ε ∧
          dist (y t) (x t) ≤ Real.exp (∫ q in Icc a b, l j q) *
            (dist (y s) (x s) + ∫ q in Icc a b, ‖g j q (x q) - f q (x q)‖)

def parameterType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [TopologicalSpace P] {D : Set P} {p : P} {q : ℕ → P}
    {F : ℝ → E → P → E} {V : Set (ℝ × E)} {I : Set ℝ} {x : ℝ → E}
    {a b : ℝ} {U : ℕ → Set (ℝ × E)} {m : ℝ → ℝ},
    ACSolution V (FieldSlice F p) I x → Icc a b ⊆ I →
    (∀ j, LocalCaratheodory (U j) (FieldSlice F (q j))) →
    CommonSpeed U (fun j => FieldSlice F (q j)) (Icc a b) x →
    Tendsto q atTop (𝓝[D] p) →
    (∀ᵐ t ∂volume.restrict (Icc a b), ContinuousWithinAt (F t (x t)) D p) →
    IntegrableOn m (Icc a b) →
    (∀ᵐ t ∂volume.restrict (Icc a b), ‖F t (x t) p‖ ≤ m t ∧ ∀ j, ‖F t (x t) (q j)‖ ≤ m t) →
    Residual (fun j => FieldSlice F (q j)) (FieldSlice F p) (Icc a b) x

def exampleType : Prop :=
  let n := fun j : ℕ => (j : ℝ) + 1
  let g := fun j (_ : ℝ) (u : ℝ) => min 1 (n j * |u|)
  let J := Icc (0 : ℝ) 1
  let x := fun _ : ℝ => (0 : ℝ)
  let f := fun _ _ : ℝ => (0 : ℝ)
  ACSolution univ f univ x ∧
  (∀ j, LocalCaratheodory univ (g j)) ∧ CommonSpeed (fun _ => univ) g J x ∧
  (∀ j, IntegrableOn (fun _ => n j) J ∧ ∀ t y z,
    ‖g j t y - g j t z‖ ≤ n j * ‖y - z‖) ∧
  Residual g f J x ∧ Tendsto (fun j => 1 / n j) atTop (𝓝 0) ∧
  ∀ j, ∃ K y, MaximalACSolution univ (g j) K y ∧ BasedAt K y 0 (1 / n j) ∧
    J ⊆ K ∧ (∀ t ∈ J, y t = 1 / n j + t) ∧ 1 ≤ dist (y 1) (x 1)

end FourVolumes.EQ02.VaryingLimit
