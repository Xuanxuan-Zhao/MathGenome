import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PeriodicFourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open MeasureTheory AN06.Fourier Complex FourierTransform
open scoped ENat ENNReal SchwartzMap TemperedDistribution LineDeriv
namespace JointExpansions.AN19.BModel

abbrev period := 2 * Real.pi
instance periodPos : Fact (0 < period) := ⟨by unfold period; positivity⟩

/-- Smooth coefficients in the b-frame in a lifted product chart. -/
structure Field (q : ℕ) where
  normal : ℝ × (Fin q → ℝ) → ℝ
  tangent : ℝ × (Fin q → ℝ) → Fin q → ℝ
  smoothN : ContDiff ℝ (↑(⊤ : ℕ∞)) normal
  smoothT : ContDiff ℝ (↑(⊤ : ℕ∞)) tangent

variable {q : ℕ}
def Field.vector (V : Field q) (z : ℝ × (Fin q → ℝ)) :=
  (z.1 * V.normal z, V.tangent z)

def Field.symbol (V : Field q) (z : ℝ × (Fin q → ℝ)) (t : ℝ) (η : Fin q → ℝ) :=
  V.normal z * t + ∑ j, V.tangent z j * η j

def principal (t : ℝ) (η : Fin q → ℝ) := t^2 + ∑ j, η j ^ 2

abbrev Line := Lp ℂ 2 (volume : Measure ℝ)
abbrev Modes (q : ℕ) := lp (fun _ : Frequency q => Line) 2
abbrev Slice (q : ℕ) := Periodic.Space period q
abbrev Cylinder (q : ℕ) := Lp (Slice q) 2 (volume : Measure ℝ)

/-- Physical representatives of the weighted L² space. The normalized Haar
norm is converted to the volume norm by the factor period^q in its square. -/
def Represents (δ : ℝ) (u : ℝ → Slice q) (f : Cylinder q) : Prop :=
  ∀ᵐ s : ℝ, u (Real.exp s) = (Real.exp s ^ δ : ℝ) • f s

def tau (ξ : ℝ) := 2 * Real.pi * ξ
def weight (k : Frequency q) (ξ : ℝ) := 1 + principal (tau ξ) (fun j => k j)
def multiplier (c δ : ℝ) (k : Frequency q) (ξ : ℝ) : ℂ :=
  ↑(principal (tau ξ) (fun j => k j) + c^2 - δ^2) - 2 * I * δ * tau ξ

/-- Normal and tangential weak derivatives tested on Schwartz functions
times individual periodic modes, in log coordinates after weight removal. -/
def Weak (a : Option (Fin q)) (f g : Modes q) : Prop :=
  ∀ k, match a with
  | none => (g k : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (f k : 𝓢'(ℝ, ℂ))
  | some j => g k = (I * (k j : ℂ)) • f k

def Jet (f : Modes q) (d : Option (Fin q) → Modes q)
    (h : Option (Fin q) → Option (Fin q) → Modes q) : Prop :=
  ∀ a, Weak a f (d a) ∧ ∀ b, Weak b (d a) (h a b)

def H2 (f : Modes q) := ∃ d h, Jet f d h

/-- Graph of x^(-δ) P_b x^δ on the logarithmic cylinder. -/
def Graph (c δ : ℝ) (f g : Modes q) : Prop :=
  ∃ d h, Jet f d h ∧ g = ((c:ℂ)^2 - (δ:ℂ)^2) • f -
    (2 * (δ:ℂ)) • d none - h none none - ∑ j : Fin q, h (some j) (some j)

def hat (f : Modes q) (k : Frequency q) : Line := 𝓕 (f k)

def Product (m : Frequency q → ℝ → ℂ) (f g : Modes q) : Prop :=
  ∀ k, ∀ᵐ ξ : ℝ, hat g k ξ = m k ξ * hat f k ξ

def Coordinates (δ : ℝ) (u : ℝ → Slice q) (f : Modes q) : Prop :=
  ∃ v : Cylinder q, Represents δ u v ∧
    ∀ k, ⇑(f k) =ᵐ[volume] fun s => coefficient period q (v s) k

def WeightedH2 (δ : ℝ) (u : ℝ → Slice q) : Prop :=
  ∃ f, Coordinates δ u f ∧ H2 f

def WeightedGraph (c δ : ℝ) (u v : ℝ → Slice q) : Prop :=
  ∃ f g, Coordinates δ u f ∧ Coordinates δ v g ∧ Graph c δ f g

/-- A smooth field in a boundary chart is given by a smooth extension
to an open coordinate neighborhood. Only its normal trace is constrained.
The b-frame coefficients can be chosen after shrinking the neighborhood. -/
def Expected.localGeneration : Prop :=
  ∀ (q : ℕ) (y : Fin q → ℝ) (U : Set (ℝ × (Fin q → ℝ)))
    (V : ℝ × (Fin q → ℝ) → ℝ × (Fin q → ℝ)),
    IsOpen U → (0, y) ∈ U → ContDiffOn ℝ (↑(⊤ : ℕ∞)) V U →
    (∀ y', (0, y') ∈ U → (V (0, y')).1 = 0) →
    ∃ W : Field q, ∀ᶠ z in nhds (0, y), W.vector z = V z

def Expected.twice : Prop :=
  ∀ (δ s : ℝ) (u v : ℝ → ℂ) (w : ℂ),
    (∀ t, HasDerivAt u (v t) t) → HasDerivAt v w s →
    HasDerivAt (deriv (fun t => (Real.exp t ^ δ : ℝ) • u t))
      ((Real.exp s ^ δ : ℝ) • (w + (2 * δ) • v s + δ^2 • u s)) s

def Expected.logarithm : Prop :=
  (∀ F : ℝ → ℝ, (∫ x in Set.Ioi 0, x⁻¹ * F (Real.log x)) = ∫ s, F s) ∧
  ∀ (δ s : ℝ) (u : ℝ → ℂ) (v : ℂ), HasDerivAt u v (Real.exp s) →
    HasDerivAt (fun t => (Real.exp t ^ δ : ℝ) • u (Real.exp t))
      ((Real.exp s ^ δ : ℝ) • (Real.exp s • v + δ • u (Real.exp s))) s

def Expected.mixed : Prop :=
  ∀ q, ∃ A : Cylinder q ≃ₗᵢ[ℂ] Modes q, ∃ T : Modes q ≃ₗᵢ[ℂ] Modes q,
    (∀ f k, ⇑(A f k) =ᵐ[volume] fun s => coefficient period q (f s) k) ∧
    (∀ f k, T f k = hat f k) ∧
    ∀ f, HasSum (fun k => period ^ q * ‖T (A f) k‖^2)
      (∫ x in Set.Ioi 0, x⁻¹ * (∫ y, ‖f (Real.log x) y‖^2 ∂Periodic.vol period q))

def Expected.domain : Prop :=
  ∀ q (f : Modes q), H2 f ↔ ∃ g, Product (fun k ξ => (weight k ξ : ℂ)) f g

def Expected.operator : Prop :=
  ∀ q (c δ : ℝ) (f g : Modes q), Graph c δ f g ↔ H2 f ∧ Product (multiplier c δ) f g

def Expected.total : Prop :=
  ∀ q (c δ : ℝ) (f : Modes q), H2 f → ∃! g, Graph c δ f g

end JointExpansions.AN19.BModel
