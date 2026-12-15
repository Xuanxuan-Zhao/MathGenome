import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

open Set Metric MeasureTheory
open scoped unitInterval Interval

namespace OrdinaryV89.ApHomotopySpec

/-- A traversal of a closed parameter interval inside a single primitive disk. -/
def DiskPiece (U : Set ℂ) (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) (v : ℂ) : Prop :=
  ∃ (c : ℂ) (r : ℝ) (F : ℂ → ℂ), ball c r ⊆ U ∧
    (∀ t ∈ Icc a b, γ t ∈ ball c r) ∧
    (∀ z ∈ ball c r, HasDerivAt F (f z) z) ∧ v = F (γ b) - F (γ a)

/-- A finite ordered subdivision and the sum of its piece increments. -/
inductive Subdivision (piece : ℝ → ℝ → ℂ → Prop) : ℝ → ℝ → ℂ → Prop
  | refl (a) : Subdivision piece a a 0
  | cons {a b c v w} : a ≤ b → piece a b v → Subdivision piece b c w →
      Subdivision piece a c (v + w)

def PiecewiseC1On (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  Subdivision (fun s t v ↦ ContDiffOn ℝ 1 γ (Icc s t) ∧ v = 0) a b 0

abbrev integralType := Set ℂ → (ℂ → ℂ) → (ℝ → ℂ) → ℝ → ℝ → ℂ

/-- Integration by primitive increments, with the usual orientation on a real
parameter interval. The value outside the domain of this construction is set to zero. -/
noncomputable def integral (U : Set ℂ) (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ := by
  classical
  let value (s t : ℝ) : ℂ :=
    if h : ∃ v, Subdivision (DiskPiece U f γ) s t v then Classical.choose h else 0
  exact if a ≤ b then value a b else -value b a

def existsSubdivision : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → a ≤ b →
    ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
    ∃ v, Subdivision (DiskPiece U f γ) a b v

def integral_eq_of_subdivision : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {v : ℂ},
    Subdivision (DiskPiece U f γ) a b v → integral U f γ a b = v

def integral_add : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b c : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → a ≤ b → b ≤ c →
    ContinuousOn γ (Icc a c) → MapsTo γ (Icc a c) U →
    integral U f γ a b + integral U f γ b c = integral U f γ a c

def integral_reverse : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ),
    integral U f γ b a = -integral U f γ a b

/-- Affine changes of parameter include traversing a path backwards. -/
def integral_affine : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {γ η : ℝ → ℂ} {a b p q : ℝ},
    IsOpen U → DifferentiableOn ℂ f U →
    ContinuousOn γ (uIcc (p * a + q) (p * b + q)) →
    MapsTo γ (uIcc (p * a + q) (p * b + q)) U →
    (∀ t ∈ uIcc a b, η t = γ (p * t + q)) →
    integral U f η a b = integral U f γ (p * a + q) (p * b + q)

def integral_eq_intervalIntegral : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ},
    IsOpen U → DifferentiableOn ℂ f U → ContinuousOn γ (Icc a b) →
    MapsTo γ (Icc a b) U → PiecewiseC1On γ a b →
    integral U f γ a b = ∫ t in a..b, f (γ t) * deriv γ t

def pathIntegral_trans : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {x y z : ℂ} (γ : Path x y) (η : Path y z),
    IsOpen U → DifferentiableOn ℂ f U → range γ ⊆ U → range η ⊆ U →
    integral U f (γ.trans η).extend 0 1 =
      integral U f γ.extend 0 1 + integral U f η.extend 0 1

def pathIntegral_symm : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {x y : ℂ} (γ : Path x y),
    IsOpen U → DifferentiableOn ℂ f U → range γ ⊆ U →
    integral U f γ.symm.extend 0 1 = -integral U f γ.extend 0 1

def pathIntegral_eq_curveIntegral : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {x y : ℂ} (γ : Path x y),
    IsOpen U → DifferentiableOn ℂ f U → range γ ⊆ U → PiecewiseC1On γ.extend 0 1 →
    integral U f γ.extend 0 1 =
      curveIntegral (fun z ↦ (1 : ℂ →L[ℂ] ℂ).smulRight (f z)) γ

/-- Extend a unit-interval parametrization by its endpoint values. -/
noncomputable def onReal (γ : I → ℂ) (t : ℝ) : ℂ := γ (projIcc 0 1 zero_le_one t)

def closed_homotopy : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → DifferentiableOn ℂ f U →
    ∀ H : C(I × I, ℂ), (∀ q, H q ∈ U) → (∀ s : I, H (s, 0) = H (s, 1)) →
    integral U f (onReal (fun t ↦ H (0, t))) 0 1 =
      integral U f (onReal (fun t ↦ H (1, t))) 0 1

end OrdinaryV89.ApHomotopySpec
