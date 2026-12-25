import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_GeneralizedCircles

/-! Coefficient loci and the circle and line clauses of GEO03-C06-04. -/

open scoped InnerProductSpace

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

def CircleLocusType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], P → ℝ → V → ℝ → Set (extendedPlane P)

def circleLocus : CircleLocusType := by
  intro V P _ _ _ _ O a b c
  exact {x | match x with
    | none => a = 0
    | some p => a * ‖p -ᵥ O‖ ^ 2 + 2 * ⟪b, p -ᵥ O⟫_ℝ + c = 0}

def IsGeneralizedCircleIffCircleLocus : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (C : Set (extendedPlane P)),
    IsGeneralizedCircle C ↔
      ∃ (a : ℝ) (b : V) (c : ℝ), 0 < ‖b‖ ^ 2 - a * c ∧ C = circleLocus O a b c

def InfinityMemCircleLocus : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O : P) (a : ℝ) (b : V) (c : ℝ),
    none ∈ circleLocus O a b c ↔ a = 0

def ExtendedInversionInvolutive : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O : P) (ρ : ℝ) (hρ : 0 < ρ),
    Function.Involutive (extendedInversion O ρ hρ)

def ExtendedInversionImageCircleLocus : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O : P) (ρ : ℝ) (hρ : 0 < ρ)
    (a : ℝ) (b : V) (c : ℝ),
    extendedInversion O ρ hρ '' circleLocus O a b c =
      circleLocus O c (ρ ^ 2 • b) (ρ ^ 4 * a)

def ExtendedInversionImageIsGeneralizedCircle : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ) (hρ : 0 < ρ) (C : Set (extendedPlane P)),
    IsGeneralizedCircle C → IsGeneralizedCircle (extendedInversion O ρ hρ '' C)

def ExtendedInversionCircleThroughCenter : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ) (hρ : 0 < ρ) (m : P) (r : ℝ) (hr : 0 < r),
    some O ∈ finiteCircle m r hr →
    ∃ (p : P) (u : V) (hu : u ≠ 0),
      extendedInversion O ρ hρ '' finiteCircle m r hr = completedLine p u hu ∧
      some O ∉ completedLine p u hu

def ExtendedInversionLineAvoidingCenter : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ) (hρ : 0 < ρ) (p : P) (u : V) (hu : u ≠ 0),
    some O ∉ completedLine p u hu →
    ∃ (m : P) (r : ℝ) (hr : 0 < r),
      extendedInversion O ρ hρ '' completedLine p u hu = finiteCircle m r hr ∧
      some O ∈ finiteCircle m r hr

def ExtendedInversionLineThroughCenter : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ) (hρ : 0 < ρ) (p : P) (u : V) (hu : u ≠ 0),
    some O ∈ completedLine p u hu →
    extendedInversion O ρ hρ '' completedLine p u hu = completedLine p u hu

end JointGeometry.Specs.GEO03
