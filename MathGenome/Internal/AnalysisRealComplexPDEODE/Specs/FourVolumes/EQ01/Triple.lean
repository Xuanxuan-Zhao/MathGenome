import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
namespace FourVolumes.EQ01.Triple.Spec
open Forms.Spec MeasureTheory
universe u v w

def HilbertTripleType :=
  ∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    , Type (max v w)
/-- Dense continuous Hilbert embedding, without a separability restriction. -/
abbrev HilbertTriple (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
     : Type (max v w) :=
  {i : V →L[𝕜] H // Function.Injective i ∧ DenseRange i}

def jType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H), H →L[𝕜] Antidual 𝕜 V
/-- Pivot embedding with the paper’s linear-first convention. -/
abbrev j {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) : H →L[𝕜] Antidual 𝕜 V :=
  ((innerSL 𝕜 (E := H)).comp i.val).flip

def JType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H), Form 𝕜 V V
/-- Composite embedding of the energy space into its antidual. -/
abbrev J {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) : Form 𝕜 V V :=
  (j i).comp i.val

def HasEnergyDerivType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (x : ℝ → V) (d : ℝ → Antidual 𝕜 V), Prop
/-- Distributional derivative after embedding into the antidual. -/
abbrev HasEnergyDeriv {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (x : ℝ → V) (d : ℝ → Antidual 𝕜 V) : Prop :=
  Time.HasTimeDeriv T (fun t => J i (x t)) d

def EnergyPairType :=
  ∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : {t : ℝ // 0 < t}), Type (max u v)
/-- Ambient product with the square-sum norm. -/
abbrev EnergyPair (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : {t : ℝ // 0 < t}) : Type (max u v) :=
  WithLp 2 (Lp V 2 (Time.timeMeasure T) × Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T))

def energySpaceType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}), Set (EnergyPair 𝕜 V T)
/-- Derivative graph with the induced metric. -/
abbrev energySpace {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) : Set (EnergyPair 𝕜 V T) :=
  {p | HasEnergyDeriv i T p.ofLp.1 p.ofLp.2}

def IsRepresentativeType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (x : ℝ → V) (r : ℝ → H), Prop
/-- Continuous pivot representative on the closed interval. -/
abbrev IsRepresentative {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (x : ℝ → V) (r : ℝ → H) : Prop :=
  ContinuousOn r (Set.Icc 0 T.val) ∧ (∀ᵐ t ∂Time.timeMeasure T, r t = i.val (x t))

def MeasurableFamilyType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : {t : ℝ // 0 < t}) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M : ℝ), Prop
/-- Scalar Lebesgue measurability and one common exceptional set for the bound. -/
abbrev MeasurableFamily {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : {t : ℝ // 0 < t}) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M : ℝ) : Prop :=
  (∀ x y, AEStronglyMeasurable (fun t => a t x y) (Time.timeMeasure T)) ∧
    (∀ᵐ t ∂Time.timeMeasure T, ∀ x y, ‖a t x y‖ ≤ M * ‖x‖ * ‖y‖)

def ShiftedCoerciveType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (ω α : ℝ), Prop
/-- Shifted lower bound simultaneous in x, allowing either sign of the shift. -/
abbrev ShiftedCoercive {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (ω α : ℝ) : Prop :=
  0 < α ∧ (∀ᵐ t ∂Time.timeMeasure T, ∀ x,
    α * ‖x‖ ^ 2 ≤ RCLike.re (a t x x) + ω * ‖i.val x‖ ^ 2)

def actionType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M t : ℝ), Form 𝕜 V V
/-- The bounded operator where the uniform bound holds, zero elsewhere. -/
abbrev action {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M t : ℝ) : Form 𝕜 V V :=
  by
    classical
    exact if h : ∀ x y, ‖a t x y‖ ≤ M * ‖x‖ * ‖y‖ then
      (a t).mkContinuous₂ M h else 0

def IsEnergySolutionType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (A : ℝ → Form 𝕜 V V)
    (f : ℝ → Antidual 𝕜 V) (g : H) (p : EnergyPair 𝕜 V T), Prop
/-- Use A = action a M for measurable forms. Forcing may also be supplied by a representative. -/
abbrev IsEnergySolution {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t}) (A : ℝ → Form 𝕜 V V)
    (f : ℝ → Antidual 𝕜 V) (g : H) (p : EnergyPair 𝕜 V T) : Prop :=
  p ∈ energySpace i T ∧
    (∀ᵐ t ∂Time.timeMeasure T, p.ofLp.2 t + A t (p.ofLp.1 t) = f t) ∧
    ∃ r, IsRepresentative i T p.ofLp.1 r ∧ r 0 = g

end FourVolumes.EQ01.Triple.Spec
