import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_07
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Topology D13Unified
noncomputable section
namespace FourVolumes.EQ02.LaSalle
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def dotV (F : AutonomousODE E) (V : E → ℝ) (p : E) :=
  fderiv ℝ V p (F.toODE.eval 0 p)

def invariant (F : AutonomousODE E) (K : Set E) : Prop :=
  ∀ I x, ClassicalSolution F.toODE.domain F.toODE.eval I x →
    0 ∈ I → x 0 ∈ K → MapsTo x (I ∩ Ici 0) K

def hypotheses (F : AutonomousODE E) (K : Set E) (V : E → ℝ) : Prop :=
  K.Nonempty ∧ K ⊆ F.domain ∧ invariant F K ∧
  (∀ p ∈ K, ContDiffAt ℝ 1 V p) ∧ ∀ p ∈ K, dotV F V p ≤ 0

def core (F : AutonomousODE E) (K : Set E) (V : E → ℝ) : Set E :=
  {p | ∃ y : ℝ → E, ClassicalSolution F.toODE.domain F.toODE.eval univ y ∧
    p ∈ range y ∧ ∀ t, y t ∈ K ∧ dotV F V (y t) = 0}

def forwardMax (F : AutonomousODE E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  ClassicalSolution F.toODE.domain F.toODE.eval I x ∧ 0 ∈ I ∧
  ∀ J y, ClassicalSolution F.toODE.domain F.toODE.eval J y →
    ExtendsCurve I x J y → J ∩ Ici 0 ⊆ I

def principleSpec : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), LocalStateLipschitzOnTime univ F.toODE.domain F.toODE.eval →
    ∀ K V, hypotheses F K V → IsCompact K →
    ∀ I x, forwardMax F I x → x 0 ∈ K →
      Ici 0 ⊆ I ∧ (core F K V).Nonempty ∧
      Tendsto (fun t => Metric.infDist (x t) (core F K V)) atTop (𝓝 0) ∧
      ∀ p, core F K V = {p} → Tendsto x atTop (𝓝 p)

def globalSpec : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E), LocalStateLipschitzOnTime univ F.toODE.domain F.toODE.eval →
    ∀ V p, (∀ q ∈ F.domain, ∃ K, q ∈ K ∧ hypotheses F K V ∧ IsCompact K ∧
      core F K V = {p}) →
    ∀ I x, forwardMax F I x → Ici 0 ⊆ I ∧ Tendsto x atTop (𝓝 p)

def drift : AutonomousODE ℝ where
  domain := univ
  isOpen_domain := isOpen_univ
  field := fun _ => 1
  continuous_field := continuous_const

def closedSpec : Prop :=
  let V := fun x : ℝ => Real.exp (-x)
  LocalStateLipschitzOnTime univ drift.toODE.domain drift.toODE.eval ∧
  hypotheses drift univ V ∧ IsClosed (univ : Set ℝ) ∧
  forwardMax drift univ id ∧ orbitOmega (id : ℝ → ℝ) = ∅ ∧ core drift univ V = ∅

end FourVolumes.EQ02.LaSalle
