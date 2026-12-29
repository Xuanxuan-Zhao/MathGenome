import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.VaryingLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.ParameterTube
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]

def joint (F : ℝ → E → P → E) (t : ℝ) (z : E × P) := F t z.1 z.2

def Regular (F : ℝ → E → P → E) (t : ℝ) (B : Set (E × P)) (m : ℝ) : Prop :=
  ∀ z ∈ B, ContDiffAt ℝ 1 (joint F t) z ∧ ‖joint F t z‖ ≤ m ∧
    ‖fderiv ℝ (joint F t) z‖ ≤ m

/-- Closed cylinders in the product max norm. The common bound can be the
sum of the speed and derivative envelopes. -/
def Conditions (U : Set ((ℝ × E) × P)) (F : ℝ → E → P → E) : Prop :=
  IsOpen U ∧ LocallyOnCylinders univ {w : ℝ × E × P | ((w.1,w.2.1),w.2.2) ∈ U}
    (fun J B =>
      (∀ z ∈ B, @TimeAEMeasurable E (borel E) J (fun t => joint F t z)) ∧
      ∃ m : ℝ → ℝ, IntegrableOn m J ∧
        ∀ᵐ t ∂volume.restrict J, Regular F t B (m t))

def Controls (U : Set ((ℝ × E) × P)) (F : ℝ → E → P → E) (J : Set ℝ)
    (x : ℝ → E) (p : P) (r : ℝ) (m : ℝ → ℝ) : Prop :=
  0 < r ∧ IntegrableOn m J ∧ (∀ t, 0 ≤ m t) ∧
  (∀ t ∈ J, ∀ z ∈ closedBall (x t,p) r, ((t,z.1),z.2) ∈ U) ∧
  ∀ᵐ t ∂volume.restrict J, Regular F t (closedBall (x t,p) r) (m t)

def path (X : P → ℝ → E) (q : P) (t : ℝ) := (X q t,q)
def coeff (F : ℝ → E → P → E) (X : P → ℝ → E) (q : P) (t : ℝ) :=
  fderiv ℝ (joint F t) (path X q t)

/-- By linearity the last term is the sum of the two partial derivatives
applied to X(q+h)-X(q) and h. -/
def error (F : ℝ → E → P → E) (X : P → ℝ → E) (q h : P) (t : ℝ) :=
  joint F t (path X (q+h) t) - joint F t (path X q t) -
    coeff F X q t (path X (q+h) t - path X q t)

def conclusion [FiniteDimensional ℝ E] (U : Set ((ℝ × E) × P)) (F : ℝ → E → P → E)
    (J : Set ℝ) (x : ℝ → E) (p : P) (s : ℝ) : Prop :=
  ∃ (r : ℝ) (m : ℝ → ℝ) (W : Set P) (X : P → ℝ → E) (C : ℝ),
    Controls U F J x p r m ∧ IsOpen W ∧ p ∈ W ∧ 0 < C ∧ EqOn (X p) x J ∧
    (∀ q ∈ W, (∃ K, J ⊆ K ∧ ACIVP (DomainSlice U q) (FieldSlice F q) K (X q) s (x s)) ∧
      (∀ t ∈ J, path X q t ∈ ball (x t,p) r) ∧
      IntegrableOn (coeff F X q) J ∧
      Tendsto (fun w => ∫ t in J, ‖coeff F X w t - coeff F X q t‖) (𝓝 q) (𝓝 0) ∧
      (∀ᶠ h in 𝓝 (0 : P), IntegrableOn (error F X q h) J) ∧
      Tendsto (fun h => (∫ t in J, ‖error F X q h t‖) / ‖h‖) (𝓝 0) (𝓝 0)) ∧
    ∀ q ∈ W, ∀ w ∈ W, ∀ t ∈ J, ‖X w t - X q t‖ ≤ C * ‖w - q‖

def tubeType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set ((ℝ × E) × P)} {F : ℝ → E → P → E} {I : Set ℝ} {x : ℝ → E}
    {p : P} {a b s : ℝ}, Conditions U F →
    ACSolution (DomainSlice U p) (FieldSlice F p) I x → Icc a b ⊆ I → s ∈ Icc a b →
    (∀ q, LocalCaratheodoryLipschitz (DomainSlice U q) (FieldSlice F q)) ∧
    conclusion U F (Icc a b) x p s
end FourVolumes.EQ02.ParameterTube
