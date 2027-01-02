import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff

noncomputable section
open MeasureTheory Filter Set TopologicalSpace P102.U4
open scoped Matrix ENNReal ContDiff Topology
namespace IndexGeometry.GEO12.YM.Puncture.Limit
open Gauge GaugeSpaces GaugeClosed GaugeBounds CurvatureRegularityD0202
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {n : ℕ} {G : StructureGroup n} {p : Patch}

def metricField (p : Patch) (R : ℝ) : MetricField := fun x =>
  Matrix.of fun i j => p.metric (R • x) (unitVec i) (unitVec j)

def weakSeq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : ℕ → E) (v : E) : Prop :=
  ∀ L : E →L[ℂ] ℂ, Tendsto (fun j => L (u j)) atTop (𝓝 (L v))

/-- A fixed original smooth frame on the deleted ball, with coordinates
in every patch supplied by Data.exterior. -/
def original (d : Data p G) (R : ℝ) (A : Form p.M n 1) (F : Form p.M n 2) : Prop :=
  let W := p.e '' (Metric.ball 0 R \ {0})
  d.exterior A R 0 ∧ SmoothOnForm W A ∧ (∀ x ∈ W, ∀ v, part A x v ∈ G.lie) ∧
    Curvature W A F ∧ YangMillsOn W p.g A

def pullA (p : Patch) (R : ℝ) (A : Form p.M n 1) (i : I) (x : X) :=
  part A (p.e (R • x)) (p.push (R • x) (R • unitVec i))

def pullF (p : Patch) (R : ℝ) (F : Form p.M n 2) (i j : I) (x : X) :=
  F (p.e (R • x)) ![p.push (R • x) (R • unitVec i), p.push (R • x) (R • unitVec j)]

def shell (r s : ℝ) : Opens X :=
  ⟨{x | r < ‖x‖ ∧ ‖x‖ < s},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

def approx (G : StructureGroup n) (p : Patch) (R r : ℝ) (A : Form p.M n 1)
    (b : Forms n 2) (h : X → Mat n) : Prop :=
  Connection G b ∧ (∀ i, SmoothRep (b i)) ∧ WeakCoulomb G (metricField p R) b ∧
  (∀ u v, ContDiffOn ℝ ∞ (fun x => h x u v) (shell r 1)) ∧
  (∀ x ∈ shell r 1, h x ∈ G.carrier) ∧
  ∀ᵐ x ∂volume.restrict (shell r 1 : Set X), ∀ i,
    dTest h i x = h x * value (b i) x - pullA p R A i x * h x

local instance fourFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def onAnnulus (G : StructureGroup n) (p : Patch) (R : ℝ)
    (A : Form p.M n 1) (F : Form p.M n 2) (a : Forms n 2)
    (h : ℕ → X → Mat n) (g : X → Mat n) (r s : ℝ) : Prop :=
  let Ω := shell r s
  let ν := volume.restrict (Ω : Set X)
  (∀ᵐ x ∂ν, g x ∈ G.carrier ∧ Tendsto (fun j => h j x) atTop (𝓝 (g x))) ∧
  (∀ q : ℝ≥0∞, 1 ≤ q → q < ⊤ → ∀ u v,
    Tendsto (fun j => eLpNorm (fun x => h j x u v - g x u v) q ν) atTop (𝓝 0)) ∧
  ∃ (w : ℕ → Coeff Ω 4 n 1) (z : Coeff Ω 4 n 1),
    (∀ᶠ j in atTop, value (w j) =ᵐ[ν] h j) ∧ value z =ᵐ[ν] g ∧
    (∃ C : ℝ, ∀ j, ‖w j‖ ≤ C) ∧
    (∀ u v, weakSeq (fun j => w j u v) (z u v)) ∧
    ∀ᵐ x ∂ν, ∀ i,
      partialAt z i x = g x * value (a i) x - pullA p R A i x * g x ∧
      ∀ k, strength a i k x = (g x)ᴴ * pullF p R F i k x * g x

def conclusion (d : Data p G) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R < p.R ∧
  ∃ (A : Form p.M n 1) (F : Form p.M n 2), original d R A F ∧
  ∃ (r : ℕ → ℝ) (b : ℕ → Forms n 2) (a : Forms n 2)
    (h : ℕ → X → Mat n) (g : X → Mat n),
    Tendsto r atTop (𝓝 0) ∧ (∀ j, 0 < r j ∧ r j < 1 ∧ approx G p R (r j) A (b j) (h j)) ∧
    (∃ C : ℝ, ∀ j, ‖b j‖ ≤ C) ∧
    (∀ i u v, weakSeq (fun j => b j i u v) (a i u v)) ∧
    WeakCoulomb G (metricField p R) a ∧ WeakYangMills G (metricField p R) a ∧
    ∀ l s : ℝ, 0 < l → l < s → s < 1 → onAnnulus G p R A F a h g l s

def cutoffCost : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
  ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Metric.ball 0 r, χ x = 0) ∧ (∀ x ∉ Metric.ball 0 (2*r), χ x = 1) ∧
    Integrable (fun x => ‖gradient χ x‖ ^ 2) ∧
    (∫ x, ‖gradient χ x‖ ^ 2) ≤ C * r^2
end IndexGeometry.GEO12.YM.Puncture.Limit

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202
def punctureLimit : Prop :=
  Puncture.Limit.cutoffCost ∧
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    IntegrableOn d.energy (Metric.ball 0 p.R) → Puncture.Limit.conclusion d
end Specs.IndexGeometry.GEO12
