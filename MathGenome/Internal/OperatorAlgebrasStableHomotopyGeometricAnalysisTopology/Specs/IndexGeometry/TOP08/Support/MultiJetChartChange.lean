import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.JetSpec
namespace IndexGeometry.TOP08.MultiJetChartChange

variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Local (H : V → W) (z : V) : Prop :=
  ∃ s, IsOpen s ∧ z ∈ s ∧ ContDiffOn ℝ ∞ H s

def A (H : P × V → W) (z : P × V) : V →L[ℝ] W :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P V)

def chartD {X : Space} (c x : X) : E X →L[ℝ] E X :=
  mfderiv X.model 𝓘(ℝ,E X) (extChartAt X.model c) x

def Transfer : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {b : Bool} {X M : Space} {p : D} {t : Time b} {x c : X} {a : M}
    {f : D × Time b × X → M} {H G : (D × Time b) × E X → E M},
  let y := f (p,t,x)
  let e := extChartAt X.model x
  let e' := extChartAt X.model c
  let d := extChartAt M.model y
  let d' := extChartAt M.model a
  let z := ((p,t),e x)
  let z' := ((p,t),e' x)
  let S : Set ((D × Time b) × E X) := univ ×ˢ range X.model
  ContinuousAt f (p,t,x) → x ∈ e'.source → y ∈ d'.source →
  Local H z → Local G z' →
  H =ᶠ[𝓝[S] z] (fun w => d (f (w.1.1,w.1.2,e.symm w.2))) →
  G =ᶠ[𝓝[S] z'] (fun w => d' (f (w.1.1,w.1.2,e'.symm w.2))) →
  ∀ (r : D × Time b) (v : E X),
    fderiv ℝ G z' (r,chartD c x v) = chartD a y (fderiv ℝ H z (r,v)) ∧
    ∀ k : E X, A H z k = 0 → ∃ w : E X,
      fderiv ℝ (A G) z' (r,chartD c x v) (chartD c x k) + A G z' w =
        chartD a y (fderiv ℝ (A H) z (r,v) k)

end IndexGeometry.TOP08.MultiJetChartChange
