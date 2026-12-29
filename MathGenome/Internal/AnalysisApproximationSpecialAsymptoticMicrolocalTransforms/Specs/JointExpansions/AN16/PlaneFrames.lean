import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.GrassmannData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FrameIntegrals

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace ENNReal ContDiff Matrix Matrix.Norms.Frobenius Topology
namespace JointExpansions.AN16.PlaneFrames.Expected
open RotationMeasure

def geometry : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n →
    CompactSpace (Plane d n) ∧ Continuous (Function.uncurry (@rotatePlane d n)) ∧
    ∀ V W : Plane d n, ∃ Q : O n, rotatePlane Q V = W

def sections : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ W V : Plane d n,
    ∃ (e : OpenPartialHomeomorph (graphModel V) (Plane d n)) (s : graphModel V → O n),
      (0 : graphModel V) ∈ e.source ∧ e 0 = V ∧
      (∀ A, e A = graphPlane V A) ∧
      ContDiffOn ℝ ∞ (fun A => (s A).val) e.source ∧
      ∀ A ∈ e.source, rotatePlane (s A) W = e A

def probability : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ V : Plane d n,
    IsProbabilityMeasure (planeProbability V) ∧
    (∀ W : Plane d n, planeProbability V = planeProbability W) ∧
    ∀ Q : O n, MeasurePreserving (rotatePlane Q) (planeProbability V) (planeProbability V)

def complement : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n →
    ∃ C : Plane d n → Plane (n-d) n, (∀ V, (C V).space = planeOffset V) ∧
      ∀ V W, MeasurePreserving C (planeProbability V) (planeProbability W)

def directions : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
    ∃ (L : Direction n → Plane 1 n) (H : Direction n → Plane (n-1) n),
      (∀ v, (L v).space = Submodule.span ℝ {v.val} ∧ (H v).space = perp v ∧
        (∃ e : perp v ≃ₗᵢ[ℝ] planeOffset (L v), (∀ y, (e y).val = y.val) ∧
          MeasurePreserving e (subspaceVolume (perp v)) (subspaceVolume (planeOffset (L v)))) ∧
        (∃ e : ℝ ≃ₗᵢ[ℝ] planeOffset (H v), (∀ t, (e t).val = t • v.val) ∧
          MeasurePreserving e offsetVolume (subspaceVolume (planeOffset (H v))))) ∧
      (∀ V, MeasurePreserving L (normalized (surfaceMeasure n)) (planeProbability V)) ∧
      (∀ W, MeasurePreserving H (normalized (surfaceMeasure n)) (planeProbability W))

def integrals : Prop :=
  ∀ {m n : ℕ} {V : Submodule ℝ (E m)} {W : Submodule ℝ (E n)} (e : V ≃ₗᵢ[ℝ] W),
    (∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : W → B),
      (∫ x, f (e x) ∂subspaceVolume V) = ∫ y, f y ∂subspaceVolume W) ∧
    ∀ f : W → ℝ≥0∞,
      (∫⁻ x, f (e x) ∂subspaceVolume V) = ∫⁻ y, f y ∂subspaceVolume W

def regularity : Prop :=
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ f : SchwartzMap (E n) ℂ,
    Measurable (fun p : planeBundle d n => Td f p.val.1 ⟨p.val.2, p.property⟩) ∧
    smoothPlaneData (d := d) (Td f) ∧ uniformSchwartzPlane (d := d) (Td f) ∧
    ∀ (W : Plane d n) (F : planeFrame W) (K : Set (graphModel W)), IsCompact K →
      (∀ A ∈ K, ∀ y : planeOffset W, ContDiffAt ℝ ∞ (fun B => (F B y).val) A) →
      offsetSchwartzOn K (planeChart (Td f) W F)

end JointExpansions.AN16.PlaneFrames.Expected
