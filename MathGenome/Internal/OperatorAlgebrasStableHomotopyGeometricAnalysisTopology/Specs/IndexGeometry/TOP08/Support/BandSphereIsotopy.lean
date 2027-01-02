import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_4
noncomputable section
namespace IndexGeometry.TOP08.BandSphereIsotopySpec
open Geometry Surgery JointTopology.HandleData Set SmoothManifolds.ModelData

def Stage {q : ℕ} {M : Space} (U : unitInterval × S q → M) : Prop :=
  Continuous U ∧ (∀ t, Function.Injective (fun a => U (t,a))) ∧
  ∀ {d : ℕ} {s : Set (Euclidean d)} {o : s} {g : s → S q}, ContinuousAt g o →
    (∀ f : s → unitInterval, ambient id s (fun x => (f x).val) o →
      ambient id s (fun x => (g x).val) o →
      charts M.presentation s (fun x => U (f x,g x)) o) ∧
    (∀ t : unitInterval, charts M.presentation s (fun x => U (t,g x)) o →
      ambient id s (fun x => (g x).val) o)

def result : Prop :=
  ∀ {q : ℕ} {M : Space}, 1 ≤ q →
  ∀ (U V : unitInterval × S q → M), Stage U → Stage V →
    (∀ a, U (1,a) = V (0,a)) →
    ∃ (b : SmoothManifolds.ModelKind) (S₀ : SmoothManifolds.SmoothManifold q b (S q))
        (H : unitInterval × S q → M), JointTopology.IsEmbeddingIsotopy S₀ M.presentation H ∧
      (∀ a, H (0,a) = U (0,a)) ∧ (∀ a, H (1,a) = V (1,a)) ∧
      ∀ t a, (∃ w, H (t,a) = U (w,a)) ∨ (∃ w, H (t,a) = V (w,a))
end IndexGeometry.TOP08.BandSphereIsotopySpec
