import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

noncomputable section
namespace IndexGeometry.TOP08.SlideLevelSpec
open Geometry JointTopology HandleData SurgeryData SmoothManifolds.ModelData
open scoped ContDiff Manifold

/-- Allow any compatible chart realization of the given smooth level. -/
def model : Prop :=
  ∀ {d k r : ℕ} {L : HandleData.Closed.{0} d}, 5 ≤ d → 2 ≤ k → 1 ≤ r →
    k+1+(r+1) = d+1 →
    ∀ (I : ModelWithCorners ℝ (Euclidean d) (ModelSpace d L.kind))
      (inc : ∀ x, I x = x.val) [C : ChartedSpace (ModelSpace d L.kind) L.X]
      (sub : atlas (ModelSpace d L.kind) L.X ⊆ L.smooth.smoothStructure.val)
      [reg : IsManifold I ∞ L.X],
    let M : Space := ⟨d,L.kind,L.X,L.smooth,I,inc,sub⟩
    ∀ (R : Surgery.Datum M k r) (a : Framing L (k+1) (r+1)),
      a.a = (fun z => R.a (⟨z.1.val,mem_sphere_zero_iff_norm.mpr z.1.property⟩,z.2)) →
      ∃ (G : Surgery.Germs R) (P : Surgery.Presentation R G)
        (B : HandleData.Closed.{0} d) (T : Replacement a B) (f : P.N ≃ₜ B.X),
        ClosedSpace P.N ∧ IsDiffeomorphism P.N.presentation B.smooth f ∧
        ∀ (x : Surgery.exterior R) (y : SurgeryData.complement a),
          x.val = y.val → f (P.level (Surgery.keep R x)) = T.keep y

end IndexGeometry.TOP08.SlideLevelSpec
