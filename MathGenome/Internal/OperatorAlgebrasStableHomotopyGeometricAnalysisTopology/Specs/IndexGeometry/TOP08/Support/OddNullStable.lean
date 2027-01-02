import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullRound

noncomputable section
namespace IndexGeometry.TOP08.OddNullStableSpec
open GEO12 Geometry IntersectionSpec OddNullTraceSpec
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Continuity is on the total space of the stabilized tangent bundle,
with the target pullback represented by the source point and the image vector. -/
def Stable {F : Family} (t : Trace F) : Prop :=
  ∃ (s : ℕ) (L : ∀ x : t.T, (Tangent t.T x × E F.P.dim × E s) ≃ₗ[ℝ]
      (Tangent (W F) (baseMap t.lift x) × E s)),
    Continuous (fun p : TangentBundle t.T.model t.T × E F.P.dim × E s =>
      let y := L p.1.1 (p.1.2,p.2)
      ((⟨baseMap t.lift p.1.1, y.1⟩ : TangentBundle (W F).model (W F)), y.2)) ∧
    ∀ x (v : Tangent t.T (t.j.incl x)) r z,
      L (t.j.incl x) (v,r,z) = (derivative t.lift (t.j.incl x) v + ambientN F x r,z)

def conclusion : Prop :=
  ∀ (F : Family) (m : OddNullRoundSpec.Round F) (t : Trace F),
    t.T = m.T → HEq t.j m.j → (∀ i, Compatible F i) →
    ProductEnds t → Capped t → Stable t

end IndexGeometry.TOP08.OddNullStableSpec
