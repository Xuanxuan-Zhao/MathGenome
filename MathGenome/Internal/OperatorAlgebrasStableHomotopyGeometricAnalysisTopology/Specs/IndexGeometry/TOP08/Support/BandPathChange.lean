import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandPinch

noncomputable section
namespace IndexGeometry.TOP08.BandPathChangeSpec
open JointTopology.HandleData Geometry Surgery BandPinchSpec BandRoundingSpec
set_option backward.isDefEq.respectTransparency false

def transitive : Prop :=
  ∀ {M : Space} {q r : ℕ} {previous : Set (Datum M q r)} {a b : M}
    {p d e : Path a b}, Adjust previous a b p d → Adjust previous a b d e →
      Adjust previous a b p e

def result : Prop :=
  ∀ {M : Space} {q r : ℕ} (previous : Set (Datum M q r))
    (C B T : Datum M q r), T ∈ previous →
  ∀ (u v : S q) (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1))
    (L : Path (core C u) (core T v)) (h : ℝ), 0 < h →
  ∀ (f : C(S q,M)), Model C T u v R L h f →
  ∀ (H : C(unitInterval × S q,M)), (∀ x, H (0,x) = core B x) → (∀ x, H (1,x) = f x) →
    (∀ t x, x ∉ N u h → H (t,x) = core C x) →
  ∀ (X Z : S q) (δ : Path X Z) (_ : X ∉ N u h) (_ : Z ∉ N u h)
    (hx : core B X = core C X) (hz : core B Z = core C Z),
    let p := along C δ
    let d := (along B δ).cast hx.symm hz.symm
    Adjust previous _ _ p d ∧ ∀ (b : M) (w : Path (core C Z) b),
      Adjust previous _ _ (p.trans w) (d.trans w)

end IndexGeometry.TOP08.BandPathChangeSpec
