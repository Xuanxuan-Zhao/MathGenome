import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Path

noncomputable section

open D12Complex
open scoped unitInterval

namespace Specs.YeChenExp.PolygonLoops

/-- The planar coordinate image after a Möbius map sends the omitted point to infinity. -/
def chartImage (M : Mobius.Coefficients) (U : Set Base.Sphere) : Set ℂ :=
  sphereFinite ⁻¹' (Mobius.mobiusMap M '' U)

/-- Vertices are listed with the final vertex repeated. Each side is
traversed affinely on its own time interval. -/
def IsPolygon {U : Set ℂ} {x : U} (p : Path x x)
    {n : ℕ} (v : Fin (n + 1) → ℂ) : Prop :=
  v 0 = x.val ∧ v (Fin.last n) = x.val ∧
  ∀ (i : Fin n) (t : I), (i.val : ℝ) ≤ n * t.val →
    n * t.val ≤ i.val + 1 →
    (p t).val = AffineMap.lineMap (v i.castSucc) (v i.succ) (n * t.val - i.val)

private def side {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin n) : ℂ :=
  v i.succ - v i.castSucc

/-- General position of the sides. Pairwise transversality of the supporting
directions in particular gives transverse crossings and noncuspidal joins,
including the closing join. -/
def InGeneralPosition {n : ℕ} (v : Fin (n + 1) → ℂ) : Prop :=
  (∀ i, side v i ≠ 0) ∧
  ∀ i j, i ≠ j → (side v i).re * (side v j).im - (side v i).im * (side v j).re ≠ 0

def polygonLoop_type : Prop :=
  ∀ (U : Set Base.Sphere) (_ : IsOpen U) (_ : IsPreconnected U)
    (a : Base.Sphere) (_ : a ∉ U) (M : Mobius.Coefficients) (_ : Mobius.Regular M)
    (_ : Mobius.mobiusMap M a = sphereInfty) (x : U)
    (p : Path x x), ¬ p.Homotopic (Path.refl x) →
    ∃ q : Path x x, p.Homotopic q ∧
      ∃ y : chartImage M U, sphereFinite y.val = Mobius.mobiusMap M x.val ∧
      ∃ (r : Path y y) (n : ℕ) (v : Fin (n + 1) → ℂ),
        (∀ t, sphereFinite (r t).val = Mobius.mobiusMap M (q t).val) ∧
        3 ≤ n ∧ IsPolygon r v ∧ InGeneralPosition v ∧
        {st : I × I | st.1 < st.2 ∧ r st.1 = r st.2}.Finite

def countableBasedLoops_type : Prop :=
  ∀ (U : Set Base.Sphere) (_ : IsOpen U) (_ : IsPreconnected U)
    (a : Base.Sphere) (_ : a ∉ U) (x : U),
    Countable (Path.Homotopic.Quotient x x)

end Specs.YeChenExp.PolygonLoops
