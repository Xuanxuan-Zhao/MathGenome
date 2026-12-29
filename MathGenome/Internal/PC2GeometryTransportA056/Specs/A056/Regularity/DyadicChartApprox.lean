import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.OrderedPrism
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RademacherPart
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
namespace A056.DyadicChartApprox

variable {m N : ℕ}

def cube (a : E m) (d : ℝ) := {x : E m | ∀ i, x i ∈ Icc (a i) (a i + d)}

abbrev Index (m j : ℕ) := Fin m → Fin (2^j)
def width (d : ℝ) (j : ℕ) := d / 2^j
def corner (a : E m) (d : ℝ) (j : ℕ) (p : Index m j) : E m :=
  WithLp.toLp 2 fun i => a i + (p i).val * width d j
def cell (a : E m) (d : ℝ) (j : ℕ) (p : Index m j) :=
  cube (corner a d j p) (width d j)

abbrev Tile (m j : ℕ) := Index m j × Equiv.Perm (Fin m)
/-- Each coordinate switches on at its assigned rank in the permutation. -/
def vertex (a : E m) (d : ℝ) (j : ℕ) (t : Tile m j) (l : Fin (m+1)) : E m :=
  WithLp.toLp 2 fun i => corner a d j t.1 i + if (t.2 i).val < l.val then width d j else 0

def simplex (a : E m) (d : ℝ) (j : ℕ) (t : Tile m j) :=
  convexHull ℝ (range (vertex a d j t))

def Mesh (a : E m) (d C : ℝ) : Prop :=
  ∀ j : ℕ, (∀ p : Index m j, cell a d j p = ⋃ σ, simplex a d j (p, σ)) ∧
    (cube a d = ⋃ p, cell a d j p) ∧
    (∀ t u : Tile m j, simplex a d j t ∩ simplex a d j u =
      convexHull ℝ (range (vertex a d j t) ∩ range (vertex a d j u))) ∧
    (∀ k ≥ j, ∀ t : Tile m k, ∃ u : Tile m j, simplex a d k t ⊆ simplex a d j u) ∧
    ∀ t : Tile m j, let v := vertex a d j t
      (∀ i l, i ≤ l → ∀ b, v i b ≤ v l b) ∧
      ∀ r : ℕ, ∀ e : Fin (r+1) ↪o Fin (m+1),
        ∀ z : E r, let w := ∑ i : Fin r, z i • (v (e i.succ) - v (e 0))
          width d j * ‖z‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * width d j * ‖z‖

def Interpolates (a : E m) (d : ℝ) (K : Set (E N)) (F : E m → E N)
    (B : ℝ≥0) (G : ℕ → E m → E N) : Prop :=
  (∀ j, LipschitzWith B (G j) ∧ PolyhedralPush.PiecewiseAffine (G j) ∧
    MapsTo (G j) (cube a d) K ∧ ∀ t : Tile m j,
      PolyhedralPush.Adapted (G j) (vertex a d j t) ∧
      ∀ l, G j (vertex a d j t l) = F (vertex a d j t l)) ∧
  TendstoUniformlyOn G F atTop (cube a d) ∧
  ∀ᵐ x ∂volume.restrict (cube a d), DifferentiableAt ℝ F x ∧
    (∀ j, DifferentiableAt ℝ (G j) x) ∧
    Tendsto (fun j => fderiv ℝ (G j) x) atTop (𝓝 (fderiv ℝ F x))

def averageInt (a : E m) (d : ℝ) (u : E m → ℤ) (j : ℕ) (p : Index m j) : ℤ :=
  round (⨍ x in cell a d j p, (u x : ℝ))

def stepCurrent (a : E m) (d : ℝ) (j : ℕ) (b : Index m j → ℤ) : AmbientCurrent m m :=
  ∑ p, b p • polytopeCurrent (AffineIsometry.id : E m →ᵃⁱ[ℝ] E m) (cell a d j p)

namespace Spec

def mesh : Prop := ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
  ∀ (a : E m) (d : ℝ), 0 < d → Mesh a d C

def interpolation : Prop := ∀ m : ℕ, 1 ≤ m → ∀ L : ℝ≥0, ∃ B : ℝ≥0,
  ∀ {N : ℕ} (a : E m) (d : ℝ), 0 < d → ∀ K : Set (E N), IsChainBox K →
    ∀ F : E m → E N, LipschitzOnWith L F (cube a d) → MapsTo F (cube a d) K →
      ∃ G, Interpolates a d K F B G

def rounding : Prop := ∀ {m : ℕ}, 1 ≤ m → ∀ (a : E m) (d : ℝ), 0 < d →
  ∀ u : E m → ℤ, IntegrableOn (fun x => (u x : ℝ)) (cube a d) →
    ∃ v : ℕ → E m → ℤ, (∀ j, IntegrableOn (fun x => (v j x : ℝ)) (cube a d) ∧
      ∀ p : Index m j, ∀ᵐ x ∂volume.restrict (cell a d j p), v j x = averageInt a d u j p) ∧
      Tendsto (fun j => ∫ x in cube a d, |(v j x : ℝ) - u x|) atTop (𝓝 0)

def flat : Prop := ∀ m : ℕ, 1 ≤ m → ∀ L : ℝ≥0, ∃ C : ℝ, 0 < C ∧
  ∀ {N : ℕ} (a : E m) (d : ℝ), 0 < d →
    ∀ (i : ℕ) (b : Index m i → ℤ), ∃ T : PolyhedralChain m m,
      T.val = stepCurrent a d i b ∧
      ∀ (j k : ℕ) (f g : E m → E N), LipschitzWith L f → LipschitzWith L g →
        PolyhedralPush.PiecewiseAffine f → PolyhedralPush.PiecewiseAffine g →
        (∀ t, PolyhedralPush.Adapted f (vertex a d j t)) →
        (∀ t, PolyhedralPush.Adapted g (vertex a d k t)) →
        ∀ P Q : PolyhedralChain N m, IsPushLimit T.val f P.val → IsPushLimit T.val g Q.val →
          polyhedralFlat (P - Q) ≤ ENNReal.ofReal (C * ⨆ x : cube a d, dist (f x) (g x)) *
            (polyhedralMass T + currentMass (currentBoundary T.val))

end Spec
end A056.DyadicChartApprox
