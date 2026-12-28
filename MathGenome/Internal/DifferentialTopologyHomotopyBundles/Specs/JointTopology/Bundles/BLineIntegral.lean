import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace JointTopology.Bundles.LineIntegral
open Projective Complex MeasureTheory
open scoped ComplexConjugate Real ContDiff

abbrev Atlas := Geometry ℂ 1 2

def point (G : Atlas) (i : Fin 2) (z : ℂ) : Lines ℂ 1 :=
  (G.chart i).symm ⟨G.coords (fun _ => z), Set.mem_univ _⟩

def den (z : ℂ) := 1 + z.re ^ 2 + z.im ^ 2
def u (z : ℂ) : ℂ := ↑(Real.sqrt (den z))⁻¹
def w (z : ℂ) := z * u z
def frame (i : Fin 2) (z : ℂ) : Fin 2 → ℂ :=
  Fin.insertNth i (u z) (fun _ => w z)

def partialD (f : ℂ → ℂ) (z v : ℂ) :=
  deriv (fun t : ℝ => f (z + t * v)) 0

/-- Coefficient of the orthogonal projection of ds onto the unit frame,
in pivot and remaining coordinate order. -/
def A (z v : ℂ) := conj (u z) * partialD u z v + conj (w z) * partialD w z v

/-- Exterior derivative on the positively ordered constant fields (1,I). -/
def curvature (B : ℂ → ℂ → ℂ) (z : ℂ) :=
  partialD (fun x => B x I) z 1 - partialD (fun x => B x 1) z I

def density (B : ℂ → ℂ → ℂ) (z : ℂ) : ℝ :=
  (I * curvature B z).re / (2 * π)

/-- Disjoint chart integration in the complex orientation. Use the entire
first chart, then only the part of the second outside the first. -/
def remainder (G : Atlas) := {z : ℂ | point G 1 z ∉ (G.chart 0).source}
def integralCP (G : Atlas) (B : ℂ → ℂ → ℂ) :=
  (∫ z : ℂ, density B z) + ∫ z in remainder G, density B z

/-- Dual frame connection from differentiating its pairing 1 with the frame. -/
def dual (z v : ℂ) := -A z v

def computation : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ w ∧
  (∀ z, conj (u z) * u z + conj (w z) * w z = 1) ∧
  (∀ z v, A z v = (conj z * v - z * conj v) / (2 * (den z : ℂ))) ∧
  (∀ (z : ℂ) (a b : ℝ), A z (a * z + b * I * z) =
    I * (‖z‖ : ℂ)^2 / (1 + (‖z‖ : ℂ)^2) * b) ∧
  (∀ z, curvature A z = 2 * I / (den z : ℂ)^2 ∧ curvature dual z = -curvature A z) ∧
  (∀ z : ℂ, z ≠ 0 → density A z⁻¹ * (‖z‖ ^ 2)⁻¹ ^ 2 = density A z) ∧
  (∫ r in Set.Ioi (0 : ℝ), 2*r / (1+r^2)^2) = 1 ∧
  ∀ G : Atlas,
    (∀ i z, (point G i z).space = Submodule.span ℂ {pad (n := 1) (frame i z)}) ∧
    remainder G = {0} ∧ integralCP G A = -1 ∧ integralCP G dual = 1

end JointTopology.Bundles.LineIntegral
