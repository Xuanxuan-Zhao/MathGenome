import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow

noncomputable section
open scoped Manifold ContDiff
open Set
namespace IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals
open Geometry
variable {M : Manifold}

def Joint (I : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun z : ℝ × M => u z.1 z.2) (I ×ˢ univ)

def dot (I : Set ℝ) (u : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  derivWithin (fun s => u s x) I t

def pairIntegral (P : ChartPartition M) (g : RiemannianMetric M)
    (u v : ℝ → M → ℝ) (t : ℝ) :=
  integral P g fun x => a M.dim * g.g x (gradient g (u t) x) (gradient g (v t) x) +
    scalar g x * u t x * v t x

def moment (P : ChartPartition M) (g : RiemannianMetric M) (β : ℝ)
    (u : ℝ → M → ℝ) (h : List (ℝ → M → ℝ)) (t : ℝ) :=
  integral P g fun x => (u t x) ^ β * (h.map (fun f => f t x)).prod

end IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals

namespace Specs.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals
open Geometry

def paths : Prop :=
  ∀ {M : Manifold} {a b : ℝ}, a < b → ∀ {u : ℝ → M → ℝ}, Joint (Icc a b) u →
    Joint (Icc a b) (dot (Icc a b) u) ∧ ∀ t ∈ Icc a b, ScalarOn M univ (u t)

def pair : Prop :=
  ∀ {M : Manifold}, Nonempty M → Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (g : RiemannianMetric M) {a b : ℝ}, a < b →
    ∀ {u v : ℝ → M → ℝ}, Joint (Icc a b) u → Joint (Icc a b) v →
    ContDiffOn ℝ ∞ (pairIntegral P g u v) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (pairIntegral P g u v)
      (pairIntegral P g (dot (Icc a b) u) v t + pairIntegral P g u (dot (Icc a b) v) t)
      (Icc a b) t

def moments : Prop :=
  ∀ {M : Manifold}, Nonempty M → Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (g : RiemannianMetric M) {a b : ℝ}, a < b →
    ∀ (β : ℝ) {u : ℝ → M → ℝ} (h : List (ℝ → M → ℝ)), Joint (Icc a b) u →
    (∀ t ∈ Icc a b, ∀ x, 0 < u t x) → (∀ f ∈ h, Joint (Icc a b) f) →
    ContDiffOn ℝ ∞ (moment P g β u h) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (moment P g β u h)
      (β * moment P g (β - 1) u (dot (Icc a b) u :: h) t +
       ∑ i : Fin h.length, moment P g β u (h.set i.val (dot (Icc a b) (h.get i))) t)
      (Icc a b) t
end Specs.IndexGeometry.GEO12.Yamabe.SliceData.TimeIntegrals
