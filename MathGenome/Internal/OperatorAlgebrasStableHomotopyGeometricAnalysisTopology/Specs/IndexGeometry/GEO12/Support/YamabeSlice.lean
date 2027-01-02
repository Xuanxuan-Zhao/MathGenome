import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe.SliceData
open Geometry Parabolic.Systems

abbrev line (M : Manifold) : SmoothBundle M ℝ where
  rank := 1
  fiber := fun _ => ℝ
  patch := fun _ => univ
  opened := fun _ => isOpen_univ
  covers := fun _ => mem_univ _
  coord := fun _ _ =>
    { toFun := fun r _ => r
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim 0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  transition := fun _ _ _ _ => contMDiffOn_const

variable {M : Manifold} (P : ChartPartition M) (g : RiemannianMetric M)

def denominator (u : M → ℝ) := integral P g fun x => u x ^ q M.dim

def energy (u : M → ℝ) := integral P g fun x =>
  a M.dim * g.g x (gradient g u x) (gradient g u x) + scalar g x * u x ^ 2

def average (u : M → ℝ) := energy P g u / denominator P g u

def variation (u h : M → ℝ) :=
  (2 * integral P g (fun x => L₀ g u x * h x) -
    q M.dim * average P g u * integral P g (fun x => u x ^ (q M.dim - 1) * h x)) /
    denominator P g u

def forcing : Slice (line M) := fun _ u x =>
  c M.dim * u x * average P g u

def inverseMetric (b x : M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  (Matrix.of fun i j => g.g x (chartFrame b x i) (chartFrame b x j))⁻¹

def data : QuasilinearData (line M) where
  allowed b := {z | z.1 ∈ Sobolev.domain (line M) b univ ∧ 0 < z.2.2.1 0}
  A b z i j := ((M.dim : ℝ) - 1) * z.2.2.1 0 ^ (1 - p M.dim) *
    inverseMetric g b ((Sobolev.chart b).symm z.1) i j
  B b z _ := -c M.dim * scalar g ((Sobolev.chart b).symm z.1) * z.2.2.1 0 ^ (2 - p M.dim)

def rhs (u : M → ℝ) (x : M) :=
  ((M.dim : ℝ) - 1) * u x ^ (1 - p M.dim) * laplacian g u x -
  c M.dim * scalar g x * u x ^ (2 - p M.dim) + c M.dim * u x * average P g u

def differential (J : Tower (line M)) (t : ℝ) (u h : M → ℝ) : Prop :=
  ∀ x, J 0 t u [h] x = c M.dim * (average P g u * h x + u x * variation P g u h)

def realization : Prop :=
  (∀ u : M → ℝ, (line M).SectionOn univ u ↔ ScalarOn M univ u) ∧
  (∀ I (v : ℝ → M → ℝ), SmoothPath (E := line M) I v ↔
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => v z.1 z.2) (I ×ˢ univ)) ∧
  (∀ I (v : ℝ → M → ℝ) t x, timeDerivative (E := line M) I v t x =
    derivWithin (fun s => v s x) I t) ∧
  (∀ u : M → ℝ, Continuous u → (∀ x, 0 < u x) →
    (Nonempty M → 0 < denominator P g u) ∧
    (IsEmpty M → denominator P g u = 0 ∧ average P g u = 0)) ∧
  (∀ u : M → ℝ, ScalarOn M univ u → (∀ x, 0 < u x) →
    (∀ g' : RiemannianMetric M, conformal g g' u → average P g u = r P g') ∧
    ∀ h : M → ℝ, ScalarOn M univ h →
      HasDerivAt (fun s : ℝ => average P g (u + s • h)) (variation P g u h) 0) ∧
  ∃ G : Background (line M), G.metric = g ∧
    (∀ (u : M → ℝ) x w, covD G.conn u x w = d u x w) ∧
    QuasilinearSystem G (data g) ∧
    (∀ t (u : M → ℝ), admissible G (data g) t u ↔ ∀ x, 0 < u x) ∧
    (∀ (v : ℝ → M → ℝ) t, ScalarOn M univ (v t) → ∀ x,
      evolution G (data g) (forcing P g) v t x = rhs P g (v t) x) ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      FullSliceHypotheses G (data g) α (forcing P g) ∧
      ∃ J : Tower (line M), (∀ t v, J 0 t v [] = forcing P g t v) ∧
        Multilinear G J (data g) ∧ ScaleSmooth G (data g) J α ∧
        TimeCompatible G (data g) J ∧
        ∀ (k : ℕ) (a b : ℝ), a < b →
          ∀ v ∈ Holder G.atlas (Icc a b) (k+2) α,
          (∀ t ∈ Icc a b, ∀ x, 0 < v t x) →
          ∀ h ∈ Holder G.atlas (Icc a b) k α, ∀ t ∈ Icc a b,
            differential P g J t (v t) (h t)

end IndexGeometry.GEO12.Yamabe.SliceData

namespace Specs.IndexGeometry.GEO12.YamabeSlice
open _root_.IndexGeometry.GEO12
def result : Prop :=
  ∀ {M : Manifold}, Closed M → 3 ≤ M.dim →
    ∀ (P : Geometry.ChartPartition M) (g : RiemannianMetric M),
      _root_.IndexGeometry.GEO12.Yamabe.SliceData.realization P g
end Specs.IndexGeometry.GEO12.YamabeSlice
