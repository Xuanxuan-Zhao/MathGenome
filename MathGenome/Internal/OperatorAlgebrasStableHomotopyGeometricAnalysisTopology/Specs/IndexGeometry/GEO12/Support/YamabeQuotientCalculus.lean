import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeTimeIntegrals
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeGreenC2

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe.SliceData.QuotientCalculus
open Geometry Parabolic.Systems

def conv {α : Type} (f g : List α → ℝ) : List α → ℝ
  | [] => f [] * g []
  | h :: r => conv (fun l => f (h :: l)) g r + conv f (fun l => g (h :: l)) r

variable {M : Manifold} (P : ChartPartition M) (g : RiemannianMetric M)

abbrev Regular (u : M → ℝ) := ContMDiff M.model 𝓘(ℝ, ℝ) 2 u

def D (u : M → ℝ) (l : List (M → ℝ)) :=
  (∏ i ∈ Finset.range l.length, (q M.dim - i)) * integral P g
    (fun x => u x ^ (q M.dim - l.length) * (l.map (fun h => h x)).prod)

def E (u : M → ℝ) : List (M → ℝ) → ℝ
  | [] => energy P g u
  | [v] => 2 * integral P g (fun x => L₀ g u x * v x)
  | [v,w] => 2 * integral P g (fun x =>
      a M.dim * g.g x (gradient g v x) (gradient g w x) + scalar g x * v x * w x)
  | _ => 0

def V (u : M → ℝ) (x : M) : List (M → ℝ) → ℝ
  | [] => u x
  | [v] => v x
  | _ => 0

def Values (J : Tower (line M)) (R : (M → ℝ) → List (M → ℝ) → ℝ) : Prop :=
  ∀ (u : M → ℝ) (h : List (M → ℝ)), Regular u → (∀ x, 0 < u x) →
    (∀ v ∈ h, Regular v) →
    conv (D P g u) (R u) h = E P g u h ∧
    ∀ t x, J 0 t u h x = c M.dim * conv (V u x) (R u) h ∧ ∀ m, J (m+1) t u h x = 0

def result : Prop :=
  ∀ {N : Manifold}, Closed N → 3 ≤ N.dim → Nonempty N →
  ∀ (A : ChartPartition N) (b : RiemannianMetric N)
    (J : Tower (line N)) (R : (N → ℝ) → List (N → ℝ) → ℝ),
  Values A b J R →
  (∀ u : N → ℝ, Continuous u → (∀ x, 0 < u x) → 0 < denominator A b u) →
  (∀ (r : ℝ) (x : N) (u w : N → ℝ) (h : List (N → ℝ)),
    Regular u → Regular w → (∀ v ∈ h, Regular v) →
    ∀ y : ℝ, (∀ z, 0 < u z + y * w z) →
      HasDerivAt (fun s : ℝ => J 0 r (u + s • w) h x)
        (J 0 r (u + y • w) (w :: h) x) y) ∧
  ∀ G : Background (line N),
    (∀ I (v : ℝ → N → ℝ), SmoothPath (E := line N) I v ↔ TimeIntegrals.Joint I v) →
    (∀ I (v : ℝ → N → ℝ) t x, timeDerivative (E := line N) I v t x =
      derivWithin (fun s => v s x) I t) →
    (∀ t (u : N → ℝ), admissible G (data b) t u ↔ ∀ x, 0 < u x) →
    TimeCompatible G (data b) J

end IndexGeometry.GEO12.Yamabe.SliceData.QuotientCalculus
