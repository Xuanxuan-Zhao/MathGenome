import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms

noncomputable section
namespace IndexGeometry.GEO12.Charge
open Geometry Gauge YM Forms DeRhamCompare ChernForms JointTopology.ProjectiveFormula
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection}

/-- A reduction to SU in unitary frames, with connection preserving the reduction. -/
def Special (L : LocalData h D) : Prop :=
  (∀ i j x, x ∈ L.patch i ∩ L.patch j →
    (transition (L.frame i) (L.frame j) x).det = 1) ∧
  ∀ i x, x ∈ L.patch i → ∀ v, (part (L.A i) x v).trace = 0

open Classical in
/-- Curvature at each point in the local frame indexed by that point. -/
def curv (L : LocalData h D) : Form M E.rank 2 := fun x =>
  (if hF : ∃ F, Curvature (L.patch x) (L.A x) F then hF.choose else 0) x

def top {q : ℕ} (e : q = M.dim) (a : ScalarForm M ℂ q) : ScalarForm M ℂ M.dim :=
  e ▸ a

def normSq {r : ℕ} (g : RiemannianMetric M) (P : ChartPartition M)
    (F : Form M r 2) := integral g P (fun x => formPair g tracePair F F x)

def statement : Prop :=
  ∃ C : Family ℂ, Comparison C ∧
  ∀ {M : Manifold} (hm : Closed M) (d : M.dim = 4) (o : Orientation M)
    (g : RiemannianMetric M) (P : ChartPartition M)
    {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection},
    UnitaryConnection h D → ∀ L : LocalData h D, Special L →
    let F := curv L
    let c := top d.symm (Characteristic.chern D 2)
    ∃ (k : ℝ) (S : Form M E.rank 2) (T : ScalarForm M ℂ 4),
      (∀ x, hodgeStar g o x (show 2+2 = M.dim from d.symm) (F x) (S x)) ∧
      (∀ x v, T x v = (wedge F F x v).trace) ∧
      (∀ (V : TOP05.PlaneBundle ℂ M) (u : Forget.Underlying E V) (μ : TOP05.ChernSpec.ZRing),
        let y := JointTopology.Characteristic.chern μ (fixed u) 2
        IntegralImage C hm (Characteristic.chern D 2) y ∧
        ∀ z : IC M 4, Fundamental o (d.symm ▸ z) → ∀ b : IC M 4 →ₗ[ℤ] ℤ,
          Rep y (fun s => b (Finsupp.single s 1)) → k = (b z : ℝ)) ∧
      integrateForm o P c = (k : ℂ) ∧
      integrateForm o P (top d.symm T) = (8 * Real.pi^2 * k : ℝ) ∧
      let minus := (2 : ℝ)⁻¹ • (F - S)
      let plus := (2 : ℝ)⁻¹ • (F + S)
      let energyVal := (2 : ℝ)⁻¹ * normSq g P F
      UnitaryEnergy h D g P energyVal ∧
      normSq g P minus - normSq g P plus = 8 * Real.pi^2 * k ∧
      4 * Real.pi^2 * |k| ≤ energyVal ∧
      (S = -F → energyVal = 4 * Real.pi^2 * |k| ∧ UnitaryYangMills h D g ∧ 0 ≤ k) ∧
      (S = F → energyVal = 4 * Real.pi^2 * |k| ∧ UnitaryYangMills h D g ∧ k ≤ 0)
end IndexGeometry.GEO12.Charge
