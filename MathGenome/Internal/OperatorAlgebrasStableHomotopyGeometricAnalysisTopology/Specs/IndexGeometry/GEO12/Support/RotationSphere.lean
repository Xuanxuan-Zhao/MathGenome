import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
namespace IndexGeometry.GEO12.RotationSphere
open Equivariant Complex Set
open scoped _root_.Manifold ContDiff ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

abbrev Pair := ℂ × ℂ
def phase (z : ℂ) := z / (‖z‖ : ℂ)
def tau (z : ℂ) := -(conj (phase z)) ^ 2
def scale (z : ℂ) : ℝ := 2 / (1 + ‖z‖ ^ 2)

def diag (a b : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun v := (a * v.1, b * v.2)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp [mul_left_comm]

structure Chart (M : Manifold) extends OpenPartialHomeomorph M ℂ where
  onto : target = univ
  forward : ContMDiffOn M.model 𝓘(ℝ,ℂ) ∞ toFun source
  backward : ContMDiff 𝓘(ℝ,ℂ) M.model ∞ invFun

variable {M : Manifold}
def Chart.d (c : Chart M) (x : M) : Tangent M x →L[ℝ] ℂ :=
  mfderiv M.model 𝓘(ℝ,ℂ) c.toFun x

def Chart.coeff (c : Chart M) (x : M) (ξ : Cotangent M x) : ℂ :=
  (ξ ((c.d x).inverse 1) : ℂ) + I * (ξ ((c.d x).inverse I) : ℂ)

structure UnitFrame (D : Psi.Summand M) (h : D.B.Metric) (c : Chart M) where
  e : ∀ x, D.fiber x ≃ₗ[ℂ] Pair
  read : ∀ a v, ContMDiffOn M.model 𝓘(ℝ,Pair) ∞
    (fun x => e x (D.project x ((D.B.coord a x).symm v))) (c.source ∩ D.B.patch a)
  write : ∀ a v, ContMDiffOn M.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
    (fun x => D.B.coord a x ((e x).symm v).val) (c.source ∩ D.B.patch a)
  unitary : ∀ x ∈ c.source, ∀ u v : D.fiber x,
    h.h x u.val v.val = (e x u).1 * conj (e x v).1 + (e x u).2 * conj (e x v).2

/-- false denotes z, true denotes w. -/
structure Base where
  M : Manifold
  dim : M.dim = 2
  closed : Closed M
  [action : MulAction Circle M]
  [smooth : ContMDiffSMul (𝓡 1) M.model ∞ Circle M]
  c : Bool → Chart M
  cover : ∀ x, x ∈ (c false).source ∨ x ∈ (c true).source
  overlap : ∀ i x, x ∈ (c i).source → (x ∈ (c (!i)).source ↔ (c i).toFun x ≠ 0)
  reciprocal : ∀ i x, x ∈ (c i).source → x ∈ (c (!i)).source →
    (c (!i)).toFun x = ((c i).toFun x)⁻¹
  inverseDerivative : ∀ x, x ∈ (c false).source → x ∈ (c true).source → ∀ v : ℂ,
    ((c true).d x).inverse v = ((c false).d x).inverse (-((c false).toFun x)^2 * v)
  rotate : ∀ i (g : Circle) x, x ∈ (c i).source →
    g • x ∈ (c i).source ∧ (c i).toFun (g • x) =
      (if i then (↑(g⁻¹) : ℂ) else ↑g) * (c i).toFun x
  metric : RiemannianMetric M
  round : ∀ i x, x ∈ (c i).source → ∀ u v, metric.g x u v =
    scale ((c i).toFun x) ^ 2 * ⟪(c i).d x u, (c i).d x v⟫_ℝ
  density : PositiveDensity M
  volume : density.value = Geometry.volumeDensity metric

attribute [instance] Base.action Base.smooth

structure Model extends Base where
  D : Psi.Summand M
  T : Psi.Summand M
  rankD : D.B.rank = 2
  rankT : T.B.rank = 2
  fullD : ∀ x, D.p x = LinearMap.id
  fullT : ∀ x, T.p x = LinearMap.id
  hD : D.B.Metric
  hT : T.B.Metric
  a : SummandAction (G := Circle) (𝓡 1) D
  b : SummandAction (G := Circle) (𝓡 1) T
  E : ∀ i, UnitFrame D hD (c i)
  F : ∀ i, UnitFrame T hT (c i)
  changeD : ∀ x, x ∈ (c false).source → x ∈ (c true).source → ∀ v,
    let z := (c false).toFun x
    (E true).e x v = diag 1 (tau z * phase z) ((E false).e x v)
  changeT : ∀ x, x ∈ (c false).source → x ∈ (c true).source → ∀ v,
    let z := (c false).toFun x
    (F true).e x v = diag (tau z) (phase z) ((F false).e x v)
  weightD : ∀ i g x, x ∈ (c i).source → ∀ v,
    (E i).e x (a.act g x v) = diag 1 (if i then ↑(g⁻¹) else 1) ((E i).e _ v)
  weightT : ∀ i g x, x ∈ (c i).source → ∀ v,
    (F i).e x (b.act g x v) =
      diag (if i then ↑(g⁻¹) else ↑g) (if i then 1 else ↑(g⁻¹)) ((F i).e _ v)

namespace Model
variable (P : Model)
def localSymbol (i : Bool) (x : P.M) (ξ : Cotangent P.M x) :
    P.D.fiber x →ₗ[ℂ] P.T.fiber x :=
  let η := phase ((P.c i).coeff x ξ)
  ((P.F i).e x).symm.toLinearMap.comp
    ((diag (I * η) (I * conj η)).comp ((P.E i).e x).toLinearMap)

open Classical in
def symbol : P.D.Symb P.T := fun x ξ =>
  if x ∈ (P.c false).source then P.localSymbol false x ξ else P.localSymbol true x ξ
end Model

def Spec.existsModel : Prop := Nonempty Model
def Spec.compatible : Prop := ∀ (P : Model) i x, x ∈ (P.c i).source →
  ∀ ξ, P.symbol x ξ = P.localSymbol i x ξ

end IndexGeometry.GEO12.RotationSphere
