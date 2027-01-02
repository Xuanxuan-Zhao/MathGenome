import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace IndexGeometry.GEO12.SignatureTrace
open Forms Geometry DeRhamCompare TOP05.ProductSpec
open scoped TensorProduct
set_option maxHeartbeats 800000

/-- An ordered exterior monomial in an oriented orthonormal coframe is encoded
by the occupancy of its successive slots. Both volume and star complement
all bits. Track the coefficient of the resulting monomial. The argument r
counts occupied slots preceding this suffix, unchanged while the higher
generators act. Each generator crosses these r factors and contracts with
a minus sign if occupied, otherwise it wedges. -/
def volumeCoeff : ℕ → List Bool → ℂ
  | _, [] => 1
  | r, b :: w => (-1 : ℂ)^(r + b.toNat) * volumeCoeff (r + b.toNat) w

def degree (w : List Bool) := w.count true

/-- Shuffle the occupied slots ahead of the empty ones. -/
def starCoeff : List Bool → ℂ
  | [] => 1
  | true :: w => starCoeff w
  | false :: w => (-1 : ℂ)^(degree w) * starCoeff w

def phase (p : ℕ) := (-1 : ℂ)^(p*(p-1)/2)

variable {M : Manifold} (g : RiemannianMetric M) (o : Orientation M)

abbrev Total (M : Manifold) := ∀ p : ℕ, ScalarForm M ℂ p

def StarPair {K : Type} [RCLike K] {p q : ℕ} (e : p+q=M.dim)
    (u : ScalarForm M K p) (v : ScalarForm M K q) :=
  ∀ x, hodgeStar g o x e (u x) (v x)

/-- Smooth kernel of d+d* in even dimension. In degree q the equation
is d u_(q-1) = * d * u_(q+1), with missing terms zero. -/
def Kernel (u : Total M) : Prop :=
  (∀ p, SmoothScalar (u p)) ∧ (∀ p, M.dim < p → u p = 0) ∧
  ∀ q ≤ M.dim, ∃ v : ScalarForm M ℂ q,
    (match q, v with
     | 0, a => a = 0
     | p+1, a => DeRham (u p) a) ∧
    (if h : q < M.dim then
      ∃ (a : ScalarForm M ℂ (M.dim-(q+1))) (b : ScalarForm M ℂ (M.dim-(q+1)+1)),
        StarPair g o (by omega) (u (q+1)) a ∧ DeRham a b ∧ StarPair g o (by omega) b v
     else v = 0)

def Gamma (k : ℕ) (u v : Total M) : Prop :=
  (∀ q, M.dim < q → v q = 0) ∧
  ∀ p q (e : p+q=M.dim), ∃ a, StarPair g o e (u p) a ∧
    v q = (Complex.I^(2*k) * phase p) • a

/-- A concrete model of real cohomology by representatives, with the
fundamental class evaluation required on every pair of representatives. -/
def CupModel {p : ℕ} (e : p+p=M.dim) (z : IC M M.dim)
    (V : Submodule ℝ (ScalarForm M ℝ p)) (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∃ f : V → SC M ℝ p, (∀ x, d (f x) = 0) ∧
    (∀ x y (r : ℝ), Coboundary p (f (r • x + y) - (r • f x + f y))) ∧
    (∀ x, Coboundary p (f x) ↔ x = 0) ∧
    (∀ a : SC M ℝ p, d a = 0 → ∃ x, Coboundary p (a - f x)) ∧
    ∀ x y a b, Coboundary p (a - f x) → Coboundary p (b - f y) →
      B x y = cup (LinearMap.mul ℤ ℝ) e a b z

namespace Expected
def volume : Prop :=
  (∀ w : List Bool, Even w.length →
    volumeCoeff 0 w = phase (degree w) * starCoeff w) ∧
  ∀ k : ℕ, Complex.I^(2*k) * phase (2*k) = 1

def cancellation : Prop :=
  ∀ {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (f : U →ₗ[ℂ] W) (h : W →ₗ[ℂ] U),
    LinearMap.trace ℂ (U × W) ((h.comp (LinearMap.snd ℂ U W)).prod
      (f.comp (LinearMap.fst ℂ U W))) = 0

def complexification : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : Module.End ℝ V),
    LinearMap.trace ℂ (ℂ ⊗[ℝ] V) (S.baseChange ℂ) = (LinearMap.trace ℝ V S : ℂ)

def index : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (k : ℕ) (h : M.dim = 4*k)
    (g : RiemannianMetric M) (o : Orientation M) (z : IC M M.dim), Fundamental o z →
    let e : 2*k + 2*k = M.dim := by omega
    ∃ (V : Submodule ℝ (ScalarForm M ℝ (2*k))) (S : Module.End ℝ V)
      (B : LinearMap.BilinForm ℝ V) (H : Submodule ℂ (Total M)) (G : Module.End ℂ H),
      FiniteDimensional ℝ V ∧ FiniteDimensional ℂ H ∧
      (∀ u, u ∈ V ↔ DeRham u 0 ∧ ∃ v, StarPair g o e u v ∧ DeRham v 0) ∧
      (∀ u : V, StarPair g o e u.val (S u).val) ∧ CupModel e z V B ∧
      (∀ u, u ∈ H ↔ Kernel g o u) ∧ (∀ u : H, Gamma g o k u.val (G u).val) ∧
      (∀ u, G (G u) = u) ∧
      LinearMap.trace ℂ H G = (LinearMap.trace ℝ V S : ℂ) ∧
      LinearMap.trace ℝ V S = (TOP08.signature B : ℝ) ∧
      (Module.finrank ℂ (G - LinearMap.id).ker : ℤ) -
        Module.finrank ℂ (G + LinearMap.id).ker = TOP08.signature B
end Expected
end IndexGeometry.GEO12.SignatureTrace
