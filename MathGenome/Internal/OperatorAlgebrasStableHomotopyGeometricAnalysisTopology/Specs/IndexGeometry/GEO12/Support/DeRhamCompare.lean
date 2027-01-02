import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GoodCover
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Products

noncomputable section
open scoped Manifold ContDiff
open P202Specs.SingularChains
namespace IndexGeometry.GEO12.DeRhamCompare
open Forms Geometry TOP05.ProductSpec
set_option maxHeartbeats 800000

abbrev SC (M : Manifold) (K : Type) [RCLike K] (q : ℕ) := Co (TopCat.of M) q K
abbrev IC (M : Manifold) (q : ℕ) := Chains ℤ (TopCat.of M) q
variable {M N : Manifold} {K : Type} [RCLike K] {p q : ℕ}

def Exact : (q : ℕ) → ScalarForm M K q → Prop
  | 0, α => α = 0
  | _+1, α => ∃ β, DeRham β α

def Coboundary : (q : ℕ) → SC M K q → Prop
  | 0, c => c = 0
  | _+1, c => ∃ b, TOP05.ProductSpec.d b = c

def Cycle : (q : ℕ) → IC M q → Prop
  | 0, _ => True
  | n+1, z => boundary ℤ ℤ (TopCat.of M) n z = 0

/-- Local generator given by the ordered coordinate simplex centered at x.
Coordinates t₁,...,tₙ have the standard orientation. -/
def LocalGenerator (o : Orientation M) (x : M) (z : IC M M.dim) : Prop :=
  ∃ (σ : Simplex (TopCat.of M) M.dim) (r : ℝ) (s : ℤ) (b : IC M (M.dim+1))
    (a : IC M M.dim), 0 < r ∧ (s : ℝ) = o.sign x (basis x) ∧
    (∀ t, let y := simplexEquiv (TopCat.of M) M.dim σ t
          y ∈ (extChartAt M.model x).source ∧
          ∀ i : Fin M.dim, extChartAt M.model x y i =
            extChartAt M.model x x i + r * (t.weights i.succ - ((M.dim : ℝ)+1)⁻¹)) ∧
    (∀ τ ∈ a.support, ∀ t, simplexEquiv (TopCat.of M) M.dim τ t ≠ x) ∧
    z = Finsupp.single σ s + (@id (IC M M.dim) (boundary ℤ ℤ (TopCat.of M) M.dim b)) + a

def Fundamental (o : Orientation M) (z : IC M M.dim) : Prop :=
  Cycle M.dim z ∧ ∀ x, LocalGenerator o x z

def Wedge (α : ScalarForm M K p) (β : ScalarForm M K q)
    (γ : ScalarForm M K (p+q)) : Prop :=
  ∀ x v, γ x v = ((p.factorial : K) * (q.factorial : K))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (p+q)), ((Equiv.Perm.sign σ : ℤ) : K) *
      α x (fun i => v (σ (Fin.castAdd q i))) * β x (fun i => v (σ (Fin.natAdd p i)))

abbrev Family (K : Type) [RCLike K] :=
  ∀ (M : Manifold), Closed M → ∀ q, ScalarForm M K q → SC M K q

/-- A representative map inducing a linear bijection on closed forms modulo
exact forms. All identities on singular cochains are modulo coboundaries. -/
structure Comparison (F : Family K) : Prop where
  cocycle : ∀ (M) (h : Closed M) q (α : ScalarForm M K q),
    DeRham α 0 → TOP05.ProductSpec.d (F M h q α) = 0
  reflects : ∀ (M) (h : Closed M) q (α β : ScalarForm M K q),
    DeRham α 0 → DeRham β 0 →
    (Coboundary q (F M h q α - F M h q β) ↔ Exact q (α - β))
  onto : ∀ (M) (h : Closed M) q (c : SC M K q), TOP05.ProductSpec.d c = 0 →
    ∃ α, DeRham α 0 ∧ Coboundary q (F M h q α - c)
  linear : ∀ (M) (h : Closed M) q (α β : ScalarForm M K q) (k : K),
    DeRham α 0 → DeRham β 0 → DeRham (k • α + β) 0 ∧
    Coboundary q (F M h q (k • α + β) - (k • F M h q α + F M h q β))
  points : ∀ (M) (h : Closed M) (α : ScalarForm M K 0), DeRham α 0 →
    ∀ (σ : Simplex (TopCat.of M) 0) t,
      F M h 0 α (Finsupp.single σ 1) =
        α (simplexEquiv (TopCat.of M) 0 σ t) Fin.elim0
  natural : ∀ (M N) (h : Closed M) (k : Closed N) (f : C(M,N)), Smooth M N f →
    ∀ q (α : ScalarForm N K q), DeRham α 0 →
    ∃ β : ScalarForm M K q, DeRham β 0 ∧
      (∀ x v, β x v = α (f x) (fun i => mfderiv M.model N.model f x (v i))) ∧
      Coboundary q (F M h q β - pull (TopCat.ofHom f) (F N k q α))
  products : ∀ (M) (h : Closed M) p q (α : ScalarForm M K p) (β : ScalarForm M K q),
    DeRham α 0 → DeRham β 0 →
    ∃ γ, Wedge α β γ ∧ DeRham γ 0 ∧
      Coboundary (p+q) (F M h (p+q) γ - cup (LinearMap.mul ℤ K) rfl (F M h p α) (F M h q β))
  integral : ∀ M (h : Closed M) (o : Orientation M) (P : ChartPartition M)
    (z : IC M M.dim), Fundamental o z → ∀ α : ScalarForm M K M.dim,
    SmoothScalar α → DeRham α 0 ∧ F M h M.dim α z = integrateForm o P α

end IndexGeometry.GEO12.DeRhamCompare
namespace Specs.IndexGeometry.GEO12.DeRhamCompare
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.DeRhamCompare

def comparison : Prop :=
  (∀ M, Closed M → ∀ o : Orientation M, ∃ z, Fundamental o z) ∧
  ∃ (R : Family ℝ) (C : Family ℂ), Comparison R ∧ Comparison C ∧
    ∀ M (h : Closed M) q (α : ScalarForm M ℝ q), DeRham α 0 →
      ∃ β : ScalarForm M ℂ q, DeRham β 0 ∧ (∀ x v, β x v = (α x v : ℂ)) ∧
        Coboundary q (C M h q β - (Complex.ofRealCLM.toLinearMap.restrictScalars ℤ).comp (R M h q α))
end Specs.IndexGeometry.GEO12.DeRhamCompare
