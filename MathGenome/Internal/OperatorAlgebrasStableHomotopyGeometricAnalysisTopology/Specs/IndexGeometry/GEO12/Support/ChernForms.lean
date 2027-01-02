import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernPoly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Characteristic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern

noncomputable section
namespace IndexGeometry.GEO12.ChernForms
open Geometry Forms DeRhamCompare TOP05 JointTopology.ProjectiveFormula
open P202Specs.CupProduct
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {K : Type} [RCLike K] {q : ℕ}

def fixed {E : SmoothBundle M K} {V : PlaneBundle K M} (u : Forget.Underlying E V) :
    JointTopology.VBundle K M :=
  (V.part u.n).pullback (⟨fun x => ⟨x, u.level x⟩, continuous_id.subtype_mk _⟩ : C(M,TOP05.Level V.rank u.n))

abbrev Cl (M : Manifold) (R : Type) [CommRing R] (q : ℕ) :=
  P202Specs.CupProduct.H R (TopCat.of M) q

def Realizes (F : Family ℂ) (h : Closed M) (a : ScalarForm M ℂ q) (x : Cl M ℂ q) :=
  DeRham a 0 ∧ Rep x (fun s => F M h q a (Finsupp.single s 1))

def IntegralImage (F : Family ℂ) (h : Closed M) (a : ScalarForm M ℂ q) (x : Cl M ℤ q) :=
  ∃ y, Realizes F h a y ∧ ∀ f, Rep x f → Rep y (fun s => (f s : ℂ))

def Classes (F : Family ℂ) : Prop :=
  ∀ (M : Manifold) (h : Closed M) (μ : ChernSpec.ZRing),
    (∀ (W : SmoothBundle M ℂ) (V : PlaneBundle ℂ M) (u : Forget.Underlying W V)
      (D : W.Connection) (g : W.Metric), Integration.Compatible D g →
      ∀ k, IntegralImage F h (Characteristic.chern D k)
        (JointTopology.Characteristic.chern μ (fixed u) k)) ∧
    (∀ (E : SmoothBundle M ℝ) (V : PlaneBundle ℝ M) (u : Forget.Underlying E V)
      (T : JointTopology.Characteristic.Complexification (fixed u))
      (D : E.Connection) (g : E.Metric), Integration.Compatible D g →
      ∀ j, IntegralImage F h (Characteristic.pontryagin D j)
        ((show 4*j = 2*(2*j) by omega) ▸ JointTopology.Characteristic.pontryaginValue μ T j))

def Invariant {E : SmoothBundle M K} (a : E.Connection → ScalarForm M ℂ q) :=
  ∀ (D : E.Connection) (g : E.Metric), Integration.Compatible D g →
    DeRham (a D) 0 ∧ ∀ (D' : E.Connection) (g' : E.Metric), Integration.Compatible D' g' →
      Exact q (a D - a D')

def independence : Prop :=
  ∀ (M : Manifold),
    (∀ (W : SmoothBundle M ℂ) (k : ℕ),
      Invariant (E := W) (fun D => Characteristic.chern D k) ∧
      Invariant (E := W) (fun D => Characteristic.chernCharacter D k)) ∧
    (∀ (E : SmoothBundle M ℝ) (j : ℕ), Invariant (E := E) (fun D => Characteristic.pontryagin D j))

def comparison : Prop := ∃ F, Comparison F ∧ Classes F

def normalization : Prop :=
  ∀ (r k : ℕ) (A : Characteristic.Mat r), Characteristic.chernPoly k A =
    (JointTopology.Bundles.Chern.total A).coeff k

def line : Prop :=
  ∀ A : Characteristic.Mat 1, Characteristic.chernPoly 1 A =
    Complex.I / (2 * Real.pi) * A 0 0

def numbers : Prop :=
  ∀ (F : Family ℂ), Comparison F → ∀ (M : Manifold) (h : Closed M),
    (∀ (p q : ℕ) (a : ScalarForm M ℂ p) (b : ScalarForm M ℂ q)
      (x : Cl M ℂ p) (y : Cl M ℂ q), Realizes F h a x → Realizes F h b y →
      ∀ r : CohomologyRing ℂ (TopCat.of M), ∃ c, Wedge a b c ∧
        Realizes F h c (r.product p q x y)) ∧
    (∀ (o : Orientation M) (P : ChartPartition M) (z : IC M M.dim), Fundamental o z →
      ∀ (a : ScalarForm M ℂ M.dim) (x : Cl M ℂ M.dim), Realizes F h a x →
      ∀ c : SC M ℂ M.dim, Rep x (fun s => c (Finsupp.single s 1)) →
        integrateForm o P a = c z)
end IndexGeometry.GEO12.ChernForms
