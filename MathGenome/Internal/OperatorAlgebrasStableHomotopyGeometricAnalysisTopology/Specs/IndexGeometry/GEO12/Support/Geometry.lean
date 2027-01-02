import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
open scoped Manifold ContDiff ENNReal
open MeasureTheory
namespace IndexGeometry.GEO12.Geometry
variable {M : Manifold}
abbrev Model (M : Manifold) := Fin M.dim → ℝ
abbrev TangentField (M : Manifold) := ∀ x, Tangent M x

/-- The basis of the chart centred at x. -/
def basis (x : M) : Frame M x :=
  (Pi.basisFun ℝ (Fin M.dim)).map (tangentSpaceCastModel M.model x).symm.toLinearEquiv

def components (a x : M) (v : Tangent M x) : Model M :=
  mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) x v

/-- Constant coordinate extension near x. -/
def extend (x : M) (v : Tangent M x) : TangentField M := fun y =>
  (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y).inverse (components x x v)

def coordField (x : M) (i : Fin M.dim) := extend x (basis x i)

variable (g : RiemannianMetric M)
def gram (x : M) (b : Frame M x) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => g.g x (b i) (b j)

def volumeDensity (x : M) (b : Frame M x) := Real.sqrt (gram g x b).det

def traceMetric (x : M) (B : Tangent M x → Tangent M x → ℝ) : ℝ :=
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j * B (basis x i) (basis x j)

def sharp (x : M) (f : Tangent M x → ℝ) : Tangent M x :=
  ∑ i, ∑ j, ((gram g x (basis x))⁻¹ i j * f (basis x j)) • basis x i

def d (f : M → ℝ) (x : M) (v : Tangent M x) : ℝ :=
  mfderiv M.model 𝓘(ℝ, ℝ) f x v

def bracket (X Y : TangentField M) := VectorField.mlieBracket M.model X Y

def koszul (Y : TangentField M) (x : M) (v w : Tangent M x) : ℝ :=
  let X := extend x v
  let Z := extend x w
  (d (fun y => g.g y (Y y) (Z y)) x v +
   d (fun y => g.g y (Z y) (X y)) x (Y x) -
   d (fun y => g.g y (X y) (Y y)) x w -
   g.g x v (bracket Y Z x) + g.g x (Y x) (bracket Z X x) +
   g.g x w (bracket X Y x)) / 2

def leviCivita (Y : TangentField M) (x : M) (v : Tangent M x) :=
  sharp g x (koszul g Y x v)

def nabla (X Y : TangentField M) : TangentField M := fun x => leviCivita g Y x (X x)

def curvature (X Y Z : TangentField M) : TangentField M := fun x =>
  nabla g X (nabla g Y Z) x - nabla g Y (nabla g X Z) x -
  nabla g (bracket X Y) Z x

def rm (x : M) (u v w z : Tangent M x) :=
  g.g x (curvature g (extend x u) (extend x v) (extend x w) x) z

/-- Evaluated on independent pairs. The round unit sphere has sign +1. -/
def sectional (x : M) (u v : Tangent M x) :=
  rm g x u v v u / (g.g x u u * g.g x v v - g.g x u v ^ 2)

def ricci (x : M) (v w : Tangent M x) :=
  traceMetric g x (fun u z => rm g x u v w z)

def scalar (x : M) := traceMetric g x (ricci g x)

def gradient (f : M → ℝ) : TangentField M := fun x => sharp g x (d f x)

def divergence (X : TangentField M) (x : M) :=
  traceMetric g x fun u v => g.g x (leviCivita g X x u) v

def laplacian (f : M → ℝ) := divergence g (gradient g f)

def hilbertSchmidt {V : Type*} (x : M) (h : V → V → ℝ) (A : Tangent M x → V) :=
  Real.sqrt (traceMetric g x fun u v => h (A u) (A v))

variable {K : Type} [RCLike K] {E : SmoothBundle M K}
abbrev Sec (E : SmoothBundle M K) := ∀ x, E.fiber x
def covD (D : E.Connection) (s : Sec E) (x : M) (v : Tangent M x) : E.fiber x :=
  D.D s x v

def bundleNabla (D : E.Connection) (X : TangentField M) (s : Sec E) : Sec E :=
  fun x => covD D s x (X x)

def bundleCurvature (D : E.Connection) (X Y : TangentField M) (s : Sec E) : Sec E :=
  fun x => bundleNabla D X (bundleNabla D Y s) x -
    bundleNabla D Y (bundleNabla D X s) x - bundleNabla D (bracket X Y) s x

def roughLaplacian (D : E.Connection) (s : Sec E) : Sec E := fun x =>
  -∑ i, ∑ j, ((gram g x (basis x))⁻¹ i j : K) •
    (covD D (bundleNabla D (coordField x j) s) x (basis x i) -
     covD D s x (leviCivita g (coordField x j) x (basis x i)))

def unitInterval : Set ℝ := Set.Icc 0 1

def velocity (c : ℝ → M) (I : Set ℝ) (t : ℝ) : Tangent M (c t) :=
  mfderivWithin 𝓘(ℝ, ℝ) M.model c I t (1 : ℝ)

def length (c : ℝ → M) (I : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in I, ENNReal.ofReal (Real.sqrt (g.g (c t) (velocity c I t) (velocity c I t)))

/-- Infimum over C¹ paths, with infinite distance between components. -/
def distance (x y : M) : ℝ≥0∞ :=
  ⨅ (c : ℝ → M) (_ : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c unitInterval)
    (_ : c 0 = x) (_ : c 1 = y), length g c unitInterval

/-- In the chart at c(t), differentiate the components and add the
connection term on the field of frozen components. -/
def parallelTangent (c : ℝ → M) (I : Set ℝ) (V : ∀ t, Tangent M (c t)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c I ∧ ∀ t ∈ I,
    HasDerivWithinAt (fun r => components (c t) (c r) (V r))
      (-(components (c t) (c t)
        (leviCivita g (extend (c t) (V t)) (c t) (velocity c I t)))) I t

def geodesic (c : ℝ → M) (I : Set ℝ) := parallelTangent g c I (velocity c I)

/-- Graph on the natural domain. No completeness assumption is needed. -/
def expGraph (x : M) (v : Tangent M x) (y : M) : Prop :=
  ∃ c : ℝ → M, geodesic g c unitInterval ∧
    (∃ h : c 0 = x, h ▸ velocity c unitInterval 0 = v) ∧ c 1 = y

def parallelSection (D : E.Connection) (c : ℝ → M) (I : Set ℝ)
    (s : ∀ t, E.fiber (c t)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c I ∧ ∀ t ∈ I,
    let a := c t
    let w := E.coord a a (s t)
    let S : Sec E := fun y => (E.coord a y).symm w
    HasDerivWithinAt (fun r => E.coord a (c r) (s r))
      (-(E.coord a a (covD D S a (velocity c I t)))) I t

def parallelTransport (D : E.Connection) (c : ℝ → M) (a b : ℝ)
    (u : E.fiber (c a)) (v : E.fiber (c b)) : Prop :=
  ∃ s : ∀ t, E.fiber (c t), parallelSection D c (Set.uIcc a b) s ∧ s a = u ∧ s b = v

def tangentTransport (c : ℝ → M) (a b : ℝ)
    (u : Tangent M (c a)) (v : Tangent M (c b)) : Prop :=
  ∃ V : ∀ t, Tangent M (c t), parallelTangent g c (Set.uIcc a b) V ∧ V a = u ∧ V b = v

def orthonormal (x : M) (b : Frame M x) : Prop := gram g x b = 1

abbrev FormAt (x : M) (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  AlternatingMap ℝ (Tangent M x) V (Fin k)

/-- Graph of the Hodge star for k+l=n. Every ordering of a frame occurs,
so the orientation sign includes the permutation sign. The same formula
applies componentwise to complex coefficients without conjugation. -/
def hodgeStar (o : Orientation M) (x : M) {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k l : ℕ} (h : k + l = M.dim) (α : FormAt x V k) (β : FormAt x V l) : Prop :=
  ∀ b : Frame M x, orthonormal g x b →
    β (fun j => b (Fin.cast h (Fin.natAdd k j))) =
      o.sign x b • α (fun i => b (Fin.cast h (Fin.castAdd l i)))

/-- Countable disjoint decomposition subordinate to the preferred charts.
The index set may be empty. -/
structure ChartPartition (M : Manifold) where
  indices : Set ℕ
  center : indices → M
  piece : indices → Set M
  borel : ∀ i, @MeasurableSet M (borel M) (piece i)
  subordinate : ∀ i, piece i ⊆ (extChartAt M.model (center i)).source
  disjoint : Pairwise (Function.onFun Disjoint piece)
  covers : (⋃ i, piece i) = Set.univ

def chartFrame (a x : M) (i : Fin M.dim) : Tangent M x :=
  extend a (basis a i) x

/-- The sign of the coordinate frame relative to the frame at x. -/
def chartSign (o : Orientation M) (a x : M) : ℝ :=
  let A : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    Matrix.of fun i j => (basis x).repr (chartFrame a x j) i
  (if 0 < A.det then 1 else -1) * o.sign x (basis x)

/-- Integrate an integrable top form in charts using Lebesgue measure.
Only this operation requires an orientation, not density integration. -/
def integrateForm (o : Orientation M) (P : ChartPartition M) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (α : ∀ x : M, FormAt x V M.dim) : V :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i, chartSign o a (e.symm z) •
      α (e.symm z) (chartFrame a (e.symm z))

end IndexGeometry.GEO12.Geometry

namespace Specs.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
universe u

def leviCivitaType := {M : Manifold} → RiemannianMetric M → TangentField M →
  (x : M) → Tangent M x → Tangent M x
def curvatureType := {M : Manifold} → RiemannianMetric M → TangentField M → TangentField M → TangentField M → TangentField M
def rmType := {M : Manifold} → RiemannianMetric M → (x : M) →
  Tangent M x → Tangent M x → Tangent M x → Tangent M x → ℝ
def sectionalType := {M : Manifold} → RiemannianMetric M → (x : M) →
  Tangent M x → Tangent M x → ℝ
def ricciType := sectionalType
def scalarType := {M : Manifold} → RiemannianMetric M → M → ℝ
def volumeDensityType := {M : Manifold} → RiemannianMetric M → (x : M) → Frame M x → ℝ
def gradientType := {M : Manifold} → RiemannianMetric M → (M → ℝ) → TangentField M
def divergenceType := {M : Manifold} → RiemannianMetric M → TangentField M → M → ℝ
def laplacianType := {M : Manifold} → RiemannianMetric M → (M → ℝ) → M → ℝ
def hilbertSchmidtType := {M : Manifold} → RiemannianMetric M → {V : Type u} →
  (x : M) → (V → V → ℝ) → (Tangent M x → V) → ℝ
def bundleCurvatureType := {M : Manifold} → {K : Type} → [RCLike K] → {E : SmoothBundle M K} →
  E.Connection → TangentField M → TangentField M → Sec E → Sec E
def roughLaplacianType := {M : Manifold} → RiemannianMetric M → {K : Type} → [RCLike K] →
  {E : SmoothBundle M K} → E.Connection → Sec E → Sec E
def lengthType := {M : Manifold} → RiemannianMetric M → (ℝ → M) → Set ℝ → ℝ≥0∞
def distanceType := {M : Manifold} → RiemannianMetric M → M → M → ℝ≥0∞
def geodesicType := {M : Manifold} → RiemannianMetric M → (ℝ → M) → Set ℝ → Prop
def expGraphType := {M : Manifold} → RiemannianMetric M → (x : M) → Tangent M x → M → Prop
def parallelTransportType := {M : Manifold} → {K : Type} → [RCLike K] →
  {E : SmoothBundle M K} → E.Connection → (c : ℝ → M) → (a b : ℝ) →
  E.fiber (c a) → E.fiber (c b) → Prop
def tangentTransportType := {M : Manifold} → RiemannianMetric M → (c : ℝ → M) →
  (a b : ℝ) → Tangent M (c a) → Tangent M (c b) → Prop
def hodgeStarType := {M : Manifold} → RiemannianMetric M → Orientation M → (x : M) →
  {V : Type u} → [AddCommGroup V] → [Module ℝ V] → {k l : ℕ} →
  k + l = M.dim → FormAt x V k → FormAt x V l → Prop
def integrateFormType := {M : Manifold} → Orientation M → ChartPartition M →
  {V : Type u} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → [CompleteSpace V] →
  (∀ x : M, FormAt x V M.dim) → V

def leviCivitaValue : leviCivitaType := @leviCivita
def curvatureValue : curvatureType := @curvature
def rmValue : rmType := @rm
def sectionalValue : sectionalType := @sectional
def ricciValue : ricciType := @ricci
def scalarValue : scalarType := @scalar
def volumeDensityValue : volumeDensityType := @volumeDensity
def gradientValue : gradientType := @gradient
def divergenceValue : divergenceType := @divergence
def laplacianValue : laplacianType := @laplacian
def hilbertSchmidtValue : hilbertSchmidtType := @hilbertSchmidt
def bundleCurvatureValue : bundleCurvatureType := @bundleCurvature
def roughLaplacianValue : roughLaplacianType := @roughLaplacian
def lengthValue : lengthType := @length
def distanceValue : distanceType := @distance
def geodesicValue : geodesicType := @geodesic
def expGraphValue : expGraphType := @expGraph
def parallelTransportValue : parallelTransportType := @parallelTransport
def tangentTransportValue : tangentTransportType := @tangentTransport
def hodgeStarValue : hodgeStarType := @hodgeStar
def integrateFormValue : integrateFormType := @integrateForm
end Specs.IndexGeometry.GEO12.Geometry
