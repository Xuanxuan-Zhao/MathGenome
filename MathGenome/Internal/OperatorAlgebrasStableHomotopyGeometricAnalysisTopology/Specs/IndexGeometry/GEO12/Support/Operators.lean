import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
open scoped Manifold ContDiff
open SmoothManifolds MeasureTheory Bundle
namespace IndexGeometry.GEO12
variable {M : Manifold} {K : Type} [RCLike K] (E F : SmoothBundle M K)

def SmoothBundle.sections : Submodule K (∀ x, E.fiber x) where
  carrier := {s | E.SectionOn Set.univ s}
  zero_mem' := by
    intro a i
    simp only [Pi.zero_apply, map_zero]
    exact contMDiffOn_const
  add_mem' := by
    intro s t hs ht a i
    simp only [Pi.add_apply, map_add]
    exact ContMDiffOn.add (hs a i) (ht a i)
  smul_mem' := by
    intro c s hs a i
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ K c)) (hs a i)

abbrev Model (M : Manifold) := ModelData.Euclidean M.dim
abbrev chartDomain (a : M) := (extChartAt M.model a).source

/-- Ordered coordinate derivatives. Different words may represent the same partial. -/
def jetEntry (a x : M) (s : E.sections) {k : ℕ} (w : Fin k → Fin M.dim)
    (j : Fin E.rank) : K :=
  let e := extChartAt M.model a
  iteratedFDerivWithin ℝ k (fun y => E.coord a (e.symm y) (s.val (e.symm y)) j)
    e.target (e x) (fun i => Pi.single (w i) 1)

abbrev operatorPatch (a : M) := chartDomain a ∩ E.patch a ∩ F.patch a

/-- Order at most m. A presentation at each center uses the preferred chart
and both preferred bundle frames throughout their common domain. -/
structure DifferentialOperator (m : ℕ) where
  act : E.sections →ₗ[K] F.sections
  coeff : M → M → (k : ℕ) → (Fin k → Fin M.dim) → Matrix (Fin F.rank) (Fin E.rank) K
  smooth : ∀ a k, k ≤ m → ∀ w i j, ScalarOn M (operatorPatch E F a)
    (fun x => coeff a x k w i j)
  formula : ∀ a x, x ∈ operatorPatch E F a → ∀ s i,
    F.coord a x ((act s).val x) i =
      ∑ k ∈ Finset.range (m+1), ∑ w : Fin k → Fin M.dim,
        ∑ j, coeff a x k w i j * jetEntry E a x s w j

variable {E F} {m : ℕ}

def chartBasis (a x : M) : Frame M x := by
  classical
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  exact if h : x ∈ t.baseSet then
    (Pi.basisFun ℝ (Fin M.dim)).map (t.continuousLinearEquivAt ℝ x h).symm.toLinearEquiv
  else (show Frame M x from Pi.basisFun ℝ (Fin M.dim))

/-- The complexified fiber is represented in the frame at x by complex
columns. The scalar inclusion for ℝ and ℂ is written uniformly. -/
def DifferentialOperator.symbolMatrix (P : DifferentialOperator E F m)
    (x : M) (ξ : Cotangent M x) : Matrix (Fin F.rank) (Fin E.rank) ℂ :=
  fun i j => ∑ w : Fin m → Fin M.dim,
    let c := P.coeff x x m w i j
    ((RCLike.re c : ℂ) + (RCLike.im c : ℂ) * Complex.I) *
      ∏ l, Complex.I * (ξ (chartBasis x x (w l)) : ℂ)

def DifferentialOperator.Elliptic (P : DifferentialOperator E F m) :=
  ∀ x (ξ : Cotangent M x), ξ ≠ 0 → Function.Bijective (Matrix.toLin' (P.symbolMatrix x ξ))

def DifferentialOperator.symbol {A B : SmoothBundle M ℂ} (P : DifferentialOperator A B m)
    (x : M) (ξ : Cotangent M x) : A.fiber x →ₗ[ℂ] B.fiber x :=
  (B.coord x x).symm.toLinearMap.comp
    ((Matrix.toLin' (P.symbolMatrix x ξ)).comp (A.coord x x).toLinearMap)

def chartIntegral (ρ : PositiveDensity M) (a : M) (f : M → K) : K :=
  let e := extChartAt M.model a
  ∫ y in e.target, ρ.value (e.symm y) (chartBasis a (e.symm y)) • f (e.symm y)

def sectionSupport (s : E.sections) : Set M := closure {x | s.val x ≠ 0}

/-- The adjoint identity on chart-supported tests. -/
def FormalAdjoint (ρ : PositiveDensity M) (h : E.Metric) (g : F.Metric)
    (P : DifferentialOperator E F m) (Q : DifferentialOperator F E m) :=
  ∀ a (s : E.sections) (t : F.sections),
    IsCompact (sectionSupport s) → sectionSupport s ⊆ chartDomain a →
    IsCompact (sectionSupport t) → sectionSupport t ⊆ chartDomain a →
    chartIntegral ρ a (fun x => g.h x ((P.act s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((Q.act t).val x))

namespace Operators
variable {n : ℕ}
def prev (j : Fin n) : Fin n := ⟨j.val - 1, by omega⟩
def nextDeg (j : Fin n) : Fin n :=
  if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else j

abbrev Arrows (B : Fin n → SmoothBundle M K) :=
  ∀ i j : Fin n, i.val + 1 = j.val → DifferentialOperator (B i) (B j) 1

variable {B : Fin n → SmoothBundle M K}
def block (d : Arrows B) (i j : Fin n) : (B i).sections →ₗ[K] (B j).sections :=
  if h : i.val + 1 = j.val then (d i j h).act else 0
end Operators

open Operators
/-- Degrees are 0 through n-1. At the ends a missing neighbour is
represented by the same degree with a zero block. -/
structure FirstOrderComplex (M : Manifold) (K : Type) [RCLike K] (n : ℕ) where
  B : Fin n → SmoothBundle M K
  d : Arrows B
  square : ∀ j, (block d j (nextDeg j)).comp (block d (prev j) j) = 0

namespace FirstOrderComplex
variable {n : ℕ} (C : FirstOrderComplex M K n)

def symbolBlock (x : M) (ξ : Cotangent M x) (i j : Fin n) :
    (Fin (C.B i).rank → ℂ) →ₗ[ℂ] (Fin (C.B j).rank → ℂ) :=
  if h : i.val + 1 = j.val then Matrix.toLin' ((C.d i j h).symbolMatrix x ξ) else 0

def ExactAt (x : M) (ξ : Cotangent M x) (j : Fin n) :=
  LinearMap.range (C.symbolBlock x ξ (prev j) j) =
    LinearMap.ker (C.symbolBlock x ξ j (nextDeg j))

def Elliptic := ∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ j, C.ExactAt x ξ j

def cycles (j : Fin n) : Submodule K (C.B j).sections := LinearMap.ker (block C.d j (nextDeg j))

def boundaries (j : Fin n) : Submodule K (C.cycles j) :=
  (LinearMap.range (block C.d (prev j) j)).comap (C.cycles j).subtype

abbrev quotientSpace {V : Type} [AddCommGroup V] [Module K V] (W : Submodule K V) := V ⧸ W

abbrev Cohomology (j : Fin n) := quotientSpace (K := K) (V := ↥(C.cycles j)) (C.boundaries j)

/-- A choice of geometry and formal adjoints, kept separate from the
complex condition and symbol exactness. -/
structure Adjoints where
  density : PositiveDensity M
  metric : ∀ j, (C.B j).Metric
  starD : ∀ i j : Fin n, i.val + 1 = j.val → DifferentialOperator (C.B j) (C.B i) 1
  adjoint : ∀ i j h, FormalAdjoint density (metric i) (metric j) (C.d i j h) (starD i j h)

variable (A : C.Adjoints)
def adjointBlock (i j : Fin n) : (C.B j).sections →ₗ[K] (C.B i).sections :=
  if h : i.val + 1 = j.val then (A.starD i j h).act else 0

def laplacian (j : Fin n) : Module.End K (C.B j).sections :=
  (block C.d (prev j) j).comp (C.adjointBlock A (prev j) j) +
    (C.adjointBlock A j (nextDeg j)).comp (block C.d j (nextDeg j))

def harmonic (j : Fin n) := LinearMap.ker (C.laplacian A j)

abbrev Total := ∀ j, (C.B j).sections

def parityOperator : Module.End K C.Total :=
  LinearMap.pi fun j =>
    (block C.d (prev j) j).comp (LinearMap.proj (prev j)) +
    (C.adjointBlock A j (nextDeg j)).comp (LinearMap.proj (nextDeg j))

def paritySpace (p : Fin 2) : Submodule K C.Total :=
  ⨅ j : Fin n, ⨅ _ : j.val % 2 ≠ p.val,
    LinearMap.ker (LinearMap.proj j : C.Total →ₗ[K] (C.B j).sections)

end FirstOrderComplex
end IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12.Operators
open _root_.IndexGeometry.GEO12

def smoothSectionsType := {M : Manifold} → {K : Type} → [RCLike K] → (E : SmoothBundle M K) → Submodule K (∀ x, E.fiber x)
def smoothSectionsValue : smoothSectionsType := @SmoothBundle.sections

def differentialOperatorType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → SmoothBundle M K → ℕ → Type
def differentialOperatorValue : differentialOperatorType := @DifferentialOperator

def principalMatrixType := {M : Manifold} → {K : Type} → [RCLike K] → {E F : SmoothBundle M K} → {m : ℕ} → 
  DifferentialOperator E F m → (x : M) → Cotangent M x → Matrix (Fin F.rank) (Fin E.rank) ℂ
def principalMatrixValue : principalMatrixType := @DifferentialOperator.symbolMatrix

def principalSymbolType := {M : Manifold} → {m : ℕ} → {A B : SmoothBundle M ℂ} →
  DifferentialOperator A B m → (x : M) → Cotangent M x → A.fiber x →ₗ[ℂ] B.fiber x
def principalSymbolValue : principalSymbolType := @DifferentialOperator.symbol

def ellipticType := {M : Manifold} → {K : Type} → [RCLike K] → {E F : SmoothBundle M K} → {m : ℕ} → DifferentialOperator E F m → Prop
def ellipticValue : ellipticType := @DifferentialOperator.Elliptic

def formalAdjointType := {M : Manifold} → {K : Type} → [RCLike K] → {E F : SmoothBundle M K} → {m : ℕ} → 
  PositiveDensity M → E.Metric → F.Metric → DifferentialOperator E F m → DifferentialOperator F E m → Prop
def formalAdjointValue : formalAdjointType := @FormalAdjoint

def firstOrderComplexType := Manifold → (K : Type) → [RCLike K] → ℕ → Type 1
def firstOrderComplexValue : firstOrderComplexType := @FirstOrderComplex

def symbolExactType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  (x : M) → Cotangent M x → Fin n → Prop
def symbolExactValue : symbolExactType := @FirstOrderComplex.ExactAt

def ellipticComplexType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  Prop
def ellipticComplexValue : ellipticComplexType := @FirstOrderComplex.Elliptic

def complexAdjointsType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  Type
def complexAdjointsValue : complexAdjointsType := @FirstOrderComplex.Adjoints

def laplacianType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  C.Adjoints → (j : Fin n) → Module.End K (C.B j).sections
def laplacianValue : laplacianType := @FirstOrderComplex.laplacian

def parityOperatorType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  C.Adjoints → Module.End K C.Total
def parityOperatorValue : parityOperatorType := @FirstOrderComplex.parityOperator

def paritySpaceType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  Fin 2 → Submodule K C.Total
def paritySpaceValue : paritySpaceType := @FirstOrderComplex.paritySpace

def harmonicType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  C.Adjoints → (j : Fin n) → Submodule K (C.B j).sections
def harmonicValue : harmonicType := @FirstOrderComplex.harmonic

def cohomologyType := {M : Manifold} → {K : Type} → [RCLike K] → {n : ℕ} → (C : FirstOrderComplex M K n) → 
  Fin n → Type
def cohomologyValue : cohomologyType := @FirstOrderComplex.Cohomology

end Specs.IndexGeometry.GEO12.Operators
