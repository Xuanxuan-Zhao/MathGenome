import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
open scoped Manifold ContDiff
open MeasureTheory Set Filter
namespace IndexGeometry.GEO12.Heat
open Geometry Sobolev
variable {M : Manifold} {E : SmoothBundle M ℂ}

/-- The hypotheses of GEO-12, chapter C03. -/
structure Data (E : SmoothBundle M ℂ) where
  closed : Closed M
  dim : 1 ≤ M.dim
  g : RiemannianMetric M
  h : E.Metric
  D : E.Connection
  metric : ∀ U, IsOpen U → ∀ s u, E.SectionOn U s → E.SectionOn U u →
    ∀ x ∈ U, ∀ v : Tangent M x,
      (@id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => h.h y (s y) (u y)) x v)) =
        h.h x (covD D s x v) (u x) + h.h x (s x) (covD D u x v)
  V : ∀ x, E.fiber x →ₗ[ℂ] E.fiber x
  smooth : ∀ U, IsOpen U → ∀ s, E.SectionOn U s →
    E.SectionOn U (fun x => V x (s x))
  symmetric : ∀ x v w, h.h x (V x v) w = h.h x v (V x w)

variable (A : Data E)
def L (u : Field E) : Field E := fun x =>
  roughLaplacian A.g A.D u x + A.V x (u x)

/-- Use a fixed frame in time, since the fibers carry algebraic instances. -/
def Solves (u : ℝ → Field E) : Prop :=
  ∀ t : ℝ, 0 < t → E.SectionOn univ (u t) ∧ ∀ x i,
    HasDerivAt (fun r => E.coord x x (u r x) i) (-(E.coord x x (L A (u t) x) i)) t

def ScalarSolves (g : RiemannianMetric M) (u : ℝ → M → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ScalarOn M univ (u t) ∧ ∀ x,
    HasDerivAt (fun r => u r x) (laplacian g (u t) x) t

structure Volume (g : RiemannianMetric M) where
  d : PositiveDensity M
  value : d.value = volumeDensity g
  ν : DensityMeasure d

abbrev Kernel (E : SmoothBundle M ℂ) :=
  ℝ → ∀ x y : M, E.fiber y →ₗ[ℂ] E.fiber x

def diagonal (K : Kernel E) (t : ℝ) (x : M) : ℂ :=
  LinearMap.trace ℂ (E.fiber x) (K t x x)

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

/-- Weak fiber integral, with integrability required for every component. -/
def Acts (μ : Volume A.g) (K : Kernel E) (t : ℝ) (u v : Field E) : Prop :=
  ∀ x (f : Module.Dual ℂ (E.fiber x)),
    Integrable (fun y => f (K t x y (u y))) μ.ν.μ ∧
    f (v x) = ∫ y, f (K t x y (u y)) ∂μ.ν.μ

def ScalarActs (g : RiemannianMetric M) (μ : Volume g) (K : ℝ → M → M → ℝ)
    (t : ℝ) (u v : M → ℝ) : Prop :=
  ∀ x, Integrable (fun y => K t x y * u y) μ.ν.μ ∧
    v x = ∫ y, K t x y * u y ∂μ.ν.μ

abbrev SpaceTime (M : Manifold) := ℝ × Sobolev.X M × Sobolev.X M

def entry (K : Kernel E) (a b : M) (i j : Fin E.rank) (p : SpaceTime M) : ℂ :=
  let x := (Sobolev.chart a).symm p.2.1
  let y := (Sobolev.chart b).symm p.2.2
  E.coord a x (K p.1 x y ((E.coord b y).symm (Pi.single j 1))) i

def SmoothKernel (K : Kernel E) : Prop :=
  ∀ a b i j, ContDiffOn ℝ ∞ (entry K a b i j)
    (Ioi 0 ×ˢ domain E a univ ×ˢ domain E b univ)

/-- All mixed derivatives, including time derivatives, on each compact
coordinate rectangle. The manifold is closed, so these cover any slab
by finitely many compact rectangles in open charts. -/
def SmoothLimit {ι : Type} (F : Filter ι) (S : ι → Kernel E) (K : Kernel E) : Prop :=
  SmoothKernel K ∧ (∀ r, SmoothKernel (S r)) ∧
  ∀ a b i j (s T : ℝ), 0 < s → s ≤ T →
    ∀ B C, IsCompact B → B ⊆ domain E a univ → IsCompact C → C ⊆ domain E b univ →
    ∀ n : ℕ, TendstoUniformlyOn (fun r => iteratedFDeriv ℝ n (entry (S r) a b i j))
      (iteratedFDeriv ℝ n (entry K a b i j)) F (Icc s T ×ˢ B ×ˢ C)

variable (μ : Volume A.g)
def Represents (u : Field E) (w : Distribution E μ.d univ) : Prop :=
  MeasSection μ.ν univ u ∧ MemLp (Sobolev.length A.h u) 2 (μ.ν.μ.restrict univ) ∧
    ∀ f, Test E univ f → w.act f = regularAction μ.ν univ u f

variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbert presentation of precisely the upstream L² distributions. -/
structure Presentation [CompleteSpace H] where
  dist : H ≃ ↥(L2 μ.ν A.h univ (E := E))
  inner : ∀ x y : H, ∀ u v, Represents A μ u (dist x).val →
    Represents A μ v (dist y).val → pairing x y = l2Pair μ.ν A.h univ u v

section Realization
variable {H} [CompleteSpace H] (Q : Presentation A μ H)

/-- Distributional action on the H² domain by formal symmetry. -/
def Graph (P : Partition E univ) (x y : H) : Prop :=
  (Q.dist x).val ∈ Sobolev.H P 2 ∧
    ∀ u v, Represents A μ u (Q.dist x).val → Represents A μ v (Q.dist y).val →
      ∀ s : E.sections, l2Pair μ.ν A.h univ v s.val =
        l2Pair μ.ν A.h univ u (L A s.val)

/-- Equality with the maximal real diagonal operator, including its domain.
No spectral decomposition is assumed by Data or Presentation. -/
def Diagonalizes (P : Partition E univ) {ι : Type} (b : HilbertBasis ι ℂ H)
    (e : ι → ℝ) : Prop :=
  BddBelow (Set.range e) ∧
  (∀ x : H, (Q.dist x).val ∈ Sobolev.H P 2 ↔ ∃ y, Graph A μ Q P x y) ∧
  ∀ x y, Graph A μ Q P x y ↔ ∀ i, pairing y (b i) = (e i : ℂ) * pairing x (b i)

/-- Pure point functional calculus for exp(-tL), including t = 0. -/
def Semigroup (P : Partition E univ) (T : ℝ → H →L[ℂ] H) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ H) (e : ι → ℝ), Diagonalizes A μ Q P b e ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x i, pairing (T t x) (b i) =
      (Real.exp (-t * e i) : ℂ) * pairing x (b i)

def IsKernel (T : ℝ → H →L[ℂ] H) (K : Kernel E) : Prop :=
  SmoothKernel K ∧ ∀ t : ℝ, 0 < t → ∀ x u, Represents A μ u (Q.dist x).val →
    ∃ v, Acts A μ K t u v ∧ Represents A μ v (Q.dist (T t x)).val

end Realization
variable {H}

/-- Absolutely summable diagonals in every orthonormal basis, with a
common sum. In particular one summable diagonal alone does not suffice. -/
def HasTrace [CompleteSpace H] (T : H →L[ℂ] H) (z : ℂ) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ H),
    Summable (fun i => ‖pairing (T (b i)) (b i)‖) ∧
    HasSum (fun i => pairing (T (b i)) (b i)) z

end IndexGeometry.GEO12.Heat


namespace Specs.IndexGeometry.GEO12.Heat
def DataValue := @_root_.IndexGeometry.GEO12.Heat.Data
def DataType := type_of% (@DataValue)
def LValue := @_root_.IndexGeometry.GEO12.Heat.L
def LType := type_of% (@LValue)
def SolvesValue := @_root_.IndexGeometry.GEO12.Heat.Solves
def SolvesType := type_of% (@SolvesValue)
def ScalarSolvesValue := @_root_.IndexGeometry.GEO12.Heat.ScalarSolves
def ScalarSolvesType := type_of% (@ScalarSolvesValue)
def VolumeValue := @_root_.IndexGeometry.GEO12.Heat.Volume
def VolumeType := type_of% (@VolumeValue)
def KernelValue := @_root_.IndexGeometry.GEO12.Heat.Kernel
def KernelType := type_of% (@KernelValue)
def diagonalValue := @_root_.IndexGeometry.GEO12.Heat.diagonal
def diagonalType := type_of% (@diagonalValue)
def ActsValue := @_root_.IndexGeometry.GEO12.Heat.Acts
def ActsType := type_of% (@ActsValue)
def ScalarActsValue := @_root_.IndexGeometry.GEO12.Heat.ScalarActs
def ScalarActsType := type_of% (@ScalarActsValue)
def SmoothKernelValue := @_root_.IndexGeometry.GEO12.Heat.SmoothKernel
def SmoothKernelType := type_of% (@SmoothKernelValue)
def SmoothLimitValue := @_root_.IndexGeometry.GEO12.Heat.SmoothLimit
def SmoothLimitType := type_of% (@SmoothLimitValue)
def RepresentsValue := @_root_.IndexGeometry.GEO12.Heat.Represents
def RepresentsType := type_of% (@RepresentsValue)
def PresentationValue := @_root_.IndexGeometry.GEO12.Heat.Presentation
def PresentationType := type_of% (@PresentationValue)
def GraphValue := @_root_.IndexGeometry.GEO12.Heat.Graph
def GraphType := type_of% (@GraphValue)
def DiagonalizesValue := @_root_.IndexGeometry.GEO12.Heat.Diagonalizes
def DiagonalizesType := type_of% (@DiagonalizesValue)
def SemigroupValue := @_root_.IndexGeometry.GEO12.Heat.Semigroup
def SemigroupType := type_of% (@SemigroupValue)
def IsKernelValue := @_root_.IndexGeometry.GEO12.Heat.IsKernel
def IsKernelType := type_of% (@IsKernelValue)
def HasTraceValue := @_root_.IndexGeometry.GEO12.Heat.HasTrace
def HasTraceType := type_of% (@HasTraceValue)
end Specs.IndexGeometry.GEO12.Heat
