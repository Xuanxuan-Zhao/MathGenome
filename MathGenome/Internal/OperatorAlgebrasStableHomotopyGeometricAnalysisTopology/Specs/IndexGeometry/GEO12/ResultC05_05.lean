import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_02

noncomputable section
namespace IndexGeometry.GEO12.C05_05
open Geometry Spin Heat MeasureTheory
open ExpandedFA.TraceIdeals.TraceClassDefinitions
local instance meas (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
  {C : CliffordModule g E} (G : Grading C)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Smooth chiral nullspaces, as in the index formula C05.02. -/
def nullSpace (D J : Module.End ℂ E.sections) (z : ℂ) :=
  D.ker ⊓ Module.End.eigenspace J z

def Formula (μ : Volume g) (j : E.sections →ₗ[ℂ] H)
    (T : ℝ → H →L[ℂ] H) (K : Kernel E) : Prop :=
  ∃ (D J : Module.End ℂ E.sections) (R : H →L[ℂ] H),
    (∀ s, (D s).val = dirac C s.val) ∧
    (∀ s x, (J s).val x = G.gamma x (s.val x)) ∧
    (∀ s, R (j s) = j (J s)) ∧
    FiniteDimensional ℂ (nullSpace D J 1) ∧ FiniteDimensional ℂ (nullSpace D J (-1)) ∧
    ∀ t, 0 < t → IsTraceClass (R * T t) ∧
      Integrable (fun x => supertrace G x (K t x x)) μ.ν.μ ∧
      (((Module.finrank ℂ (nullSpace D J 1) : ℤ) -
        Module.finrank ℂ (nullSpace D J (-1)) : ℤ) : ℂ) = trace (R * T t) ∧
      trace (R * T t) = ∫ x, supertrace G x (K t x x) ∂μ.ν.μ

/-- Use the spectral expansion of C03.01, stated weakly in each fiber
so the same definition includes finite sums on zero-manifolds. -/
def Spectral (C : CliffordModule g E) (j : E.sections →ₗ[ℂ] H)
    (T : ℝ → H →L[ℂ] H) (K : Kernel E) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
    (φ : ι → E.sections),
    (∀ i, j (φ i) = b i ∧ dirac C (dirac C (φ i).val) = (e i : ℂ) • (φ i).val) ∧
    (∀ r, {i | e i = r}.Finite) ∧
    ∀ t, 0 < t → Summable (fun i => Real.exp (-t * e i)) ∧
      (∀ i, T t (b i) = (Real.exp (-t * e i) : ℂ) • b i) ∧
      ∀ x y (v : E.fiber y) (F : Module.Dual ℂ (E.fiber x)),
        HasSum (fun i => (Real.exp (-t * e i) : ℂ) *
          C.h.h y v ((φ i).val y) * F ((φ i).val x)) (F (K t x y v))

def Coordinates (C : CliffordModule g E) (μ : Volume g) (j : E.sections →ₗ[ℂ] H) :=
  Function.Injective j ∧ DenseRange j ∧
    ∀ f v, inner ℂ (j v) (j f) = Sobolev.l2Pair μ.ν C.h Set.univ f.val v.val

def result : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    {C : CliffordModule g E} (G : Grading C), Even M.dim →
    ∀ (μ : Volume g), C05_02.Volume g μ.ν →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (j : E.sections →ₗ[ℂ] H), Coordinates C μ j →
    ∀ T K, Spectral C j T K → Formula G μ j T K

/-- Realize the spectral data using the Riemannian heat kernel. -/
def positive : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E) (hd : 1 ≤ M.dim),
    ∃ (V : EndField E) (hs : ∀ U, IsOpen U → ∀ s, E.SectionOn U s →
      E.SectionOn U (fun x => V x (s x)))
      (hv : ∀ x v w, C.h.h x (V x v) w = C.h.h x v (V x w)),
    let A : Data E := ⟨C.closed,hd,g,C.h,C.D,C.unitary,V,hs,hv⟩
    (∀ s : E.sections, L A s.val = dirac C (dirac C s.val)) ∧
    ∀ (μ : Volume g) (P : Sobolev.Partition E Set.univ)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (Q : Presentation A μ H),
    ∃ j T K, Coordinates C μ j ∧ Spectral C j T K ∧ Semigroup A μ Q P T ∧
      IsKernel A μ Q T K ∧ ∀ f : E.sections, Represents A μ f.val (Q.dist (j f)).val

def zero : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E), M.dim = 0 → ∀ (μ : Volume g)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (j : E.sections →ₗ[ℂ] H), Coordinates C μ j →
    ∃ K, Spectral C j (fun _ => 1) K
end IndexGeometry.GEO12.C05_05
