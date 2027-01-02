import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HeatSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_01
open Geometry Sobolev Spectrum Set Filter MeasureTheory
open scoped ContDiff Topology
open ExpandedFA.TraceIdeals.TraceClassDefinitions
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

variable {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) {ι : Type}

def term (e : ι → ℝ) (φ : ι → E.sections) (j : ι) : Kernel E :=
  fun t x y => (Real.exp (-t * e j) : ℂ) •
    (LinearMap.smulRight (show E.fiber y →ₗ[ℂ] ℂ from
      { toFun := fun v => A.h.h y v ((φ j).val y)
        map_add' := fun v w => A.h.add y v w _
        map_smul' := fun c v => A.h.linear y c v _ }) ((φ j).val x))

def JointSmooth (u : ℝ → E.sections) : Prop :=
  ∀ p i, ContDiffOn ℝ ∞ (fun z : ℝ × X M => localEntry (u z.1) p i z.2)
    (Ioi 0 ×ˢ domain E p univ)

def InitialSmooth (u : ℝ → E.sections) (f : E.sections) : Prop :=
  ∀ p i B, IsCompact B → B ⊆ domain E p univ → ∀ k : ℕ,
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ k (localEntry (u t) p i))
      (iteratedFDeriv ℝ k (localEntry f p i)) (𝓝[>] 0) B

variable (μ : Volume A.g) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (Q : Presentation A μ H)

def Evolution (T : ℝ → H →L[ℂ] H) : Prop :=
  (∀ x : H, ∃ u : ℝ → E.sections, JointSmooth u ∧ Solves A (fun t => (u t).val) ∧
    (∀ t, 0 < t → Represents A μ (u t).val (Q.dist (T t x)).val) ∧
    ∀ f : E.sections, Represents A μ f.val (Q.dist x).val → InitialSmooth u f) ∧
  ∀ (x : H) (u : ℝ → E.sections) (v : ℝ → H), JointSmooth u →
    Solves A (fun t => (u t).val) →
    (∀ t, 0 < t → Represents A μ (u t).val (Q.dist (v t)).val) →
    Tendsto v (𝓝[>] 0) (𝓝 x) → ∀ t, 0 < t → v t = T t x

def Dynamics (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (T : ℝ → H →L[ℂ] H) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Measurable (fun r : ℝ => (Real.exp (-t*r) : ℂ)) ∧
    ∀ x i, pairing (T t x) (b i) = (Real.exp (-t * e i) : ℂ) * pairing x (b i)) ∧
  T 0 = 1 ∧ (∀ s t, 0 ≤ s → 0 ≤ t → T (s+t) = T s * T t) ∧
  (∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)) ∧
  ∀ t, 0 < t → IsTraceClass (T t) ∧
    HasSum (fun i => (Real.exp (-t * e i) : ℂ)) (trace (T t)) ∧ HasTrace (T t) (trace (T t))

def presentationExists : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g),
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (Presentation A μ H)

def result : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
    (P : Partition E univ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : Presentation A μ H),
  ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
    (φ : ι → E.sections) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
    Diagonalizes A μ Q P b e ∧
    (∀ j, Represents A μ (φ j).val (Q.dist (b j)).val ∧
      L A (φ j).val = (e j : ℂ) • (φ j).val) ∧
    (∀ R : ℝ, {j | e j ≤ R}.Finite) ∧ Dynamics b e T ∧
    SmoothLimit atTop (fun F : Finset ι => ∑ j ∈ F, term A e φ j) K ∧
    IsKernel A μ Q T K ∧ Evolution A μ Q T ∧
    ∀ t, 0 < t → Integrable (diagonal K t) μ.ν.μ ∧
      trace (T t) = ∫ x, diagonal K t x ∂μ.ν.μ

end IndexGeometry.GEO12.Heat.C03_01
