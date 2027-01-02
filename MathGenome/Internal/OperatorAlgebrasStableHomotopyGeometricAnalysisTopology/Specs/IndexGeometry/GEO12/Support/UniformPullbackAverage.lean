import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_06
import Mathlib.Geometry.Manifold.Algebra.LieGroup
noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology TopologicalSpace Set
open JointExpansions.AN19.CompactSymbolTransform JointExpansions.AN19.AmplitudeReduction
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Equivariant.LocalAverage
set_option maxHeartbeats 800000

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
  {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def Smooth (I : ModelWithCorners ℝ D H) (s : Set V) (p : G → V → W) : Prop :=
  ∀ g x, x ∈ s → ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,W) ∞
    (fun z : G × V => p z.1 z.2) (g,x)

variable {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : G → Amplitude n}
  [IsManifold I ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]

/-- Parameter-uniform estimates in the two base variables and the frequency. -/
structure Family (I : ModelWithCorners ℝ D H) (U : Opens (E n)) (m : ℝ)
    (p : G → Amplitude n) : Prop where
  smooth : Smooth I ((U : Set _) ×ˢ (U : Set _) ×ˢ univ) p
  bound : ∀ K ⊆ (U : Set _), IsCompact K → ∀ L ⊆ (U : Set _), IsCompact L →
    ∀ α γ β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ g x, x ∈ K → ∀ y ∈ L, ∀ ξ,
      ‖partials ((coords α).map (fun v => (v,0,0)) ++
        (coords γ).map (fun v => (0,v,0)) ++ (coords β).map (fun v => (0,0,v)))
        (p g) (x,y,ξ)‖ ≤ C * rho ξ ^ (m - Bookkeeping.degree β)

def mean (μ : Measure G) (p : G → V → ℂ) (z : V) := ∫ g, p g z ∂μ

def residual (p : G → Amplitude n) (χ : E n → ℂ) (b : ℕ → G → Amplitude n)
    (N : ℕ) (g : G) (w : E n × E n × E n) :=
  p g w - ∑ j ∈ Finset.range N, χ w.2.2 * b j g w

structure Expansion (I : ModelWithCorners ℝ D H) (U : Opens (E n)) (m : ℝ)
    (p : G → Amplitude n) (χ : E n → ℂ) (b : ℕ → G → Amplitude n) : Prop extends Family I U m p where
  cutoff : SymbolCutoff χ
  regular : ∀ j, Smooth I ((U : Set _) ×ˢ (U : Set _) ×ˢ {ξ | ξ ≠ 0}) (b j)
  homogeneous : ∀ j g x, x ∈ U → ∀ y ∈ U, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
    b j g (x,y,r • ξ) = (r ^ (m - j) : ℝ) • b j g (x,y,ξ)
  rest : ∀ N : ℕ, 0 < N → Family I U (m-N) (residual p χ b N)

def IntegralKernel (μ : Measure G) {V : Opens (E n × E n)}
    (K : G → TestFunction V ℂ ⊤ →L[ℂ] ℂ) (R : TestFunction V ℂ ⊤ →L[ℂ] ℂ) : Prop :=
  ∀ φ, Integrable (fun g => K g φ) μ ∧ R φ = ∫ g, K g φ ∂μ

open Change
def IntegratesClassically (μ : Measure G) (m : ℝ) (K : G → Kernel U) : Prop :=
  ∃ R : Kernel U, IntegralKernel (V := kernelDomain U) μ K R ∧ IsClassicalPsi m R ∧
    ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∃ c : G → ℂ,
      Integrable c μ ∧ (∀ g, PrincipalAt (K g) m x ξ (c g)) ∧ PrincipalAt R m x ξ (∫ g, c g ∂μ)

structure Coordinates (I : ModelWithCorners ℝ D H) (O : Set G) (X U : Opens (E n))
    (F R : G → E n → E n) (c d : G → E n → ℂ) : Prop where
  forward : ∀ g ∈ O, ∀ x ∈ X, ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,E n) ∞
    (fun z : G × E n => F z.1 z.2) (g,x)
  imageOpen : ∀ g ∈ O, IsOpen (F g '' (X : Set _))
  maps : ∀ g ∈ O, MapsTo (F g) X U
  inverse : ∀ g ∈ O, LeftInvOn (R g) (F g) X
  backward : ∀ g ∈ O, ∀ y ∈ F g '' (X : Set _), ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,E n) ∞
    (fun z : G × E n => R z.1 z.2) (g,y)
  output : ∀ g ∈ O, ∀ x ∈ X, ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,ℂ) ∞
    (fun z : G × E n => c z.1 z.2) (g,x)
  input : ∀ g ∈ O, ∀ x ∈ X, ContMDiffAt (I.prod 𝓘(ℝ,E n)) 𝓘(ℝ,ℂ) ∞
    (fun z : G × E n => d z.1 z.2) (g,x)

def WeightedPullback (J : Kernel U) (O : Set G) (F R : G → E n → E n)
    (c d : G → E n → ℂ) (ρ : G → ℂ) {V : Opens (E n)} (K : G → Kernel V) : Prop :=
  (∀ g ∉ O, K g = 0) ∧ ∀ g ∈ O, ∀ φ : KernelTest V, ∃ ψ : KernelTest U,
    (⇑ψ = ((F g '' (V : Set _)) ×ˢ (F g '' (V : Set _))).indicator (fun z =>
      ρ g * c g (R g z.1) * d g (R g z.2) * (absJacobian (R g) z.1 : ℂ) *
        φ (R g z.1, R g z.2))) ∧ K g φ = J ψ

def Spec.uniformPullbackAverage : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {n : ℕ} {X U : Opens (E n)} {O : Set G} {g₀ : G} {x₀ : E n}
    {F R : G → E n → E n} {c d : G → E n → ℂ} {J : Kernel U},
    IsOpen O → g₀ ∈ O → x₀ ∈ X → IsClassicalPsi 0 J → Coordinates I O X U F R c d →
    ∃ (P : Set G) (W : Opens (E n)), IsOpen P ∧ g₀ ∈ P ∧ P ⊆ O ∧ x₀ ∈ W ∧ W ≤ X ∧
      ∀ V : Opens (E n), V ≤ W → ∀ ρ : G → ℂ, ContMDiff I 𝓘(ℝ,ℂ) ∞ ρ → tsupport ρ ⊆ P →
        ∃ K : G → Kernel V, WeightedPullback J O F R c d ρ K ∧
          (∀ g, IsClassicalPsi 0 (K g)) ∧ IntegratesClassically μ 0 K

end IndexGeometry.GEO12.Equivariant.LocalAverage
