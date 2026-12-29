import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter P201Specs P201Specs.NormalTrace MeasureTheory
open scoped Topology
namespace FourVolumes.EQ01.C03_01.Spec

/-- Actual derivatives on a germ, allowing either a two-sided chart or a half chart. -/
def Tower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) (k : ℕ) (u : ℕ → ℝ → E) : Prop :=
  ∀ i < k, ∀ᶠ t in 𝓝[s] 0, HasDerivWithinAt (u i) (u (i+1) t) s t

variable {n N m : ℕ} {I : Type} [Fintype I]
abbrev Field (n N : ℕ) := ℕ → ℝ → Space n → Fin N → ℝ

/-- List only the jet entries actually used. r is transverse order, a tangential index. -/
def args (r : I → Fin m) (a : I → MultiIndex n) (c : I → Fin N)
    (u : Field n N) (x : Space n) (j : ℕ) (t : ℝ) : ℝ × (I → ℝ) :=
  ((if j = 0 then t else if j = 1 then 1 else 0),
    fun i => multiPartial (fun y => u ((r i).val+j) t y (c i)) (a i) x)

/-- The mixed derivative condition is the regularity needed to interchange
time and spatial differentiation through the requested order. -/
def Solves (s : Set ℝ) (Ω : Domain n) (K : ℕ)
    (r : I → Fin m) (a : I → MultiIndex n) (c : I → Fin N)
    (F : Space n → ℝ × (I → ℝ) → Fin N → ℝ) (u : Field n N) : Prop :=
  ∀ x ∈ Ω, Tower s K (fun j t => u j t x) ∧
    (∀ᶠ t in 𝓝[s] 0, u m t x = F x (args r a c u x 0 t)) ∧
    (m ≤ K → Tower s (K-m) (args r a c u x) ∧
      ContDiffAt ℝ (↑(K-m)) (F x) (args r a c u x 0 0))

def determination : Prop :=
  ∀ {n N m K : ℕ} {I : Type} [Fintype I] (s : Set ℝ), 0 ∈ s → UniqueDiffOn ℝ s →
    ∀ (Ω : Domain n) (r : I → Fin m) (a : I → MultiIndex n) (c : I → Fin N)
      (F : Space n → ℝ × (I → ℝ) → Fin N → ℝ) (u v : Field n N),
    Solves s Ω K r a c F u → Solves s Ω K r a c F v →
    (∀ j < m, EqOn (u j 0) (v j 0) Ω) →
    ∀ j ≤ K, EqOn (u j 0) (v j 0) Ω ∧
      ∀ (α : MultiIndex n) (l : Fin N),
        EqOn (multiPartial (fun y => u j 0 y l) α)
          (multiPartial (fun y => v j 0 y l) α) Ω


def flux (A : Matrix (Fin n) (Fin n) ℝ) (p : Space n) : Space n :=
  WithLp.toLp 2 (A.mulVec (fun i => p i))

/-- Dirichlet, Laplace Neumann and Robin operators on classical trace values. -/
def dirichlet (u : Space n → ℝ) (x : Space n) := u x
def neumann (u : Space n → ℝ) (ν x : Space n) := inner ℝ (gradient u x) ν
def robin (u : Space n → ℝ) (ν x : Space n) (a b : ℝ) :=
  a * dirichlet u x + b * neumann u ν x

def face : Prop :=
  (∀ {n : ℕ} (u : Space n → ℝ) (ν x : Space n) (a b : ℝ),
    neumann u ν x = inner ℝ (flux 1 (gradient u x)) ν ∧
    robin u ν x a b = a * u x + b * inner ℝ (gradient u x) ν) ∧
  ∀ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (p : Space (n+1)),
    inner ℝ (flux A p) (EuclideanSpace.single 0 1) =
      A 0 0 * p 0 + ∑ i : Fin n, A 0 i.succ * p i.succ

def natural : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ ν : Space (m+1) → Space (m+1), SmoothFlux.IsGeometricNormalField Ω ν ∧
    ∀ (D : TraceData Ω h) (U : Set (Space (m+1)))
      (A : Space (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
      (u : Space (m+1) → ℝ),
    let P := fun x => flux (A x) (gradient u x)
    IsOpen U → closure (Ω : Set _) ⊆ U → ContDiffOn ℝ 1 P U →
    ∃ τ : HminusHalf Ω h,
      (∀ v : H ℝ Ω 1, τ (D.trace v) =
        ∫ x in Ω, inner ℝ (P x) (hGradient v x) + divergence P x * hUnderlying Ω 1 v x) ∧
      ∀ g : Hhalf Ω h, τ g = ∫ x, Trace.inclusion Ω h g x *
        inner ℝ (P x) (ν x) ∂boundaryMeasure Ω

abbrev Evolution (n : ℕ) := ℕ → ℝ → Space n → ℝ

/-- Compute initial time derivatives from m initial functions and the source. -/
def initialJet (m : ℕ) (a : ℝ) (d : ℕ → Space n → ℝ) (f : Evolution n)
    (j : ℕ) : Space n → ℝ :=
  if h : 0 < m ∧ m ≤ j then
    fun x => a * laplacian (initialJet m a d f (j-m)) x + f (j-m) 0 x
  else d j
termination_by j
decreasing_by omega

/-- A local half-cylinder. U, f, b are families indexed by time derivative.
Only lateral values of b are used. Spatial derivatives use interior representatives. -/
def Regular (Ω : Domain n) (m K : ℕ) (a : ℝ) (d : ℕ → Space n → ℝ)
    (U f b : Evolution n) : Prop :=
  (∀ j < m, j ≤ K → EqOn (U j 0) (d j) Ω) ∧
  (∀ x ∈ closure (Ω : Set _), Tower (Ici 0) K (fun j t => U j t x)) ∧
  (∀ j ≤ K, ContinuousOn (U j 0) (closure (Ω : Set _))) ∧
  (∀ x ∈ frontier (Ω : Set _), Tower (Ici 0) K (fun j t => b j t x) ∧
    ContinuousWithinAt (fun t => U 0 t x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => b 0 t x) (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), U 0 t x = b 0 t x) ∧
  (m ≤ K → ∀ x ∈ Ω,
    Tower (Ici 0) (K-m) (fun j t => laplacian (U j t) x) ∧
    Tower (Ici 0) (K-m) (fun j t => f j t x) ∧
    ContinuousWithinAt (fun t => U m t x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => laplacian (U 0 t) x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => f 0 t x) (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), U m t x = a * laplacian (U 0 t) x + f 0 t x)

def corner : Prop :=
  ∀ {n m K : ℕ}, 0 < m → ∀ (Ω : Domain n) (a : ℝ) (d : ℕ → Space n → ℝ)
    (U f b : Evolution n), Regular Ω m K a d U f b →
    ∀ j ≤ K, EqOn (U j 0) (initialJet m a d f j) Ω ∧
      ∀ x ∈ frontier (Ω : Set _), U j 0 x = b j 0 x ∧
        Tendsto (initialJet m a d f j) (𝓝[(Ω : Set _)] x) (𝓝 (b j 0 x))

/-- The right sides on the boundary are always interior traces.
Taking K = 0 requires only continuity at the two faces. -/
def heat : Prop :=
  ∀ {n K : ℕ} (Ω : Domain n) (κ : ℝ) (φ : Space n → ℝ)
    (U f b : Evolution n), Regular Ω 1 K κ (fun _ => φ) U f b →
    ∀ x ∈ frontier (Ω : Set _),
      Tendsto φ (𝓝[(Ω : Set _)] x) (𝓝 (b 0 0 x)) ∧
      (1 ≤ K → Tendsto (fun y => κ * laplacian φ y + f 0 0 y)
        (𝓝[(Ω : Set _)] x) (𝓝 (b 1 0 x)))

def wave : Prop :=
  ∀ {n K : ℕ} (Ω : Domain n) (c : ℝ) (φ ψ : Space n → ℝ)
    (U f b : Evolution n), Regular Ω 2 K (c^2) (fun j => if j = 0 then φ else ψ) U f b →
    ∀ x ∈ frontier (Ω : Set _),
      Tendsto φ (𝓝[(Ω : Set _)] x) (𝓝 (b 0 0 x)) ∧
      (1 ≤ K → Tendsto ψ (𝓝[(Ω : Set _)] x) (𝓝 (b 1 0 x))) ∧
      (2 ≤ K → Tendsto (fun y => c^2 * laplacian φ y + f 0 0 y)
        (𝓝[(Ω : Set _)] x) (𝓝 (b 2 0 x)))

namespace Cplx
abbrev Evolution (n : ℕ) := ℕ → ℝ → Space n → ℂ

/-- Compute initial time derivatives from m initial functions and the source. -/
def initialJet (m : ℕ) (a : ℂ) (d : ℕ → Space n → ℂ) (f : Evolution n)
    (j : ℕ) : Space n → ℂ :=
  if h : 0 < m ∧ m ≤ j then
    fun x => a * laplacian (initialJet m a d f (j-m)) x + f (j-m) 0 x
  else d j
termination_by j
decreasing_by omega

/-- A local half-cylinder. U, f, b are families indexed by time derivative.
Only lateral values of b are used. Spatial derivatives use interior representatives. -/
def Regular (Ω : Domain n) (m K : ℕ) (a : ℂ) (d : ℕ → Space n → ℂ)
    (U f b : Evolution n) : Prop :=
  (∀ j < m, j ≤ K → EqOn (U j 0) (d j) Ω) ∧
  (∀ x ∈ closure (Ω : Set _), Tower (Ici 0) K (fun j t => U j t x)) ∧
  (∀ j ≤ K, ContinuousOn (U j 0) (closure (Ω : Set _))) ∧
  (∀ x ∈ frontier (Ω : Set _), Tower (Ici 0) K (fun j t => b j t x) ∧
    ContinuousWithinAt (fun t => U 0 t x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => b 0 t x) (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), U 0 t x = b 0 t x) ∧
  (m ≤ K → ∀ x ∈ Ω,
    Tower (Ici 0) (K-m) (fun j t => laplacian (U j t) x) ∧
    Tower (Ici 0) (K-m) (fun j t => f j t x) ∧
    ContinuousWithinAt (fun t => U m t x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => laplacian (U 0 t) x) (Ici 0) 0 ∧
    ContinuousWithinAt (fun t => f 0 t x) (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), U m t x = a * laplacian (U 0 t) x + f 0 t x)

def corner : Prop :=
  ∀ {n m K : ℕ}, 0 < m → ∀ (Ω : Domain n) (a : ℂ) (d : ℕ → Space n → ℂ)
    (U f b : Evolution n), Regular Ω m K a d U f b →
    ∀ j ≤ K, EqOn (U j 0) (initialJet m a d f j) Ω ∧
      ∀ x ∈ frontier (Ω : Set _), U j 0 x = b j 0 x ∧
        Tendsto (initialJet m a d f j) (𝓝[(Ω : Set _)] x) (𝓝 (b j 0 x))

/-- The right sides on the boundary are always interior traces.
Taking K = 0 requires only continuity at the two faces. -/
def heat : Prop :=
  ∀ {n K : ℕ} (Ω : Domain n) (κ : ℂ) (φ : Space n → ℂ)
    (U f b : Evolution n), Regular Ω 1 K κ (fun _ => φ) U f b →
    ∀ x ∈ frontier (Ω : Set _),
      Tendsto φ (𝓝[(Ω : Set _)] x) (𝓝 (b 0 0 x)) ∧
      (1 ≤ K → Tendsto (fun y => κ * laplacian φ y + f 0 0 y)
        (𝓝[(Ω : Set _)] x) (𝓝 (b 1 0 x)))

def wave : Prop :=
  ∀ {n K : ℕ} (Ω : Domain n) (c : ℂ) (φ ψ : Space n → ℂ)
    (U f b : Evolution n), Regular Ω 2 K (c^2) (fun j => if j = 0 then φ else ψ) U f b →
    ∀ x ∈ frontier (Ω : Set _),
      Tendsto φ (𝓝[(Ω : Set _)] x) (𝓝 (b 0 0 x)) ∧
      (1 ≤ K → Tendsto ψ (𝓝[(Ω : Set _)] x) (𝓝 (b 1 0 x))) ∧
      (2 ≤ K → Tendsto (fun y => c^2 * laplacian φ y + f 0 0 y)
        (𝓝[(Ω : Set _)] x) (𝓝 (b 2 0 x)))

end Cplx

section
variable {𝕜 : Type} [RCLike 𝕜]

/-- Coordinates of the interior gradient. -/
def grad (u : Space n → 𝕜) (x : Space n) (i : Fin n) :=
  multiPartial u {i} x

def ExtendsGradient (Ω : Domain n) (u : Space n → 𝕜)
    (G : Space n → Fin n → 𝕜) : Prop :=
  ContinuousOn G (closure (Ω : Set _)) ∧ EqOn G (grad u) Ω

def normalValue (p : Fin n → 𝕜) (ν : Space n) : 𝕜 :=
  ∑ i, (ν i) • p i

def traceRobin (z : 𝕜) (p : Fin n → 𝕜) (ν : Space n) (a b : 𝕜) :=
  a * z + b * normalValue p ν

def conormal (A : Matrix (Fin n) (Fin n) 𝕜) (p : Fin n → 𝕜) (ν : Space n) :=
  normalValue (A.mulVec p) ν

def interiorFace : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜],
  (∀ {n : ℕ} (Ω : Domain n) (u : Space n → 𝕜),
    Spatial.Spec.CkUpToBoundary Ω 1 u → ∃ G, ExtendsGradient Ω u G) ∧
  (∀ {n : ℕ} (Ω : Domain n) (u : Space n → 𝕜) (G : Space n → Fin n → 𝕜)
      (A : Space n → Matrix (Fin n) (Fin n) 𝕜)
      (x ν : Space n) (a b : 𝕜),
    x ∈ frontier (Ω : Set _) → ContinuousWithinAt u (Ω : Set _) x →
    ExtendsGradient Ω u G → ContinuousWithinAt A (Ω : Set _) x →
    Tendsto u (𝓝[(Ω : Set _)] x) (𝓝 (u x)) ∧
    Tendsto (fun y => normalValue (grad u y) ν) (𝓝[(Ω : Set _)] x)
      (𝓝 (normalValue (G x) ν)) ∧
    Tendsto (fun y => traceRobin (u y) (grad u y) ν a b) (𝓝[(Ω : Set _)] x)
      (𝓝 (traceRobin (u x) (G x) ν a b)) ∧
    Tendsto (fun y => conormal (A y) (grad u y) ν) (𝓝[(Ω : Set _)] x)
      (𝓝 (conormal (A x) (G x) ν)) ∧
    conormal 1 (G x) ν = normalValue (G x) ν) ∧
  ∀ {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) 𝕜) (p : Fin (n+1) → 𝕜),
    conormal A p (EuclideanSpace.single 0 1) =
      A 0 0 * p 0 + ∑ i : Fin n, A 0 i.succ * p i.succ

/-- Green pairing in each real coordinate of the scalar field. -/
def Physical (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω) (D : TraceData Ω h)
    (P : Space (m+1) → Fin (m+1) → 𝕜) (z : Space (m+1) → 𝕜)
    (L : 𝕜 →L[ℝ] ℝ) (τ : HminusHalf Ω h) : Prop :=
  (∃ (F : VectorL2 Ω) (d : P201Specs.Lp ℝ Ω 2),
    (∀ᵐ x ∂domainMeasure Ω, ∀ i, F x i = L (P x i)) ∧
    HasDivergence Ω F d ∧ Pairing D F d τ) ∧
  ∀ g : Hhalf Ω h,
    Integrable (fun x => Trace.inclusion Ω h g x * L (z x)) (boundaryMeasure Ω) ∧
    τ g = ∫ x, Trace.inclusion Ω h g x * L (z x) ∂boundaryMeasure Ω

def Admissible (Ω : Domain n) (p : Space n → ℝ) : Prop :=
  Spatial.Spec.MemH Ω 1 p ∨ Spatial.Spec.CkUpToBoundary Ω 1 p

def interiorNatural : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
  ∃ ν, SmoothFlux.IsGeometricNormalField Ω ν ∧
  ∀ {𝕜 : Type} [RCLike 𝕜] (D : TraceData Ω h)
    (u : Space (m+1) → 𝕜) (G : Space (m+1) → Fin (m+1) → 𝕜)
    (A : Space (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) 𝕜)
    (L : 𝕜 →L[ℝ] ℝ),
    ExtendsGradient Ω u G →
    ContinuousOn (fun x => (A x).mulVec (G x)) (closure (Ω : Set _)) →
    (∀ i, Admissible Ω (fun x => L ((A x).mulVec (G x) i))) →
    ∃ τ, Physical Ω h D (fun x => (A x).mulVec (grad u x))
      (fun x => conormal (A x) (G x) (ν x)) L τ

end

/-- Recombine the two real Green functionals in the convention linear in
the field and conjugate linear in the test. The arguments r and s are the
two physical half-order components of an arbitrary complex trace. -/
def complexPairing : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω)
    (D : TraceData Ω h) (P : Space (m+1) → Fin (m+1) → ℂ)
    (z : Space (m+1) → ℂ) (R I : HminusHalf Ω h),
    Physical Ω h D P z Complex.reCLM R →
    Physical Ω h D P z Complex.imCLM I →
    ∀ r s : Hhalf Ω h,
      ((R r + I s : ℝ) : ℂ) + ((I r - R s : ℝ) : ℂ) * Complex.I =
        ∫ x, z x * star ((Trace.inclusion Ω h r x : ℂ) +
          (Trace.inclusion Ω h s x : ℂ) * Complex.I) ∂boundaryMeasure Ω


def projectFlux : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Domain n) (p : Space n → 𝕜)
    (L : 𝕜 →L[ℝ] ℝ),
    Spatial.Spec.MemH Ω 1 p ∨ Spatial.Spec.CkUpToBoundary Ω 1 p →
    Admissible Ω (L ∘ p)

def physicalTrace : Prop :=
  ∀ {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}
    (D : TraceData Ω h) (u : H ℝ Ω 1) (f : Space (m+1) → ℝ),
    ContinuousOn f (closure (Ω : Set _)) →
    hUnderlying Ω 1 u =ᵐ[domainMeasure Ω] f →
    Trace.inclusion Ω h (D.trace u) =ᵐ[boundaryMeasure Ω] f

end FourVolumes.EQ01.C03_01.Spec
