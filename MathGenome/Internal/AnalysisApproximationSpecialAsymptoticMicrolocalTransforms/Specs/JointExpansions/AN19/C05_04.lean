import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseConversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ}
abbrev Base (i k : ℕ) := E i × E k
abbrev Kernel (U : Opens (Base i k)) := TestFunction U ℂ ⊤ →L[ℂ] ℂ
def dilate (p : Base i k) (r : ℝ) : Base i k := (p.1,r • p.2)

/-- Reduction.Expansion in split Euclidean coordinates, on the conic patch itself. -/
def SeriesOn (W : Set (Base i k)) (s : ℝ) (b : Base i k → ℂ)
    (h : ℕ → Base i k → ℂ) : Prop :=
  ContDiffOn ℝ ∞ b W ∧
  (∀ j, ContDiffOn ℝ ∞ (h j) W ∧ ∀ p ∈ W, ∀ r : ℝ, 0 < r →
    h j (dilate p r) = (r ^ (s - j) : ℝ) • h j p) ∧
  ∀ K ⊆ W, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
    Mixed.Localization.jetNorm j (fun x => b (dilate x R) -
      ∑ n ∈ Finset.range l, (R ^ (s - n) : ℝ) • h n x) p ≤ C * R ^ (s - l)

variable {U : Opens (Base i k)}
/-- Partial Fourier transform in y tested in x against arbitrary real test functions. -/
def Transform (K : Kernel U) (χ : TestFunction U ℂ ⊤) (η : E k) (F : E i → ℂ) : Prop :=
  Continuous F ∧ ∀ u : E i → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ v : TestFunction U ℂ ⊤,
      (∀ z, v z = χ z * Complex.exp (-Complex.I * (inner ℝ z.2 η : ℂ)) * ↑(u z.1)) ∧
      K v = ∫ x, u x • F x

def Reduced (K : Kernel U) (χ : TestFunction U ℂ ⊤) (W : Set (Base i k))
    (S : Base i k → ℝ) (b : Base i k → ℂ) : Prop :=
  ∀ η : E k, ∃ F, Transform K χ η F ∧ ∀ x, (x,η) ∈ W →
    F x = ↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k *
      Complex.exp (Complex.I * S (x,η)) * b (x,η)

def Section (K : Kernel U) (χ : TestFunction U ℂ ⊤) (W : Set (Base i k))
    (S : Base i k → ℝ) (m : ℝ) (σ : Base i k → ℂ) : Prop :=
  ∃ b h, Reduced K χ W S b ∧ SeriesOn W (phaseOrder (i+k) k m) b h ∧ Set.EqOn σ (h 0) W

def Expected.intrinsic : Prop :=
  ∀ {i k : ℕ} {U : Opens (Base i k)} (K : Kernel U) χ W S m σ,
    PhaseCone W → Section K χ W S m σ →
    (∀ τ, Section K χ W S m τ → Set.EqOn σ τ W) ∧
    ((∀ p ∈ W, σ p = 0) ↔ ∃ τ, Section K χ W S (m-1) τ)

/-- A local branch in a fixed mixed chart. The critical projection is one-to-one
and its inverse is Q. The localization is one near the branch. -/
def Chart (Ω : Set (Space i k N)) (φ : Space i k N → ℝ)
    (χ : TestFunction U ℂ ⊤) (W : Set (Base i k)) (Q : Base i k → Space i k N) : Prop :=
  PhaseCone W ∧ ContDiffOn ℝ ∞ Q W ∧
  (∀ p ∈ W, Q p ∈ criticalSet Ω φ ∧ (Q p).1.1 = p.1 ∧
    (∀ y, (phaseLift φ (Q p)).2 (0,y) = inner ℝ y p.2) ∧
    (jac φ (Q p)).det ≠ 0 ∧ (∀ᶠ z in 𝓝 (Q p).1, χ z = 1)) ∧
  (∀ q ∈ criticalSet Ω φ, ∃ y, (q.1.1,y) ∈ W ∧ Q (q.1.1,y) = q)

def generating (Q : Base i k → Space i k N) (p : Base i k) := -inner ℝ (Q p).1.2 p.2

def Expected.principal : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {Ω : Set (Space i k N)}
    {φ : Space i k N → ℝ} {a : Space i k N → ℂ} {K : Kernel U} {m : ℝ},
    phaseRepresentation U Ω φ m a K → ∀ χ W Q, Chart Ω φ χ W Q →
    ∃ a₀ : Space i k N → ℂ,
      (∀ q ∈ Ω, Tendsto (fun r : ℝ =>
        (r ^ (-phaseOrder (i+k) N m) : ℝ) • a (q.1,r • q.2)) atTop (𝓝 (a₀ q))) ∧
      Section K χ W (generating Q) m (fun p => Conversion.transition φ (Q p) (a₀ (Q p)))

/-- Local frames relative to one phase, with D the absolute base Jacobian
from the split coordinates to the common base. -/
structure Frame where
  i : ℕ
  k : ℕ
  N : ℕ
  φ : Space i k N → ℝ
  q : Space i k N
  D : ℝ
  pos : 0 < D
  reg : (jac φ q).det ≠ 0

def Frame.coeff (A : Frame) (a : ℂ) := Conversion.transition A.φ A.q (↑(Real.sqrt A.D) * a)
def change (A B : Frame) := B.coeff 1 / A.coeff 1

def Expected.transitions : Prop :=
  (∀ (A B C : Frame), change A B =
    Complex.exp (Complex.I * π * (↑(sig (H B.φ B.q)) - ↑(sig (H A.φ A.q))) / 4) *
      ↑(Real.sqrt (B.D * density B.φ B.q / (A.D * density A.φ A.q))) ∧
    (∀ a, change A B * A.coeff a = B.coeff a) ∧
    change B C * change A B = change A C) ∧
  (∀ {i k N : ℕ} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ},
    NondegeneratePhase Ω φ → ∀ q ∈ criticalSet Ω φ, (jac φ q).det ≠ 0 →
    ∀ r : ℝ, 0 < r → ∀ a : ℂ, Conversion.transition φ (q.1,r • q.2) a =
      ↑(r ^ (((N : ℝ) - k) / 2) : ℝ) *
        (a * Complex.exp (Complex.I * π * ↑(sig (H φ q)) / 4) / ↑(Real.sqrt |(H φ q).det|))) ∧
  (∀ {i k : ℕ} (S : Base i k → ℝ) (q : Space i k k),
    ContDiffAt ℝ ∞ S (q.1.1,q.2) → ∀ a, Conversion.transition (Conversion.mixed S) q a = a)

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}

abbrev LocalKernel (O : Opens Z) := TestFunction O ℂ ⊤ →L[ℂ] ℂ

def Leading (Ω : Set (Z × E N)) (m : ℝ) (a a₀ : Z × E N → ℂ) : Prop :=
  ∀ q ∈ Ω, Tendsto (fun r : ℝ =>
    (r ^ (-phaseOrder (Module.finrank ℝ Z) N m) : ℝ) • a (q.1,r • q.2))
      atTop (𝓝 (a₀ q))

/-- A change of base coordinates on a phase patch. D is the absolute
Jacobian relative to the two coordinate measures, evaluated pointwise. -/
structure Branch (O : Opens Z) (Γ : Set (Z × E N)) (φ : Z × E N → ℝ) where
  i : ℕ
  k : ℕ
  V : Opens (Base i k)
  e : OpenPartialHomeomorph (Base i k) Z
  src : e.source = V
  tgt : e.target ⊆ O
  covers : ∀ q ∈ Γ, q.1 ∈ e.target
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  D : Base i k → ℝ
  regular : ContDiffOn ℝ ∞ D V
  positive : ∀ x ∈ V, 0 < D x
  volume_change : ∀ x ∈ V, Measure.map (fderiv ℝ e x) (volume : Measure (Base i k)) =
    ENNReal.ofReal (D x)⁻¹ • (volume : Measure Z)
  χ : TestFunction V ℂ ⊤
  W : Set (Base i k)
  Q : Base i k → Space i k N
  chart : Chart {q | q.1 ∈ V ∧ (e q.1,q.2) ∈ Γ}
    (fun q => φ (e q.1,q.2)) χ W Q

namespace Branch
variable (A : Branch O Γ φ)
def point (p : Base A.i A.k) : Z × E N := (A.e (A.Q p).1,(A.Q p).2)

def frame (p : Base A.i A.k) (hp : p ∈ A.W) : Frame where
  i := A.i
  k := A.k
  N := N
  φ := fun q => φ (A.e q.1,q.2)
  q := A.Q p
  D := A.D (A.Q p).1
  pos := A.positive _ (A.chart.2.2.1 p hp).1.1.1
  reg := (A.chart.2.2.1 p hp).2.2.2.1

/-- Test the pullback half-density against v by transporting its dual
half-density to the original coordinates and extending by zero. -/
def Pull (K : LocalKernel O) (L : Kernel A.V) : Prop :=
  ∀ v : TestFunction A.V ℂ ⊤, ∃ w : TestFunction O ℂ ⊤,
    (∀ x ∈ A.V, w (A.e x) * ↑(Real.sqrt (A.D x)) = v x) ∧
    (∀ z ∉ A.e.target, w z = 0) ∧ L v = K w

def Reads (K : LocalKernel O) (m : ℝ) (σ : Base A.i A.k → ℂ) : Prop :=
  ∃ L, A.Pull K L ∧ Section L A.χ A.W (generating A.Q) m σ

def Formula (K : LocalKernel O) (m : ℝ) (a₀ : Z × E N → ℂ) : Prop :=
  (∀ q ∈ criticalSet Γ φ, ∃ p ∈ A.W, A.point p = q) ∧
  (∃ σ, A.Reads K m σ) ∧
  ∀ σ, A.Reads K m σ → ∀ p, ∀ hp : p ∈ A.W,
    σ p = (A.frame p hp).coeff (a₀ (A.point p))
end Branch

set_option maxHeartbeats 800000
variable [Measure.IsAddHaarMeasure (volume : Measure Z)]

/-- Split off a genuine summand agreeing with the input at high frequency
on a conic neighborhood. Allow a smooth cutoff near zero as in C05-01. -/
def LocalPart (O : Opens Z) (Ω Γ : Set (Z × E N)) (φ : Z × E N → ℝ)
    (m : ℝ) (a : Z × E N → ℂ) (K : LocalKernel O) (q : Z × E N)
    (b : Z × E N → ℂ) (L : LocalKernel O) : Prop :=
  Γ ⊆ Ω ∧ q ∈ Γ ∧ phaseRepresentation O Γ φ m b L ∧
  phaseRepresentation O Ω φ m (a - b) (K - L) ∧
  ∃ ρ : Z × E N → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1 ∧ b x = ρ x • a x) ∧
    ∃ G ⊆ Γ, PhaseCone G ∧ q ∈ G ∧ ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ G, R ≤ ‖x.2‖ → ρ x = 1

def Expected.localPrincipal : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
    {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {m : ℝ} {a : Z × E N → ℂ} {K : LocalKernel O},
    phaseRepresentation O Ω φ m a K →
    ∃ a₀, Leading Ω m a a₀ ∧
      (∀ A : Branch O Ω φ, A.Formula K m a₀) ∧
      ∀ q ∈ criticalSet Ω φ, ∀ P ⊆ Ω, PhaseCone P → q ∈ P →
        ∃ Γ ⊆ P, ∃ b L, LocalPart O Ω Γ φ m a K q b L ∧
          ∃ A : Branch O Γ φ, ∃ b₀, Leading Γ m b b₀ ∧ b₀ q = a₀ q ∧
            A.Formula L m b₀

/-- The same localized distribution in two possibly different base
splittings. Compare every pair of readings at a common critical point. -/
def Expected.overlap : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
    {N : ℕ} {O : Opens Z} {Ω Γ : Set (Z × E N)} {φ : Z × E N → ℝ}
    {m : ℝ} {a b : Z × E N → ℂ} {K : LocalKernel O},
    phaseRepresentation O Ω φ m a K → phaseRepresentation O Γ φ m b K →
    ∀ (A : Branch O Ω φ) (B : Branch O Γ φ),
      (∃ σ, A.Reads K m σ) ∧ (∃ τ, B.Reads K m τ) ∧
      ∀ σ τ, A.Reads K m σ → B.Reads K m τ →
      ∀ p, ∀ hp : p ∈ A.W, ∀ s, ∀ hs : s ∈ B.W, A.point p = B.point s →
        change (A.frame p hp) (B.frame s hs) * σ p = τ s

/-- Direct order lowering in the original phase, including exact equality
of distributions. For the converse isolate one sheet to avoid cancellation. -/
def Expected.kernelOrder : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
    {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {m : ℝ} {a a₀ : Z × E N → ℂ} {K : LocalKernel O},
    phaseRepresentation O Ω φ m a K → Leading Ω m a a₀ →
    let vanishes := ∀ q ∈ criticalSet Ω φ, a₀ q = 0
    let lower := ∃ b, phaseRepresentation O Ω φ (m-1) b K
    (vanishes → lower) ∧
    (Set.InjOn (phaseLift φ) (criticalSet Ω φ) → lower → vanishes) ∧
    (∀ A : Branch O Ω φ, ∀ σ, A.Reads K m σ →
      ((∀ p ∈ A.W, σ p = 0) ↔ lower)) ∧
    ∀ P ⊆ Ω, PhaseCone P → (∀ q ∈ criticalSet P φ, a₀ q = 0) →
      ∀ q ∈ criticalSet P φ, ∃ Γ ⊆ P, ∃ b L,
        LocalPart O Ω Γ φ m a K q b L ∧ Nonempty (Branch O Γ φ) ∧
          ∃ c, phaseRepresentation O Γ φ (m-1) c L
end
end JointExpansions.AN19.Principal
