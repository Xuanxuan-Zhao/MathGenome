import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.NormalQuadratic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SymbolStationary
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_02
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Real
namespace JointExpansions.AN19.Reduction
open Mixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

def order (μ : ℝ) (N k e : ℕ) := μ + ((N : ℝ) - k + e) / 2

def Expected.factors : Prop :=
  ∀ (d N k e : ℕ), e ≤ N → ∀ (μ R : ℝ), 0 < R →
    let n := N + k - e
    R ^ N * R ^ μ * R ^ (-(n : ℝ) / 2) = R ^ order μ N k e ∧
    phaseFactor d N * (↑((2 * π : ℝ) ^ ((n : ℝ) / 2)) : ℂ) *
      (↑((2 * π : ℝ) ^ k) : ℂ)⁻¹ =
      phaseFactor d k * (↑((2 * π : ℝ) ^ (-(e : ℝ) / 2)) : ℂ)

variable {d N : ℕ} {I J : Submodule ℝ (E d)}

def scale (p : Coord I J) (r : ℝ) : Coord I J := (p.1,r • p.2)

def rays (W : Set (Coord I J)) := {x | ∃ p ∈ W, ∃ r : ℝ, 0 < r ∧ x = scale p r}

/-- Differentiation in the full rescaled frequency variable (on an open
annulus) includes radial as well as angular derivatives. -/
def Expansion (W : Set (Coord I J)) (m : ℝ) (b : Coord I J → ℂ)
    (h : ℕ → Coord I J → ℂ) : Prop :=
  ContDiffOn ℝ ∞ b (rays W) ∧
  (∀ j, ContDiffOn ℝ ∞ (h j) (rays W) ∧ ∀ p ∈ rays W, ∀ r : ℝ, 0 < r →
    h j (scale p r) = (r ^ (m - j) : ℝ) • h j p) ∧
  ∀ K ⊆ W, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
    Localization.jetNorm j (fun x => b (scale x R) -
      ∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • h i x) p ≤ C * R ^ (m - l)

/-- A graph over e linear coordinates. The density D is the Jacobian
of T and hence also of (t,w) ↦ T(t,f(t)+w). -/
structure Piece (J : Submodule ℝ (E d)) (N e n : ℕ) where
  T : (E e × E n) ≃L[ℝ] (J × E N)
  D : ℝ
  U : Set (E e)
  f : E e → E n
  weight : E e → ℝ

namespace Piece
variable {e n : ℕ} (P : Piece J N e n)
def center (t : E e) := P.T (t,P.f t)
def H (φ : E d × E N → ℝ) (p : Coord I J) (t : E e) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => AN15.hess (fun w : E n => Normal.phase φ p (P.T (t,P.f t + w))) 0
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def Valid (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (p : Coord I J) (q : Cot (E d)) : Prop :=
  0 < P.D ∧ Measure.map P.T (volume : Measure (E e × E n)) =
    ENNReal.ofReal P.D⁻¹ • (volume : Measure (J × E N)) ∧
  IsOpen P.U ∧ ContDiffOn ℝ ∞ P.f P.U ∧
  ContDiff ℝ ∞ P.weight ∧ HasCompactSupport P.weight ∧ tsupport P.weight ⊆ P.U ∧
  (∀ t, 0 ≤ P.weight t) ∧
  ∀ t ∈ P.U, Normal.point p (P.center t) ∈ stationaryFiber Ω φ q ∧
    (P.H φ p t).det ≠ 0

def contribution (φ : E d × E N → ℝ) (a₀ : E d × E N → ℂ) (p : Coord I J) :=
  ∫ t in P.U, a₀ (Normal.point p (P.center t)) *
    Complex.exp (Complex.I * π * ↑(AN15.hessianSignature (P.H φ p t)) / 4) *
    ↑(P.weight t * P.D / Real.sqrt |(P.H φ p t).det|)

open Classical in
def share (y : J × E N) :=
  let t := (P.T.symm y).1
  if P.center t = y then P.weight t else 0
end Piece

def Leading (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (e : ℕ)
    (a₀ : E d × E N → ℂ) (p : Coord I J) (q : Cot (E d)) (v : ℂ) : Prop :=
  ∃ l : ℕ, ∃ P : Fin l → Piece J N e (N + finrank ℝ J - e),
    (∀ i, (P i).Valid Ω φ p q) ∧
    (∀ y : J × E N, Normal.point p y ∈ stationaryFiber Ω φ q ∩ tsupport a₀ →
      ∑ i, (P i).share y = 1) ∧
    v = (↑((2 * π : ℝ) ^ (-(e : ℝ) / 2)) : ℂ) * ∑ i, (P i).contribution φ a₀ p

/-- Inversion after any compact frequency localization inside the mixed cone.
The left side convolves the original cutoff kernel with the inverse
transform of the window before passing to the oscillatory limit. -/
def Inversion (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (W : Set (Coord I J)) (S : Coord I J → ℝ) (b : Coord I J → ℂ) : Prop :=
  ∀ χ, FrequencyCutoff (n := N) χ → ∀ x : I,
    let η := InnerProductSpace.toDual ℝ J
    let F := fun ε (v : J) => ∫ y : J, Complex.exp (-Complex.I * η v y) *
      phaseCutoffKernel φ a χ ε ((x : E d) + (y : E d))
    (∀ v, (x,η v) ∈ rays W → Tendsto (fun ε => F ε v) (𝓝[>] 0)
      (𝓝 (↑((2 * π : ℝ) ^ finrank ℝ J) * phaseFactor d (finrank ℝ J) *
        Complex.exp (Complex.I * S (x,η v)) * b (x,η v)))) ∧
    ∀ ψ : J → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ v ∈ tsupport ψ, (x,η v) ∈ rays W) → ∀ z : J,
      Tendsto (fun ε => ∫ y : J, phaseCutoffKernel φ a χ ε ((x : E d) + (y : E d)) *
        ((↑((2 * π : ℝ) ^ finrank ℝ J) : ℂ)⁻¹ *
          ∫ v : J, Complex.exp (Complex.I * η v (z-y)) * ψ v)) (𝓝[>] 0)
        (𝓝 (phaseFactor d (finrank ℝ J) * ∫ v : J,
          Complex.exp (Complex.I * ((η v z : ℂ) + ↑(S (x,η v)))) * b (x,η v) * ψ v))

def Expected.geometry : Prop :=
  ∀ {d N e : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {Λ : Set (Cot (E d))}, Ω ⊆ (U : Set (E d)) ×ˢ Set.univ →
    IsCleanPhase Ω φ e Λ → ∀ q ∈ Λ,
    ∃ (I J : Submodule ℝ (E d)) (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
      (g : Coord I J → Cot (E d)) (W : Set (Coord I J)) (V : Set (Cot (E d))),
    let m := project I J A
    ∃ S : Coord I J → ℝ,
    IsCompl I J ∧ (∀ z, (A z : E d) + (B z : E d) = z) ∧
    IsOpen W ∧ m q ∈ W ∧ IsOpen V ∧ q ∈ V ∧
    Set.EqOn S (generating I J B g) W ∧
    ContDiffOn ℝ ∞ g W ∧ ContDiffOn ℝ ∞ S (rays W) ∧
    (∀ y ∈ V ∩ Λ, m y ∈ W ∧ g (m y) = y) ∧
    (∀ p ∈ W, g p ∈ V ∩ Λ ∧ m (g p) = p ∧ p.2 ≠ 0 ∧
      (∀ r : ℝ, 0 < r → S (scale p r) = r * S p) ∧
      (∀ v : Coord I J, fderiv ℝ S p v = (g p).2 v.1 - v.2 (B (g p).1)) ∧
      ∀ u ∈ stationaryFiber Ω φ (g p), Normal.Chart Ω φ e g (generating I J B g) p (B u.1,u.2)) 
def TopTerm (U : Opens (E d)) (μ : ℝ) (a a₀ : E d × E N → ℂ) : Prop :=
  ∀ z ∈ (U : Set (E d)), ∀ t : E N, t ≠ 0 →
    Tendsto (fun R : ℝ => (R ^ (-μ) : ℝ) • a (z,R • t)) atTop (𝓝 (a₀ (z,t)))

def Expected.topTerm : Prop :=
  ∀ {d N : ℕ} {U : Opens (E d)} {μ : ℝ} {a : E d × E N → ℂ},
    classicalPhaseAmplitude U μ a → ∃ a₀, TopTerm U μ a a₀

def Expected.reduction : Prop :=
  ∀ {d N e : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {Λ : Set (Cot (E d))}, Ω ⊆ (U : Set (E d)) ×ˢ Set.univ →
    IsCleanPhase Ω φ e Λ → ∀ q ∈ Λ,
    ∃ (I J : Submodule ℝ (E d)) (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
      (g : Coord I J → Cot (E d)) (W : Set (Coord I J)) (V : Set (Cot (E d))),
    let m := project I J A
    ∃ S : Coord I J → ℝ,
    IsCompl I J ∧ (∀ z, (A z : E d) + (B z : E d) = z) ∧
    IsOpen W ∧ m q ∈ W ∧ IsOpen V ∧ q ∈ V ∧
    Set.EqOn S (generating I J B g) W ∧
    ContDiffOn ℝ ∞ g W ∧ ContDiffOn ℝ ∞ S (rays W) ∧
    (∀ y ∈ V ∩ Λ, m y ∈ W ∧ g (m y) = y) ∧
    (∀ p ∈ W, g p ∈ V ∩ Λ ∧ m (g p) = p ∧ p.2 ≠ 0 ∧
      (∀ r : ℝ, 0 < r → S (scale p r) = r * S p) ∧
      (∀ v : Coord I J, fderiv ℝ S p v = (g p).2 v.1 - v.2 (B (g p).1)) ∧
      ∀ u ∈ stationaryFiber Ω φ (g p), Normal.Chart Ω φ e g (generating I J B g) p (B u.1,u.2)) ∧
    ∃ V₀ : Set (Cot (E d)), IsOpen V₀ ∧ q ∈ V₀ ∧ closure V₀ ⊆ V ∧ IsCompact (closure V₀) ∧
    ∀ (μ : ℝ) (a : E d × E N → ℂ), localizedCleanPhase U Ω φ e Λ μ a →
      (∀ u ∈ criticalSet Ω φ ∩ tsupport a, ∃ r : ℝ, 0 < r ∧
        ((phaseLift φ u).1,r • (phaseLift φ u).2) ∈ V₀) →
      ∃ (b : Coord I J → ℂ) (h : ℕ → Coord I J → ℂ),
        Expansion W (order μ N (finrank ℝ J) e) b h ∧
        Inversion φ a W S b ∧
        ∀ a₀ : E d × E N → ℂ,
          TopTerm U μ a a₀ →
          ∀ p ∈ W, Leading Ω φ e a₀ p (g p) (h 0 p)
end JointExpansions.AN19.Reduction
