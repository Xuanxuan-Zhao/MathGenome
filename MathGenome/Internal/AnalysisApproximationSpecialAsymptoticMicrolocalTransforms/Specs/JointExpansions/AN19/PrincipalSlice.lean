import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_04

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
def cutoffWave (φ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (ρ : E N → ℂ) (ε : ℝ) (z : Base i k) :=
  phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a ρ ε z * χ z

def partialCut (φ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (ρ : E N → ℂ) (η : E k) (ε : ℝ) (x : E i) :=
  ∫ y : E k, cutoffWave φ a χ ρ ε (x,y) * Complex.exp (-Complex.I * (inner ℝ y η : ℂ))

def dyadic (n : ℕ) := ((2:ℝ)^n)⁻¹

def sumSlices (g : ℕ → E i → ℂ) (x : E i) :=
  (∑' n, (g (n+1) x - g n x)) + g 0 x

def raw (φ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (ρ : E N → ℂ) (η : E k) (n : ℕ) :=
  partialCut φ a χ ρ η (dyadic n)

def amplitude (φ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (ρ : E N → ℂ) (S : Base i k → ℝ) (p : Base i k) :=
  sumSlices (raw φ a χ ρ p.2) p.1 /
    (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k * Complex.exp (Complex.I * S p))

def slicePoint (x : E i) (u : E k × E N) : Space i k N := ((x,u.1),u.2)

def direction : E k × E N →L[ℝ] Space i k N :=
  ((ContinuousLinearMap.inr ℝ (E i) (E k)).comp (ContinuousLinearMap.fst ℝ (E k) (E N))).prod
    (ContinuousLinearMap.snd ℝ (E k) (E N))

def slicePhase (φ : Space i k N → ℝ) (p : Base i k) (u : E k × E N) :=
  φ (slicePoint p.1 u) - inner ℝ u.1 p.2

def center (Q : Base i k → Space i k N) (p : Base i k) := ((Q p).1.2,(Q p).2)

open Mixed.Localization
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
def errorTerm (F : ℝ → X → ℂ) (s : ℝ) (c : ℕ → X → ℂ) (l : ℕ) (R : ℝ) (x : X) :=
  F R x - ∑ j ∈ Finset.range l, (R ^ (s - j) : ℝ) • c j x

def JetBound (V : Set X) (F : ℝ → X → ℂ) (s : ℝ) (j : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x ∈ V, jetNorm j (F R) x ≤ C * R ^ s

def PatchExpansion (V : Set X) (F : ℝ → X → ℂ) (s : ℝ) (c : ℕ → X → ℂ) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (c j) V) ∧
  ∀ l j : ℕ, JetBound V (errorTerm F s c l) (s-l) j


def Admissible (Ω : Set (Space i k N)) (W : Set (Base i k))
    (β : Base i k × (E k × E N) → ℂ) : Prop :=
  ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
    tsupport β ⊆ {z | z.1 ∈ W ∧ slicePoint z.1.1 z.2 ∈ Ω}

def near (φ : Space i k N → ℝ) (a : Space i k N → ℂ) (χ : TestFunction U ℂ ⊤)
    (Q : Base i k → Space i k N) (β : Base i k × (E k × E N) → ℂ)
    (R : ℝ) (p : Base i k) : ℂ :=
  phaseFactor (i+k) N * ↑(R ^ N) / (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k) *
    ∫ u : E k × E N, Complex.exp (Complex.I * (R : ℂ) *
        ↑(slicePhase φ p u - generating Q p)) * β (p,u) * χ (slicePoint p.1 u).1 *
      a ((slicePoint p.1 u).1,R • u.2) ∂volume.prod volume

namespace SliceExpected

def scale : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → NondegeneratePhase Ω φ → ∀
    {p} (hp : p ∈ W) {r : ℝ} (hr : 0 < r),
    Q (dilate p r) = ((Q p).1, r • (Q p).2) ∧
    generating Q (dilate p r) = r * generating Q p

def stationary : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → NondegeneratePhase Ω φ → ∀
    {p : Base i k} {u : E k × E N} (hu : slicePoint p.1 u ∈ Ω),
    fderiv ℝ (slicePhase φ p) u = 0 ↔ p ∈ W ∧ Q p = slicePoint p.1 u

def value : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → NondegeneratePhase Ω φ → ∀
    {p} (hp : p ∈ W),
    slicePhase φ p ((Q p).1.2,(Q p).2) = generating Q p

def separation : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → NondegeneratePhase Ω φ → ∀
    {L : Set (Space i k N)} (hk : IsCompact L) (hs : L ⊆ Ω),
    ∃ c : ℝ, 0 < c ∧ ∀ x : E i, ∀ u : E k × E N, slicePoint x u ∈ L →
      c ≤ ‖fderiv ℝ (φ ∘ slicePoint x) u‖

def chartReduction : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → phaseRepresentation U Ω φ m a K → ∀
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ),
    Reduced K χ W (generating Q) (amplitude φ a χ ρ (generating Q))

def normalizedLimit : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → phaseRepresentation U Ω φ m a K →
    ∀ {ρ : E N → ℂ}, FrequencyCutoff ρ → ∀ p ∈ W,
      Tendsto (fun n => partialCut φ a χ ρ p.2 (dyadic n) p.1 /
        (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k * Complex.exp (Complex.I * generating Q p)))
        atTop (𝓝 (amplitude φ a χ ρ (generating Q) p))

def nearSmooth : Prop :=
  ∀ {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
    {W : Set (Base i k)} {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N},
    Chart Ω φ χ W Q → phaseRepresentation U Ω φ m a K →
    ∀ {β : Base i k × (E k × E N) → ℂ}, Admissible Ω W β →
    ∀ {R : ℝ}, 1 ≤ R → ContDiffOn ℝ ∞ (near φ a χ Q β R) W
end SliceExpected
end JointExpansions.AN19.Principal
