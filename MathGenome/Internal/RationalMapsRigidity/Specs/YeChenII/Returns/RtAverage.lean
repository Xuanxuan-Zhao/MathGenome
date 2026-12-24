import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set Function
open scoped Topology BigOperators ContDiff

noncomputable section

namespace YeChenII.RtAverageSpec

open DiskSpec (S disk)
open LimitSpec (TendstoLocallyUniformlyOn chartInverse chartInverseDomain compDomain)
open RtTranslationsSpec (TwoTranslationLimits TranslationDirectionsIndependent)
open CoefficientSpec (SphereCoefficient)
open RatdefsSpec (Rat ratIterate)

abbrev LatticeIndex := ℤ × ℤ
abbrev Step := Fin 2 × Bool
abbrev Word := List Step

def basisStep (i : Fin 2) : LatticeIndex := if i = 0 then (1, 0) else (0, 1)

def latticeVector (A B : ℂ) (m : LatticeIndex) : ℂ := m.1 • A + m.2 • B

def stepIndex (s : Step) : LatticeIndex :=
  if s.2 then basisStep s.1 else -basisStep s.1

def wordIndex : Word → LatticeIndex
  | [] => 0
  | s :: w => stepIndex s + wordIndex w

/-- The first listed letter is applied first. -/
def wordMap (G : Step → ℂ → ℂ) : Word → ℂ → ℂ
  | [] => id
  | s :: w => wordMap G w ∘ G s

def wordDomain (D : Step → Set ℂ) (G : Step → ℂ → ℂ) : Word → Set ℂ
  | [] => univ
  | s :: w => compDomain (D s) (G s) (wordDomain D G w)

def indexWord (m : LatticeIndex) : Word :=
  List.replicate m.2.natAbs (1, decide (0 ≤ m.2)) ++
    List.replicate m.1.natAbs (0, decide (0 ≤ m.1))

def returnTime (p u : ℕ → ℕ) (i : Fin 2) : ℕ → ℕ := if i = 0 then p else u

def returnMap {d : ℕ} (f : Rat d) (r : ℕ → ℝ) (Y : ℕ → ℂ → S)
    (p u : ℕ → ℕ) (n : ℕ) (i : Fin 2) : ℂ → ℂ :=
  chartInverse (disk 0 (r n)) (Y n) ∘ ratIterate f (returnTime p u i n) ∘ Y n

def returnDomain {d : ℕ} (f : Rat d) (r : ℕ → ℝ) (Y : ℕ → ℂ → S)
    (p u : ℕ → ℕ) (n : ℕ) (i : Fin 2) : Set ℂ :=
  compDomain (disk 0 (r n)) (ratIterate f (returnTime p u i n) ∘ Y n)
    (chartInverseDomain (disk 0 (r n)) (Y n))

/-- Local branches for one sequence, with valid domains for every letter of each
fixed word. Comparing finitely many words is obtained by finite intersection. -/
def TranslationWords {d : ℕ} (l : Filter ℕ) (f : Rat d) (r : ℕ → ℝ)
    (Y : ℕ → ℂ → S) (p u : ℕ → ℕ) (A B : ℂ)
    (D : ℕ → Step → Set ℂ) (G : ℕ → Step → ℂ → ℂ) : Prop :=
  (∀ᶠ n in l, ∀ i : Fin 2,
    D n (i, true) ⊆ returnDomain f r Y p u n i ∧
    EqOn (G n (i, true)) (returnMap f r Y p u n i) (D n (i, true)) ∧
    MapsTo (G n (i, false)) (D n (i, false)) (D n (i, true)) ∧
    LeftInvOn (G n (i, true)) (G n (i, false)) (D n (i, false)) ∧
    InjOn (G n (i, true)) (D n (i, true))) ∧
  (∀ w : Word, ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in l,
    let W := wordMap (G n) w
    Metric.closedBall 0 R ⊆ wordDomain (D n) (G n) w ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ W z ∧
      ‖W z - (z + latticeVector A B (wordIndex w))‖ < ε ∧ ‖deriv W z - 1‖ < ε)) ∧
  (∀ w v : Word, wordIndex w = wordIndex v → ∀ R : ℝ, ∀ᶠ n in l,
    EqOn (wordMap (G n) w) (wordMap (G n) v) (Metric.closedBall 0 R)) ∧
  ∀ (w : Word) (k : ℕ),
    TendstoLocallyUniformlyOn l dist (fun n => wordDomain (D n) (G n) w)
      (fun n => iteratedDeriv k (wordMap (G n) w)) univ
      (iteratedDeriv k (fun z => z + latticeVector A B (wordIndex w)))

def translationWords_type : Prop :=
  ∀ {d : ℕ} {l : Filter ℕ} [l.NeBot], l ≤ atTop →
    ∀ {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ} {r Y p u A B ν},
    TwoTranslationLimits l hd f μ r Y p u A B ν →
    ∃ D G, TranslationWords l f r Y p u A B D G

def cutoffDenominator (s : Finset LatticeIndex) (ρ : ℂ → ℝ)
    (M : LatticeIndex → ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑ m ∈ s, ρ (M m z)

def cutoffAverage (s : Finset LatticeIndex) (ρ : ℂ → ℝ)
    (M : LatticeIndex → ℂ → ℂ) (A B z : ℂ) : ℂ :=
  (cutoffDenominator s ρ M z)⁻¹ •
    ∑ m ∈ s, ρ (M m z) • (M m z - latticeVector A B m)

def equivariantAverage_type : Prop :=
  ∀ {d : ℕ} {l : Filter ℕ} [l.NeBot], l ≤ atTop →
    ∀ {f : Rat d} {r Y p u A B D G},
    TranslationDirectionsIndependent A B →
    TranslationWords l f r Y p u A B D G →
    ∃ (R : ℕ → ℝ) (s : ℕ → Finset LatticeIndex) (ρ : ℂ → ℝ)
      (cover support C lower : ℝ) (Θ : ℕ → ℂ → ℂ),
      Tendsto R l atTop ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧
      (∀ z, ∃ m, ‖z + latticeVector A B m‖ ≤ cover) ∧
      (∀ z, ‖z‖ ≤ cover → 0 < ρ z) ∧
      (∀ z, support < ‖z‖ → ρ z = 0) ∧
      support + 2 * ‖A‖ + 2 * ‖B‖ + 10 < C ∧ 0 < lower ∧
      (∀ᶠ n in l,
        let M := fun m => wordMap (G n) (indexWord m)
        (∀ m, m ∈ s n ↔ ‖latticeVector A B m‖ ≤ R n + C) ∧
        Θ n = cutoffAverage (s n) ρ M A B ∧
        (∀ z ∈ Metric.closedBall 0 (R n), lower ≤ cutoffDenominator (s n) ρ M z) ∧
        ContDiffOn ℝ ∞ (Θ n) (disk 0 (R n)) ∧
        InjOn (Θ n) (disk 0 (R n)) ∧
        IsOpen (Θ n '' disk 0 (R n)) ∧
        ContDiffOn ℝ ∞ (chartInverse (disk 0 (R n)) (Θ n)) (Θ n '' disk 0 (R n)) ∧
        disk 0 (R n / 2) ⊆ Θ n '' disk 0 (R n) ∧
        (∀ i : Fin 2, ∀ z ∈ Metric.closedBall 0 (R n / 2),
          z ∈ D n (i, true) ∧ returnMap f r Y p u n i z ∈ disk 0 (R n) ∧
          Θ n (returnMap f r Y p u n i z) = Θ n z + latticeVector A B (basisStep i))) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ Metric.closedBall 0 (R n),
        ‖Θ n z - z‖ < ε ∧ ‖fderiv ℝ (Θ n) z - ContinuousLinearMap.id ℝ ℂ‖ < ε

end YeChenII.RtAverageSpec
