import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CoefficientMass
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_REGULARIZATION
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C04_LEVI

noncomputable section
open TopologicalSpace Filter
open scoped ContDiff Topology
namespace FourVolumes.AN05
variable {n : ℕ} {Ω V : Opens (Cn n)}

def BoundedPSH (Ω : Opens (Cn n)) (u : Cn n → ℝ) : Prop :=
  IsPlurisubharmonicOn Ω (fun z => ↑(u z)) ∧
    ∀ K, IsCompact K → K ⊆ (Ω : Set _) → ∃ C : ℝ, ∀ z ∈ K, |u z| ≤ C

def testSupport (φ : TestForm Ω) := ⋃ I, ⋃ J, tsupport (φ I J)

def ApproxOn (K : Set (Cn n)) (u : Cn n → ℝ) (g : ℕ → Cn n → ℝ) : Prop :=
  (∀ k, ContDiff ℝ ∞ (g k)) ∧ (∃ C : ℝ, ∀ k z, z ∈ K → |g k z| ≤ C) ∧
  ∀ z ∈ K, Tendsto (fun k => g k z) atTop (𝓝 (u z))

def scaleTest (g : Cn n → ℝ) (hg : ContDiff ℝ ∞ g) (φ : TestForm Ω) : TestForm Ω :=
  fun I J => TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    (show ContDiff ℝ ∞ (fun z => (g z : ℂ)) from Complex.ofRealCLM.contDiff.comp hg) (φ I J)

/-- Coefficient multiplication with its bounded convergence characterization. -/
def PotentialProduct (u : Cn n → ℝ) (T S : Current Ω) : Prop :=
  IsBorelProduct (fun z => ↑(u z)) T S ∧
    ∀ φ : TestForm Ω, ∀ g, ∀ h : ApproxOn (testSupport φ) u g,
      Tendsto (fun k => T (scaleTest (g k) (h.1 k) φ)) atTop (𝓝 (S φ))

def RecursiveProduct (T : Current Ω) : List (Cn n → ℝ) → Current Ω → Prop
  | [], S => S = T
  | u :: us, S => ∃ R M : Current Ω, RecursiveProduct T us R ∧
      PotentialProduct u R M ∧ ∀ φ, S φ = currentDDcAction M φ

def formAt (a : FunctionForm n) (z : Cn n) : CoordForm n ℂ := fun I J => a I J z
def testAt (φ : TestForm Ω) (z : Cn n) : CoordForm n ℂ := fun I J => φ I J z

def hessianForm (u : Cn n → ℝ) : FunctionForm n :=
  fun I J z => (∑ j, ∑ k, (Complex.I * partialZ j
    (partialZBar k (fun w => (u w : ℂ))) z) • formWedge (dz j) (dzBar k)) I J

def Wedges (a : FunctionForm n) (T S : Current Ω) : Prop :=
  ∀ φ : TestForm Ω, ∃ ψ : TestForm Ω,
    (∀ z ∈ Ω, testAt ψ z = formWedge (formAt a z) (testAt φ z)) ∧ S φ = T ψ

def SmoothFactor (Ω : Opens (Cn n)) (a : FunctionForm n) : Prop :=
  SmoothFormOn Ω a ∧ HasBidegree 1 1 a ∧ ∀ z ∈ Ω,
    StronglyPositive 1 (formAt a z) ∧ formAt (formDel a) z = 0 ∧ formAt (formDelBar a) z = 0

def RestrictsCurrent (T : Current Ω) (R : Current V) : Prop :=
  ∀ (φ : TestForm V) (ψ : TestForm Ω), (∀ z, testAt ψ z = testAt φ z) → R φ = T ψ

namespace Expected
def recursiveType := {n : ℕ} → {Ω : Opens (Cn n)} → Current Ω → List (Cn n → ℝ) → Current Ω → Prop

def recursiveExists : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T → ∀ us : List (Cn n → ℝ),
    p + us.length ≤ n → (∀ u ∈ us, BoundedPSH Ω u) →
    (∃! S, RecursiveProduct T us S) ∧ ∀ S, RecursiveProduct T us S →
      PositiveCurrent (p + us.length) S ∧ ClosedCurrent S

def recursiveSmooth : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T → ∀ (u : Cn n → ℝ) (us : List (Cn n → ℝ)),
    p + (u :: us).length ≤ n → (∀ v ∈ u :: us, BoundedPSH Ω v) →
    ContDiffOn ℝ ∞ u Ω → ∀ R S, RecursiveProduct T us R →
    RecursiveProduct T (u :: us) S → Wedges (hessianForm u) R S

def recursiveLocal : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω V : Opens (Cn n)}, V ≤ Ω → ∀ {p : ℕ} {T : Current Ω} {R : Current V},
    PositiveCurrent p T → ClosedCurrent T → PositiveCurrent p R → ClosedCurrent R →
    RestrictsCurrent T R → ∀ us vs : List (Cn n → ℝ),
    p + us.length ≤ n → (∀ u ∈ us, BoundedPSH Ω u) → (∀ v ∈ vs, BoundedPSH V v) →
    List.Forall₂ (fun u v => Set.EqOn u v V) us vs →
    ∀ S Q, RecursiveProduct T us S → RecursiveProduct R vs Q → RestrictsCurrent S Q

def recursiveCommute : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T → ∀ us : List (Cn n → ℝ),
    p + 1 + us.length ≤ n → (∀ u ∈ us, BoundedPSH Ω u) →
    ∀ a, SmoothFactor Ω a → ∃ R, Wedges a T R ∧ PositiveCurrent (p+1) R ∧ ClosedCurrent R ∧
      ∀ S Q, RecursiveProduct T us S → RecursiveProduct R us Q → Wedges a S Q
end Expected
end FourVolumes.AN05
