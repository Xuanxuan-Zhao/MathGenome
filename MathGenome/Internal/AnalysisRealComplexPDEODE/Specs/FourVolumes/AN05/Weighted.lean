import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Boundary
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ComplexConjugate
namespace FourVolumes.AN05

abbrev AntiIndex (n q : ℕ) := {J : Finset (Fin n) // J.card = q}
abbrev AntiFiber (n q : ℕ) := EuclideanSpace ℂ (AntiIndex n q)

variable {n q : ℕ}

def antiBasis (n q : ℕ) := EuclideanSpace.basisFun (AntiIndex n q) ℂ

def weightedMeasure (G : Set (Cn n)) (φ : Cn n → ℝ) : Measure (Cn n) :=
  ((lebesgueVolume n).restrict G).withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))

abbrev WeightedL2 (G : Set (Cn n)) (φ : Cn n → ℝ) (q : ℕ) : Type :=
  Lp (AntiFiber n q) 2 (weightedMeasure G φ)

def weightedInner {G : Set (Cn n)} {φ : Cn n → ℝ} (u v : WeightedL2 G φ q) : ℂ :=
  inner ℂ v u

def weightedD (φ : Cn n → ℝ) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  partialZ j f z - partialZ j (fun x => (φ x : ℂ)) z * f z

def signedCoeff (j : Fin n) (J : AntiIndex n q) : AntiFiber n (q+1) →L[ℂ] ℂ :=
  if h : j ∈ J.val then 0 else
    (-1 : ℂ) ^ (J.val.filter (· < j)).card •
      EuclideanSpace.proj ⟨insert j J.val, by rw [Finset.card_insert_of_notMem h, J.property]⟩

def formalAdjoint (φ : Cn n → ℝ) (v : Cn n → AntiFiber n (q+1))
    (z : Cn n) : AntiFiber n q :=
  WithLp.toLp 2 fun J => -(∑ j, weightedD φ j (fun x => signedCoeff j J (v x)) z)

def adjointBoundary (G : Set (Cn n)) (r : Cn n → ℝ) (v : Cn n → AntiFiber n (q+1)) : Prop :=
  ∀ z ∈ frontier G, ∀ J : AntiIndex n q,
    ∑ j, partialZ j (fun x => (r x : ℂ)) z * signedCoeff j J (v z) = 0

def hessianOperator (q : ℕ) (φ : Cn n → ℝ) (z : Cn n) :
    AntiFiber n (q+1) →L[ℂ] AntiFiber n (q+1) :=
  ∑ J : AntiIndex n q, ∑ j, ∑ k,
    partialZ j (partialZBar k (fun x => (φ x : ℂ))) z •
      (signedCoeff k J).adjoint.comp (signedCoeff j J)


def antiCoord (q : ℕ) (I J : Finset (Fin n)) : AntiFiber n q →L[ℂ] ℂ :=
  if h : I = ∅ ∧ J.card = q then EuclideanSpace.proj ⟨J, h.2⟩ else 0

variable {Ω : Opens (Cn n)} {μ : Measure (Cn n)}

/-- Regular distributions of representatives, using unweighted volume for testing. -/
def RepresentsAnti (Ω : Opens (Cn n)) {μ : Measure (Cn n)} {q : ℕ}
    (u : Lp (AntiFiber n q) 2 μ) (T : DistributionForm Ω) : Prop :=
  ∀ I J, ∃ f : Cn n → ℂ, ∃ hf : LocallyIntegrableOn f Ω (lebesgueVolume n),
    f =ᵐ[μ] (fun x => antiCoord q I J (u x)) ∧
    T I J = regularDistribution Ω f hf

private theorem repZero : RepresentsAnti Ω (μ := μ) (q := q) 0 0 := by
  intro I J
  refine ⟨0, locallyIntegrableOn_zero, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero (AntiFiber n q) 2 (μ)] with x hx
    simp only [hx, Pi.zero_apply, map_zero]
  · ext t
    simp [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
      (show LocallyIntegrableOn (0 : Cn n → ℂ) Ω (lebesgueVolume n) from locallyIntegrableOn_zero)]

private theorem repAdd {u v : Lp (AntiFiber n q) 2 μ} {T U : DistributionForm Ω}
    (hu : RepresentsAnti Ω (μ := μ) (q := q) u T) (hv : RepresentsAnti Ω (μ := μ) (q := q) v U) :
    RepresentsAnti Ω (μ := μ) (q := q) (u + v) (T + U) := by
  intro I J
  obtain ⟨f,hf,ef,tf⟩ := hu I J
  obtain ⟨g,hg,eg,tg⟩ := hv I J
  refine ⟨f+g, hf.add hg, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add u v, ef, eg] with x hx h k
    simp only [hx, h, k, Pi.add_apply, map_add]
  · simp only [Pi.add_apply, tf, tg]
    ext t
    simp only [regularDistribution, add_apply,
      TestFunction.integralAgainstBilinCLM_eq_integral hf,
      TestFunction.integralAgainstBilinCLM_eq_integral hg,
      TestFunction.integralAgainstBilinCLM_eq_integral (hf.add hg), Pi.add_apply, map_add]
    exact (integral_add (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hf)
      (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hg)).symm

private theorem repSmul (c : ℂ) {u : Lp (AntiFiber n q) 2 μ} {T : DistributionForm Ω}
    (hu : RepresentsAnti Ω (μ := μ) (q := q) u T) : RepresentsAnti Ω (μ := μ) (q := q) (c • u) (c • T) := by
  intro I J
  obtain ⟨f,hf,ef,tf⟩ := hu I J
  refine ⟨c • f, hf.smul c, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c u, ef] with x hx h
    simp [hx, h]
  · simp only [Pi.smul_apply, tf]
    ext t
    simp only [regularDistribution, smul_apply,
      TestFunction.integralAgainstBilinCLM_eq_integral hf,
      TestFunction.integralAgainstBilinCLM_eq_integral (hf.smul c), Pi.smul_apply,
      map_smul, integral_smul]

private theorem dzZero (j : Fin n) : distZBar j (0 : ScalarDistribution Ω ℂ) = 0 := by
  ext t
  simp [distZBar, distX, distY, distDeriv]

private theorem dzAdd (j : Fin n) (T U : ScalarDistribution Ω ℂ) :
    distZBar j (T + U) = distZBar j T + distZBar j U := by
  ext t
  simp [distZBar, distX, distY, distDeriv]
  ring

private theorem dzSmul (j : Fin n) (c : ℂ) (T : ScalarDistribution Ω ℂ) :
    distZBar j (c • T) = c • distZBar j T := by
  ext t
  simp [distZBar, distX, distY, distDeriv]
  ring

private theorem dbZero : distDelBar (0 : DistributionForm Ω) = 0 := by
  funext I J
  simp only [distDelBar, formDerivative, Finset.sum_apply, leftWedge, wedgeWith,
    Pi.zero_apply, dzZero, smul_zero, Finset.sum_const_zero]

private theorem dbAdd (T U : DistributionForm Ω) :
    distDelBar (T + U) = distDelBar T + distDelBar U := by
  funext I J
  simp only [distDelBar, formDerivative, Finset.sum_apply, leftWedge, wedgeWith,
    Pi.add_apply, dzAdd, smul_add, Finset.sum_add_distrib]

private theorem dbSmul (c : ℂ) (T : DistributionForm Ω) :
    distDelBar (c • T) = c • distDelBar T := by
  funext I J
  simp only [distDelBar, formDerivative, Finset.sum_apply, leftWedge, wedgeWith,
    Pi.smul_apply, dzSmul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro L _
  rw [smul_comm c, smul_comm c]

def maximalGraph (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    Submodule ℂ (WeightedL2 Ω φ q × WeightedL2 Ω φ (q+1)) where
  carrier := {p | ∃ T, RepresentsAnti Ω p.1 T ∧ RepresentsAnti Ω p.2 (distDelBar T)}
  zero_mem' := ⟨0, repZero, dbZero.symm ▸ repZero⟩
  add_mem' := by
    rintro p r ⟨T,h,k⟩ ⟨U,h',k'⟩
    refine ⟨T+U, repAdd h h', ?_⟩
    rw [dbAdd]
    exact repAdd k k'
  smul_mem' := by
    rintro c p ⟨T,h,k⟩
    refine ⟨c • T, repSmul c h, ?_⟩
    rw [dbSmul]
    exact repSmul c k

def maximalDelBar (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    WeightedL2 Ω φ q →ₗ.[ℂ] WeightedL2 Ω φ (q+1) :=
  if q = n then 0 else (maximalGraph Ω φ q).toLinearPMap

def hilbertDelBarAdjoint (Ω : Opens (Cn n)) (φ : Cn n → ℝ) (q : ℕ) :
    WeightedL2 Ω φ (q+1) →ₗ.[ℂ] WeightedL2 Ω φ q :=
  (maximalDelBar Ω φ q).adjoint

namespace Expected

def AntiIndexType := ℕ → ℕ → Type
def AntiFiberType := ℕ → ℕ → Type
def antiBasisType := (n q : ℕ) → OrthonormalBasis (AntiIndex n q) ℂ (AntiFiber n q)
def weightedMeasureType := {n : ℕ} → Set (Cn n) → (Cn n → ℝ) → Measure (Cn n)
def WeightedL2Type := {n : ℕ} → Set (Cn n) → (Cn n → ℝ) → ℕ → Type
def weightedInnerType := {n q : ℕ} → {G : Set (Cn n)} → {φ : Cn n → ℝ} →
  WeightedL2 G φ q → WeightedL2 G φ q → ℂ
def weightedDType := {n : ℕ} → (Cn n → ℝ) → Fin n → (Cn n → ℂ) → Cn n → ℂ
def signedCoeffType := {n q : ℕ} → Fin n → AntiIndex n q → (AntiFiber n (q+1) →L[ℂ] ℂ)
def formalAdjointType := {n q : ℕ} → (Cn n → ℝ) → (Cn n → AntiFiber n (q+1)) →
  Cn n → AntiFiber n q
def adjointBoundaryType := {n q : ℕ} → Set (Cn n) → (Cn n → ℝ) →
  (Cn n → AntiFiber n (q+1)) → Prop
def hessianOperatorType := {n : ℕ} → (q : ℕ) → (Cn n → ℝ) → Cn n →
  (AntiFiber n (q+1) →L[ℂ] AntiFiber n (q+1))
def antiCoordType := {n : ℕ} → (q : ℕ) → Finset (Fin n) → Finset (Fin n) →
  (AntiFiber n q →L[ℂ] ℂ)
def RepresentsAntiType := {n : ℕ} → (Ω : Opens (Cn n)) → {μ : Measure (Cn n)} → {q : ℕ} →
  Lp (AntiFiber n q) 2 μ → DistributionForm Ω → Prop
def maximalGraphType := {n : ℕ} → (Ω : Opens (Cn n)) → (φ : Cn n → ℝ) → (q : ℕ) →
  Submodule ℂ (WeightedL2 Ω φ q × WeightedL2 Ω φ (q+1))
def maximalDelBarType := {n : ℕ} → (Ω : Opens (Cn n)) → (φ : Cn n → ℝ) → (q : ℕ) →
  (WeightedL2 Ω φ q →ₗ.[ℂ] WeightedL2 Ω φ (q+1))
def hilbertDelBarAdjointType := {n : ℕ} → (Ω : Opens (Cn n)) → (φ : Cn n → ℝ) → (q : ℕ) →
  (WeightedL2 Ω φ (q+1) →ₗ.[ℂ] WeightedL2 Ω φ q)

def hessianPairing : Prop := ∀ {n q : ℕ} (φ : Cn n → ℝ) (z : Cn n)
    (v w : AntiFiber n (q+1)), inner ℂ w (hessianOperator q φ z v) =
  ∑ J : AntiIndex n q, ∑ j, ∑ k,
    partialZ j (partialZBar k (fun x => (φ x : ℂ))) z *
      signedCoeff j J v * conj (signedCoeff k J w)

end Expected
end FourVolumes.AN05
