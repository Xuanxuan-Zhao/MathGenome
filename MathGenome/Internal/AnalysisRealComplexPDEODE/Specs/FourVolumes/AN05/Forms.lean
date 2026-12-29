import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Distributions
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open TopologicalSpace
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05

/- Coefficients in the increasing dz_I ∧ dbarz_J basis, across all degrees.
   The two sets can intersect. Within each block a repeated factor gives zero. -/

abbrev CoordForm : ℕ → Type → Type :=
  fun n E => Finset (Fin n) → Finset (Fin n) → E

abbrev FunctionForm : ℕ → Type :=
  fun n => CoordForm n (Cn n → ℂ)

abbrev TestForm : {n : ℕ} → Opens (Cn n) → Type :=
  fun {n} Ω => CoordForm n (SmoothTest Ω ℂ)

abbrev DistributionForm : {n : ℕ} → Opens (Cn n) → Type :=
  fun {n} Ω => CoordForm n (ScalarDistribution Ω ℂ)

def HasBidegree : {n : ℕ} → {E : Type} → [Zero E] → ℕ → ℕ → CoordForm n E → Prop :=
  fun p q α => ∀ I J, α I J ≠ 0 → I.card = p ∧ J.card = q

def SmoothFormOn : {n : ℕ} → Set (Cn n) → FunctionForm n → Prop :=
  fun U α => ∀ I J, ContDiffOn ℝ ∞ (α I J) U

def basisForm : {n : ℕ} → Finset (Fin n) → Finset (Fin n) → CoordForm n ℂ :=
  fun I J K L => if K = I ∧ L = J then 1 else 0

def dz : {n : ℕ} → Fin n → CoordForm n ℂ :=
  fun j => basisForm {j} ∅

def dzBar : {n : ℕ} → Fin n → CoordForm n ℂ :=
  fun j => basisForm ∅ {j}

def dx : {n : ℕ} → Fin n → CoordForm n ℂ :=
  fun j => (2 : ℂ)⁻¹ • (dz j + dzBar j)

def dy : {n : ℕ} → Fin n → CoordForm n ℂ :=
  fun j => (2 * Complex.I)⁻¹ • (dz j - dzBar j)

def formInversions : {n : ℕ} → Finset (Fin n) → Finset (Fin n) → ℕ :=
  fun I K => ∑ i ∈ I, (K.filter fun k => k < i).card

def wedgeWith : {n : ℕ} → {E : Type} → {B D : Type} → [AddCommGroup D] → [Module ℂ D] →
    (E → B → D) → CoordForm n E → CoordForm n B → CoordForm n D :=
  fun μ α η S T =>
    ∑ I ∈ S.powerset, ∑ J ∈ T.powerset,
      (-1 : ℂ) ^ (formInversions I (S \ I) + J.card * (S \ I).card +
        formInversions J (T \ J)) • μ (α I J) (η (S \ I) (T \ J))

def formWedge : {n : ℕ} → {E : Type} → [Ring E] → [Algebra ℂ E] → CoordForm n E → CoordForm n E → CoordForm n E :=
  wedgeWith (· * ·)

def leftWedge : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → CoordForm n ℂ → CoordForm n E → CoordForm n E :=
  wedgeWith (· • ·)

def signedZ : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Fin n → CoordForm n E → CoordForm n E :=
  fun j α I J => if j ∈ I then 0 else
    (-1 : ℂ) ^ ((I.filter fun k => k < j).card) • α (insert j I) J

def signedZBar : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Fin n → CoordForm n E → CoordForm n E :=
  fun j α I J => if j ∈ J then 0 else
    (-1 : ℂ) ^ (I.card + (J.filter fun k => k < j).card) • α I (insert j J)

def formContract : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Cn n → CoordForm n E → CoordForm n E :=
  fun v α => ∑ j, (v j • signedZ j α + conj (v j) • signedZBar j α)

def complexContract : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Cn n → Cn n → CoordForm n E → CoordForm n E :=
  fun v w α => formContract v α + Complex.I • formContract w α

/- Evaluation on real vectors. The rows are dz_i(v) and dbarz_j(v).
   Only the component of degree k contributes. -/

def evalForm : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → {k : ℕ} → CoordForm n E → (Fin k → Cn n) → E :=
  fun {n} {_} _ _ {k} α v =>
    ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      if h : I.card + J.card = k then
        (Matrix.of fun (r c : Fin k) =>
          Fin.append (fun i => v c (I.orderEmbOfFin rfl i))
            (fun j => conj (v c (J.orderEmbOfFin rfl j))) (Fin.cast h.symm r)).det • α I J
      else 0

def euclideanFrame : (n : ℕ) → Fin (n * 2) → Cn n :=
  fun _ i => let u := finProdFinEquiv.symm i
    Pi.single u.1 (if u.2 = 0 then 1 else Complex.I)

def topEvaluation : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → CoordForm n E → E :=
  fun {n} {_} _ _ α => evalForm α (euclideanFrame n)

def volumeForm : (n : ℕ) → CoordForm n ℂ :=
  fun n => ((Complex.I / 2) ^ n * (-1 : ℂ) ^ (n.choose 2)) • basisForm .univ .univ

def formDerivative : {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → (Fin n → CoordForm n ℂ) → (Fin n → E → E) → CoordForm n E → CoordForm n E :=
  fun θ D α => ∑ j, leftWedge (θ j) (fun I J => D j (α I J))

def testX : {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ :=
  fun j f => TestFunction.lineDerivCLM ℂ (Pi.single j 1) f

def testY : {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ :=
  fun j f => TestFunction.lineDerivCLM ℂ (Pi.single j Complex.I) f

def testZ : {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ :=
  fun j f => (2 : ℂ)⁻¹ • (testX j f - Complex.I • testY j f)

def testZBar : {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ :=
  fun j f => (2 : ℂ)⁻¹ • (testX j f + Complex.I • testY j f)

def formD : {n : ℕ} → FunctionForm n → FunctionForm n :=
  fun α => formDerivative dx partialX α + formDerivative dy partialY α

def formDel : {n : ℕ} → FunctionForm n → FunctionForm n :=
  fun α => formDerivative dz partialZ α

def formDelBar : {n : ℕ} → FunctionForm n → FunctionForm n :=
  fun α => formDerivative dzBar partialZBar α

def formDc : {n : ℕ} → FunctionForm n → FunctionForm n :=
  fun α => (Complex.I / 2) • (formDelBar α - formDel α)

def testD : {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω :=
  fun α => formDerivative dx testX α + formDerivative dy testY α

def testDel : {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω :=
  fun α => formDerivative dz testZ α

def testDelBar : {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω :=
  fun α => formDerivative dzBar testZBar α

def testDc : {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω :=
  fun α => (Complex.I / 2) • (testDelBar α - testDel α)

def distD : {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω :=
  fun α => formDerivative dx distX α + formDerivative dy distY α

def distDel : {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω :=
  fun α => formDerivative dz distZ α

def distDelBar : {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω :=
  fun α => formDerivative dzBar distZBar α

def distDc : {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω :=
  fun α => (Complex.I / 2) • (distDelBar α - distDel α)

namespace Expected

def CoordFormType := ℕ → Type → Type

def FunctionFormType := ℕ → Type

def TestFormType := {n : ℕ} → Opens (Cn n) → Type

def DistributionFormType := {n : ℕ} → Opens (Cn n) → Type

def HasBidegreeType := {n : ℕ} → {E : Type} → [Zero E] → ℕ → ℕ → CoordForm n E → Prop

def SmoothFormOnType := {n : ℕ} → Set (Cn n) → FunctionForm n → Prop

def basisFormType := {n : ℕ} → Finset (Fin n) → Finset (Fin n) → CoordForm n ℂ

def dzType := {n : ℕ} → Fin n → CoordForm n ℂ

def dzBarType := {n : ℕ} → Fin n → CoordForm n ℂ

def dxType := {n : ℕ} → Fin n → CoordForm n ℂ

def dyType := {n : ℕ} → Fin n → CoordForm n ℂ

def formInversionsType := {n : ℕ} → Finset (Fin n) → Finset (Fin n) → ℕ

def wedgeWithType := {n : ℕ} → {E : Type} → {B D : Type} → [AddCommGroup D] → [Module ℂ D] →
    (E → B → D) → CoordForm n E → CoordForm n B → CoordForm n D

def formWedgeType := {n : ℕ} → {E : Type} → [Ring E] → [Algebra ℂ E] → CoordForm n E → CoordForm n E → CoordForm n E

def leftWedgeType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → CoordForm n ℂ → CoordForm n E → CoordForm n E

def signedZType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Fin n → CoordForm n E → CoordForm n E

def signedZBarType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Fin n → CoordForm n E → CoordForm n E

def formContractType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Cn n → CoordForm n E → CoordForm n E

def complexContractType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → Cn n → Cn n → CoordForm n E → CoordForm n E

def evalFormType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → {k : ℕ} → CoordForm n E → (Fin k → Cn n) → E

def euclideanFrameType := (n : ℕ) → Fin (n * 2) → Cn n

def topEvaluationType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → CoordForm n E → E

def volumeFormType := (n : ℕ) → CoordForm n ℂ

def formDerivativeType := {n : ℕ} → {E : Type} → [AddCommGroup E] → [Module ℂ E] → (Fin n → CoordForm n ℂ) → (Fin n → E → E) → CoordForm n E → CoordForm n E

def testXType := {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ

def testYType := {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ

def testZType := {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ

def testZBarType := {n : ℕ} → {Ω : Opens (Cn n)} → Fin n → SmoothTest Ω ℂ → SmoothTest Ω ℂ

def formDType := {n : ℕ} → FunctionForm n → FunctionForm n

def formDelType := {n : ℕ} → FunctionForm n → FunctionForm n

def formDelBarType := {n : ℕ} → FunctionForm n → FunctionForm n

def formDcType := {n : ℕ} → FunctionForm n → FunctionForm n

def testDType := {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω

def testDelType := {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω

def testDelBarType := {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω

def testDcType := {n : ℕ} → {Ω : Opens (Cn n)} → TestForm Ω → TestForm Ω

def distDType := {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω

def distDelType := {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω

def distDelBarType := {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω

def distDcType := {n : ℕ} → {Ω : Opens (Cn n)} → DistributionForm Ω → DistributionForm Ω

end Expected
end FourVolumes.AN05
