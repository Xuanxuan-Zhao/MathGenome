import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Forms

noncomputable section
open TopologicalSpace
open scoped ComplexConjugate ContDiff
namespace FourVolumes.AN05.FormCalculus
variable {n : ℕ}

def barForm (a : CoordForm n ℂ) : CoordForm n ℂ :=
  fun I J => (-1 : ℂ) ^ (I.card * J.card) * conj (a J I)

def barCovector (u : Cn n) : CoordForm n ℂ := ∑ j, u j • dzBar j

def dualInterior {E : Type} [AddCommGroup E] [Module ℂ E]
    (u : Cn n) (a : CoordForm n E) : CoordForm n E :=
  ∑ j, conj (u j) • signedZBar j a

def agreesOn (U : Set (Cn n)) (a b : FunctionForm n) : Prop :=
  ∀ I J, Set.EqOn (a I J) (b I J) U

def gradedRule (U : Set (Cn n)) (D : FunctionForm n → FunctionForm n) : Prop :=
  ∀ (a b : FunctionForm n) (p q : ℕ), SmoothFormOn U a → SmoothFormOn U b →
    HasBidegree p q a → agreesOn U (D (formWedge a b))
      (formWedge (D a) b + (-1 : ℂ) ^ (p + q) • formWedge a (D b))

def distRule (U : Opens (Cn n))
    (M : (Cn n → ℂ) → ScalarDistribution U ℂ → ScalarDistribution U ℂ)
    (D : FunctionForm n → FunctionForm n) (D' : DistributionForm U → DistributionForm U) : Prop :=
  ∀ (a : FunctionForm n) (b : DistributionForm U) (p q : ℕ), SmoothFormOn U a →
    HasBidegree p q a → D' (wedgeWith M a b) =
      wedgeWith M (D a) b + (-1 : ℂ) ^ (p + q) • wedgeWith M a (D' b)

namespace Expected

def decomposition : Prop :=
  ∀ {n : ℕ} (a : CoordForm n ℂ), a = ∑ I, ∑ J, a I J • basisForm I J

def conjugation : Prop :=
  ∀ {n : ℕ} (a b : CoordForm n ℂ),
    barForm (barForm a) = a ∧ barForm (formWedge a b) = formWedge (barForm a) (barForm b) ∧
    ∀ j : Fin n, barForm (dz j) = dzBar j ∧ barForm (dzBar j) = dz j

def anticommutator : Prop :=
  ∀ {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] (u : Cn n) (a : CoordForm n E),
    dualInterior u (leftWedge (barCovector u) a) +
      leftWedge (barCovector u) (dualInterior u a) =
        (∑ j, conj (u j) * u j) • a

def smoothIdentities : Prop :=
  ∀ {n : ℕ} (U : Opens (Cn n)) (a : FunctionForm n), SmoothFormOn U a →
    formD a = formDel a + formDelBar a ∧
    agreesOn U (formD (formD a)) 0 ∧ agreesOn U (formDel (formDel a)) 0 ∧
    agreesOn U (formDelBar (formDelBar a)) 0 ∧ agreesOn U (formDc (formDc a)) 0 ∧
    agreesOn U (formD (formDc a)) (Complex.I • formDel (formDelBar a)) ∧
    agreesOn U (formDc (formD a)) (-(formD (formDc a)))

def products : Prop :=
  ∀ {n : ℕ} (U : Opens (Cn n)), gradedRule (n := n) U formD ∧ gradedRule (n := n) U formDel ∧
    gradedRule (n := n) U formDelBar ∧ gradedRule (n := n) U formDc

def distributionIdentities : Prop :=
  ∀ {n : ℕ} {U : Opens (Cn n)} (a : DistributionForm U),
    distD a = distDel a + distDelBar a ∧
    distD (distD a) = 0 ∧ distDel (distDel a) = 0 ∧
    distDelBar (distDelBar a) = 0 ∧ distDc (distDc a) = 0 ∧
    distD (distDc a) = Complex.I • distDel (distDelBar a) ∧
    distDc (distD a) = -(distD (distDc a))

def distributionProducts : Prop :=
  ∀ {n : ℕ} (U : Opens (Cn n)),
    ∃ P : (Cn n → ℂ) → SmoothTest U ℂ →L[ℂ] SmoothTest U ℂ,
      (∀ f, ContDiffOn ℝ ∞ f U → ∀ φ x, P f φ x = f x * φ x) ∧
      let M := fun f (T : ScalarDistribution U ℂ) => T.comp (P f)
      distRule U M formD distD ∧ distRule U M formDel distDel ∧
      distRule U M formDelBar distDelBar ∧ distRule U M formDc distDc

end Expected
end FourVolumes.AN05.FormCalculus
