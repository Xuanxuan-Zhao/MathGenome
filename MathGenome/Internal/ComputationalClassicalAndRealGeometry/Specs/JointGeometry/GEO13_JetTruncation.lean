import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Ideal.Quotient.Basic

namespace JointGeometry.RealJets

noncomputable section

variable {n r m k : ℕ}

/-- The specified list of defining equations. -/
abbrev Presentation (n r : ℕ) := Fin r → MvPolynomial (Fin n) ℝ

/-- The entry `(j,i)` is the coefficient of degree `j+1` in coordinate `i`. -/
abbrev JetData (n m : ℕ) := Fin m × Fin n → ℝ

/-- Form the series with the given base point and finite positive-degree coefficients. -/
def coordinateSeries {A : Type*} [Semiring A] (a : Fin n → A)
    (b : Fin m × Fin n → A) (i : Fin n) : PowerSeries A :=
  PowerSeries.mk fun
    | 0 => a i
    | j + 1 => if h : j < m then b (⟨j, h⟩, i) else 0

/-- Substitute real formal series in a real polynomial. -/
def substitute (γ : Fin n → PowerSeries ℝ) :
    MvPolynomial (Fin n) ℝ →+* PowerSeries ℝ :=
  MvPolynomial.eval₂Hom PowerSeries.C γ

/-- Formal arcs in the given presentation based at `a`. -/
def formalArcs (F : Presentation n r) (a : Fin n → ℝ) : Set (Fin n → PowerSeries ℝ) :=
  {γ | (∀ i, PowerSeries.coeff 0 (γ i) = a i) ∧ ∀ s, substitute γ (F s) = 0}

/-- Coefficient of the polynomial evaluated at the finite coordinate series. -/
def jetCoeff (a : Fin n → ℝ) (b : JetData n m) (G : MvPolynomial (Fin n) ℝ)
    (q : ℕ) : ℝ :=
  PowerSeries.coeff q (substitute (coordinateSeries a b) G)

/-- The universal coefficient polynomial in the positive-degree jet coordinates. -/
def jetPolynomial (a : Fin n → ℝ) (m : ℕ) (G : MvPolynomial (Fin n) ℝ)
    (q : ℕ) : MvPolynomial (Fin m × Fin n) ℝ :=
  PowerSeries.coeff q (MvPolynomial.eval₂
    (PowerSeries.C.comp MvPolynomial.C)
    (coordinateSeries (fun i => MvPolynomial.C (a i)) MvPolynomial.X) G)

/-- The order-`m` solutions of the chosen polynomial presentation based at `a`. -/
def jets (F : Presentation n r) (a : Fin n → ℝ) (m : ℕ) : Set (JetData n m) :=
  {b | ∀ s (q : Fin (m + 1)), jetCoeff a b (F s) q = 0}

/-- The quotient by `t^(m+1)` in which the jet equations hold. -/
def jetIdeal (m : ℕ) : Ideal (PowerSeries ℝ) :=
  Ideal.span { (PowerSeries.X : PowerSeries ℝ) ^ (m + 1) }

/-- Truncate an ambient tuple of series and record its positive-degree coefficients. -/
def truncateData (m : ℕ) (γ : Fin n → PowerSeries ℝ) : JetData n m :=
  fun (j, i) => (PowerSeries.trunc (m + 1) (γ i)).coeff (j.val + 1)

/-- Truncation of finite data drops the coefficients above degree `k`. -/
def restrictData (h : k ≤ m) (b : JetData n m) : JetData n k :=
  fun (j, i) => b (Fin.castLE h j, i)

end

end JointGeometry.RealJets

namespace Specs.GEO13_JetTruncation

open JointGeometry.RealJets
universe u

def PresentationType := ℕ → ℕ → Type
def JetDataType := ℕ → ℕ → Type
def coordinateSeriesType := ∀ {n m : ℕ} {A : Type u} [Semiring A],
  (Fin n → A) → (Fin m × Fin n → A) → Fin n → PowerSeries A
def substituteType := ∀ {n : ℕ}, (Fin n → PowerSeries ℝ) →
  MvPolynomial (Fin n) ℝ →+* PowerSeries ℝ
def formalArcsType := ∀ {n r : ℕ}, Presentation n r → (Fin n → ℝ) → Set (Fin n → PowerSeries ℝ)
def jetCoeffType := ∀ {n m : ℕ}, (Fin n → ℝ) → JetData n m → MvPolynomial (Fin n) ℝ → ℕ → ℝ
def jetPolynomialType := ∀ {n : ℕ}, (Fin n → ℝ) → ∀ m : ℕ, MvPolynomial (Fin n) ℝ →
  ℕ → MvPolynomial (Fin m × Fin n) ℝ
def jetsType := ∀ {n r : ℕ}, Presentation n r → (Fin n → ℝ) → ∀ m : ℕ, Set (JetData n m)
def jetIdealType := ℕ → Ideal (PowerSeries ℝ)
def truncateDataType := ∀ {n : ℕ} (m : ℕ), (Fin n → PowerSeries ℝ) → JetData n m
def restrictDataType := ∀ {n m k : ℕ}, k ≤ m → JetData n m → JetData n k

def CoefficientCongruence : Prop :=
  ∀ {n : ℕ} (γ δ : Fin n → PowerSeries ℝ) (G : MvPolynomial (Fin n) ℝ) (m : ℕ),
    (∀ i q, q ≤ m → PowerSeries.coeff q (γ i) = PowerSeries.coeff q (δ i)) →
    ∀ q, q ≤ m → PowerSeries.coeff q (substitute γ G) = PowerSeries.coeff q (substitute δ G)

def EvaluateJetPolynomial : Prop :=
  ∀ {n m : ℕ} (a : Fin n → ℝ) (b : JetData n m)
    (G : MvPolynomial (Fin n) ℝ) (q : ℕ),
    MvPolynomial.eval b (jetPolynomial a m G q) = jetCoeff a b G q

def EvaluateJetPolynomialWithBase : Prop :=
  ∀ {n m : ℕ} (G : MvPolynomial (Fin n) ℝ) (q : ℕ),
    ∃ P : MvPolynomial (Fin n ⊕ (Fin m × Fin n)) ℝ,
      ∀ (a : Fin n → ℝ) (b : JetData n m),
        MvPolynomial.eval (Sum.elim a b) P = jetCoeff a b G q

def JetsModuloPower : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ) (b : JetData n m),
    b ∈ jets F a m ↔ ∀ s,
      MvPolynomial.eval₂ ((Ideal.Quotient.mk (jetIdeal m)).comp PowerSeries.C)
        (fun i => Ideal.Quotient.mk (jetIdeal m) (coordinateSeries a b i)) (F s) = 0

def CoefficientOfTruncation : Prop :=
  ∀ {n m : ℕ} (a : Fin n → ℝ) (γ : Fin n → PowerSeries ℝ) (G : MvPolynomial (Fin n) ℝ),
    (∀ i, PowerSeries.coeff 0 (γ i) = a i) → ∀ q : ℕ, q ≤ m →
    jetCoeff a (truncateData m γ) G q = PowerSeries.coeff q (substitute γ G)

def CoefficientOfRestriction : Prop :=
  ∀ {n k m : ℕ} (a : Fin n → ℝ) (b : JetData n m) (G : MvPolynomial (Fin n) ℝ)
    (h : k ≤ m) (q : ℕ), q ≤ k → jetCoeff a (restrictData h b) G q = jetCoeff a b G q

def TruncateArc : Prop :=
  ∀ {n r : ℕ} (F : Presentation n r) (a : Fin n → ℝ)
    (γ : Fin n → PowerSeries ℝ), γ ∈ formalArcs F a →
    ∀ m, truncateData m γ ∈ jets F a m

def RestrictJet : Prop :=
  ∀ {n r k m : ℕ} (F : Presentation n r) (a : Fin n → ℝ)
    (b : JetData n m), b ∈ jets F a m → ∀ h : k ≤ m, restrictData h b ∈ jets F a k

def RestrictTruncation : Prop :=
  ∀ {n k m : ℕ} (γ : Fin n → PowerSeries ℝ) (h : k ≤ m),
    restrictData h (truncateData m γ) = truncateData k γ

def ArcOfCompatibleJets : Prop :=
  ∀ {n r : ℕ} (F : Presentation n r) (a : Fin n → ℝ) (b : ∀ m, JetData n m),
    (∀ m, b m ∈ jets F a m) →
    (∀ k m (h : k ≤ m), restrictData h (b m) = b k) →
    ∃! γ : Fin n → PowerSeries ℝ, γ ∈ formalArcs F a ∧ ∀ m, truncateData m γ = b m

end Specs.GEO13_JetTruncation
