import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_JetTruncation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.RingTheory.PowerSeries.Order

namespace JointGeometry.RealJets

open OrderedRing
noncomputable section

variable {n r m : ℕ}

/-- Semialgebraicity of a set of arrays in any finite coordinate enumeration. -/
def JetSemialgebraic (S : Set (JetData n m)) : Prop :=
  ∀ e : Fin m × Fin n ≃ Fin (m * n),
    IsSemialgebraic {x : Fin (m * n) → ℝ | x ∘ e ∈ S}

/-- The coefficient test for order exactly `q` in the finite data based at `a`. -/
def contactLocus (a : Fin n → ℝ) (m : ℕ) (G : MvPolynomial (Fin n) ℝ)
    (q : ℕ) : Set (JetData n m) :=
  {b | jetCoeff a b G q ≠ 0 ∧ ∀ j : ℕ, j < q → jetCoeff a b G j = 0}

/-- The contact locus with a specified sign of its leading coefficient. -/
def signedContactLocus (a : Fin n → ℝ) (m : ℕ) (G : MvPolynomial (Fin n) ℝ)
    (q : ℕ) (s : Sign) : Set (JetData n m) :=
  {b | b ∈ contactLocus a m G q ∧ s.holds (jetCoeff a b G q)}

/-- The positive cone for the first-nonzero-coefficient order on real series. -/
def formalPositive (f : PowerSeries ℝ) : Prop :=
  ∃ q : ℕ, (∀ j : ℕ, j < q → PowerSeries.coeff j f = 0) ∧ 0 < PowerSeries.coeff q f

/-- A lift is a based formal arc with exactly the prescribed truncation. -/
def Lifts (F : Presentation n r) (a : Fin n → ℝ) (b : JetData n m) : Prop :=
  ∃ γ ∈ formalArcs F a, truncateData m γ = b

/-- The cusp presentation consists of the single equation `x² - y³ = 0`. -/
def cuspPresentation : Presentation 2 1 :=
  fun _ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

/-- The first-order coefficients of `(t, 0)` at the origin. -/
def cuspJet : JetData 2 1 := fun p => if p.2 = 0 then 1 else 0

end

end JointGeometry.RealJets

namespace Specs.GEO13_D02_03

open JointGeometry.RealJets JointGeometry.OrderedRing

def JetSemialgebraicType := ∀ {n m : ℕ}, Set (JetData n m) → Prop
def ContactLocusType := ∀ {n : ℕ}, (Fin n → ℝ) → ∀ m : ℕ,
  MvPolynomial (Fin n) ℝ → ℕ → Set (JetData n m)
def SignedContactLocusType := ∀ {n : ℕ}, (Fin n → ℝ) → ∀ m : ℕ,
  MvPolynomial (Fin n) ℝ → ℕ → Sign → Set (JetData n m)
def FormalPositiveType := PowerSeries ℝ → Prop
def LiftsType := ∀ {n r m : ℕ}, Presentation n r → (Fin n → ℝ) → JetData n m → Prop
def CuspPresentationType := Presentation 2 1
def CuspJetType := JetData 2 1

def JetEquations : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ) (b : JetData n m),
    b ∈ jets F a m ↔ ∀ s (j : Fin (m + 1)),
      MvPolynomial.eval b (jetPolynomial a m (F s) j) = 0

def JetTruncations : Prop :=
  ∀ {n r : ℕ} (F : Presentation n r) (a : Fin n → ℝ),
    (∀ γ ∈ formalArcs F a, ∀ m, truncateData m γ ∈ jets F a m) ∧
    (∀ {k m : ℕ} (h : k ≤ m), (∀ b ∈ jets F a m, restrictData h b ∈ jets F a k) ∧
      ∀ γ : Fin n → PowerSeries ℝ, restrictData h (truncateData m γ) = truncateData k γ)

def JetSemialgebraicity : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ),
    JetSemialgebraic (jets F a m)

def ContactSemialgebraicity : Prop :=
  ∀ {n m : ℕ} (a : Fin n → ℝ) (G : MvPolynomial (Fin n) ℝ) (q : ℕ), q ≤ m →
    JetSemialgebraic (contactLocus a m G q) ∧
    ∀ s, JetSemialgebraic (signedContactLocus a m G q s)

def ContactWithinJetsSemialgebraicity : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ)
    (G : MvPolynomial (Fin n) ℝ) (q : ℕ), q ≤ m →
    JetSemialgebraic (jets F a m ∩ contactLocus a m G q) ∧
    ∀ s, JetSemialgebraic (jets F a m ∩ signedContactLocus a m G q s)

def ContactRestriction : Prop :=
  ∀ {n k m : ℕ} (a : Fin n → ℝ) (b : JetData n m) (G : MvPolynomial (Fin n) ℝ)
    (h : k ≤ m) (q : ℕ), q ≤ k →
    (restrictData h b ∈ contactLocus a k G q ↔ b ∈ contactLocus a m G q) ∧
    ∀ s, restrictData h b ∈ signedContactLocus a k G q s ↔
      b ∈ signedContactLocus a m G q s

def ContactOfArc : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ)
    (γ : Fin n → PowerSeries ℝ) (G : MvPolynomial (Fin n) ℝ)
    (q : ℕ), γ ∈ formalArcs F a → q ≤ m →
    let f := substitute γ G
    (truncateData m γ ∈ contactLocus a m G q ↔ f.order = q) ∧
    (truncateData m γ ∈ signedContactLocus a m G q .positive ↔
      f.order = q ∧ formalPositive f) ∧
    (truncateData m γ ∈ signedContactLocus a m G q .negative ↔
      f.order = q ∧ formalPositive (-f))

def LiftsIffCompatibleJets : Prop :=
  ∀ {n r m : ℕ} (F : Presentation n r) (a : Fin n → ℝ) (b : JetData n m),
    Lifts F a b ↔ ∃ B : ∀ k, JetData n k,
      B m = b ∧ (∀ k, B k ∈ jets F a k) ∧
      ∀ k l (h : k ≤ l), restrictData h (B l) = B k

def CuspExample : Prop :=
  MvPolynomial.eval (0 : Fin 2 → ℝ) (cuspPresentation 0) = 0 ∧
  cuspJet ∈ jets cuspPresentation 0 1 ∧
  (∀ b ∈ jets cuspPresentation 0 2, restrictData (by decide : 1 ≤ 2) b ≠ cuspJet) ∧
  ¬ Lifts cuspPresentation 0 cuspJet

/-- The displayed cusp equation generates the full real vanishing ideal. -/
def CuspVanishingIdeal : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℝ,
    P ∈ Ideal.span {cuspPresentation 0} ↔
      ∀ z : Fin 2 → ℝ, MvPolynomial.eval z (cuspPresentation 0) = 0 →
        MvPolynomial.eval z P = 0

end Specs.GEO13_D02_03
