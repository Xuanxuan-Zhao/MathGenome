import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableSpan
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ArithmeticShiftLaws.StableIdealSpec

open CoreSpec StableSpanSpec

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)

/-- The form on W associated to the Q-supported factor s. -/
def stableForm (s : ℕ) : W →ₗ[ℂ] ℂ :=
  L.comp ((LinearMap.mulLeft ℂ (V s)).comp W.val.toLinearMap)

/-- The common annihilator for all translated stable forms. -/
def stableIdeal : Ideal W where
  carrier := {w | ∀ s : ℕ, 0 < s → SupportedOnPrimes s Q →
    ∀ x : W, stableForm V L W s (x * w) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb s hs hsa x
    simp [mul_add, ha s hs hsa x, hb s hs hsa x]
  smul_mem' := by
    intro c w hw s hs hsa x
    change stableForm V L W s (x * (c * w)) = 0
    rw [← mul_assoc]
    exact hw s hs hsa (x * c)

/-- The form induced on the quotient by the stable ideal. -/
def stableQuotientForm (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q) :
    (W ⧸ stableIdeal V L Q W) →ₗ[ℂ] ℂ :=
  (stableIdeal V L Q W).restrictScalars ℂ |>.liftQ (stableForm V L W s) (by
    intro w hw
    change ∀ t : ℕ, 0 < t → SupportedOnPrimes t Q →
      ∀ x : W, stableForm V L W t (x * w) = 0 at hw
    exact LinearMap.mem_ker.mpr (by simpa using hw s hs hsa 1))

/-- At a positive integer avoiding Q, take the image of V in the quotient. -/
def stableQuotientMap (hW : W.toSubmodule = primeAvoidingSpan V Q) (n : ℕ) :
    W ⧸ stableIdeal V L Q W := by
  classical
  exact if h : 0 < n ∧ Avoids n Q then
    Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)
      ⟨V n, W.mem_toSubmodule.mp (hW.symm ▸ Submodule.subset_span ⟨n, h.1, h.2, rfl⟩)⟩
    else 1

/-- The descended form multiplied in its argument by a tail value. -/
def stableQuotientRow (hW : W.toSubmodule = primeAvoidingSpan V Q)
    (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q) (u : ℕ) :
    (W ⧸ stableIdeal V L Q W) →ₗ[ℂ] ℂ :=
  (stableQuotientForm V L Q W s hs hsa).comp
    (LinearMap.mulLeft ℂ (stableQuotientMap V L Q W hW u))

abbrev stableFormType := type_of% @stableForm
abbrev stableIdealType := type_of% @stableIdeal
abbrev stableQuotientFormType := type_of% @stableQuotientForm
abbrev stableQuotientMapType := type_of% @stableQuotientMap
abbrev stableQuotientRowType := type_of% @stableQuotientRow

def mem_stableIdealStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A) (w : W),
    w ∈ stableIdeal V L Q W ↔
      ∀ s : ℕ, 0 < s → SupportedOnPrimes s Q → ∀ x : W, L (V s * ↑(x * w)) = 0

def stableQuotientForm_mkStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q) (x : W),
    stableQuotientForm V L Q W s hs hsa (Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W) x) =
      L (V s * (x : A))

def stableQuotientMap_of_avoidsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) (v : ℕ) (_hv : 0 < v) (_hva : Avoids v Q)
    (x : W), (x : A) = V v →
    stableQuotientMap V L Q W hW v = Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W) x

def stableQuotientMap_spanStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q),
    IsStablePrimeSet V Q → ∀ P : Finset ℕ, IsPrimeSet P → Q ⊆ P →
      primeAvoidingSpan (stableQuotientMap V L Q W hW) P = ⊤

def stableQuotientRow_spanStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q),
    IsStablePrimeSet V Q → ∀ P : Finset ℕ, IsPrimeSet P → Q ⊆ P →
      Submodule.span ℂ {f | ∃ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
        (u : ℕ), 0 < u ∧ Avoids u P ∧ stableQuotientRow V L Q W hW s hs hsa u = f} = ⊤

/-- The original observation at a Q-supported factor times an integer avoiding Q. -/
def stableQuotientForm_applyStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A]
    (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q), IsMultiplicative V →
    ∀ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
      (v : ℕ), 0 < v → Avoids v Q →
      stableQuotientForm V L Q W s hs hsa (stableQuotientMap V L Q W hW v) =
        L (V (s * v))

def stableIdeal_ne_topStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    (F : ℕ → ℂ) (V : ℕ → A) (L : A →ₗ[ℂ] ℂ)
    (Q : Finset ℕ) (W : Subalgebra ℂ A),
    W.toSubmodule = primeAvoidingSpan V Q → IsPrimeSet Q →
    IsRepresentation F V L → (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    stableIdeal V L Q W ≠ ⊤

end
end ArithmeticShiftLaws.StableIdealSpec
