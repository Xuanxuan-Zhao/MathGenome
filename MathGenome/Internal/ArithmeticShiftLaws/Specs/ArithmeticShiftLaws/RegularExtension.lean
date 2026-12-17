import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailQuotient

namespace ArithmeticShiftLaws.RegularExtensionSpec

open CoreSpec GermsSpec StableSpanSpec StableIdealSpec TailQuotientSpec

noncomputable section

/-- The product of the intrinsic prime-power labels in the given intrinsic algebra.
Only its values on positive integers avoiding the exceptional set are prescribed. -/
def regularTailMap (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ) :
    ℕ → RowDual F := by
  classical
  letI := I.toGermAlgebra.toCommRing
  exact PrimePartsSpec.primePowerProduct Q₀ (fun p ν =>
    if h : IsRegularPrime F p ∧ 0 < ν then regularLabel F p h.1 ν h.2 else 1)

abbrev regularTailMapType := type_of% regularTailMap

def jointlyAvoidingRows_spanStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q}
    (_T : TailIdentification (L := L) F hW), IsStablePrimeSet V Q →
    ∀ p q : ℕ, IsRegularPrime F p → q.Prime → q ∉ Q →
      Submodule.span ℂ {r | ∃ n : ℕ+, ¬ p ∣ (n : ℕ) ∧ ¬ q ∣ (n : ℕ) ∧ row F n = r} = ⊤

def tailAlgebra_regular_mulStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q}
    (T : TailIdentification (L := L) F hW), IsStablePrimeSet V Q → IsMultiplicative V →
    ∀ (p : ℕ) (hp : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν) (w : RowDual F),
      (regularOperator F p hp ν hν).dualMap w =
        T.algebra.mul (regularLabel F p hp ν hν) w

def tailAlgebra_uniqueStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q}
    (T : TailIdentification (L := L) F hW), IsStablePrimeSet V Q → IsMultiplicative V →
    ∀ I : IntrinsicData F, I.toGermAlgebra = T.algebra

def regularTailMap_agreesStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q}
    (T : TailIdentification (L := L) F hW), IsStablePrimeSet V Q → IsMultiplicative V →
    ∀ (I : IntrinsicData F) (Q₀ : Finset ℕ), (Q₀ : Set ℕ) = exceptionalPrimes F →
      ∀ v : ℕ, 0 < v → Avoids v Q →
        regularTailMap F I Q₀ v = T.dualEquiv (stableQuotientMap V L Q W hW v)

def regularTailMap_spanStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    {hW : W.toSubmodule = primeAvoidingSpan V Q}
    (_T : TailIdentification (L := L) F hW), IsStablePrimeSet V Q → IsMultiplicative V →
    ∀ (I : IntrinsicData F) (Q₀ S : Finset ℕ),
      (Q₀ : Set ℕ) = exceptionalPrimes F → IsPrimeSet S → Q₀ ⊆ S →
        Submodule.span ℂ {w | ∃ v : ℕ, 0 < v ∧ Avoids v S ∧ regularTailMap F I Q₀ v = w} = ⊤

def regularTailMap_specStatement : Prop :=
  ∀ (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ),
    letI := I.toGermAlgebra.toCommRing
    IsMultiplicative (regularTailMap F I Q₀) ∧
      ∀ (p : ℕ) (hp : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν), p ∉ Q₀ →
        regularTailMap F I Q₀ (p ^ ν) = regularLabel F p hp ν hν

def regularTailMap_rowStatement : Prop :=
  ∀ (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ),
    (Q₀ : Set ℕ) = exceptionalPrimes F →
    ∀ (a : ℕ+) (v : ℕ) (hv : 0 < v), Avoids v Q₀ → (a : ℕ).Coprime v →
      ∀ w : RowDual F, w (row F ⟨(a : ℕ) * v, Nat.mul_pos a.pos hv⟩) =
        I.mul (regularTailMap F I Q₀ v) w (row F a)

def regularTailMap_normalStatement : Prop :=
  ∀ (F : ℕ → ℂ) (I : IntrinsicData F) (Q₀ : Finset ℕ),
    (Q₀ : Set ℕ) = exceptionalPrimes F →
    ∀ (s v : ℕ) (hs : 0 < s), SupportedOnPrimes s Q₀ → 0 < v → Avoids v Q₀ →
      F (s * v) = regularTailMap F I Q₀ v (row F ⟨s, hs⟩)

end
end ArithmeticShiftLaws.RegularExtensionSpec
