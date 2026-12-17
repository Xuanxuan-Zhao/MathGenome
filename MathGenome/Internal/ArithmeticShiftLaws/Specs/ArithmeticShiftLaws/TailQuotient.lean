import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableIdeal
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Germs

namespace ArithmeticShiftLaws.TailQuotientSpec

open CoreSpec StableSpanSpec StableIdealSpec GermsSpec

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}

local notation "Wq" => W ⧸ stableIdeal V L Q W

/-- Evaluating a quotient form on tail values, followed by taking its germ. -/
def tailGermMap (hW : W.toSubmodule = primeAvoidingSpan V Q) :
    Module.Dual ℂ Wq →ₗ[ℂ] Germ where
  toFun φ := germOf (fun v => φ (stableQuotientMap V L Q W hW v))
  map_add' _ _ := germOf.map_add _ _
  map_smul' c _ := germOf.map_smul c _

abbrev tailGermMapType := type_of% @tailGermMap

def tailGermMap_extensionStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    (hW : W.toSubmodule = primeAvoidingSpan V Q) (_hQ : IsPrimeSet Q)
    (φ : Module.Dual ℂ (W ⧸ stableIdeal V L Q W)) (g : ℕ+ → ℂ),
    (∀ v : ℕ+, Avoids (v : ℕ) Q → g v = φ (stableQuotientMap V L Q W hW v)) →
    germOf g = tailGermMap hW φ

def tailQuotientMap_oneStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    (hW : W.toSubmodule = primeAvoidingSpan V Q), IsPrimeSet Q → IsMultiplicative V →
    stableQuotientMap V L Q W hW 1 = 1

def tailQuotientMap_mulStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
    {Q : Finset ℕ} {W : Subalgebra ℂ A}
    (hW : W.toSubmodule = primeAvoidingSpan V Q), IsPrimeSet Q → IsMultiplicative V →
    ∀ u v : ℕ, 0 < u → 0 < v → Avoids u Q → Avoids v Q → u.Coprime v →
      stableQuotientMap V L Q W hW (u * v) =
        stableQuotientMap V L Q W hW u * stableQuotientMap V L Q W hW v

/-- The quotient presentation of the germ row space and its dual. -/
structure TailIdentification (F : ℕ → ℂ)
    (hW : W.toSubmodule = primeAvoidingSpan V Q) where
  rowEquiv : Module.Dual ℂ Wq ≃ₗ[ℂ] rowSpace F
  rowEquiv_apply : ∀ φ, (rowEquiv φ : Germ) = tailGermMap hW φ
  rowEquiv_row : ∀ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
    (u : ℕ) (hu : 0 < u), Avoids u Q →
    rowEquiv (stableQuotientRow V L Q W hW s hs hsa u) = row F ⟨s * u, Nat.mul_pos hs hu⟩
  dualEquiv : Wq ≃ₗ[ℂ] RowDual F
  pairing : ∀ x φ, dualEquiv x (rowEquiv φ) = φ x
  algebra : GermAlgebra F
  unit_eq : dualEquiv 1 = rowEvalOne F
  mul_eq : ∀ x y, dualEquiv (x * y) = algebra.mul (dualEquiv x) (dualEquiv y)
  row_apply : ∀ (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
    (u : ℕ) (hu : 0 < u), Avoids u Q → ∀ w : RowDual F,
      w (row F ⟨s * u, Nat.mul_pos hs hu⟩) =
        stableQuotientForm V L Q W s hs hsa
          (stableQuotientMap V L Q W hW u * dualEquiv.symm w)
  regular : ∀ p : ℕ, p.Prime → p ∉ Q → IsRegularPrime F p
  regular_action : ∀ (p : ℕ), p ∉ Q → ∀ (h : IsRegularPrime F p) (ν : ℕ)
    (hν : 0 < ν) (x : Wq),
      (regularOperator F p h ν hν).dualMap (dualEquiv x) =
        dualEquiv (stableQuotientMap V L Q W hW (p ^ ν) * x)

abbrev TailIdentificationType := type_of% @TailIdentification
abbrev tailIdentificationValue := @TailIdentification

def exists_tailIdentificationStatement : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (F : ℕ → ℂ) (V : ℕ → A) (L : A →ₗ[ℂ] ℂ) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (hW : W.toSubmodule = primeAvoidingSpan V Q),
    IsRepresentation F V L → IsStablePrimeSet V Q → Nonempty (TailIdentification (L := L) F hW)

end
end ArithmeticShiftLaws.TailQuotientSpec
