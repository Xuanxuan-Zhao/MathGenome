import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.StableSpan
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalLabels
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalFactors
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace ArithmeticShiftLaws.RetainedModuleSpec

open CoreSpec
open scoped Classical
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

/-- A factor is kept when the primes on which its scalar value vanishes have
summable reciprocals. -/
def Retained := {j : Fin D.count // Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G)}

instance : Fintype (Retained D G) := by
  classical
  exact Subtype.fintype _

/-- Product coordinates on the ideal with identity equal to the retained idempotent. -/
abbrev B := ∀ j : Retained D G, (D.factor j.val).Carrier

/-- Insert zero coordinates at the discarded factors. -/
def extend (a : B D G) (j : Fin D.count) : (D.factor j).Carrier :=
  if h : Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G) then a ⟨j, h⟩ else 0

def embed (a : B D G) : W := D.equiv.symm (extend D G a)

def project (w : W) : B D G := fun j => D.project j.val w

def e : W := embed D G 1

/-- The ambient positive-value span projected by multiplication by e. -/
def M (V : ℕ → A) : Submodule ℂ A :=
  (Submodule.span ℂ {a | ∃ n : ℕ, 0 < n ∧ V n = a}).map
    (LinearMap.mulLeft ℂ (e D G : A))

abbrev E (V : ℕ → A) (r : ℕ) := M D G V →ₗ[ℂ] (Fin r → ℂ)

def H (n : ℕ) : B D G := fun j =>
  LocalLabelsSpec.unitPart (D.factor j.val).scalar (D.project j.val ∘ G) n

def R (n : ℕ) : B D G := fun j =>
  LocalLabelsSpec.removedPart (D.factor j.val).scalar (D.project j.val ∘ G) n

def xi {r : ℕ} (V : ℕ → A) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (i n : ℕ) : E D G V r :=
  (L i).comp ((LinearMap.mulRight ℂ (embed D G (H D G n) : A)).comp (M D G V).subtype)

def scalarPhase (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hz)⟩

def phase (j : Retained D G) (n : ℕ) : Circle :=
  n.factorization.prod fun p k => scalarPhase ((D.factor j.val).scalar (H D G p j)) ^ k

def v (n : ℕ) : B D G := fun j => algebraMap ℂ _ (phase D G j n : ℂ)

abbrev retainedType := type_of% @Retained
abbrev algebraType := type_of% @B
abbrev includeType := type_of% @embed
abbrev projectType := type_of% @project
abbrev idempotentType := type_of% @e
abbrev moduleType := type_of% @M
abbrev observationType := type_of% @E
abbrev unitPartType := type_of% @H
abbrev removedPartType := type_of% @R
abbrev xiType := type_of% @xi
abbrev phaseType := type_of% @phase
abbrev rotationType := type_of% @v

def stableDataStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ [FiniteDimensional ℂ A] (V : ℕ → A) (Q : Finset ℕ) (W : Subalgebra ℂ A),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V Q →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    Subsingleton A ∨ ∃ (_D : LocalFactorDecomposition W) (G : ℕ → W),
      IsMultiplicative G ∧
      ∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n

def algebraStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (W : Subalgebra ℂ A) (D : LocalFactorDecomposition W) (G : ℕ → W),
    e D G = ∑ j : Retained D G, D.idempotent j.val ∧
    (∀ a, project D G (embed D G a) = a) ∧
    (∀ w : W, embed D G (project D G w) = e D G * w) ∧
    (∀ a b : B D G, embed D G (a * b) = embed D G a * embed D G b)

def spanStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (V : ℕ → A) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V Q →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    M D G V = Submodule.span ℂ
      {x | ∃ (s : ℕ) (w : W), 0 < s ∧ SupportedOnPrimes s Q ∧
        (e D G : A) * V s * (w : A) = x}

def actionsStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (V : ℕ → A) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W) (r : ℕ),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V Q →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∃ (act : B D G →+* Module.End ℂ (M D G V))
      (rightAct : B D G →+* Module.End ℂ (E D G V r)),
      (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) ∧
      ∀ a ξ x, rightAct a ξ x = ξ (act a x)

def dimensionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ [FiniteDimensional ℂ A] (V : ℕ → A) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W) (r : ℕ),
    Module.finrank ℂ (E D G V r) ≤ r * Module.finrank ℂ A

def splitStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (W : Subalgebra ℂ A) (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative G → IsMultiplicative (H D G) ∧ IsMultiplicative (R D G) ∧
    (∀ n : ℕ, IsUnit (H D G n)) ∧
    (∀ n : ℕ, 0 < n → project D G (G n) = H D G n * R D G n) ∧
    ∀ (p k : ℕ), p.Prime → 0 < k → ∀ j : Retained D G,
      let g := D.project j.val (G (p ^ k))
      H D G (p ^ k) j = (if IsUnit g then g else 1) ∧
      R D G (p ^ k) j = (if IsUnit g then 1 else g)

def phasesStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (W : Subalgebra ℂ A) (D : LocalFactorDecomposition W) (G : ℕ → W),
    (∀ j : Retained D G, IsCompletelyMultiplicative (phase D G j) ∧
      ∀ p : ℕ, p.Prime →
        (phase D G j p : ℂ) =
          (D.factor j.val).scalar (H D G p j) /
            (‖(D.factor j.val).scalar (H D G p j)‖ : ℂ)) ∧
    IsCompletelyMultiplicative (v D G) ∧ (∀ n, IsUnit (v D G n)) ∧
    ∀ n, embed D G (v D G n) =
      ∑ j : Retained D G, (phase D G j n : ℂ) • D.idempotent j.val

def emptyStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A],
  ∀ (V : ℕ → A) (W : Subalgebra ℂ A) (D : LocalFactorDecomposition W)
    (G : ℕ → W) (r : ℕ),
    IsEmpty (Retained D G) → Subsingleton (B D G) ∧ M D G V = ⊥ ∧
    Subsingleton (E D G V r) ∧
      ∀ (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) i n, xi D G V L i n = 0

end

end ArithmeticShiftLaws.RetainedModuleSpec
