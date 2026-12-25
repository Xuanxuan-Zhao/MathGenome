import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Nullstellensatz

/-! Common coordinate conventions for elimination and last-variable specialization. -/

namespace JointGeometry.Specs.VariableBlocks

noncomputable section

universe u v

def retainedIndexType := ∀ (m r : ℕ), Fin m ↪ Fin (m + r)

def retainedIndexValue : retainedIndexType :=
  fun _ r => Fin.castAddEmb r

def addedIndexType := ∀ (m r : ℕ), Fin r ↪ Fin (m + r)

def addedIndexValue : addedIndexType :=
  fun m _ => Fin.natAddEmb m

def inclusionType :=
  ∀ (K : Type u) [CommSemiring K] (m r : ℕ),
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (m + r)) K

def inclusionValue : inclusionType :=
  fun _ _ _ r => MvPolynomial.rename (Fin.castAdd r)

def projectType :=
  ∀ {A : Type v} {m r : ℕ}, (Fin (m + r) → A) → (Fin m → A)

def projectValue : projectType :=
  fun {_ _ r} x i => x (Fin.castAdd r i)

def contractionType :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ},
    Ideal (MvPolynomial (Fin (m + r)) K) → Ideal (MvPolynomial (Fin m) K)

def contractionValue : contractionType :=
  fun {K} _ {m r} I => Ideal.comap (inclusionValue K m r).toRingHom I

set_option linter.checkUnivs false in
def zeroLocusType :=
  ∀ (L : Type v) [Field L] {K : Type u} [Field K] [Algebra K L] {n : ℕ},
    Ideal (MvPolynomial (Fin n) K) → Set (Fin n → L)

def zeroLocusValue : zeroLocusType :=
  fun L _ {_} _ _ {_} I => MvPolynomial.zeroLocus L I

def extendExponentType :=
  ∀ {m : ℕ} (r : ℕ), (Fin m →₀ ℕ) → (Fin (m + r) →₀ ℕ)

def extendExponentValue : extendExponentType :=
  fun r a => Finsupp.embDomain (Fin.castAddEmb r) a

def appendExponentType :=
  ∀ {n : ℕ}, (Fin n →₀ ℕ) → ℕ → (Fin (n + 1) →₀ ℕ)

def appendExponentValue : appendExponentType :=
  fun a d => Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => a i) d)

def appendPointType :=
  ∀ {A : Type v} {n : ℕ}, (Fin n → A) → A → (Fin (n + 1) → A)

def appendPointValue : appendPointType :=
  fun x z => Fin.snoc x z

def lastVariableType :=
  ∀ (K : Type u) [CommSemiring K] (n : ℕ),
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K)

def lastVariableValue : lastVariableType :=
  fun K _ n =>
    (MvPolynomial.renameEquiv K (finRotate (n + 1))).trans (MvPolynomial.finSuccEquiv K n)

def lastCoefficientType :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ},
    MvPolynomial (Fin (n + 1)) K → ℕ → MvPolynomial (Fin n) K

def lastCoefficientValue : lastCoefficientType :=
  fun {K} _ {n} f d => (lastVariableValue K n f).coeff d

def lastDegreeSupportType :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ}, MvPolynomial (Fin (n + 1)) K → Finset ℕ

def lastDegreeSupportValue : lastDegreeSupportType :=
  fun {K} _ {n} f => (lastVariableValue K n f).support

set_option linter.checkUnivs false in
def specializeLastType :=
  ∀ {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] [Algebra K L] {n : ℕ},
    (Fin n → L) → MvPolynomial (Fin (n + 1)) K → Polynomial L

def specializeLastValue : specializeLastType :=
  fun {K _} _ _ _ {n} x f =>
    Polynomial.map (MvPolynomial.aeval x).toRingHom (lastVariableValue K n f)

end

end JointGeometry.Specs.VariableBlocks
