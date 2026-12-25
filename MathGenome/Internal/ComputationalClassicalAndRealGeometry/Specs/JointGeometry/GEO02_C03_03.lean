import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_03_Saturation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C02_02
import Mathlib.RingTheory.Ideal.Colon

namespace JointGeometry.Specs.IdealOperations

open VariableBlocks Specs.GEO02.Division
open scoped BigOperators

universe u

abbrev P (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

def intersectionIdealType :=
  ∀ {K : Type u} [Field K] {n : ℕ}, Ideal (P K n) → Ideal (P K n) → Ideal (P K (n + 1))

noncomputable def intersectionIdealValue : intersectionIdealType :=
  fun {K} _ {n} I J =>
    let ι := (inclusionValue K n 1).toRingHom
    let x : P K (n + 1) := MvPolynomial.X (Fin.last n)
    Ideal.span (Set.range fun f : I => x * ι f) ⊔
      Ideal.span (Set.range fun g : J => (1 - x) * ι g)

def intersectionType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I J : Ideal (P K n)),
    I ⊓ J = contractionValue (intersectionIdealValue I J)

def quotientGeneratorsType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (P K n)) (t : P K n)
    (Q : List (P K n)), t ≠ 0 →
    Ideal.span {p | p ∈ Q.map (fun q => q * t)} = I ⊓ Ideal.span {t} →
      Ideal.span {p | p ∈ Q} = I.colon {t}

def quotientZeroType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (P K n)),
    I.colon ({0} : Set (P K n)) = ⊤

noncomputable def spanList {K : Type u} [Field K] {n : ℕ} (F : List (P K n)) : Ideal (P K n) :=
  Ideal.span {p | p ∈ F}

noncomputable def inverseGenerators {K : Type u} [Field K] {n : ℕ}
    (F : List (P K n)) (t : P K n) : List (P K (n + 1)) :=
  (MvPolynomial.X (Fin.last n) * inclusionValue K n 1 t - 1) ::
    F.map (inclusionValue K n 1)

variable {K : Type u} [Field K] {n : ℕ} (E : EffectiveField K)
variable {small : MonomialOrder (Fin n)} {large : MonomialOrder (Fin (n + 1))}
variable (c : Comparison small) (d : Comparison large)

local notation "S" => Stored E c.toStorageOrder
local notation "T" => Stored E d.toStorageOrder

/-- The procedures on finite coefficient codes output generator lists and,
for a positive radical query, coefficients for an identity in the enlarged input. -/
structure Algorithms where
  intersection : List S → List S → List S
  saturation : List S → S → List S
  quotient : List S → S → List S
  radical : (F : List S) → S → Option (Fin (F.length + 1) → T)
  intersection_correct : ∀ F G,
    spanList ((intersection F G).map denote) = spanList (F.map denote) ⊓ spanList (G.map denote)
  saturation_correct : ∀ F t a,
    a ∈ spanList ((saturation F t).map denote) ↔ ∃ e : ℕ, (denote t) ^ e * a ∈ spanList (F.map denote)
  quotient_correct : ∀ F t,
    spanList ((quotient F t).map denote) = (spanList (F.map denote)).colon {denote t}
  radical_correct : ∀ F h,
    (radical F h ≠ none ↔ denote h ∈ (spanList (F.map denote)).radical) ∧
    ∀ q, radical F h = some q →
      (1 : P K (n + 1)) = ∑ i : Fin (F.length + 1),
        denote (q i) *
          (inverseGenerators (F.map denote) (denote h)).get
            (i.cast (by simp [inverseGenerators]))

/-- No auxiliary comparison oracle is required from the caller. -/
def effectiveOperationsType : Prop :=
  ∀ {K : Type u} [Field K] (n : ℕ) (E : EffectiveField K),
    ∃ (small : MonomialOrder.{0,0} (Fin n)) (large : MonomialOrder.{0,0} (Fin (n + 1)))
      (c : Comparison small) (d : Comparison large), Nonempty (Algorithms E c d)

end JointGeometry.Specs.IdealOperations
