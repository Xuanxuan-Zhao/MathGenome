import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Batteries.Tactic.OpenPrivate

/-! Separating unary polynomials and their inclusion-minimal images. -/

universe s u

namespace TopicsUA.Tame

open UniversalAlgebra

open private IsUnaryPolynomial.map_rel from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.PrincipalChains

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- A prime interval is a cover in the inclusion order of congruences. -/
def IsPrimeInterval (α β : Congruence M) : Prop :=
  α ⋖ β

/-- A separating unary polynomial sends some `β`-pair outside `α`. -/
def IsSeparatingPolynomial (α β : Congruence M) (p : A → A) : Prop :=
  IsUnaryPolynomial M p ∧ ∃ a b : A, β a b ∧ ¬ α (p a) (p b)

/-- The family of ranges of separating unary polynomials on the ambient algebra. -/
def separatingImages (α β : Congruence M) : Set (Set A) :=
  {U | ∃ p : A → A, IsSeparatingPolynomial α β p ∧ Set.range p = U}

/-- A minimal set is an inclusion-minimal member of `separatingImages`. -/
def IsMinimalSet (α β : Congruence M) (U : Set A) : Prop :=
  Minimal (· ∈ separatingImages α β) U

variable {α β : Congruence M}

theorem id_isSeparatingPolynomial (h : IsPrimeInterval α β) :
    IsSeparatingPolynomial α β id := by
  refine ⟨(isPolynomial_unary_iff M id).mp (IsPolynomial.proj M 0), ?_⟩
  by_contra! hall
  exact (not_le_of_gt h.1) (Congruence.le_iff.mpr (fun {a b} => hall a b))

theorem separatingImages_nonempty (h : IsPrimeInterval α β) :
    (separatingImages α β).Nonempty :=
  ⟨Set.range id, id, id_isSeparatingPolynomial h, rfl⟩

theorem exists_minimalSet [Finite A] (h : IsPrimeInterval α β) :
    ∃ U : Set A, IsMinimalSet α β U :=
  (separatingImages α β).toFinite.exists_minimal (separatingImages_nonempty h)

theorem exists_pair_of_mem_separatingImages {U : Set A} (hU : U ∈ separatingImages α β) :
    ∃ a ∈ U, ∃ b ∈ U, β a b ∧ ¬ α a b := by
  obtain ⟨p, ⟨hp, a, b, hab, hsep⟩, rfl⟩ := hU
  exact ⟨p a, ⟨a, rfl⟩, p b, ⟨b, rfl⟩, IsUnaryPolynomial.map_rel hp β hab, hsep⟩

theorem IsMinimalSet.exists_pair {U : Set A} (hU : IsMinimalSet α β U) :
    ∃ a ∈ U, ∃ b ∈ U, β a b ∧ ¬ α a b :=
  exists_pair_of_mem_separatingImages hU.1

end TopicsUA.Tame
