import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import Mathlib.Order.Interval.Set.Defs

universe s u v

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

/-- Pull back a congruence along a homomorphism. -/
def comap (f : Hom M N) (ψ : Congruence N) : Congruence M :=
  Congruence.ofSetoid (ψ.toSetoid.comap f) (by
    intro σ a b hab
    change ψ (f (M.op σ a)) (f (M.op σ b))
    rw [f.map_op, f.map_op]
    exact ψ.compatible σ (fun i => f (a i)) (fun i => f (b i)) hab)

@[simp]
theorem comap_apply (f : Hom M N) (ψ : Congruence N) (a b : A) :
    comap f ψ a b ↔ ψ (f a) (f b) :=
  Iff.rfl

/-- The map between quotients induced by inclusion of congruences. -/
def quotientTo (θ φ : Congruence M) (h : θ ≤ φ) :
    Hom θ.quotientAlgebra φ.quotientAlgebra :=
  θ.quotientLift φ.quotientMap (fun a b hab => (φ.quotientMap_eq_iff a b).mpr (h hab))

@[simp]
theorem quotientTo_apply (θ φ : Congruence M) (h : θ ≤ φ) (a : A) :
    θ.quotientTo φ h (θ.quotientMap a) = φ.quotientMap a :=
  rfl

theorem quotientTo_surjective (θ φ : Congruence M) (h : θ ≤ φ) :
    Function.Surjective (θ.quotientTo φ h) := by
  intro q
  obtain ⟨a, rfl⟩ := φ.quotientMap_surjective q
  exact ⟨θ.quotientMap a, θ.quotientTo_apply φ h a⟩

/-- The descended congruence φ/θ on the quotient by θ. -/
def quotientCongruence (θ φ : Congruence M) (h : θ ≤ φ) : Congruence θ.quotientAlgebra :=
  (θ.quotientTo φ h).ker

@[simp]
theorem quotientCongruence_apply (θ φ : Congruence M) (h : θ ≤ φ) (a b : A) :
    θ.quotientCongruence φ h (θ.quotientMap a) (θ.quotientMap b) ↔ φ a b :=
  φ.quotientMap_eq_iff a b

/-- Pullback along the quotient map identifies congruences on the quotient
with congruences on the original algebra containing θ. -/
def quotientOrderIso (θ : Congruence M) : Congruence θ.quotientAlgebra ≃o Set.Ici θ where
  toFun ψ := ⟨comap θ.quotientMap ψ, fun a b hab => by
    rw [comap_apply, (θ.quotientMap_eq_iff a b).mpr hab]⟩
  invFun φ := θ.quotientCongruence φ.val φ.property
  left_inv ψ := by
    apply Congruence.ext
    intro x y
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
    obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
    exact θ.quotientCongruence_apply (comap θ.quotientMap ψ) _ a b
  right_inv φ :=
    Subtype.ext (Congruence.ext fun a b => θ.quotientCongruence_apply φ.val φ.property a b)
  map_rel_iff' := by
    intro ψ χ
    constructor
    · intro h x y
      obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
      obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
      exact @h a b
    · intro h a b
      exact @h (θ.quotientMap a) (θ.quotientMap b)

@[simp]
theorem quotientOrderIso_apply (θ : Congruence M) (ψ : Congruence θ.quotientAlgebra) :
    (θ.quotientOrderIso ψ).val = comap θ.quotientMap ψ :=
  rfl

@[simp]
theorem quotientOrderIso_symm_apply (θ : Congruence M) (φ : Set.Ici θ) :
    θ.quotientOrderIso.symm φ = θ.quotientCongruence φ.val φ.property :=
  rfl

/-- Iterating the quotient by θ and then by φ/θ gives the quotient by φ. -/
noncomputable def quotientQuotientIso (θ φ : Congruence M) (h : θ ≤ φ) :
    AlgIso (θ.quotientCongruence φ h).quotientAlgebra φ.quotientAlgebra :=
  (θ.quotientTo φ h).quotientKerIsoOfSurjective (θ.quotientTo_surjective φ h)

@[simp]
theorem quotientQuotientIso_apply (θ φ : Congruence M) (h : θ ≤ φ) (a : A) :
    θ.quotientQuotientIso φ h ((θ.quotientCongruence φ h).quotientMap (θ.quotientMap a)) =
      φ.quotientMap a :=
  ((θ.quotientTo φ h).quotientKerIsoOfSurjective_apply
    (θ.quotientTo_surjective φ h) (θ.quotientMap a)).trans (θ.quotientTo_apply φ h a)

end UniversalAlgebra.Congruence
