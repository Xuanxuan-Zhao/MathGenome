import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval

noncomputable section
namespace IndexGeometry.AN10.Suspension.Spec
universe u v w

def vanishing (A : Type u) [NonUnitalCStarAlgebra A] (E : Set unitInterval) :
    NonUnitalStarSubalgebra ℂ C(unitInterval, A) where
  carrier := {f | ∀ t ∈ E, f t = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg t ht => by simp [hf t ht, hg t ht]
  mul_mem' := fun hf hg t ht => by simp [hf t ht, hg t ht]
  smul_mem' := fun c f hf t ht => by simp [hf t ht]
  star_mem' := fun hf t ht => by simp [hf t ht]

instance closed_vanishing (A : Type u) [NonUnitalCStarAlgebra A] (E : Set unitInterval) :
    IsClosed (vanishing A E : Set C(unitInterval, A)) := by
  change IsClosed {f : C(unitInterval, A) | ∀ t ∈ E, f t = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval_const t) continuous_const

def SAType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev SA : SAType.{u} := fun A _ => ↥(vanishing A {0, 1})
def CAType := SAType.{u}
abbrev CA : CAType.{u} := fun A _ => ↥(vanishing A {0})

open scoped CStarAlgebra
def mapVanishing (E : Set unitInterval) {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    vanishing A E →⋆ₙₐ[ℂ] vanishing B E where
  toFun f := ⟨⟨fun t => φ (f.val t), (map_continuous φ).comp f.val.continuous⟩,
    fun t ht => (congrArg φ (f.property t ht)).trans (map_zero φ)⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_add φ _ _)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_mul φ _ _)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => map_smul φ _ _)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ => map_star φ _)

def mapSAType := ∀ {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → (SA A →⋆ₙₐ[ℂ] SA B)
abbrev mapSA : mapSAType.{u,v} := mapVanishing {0, 1}

def mapCAType := ∀ {A : Type u} {B : Type v}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → (CA A →⋆ₙₐ[ℂ] CA B)
abbrev mapCA : mapCAType.{u,v} := mapVanishing {0}

def coneInclusionType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], SA A →⋆ₙₐ[ℂ] CA A
abbrev coneInclusion : coneInclusionType.{u} := fun _ _ => {
  toFun := fun f => ⟨f.val, fun t ht => f.property t (Or.inl (Set.mem_singleton_iff.mp ht))⟩
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_star' := fun _ => rfl
}

def evOneType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], CA A →⋆ₙₐ[ℂ] A
abbrev evOne : evOneType.{u} := fun _ _ => {
  toFun := fun f => f.val 1
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  map_star' := fun _ => rfl
}

def IsExtensionType := ∀ {J : Type u} {A : Type v} {B : Type w}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (J →⋆ₙₐ[ℂ] A) → (A →⋆ₙₐ[ℂ] B) → Prop
abbrev IsExtension : IsExtensionType.{u,v,w} := fun ι π =>
  Function.Injective ι ∧ Set.range ι = {a | π a = 0} ∧ Function.Surjective π

def imageEquivType := ∀ {J : Type u} {A : Type v} {B : Type w}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}, IsExtension ι π → (J ≃ᵢ Set.range ι)
abbrev imageEquiv : imageEquivType.{u,v,w} := fun h =>
  (NonUnitalStarAlgHom.isometry _ h.1).isometryEquivOnRange

def QType := ∀ (D : Type u) [CStarAlgebra D] (n : ℕ),
  CStarMatrix (Fin (n+n)) (Fin (n+n)) D
abbrev Q : QType.{u} := fun _ _ n =>
  CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin (n+n) => if i.val < n then 1 else 0)

def zType := C(unitInterval, ℂ)
abbrev z : zType :=
  ⟨fun t => Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ)), by fun_prop⟩

end IndexGeometry.AN10.Suspension.Spec
