import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Coordinates
import Mathlib.Logic.Small.Basic

universe s u v w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u}

/-- The binary product on the Cartesian product of the two carriers. -/
def Algebra.binaryProduct {B : Type u} {C : Type v}
    (M : Algebra S B) (N : Algebra S C) : Algebra S (B × C) where
  op σ a := (M.op σ (fun j => (a j).1), N.op σ (fun j => (a j).2))

/-- A nontrivial algebra is subdirectly irreducible when every subdirect
embedding has a coordinate map which is itself an algebra isomorphism.
It suffices to test indices and factors in the universe of the carrier. -/
def Algebra.IsSubdirectlyIrreducible [Nonempty A] (M : Algebra S A) : Prop :=
  Nontrivial A ∧
    ∀ {I : Type u} {B : I → Type u} (N : ∀ i, Algebra S (B i))
      (f : Hom M (Algebra.pi N)), f.IsSubdirectEmbedding →
      ∃ i, ∃ e : AlgIso M (N i), e.toHom = (Hom.piProj N i).comp f

/-- A simple algebra is nontrivial and has only diagonal and total congruences. -/
def Algebra.IsSimple [Nonempty A] (M : Algebra S A) : Prop :=
  Nontrivial A ∧ ∀ θ : Congruence M, θ = ⊥ ∨ θ = ⊤

/-- A directly indecomposable algebra is nontrivial and has no binary product
decomposition with two nontrivial factors. -/
def Algebra.IsDirectlyIndecomposable [Nonempty A] (M : Algebra S A) : Prop :=
  Nontrivial A ∧
    ∀ {B C : Type u} [Nontrivial B] [Nontrivial C] (N : Algebra S B) (P : Algebra S C),
      ¬Nonempty (AlgIso M (N.binaryProduct P))

namespace Congruence

variable {M : Algebra S A}

/-- Complete meet-irreducibility tests all sets of congruences, including the empty set. -/
def IsCompletelyMeetIrreducible (θ : Congruence M) : Prop :=
  ∀ T : Set (Congruence M), sInf T = θ → θ ∈ T

/-- The monolith, when it exists, is the least nonzero congruence. -/
def IsMonolith (θ : Congruence M) : Prop :=
  IsLeast {φ | φ ≠ ⊥} θ

theorem IsCompletelyMeetIrreducible.exists_eq_of_iInf_eq {θ : Congruence M}
    (h : θ.IsCompletelyMeetIrreducible) {I : Sort w} (f : I → Congruence M)
    (hf : (⨅ i, f i) = θ) : ∃ i, f i = θ :=
  h (Set.range f) hf

theorem isCompletelyMeetIrreducible_iff_iInf (θ : Congruence M) :
    θ.IsCompletelyMeetIrreducible ↔
      ∀ {I : Type u} (f : I → Congruence M), (⨅ i, f i) = θ → ∃ i, f i = θ := by
  refine ⟨fun h _ f hf => h.exists_eq_of_iInf_eq f hf, ?_⟩
  intro h T hT
  have hMeet : (⨅ t : T, (t : Congruence M)) = θ := by
    change sInf (Set.range (Subtype.val : T → Congruence M)) = θ
    rwa [Subtype.range_coe_subtype]
  obtain ⟨t, ht⟩ := h (Subtype.val : T → Congruence M) hMeet
  exact ht ▸ t.property

theorem isMonolith_iff (θ : Congruence M) :
    θ.IsMonolith ↔ θ = sInf {φ | φ ≠ ⊥} ∧ θ ≠ ⊥ := by
  constructor
  · intro h
    exact ⟨le_antisymm (le_sInf h.2) (sInf_le h.1), h.1⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, fun _ hφ => sInf_le hφ⟩

end Congruence

private def transportAlgebra {B : Type v} {C : Type w} (N : Algebra S B) (e : B ≃ C) :
    Algebra S C where
  op σ a := e (N.op σ (fun j => e.symm (a j)))

private def transportIso {B : Type v} {C : Type w} (N : Algebra S B) (e : B ≃ C) :
    AlgIso N (transportAlgebra N e) where
  toEquiv := e
  map_op' σ a := by simp [transportAlgebra]

variable {M : Algebra S A} [Nonempty A]

/-- The coordinate criterion applies even when the indices or factors are in different
universes. The distinct coordinate kernels index a smaller family, and each factor
is a surjective image of the original carrier. -/
theorem Algebra.IsSubdirectlyIrreducible.exists_coordinate_iso
    (h : M.IsSubdirectlyIrreducible) {I : Type w} {B : I → Type v}
    (N : ∀ i, Algebra S (B i)) (f : Hom M (Algebra.pi N)) (hf : f.IsSubdirectEmbedding) :
    ∃ i, ∃ e : AlgIso M (N i), e.toHom = (Hom.piProj N i).comp f := by
  classical
  let g (i : I) := (Hom.piProj N i).comp f
  let J := Set.range (fun i => (g i).ker)
  let select (j : J) : I := j.property.choose
  have hker (j : J) : (g (select j)).ker = j.val := j.property.choose_spec
  let smallFactor (i : I) : Small.{u} (B i) := small_of_surjective (hf.2 i)
  let e (i : I) := transportIso (N i) (equivShrink (B i))
  let k (j : J) := (e (select j)).toHom.comp (g (select j))
  have hk : (Hom.piLift k).IsSubdirectEmbedding := by
    apply (Hom.piLift_isSubdirectEmbedding_iff k).2
    refine ⟨?_, fun j => (e (select j)).toEquiv.surjective.comp (hf.2 (select j))⟩
    intro a b hab
    have hDiff : ∃ i, g i a ≠ g i b := by
      by_contra! hEqual
      exact hab (hf.1 (funext hEqual))
    obtain ⟨i, hi⟩ := hDiff
    let j : J := ⟨(g i).ker, i, rfl⟩
    refine ⟨j, fun hEqual => hi ?_⟩
    have hrel : (g (select j)).ker a b := (e (select j)).toEquiv.injective hEqual
    rwa [hker j] at hrel
  obtain ⟨j, iso, hiso⟩ := h.2 _ (Hom.piLift k) hk
  rw [Hom.piProj_comp_piLift] at hiso
  have hinj : Function.Injective (g (select j)) := by
    intro a b hab
    apply iso.toEquiv.injective
    change iso.toHom a = iso.toHom b
    rw [hiso]
    exact congrArg (e (select j)).toEquiv hab
  exact ⟨select j, (g (select j)).toAlgIso ⟨hinj, hf.2 (select j)⟩, rfl⟩

/-- A product decomposition can be tested even when the factors have carriers
in different universes. Each factor is a surjective image of the original carrier. -/
theorem Algebra.IsDirectlyIndecomposable.no_product
    (h : M.IsDirectlyIndecomposable) {B : Type v} {C : Type w} [Nontrivial B] [Nontrivial C]
    (N : Algebra S B) (P : Algebra S C) :
    ¬Nonempty (AlgIso M (N.binaryProduct P)) := by
  rintro ⟨iso⟩
  let : Small.{u} B := small_of_surjective (Prod.fst_surjective.comp iso.toEquiv.surjective)
  let : Small.{u} C := small_of_surjective (Prod.snd_surjective.comp iso.toEquiv.surjective)
  let e := equivShrink B
  let d := equivShrink C
  let : Nontrivial (Shrink.{u} B) := e.injective.nontrivial
  let : Nontrivial (Shrink.{u} C) := d.injective.nontrivial
  let resized : AlgIso (N.binaryProduct P)
      ((transportAlgebra N e).binaryProduct (transportAlgebra P d)) :=
    { toEquiv := Equiv.prodCongr e d
      map_op' := fun σ a => by simp [Algebra.binaryProduct, transportAlgebra] }
  exact h.2 _ _ ⟨(resized.toHom.comp iso.toHom).toAlgIso
    (resized.toEquiv.bijective.comp iso.toEquiv.bijective)⟩

end UniversalAlgebra
