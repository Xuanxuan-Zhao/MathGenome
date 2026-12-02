import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CoreRetraction
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

namespace TopicsUA.CSP

universe u v w

namespace RelStructure

variable {L : Signature.{u}}

/-- An endomorphism is a homomorphism from a structure to itself. -/
abbrev Endomorphism (A : RelStructure.{u, v} L) := A.Hom A

/-- An automorphism is a carrier permutation preserving the relations in both directions. -/
def IsAutomorphism (A : RelStructure.{u, v} L) (f : A.Carrier → A.Carrier) : Prop :=
  ∃ e : A.Carrier ≃ A.Carrier,
    (e : A.Carrier → A.Carrier) = f ∧ A.IsHom A e ∧ A.IsHom A e.symm

/-- A permutation preserving the relations of a finite structure preserves them
also in reverse, since it maps each finite table injectively into itself. -/
theorem Endomorphism.isAutomorphism_of_bijective {A : RelStructure.{u, v} L}
    [Fintype A.Carrier] (f : A.Endomorphism) (hf : Function.Bijective f.val) :
    A.IsAutomorphism f.val := by
  let e := Equiv.ofBijective f.val hf
  refine ⟨e, rfl, f.property, ?_⟩
  intro s x hx
  let mapTuple : A.Rel s → A.Rel s :=
    fun y => ⟨e ∘ y.val, f.property s y.val y.property⟩
  have hinj : Function.Injective mapTuple := by
    intro y z h
    apply Subtype.ext
    funext j
    exact e.injective (congrFun (congrArg Subtype.val h) j)
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj ⟨x, hx⟩
  have hyx : e ∘ y.val = x := congrArg Subtype.val hy
  have hback : e.symm ∘ x = y.val := by
    rw [← hyx]
    funext j
    exact e.symm_apply_apply (y.val j)
  rw [hback]
  exact y.property

end RelStructure

namespace Instance

/-- Postcomposition by a template homomorphism transports a satisfying assignment. -/
theorem Satisfies.comp_hom {L : Signature.{u}} {I : Instance L}
    {A : Template.{u, v} L} {B : Template.{u, w} L}
    {a : I.Assignment A} (ha : I.Satisfies A a)
    {f : A.Carrier → B.Carrier} (hf : A.toRelStructure.IsHom B.toRelStructure f) :
    I.Satisfies B (f ∘ a) := by
  intro c hc
  exact hf c.1 (a ∘ c.2) (ha c hc)

end Instance

namespace Template

variable {L : Signature.{u}}

/-- A finite template is a core if every endomorphism is an automorphism. -/
def IsCore (D : Template.{u, v} L) : Prop :=
  ∀ f : D.toRelStructure.Endomorphism, D.toRelStructure.IsAutomorphism f.val

/-- Restrict each relation table to the tuples on a nonempty subset. -/
noncomputable def induced (D : Template.{u, v} L) (S : Set D.Carrier)
    (hS : S.Nonempty) : Template.{u, v} L :=
  Specs.inducedTemplate D S hS

theorem induced_inclusion (D : Template.{u, v} L) {S : Set D.Carrier} (hS : S.Nonempty) :
    (D.induced S hS).toRelStructure.IsHom D.toRelStructure Subtype.val :=
  fun _ _ hx => hx

private theorem exists_minimum_range (D : Template.{u, v} L) :
    ∃ f : D.toRelStructure.Endomorphism, ∀ g : D.toRelStructure.Endomorphism,
      Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val) := by
  classical
  let size (f : D.toRelStructure.Endomorphism) := Nat.card (Set.range f.val)
  let e : D.toRelStructure.Endomorphism := ⟨id, fun _ _ hx => hx⟩
  have hex : ∃ n, ∃ f, size f = n := ⟨size e, e, rfl⟩
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  refine ⟨f, fun g => ?_⟩
  change size f ≤ size g
  calc
    size f = Nat.find hex := hf
    _ ≤ size g := Nat.find_min' hex ⟨g, rfl⟩

private theorem surjective_on_minimum_image (D : Template.{u, v} L)
    (f : D.toRelStructure.Endomorphism)
    (hf : ∀ g : D.toRelStructure.Endomorphism,
      Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val)) :
    let C := D.induced (Set.range f.val) (Set.range_nonempty f.val)
    ∀ g : C.toRelStructure.Endomorphism, Function.Surjective g.val := by
  dsimp only
  intro g
  let h : D.toRelStructure.Endomorphism :=
    ⟨fun x => (g.val (Set.rangeFactorization f.val x)).val, by
      intro s x hx
      exact g.property s (Set.rangeFactorization f.val ∘ x) (f.property s x hx)⟩
  have hsub : Set.range h.val ⊆ Set.range f.val := by
    rintro _ ⟨x, rfl⟩
    exact (g.val (Set.rangeFactorization f.val x)).property
  have honto : Function.Surjective (Set.inclusion hsub) :=
    ((Set.inclusion_injective hsub).bijective_of_nat_card_le (hf h)).surjective
  intro y
  obtain ⟨z, hz⟩ := honto y
  obtain ⟨x, hx⟩ := z.property
  exact ⟨Set.rangeFactorization f.val x,
    Subtype.ext (hx.trans (congrArg Subtype.val hz))⟩

/-- Every template retracts onto the induced core on a smallest endomorphism
image, and an instance in the common signature is satisfiable in either
template exactly when it is satisfiable in the other. -/
theorem exists_core_retract (D : Template.{u, v} L) :
    ∃ f : D.toRelStructure.Endomorphism,
      (∀ g : D.toRelStructure.Endomorphism,
        Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val)) ∧
      let C := D.induced (Set.range f.val) (Set.range_nonempty f.val)
      C.IsCore ∧ C.toRelStructure.IsHom D.toRelStructure Subtype.val ∧
        ∃ r : D.toRelStructure.Hom C.toRelStructure,
          Function.LeftInverse r.val Subtype.val ∧
            ∀ I : Instance L, I.Satisfiable C ↔ I.Satisfiable D := by
  obtain ⟨f, hf⟩ := exists_minimum_range D
  have honto := surjective_on_minimum_image D f hf
  let C := D.induced (Set.range f.val) (Set.range_nonempty f.val)
  have hcore : C.IsCore := by
    intro g
    exact g.isAutomorphism_of_bijective (Finite.surjective_iff_bijective.mp (honto g))
  let restrict : C.toRelStructure.Endomorphism :=
    ⟨fun x => Set.rangeFactorization f.val x.val, by
      intro s x hx
      exact f.property s (Subtype.val ∘ x) hx⟩
  obtain ⟨e, he, _, heInv⟩ := hcore restrict
  let r : D.toRelStructure.Hom C.toRelStructure :=
    ⟨e.symm ∘ Set.rangeFactorization f.val, by
      intro s x hx
      exact heInv s (Set.rangeFactorization f.val ∘ x) (f.property s x hx)⟩
  have hr : Function.LeftInverse r.val Subtype.val := by
    intro x
    change e.symm (restrict.val x) = x
    rw [← he]
    exact e.symm_apply_apply x
  have hinc := D.induced_inclusion (Set.range_nonempty f.val)
  refine ⟨f, hf, hcore, hinc, r, hr, fun I => ?_⟩
  exact ⟨fun ⟨a, ha⟩ => ⟨_, ha.comp_hom hinc⟩, fun ⟨a, ha⟩ => ⟨_, ha.comp_hom r.property⟩⟩

end Template

end TopicsUA.CSP
