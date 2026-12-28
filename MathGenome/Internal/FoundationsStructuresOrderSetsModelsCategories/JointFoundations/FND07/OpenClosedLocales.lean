import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.FixedFrame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OpenClosedLocales

open TopologicalSpace
universe u

namespace JointFoundations.FND07.Frames

theorem openSublocale {L : Type u} [Order.Frame L] (a : L) :
    ∃ j : Nucleus L, (∀ x, j x = implication a x) ∧
      ∃ e : Set.range j ≃o Set.Iic a,
        (∀ x, (e x).val = a ⊓ x.val) ∧
        (∀ y, (e.symm y).val = implication a y.val) := by
  have gc := meetAdjunction a
  have extn (x : L) : x ≤ implication a x := (gc x x).mp inf_le_right
  let j : Nucleus L := {
    toFun := implication a
    le_apply' := extn
    idempotent' := by
      intro x
      apply (gc _ _).mp
      have h := (gc _ x).mpr (gc.l_u_le (implication a x))
      simpa only [← inf_assoc, inf_idem] using h
    map_inf' := fun _ _ => gc.u_inf
  }
  have fixed (x : Set.range j) : implication a x.val = x.val :=
    (nucleusFixed j x.val).mp x.property
  let e : Set.range j ≃o Set.Iic a := {
    toFun := fun x => ⟨a ⊓ x.val, show a ⊓ x.val ≤ a from inf_le_left⟩
    invFun := fun y => ⟨implication a y.val, ⟨y.val, rfl⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change implication a (a ⊓ x.val) = x.val
      exact le_antisymm ((gc.monotone_u inf_le_right).trans_eq (fixed x)) (gc.le_u_l _)
    right_inv := by
      intro y
      exact Subtype.ext (le_antisymm (gc.l_u_le y.val) (le_inf y.property (extn y.val)))
    map_rel_iff' := by
      intro x y
      change a ⊓ x.val ≤ a ⊓ y.val ↔ x.val ≤ y.val
      exact ⟨fun h => ((gc _ _).mp (h.trans inf_le_right)).trans_eq (fixed y),
        fun h => inf_le_inf_left a h⟩
  }
  exact ⟨j, fun _ => rfl, e, fun _ => rfl, fun _ => rfl⟩

theorem closedSublocale {L : Type u} [Order.Frame L] (a : L) :
    ∃ j : Nucleus L, (∀ x, j x = a ⊔ x) ∧
      ∃ e : Set.range j ≃o Set.Ici a,
        (∀ x, (e x).val = x.val) ∧ (∀ y, (e.symm y).val = y.val) := by
  let j : Nucleus L := {
    toFun := fun x => a ⊔ x
    le_apply' := fun _ => le_sup_right
    idempotent' := fun _ => sup_le le_sup_left le_rfl
    map_inf' := sup_inf_left a
  }
  have mem (x : L) : x ∈ Set.range j ↔ a ≤ x :=
    (nucleusFixed j x).trans sup_eq_right
  let e : Set.range j ≃o Set.Ici a := {
    toFun := fun x => ⟨x.val, (mem _).mp x.property⟩
    invFun := fun y => ⟨y.val, (mem _).mpr y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl
  }
  exact ⟨j, fun _ => rfl, e, fun _ => rfl, fun _ => rfl⟩

private def traceOpen {X : Type u} [TopologicalSpace X] (S : Set X)
    (V : Opens X) : Opens ↥S :=
  ⟨Subtype.val ⁻¹' (V : Set X), V.isOpen.preimage continuous_subtype_val⟩

private theorem trace_surj {X : Type u} [TopologicalSpace X] (S : Set X)
    (W : Opens ↥S) : ∃ V : Opens X, traceOpen S V = W := by
  obtain ⟨V, ho, hv⟩ := isOpen_induced_iff.mp W.isOpen
  exact ⟨⟨V, ho⟩, SetLike.coe_injective hv⟩

theorem openSubspace {X : Type u} [TopologicalSpace X] (U : Opens X) :
    ∃ e : Set.Iic U ≃o Opens ↥(U : Set X),
      (∀ V, (e V : Set ↥(U : Set X)) = Subtype.val ⁻¹' (V.val : Set X)) ∧
      (∀ W, ((e.symm W).val : Set X) = Subtype.val '' (W : Set ↥(U : Set X))) := by
  let f : Set.Iic U → Opens ↥(U : Set X) := fun V => traceOpen U V.val
  have hf (V W : Set.Iic U) : f V ≤ f W ↔ V ≤ W := by
    constructor
    · intro h
      change V.val ≤ W.val
      intro x hx
      have hv : V.val ≤ U := V.property
      exact h (show (⟨x, hv hx⟩ : ↥(U : Set X)) ∈ f V from hx)
    · intro h x hx
      exact (show V.val ≤ W.val from h) hx
  have hs : Function.Surjective f := by
    intro W
    obtain ⟨V, rfl⟩ := trace_surj _ W
    refine ⟨⟨U ⊓ V, show U ⊓ V ≤ U from inf_le_left⟩, ?_⟩
    apply SetLike.ext
    intro x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  let e := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hs
  refine ⟨e, fun _ => rfl, ?_⟩
  intro W
  obtain ⟨V, rfl⟩ := e.surjective W
  rw [e.symm_apply_apply]
  ext x
  constructor
  · intro hx
    have hv : V.val ≤ U := V.property
    exact ⟨⟨x, hv hx⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem closedSubspace {X : Type u} [TopologicalSpace X] (U : Opens X) :
    ∃ e : Set.Ici U ≃o Opens ↥((U : Set X)ᶜ),
      ∀ V : Opens X, (e ⟨U ⊔ V, show U ≤ U ⊔ V from le_sup_left⟩ : Set ↥((U : Set X)ᶜ)) =
        Subtype.val ⁻¹' (V : Set X) := by
  let S := (U : Set X)ᶜ
  let f : Set.Ici U → Opens ↥S := fun V => traceOpen S V.val
  have hf (V W : Set.Ici U) : f V ≤ f W ↔ V ≤ W := by
    constructor
    · intro h
      change V.val ≤ W.val
      intro x hx
      by_cases hu : x ∈ U
      · exact (show U ≤ W.val from W.property) hu
      · exact h (show (⟨x, hu⟩ : ↥S) ∈ f V from hx)
    · intro h x hx
      exact (show V.val ≤ W.val from h) hx
  have absorb (V : Opens X) :
      f ⟨U ⊔ V, show U ≤ U ⊔ V from le_sup_left⟩ = traceOpen S V := by
    apply SetLike.ext
    intro x
    change x.val ∈ U ∨ x.val ∈ V ↔ x.val ∈ V
    exact or_iff_right x.property
  have hs : Function.Surjective f := by
    intro W
    obtain ⟨V, rfl⟩ := trace_surj _ W
    exact ⟨_, absorb V⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hs, ?_⟩
  intro V
  exact congrArg (fun W : Opens ↥S => (W : Set ↥S)) (absorb V)

end JointFoundations.FND07.Frames
