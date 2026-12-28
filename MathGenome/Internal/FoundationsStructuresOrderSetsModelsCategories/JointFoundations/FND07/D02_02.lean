import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PointTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Sobriety

universe u
namespace JointFoundations.FND07
open TopologicalSpace Frames PointTopology
open Specs.JointFoundations.FND07.PointTopology (CompletelyPrimeFilter)

variable {X : Type u} [TopologicalSpace X]

theorem meetingFilter {C : Set X} (h : IsIrreducibleClosed C) :
    CompletelyPrimeFilter {U : Opens X | (C ∩ (U : Set X)).Nonempty} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    exact ⟨x, hx, Opens.mem_top x⟩
  · rintro ⟨x, _, hx⟩
    exact Opens.mem_bot.mp hx
  · rintro U V ⟨x, hx, hu⟩ huv
    exact ⟨x, hx, huv hu⟩
  · intro U V
    exact h.2.2 U V U.isOpen V.isOpen
  · rintro S ⟨x, hx, hs⟩
    obtain ⟨U, hu, hxu⟩ := Opens.mem_sSup.mp hs
    exact ⟨U, hu, x, hx, hxu⟩

private def rejectedUnion (p : Point (Opens X)) : Opens X :=
  sSup {U : Opens X | ¬ p U}

private theorem meetsComplement (p : Point (Opens X)) (U : Opens X) :
    p U ↔ ((rejectedUnion p : Set X)ᶜ ∩ (U : Set X)).Nonempty := by
  constructor
  · intro hu
    by_contra hn
    have hle : U ≤ rejectedUnion p := by
      intro x hx
      by_contra hw
      exact hn ⟨x, hw, hx⟩
    have hp : p (sSup {V : Opens X | ¬ p V}) := OrderHomClass.mono p hle hu
    obtain ⟨V, hv, hpv⟩ := (pointJoin p _).mp hp
    exact hv hpv
  · rintro ⟨x, hx, hu⟩
    by_contra hn
    exact hx (Opens.mem_sSup.mpr ⟨U, hn, hu⟩)

private theorem closedComplement (p : Point (Opens X)) :
    IsIrreducibleClosed (rejectedUnion p : Set X)ᶜ := by
  refine ⟨(rejectedUnion p).isOpen.isClosed_compl, ?_, ?_⟩
  · exact ((meetsComplement p ⊤).mp (by simp)).mono Set.inter_subset_left
  · intro u v hu hv hcu hcv
    let U : Opens X := ⟨u, hu⟩
    let V : Opens X := ⟨v, hv⟩
    apply (meetsComplement p (U ⊓ V)).mp
    rw [map_inf]
    exact ⟨(meetsComplement p U).mpr hcu, (meetsComplement p V).mpr hcv⟩

theorem closedPointEquiv (X : Type u) [TopologicalSpace X] :
    ∃ e : {C : Set X // IsIrreducibleClosed C} ≃ Point (Opens X),
      (∀ C U, e C U ↔ (C.val ∩ (U : Set X)).Nonempty) ∧
      (∀ p, (e.symm p).val = (⋃ U : Opens X, ⋃ (_ : ¬ p U), (U : Set X))ᶜ) := by
  obtain ⟨f, _, hf⟩ := pointFilters (Opens X)
  let toPoint := fun C : {C : Set X // IsIrreducibleClosed C} =>
    f.symm ⟨_, meetingFilter C.property⟩
  have eval (C) (U : Opens X) : toPoint C U ↔ (C.val ∩ (U : Set X)).Nonempty :=
    hf _ U
  let toClosed := fun p : Point (Opens X) =>
    (⟨_, closedComplement p⟩ : {C : Set X // IsIrreducibleClosed C})
  have left : Function.LeftInverse toClosed toPoint := by
    intro C
    apply Subtype.ext
    ext x
    change x ∉ rejectedUnion (toPoint C) ↔ x ∈ C.val
    constructor
    · intro hx
      by_contra hn
      let V : Opens X := ⟨C.valᶜ, C.property.1.isOpen_compl⟩
      apply hx
      refine Opens.mem_sSup.mpr ⟨V, ?_, hn⟩
      intro hv
      obtain ⟨y, hy, hny⟩ := (eval C V).mp hv
      exact hny hy
    · intro hx hw
      obtain ⟨U, hu, hxu⟩ := Opens.mem_sSup.mp hw
      exact hu ((eval C U).mpr ⟨x, hx, hxu⟩)
  have right : Function.RightInverse toClosed toPoint := by
    intro p
    exact FrameHom.ext fun U => propext ((eval (toClosed p) U).trans
      (meetsComplement p U).symm)
  refine ⟨⟨toPoint, toClosed, left, right⟩, eval, ?_⟩
  intro p
  change (rejectedUnion p : Set X)ᶜ = _
  unfold rejectedUnion
  rw [Opens.coe_sSup]
  rfl

end JointFoundations.FND07
