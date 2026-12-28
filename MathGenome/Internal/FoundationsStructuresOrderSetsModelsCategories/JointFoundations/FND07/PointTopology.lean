import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Frames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PointTopology

universe u
namespace JointFoundations.FND07.PointTopology
open JointFoundations.FND07.Frames TopologicalSpace
open Specs.JointFoundations.FND07.PointTopology (CompletelyPrimeFilter pointTopology)

variable {L : Type u} [Order.Frame L]

theorem pointJoin (p : Point L) (S : Set L) :
    p (sSup S) ↔ ∃ a ∈ S, p a := by
  rw [map_sSup, sSup_Prop_eq, Set.exists_mem_image]

private theorem fiber (p : Point L) : CompletelyPrimeFilter {a | p a} := by
  change p ⊤ ∧ ¬ p ⊥ ∧ (∀ a b, p a → a ≤ b → p b) ∧
    (∀ a b, p a → p b → p (a ⊓ b)) ∧ ∀ S, p (sSup S) → ∃ a ∈ S, p a
  refine ⟨by simp, by simp, fun _ _ ha h => (OrderHomClass.mono p h) ha,
    ?_, fun S => (pointJoin p S).mp⟩
  intro a b ha hb
  rw [map_inf]
  exact ⟨ha, hb⟩

private def characteristic (F : {F : Set L // CompletelyPrimeFilter F}) : Point L where
  toFun a := a ∈ F.val
  map_top' := propext (iff_true_intro F.property.1)
  map_inf' a b := by
    obtain ⟨_, _, up, meet, _⟩ := F.property
    exact propext ⟨fun h => ⟨up _ _ h inf_le_left, up _ _ h inf_le_right⟩,
      fun h => meet a b h.1 h.2⟩
  map_sSup' S := by
    obtain ⟨_, _, up, _, prime⟩ := F.property
    apply propext
    rw [sSup_Prop_eq, Set.exists_mem_image]
    exact ⟨prime S, fun ⟨a, ha, h⟩ => up a _ h (le_sSup ha)⟩

theorem pointFilters (L : Type u) [Order.Frame L] :
    ∃ e : Point L ≃ {F : Set L // CompletelyPrimeFilter F},
      (∀ p a, a ∈ (e p).val ↔ p a) ∧
      (∀ F a, e.symm F a ↔ a ∈ F.val) := by
  let e : Point L ≃ {F : Set L // CompletelyPrimeFilter F} :=
    { toFun := fun p => ⟨{a | p a}, fiber p⟩
      invFun := characteristic
      left_inv := fun _ => FrameHom.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact ⟨e, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem sigmaUnion (V : Set (Set (Point L))) (h : V ⊆ Set.range sigma) :
    ⋃₀ V = sigma (sSup (sigma ⁻¹' V)) := by
  apply Set.ext
  intro p
  change p ∈ ⋃₀ V ↔ p (sSup (sigma ⁻¹' V))
  rw [Set.mem_sUnion, pointJoin]
  constructor
  · rintro ⟨U, hU, hp⟩
    obtain ⟨a, rfl⟩ := h hU
    exact ⟨a, hU, hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨sigma a, ha, hp⟩

private theorem sigmaTop : sigma (⊤ : L) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  change p ⊤
  simp

private theorem sigmaInf (a b : L) : sigma (a ⊓ b) = sigma a ∩ sigma b :=
  Set.ext fun p => Iff.of_eq (map_inf p a b)

theorem sigmaOpen (U : Set (Point L)) :
    @IsOpen _ (pointTopology L) U ↔ ∃ a : L, sigma a = U := by
  change GenerateOpen (Set.range sigma) U ↔ U ∈ Set.range sigma
  refine ⟨?_, GenerateOpen.basic U⟩
  intro h
  induction h with
  | basic _ h => exact h
  | univ => exact ⟨⊤, sigmaTop⟩
  | inter _ _ _ _ hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a ⊓ b, sigmaInf a b⟩
  | sUnion V _ ih => exact ⟨_, (sigmaUnion V (fun _ h => ih _ h)).symm⟩

theorem sigmaSurjection (L : Type u) [Order.Frame L] :
    letI := pointTopology L
    ∃ f : FrameHom L (Opens (Point L)), Function.Surjective f ∧
      ∀ a, (f a : Set (Point L)) = sigma a := by
  let _ := pointTopology L
  let g : L → Opens (Point L) := fun a => ⟨sigma a, (sigmaOpen _).mpr ⟨a, rfl⟩⟩
  let f : FrameHom L (Opens (Point L)) :=
    { toFun := g
      map_top' := Opens.ext sigmaTop
      map_inf' := fun a b => Opens.ext (sigmaInf a b)
      map_sSup' := by
        intro S
        apply Opens.ext
        apply Set.ext
        intro p
        change p (sSup S) ↔ p ∈ sSup (g '' S)
        rw [pointJoin, Opens.mem_sSup, Set.exists_mem_image]
        rfl }
  refine ⟨f, ?_, fun _ => rfl⟩
  intro U
  obtain ⟨a, ha⟩ := (sigmaOpen _).mp U.isOpen
  exact ⟨a, Opens.ext ha⟩

end JointFoundations.FND07.PointTopology
