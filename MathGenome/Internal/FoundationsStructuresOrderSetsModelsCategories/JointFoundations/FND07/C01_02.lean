import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.Bounds.Basic

universe u v

namespace JointFoundations.FND07

theorem downLattice :
  ∀ (P : Type u) [PartialOrder P],
    (∀ S : Set P, (∃ A : Down P, (A : Set P) = S) ↔
      ∀ ⦃p q : P⦄, q ≤ p → p ∈ S → q ∈ S) ∧
    (∀ A B : Down P, A ≤ B ↔ (A : Set P) ⊆ B) ∧
    (∀ F : Set (Down P), IsJoin F (sSup F) ∧ IsMeet F (sInf F) ∧
      (↑(sSup F) : Set P) = ⋃ A ∈ F, (A : Set P)) ∧
    (∀ F : Set (Down P), (↑(sInf F) : Set P) = ⋂ A ∈ F, (A : Set P)) := by
  intro P _
  refine ⟨?_, fun _ _ => Iff.rfl, fun F =>
    ⟨isLUB_sSup F, isGLB_sInf F, LowerSet.coe_sSup F⟩, LowerSet.coe_sInf⟩
  intro S
  constructor
  · rintro ⟨A, rfl⟩ p q h hp
    exact A.lower h hp
  · intro h
    exact ⟨⟨S, fun _ _ hle hp => h hle hp⟩, rfl⟩

theorem principalEmbedding :
  ∀ {P : Type u} [PartialOrder P] (p q : P),
    (LowerSet.Iic p : Set P) = principalLower p ∧
    (LowerSet.Iic p ≤ LowerSet.Iic q ↔ p ≤ q) := by
  intro P _ p q
  exact ⟨rfl, LowerSet.Iic_le⟩

theorem principalMeet :
  ∀ {P : Type u} [PartialOrder P] (S : Set P) (m : P),
    IsMeet S m → IsMeet (LowerSet.Iic '' S) (LowerSet.Iic m) := by
  intro P _ S m hm
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact (principalEmbedding m a).2.mpr (hm.1 ha)
  · intro B hB x hx
    exact hm.2 (fun a ha => hB (Set.mem_image_of_mem _ ha) hx)

theorem downExtension :
  ∀ {P : Type u} {L : Type v} [PartialOrder P] [PartialOrder L],
    (∀ S : Set L, ∃ l, IsJoin S l) → ∀ f : P → L, Monotone f →
    ∃ g : Down P → L,
      (∀ A : Down P, IsJoin (f '' (A : Set P)) (g A)) ∧
      (∀ p, g (LowerSet.Iic p) = f p) ∧
      (∀ F : Set (Down P), IsJoin (g '' F) (g (sSup F))) ∧
      ∀ h : Down P → L, (∀ p, h (LowerSet.Iic p) = f p) →
        (∀ F : Set (Down P), IsJoin (h '' F) (h (sSup F))) → h = g := by
  intro P L _ _ joins f hf
  let g : Down P → L := fun A => (joins (f '' (A : Set P))).choose
  have formula (A : Down P) : IsLUB (f '' (A : Set P)) (g A) :=
    (joins _).choose_spec
  refine ⟨g, formula, ?_, ?_, ?_⟩
  · intro p
    apply (formula _).unique
    constructor
    · rintro _ ⟨q, hq, rfl⟩
      exact hf hq
    · intro b hb
      exact hb ⟨p, le_rfl, rfl⟩
  · intro F
    constructor
    · rintro _ ⟨A, hA, rfl⟩
      apply (formula A).2
      rintro _ ⟨p, hp, rfl⟩
      exact (formula _).1 ⟨p, (le_sSup hA : A ≤ sSup F) hp, rfl⟩
    · intro b hb
      apply (formula _).2
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨A, hA, hpA⟩ := LowerSet.mem_sSup_iff.mp hp
      exact le_trans ((formula A).1 ⟨p, hpA, rfl⟩) (hb ⟨A, hA, rfl⟩)
  · intro h hext hjoin
    funext A
    have decomp : sSup (LowerSet.Iic '' (A : Set P)) = A := by
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨p, hp, rfl⟩
        exact LowerSet.Iic_le.mpr hp
      · intro p hp
        exact LowerSet.mem_sSup_iff.mpr ⟨_, ⟨p, hp, rfl⟩, le_rfl⟩
    have hh := hjoin (LowerSet.Iic '' (A : Set P))
    rw [decomp, Set.image_image] at hh
    simp only [hext] at hh
    exact IsLUB.unique hh (formula A)

theorem principalJoinFailure :
  let S : Set (Set (Fin 2)) := {{0}, {1}}
  IsJoin S Set.univ ∧ ¬ IsJoin (LowerSet.Iic '' S) (LowerSet.Iic Set.univ) := by
  dsimp only
  have hu : ({0} : Set (Fin 2)) ⊔ {1} = Set.univ := by
    change ({0} : Set (Fin 2)) ∪ {1} = Set.univ
    apply Set.ext
    intro x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    omega
  constructor
  · exact hu ▸ (isLUB_pair (a := ({0} : Set (Fin 2))) (b := {1}))
  · intro h
    have hmem : (Set.univ : Set (Fin 2)) ∈
        sSup (LowerSet.Iic '' ({{0}, {1}} : Set (Set (Fin 2)))) := by
      rw [IsLUB.sSup_eq h]
      exact LowerSet.mem_Iic_iff.mpr le_rfl
    obtain ⟨_, ⟨a, ha, rfl⟩, hsub⟩ := LowerSet.mem_sSup_iff.mp hmem
    rcases ha with rfl | ha
    · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hsub (Set.mem_univ 1)
      exact absurd this (by decide)
    · obtain rfl := Set.mem_singleton_iff.mp ha
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hsub (Set.mem_univ 0)
      exact absurd this (by decide)

end JointFoundations.FND07
