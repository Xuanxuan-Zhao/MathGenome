import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LowerSetArrows
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic

universe u v
namespace JointFoundations.FND07

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

abbrev downPull (f : P →o Q) : CompleteLatticeHom (Down Q) (Down P) :=
  Specs.JointFoundations.FND07.downPull f

@[simp] theorem mem_downPull (f : P →o Q) (U : Down Q) (p : P) :
    p ∈ downPull f U ↔ f p ∈ U := Iff.rfl

theorem downPoint (h : CompleteLatticeHom (Down Q) (Down P)) (p : P) :
    ∃ q : Q, ∀ U : Down Q, p ∈ h U ↔ q ∈ U := by
  let F : Set (Down Q) := {U | p ∈ h U}
  let M := sInf F
  have hp : p ∈ h M := by
    unfold M
    rw [map_sInf, LowerSet.mem_sInf_iff]
    rintro _ ⟨U, hu, rfl⟩
    exact hu
  have dec : sSup (LowerSet.Iic '' (M : Set Q)) = M := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨q, hq, rfl⟩
      exact LowerSet.Iic_le.mpr hq
    · intro q hq
      exact LowerSet.mem_sSup_iff.mpr ⟨_, ⟨q, hq, rfl⟩, le_rfl⟩
  rw [← dec, map_sSup, LowerSet.mem_sSup_iff] at hp
  obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hpq⟩ := hp
  refine ⟨q, fun U => ⟨fun hu => (sInf_le (show U ∈ F from hu) : M ≤ U) hq, ?_⟩⟩
  intro hu
  exact (OrderHomClass.mono h (LowerSet.Iic_le.mpr hu) : h (LowerSet.Iic q) ≤ h U) hpq

theorem downPullBijective (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] :
    Function.Bijective (downPull (P := P) (Q := Q)) := by
  constructor
  · intro f g e
    have le {f g : P →o Q} (e : downPull f = downPull g) (p : P) : f p ≤ g p := by
      change p ∈ downPull f (LowerSet.Iic (g p))
      rw [e]
      exact le_rfl
    exact DFunLike.ext _ _ fun p => le_antisymm (le e p) (le e.symm p)
  · intro h
    choose f hf using downPoint h
    have mono : Monotone f := by
      intro p r hpr
      exact (hf p (LowerSet.Iic (f r))).mp
        ((h _).lower hpr ((hf r (LowerSet.Iic (f r))).mpr le_rfl))
    refine ⟨⟨f, mono⟩, DFunLike.ext _ _ fun U => ?_⟩
    ext p
    exact (hf p U).symm

theorem downPullFinite (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
    [Finite Q] :
    Function.Bijective (fun f : P →o Q => (downPull f).toBoundedLatticeHom) := by
  constructor
  · intro f g e
    apply (downPullBijective P Q).injective
    exact DFunLike.ext _ _ (fun U => DFunLike.congr_fun e U)
  · intro h
    have : Finite (Down Q) := by
      apply Finite.of_injective (fun U : Down Q => (U : Set Q))
      intro U V e
      ext q
      exact Set.ext_iff.mp e q
    have preserve (S : Set (Down Q)) :
        h (sSup S) = sSup (h '' S) ∧ h (sInf S) = sInf (h '' S) := by
      induction S, S.toFinite using Set.Finite.induction_on with
      | empty => simp
      | insert _ _ ih => simp [Set.image_insert_eq, sSup_insert, sInf_insert, ih.1, ih.2]
    let H : CompleteLatticeHom (Down Q) (Down P) :=
      { toFun := h
        map_sSup' := fun S => (preserve S).1
        map_sInf' := fun S => (preserve S).2 }
    obtain ⟨f, hf⟩ := (downPullBijective P Q).surjective H
    exact ⟨f, DFunLike.ext _ _ fun U => DFunLike.congr_fun hf U⟩

theorem downEmptySource (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
    [IsEmpty P] :
    Nonempty (Unique (P →o Q)) ∧
    Nonempty (Unique (CompleteLatticeHom (Down Q) (Down P))) ∧
    Nonempty (Unique (BoundedLatticeMap (Down Q) (Down P))) := by
  let f : P →o Q := ⟨isEmptyElim, fun {p} => isEmptyElim p⟩
  have sub (A B : Down P) : A = B := by
    ext p
    exact isEmptyElim p
  exact ⟨⟨⟨⟨f⟩, fun g => DFunLike.ext _ _ fun p => isEmptyElim p⟩⟩,
    ⟨⟨⟨downPull f⟩, fun g => DFunLike.ext _ _ fun U => sub _ _⟩⟩,
    ⟨⟨⟨(downPull f).toBoundedLatticeHom⟩, fun g => DFunLike.ext _ _ fun U => sub _ _⟩⟩⟩

theorem downEmptyTarget (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
    [Nonempty P] [IsEmpty Q] :
    IsEmpty (P →o Q) ∧ IsEmpty (CompleteLatticeHom (Down Q) (Down P)) ∧
    IsEmpty (BoundedLatticeMap (Down Q) (Down P)) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have noMap (f : P →o Q) : False := isEmptyElim (f p)
  refine ⟨⟨noMap⟩, ⟨fun h => ?_⟩, ⟨fun h => ?_⟩⟩
  · obtain ⟨f, _⟩ := (downPullBijective P Q).surjective h
    exact noMap f
  · obtain ⟨f, _⟩ := (downPullFinite P Q).surjective h
    exact noMap f

end JointFoundations.FND07
