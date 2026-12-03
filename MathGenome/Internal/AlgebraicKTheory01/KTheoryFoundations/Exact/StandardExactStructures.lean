import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ExactStructure
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations.ExactStructure

noncomputable section

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u}

section Additive

variable [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

private theorem split_mono_id (X : E) :
    ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) (𝟙 X) := by
  refine ⟨0, 0, by simp, ⟨?_⟩⟩
  exact ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance) (isZero_zero E)

private theorem split_epi_id (X : E) :
    ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) (𝟙 X) := by
  refine ⟨0, 0, by simp, ⟨?_⟩⟩
  exact ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero E) (by dsimp; infer_instance)

private theorem split_mono_comp {X Y Z : E} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) i)
    (hj : ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) j) :
    ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) (i ≫ j) := by
  obtain ⟨U, p, hp, ⟨s⟩⟩ := hi
  obtain ⟨V, q, hq, ⟨t⟩⟩ := hj
  have hs : s.r ≫ i + p ≫ s.s = 𝟙 Y := s.id
  have ht : t.r ≫ j + q ≫ t.s = 𝟙 Z := t.id
  have si : i ≫ s.r = 𝟙 X := s.f_r
  have sp : s.s ≫ p = 𝟙 U := s.s_g
  have tj : j ≫ t.r = 𝟙 Y := t.f_r
  have tq : t.s ≫ q = 𝟙 V := t.s_g
  have tr : t.s ≫ t.r = 0 := t.s_r
  refine ⟨U ⊞ V, biprod.lift (t.r ≫ p) q, ?_, ⟨?_⟩⟩
  · apply biprod.hom_ext <;> simp [Category.assoc, reassoc_of% tj, hp, hq]
  · refine { r := t.r ≫ s.r, s := biprod.desc (s.s ≫ j) t.s,
             f_r := ?_, s_g := ?_, id := ?_ }
    · change (i ≫ j) ≫ t.r ≫ s.r = 𝟙 X
      simp [Category.assoc, reassoc_of% tj, si]
    · change biprod.desc (s.s ≫ j) t.s ≫ biprod.lift (t.r ≫ p) q = 𝟙 _
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [Category.assoc, sp, tq, reassoc_of% tj, reassoc_of% tr, hq]
    · change (t.r ≫ s.r) ≫ (i ≫ j) +
          biprod.lift (t.r ≫ p) q ≫ biprod.desc (s.s ≫ j) t.s = 𝟙 Z
      simpa only [biprod.lift_desc, Category.assoc, Preadditive.comp_add,
        Preadditive.add_comp, Category.id_comp, Category.comp_id, add_assoc] using
        calc
          t.r ≫ (s.r ≫ i + p ≫ s.s) ≫ j + q ≫ t.s = t.r ≫ j + q ≫ t.s := by rw [hs]; simp
          _ = 𝟙 Z := ht

private theorem split_epi_comp {X Y Z : E} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) p)
    (hq : ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) q) :
    ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) (p ≫ q) := by
  obtain ⟨U, i, hi, ⟨s⟩⟩ := hp
  obtain ⟨V, j, hj, ⟨t⟩⟩ := hq
  have hs : s.r ≫ i + p ≫ s.s = 𝟙 X := s.id
  have ht : t.r ≫ j + q ≫ t.s = 𝟙 Y := t.id
  have si : i ≫ s.r = 𝟙 U := s.f_r
  have sp : s.s ≫ p = 𝟙 Y := s.s_g
  have sr : s.s ≫ s.r = 0 := s.s_r
  have tj : j ≫ t.r = 𝟙 V := t.f_r
  have tq : t.s ≫ q = 𝟙 Z := t.s_g
  refine ⟨U ⊞ V, biprod.desc i (j ≫ s.s), ?_, ⟨?_⟩⟩
  · apply biprod.hom_ext' <;> simp [Category.assoc, reassoc_of% sp, reassoc_of% hi, hj]
  · refine { r := biprod.lift s.r (p ≫ t.r), s := t.s ≫ s.s,
             f_r := ?_, s_g := ?_, id := ?_ }
    · change biprod.desc i (j ≫ s.s) ≫ biprod.lift s.r (p ≫ t.r) = 𝟙 _
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [Category.assoc, si, sr, reassoc_of% sp, tj, reassoc_of% hi]
    · change (t.s ≫ s.s) ≫ (p ≫ q) = 𝟙 Z
      simp [Category.assoc, reassoc_of% sp, tq]
    · change biprod.lift s.r (p ≫ t.r) ≫ biprod.desc i (j ≫ s.s) +
          (p ≫ q) ≫ (t.s ≫ s.s) = 𝟙 X
      simpa only [biprod.lift_desc, Category.assoc, Preadditive.comp_add,
        Preadditive.add_comp, Category.id_comp, Category.comp_id, add_assoc] using
        calc
          s.r ≫ i + p ≫ (t.r ≫ j + q ≫ t.s) ≫ s.s = s.r ≫ i + p ≫ s.s := by rw [ht]; simp
          _ = 𝟙 X := hs

private theorem split_mono_pushout {X Y X' : E} {i : X ⟶ Y}
    (hi : ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) i)
    (f : X ⟶ X') :
    ∃ (P : E) (j : Y ⟶ P) (i' : X' ⟶ P), IsPushout i f j i' ∧
      ExactStructureData.IsFirstLeg (fun S : ShortComplex E => Nonempty S.Splitting) i' := by
  obtain ⟨Z, p, hp, ⟨s⟩⟩ := hi
  have hs : s.r ≫ i + p ≫ s.s = 𝟙 Y := s.id
  have si : i ≫ s.r = 𝟙 X := s.f_r
  have sp : s.s ≫ p = 𝟙 Z := s.s_g
  have sr : s.s ≫ s.r = 0 := s.s_r
  let j : Y ⟶ X' ⊞ Z := biprod.lift (s.r ≫ f) p
  refine ⟨X' ⊞ Z, j, biprod.inl, ?_, Z, biprod.snd, by simp,
    ⟨ShortComplex.Splitting.ofHasBinaryBiproduct X' Z⟩⟩
  refine IsPushout.mk' ?_ ?_ ?_
  · apply biprod.hom_ext <;> simp [j, Category.assoc, reassoc_of% si, hp]
  · intro T a b h₁ h₂
    refine biprod.hom_ext' _ _ h₂ ?_
    have hj : s.s ≫ j = biprod.inr := by
      apply biprod.hom_ext <;> simp [j, Category.assoc, reassoc_of% sr, sp]
    simp only [← hj, Category.assoc, h₁]
  · intro T a b hab
    refine ⟨biprod.desc b (s.s ≫ a), ?_, by simp⟩
    simp only [j, biprod.lift_desc, Category.assoc, ← hab]
    simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using
      congrArg (fun k => k ≫ a) hs

private theorem split_epi_pullback {Y Z Z' : E} {p : Y ⟶ Z}
    (hp : ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) p)
    (f : Z' ⟶ Z) :
    ∃ (P : E) (q : P ⟶ Y) (p' : P ⟶ Z'), IsPullback q p' p f ∧
      ExactStructureData.IsSecondLeg (fun S : ShortComplex E => Nonempty S.Splitting) p' := by
  obtain ⟨X, i, hi, ⟨s⟩⟩ := hp
  have hs : s.r ≫ i + p ≫ s.s = 𝟙 Y := s.id
  have si : i ≫ s.r = 𝟙 X := s.f_r
  have sp : s.s ≫ p = 𝟙 Z := s.s_g
  have sr : s.s ≫ s.r = 0 := s.s_r
  let q : X ⊞ Z' ⟶ Y := biprod.desc i (f ≫ s.s)
  refine ⟨X ⊞ Z', q, biprod.snd, ?_, X, biprod.inl, by simp,
    ⟨ShortComplex.Splitting.ofHasBinaryBiproduct X Z'⟩⟩
  refine IsPullback.mk' ?_ ?_ ?_
  · apply biprod.hom_ext' <;> simp [q, Category.assoc, sp, hi]
  · intro T a b h₁ h₂
    refine biprod.hom_ext _ _ ?_ h₂
    have hq : q ≫ s.r = biprod.fst := by
      apply biprod.hom_ext' <;> simp [q, Category.assoc, sr, si]
    simp only [← hq, ← Category.assoc, h₁]
  · intro T a b hab
    refine ⟨biprod.lift (a ≫ s.r) b, ?_, by simp⟩
    simp only [q, biprod.lift_desc, ← Category.assoc, ← hab]
    simpa only [Preadditive.comp_add, Category.assoc, Category.comp_id] using
      congrArg (fun k => a ≫ k) hs

/-- The exact structure with all split short complexes as conflations. -/
def splitExactStructure (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] :
    ExactStructure E where
  IsConflation S := Nonempty S.Splitting
  isKernel := fun {_} ⟨s⟩ => ⟨s.fIsKernel⟩
  isCokernel := fun {_} ⟨s⟩ => ⟨s.gIsCokernel⟩
  conflation_of_iso := fun {_ _} e ⟨s⟩ => ⟨s.ofIso e⟩
  admissibleMono_id := split_mono_id
  admissibleEpi_id := split_epi_id
  admissibleMono_comp := @split_mono_comp E _ _ _
  admissibleEpi_comp := @split_epi_comp E _ _ _
  admissibleMono_pushout := @split_mono_pushout E _ _ _
  admissibleEpi_pullback := @split_epi_pullback E _ _ _

theorem split_exactStructure_exists (E : Type u) [Category.{v} E] [Preadditive E]
    [HasFiniteBiproducts E] :
    ∃ A : ExactStructure E, ∀ S : ShortComplex E, A.IsConflation S ↔ Nonempty S.Splitting :=
  ⟨splitExactStructure E, fun _ => Iff.rfl⟩

variable (A : ExactStructure E)

/-- The standard split pair belongs to every exact structure. -/
theorem biprod_isConflation (X Y : E) :
    A.IsConflation (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd (by simp)) := by
  let S := ShortComplex.mk (0 : 0 ⟶ Y) (𝟙 Y) (by simp)
  have hS : A.IsConflation S :=
    A.conflation_of_isKernel (S := S) (A.admissibleEpi_id Y)
      (ShortComplex.Splitting.ofIsZeroOfIsIso S (isZero_zero E) (by dsimp [S]; infer_instance)).fIsKernel
  have h : A.AdmissibleMono (0 : 0 ⟶ Y) := A.admissibleMono_f hS
  have sq : IsPushout (0 : 0 ⟶ Y) (0 : 0 ⟶ X)
      (biprod.inr : Y ⟶ X ⊞ Y) biprod.inl := by
    refine IsPushout.mk' (by simp) (fun _ _ _ h₁ h₂ => biprod.hom_ext' _ _ h₂ h₁) ?_
    intro T a b _
    exact ⟨biprod.desc b a, by simp, by simp⟩
  exact A.conflation_of_isCokernel (A.admissibleMono_of_isPushout h sq)
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).gIsCokernel

/-- All split short complexes belong to every exact structure. -/
theorem split_isConflation {S : ShortComplex E} (hS : Nonempty S.Splitting) :
    A.IsConflation S := by
  obtain ⟨s⟩ := hS
  let T := ShortComplex.mk (biprod.inl : S.X₁ ⟶ S.X₁ ⊞ S.X₃) biprod.snd (by simp)
  have e : T ≅ S := by
    refine ShortComplex.isoMk (Iso.refl _) s.isoBinaryBiproduct.symm (Iso.refl _) ?_ ?_
    · change 𝟙 _ ≫ S.f = biprod.inl ≫ biprod.desc S.f s.s
      simp
    · change biprod.desc S.f s.s ≫ S.g = biprod.snd ≫ 𝟙 _
      apply biprod.hom_ext' <;> simp [S.zero, s.s_g]
  exact A.conflation_of_iso e (A.biprod_isConflation S.X₁ S.X₃)

end Additive

section Abelian

variable [Category.{v} E] [Abelian E]

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem usual_mono_iff {X Y : E} (i : X ⟶ Y) :
    ExactStructureData.IsFirstLeg (fun S : ShortComplex E => S.ShortExact) i ↔ Mono i := by
  constructor
  · rintro ⟨Z, p, w, h⟩
    exact h.mono_f
  · intro hi
    exact ⟨cokernel i, cokernel.π i, cokernel.condition i,
      ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) hi inferInstance⟩

private theorem usual_epi_iff {Y Z : E} (p : Y ⟶ Z) :
    ExactStructureData.IsSecondLeg (fun S : ShortComplex E => S.ShortExact) p ↔ Epi p := by
  constructor
  · rintro ⟨X, i, w, h⟩
    exact h.epi_g
  · intro hp
    exact ⟨kernel p, kernel.ι p, kernel.condition p,
      ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance hp⟩

/-- The usual exact structure of an abelian category. -/
def abelianExactStructure (E : Type u) [Category.{v} E] [Abelian E] : ExactStructure E where
  IsConflation S := S.ShortExact
  isKernel := fun {_} h => ⟨h.fIsKernel⟩
  isCokernel := fun {_} h => ⟨h.gIsCokernel⟩
  conflation_of_iso := fun {_ _} e h => ShortComplex.shortExact_of_iso e h
  admissibleMono_id X := (usual_mono_iff (𝟙 X)).2 inferInstance
  admissibleEpi_id X := (usual_epi_iff (𝟙 X)).2 inferInstance
  admissibleMono_comp {X Y Z i j} hi hj := by
    have := (usual_mono_iff i).1 hi
    have := (usual_mono_iff j).1 hj
    exact (usual_mono_iff (i ≫ j)).2 inferInstance
  admissibleEpi_comp {X Y Z p q} hp hq := by
    have := (usual_epi_iff p).1 hp
    have := (usual_epi_iff q).1 hq
    exact (usual_epi_iff (p ≫ q)).2 inferInstance
  admissibleMono_pushout {X Y X' i} hi f := by
    have := (usual_mono_iff i).1 hi
    exact ⟨pushout i f, pushout.inl _ _, pushout.inr _ _, IsPushout.of_hasPushout i f,
      (usual_mono_iff _).2 inferInstance⟩
  admissibleEpi_pullback {Y Z Z' p} hp f := by
    have := (usual_epi_iff p).1 hp
    exact ⟨pullback p f, pullback.fst _ _, pullback.snd _ _, IsPullback.of_hasPullback p f,
      (usual_epi_iff _).2 inferInstance⟩

theorem abelian_exactStructure_exists (E : Type u) [Category.{v} E] [Abelian E] :
    ∃ A : ExactStructure E, ∀ S : ShortComplex E, A.IsConflation S ↔ S.ShortExact :=
  ⟨abelianExactStructure E, fun _ => Iff.rfl⟩

end Abelian

section ExactFunctors

variable {D : Type u'} [Category.{v} E] [Category.{v'} D]
  [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]

private theorem pullback_biprod_map {Y Z : E} (p : Y ⟶ Z) (X : E) :
    IsPullback (biprod.fst : Y ⊞ X ⟶ Y) (biprod.map p (𝟙 X)) p biprod.fst := by
  refine IsPullback.mk' (by simp) ?_ ?_
  · intro T a b ha hb
    refine biprod.hom_ext _ _ ha ?_
    simpa using congrArg (fun k => k ≫ (biprod.snd : Z ⊞ X ⟶ X)) hb
  · intro T a b hab
    refine ⟨biprod.lift a (b ≫ biprod.snd), by simp, ?_⟩
    apply biprod.hom_ext
    · simpa using hab
    · simp

private theorem pushout_biprod_map {X Y : E} (i : X ⟶ Y) (Z : E) :
    IsPushout i (biprod.inl : X ⟶ X ⊞ Z) biprod.inl (biprod.map i (𝟙 Z)) := by
  refine IsPushout.mk' (by simp) ?_ ?_
  · intro T a b ha hb
    refine biprod.hom_ext' _ _ ha ?_
    simpa using congrArg (fun k => (biprod.inr : Z ⟶ X ⊞ Z) ≫ k) hb
  · intro T a b hab
    refine ⟨biprod.desc a (biprod.inr ≫ b), by simp, ?_⟩
    apply biprod.hom_ext'
    · simpa using hab
    · simp

private theorem admissible_desc (A : ExactStructure E) {Y Z X : E} {p : Y ⟶ Z}
    (hp : A.AdmissibleEpi p) (f : X ⟶ Z) :
    A.AdmissibleEpi (biprod.desc p (-f)) := by
  have h₁ := A.admissibleEpi_of_isPullback hp (pullback_biprod_map p X)
  let S := ShortComplex.mk (biprod.lift f (𝟙 X)) (biprod.desc (𝟙 Z) (-f)) (by simp)
  have hS : A.IsConflation S := by
    apply A.split_isConflation
    refine ⟨{ r := biprod.snd, s := biprod.inl, f_r := ?_, s_g := ?_, id := ?_ }⟩
    · simp [S]
    · simp [S]
    · change biprod.snd ≫ biprod.lift f (𝟙 X) +
        biprod.desc (𝟙 Z) (-f) ≫ biprod.inl = 𝟙 (Z ⊞ X)
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [Preadditive.add_comp, Preadditive.comp_add]
  have h₂ := A.admissibleEpi_g hS
  have h := A.admissibleEpi_comp h₁ h₂
  change A.AdmissibleEpi (biprod.map p (𝟙 X) ≫ biprod.desc (𝟙 Z) (-f)) at h
  convert h using 1
  apply biprod.hom_ext' <;> simp

private theorem admissible_lift (A : ExactStructure E) {X Y Z : E} {i : X ⟶ Y}
    (hi : A.AdmissibleMono i) (f : X ⟶ Z) :
    A.AdmissibleMono (biprod.lift i (-f)) := by
  have h₂ := A.admissibleMono_of_isPushout hi (pushout_biprod_map i Z)
  let S := ShortComplex.mk (biprod.lift (𝟙 X) (-f)) (biprod.desc f (𝟙 Z)) (by simp)
  have hS : A.IsConflation S := by
    apply A.split_isConflation
    refine ⟨{ r := biprod.fst, s := biprod.inr, f_r := ?_, s_g := ?_, id := ?_ }⟩
    · simp [S]
    · simp [S]
    · change biprod.fst ≫ biprod.lift (𝟙 X) (-f) +
        biprod.desc f (𝟙 Z) ≫ biprod.inr = 𝟙 (X ⊞ Z)
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [Preadditive.add_comp, Preadditive.comp_add]
  have h₁ := A.admissibleMono_f hS
  have h := A.admissibleMono_comp h₁ h₂
  change A.AdmissibleMono (biprod.lift (𝟙 X) (-f) ≫ biprod.map i (𝟙 Z)) at h
  convert h using 1
  apply biprod.hom_ext <;> simp

private theorem comp_desc_eq_zero_iff {T Y X Z : E} (k : T ⟶ Y ⊞ X)
    (p : Y ⟶ Z) (f : X ⟶ Z) :
    k ≫ biprod.desc p (-f) = 0 ↔ (k ≫ biprod.fst) ≫ p = (k ≫ biprod.snd) ≫ f := by
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
    Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]

private theorem lift_comp_eq_zero_iff {T Y Z X : E} (k : Y ⊞ Z ⟶ T)
    (i : X ⟶ Y) (f : X ⟶ Z) :
    biprod.lift i (-f) ≫ k = 0 ↔ i ≫ biprod.inl ≫ k = f ≫ biprod.inr ≫ k := by
  rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
    Preadditive.neg_comp, ← sub_eq_add_neg, sub_eq_zero]

namespace IsExactFunctor

variable {A : ExactStructure E} {B : ExactStructure D} {F : E ⥤ D}

theorem map_admissible_mono (hF : A.IsExactFunctor B F) {X Y : E} {i : X ⟶ Y}
    (hi : A.AdmissibleMono i) : B.AdmissibleMono (F.map i) :=
  hF.map_admissibleMono hi

theorem map_admissible_epi (hF : A.IsExactFunctor B F) {X Y : E} {p : X ⟶ Y}
    (hp : A.AdmissibleEpi p) : B.AdmissibleEpi (F.map p) :=
  hF.map_admissibleEpi hp

/-- The image of a pullback of an admissible epimorphism is a pullback. -/
theorem map_admissible_pullback (hF : A.IsExactFunctor B F) {Y Z X P : E}
    {p : Y ⟶ Z} {f : X ⟶ Z} {q : P ⟶ Y} {p' : P ⟶ X}
    (hp : A.AdmissibleEpi p) (sq : IsPullback q p' p f) :
    IsPullback (F.map q) (F.map p') (F.map p) (F.map f) := by
  let S := ShortComplex.mk (biprod.lift q p') (biprod.desc p (-f))
    (by simp [sq.w])
  have hS : A.IsConflation S := by
    apply A.conflation_of_isKernel (admissible_desc A hp f)
    refine KernelFork.IsLimit.ofι _ _
      (fun k hk => sq.lift (k ≫ biprod.fst) (k ≫ biprod.snd)
        ((comp_desc_eq_zero_iff k p f).1 hk)) ?_ ?_
    · intro T k hk
      apply biprod.hom_ext <;> simp [S]
    · intro T k hk m hm
      change m ≫ biprod.lift q p' = k at hm
      apply sq.hom_ext <;> simp [← hm]
  have := hF.additive
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let K := B.fIsKernel (hF.map_conflation hS)
  have hcomp : F.map q ≫ F.map p = F.map p' ≫ F.map f := by
    rw [← F.map_comp, ← F.map_comp, sq.w]
  refine IsPullback.mk' hcomp ?_ ?_
  · intro T a b ha hb
    apply Fork.IsLimit.hom_ext K
    change a ≫ F.map (biprod.lift q p') = b ≫ F.map (biprod.lift q p')
    rw [← biprod.lift_mapBiprod F Y X q p', ← Category.assoc, ← Category.assoc]
    apply congrArg (fun v => v ≫ (F.mapBiprod Y X).inv)
    apply biprod.hom_ext <;> simpa
  · intro T a b hab
    let k := biprod.lift a b ≫ (F.mapBiprod Y X).inv
    have hk : k ≫ (S.map F).g = 0 := by
      change (biprod.lift a b ≫ (F.mapBiprod Y X).inv) ≫ F.map (biprod.desc p (-f)) = 0
      rw [Category.assoc, biprod.mapBiprod_inv_map_desc, F.map_neg, biprod.lift_desc,
        Preadditive.comp_neg, hab, add_neg_cancel]
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' K k hk
    change m ≫ F.map (biprod.lift q p') = k at hm
    rw [← biprod.lift_mapBiprod F Y X q p'] at hm
    have h : m ≫ biprod.lift (F.map q) (F.map p') = biprod.lift a b := by
      simpa only [k, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (fun v => v ≫ (F.mapBiprod Y X).hom) hm
    exact ⟨m, by simpa using congrArg (fun v => v ≫ biprod.fst) h,
      by simpa using congrArg (fun v => v ≫ biprod.snd) h⟩

/-- The image of a pushout of an admissible monomorphism is a pushout. -/
theorem map_admissible_pushout (hF : A.IsExactFunctor B F) {X Y Z P : E}
    {i : X ⟶ Y} {f : X ⟶ Z} {j : Y ⟶ P} {i' : Z ⟶ P}
    (hi : A.AdmissibleMono i) (sq : IsPushout i f j i') :
    IsPushout (F.map i) (F.map f) (F.map j) (F.map i') := by
  let S := ShortComplex.mk (biprod.lift i (-f)) (biprod.desc j i') (by simp [sq.w])
  have hS : A.IsConflation S := by
    apply A.conflation_of_isCokernel (admissible_lift A hi f)
    refine CokernelCofork.IsColimit.ofπ _ _
      (fun k hk => sq.desc (biprod.inl ≫ k) (biprod.inr ≫ k)
        ((lift_comp_eq_zero_iff k i f).1 hk)) ?_ ?_
    · intro T k hk
      apply biprod.hom_ext' <;> simp [S]
    · intro T k hk m hm
      change biprod.desc j i' ≫ m = k at hm
      apply sq.hom_ext <;> simp [← hm]
  have := hF.additive
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let C := B.gIsCokernel (hF.map_conflation hS)
  have hcomp : F.map i ≫ F.map j = F.map f ≫ F.map i' := by
    rw [← F.map_comp, ← F.map_comp, sq.w]
  refine IsPushout.mk' hcomp ?_ ?_
  · intro T a b ha hb
    apply Cofork.IsColimit.hom_ext C
    change F.map (biprod.desc j i') ≫ a = F.map (biprod.desc j i') ≫ b
    rw [← biprod.mapBiprod_hom_desc F Y Z j i', Category.assoc, Category.assoc]
    congr 1
    apply biprod.hom_ext' <;> simpa
  · intro T a b hab
    let k := (F.mapBiprod Y Z).hom ≫ biprod.desc a b
    have hk : (S.map F).f ≫ k = 0 := by
      change F.map (biprod.lift i (-f)) ≫ (F.mapBiprod Y Z).hom ≫ biprod.desc a b = 0
      rw [← Category.assoc, biprod.map_lift_mapBiprod, F.map_neg, biprod.lift_desc,
        Preadditive.neg_comp, hab, add_neg_cancel]
    obtain ⟨m, hm⟩ := CokernelCofork.IsColimit.desc' C k hk
    change F.map (biprod.desc j i') ≫ m = k at hm
    rw [← biprod.mapBiprod_hom_desc F Y Z j i'] at hm
    have h : biprod.desc (F.map j) (F.map i') ≫ m = biprod.desc a b := by
      simpa only [k, Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun v => (F.mapBiprod Y Z).inv ≫ v) hm
    exact ⟨m, by simpa using congrArg (fun v => biprod.inl ≫ v) h,
      by simpa using congrArg (fun v => biprod.inr ≫ v) h⟩

end IsExactFunctor
end ExactFunctors

end

end KTheoryFoundations.ExactStructure
