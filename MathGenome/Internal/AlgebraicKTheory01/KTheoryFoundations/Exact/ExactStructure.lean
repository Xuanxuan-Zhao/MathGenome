import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations

/-- A choice of exact structure on an additive category. -/
abbrev ExactStructure (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] :=
  ExactStructureData E

namespace ExactStructure

variable {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
  [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]

/-- An admissible monomorphism is the first leg of a conflation. -/
def AdmissibleMono (A : ExactStructure E) {X Y : E} (i : X ⟶ Y) : Prop :=
  ∃ (Z : E) (p : Y ⟶ Z) (w : i ≫ p = 0), A.IsConflation (ShortComplex.mk i p w)

/-- An admissible epimorphism is the second leg of a conflation. -/
def AdmissibleEpi (A : ExactStructure E) {Y Z : E} (p : Y ⟶ Z) : Prop :=
  ∃ (X : E) (i : X ⟶ Y) (w : i ≫ p = 0), A.IsConflation (ShortComplex.mk i p w)

/-- An exact functor is additive and maps each conflation to a conflation. -/
def IsExactFunctor (A : ExactStructure E) (B : ExactStructure D) (F : E ⥤ D) : Prop :=
  ∃ h : F.Additive,
    letI := h
    ∀ ⦃S : ShortComplex E⦄, A.IsConflation S → B.IsConflation (S.map F)

/-- The chosen zero object of the ambient additive category. -/
noncomputable def zeroObject (_A : ExactStructure E) : E := 0

theorem isZero_zeroObject (A : ExactStructure E) : IsZero A.zeroObject :=
  isZero_zero E

variable (A : ExactStructure E) {S : ShortComplex E}

theorem conflation_comp_zero (_hS : A.IsConflation S) : S.f ≫ S.g = 0 :=
  S.zero

/-- The first leg of a conflation exhibits its source as a kernel. -/
noncomputable def fIsKernel (hS : A.IsConflation S) : IsLimit (KernelFork.ofι S.f S.zero) :=
  (A.isKernel hS).some

/-- The second leg of a conflation exhibits its target as a cokernel. -/
noncomputable def gIsCokernel (hS : A.IsConflation S) : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  (A.isCokernel hS).some

theorem admissibleMono_f (hS : A.IsConflation S) : A.AdmissibleMono S.f :=
  ⟨S.X₃, S.g, S.zero, hS⟩

theorem admissibleEpi_g (hS : A.IsConflation S) : A.AdmissibleEpi S.g :=
  ⟨S.X₁, S.f, S.zero, hS⟩

/-- A deflation and any of its kernels form a conflation. -/
theorem conflation_of_isKernel (hp : A.AdmissibleEpi S.g)
    (h : IsLimit (KernelFork.ofι S.f S.zero)) : A.IsConflation S := by
  obtain ⟨X, i, w, hS⟩ := hp
  let h₀ := A.fIsKernel hS
  refine A.conflation_of_iso (S := ShortComplex.mk i S.g w)
    (ShortComplex.isoMk (IsLimit.conePointUniqueUpToIso h₀ h)
      (Iso.refl _) (Iso.refl _) ?_ (by simp)) hS
  simpa only [Iso.refl_hom, Category.comp_id, Fork.app_zero_eq_ι, KernelFork.ι_ofι] using
    IsLimit.conePointUniqueUpToIso_hom_comp h₀ h WalkingParallelPair.zero

/-- An inflation and any of its cokernels form a conflation. -/
theorem conflation_of_isCokernel (hi : A.AdmissibleMono S.f)
    (h : IsColimit (CokernelCofork.ofπ S.g S.zero)) : A.IsConflation S := by
  obtain ⟨Z, p, w, hS⟩ := hi
  let h₀ := A.gIsCokernel hS
  refine A.conflation_of_iso (S := ShortComplex.mk S.f p w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
     (IsColimit.coconePointUniqueUpToIso h₀ h) (by simp) ?_) hS
  simpa only [Iso.refl_hom, Category.id_comp, Cofork.app_one_eq_π, CokernelCofork.π_ofπ] using
    (IsColimit.comp_coconePointUniqueUpToIso_hom h₀ h WalkingParallelPair.one).symm

theorem mono_of_admissibleMono {X Y : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) : Mono i := by
  obtain ⟨Z, p, w, hS⟩ := hi
  exact mono_of_isLimit_fork (A.fIsKernel hS)

theorem epi_of_admissibleEpi {Y Z : E} {p : Y ⟶ Z} (hp : A.AdmissibleEpi p) : Epi p := by
  obtain ⟨X, i, w, hS⟩ := hp
  exact epi_of_isColimit_cofork (A.gIsCokernel hS)

theorem admissibleMono_of_iso {X Y X' Y' : E} {i : X ⟶ Y} {i' : X' ⟶ Y'}
    (hi : A.AdmissibleMono i) (eX : X ≅ X') (eY : Y ≅ Y')
    (comm : eX.hom ≫ i' = i ≫ eY.hom) : A.AdmissibleMono i' := by
  obtain ⟨Z, p, w, hS⟩ := hi
  have w' : i' ≫ (eY.inv ≫ p) = 0 := by
    apply (cancel_epi eX.hom).mp
    rw [← Category.assoc, comm, Category.assoc, eY.hom_inv_id_assoc, w, comp_zero]
  refine ⟨Z, eY.inv ≫ p, w', A.conflation_of_iso ?_ hS⟩
  exact ShortComplex.isoMk eX eY (Iso.refl Z) comm (by simp)

theorem admissibleEpi_of_iso {Y Z Y' Z' : E} {p : Y ⟶ Z} {p' : Y' ⟶ Z'}
    (hp : A.AdmissibleEpi p) (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (comm : eY.hom ≫ p' = p ≫ eZ.hom) : A.AdmissibleEpi p' := by
  obtain ⟨X, i, w, hS⟩ := hp
  have w' : (i ≫ eY.hom) ≫ p' = 0 := by
    rw [Category.assoc, comm, ← Category.assoc, w, zero_comp]
  refine ⟨X, i ≫ eY.hom, w', A.conflation_of_iso ?_ hS⟩
  exact ShortComplex.isoMk (Iso.refl X) eY eZ (by simp) comm

theorem admissibleMono_of_isPushout {X Y X' P : E}
    {i : X ⟶ Y} {f : X ⟶ X'} {j : Y ⟶ P} {i' : X' ⟶ P}
    (hi : A.AdmissibleMono i) (sq : IsPushout i f j i') : A.AdmissibleMono i' := by
  obtain ⟨_, _, _, sq₀, hi₀⟩ := A.admissibleMono_pushout hi f
  apply A.admissibleMono_of_iso hi₀ (Iso.refl X') (sq₀.isoIsPushout _ _ sq)
  simpa only [Iso.refl_hom, Category.id_comp] using (sq₀.inr_isoIsPushout_hom _ _ sq).symm

theorem admissibleEpi_of_isPullback {Y Z Z' P : E}
    {p : Y ⟶ Z} {f : Z' ⟶ Z} {q : P ⟶ Y} {p' : P ⟶ Z'}
    (hp : A.AdmissibleEpi p) (sq : IsPullback q p' p f) : A.AdmissibleEpi p' := by
  obtain ⟨_, _, _, sq₀, hp₀⟩ := A.admissibleEpi_pullback hp f
  apply A.admissibleEpi_of_iso hp₀ (sq₀.isoIsPullback _ _ sq) (Iso.refl Z')
  simpa only [Iso.refl_hom, Category.comp_id] using sq₀.isoIsPullback_hom_snd _ _ sq

theorem hasPushout {X Y X' : E} {i : X ⟶ Y} (hi : A.AdmissibleMono i) (f : X ⟶ X') :
    HasPushout i f := by
  obtain ⟨_, _, _, sq, _⟩ := A.admissibleMono_pushout hi f
  exact sq.hasPushout

theorem hasPullback {Y Z Z' : E} {p : Y ⟶ Z} (hp : A.AdmissibleEpi p) (f : Z' ⟶ Z) :
    HasPullback p f := by
  obtain ⟨_, _, _, sq, _⟩ := A.admissibleEpi_pullback hp f
  exact sq.hasPullback

namespace IsExactFunctor

variable {A : ExactStructure E} {B : ExactStructure D} {F : E ⥤ D}

theorem additive (hF : A.IsExactFunctor B F) : F.Additive :=
  let ⟨h, _⟩ := hF
  h

theorem map_conflation (hF : A.IsExactFunctor B F) {S : ShortComplex E}
    (hS : A.IsConflation S) :
    letI := hF.additive
    B.IsConflation (S.map F) :=
  let ⟨_, h⟩ := hF
  h hS

theorem map_admissibleMono (hF : A.IsExactFunctor B F) {X Y : E} {i : X ⟶ Y}
    (hi : A.AdmissibleMono i) : B.AdmissibleMono (F.map i) := by
  obtain ⟨Z, p, w, hS⟩ := hi
  exact B.admissibleMono_f (hF.map_conflation hS)

theorem map_admissibleEpi (hF : A.IsExactFunctor B F) {Y Z : E} {p : Y ⟶ Z}
    (hp : A.AdmissibleEpi p) : B.AdmissibleEpi (F.map p) := by
  obtain ⟨X, i, w, hS⟩ := hp
  exact B.admissibleEpi_g (hF.map_conflation hS)

end IsExactFunctor
end ExactStructure
end KTheoryFoundations
