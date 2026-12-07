import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveIdealGenerators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ProjectiveIdealGenerators

open Specs.SchemeFoundations.ProjectiveIdealGenerators
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.ExceptionalPointConormal (idealModule)
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.SectionDenominators (multiply multiply_apply)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue cohomologyValue)
open DerivedSchemeSections (sections baseScalars)
open LineBundleSpecs
open LineBundles (restrictFrame sectionEquiv restrictSection_self restrictSection_tensorSection
  pullbackIsLineBundle)
open Scheme.Modules

open private generates_iff coherent_tensor_line from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private free_finiteType_quasicoherent coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private chartSectionsIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open private isIso_sectionMap_iff tensorSection_smul freeInclusion_eval unitSectionMap
  unitSectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private multiply_frame frame_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : Scheme.{u}}

/-- Evaluating an epimorphism of quasi-coherent modules on an affine open
is surjective, by the affine tilde equivalence. -/
private theorem affine_sections_surjective {M N : X.Modules} {U : X.Opens}
    (hU : IsAffineOpen U) (f : M ⟶ N) [Epi f]
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Surjective (f.app U) := by
  let C := restrictFunctor hU.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(X, U))
  let T := tilde.functor Γ(X, U)
  have hM : IsIso (C.obj M).fromTildeΓ := inferInstance
  have hN : IsIso (C.obj N).fromTildeΓ := inferInstance
  have h : T.map (G.map (C.map f)) ≫ (C.obj N).fromTildeΓ =
      (C.obj M).fromTildeΓ ≫ C.map f :=
    (tilde.adjunction (R := Γ(X, U))).counit.naturality (C.map f)
  have hcomp : Epi (T.map (G.map (C.map f)) ≫ (C.obj N).fromTildeΓ) := by
    rw [h]
    infer_instance
  letI : Epi (T.map (G.map (C.map f))) :=
    (epi_comp_iff_of_isIso _ (C.obj N).fromTildeΓ).mp hcomp
  letI : Epi (G.map (C.map f)) := T.epi_of_epi_map (show Epi (T.map (G.map (C.map f))) from inferInstance)
  let e := chartSectionsIso hU
  have h' : G.map (C.map f) ≫ e.hom.app N = e.hom.app M ≫ (sections U).map f :=
    e.hom.naturality f
  have : Epi (e.hom.app M ≫ (sections U).map f) := by
    rw [← h']
    infer_instance
  exact (ModuleCat.epi_iff_surjective ((sections U).map f)).mp (epi_of_epi (e.hom.app M) ((sections U).map f))

/-- On an affine open, the restricted generators span the section module. -/
private theorem affine_span_of_generates {M : X.Modules} [M.IsQuasicoherent]
    {J : Type u} [Finite J] (s : J → Γ(M, ⊤)) (hs : Generates M s)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Submodule.span Γ(X, U) (Set.range fun j => restrictSection (homOfLE (show U ≤ ⊤ from le_top)) (s j)) = ⊤ := by
  let F : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) J
  let f : F ⟶ M := sectionEvaluation M s
  letI : Epi f := hs
  letI : F.IsQuasicoherent := (free_finiteType_quasicoherent J).2
  let S := sections U
  let W := Submodule.span Γ(X, U)
    (Set.range fun j => restrictSection (homOfLE (show U ≤ ⊤ from le_top)) (s j))
  let q := ModuleCat.ofHom W.mkQ
  have hq : S.map f ≫ q = 0 := by
    apply (isColimitOfPreserves S (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) J)).hom_ext
    intro j
    let b : unit X ⟶ F := SheafOfModules.ιFree j.as
    change S.map b ≫ (S.map f ≫ q) = S.map b ≫ 0
    rw [← Category.assoc, ← Functor.map_comp, freeInclusion_eval, comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply]
    change W.mkQ ((unitSectionMap M (s j.as)).app U r) = 0
    rw [unitSectionMap_app, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact W.smul_mem _ (Submodule.subset_span ⟨j.as, rfl⟩)
  apply top_unique
  intro z _
  obtain ⟨y, hy⟩ := affine_sections_surjective hU f z
  have hz := congrArg (fun a : S.obj F ⟶ _ => a.hom y) hq
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply] at hz
  change W.mkQ (f.app U y) = 0 at hz
  rw [hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  exact hz

private theorem finite_global_generators {A : CommRingCat.{u}} (p : X ⟶ Spec A)
    {M : X.Modules} (hM : GloballyGenerated M)
    (hfin : Module.Finite A ((baseCohomologyValue p ⊤ 0).obj M)) :
    ∃ (n : ℕ) (s : Fin (n + 1) → Γ(M, ⊤)), Generates M (fun j : ULift.{u} (Fin (n + 1)) => s j.down) := by
  let S := sections (⊤ : X.Opens) ⋙ baseScalars p ⊤
  obtain ⟨e₀, _⟩ := SchemeFoundations.DerivedSchemeSections.degreeZero.1 (⊤ : X.Opens)
  let e := isoWhiskerRight e₀ (baseScalars p ⊤)
  letI : Module.Finite A ((cohomologyValue (⊤ : X.Opens) 0 ⋙ baseScalars p ⊤).obj M) := hfin
  letI : Module.Finite A (S.obj M) := Module.Finite.equiv (e.app M).toLinearEquiv
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := A) (M := S.obj M)
  -- Pad with zero so the indexing set is nonempty even for the zero module.
  let s : Fin (n + 1) → S.obj M := Fin.snoc a 0
  refine ⟨n, s, (generates_iff _).mpr ?_⟩
  intro G f g hfg
  apply (generates_iff _).mp hM f g
  intro t
  let l : S.obj M →ₗ[A] S.obj G := (S.map f).hom - (S.map g).hom
  have hker : Submodule.span A (Set.range a) ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hj := hfg ⟨j.castSucc⟩
    change f.app ⊤ (s j.castSucc) = g.app ⊤ (s j.castSucc) at hj
    have hcast : s j.castSucc = a j := by simp [s]
    rw [hcast] at hj
    exact sub_eq_zero.mpr hj
  rw [ha] at hker
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker Submodule.mem_top))

open Specs.SchemeFoundations.ProjectiveTwistSheaves in
private theorem twist_isLineBundle (A : CommRingCat.{u}) (N : ℕ) (d : ℤ) :
    IsLineBundle (Specs.SchemeFoundations.ProjectiveTwistSheaves.twist A N d) := by
  classical
  by_cases p : Pieces A N
  · unfold twist
    rw [dite_eq_left p]
    have transport {S T : Over (Spec A)} (e : S = T) (L : S.left.Modules)
        (hL : IsLineBundle L) :
        IsLineBundle (cast (congrArg (fun Y : Over (Spec A) => Y.left.Modules) e) L) := by
      cases e
      exact hL
    exact transport (model_eq A N p).symm _
      ((SchemeFoundations.ProjectiveTwistSheaves.twistCoordinates A N p).1 d)
  · unfold twist
    rw [dite_eq_right p]
    exact LineBundles.unitIsLineBundle _

private theorem frames_cover {L : X.Modules} (hL : IsLineBundle L) (x : X) :
    ∃ U : X.affineOpens, (∃ t : Γ(L, U.1), IsIso (sectionMap t)) ∧ x ∈ U.1 := by
  obtain ⟨T, hx, ⟨e⟩⟩ := hL x
  obtain ⟨V, hV, hxV, hVT⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let t := (sectionEquiv L V).symm (restrictFrame hVT e).inv
  refine ⟨⟨V, hV⟩, ⟨t, ?_⟩, hxV⟩
  change IsIso ((sectionEquiv L V) t)
  rw [Equiv.apply_symm_apply]
  infer_instance

private theorem frame_change {L : X.Modules} {U V : X.Opens}
    (t : Γ(L, U)) (s : Γ(L, V)) (ht : IsIso (sectionMap t)) (hs : IsIso (sectionMap s))
    (h : V ≤ U) :
    ∃ z : Γ(X, V)ˣ, restrictSection (homOfLE h) t = (z : Γ(X, V)) • s := by
  let r := restrictSection (homOfLE h) t
  have hr : Function.Bijective (fun a : Γ(X, V) => a • r) :=
    (isIso_sectionMap_iff t).mp ht V h
  have hs' : Function.Bijective (fun a : Γ(X, V) => a • s) := by
    simpa only [restrictSection_self] using (isIso_sectionMap_iff s).mp hs V le_rfl
  obtain ⟨a, ha⟩ := hs'.surjective r
  obtain ⟨b, hb⟩ := hr.surjective s
  change a • s = r at ha
  change b • r = s at hb
  have hab : a * b = 1 := hs'.injective (by
    rw [mul_comm a b, ← smul_smul, ha, hb, one_smul])
  obtain ⟨z, hz⟩ := IsUnit.of_mul_eq_one b hab
  exact ⟨z, hz.symm ▸ ha.symm⟩

/-- Multiplication by a frame identifies the span of the untwisted sections
with the span of the original sections. -/
private theorem untwisted_span {M L : X.Modules} {U : X.Opens} {J : Type*}
    (t : Γ(L, U)) (ht : IsIso (sectionMap t))
    (a : J → Γ(M, U)) (b : J → Γ(tensor M L, U))
    (hab : ∀ j, multiply t (a j) = b j)
    (hb : Submodule.span Γ(X, U) (Set.range b) = ⊤) :
    Submodule.span Γ(X, U) (Set.range a) = ⊤ := by
  let e := LinearEquiv.ofBijective (multiply (M := M) t) (multiply_frame M t ht)
  have h := congrArg (Submodule.map e.symm.toLinearMap) hb
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.symm.surjective] at h
  have he : e.symm.toLinearMap ∘ b = a := funext fun j =>
    (congrArg e.symm (hab j)).symm.trans (e.symm_apply_apply (a j))
  rwa [he] at h

private theorem ideal_span_of_section_span (I : X.IdealSheafData)
    {U : X.affineOpens} {J : Type*} (a : J → idealSections I U.1)
    (ha : Submodule.span Γ(X, U) (Set.range a) = ⊤) :
    Ideal.span (Set.range fun j => (a j).val) = I.ideal U := by
  have h := congrArg (Submodule.map (idealSections I U.1).subtype) ha
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
  rw [← Ideal.submodule_span_eq, ← ClosedSubschemes.ideal_sections_on_affine I U]
  exact h

theorem exists_localGenerators : LocalGeneratorsStatement.{u} := by
  classical
  intro A _ N X _ i _ I
  obtain ⟨hI, hM⟩ :=
    (PrincipalizingRegularSurfaceIdeals.coherentIdeal_iff_finite_affine_generators X I).mpr
      (fun U => by
        letI := IsLocallyNoetherian.component_noetherian U
        obtain ⟨w, hw⟩ := IsNoetherian.noetherian (I.ideal U)
        exact ⟨w, hw.symm⟩)
  let M := idealModule I hI
  obtain ⟨d, hd⟩ := SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic A N i M hM
  let L := (Scheme.Modules.pullback i).obj
    (Specs.SchemeFoundations.ProjectiveTwistSheaves.twist A N d)
  have hL : IsLineBundle L := pullbackIsLineBundle i _ (twist_isLineBundle A N d)
  have hML := coherent_tensor_line hM hL
  letI : (tensor M L).IsQuasicoherent := coherent_isQuasicoherent hML
  obtain ⟨n, g, hg⟩ := finite_global_generators (i ≫ (projectiveSpace (Spec A) N).hom)
    (M := tensor M L) (hd d le_rfl).1 (SerreVanishingFiniteness.finiteCohomology A N i _ hML 0)
  let F (U : X.affineOpens) := ∃ t : Γ(L, U.1), IsIso (sectionMap t)
  let frame (U : {U : X.affineOpens // F U}) : Γ(L, U.1.1) := U.property.choose
  have hframe (U : {U : X.affineOpens // F U}) : IsIso (sectionMap (frame U)) :=
    U.property.choose_spec
  let a (U : {U : X.affineOpens // F U}) (j : Fin (n + 1)) : Γ(M, U.1.1) :=
    ((multiply_frame M (frame U) (hframe U)).surjective
      (restrictSection (homOfLE le_top) (g j))).choose
  have ha (U : {U : X.affineOpens // F U}) (j : Fin (n + 1)) :
      multiply (frame U) (a U j) = restrictSection (homOfLE le_top) (g j) :=
    ((multiply_frame M (frame U) (hframe U)).surjective
      (restrictSection (homOfLE le_top) (g j))).choose_spec
  let s (U : {U : X.affineOpens // F U}) (j : Fin (n + 1)) : I.ideal U.1 :=
    ⟨(a U j).val, (ClosedSubschemes.ideal_sections_on_affine I U.1) ▸ (a U j).property⟩
  refine ⟨n, F, s, frames_cover hL, ?_, ?_, ?_⟩
  · rintro U V h ⟨t, ht⟩
    exact ⟨restrictSection (homOfLE h) t, frame_restrict (homOfLE h) t ht⟩
  · intro U
    apply ideal_span_of_section_span I (a U)
    apply untwisted_span (frame U) (hframe U) (a U) _ (ha U)
    have hspan := affine_span_of_generates
      (fun j : ULift.{u} (Fin (n + 1)) => g j.down) hg U.1.2
    have hRange : Set.range (fun j : ULift.{u} (Fin (n + 1)) =>
        restrictSection (homOfLE le_top) (g j.down) : _ → Γ(tensor M L, U.1.1)) =
        Set.range (fun j => restrictSection (homOfLE le_top) (g j)) := by
      ext v
      exact ⟨fun ⟨j, hj⟩ => ⟨j.down, hj⟩, fun ⟨j, hj⟩ => ⟨⟨j⟩, hj⟩⟩
    rwa [hRange] at hspan
  · intro U V h
    obtain ⟨z, hz⟩ := frame_change (frame U) (frame V) (hframe U) (hframe V) h
    refine ⟨z, fun j => ?_⟩
    have he : a V j = (z : Γ(X, V.1.1)) • restrictSection (homOfLE h) (a U j) := by
      apply (multiply_frame M (frame V) (hframe V)).injective
      rw [ha]
      calc
        restrictSection (homOfLE le_top) (g j) =
            restrictSection (homOfLE h) (restrictSection (homOfLE le_top) (g j)) := by
          exact (LineBundles.restrictSection_comp (homOfLE h) (homOfLE le_top) (g j)).symm
        _ = restrictSection (homOfLE h) (multiply (frame U) (a U j)) := by rw [ha]
        _ = tensorSection M L V.1.1 (restrictSection (homOfLE h) (a U j))
            (restrictSection (homOfLE h) (frame U)) :=
          restrictSection_tensorSection (homOfLE h) (a U j) (frame U)
        _ = (z : Γ(X, V.1.1)) • multiply (frame V) (restrictSection (homOfLE h) (a U j)) := by
          rw [hz, multiply_apply]
          simpa only [one_smul, one_mul] using tensorSection_smul V.1.1 1
            (z : Γ(X, V.1.1)) (restrictSection (homOfLE h) (a U j)) (frame V)
        _ = multiply (frame V) ((z : Γ(X, V.1.1)) •
            restrictSection (homOfLE h) (a U j)) := ((multiply (frame V)).map_smul _ _).symm
    exact congrArg Subtype.val he

end

end SchemeFoundations.ProjectiveIdealGenerators
