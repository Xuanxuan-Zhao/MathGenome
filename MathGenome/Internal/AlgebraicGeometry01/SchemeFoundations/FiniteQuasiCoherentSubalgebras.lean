import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteQuasiCoherentSubalgebras
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace SchemeFoundations.FiniteQuasiCoherentSubalgebras

open _root_.Specs.SchemeFoundations.FiniteQuasiCoherentSubalgebras
open _root_.Specs.SchemeFoundations.QuasiCoherentAffineTest
open _root_.Specs.SchemeFoundations.FiniteTypeModuleExtension
open Scheme.Modules

open private sectionLinear sectionRange_subsheaf sectionRange_basicOpen basicOpenRestriction
  localized_basicOpen localized_basicOpen_of_restrict exists_subsheaf_on_affine
  finite_sections_on_affine finite_generators_restrict finiteType_of_finite_generators
  rangeSubsheaf iso_over_of_sectionRange_eq sectionInjective_subsheaf finiteType_of_iso
  sectionRange iso_restrict_of_subsheaf_eq_on
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension

noncomputable section

private theorem span_image_adjoin {R T A B : Type*}
    [CommRing R] [CommRing T] [CommRing A] [CommRing B] [Algebra R A] [Algebra T B]
    (g : R →+* T) (f : A →+* B) (h : ∀ r, f (algebraMap R A r) = algebraMap T B (g r))
    (s : Set A) :
    Submodule.span T (f '' (Algebra.adjoin R s : Set A)) =
      (Algebra.adjoin T (f '' s)).toSubmodule := by
  let l : A →ₛₗ[g] B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r a => by simp only [Algebra.smul_def, map_mul, h] }
  change Submodule.span T (l '' ((Algebra.adjoin R s).toSubmodule : Set A)) = _
  rw [Algebra.adjoin_eq_span, Algebra.adjoin_eq_span]
  have e : (f '' (Submonoid.closure s : Set A)) =
      (Submonoid.closure (f '' s) : Set B) :=
    congrArg (fun P : Submonoid B => (P : Set B)) (MonoidHom.map_mclosure f s)
  rw [← e]
  exact le_antisymm (Submodule.span_le.mpr (Submodule.image_span_subset_span l _))
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))

private theorem finite_adjoin_iUnion {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [Finite ι] (P : ι → Submodule R A) (hP : ∀ i, (P i).FG)
    (h : ∀ a : A, IsIntegral R a) :
    Module.Finite R (Algebra.adjoin R (⋃ i, (P i : Set A))) := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Submodule.fg_iSup P hP)
  have eq : Submodule.span R (⋃ i, (P i : Set A)) = Submodule.span R s := by
    rw [Submodule.span_iUnion, hspan]
    simp
  rw [← Algebra.adjoin_span, eq, Algebra.adjoin_span]
  exact Algebra.finite_adjoin_of_finite_of_isIntegral hs (fun a _ => h a)

variable {S : Scheme.{u}} (C : AlgebraSheaf S)

private abbrev sections (U : S.Opens) := (algebraSections C U).right
private abbrev ambient := (underlyingModule S).obj C

local instance sectionAlgebra (U : S.Opens) : Algebra Γ(S, U) (sections C U) :=
  (algebraSections C U).hom.hom.toAlgebra

private theorem restriction_algebraMap {U V : S.Opens} (h : V ≤ U) (r : Γ(S, U)) :
    algebraRes C h (algebraMap Γ(S, U) (sections C U) r) =
      algebraMap Γ(S, V) (sections C V) (ringRes h r) :=
  (ConcreteCategory.congr_hom (C.hom.hom.naturality (homOfLE h).op) r).symm

private theorem restriction_comp {U V W : S.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : sections C U) :
    algebraRes C k (algebraRes C h s) = algebraRes C (k.trans h) s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {ι : Type u} (H : ι → ModuleSubsheaf (ambient C))

private abbrev moduleAt (i : ι) (V : S.Opens) :
    Submodule Γ(S, V) (sections C V) := (H i).obj (op V)

private def generated (V : S.Opens) : Subalgebra Γ(S, V) (sections C V) :=
  Algebra.adjoin _ (⋃ i, (moduleAt C H i V : Set (sections C V)))

private theorem generated_map {U V : S.Opens} (h : V ≤ U) {x : sections C U}
    (hx : x ∈ generated C H U) : algebraRes C h x ∈ generated C H V := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨i, (H i).toSubmodule.map_mem (homOfLE h).op hi⟩)
  | algebraMap r => rw [restriction_algebraMap]; exact (generated C H V).algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact (generated C H V).add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact (generated C H V).mul_mem hx hy

private theorem generated_finite [Finite ι] (hH : ∀ i, (H i).toSheafOfModules.IsQuasicoherent)
    (hfH : ∀ i, (H i).toSheafOfModules.IsFiniteType) {V : S.Opens}
    (hV : IsAffineOpen V) (h : (algebraSections C V).hom.hom.IsIntegral) :
    Module.Finite Γ(S, V) (generated C H V) := by
  refine finite_adjoin_iUnion (fun i => moduleAt C H i V) (fun i => ?_) h
  exact Module.Finite.iff_fg.mp (finite_sections_on_affine
    SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
    (H i).toSheafOfModules (hH i) (hfH i) hV)

private theorem generated_basicOpen (hH : ∀ i, (H i).toSheafOfModules.IsQuasicoherent)
    {V : S.Opens} (hV : IsAffineOpen V) (r : Γ(S, V)) :
    Submodule.span Γ(S, S.basicOpen r)
        (algebraRes C (S.basicOpen_le r) '' (generated C H V : Set (sections C V))) =
      (generated C H (S.basicOpen r)).toSubmodule := by
  let f := algebraRes C (S.basicOpen_le r)
  have eq_i (i : ι) :
      Submodule.span Γ(S, S.basicOpen r) (f '' (moduleAt C H i V : Set (sections C V))) =
        moduleAt C H i (S.basicOpen r) := by
    have eq := sectionRange_basicOpen (H i).ι hV r (localized_basicOpen
      SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
      (H i).toSheafOfModules (hH i) hV r)
    rw [sectionRange_subsheaf, sectionRange_subsheaf] at eq
    exact eq
  have eq :
      Submodule.span Γ(S, S.basicOpen r) (f '' ⋃ i, (moduleAt C H i V : Set (sections C V))) =
        Submodule.span Γ(S, S.basicOpen r) (⋃ i, (moduleAt C H i (S.basicOpen r) : Set _)) := by
    simp only [Set.image_iUnion, Submodule.span_iUnion, eq_i, Submodule.span_eq]
  unfold generated
  rw [span_image_adjoin (ringRes (S.basicOpen_le r)).hom f.hom
    (restriction_algebraMap C (S.basicOpen_le r))]
  congr 1
  rw [← Algebra.adjoin_span, eq, Algebra.adjoin_span]

set_option backward.isDefEq.respectTransparency false in
private def restrictAffineIso {V : S.Opens} (hV : IsAffineOpen V) (M : S.Modules) :
    (M.restrict hV.fromSpec).restrict hV.isoSpec.hom ≅ M.restrict V.ι :=
  ((restrictFunctorComp hV.isoSpec.hom hV.fromSpec).symm ≪≫
    restrictFunctorCongr hV.isoSpec_hom_fromSpec).app M

private theorem exists_affine_model (hC : (ambient C).IsQuasicoherent) [Finite ι]
    (hH : ∀ i, (H i).toSheafOfModules.IsQuasicoherent)
    (hfH : ∀ i, (H i).toSheafOfModules.IsFiniteType) {V : S.Opens}
    (hV : IsAffineOpen V) (h : (algebraSections C V).hom.hom.IsIntegral) :
    ∃ P : ModuleSubsheaf (ambient C),
      ((restrictFunctor V.ι).obj P.toSheafOfModules).IsQuasicoherent ∧
      P.obj (op V) = (generated C H V).toSubmodule ∧
      ∀ r : Γ(S, V), P.obj (op (S.basicOpen r)) = (generated C H (S.basicOpen r)).toSubmodule := by
  let A := generated C H V
  have hA : A.toSubmodule.FG := Module.Finite.iff_fg.mp (generated_finite C H hH hfH hV h)
  obtain ⟨P, hP, hqc, _⟩ := exists_subsheaf_on_affine (ambient C) hC hV A.toSubmodule hA
  let M : S.Modules := P.toSheafOfModules
  let _ := hqc
  have hMV : (M.restrict V.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      (restrictAffineIso hV M) (isQuasicoherent_restrictFunctor hV.isoSpec.hom _)
  refine ⟨P, hMV, hP, fun r => ?_⟩
  have eq := sectionRange_basicOpen P.ι hV r (localized_basicOpen_of_restrict
    SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
    M V hMV le_rfl hV r)
  rw [sectionRange_subsheaf, sectionRange_subsheaf, hP] at eq
  exact eq.symm.trans (generated_basicOpen C H hH hV r)

/-- The global sections are the sections whose affine restrictions belong to the generated algebra. -/
private def generatedOn (U : S.Opens) : Subalgebra Γ(S, U) (sections C U) where
  carrier := {s | ∀ (V : S.Opens) (_ : IsAffineOpen V) (h : V ≤ U),
    algebraRes C h s ∈ generated C H V}
  algebraMap_mem' r V _ h := by
    rw [restriction_algebraMap]
    exact (generated C H V).algebraMap_mem _
  add_mem' hx hy V hV h := by rw [map_add]; exact (generated C H V).add_mem (hx V hV h) (hy V hV h)
  mul_mem' hx hy V hV h := by rw [map_mul]; exact (generated C H V).mul_mem (hx V hV h) (hy V hV h)

private theorem generatedOn_map {U V : S.Opens} (h : V ≤ U) {s : sections C U}
    (hs : s ∈ generatedOn C H U) : algebraRes C h s ∈ generatedOn C H V := by
  intro W hW k
  rw [restriction_comp]
  exact hs W hW (k.trans h)

private theorem generatedOn_affine {U : S.Opens} (hU : IsAffineOpen U) :
    generatedOn C H U = generated C H U := by
  ext s
  refine ⟨fun hs => ?_, fun hs V _ h => generated_map C H h hs⟩
  have h := hs U hU le_rfl
  have e : algebraRes C (le_rfl : U ≤ U) s = s := by
    change C.right.obj.map (𝟙 (op U)) s = s
    exact ConcreteCategory.congr_hom (C.right.obj.map_id (op U)) s
  exact e ▸ h

private abbrev HasAffineModels :=
  ∀ (V : S.Opens), IsAffineOpen V →
    ∃ P : ModuleSubsheaf (ambient C),
      ((restrictFunctor V.ι).obj P.toSheafOfModules).IsQuasicoherent ∧
      P.obj (op V) = (generated C H V).toSubmodule ∧
      ∀ r : Γ(S, V), P.obj (op (S.basicOpen r)) = (generated C H (S.basicOpen r)).toSubmodule

set_option backward.isDefEq.respectTransparency false in
private def generatedModule (models : HasAffineModels C H) : ModuleSubsheaf (ambient C) where
  obj U := (generatedOn C H U.unop).toSubmodule
  map i _ hs := generatedOn_map C H (leOfHom i.unop) hs
  isSheaf U s hs := by
    intro V hV hVU
    obtain ⟨P, _, hP, hbasic⟩ := models V hV
    change algebraRes C hVU s ∈ (generated C H V).toSubmodule
    rw [← hP]
    apply P.isSheaf
    intro x hx
    obtain ⟨W, j, hj, hxW⟩ := hs x (hVU hx)
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, hxW⟩ hx
    refine ⟨S.basicOpen r, homOfLE (S.basicOpen_le r), ?_, hxr⟩
    change algebraRes C (S.basicOpen_le r) (algebraRes C hVU s) ∈ P.obj (op (S.basicOpen r))
    rw [hbasic, restriction_comp]
    have h := hj (S.basicOpen r) (hV.basicOpen r) hr
    change algebraRes C hr (algebraRes C (leOfHom j) s) ∈ generated C H (S.basicOpen r) at h
    rw [restriction_comp] at h
    exact h

private theorem affine_model_agrees (models : HasAffineModels C H)
    {V : S.Opens} (hV : IsAffineOpen V) (P : ModuleSubsheaf (ambient C))
    (hP : ∀ r : Γ(S, V), P.obj (op (S.basicOpen r)) = (generated C H (S.basicOpen r)).toSubmodule) :
    ∀ W ≤ V, (generatedModule C H models).obj (op W) = P.obj (op W) := by
  have eq (r : Γ(S, V)) :
      (generatedModule C H models).obj (op (S.basicOpen r)) = P.obj (op (S.basicOpen r)) := by
    change (generatedOn C H (S.basicOpen r)).toSubmodule = _
    rw [generatedOn_affine C H (hV.basicOpen r), hP]
  have le_of_basic (A B : ModuleSubsheaf (ambient C))
      (h : ∀ r : Γ(S, V), A.obj (op (S.basicOpen r)) ≤ B.obj (op (S.basicOpen r)))
      (W : S.Opens) (hW : W ≤ V) : A.obj (op W) ≤ B.obj (op W) := by
    intro s hs
    apply B.isSheaf
    intro x hx
    obtain ⟨r, hr, hxr⟩ := hV.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
    exact ⟨S.basicOpen r, homOfLE hr, h r (A.toSubmodule.map_mem (homOfLE hr).op hs), hxr⟩
  intro W hW
  exact le_antisymm (le_of_basic _ _ (fun r => (eq r).le) W hW)
    (le_of_basic _ _ (fun r => (eq r).ge) W hW)

set_option backward.isDefEq.respectTransparency false in
private theorem generatedModule_qc (models : HasAffineModels C H) :
    (generatedModule C H models).toSheafOfModules.IsQuasicoherent := by
  let M : S.Modules := (generatedModule C H models).toSheafOfModules
  refine ((SchemeFoundations.QuasiCoherentAffineTest.module_affine_test S M).1).mpr
    ⟨S.affineOpens, Subtype.val, iSup_affineOpens_eq_top S, Subtype.property, ?_⟩
  intro V
  obtain ⟨P, hqc, _, hbasic⟩ := models V.1 V.2
  obtain ⟨e, _⟩ := iso_restrict_of_subsheaf_eq_on (generatedModule C H models) P V.1
    (affine_model_agrees C H models V.2 P hbasic)
  let _ : (M.restrict V.1.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent V.1.toScheme.ringCatSheaf).prop_of_iso e.symm hqc
  let t := V.2.isoSpec.inv
  have comp : t ≫ V.1.ι = V.2.fromSpec := V.2.isoSpec_inv_ι
  let e' := ((restrictFunctorComp t V.1.ι).symm ≪≫ restrictFunctorCongr comp).app M
  let _ : (M.restrict V.2.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(S, V.1)).ringCatSheaf).prop_of_iso e'
      (isQuasicoherent_restrictFunctor t (M.restrict V.1.ι))
  exact ⟨_, ⟨asIso (M.restrict V.2.fromSpec).fromTildeΓ⟩⟩

private def generatedPresheaf : TopCat.Presheaf CommRingCat S where
  obj U := CommRingCat.of (generatedOn C H U.unop)
  map i := CommRingCat.ofHom
    { toFun := fun s => ⟨C.right.obj.map i s.val, generatedOn_map C H (leOfHom i.unop) s.property⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add _ x.val y.val) }
  map_id U := by
    apply CommRingCat.hom_ext
    ext1 s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (C.right.obj.map_id U) s.val
  map_comp i j := by
    apply CommRingCat.hom_ext
    ext1 s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (C.right.obj.map_comp i j) s.val

private def generatedSheaf (models : HasAffineModels C H) :
    TopCat.Sheaf CommRingCat S :=
  ⟨generatedPresheaf C H, by
    let M : S.Modules := (generatedModule C H models).toSheafOfModules
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget (Opens.grothendieckTopology ↥S)
      (generatedPresheaf C H) (CategoryTheory.forget CommRingCat)).mpr
    change CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology ↥S)
      (M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    exact CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _
      (CategoryTheory.forget AddCommGrpCat) M.isSheaf⟩

private def generatedInclusion (models : HasAffineModels C H) :
    generatedSheaf C H models ⟶ C.right where
  hom :=
    { app := fun U => CommRingCat.ofHom (generatedOn C H U.unop).val.toRingHom
      naturality := by intros; rfl }

private def generatedStructure (models : HasAffineModels C H) :
    S.sheaf ⟶ generatedSheaf C H models where
  hom :=
    { app := fun U => CommRingCat.ofHom (algebraMap Γ(S, U.unop) (generatedOn C H U.unop))
      naturality := fun {U V} i => by
        apply CommRingCat.hom_ext
        ext1 r
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (C.hom.hom.naturality i) r }

private def generatedAlgebra (models : HasAffineModels C H) : AlgebraSheaf S :=
  Under.mk (generatedStructure C H models)

private def generatedAlgebraInclusion (models : HasAffineModels C H) :
    generatedAlgebra C H models ⟶ C :=
  Under.homMk (generatedInclusion C H models) (by
    apply CategoryTheory.Sheaf.hom_ext
    rfl)

private theorem generatedAlgebra_qc (models : HasAffineModels C H) :
    IsQCAlgebra (generatedAlgebra C H models) := by
  exact generatedModule_qc C H models

set_option backward.isDefEq.respectTransparency false in
private theorem exists_subsheaf_containing [CompactSpace S] [QuasiSeparatedSpace S]
    (M : S.Modules) (hM : M.IsQuasicoherent) {U : S.Opens} (hU : IsAffineOpen U)
    (s : Γ(M, U)) :
    ∃ H : ModuleSubsheaf M, H.toSheafOfModules.IsQuasicoherent ∧
      H.toSheafOfModules.IsFiniteType ∧ s ∈ H.obj (op U) := by
  let P := Submodule.span Γ(S, U) ({s} : Set Γ(M, U))
  obtain ⟨B, hB, hqc, hg⟩ := exists_subsheaf_on_affine M hM hU P
    (Submodule.fg_span (Set.finite_singleton s))
  let N : S.Modules := B.toSheafOfModules
  let _ := hqc
  let k := restrictAffineIso hU N
  have hN : (N.restrict U.ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso k
      (isQuasicoherent_restrictFunctor hU.isoSpec.hom _)
  let j : N.restrict U.ι ⟶ M.restrict U.ι := (restrictFunctor U.ι).map B.ι
  have hj (V : U.toScheme.Opens) : Function.Injective (sectionLinear j V) :=
    sectionInjective_subsheaf B (U.ι ''ᵁ V)
  let G := rangeSubsheaf j hj
  obtain ⟨e₀, he₀⟩ := iso_over_of_sectionRange_eq j G.ι hj (sectionInjective_subsheaf G)
    (fun V => (sectionRange_subsheaf G V).symm)
  have hG : G.toSheafOfModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso e₀ hN
  have hfG : G.toSheafOfModules.IsFiniteType := finiteType_of_iso e₀
    (finiteType_of_finite_generators (finite_generators_restrict hU.isoSpec.hom k hg))
  obtain ⟨H, hH, hfH, e, he⟩ :=
    SchemeFoundations.FiniteTypeModuleExtension.extend_finite_type_submodule S M hM U hU.isCompact
      G hG hfG
  refine ⟨H, hH, hfH, ?_⟩
  have hle (W : U.toScheme.Opens) : B.obj (op (U.ι ''ᵁ W)) ≤ H.obj (op (U.ι ''ᵁ W)) := by
    rw [← sectionRange_subsheaf B, ← sectionRange_subsheaf H]
    change sectionRange ((restrictFunctor U.ι).map B.ι) W ≤
      sectionRange ((restrictFunctor U.ι).map H.ι) W
    change sectionRange j W ≤ _
    have eq : (e₀.hom ≫ e.inv) ≫ (restrictFunctor U.ι).map H.ι = j := by
      simp only [Category.assoc, ← he, Iso.inv_hom_id_assoc, he₀]
    rw [← eq]
    rintro _ ⟨y, rfl⟩
    exact ⟨sectionLinear (e₀.hom ≫ e.inv) W y, rfl⟩
  have im : U.ι ''ᵁ (U.ι ⁻¹ᵁ U) = U := by rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_idem]
  have inc := hle (U.ι ⁻¹ᵁ U)
  rw [im, hB] at inc
  exact inc (Submodule.subset_span (Set.mem_singleton s))

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_subalgebra :
    Specs.SchemeFoundations.FiniteQuasiCoherentSubalgebras.exists_finite_subalgebra.{u} := by
  intro S _ _ C hInt ι _ U hU s
  classical
  choose H hH hfH hs using fun i =>
    exists_subsheaf_containing (ambient C.obj) C.property (hU i) (s i)
  have models : HasAffineModels C.obj H := fun V hV =>
    exists_affine_model C.obj H C.property hH hfH hV (hInt V hV)
  let D : QCAlgebra S := ⟨generatedAlgebra C.obj H models, generatedAlgebra_qc C.obj H models⟩
  refine ⟨D, generatedAlgebraInclusion C.obj H models, fun _ => Subtype.val_injective, ?_, ?_⟩
  · intro V hV
    change Module.Finite Γ(S, V) (generatedOn C.obj H V)
    rw [generatedOn_affine C.obj H hV]
    exact generated_finite C.obj H hH hfH hV (hInt V hV)
  · intro i
    have hmem : s i ∈ generatedOn C.obj H (U i) := by
      rw [generatedOn_affine C.obj H (hU i)]
      exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i, hs i⟩)
    exact ⟨⟨s i, hmem⟩, rfl⟩

end

end SchemeFoundations.FiniteQuasiCoherentSubalgebras
