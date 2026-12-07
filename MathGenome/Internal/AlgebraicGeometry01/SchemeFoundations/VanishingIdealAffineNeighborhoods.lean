import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Sheaves.LocallySurjective

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

universe u

namespace SchemeFoundations.VanishingIdealAffineNeighborhoods

noncomputable section

private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private def closedRestriction {Y X : Scheme.{u}} (i : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward i).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

private theorem closedRestriction_epi {Y X : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i] :
    Epi (closedRestriction i) := by
  let F : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf X.ringCatSheaf
  haveI : F.Faithful := ⟨fun h => (Scheme.Modules.toPresheaf X).map_injective
    (congrArg (fun k => k.hom) h)⟩
  suffices hf : Epi (F.map (closedRestriction i)) from F.epi_of_epi_map hf
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U s x hx
  obtain ⟨V, ⟨V', hV', rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  let j : V' ⟶ U := homOfLE hVU
  obtain ⟨t, ht⟩ := i.app_surjective V' hV' (((F.obj _).obj.map j.op) s)
  exact ⟨V', hVU, ⟨t, ht⟩, hxV⟩

private theorem unit_quasicoherent_onSpec (R : CommRingCat.{u}) :
    (structureModule (Spec R)).IsQuasicoherent :=
  (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr inferInstance

private theorem kernel_quasicoherent_onSpec {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) : (kernel f).IsQuasicoherent := by
  letI := (AffineModuleOperations.affine_exact R).2.2.2.2.2.2.1
  let A : Specs.SchemeFoundations.AffineModuleOperations.QC R := ⟨M, hM⟩
  let B : Specs.SchemeFoundations.AffineModuleOperations.QC R := ⟨N, hN⟩
  let g : A ⟶ B := ObjectProperty.homMk f
  let J := Specs.SchemeFoundations.AffineModuleOperations.inclusion R
  let e : (kernel g).obj ≅ kernel f := PreservesKernel.iso J g
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e (kernel g).property

private theorem chart_preservesFiniteLimits {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor hU.fromSpec) := by
  letI := DerivedSchemeSections.openRestrictionPreservesFiniteLimits U
  let e := hU.isoSpec
  let P := Scheme.Modules.restrictFunctor e.inv
  let Q := Scheme.Modules.restrictFunctor e.hom
  let E : U.toScheme.Modules ≌ (Spec Γ(X, U)).Modules := CategoryTheory.Equivalence.mk P Q
    (Scheme.Modules.restrictFunctorId.symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id.symm ≪≫
      Scheme.Modules.restrictFunctorComp e.hom e.inv)
    ((Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫
      Scheme.Modules.restrictFunctorId)
  letI : P.IsEquivalence := by change E.functor.IsEquivalence; infer_instance
  have e' := (Scheme.Modules.restrictFunctorComp e.inv U.ι).symm
  exact preservesFiniteLimits_of_natIso e'

private theorem closedRestriction_kernel_quasicoherent {Y X : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] : (kernel (closedRestriction i)).IsQuasicoherent := by
  apply ((QuasiCoherentAffineTest.module_affine_test X _).2).mpr
  intro U hU
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mp
  let J := Scheme.Modules.restrictFunctor hU.fromSpec
  letI : PreservesFiniteLimits J := chart_preservesFiniteLimits hU
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
  letI : J.Additive := Functor.additive_of_preservesBinaryBiproducts J
  apply (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (PreservesKernel.iso J (closedRestriction i)).symm
  apply kernel_quasicoherent_onSpec
  · exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      (Scheme.Modules.restrictUnitIso hU.fromSpec).symm (unit_quasicoherent_onSpec _)
  · let hV := hU.preimage i
    obtain ⟨_, _, p, _⟩ := AffineModuleOperations.affine_chart_comparison i hU
    obtain ⟨_, hR, _, _⟩ := AffineModuleOperations.quasiCoherent_formulas (i.app U)
    have h : ((structureModule Y).restrict hV.fromSpec).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Spec Γ(Y, i ⁻¹ᵁ U)).ringCatSheaf).prop_of_iso
        (Scheme.Modules.restrictUnitIso hV.fromSpec).symm (unit_quasicoherent_onSpec _)
    exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      (p.app (structureModule Y)).symm (hR ⟨_, h⟩)

private theorem sections_epi_of_kernel_vanishing {X : Scheme.{u}} {M N : X.Modules}
    (q : M ⟶ N) [Epi q]
    (h : IsZero ((DerivedSchemeSections.cohomology (⊤ : X.Opens) 1).obj (kernel q))) :
    Epi ((DerivedSchemeSections.sections (⊤ : X.Opens)).map q) := by
  let U : X.Opens := ⊤
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel q)
    (by dsimp [S]; infer_instance) inferInstance
  obtain ⟨e, he⟩ := DerivedSchemeSections.cohomologyLongExact.1 U
  have hx := he.exact₃ hS 0
  have hq : Epi ((Specs.SchemeFoundations.DerivedSchemeSections.cohomologyValue U 0).map q) :=
    hx.exact.epi_f (h.eq_of_tgt _ _)
  obtain ⟨e₀, _⟩ := DerivedSchemeSections.degreeZero.1 U
  change Epi ((DerivedSchemeSections.sections U).map q)
  exact epi_of_epi_fac (e₀.hom.naturality q).symm

private theorem closedRestriction_surjective {Y X : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (hX : IdealCohomologyVanishes X) :
    Function.Surjective i.appTop := by
  letI := closedRestriction_epi i
  have hmono : Mono (kernel.ι (closedRestriction i)) := by infer_instance
  have hv := hX (kernel (closedRestriction i)) (kernel.ι (closedRestriction i))
    hmono (closedRestriction_kernel_quasicoherent i)
  exact (ModuleCat.epi_iff_surjective _).mp (sections_epi_of_kernel_vanishing _ hv)

theorem empty_scheme_affine : empty_scheme_affine.{u} := by
  intro X _
  infer_instance

private theorem exists_section_of_disjoint_opens {Y : Scheme.{u}} (V W : Y.Opens)
    (hcov : V ⊔ W = ⊤) (hdisj : V ⊓ W = ⊥) :
    ∃ s : Γ(Y, ⊤), Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = 1 ∧
      Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = 0 := by
  let e := Y.sheaf.objSupIsoProdEqLocus V W
  let a : Γ(Y, V ⊔ W) := e.inv ⟨(1, 0), by
    haveI : Subsingleton (Y.sheaf.obj.obj (op (V ⊓ W))) := by
      rw [hdisj]
      exact CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty
    exact Subsingleton.elim _ _⟩
  let s := Y.presheaf.map (eqToHom hcov.symm).op a
  refine ⟨s, ?_, ?_⟩
  · have hs := Y.sheaf.objSupIsoProdEqLocus_inv_fst V W
    exact (show Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s =
        Y.presheaf.map (homOfLE (le_sup_left : V ≤ V ⊔ W)).op a by
      dsimp only [s]
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl).trans (hs _)
  · have hs := Y.sheaf.objSupIsoProdEqLocus_inv_snd V W
    exact (show Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
        Y.presheaf.map (homOfLE (le_sup_right : W ≤ V ⊔ W)).op a by
      dsimp only [s]
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl).trans (hs _)

private theorem exists_affine_basicOpen_at_closed_point {X : Scheme.{u}}
    (hX : IdealCohomologyVanishes X) (x : X) (U : X.Opens)
    (hx : IsClosed ({x} : Set X)) (hU : IsAffineOpen U) (hxU : x ∈ U) :
    ∃ f : Γ(X, ⊤), x ∈ X.basicOpen f ∧ X.basicOpen f ≤ U ∧
      IsAffineOpen (X.basicOpen f) := by
  let Z : Closeds X :=
    ⟨(U : Set X)ᶜ ∪ {x}, U.2.isClosed_compl.union hx⟩
  let Y := ReducedClosedSubschemes.reducedClosedSubscheme X Z
  let i : Y ⟶ X := ReducedClosedSubschemes.reducedClosedImmersion X Z
  have hZ := ReducedClosedSubschemes.reduced_closed_structure X Z
  letI : IsClosedImmersion i := hZ.2.1
  have hrange : Set.range i = (U : Set X)ᶜ ∪ {x} := hZ.2.2.1
  let V : Y.Opens := i ⁻¹ᵁ U
  let W : Y.Opens := i ⁻¹ᵁ (⟨{x}ᶜ, hx.isOpen_compl⟩ : X.Opens)
  have hcov : V ⊔ W = ⊤ := by
    apply top_unique
    intro y _
    by_cases h : i y = x
    · exact Or.inl (show i y ∈ U from h.symm ▸ hxU)
    · exact Or.inr h
  have hdisj : V ⊓ W = ⊥ := by
    apply bot_unique
    intro y hy
    obtain hy' | hy' := hrange ▸ (Set.mem_range_self y : i y ∈ Set.range i)
    · exact (hy'.elim hy.1)
    · exact (hy.2 hy').elim
  obtain ⟨s, hsV, hsW⟩ := exists_section_of_disjoint_opens V W hcov hdisj
  obtain ⟨f, hf⟩ := closedRestriction_surjective i hX s
  have hV : V ⊓ Y.basicOpen s = V := by
    rw [← Y.basicOpen_res, hsV, Y.basicOpen_one]
  have hW : W ⊓ Y.basicOpen s = ⊥ := by
    rw [← Y.basicOpen_res, hsW, Y.basicOpen_zero]
  have hpre : i ⁻¹ᵁ X.basicOpen f = V := calc
    i ⁻¹ᵁ X.basicOpen f = Y.basicOpen s := by rw [i.preimage_basicOpen_top, hf]
    _ = (V ⊔ W) ⊓ Y.basicOpen s := by rw [hcov, top_inf_eq]
    _ = V := by rw [inf_sup_right, hV, hW, sup_bot_eq]
  have hle : X.basicOpen f ≤ U := by
    intro z hz
    by_contra hzU
    have hzZ : z ∈ Set.range i := by
      rw [hrange]
      exact Or.inl hzU
    obtain ⟨y, rfl⟩ := hzZ
    have hyV : y ∈ V := by rw [← hpre]; exact hz
    exact hzU hyV
  have hxZ : x ∈ Set.range i := by
    rw [hrange]
    exact Or.inr (Set.mem_singleton x)
  obtain ⟨y, hy⟩ := hxZ
  have hyV : y ∈ V := (show i y ∈ U from hy.symm ▸ hxU)
  have hyf : i y ∈ X.basicOpen f := show y ∈ i ⁻¹ᵁ X.basicOpen f from hpre.symm ▸ hyV
  refine ⟨f, hy ▸ hyf, hle, ?_⟩
  have ha := hU.basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f)
  rwa [X.basicOpen_res, inf_eq_right.mpr hle] at ha

theorem closed_point_affine_neighborhood :
    closed_point_affine_neighborhood.{u} := by
  intro X _ hX x U hx hU hxU
  exact exists_affine_basicOpen_at_closed_point hX x U hx hU hxU

theorem finite_principal_affine_cover : finite_principal_affine_cover.{u} := by
  intro X _ hX
  classical
  by_cases h : Nonempty X
  · let S := { f : Γ(X, ⊤) // IsAffineOpen (X.basicOpen f) }
    let W : X.Opens := ⨆ f : S, X.basicOpen f.val
    have hW : W = ⊤ := by
      by_contra hne
      have hcompl : ((W : Set X)ᶜ).Nonempty := by
        by_contra h'
        apply hne
        apply top_unique
        intro x _
        by_contra hx
        exact h' ⟨x, hx⟩
      obtain ⟨x, hxW, hx⟩ := W.2.isClosed_compl.exists_closed_singleton hcompl
      obtain ⟨U, ⟨V, hV, rfl⟩, hxV, _⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      obtain ⟨f, hxf, -, hf⟩ := closed_point_affine_neighborhood X hX x V hx hV hxV
      exact hxW ((le_iSup (fun f : S => X.basicOpen f.val) ⟨f, hf⟩) hxf)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun f : S => (X.basicOpen f.val : Set X)) (fun f => (X.basicOpen f.val).2)
      (by rw [← Opens.coe_iSup]; change (Set.univ : Set X) ⊆ (W : Set X); rw [hW]; rfl)
    let e := t.equivFin.symm
    refine ⟨t.card, fun k => (e k).val.val, fun k => (e k).val.property, ?_⟩
    apply top_unique
    intro x _
    obtain ⟨f, hfx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hf, hxf⟩ := Set.mem_iUnion.mp hfx
    exact Opens.mem_iSup.mpr ⟨e.symm ⟨f, hf⟩, by simpa using hxf⟩
  · letI : IsEmpty X := not_nonempty_iff.mp h
    refine ⟨0, Fin.elim0, fun i => i.elim0, ?_⟩
    exact Subsingleton.elim _ _

end

end SchemeFoundations.VanishingIdealAffineNeighborhoods
