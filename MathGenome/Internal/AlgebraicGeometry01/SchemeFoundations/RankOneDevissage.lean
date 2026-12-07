import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RankOneDevissage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociatedAffineSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.LocalAtTarget
import Mathlib.RingTheory.Support
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry ZeroObject TensorProduct

universe u

namespace SchemeFoundations.RankOneDevissage

open Specs.SchemeFoundations.CoherentModules
open Specs.SchemeFoundations.RankOneDevissage

noncomputable section

private theorem coherent_of_iso (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules}
    (e : M ≅ N) (hM : IsCoherent M) : IsCoherent N := by
  apply (hc X N).2
  intro U hU
  obtain ⟨hiso, hfin⟩ := (hc X M).1 hM U hU
  let d := (Scheme.Modules.restrictFunctor hU.fromSpec).mapIso e
  have hMqc := (isQuasicoherent_iff_isIso_fromTildeΓ (M.restrict hU.fromSpec)).2 hiso
  have hNqc : (N.restrict hU.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso d hMqc
  have hN := (isQuasicoherent_iff_isIso_fromTildeΓ (N.restrict hU.fromSpec)).1 hNqc
  let es := (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn X U).mapIso e
  exact ⟨hN, Module.Finite.of_surjective es.hom.hom es.toLinearEquiv.surjective⟩

private theorem coherent_zero (hc : coherent_iff_finite_affine_sections.{u})
    (hk : coherent_kernel_cokernel.{u}) (hu : coherent_structure_sheaf.{u})
    (X : Scheme.{u}) [IsLocallyNoetherian X] : IsCoherent (0 : X.Modules) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hO : IsCoherent O := hu X
  have hK := (hk (𝟙 O) hO hO).1
  exact coherent_of_iso hc (isZero_kernel_of_mono (𝟙 O)).isoZero hK

private theorem property_of_iso {X : Scheme.{u}} {P : CoherentModule X → Prop}
    (hzero : ∀ h₀ : IsCoherent (0 : X.Modules), P ⟨0, h₀⟩)
    (hthree : TwoOutOfThree P) (h₀ : IsCoherent (0 : X.Modules))
    {M N : CoherentModule X} (e : M.val ≅ N.val) (hM : P M) : P N := by
  let S := ShortComplex.mk (0 : (0 : X.Modules) ⟶ M.val) e.hom (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso (S := S) (isZero_zero _) inferInstance).shortExact
  exact (hthree S hS h₀ M.property N.property).1 ⟨hzero h₀, hM⟩

private theorem shortExact_of_epi {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Epi f] :
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
  .mk' (ShortComplex.exact_kernel f) inferInstance inferInstance

private theorem property_iff_of_kernel_cokernel {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hk : coherent_kernel_cokernel.{u})
    {P : CoherentModule X → Prop} (hthree : TwoOutOfThree P)
    {M N : CoherentModule X} (f : M.val ⟶ N.val)
    (hker : P ⟨kernel f, (hk f M.property N.property).1⟩)
    (hcoker : P ⟨cokernel f, (hk f M.property N.property).2⟩) :
    P M ↔ P N := by
  let I := Abelian.image f
  let g : M.val ⟶ I := Abelian.factorThruImage f
  let i : I ⟶ N.val := Abelian.image.ι f
  have hi : IsCoherent I :=
    (hk (cokernel.π f) N.property (hk f M.property N.property).2).1
  have h1 : P M ↔ P ⟨I, hi⟩ := by
    let S := ShortComplex.mk (kernel.ι f) g (by
      rw [← cancel_mono i, Category.assoc, Abelian.image.fac, zero_comp, kernel.condition])
    have he : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := S) (S₂ := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := i
        comm₂₃ := by simp [S, g, i] }).2 (ShortComplex.exact_kernel f)
    have hs := hthree S (.mk' he inferInstance (inferInstanceAs (Epi g)))
      (hk f M.property N.property).1 M.property hi
    exact ⟨fun hM => hs.1 ⟨hker, hM⟩, fun hI => hs.2.1 ⟨hker, hI⟩⟩
  have h2 : P ⟨I, hi⟩ ↔ P N := by
    let S := ShortComplex.mk i (cokernel.π f) (by simp [i, I])
    have he : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)) (S₂ := S)
      { τ₁ := g
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by simp [S, g, i] }).1 (ShortComplex.exact_cokernel f)
    have hs := hthree S (.mk' he (inferInstanceAs (Mono i)) inferInstance)
      hi N.property (hk f M.property N.property).2
    exact ⟨fun hI => hs.2.1 ⟨hI, hcoker⟩, fun hN => hs.2.2 ⟨hN, hcoker⟩⟩
  exact h1.trans h2

private theorem coherent_of_affine_quasicoherent_mono
    (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules}
    (f : M ⟶ N) [Mono f] (hN : IsCoherent N)
    (hM : ∀ (U : X.Opens) (hU : IsAffineOpen U), (M.restrict hU.fromSpec).IsQuasicoherent) :
    IsCoherent M := by
  apply (hc X M).2
  intro U hU
  let E := Specs.SchemeFoundations.AffineModuleOperations.sectionsOn X U
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Module.Finite Γ(X, U) (E.obj N) := ((hc X N).1 hN U hU).2
  let : PreservesFiniteLimits E :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  exact ⟨(isQuasicoherent_iff_isIso_fromTildeΓ _).1 (hM U hU),
    Module.Finite.of_injective (E.map f).hom
      ((ModuleCat.mono_iff_injective (E.map f)).1 inferInstance)⟩

private theorem restrict_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  have := LinearAlgebraicGroups.FlatCohomology.flatPullbackExact f
  let : PreservesFiniteLimits (Scheme.Modules.pullback f) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  exact preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback f).symm

private theorem affine_kernel_quasicoherent {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (f : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel f).IsQuasicoherent := by
  let H := Specs.SchemeFoundations.AffineModuleOperations.inclusion R
  let F := (Specs.SchemeFoundations.AffineModuleOperations.affineEquivalence R).functor
  have h := SchemeFoundations.AffineModuleOperations.affine_exact R
  let : PreservesFiniteLimits F := h.2.2.1
  let : PreservesFiniteLimits H := h.2.2.2.2.2.2.1
  let : PreservesFiniteLimits (tilde.functor R) := by
    change PreservesFiniteLimits (Specs.SchemeFoundations.AssociatedAffineSheaves.moduleFunctor R)
    rw [← h.1]
    exact comp_preservesFiniteLimits F H
  have hM : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).1 ‹_›
  have hN : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).1 ‹_›
  let k := moduleSpecΓFunctor.map f
  let e : Arrow.mk ((tilde.functor R).map k) ≅ Arrow.mk f :=
    Arrow.isoMk (@asIso _ _ _ _ _ hM) (@asIso _ _ _ _ _ hN)
      ((tilde.adjunction (R := R)).counit.naturality f).symm
  let d := (PreservesKernel.iso (tilde.functor R) k) ≪≫
    KernelFork.mapIsoOfIsLimit (limit.isLimit _) (limit.isLimit _) e
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso d
    (inferInstanceAs (tilde (kernel k)).IsQuasicoherent)

private theorem coherent_kernel_to_quasicoherent
    (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules} (f : M ⟶ N)
    (hM : IsCoherent M)
    (hN : ∀ (U : X.Opens) (hU : IsAffineOpen U), (N.restrict hU.fromSpec).IsQuasicoherent) :
    IsCoherent (kernel f) := by
  apply coherent_of_affine_quasicoherent_mono hc (kernel.ι f) hM
  intro U hU
  let E := Scheme.Modules.restrictFunctor hU.fromSpec
  let : PreservesFiniteLimits E := restrict_preservesFiniteLimits hU.fromSpec
  let : (E.obj M).IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).2 (((hc X M).1 hM) U hU).1
  let : (E.obj N).IsQuasicoherent := hN U hU
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (PreservesKernel.iso E f).symm (affine_kernel_quasicoherent (E.map f))

private abbrev stalk (X : Scheme.{u}) (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := X.carrier) x

open AdvancedHomologicalAlgebra.SheafTheory (stalkFunctor stalkRing stalkForgetIso)
open AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction
  (stalkPreservesFiniteLimits stalkPreservesFiniteColimits)

private theorem stalk_preservesFiniteLimits (X : Scheme.{u}) (x : X) :
    PreservesFiniteLimits (stalk X x) := by
  let F := stalkFunctor X.ringCatSheaf x
  let E := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) AddCommGrpCat.{u}
  let : PreservesFiniteLimits F := stalkPreservesFiniteLimits _ _
  have hFE : PreservesFiniteLimits (F ⋙ E) := comp_preservesFiniteLimits F E
  let a : F ⋙ E ≅ stalk X x := stalkForgetIso X.ringCatSheaf x
  exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ a hFE

private theorem stalk_preservesFiniteColimits (X : Scheme.{u}) (x : X) :
    PreservesFiniteColimits (stalk X x) := by
  let F := stalkFunctor X.ringCatSheaf x
  let E := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) AddCommGrpCat.{u}
  let : PreservesFiniteColimits F := stalkPreservesFiniteColimits _ _
  have hFE : PreservesFiniteColimits (F ⋙ E) := comp_preservesFiniteColimits F E
  let a : F ⋙ E ≅ stalk X x := stalkForgetIso X.ringCatSheaf x
  exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _ a hFE

private def moduleSupport {X : Scheme.{u}} (M : X.Modules) : Set X :=
  { x | ¬ IsZero ((stalk X x).obj M) }

private theorem isZero_of_support_empty {X : Scheme.{u}} (M : X.Modules)
    (h : moduleSupport M = ∅) : IsZero M := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have e : IsZero (F.obj M) := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 fun x => by
    by_contra hz
    simpa [h] using (show x ∈ moduleSupport M from hz)
  apply (IsZero.iff_id_eq_zero M).mpr
  apply F.map_injective
  exact e.eq_of_src _ _

private theorem support_tilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    moduleSupport (tilde M) = Module.support R M := by
  ext x
  change PrimeSpectrum R at x
  let : x.asIdeal.IsPrime := x.isPrime
  change (¬ IsZero ((tilde M).presheaf.stalk x)) ↔
    Nontrivial (LocalizedModule x.asIdeal.primeCompl M)
  let e := IsLocalizedModule.linearEquiv x.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M) (tilde.toStalk M x).hom
  rw [AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  exact e.toEquiv.nontrivial_congr.symm

private theorem support_restrict {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) :
    moduleSupport (M.restrict j) = j ⁻¹' moduleSupport M := by
  ext y
  change (¬ IsZero ((M.restrict j).presheaf.stalk y)) ↔
    ¬ IsZero (M.presheaf.stalk (j y))
  exact not_congr (((Scheme.Modules.restrictStalkNatIso j y).app M).isZero_iff)

private theorem support_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    moduleSupport M = moduleSupport N :=
  Set.ext fun x => not_congr (((stalk X x).mapIso e).isZero_iff)

private theorem support_preimage_isClosed (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M : X.Modules} (hM : IsCoherent M)
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsClosed (hU.fromSpec ⁻¹' moduleSupport M) := by
  let N := M.restrict hU.fromSpec
  have h := (hc X M).1 hM U hU
  obtain ⟨e, -⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
  let : Module.Finite Γ(X, U)
      ((Specs.SchemeFoundations.AffineModuleOperations.sectionsOn X U).obj M) := h.2
  let : Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj N) :=
    Module.Finite.of_surjective (e.inv.app M).hom (e.symm.app M).toLinearEquiv.surjective
  let i : tilde (moduleSpecΓFunctor.obj N) ≅ N := @asIso _ _ _ _ N.fromTildeΓ h.1
  rw [← support_restrict, ← support_congr i, support_tilde, Module.support_eq_zeroLocus]
  exact PrimeSpectrum.isClosed_zeroLocus _

private theorem support_closed (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M : X.Modules} (hM : IsCoherent M) :
    IsClosed (moduleSupport M) := by
  apply X.affineCover.isOpenCover_opensRange.isClosed_iff_coe_preimage.mpr
  intro i
  let U := (X.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have h := (support_preimage_isClosed hc hM hU).preimage hU.isoSpec.hom.continuous
  have he : ((Subtype.val : U → X) ⁻¹' moduleSupport M) =
      hU.isoSpec.hom ⁻¹' (hU.fromSpec ⁻¹' moduleSupport M) := by
    ext p
    change U.ι p ∈ moduleSupport M ↔ hU.fromSpec (hU.isoSpec.hom p) ∈ moduleSupport M
    exact iff_of_eq (congrArg (· ∈ moduleSupport M) (congrFun
      (show (⇑U.ι : U → X) = ⇑(hU.isoSpec.hom ≫ hU.fromSpec) by
        rw [hU.isoSpec_hom_fromSpec]) p))
  rw [show ((Subtype.val : U → X) ⁻¹' moduleSupport M) = _ from he]
  exact h

private theorem support_subset_of_mono {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Mono f] : moduleSupport M ⊆ moduleSupport N := by
  intro x hx hz
  let : PreservesFiniteLimits (stalk X x) := stalk_preservesFiniteLimits X x
  exact hx (IsZero.of_mono_eq_zero ((stalk X x).map f) (hz.eq_zero_of_tgt _))

private abbrev pointClosure {X : Scheme.{u}} (x : X) : Closeds X :=
  ⟨closure {x}, isClosed_closure⟩

private theorem pointClosure_integral {X : Scheme.{u}} (x : X) :
    IsIntegral (Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme
      X (pointClosure x)) := by
  let Z := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme X (pointClosure x)
  let : IsReduced Z := (SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure
    X (pointClosure x)).1
  let : IrreducibleSpace
      (Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme
        X (pointClosure x)) := Subtype.irreducibleSpace isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

open private finitePresentation_of_affineSections quasicoherent_restrict_of_fromSpec from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension
open private adjunctionUnit closedUnit_epi supportTerm supportTerm_coherent supportTerm_eventually_zero from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Representation.EquivariantCoherentSupportFiltration

private theorem finitePresentation_of_coherent (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M : X.Modules} (hM : IsCoherent M) :
    M.IsFinitePresentation := by
  apply finitePresentation_of_affineSections M
  intro U
  let W : X.Opens := U.1
  have hU : IsAffineOpen W := U.2
  let : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  obtain ⟨hiso, hfin⟩ := (hc X M).1 hM W hU
  have hQ : (M.restrict hU.fromSpec).IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).2 hiso
  exact ⟨@quasicoherent_restrict_of_fromSpec X M U hQ, hfin⟩

private theorem coherent_of_finitePresentation (hc : coherent_iff_finite_affine_sections.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] (M : X.Modules) [M.IsFinitePresentation] :
    IsCoherent M := by
  apply (hc X M).2
  intro U hU
  have h : M.IsQuasicoherent := by
    let Q := (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose
    exact Q.isQuasicoherent
  exact ⟨(isQuasicoherent_iff_isIso_fromTildeΓ _).1
    (@Scheme.Modules.isQuasicoherent_restrictFunctor _ _ hU.fromSpec _ M h),
    LinearAlgebraicGroups.ProjectiveFiniteness.finite_sections_of_isAffineOpen M hU⟩

private theorem zero_pullback_of_support_disjoint {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) (h : Disjoint (Set.range j) (moduleSupport M)) :
    IsZero ((Scheme.Modules.pullback j).obj M) := by
  refine (isZero_of_support_empty (M.restrict j) ?_).of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm
  rw [support_restrict]
  exact Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
    Set.disjoint_left.mp h (Set.mem_range_self y) hy

private theorem property_of_supported (hc : coherent_iff_finite_affine_sections.{u})
    (hu : coherent_structure_sheaf.{u}) (hk : coherent_kernel_cokernel.{u})
    (hp : closed_pushforward_coherent.{u}) {X Z : Scheme.{u}} [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] {P : CoherentModule X → Prop}
    (hzero : ∀ h₀ : IsCoherent (0 : X.Modules), P ⟨0, h₀⟩) (hthree : TwoOutOfThree P)
    (hpush : ∀ N : CoherentModule Z, P ⟨(Scheme.Modules.pushforward i).obj N.val,
      hp i N.val N.property⟩)
    (M : CoherentModule X) (hM : moduleSupport M.val ⊆ Set.range i) : P M := by
  classical
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let : M.val.IsFinitePresentation := finitePresentation_of_coherent hc M.property
  let W : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hW : Set.range W.ι = (Set.range i)ᶜ := W.range_ι
  have hd : Disjoint (Set.range W.ι) (moduleSupport M.val) := by
    rw [hW]
    exact Set.disjoint_left.mpr fun _ hx hy => hx (hM hy)
  obtain ⟨n, hn⟩ :=
    supportTerm_eventually_zero i W.ι hW M.val (zero_pullback_of_support_disjoint W.ι M.val hd)
  have hterm (m : ℕ) : IsCoherent (supportTerm i M.val m) := by
    let : (supportTerm i M.val m).IsFinitePresentation := supportTerm_coherent i M.val m
    exact coherent_of_finitePresentation hc _
  have hfil (n : ℕ) (hn : IsZero (supportTerm i M.val n)) : P ⟨supportTerm i M.val 0, hterm 0⟩ := by
    have step (m : ℕ)
        (h : P ⟨supportTerm i M.val (m + 1), hterm (m + 1)⟩) :
        P ⟨supportTerm i M.val m, hterm m⟩ := by
      let A := supportTerm i M.val m
      let : A.IsFinitePresentation := supportTerm_coherent i M.val m
      let N := (Scheme.Modules.pullback i).obj A
      let : N.IsFinitePresentation :=
        LinearAlgebraicGroups.Representation.EquivariantCoherentClosedImage.pullback_finitePresentation i A
      let hN : IsCoherent N := coherent_of_finitePresentation hc N
      let f := adjunctionUnit i A
      let : Epi f := closedUnit_epi i A
      exact (hthree _ (shortExact_of_epi f)
        (hterm (m + 1)) (hterm m) (hp i N hN)).2.1 ⟨h, hpush ⟨N, hN⟩⟩
    let h0 := coherent_zero hc hk hu X
    have base : P ⟨supportTerm i M.val n, hterm n⟩ :=
      property_of_iso hzero hthree h0 (M := ⟨0, h0⟩)
        hn.isoZero.symm (hzero h0)
    exact Nat.decreasingInduction (m := 0) (n := n)
      (motive := fun m _ => P ⟨supportTerm i M.val m, hterm m⟩)
      (fun m _ => step m) base (Nat.zero_le n)
  exact hfil n hn

private theorem pushforward_support_subset {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : Y.Modules) (T : Closeds X) (hM : moduleSupport M ⊆ f ⁻¹' (T : Set X)) :
    moduleSupport ((Scheme.Modules.pushforward f).obj M) ⊆ (T : Set X) := by
  intro x hx
  by_contra hxT
  apply hx
  let P := (Scheme.Modules.pushforward f).obj M
  change IsZero (P.presheaf.stalk x)
  apply AddCommGrpCat.isZero_iff_subsingleton.2
  refine (subsingleton_iff_forall_eq 0).2 fun t => ?_
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf t
  let W : X.Opens := ⟨(T : Set X)ᶜ, T.isClosed.isOpen_compl⟩
  let V := U ⊓ W
  have hxV : x ∈ V := ⟨hxU, hxT⟩
  let B := f ⁻¹ᵁ V
  have hN : IsZero (M.restrict B.ι) := by
    apply isZero_of_support_empty
    rw [support_restrict]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact z.property.2 (hM hz)
  have hs : Subsingleton Γ(M, B) := by
    let E := SheafOfModules.evaluation B.toScheme.ringCatSheaf (op ⊤)
    have hz : IsZero (E.obj (M.restrict B.ι)) := by
      let : PreservesFiniteLimits E :=
        inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation _ (op ⊤)))
      have c := hN.isTerminal.isTerminalObj E
      exact (isZero_zero _).of_iso (c.uniqueUpToIso (HasZeroObject.zeroIsTerminal))
    have he := M.restrictAppIso B.ι ⊤
    rw [B.ι_image_top] at he
    let : Subsingleton Γ(M.restrict B.ι, ⊤) :=
      ModuleCat.isZero_iff_subsingleton.1 hz
    exact (ConcreteCategory.bijective_of_isIso he.inv).1.subsingleton
  have hzero : P.presheaf.map (homOfLE (inf_le_left : V ≤ U)).op s = 0 :=
    @Subsingleton.elim Γ(P, V) hs _ _
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : V ≤ U)) x hxV, hzero, map_zero]

private theorem restrict_unit_isIso {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.restrictAdjunction j).unit.app M)) := by
  let A := Scheme.Modules.restrictAdjunction j
  have hc : IsIso (A.counit.app ((Scheme.Modules.restrictFunctor j).obj M)) := by
    change IsIso ((Scheme.Modules.restrictAdjunction j).counit.app
      ((Scheme.Modules.restrictFunctor j).obj M))
    infer_instance
  have h : IsIso (((Scheme.Modules.restrictFunctor j).map (A.unit.app M)) ≫
      A.counit.app ((Scheme.Modules.restrictFunctor j).obj M)) := by
    exact (A.left_triangle_components M).symm ▸ (inferInstance : IsIso (𝟙 _))
  exact IsIso.of_isIso_comp_right _ (A.counit.app ((Scheme.Modules.restrictFunctor j).obj M))

private theorem property_of_support_union (hc : coherent_iff_finite_affine_sections.{u})
    (hk : coherent_kernel_cokernel.{u}) {X : Scheme.{u}} [IsLocallyNoetherian X]
    {P : CoherentModule X → Prop} (hthree : TwoOutOfThree P)
    (T₁ T₂ : Closeds X)
    (h₁ : ∀ N : CoherentModule X, moduleSupport N.val ⊆ (T₁ : Set X) → P N)
    (h₂ : ∀ N : CoherentModule X, moduleSupport N.val ⊆ (T₂ : Set X) → P N)
    (M : CoherentModule X) (hM : moduleSupport M.val ⊆ (T₁ : Set X) ∪ T₂) : P M := by
  let U : X.Opens := ⟨(T₁ : Set X)ᶜ, T₁.isClosed.isOpen_compl⟩
  let A := Scheme.Modules.restrictAdjunction U.ι
  let F := Scheme.Modules.restrictFunctor U.ι
  let G := Scheme.Modules.pushforward U.ι
  let N := G.obj (F.obj M.val)
  let f : M.val ⟶ N := A.unit.app M.val
  let : M.val.IsFinitePresentation := finitePresentation_of_coherent hc M.property
  let : M.val.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData M.val).choose.isQuasicoherent
  let : (F.obj M.val).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor U.ι M.val
  let : N.IsQuasicoherent :=
    LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension.openPushforward_isQuasicoherent
      U.ι (F.obj M.val)
  have hK : IsCoherent (kernel f) := coherent_kernel_to_quasicoherent hc f M.property
    (fun _ hU => Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec N)
  have hK' : moduleSupport (kernel f) ⊆ (T₁ : Set X) := by
    intro x hx
    by_contra hxt
    let y : U := ⟨x, hxt⟩
    have hf : IsIso (F.map f) := restrict_unit_isIso U.ι M.val
    let : PreservesFiniteLimits F := restrict_preservesFiniteLimits U.ι
    have he := PreservesKernel.iso F f
    have hz : IsZero (F.obj (kernel f)) :=
      (isZero_kernel_of_mono (F.map f)).of_iso he
    have hy : y ∈ moduleSupport ((kernel f).restrict U.ι) := by
      rw [support_restrict]
      exact hx
    let : PreservesFiniteLimits (stalk U.toScheme y) := stalk_preservesFiniteLimits _ _
    exact hy ((stalk U.toScheme y).map_isZero hz)
  have hN : moduleSupport N ⊆ (T₂ : Set X) := by
    apply pushforward_support_subset
    rw [support_restrict]
    intro y hy
    exact (hM hy).resolve_left y.property
  let I := Limits.image f
  let g : M.val ⟶ I := Limits.factorThruImage f
  let j : I ⟶ N := Limits.image.ι f
  have hI : IsCoherent I := by
    have h := (hk (kernel.ι f) hK M.property).2
    exact coherent_of_iso hc (Abelian.coimageIsoImage' f) h
  have hPI : P ⟨I, hI⟩ := h₂ ⟨I, hI⟩ ((support_subset_of_mono j).trans hN)
  let S := ShortComplex.mk (kernel.ι f) g (by
    rw [← cancel_mono j, Category.assoc, Limits.image.fac, zero_comp, kernel.condition])
  have he : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := S) (S₂ := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := j
      comm₂₃ := by simp [S, g, j] }).2 (ShortComplex.exact_kernel f)
  exact (hthree S (.mk' he inferInstance (inferInstanceAs (Epi g)))
    hK M.property hI).2.1 ⟨h₁ ⟨kernel f, hK⟩ hK', hPI⟩

private theorem biprod_shortExact {X : Scheme.{u}} (M N : X.Modules) :
    (ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N)
      (by simp)).ShortExact := by
  let S := ShortComplex.mk (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N)
      (by simp)
  let split : S.Splitting :=
    { r := biprod.fst
      s := biprod.inr
      f_r := biprod.inl_fst
      s_g := biprod.inr_snd
      id := biprod.total }
  exact split.shortExact

private theorem coherent_biprod (he : coherent_extension.{u})
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules}
    (hM : IsCoherent M) (hN : IsCoherent N) : IsCoherent (M ⊞ N) :=
  he _ (biprod_shortExact M N) hM hN

private theorem coherent_span_of_restrict_iso (hc : coherent_iff_finite_affine_sections.{u})
    (he : coherent_extension.{u})
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (j : Y ⟶ X) [IsOpenImmersion j]
    {M N : X.Modules} (hM : IsCoherent M) (hN : IsCoherent N)
    (e : M.restrict j ≅ N.restrict j) :
    ∃ (H : CoherentModule X) (a : H.val ⟶ M) (b : H.val ⟶ N),
      IsIso ((Scheme.Modules.restrictFunctor j).map a) ∧
      IsIso ((Scheme.Modules.restrictFunctor j).map b) := by
  let F := Scheme.Modules.restrictFunctor j
  let G := Scheme.Modules.pushforward j
  let A := Scheme.Modules.restrictAdjunction j
  let Q := G.obj (F.obj N)
  let f : M ⟶ Q := A.unit.app M ≫ G.map e.hom
  let g : N ⟶ Q := A.unit.app N
  let : N.IsFinitePresentation := finitePresentation_of_coherent hc hN
  let : N.IsQuasicoherent :=
    (SheafOfModules.IsFinitePresentation.exists_quasicoherentData N).choose.isQuasicoherent
  let : (F.obj N).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j N
  let : Q.IsQuasicoherent :=
    LinearAlgebraicGroups.Representation.EquivariantCoherentSubobjectExtension.openPushforward_isQuasicoherent
      j (F.obj N)
  have hK : IsCoherent (kernel (biprod.desc f (-g))) := by
    apply coherent_kernel_to_quasicoherent hc _ (coherent_biprod he hM hN)
    exact fun _ hU => Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec Q
  let d : pullback f g ≅ kernel (biprod.desc f (-g)) :=
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct f g).conePointUniqueUpToIso
      (limit.isLimit _)
  let : PreservesFiniteLimits F := restrict_preservesFiniteLimits j
  have hg : IsIso (F.map g) := restrict_unit_isIso j N
  have hf : IsIso (F.map f) := by
    have h1 : IsIso (F.map (A.unit.app M)) := restrict_unit_isIso j M
    have h2 : IsIso (F.map (G.map e.hom)) := (G ⋙ F).map_isIso e.hom
    have h3 : IsIso (F.map (A.unit.app M) ≫ F.map (G.map e.hom)) := inferInstance
    exact (F.map_comp (A.unit.app M) (G.map e.hom)).symm ▸ h3
  let c := PreservesPullback.iso F f g
  refine ⟨⟨pullback f g, coherent_of_iso hc d.symm hK⟩, pullback.fst f g, pullback.snd f g, ?_, ?_⟩
  · have h : IsIso (c.hom ≫ pullback.fst (F.map f) (F.map g)) := inferInstance
    exact PreservesPullback.iso_hom_fst F f g ▸ h
  · have h : IsIso (c.hom ≫ pullback.snd (F.map f) (F.map g)) := inferInstance
    exact PreservesPullback.iso_hom_snd F f g ▸ h

private theorem property_of_integral_closed_images (hc : coherent_iff_finite_affine_sections.{u})
    (hu : coherent_structure_sheaf.{u}) (hk : coherent_kernel_cokernel.{u})
    (hp : closed_pushforward_coherent.{u}) {X : Scheme.{u}} [IsNoetherian X]
    {P : CoherentModule X → Prop}
    (hzero : ∀ h₀ : IsCoherent (0 : X.Modules), P ⟨0, h₀⟩) (hthree : TwoOutOfThree P)
    (hpush : ∀ (T : Closeds X) (Z : Scheme.{u}) [IsIntegral Z]
      (i : Z ⟶ X) [IsClosedImmersion i], Set.range i = (T : Set X) →
      (∀ S : Closeds X, S < T → ∀ M : CoherentModule X,
        moduleSupport M.val ⊆ (S : Set X) → P M) →
      ∀ N : CoherentModule Z, P ⟨(Scheme.Modules.pushforward i).obj N.val, hp i N.val N.property⟩) :
    ∀ M : CoherentModule X, P M := by
  classical
  have aux (T : Closeds X) : ∀ M : CoherentModule X, moduleSupport M.val ⊆ (T : Set X) → P M := by
    refine (@WellFounded.induction (Closeds X) (· < ·) wellFounded_lt
      (fun S => ∀ M : CoherentModule X, moduleSupport M.val ⊆ (S : Set X) → P M) T ?_)
    intro T ih M hM
    by_cases hT : (T : Set X).Nonempty
    · by_cases hTi : IsIrreducible (T : Set X)
      · obtain ⟨x, hx⟩ := QuasiSober.sober hTi T.isClosed
        have ht : pointClosure x = T := SetLike.coe_injective hx
        let Z := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme
          X (pointClosure x)
        let i := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedImmersion
          X (pointClosure x)
        have hZ : IsIntegral Z := pointClosure_integral x
        obtain ⟨_, hi, hr, _⟩ :=
          SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure X (pointClosure x)
        have : IsClosedImmersion i := hi
        have hrange : Set.range i = (T : Set X) := hr.trans (congrArg (fun C : Closeds X => (C : Set X)) ht)
        exact property_of_supported hc hu hk hp i hzero hthree
          (hpush T Z i hrange ih) M (hrange ▸ hM)
      · have hn : ¬ IsPreirreducible (T : Set X) := fun h => hTi ⟨hT, h⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed] at hn
        push Not at hn
        obtain ⟨A, B, hA, hB, hAB, hTA, hTB⟩ := hn
        let T₁ : Closeds X := ⟨(T : Set X) ∩ A, T.isClosed.inter hA⟩
        let T₂ : Closeds X := ⟨(T : Set X) ∩ B, T.isClosed.inter hB⟩
        have h₁ : T₁ < T := lt_of_le_not_ge Set.inter_subset_left
          (fun h => hTA ((show (T : Set X) ⊆ (T₁ : Set X) from h).trans Set.inter_subset_right))
        have h₂ : T₂ < T := lt_of_le_not_ge Set.inter_subset_left
          (fun h => hTB ((show (T : Set X) ⊆ (T₂ : Set X) from h).trans Set.inter_subset_right))
        apply property_of_support_union hc hk hthree T₁ T₂ (ih _ h₁) (ih _ h₂) M
        intro x hx
        exact (hAB (hM hx)).imp (fun h => ⟨hM hx, h⟩) (fun h => ⟨hM hx, h⟩)
    · have hS : moduleSupport M.val = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hT ⟨x, hM hx⟩)
      let h0 := coherent_zero hc hk hu X
      exact property_of_iso hzero hthree h0 (M := ⟨0, h0⟩)
        (isZero_of_support_empty M.val hS).isoZero.symm (hzero h0)
  intro M
  exact aux ⊤ M (Set.subset_univ _)

private theorem support_kernel_cokernel_excludes_of_restrict
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {M N : X.Modules} (f : M ⟶ N) (y : Y)
    (h : IsIso ((Scheme.Modules.restrictFunctor j).map f)) :
    j y ∉ moduleSupport (kernel f) ∧ j y ∉ moduleSupport (cokernel f) := by
  let F := Scheme.Modules.restrictFunctor j
  let g := F.map f
  let : PreservesFiniteLimits F := restrict_preservesFiniteLimits j
  let : PreservesFiniteColimits F := inferInstanceAs
    (PreservesFiniteColimits (Scheme.Modules.restrictFunctor j))
  have hK : IsZero (F.obj (kernel f)) :=
    (isZero_kernel_of_mono g).of_iso (PreservesKernel.iso F f)
  have hQ : IsZero (F.obj (cokernel f)) :=
    (isZero_cokernel_of_epi g).of_iso (PreservesCokernel.iso F f)
  let : PreservesFiniteLimits (stalk Y y) := stalk_preservesFiniteLimits Y y
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hy : y ∈ moduleSupport ((kernel f).restrict j) := by rwa [support_restrict]
    exact hy ((stalk Y y).map_isZero hK)
  · have hy : y ∈ moduleSupport ((cokernel f).restrict j) := by rwa [support_restrict]
    exact hy ((stalk Y y).map_isZero hQ)

private theorem property_iff_of_restrict_iso
    (hc : coherent_iff_finite_affine_sections.{u}) (he : coherent_extension.{u})
    (hk : coherent_kernel_cokernel.{u}) {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    {P : CoherentModule X → Prop} (hthree : TwoOutOfThree P)
    (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (hsmall : ∀ N : CoherentModule X, j y ∉ moduleSupport N.val → P N)
    (M N : CoherentModule X) (e : M.val.restrict j ≅ N.val.restrict j) : P M ↔ P N := by
  obtain ⟨H, a, b, ha, hb⟩ := coherent_span_of_restrict_iso hc he j M.property N.property e
  have pa := support_kernel_cokernel_excludes_of_restrict j a y ha
  have pb := support_kernel_cokernel_excludes_of_restrict j b y hb
  exact (property_iff_of_kernel_cokernel hk hthree (M := H) (N := M) a
    (hsmall ⟨_, (hk a H.property M.property).1⟩ pa.1)
    (hsmall ⟨_, (hk a H.property M.property).2⟩ pa.2)).symm.trans
    (property_iff_of_kernel_cokernel hk hthree (M := H) (N := N) b
      (hsmall ⟨_, (hk b H.property N.property).1⟩ pb.1)
      (hsmall ⟨_, (hk b H.property N.property).2⟩ pb.2))

private def copies {X : Scheme.{u}} (M : X.Modules) : ℕ → X.Modules
  | 0 => 0
  | n + 1 => copies M n ⊞ M

private theorem copies_coherent (hc : coherent_iff_finite_affine_sections.{u})
    (hu : coherent_structure_sheaf.{u}) (hk : coherent_kernel_cokernel.{u})
    (he : coherent_extension.{u}) {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M : X.Modules} (hM : IsCoherent M) (n : ℕ) : IsCoherent (copies M n) := by
  induction n with
  | zero => exact coherent_zero hc hk hu X
  | succ n ih => exact coherent_biprod he ih hM

private theorem property_copies (hc : coherent_iff_finite_affine_sections.{u})
    (hu : coherent_structure_sheaf.{u}) (hk : coherent_kernel_cokernel.{u})
    (he : coherent_extension.{u}) {X : Scheme.{u}} [IsLocallyNoetherian X]
    {P : CoherentModule X → Prop}
    (hzero : ∀ h₀ : IsCoherent (0 : X.Modules), P ⟨0, h₀⟩) (hthree : TwoOutOfThree P)
    (M : CoherentModule X) (hM : P M) (n : ℕ) :
    P ⟨copies M.val n, copies_coherent hc hu hk he M.property n⟩ := by
  induction n with
  | zero => exact hzero _
  | succ n ih =>
    exact (hthree _ (biprod_shortExact (copies M.val n) M.val)
      (copies_coherent hc hu hk he M.property n)
      (copies_coherent hc hu hk he M.property (n + 1)) M.property).2.1 ⟨ih, hM⟩

/-- The local comparison is an isomorphism with finitely many copies
of the test module on a neighborhood of the generic point. -/
private def GenericComparison : Prop :=
  ∀ (Z : Scheme.{u}) [IsIntegral Z] [IsLocallyNoetherian Z]
    (G M : CoherentModule Z), HasGenericRankOne G.val →
    ∃ (n : ℕ) (Y : Scheme.{u}) (j : Y ⟶ Z) (_ : IsOpenImmersion j) (y : Y),
      j y = genericPoint Z ∧
      Nonempty (M.val.restrict j ≅ (copies G.val n).restrict j)

private theorem devissage_of_generic_comparison
    (hc : coherent_iff_finite_affine_sections.{u}) (hu : coherent_structure_sheaf.{u})
    (hk : coherent_kernel_cokernel.{u}) (he : coherent_extension.{u})
    (hx : closed_pushforward_exact.{u}) (hp : closed_pushforward_coherent.{u})
    (hcomparison : GenericComparison.{u}) :
    Specs.SchemeFoundations.RankOneDevissage.rank_one_devissage.{u} := by
  intro X _ P hzero hthree htest
  apply property_of_integral_closed_images hc hu hk hp hzero hthree
  intro T Z hZ i hi hrange ih M
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  let F := Scheme.Modules.pushforward i
  have hf := hx i
  let : PreservesFiniteLimits F := hf.1
  let : PreservesFiniteColimits F := hf.2
  let Q : CoherentModule Z → Prop := fun N => P ⟨F.obj N.val, hp i N.val N.property⟩
  have hQzero (h₀ : IsCoherent (0 : Z.Modules)) : Q ⟨0, h₀⟩ := by
    let h0 := coherent_zero hc hk hu X
    exact property_of_iso hzero hthree h0 (M := ⟨0, h0⟩)
      (F.map_isZero (isZero_zero _)).isoZero.symm (hzero h0)
  have hQthree : TwoOutOfThree Q := by
    intro S hs h₁ h₂ h₃
    exact hthree (S.map F) (hs.map_of_exact F)
      (hp i _ h₁) (hp i _ h₂) (hp i _ h₃)
  have hsmall (N : CoherentModule Z) (hη : genericPoint Z ∉ moduleSupport N.val) : Q N := by
    let S : Closeds X := ⟨i '' moduleSupport N.val,
      i.isClosedEmbedding.isClosedMap _ (support_closed hc N.property)⟩
    have hS : S < T := by
      apply lt_of_le_not_ge
      · intro x hx
        change x ∈ (T : Set X)
        rw [← hrange]
        obtain ⟨z, -, rfl⟩ := (show x ∈ i '' moduleSupport N.val from hx)
        exact Set.mem_range_self z
      · intro hTS
        have hηT : i (genericPoint Z) ∈ T := by
          change i (genericPoint Z) ∈ (T : Set X)
          rw [← hrange]
          exact Set.mem_range_self _
        obtain ⟨z, hz, eh⟩ := (show i (genericPoint Z) ∈ i '' moduleSupport N.val from hTS hηT)
        exact hη (i.isClosedEmbedding.injective eh ▸ hz)
    exact ih S hS ⟨F.obj N.val, hp i N.val N.property⟩
      (pushforward_support_subset i N.val S (fun z hz => ⟨z, hz, rfl⟩))
  obtain ⟨G, hG, hGC, hPG⟩ := htest Z i
  have hQG : Q G := hPG
  obtain ⟨n, Y, j, hj, y, hy, ⟨e⟩⟩ := hcomparison Z G M hG
  let L : CoherentModule Z := ⟨copies G.val n, copies_coherent hc hu hk he G.property n⟩
  have hQL : Q L := property_copies hc hu hk he hQzero hQthree G hQG n
  exact (property_iff_of_restrict_iso hc he hk hQthree j y
    (fun N hn => hsmall N (hy ▸ hn)) M L e).2 hQL

private theorem exists_away_linearEquiv {R M N : Type u}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (e : LocalizedModule (nonZeroDivisors R) M ≃ₗ[R] LocalizedModule (nonZeroDivisors R) N) :
    ∃ r : R, r ≠ 0 ∧ Nonempty
      (LocalizedModule.Away r M ≃ₗ[Localization.Away r] LocalizedModule.Away r N) := by
  let : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  let : Module.FinitePresentation R N := Module.finitePresentation_of_finite R N
  obtain ⟨r, hr, l, _⟩ := Module.FinitePresentation.exists_lift_equiv_of_isLocalizedModule
    (nonZeroDivisors R) (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) e
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, ⟨l⟩⟩

private def extendScalarsTensorEquivOfRingHom {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{u} A) :
    let : Algebra A B := f.toAlgebra
    (ModuleCat.extendScalars f).obj M ≃ₗ[B] (B ⊗[A] M) :=
  LinearEquiv.refl _ _

private theorem extendScalarsTensorEquiv {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (M : ModuleCat.{u} A) :
    Nonempty ((ModuleCat.extendScalars (algebraMap A B)).obj M ≃ₗ[B] (B ⊗[A] M)) := by
  have e := extendScalarsTensorEquivOfRingHom (algebraMap A B) M
  dsimp only at e
  rw [toAlgebra_algebraMap] at e
  exact ⟨e⟩

set_option backward.isDefEq.respectTransparency false in
private def tilde_restrict_basicOpen_iso {R : CommRingCat.{u}}
    (M N : ModuleCat.{u} R) (r : R)
    (e : LocalizedModule.Away r M ≃ₗ[Localization.Away r] LocalizedModule.Away r N) :
    let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
    (tilde M).restrict U.ι ≅ (tilde N).restrict U.ι := by
  intro U
  let S := CommRingCat.of (Localization.Away r)
  let φ : R ⟶ S := CommRingCat.ofHom (algebraMap R (Localization.Away r))
  let f := Spec.map φ
  let d := (basicOpenIsoSpecAway r).hom
  haveI : IsOpenImmersion f := IsOpenImmersion.of_isLocalization r
  haveI : IsOpenImmersion d := IsOpenImmersion.of_isIso d
  haveI : IsOpenImmersion (d ≫ f) := inferInstance
  have hd : d ≫ f = U.ι :=
    basicOpenIsoSpecAway_hom_SpecMap r
  let converted (L : ModuleCat.{u} R) :
      (ModuleCat.extendScalars φ.hom).obj L ≃ₗ[Localization.Away r] (Localization.Away r ⊗[R] L) :=
    (extendScalarsTensorEquiv (B := Localization.Away r) L).some
  let c : (ModuleCat.extendScalars φ.hom).obj M ≅ (ModuleCat.extendScalars φ.hom).obj N :=
    LinearEquiv.toModuleIso ((converted M).trans
      ((((LocalizedModule.equivTensorProduct (.powers r) M).symm.trans e).trans
        (LocalizedModule.equivTensorProduct (.powers r) N)).trans (converted N).symm))
  let k := SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison R S φ
  let i : (tilde M).restrict f ≅ (tilde N).restrict f :=
    (Scheme.Modules.restrictFunctorIsoPullback f).app (tilde M) ≪≫ k.app M ≪≫
      (tilde.functor S).mapIso c ≪≫ (k.app N).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app (tilde N)).symm
  let j := (Scheme.Modules.restrictFunctorComp d f).symm ≪≫ Scheme.Modules.restrictFunctorCongr hd
  exact (j.app (tilde M)).symm ≪≫ (Scheme.Modules.restrictFunctor d).mapIso i ≪≫ j.app (tilde N)

open private moduleStalk moduleStalk_germ_smul moduleStalk_representatives moduleStalkAdjunction pullbackStalk from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

set_option backward.isDefEq.respectTransparency false in
private theorem generic_moduleStalk_rank_one {Z : Scheme.{u}} [IsIntegral Z]
    (G : Z.Modules) (hG : HasGenericRankOne G) :
    Nonempty (((moduleStalk (genericPoint Z)).obj G) ≃ₗ[Z.functionField] Z.functionField) := by
  let M : PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ CommRingCat RingCat) := G.val
  let m : Module Z.functionField ↑(TopCat.Presheaf.stalk (X := Z) M.presheaf (genericPoint Z)) :=
    inferInstance
  let V : ModuleCat.{u} Z.functionField :=
    @ModuleCat.of _ _ ↑(G.presheaf.stalk (genericPoint Z)) _ m
  let : Module Z.functionField V := V.isModule
  change Nonempty (V ≃ₗ[Z.functionField] Z.functionField) at hG
  obtain ⟨e⟩ := hG
  let F := (moduleStalk (genericPoint Z)).obj G
  let d : F ≃ₗ[Z.functionField] V :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro r s
        obtain ⟨U, hU, a, b, rfl, rfl⟩ :=
          moduleStalk_representatives (genericPoint Z) G r s
        exact (moduleStalk_germ_smul (genericPoint Z) G U hU a b).symm.trans
          (M.germ_smul (genericPoint Z) U hU a b) }
  exact ⟨d.trans e⟩

set_option backward.isDefEq.respectTransparency false in
private def tilde_moduleStalk_restrictScalars {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) (p : PrimeSpectrum R) :
    let k : R ⟶ (Spec R).presheaf.stalk p := StructureSheaf.toStalk R p
    LocalizedModule p.asIdeal.primeCompl M ≃ₗ[R]
      (ModuleCat.restrictScalars k.hom).obj ((moduleStalk p).obj (tilde M)) := by
  intro k
  let F := (moduleStalk p).obj (tilde M)
  let V := (ModuleCat.restrictScalars k.hom).obj F
  let N := moduleStructurePresheaf R M
  let W := ModuleCat.of R ((tilde M).presheaf.stalk p)
  let C : W ≃ₗ[R] V :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro a s
        obtain ⟨U, hU, b, hb⟩ := TopCat.Presheaf.exists_germ_eq (tilde M).presheaf s
        change _ = s at hb
        subst s
        have h₁ : (Spec R).presheaf.germ U p hU (algebraMap R Γ(Spec R, U) a) = k a := by
          exact (ConcreteCategory.comp_apply ..).symm.trans
            (StructureSheaf.algebraMap_germ_apply (R := R) U p hU a)
        have h₁' : (structurePresheafInCommRingCat R).germ U p hU
            (algebraMap R Γ(Spec R, U) a) = StructureSheaf.toStalk R p a := h₁
        have h₂ := moduleStalk_germ_smul p (tilde M) U hU (algebraMap R Γ(Spec R, U) a) b
        have h₃ := N.germ_smul p U hU (algebraMap R Γ(Spec R, U) a) b
        rw [h₁] at h₂
        rw [h₁'] at h₃
        exact h₃.symm.trans h₂ }
  exact (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap _ M) (tilde.toStalk M p).hom).trans C

private def extendScalarsUnit {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of A A) ≅ ModuleCat.of B B :=
  letI : Algebra A B := f.toAlgebra
  LinearEquiv.toModuleIso ((extendScalarsTensorEquivOfRingHom f (ModuleCat.of A A)).trans
    (TensorProduct.AlgebraTensorModule.rid A B B))

private theorem restrict_generic_moduleStalk_rank_one {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (j : Y ⟶ Z) [IsOpenImmersion j]
    (G : Z.Modules) (hG : HasGenericRankOne G) :
    Nonempty (((moduleStalk (genericPoint Y)).obj (G.restrict j)) ≅
      ModuleCat.of Y.functionField Y.functionField) := by
  let y := genericPoint Y
  have hη : j y = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  have hrank : Nonempty ((moduleStalk (j y)).obj G ≅
      ModuleCat.of (Z.presheaf.stalk (j y)) (Z.presheaf.stalk (j y))) := by
    rw [hη]
    obtain ⟨e⟩ := generic_moduleStalk_rank_one G hG
    exact ⟨LinearEquiv.toModuleIso e⟩
  obtain ⟨e⟩ := hrank
  let B := moduleStalk y
  let S := ModuleCat.extendScalars (j.stalkMap y).hom
  exact ⟨B.mapIso ((Scheme.Modules.restrictFunctorIsoPullback j).app G) ≪≫
    (pullbackStalk j y).app G ≪≫ S.mapIso e ≪≫ extendScalarsUnit (j.stalkMap y).hom⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_tilde_moduleStalk {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) [Module.Finite R M] (p : PrimeSpectrum R) :
    Module.Finite ((Spec R).presheaf.stalk p) ((moduleStalk p).obj (tilde M)) := by
  let A := (Spec R).presheaf.stalk p
  let k : R ⟶ A := StructureSheaf.toStalk R p
  let F := (moduleStalk p).obj (tilde M)
  let : Algebra R A := k.hom.toAlgebra
  let : IsLocalization p.asIdeal.primeCompl A := StructureSheaf.IsLocalization.to_stalk R p
  let : Module R F := ((ModuleCat.restrictScalars k.hom).obj F).isModule
  let : IsScalarTower R A F := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[R] F := tilde_moduleStalk_restrictScalars M p
  let l := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M
  let f := e.toLinearMap.comp l
  have : IsLocalizedModule p.asIdeal.primeCompl f :=
    IsLocalizedModule.of_linearEquiv p.asIdeal.primeCompl l e
  exact Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl f

private theorem finrank_copies {X : Scheme.{u}} {K : Type u} [Field K]
    (F : X.Modules ⥤ ModuleCat.{u} K) [PreservesFiniteColimits F]
    (G : X.Modules) (hG : F.obj G ≅ ModuleCat.of K K) (n : ℕ) :
    Module.Finite K (F.obj (copies G n)) ∧ Module.finrank K (F.obj (copies G n)) = n := by
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  induction n with
  | zero =>
    have h : IsZero (F.obj (copies G 0)) := F.map_isZero (isZero_zero _)
    have : Subsingleton (F.obj (copies G 0)) := ModuleCat.isZero_iff_subsingleton.1 h
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ n ih =>
    let e := F.mapBiprod (copies G n) G ≪≫
      biprod.mapIso (Iso.refl _) hG ≪≫ ModuleCat.biprodIsoProd _ _
    let : Module.Finite K (F.obj (copies G n)) := ih.1
    refine ⟨Module.Finite.equiv e.toLinearEquiv.symm, ?_⟩
    change Module.finrank K (F.obj (copies G n ⊞ G)) = n + 1
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change Module.finrank K ((F.obj (copies G n)) × K) = n + 1
    rw [Module.finrank_prod, ih.2, Module.finrank_self]

set_option backward.isDefEq.respectTransparency false in
private theorem generic_comparison
    (hc : coherent_iff_finite_affine_sections.{u}) (hu : coherent_structure_sheaf.{u})
    (hk : coherent_kernel_cokernel.{u}) (he : coherent_extension.{u}) :
    GenericComparison.{u} := by
  classical
  intro Z _ _ G M hG
  obtain ⟨U, hU, hη, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint Z) (by simp)
  let R := Γ(Z, U)
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Nonempty U := ⟨⟨genericPoint Z, hη⟩⟩
  let : IsDomain R := IsIntegral.component_integral U
  let j := hU.fromSpec
  let p := genericPoint (Spec R)
  let K := (Spec R).functionField
  let F := Scheme.Modules.restrictFunctor j ⋙ moduleStalk p
  let E := moduleSpecΓFunctor (R := R)
  let T (N : Z.Modules) := E.obj (N.restrict j)
  have fsec (N : CoherentModule Z) : Module.Finite R (T N.val) := by
    let hs := ((hc Z N.val).1 N.property U hU).2
    obtain ⟨e, -⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
    exact Module.Finite.of_surjective (e.inv.app N.val).hom (e.symm.app N.val).toLinearEquiv.surjective
  let affine (N : CoherentModule Z) : tilde (T N.val) ≅ N.val.restrict j :=
    @asIso _ _ _ _ _ ((hc Z N.val).1 N.property U hU).1
  let : Module.Finite R (T M.val) := fsec M
  let : Module.Finite K ((moduleStalk p).obj (tilde (T M.val))) :=
    finite_tilde_moduleStalk (T M.val) p
  let uM : (moduleStalk p).obj (tilde (T M.val)) ≅ F.obj M.val :=
    (moduleStalk p).mapIso (affine M)
  let hF : Module.Finite K (F.obj M.val) := Module.Finite.equiv uM.toLinearEquiv
  let n := Module.finrank K (F.obj M.val)
  let N : CoherentModule Z := ⟨copies G.val n, copies_coherent hc hu hk he G.property n⟩
  obtain ⟨eG⟩ := restrict_generic_moduleStalk_rank_one j G.val hG
  let : F.IsLeftAdjoint :=
    ((Scheme.Modules.restrictAdjunction j).comp (moduleStalkAdjunction p)).isLeftAdjoint
  obtain ⟨hN, hn⟩ := finrank_copies F G.val eG n
  let e' : F.obj M.val ≃ₗ[K] F.obj N.val :=
    LinearEquiv.ofFinrankEq (F.obj M.val) (F.obj N.val) hn.symm
  let e : F.obj M.val ≅ F.obj N.val := LinearEquiv.toModuleIso e'
  let k : R ⟶ (Spec R).presheaf.stalk p := StructureSheaf.toStalk R p
  let L := ModuleCat.restrictScalars k.hom
  let d₁ := (tilde_moduleStalk_restrictScalars (T M.val) p).trans
    (L.mapIso ((moduleStalk p).mapIso (affine M))).toLinearEquiv
  let d₂ := (tilde_moduleStalk_restrictScalars (T N.val) p).trans
    (L.mapIso ((moduleStalk p).mapIso (affine N))).toLinearEquiv
  have de := d₁.trans ((L.mapIso e).toLinearEquiv.trans d₂.symm)
  have hs : p.asIdeal.primeCompl = nonZeroDivisors R := by
    have hp : p = (⊥ : PrimeSpectrum R) := genericPoint_eq_bot_of_affine R
    ext x
    change x ∉ p.asIdeal ↔ x ∈ nonZeroDivisors R
    rw [hp, mem_nonZeroDivisors_iff_ne_zero]
    exact Iff.rfl
  have de' : LocalizedModule (nonZeroDivisors R) (T M.val) ≃ₗ[R]
      LocalizedModule (nonZeroDivisors R) (T N.val) :=
    (congrArg (fun S : Submonoid R =>
      LocalizedModule S (T M.val) ≃ₗ[R] LocalizedModule S (T N.val)) hs) ▸ de
  let : Module.Finite R (T N.val) := fsec N
  obtain ⟨r, hr, ⟨er⟩⟩ := exists_away_linearEquiv de'
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have hD : p ∈ D := by
    change r ∉ p.asIdeal
    rw [show p = (⊥ : PrimeSpectrum R) from genericPoint_eq_bot_of_affine R]
    exact hr
  let y : D := ⟨p, hD⟩
  let a := (Scheme.Modules.restrictFunctorComp D.ι j)
  let H := Scheme.Modules.restrictFunctor D.ι
  let hloc : M.val.restrict (D.ι ≫ j) ≅ N.val.restrict (D.ι ≫ j) :=
    a.app M.val ≪≫ (H.mapIso (affine M)).symm ≪≫
      tilde_restrict_basicOpen_iso (T M.val) (T N.val) r er ≪≫
      H.mapIso (affine N) ≪≫ (a.app N.val).symm
  exact ⟨n, D.toScheme, D.ι ≫ j, inferInstance, y,
    genericPoint_eq_of_isOpenImmersion j, ⟨hloc⟩⟩

private theorem rank_one_devissage_of_coherence
    (hc : coherent_iff_finite_affine_sections.{u}) (hu : coherent_structure_sheaf.{u})
    (hk : coherent_kernel_cokernel.{u}) (he : coherent_extension.{u})
    (hx : closed_pushforward_exact.{u}) (hp : closed_pushforward_coherent.{u}) :
    Specs.SchemeFoundations.RankOneDevissage.rank_one_devissage.{u} :=
  devissage_of_generic_comparison hc hu hk he hx hp (generic_comparison hc hu hk he)

/-- Generic-rank-one tests suffice for dévissage of coherent modules on a Noetherian scheme. -/
theorem rank_one_devissage : Specs.SchemeFoundations.RankOneDevissage.rank_one_devissage.{u} :=
  rank_one_devissage_of_coherence.{u}
    CoherentModules.coherent_iff_finite_affine_sections.{u}
    CoherentModules.coherent_structure_sheaf.{u}
    CoherentModules.coherent_kernel_cokernel.{u}
    CoherentModules.coherent_extension.{u}
    CoherentModules.closed_pushforward_exact.{u}
    CoherentModules.closed_pushforward_coherent.{u}

end

end SchemeFoundations.RankOneDevissage
