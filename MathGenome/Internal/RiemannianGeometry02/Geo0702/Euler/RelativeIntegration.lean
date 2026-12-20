import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.RelativeIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.RelativeCochains
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.ConeKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Geo0702.Euler.RelativeIntegration

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open SmoothManifolds (ModelKind differential differential_spec)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.MapData (IsSmoothMap)
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open P202Specs.UniversalCoefficients.Algebraic (cycles cyclesMap)
open P202Specs.UniversalCoefficientsCohomology (cycleClass quotientHomologyEquiv)
open P202.UniversalCoefficientsCohomology (cycleClass_map cycleClass_surjective evaluation_formula)
open Top03Specs.DeRham.RelativeCochains
open Top03.DeRham (RealCochain)
open Top03.DeRham.ExactComparisonSpec (relativeCone relativeConeMap relativeConeProjection)
open Specs.Geo0702.Euler.RelativeIntegration
open Specs.Geo0702.Euler.DeRhamBridge (calculus integration integrateCochainValue)
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo06.DeRhamComplex (complexValue)
open Geo0702.Cohomology.Spec (relativePullback forgetRelative relativeEval)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u
variable {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

theorem coneDifferential : coneDifferentialType.{u} := by
  intro n a M _ S U q x
  exact Top03.DeRham.relativeCone_d_apply (formsRestriction S U) q x

private theorem forms_negative (S : SmoothManifold n a M) (k : ℕ) :
    IsZero ((forms S).X (.negSucc k)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (ULift.{u} (Fin 0) → ℝ)
  infer_instance

private theorem integrationMap_natural (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f) :
    formsPullback S T f hf ≫ integrationMap S =
      integrationMap T ≫ smoothCochainMap S T f hf := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | negSucc k => exact (forms_negative T k).eq_of_src _ _
  | ofNat k =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact Geo0702.Euler.DeRhamBridge.cochainNaturality f hf k

theorem comparisonSquare : comparisonSquareType.{u} := by
  intro n a M _ S U
  exact integrationMap_natural (inducedOpen S U) S Subtype.val
    (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)

private theorem formsPullback_comp {l : ℕ} {c : ModelKind} {P : Type u} [TopologicalSpace P]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (W : SmoothManifold l c P)
    (f : M → N) (g : N → P) (hf : IsSmoothMap S T f) (hg : IsSmoothMap T W g)
    (hgf : IsSmoothMap S W (g ∘ f)) :
    formsPullback T W g hg ≫ formsPullback S T f hf = formsPullback S W (g ∘ f) hgf := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | negSucc k => exact (forms_negative W k).eq_of_src _ _
  | ofNat k =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    apply Subtype.ext
    let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue T) f hf
    let G := Geo06.DeRhamComplex.pullback (canonicalCalculusValue T) (canonicalCalculusValue W) g hg
    let H := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue W) (g ∘ f) hgf
    change (F.forms k (G.forms k ω)).val = (H.forms k ω).val
    rw [F.forms_apply, G.forms_apply, H.forms_apply]
    exact (SmoothManifolds.FormPullbackResults.pullback_comp S T W f g hf hg
      (differential S T f hf) (differential T W g hg) (differential S W (g ∘ f) hgf)
      (differential_spec S T f hf) (differential_spec T W g hg)
      (differential_spec S W (g ∘ f) hgf) k ω.val).symm

theorem pairSquare : pairSquareType.{u} := by
  intro n m a b M N _ _ S T U V f hf hUV
  let hi := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U
  have hc : IsSmoothMap (inducedOpen S U) T (fun x => f x.val) :=
    SmoothManifolds.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hi hf
  unfold FormPairSquare
  change formsPullback (inducedOpen T V) T Subtype.val _ ≫ _ = _ ≫
    formsPullback (inducedOpen S U) S Subtype.val hi
  exact (formsPullback_comp (inducedOpen S U) (inducedOpen T V) T
    (mapOnOpen U V f hUV) Subtype.val (mapOnOpen_smooth S T U V f hf hUV) _ hc).trans
    (formsPullback_comp (inducedOpen S U) S T Subtype.val f hi hf hc).symm

private abbrev absFormEquiv (S : SmoothManifold n a M) (q : ℕ) :
    deRhamValue S (q : ℤ) ≃ₗ[ℝ] (forms S).homology (q : ℤ) :=
  P202.DeRhamComparison.CategoricalBridge.cohomologyEquiv
    (SmoothManifolds.MayerVietorisData.globalComplex (calculus S)) (forms S)
    (fun _ => LinearEquiv.refl ℝ _)
    (by
      intro k ω
      exact congrArg (fun d => d ω)
        (CochainComplex.of_d _ _ (k : ℤ) :
          (forms S).d (k : ℤ) ((k : ℤ) + 1) = ModuleCat.ofHom (exteriorDerivativeValue S k)))
    (by exact (forms_negative S 0).eq_of_src _ _) q

private theorem absFormEquiv_cycle (S : SmoothManifold n a M) (q : ℕ)
    (ω : (calculus S).closed q) (y : cycles (forms S) (q : ℤ)) (hy : y.val = ω.val) :
    absFormEquiv S q (deRhamClassValue S q ω) = cycleClass ℝ (forms S) (q : ℤ) y := by
  refine (P202.DeRhamComparison.CategoricalBridge.cohomologyEquiv_class
    (SmoothManifolds.MayerVietorisData.globalComplex (calculus S)) (forms S)
    (fun _ => LinearEquiv.refl ℝ _) _ _ q ω).trans ?_
  exact congrArg (cycleClass ℝ (forms S) (q : ℤ)) (Subtype.ext hy.symm)

private theorem integration_class (S : SmoothManifold n a M) (q : ℕ)
    (ω : (calculus S).closed q) :
    homologyMap (integrationMap S) (q : ℤ)
      (absFormEquiv S q (deRhamClassValue S q ω)) =
        P202.DeRhamComparison.smoothIntegrationCohomology S (integration S) q
          (deRhamClassValue S q ω) := by
  let y : cycles (forms S) (q : ℤ) := ⟨ω.val, by
    change ((forms S).d (q : ℤ) ((ComplexShape.up ℤ).next (q : ℤ))).hom ω.val = 0
    rw [CochainComplex.next]
    have hd : (forms S).d (q : ℤ) ((q : ℤ) + 1) =
        ModuleCat.ofHom (exteriorDerivativeValue S q) := CochainComplex.of_d _ _ (q : ℤ)
    rw [hd]
    exact ω.property⟩
  change _ = P202.DeRhamComparison.smoothIntegrationCohomology S (integration S) q
    ((calculus S).classOf q ω)
  rw [absFormEquiv_cycle S q ω y rfl, cycleClass_map,
    P202.DeRhamComparison.smoothIntegrationCohomology_class]
  rw [P202.UniversalCoefficientsCohomology.cycleClass_eq]
  apply congrArg ((smoothCochains S).homologyπ (q : ℤ))
  apply (ModuleCat.mono_iff_injective ((smoothCochains S).iCycles (q : ℤ))).mp inferInstance
  rw [P202.DeRhamComparison.integrationToCycles_i]
  let v := cyclesMap (integrationMap S) (q : ℤ) y
  exact DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom ((smoothCochains S).sc (q : ℤ)).moduleCatCyclesIso_inv_iCycles) v

private theorem integration_quasiIso (S : SmoothManifold n a M) :
    QuasiIso (integrationMap S) := by
  rw [quasiIso_iff]
  intro q
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  cases q with
  | negSucc k =>
    have ht := P202.CohomologyPairs.dual_isZero ℝ ℝ _ ((smoothComplex S).isZero_extend_X
      (P202Specs.SingularChains.degreeEmbedding 0) (.negSucc k)
      (by intro j; change (0 : ℤ) + j ≠ .negSucc k; omega))
    exact (ShortComplex.isZero_homology_of_isZero_X₂ _ (forms_negative S k)).isIso
      (ShortComplex.isZero_homology_of_isZero_X₂ _ ht) _
  | ofNat k =>
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hbij := P202.DeRhamComparison.smoothIntegrationCohomology_bijective_of_comparison S
      (integration S) (Specs.Geo0702.Euler.DeRhamBridge.comparisonValue S)
      (Geo0702.Euler.DeRhamBridge.integrationComparison S) k
    have he : (fun y => homologyMap (integrationMap S) (k : ℤ) y) =
        (P202.DeRhamComparison.smoothIntegrationCohomology S (integration S) k) ∘
          (absFormEquiv S k).symm := by
      funext y
      obtain ⟨x, rfl⟩ := (absFormEquiv S k).surjective y
      rw [Function.comp_apply, LinearEquiv.symm_apply_apply]
      obtain ⟨ω, rfl⟩ := ((calculus S).boundaries k).mkQ_surjective x
      exact integration_class S k ω
    change Function.Bijective (fun y => homologyMap (integrationMap S) (k : ℤ) y)
    rw [he]
    exact hbij.comp (absFormEquiv S k).symm.bijective

private theorem restriction_quasiIso (S : SmoothManifold n a M) : QuasiIso (restriction S) := by
  rw [quasiIso_iff]
  intro q
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).mpr
    (P202.SmoothSingularComparison.smoothSingularComparison.1 S q).2

theorem comparisonQuasiIsos : comparisonQuasiIsosType.{u} := by
  intro n a M _ S U h
  refine ⟨Top03.DeRham.quasiIso_relativeConeMap _ _ _ _ h
    (integration_quasiIso S) (integration_quasiIso (inducedOpen S U)), ?_⟩
  have hs := Top03.DeRham.comparison_rows S U
  let cmp : ordinaryRow U ⟶ smoothRow S U :=
    ⟨relativeComparison S U, restriction S, restriction (inducedOpen S U), hs.1, hs.2.symm⟩
  have : QuasiIso (relativeComparison S U) := Top03.DeRham.quasiIso_left cmp
    (shortExact_of_degreewise_shortExact _ (Top03.DeRham.ordinary_exact U))
    (shortExact_of_degreewise_shortExact _ (Top03.DeRham.smooth_exact S U))
    (restriction_quasiIso S) (restriction_quasiIso (inducedOpen S U))
  have : QuasiIso (Top03.DeRham.kernelToRelativeCone (smoothOpenRestriction S U)) :=
    Top03.DeRham.quasiIso_kernelToRelativeCone _ (fun q =>
      (Top03.DeRham.restriction_surjective S U q).2)
  change QuasiIso (relativeComparison S U ≫ Top03.DeRham.kernelToRelativeCone _)
  infer_instance

private def comparisonEquiv : ComparisonFamily.{u} := fun S U q =>
  let h := comparisonSquare S U
  letI := (comparisonQuasiIsos S U h).1
  letI := (comparisonQuasiIsos S U h).2
  ((asIso (homologyMap (coneIntegration S U h) q)).toLinearEquiv).trans
    ((asIso (homologyMap (singularToSmoothCone S U) q)).toLinearEquiv.symm)

private theorem comparison_characterization : IsComparison comparisonEquiv.{u} := by
  intro n a M _ S U q h x
  have := (comparisonQuasiIsos S U h).2
  change (asIso (homologyMap (singularToSmoothCone S U) q)).toLinearEquiv
      (((asIso (homologyMap (singularToSmoothCone S U) q)).toLinearEquiv.symm)
        (homologyMap (coneIntegration S U h) q x)) = _
  exact LinearEquiv.apply_symm_apply _ _

private def smoothConePullback (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (f : M → N) (hf : IsSmoothMap S T f) (hUV : Set.MapsTo f U V) :
    smoothCone T V ⟶ smoothCone S U :=
  relativeConeMap _ _ (smoothCochainMap S T f hf) (smoothPullbackOnOpen S T U V f hf hUV)
    (smoothOpenRestriction_natural S T U V f hf hUV)

private theorem homology_comm_apply {A B C D : RealCochain.{u}}
    {f : A ⟶ B} {g : B ⟶ D} {i : A ⟶ C} {j : C ⟶ D} (h : f ≫ g = i ≫ j)
    (q : ℤ) (x : A.homology q) :
    homologyMap g q (homologyMap f q x) = homologyMap j q (homologyMap i q x) := by
  have hh := congrArg (fun F => homologyMap F q) h
  rw [homologyMap_comp, homologyMap_comp] at hh
  exact congrArg (fun F => F x) hh

private theorem comparison_natural : IsNatural comparisonEquiv.{u} := by
  intro n m a b M N _ _ S T U V f hf hUV h q x
  let F := formsConePullback S T U V f hf hUV h
  let G := smoothConePullback S T U V f hf hUV
  let J := ordinaryPullback S T U V f hf hUV
  let hS := comparisonSquare S U
  let hT := comparisonSquare T V
  have hF : F ≫ coneIntegration S U hS = coneIntegration T V hT ≫ G := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Prod.ext
      (congrArg (fun L => L.f k z.1) (integrationMap_natural S T f hf))
      (congrArg (fun L => L.f (k + (-1)) z.2)
        (integrationMap_natural (inducedOpen S U) (inducedOpen T V)
          (mapOnOpen U V f hUV) (mapOnOpen_smooth S T U V f hf hUV)))
  have hJ : J.τ₁ ≫ singularToSmoothCone S U = singularToSmoothCone T V ≫ G := by
    unfold singularToSmoothCone
    rw [← Category.assoc, (Top03.DeRham.pair_pullback S T U V f hf hUV).2.2,
      Category.assoc, Category.assoc]
    exact congrArg (relativeComparison T V ≫ ·)
      (Top03.DeRham.kernelToRelativeCone_natural _ _ _ _ (smoothOpenRestriction_natural S T U V f hf hUV))
  have := (comparisonQuasiIsos S U hS).2
  apply (asIso (homologyMap (singularToSmoothCone S U) q)).toLinearEquiv.injective
  change homologyMap (singularToSmoothCone S U) q
    (comparisonEquiv S U q (homologyMap F q x)) =
    homologyMap (singularToSmoothCone S U) q (homologyMap J.τ₁ q (comparisonEquiv T V q x))
  rw [comparison_characterization S U q hS, homology_comm_apply hF,
    homology_comm_apply hJ, comparison_characterization T V q hT]


private theorem quotientChainMap_kills_open (S : SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) :
    openChainInclusion S U ≫ quotientChainMap S U = 0 := by
  unfold quotientChainMap openChainInclusion
  rw [← Category.assoc, P202.SmoothSingularComparison.ordinaryInclusion_natural, Category.assoc]
  have h := cokernel.condition (P202Specs.RelativeSingularChains.inclusion
    (P202Specs.SingularChains.ordinaryFunctor ℝ ℝ) (openPair U))
  exact (congrArg (ordinaryInclusion (inducedOpen S U) ≫ ·) h).trans comp_zero

theorem relativeCycle : relativeCycleType.{u} := by
  intro n a M _ S U q z
  let F := quotientChainMap S U
  refine ⟨⟨F.f q z.chain, ?_⟩, rfl⟩
  change ((P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)).d q
    ((ComplexShape.down ℤ).next q)).hom (F.f q z.chain) = 0
  rw [ChainComplex.next, sub_eq_add_neg]
  have hc := congrArg (fun L => L z.chain) (F.comm q (q + (-1)))
  change (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)).d q (q + (-1))
    (F.f q z.chain) = F.f (q + (-1)) ((smoothChains S).d q (q + (-1)) z.chain) at hc
  rw [hc, ← z.boundary_eq]
  exact congrArg (fun L => L.f (q + (-1)) z.boundary) (quotientChainMap_kills_open S U)

private theorem comparison_projection : IsProjectionCompatible comparisonEquiv.{u} := by
  intro n a M _ S U q x
  let h := comparisonSquare S U
  let P := relativeConeProjection (smoothOpenRestriction S U)
  let Q := relativeConeProjection (formsRestriction S U)
  have hP : singularToSmoothCone S U ≫ P = (ordinaryRow U).f ≫ restriction S := by
    have hh := (Top03.DeRham.comparison_rows S U).1
    rw [← hh]
    apply HomologicalComplex.Hom.ext
    funext j
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)
  have hQ : coneIntegration S U h ≫ P = Q ≫ integrationMap S := by
    apply HomologicalComplex.Hom.ext
    funext j
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)
  refine (homology_comm_apply hP q (comparisonEquiv S U q x)).symm.trans ?_
  rw [comparison_characterization S U q h]
  exact homology_comm_apply hQ q x

private theorem comparison_forgetful : IsForgetful comparisonEquiv.{u} := by
  intro n a M _ S U q x ω hω
  let Q := relativeConeProjection (formsRestriction S U)
  let c := cycleClass ℝ (relativeForms S U) (q : ℤ) x
  have habs : homologyMap Q (q : ℤ) c =
      absFormEquiv S q (deRhamClassValue S q ω) := by
    change homologyMap Q (q : ℤ) (cycleClass ℝ _ _ x) = _
    rw [cycleClass_map]
    exact (absFormEquiv_cycle S q ω _ hω.symm).symm
  have := restriction_quasiIso S
  apply (asIso (homologyMap (restriction S) (q : ℤ))).toLinearEquiv.injective
  change homologyMap (restriction S) (q : ℤ)
    (forgetRelative ℝ (openPair U) (q : ℤ) (comparisonEquiv S U (q : ℤ) c)) =
    homologyMap (restriction S) (q : ℤ)
      (Specs.Geo0702.Euler.DeRhamBridge.comparisonValue S q (deRhamClassValue S q ω))
  refine (comparison_projection S U (q : ℤ) c).trans ?_
  change homologyMap (integrationMap S) (q : ℤ) (homologyMap Q (q : ℤ) c) = _
  rw [habs, integration_class]
  exact (Geo0702.Euler.DeRhamBridge.restrictComparison S q _).symm

section Evaluation

open Top03.DeRham.ExactComparisonSpec (degreeCast)

private theorem openChainInclusion_injective (S : SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) (q : ℤ) :
    Function.Injective ((openChainInclusion S U).f q) := by
  intro x y h
  apply Module.eval_apply_injective ℝ
  ext c
  have hc : c ∈ Set.range ((smoothOpenRestriction S U).f q) :=
    (Top03.DeRham.restriction_surjective S U q).2 c
  obtain ⟨a, rfl⟩ := hc
  exact congrArg (show (smoothChains S).X q →ₗ[ℝ] ℝ from a) h

private theorem boundary_closed (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    {q : ℤ} (z : SmoothRelativeCycle S U q) :
    (smoothChains (inducedOpen S U)).d (q + (-1)) (q + (-1) + (-1)) z.boundary = 0 := by
  let i := openChainInclusion S U
  apply openChainInclusion_injective S U (q + (-1) + (-1))
  rw [map_zero]
  have hi := congrArg (fun f => f z.boundary) (i.comm (q + (-1)) (q + (-1) + (-1)))
  change (smoothChains S).d (q + (-1)) (q + (-1) + (-1))
      (i.f (q + (-1)) z.boundary) =
    i.f (q + (-1) + (-1))
      ((smoothChains (inducedOpen S U)).d (q + (-1)) (q + (-1) + (-1)) z.boundary) at hi
  rw [← hi, z.boundary_eq]
  exact congrArg (fun f => f z.chain)
    ((smoothChains S).d_comp_d q (q + (-1)) (q + (-1) + (-1)))

private def smoothPairing (S : SmoothManifold n a M) (U : TopologicalSpace.Opens M)
    (q : ℤ) (z : SmoothRelativeCycle S U q) : (smoothCone S U).X q →ₗ[ℝ] ℝ :=
  (Module.Dual.eval ℝ _ z.chain).comp (LinearMap.fst ℝ _ _) -
    (Module.Dual.eval ℝ _ z.boundary).comp (LinearMap.snd ℝ _ _)

private abbrev chainCast (C : ChainComplex (ModuleCat.{u} ℝ) ℤ) {j k : ℤ} (h : j = k) :
    C.X j ⟶ C.X k := eqToHom (congrArg C.X h)

private theorem evaluation_cast (S : SmoothManifold n a M) {j k : ℤ} (h : j = k)
    (c : (smoothCochains S).X j) (z : (smoothChains S).X k) :
    (show (smoothChains S).X k →ₗ[ℝ] ℝ from degreeCast (smoothCochains S) h c) z =
      (show (smoothChains S).X j →ₗ[ℝ] ℝ from c) (chainCast (smoothChains S) h.symm z) := by
  subst k
  simp [degreeCast, chainCast]

private theorem chainD_cast (S : SmoothManifold n a M) {j k l : ℤ} (h : k = l)
    (z : (smoothChains S).X j) :
    chainCast (smoothChains S) h ((smoothChains S).d j k z) =
      (smoothChains S).d j l z := by
  subst l
  simp [chainCast]

private theorem chainMap_cast {C D : ChainComplex (ModuleCat.{u} ℝ) ℤ} (f : C ⟶ D)
    {j k : ℤ} (h : j = k) (x : C.X j) :
    chainCast D h (f.f j x) = f.f k (chainCast C h x) := by
  subst k
  simp [chainCast]

private theorem smoothPairing_boundary (S : SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) (j : ℤ) (z : SmoothRelativeCycle S U (j + 1))
    (c : (smoothCone S U).X j) :
    smoothPairing S U (j + 1) z ((smoothCone S U).d j (j + 1) c) = 0 := by
  let T := inducedOpen S U
  let e : j = j + 1 + (-1) := by omega
  let i := openChainInclusion S U
  rw [Top03.DeRham.relativeCone_d_apply]
  change (show (smoothChains S).X (j + 1) →ₗ[ℝ] ℝ from
      (smoothCochains S).d j (j + 1) c.1) z.chain -
    (show (smoothChains T).X (j + 1 + (-1)) →ₗ[ℝ] ℝ from
      degreeCast (smoothCochains T) e ((smoothOpenRestriction S U).f j c.1) -
      (smoothCochains T).d (j + (-1)) (j + 1 + (-1)) c.2) z.boundary = 0
  rw [LinearMap.sub_apply, evaluation_cast T e]
  have hb : (smoothChains T).d (j + 1 + (-1)) (j + (-1)) z.boundary = 0 := by
    have hh : j + 1 + (-1) + (-1) = j + (-1) := by omega
    rw [← chainD_cast T hh, boundary_closed S U z, map_zero]
  have hz : i.f j (chainCast (smoothChains T) e.symm z.boundary) =
      (smoothChains S).d (j + 1) j z.chain := by
    rw [← chainMap_cast i e.symm, z.boundary_eq, chainD_cast]
  change (show (smoothChains S).X j →ₗ[ℝ] ℝ from c.1)
      ((smoothChains S).d (j + 1) j z.chain) -
    ((show (smoothChains S).X j →ₗ[ℝ] ℝ from c.1)
      (i.f j (chainCast (smoothChains T) e.symm z.boundary)) -
     (show (smoothChains T).X (j + (-1)) →ₗ[ℝ] ℝ from c.2)
      ((smoothChains T).d (j + 1 + (-1)) (j + (-1)) z.boundary)) = 0
  rw [hb, hz, map_zero, sub_zero, sub_self]

private theorem pairing_eq_of_class_eq (S : SmoothManifold n a M)
    (U : TopologicalSpace.Opens M) (q : ℤ) (z : SmoothRelativeCycle S U q)
    (x y : cycles (smoothCone S U) q)
    (h : cycleClass ℝ _ q x = cycleClass ℝ _ q y) :
    smoothPairing S U q z x.val = smoothPairing S U q z y.val := by
  have hh := congrArg (quotientHomologyEquiv ℝ (smoothCone S U) q) h
  simp only [cycleClass, LinearEquiv.apply_symm_apply] at hh
  let B := P202Specs.UniversalCoefficients.Algebraic.cycleBoundaries (smoothCone S U) q
  have hxy : x - y ∈ B := (Submodule.Quotient.eq B).mp hh
  change x.val - y.val ∈ LinearMap.range
    ((smoothCone S U).d ((ComplexShape.up ℤ).prev q) q).hom at hxy
  rw [CochainComplex.prev, sub_eq_add_neg] at hxy
  obtain ⟨w, hw⟩ := hxy
  have he : (q + (-1)) + 1 = q := by omega
  have hvanish : ∀ (j k : ℤ) (hjk : j + 1 = k) (z : SmoothRelativeCycle S U k)
      (w : (smoothCone S U).X j),
      smoothPairing S U k z ((smoothCone S U).d j k w) = 0 := by
    intro j k hjk z w
    subst k
    exact smoothPairing_boundary S U j z w
  have h0 := hvanish (q + (-1)) q he z w
  change (smoothCone S U).d (q + (-1)) q w = x.val - y.val at hw
  rw [hw, map_sub, sub_eq_zero] at h0
  exact h0

private theorem comparison_evaluation : IsEvaluation comparisonEquiv.{u} := by
  intro n a M _ S U q x z z' hz
  let h := comparisonSquare S U
  let A := (ordinaryRow U).X₁
  let c := cycleClass ℝ (relativeForms S U) q x
  obtain ⟨y, hy⟩ := cycleClass_surjective ℝ A q (comparisonEquiv S U q c)
  have hxy := comparison_characterization S U q h c
  change homologyMap (singularToSmoothCone S U) q (comparisonEquiv S U q c) =
    homologyMap (coneIntegration S U h) q (cycleClass ℝ (relativeForms S U) q x) at hxy
  rw [← hy, cycleClass_map, cycleClass_map] at hxy
  have hp := pairing_eq_of_class_eq S U q z _ _ hxy
  rw [← hy]
  change P202Specs.UniversalCoefficientsCohomology.evaluation ℝ ℝ _ q
    (cycleClass ℝ A q y) (cycleClass ℝ _ q z') = _
  refine (evaluation_formula ℝ ℝ (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U))
    q y z').trans ?_
  rw [hz]
  change (show (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)).X q →ₗ[ℝ] ℝ from y.val)
    ((quotientChainMap S U).f q z.chain) = _
  have hyval := congrArg (fun F => F.f q y.val) (Top03.DeRham.comparison_rows S U).1
  have hleft : smoothPairing S U q z (cyclesMap (singularToSmoothCone S U) q y).val =
      (show (P202Specs.RelativeSingularChains.ordinary ℝ ℝ (openPair U)).X q →ₗ[ℝ] ℝ from y.val)
        ((quotientChainMap S U).f q z.chain) := by
    change (show (smoothChains S).X q →ₗ[ℝ] ℝ from
        (smoothRow S U).f.f q ((relativeComparison S U).f q y.val)) z.chain -
      (0 : (smoothChains (inducedOpen S U)).X (q + (-1)) →ₗ[ℝ] ℝ) z.boundary = _
    change (smoothRow S U).f.f q ((relativeComparison S U).f q y.val) =
      (restriction S).f q ((ordinaryRow U).f.f q y.val) at hyval
    rw [hyval, LinearMap.zero_apply, sub_zero]
    rfl
  rw [← hleft, hp]
  rfl

end Evaluation

private theorem comparison_vanishing : IsVanishingComparison comparisonEquiv.{u} := by
  intro n a M _ S U q ω hω
  let x : cycles (relativeForms S U) (q : ℤ) := ⟨(ω.val, 0), by
    change ((relativeForms S U).d (q : ℤ) ((ComplexShape.up ℤ).next (q : ℤ))).hom (ω.val, 0) = 0
    rw [CochainComplex.next]
    rw [coneDifferential S U]
    change ((forms S).d (q : ℤ) ((q : ℤ) + 1) ω.val, _) = (0, 0)
    have hd : (forms S).d (q : ℤ) ((q : ℤ) + 1) ω.val = 0 := by
      change ((forms S).d (q : ℤ) ((q : ℤ) + 1)).hom ω.val = 0
      have hh : (forms S).d (q : ℤ) ((q : ℤ) + 1) =
          ModuleCat.ofHom (exteriorDerivativeValue S q) := CochainComplex.of_d _ _ (q : ℤ)
      rw [hh]
      exact ω.property
    rw [hω, map_zero, map_zero, sub_zero, hd]⟩
  refine ⟨x, rfl, comparison_forgetful S U q x ω rfl, ?_⟩
  intro z z' hz
  rw [comparison_evaluation S U (q : ℤ) x z z' hz]
  change integral S (q : ℤ) ω.val z.chain - integral (inducedOpen S U) _ 0 z.boundary = _
  unfold integral
  rw [map_zero]
  simp

theorem comparison : comparisonType.{u} :=
  ⟨comparisonEquiv, comparison_characterization, comparison_natural, comparison_projection,
    comparison_forgetful,
    comparison_evaluation, comparison_vanishing⟩

end Geo0702.Euler.RelativeIntegration
