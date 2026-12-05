import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.ProjectivePlaneLocalGroups
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.ProjectivePlaneOrientationCover
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.TwistedFundamentalClass
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.TwistedPoincareDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.ProjectivePlaneOrientationCover
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.ProjectivePlaneLocalGroups
open Top03Specs.TwistedFundamentalClass
  (CoverHomology ordinaryClass ordinaryLocalValues signedInclusion)
open Top03Specs.TwistedFundamentalClass.Expected (fundamentalClassValue)
open Top03Specs.OrientedCoverManifold (sheetProjectionPair pointPairMap)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Top03.ProjectivePlaneLocalGroups

private local instance : CompactSpace Plane :=
  Top03.ProjectivePlaneOrientationCover.closedConnected.1

private local instance : PathConnectedSpace Plane :=
  Top03.ProjectivePlaneOrientationCover.closedConnected.2

theorem orientationTransport : Expected.orientationTransport :=
  ⟨Top03.ProjectivePlaneOrientationCover.antipodalLoops,
    Top03.ProjectivePlaneOrientationCover.monodromy⟩

private theorem ordinaryZero : Nonempty (OrdinaryH 0 ≃ₗ[ℤ] ℤ) :=
  (P202.Homology.RealProjectiveHomology.integralHomology 2 0).1 (Or.inl rfl)

private theorem ordinaryOne : Nonempty (OrdinaryH 1 ≃ₗ[ℤ] ZMod 2) :=
  (P202.Homology.RealProjectiveHomology.integralHomology 2 1).2.1 (by decide)

private theorem ordinaryTwo : IsZero (OrdinaryH 2) :=
  (P202.Homology.RealProjectiveHomology.integralHomology 2 2).2.2 (by decide)

private theorem ordinaryThree : IsZero (OrdinaryH 3) :=
  (P202.Homology.RealProjectiveHomology.integralHomology 2 3).2.2 (by decide)

theorem ordinaryHomology : Expected.ordinaryHomology :=
  ⟨ordinaryZero, ordinaryOne, ordinaryTwo⟩

private theorem sphereOne : IsZero (SphereH 1) :=
  ((P202.SpheresDisks.sphereHomology ℤ ℤ 2 1).2 (by decide)).of_iso
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ (TopCat.of Sphere) 1 (by decide)).symm

private theorem sphereTwo : Nonempty (SphereH 2 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ 2 2).1 rfl
  exact ⟨(P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ
    (TopCat.of Sphere) 2 (by decide)).symm.toLinearEquiv.trans e⟩

open P202.PoincareDuality.DegreeZero
open P202.Homology.CellularDegrees.PositiveComparison (ordinary_map_degree)

private theorem augmentation_natural {X Y : TopCat.{0}} [PathConnectedSpace X]
    [PathConnectedSpace Y] (f : X ⟶ Y) (a : homology ℤ ℤ X 0) :
    augmentationH0Equiv ℤ Y ((homologyFunctor ℤ ℤ 0).map f a) =
      augmentationH0Equiv ℤ X a := by
  let K := ordinaryComplex ℤ ℤ X
  let L := ordinaryComplex ℤ ℤ Y
  let F : K ⟶ L := (ordinaryFunctor ℤ ℤ).map f
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).mp inferInstance a
  change augmentationH0Equiv ℤ Y (homologyMap F 0 (K.homologyπ 0 z)) = _
  have hh : homologyMap F 0 (K.homologyπ 0 z) = L.homologyπ 0 (cyclesMap F 0 z) :=
    congrArg (fun g : K.cycles 0 ⟶ L.homology 0 => g z) (homologyπ_naturality F 0)
  rw [hh, augmentationH0Equiv_class, augmentationH0Equiv_class]
  have hi := CategoryTheory.congr_fun (cyclesMap_i F 0) z
  have hdeg := CategoryTheory.congr_fun (ordinary_map_degree ℤ ℤ f 0) (K.iCycles 0 z)
  have haug := CategoryTheory.congr_fun (P202.SingularChains.augmentation_natural ℤ ℤ f)
    ((ordinaryNonnegativeIso ℤ ℤ X 0).hom (K.iCycles 0 z))
  change (L.iCycles 0) (cyclesMap F 0 z) = F.f 0 (K.iCycles 0 z) at hi
  rw [hi]
  change (ordinaryNonnegativeIso ℤ ℤ Y 0).hom (F.f 0 (K.iCycles 0 z)) =
    (chainMap ℤ ℤ f).f 0 ((ordinaryNonnegativeIso ℤ ℤ X 0).hom (K.iCycles 0 z)) at hdeg
  rw [hdeg]
  exact congrArg ULift.down haug

private def pointChain (X : TopCat.{0}) (x : X) : (ordinaryComplex ℤ ℤ X).X 0 :=
  (ordinaryNonnegativeIso ℤ ℤ X 0).inv
    (Finsupp.single ((simplexEquiv X 0).symm ⟨fun _ => x, continuous_const⟩) 1)

private theorem pointChain_cycle (X : TopCat.{0}) (x : X) :
    (forget₂ (ModuleCat ℤ) Ab).map ((ordinaryComplex ℤ ℤ X).d 0 (-1)) (pointChain X x) = 0 := by
  rw [P202.SingularChains.ordinary_boundary_zero ℤ ℤ X (-1), Functor.map_zero]
  rfl

private def pointCycle (X : TopCat.{0}) (x : X) : (ordinaryComplex ℤ ℤ X).cycles 0 :=
  (ordinaryComplex ℤ ℤ X).cyclesMk (pointChain X x) (-1) (by simp) (pointChain_cycle X x)

private def pointClass (X : TopCat.{0}) (x : X) : homology ℤ ℤ X 0 :=
  (ordinaryComplex ℤ ℤ X).homologyπ 0 (pointCycle X x)

private theorem augmentation_point (X : TopCat.{0}) [PathConnectedSpace X] (x : X) :
    augmentationH0Equiv ℤ X (pointClass X x) = 1 := by
  rw [pointClass, augmentationH0Equiv_class]
  have hx : (ordinaryComplex ℤ ℤ X).iCycles 0 (pointCycle X x) = pointChain X x :=
    (ordinaryComplex ℤ ℤ X).i_cyclesMk _ _ _ _
  rw [hx]
  change augmentationLinear ℤ ℤ X
    ((ordinaryNonnegativeIso ℤ ℤ X 0).hom ((ordinaryNonnegativeIso ℤ ℤ X 0).inv _)) = 1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply,
    P202.SingularChains.augmentationLinear_single]

private local instance : PathConnectedSpace Sphere := P202.SpheresDisks.sphere_pathConnected 1

private theorem projectionZero (D : AbsoluteData manifold)
    (e : Sphere ≃ₜ IntegralCover manifold) :
    IsIso (homologyMap D.maps.p 0) ∧
      ∀ x : IntegralCover manifold,
        homologyMap D.maps.p 0 (pointClass (coverSpace manifold) x) =
          pointClass (TopCat.of Plane) (Top03Specs.OrientationSignSystem.projection manifold x) := by
  let : PathConnectedSpace (IntegralCover manifold) := e.pathConnectedSpace
  let f : coverSpace manifold ⟶ TopCat.of Plane :=
    TopCat.ofHom ⟨Top03Specs.OrientationSignSystem.projection manifold, D.projectionContinuous⟩
  rw [D.projection_eq]
  let equiv := (augmentationH0Equiv ℤ (coverSpace manifold)).trans
    (augmentationH0Equiv ℤ (TopCat.of Plane)).symm
  have hEq : ((homologyFunctor ℤ ℤ 0).map f : _ → _) = equiv := funext fun a =>
    (LinearEquiv.eq_symm_apply _).mpr (augmentation_natural f a)
  refine ⟨(ConcreteCategory.isIso_iff_bijective _).mpr ?_, ?_⟩
  · change Function.Bijective (((homologyFunctor ℤ ℤ 0).map f) : _ → _)
    rw [hEq]
    exact equiv.bijective
  · intro x
    apply (augmentationH0Equiv ℤ (TopCat.of Plane)).injective
    change augmentationH0Equiv ℤ (TopCat.of Plane)
      ((homologyFunctor ℤ ℤ 0).map f (pointClass (coverSpace manifold) x)) =
        augmentationH0Equiv ℤ (TopCat.of Plane)
          (pointClass (TopCat.of Plane) (f x))
    rw [augmentation_natural f, augmentation_point, augmentation_point]

private theorem firstShortExact (D : AbsoluteData manifold) : D.maps.first.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun j =>
    (Classical.choice (D.split j).1).shortExact)

private theorem inclusionTwo (D : AbsoluteData manifold) : IsIso (homologyMap D.maps.i 2) := by
  have h := firstShortExact D
  have : Mono (homologyMap D.maps.i 2) :=
    (h.homology_exact₁ 3 2 (by decide)).mono_g (ordinaryThree.eq_of_src _ _)
  have : Epi (homologyMap D.maps.i 2) :=
    (h.homology_exact₂ 2).epi_f (ordinaryTwo.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private theorem twistedRow (D : AbsoluteData manifold)
    (e : Sphere ≃ₜ IntegralCover manifold) : Expected.twistedHomology := by
  have h := firstShortExact D
  have coverOne : IsZero (CoverHomology manifold 1) :=
    sphereOne.of_iso (coverHomologyIso e 1).symm
  have : IsIso (homologyMap D.maps.p 0) := (projectionZero D e).1
  have hi : homologyMap D.maps.i 0 = 0 := by
    apply (cancel_mono (homologyMap D.maps.p 0)).mp
    rw [zero_comp, ← homologyMap_comp, D.maps.ip, homologyMap_zero]
  let δ := h.δ 1 0 (by decide)
  have : Mono δ := (h.homology_exact₃ 1 0 (by decide)).mono_g (coverOne.eq_of_src _ _)
  have : Epi δ := (h.homology_exact₁ 1 0 (by decide)).epi_f hi
  have : IsIso δ := isIso_of_mono_of_epi δ
  have := inclusionTwo D
  obtain ⟨e₁⟩ := ordinaryOne
  obtain ⟨e₂⟩ := sphereTwo
  exact ⟨⟨(asIso δ).symm.toLinearEquiv.trans e₁⟩,
    (h.homology_exact₁ 2 1 (by decide)).isZero_X₂
      (ordinaryTwo.eq_of_src _ _) (coverOne.eq_of_tgt _ _),
    ⟨((asIso (homologyMap D.maps.i 2)) ≪≫ (coverHomologyIso e 2).symm).toLinearEquiv.trans e₂⟩⟩

theorem twistedHomology : Expected.twistedHomology := by
  obtain ⟨D⟩ := Top03.OrientationSheetExactSequences.absolute manifold
  obtain ⟨e, _⟩ := Top03.ProjectivePlaneOrientationCover.coverIdentification
  exact twistedRow D e

theorem ordinaryCohomology : Expected.ordinaryCohomology := by
  obtain ⟨D, _, _, _, _, _, F, _, hIso, _⟩ :=
    Top03.TwistedPoincareDuality.existsCapDuality manifold
  obtain ⟨e, _⟩ := Top03.ProjectivePlaneOrientationCover.coverIdentification
  obtain ⟨⟨e₀⟩, h₁, ⟨e₂⟩⟩ := twistedRow D e
  let := (hIso 0).1
  let := (hIso 1).1
  let := (hIso 2).1
  exact ⟨⟨(asIso (F 0)).toLinearEquiv.trans e₂⟩, h₁.of_iso (asIso (F 1)),
    ⟨(asIso (F 2)).toLinearEquiv.trans e₀⟩⟩

theorem twistedCohomology : Expected.twistedCohomology := by
  obtain ⟨_, _, _, _, _, _, _, G, hIso, _⟩ :=
    Top03.TwistedPoincareDuality.existsCapDuality manifold
  obtain ⟨e₀⟩ := ordinaryZero
  obtain ⟨e₁⟩ := ordinaryOne
  let := (hIso 0).2
  let := (hIso 1).2
  let := (hIso 2).2
  exact ⟨ordinaryTwo.of_iso (asIso (G 0)), ⟨(asIso (G 1)).toLinearEquiv.trans e₁⟩,
    ⟨(asIso (G 2)).toLinearEquiv.trans e₀⟩⟩

private abbrev localHom := relativeHomologyFunctor ℤ ℤ (2 : ℤ)

private abbrev pointRestriction {X : Type} [TopologicalSpace X] (x : X) :
    homology ℤ ℤ (TopCat.of X) 2 ⟶ LocalGroup ℤ X x 2 :=
  homologyMap (projection (ordinaryFunctor ℤ ℤ) (localPair X x)) 2

private theorem pointRestriction_eq {X : Type} [TopologicalSpace X] (x : X)
    (a : homology ℤ ℤ (TopCat.of X) 2) :
    ordinaryLocalValues 2 a ⟨x, Set.mem_univ x⟩ = pointRestriction x a := by
  have hp := projection_map (ordinaryFunctor ℤ ℤ) (pointMap (Set.mem_univ x))
  change projection (ordinaryFunctor ℤ ℤ) (supportedPair X Set.univ) ≫
    relativeMap (ordinaryFunctor ℤ ℤ) (pointMap (Set.mem_univ x)) =
      (ordinaryFunctor ℤ ℤ).map (𝟙 (TopCat.of X)) ≫
        projection (ordinaryFunctor ℤ ℤ) (localPair X x) at hp
  rw [(ordinaryFunctor ℤ ℤ).map_id, Category.id_comp] at hp
  have hh := congrArg (fun f => homologyMap f (2 : ℤ)) hp
  rw [homologyMap_comp] at hh
  exact CategoryTheory.congr_fun hh a

private theorem pointRestriction_natural {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    pointRestriction x ≫ localHom.map (P202.LocalOrientation.localPairIsoOfHomeomorph e x).hom =
      ((homologyFunctor ℤ ℤ 2).map (TopCat.isoOfHomeo e).hom) ≫ pointRestriction (e x) := by
  let f := (P202.LocalOrientation.localPairIsoOfHomeomorph e x).hom
  have h := congrArg (fun g => homologyMap g (2 : ℤ))
    (projection_map (ordinaryFunctor ℤ ℤ) f)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact h

/-- Changing the name of the target point preserves the homology image of the
sheet projection. The underlying map of pairs is still the quotient. -/
private theorem sheetValue {U : Set Sphere} (hU : Set.InjOn q U) (x : U)
    {y : Plane} (hy : q x.val = y) (f : localPair U x ⟶ localPair Plane y)
    (hf : ∀ w : U, f.map w = q w.val) (a : LocalGroup ℤ U x 2)
    (b : LocalGroup ℤ Plane y 2)
    (hb : HEq (localHom.map (sheetPointMap U hU x) a) b) :
    localHom.map f a = b := by
  subst y
  have he : f = sheetPointMap U hU x := PairMap.ext _ _ (by ext w; exact hf w)
  rw [he]
  exact eq_of_heq hb

/-- On a signed sheet both local classes push to the generator labeling the
cover point. Restriction at that point detects the absolute class because
the corresponding sphere restriction is an isomorphism. -/
private theorem coverFundamental_eq {D : AbsoluteData manifold}
    {A' : Manifold 2 (IntegralCover manifold)} (o : Orientation ℤ A')
    (ho : Top03Specs.OrientedCoverManifold.LiftsGenerator manifold
      D.projectionContinuous o.val)
    (hValues : ∀ z, ordinaryLocalValues 2 (ordinaryClass o) z = o.val z.val)
    (e : Sphere ≃ₜ IntegralCover manifold)
    (he : ∀ x, Top03Specs.OrientationSignSystem.projection manifold (e x) = q x)
    (hPush : PushesOrientation e)
    (μ : SphereH 2)
    (hμ : P202Specs.CompactOrientation.HasLocalValues ℤ sphereOrientation.val Set.univ
      (P202Specs.CompactOrientation.absoluteToSupported ℤ Sphere 2 μ)) :
    (coverHomologyIso e 2).hom μ = ordinaryClass o := by
  let y : Plane := q (Classical.choice (inferInstance : Nonempty Sphere))
  obtain ⟨B, hy, _⟩ := P202.LocalOrientation.coordinateBall_basis manifold y
    isOpen_univ (Set.mem_univ y)
  obtain ⟨eb⟩ := (P202.LocalOrientation.ballRestriction ℤ 2 Plane manifold B).1
  obtain ⟨g, hg⟩ := P202.LocalOrientation.exists_generator ℤ eb
  obtain ⟨s, hs⟩ := Top03.OrientedCoverManifold.signedSheets manifold B g hg
  have hsy : y ∈ s.target := hs.2.1.symm ▸ hy
  let U : Set Sphere := e ⁻¹' s.source
  let x : U := ⟨e.symm (s.symm y), by
    change e (e.symm (s.symm y)) ∈ s.source
    rw [e.apply_symm_apply]
    exact s.map_target hsy⟩
  let z : s.source := ⟨e x.val, x.property⟩
  have hsi : Set.InjOn (Top03Specs.OrientationSignSystem.projection manifold) s.source := by
    intro a ha b hb hab
    apply s.injOn ha hb
    exact (hs.2.2 a ha).trans (hab.trans (hs.2.2 b hb).symm)
  have hUi : Set.InjOn q U := by
    intro a ha b hb hab
    exact e.injective (hsi ha hb ((he a).trans (hab.trans (he b).symm)))
  let k : localPair U x ⟶ localPair s.source z :=
    pointPairMap ⟨fun w : U => ⟨e w.val, w.property⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩ x
      (fun _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  let f := sheetProjectionPair manifold s.source D.projectionContinuous hsi z
  obtain ⟨b, hbLocal, hbSheet⟩ := ho B g hg s hs hsi z
  have : IsIso (localHom.map (openLocalInclusion U x)) :=
    P202.LocalOrientation.openLocalInclusion_isIso ℤ U (s.open_source.preimage e.continuous) x 2
  obtain ⟨a, ha⟩ := (asIso (localHom.map (openLocalInclusion U x))).toLinearEquiv.surjective
    (sphereOrientation.val x.val)
  change localHom.map (openLocalInclusion U x) a = sphereOrientation.val x.val at ha
  have : IsIso (localHom.map f) :=
    (Top03.OrientedCoverManifold.localComparison manifold D.projectionContinuous
      B g s hs hsi z).2
  have hab : localHom.map k a = b := by
    apply (asIso (localHom.map f)).toLinearEquiv.injective
    change localHom.map f (localHom.map k a) = localHom.map f b
    calc
      _ = localHom.map (k ≫ f) a := (CategoryTheory.congr_fun (localHom.map_comp k f) a).symm
      _ = z.val.2.val := sheetValue hUi x (he x.val).symm (k ≫ f) (fun w => he w.val) a _
        (hPush U (s.open_source.preimage e.continuous) hUi x a ha)
      _ = _ := hbSheet.symm
  let l := (P202.LocalOrientation.localPairIsoOfHomeomorph e x.val).hom
  have hl : k ≫ openLocalInclusion s.source z = openLocalInclusion U x ≫ l :=
    PairMap.ext _ _ rfl
  have hoLocal : localHom.map l (sphereOrientation.val x.val) = o.val z.val := by
    calc
      _ = localHom.map l (localHom.map (openLocalInclusion U x) a) := congrArg _ ha.symm
      _ = localHom.map (openLocalInclusion U x ≫ l) a :=
        (CategoryTheory.congr_fun (localHom.map_comp (openLocalInclusion U x) l) a).symm
      _ = localHom.map (k ≫ openLocalInclusion s.source z) a := congrArg (fun u => localHom.map u a) hl.symm
      _ = localHom.map (openLocalInclusion s.source z) (localHom.map k a) :=
        CategoryTheory.congr_fun (localHom.map_comp k (openLocalInclusion s.source z)) a
      _ = o.val z.val := (congrArg _ hab).trans hbLocal
  have hNat := pointRestriction_natural e x.val
  change pointRestriction x.val ≫ localHom.map l =
    (coverHomologyIso e 2).hom ≫ pointRestriction z.val at hNat
  have hμLocal : pointRestriction x.val μ = sphereOrientation.val x.val :=
    (pointRestriction_eq x.val μ).symm.trans (hμ x.val (Set.mem_univ _))
  have : IsIso (pointRestriction x.val) :=
    P202.AlexanderDuality.sphereLocalProjection_isIso ℤ 2 (by decide) x.val
  have : IsIso (localHom.map l) := localHom.map_isIso _
  have : IsIso ((coverHomologyIso e 2).hom ≫ pointRestriction z.val) := by
    rw [← hNat]
    infer_instance
  have : IsIso (pointRestriction z.val) := IsIso.of_isIso_comp_left (coverHomologyIso e 2).hom _
  apply (asIso (pointRestriction z.val)).toLinearEquiv.injective
  change pointRestriction z.val ((coverHomologyIso e 2).hom μ) = pointRestriction z.val (ordinaryClass o)
  calc
    _ = localHom.map l (pointRestriction x.val μ) := (CategoryTheory.congr_fun hNat μ).symm
    _ = o.val z.val := (congrArg _ hμLocal).trans hoLocal
    _ = _ := (hValues ⟨z.val, Set.mem_univ _⟩).symm.trans (pointRestriction_eq z.val (ordinaryClass o))

theorem fundamentalGenerator : Expected.fundamentalGenerator := by
  intro D A' o hAtlas hLift e he hPush
  obtain ⟨hValues, _, hSigned, _⟩ :=
    Top03.TwistedFundamentalClass.fundamental D o hAtlas hLift
  obtain ⟨μ, hGen, hLocal⟩ := P202.AlexanderDuality.sphereOrientation_fundamentalClass ℤ 2 (by decide)
  have hCover := coverFundamental_eq (D := D) o hLift hValues e he hPush μ hLocal
  have hEq : (coverHomologyIso e 2).hom μ =
      signedInclusion D 2 (fundamentalClassValue D o) := hCover.trans hSigned.symm
  have := inclusionTwo D
  refine ⟨μ, hGen, hLocal, hEq, ?_⟩
  apply (P202.LocalOrientation.generator_map_iff ℤ (asIso (homologyMap D.maps.i 2)).toLinearEquiv _).mp
  change IsGenerator ℤ (signedInclusion D 2 (fundamentalClassValue D o))
  have hImage : IsGenerator ℤ ((coverHomologyIso e 2).hom μ) :=
    (P202.LocalOrientation.generator_map_iff ℤ (coverHomologyIso e 2).toLinearEquiv μ).mpr hGen
  exact hEq ▸ hImage

end Top03.ProjectivePlaneLocalGroups
