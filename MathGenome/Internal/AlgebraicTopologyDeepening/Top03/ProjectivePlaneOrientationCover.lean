import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.ProjectivePlaneOrientationCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringExamples

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem
/-! The orientation cover of the actual real projective plane. -/

open CategoryTheory HomologicalComplex Set Topology
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

namespace Top03.ProjectivePlaneOrientationCover

open Top03Specs.ProjectivePlaneOrientationCover
open Top03Specs.OrientationSignSystem
open P202Specs.LocalOrientation P202Specs.Topology
open P202Specs.RelativeSingularChains P202Specs.SingularChains

noncomputable def manifold_conditional : ManifoldType :=
  Top03Specs.ProjectivePlaneOrientationCover.manifold

local notation "A" => Top03Specs.ProjectivePlaneOrientationCover.manifold

private theorem quotient_eq_iff (x y : Sphere) : q x = q y ↔ x = y ∨ x = antipode y := by
  change Quotient.mk _ x = Quotient.mk _ y ↔ _
  rw [Quotient.eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (congrArg Subtype.val h)

private theorem q_antipode (x : Sphere) : q (antipode x) = q x :=
  (quotient_eq_iff _ _).mpr (Or.inr rfl)

private theorem antipode_ne (x : Sphere) : antipode x ≠ x :=
  P202.Topology.sphere_neg_ne_self x

theorem closedConnected_conditional : closedConnected := by
  have hsurj := P202.Homology.RealProjectiveHomology.quotientMap_surjective 2
  refine ⟨?_, inferInstance⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
  exact isCompact_univ.image q.hom.continuous

open P202Specs.Topology.CoveringExamples in
private def quotientHomeomorph : RealProjective 2 ≃ₜ Plane where
  toFun := Quotient.map' id fun _ _ h => (quotient_eq_iff _ _).mpr h |> Quotient.exact
  invFun := Quotient.map' id fun _ _ h => (quotient_eq_iff _ _).mp (Quotient.sound h)
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := Continuous.quotient_map' continuous_id _
  continuous_invFun := Continuous.quotient_map' continuous_id _

private theorem q_coveringMap : IsCoveringMap q := by
  have h := P202.Topology.CoveringExamples.antipodal_quotientCovering 2
  exact h.isCoveringMap.homeomorph_comp quotientHomeomorph

theorem quotientCovering_conditional : quotientCovering := by
  have hsurj := P202.Homology.RealProjectiveHomology.quotientMap_surjective 2
  refine ⟨(P202.Topology.coveringBridge _ _ q).2 ⟨q_coveringMap, hsurj⟩, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  let f : Bool → {z : Sphere // q z = q x}
    | false => ⟨x, rfl⟩
    | true => ⟨antipode x, q_antipode x⟩
  refine ⟨(Equiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro a b h
    have hv := congrArg Subtype.val h
    cases a <;> cases b
    · rfl
    · exact (antipode_ne x hv.symm).elim
    · exact (antipode_ne x hv).elim
    · rfl
  · intro z
    rcases (quotient_eq_iff _ _).mp z.property with h | h
    · exact ⟨false, Subtype.ext h.symm⟩
    · exact ⟨true, Subtype.ext h.symm⟩

theorem antipodalLoops_conditional : antipodalLoops := by
  intro x
  let _ : SimplyConnectedSpace Sphere :=
    (P202.Topology.spheresSimplyConnected 2 (by decide)).2
  let c : Path x (antipode x) := PathConnectedSpace.somePath x (antipode x)
  let p : Path (q x) (q x) := (c.map q.hom.continuous).cast rfl (q_antipode x).symm
  exact ⟨p, c.toContinuousMap, fun _ => rfl, c.source, c.target⟩

private abbrev H := relativeHomologyFunctor ℤ ℤ (2 : ℤ)

private theorem mapPairComp {P Q R : Pair} {f : P ⟶ Q} {g : Q ⟶ R} {k : P ⟶ R}
    (h : f ≫ g = k) (a : H.obj P) : H.map g (H.map f a) = H.map k a := by
  rw [← ModuleCat.comp_apply, ← H.map_comp, h]

private theorem mapPairSquare {P Q R S : Pair}
    (f : P ⟶ Q) (g : Q ⟶ S) (k : P ⟶ R) (l : R ⟶ S) (h : f ≫ g = k ≫ l)
    (a : H.obj P) : H.map g (H.map f a) = H.map l (H.map k a) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← H.map_comp, ← H.map_comp, h]

private theorem exists_sheet (x : Sphere) :
    ∃ U : Set Sphere, x ∈ U ∧ IsOpen U ∧ Set.InjOn q U := by
  obtain ⟨e, hx, he⟩ := q_coveringMap.isLocalHomeomorph x
  exact ⟨e.source, hx, e.open_source, he.symm ▸ e.injOn⟩

private theorem sheetEmbedding (U : Set Sphere) (ho : IsOpen U) (hi : Set.InjOn q U) :
    IsOpenEmbedding (U.domRestrict q) :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨q.hom.continuous.comp continuous_subtype_val, Set.injOn_iff_injective.mp hi,
      q_coveringMap.isOpenMap.comp ho.isOpenEmbedding_subtypeVal.isOpenMap⟩

private def sphereRestriction (U : Set Sphere) (ho : IsOpen U) (x : U) :
    LocalGroup ℤ U x 2 ≃ₗ[ℤ] LocalGroup ℤ Sphere x.val 2 :=
  letI := P202.LocalOrientation.openLocalInclusion_isIso ℤ U ho x 2
  (asIso (H.map (openLocalInclusion U x))).toLinearEquiv

private def sheetRestriction (U : Set Sphere) (ho : IsOpen U) (hi : Set.InjOn q U) (x : U) :
    LocalGroup ℤ U x 2 ≃ₗ[ℤ] LocalGroup ℤ Plane (q x.val) 2 := by
  let emb := sheetEmbedding U ho hi
  let e := emb.isEmbedding.toHomeomorph
  let V := Set.range (U.domRestrict q)
  have hV : IsOpen V := emb.isOpen_range
  letI : T2Space Plane := (A : ManifoldType).hausdorff
  letI := P202.LocalOrientation.openLocalInclusion_isIso ℤ V hV (e x) 2
  have he : sheetPointMap U hi x =
      (P202.LocalOrientation.localPairIsoOfHomeomorph e x).hom ≫ openLocalInclusion V (e x) :=
    PairMap.ext _ _ rfl
  letI : IsIso (H.map (sheetPointMap U hi x)) := by
    rw [he, H.map_comp]
    infer_instance
  exact (asIso (H.map (sheetPointMap U hi x))).toLinearEquiv

private def sheetValue (U : Set Sphere) (ho : IsOpen U) (hi : Set.InjOn q U) (x : U) :
    IntegralFiber A (q x.val) :=
  let e := (sphereRestriction U ho x).symm.trans (sheetRestriction U ho hi x)
  ⟨e (sphereOrientation.val x.val), (P202.LocalOrientation.generator_map_iff ℤ e _).2
    (sphereOrientation.property.1 x.val)⟩

private theorem sheetValue_of_preimage (U : Set Sphere) (ho : IsOpen U)
    (hi : Set.InjOn q U) (x : U) (a : LocalGroup ℤ U x 2)
    (ha : H.map (openLocalInclusion U x) a = sphereOrientation.val x.val) :
    (sheetValue U ho hi x).val = H.map (sheetPointMap U hi x) a := by
  change (sheetRestriction U ho hi x)
    ((sphereRestriction U ho x).symm (sphereOrientation.val x.val)) = _
  rw [← ha]
  change (sheetRestriction U ho hi x)
    ((sphereRestriction U ho x).symm ((sphereRestriction U ho x) a)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private def localInclusionOfSubset {U V : Set Sphere} (h : U ⊆ V) (x : U) :
    localPair U x ⟶ localPair V (Set.inclusion h x) where
  map := TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  mapsTo := fun _ hn he => hn (Subtype.ext (congrArg (fun z : V => z.val) he))

-- Restricting to the intersection shows that the local transfer is independent of the sheet.
private theorem sheetValue_eq (x : Sphere) (U V : Set Sphere)
    (hxU : x ∈ U) (hxV : x ∈ V)
    (hoU : IsOpen U) (hoV : IsOpen V) (hiU : Set.InjOn q U) (hiV : Set.InjOn q V) :
    sheetValue U hoU hiU ⟨x, hxU⟩ = sheetValue V hoV hiV ⟨x, hxV⟩ := by
  let W := U ∩ V
  let w : W := ⟨x, hxU, hxV⟩
  let a := (sphereRestriction W (hoU.inter hoV) w).symm (sphereOrientation.val x)
  have ha : H.map (openLocalInclusion W w) a = sphereOrientation.val x :=
    LinearEquiv.apply_symm_apply (sphereRestriction W (hoU.inter hoV) w) _
  let iU := localInclusionOfSubset (Set.inter_subset_left : W ⊆ U) w
  let iV := localInclusionOfSubset (Set.inter_subset_right : W ⊆ V) w
  have hU : H.map (openLocalInclusion U ⟨x, hxU⟩) (H.map iU a) = sphereOrientation.val x :=
    (mapPairComp (PairMap.ext _ _ rfl) a).trans ha
  have hV : H.map (openLocalInclusion V ⟨x, hxV⟩) (H.map iV a) = sphereOrientation.val x :=
    (mapPairComp (PairMap.ext _ _ rfl) a).trans ha
  apply Subtype.ext
  rw [sheetValue_of_preimage U hoU hiU _ _ hU, sheetValue_of_preimage V hoV hiV _ _ hV]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← H.map_comp, ← H.map_comp]
  rw [show iU ≫ sheetPointMap U hiU ⟨x, hxU⟩ =
    iV ≫ sheetPointMap V hiV ⟨x, hxV⟩ from PairMap.ext _ _ rfl]

private def orientationGenerator (x : Sphere) : IntegralFiber A (q x) :=
  let U := (exists_sheet x).choose
  let h := (exists_sheet x).choose_spec
  sheetValue U h.2.1 h.2.2 ⟨x, h.1⟩

private theorem orientationGenerator_eq (U : Set Sphere) (ho : IsOpen U)
    (hi : Set.InjOn q U) (x : U) :
    orientationGenerator x.val = sheetValue U ho hi x := by
  exact sheetValue_eq x.val _ U (exists_sheet x.val).choose_spec.1 x.property
    (exists_sheet x.val).choose_spec.2.1 ho (exists_sheet x.val).choose_spec.2.2 hi

private def orientationMap (x : Sphere) : IntegralCover A :=
  ⟨q x, orientationGenerator x⟩

private theorem orientationMap_value (U : Set Sphere) (ho : IsOpen U)
    (hi : Set.InjOn q U) (x : U) (a : LocalGroup ℤ U x 2)
    (ha : H.map (openLocalInclusion U x) a = sphereOrientation.val x.val) :
    (orientationMap x.val).2.val = H.map (sheetPointMap U hi x) a := by
  change (orientationGenerator x.val).val = _
  rw [orientationGenerator_eq U ho hi x, sheetValue_of_preimage U ho hi x a ha]

private def sphereFundamental : homology ℤ ℤ (P202Specs.SpheresDisks.sphere 2) 2 :=
  (P202.AlexanderDuality.sphereOrientation_fundamentalClass ℤ 2 (by decide)).choose

private theorem sphereFundamental_local (x : Sphere) :
    homologyMap (projection (ordinaryFunctor ℤ ℤ) (localPair Sphere x)) 2 sphereFundamental =
      sphereOrientation.val x := by
  exact (P202.AlexanderDuality.sphereAbsoluteLocalRestriction ℤ 2 x sphereFundamental).symm.trans
    ((P202.AlexanderDuality.sphereOrientation_fundamentalClass ℤ 2 (by decide)).choose_spec.2 x trivial)

private def sheetSupportMap {U : Set Sphere} {K : Set Sphere} {D : Set Plane}
    (h : ∀ z : U, z.val ∈ K ↔ q z.val ∈ D) :
    supportedPair U (Subtype.val ⁻¹' K) ⟶ supportedPair Plane D where
  map := TopCat.ofHom ⟨fun z => q z.val, q.hom.continuous.comp continuous_subtype_val⟩
  mapsTo := fun z hz hd => hz ((h z).mpr hd)

private theorem orientationMap_continuous : Continuous orientationMap := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hx, ho, hi⟩ := exists_sheet x
  have hemb := sheetEmbedding U ho hi
  obtain ⟨B, hxB, hB⟩ := P202.LocalOrientation.coordinateBall_basis A (q x)
    hemb.isOpen_range ⟨⟨x, hx⟩, rfl⟩
  -- The inverse image of the closed ball within this sheet is compact.
  let K : Set Sphere := U ∩ q ⁻¹' B.closed
  have hK : IsCompact K := by
    have hc : IsCompact ((U.domRestrict q) ⁻¹' B.closed) :=
      hemb.isInducing.isCompact_preimage' (P202.LocalOrientation.ball_closed_compact B) hB
    convert hc.image continuous_subtype_val using 1
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
  -- Excise into the sheet and push the supported class to the base ball.
  let i := P202.LocalOrientation.openSupportInclusion U K
  let _ : IsIso (H.map i) :=
    P202.LocalOrientation.openSupportInclusion_isIso ℤ U ho K hK.isClosed inter_subset_left 2
  let gK : SupportedGroup ℤ Sphere K 2 :=
    H.map (supportMap (subset_univ K))
      (P202Specs.CompactOrientation.absoluteToSupported ℤ Sphere 2 sphereFundamental)
  let gU : SupportedGroup ℤ U (Subtype.val ⁻¹' K) 2 := inv (H.map i) gK
  have hgU : H.map i gU = gK := by
    rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]
    rfl
  let j := sheetSupportMap (U := U) (K := K) (D := B.closed)
    (fun z => ⟨fun h => h.2, fun h => ⟨z.property, h⟩⟩)
  let gB : SupportedGroup ℤ Plane B.closed 2 := H.map j gU
  let W := U ∩ q ⁻¹' B.interior
  have hoW : IsOpen W := ho.inter ((P202.LocalOrientation.ball_interior_open B).preimage q.hom.continuous)
  have hxW : x ∈ W := ⟨hx, hxB⟩
  have hvalues (z : W) :
      (orientationMap z.val).2.val =
        restrictPoint ℤ (B.interior_subset_closed z.property.2) 2 gB := by
    let y : U := ⟨z.val, z.property.1⟩
    have hy : z.val ∈ K := ⟨z.property.1, B.interior_subset_closed z.property.2⟩
    have hyU : y ∈ Subtype.val ⁻¹' K := hy
    let a : LocalGroup ℤ U y 2 := restrictPoint ℤ hyU 2 gU
    have ha : H.map (openLocalInclusion U y) a = sphereOrientation.val z.val := by
      calc
        H.map (openLocalInclusion U y) a = H.map (pointMap hy) (H.map i gU) :=
          (mapPairSquare i (pointMap hy) (pointMap hyU) (openLocalInclusion U y)
            (P202.LocalOrientation.openSupportInclusion_point_square U K y hy) gU).symm
        _ = restrictPoint ℤ hy 2 gK := congrArg (fun c => H.map (pointMap hy) c) hgU
        _ = sphereOrientation.val z.val :=
          (P202.LocalOrientation.restrictPoint_support (subset_univ K) hy 2 _).trans
            ((P202.AlexanderDuality.sphereAbsoluteLocalRestriction ℤ 2 z.val sphereFundamental).trans
              (sphereFundamental_local z.val))
    exact (orientationMap_value U ho hi y a ha).trans
      (mapPairSquare (pointMap hyU) (sheetPointMap U hi y) j
        (pointMap (B.interior_subset_closed z.property.2)) (PairMap.ext _ _ rfl) gU)
  have hgB : IsGenerator ℤ gB := by
    let b := P202.LocalOrientation.ballPointEquiv P202.LocalOrientation.ballRestriction ℤ B hxB
    apply (P202.LocalOrientation.generator_map_iff ℤ b gB).mp
    change IsGenerator ℤ (restrictPoint ℤ (B.interior_subset_closed hxB) 2 gB)
    rw [← hvalues ⟨x, hxW⟩]
    exact (orientationMap x).2.property
  let base : W → B.interior := fun z => ⟨q z.val, z.property.2⟩
  have hcbase : Continuous base :=
    (q.hom.continuous.comp continuous_subtype_val).subtype_mk _
  have hcon : ContinuousOn orientationMap W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : W.domRestrict orientationMap =
        P202.LocalOrientation.ballLift P202.LocalOrientation.ballRestriction B gB hgB ∘ base := by
      funext z
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (Subtype.ext (hvalues z))
    rw [hh]
    exact (P202.LocalOrientation.ballLift_continuous
      P202.LocalOrientation.ballRestriction B gB hgB).comp hcbase
  exact (hcon x hxW).continuousAt (hoW.mem_nhds hxW)

private abbrev Cₙ := ModuleCat ℤ
private abbrev down := ComplexShape.down ℕ
private abbrev fullComplex (X : TopCat) := complex ℤ ℤ X
private abbrev augmented (X : TopCat) := augmentedShifted ℤ ℤ X
private abbrev ordinaryTwo (X : TopCat) :=
  (fullComplex X).extendHomologyIso (degreeEmbedding 0) (j := 2) (j' := 2) (by decide)
private abbrev reducedTwo (X : TopCat) :=
  (augmented X).extendHomologyIso (degreeEmbedding (-1)) (j := 3) (j' := 2) (by decide)
private abbrev ordinarySlice :=
  natIsoSc' Cₙ down 3 2 1 (by simp [down]) (by simp [down])
private abbrev reducedSlice :=
  natIsoSc' Cₙ down 4 3 2 (by simp [down]) (by simp [down])

-- Both degree-two homologies are computed by the same three-term complex.
private theorem antipodal_absolute (c : homology ℤ ℤ (P202Specs.SpheresDisks.sphere 2) 2) :
    (P202Specs.SingularChains.homologyFunctor ℤ ℤ 2).map antipode c = -c := by
  let X := P202Specs.SpheresDisks.sphere 2
  let a := antipode
  let O := ordinaryTwo X
  let R := reducedTwo X
  let OS := ShortComplex.homologyMapIso (ordinarySlice.app (fullComplex X))
  let RS := ShortComplex.homologyMapIso (reducedSlice.app (augmented X))
  let T := ShortComplex.homologyMap
     ((shortComplexFunctor' Cₙ down 3 2 1).map (chainMap ℤ ℤ a))
  let d := R.inv (RS.inv (OS.hom (O.hom c)))
  have hR : (reducedHomologyFunctor ℤ ℤ 2).map a ≫ R.hom =
      R.hom ≫ homologyMap (augmentedShiftedMap ℤ ℤ a) 3 :=
    extendHomologyIso_hom_naturality (augmentedShiftedMap ℤ ℤ a)
      (degreeEmbedding (-1)) (j := 3) (j' := 2) (by decide)
  have hO : (P202Specs.SingularChains.homologyFunctor ℤ ℤ 2).map a ≫ O.hom =
      O.hom ≫ homologyMap (chainMap ℤ ℤ a) 2 :=
    extendHomologyIso_hom_naturality (chainMap ℤ ℤ a)
      (degreeEmbedding 0) (j := 2) (j' := 2) (by decide)
  have hRS : homologyMap (augmentedShiftedMap ℤ ℤ a) 3 ≫ RS.hom = RS.hom ≫ T := by
    change ShortComplex.homologyMap
      ((shortComplexFunctor Cₙ down 3).map (augmentedShiftedMap ℤ ℤ a)) ≫
        ShortComplex.homologyMap (reducedSlice.hom.app (augmented X)) =
      ShortComplex.homologyMap (reducedSlice.hom.app (augmented X)) ≫
        ShortComplex.homologyMap ((shortComplexFunctor' Cₙ down 4 3 2).map
          (augmentedShiftedMap ℤ ℤ a))
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact reducedSlice.hom.naturality (augmentedShiftedMap ℤ ℤ a)
  have hOS : homologyMap (chainMap ℤ ℤ a) 2 ≫ OS.hom = OS.hom ≫ T := by
    change ShortComplex.homologyMap ((shortComplexFunctor Cₙ down 2).map (chainMap ℤ ℤ a)) ≫
        ShortComplex.homologyMap (ordinarySlice.hom.app (fullComplex X)) =
      ShortComplex.homologyMap (ordinarySlice.hom.app (fullComplex X)) ≫
        ShortComplex.homologyMap ((shortComplexFunctor' Cₙ down 3 2 1).map (chainMap ℤ ℤ a))
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact ordinarySlice.hom.naturality (chainMap ℤ ℤ a)
  have hneg : (reducedHomologyFunctor ℤ ℤ 2).map a d = -d := by
    change P202Specs.Degree.induced 2 antipode d = -d
    simpa using P202.Homology.RealProjectiveHomology.AntipodalGeometry.metricAntipodal_action 2 d
  have hc : RS.hom (R.hom d) = OS.hom (O.hom c) := by
    dsimp only [d]
    simp only [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hr := congrArg (fun f => f d) (show
    ((reducedHomologyFunctor ℤ ℤ 2).map a ≫ R.hom) ≫ RS.hom = R.hom ≫ RS.hom ≫ T by
      rw [hR, Category.assoc, hRS])
  have ho := congrArg (fun f => f c) (show
    ((P202Specs.SingularChains.homologyFunctor ℤ ℤ 2).map a ≫ O.hom) ≫ OS.hom =
      O.hom ≫ OS.hom ≫ T by rw [hO, Category.assoc, hOS])
  simp only [ModuleCat.comp_apply] at hr ho
  rw [hneg, map_neg, map_neg] at hr
  have hnegO : OS.hom (O.hom (-c)) = -OS.hom (O.hom c) :=
    (congrArg (fun z => OS.hom z) (O.hom.hom.map_neg c)).trans
      (OS.hom.hom.map_neg (O.hom c))
  apply O.toLinearEquiv.injective
  apply OS.toLinearEquiv.injective
  exact ho.trans ((congrArg (fun z => T z) hc).symm.trans
    (hr.symm.trans ((congrArg Neg.neg hc).trans hnegO.symm)))

private theorem sphereOrientation_antipodal (x : Sphere) :
    H.map (P202.LocalOrientation.localPairIsoOfHomeomorph
      (P202.Homology.RealProjectiveHomology.antipodalHomeomorph 2) x).hom
      (sphereOrientation.val x) = -(sphereOrientation.val (antipode x)) := by
  let f := (P202.LocalOrientation.localPairIsoOfHomeomorph
      (P202.Homology.RealProjectiveHomology.antipodalHomeomorph 2) x).hom
  let K := ordinaryFunctor ℤ ℤ
  have hn := projection_map K f
  have h := congrArg (fun k => homologyMap k (2 : ℤ)) hn
  simp only [homologyMap_comp] at h
  have h' := congrArg (fun k => k sphereFundamental) h
  simp only [ModuleCat.comp_apply] at h'
  change H.map f (homologyMap (projection K (localPair Sphere x)) 2 sphereFundamental) =
    homologyMap (projection K (localPair Sphere (antipode x))) 2
      ((P202Specs.SingularChains.homologyFunctor ℤ ℤ 2).map antipode sphereFundamental) at h'
  rw [antipodal_absolute, map_neg] at h'
  exact (congrArg (fun c => H.map f c) (sphereFundamental_local x)).symm.trans
    (h'.trans (congrArg Neg.neg (sphereFundamental_local (antipode x))))

private def pointCast {x y : Plane} (h : x = y) : localPair Plane x ⟶ localPair Plane y :=
  eqToHom (congrArg (localPair Plane) h)

private theorem pointCast_map {x y : Plane} (h : x = y) :
    (pointCast h).map = 𝟙 (TopCat.of Plane) := by
  cases h
  rfl

private theorem pointCast_heq {x y : Plane} (h : x = y) (g : LocalGroup ℤ Plane x 2) :
    HEq (H.map (pointCast h) g) g := by
  cases h
  apply heq_of_eq
  change H.map (𝟙 (localPair Plane x)) g = g
  rw [H.map_id]
  rfl

private theorem fiber_heq {x y : Plane} (h : x = y)
    {u : IntegralFiber A x} {v : IntegralFiber A y} (hv : HEq u.val v.val) : HEq u v := by
  cases h
  exact heq_of_eq (Subtype.ext (eq_of_heq hv))

private theorem orientationMap_antipodal (x : Sphere) :
    orientationMap (antipode x) = sheetSwap A (orientationMap x) := by
  obtain ⟨U, hx, ho, hi⟩ := exists_sheet x
  let a := P202.Homology.RealProjectiveHomology.antipodalHomeomorph 2
  let V : Set Sphere := a '' U
  have hoV : IsOpen V := a.isOpenMap U ho
  have hiV : Set.InjOn q V := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ he
    have he' : q (a y) = q (a z) := he
    rw [show q (a y) = q y from q_antipode y, show q (a z) = q z from q_antipode z] at he'
    exact congrArg a (hi hy hz he')
  let u : U := ⟨x, hx⟩
  let e : U ≃ₜ V := a.isEmbedding.homeomorphImage U
  let v := e u
  let f := (P202.LocalOrientation.localPairIsoOfHomeomorph e u).hom
  let F := (P202.LocalOrientation.localPairIsoOfHomeomorph a x).hom
  let c := (sphereRestriction U ho u).symm (sphereOrientation.val x)
  have hc : H.map (openLocalInclusion U u) c = sphereOrientation.val x :=
    (sphereRestriction U ho u).apply_symm_apply _
  have hd : H.map (openLocalInclusion V v) (-(H.map f c)) =
      sphereOrientation.val (antipode x) := by
    rw [map_neg, mapPairSquare f (openLocalInclusion V v)
      (openLocalInclusion U u) F (PairMap.ext _ _ rfl), hc]
    exact (congrArg Neg.neg (sphereOrientation_antipodal x)).trans (neg_neg _)
  have hq : q v.val = q u.val := q_antipode x
  let k := pointCast hq
  have hcomm : f ≫ sheetPointMap V hiV v ≫ k = sheetPointMap U hi u := by
    apply PairMap.ext
    change f.map ≫ (sheetPointMap V hiV v).map ≫ (pointCast hq).map = _
    rw [pointCast_map]
    apply ConcreteCategory.hom_ext
    intro z
    exact q_antipode z.val
  have hv := orientationMap_value V hoV hiV v _ hd
  have hu := orientationMap_value U ho hi u c hc
  have hpush : H.map k ((orientationMap (antipode x)).2.val) =
      -((orientationMap x).2.val) := by
    change H.map k ((orientationMap v.val).2.val) = -((orientationMap u.val).2.val)
    rw [hv, hu, map_neg, map_neg, ← ModuleCat.comp_apply, ← H.map_comp,
      ← ModuleCat.comp_apply, ← H.map_comp, hcomm]
  apply Sigma.ext (q_antipode x)
  apply fiber_heq (q_antipode x)
  exact (pointCast_heq hq ((orientationMap (antipode x)).2.val)).symm.trans (heq_of_eq hpush)

private theorem coverHausdorff : T2Space (IntegralCover A) := by
  let _ : T2Space Plane := (A : ManifoldType).hausdorff
  have hp := ((P202.Topology.coveringBridge _ _ (projection A)).1
    (P202.LocalOrientation.orientationCover 2 Plane A).1).1
  constructor
  intro z w h
  by_cases hzw : projection A z = projection A w
  · exact hp.isSeparatedMap z w hzw h
  · obtain ⟨U, V, hU, hV, hz, hw, hUV⟩ := t2_separation hzw
    exact ⟨projection A ⁻¹' U, projection A ⁻¹' V, hU.preimage hp.continuous,
      hV.preimage hp.continuous, hz, hw, hUV.preimage _⟩

private theorem orientationMap_bijective (hSwap : swapsSheets.{0}) :
    Function.Bijective orientationMap := by
  have hs := (hSwap A).2.2
  constructor
  · intro x y he
    have hq : q x = q y := congrArg (projection A) he
    rcases (quotient_eq_iff _ _).mp hq with h | h
    · exact h
    · subst x
      rw [orientationMap_antipodal] at he
      exact ((hs (orientationMap y)).2.1 he).elim
  · intro z
    obtain ⟨x, hx⟩ := P202.Homology.RealProjectiveHomology.quotientMap_surjective 2 z.1
    rcases (hs (orientationMap x)).2.2 z hx.symm with h | h
    · exact ⟨x, h.symm⟩
    · exact ⟨antipode x, (orientationMap_antipodal x).trans h.symm⟩

theorem coverIdentification_conditional (hSwap : swapsSheets.{0}) : coverIdentification := by
  let _ : T2Space (IntegralCover A) := coverHausdorff
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective orientationMap (orientationMap_bijective hSwap)) orientationMap_continuous
  refine ⟨e, fun _ => rfl, orientationMap_antipodal, ?_⟩
  intro U ho hi x c hc
  exact heq_of_eq (orientationMap_value U ho hi x c hc).symm

private theorem monodromy_of_cover
    (hCover : coverIdentification)
    (hGen : transportFromGenerator.{0})
    (hSystem : systemTransport.{0}) : monodromy := by
  obtain ⟨e, hOver, hSwap, _⟩ := hCover
  obtain ⟨h, hTransport⟩ := hSystem A
  refine ⟨h, ?_⟩
  intro x p ⟨L, hLift, hSource, hTarget⟩ a
  let g : IntegralFiber A (q x) := hOver x ▸ (e x).2
  have hg : e x = ⟨q x, g⟩ := Sigma.ext (hOver x) (by
    dsimp only [g]
    exact (eqRec_heq (hOver x) (e x).2).symm)
  let L' : C(unitInterval, IntegralCover A) := (show C(Sphere, IntegralCover A) from ⟨e, e.continuous⟩).comp L
  have hL' : Lifts A p g L' :=
    ⟨fun t => (hOver (L t)).trans (hLift t), by
      change e (L 0) = _
      rw [hSource, hg]⟩
  obtain ⟨v, hv, hUnique⟩ := hGen A p g L' hL'
  have hEnd : L' 1 = ⟨q x, negGenerator g⟩ := by
    change e (L 1) = _
    rw [hTarget, hSwap, hg]
    rfl
  have hv' : v = negGenerator g := by
    cases hEnd.symm.trans hv
    rfl
  have hNeg := (hUnique (-LinearMap.id)).mp (by
    rw [hv']
    rfl)
  rw [hTransport, ← hNeg]
  rfl

theorem monodromy_conditional
    (hSwap : swapsSheets.{0})
    (hGen : transportFromGenerator.{0})
    (hSystem : systemTransport.{0}) : monodromy :=
  monodromy_of_cover (coverIdentification_conditional hSwap) hGen hSystem

end Top03.ProjectivePlaneOrientationCover

theorem _root_.«Top03».«ProjectivePlaneOrientationCover».«antipodalLoops» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«antipodalLoops» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«antipodalLoops_conditional»
theorem _root_.«Top03».«ProjectivePlaneOrientationCover».«closedConnected» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«closedConnected» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«closedConnected_conditional»
theorem _root_.«Top03».«ProjectivePlaneOrientationCover».«coverIdentification» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«coverIdentification» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«coverIdentification_conditional» (@_root_.«Top03».«OrientationSignSystem».«swapsSheets».{0})
noncomputable def _root_.«Top03».«ProjectivePlaneOrientationCover».«manifold» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«ManifoldType» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«manifold_conditional»
theorem _root_.«Top03».«ProjectivePlaneOrientationCover».«monodromy» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«monodromy» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«monodromy_conditional» (@_root_.«Top03».«OrientationSignSystem».«swapsSheets».{0}) (@_root_.«Top03».«OrientationSignSystem».«transportFromGenerator».{0}) (@_root_.«Top03».«OrientationSignSystem».«systemTransport».{0})
theorem _root_.«Top03».«ProjectivePlaneOrientationCover».«quotientCovering» : _root_.«Top03Specs».«ProjectivePlaneOrientationCover».«quotientCovering» :=
  @_root_.«Top03».«ProjectivePlaneOrientationCover».«quotientCovering_conditional»
