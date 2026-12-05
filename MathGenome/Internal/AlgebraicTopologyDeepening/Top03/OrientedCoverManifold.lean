import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientedCoverManifold
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import Mathlib.Topology.Maps.Proper.Basic

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem
open CategoryTheory Set TopologicalSpace
open scoped Topology
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.OrientationSignSystem (projection sheetSwap)
open Top03Specs.OrientedCoverManifold (IsSignedSheet liftedAtlas pointPairMap sheetProjectionPair
  sheetProjection swapLocal LiftsGenerator)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Top03.OrientedCoverManifold


variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

private theorem covering (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) (A : Manifold n M) :
    IsCoveringMap (projection A) :=
  ((P202.Topology.coveringBridge (IntegralCover A) M (projection A)).mp (h A).1).1

theorem projectionContinuous_conditional (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) :
    Top03Specs.OrientedCoverManifold.projectionContinuous.{u} := fun A => (covering h A).continuous

private theorem coverHausdorff (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) (A : Manifold n M) :
    T2Space (IntegralCover A) := by
  letI := A.hausdorff
  constructor
  intro z w hzw
  by_cases he : projection A z = projection A w
  · exact (covering h A).isSeparatedMap z w he hzw
  · obtain ⟨U, V, hU, hV, hz, hw, hd⟩ := t2_separation he
    have hp := projectionContinuous_conditional h A
    exact ⟨projection A ⁻¹' U, projection A ⁻¹' V, hU.preimage hp, hV.preimage hp,
      hz, hw, hd.preimage _⟩

private theorem existsSignedSheet (hp : Continuous (projection A))
    (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n) (hg : IsGenerator ℤ g) :
    ∃ e, IsSignedSheet B g e := by
  classical
  let s := P202.LocalOrientation.ballLift P202.LocalOrientation.ballRestriction B g hg
  let inverse (x : M) := if hx : x ∈ B.interior then s ⟨x, hx⟩ else
    s ⟨P202.LocalOrientation.ballCenter B, P202.LocalOrientation.ballCenter_mem B⟩
  have hval (x : B.interior) : (s x).1 = x.val := rfl
  have hclass (x : B.interior) :
      (s x).2.val = restrictPoint ℤ (B.interior_subset_closed x.property) n g := rfl
  have hs (x : B.interior) : s x ∈ basicSheet B g := ⟨x.property, hclass x⟩
  let e : OpenPartialHomeomorph (IntegralCover A) M := {
    toPartialEquiv := {
      toFun := projection A
      invFun := inverse
      source := basicSheet B g
      target := B.interior
      map_source' := fun z hz => hz.choose
      map_target' := by
        intro x hx
        simpa only [inverse, dite_eq_left hx] using hs ⟨x, hx⟩
      left_inv' := by
        rintro ⟨x, k⟩ ⟨hx, hk⟩
        change inverse x = ⟨x, k⟩
        rw [show inverse x = s ⟨x, hx⟩ by simp [inverse, hx]]
        apply congrArg (Sigma.mk x)
        exact Subtype.ext ((hclass ⟨x, hx⟩).trans hk.symm)
      right_inv' := by
        intro x hx
        rw [show inverse x = s ⟨x, hx⟩ by simp [inverse, hx]]
        exact hval ⟨x, hx⟩ }
    open_source := P202.LocalOrientation.basicSheet_open B g hg
    open_target := P202.LocalOrientation.ball_interior_open B
    continuousOn_toFun := hp.continuousOn
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert P202.LocalOrientation.ballLift_continuous P202.LocalOrientation.ballRestriction B g hg using 1
      funext x
      exact dite_eq_left x.property }
  exact ⟨e, rfl, rfl, fun _ _ => rfl⟩

theorem signedSheets_conditional (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) : Top03Specs.OrientedCoverManifold.signedSheets.{u} :=
  fun A B g => existsSignedSheet (projectionContinuous_conditional h A) B g

private theorem signedSheetAt (hp : Continuous (projection A)) (z : IntegralCover A) :
    ∃ (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n),
      IsGenerator ℤ g ∧ ∃ e, IsSignedSheet B g e ∧ z ∈ e.source := by
  obtain ⟨B, hz, _⟩ := P202.LocalOrientation.coordinateBall_basis A z.1 isOpen_univ (mem_univ _)
  let E := P202.LocalOrientation.ballPointEquiv P202.LocalOrientation.ballRestriction ℤ B hz
  let g := E.symm z.2.val
  have hg := (P202.LocalOrientation.generator_map_iff ℤ E.symm _).2 z.2.property
  obtain ⟨e, he⟩ := existsSignedSheet hp B g hg
  exact ⟨B, g, hg, e, he, he.1.symm ▸ ⟨hz, (E.apply_symm_apply z.2.val).symm⟩⟩

private theorem sheetInjOn {B : CoordinateBall A} {g : SupportedGroup ℤ M B.closed n}
    {e : OpenPartialHomeomorph (IntegralCover A) M} (he : IsSignedSheet B g e) :
    InjOn (projection A) e.source :=
  fun z hz w hw hzw => e.injOn hz hw ((he.2.2 z hz).trans (hzw.trans (he.2.2 w hw).symm))

private theorem liftedChart_source {B : CoordinateBall A} {g : SupportedGroup ℤ M B.closed n}
    {e : OpenPartialHomeomorph (IntegralCover A) M} (he : IsSignedSheet B g e) :
    (e.trans B.chart).source = e.source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact inter_eq_left.mpr fun z hz => (show e z ∈ B.interior from he.2.1 ▸ e.map_source hz).1

private theorem existsProduct (A : Manifold n M) (x : M) :
    ∃ U : Set M, x ∈ U ∧ IsOpen U ∧
    ∃ e : (projection A ⁻¹' U : Set (IntegralCover A)) ≃ₜ (U × Bool),
      ∀ z, (e z).1.val = projection A z.val := by
  obtain ⟨B, hx, _⟩ := P202.LocalOrientation.coordinateBall_basis A x isOpen_univ (mem_univ _)
  obtain ⟨l⟩ := (P202.LocalOrientation.ballRestriction ℤ n M A B).1
  obtain ⟨g, hg⟩ := P202.LocalOrientation.exists_generator ℤ l
  exact ⟨B.interior, hx, P202.LocalOrientation.ball_interior_open B,
    P202.LocalOrientation.signedCoverHomeomorph P202.LocalOrientation.ballRestriction B g hg, fun _ => rfl⟩

private theorem coverSecondCountable (hp : Continuous (projection A)) :
    SecondCountableTopology (IntegralCover A) := by
  classical
  letI := A.secondCountable
  choose U hmem hopen e he using existsProduct A
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hopen x).mem_nhds (hmem x))
  letI : Countable T := hT.to_subtype
  letI (x : T) : SecondCountableTopology (projection A ⁻¹' U x.val :
      Set (IntegralCover A)) :=
    (e x.val).isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (U := fun x : T => projection A ⁻¹' U x.val)
    (fun x => (hopen x.val).preimage hp) (eq_univ_of_forall fun z => ?_)
  have hz : projection A z ∈ ⋃ x ∈ T, U x := hcover.symm ▸ mem_univ _
  obtain ⟨x, hx⟩ := mem_iUnion.mp hz
  obtain ⟨hxt, hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨x, hxt⟩, hx⟩

theorem manifold_conditional (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) : Top03Specs.OrientedCoverManifold.manifold.{u} := by
  intro n M _ A
  let A' : Manifold n (IntegralCover A) := {
    hausdorff := coverHausdorff h A
    secondCountable := coverSecondCountable (projectionContinuous_conditional h A)
    atlas := liftedAtlas A
    covers := by
      intro z
      obtain ⟨B, g, hg, e, he, hz⟩ :=
        signedSheetAt (projectionContinuous_conditional h A) z
      exact ⟨e.trans B.chart, ⟨B, g, hg, e, he, rfl⟩, liftedChart_source he ▸ hz⟩ }
  refine ⟨A', rfl, ?_⟩
  intro D hD
  cases D
  cases hD
  rfl


private theorem coverClosedMap (A : Manifold n M) : IsClosedMap (projection A) := by
  intro S hS
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, hxU, hU, e, he⟩ := existsProduct A x
  let K : Set (U × Bool) := (Subtype.val ∘ e.symm) ⁻¹' S
  have hK : IsClosed K := hS.preimage (continuous_subtype_val.comp e.symm.continuous)
  let Q : Set U := Prod.fst '' K
  have hQ : IsClosed Q := isClosedMap_fst_of_compactSpace _ hK
  let W : Set M := Subtype.val '' Qᶜ
  have hW : IsOpen W := hU.isOpenMap_subtype_val _ hQ.isOpen_compl
  have hxW : x ∈ W := by
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    rintro ⟨v, hv, hvx⟩
    have hvp : (v.1 : M) = projection A (e.symm v).val := by
      simpa only [e.apply_symm_apply] using he (e.symm v)
    exact hx ⟨(e.symm v).val, hv, hvp.symm.trans (congrArg Subtype.val hvx)⟩
  apply Filter.mem_of_superset (hW.mem_nhds hxW)
  rintro _ ⟨y, hy, rfl⟩ hy'
  obtain ⟨z, hz, hz_eq⟩ := hy'
  let z' : projection A ⁻¹' U := ⟨z, show projection A z ∈ U from hz_eq.symm ▸ y.property⟩
  apply hy
  refine ⟨e z', ?_, Subtype.ext ((he z').trans hz_eq)⟩
  change (e.symm (e z')).val ∈ S
  simpa only [e.symm_apply_apply] using hz

theorem compact_conditional (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) :
    Top03Specs.OrientedCoverManifold.compact.{u} := by
  intro n M _ _ A
  have hproper : IsProperMap (projection A) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨projectionContinuous_conditional h A, coverClosedMap A, fun x => ?_⟩
    obtain ⟨e⟩ := (h A).2 x
    letI : Finite (IntegralFiber A x) := Finite.of_injective e e.injective
    have hf : projection A ⁻¹' {x} = range (fun g : IntegralFiber A x =>
        (⟨x, g⟩ : IntegralCover A)) := by
      ext z
      rcases z with ⟨y, g⟩
      constructor
      · intro he
        change y = x at he
        subst y
        exact mem_range_self _
      · rintro ⟨a, ha⟩
        exact (congrArg (projection A) ha).symm
    rw [hf]
    exact (finite_range _).isCompact
  exact ⟨by simpa only [preimage_univ] using hproper.isCompact_preimage isCompact_univ⟩

private abbrev homologyMap (n : ℕ) {P Q : Pair.{u}} (f : P ⟶ Q) :
    relativeHomology ℤ ℤ P (n : ℤ) →ₗ[ℤ] relativeHomology ℤ ℤ Q (n : ℤ) :=
  ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f).hom

private theorem homologyMap_comp (n : ℕ) {P Q R : Pair.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (a : relativeHomology ℤ ℤ P (n : ℤ)) :
    homologyMap n (f ≫ g) a = homologyMap n g (homologyMap n f a) := by
  change (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (f ≫ g) a = _
  rw [Functor.map_comp]
  rfl

private def localInclusionAt {Y : Type u} [TopologicalSpace Y] (V : Set Y) (y : V)
    {x : Y} (he : y.val = x) : localPair V y ⟶ localPair Y x :=
  ⟨TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩,
    fun _w hw hw' => hw (Subtype.ext (hw'.trans he.symm))⟩

private theorem localInclusionAt_isIso {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    (V : Set Y) (hV : IsOpen V) (y : V) {x : Y} (he : y.val = x) (n : ℕ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (localInclusionAt V y he)) := by
  subst x
  exact P202.LocalOrientation.openLocalInclusion_isIso ℤ V hV y n

private theorem sheetProjection_factor (hp : Continuous (projection A))
    (e : OpenPartialHomeomorph (IntegralCover A) M)
    (he : ∀ z ∈ e.source, e z = projection A z)
    (hi : InjOn (projection A) e.source) (z : e.source) :
    sheetProjectionPair A e.source hp hi z =
      (P202.LocalOrientation.localPairIsoOfHomeomorph e.toHomeomorphSourceTarget z).hom ≫
        localInclusionAt e.target (e.toHomeomorphSourceTarget z) (he z.val z.property) :=
  PairMap.ext _ _ (by
    ext w
    exact (he w.val w.property).symm)

private theorem sheetProjection_isIso (hp : Continuous (projection A))
    (e : OpenPartialHomeomorph (IntegralCover A) M)
    (he : ∀ z ∈ e.source, e z = projection A z)
    (hi : InjOn (projection A) e.source) (z : e.source) :
    IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (sheetProjectionPair A e.source hp hi z)) := by
  letI := A.hausdorff
  haveI := localInclusionAt_isIso e.target e.open_target
    (e.toHomeomorphSourceTarget z) (he z.val z.property) n
  rw [sheetProjection_factor hp e he hi z, Functor.map_comp]
  infer_instance

theorem localComparison_conditional (h : Top03Specs.OrientationSignSystem.doubleCover.{u}) :
    Top03Specs.OrientedCoverManifold.localComparison.{u} := by
  intro n M _ A hp B g e he hi z
  letI := coverHausdorff h A
  exact ⟨P202.LocalOrientation.openLocalInclusion_isIso ℤ e.source e.open_source z n,
    sheetProjection_isIso hp e he.2.2 hi z⟩

private def localSubsetInclusion {X : Type u} [TopologicalSpace X] {W U : Set X}
    (h : W ⊆ U) (z : W) :
    localPair W z ⟶ localPair U (⟨z.val, h z.property⟩ : U) :=
  pointPairMap (⟨fun w : W => ⟨w.val, h w.property⟩,
    continuous_subtype_val.subtype_mk _⟩ : C(W, U)) z
    (fun _ he => Subtype.ext (congrArg (fun y : U => y.val) he))

private theorem sheetAgreement [T2Space (IntegralCover A)] (hp : Continuous (projection A))
    {U V : Set (IntegralCover A)} (hU : IsOpen U) (hV : IsOpen V)
    (iU : InjOn (projection A) U) (iV : InjOn (projection A) V)
    {z : IntegralCover A} (hzU : z ∈ U) (hzV : z ∈ V)
    (a : LocalGroup ℤ U ⟨z, hzU⟩ n) (b : LocalGroup ℤ V ⟨z, hzV⟩ n)
    (hab : homologyMap n (openLocalInclusion U ⟨z, hzU⟩) a =
      homologyMap n (openLocalInclusion V ⟨z, hzV⟩) b) :
    sheetProjection A U hp iU ⟨z, hzU⟩ a = sheetProjection A V hp iV ⟨z, hzV⟩ b := by
  let W := U ∩ V
  let w : W := ⟨z, hzU, hzV⟩
  let kU := localSubsetInclusion (inter_subset_left : W ⊆ U) w
  let kV := localSubsetInclusion (inter_subset_right : W ⊆ V) w
  let iW := iU.mono (inter_subset_left : W ⊆ U)
  let ℓU := openLocalInclusion U (⟨z, hzU⟩ : U)
  let ℓV := openLocalInclusion V (⟨z, hzV⟩ : V)
  let ℓW := openLocalInclusion W w
  haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ W (hU.inter hV) w n
  haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ U hU (⟨z, hzU⟩ : U) n
  haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ V hV (⟨z, hzV⟩ : V) n
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  obtain ⟨c, hc⟩ := (asIso (F.map ℓW)).toLinearEquiv.surjective (homologyMap n ℓU a)
  change homologyMap n ℓW c = homologyMap n ℓU a at hc
  have hcU : homologyMap n kU c = a := by
    apply (asIso (F.map ℓU)).toLinearEquiv.injective
    change homologyMap n ℓU (homologyMap n kU c) = homologyMap n ℓU a
    rw [← homologyMap_comp n kU ℓU c, show kU ≫ ℓU = ℓW from PairMap.ext _ _ rfl, hc]
  have hcV : homologyMap n kV c = b := by
    apply (asIso (F.map ℓV)).toLinearEquiv.injective
    change homologyMap n ℓV (homologyMap n kV c) = homologyMap n ℓV b
    rw [← homologyMap_comp n kV ℓV c, show kV ≫ ℓV = ℓW from PairMap.ext _ _ rfl, hc, hab]
  let pU := sheetProjectionPair A U hp iU (⟨z, hzU⟩ : U)
  let pV := sheetProjectionPair A V hp iV (⟨z, hzV⟩ : V)
  let pW := sheetProjectionPair A W hp iW w
  change homologyMap n pU a = homologyMap n pV b
  rw [← hcU, ← hcV, ← homologyMap_comp n kU pU c, ← homologyMap_comp n kV pV c,
    show kU ≫ pU = pW from PairMap.ext _ _ rfl,
    show kV ≫ pV = pW from PairMap.ext _ _ rfl]

private def AgreesAt (hp : Continuous (projection A)) (z : IntegralCover A)
    (o : LocalGroup ℤ (IntegralCover A) z n) : Prop :=
  ∀ (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n),
    IsGenerator ℤ g → ∀ (e) (he : IsSignedSheet B g e) (hz : z ∈ e.source),
      ∃ a : LocalGroup ℤ e.source ⟨z, hz⟩ n,
        homologyMap n (openLocalInclusion e.source ⟨z, hz⟩) a = o ∧
        sheetProjection A e.source hp (sheetInjOn he) ⟨z, hz⟩ a = z.2.val

private theorem uniqueLocalGenerator [T2Space (IntegralCover A)]
    (hp : Continuous (projection A)) (z : IntegralCover A) :
    ∃! o, AgreesAt hp z o := by
  obtain ⟨B, g, hg, e, he, hz⟩ := signedSheetAt hp z
  let z' : e.source := ⟨z, hz⟩
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ e.source e.open_source z' n
  haveI := sheetProjection_isIso hp e he.2.2 (sheetInjOn he) z'
  let l := (asIso (F.map (openLocalInclusion e.source z'))).toLinearEquiv
  let p := (asIso (F.map (sheetProjectionPair A e.source hp (sheetInjOn he) z'))).toLinearEquiv
  let a := p.symm z.2.val
  have ha : p a = z.2.val := p.apply_symm_apply _
  refine ⟨l a, ?_, ?_⟩
  · intro D k hk d hd hzd
    let w : d.source := ⟨z, hzd⟩
    haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ d.source d.open_source w n
    obtain ⟨b, hb⟩ := (asIso (F.map (openLocalInclusion d.source w))).toLinearEquiv.surjective (l a)
    refine ⟨b, hb, ?_⟩
    exact (sheetAgreement hp d.open_source e.open_source (sheetInjOn hd) (sheetInjOn he)
      hzd hz b a hb).trans ha
  · intro o ho
    obtain ⟨b, hb, hbp⟩ := ho B g hg e he hz
    have : b = a := p.injective (hbp.trans ha.symm)
    exact hb.symm.trans (congrArg l this)

private theorem agreesAt_isGenerator [T2Space (IntegralCover A)]
    (hp : Continuous (projection A)) (z : IntegralCover A)
    {o : LocalGroup ℤ (IntegralCover A) z n} (ho : AgreesAt hp z o) :
    IsGenerator ℤ o := by
  obtain ⟨B, g, hg, e, he, hz⟩ := signedSheetAt hp z
  obtain ⟨a, ha, hap⟩ := ho B g hg e he hz
  let w : e.source := ⟨z, hz⟩
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  haveI := P202.LocalOrientation.openLocalInclusion_isIso ℤ e.source e.open_source w n
  haveI := sheetProjection_isIso hp e he.2.2 (sheetInjOn he) w
  let l := (asIso (F.map (openLocalInclusion e.source w))).toLinearEquiv
  let p := (asIso (F.map (sheetProjectionPair A e.source hp (sheetInjOn he) w))).toLinearEquiv
  have hap' : p a = z.2.val := hap
  have hag : IsGenerator ℤ a :=
    (P202.LocalOrientation.generator_map_iff ℤ p a).mp (hap' ▸ z.2.property)
  exact ha ▸ (P202.LocalOrientation.generator_map_iff ℤ l a).mpr hag

/-- Transport one supported class to the covering sheet. The two point
restrictions come from the same class before the excision inclusions. -/
private theorem liftSupportedClass [T2Space (IntegralCover A)]
    (hp : Continuous (projection A))
    (e : OpenPartialHomeomorph (IntegralCover A) M)
    (he : ∀ z ∈ e.source, e z = projection A z)
    (hi : InjOn (projection A) e.source)
    (K : Set (IntegralCover A)) (hK : K ⊆ e.source)
    (L : Set M) (hLc : IsClosed L) (hL : L ⊆ e.target)
    (hKL : ∀ z ∈ e.source, z ∈ K ↔ e z ∈ L)
    (g : SupportedGroup ℤ M L n) :
    ∃ k : SupportedGroup ℤ (IntegralCover A) K n,
      ∀ z (hz : z ∈ K), ∃ a : LocalGroup ℤ e.source ⟨z, hK hz⟩ n,
        homologyMap n (openLocalInclusion e.source ⟨z, hK hz⟩) a =
            restrictPoint ℤ hz n k ∧
        sheetProjection A e.source hp hi ⟨z, hK hz⟩ a =
          restrictPoint ℤ (show projection A z ∈ L from
            he z (hK hz) ▸ (hKL z (hK hz)).mp hz) n g := by
  letI := A.hausdorff
  let E := e.toHomeomorphSourceTarget
  let KU : Set e.source := Subtype.val ⁻¹' K
  let LV : Set e.target := Subtype.val ⁻¹' L
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let b := (P202.LocalOrientation.supportedPairIsoOfHomeomorph E KU LV
    (fun w => hKL w.val w.property)).hom
  let i := P202.LocalOrientation.openSupportInclusion e.source K
  let j := P202.LocalOrientation.openSupportInclusion e.target L
  haveI := P202.LocalOrientation.openSupportInclusion_isIso ℤ e.target e.open_target L hLc hL n
  haveI : IsIso (F.map b) := by
    dsimp only [b, F]
    infer_instance
  obtain ⟨c, hc⟩ := ((asIso (F.map b)).toLinearEquiv.trans
    (asIso (F.map j)).toLinearEquiv).surjective g
  refine ⟨homologyMap n i c, fun z hz => ?_⟩
  let w : e.source := ⟨z, hK hz⟩
  let hzw : w ∈ KU := hz
  let a := restrictPoint ℤ hzw n c
  have hzl : projection A z ∈ L := he z (hK hz) ▸ (hKL z (hK hz)).mp hz
  have hc' : homologyMap n (b ≫ j) c = g := by
    rw [homologyMap_comp]
    exact hc
  refine ⟨a, ?_, ?_⟩
  · change homologyMap n (openLocalInclusion e.source w) (homologyMap n (pointMap hzw) c) =
      homologyMap n (pointMap hz) (homologyMap n i c)
    rw [← homologyMap_comp, ← homologyMap_comp,
      P202.LocalOrientation.openSupportInclusion_point_square e.source K w hz]
  · let p := sheetProjectionPair A e.source hp hi w
    change homologyMap n p (homologyMap n (pointMap hzw) c) = homologyMap n (pointMap hzl) g
    rw [← hc', ← homologyMap_comp, ← homologyMap_comp]
    have hcomm : pointMap hzw ≫ p = (b ≫ j) ≫ pointMap hzl := by
      apply PairMap.ext
      ext t
      exact (he t.val t.property).symm
    rw [hcomm]
    rfl

private theorem agreesAt_onBall (hp : Continuous (projection A))
    (A' : Manifold n (IntegralCover A)) (hA' : A'.atlas = liftedAtlas A)
    (o : LocalChoice ℤ n (IntegralCover A)) (ho : ∀ z, AgreesAt hp z (o z))
    (D : CoordinateBall A') :
    ∃ k : SupportedGroup ℤ (IntegralCover A) D.closed n,
      ∀ z (hz : z ∈ D.interior), restrictPoint ℤ (D.interior_subset_closed hz) n k = o z := by
  letI := A.hausdorff
  letI := A'.hausdorff
  have hD : D.chart ∈ liftedAtlas A := hA' ▸ D.chart_mem
  obtain ⟨B, g, hg, e, he, hchart⟩ := hD
  have hK : D.closed ⊆ e.source := by
    rw [← liftedChart_source he, ← hchart]
    exact fun _ hz => hz.1
  let L := e '' D.closed
  have hL : L ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hK hz)
  have hLc : IsClosed L :=
    ((P202.LocalOrientation.ball_closed_compact D).image_of_continuousOn
      (e.continuousOn.mono hK)).isClosed
  have hKL : ∀ z ∈ e.source, z ∈ D.closed ↔ e z ∈ L := by
    intro z hz
    refine ⟨fun hzK => mem_image_of_mem _ hzK, ?_⟩
    rintro ⟨w, hw, hwz⟩
    exact e.injOn (hK hw) hz hwz ▸ hw
  have hLB : L ⊆ B.closed := fun _ hy =>
    B.interior_subset_closed (he.2.1 ▸ hL hy)
  let i := sheetInjOn he
  obtain ⟨k, hk⟩ := liftSupportedClass hp e he.2.2 i D.closed hK L hLc hL hKL
    (P202.LocalOrientation.supportLinear ℤ hLB n g)
  refine ⟨k, fun z hz => ?_⟩
  let hzK := D.interior_subset_closed hz
  let w : e.source := ⟨z, hK hzK⟩
  obtain ⟨a, ha, hap⟩ := hk z hzK
  obtain ⟨a', ha', hap'⟩ := ho z B g hg e he w.property
  have hzSheet : z ∈ basicSheet B g := he.1 ▸ w.property
  obtain ⟨hzB, hzGen⟩ := hzSheet
  rw [P202.LocalOrientation.restrictPoint_supportLinear] at hap
  haveI := sheetProjection_isIso hp e he.2.2 i w
  have eq : a = a' := (asIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (sheetProjectionPair A e.source hp i w))).toLinearEquiv.injective (hap.trans (hzGen.symm.trans hap'.symm))
  exact ha.symm.trans (eq ▸ ha')

theorem orientation_conditional : Top03Specs.OrientedCoverManifold.orientation.{u} := by
  classical
  intro n M _ A hp A' hA'
  letI := A'.hausdorff
  let o : LocalChoice ℤ n (IntegralCover A) := fun z => (uniqueLocalGenerator hp z).exists.choose
  have ho (z : IntegralCover A) : AgreesAt hp z (o z) :=
    (uniqueLocalGenerator hp z).exists.choose_spec
  have hgen : ∀ z, IsGenerator ℤ (o z) := fun z => agreesAt_isGenerator hp z (ho z)
  have hor : IsOrientation ℤ A' o := by
    refine ⟨hgen, fun z => ?_⟩
    obtain ⟨D, hz, _⟩ := P202.LocalOrientation.coordinateBall_basis A' z isOpen_univ (mem_univ _)
    obtain ⟨k, hk⟩ := agreesAt_onBall hp A' hA' o ho D
    let ell := P202.LocalOrientation.ballPointEquiv P202.LocalOrientation.ballRestriction ℤ D hz
    have heq : ell k = o z := hk z hz
    have hkg : IsGenerator ℤ k :=
      (P202.LocalOrientation.generator_map_iff ℤ ell k).mp (heq ▸ hgen z)
    exact ⟨D, hz, k, hkg, hk⟩
  refine ⟨⟨o, hor⟩, ?_, ?_⟩
  · intro B g hg e he i z
    exact ho z.val B g hg e he z.property
  · intro o' ho'
    apply Subtype.ext
    funext z
    apply (uniqueLocalGenerator hp z).unique
    · intro B g hg e he hz
      exact ho' B g hg e he (sheetInjOn he) ⟨z, hz⟩
    · exact ho z

private def swapPair (A : Manifold n M) (hs : Continuous (sheetSwap A))
    (hi : Function.Injective (sheetSwap A)) (z : IntegralCover A) :
    localPair (IntegralCover A) z ⟶ localPair (IntegralCover A) (sheetSwap A z) :=
  pointPairMap ⟨sheetSwap A, hs⟩ z (fun _ he => hi he)

private def swapSheetPair (hs : Continuous (sheetSwap A))
    (hi : Function.Injective (sheetSwap A)) {U V : Set (IntegralCover A)}
    (hUV : MapsTo (sheetSwap A) U V) (z : U) :
    localPair U z ⟶ localPair V (⟨sheetSwap A z.val, hUV z.property⟩ : V) :=
  pointPairMap (⟨fun w : U => ⟨sheetSwap A w.val, hUV w.property⟩,
    (hs.comp continuous_subtype_val).subtype_mk _⟩ : C(U, V)) z
    (fun _ he => Subtype.ext (hi (congrArg (fun y : V => y.val) he)))

theorem reversesOrientation_conditional (h : Top03Specs.OrientationSignSystem.swapsSheets.{u}) :
    Top03Specs.OrientedCoverManifold.reversesOrientation.{u} := by
  intro n M _ A hp A' o ho
  obtain ⟨hs, hi, _⟩ := h A
  refine ⟨hs, hi.injective, fun z => ?_⟩
  obtain ⟨B, g, hg, e, he, hz⟩ := signedSheetAt hp z
  have hng : IsGenerator ℤ (-g) :=
    (Top03Specs.OrientationSignSystem.negGenerator ⟨g, hg⟩).property
  obtain ⟨e', he'⟩ := existsSignedSheet hp B (-g) hng
  have hUV : MapsTo (sheetSwap A) e.source e'.source := by
    intro w hw
    obtain ⟨hwB, hwg⟩ := (show w ∈ basicSheet B g from he.1 ▸ hw)
    rw [he'.1]
    exact ⟨hwB, by
      change -w.2.val = restrictPoint ℤ (B.interior_subset_closed hwB) n (-g)
      rw [map_neg, hwg]⟩
  let w : e.source := ⟨z, hz⟩
  let w' : e'.source := ⟨sheetSwap A z, hUV hz⟩
  let i := sheetInjOn he
  let i' := sheetInjOn he'
  obtain ⟨a, ha, hap⟩ := ho B g hg e he i w
  obtain ⟨a', ha', hap'⟩ := ho B (-g) hng e' he' i' w'
  let q := swapSheetPair hs hi.injective hUV w
  let s := swapPair A hs hi.injective z
  let p := sheetProjectionPair A e.source hp i w
  let p' := sheetProjectionPair A e'.source hp i' w'
  have hc : q ≫ p' = p := PairMap.ext _ _ rfl
  haveI := sheetProjection_isIso hp e' he'.2.2 i' w'
  have hneg : homologyMap n q a = -a' := by
    apply (asIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map p')).toLinearEquiv.injective
    change homologyMap n p' (homologyMap n q a) = homologyMap n p' (-a')
    change homologyMap n p a = z.2.val at hap
    change homologyMap n p' a' = -z.2.val at hap'
    calc
      homologyMap n p' (homologyMap n q a) = homologyMap n (q ≫ p') a :=
        (homologyMap_comp n q p' a).symm
      _ = homologyMap n p a := congrArg (fun f => homologyMap n f a) hc
      _ = z.2.val := hap
      _ = homologyMap n p' (-a') := by rw [map_neg, hap', neg_neg]
  let l := openLocalInclusion e.source w
  let l' := openLocalInclusion e'.source w'
  have square : l ≫ s = q ≫ l' := PairMap.ext _ _ rfl
  change homologyMap n s (o.val z) = -o.val (sheetSwap A z)
  change homologyMap n l a = o.val z at ha
  change homologyMap n l' a' = o.val (sheetSwap A z) at ha'
  rw [← ha, ← homologyMap_comp, square, homologyMap_comp, hneg, map_neg, ha']

end Top03.OrientedCoverManifold

universe v8_closure_2319fa13a51f0e32_u0
theorem _root_.«Top03».«OrientedCoverManifold».«compact» : _root_.«Top03Specs».«OrientedCoverManifold».«compact».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«compact_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«doubleCover».{v8_closure_2319fa13a51f0e32_u0})
theorem _root_.«Top03».«OrientedCoverManifold».«localComparison» : _root_.«Top03Specs».«OrientedCoverManifold».«localComparison».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«localComparison_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«doubleCover».{v8_closure_2319fa13a51f0e32_u0})
theorem _root_.«Top03».«OrientedCoverManifold».«manifold» : _root_.«Top03Specs».«OrientedCoverManifold».«manifold».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«manifold_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«doubleCover».{v8_closure_2319fa13a51f0e32_u0})
theorem _root_.«Top03».«OrientedCoverManifold».«orientation» : _root_.«Top03Specs».«OrientedCoverManifold».«orientation».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«orientation_conditional».{v8_closure_2319fa13a51f0e32_u0}
theorem _root_.«Top03».«OrientedCoverManifold».«projectionContinuous» : _root_.«Top03Specs».«OrientedCoverManifold».«projectionContinuous».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«projectionContinuous_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«doubleCover».{v8_closure_2319fa13a51f0e32_u0})
theorem _root_.«Top03».«OrientedCoverManifold».«reversesOrientation» : _root_.«Top03Specs».«OrientedCoverManifold».«reversesOrientation».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«reversesOrientation_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«swapsSheets».{v8_closure_2319fa13a51f0e32_u0})
theorem _root_.«Top03».«OrientedCoverManifold».«signedSheets» : _root_.«Top03Specs».«OrientedCoverManifold».«signedSheets».{v8_closure_2319fa13a51f0e32_u0} :=
  @_root_.«Top03».«OrientedCoverManifold».«signedSheets_conditional».{v8_closure_2319fa13a51f0e32_u0} (@_root_.«Top03».«OrientationSignSystem».«doubleCover».{v8_closure_2319fa13a51f0e32_u0})
