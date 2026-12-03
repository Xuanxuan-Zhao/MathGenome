import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Covers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DeckGroup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

noncomputable section

open Set Topology P202Specs.Topology P202.Cellular P202.Topology
open P202.Topology.MappingCylinder
open KTheoryFoundations.TopologyModelSpec (BasedMap PiSucc piSuccMap)
open scoped unitInterval ContinuousMap

universe u v w

namespace KTheoryFoundations.Topology

abbrev UniversalCover := @CoverSpec.UniversalCover
abbrev universalPoint := @CoverSpec.universalPoint
abbrev universalEndpoint := @CoverSpec.universalEndpoint
abbrev CoverPullback := @CoverSpec.CoverPullback
abbrev pullbackProjection := @CoverSpec.pullbackProjection
abbrev pullbackLift := @CoverSpec.pullbackLift
abbrev pullbackPoint := @CoverSpec.pullbackPoint
abbrev pullbackDeck := @CoverSpec.pullbackDeck
abbrev cylinderBottom := @CoverSpec.cylinderBottom
abbrev liftedCylinderPair := @CoverSpec.liftedCylinderPair

private theorem convexLocallyPathConnected {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} (hS : Convex ℝ S) :
    LocallyPathConnectedSpace S := by
  apply LocallyPathConnectedSpace.of_bases
    (fun x => IsInducing.subtypeVal.basis_nhds (Metric.nhds_basis_ball (x := x.val)))
  intro x r hr
  rw [IsInducing.subtypeVal.isPathConnected_iff]
  change IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' Metric.ball x.val r))
  rw [Subtype.image_preimage_val]
  apply (hS.inter (convex_ball x.val r)).isPathConnected
  exact ⟨x.val, x.property, Metric.mem_ball_self hr⟩

private def skeletonSubcomplex (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    Subcomplex X where
  cells m := { c | m < n }
  contains_closures m c hc := by
    rw [closureOpenCell m c]
    rintro x ⟨z, rfl⟩
    have hz := skeletonLT_mono (Nat.succ_le_of_lt hc) (characteristic_mem_skeletonLT m c z)
    obtain ⟨k, hk, d, hd⟩ := by simpa only [skeletonLT, mem_iUnion] using hz
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨d, hk⟩, hd⟩⟩

private theorem skeletonSubcomplex_carrier (X : Type u) [TopologicalSpace X]
    [CWStructure X] (n : ℕ) : (skeletonSubcomplex X n).carrier = skeletonLT X n := by
  ext x
  simp [skeletonSubcomplex, Subcomplex.carrier, skeletonLT]

private theorem openCell_open_in_skeleton {X : Type u} [TopologicalSpace X] [CWStructure X]
    (n : ℕ) (c : Cell X n) :
    IsOpen ((Subtype.val : skeletonLT X (n + 1) → X) ⁻¹' openCell X n c) := by
  classical
  rw [← (CWStructure.attachment_quotient (X := X) n).isOpen_preimage]
  apply isOpen_sum_iff.mpr
  constructor
  · convert isOpen_empty
    ext x
    exact ⟨fun hx => openCell_not_mem_skeletonLT hx x.property, False.elim⟩
  · rw [isOpen_sigma_iff]
    intro d
    by_cases h : c = d
    · subst d
      convert Metric.isOpen_ball.preimage (continuous_subtype_val : Continuous
        (Subtype.val : Disk n → EuclideanSpace ℝ (Fin n))) using 1
      ext z
      constructor
      · rintro ⟨q, hq⟩
        have hq' := (characteristic_interior_fiber q z hq).2
        exact (congrArg Subtype.val hq') ▸ q.2
      · intro hz
        exact ⟨⟨z.1, hz⟩, rfl⟩
    · convert isOpen_empty
      ext z
      exact ⟨fun ⟨q, hq⟩ => h (characteristic_interior_fiber q z hq).1, False.elim⟩

private theorem loopClass_eq_one {X : Type*} [TopologicalSpace X] {x : X}
    (a : Path x x) : loopClass a = 1 ↔ Path.Homotopic a (Path.refl x) := by
  rw [← (groupConvention X x).2.1]
  exact ⟨fun h => (classEquality X x x a _).mp (congrArg pathClass h),
    fun h => pathClass_injective ((classEquality X x x a _).mpr h)⟩

theorem cwCoveringConditions : CoverSpec.cwCoveringConditions.{v} := by
  intro X _ _
  constructor
  · let (n : ℕ) : LocallyPathConnectedSpace (Disk n) :=
      convexLocallyPathConnected (convex_closedBall _ _)
    exact (characteristicProjectionQuotient (X := X)).locallyPathConnectedSpace
  · -- Retract a neighborhood to the skeleton through x, then restrict to
    -- the inverse image of its open cell. Loops in that cell contract.
    intro x
    obtain ⟨n, c, hx⟩ : ∃ (n : ℕ) (c : Cell X n), x ∈ openCell X n c := by
      simpa only [mem_iUnion] using (show x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c by
        rw [CWStructure.cover]; exact mem_univ _)
    let A := skeletonSubcomplex X (n + 1)
    have hcell : openCell X n c ⊆ A.carrier := by
      rw [skeletonSubcomplex_carrier]
      exact fun z hz => mem_iUnion.mpr ⟨n, mem_iUnion.mpr
        ⟨Nat.lt_succ_self n, mem_iUnion.mpr ⟨c, hz⟩⟩⟩
    obtain ⟨W, hW, hAW, H, H0, H1, Hfixed⟩ := subcomplexNeighborhood A
    let r : C(W, A) :=
      ⟨fun z => ⟨(H (z, 1)).1, H1 z⟩, (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
    let V : Set A := Subtype.val ⁻¹' openCell X n c
    have hV : IsOpen V := by
      change IsOpen ((Subtype.val : A.carrier → X) ⁻¹' openCell X n c)
      have hA : A.carrier = skeletonLT X (n + 1) := skeletonSubcomplex_carrier X _
      rw [hA]
      exact openCell_open_in_skeleton n c
    let U : Set X := Subtype.val '' (r ⁻¹' V)
    let xW : W := ⟨x, hAW (hcell hx)⟩
    have hrx : (r xW).1 = x := congrArg Subtype.val (Hfixed xW 1 (hcell hx))
    refine ⟨U, hW.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage r.continuous),
      ⟨xW, (show (r xW).1 ∈ openCell X n c from hrx ▸ hx), rfl⟩, ?_⟩
    intro a ha
    apply (loopClass_eq_one a).mpr
    have haW (t : I) : a t ∈ W := by
      obtain ⟨z, _, hz⟩ := ha t
      exact hz ▸ z.property
    let aW (t : I) : W := ⟨a t, haW t⟩
    have caW : Continuous aW := a.continuous.subtype_mk _
    have hax {t : I} (ht : t = 0 ∨ t = 1) : aW t = xW := by
      rcases ht with rfl | rfl
      · exact Subtype.ext a.source
      · exact Subtype.ext a.target
    have haV (t : I) : (r (aW t)).1 ∈ openCell X n c := by
      obtain ⟨z, hz, he⟩ := ha t
      exact (Subtype.ext he : z = aW t) ▸ hz
    let aV : Path (⟨x, hx⟩ : openCell X n c) ⟨x, hx⟩ := {
      toFun t := ⟨(r (aW t)).1, haV t⟩
      continuous_toFun := (continuous_subtype_val.comp (r.continuous.comp caW)).subtype_mk _
      source' := Subtype.ext ((congrArg (fun z => (r z).1) (hax (.inl rfl))).trans hrx)
      target' := Subtype.ext ((congrArg (fun z => (r z).1) (hax (.inr rfl))).trans hrx) }
    let incl : C(openCell X n c, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let b := aV.map incl.continuous
    have h₁ : a.Homotopic b := by
      refine ⟨{
        toFun := fun q => (H (aW q.2, q.1)).1
        continuous_toFun := continuous_subtype_val.comp
          (H.continuous.comp ((caW.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun t => congrArg Subtype.val (H0 (aW t))
        map_one_left := fun _ => rfl
        prop' := ?_ }⟩
      intro s t ht
      have he := hax (show t = 0 ∨ t = 1 from ht)
      have he' := Hfixed xW s (hcell hx)
      exact (congrArg Subtype.val (by simpa only [he] using he')).trans
        (congrArg Subtype.val he).symm
    let : ContractibleSpace (OpenDisk n) :=
      (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
    let : ContractibleSpace (openCell X n c) :=
      (cellHomeomorph n c).symm.contractibleSpace
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic aV (Path.refl (⟨x, hx⟩ : openCell X n c))
    have h₂ : b.Homotopic (Path.refl x) := ⟨(F.map incl).cast rfl (by ext; rfl)⟩
    exact h₁.trans h₂

theorem universalCovering : CoverSpec.universalCovering.{v} := by
  intro Y _ _ _ y
  obtain ⟨hlocal, hsemi⟩ := cwCoveringConditions Y
  let : LocallyPathConnectedSpace Y := hlocal
  let : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  exact ⟨(CoveringClassification.universalCover.{v,v} Y hsemi y).1,
    (CoveringClassification.universalCover.{v,v} Y hsemi y).2.1⟩

theorem basedCoverLift : CoverSpec.basedCoverLift.{u,v,w} := by
  intro X Y E _ _ _ _ _ x y e f p hp
  exact coveringLiftCriterion E Y X e y x p hp f

private theorem simplyConnected_range_eq_bot {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] [SimplyConnectedSpace E] {e : E} {y : Y} (p : BasedMap e y) :
    p.induced.range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  simp [Subsingleton.elim a 1]

private theorem universalDeckAt {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace Y]
    (p : C(E, Y)) (hp : Covering p) (y : Y) (a b : Fiber p y) :
    ∃! d : deck p, deckFiber p y d a = b := by
  let : PathConnectedSpace Y := hp.1.pathConnectedSpace p.continuous
  have hbot : fiberSubgroup p y a = ⊥ :=
    simplyConnected_range_eq_bot (⟨p, a.property⟩ : BasedMap a.val y)
  obtain ⟨g, hg⟩ := monodromyTransitive E Y p hp y a b
  have hn : g ∈ Subgroup.normalizer (fiberSubgroup p y a : Set (Pi1 Y y)) := by
    rw [hbot, (Subgroup.normalizer_eq_top_iff).mpr inferInstance]
    exact Subgroup.mem_top _
  obtain ⟨d, hd⟩ := (P202.Topology.DeckGroup.exists_deck_iff p hp y a g).mpr hn
  refine ⟨d, hd.trans hg, fun k hk => ?_⟩
  exact P202.Topology.DeckGroup.determined E Y p hp a.val
    (congrArg Subtype.val (hk.trans (hd.trans hg).symm))

theorem universalDeck : CoverSpec.universalDeck.{v,w} := by
  intro Y E _ _ _ _ p hp y e
  let : PathConnectedSpace Y := hp.1.pathConnectedSpace p.continuous
  let N := Subgroup.normalizer (fiberSubgroup p y e : Set (Pi1 Y y))
  have hbot : fiberSubgroup p y e = ⊥ :=
    simplyConnected_range_eq_bot (⟨p, e.property⟩ : BasedMap e.val y)
  let i : Pi1 Y y →* N :=
    { toFun := fun g => ⟨g, by change g ∈ Subgroup.normalizer _; rw [hbot, (Subgroup.normalizer_eq_top_iff).mpr inferInstance]; exact Subgroup.mem_top _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let φ := (P202.Topology.DeckGroup.normalizerHom p hp y e).comp i
  have hφ (g : Pi1 Y y) : deckFiber p y (φ g) e = fiberAction p y e g :=
    P202.Topology.DeckGroup.normalizerDeck_point p hp y e (i g)
  have hsurj : Function.Surjective φ := by
    intro d
    obtain ⟨g, hg⟩ := monodromyTransitive E Y p hp y e (deckFiber p y d e)
    refine ⟨g, P202.Topology.DeckGroup.determined E Y p hp e.val ?_⟩
    exact congrArg Subtype.val ((hφ g).trans hg)
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_one φ).mpr
    intro g hg
    have hfix : fiberAction p y e g = e := by
      simpa only [hg, P202.Topology.DeckGroup.deckFiber_one] using (hφ g).symm
    have hm := (monodromyStabilizer E Y p hp y e g).mp hfix
    simpa [hbot] using hm
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ, universalDeckAt p hp⟩

section Pullback

variable {X : Type u} {Y : Type v} {E : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

private def pullbackChart (f : C(X, Y)) (p : C(E, Y)) {U : Set Y}
    {F : Type*} [TopologicalSpace F]
    (H : (p ⁻¹' U) ≃ₜ U × F) (hH : ∀ e, (H e).1.val = p e.val) :
    (pullbackProjection f p ⁻¹' (f ⁻¹' U)) ≃ₜ (f ⁻¹' U) × F := by
  let Xpart (z : pullbackProjection f p ⁻¹' (f ⁻¹' U)) : f ⁻¹' U := ⟨z.1.1.1, z.2⟩
  let Epart (z : pullbackProjection f p ⁻¹' (f ⁻¹' U)) : p ⁻¹' U :=
    ⟨z.1.1.2, by change p z.1.1.2 ∈ U; rw [z.1.2]; exact z.2⟩
  let invE (z : (f ⁻¹' U) × F) : p ⁻¹' U := H.symm (⟨f z.1.val, z.1.property⟩, z.2)
  have hinv (z : (f ⁻¹' U) × F) : p (invE z).val = f z.1.val := by
    rw [← hH, show H (invE z) = (⟨f z.1.val, z.1.property⟩, z.2) from H.apply_symm_apply _]
  refine {
    toFun := fun z => (Xpart z, (H (Epart z)).2)
    invFun := fun z => ⟨⟨(z.1.val, (invE z).val), hinv z⟩, z.1.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    have hpair : (⟨f (Xpart z).val, (Xpart z).property⟩, (H (Epart z)).2) =
        H (Epart z) :=
      Prod.ext (Subtype.ext ((hH (Epart z)).trans z.1.2).symm) rfl
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (H.symm (⟨f (Xpart z).val, _⟩, (H (Epart z)).2)).val = (Epart z).val
    rw [hpair, H.symm_apply_apply]
  · intro z
    refine Prod.ext (Subtype.ext rfl) ?_
    change (H (invE z)).2 = z.2
    exact congrArg Prod.snd (H.apply_symm_apply _)
  · exact ((pullbackProjection f p).continuous.comp continuous_subtype_val).subtype_mk _
      |>.prodMk (continuous_snd.comp (H.continuous.comp
        (((pullbackLift f p).continuous.comp continuous_subtype_val).subtype_mk _)))
  · have hc : Continuous invE := H.symm.continuous.comp
      (((f.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd)
    exact (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp hc)).subtype_mk _).subtype_mk _

theorem coverPullback : CoverSpec.coverPullback.{u,v,w} := by
  intro X Y E _ _ _ f p hp
  have hc := covering_to_library hp
  apply (coveringBridge (CoverPullback f p) X (pullbackProjection f p)).mpr
  constructor
  · intro x
    obtain ⟨hF, U, hx, hU, _, H, hH⟩ := hc (f x)
    let := hF
    have hev : IsEvenlyCovered (pullbackProjection f p) x (p ⁻¹' {f x}) :=
      ⟨hF, f ⁻¹' U, hx, hU.preimage f.continuous,
        (hU.preimage f.continuous).preimage (pullbackProjection f p).continuous,
        pullbackChart f p H hH, fun _ => rfl⟩
    exact hev.to_isEvenlyCovered_preimage
  · intro x
    obtain ⟨e, he⟩ := hp.1 (f x)
    exact ⟨⟨(x, e), he⟩, rfl⟩

private def pairPath {f : C(X, Y)} {p : C(E, Y)} {z z' : CoverPullback f p}
    (a : Path z.val.1 z'.val.1) (b : Path z.val.2 z'.val.2)
    (h : ∀ t, p (b t) = f (a t)) : Path z z' where
  toFun t := ⟨(a t, b t), h t⟩
  continuous_toFun := (a.continuous.prodMk b.continuous).subtype_mk _
  source' := Subtype.ext (Prod.ext a.source b.source)
  target' := Subtype.ext (Prod.ext a.target b.target)

theorem pullbackSubgroup : CoverSpec.pullbackSubgroup.{u,v,w} := by
  intro X Y E _ _ _ x y e f p hp
  let z := pullbackPoint f p
  let q : BasedMap z x := ⟨pullbackProjection f.map p.map, rfl⟩
  let r : BasedMap z e := ⟨pullbackLift f.map p.map, rfl⟩
  have hcomm : f.comp q = p.comp r :=
    pointedMap_ext (ContinuousMap.ext (fun a => a.2.symm))
  change q.induced.range = p.induced.range.comap f.induced
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨r.induced a, ?_⟩
    have h := congrArg PointedMap.induced hcomm.symm
    rw [induced_comp, induced_comp] at h
    exact DFunLike.congr_fun h a
  · intro hg
    obtain ⟨a, rfl⟩ := loopClass_surjective g
    let b : Path y y := (a.map f.map.continuous).cast f.point.symm f.point.symm
    have hb : loopClass b ∈ p.induced.range := by
      rw [← inducedFormula X Y x y f a]
      exact hg
    obtain ⟨L, ⟨hL, hL0⟩, _⟩ :=
      pathLifting E Y p.map hp b.toContinuousMap e (p.point.trans b.source.symm)
    have hL1 := (closedLiftCriterion E Y e y p hp b L hL hL0).mpr hb
    let aL : Path e e := ⟨L, hL0, hL1⟩
    let c : Path z z := pairPath a aL hL
    refine ⟨loopClass c, ?_⟩
    rw [inducedFormula _ _ z x q c]
    rfl

private theorem pathConnected_pullback {x : X} {y : Y} {e : E}
    [PathConnectedSpace X] [PathConnectedSpace E] (f : BasedMap x y) (p : BasedMap e y)
    (hp : Covering p.map) (hf : Function.Surjective f.induced) :
    PathConnectedSpace (CoverPullback f.map p.map) := by
  let z₀ := pullbackPoint f p
  have joinedFrom (z : CoverPullback f.map p.map) : Joined z₀ z := by
    -- Lift a path back to the base fiber. Surjectivity lifts a loop class
    -- that reaches its endpoint from the distinguished point of the fiber.
    let a := PathConnectedSpace.somePath z.val.1 x
    let F := f.map.comp a.toContinuousMap
    obtain ⟨L, ⟨hL, hL0⟩, _⟩ := pathLifting E Y p.map hp F z.val.2
      (z.property.trans (congrArg f.map a.source).symm)
    let z₁ : CoverPullback f.map p.map :=
      ⟨(x, L 1), (hL 1).trans (congrArg f.map a.target)⟩
    let A : Path z z₁ := pairPath a (⟨L, hL0, rfl⟩ : Path z.val.2 (L 1)) hL
    let b := PathConnectedSpace.somePath e (L 1)
    let B : Path y y := (b.map p.map.continuous).cast p.point.symm
      (z₁.property.trans f.point).symm
    obtain ⟨g, hg⟩ := hf (loopClass B)
    obtain ⟨c, rfl⟩ := loopClass_surjective g
    let C : Path y y := (c.map f.map.continuous).cast f.point.symm f.point.symm
    have hCB : C.Homotopic B := by
      apply (classEquality Y y y C B).mp
      exact congrArg (pathClass (x := y)) ((inducedFormula X Y x y f c).symm.trans hg)
    obtain ⟨M, ⟨hM, hM0⟩, _⟩ :=
      pathLifting E Y p.map hp C.toContinuousMap e (p.point.trans C.source.symm)
    have hM1 : M 1 = L 1 :=
      (homotopicLiftEndpoints E Y p.map hp y y C B hCB M b.toContinuousMap hM
        (fun _ => rfl) (hM0.trans b.source.symm)).trans b.target
    let D : Path z₀ z₁ := pairPath c (⟨M, hM0, hM1⟩ : Path e (L 1)) hM
    exact ⟨D.trans A.symm⟩
  exact ⟨⟨z₀⟩, fun a b => (joinedFrom a).symm.trans (joinedFrom b)⟩

private def fiberPullbackEquiv (f : C(X, Y)) (p : C(E, Y)) (x : X) :
    Fiber (pullbackProjection f p) x ≃ Fiber p (f x) where
  toFun a := ⟨a.val.val.2, a.val.property.trans (congrArg f a.property)⟩
  invFun b := ⟨⟨(x, b.val), b.property⟩, rfl⟩
  left_inv a := Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl))
  right_inv _ := rfl

private theorem fiberPullbackEquiv_deck (f : C(X, Y)) (p : C(E, Y)) (x : X)
    (d : deck p) (a : Fiber (pullbackProjection f p) x) :
    fiberPullbackEquiv f p x (deckFiber _ x (pullbackDeck f p d) a) =
      deckFiber p (f x) d (fiberPullbackEquiv f p x a) := rfl

theorem pullbackRegular : CoverSpec.pullbackRegular.{u,v,w} := by
  intro X Y E _ _ _ _ _ _ x y e f p hp hf
  let hpc := pathConnected_pullback f p hp hf
  let q := pullbackProjection f.map p.map
  have hq : Covering q := coverPullback f.map p.map hp
  have hact (z : X) (a b : Fiber q z) : ∃ d : deck p.map,
      deckFiber q z (pullbackDeck f.map p.map d) a = b := by
    let j := fiberPullbackEquiv f.map p.map z
    obtain ⟨d, hd, _⟩ := universalDeckAt p.map hp (f.map z) (j a) (j b)
    exact ⟨d, j.injective ((fiberPullbackEquiv_deck f.map p.map z d a).trans hd)⟩
  have hdet (a : CoverPullback f.map p.map) :=
    P202.Topology.DeckGroup.determined _ X q hq a
  let z₀ := pullbackPoint f p
  let a₀ : Fiber q x := ⟨z₀, rfl⟩
  refine ⟨hpc, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d d' hh
    apply P202.Topology.DeckGroup.determined E Y p.map hp e
    exact congrArg (fun k : deck q => (k.val z₀).val.2) hh
  · intro k
    obtain ⟨d, hd⟩ := hact x a₀ (deckFiber q x k a₀)
    exact ⟨d, hdet z₀ (congrArg Subtype.val hd)⟩
  · intro z a b
    obtain ⟨d, hd⟩ := hact z a b
    exact ⟨pullbackDeck f.map p.map d, hd, fun k hk =>
      hdet a.val (congrArg Subtype.val (hk.trans hd.symm))⟩
  · rw [pullbackSubgroup f p hp, simplyConnected_range_eq_bot p]
    rfl

theorem pullbackClassification : CoverSpec.pullbackClassification.{u,v,w} := by
  intro X Y E _ _ _ _ _ _ x y e f p hp hf
  obtain ⟨hlocal, hsemi⟩ := cwCoveringConditions X
  let : LocallyPathConnectedSpace X := hlocal
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace (CoverPullback f.map p.map) := pathConnected_pullback f p hp hf
  have hker : (⟨pullbackProjection f.map p.map, rfl⟩ :
      BasedMap (pullbackPoint f p) x).induced.range = f.induced.ker := by
    rw [pullbackSubgroup f p hp, simplyConnected_range_eq_bot p]
    rfl
  have h := CoveringClassification.canonicalRepresentative _ X hsemi (pullbackPoint f p) x
    (⟨pullbackProjection f.map p.map, rfl⟩ : BasedMap (pullbackPoint f p) x)
    (coverPullback f.map p.map hp)
  rwa [hker] at h

end Pullback

section Cylinder

variable {X : Type u} {Y : Type v} {E : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

private theorem retract_slideAt (f : C(X, Y)) (t : I) (z : Space f) :
    retract f (slideAt f t z) = retract f z := by
  induction z using Quot.ind with | _ z =>
  cases z with
  | inl z => change retract f (slideAt f t (cylinder f z)) = retract f (cylinder f z); simp
  | inr y => change retract f (slideAt f t (top f y)) = retract f (top f y); simp

private def pullbackCylinderEquiv (f : C(X, Y)) (p : C(E, Y)) :
    CoverPullback (retract f) p ≃ₕ E where
  toFun := pullbackLift (retract f) p
  invFun :=
    ⟨fun e => ⟨(top f (p e), e), (retract_top f (p e)).symm⟩,
      (((top f).continuous.comp p.continuous).prodMk continuous_id).subtype_mk _⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm {
      toFun := fun q => ⟨(slideAt f q.1 q.2.val.1, q.2.val.2),
        q.2.property.trans (retract_slideAt f q.1 q.2.val.1).symm⟩
      continuous_toFun := (((continuous_slide f).comp
        (continuous_fst.prodMk ((pullbackProjection (retract f) p).continuous.comp
          continuous_snd))).prodMk
          ((pullbackLift (retract f) p).continuous.comp continuous_snd)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (Prod.ext ((slide f).apply_zero z.val.1) rfl)
      map_one_left := fun z => Subtype.ext (Prod.ext
        (((slide f).apply_one z.val.1).trans (congrArg (top f) z.property.symm)) rfl) }⟩
  right_inv := by
    have h : ((pullbackLift (retract f) p).comp
        ⟨fun e => ⟨(top f (p e), e), (retract_top f (p e)).symm⟩,
          (((top f).continuous.comp p.continuous).prodMk continuous_id).subtype_mk _⟩) =
        ContinuousMap.id E := ContinuousMap.ext (fun _ => rfl)
    rw [h]

private theorem cylinderBottom_range (f : C(X, Y)) (p : C(E, Y)) :
    range (cylinderBottom f p) = (liftedCylinderPair f p).subspace := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val.1, rfl⟩
  · rintro ⟨x, hx⟩
    have he : p z.val.2 = f x := z.property.trans
      ((congrArg (retract f) hx.symm).trans (retract_bottom f x))
    exact ⟨⟨(x, z.val.2), he⟩, Subtype.ext (Prod.ext hx rfl)⟩

theorem liftedMappingCylinder : CoverSpec.liftedMappingCylinder.{u,v,w} := by
  intro X Y E _ _ _ _ _ _ _ _ x y e f p hp hf
  let hc := coverPullback (retract f.map) p.map hp
  have hs := (pullbackCylinderEquiv f.map p.map).simplyConnectedSpace
  have hbot : SimplyConnectedSpace (CoverPullback f.map p.map) := by
    obtain ⟨F, _, _⟩ := pullbackClassification f p hp hf.2
    have hker : f.induced.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr hf.1
    rw [hker] at F
    let : SimplyConnectedSpace (UniversalCover x) := (universalCovering X x).2
    exact F.toHomotopyEquiv.simplyConnectedSpace
  have hr := cylinderBottom_range f.map p.map
  refine ⟨hc, hs, hbot, ⟨?_, ?_⟩, hr, fun _ => rfl, fun _ _ => rfl⟩
  · apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact ((bottom_closedEmbedding f.map).isEmbedding.prodMap IsEmbedding.id).comp
      IsEmbedding.subtypeVal
  · rw [hr]
    exact (bottom_closedEmbedding f.map).isClosed_range.preimage
      (pullbackProjection _ _).continuous

end Cylinder

section Higher

private def intervalSegment (a b : I) : Path a b :=
  ⟨⟨Icc.convexComb a b, Icc.continuous_convexComb a b⟩,
    Icc.convexComb_zero _ _, Icc.convexComb_one _ _⟩

private def cubeSegment {N : Type*} (a b : N → I) : Path a b :=
  Path.pi (fun i => intervalSegment (a i) (b i))

private theorem cubeSegment_fixed {N : Type*} {a b : N → I} {i : N}
    (h : a i = b i) (t : I) : cubeSegment a b t i = a i := by
  change Icc.convexComb (a i) (b i) t = a i
  rw [← h, Icc.convexComb_eq]

private theorem cubeContractible (N : Type*) : ContractibleSpace (N → I) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨fun _ => 0, ⟨{
    toFun := fun q i => Icc.convexComb (q.2 i) 0 q.1
    continuous_toFun := ?_
    map_zero_left := fun a => funext fun i => Icc.convexComb_zero (a i) 0
    map_one_left := fun a => funext fun i => Icc.convexComb_one (a i) 0 }⟩⟩
  apply continuous_pi
  intro i
  change Continuous (fun q : I × (N → I) => Icc.convexComb (q.2 i) (0 : I) q.1)
  have hc : Continuous (fun q : I × (N → I) => (q.2 i, (0 : I), q.1)) :=
    ((continuous_apply i).comp continuous_snd).prodMk
      (continuous_const.prodMk continuous_fst)
  exact (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp hc

private theorem cubeBoundary_pathConnected (N : Type*) [Nontrivial N] :
    IsPathConnected (Cube.boundary N) := by
  classical
  let o : N → I := fun _ => 0
  obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
  refine ⟨o, ⟨i₀, .inl rfl⟩, ?_⟩
  intro a ha
  obtain ⟨i, h⟩ := ha
  -- Go along the i-face to a point with a second coordinate equal to zero,
  -- using that second face to connect back to the zero corner.
  obtain ⟨j, hj⟩ := exists_ne i
  let b : N → I := fun k => if k = i then a k else 0
  have hi : b i = a i := ite_eq_left rfl
  have hjo : o j = b j := (ite_eq_right hj).symm
  have h₁ : JoinedIn (Cube.boundary N) o b :=
    ⟨cubeSegment o b, fun t => ⟨j, .inl (cubeSegment_fixed hjo t)⟩⟩
  have h₂ : JoinedIn (Cube.boundary N) b a := by
    refine ⟨cubeSegment b a, fun t => ⟨i, ?_⟩⟩
    rw [cubeSegment_fixed hi t, hi]
    exact h
  exact h₁.trans h₂

theorem higherCovering : CoverSpec.higherCovering.{v,w} := by
  intro Y E _ _ y e p hp n
  let N := Fin (n + 2)
  let o : N → I := fun _ => 0
  have ho : o ∈ Cube.boundary N := ⟨0, .inl rfl⟩
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b h
    have hab : GenLoop.Homotopic (cubeMap p a) (cubeMap p b) := Quotient.exact h
    apply Quotient.sound
    have he : ∃ z ∈ Cube.boundary N, a.val z = b.val z :=
      ⟨o, ho, (GenLoop.boundary a o ho).trans (GenLoop.boundary b o ho).symm⟩
    exact (hp.homotopicRel_iff_comp he).mpr hab
  · intro b
    refine Quotient.inductionOn b ?_
    intro b
    let : ContractibleSpace (N → I) := cubeContractible N
    let : LocallyPathConnectedSpace I := convexLocallyPathConnected (convex_Icc (0 : ℝ) 1)
    obtain ⟨L, ⟨hLo, hpL⟩, _⟩ := hp.existsUnique_continuousMap_lifts b.val o e
      (p.point.trans (GenLoop.boundary b o ho).symm)
    have hL (z : N → I) (hz : z ∈ Cube.boundary N) : L z = e := by
      rw [← hLo]
      apply hp.constOn_of_comp (cubeBoundary_pathConnected N).isConnected.isPreconnected
        L.continuous.continuousOn _ hz ho
      intro x hx x' hx'
      exact (congrFun hpL x).trans ((GenLoop.boundary b x hx).trans
        ((GenLoop.boundary b x' hx').symm.trans (congrFun hpL x').symm))
    let a : CubeMap (n + 2) e := ⟨L, hL⟩
    refine ⟨Quotient.mk _ a, ?_⟩
    change Quotient.mk _ (cubeMap p a) = Quotient.mk _ b
    apply congrArg (Quotient.mk _)
    exact GenLoop.ext _ _ (congrFun hpL)

theorem higherDeckChange : CoverSpec.higherDeckChange.{v,w} := by
  intro Y E _ _ y e p d n
  ext z
  refine Quotient.inductionOn z ?_
  intro a
  apply congrArg (Quotient.mk _)
  exact GenLoop.ext _ _ (fun t => congrFun d.property (a t))

end Higher

end KTheoryFoundations.Topology
