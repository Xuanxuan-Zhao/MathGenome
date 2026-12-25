import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_Foundations
import Mathlib.Analysis.Convex.GaugeRescale
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubcomplexNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open P202.Cellular
open Topology (IsEmbedding IsQuotientMap)

universe u v r

namespace JointGeometry.SpaceCofibers

attribute [local instance] Specs.cells
local instance (X : BasedCW.{u}) : T2Space X.toBasedSpace := X.hausdorff

/-- The inclusion into a reduced mapping cone has the expected universal
property on pointed homotopy classes. -/
theorem mappingConeExact : Expected.mappingConeExact.{u} := by
  intro X Y f T a
  constructor
  · rintro ⟨H⟩
    let g : Y ⊕ (I × X) → T := Sum.elim a H
    have hglue : ∀ x y, coneRel f x y → g x = g y := by
      intro x y h
      cases h with
      | bottom x => exact H.apply_zero x
      | top x => exact (H.apply_one x).trans a.point_eq.symm
      | base t => exact (H.eq_snd t (mem_singleton _)).trans a.point_eq.symm
    let b : BasedMap (mappingCone f) T :=
      ⟨⟨Quot.lift g hglue, continuous_quot_lift _
        (continuous_sum_dom.mpr ⟨a.hom.continuous, H.continuous⟩)⟩, a.point_eq⟩
    exact ⟨b, ContinuousMap.HomotopicRel.refl _⟩
  · rintro ⟨b, hb⟩
    have hnull : ((b.comp (coneInclusion f)).comp f).hom.HomotopicRel
        (BasedMap.const X T).hom {X.point} := by
      refine ⟨{ toContinuousMap := b.hom.comp (coneCylinder f)
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro x
        change b (coneCylinder f (0, x)) = b (coneInclusion f (f x))
        rw [coneCylinder_zero]
      · intro x
        change b (coneCylinder f (1, x)) = T.point
        rw [coneCylinder_one, b.point_eq]
      · intro t x hx
        obtain rfl := mem_singleton_iff.mp hx
        change b (coneCylinder f (t, X.point)) = b (coneInclusion f (f X.point))
        rw [coneCylinder_point, f.point_eq, (coneInclusion f).point_eq]
    obtain ⟨H⟩ := hb.symm
    have hcomp : (a.comp f).hom.HomotopicRel
        ((b.comp (coneInclusion f)).comp f).hom {X.point} := by
      refine ⟨{ toContinuousMap := H.toContinuousMap.comp
                  (ContinuousMap.fst.prodMk (f.hom.comp ContinuousMap.snd))
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro x
        exact H.apply_zero (f x)
      · intro x
        exact H.apply_one (f x)
      · intro t x hx
        obtain rfl := mem_singleton_iff.mp hx
        exact H.eq_fst t (mem_singleton_iff.mpr f.point_eq)
    exact hcomp.trans hnull

theorem puppeNaturality : Expected.puppeNaturality.{u} := by
  intro X Y X' Y' f f' a b h
  refine ⟨rfl, ?_, ?_⟩
  · apply BasedMap.ext
    intro z
    induction z using Quot.ind with
    | mk z =>
      cases z with
      | inl x => exact ((suspMap a).point_eq).symm
      | inr p => rfl
  · apply BasedMap.ext
    intro z
    induction z using Quot.ind with
    | mk p =>
      change suspMk Y' p.1 (b (f p.2)) = suspMk Y' p.1 (f' (a p.2))
      rw [h]

theorem connectingNatural : Expected.connectingNatural.{u,r} := by
  intro R _ P Q f hP hQ k
  exact ((P202.ChainLES.naturality
    (P202Specs.CohomologyPairs.cochainSequenceMap R R f) hQ hP).2.2
      k (k + 1) (by simp)).symm

private abbrev mathCell (X : BasedCW.{u}) := Topology.RelCWComplex.cell (Set.univ : Set X.toBasedSpace)

private theorem diskChart_exists (n : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      e '' Metric.ball 0 1 = Metric.ball 0 1 ∧
      e '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      e '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
  let p := PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  let s := p '' Metric.ball 0 1
  have hs : Convex ℝ s := (convex_ball _ _).linear_image p.toLinearMap
  have hopen : IsOpen s := p.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hn : (interior s).Nonempty := by
    rw [hopen.interior_eq]
    exact ⟨p 0, mem_image_of_mem p (Metric.mem_ball_self zero_lt_one)⟩
  have hb : Bornology.IsBounded s := p.toContinuousLinearMap.lipschitzWith.isBounded_image Metric.isBounded_ball
  obtain ⟨h, ho, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs hn hb
  refine ⟨p.toHomeomorph.trans h, ?_, ?_, ?_⟩
  · rw [hopen.interior_eq] at ho
    change (fun x => h (p x)) '' _ = _
    rwa [← image_image]
  · rw [show closure s = p '' Metric.closedBall 0 1 by
      change closure (p.toHomeomorph '' Metric.ball 0 1) = _
      rw [← p.toHomeomorph.image_closure, closure_ball _ one_ne_zero]
      rfl] at hc
    change (fun x => h (p x)) '' _ = _
    rwa [← image_image]
  · rw [show frontier s = p '' Metric.sphere 0 1 by
      change frontier (p.toHomeomorph '' Metric.ball 0 1) = _
      rw [← p.toHomeomorph.image_frontier, frontier_ball _ one_ne_zero]
      rfl] at hf
    change (fun x => h (p x)) '' _ = _
    rwa [← image_image]

private def diskChart (n : ℕ) := (diskChart_exists n).choose

private lemma diskChart_ball (n : ℕ) :
    diskChart n '' Metric.ball 0 1 = Metric.ball 0 1 :=
  (diskChart_exists n).choose_spec.1

private lemma diskChart_closedBall (n : ℕ) :
    diskChart n '' Metric.closedBall 0 1 = Metric.closedBall 0 1 :=
  (diskChart_exists n).choose_spec.2.1

private lemma diskChart_sphere (n : ℕ) :
    diskChart n '' Metric.sphere 0 1 = Metric.sphere 0 1 :=
  (diskChart_exists n).choose_spec.2.2

@[instance_reducible] private def cellModel (X : BasedCW.{u}) : CellStructure X.toBasedSpace where
  Cell := mathCell X
  characteristic n c := ⟨fun x => Topology.CWComplex.map n c (diskChart n x), by
    apply continuousOn_univ.mp
    exact (Topology.CWComplex.continuousOn n c).comp
      ((diskChart n).continuous.comp continuous_subtype_val).continuousOn
      (fun x _ => diskChart_closedBall n ▸ mem_image_of_mem _ x.property)⟩

private lemma openCell_eq (X : BasedCW.{u}) (n : ℕ) (c : mathCell X n) :
    @P202.Cellular.openCell X.toBasedSpace _ (cellModel X) n c =
      Topology.CWComplex.openCell (C := (univ : Set X.toBasedSpace)) n c := by
  change range (fun x : OpenDisk n => Topology.CWComplex.map n c (diskChart n x)) =
    Topology.CWComplex.map n c '' Metric.ball 0 1
  rw [← diskChart_ball n, image_image, image_eq_range]

private lemma closedCell_eq (X : BasedCW.{u}) (n : ℕ) (c : mathCell X n) :
    @P202.Cellular.closedCell X.toBasedSpace _ (cellModel X) n c =
      Topology.CWComplex.closedCell (C := (univ : Set X.toBasedSpace)) n c := by
  change range (fun x : Disk n => Topology.CWComplex.map n c (diskChart n x)) =
    Topology.CWComplex.map n c '' Metric.closedBall 0 1
  rw [← diskChart_closedBall n, image_image, image_eq_range]


section Bridge

variable (X : BasedCW.{u})
local notation "U" => (univ : Set X.toBasedSpace)
local instance : CellStructure X.toBasedSpace := cellModel X

private lemma skeletonLT_eq (n : ℕ) :
    skeletonLT X.toBasedSpace n = (Topology.CWComplex.skeletonLT U n : Set X.toBasedSpace) := by
  ext x
  change _ ↔ x ∈ Topology.CWComplex.skeletonLT U n
  rw [Topology.CWComplex.mem_skeletonLT_iff]
  simp [skeletonLT, openCell_eq X]
  rfl

private lemma skeleton_eq (n : ℕ) :
    P202.Cellular.skeleton X.toBasedSpace (n : ℤ) = Specs.skeleton X n := by
  ext x
  change _ ↔ x ∈ Topology.CWComplex.skeleton U n
  rw [Topology.CWComplex.mem_skeleton_iff]
  simp [P202.Cellular.skeleton, openCell_eq X]
  rfl

private lemma cellEmbedding (n : ℕ) (c : mathCell X n) :
    IsEmbedding (interiorMap X.toBasedSpace n c) := by
  let p := Topology.CWComplex.map n c
  have hs : ∀ x : OpenDisk n, diskChart n x ∈ p.source := by
    intro x
    rw [Topology.CWComplex.source_eq]
    exact diskChart_ball n ▸ mem_image_of_mem _ x.property
  let e : OpenDisk n ≃ₜ p.source :=
    ((diskChart n).image (Metric.ball 0 1)).trans
      (Homeomorph.setCongr ((diskChart_ball n).trans (Topology.CWComplex.source_eq n c).symm))
  let q : p.source ≃ₜ p.target :=
    { toEquiv := p.toEquiv
      continuous_toFun := ((Topology.CWComplex.continuousOn n c).mono
        (by rw [Topology.CWComplex.source_eq]; exact Metric.ball_subset_closedBall)).domRestrict.subtype_mk _
      continuous_invFun := (Topology.CWComplex.continuousOn_symm n c).domRestrict.subtype_mk _ }
  exact (IsEmbedding.subtypeVal.comp q.isEmbedding).comp e.isEmbedding

private lemma attachBoundary (n : ℕ) (c : mathCell X n) :
    MapsTo (boundaryMap X.toBasedSpace n c) univ (skeletonLT X.toBasedSpace n) := by
  intro x _
  rw [skeletonLT_eq X]
  change _ ∈ Topology.CWComplex.skeletonLT U n
  rw [Topology.CWComplex.mem_skeletonLT_iff]
  obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell (C := U) n c
  have hx : boundaryMap X.toBasedSpace n c x ∈ Topology.CWComplex.cellFrontier (C := U) n c := by
    refine ⟨diskChart n x, ?_, rfl⟩
    exact diskChart_sphere n ▸ mem_image_of_mem _ x.property
  obtain ⟨m, hm, d, _, hd⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hx
  exact ⟨m, by exact_mod_cast hm, d, hd⟩

private lemma closureFinite (n : ℕ) (c : mathCell X n) :
    ∃ F : Finset (Σ m, Cell X.toBasedSpace m),
      closedCell X.toBasedSpace n c ⊆ ⋃ d ∈ F, openCell X.toBasedSpace d.1 d.2 := by
  classical
  obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell (C := U) n c
  let F : Finset (Σ m, Cell X.toBasedSpace m) :=
    insert ⟨n, c⟩ ((Finset.range n).sigma J)
  refine ⟨F, ?_⟩
  intro x hx
  rw [closedCell_eq X, ← Topology.CWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
  rcases hx with hb | ho
  · obtain ⟨m, hm, d, hd, hxd⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hb
    exact mem_iUnion₂.mpr ⟨⟨m,d⟩, Finset.mem_insert_of_mem
      (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm, hd⟩), (openCell_eq X m d).symm ▸ hxd⟩
  · exact mem_iUnion₂.mpr ⟨⟨n,c⟩, Finset.mem_insert_self _ _, (openCell_eq X n c).symm ▸ ho⟩

private lemma isClosed_inter_cell (B : Set X.toBasedSpace) (n : ℕ) (c : mathCell X n)
    (h : IsClosed (characteristic X.toBasedSpace n c ⁻¹' B)) :
    IsClosed (B ∩ Topology.CWComplex.closedCell (C := U) n c) := by
  rw [← closedCell_eq X, closedCell, ← image_preimage_eq_inter_range]
  exact (h.isCompact.image (characteristic X.toBasedSpace n c).continuous).isClosed

private lemma cellWeakTopology (B : Set X.toBasedSpace) :
    IsClosed B ↔ ∀ n c, IsClosed (characteristic X.toBasedSpace n c ⁻¹' B) := by
  refine ⟨fun h n c => h.preimage (characteristic X.toBasedSpace n c).continuous, ?_⟩
  intro h
  exact (Topology.CWComplex.closed U B (subset_univ _)).mpr
    (fun n c => isClosed_inter_cell X B n c (h n c))

private lemma attachmentQuotient (n : ℕ) :
    IsQuotientMap (attachmentProjection X.toBasedSpace (attachBoundary X) n) := by
  rw [Topology.isQuotientMap_iff_isClosed]
  constructor
  · intro ⟨x, hx⟩
    simp only [skeletonLT, mem_iUnion] at hx
    obtain ⟨m, hm, c, z, hz⟩ := hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | heq
    · have hx' : x ∈ skeletonLT X.toBasedSpace n := by
        simp only [skeletonLT, mem_iUnion]
        exact ⟨m, h, c, z, hz⟩
      exact ⟨Sum.inl ⟨x, hx'⟩, rfl⟩
    · subst m
      exact ⟨Sum.inr ⟨c, interiorInclusion n z⟩, Subtype.ext hz⟩
  · intro S
    constructor
    · intro h
      apply h.preimage
      apply continuous_sum_dom.mpr
      refine ⟨continuous_subtype_val.subtype_mk _, continuous_sigma_iff.mpr ?_⟩
      intro c
      exact (characteristic X.toBasedSpace n c).continuous.subtype_mk _
    · intro h
      let B : Set X.toBasedSpace := Subtype.val '' S
      have hS : B ⊆ skeletonLT X.toBasedSpace (n + 1) := by
        rintro _ ⟨z, _, rfl⟩
        exact z.property
      have hpre : Subtype.val ⁻¹' B = S := preimage_image_eq _ Subtype.val_injective
      rw [← hpre] at h ⊢
      have hold : IsClosed ((Subtype.val : skeletonLT X.toBasedSpace n → _) ⁻¹' B) :=
        h.preimage continuous_inl
      have hnew (c : mathCell X n) : IsClosed (characteristic X.toBasedSpace n c ⁻¹' B) :=
        h.preimage (continuous_inr.comp (continuous_sigmaMk (i := c)))
      have hB : IsClosed B := by
        apply Topology.CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
          (C := U) (subset_univ _)
        intro m _ c
        rcases lt_trichotomy m n with hmn | heq | hnm
        · right
          apply isClosed_inter_cell X B m c
          refine hold.preimage ((characteristic X.toBasedSpace m c).continuous.subtype_mk
            (fun z => ?_))
          have hz : characteristic X.toBasedSpace m c z ∈ closedCell X.toBasedSpace m c :=
            mem_range_self z
          rw [closedCell_eq X] at hz
          rw [skeletonLT_eq X]
          exact Topology.RelCWComplex.skeletonLT_mono (C := U) (by exact_mod_cast Nat.succ_le_of_lt hmn)
            (Topology.CWComplex.closedCell_subset_skeletonLT m c hz)
        · subst m
          exact Or.inr (isClosed_inter_cell X B n c (hnew c))
        · left
          rw [skeletonLT_eq X] at hS
          exact (Topology.CWComplex.disjoint_skeletonLT_openCell (C := U)
            (by exact_mod_cast Nat.succ_le_of_lt hnm)).mono_left hS
      exact hB.preimage continuous_subtype_val

/-- The same cells, with Euclidean characteristic disks, in the P202 model. -/
@[instance_reducible] def cwStructure : CWStructure X.toBasedSpace where
  toCellStructure := cellModel X
  hausdorff := X.hausdorff
  interior_embedding := cellEmbedding X
  disjoint_interiors := by
    change (univ : Set (Σ n, mathCell X n)).PairwiseDisjoint _
    intro i _ k _ hik
    change Disjoint (openCell X.toBasedSpace i.1 i.2) (openCell X.toBasedSpace k.1 k.2)
    rw [openCell_eq X, openCell_eq X]
    exact Topology.RelCWComplex.pairwiseDisjoint (C := U) (mem_univ i) (mem_univ k) hik
  cover := by
    change (⋃ (n : ℕ) (c : mathCell X n), openCell X.toBasedSpace n c) = _
    simp_rw [openCell_eq X]
    exact Topology.CWComplex.iUnion_openCell_eq_complex (C := U)
  boundary_lands := attachBoundary X
  closure_finite := closureFinite X
  weak_topology := cellWeakTopology X
  attachment_quotient := attachmentQuotient X

end Bridge

section BasedPairs

variable (X : BasedCW.{u})
local instance : CWStructure X.toBasedSpace := cwStructure X

def toP202Subcomplex (A : Specs.Subcomplex X) : P202.Cellular.Subcomplex X.toBasedSpace where
  cells := A.I
  contains_closures := by
    intro n c hc
    rw [openCell_eq X]
    simp_rw [openCell_eq X]
    rw [Topology.CWComplex.Subcomplex.union (E := A)]
    exact A.closed.closure_subset_iff.mpr (by
      intro x hx
      rw [← Topology.CWComplex.Subcomplex.union (E := A)]
      exact mem_iUnion₂.mpr ⟨n, ⟨c, hc⟩, hx⟩)

@[simp] theorem toP202Subcomplex_carrier (A : Specs.Subcomplex X) :
    (toP202Subcomplex X A).carrier = (A : Set X.toBasedSpace) := by
  simp only [P202.Cellular.Subcomplex.carrier, toP202Subcomplex, openCell_eq X,
    Topology.CWComplex.Subcomplex.union]

end BasedPairs

theorem cellularApproximation : Expected.cellularApproximation.{u,v} := by
  intro X Y A f hf hp hcell
  let := cwStructure X
  let := cwStructure Y
  let B := toP202Subcomplex X A.subcomplex
  have hB : B.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    toP202Subcomplex_carrier X _
  have h : P202.Cellular.IsCellularOn (⟨f, hf⟩ : C(X.toBasedSpace, Y.toBasedSpace)) B := by
    intro n
    rw [skeleton_eq X, skeleton_eq Y, hB]
    exact hcell n
  obtain ⟨g, hg, ⟨H⟩⟩ := P202.Topology.cellularApproximation B ⟨f, hf⟩ h
  have hpt : X.point ∈ B.carrier := hB.symm ▸ A.point_mem
  refine ⟨g, (H.fst_eq_snd hpt).symm.trans hp, ?_, hB ▸ ⟨H⟩⟩
  intro n x hx
  rw [← skeleton_eq Y]
  exact hg n (skeleton_eq X n ▸ hx.2)

theorem compactMapFiniteSkeleton : Expected.compactMapFiniteSkeleton.{u,v} := by
  intro D _ _ X f
  let := cwStructure X
  obtain ⟨A, hA, hf⟩ := P202.Topology.compactImageFiniteSupport f
  obtain ⟨m, hm⟩ := P202.Homology.CellularComparison.finiteSubcomplex_bounded X.toBasedSpace A hA
  refine ⟨m, ?_⟩
  intro x hx
  have h := hm (hf hx)
  rw [skeletonLT_eq X] at h
  rcases Topology.CWComplex.mem_skeletonLT_iff.mp h with ⟨d, hd, c, hc⟩
  exact Topology.CWComplex.mem_skeleton_iff.mpr ⟨d, le_of_lt hd, c, hc⟩


private def pushConeTime (s t : I) : I := Set.Icc.convexComb t 1 s

@[simp] private lemma pushConeTime_zero (t : I) : pushConeTime 0 t = t :=
  Set.Icc.convexComb_zero _ _

@[simp] private lemma pushConeTime_one (t : I) : pushConeTime 1 t = 1 :=
  Set.Icc.convexComb_one _ _

@[simp] private lemma pushConeTime_base (s : I) : pushConeTime s 0 = s :=
  Set.Icc.convexComb_zero_one _

@[simp] private lemma pushConeTime_tip (s : I) : pushConeTime s 1 = 1 :=
  Set.Icc.convexComb_eq _ _

private lemma continuous_pushConeTime : Continuous (fun p : I × I => pushConeTime p.1 p.2) := by
  unfold pushConeTime
  exact Set.Icc.continuous_convexComb_prod.comp
    (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))

theorem quotientHomotopyEquivalence : Expected.quotientHomotopyEquivalence.{u} := by
  intro X A
  let := cwStructure X
  let P := toP202Subcomplex X A.subcomplex
  let f := inclusion A
  let j := coneInclusion f
  let C := mappingCone f
  let q := collapseCone A
  let Q := quotient A
  have hP : P.carrier = (A.subcomplex : Set X.toBasedSpace) := toP202Subcomplex_carrier X _
  let a : C(P, subspace A) := ⟨fun x => ⟨x, hP ▸ x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let h : (j.hom.comp (P202Specs.Topology.HomotopyExtension.subcomplexInclusion P)).Homotopy
      (ContinuousMap.const P C.point) :=
    { toContinuousMap := (coneCylinder f).comp
        (ContinuousMap.fst.prodMk (a.comp ContinuousMap.snd))
      map_zero_left := fun x => coneCylinder_zero f (a x)
      map_one_left := fun x => coneCylinder_one f (a x) }
  obtain ⟨g, H, hH⟩ := P202.Topology.cwHomotopyExtension
    X.toBasedSpace C P j.hom (ContinuousMap.const P C.point) h
  have hcell (s : I) (x : subspace A) : H (s, x.val) = coneCylinder f (s, x) :=
    hH s ⟨x.val, hP.symm ▸ x.property⟩
  have hpointH (s : I) : H (s, X.point) = C.point :=
    (hcell s (subspace A).point).trans (coneCylinder_point f s)
  have hg (x : subspace A) : g x.val = C.point :=
    (H.apply_one x.val).symm.trans ((hcell 1 x).trans (coneCylinder_one f x))
  let b : BasedMap Q C :=
    ⟨⟨Quotient.lift g (by
      intro x y hxy
      rcases hxy with hxy | ⟨hx, hy⟩
      · exact congrArg g hxy
      · exact (hg ⟨x,hx⟩).trans (hg ⟨y,hy⟩).symm),
      continuous_quot_lift _ g.continuous⟩, hg ⟨X.point, A.point_mem⟩⟩
  refine ⟨b, ?_, ?_⟩
  · let hcone : C(I × (I × subspace A), C) := (coneCylinder f).comp
      ⟨fun p => (pushConeTime p.1 p.2.1, p.2.2),
        (continuous_pushConeTime.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)⟩
    let hsum : C((I × X.toBasedSpace) ⊕ (I × (I × subspace A)), C) :=
      ⟨Sum.elim H hcone, continuous_sum_dom.mpr ⟨H.continuous, hcone.continuous⟩⟩
    let hC := hsum.comp ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩
    let G := liftInterval hC (r := coneRel f) (by
      intro s x y hxy
      cases hxy with
      | bottom x =>
        change coneCylinder f (pushConeTime s 0, x) = H (s, x.val)
        rw [pushConeTime_base, hcell]
      | top x =>
        change coneCylinder f (pushConeTime s 1, x) = H (s, X.point)
        rw [pushConeTime_tip, coneCylinder_one, hpointH]
      | base t =>
        change coneCylinder f (pushConeTime s t, (subspace A).point) = H (s, X.point)
        rw [coneCylinder_point, hpointH])
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inl x => exact H.apply_zero x
        | inr p =>
          change coneCylinder f (pushConeTime 0 p.1, p.2) = coneCylinder f p
          rw [pushConeTime_zero]
    · intro z
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inl x => exact H.apply_one x
        | inr p =>
          change coneCylinder f (pushConeTime 1 p.1, p.2) = b Q.point
          rw [pushConeTime_one, coneCylinder_one, b.point_eq]
    · intro s x hx
      obtain rfl := mem_singleton_iff.mp hx
      change H (s, X.point) = C.point
      exact (hcell s ⟨X.point, A.point_mem⟩).trans (coneCylinder_point f s)
  · let G := liftInterval (q.hom.comp H.toContinuousMap)
      (r := (P202Specs.GoodPairQuotient.collapseSetoid (pair A)).r) (by
        intro s x y hxy
        rcases hxy with hxy | ⟨hx, hy⟩
        · exact congrArg (fun z => q (H (s, z))) hxy
        · change q (H (s, x)) = q (H (s, y))
          rw [hcell s ⟨x,hx⟩, hcell s ⟨y,hy⟩]
          rfl)
    apply ContinuousMap.HomotopicRel.symm
    exact ⟨{ toContinuousMap := G
             map_zero_left := by
               intro z
               refine Quotient.inductionOn z ?_
               intro x
               change X.toBasedSpace at x
               exact congrArg q (H.apply_zero x)
             map_one_left := by
               intro z
               refine Quotient.inductionOn z ?_
               intro x
               change X.toBasedSpace at x
               exact congrArg q (H.apply_one x)
             prop' := by
               intro s z hz
               obtain rfl := mem_singleton_iff.mp hz
               change q (H (s, X.point)) = Q.point
               rw [hcell s ⟨X.point, A.point_mem⟩]
               rfl }⟩


open P202Specs.GoodPairQuotient in
/-- The source subcomplex supplies the open collar and its strong retraction. -/
def goodPair {X : BasedCW.{u}} (A : BasedPair X) : Data.{u} := by
  let := cwStructure X
  let P := toP202Subcomplex X A.subcomplex
  have hP : P.carrier = (A.subcomplex : Set X.toBasedSpace) := toP202Subcomplex_carrier X _
  let ex := P202.Topology.subcomplexNeighborhood P
  let W := ex.choose
  have hw := ex.choose_spec
  let H := hw.2.2.choose
  have he := hw.2.2.choose_spec
  exact {
    pair := pair A
    nonempty := ⟨X.point, A.point_mem⟩
    closed := A.subcomplex.closed
    neighborhood := W
    open_neighborhood := hw.1
    subset_neighborhood := fun x hx => hw.2.1 (hP.symm ▸ hx : x ∈ P.carrier)
    deformation := H.comp ⟨Prod.swap, continuous_swap⟩
    at_zero := he.1
    at_one := fun x => show (H (x, 1)).val ∈ (A.subcomplex : Set X.toBasedSpace) from hP ▸ he.2.1 x
    fixes := fun t x hx => he.2.2 x t (hP.symm ▸ hx : x.val ∈ P.carrier) }

section Cohomology

open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.CohomologyPairs
open HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
private lemma ordinary_relative_degree_naturality (R : Type r) [CommRing R]
    {P Q : P202Specs.RelativeSingularChains.Pair.{u}} (f : P ⟶ Q) (n : ℕ) :
    (relativeMap (ordinaryFunctor R R) f).f (n : ℤ) ≫ (ordinaryDegreeIso R R Q n).hom =
      (ordinaryDegreeIso R R P n).hom ≫ (relativeMap (chainFunctor R R) f).f n := by
  apply (cancel_epi ((projection (ordinaryFunctor R R) P).f (n : ℤ))).mp
  have h₁ := congrArg (fun g => g.f (n : ℤ)) (projection_map (ordinaryFunctor R R) f)
  have h₂ := congrArg (fun g => g.f n) (projection_map (chainFunctor R R) f)
  simp only [HomologicalComplex.comp_f] at h₁ h₂
  rw [← Category.assoc, h₁, Category.assoc, P202.RelativeSingularChains.ordinary_degree,
    ← Category.assoc]
  erw [← Category.assoc (((ordinaryFunctor R R).map f.map).f (n : ℤ)),
    P202.Homology.CellularComparison.ordinaryMap_degree,
    Category.assoc, ← h₂]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun j => j ≫ (relativeMap (chainFunctor R R) f).f n)
      (P202.RelativeSingularChains.ordinary_degree R R P n).symm) |>.trans
        (Category.assoc _ _ _)

private lemma ordinary_relative_extension_naturality (R : Type r) [CommRing R]
    {P Q : P202Specs.RelativeSingularChains.Pair.{u}} (f : P ⟶ Q) :
    relativeMap (ordinaryFunctor R R) f ≫
      (P202.GoodPairQuotient.ordinaryRelativeExtensionIso R Q).hom =
    (P202.GoodPairQuotient.ordinaryRelativeExtensionIso R P).hom ≫
      extendMap (relativeMap (chainFunctor R R) f) (degreeEmbedding 0) := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc k =>
    exact ((nonnegative R R Q).isZero_extend_X (degreeEmbedding 0) _ (by
      intro m hm
      change (0 : ℤ) + m = Int.negSucc k at hm
      omega)).eq_of_tgt _ _
  | ofNat n =>
    have hn : (degreeEmbedding 0).f n = (n : ℤ) := by
      change (0 : ℤ) + n = n
      omega
    change (relativeMap (ordinaryFunctor R R) f).f (n : ℤ) ≫
        ((ordinaryDegreeIso R R Q n).hom ≫
          ((nonnegative R R Q).extendXIso (degreeEmbedding 0) hn).inv) =
      ((ordinaryDegreeIso R R P n).hom ≫
          ((nonnegative R R P).extendXIso (degreeEmbedding 0) hn).inv) ≫
        (extendMap (relativeMap (chainFunctor R R) f) (degreeEmbedding 0)).f (n : ℤ)
    rw [extendMap_f _ _ hn]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ordinary_relative_degree_naturality, Category.assoc]

private lemma ordinary_relative_projective (R : Type r) [CommRing R]
    (P : P202Specs.RelativeSingularChains.Pair.{u}) (n : ℕ) :
    Projective ((nonnegative R R P).X n) := by
  let := (P202.UniversalCoefficients.integer_free R).2 P n
  exact Projective.of_iso (ordinaryDegreeIso R R P n) inferInstance

private lemma homology_dual_iso_of_homotopyEquivalence (R : Type r) [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℤ} {f : K ⟶ L}
    (h : homotopyEquivalences _ _ f) (k : ℤ) :
    IsIso (homologyMap ((dualComplexFunctor R R (ComplexShape.down ℤ)).map f.op) k) := by
  obtain ⟨e, rfl⟩ := h
  let e' : HomotopyEquiv L.op K.op :=
    { hom := (opFunctor _ _).map e.hom.op, inv := (opFunctor _ _).map e.inv.op
      homotopyHomInvId := e.homotopyInvHomId.op
      homotopyInvHomId := e.homotopyHomInvId.op }
  let ed := (dualFunctor R R).mapHomotopyEquiv e'
  exact (quasiIsoAt_iff_isIso_homologyMap ed.hom k).mp ((quasiIso_iff ed.hom).mp ed.quasiIso_hom k)

open P202Specs.GoodPairQuotient in
private theorem goodPairQuotientCohomology (R : Type r) [CommRing R]
    (D : Data.{u}) (k : ℤ) :
    IsIso ((JointGeometry.Homology.Specs.relativeCohomologyFunctor R k).map
      (quotientPairMap D.pair).op) := by
  let f := P202Specs.GoodPairQuotient.quotientPairMap D.pair
  let f₀ := relativeMap (chainFunctor R R) f
  have : QuasiIso f₀ := by
    rw [quasiIso_iff]
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    exact P202.GoodPairQuotient.relative_quotient_isIso_conditional
      P202.Excision.isomorphism P202.Excision.naturality R D n
  have := ordinary_relative_projective R D.pair
  have := ordinary_relative_projective R (P202Specs.GoodPairQuotient.quotientPair D.pair)
  have h₀ := (ChainComplex.quasiIso_iff_of_projective f₀).mp ‹QuasiIso f₀›
  have hExt := (homotopyEquivalences_extendMap_iff f₀ (degreeEmbedding 0)).mpr h₀
  let eP := P202.GoodPairQuotient.ordinaryRelativeExtensionIso R D.pair
  let eQ := P202.GoodPairQuotient.ordinaryRelativeExtensionIso R
    (P202Specs.GoodPairQuotient.quotientPair D.pair)
  have he : relativeMap (ordinaryFunctor R R) f = eP.hom ≫ extendMap f₀ (degreeEmbedding 0) ≫ eQ.inv := by
    rw [← cancel_mono eQ.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ordinary_relative_extension_naturality R f
  have h : homotopyEquivalences _ _ (relativeMap (ordinaryFunctor R R) f) := by
    rw [he]
    exact (homotopyEquivalences _ _).comp_mem _ _
      (homotopyEquivalences.of_isIso _) ((homotopyEquivalences _ _).comp_mem _ _
        hExt (homotopyEquivalences.of_isIso _))
  exact homology_dual_iso_of_homotopyEquivalence R h k

theorem quotientCohomology : Expected.quotientCohomology.{u,r} := by
  intro R _ X A k
  exact goodPairQuotientCohomology R (goodPair A) k

end Cohomology

section ConeExactness

private def clamp (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

private lemma clamp_eq {x : ℝ} (hx : x ∈ I) : (clamp x : ℝ) = x := by
  simp [clamp, Set.projIcc, max_eq_right hx.1, min_eq_right hx.2]

private lemma continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

private lemma clamp_zero : clamp 0 = 0 := Subtype.ext (clamp_eq ⟨le_rfl, zero_le_one⟩)
private lemma clamp_one : clamp 1 = 1 := Subtype.ext (clamp_eq ⟨zero_le_one, le_rfl⟩)
private lemma clamp_coe (t : I) : clamp t = t := Subtype.ext (clamp_eq t.property)

private def coneHomotopyFamily {X Y T : BasedSpace.{u}} (f : BasedMap X Y)
    (a : BasedMap (mappingCone f) T) (B : C(I × Y, T))
    (h₀ : ∀ y, B (0,y) = a (coneInclusion f y))
    (hpoint : ∀ s, B (s,Y.point) = T.point) : C(I × mappingCone f, T) := by
  let L : I × I × X → T :=
    fun p => B (clamp ((p.1 : ℝ) - 2 * p.2.1), f p.2.2)
  let R : I × I × X → T :=
    fun p => a (coneCylinder f (clamp ((2 * (p.2.1 : ℝ) - p.1) / (2 - p.1)), p.2.2))
  let core : C(I × I × X, T) := ⟨fun p => if 2 * (p.2.1 : ℝ) ≤ p.1 then L p else R p, by
    apply continuous_if_le (by fun_prop) (by fun_prop)
    all_goals try apply Continuous.continuousOn
    · change Continuous fun p : I × I × X =>
        B (clamp ((p.1 : ℝ) - 2 * p.2.1), f p.2.2)
      exact B.continuous.comp ((continuous_clamp.comp (by fun_prop)).prodMk
        (f.hom.continuous.comp (by fun_prop)))
    · change Continuous fun p : I × I × X =>
        a (coneCylinder f (clamp ((2 * (p.2.1 : ℝ) - p.1) / (2 - p.1)), p.2.2))
      apply a.hom.continuous.comp
      apply (coneCylinder f).continuous.comp
      refine (continuous_clamp.comp (Continuous.div (by fun_prop) (by fun_prop) ?_)).prodMk
        (by fun_prop)
      intro p
      linarith [p.1.property.2]
    · intro p hp
      dsimp only [L,R]
      rw [show (p.1 : ℝ) - 2 * (p.2.1 : ℝ) = 0 by linarith,
        hp, sub_self, zero_div, clamp_zero, h₀, coneCylinder_zero]⟩
  let pieces : C((I × Y) ⊕ (I × I × X), T) :=
    ⟨Sum.elim B core, continuous_sum_dom.mpr ⟨B.continuous, core.continuous⟩⟩
  refine liftInterval (pieces.comp
    ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
    (r := coneRel f) ?_
  intro s x y hxy
  cases hxy with
  | bottom x =>
    change (if 2 * ((0 : I) : ℝ) ≤ s then L (s, 0, x) else R (s, 0, x)) = B (s, f x)
    rw [ite_eq_left (by simpa using s.property.1)]
    change B (clamp ((s : ℝ) - 2 * (0 : I).val), f x) = _
    change B (clamp ((s : ℝ) - 2 * 0), f x) = _
    rw [mul_zero, sub_zero, clamp_coe]
  | top x =>
    change (if 2 * ((1 : I) : ℝ) ≤ s then L (s, 1, x) else R (s, 1, x)) = B (s, Y.point)
    rw [ite_eq_right (by change ¬ 2 * 1 ≤ (s : ℝ); linarith [s.property.2])]
    change a (coneCylinder f (clamp ((2 * (1 : I).val - s) / (2 - s)), x)) = _
    have hne : (2 : ℝ) - s ≠ 0 := by linarith [s.property.2]
    change a (coneCylinder f (clamp ((2 * 1 - s) / (2 - s)), x)) = _
    rw [mul_one, div_self hne, clamp_one, coneCylinder_one, a.point_eq, hpoint]
  | base t =>
    change (if 2 * (t : ℝ) ≤ s then L (s, t, X.point) else R (s, t, X.point)) = _
    split
    · change B (_, f X.point) = B (s,Y.point)
      rw [f.point_eq, hpoint, hpoint]
    · change a (coneCylinder f (_, X.point)) = B (s,Y.point)
      rw [coneCylinder_point, a.point_eq, hpoint]

private lemma coneHomotopyFamily_inclusion {X Y T : BasedSpace.{u}} (f : BasedMap X Y)
    (a : BasedMap (mappingCone f) T) (B : C(I × Y, T)) (h₀ hpoint) (s : I) (y : Y) :
    coneHomotopyFamily f a B h₀ hpoint (s, coneInclusion f y) = B (s,y) := rfl

private lemma coneHomotopyFamily_zero {X Y T : BasedSpace.{u}} (f : BasedMap X Y)
    (a : BasedMap (mappingCone f) T) (B : C(I × Y, T)) (h₀ hpoint) (z : mappingCone f) :
    coneHomotopyFamily f a B h₀ hpoint (0,z) = a z := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl y => exact h₀ y
    | inr p =>
      change (if 2 * (p.1 : ℝ) ≤ ((0 : I) : ℝ) then
        B (clamp (((0 : I) : ℝ) - 2 * p.1), f p.2) else
        a (coneCylinder f (clamp ((2 * (p.1 : ℝ) - (0 : I).val) / (2 - (0 : I).val)), p.2))) =
          a (coneCylinder f p)
      split
      · rename_i ht
        have hp : p.1.val = 0 := by
          change 2 * (p.1 : ℝ) ≤ 0 at ht
          linarith [p.1.property.1]
        have hp' : p.1 = 0 := Subtype.ext hp
        change _ = a (coneCylinder f (p.1, p.2))
        rw [hp', show (0 : I).val - 2 * (0 : I).val = 0 by norm_num,
          clamp_zero, h₀, coneCylinder_zero]
      · rw [show (2 * (p.1 : ℝ) - (0 : I).val) / (2 - (0 : I).val) = (p.1 : ℝ) by
          simp [mul_comm], clamp_coe]

theorem mappingConeBoundaryExact : Expected.mappingConeBoundaryExact.{u} := by
  intro X Y f T a
  constructor
  · rintro ⟨H⟩
    let B := H.toContinuousMap
    have h₀ (y : Y) : B (0,y) = a (coneInclusion f y) := H.apply_zero y
    have hpoint (s : I) : B (s,Y.point) = T.point := H.eq_snd s (mem_singleton _)
    let G := coneHomotopyFamily f a B h₀ hpoint
    let b := suspDesc (G.comp ((ContinuousMap.const _ 1).prodMk (coneCylinder f))) (by
      rintro ⟨t,x⟩ (ht | ht | hx)
      · change G (1, coneCylinder f (t,x)) = _
        change t = 0 at ht
        rw [ht, coneCylinder_zero]
        exact H.apply_one (f x)
      · change G (1, coneCylinder f (t,x)) = _
        change t = 1 at ht
        rw [ht, coneCylinder_one]
        exact hpoint 1
      · change G (1, coneCylinder f (t,x)) = _
        change x = X.point at hx
        rw [hx, coneCylinder_point]
        exact hpoint 1)
    refine ⟨b, ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := G
      map_zero_left := coneHomotopyFamily_zero f a B h₀ hpoint
      map_one_left := ?_
      prop' := ?_ }⟩⟩
    · intro z
      induction z using Quot.ind with
      | mk z =>
        cases z with
        | inl y => exact (H.apply_one y).trans b.point_eq.symm
        | inr p => rfl
    · intro s z hz
      obtain rfl := mem_singleton_iff.mp hz
      exact (hpoint s).trans a.point_eq.symm
  · rintro ⟨b, ⟨H⟩⟩
    apply ContinuousMap.HomotopicRel.symm
    refine ⟨{ toContinuousMap := H.toContinuousMap.comp
                (ContinuousMap.fst.prodMk ((coneInclusion f).hom.comp ContinuousMap.snd))
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro y
      exact (H.apply_zero (coneInclusion f y)).trans b.point_eq
    · intro y
      exact H.apply_one (coneInclusion f y)
    · intro s y hy
      obtain rfl := mem_singleton_iff.mp hy
      exact (H.eq_fst s (mem_singleton _)).trans b.point_eq


theorem suspensionExact : Expected.suspensionExact.{u} := by
  intro X Y f T a
  constructor
  · rintro ⟨H⟩
    let b := suspDesc
      (H.toContinuousMap.comp (ContinuousMap.fst.prodMk ((coneInclusion f).hom.comp ContinuousMap.snd)))
      (by
        rintro ⟨t,y⟩ (ht | ht | hy)
        · change t = 0 at ht
          exact ht.symm ▸ (H.apply_zero (coneInclusion f y)).trans a.point_eq
        · change t = 1 at ht
          exact ht.symm ▸ H.apply_one (coneInclusion f y)
        · change y = Y.point at hy
          subst y
          exact H.eq_snd t (mem_singleton _))
    let p : I × (I × X) → I × mappingCone f := fun z =>
      (clamp (2 * (z.1 : ℝ)) * z.2.1,
        coneCylinder f (clamp (2 * (1 - (z.1 : ℝ))) * z.2.1, z.2.2))
    have hp : Continuous p := by
      dsimp only [p]
      exact ((continuous_clamp.comp (by fun_prop)).mul (by fun_prop)).prodMk
        ((coneCylinder f).continuous.comp
          (((continuous_clamp.comp (by fun_prop)).mul (by fun_prop)).prodMk (by fun_prop)))
    have hp0 : clamp (2 * ((0 : I) : ℝ)) = 0 := by
      change clamp (2 * 0) = 0
      simpa using clamp_zero
    have hp1 : clamp (2 * (1 - ((1 : I) : ℝ))) = 0 := by
      change clamp (2 * (1 - 1)) = 0
      simpa using clamp_zero
    have hclamp_top (s : ℝ) (hs : 1 ≤ s) : clamp s = 1 := Subtype.ext (by
      simp [clamp, Set.projIcc, min_eq_left hs])
    have hcollapse (s t : I) (x : X)
        (h : t = 0 ∨ t = 1 ∨ x = X.point) : H (p (s,t,x)) = T.point := by
      rcases h with rfl | rfl | rfl
      · change H (clamp (2 * (s : ℝ)) * 0,
          coneCylinder f (clamp (2 * (1 - (s : ℝ))) * 0, x)) = _
        rw [mul_zero, mul_zero, coneCylinder_zero]
        exact (H.apply_zero (coneInclusion f (f x))).trans a.point_eq
      · change H (clamp (2 * (s : ℝ)) * 1,
          coneCylinder f (clamp (2 * (1 - (s : ℝ))) * 1, x)) = _
        rw [mul_one, mul_one]
        rcases le_total (s : ℝ) (1 / 2) with hs | hs
        · rw [hclamp_top (2 * (1 - (s : ℝ))) (by linarith), coneCylinder_one]
          exact H.eq_snd _ (mem_singleton _)
        · rw [hclamp_top (2 * (s : ℝ)) (by linarith)]
          exact H.apply_one _
      · change H (_, coneCylinder f (_, X.point)) = _
        rw [coneCylinder_point]
        exact H.eq_snd _ (mem_singleton _)
    let G := liftInterval ⟨fun z => H (p z), H.continuous.comp hp⟩
      (r := collapseRel fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)
      (fun s ⟨t,x⟩ ⟨t',x'⟩ h => (hcollapse s t x h.1).trans (hcollapse s t' x' h.2).symm)
    refine ⟨b, ContinuousMap.HomotopicRel.symm ⟨{
      toContinuousMap := G
      map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩⟩
    · intro z
      induction z using Quot.ind with
      | mk p' =>
        change H (p (0,p')) = a (suspMk X p'.1 p'.2)
        change H (clamp (2 * ((0 : I) : ℝ)) * p'.1,
          coneCylinder f (clamp (2 * (1 - ((0 : I) : ℝ))) * p'.1, p'.2)) = _
        rw [hp0, zero_mul, hclamp_top (2 * (1 - ((0 : I) : ℝ))) (by change 1 ≤ 2 * (1 - 0); norm_num), one_mul]
        exact H.apply_zero _
    · intro z
      induction z using Quot.ind with
      | mk p' =>
        change H (clamp (2 * ((1 : I) : ℝ)) * p'.1,
          coneCylinder f (clamp (2 * (1 - ((1 : I) : ℝ))) * p'.1, p'.2)) = _
        rw [hclamp_top (2 * ((1 : I) : ℝ)) (by change 1 ≤ (2 : ℝ) * 1; norm_num), one_mul, hp1, zero_mul, coneCylinder_zero]
        rfl
    · intro s z hz
      obtain rfl := mem_singleton_iff.mp hz
      exact (hcollapse s 0 X.point (Or.inl rfl)).trans a.point_eq.symm
  · rintro ⟨b, ⟨H⟩⟩
    have hnull : ((b.comp (suspMap f)).comp (coneBoundary f)).hom.HomotopicRel
        (BasedMap.const (mappingCone f) T).hom {(mappingCone f).point} := by
      let yPart : C(I × Y, suspension Y) :=
        ⟨fun z => suspMk Y z.1 z.2, continuous_suspMk Y⟩
      let xPart : C(I × I × X, suspension Y) :=
        yPart.comp ⟨fun z => (pushConeTime z.1 z.2.1, f z.2.2),
          (continuous_pushConeTime.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
              (f.hom.continuous.comp (continuous_snd.comp continuous_snd))⟩
      let pieces : C((I × Y) ⊕ (I × I × X), suspension Y) :=
        ⟨Sum.elim yPart xPart, continuous_sum_dom.mpr ⟨yPart.continuous, xPart.continuous⟩⟩
      let G := liftInterval (pieces.comp
        ⟨Homeomorph.prodSumDistrib, Homeomorph.prodSumDistrib.continuous⟩)
        (r := coneRel f) (by
          intro s x y hxy
          cases hxy with
          | bottom x =>
            change suspMk Y (pushConeTime s 0) (f x) = suspMk Y s (f x)
            rw [pushConeTime_base]
          | top x =>
            change suspMk Y (pushConeTime s 1) (f x) = suspMk Y s Y.point
            rw [pushConeTime_tip, suspMk_eq_point (Or.inr (Or.inl rfl)),
              suspMk_eq_point (Or.inr (Or.inr rfl))]
          | base t =>
            change suspMk Y (pushConeTime s t) (f X.point) = suspMk Y s Y.point
            rw [f.point_eq, suspMk_eq_point (Or.inr (Or.inr rfl)),
              suspMk_eq_point (Or.inr (Or.inr rfl))])
      refine ⟨{ toContinuousMap := b.hom.comp G
                map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro z
        induction z using Quot.ind with
        | mk z =>
          cases z with
          | inl y =>
            change b (suspMk Y 0 y) = b ((suspMap f) (suspension X).point)
            rw [suspMk_eq_point (Or.inl rfl), (suspMap f).point_eq]
          | inr p =>
            change b (suspMk Y (pushConeTime 0 p.1) (f p.2)) = b (suspMk Y p.1 (f p.2))
            rw [pushConeTime_zero]
      · intro z
        induction z using Quot.ind with
        | mk z =>
          cases z with
          | inl y =>
            exact (congrArg b (suspMk_eq_point (Or.inr (Or.inl rfl)) : suspMk Y 1 y = _)).trans b.point_eq
          | inr p =>
            change b (suspMk Y (pushConeTime 1 p.1) (f p.2)) = T.point
            rw [pushConeTime_one, suspMk_eq_point (Or.inr (Or.inl rfl)), b.point_eq]
      · intro s z hz
        obtain rfl := mem_singleton_iff.mp hz
        change b (suspMk Y s Y.point) = b ((suspMap f) (suspension X).point)
        rw [suspMk_eq_point (Or.inr (Or.inr rfl)), (suspMap f).point_eq]
    have hh : ((b.comp (suspMap f)).comp (coneBoundary f)).hom.HomotopicRel
        (a.comp (coneBoundary f)).hom {(mappingCone f).point} := by
      refine ⟨{ toContinuousMap := H.toContinuousMap.comp
                  (ContinuousMap.fst.prodMk ((coneBoundary f).hom.comp ContinuousMap.snd))
                map_zero_left := fun x => H.apply_zero (coneBoundary f x)
                map_one_left := fun x => H.apply_one (coneBoundary f x)
                prop' := ?_ }⟩
      intro s x hx
      obtain rfl := mem_singleton_iff.mp hx
      exact H.eq_fst s (mem_singleton_iff.mpr (coneBoundary f).point_eq)
    exact hh.symm.trans hnull

end ConeExactness

section SkeletalCohomology

open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.CohomologyPairs P202Specs.CellularChains P202Specs.CellularComparison
open HomologicalComplex

private lemma epiToCycles {R : Type r} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (h : K.ExactAt n) :
    Epi (K.toCycles (n+1) n) := by
  rw [← (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (n+1) n from rfl)]
  exact h.epi_toCycles

private lemma cyclesSplitLow {R : Type r} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℤ)
    (hproj : ∀ n : ℕ, Projective (K.X (n : ℤ)))
    (hneg : IsZero (K.X (-1))) (m : ℕ)
    (hex : ∀ n : ℕ, n < m → K.ExactAt n) :
    ∃ b : K.X (m : ℤ) ⟶ K.cycles (m : ℤ), K.iCycles _ ≫ b = 𝟙 _ := by
  induction m with
  | zero =>
    have hd : K.d 0 (-1) = 0 := hneg.eq_of_tgt _ _
    let b := K.liftCycles' (𝟙 (K.X 0)) (-1) (by simp) (by simp [hd])
    exact ⟨b, (cancel_mono (K.iCycles 0)).mp (by simp [b])⟩
  | succ m ih =>
    obtain ⟨r, hr⟩ := ih (fun n hn => hex n (by omega))
    have := hproj m
    have : Projective (K.cycles (m : ℤ)) := (show Retract _ _ from ⟨_, r, hr⟩).projective
    have : Epi (K.toCycles ((m + 1 : ℕ) : ℤ) (m : ℤ)) :=
      epiToCycles K m (hex m (Nat.lt_succ_self m))
    let s := Projective.factorThru (𝟙 (K.cycles (m : ℤ))) (K.toCycles ((m+1 : ℕ) : ℤ) m)
    have hs : s ≫ K.toCycles ((m+1 : ℕ) : ℤ) m = 𝟙 _ := Projective.factorThru_comp _ _
    let p := 𝟙 (K.X ((m+1 : ℕ) : ℤ)) - K.toCycles ((m+1 : ℕ) : ℤ) m ≫ s
    have hp : p ≫ K.d ((m + 1 : ℕ) : ℤ) m = 0 := by
      dsimp only [p]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← toCycles_i K,
        ← Category.assoc s, hs, Category.id_comp, sub_self]
    let b := K.liftCycles' p (m : ℤ) (by simp) hp
    refine ⟨b, (cancel_mono (K.iCycles ((m+1 : ℕ) : ℤ))).mp ?_⟩
    have hz : K.iCycles ((m+1 : ℕ) : ℤ) ≫ K.toCycles ((m+1 : ℕ) : ℤ) m = 0 := by
      apply (cancel_mono (K.iCycles (m : ℤ))).mp
      simp
    rw [Category.id_comp, Category.assoc, liftCycles_i]
    dsimp only [p]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz, zero_comp, sub_zero]

private lemma dualExactLow {R : Type r} [CommRing R]
    (K : ChainComplex (ModuleCat.{max r u} R) ℤ)
    (hproj : ∀ n : ℕ, Projective (K.X (n : ℤ))) (hneg : IsZero (K.X (-1)))
    (m : ℕ) (hex : ∀ n : ℕ, n ≤ m → K.ExactAt (n : ℤ)) :
    (P202Specs.UniversalCoefficientsCohomology.dualChain R R K).ExactAt (m : ℤ) := by
  let D := P202Specs.UniversalCoefficientsCohomology.dualChain R R K
  let i : ℤ := m
  have hprev : (ComplexShape.up ℤ).prev i = i-1 :=
    (ComplexShape.up ℤ).prev_eq' (by change i - 1 + 1 = i; omega)
  have hnext : (ComplexShape.up ℤ).next i = i+1 :=
    (ComplexShape.up ℤ).next_eq' rfl
  apply (exactAt_iff' D (i-1) i (i+1) hprev hnext).mpr
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change K.X i →ₗ[R] R at x
  change x.comp (K.d (i+1) i).hom = 0 at hx
  let E : ULift.{u} R ≃ₗ[R] R := ULift.moduleEquiv
  let α : K.X i ⟶ ModuleCat.of R (ULift.{u} R) :=
    ModuleCat.ofHom (E.symm.toLinearMap.comp x)
  have hα : K.d (i+1) i ≫ α = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change E.symm (x (K.d (i+1) i y)) = 0
    have hx' : x (K.d (i+1) i y) = 0 := LinearMap.congr_fun hx y
    rw [hx', map_zero]
  have : Epi (K.toCycles (i+1) i) := epiToCycles K i (hex m (le_refl _))
  have ha : K.iCycles i ≫ α = 0 := by
    apply (cancel_epi (K.toCycles (i+1) i)).mp
    simpa using hα
  cases m with
  | zero =>
    let e := K.liftCycles' (𝟙 (K.X i)) (i-1) (by simp)
      (by exact hneg.eq_of_tgt _ _)
    have he : e ≫ K.iCycles i = 𝟙 _ := by simp [e]
    refine ⟨0, ?_⟩
    have hz := congrArg (e ≫ ·) ha
    rw [← Category.assoc, he, Category.id_comp, comp_zero] at hz
    rw [map_zero]
    change (0 : K.X i →ₗ[R] R) = x
    ext y
    have h := congrArg (fun g : K.X i ⟶ ModuleCat.of R (ULift.{u} R) => E (g y)) hz
    exact (by simpa [α] using h : x y = 0).symm
  | succ m =>
    obtain ⟨r, hr⟩ := cyclesSplitLow K hproj hneg m (fun n hn => hex n (by omega))
    have hm : (m : ℤ) = i-1 := by dsimp [i]; omega
    have : Projective (K.X (i-1)) := hm ▸ hproj m
    have r' : ∃ r' : K.X (i-1) ⟶ K.cycles (i-1), K.iCycles _ ≫ r' = 𝟙 _ :=
      hm ▸ ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := r'
    have : Projective (K.cycles (i-1)) := (show Retract _ _ from ⟨_, r', hr'⟩).projective
    have : Epi (K.toCycles i (i-1)) := by
      rw [← hm]
      exact epiToCycles K m (hex m (by omega))
    let t := K.toCycles i (i-1)
    let s := Projective.factorThru (𝟙 (K.cycles (i-1))) t
    have hs : s ≫ t = 𝟙 _ := Projective.factorThru_comp _ _
    let p := 𝟙 (K.X i) - t ≫ s
    have hp : p ≫ K.d i (i-1) = 0 := by
      rw [show K.d i (i-1) = t ≫ K.iCycles _ from (toCycles_i K _ _).symm]
      dsimp only [p]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← Category.assoc s,
        hs, Category.id_comp, sub_self]
    let b := K.liftCycles' p (i-1) (by simp) hp
    have hpα : p ≫ α = 0 := by
      have hb : b ≫ K.iCycles i = p := by simp [b]
      rw [← hb, Category.assoc, ha, comp_zero]
    have hα' : t ≫ s ≫ α = α := by
      rw [show p ≫ α = α - t ≫ s ≫ α by simp [p, Preadditive.sub_comp]]
        at hpα
      exact (sub_eq_zero.mp hpα).symm
    refine ⟨E.toLinearMap.comp (r' ≫ s ≫ α).hom, ?_⟩
    have he : K.d i (i-1) ≫ r' ≫ s ≫ α = α := by
      rw [← toCycles_i, Category.assoc, ← Category.assoc (K.iCycles _) r', hr', Category.id_comp]
      exact hα'
    change (E.toLinearMap.comp (r' ≫ s ≫ α).hom).comp (K.d i (i-1)).hom = x
    ext y
    have he' := congrArg (fun g : K.X i ⟶ ModuleCat.of R (ULift.{u} R) => E (g y)) he
    change E ((r' ≫ s ≫ α) (K.d i (i-1) y)) = x y
    simpa [α] using he' 

private lemma skeletalHomologyEpi {R : Type r} [CommRing R]
    (X : Type u) [TopologicalSpace X] [CWStructure X] (n m : ℕ) (h : n + 1 ≤ m) :
    Epi ((homologyFunctor R R (n : ℤ)).map (skeletonToSpace X m)) := by
  by_cases hm : n+2 ≤ m
  · have := P202.Homology.CellularComparison.skeletalStabilization X R R n m hm
    infer_instance
  have he : m = n+1 := by omega
  subst m
  let S := P202.Homology.CellularComparison.skeletalShortExact X R R (n+1)
  have hz := P202.Homology.cellularRelativeVanishing X R R (n+1) n (by omega)
  have hE : Epi (homologyMap (inclusion (ordinaryFunctor R R) (skeletalPair X (n+1))) (n : ℤ)) :=
    (S.homology_exact₂ (n : ℤ)).epi_f (hz.eq_zero_of_tgt _)
  have hh : (homologyFunctor R R (n : ℤ)).map
        (lowerMap X (n+1)) ≫
      (homologyFunctor R R (n : ℤ)).map (skeletonInclusion X (Nat.le_succ (n+1))) =
      homologyMap (inclusion (ordinaryFunctor R R) (skeletalPair X (n+1))) (n : ℤ) := by
    rw [← Functor.map_comp, P202.Homology.CellularComparison.lowerMap_step]
    rfl
  have : Epi ((homologyFunctor R R (n : ℤ)).map (skeletonInclusion X (Nat.le_succ (n+1)))) := by
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hE hh
  have := P202.Homology.CellularComparison.skeletalStabilization X R R n (n+1+1) (by omega)
  rw [← P202.Homology.CellularComparison.skeletonInclusion_toSpace
    X (Nat.le_succ (n+1)), Functor.map_comp]
  infer_instance

private lemma skeletalRelativeHomologyZero {R : Type r} [CommRing R]
    (X : Type u) [TopologicalSpace X] [CWStructure X] (n m : ℕ) (h : n+1 ≤ m) :
    IsZero (relativeHomology R R ⟨TopCat.of X, skeletonLT X m⟩ (n : ℤ)) := by
  let P : Pair.{u} := ⟨TopCat.of X, skeletonLT X m⟩
  let S := sequence (ordinaryFunctor R R) P
  let hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.RelativeSingularChains.ordinary_short_exact R R P)
  have : Epi (homologyMap S.f (n : ℤ)) := skeletalHomologyEpi X n m h
  have : Mono (homologyMap S.f ((n : ℤ)-1)) := by
    cases n with
    | zero => exact (P202.SingularChains.ordinary_negative_homology R R P.sub (-1)
        (by decide)).mono _
    | succ k =>
      have heq : ((((k+1 : ℕ) : ℤ) - 1)) = (k : ℤ) := by omega
      rw [heq]
      change Mono ((homologyFunctor R R (k : ℤ)).map (skeletonToSpace X m))
      have := P202.Homology.CellularComparison.skeletalStabilization X R R k m (by omega)
      infer_instance
  let hn : (ComplexShape.down ℤ).Rel (n : ℤ) ((n : ℤ)-1) := by simp
  exact (hS.homology_exact₃ _ _ hn).isZero_of_both_zeros
    ((cancel_epi (homologyMap S.f (n : ℤ))).mp (by
      rw [comp_zero, ← homologyMap_comp, S.zero, homologyMap_zero]))
    ((cancel_mono (homologyMap S.f ((n : ℤ)-1))).mp (by
      rw [zero_comp]
      exact hS.δ_comp _ _ hn))


private lemma reducedRelativeProjective (R : Type r) [CommRing R] (P : Pair.{u}) (k : ℤ) :
    Projective ((reduced R R P).X k) := by
  cases k with
  | negSucc n => exact ((P202.RelativeSingularChains.reduced_negative R R P _
      (by omega)).1).projective
  | ofNat n =>
    have := (P202.UniversalCoefficients.integer_free R).2 P n
    have hp : Projective ((ordinary R R P).X (n : ℤ)) := inferInstance
    exact Projective.of_iso ((HomologicalComplex.eval _ _ (n : ℤ)).mapIso
      (P202.GoodPairQuotient.relativeComparison R P).symm) hp

theorem reducedCochainSequence_shortExact (R : Type r) [CommRing R] (P : Pair.{u}) :
    (reducedPairSequence R P).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro k
  let S := (sequence (reducedFunctor R R) P).map (HomologicalComplex.eval _ _ k)
  have hS : S.ShortExact := P202.RelativeSingularChains.reduced_short_exact R R P k
  have : Projective S.X₃ := reducedRelativeProjective R P k
  let spl := hS.splittingOfProjective
  let D := ShortComplex.mk ((dualFunctor R R).map S.g.op) ((dualFunctor R R).map S.f.op)
    (by rw [← Functor.map_comp, ← op_comp, S.zero, op_zero, Functor.map_zero])
  have hD : D.ShortExact := P202.CohomologyPairs.dual_shortExact R R S hS ⟨spl.r, spl.f_r⟩
  exact hD

theorem reducedPairLongExact : Expected.reducedPairLongExact.{u,r} := by
  open P202Specs.ChainLES in
  intro R _
  let hs := fun P => (shortExact_iff_degreewise_shortExact _).mp
    (reducedCochainSequence_shortExact R P)
  refine ⟨hs, fun P k => (P202.ChainLES.exactness _ (hs P)).2 k (k+1) (by simp), ?_⟩
  intro P Q f k
  let K := reducedFunctor R R
  let F := dualComplexFunctor R R (ComplexShape.down ℤ)
  let ψ := sequenceMap K f
  let φ : reducedPairSequence R Q ⟶ reducedPairSequence R P :=
    ShortComplex.Hom.mk (F.map ψ.τ₃.op) (F.map ψ.τ₂.op) (F.map ψ.τ₁.op)
      (by
        change F.map ψ.τ₃.op ≫ F.map (sequence K P).g.op =
          F.map (sequence K Q).g.op ≫ F.map ψ.τ₂.op
        erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ.comm₂₃])
      (by
        change F.map ψ.τ₂.op ≫ F.map (sequence K P).f.op =
          F.map (sequence K Q).f.op ≫ F.map ψ.τ₁.op
        erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ.comm₁₂])
  exact ((P202.ChainLES.naturality φ (hs Q) (hs P)).2.2 k (k+1) (by simp)).symm


theorem skeletalCohomology : Expected.skeletalCohomology.{u,r} := by
  intro R _ X k n hkn
  let := cwStructure X
  have hm : skeletonLT X.toBasedSpace (n+1) = Specs.skeleton X n := by
    rw [← skeleton_eq X]
    unfold P202.Cellular.skeleton P202.Cellular.skeletonLT
    simp_rw [Int.ofNat_le, Nat.lt_succ_iff]
  change IsIso ((JointGeometry.Homology.Specs.reducedCohomologyFunctor R (k : ℤ)).map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Specs.skeleton X n, X.toBasedSpace))).op)
  rw [← hm]
  let P : Pair.{u} := ⟨X.space, skeletonLT X.toBasedSpace (n+1)⟩
  let K := reduced R R P
  have hK (j : ℕ) (hj : j ≤ k+1) : K.ExactAt (j : ℤ) :=
    (exactAt_iff_isZero_homology K (j : ℤ)).mpr
      ((HomologicalComplex.homologyMapIso (P202.GoodPairQuotient.relativeComparison R P)
        (j : ℤ)).isZero_iff.mpr (skeletalRelativeHomologyZero X.toBasedSpace j (n+1) (by omega)))
  have hproj (j : ℕ) : Projective (K.X (j : ℤ)) := reducedRelativeProjective R P _
  have hz : IsZero (K.X (-1)) := (P202.RelativeSingularChains.reduced_negative R R P _
    (by decide)).1
  let S := reducedPairSequence R P
  let hS := reducedCochainSequence_shortExact R P
  have hv (j : ℕ) (hj : j ≤ k+1) : IsZero (S.X₁.homology (j : ℤ)) := by
    change IsZero ((P202Specs.UniversalCoefficientsCohomology.dualChain R R K).homology _)
    exact (dualExactLow K hproj hz j (fun m hm => hK m (hm.trans hj))).isZero_homology
  have : Mono (homologyMap S.g (k : ℤ)) :=
    (hS.homology_exact₂ (k : ℤ)).mono_g ((hv k (by omega)).eq_zero_of_src _)
  have : Epi (homologyMap S.g (k : ℤ)) :=
    (hS.homology_exact₃ (k : ℤ) ((k+1 : ℕ) : ℤ) (by simp)).epi_f
      ((hv (k+1) le_rfl).eq_zero_of_tgt _)
  change IsIso (homologyMap S.g (k : ℤ))
  exact isIso_of_mono_of_epi _

end SkeletalCohomology

section QuotientComparison

open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.CohomologyPairs P202Specs.GoodPairQuotient
open HomologicalComplex

private def reverseDegrees : (ComplexShape.down ℤ).Embedding (ComplexShape.up ℤ) where
  f n := -n
  injective_f := neg_injective
  rel {i j} hij := by change -i + 1 = -j; change j + 1 = i at hij; omega

private instance : reverseDegrees.IsRelIff where
  rel' i j h := by change -i + 1 = -j at h; change j + 1 = i; omega

private theorem chainQuasiIsoOfProjective {R : Type r} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (hK : ∀ i : ℤ, i < -1 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i < -1 → IsZero (L.X i))
    [∀ i, Projective (K.X i)] [∀ i, Projective (L.X i)] [QuasiIso f] :
    homotopyEquivalences _ _ f := by
  have hSupport (M : ChainComplex (ModuleCat.{u} R) ℤ)
      (hM : ∀ i : ℤ, i < -1 → IsZero (M.X i)) :
      CochainComplex.IsStrictlyLE (M.extend reverseDegrees) 1 := by
    constructor
    intro j hj
    have h : 1 < j := by
      apply not_le.mp
      intro hj'
      apply hj (1-j).toNat
      change 1 - ((1-j).toNat : ℤ) = j
      omega
    let iso := M.extendXIso reverseDegrees (i := -j) (i' := j) (by
      change - -j = j
      omega)
    exact iso.isZero_iff.mpr (hM (-j) (by omega))
  have := hSupport K hK
  have := hSupport L hL
  let := CochainComplex.isKProjective_of_projective (K.extend reverseDegrees) 1
  let := CochainComplex.isKProjective_of_projective (L.extend reverseDegrees) 1
  exact (homotopyEquivalences_extendMap_iff f reverseDegrees).mp
    ((CochainComplex.IsKProjective.quasiIso_iff _).mp
      (show QuasiIso (extendMap f reverseDegrees) from inferInstance))

private lemma reducedSingularZero (R : Type r) [CommRing R] (X : TopCat.{u}) (j : ℤ)
    (hj : j < -1) : IsZero ((reducedComplex R R X).X j) := by
  apply (augmentedShifted R R X).isZero_extend_X (degreeEmbedding (-1))
  intro i hi
  change -1 + (i : ℤ) = j at hi
  omega

private lemma reducedSingularProjective (R : Type r) [CommRing R] (X : TopCat.{u}) (j : ℤ) :
    Projective ((reducedComplex R R X).X j) := by
  cases j with
  | ofNat n =>
    have := (P202.UniversalCoefficients.integer_free R).1 X n
    let e := reducedNonnegativeIso R R X n ≪≫ (ordinaryNonnegativeIso R R X n).symm
    exact Projective.of_iso e.symm inferInstance
  | negSucc n =>
    cases n with
    | zero =>
      exact Projective.of_iso (reducedAugmentationIso R R X).symm inferInstance
    | succ n => exact (reducedSingularZero R X _ (by omega)).projective

/-- The augmented singular cohomology of a contractible space vanishes,
including the degree-zero term. -/
theorem reducedCohomologyZeroOfContractible (R : Type r) [CommRing R]
    (X : TopCat.{u}) [ContractibleSpace X] (k : ℤ) :
    IsZero (JointGeometry.Homology.Specs.reducedHC R X k) := by
  have : Nonempty X := ⟨(id_nullhomotopic X).choose⟩
  let K := reducedComplex R R X
  have : QuasiIso (0 : K ⟶ K) := (quasiIso_iff _).mpr (fun j =>
    (quasiIsoAt_iff_isIso_homologyMap (0 : K ⟶ K) j).mpr
      ((P202.PrismHomotopy.contractible R R X j).isIso
        (P202.PrismHomotopy.contractible R R X j) _))
  have : ∀ j, Projective (K.X j) := reducedSingularProjective R X
  have hh := homology_dual_iso_of_homotopyEquivalence R
    (chainQuasiIsoOfProjective (0 : K ⟶ K)
      (reducedSingularZero R X) (reducedSingularZero R X)) k
  have : IsIso (0 : JointGeometry.Homology.Specs.reducedHC R X k ⟶
      JointGeometry.Homology.Specs.reducedHC R X k) := by
    change IsIso (0 : ((dualComplexFunctor R R (ComplexShape.down ℤ)).obj (op K)).homology k ⟶
      ((dualComplexFunctor R R (ComplexShape.down ℤ)).obj (op K)).homology k)
    simpa only [op_zero, Functor.map_zero, homologyMap_zero] using hh
  apply (IsZero.iff_id_eq_zero _).mpr
  exact (cancel_mono (0 : JointGeometry.Homology.Specs.reducedHC R X k ⟶
    JointGeometry.Homology.Specs.reducedHC R X k)).mp (by simp)

theorem contractiblePairConnecting : Expected.contractiblePairConnecting.{u,r} := by
  intro R _ P _ h k
  exact (shortExact_of_degreewise_shortExact _ h).isIso_δ k (k+1) (by simp)
    (reducedCohomologyZeroOfContractible R P.space k)
    (reducedCohomologyZeroOfContractible R P.space (k+1))

abbrev reducedPairCohomologyMap (R : Type r) [CommRing R] {P Q : Pair.{u}}
    (f : P ⟶ Q) (k : ℤ) :=
  Specs.Foundations.reducedPairCohomologyMap R f k

abbrev reducedPairProjection (R : Type r) [CommRing R] (P : Pair.{u}) (k : ℤ) :=
  Specs.Foundations.reducedPairProjection R P k

private lemma reducedPairProjectionIso (R : Type r) [CommRing R] (P : Pair.{u})
    (hc : ∀ k : ℤ, IsZero (reducedHomology R R P.sub k)) (k : ℤ) :
    IsIso (reducedPairProjection R P k) := by
  let f := projection (reducedFunctor R R) P
  have : QuasiIso f := (quasiIso_iff f).mpr
    (fun j => (quasiIsoAt_iff_isIso_homologyMap f j).mpr
      (P202.GoodPairQuotient.reduced_projection_isIso R P hc j))
  have : ∀ i, Projective (((reducedFunctor R R).obj P.space).X i) :=
    reducedSingularProjective R P.space
  have := reducedRelativeProjective R P
  exact homology_dual_iso_of_homotopyEquivalence R
    (chainQuasiIsoOfProjective f (reducedSingularZero R P.space)
      (fun i hi => (P202.RelativeSingularChains.reduced_negative R R P i (by omega)).1)) k

private lemma reducedQuotientPairMapIso (R : Type r) [CommRing R] (D : Data.{u}) (k : ℤ) :
    IsIso (reducedPairCohomologyMap R (quotientPairMap D.pair) k) := by
  let f := relativeMap (reducedFunctor R R) (quotientPairMap D.pair)
  have : QuasiIso f := (quasiIso_iff f).mpr (fun j => by
    apply (quasiIsoAt_iff_isIso_homologyMap f j).mpr
    cases j with
    | ofNat n =>
      exact P202.GoodPairQuotient.reduced_relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality R D n
    | negSucc n =>
      exact (P202.RelativeSingularChains.reduced_negative R R D.pair _ (by omega)).2.isIso
        (P202.RelativeSingularChains.reduced_negative R R (quotientPair D.pair) _ (by omega)).2 _)
  have := reducedRelativeProjective R D.pair
  have := reducedRelativeProjective R (quotientPair D.pair)
  exact homology_dual_iso_of_homotopyEquivalence R
    (chainQuasiIsoOfProjective f
      (fun i hi => (P202.RelativeSingularChains.reduced_negative R R D.pair i (by omega)).1)
      (fun i hi => (P202.RelativeSingularChains.reduced_negative R R
        (quotientPair D.pair) i (by omega)).1)) k

/-- Cohomology of the actual reduced quotient, with the map specified by
pullback on relative chains and the projection at the collapsed point. -/
def reducedQuotientComparison (R : Type r) [CommRing R] (D : Data.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHC R (quotientSpace D.pair) k ≅
      JointGeometry.Homology.Specs.reducedHCR R D.pair k :=
  letI := reducedPairProjectionIso R (quotientPair D.pair)
    (P202.GoodPairQuotient.quotient_subspace_reduced_isZero R D.pair D.nonempty) k
  letI := reducedQuotientPairMapIso R D k
  (asIso (reducedPairProjection R (quotientPair D.pair) k)).symm ≪≫
    asIso (reducedPairCohomologyMap R (quotientPairMap D.pair) k)

/-- The quotient comparison factors the canonical relative pullback through
the projection away from the collapsed subspace. -/
theorem reducedQuotientComparison_projection (R : Type r) [CommRing R]
    (D : Data.{u}) (k : ℤ) :
    reducedPairProjection R (quotientPair D.pair) k ≫ (reducedQuotientComparison R D k).hom =
      reducedPairCohomologyMap R (quotientPairMap D.pair) k := by
  let P := quotientPair D.pair
  let := reducedPairProjectionIso R P
    (P202.GoodPairQuotient.quotient_subspace_reduced_isZero R D.pair D.nonempty) k
  change reducedPairProjection R P k ≫ inv (reducedPairProjection R P k) ≫
    reducedPairCohomologyMap R (quotientPairMap D.pair) k =
      reducedPairCohomologyMap R (quotientPairMap D.pair) k
  rw [IsIso.hom_inv_id_assoc]

theorem reducedQuotientIdentification : Expected.reducedQuotientIdentification.{u,r} := by
  intro R _ X A k
  exact ⟨reducedQuotientComparison R (goodPair A) k,
    reducedQuotientComparison_projection R (goodPair A) k⟩

end QuotientComparison

/-- A based space with a P202 CW structure whose basepoint is a vertex. -/
structure PointedCellularSpace extends BasedSpace.{u} where
  cellular : CWStructure toBasedSpace
  vertex : letI := cellular; point ∈ P202.Cellular.skeleton toBasedSpace 0

private theorem basedCW_vertex (X : BasedCW.{u}) :
    letI := cwStructure X
    X.point ∈ P202.Cellular.skeleton X.toBasedSpace 0 := by
  let := cwStructure X
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, skeleton_eq X]
  obtain ⟨c, hc⟩ := X.pointCell
  exact Topology.CWComplex.mem_skeleton_iff.mpr ⟨0, le_refl _, c, hc⟩

/-- Use the original cells and topology of the accepted based CW space. -/
def basedCellular (X : BasedCW.{u}) : PointedCellularSpace.{u} :=
  ⟨X.toBasedSpace, cwStructure X, basedCW_vertex X⟩

open KTheoryFoundations.RelativeObstructionStages in
def subcomplexCellular {X : BasedCW.{u}} (A : BasedPair X) : PointedCellularSpace.{u} := by
  let := cwStructure X
  let P := toP202Subcomplex X A.subcomplex
  have hP : P.carrier = (A.subcomplex : Set X.toBasedSpace) :=
    toP202Subcomplex_carrier X _
  have hX := basedCW_vertex X
  let x : P := ⟨X.point, hP.symm ▸ A.point_mem⟩
  have hPt : letI := subcomplexCWStructure P
      x ∈ P202.Cellular.skeleton P 0 := by
    let := subcomplexCWStructure P
    obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp x.property
    have hconst : n = 0 := by
      obtain ⟨m, hm, d, hd⟩ := by
        simpa only [P202.Cellular.skeleton, mem_iUnion] using hX
      have hEq : (⟨n,c.val⟩ : Σ j, Cell X.toBasedSpace j) = ⟨m,d⟩ :=
        P202.Topology.CellularApproximation.cellIndex_unique hc hd
      have hn := congrArg Sigma.fst hEq
      change n = m at hn
      omega
    subst n
    refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide, mem_iUnion.mpr ⟨c, ?_⟩⟩⟩
    obtain ⟨y, hy⟩ := hc
    exact ⟨y, Subtype.ext hy⟩
  have transport (S : Set X.toBasedSpace) (hS : P.carrier = S) (hpt : X.point ∈ S) :
      ∃ C : CWStructure S, letI := C; (⟨X.point, hpt⟩ : S) ∈ P202.Cellular.skeleton S 0 := by
    subst S
    exact ⟨subcomplexCWStructure P, hPt⟩
  let cert := transport _ hP A.point_mem
  exact ⟨subspace A, cert.choose, cert.choose_spec⟩

section SuspensionCylinder

open P202Specs.GoodPairQuotient

private def cylinderEnds (X : BasedSpace.{u}) : Set (I × X) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point}

private def upperEnd (X : BasedSpace.{u}) : Set (I × X) :=
  {z | z.1 = 1 ∨ z.2 = X.point}

private lemma upperEnd_subset (X : BasedSpace.{u}) : upperEnd X ⊆ cylinderEnds X :=
  fun _ h => Or.inr h

private def cylinderPair (X : BasedSpace.{u}) : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (I × X), cylinderEnds X⟩

private lemma suspensionCellSubcomplex (X : PointedCellularSpace.{u}) :
    letI := X.cellular
    letI := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X.toBasedSpace
    ∃ A : P202.Cellular.Subcomplex (I × X.toBasedSpace),
      A.carrier = cylinderEnds X.toBasedSpace := by
  let := X.cellular
  let := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X.toBasedSpace
  have hpoint : X.point ∈ P202.Cellular.skeleton X.toBasedSpace 0 := X.vertex
  obtain ⟨A, hA⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex X.point hpoint
  obtain ⟨L, hL⟩ := P202.Topology.CellularApproximation.Cylinder.cylinderCW_relativeSubcomplex
    X.toBasedSpace A
  exact ⟨L, by rw [hL, P202.Cellular.cylinderRelativeSet, hA]; rfl⟩

private def cylinderGoodPair (X : PointedCellularSpace.{u}) : Data.{u} := by
  let := X.cellular
  let := P202.Topology.CellularApproximation.Cylinder.cylinderCWStructure X.toBasedSpace
  let A := (suspensionCellSubcomplex X).choose
  have hA := (suspensionCellSubcomplex X).choose_spec
  let W := (P202.Topology.subcomplexNeighborhood A).choose
  have hW := (P202.Topology.subcomplexNeighborhood A).choose_spec
  let H := hW.2.2.choose
  have hH := hW.2.2.choose_spec
  exact {
    pair := cylinderPair X.toBasedSpace
    nonempty := ⟨(0, X.point), Or.inl rfl⟩
    closed := show IsClosed (cylinderEnds X.toBasedSpace) from
      hA ▸ P202.Topology.subcomplexClosed A
    neighborhood := W
    open_neighborhood := hW.1
    subset_neighborhood := show cylinderEnds X.toBasedSpace ⊆ W from hA ▸ hW.2.1
    deformation := H.comp ⟨Prod.swap, continuous_swap⟩
    at_zero := hH.1
    at_one := fun x => show (H (x,1)).val ∈ cylinderEnds X.toBasedSpace from hA ▸ hH.2.1 x
    fixes := fun t x hx => hH.2.2 x t (hA.symm ▸ hx : x.val ∈ A.carrier) }

private def cylinderQuotientHomeomorph (X : BasedSpace.{u}) :
    quotientSpace (cylinderPair X) ≃ₜ suspension X where
  toFun := Quotient.lift (fun p : I × X => suspMk X p.1 p.2) (by
    intro a b h
    rcases h with h | ⟨ha,hb⟩
    · rw [h]
    · exact (suspMk_eq_point ha).trans (suspMk_eq_point hb).symm)
  invFun := Quot.lift (quotientProjection (cylinderPair X)) (by
    intro a b h
    exact Quotient.sound (Or.inr h))
  left_inv := by
    intro p
    induction p using Quotient.inductionOn
    rfl
  right_inv := by
    intro p
    induction p using Quot.ind
    rfl
  continuous_toFun := continuous_quot_lift _ (continuous_suspMk X)
  continuous_invFun := continuous_quot_lift _ (quotientProjection (cylinderPair X)).hom.continuous

/-- The reduced group of the adopted suspension is the reduced relative
group of its cylinder with both end faces and the basepoint line. -/
def suspensionCylinderComparison (R : Type r) [CommRing R] (X : PointedCellularSpace.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHC R (suspension X.toBasedSpace).space k ≅
      JointGeometry.Homology.Specs.reducedHCR R (cylinderPair X.toBasedSpace) k :=
  (JointGeometry.Homology.Specs.reducedCohomologyFunctor R k).mapIso
    (TopCat.isoOfHomeo (cylinderQuotientHomeomorph X.toBasedSpace)).op ≪≫
      reducedQuotientComparison R (cylinderGoodPair X) k


open P202Specs.RelativeFundamentalClass
open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.CohomologyPairs
open HomologicalComplex

private abbrev edgePair (X : BasedSpace.{u}) : Pair.{u} :=
  Triple.subspacePair (upperEnd X) (cylinderEnds X)

private abbrev upperPair (X : BasedSpace.{u}) : Pair.{u} :=
  boundaryPair (I × X) (upperEnd X)

private lemma continuousOn_closedCover {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    {s t : Set Z} (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = univ)
    {f : Z → T} (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : Continuous f :=
  continuousOn_univ.mp (hst ▸ hfs.union_of_isClosed hft hs ht)

private lemma upperEnd_closed (X : PointedCellularSpace.{u}) : IsClosed (upperEnd X.toBasedSpace) := by
  let := X.cellular
  exact (isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const)

private def upperGoodPair (X : PointedCellularSpace.{u}) : Data.{u} := by
  classical
  let := X.cellular
  let Y := X.toBasedSpace
  have hpoint : X.point ∈ P202.Cellular.skeleton X.toBasedSpace 0 := X.vertex
  let ex := P202.Topology.CellularApproximation.exists_vertexSubcomplex X.point hpoint
  let A := ex.choose
  have hA := ex.choose_spec
  let nhood := P202.Topology.subcomplexNeighborhood A
  let N := nhood.choose
  have hN := nhood.choose_spec
  let H := hN.2.2.choose
  have hH := hN.2.2.choose_spec
  let E := edgePair Y
  letI : TopologicalSpace E.space := E.space.str
  let U : Set E.space := {z | z.val.1 ≠ 0 ∨ z.val.2 ∈ N}
  letI : TopologicalSpace U := TopologicalSpace.induced (Subtype.val : U → E.space) E.space.str
  have hU : IsOpen U := (isClosed_eq (continuous_fst.comp continuous_subtype_val)
    continuous_const).isOpen_compl.union
      (hN.1.preimage (continuous_snd.comp continuous_subtype_val))
  have pointN : X.point ∈ N := hN.2.1 (hA.symm ▸ mem_singleton X.point)
  let G : I × U → U := fun z => if hz : z.2.val.val.1 = 0 then
    let nx : N := ⟨z.2.val.val.2, z.2.property.resolve_left (not_not_intro hz)⟩
    ⟨⟨(0, (H (nx,z.1)).val), Or.inl rfl⟩, Or.inr (H (nx,z.1)).property⟩
    else z.2
  have hG (z : I × U) (hz : z.2.val.val ∈ upperEnd Y) : G z = z.2 := by
    dsimp [G]
    split
    · rename_i he
      have hpt := hz.resolve_left (fun he' => zero_ne_one (he.symm.trans he'))
      have hx : z.2.val.val.2 ∈ A.carrier := hA.symm ▸ mem_singleton_iff.mpr hpt
      have hh := congrArg Subtype.val (hH.2.2 ⟨z.2.val.val.2, hN.2.1 hx⟩ z.1 hx)
      exact Subtype.ext (Subtype.ext (Prod.ext he.symm hh))
    · rfl
  refine {
    pair := E
    nonempty := ⟨⟨(1, X.point), Or.inr (Or.inl rfl)⟩, Or.inl rfl⟩
    closed := (upperEnd_closed X).preimage continuous_subtype_val
    neighborhood := U
    open_neighborhood := hU
    subset_neighborhood := ?_
    deformation := ⟨G, ?_⟩
    at_zero := ?_
    at_one := ?_
    fixes := fun t z hz => hG (t,z) hz }
  · rintro z (ht | hp)
    · exact Or.inl (by simp [ht])
    · exact Or.inr (by rw [hp]; exact pointN)
  · let s : Set (I × U) := {z | z.2.val.val.1 = 0}
    let t : Set (I × U) := {z | z.2.val.val ∈ upperEnd Y}
    have hE : Continuous (Subtype.val : E.space → I × Y) := continuous_subtype_val
    have hU' : Continuous (Subtype.val : U → E.space) := continuous_subtype_val
    have hc : Continuous (fun z : I × U => z.2.val.val) :=
      hE.comp (hU'.comp (continuous_snd : Continuous (Prod.snd : I × U → U)))
    have hs : IsClosed s := isClosed_eq (continuous_fst.comp hc) continuous_const
    have ht : IsClosed t := (upperEnd_closed X).preimage hc
    have hst : s ∪ t = univ := by
      ext z
      exact iff_true_intro z.2.val.property
    have hGc : Continuous (fun z => (G z).val.val) := by
      apply continuousOn_closedCover hs ht hst
      · rw [continuousOn_iff_continuous_domRestrict]
        let j : s → N := fun z => ⟨z.val.2.val.val.2,
          z.val.2.property.resolve_left (not_not_intro z.property)⟩
        have hz : Continuous (Subtype.val : s → I × U) := continuous_subtype_val
        have hj : Continuous j := (continuous_snd.comp (hc.comp hz)).subtype_mk _
        have hbase : Continuous fun z : s => ((0 : I), (H (j z,z.val.1)).val) :=
          continuous_const.prodMk (continuous_subtype_val.comp
            (H.continuous.comp (hj.prodMk (continuous_fst.comp hz))))
        have he : (fun z : s => (0, (H (j z,z.val.1)).val)) =
            (fun z : s => (G z.val).val.val) := by
          funext z
          have hz' : z.val.2.val.val.1 = 0 := z.property
          simp [G, hz']
          rfl
        change Continuous (fun z : s => (G z.val).val.val)
        rw [← he]
        exact hbase
      · exact hc.continuousOn.congr (fun z hz => congrArg (fun w : U => w.val.val) (hG z hz))
    exact (hGc.subtype_mk (fun z => (G z).val.property)).subtype_mk (fun z => (G z).property)
  · intro z
    change G (0,z) = z
    dsimp [G]
    split
    · rename_i hz
      exact Subtype.ext (Subtype.ext (Prod.ext hz.symm (congrArg Subtype.val
        (hH.1 ⟨z.val.val.2, z.property.resolve_left (not_not_intro hz)⟩))))
    · rfl
  · intro z
    change (G (1,z)).val.val ∈ upperEnd Y
    dsimp [G]
    split
    · exact Or.inr (mem_singleton_iff.mp (hA ▸ hH.2.1 _))
    · exact z.val.property.resolve_left (by assumption)

private def bottomOfEdges (X : PointedCellularSpace.{u}) : TopCat.of X.toBasedSpace ⟶ (edgePair X.toBasedSpace).space :=
  TopCat.ofHom ⟨fun x => ⟨(0, x), Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

private def edgeRetraction (X : PointedCellularSpace.{u}) : (edgePair X.toBasedSpace).space ⟶ X.space := by
  classical
  let E := edgePair X.toBasedSpace
  let f : E.space → X.toBasedSpace := fun z => if z.val.1 = 0 then z.val.2 else X.point
  refine TopCat.ofHom ⟨f, ?_⟩
  let s : Set E.space := {z | z.val.1 = 0}
  let t : Set E.space := {z | z.val ∈ upperEnd X.toBasedSpace}
  have hs : IsClosed s := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have ht : IsClosed t := (upperEnd_closed X).preimage continuous_subtype_val
  have hst : s ∪ t = univ := by ext z; exact iff_true_intro z.property
  apply continuousOn_closedCover hs ht hst
  · exact (continuous_snd.comp continuous_subtype_val).continuousOn.congr
      (fun z hz => by
        change z.val.1 = 0 at hz
        change (if z.val.1 = 0 then z.val.2 else X.point) = z.val.2
        rw [ite_eq_left hz])
  · apply continuous_const.continuousOn.congr
    intro z hz
    dsimp [f]
    split
    · rename_i he
      exact hz.resolve_left (fun h => zero_ne_one (he.symm.trans h))
    · rfl

private lemma edgeRetraction_at_upper (X : PointedCellularSpace.{u}) (z : (edgePair X.toBasedSpace).space)
    (hz : z.val ∈ upperEnd X.toBasedSpace) : edgeRetraction X z = X.point := by
  change (if z.val.1 = 0 then z.val.2 else X.point) = X.point
  split
  · rename_i he
    exact hz.resolve_left (fun h => zero_ne_one (he.symm.trans h))
  · rfl

private def edgeQuotientHomeomorph (X : PointedCellularSpace.{u}) :
    quotientSpace (edgePair X.toBasedSpace) ≃ₜ X.toBasedSpace where
  toFun := Quotient.lift (edgeRetraction X) (by
    intro a b hab
    rcases hab with rfl | ⟨ha,hb⟩
    · rfl
    · exact (edgeRetraction_at_upper X a ha).trans (edgeRetraction_at_upper X b hb).symm)
  invFun := quotientProjection (edgePair X.toBasedSpace) ∘ bottomOfEdges X
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      by_cases hz : z.val.1 = 0
      · have hh : bottomOfEdges X (edgeRetraction X z) = z := by
          apply Subtype.ext
          change (0, if z.val.1 = 0 then z.val.2 else X.point) = z.val
          rw [ite_eq_left hz]
          exact Prod.ext hz.symm rfl
        exact congrArg (quotientProjection (edgePair X.toBasedSpace)) hh
      · have ht : z.val ∈ upperEnd X.toBasedSpace := z.property.resolve_left hz
        exact Quotient.sound (Or.inr ⟨Or.inr (edgeRetraction_at_upper X z ht), ht⟩)
  right_inv := by
    intro x
    change (if (0 : I) = 0 then x else X.point) = x
    simp
  continuous_toFun := continuous_quot_lift _ (edgeRetraction X).hom.continuous
  continuous_invFun := (quotientProjection _).hom.continuous.comp (bottomOfEdges X).hom.continuous

private def edgeCohomologyComparison (R : Type r) [CommRing R] (X : PointedCellularSpace.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHC R X.space k ≅
      JointGeometry.Homology.Specs.reducedHCR R (edgePair X.toBasedSpace) k :=
  (JointGeometry.Homology.Specs.reducedCohomologyFunctor R k).mapIso
    (TopCat.isoOfHomeo (edgeQuotientHomeomorph X)).op ≪≫
      reducedQuotientComparison R (upperGoodPair X) k


private def upperPairRetraction (X : BasedSpace.{u}) : upperPair X ⟶ upperPair X :=
  ⟨TopCat.ofHom ⟨fun p => ((1 : I), p.2), continuous_const.prodMk continuous_snd⟩,
    fun _ _ => Or.inl rfl⟩

private def upperPairHomotopy (X : BasedSpace.{u}) :
    P202Specs.PrismHomotopy.PairHomotopy (𝟙 (upperPair X)) (upperPairRetraction X) where
  homotopy :=
    { toContinuousMap := ⟨fun p => (pushConeTime p.1 p.2.1,p.2.2),
        (continuous_pushConeTime.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)⟩
      map_zero_left := fun p => Prod.ext (pushConeTime_zero p.1) rfl
      map_one_left := fun p => Prod.ext (pushConeTime_one p.1) rfl }
  preserves := by
    intro s a
    rcases a.property with ht | hx
    · exact Or.inl ((congrArg (pushConeTime s) ht).trans (pushConeTime_tip s))
    · exact Or.inr hx

private lemma upperPairCohomologyZero (R : Type r) [CommRing R] (X : BasedSpace.{u}) (k : ℤ) :
    IsZero (JointGeometry.Homology.Specs.reducedHCR R (upperPair X) k) := by
  let K := reducedFunctor R R
  let P := upperPair X
  let r := upperPairRetraction X
  let f : P.space ⟶ P.sub :=
    TopCat.ofHom ⟨fun p => ⟨(1,p.2), Or.inl rfl⟩,
      (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  have hf : r.map = f ≫ P.inclusion := rfl
  have hr : relativeMap K r = 0 := by
    apply (cancel_epi (projection K P)).mp
    rw [projection_map, hf, Functor.map_comp, Category.assoc,
      show K.map P.inclusion ≫ projection K P = 0 from cokernel.condition _, comp_zero, comp_zero]
  obtain ⟨_, _, _, b, _⟩ := P202.PrismHomotopy.relative R R (upperPairHomotopy X)
  let D := dualComplexFunctor R R (ComplexShape.down ℤ)
  have hh := ((dualFunctor R R).mapHomotopy b.op).homologyMap_eq k
  apply (IsZero.iff_id_eq_zero _).mpr
  change homologyMap (D.map (relativeMap K r).op) k =
    homologyMap (D.map ((relativeFunctor K).map (𝟙 P)).op) k at hh
  have hid : ((relativeFunctor K).map (𝟙 P)).op = 𝟙 (op ((relativeFunctor K).obj P)) :=
    (congrArg Quiver.Hom.op ((relativeFunctor K).map_id P)).trans rfl
  have hmap : D.map (𝟙 (op ((relativeFunctor K).obj P))) = 𝟙 _ := D.map_id _
  erw [hr, op_zero, Functor.map_zero, homologyMap_zero, hid, hmap, homologyMap_id] at hh
  exact hh.symm

private def suspensionTriple (R : Type r) [CommRing R] (X : BasedSpace.{u}) :
    ShortComplex (ChainComplex (ModuleCat.{max r u} R) ℤ) :=
  Triple.tripleSequence (reducedFunctor R R) (upperEnd_subset X)

private def suspensionTripleCochains (R : Type r) [CommRing R] (X : BasedSpace.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{max r u} R) ℤ) :=
  let F := dualComplexFunctor R R (ComplexShape.down ℤ)
  let S := suspensionTriple R X
  have : F.PreservesZeroMorphisms := inferInstanceAs ((dualComplexFunctor R R (ComplexShape.down ℤ)).PreservesZeroMorphisms)
  ShortComplex.mk (F.map S.g.op) (F.map S.f.op) (by
    have hh := F.congr_map (congrArg Quiver.Hom.op S.zero)
    rw [op_zero, Functor.map_zero] at hh
    change F.map (S.f ≫ S.g).op = 0 at hh
    exact (F.map_comp S.g.op S.f.op).symm.trans hh)

private lemma suspensionTripleCochainsExact (R : Type r) [CommRing R] (X : BasedSpace.{u}) :
    (suspensionTripleCochains R X).ShortExact := by
  let P := cylinderPair X
  have : Mono (inclusion (reducedFunctor R R) P) :=
    mono_of_mono_f _ (fun k => (P202.RelativeSingularChains.reduced_short_exact R R P k).mono_f)
  apply shortExact_of_degreewise_shortExact
  intro k
  let S := (suspensionTriple R X).map (HomologicalComplex.eval _ _ k)
  have hS : S.ShortExact :=
    P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact
      (reducedFunctor R R) (upperEnd_subset X) k
  have : Projective S.X₃ := reducedRelativeProjective R P k
  let split := hS.splittingOfProjective
  let D := ShortComplex.mk ((dualFunctor R R).map S.g.op) ((dualFunctor R R).map S.f.op)
    (by rw [← Functor.map_comp, ← op_comp, S.zero, op_zero, Functor.map_zero])
  have hD : D.ShortExact := P202.CohomologyPairs.dual_shortExact R R S hS ⟨split.r, split.f_r⟩
  exact hD

private def suspensionConnectingIso (R : Type r) [CommRing R] (X : BasedSpace.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHCR R (edgePair X) k ≅
      JointGeometry.Homology.Specs.reducedHCR R (cylinderPair X) (k+1) := by
  let hS := suspensionTripleCochainsExact R X
  have hIso := hS.isIso_δ k (k+1) (by simp) (upperPairCohomologyZero R X k)
    (upperPairCohomologyZero R X (k+1))
  exact @asIso _ _ _ _ (hS.δ k (k+1) (by simp)) hIso

/-- Suspension by the connecting homomorphism of the cylinder triple. -/
def suspensionIso (R : Type r) [CommRing R] (X : PointedCellularSpace.{u}) (k : ℤ) :
    JointGeometry.Homology.Specs.reducedHC R X.space k ≅
      JointGeometry.Homology.Specs.reducedHC R (suspension X.toBasedSpace).space (k+1) :=
  edgeCohomologyComparison R X k ≪≫ suspensionConnectingIso R X.toBasedSpace k ≪≫
    (suspensionCylinderComparison R X (k+1)).symm


abbrev quotientMapOfPair := @Specs.Foundations.quotientMapOfPair
abbrev quotientPairMapOfPair := @Specs.Foundations.quotientPairMapOfPair

private lemma quotientPairMap_comm {P Q : Pair.{u}} (f : P ⟶ Q) :
    quotientPairMap P ≫ quotientPairMapOfPair f = f ≫ quotientPairMap Q := by
  apply PairMap.ext
  rfl

private lemma reducedPairProjection_natural (R : Type r) [CommRing R]
    {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℤ) :
    reducedPairProjection R Q k ≫ (JointGeometry.Homology.Specs.reducedCohomologyFunctor R k).map
      f.map.op = reducedPairCohomologyMap R f k ≫ reducedPairProjection R P k := by
  let F := dualComplexFunctor R R (ComplexShape.down ℤ) ⋙ HomologicalComplex.homologyFunctor _ _ k
  change F.map (projection (reducedFunctor R R) Q).op ≫
      F.map ((reducedFunctor R R).map f.map).op =
        F.map (relativeMap (reducedFunctor R R) f).op ≫ F.map (projection (reducedFunctor R R) P).op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, projection_map]

set_option maxHeartbeats 450000 in
theorem reducedQuotientComparison_natural (R : Type r) [CommRing R]
    (D E : Data.{u}) (f : D.pair ⟶ E.pair) (k : ℤ) :
    (JointGeometry.Homology.Specs.reducedCohomologyFunctor R k).map (quotientMapOfPair f).op ≫
      (reducedQuotientComparison R D k).hom =
    (reducedQuotientComparison R E k).hom ≫ reducedPairCohomologyMap R f k := by
  let := reducedPairProjectionIso R (quotientPair E.pair)
    (P202.GoodPairQuotient.quotient_subspace_reduced_isZero R E.pair E.nonempty) k
  apply (cancel_epi (reducedPairProjection R (quotientPair E.pair) k)).mp
  have hn := reducedPairProjection_natural R (quotientPairMapOfPair f) k
  erw [← Category.assoc, hn, Category.assoc,
    reducedQuotientComparison_projection R D k, ← Category.assoc
      (reducedPairProjection R (quotientPair E.pair) k),
    reducedQuotientComparison_projection R E k]
  let F := JointGeometry.Homology.Specs.reducedRelativeCohomologyFunctor R k
  change F.map (quotientPairMapOfPair f).op ≫ F.map (quotientPairMap D.pair).op =
      F.map (quotientPairMap E.pair).op ≫ F.map f.op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, quotientPairMap_comm]

set_option maxHeartbeats 600000 in
theorem reducedQuotientComparison_exists :
    Specs.Foundations.Expected.reducedQuotientComparison_exists.{u,r} := by
  intro R _
  exact ⟨reducedQuotientComparison R, reducedQuotientComparison_projection R,
    reducedQuotientComparison_natural R⟩

private def cylinderMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    C(I × X,I × Y) :=
  ContinuousMap.fst.prodMk (f.hom.comp ContinuousMap.snd)

private lemma cylinderMap_upper {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    MapsTo (cylinderMap f) (upperEnd X) (upperEnd Y) := by
  rintro ⟨t, x⟩ (ht | hx)
  · exact Or.inl ht
  · exact Or.inr ((congrArg f hx).trans f.point_eq)

private lemma cylinderMap_ends {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    MapsTo (cylinderMap f) (cylinderEnds X) (cylinderEnds Y) := by
  rintro ⟨t, x⟩ (ht | h)
  · exact Or.inl ht
  · exact Or.inr (cylinderMap_upper f h)

private abbrev edgeMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) : edgePair X ⟶ edgePair Y :=
  CollarLocalization.subspacePairMap (cylinderMap f) (cylinderMap_upper f) (cylinderMap_ends f)

private abbrev cylPairMap {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    cylinderPair X ⟶ cylinderPair Y :=
  CollarLocalization.ambientPairMap (cylinderMap f) (cylinderMap_ends f)

private lemma edgeCohomologyComparison_natural (R : Type r) [CommRing R]
    {X Y : PointedCellularSpace.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ) :
    pullback R k f ≫ (edgeCohomologyComparison R X k).hom =
      (edgeCohomologyComparison R Y k).hom ≫ reducedPairCohomologyMap R (edgeMap f) k := by
  let F := JointGeometry.Homology.Specs.reducedCohomologyFunctor R k
  let eX := TopCat.isoOfHomeo (edgeQuotientHomeomorph X)
  let eY := TopCat.isoOfHomeo (edgeQuotientHomeomorph Y)
  have he : eX.hom ≫ TopCat.ofHom f.hom = quotientMapOfPair (edgeMap f) ≫ eY.hom := by
    ext z
    induction z using Quotient.inductionOn with
    | h z =>
      change f (edgeRetraction X z) = edgeRetraction Y ((edgeMap f).map z)
      change f (if z.val.1 = 0 then z.val.2 else X.point) =
        if z.val.1 = 0 then f z.val.2 else Y.point
      split
      · rfl
      · exact f.point_eq
  have hh : pullback R k f ≫ F.map eX.hom.op =
      F.map eY.hom.op ≫ F.map (quotientMapOfPair (edgeMap f)).op := by
    change F.map (TopCat.ofHom f.hom).op ≫ F.map eX.hom.op = _
    erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, he]
  change pullback R k f ≫ F.map eX.hom.op ≫ (reducedQuotientComparison R (upperGoodPair X) k).hom =
    (F.map eY.hom.op ≫ (reducedQuotientComparison R (upperGoodPair Y) k).hom) ≫ _
  erw [← Category.assoc, hh, Category.assoc, Category.assoc]
  exact congrArg (F.map eY.hom.op ≫ ·) (reducedQuotientComparison_natural R
    (upperGoodPair X) (upperGoodPair Y) (edgeMap f) k)

private lemma suspensionCylinderComparison_natural (R : Type r) [CommRing R]
    {X Y : PointedCellularSpace.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ) :
    pullback R k (suspMap f) ≫ (suspensionCylinderComparison R X k).hom =
      (suspensionCylinderComparison R Y k).hom ≫ reducedPairCohomologyMap R (cylPairMap f) k := by
  let F := JointGeometry.Homology.Specs.reducedCohomologyFunctor R k
  let eX := TopCat.isoOfHomeo (cylinderQuotientHomeomorph X.toBasedSpace)
  let eY := TopCat.isoOfHomeo (cylinderQuotientHomeomorph Y.toBasedSpace)
  have he : eX.hom ≫ TopCat.ofHom (suspMap f).hom =
      quotientMapOfPair (cylPairMap f) ≫ eY.hom := by
    ext z
    induction z using Quotient.inductionOn
    rfl
  have hh : pullback R k (suspMap f) ≫ F.map eX.hom.op =
      F.map eY.hom.op ≫ F.map (quotientMapOfPair (cylPairMap f)).op := by
    change F.map (TopCat.ofHom (suspMap f).hom).op ≫ F.map eX.hom.op = _
    erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, he]
  change pullback R k (suspMap f) ≫ F.map eX.hom.op ≫
      (reducedQuotientComparison R (cylinderGoodPair X) k).hom =
    (F.map eY.hom.op ≫ (reducedQuotientComparison R (cylinderGoodPair Y) k).hom) ≫ _
  erw [← Category.assoc, hh, Category.assoc, Category.assoc]
  exact congrArg (F.map eY.hom.op ≫ ·) (reducedQuotientComparison_natural R
    (cylinderGoodPair X) (cylinderGoodPair Y) (cylPairMap f) k)

private lemma suspensionConnecting_natural (R : Type r) [CommRing R]
    {X Y : BasedSpace.{u}} (f : BasedMap X Y) (k : ℤ) :
    reducedPairCohomologyMap R (edgeMap f) k ≫ (suspensionConnectingIso R X k).hom =
      (suspensionConnectingIso R Y k).hom ≫ reducedPairCohomologyMap R (cylPairMap f) (k+1) := by
  let F := dualComplexFunctor R R (ComplexShape.down ℤ)
  let ψ : suspensionTriple R X ⟶ suspensionTriple R Y := CollarLocalization.tripleSequenceMap (reducedFunctor R R) (cylinderMap f)
    (upperEnd_subset X) (upperEnd_subset Y) (cylinderMap_upper f) (cylinderMap_ends f)
  let φ : suspensionTripleCochains R Y ⟶ suspensionTripleCochains R X :=
    ShortComplex.Hom.mk (F.map ψ.τ₃.op) (F.map ψ.τ₂.op) (F.map ψ.τ₁.op)
      (by
        change F.map ψ.τ₃.op ≫ F.map (suspensionTriple R X).g.op =
          F.map (suspensionTriple R Y).g.op ≫ F.map ψ.τ₂.op
        erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ.comm₂₃])
      (by
        change F.map ψ.τ₂.op ≫ F.map (suspensionTriple R X).f.op =
          F.map (suspensionTriple R Y).f.op ≫ F.map ψ.τ₁.op
        erw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ψ.comm₁₂])
  have h := ((P202.ChainLES.naturality φ
    ((shortExact_iff_degreewise_shortExact _).mp (suspensionTripleCochainsExact R Y))
    ((shortExact_iff_degreewise_shortExact _).mp (suspensionTripleCochainsExact R X))).2.2
    k (k+1) (by simp)).symm
  exact h

theorem suspensionIso_natural (R : Type r) [CommRing R]
    {X Y : PointedCellularSpace.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ) :
    pullback R k f ≫ (suspensionIso R X k).hom =
      (suspensionIso R Y k).hom ≫ pullback R (k+1) (suspMap f) := by
  let cX := suspensionCylinderComparison R X (k+1)
  let cY := suspensionCylinderComparison R Y (k+1)
  let sX := edgeCohomologyComparison R X k
  let sY := edgeCohomologyComparison R Y k
  let dX := suspensionConnectingIso R X.toBasedSpace k
  let dY := suspensionConnectingIso R Y.toBasedSpace k
  apply (cancel_mono cX.hom).mp
  change (pullback R k f ≫ (sX.hom ≫ dX.hom) ≫ cX.inv) ≫ cX.hom =
    ((sY.hom ≫ dY.hom) ≫ cY.inv) ≫ pullback R (k+1) (suspMap f) ≫ cX.hom
  have hc : pullback R (k+1) (suspMap f) ≫ cX.hom = cY.hom ≫
      reducedPairCohomologyMap R (cylPairMap f) (k+1) :=
    suspensionCylinderComparison_natural R f (k+1)
  have hs : pullback R k f ≫ sX.hom = sY.hom ≫ reducedPairCohomologyMap R (edgeMap f) k :=
    edgeCohomologyComparison_natural R f k
  have hd : reducedPairCohomologyMap R (edgeMap f) k ≫ dX.hom =
      dY.hom ≫ reducedPairCohomologyMap R (cylPairMap f) (k+1) :=
    suspensionConnecting_natural R f k
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hs, Category.assoc, hd]

theorem suspensionCohomology : Expected.suspensionCohomology.{u,r} := by
  intro R _
  exact ⟨fun X => suspensionIso R (basedCellular X),
    fun {X Y} f k => @suspensionIso_natural R _ (basedCellular X) (basedCellular Y) f k⟩

theorem subcomplexSuspension : Expected.subcomplexSuspension.{u,r} := by
  intro R _
  exact ⟨fun {_} A => suspensionIso R (subcomplexCellular A),
    fun {_ _} A B f h k =>
      @suspensionIso_natural R _ (subcomplexCellular A) (subcomplexCellular B) (subspaceMap f h) k⟩

end SuspensionCylinder

section SuspensionAdjunction

private abbrev loopSpace (T : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Path T.point T.point) (Path.refl T.point)

private def adjoint {X T : BasedSpace.{u}} (a : BasedMap (suspension X) T) :
    BasedMap X (loopSpace T) where
  hom := ⟨fun x => {
      toContinuousMap := a.hom.comp
        ⟨fun t => suspMk X t x, (continuous_suspMk X).comp (continuous_id.prodMk continuous_const)⟩
      source' := (congrArg a (suspMk_eq_point (Or.inl rfl))).trans a.point_eq
      target' := (congrArg a (suspMk_eq_point (Or.inr (Or.inl rfl)))).trans a.point_eq },
    Path.continuous_uncurry_iff.mp (a.hom.continuous.comp
      ((continuous_suspMk X).comp continuous_swap))⟩
  point_eq := by
    apply Path.ext
    funext t
    exact (congrArg a (suspMk_eq_point (Or.inr (Or.inr rfl)))).trans a.point_eq

private def unadjoint {X T : BasedSpace.{u}} (a : BasedMap X (loopSpace T)) :
    BasedMap (suspension X) T := by
  let f : C(I × X, T) := ⟨fun p => (show Path T.point T.point from a p.2) p.1,
    (Path.continuous_uncurry_iff.mpr a.hom.continuous).comp continuous_swap⟩
  refine suspDesc f ?_
  rintro ⟨t,x⟩ (ht | ht | hx)
  · exact (show t = 0 from ht).symm ▸ (a x : Path T.point T.point).source
  · exact (show t = 1 from ht).symm ▸ (a x : Path T.point T.point).target
  · change x = X.point at hx
    change (show Path T.point T.point from a x) t = T.point
    rw [hx, a.point_eq]
    rfl

private lemma unadjoint_adjoint {X T : BasedSpace.{u}} (a : BasedMap (suspension X) T) :
    unadjoint (adjoint a) = a := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind
  rfl

private lemma adjoint_comp {W X T : BasedSpace.{u}} (a : BasedMap (suspension X) T)
    (f : BasedMap W X) : adjoint (a.comp (suspMap f)) = (adjoint a).comp f := by
  apply BasedMap.ext
  intro x
  apply Path.ext
  rfl

private lemma adjoint_const {X T : BasedSpace.{u}} :
    adjoint (BasedMap.const (suspension X) T) = BasedMap.const X (loopSpace T) := by
  apply BasedMap.ext
  intro x
  apply Path.ext
  rfl

private lemma unadjoint_comp {W X T : BasedSpace.{u}} (a : BasedMap X (loopSpace T))
    (f : BasedMap W X) :
    unadjoint (a.comp f) = (unadjoint a).comp (suspMap f) := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind
  rfl

private lemma unadjoint_const {X T : BasedSpace.{u}} :
    unadjoint (BasedMap.const X (loopSpace T)) = BasedMap.const (suspension X) T := by
  apply BasedMap.ext
  intro z
  induction z using Quot.ind
  rfl

private lemma adjoint_homotopic {X T : BasedSpace.{u}} {a b : BasedMap (suspension X) T}
    (H : a.hom.HomotopicRel b.hom {(suspension X).point}) :
    (adjoint a).hom.HomotopicRel (adjoint b).hom {X.point} := by
  obtain ⟨H⟩ := H
  let g (s : I) (x : X) : Path T.point T.point :=
    { toContinuousMap := H.toContinuousMap.comp
        ⟨fun t => (s,suspMk X t x), continuous_const.prodMk
          ((continuous_suspMk X).comp (continuous_id.prodMk continuous_const))⟩
      source' := (H.eq_fst s (mem_singleton_iff.mpr (suspMk_eq_point (Or.inl rfl)))).trans
        ((congrArg a (suspMk_eq_point (Or.inl rfl))).trans a.point_eq)
      target' := (H.eq_fst s (mem_singleton_iff.mpr (suspMk_eq_point (Or.inr (Or.inl rfl))))).trans
        ((congrArg a (suspMk_eq_point (Or.inr (Or.inl rfl)))).trans a.point_eq) }
  let B : C(I × X, loopSpace T) :=
    ⟨fun p => g p.1 p.2, Path.continuous_uncurry_iff.mp
      (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_suspMk X).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))⟩
  refine ⟨{ toContinuousMap := B, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    apply Path.ext
    funext t
    exact H.apply_zero _
  · intro x
    apply Path.ext
    funext t
    exact H.apply_one _
  · intro s x hx
    obtain rfl := mem_singleton_iff.mp hx
    apply Path.ext
    funext t
    exact H.eq_fst s (mem_singleton_iff.mpr (suspMk_eq_point (Or.inr (Or.inr rfl))))

private lemma unadjoint_homotopic {X T : BasedSpace.{u}} {a b : BasedMap X (loopSpace T)}
    (H : a.hom.HomotopicRel b.hom {X.point}) :
    (unadjoint a).hom.HomotopicRel (unadjoint b).hom {(suspension X).point} := by
  obtain ⟨H⟩ := H
  let B : C(I × (I × X), T) := ⟨fun p => (show Path T.point T.point from H (p.1,p.2.2)) p.2.1,
    (Path.continuous_uncurry_iff.mpr H.continuous).comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))⟩
  have hB (s t : I) (x : X) (h : t = 0 ∨ t = 1 ∨ x = X.point) :
      B (s,t,x) = T.point := by
    change (show Path T.point T.point from H (s,x)) t = T.point
    rcases h with rfl | rfl | rfl
    · exact (H (s,x) : Path T.point T.point).source
    · exact (H (s,x) : Path T.point T.point).target
    · rw [H.eq_fst s (mem_singleton X.point), a.point_eq]
      rfl
  let G := liftInterval B
    (r := collapseRel fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point)
    (fun s ⟨t,x⟩ ⟨t',x'⟩ h => (hB s t x h.1).trans (hB s t' x' h.2).symm)
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    induction z using Quot.ind with
    | mk p =>
      exact congrArg (fun q : Path T.point T.point => q p.1) (H.apply_zero p.2)
  · intro z
    induction z using Quot.ind with
    | mk p =>
      exact congrArg (fun q : Path T.point T.point => q p.1) (H.apply_one p.2)
  · intro s z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact (hB s 0 X.point (Or.inl rfl)).trans (unadjoint a).point_eq.symm

/-- Suspending preserves exactness of the contravariant sequence of
pointed homotopy classes. -/
theorem exact_suspension {X Y Z : BasedSpace.{u}} (f : BasedMap X Y) (g : BasedMap Y Z)
    (h : IsExactAt f g) : IsExactAt (suspMap f) (suspMap g) := by
  intro T a
  constructor
  · intro H
    have H' := adjoint_homotopic H
    rw [adjoint_comp, adjoint_const] at H'
    obtain ⟨b, hb⟩ := (h (loopSpace T) (adjoint a)).mp H'
    refine ⟨unadjoint b, ?_⟩
    have hh := unadjoint_homotopic hb
    rwa [unadjoint_comp, unadjoint_adjoint] at hh
  · rintro ⟨b, hb⟩
    have hb' := adjoint_homotopic hb
    rw [adjoint_comp] at hb'
    have hh := unadjoint_homotopic
      ((h (loopSpace T) (adjoint a)).mpr ⟨adjoint b, hb'⟩)
    rwa [unadjoint_comp, unadjoint_adjoint, unadjoint_const] at hh

end SuspensionAdjunction

theorem puppeExact : Expected.puppeExact.{u} := by
  intro X Y f n
  induction n with
  | zero => exact ⟨mappingConeExact f, mappingConeBoundaryExact f, suspensionExact f⟩
  | succ n ih =>
    exact ⟨exact_suspension _ _ ih.1,
      exact_suspension _ _ ih.2.1, exact_suspension _ _ ih.2.2⟩

end JointGeometry.SpaceCofibers
