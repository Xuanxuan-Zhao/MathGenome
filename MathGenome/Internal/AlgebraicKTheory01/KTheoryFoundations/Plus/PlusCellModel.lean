import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusCellModel
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SphereHurewicz
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits Opposite Set Topology
open P202.Cellular P202.Attachments P202Specs.Topology
open P202Specs.RelativeSingularChains HomologicalComplex
open scoped Simplicial unitInterval

universe u

namespace KTheoryFoundations.Plus

open PlusCellModelSpec GroupClassifyingSpec TopologyModelSpec CoverSpec

open private bgPathConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace

private lemma normalClosure_loopClasses {R : Type u} [Ring R] [(P R).Normal]
    (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R)))
    (loops : P R → Path (bgPoint (G R)) (bgPoint (G R)))
    (h : ∀ j, loopClass (loops j) = sourcePiOne κ j.val) :
    (P R).map (sourcePiOne κ).toMonoidHom =
      Subgroup.normalClosure (Set.range fun j => loopClass (loops j)) := by
  let N := (P R).map (sourcePiOne κ).toMonoidHom
  haveI : N.Normal := (MulEquiv.normal_map_iff (f := sourcePiOne κ) (H := P R)).mpr inferInstance
  have hrange : (Set.range fun j => loopClass (loops j)) = (N : Set _) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, (h j).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, h ⟨g, hg⟩⟩
  exact (hrange ▸ Subgroup.normalClosure_eq_self N).symm

private theorem twoCellPresentation {R : Type u} [Ring R] [(P R).Normal]
    (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))) (hκ : EdgeFormula κ) :
    ∃ t : TwoCellPresentation R κ, ∀ j (x : I),
      t.loops j x = edgePathMap (CategoryTheory.nerve.edgeMk
        (x := groupObject (G R)) (y := groupObject (G R)) j.val⁻¹) (ULift.up x) := by
  haveI := bgPathConnected (G R)
  choose positivePath hpath hclass using hκ
  let paths (j : P R) := positivePath j.val⁻¹
  have hp (j : P R) : loopClass (paths j) = sourcePiOne κ j.val :=
    congrArg MulOpposite.op (hclass j.val⁻¹).symm
  obtain ⟨a, ha, q, hq⟩ := Topology.attachedBasedLoopFamily (bgPoint (G R)) paths
  let qg := QuotientGroup.congr (P R) _ (sourcePiOne κ)
    (normalClosure_loopClasses κ paths hp)
  refine ⟨⟨paths, hp, a, ha, qg.trans q, ?_⟩, fun j => hpath j.val⁻¹⟩
  intro g
  change q (qg (QuotientGroup.mk' (P R) g)) = _
  rw [show qg (QuotientGroup.mk' (P R) g) = QuotientGroup.mk (sourcePiOne κ g) from rfl]
  exact hq _

theorem twoCellQuotient : PlusCellModelSpec.twoCellQuotient.{u} := by
  intro R _
  let h := elementarySubgroup_normal R
  letI := h
  obtain ⟨κ, hκ⟩ := Topology.groupFundamentalGroup (G R)
  obtain ⟨t, _⟩ := twoCellPresentation κ hκ
  exact ⟨h, κ, hκ, ⟨t⟩⟩

private def transportPointedEquivalence {X Y Z : TopCat.{u}}
    {x : X} {y : Y} {z : Z} (e : BasedHomotopyEquiv x y)
    (h : Y ≃ₜ Z) (hh : h y = z) : BasedHomotopyEquiv x z := by
  let f : C(Y, Z) := ⟨h, h.continuous⟩
  let g : C(Z, Y) := ⟨h.symm, h.symm.continuous⟩
  have hsym : g z = y := by change h.symm z = y; rw [← hh, h.symm_apply_apply]
  let hf : BasedMap y z := ⟨f, hh⟩
  let hg : BasedMap z y := ⟨g, hsym⟩
  refine ⟨hf.comp e.forward, e.backward.comp hg, ?_, ?_⟩
  · refine e.left.cast ?_ rfl
    ext p
    change e.backward.map (e.forward.map p) =
      e.backward.map (h.symm (h (e.forward.map p)))
    rw [h.symm_apply_apply]
  · refine {
      toFun := fun p => h (e.right (p.1, h.symm p.2))
      continuous_toFun := h.continuous.comp
        (e.right.continuous.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
      map_zero_left := fun p => congrArg h (e.right.apply_zero (h.symm p))
      map_one_left := ?_
      prop' := ?_ }
    · intro p
      rw [e.right.apply_one]
      exact h.apply_symm_apply p
    · intro t p hp
      have hp' : h.symm p ∈ ({y} : Set Y) := by
        rw [Set.mem_singleton_iff] at hp ⊢
        exact hp ▸ hsym
      exact congrArg h (e.right.eq_fst t hp')

set_option maxHeartbeats 600000 in
theorem twoCellCover : PlusCellModelSpec.twoCellCover.{u} := by
  intro R _ _ κ hκ t E _ e p hp
  obtain ⟨h, hbase, hproj⟩ := Topology.quotientPullback (P R) κ hκ t.basedIncl p hp t.piOne
    (fun g => (t.quotient_eq g).symm)
  obtain ⟨b, _⟩ := Topology.subgroupModel (P R)
  refine ⟨h, hbase, hproj,
    ⟨transportPointedEquivalence (Z := TopCat.of (CoverPullback t.incl p.map)) b h hbase⟩, ?_⟩
  intro label hLabel q z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (P R) q
  let γ := t.piOne (QuotientGroup.mk' (P R) g)
  have hDeck : deckFiber p.map t.point (label γ) ⟨e, p.point⟩ =
      fiberAction p.map t.point ⟨e, p.point⟩ (t.basedIncl.induced (sourcePiOne κ g)) :=
    (hLabel γ).trans (congrArg (fiberAction p.map t.point ⟨e, p.point⟩) (t.quotient_eq g))
  exact Topology.pullbackDeckComparison (P R) κ hκ t.basedIncl p hp h hbase hproj
    g (label γ) hDeck z

private lemma perfectClassifyingH1 (H : Type u) [Group H] [Group.IsPerfect H]
    (κ : H ≃* FundamentalGroup (BG H) (bgPoint H)) :
    Subsingleton ((integralHomology 1).obj (BG H)) := by
  haveI := bgPathConnected H
  let eπ := sourcePiOne κ
  haveI : Group.IsPerfect (Pi1 (BG H) (bgPoint H)) :=
    Group.IsPerfect.ofSurjective (f := eπ.toMonoidHom) eπ.surjective
  haveI : Subsingleton (Abelianization (Pi1 (BG H) (bgPoint H))) :=
    inferInstanceAs (Subsingleton (_ ⧸ commutator _))
  obtain ⟨e, _⟩ := P202.HurewiczOne.hurewiczOne (BG H) (bgPoint H)
  exact e.symm.injective.subsingleton

theorem elementaryClassifyingH1 : PlusCellModelSpec.elementaryClassifyingH1.{u} := by
  intro R _
  haveI : Group.IsPerfect (P R) := elementary_isPerfect R
  obtain ⟨κ, _⟩ := Topology.groupFundamentalGroup (P R)
  exact perfectClassifyingH1 (P R) κ

/-- Use the path-class universal cover and label its deck maps by monodromy. -/
theorem existsBasedUniversalCover (Y : TopCat.{u}) [CWStructure Y] [ConnectedSpace Y]
    (y : Y) : Nonempty (BasedUniversalCover Y y) := by
  obtain ⟨hc, hs⟩ := Topology.universalCovering Y y
  have := hs
  have := (Topology.cwCoveringConditions Y).1
  let E : TopCat.{u} := TopCat.of (UniversalCover y)
  let e : E := universalPoint y
  let p : BasedMap e y := ⟨⟨universalEndpoint y,
    (P202.Topology.covering_to_library hc).continuous⟩, rfl⟩
  obtain ⟨d, hd, ht⟩ := Topology.universalDeck p.map hc y ⟨e, p.point⟩
  refine ⟨⟨E, e, p, hs, d, ⟨hc, ?_⟩, hd⟩⟩
  intro w x x'
  obtain ⟨f, hf, huniq⟩ := ht w x x'
  refine ⟨d.symm f, ?_, ?_⟩
  · change deckFiber p.map w (d (d.symm f)) x = x'
    rw [d.apply_symm_apply]
    exact hf
  · intro g hg
    apply d.injective
    rw [d.apply_symm_apply]
    exact huniq (d g) hg

private theorem subsingletonHomologyOfBasedEquiv {X Y : TopCat.{u}}
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) (n : ℤ)
    (h : Subsingleton ((integralHomology n).obj X)) :
    Subsingleton ((integralHomology n).obj Y) := by
  let f : X ⟶ Y := TopCat.ofHom e.forward.map
  let g : Y ⟶ X := TopCat.ofHom e.backward.map
  haveI : IsIso ((integralHomology n).map f) :=
    (P202.PrismHomotopy.homologyIso ℤ ℤ f g e.left.toHomotopy e.right.toHomotopy n).1
  exact (ConcreteCategory.bijective_of_isIso ((integralHomology n).map f)).surjective.subsingleton

/-- The homology sequence of the actual singular pair lifts every relative class
in degree two if the subspace has zero integral homology in degree one. -/
theorem surjective_toRelativeH₂ (X : TopCat.{u}) (A : Set X)
    (hA : Subsingleton ((integralHomology 1).obj (TopCat.of A))) :
    Function.Surjective (toRelativeH₂ X A) := by
  let T : Pair.{u} := ⟨X, A⟩
  let s := sequence (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) T
  have hs : s.ShortExact := shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ T)
  have hrel : (ComplexShape.down ℤ).Rel 2 1 := by simp
  have hex := hs.homology_exact₃ 2 1 hrel
  have hz : IsZero (s.X₁.homology 1) := ModuleCat.isZero_iff_subsingleton.mpr hA
  have he : Epi (homologyMap s.g 2) := hex.epi_f (hz.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).mp he

/-- A family of relative degree-two classes can be represented by actual based
spheres in the total space when the preceding H₁ obstruction vanishes. -/
theorem liftRelativeClassesToSpheres {J : Type u} (X : TopCat.{u})
    [CWStructure X] [SimplyConnectedSpace X] (x : X) (A : Set X)
    (hA : Subsingleton ((integralHomology 1).obj (TopCat.of A)))
    (c : J → (relativeIntegralHomology 2).obj (⟨X, A⟩ : SpacePair)) :
    ∃ (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj SphereHurewiczSpec.twoSphere.{u})
      (s : J → BasedMap SphereHurewiczSpec.sphereBasepoint.{u} x),
      ∀ j, toRelativeH₂ X A
        ((integralHomology 2).map (TopCat.ofHom (s j).map) (ω 1)) = c j := by
  classical
  choose a ha using fun j => surjective_toRelativeH₂ X A hA (c j)
  obtain ⟨ω, hω⟩ := Topology.sphereRepresentatives
  choose s hs using fun j => hω X x (a j)
  exact ⟨ω, s, fun j => (congrArg (toRelativeH₂ X A) (hs j)).trans (ha j)⟩


section DiskAdjunction

open KTheoryFoundations.Topology.DiskFamily
open scoped Classical

open private normalPoint insertPoint normalPoint_insertPoint insertPoint_normalPoint
  normalizeDisk onBoundary normLt from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

variable {X : Type u} [TopologicalSpace X] {J : Type u} {n : ℕ}
  (a : J → C(Sphere n, X))

local notation "dim" => (fun _ : J => n)
local notation "Attach" => Attached dim a

private abbrev diskInterior (j : J) (z : OpenDisk n) : Attach :=
  cellMap dim a j (interiorInclusion n z)

private lemma normal_base (x : X) :
    normalPoint dim a (inclusion dim a x) = .inl x :=
  normalPoint_insertPoint dim a (.inl x)

private lemma normal_interior (j : J) (z : OpenDisk n) :
    normalPoint dim a (diskInterior a j z) = .inr ⟨j, z⟩ :=
  normalPoint_insertPoint dim a (.inr ⟨j, z⟩)

private lemma attachment_cases (z : Attach) :
    (∃ x, inclusion dim a x = z) ∨ (∃ j w, diskInterior a j w = z) := by
  have h := insertPoint_normalPoint dim a z
  cases hz : normalPoint dim a z with
  | inl x => exact Or.inl ⟨x, by rw [hz] at h; exact h⟩
  | inr jw => exact Or.inr ⟨jw.1, jw.2, by rw [hz] at h; exact h⟩

private lemma adjunction_isOpen (U : Set Attach) :
    IsOpen U ↔ IsOpen (inclusion dim a ⁻¹' U) ∧ ∀ j, IsOpen (cellMap dim a j ⁻¹' U) := by
  rw [← isClosed_compl_iff, isClosed_iff]
  simp only [preimage_compl, isClosed_compl_iff]

private lemma inclusion_injective : Function.Injective (inclusion dim a) := by
  intro x y he
  have he' := congrArg (normalPoint dim a) he
  rw [normal_base a, normal_base a] at he'
  exact Sum.inl.inj he'

private lemma boundary_chart (j : J) (z : Sphere n) :
    cellMap dim a j (boundaryInclusion n z) = inclusion dim a (a j z) :=
  cell_boundary (fun _ : J => diskBoundary n) a j z

private lemma disk_cases' (w : Disk n) :
    (∃ z, interiorInclusion n z = w) ∨ (∃ z, boundaryInclusion n z = w) := by
  by_cases h : ‖w.val‖ < 1
  · refine Or.inl ⟨⟨w.val, ?_⟩, rfl⟩
    simpa only [Metric.mem_ball, dist_zero_right] using h
  · exact Or.inr ⟨⟨w.val, onBoundary w h⟩, rfl⟩

private lemma interior_neq_base (j : J) (z : OpenDisk n) (x : X) :
    diskInterior a j z ≠ inclusion dim a x := by
  intro he
  have h := congrArg (normalPoint dim a) he
  rw [normal_interior, normal_base] at h
  cases h

private lemma interior_eq {j k : J} {z w : OpenDisk n}
    (h : diskInterior a j z = diskInterior a k w) : j = k ∧ z = w := by
  have h' := congrArg (normalPoint dim a) h
  rw [normal_interior, normal_interior] at h'
  have eq := Sum.inr.inj h'
  exact ⟨congrArg Sigma.fst eq, congrArg (fun q => q.2) eq⟩

private lemma base_closedEmbedding : IsClosedEmbedding (inclusion dim a) := by
  refine .of_continuous_injective_isClosedMap (inclusion dim a).continuous
    (inclusion_injective a) ?_
  intro B hB
  apply (isClosed_iff dim a _).mpr
  refine ⟨?_, fun j => ?_⟩
  · rw [Set.preimage_image_eq _ (inclusion_injective a)]
    exact hB
  · have he : cellMap dim a j ⁻¹' (inclusion dim a '' B) =
        boundaryInclusion n '' ((a j) ⁻¹' B) := by
      ext w
      rcases disk_cases' w with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · constructor
        · rintro ⟨x, _, h⟩
          exact (interior_neq_base a j z x h.symm).elim
        · rintro ⟨y, _, hy⟩
          have eq : (boundaryInclusion n y : Disk n) = interiorInclusion n z := hy
          have hb : ‖y.val‖ = 1 := by
            simpa only [Metric.mem_sphere, dist_zero_right] using y.property
          exact (not_lt_of_ge (hb.symm ▸ le_rfl) ((congrArg (fun d : Disk n => ‖d.val‖) eq).symm ▸
            (normLt z))).elim
      · rw [Set.mem_preimage, boundary_chart a j]
        constructor
        · rintro ⟨x, hx, h⟩
          exact ⟨z, show a j z ∈ B from (inclusion_injective a h) ▸ hx, rfl⟩
        · rintro ⟨w, hw, h⟩
          have ez : w = z := Subtype.ext (congrArg (fun d : Disk n => d.val) h)
          exact ⟨a j z, ez ▸ hw, rfl⟩
    rw [he]
    let : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact (diskBoundary n).continuous.isClosedMap _ (hB.preimage (a j).continuous)

private lemma interior_preimage (j k : J) (S : Set (OpenDisk n)) :
    cellMap dim a k ⁻¹' (diskInterior a j '' S) =
      if k = j then interiorInclusion n '' S else ∅ := by
  classical
  ext w
  rcases disk_cases' w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · constructor
    · rintro ⟨v, hv, hvz⟩
      obtain ⟨rfl, rfl⟩ := interior_eq a hvz
      rw [if_pos rfl]
      exact ⟨v, hv, rfl⟩
    · intro h
      split_ifs at h with hkj
      · subst k
        obtain ⟨v, hv, hvz⟩ := h
        have : v = z := Subtype.ext (congrArg (fun d : Disk n => d.val) hvz)
        exact ⟨z, this ▸ hv, rfl⟩
      · exact h.elim
  · constructor
    · rintro ⟨v, _, he⟩
      rw [boundary_chart a k] at he
      exact (interior_neq_base a j v _ he).elim
    · intro h
      split_ifs at h
      · obtain ⟨v, _, he⟩ := h
        have hb : ‖z.val‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using z.property
        have hn := normLt v
        change ‖(interiorInclusion n v).val‖ < 1 at hn
        rw [he, show ‖(boundaryInclusion n z).val‖ = 1 from hb] at hn
        exact (lt_irrefl _ hn).elim
      · exact h.elim

private lemma interior_base_preimage (j : J) (S : Set (OpenDisk n)) :
    inclusion dim a ⁻¹' (diskInterior a j '' S) = ∅ := by
  ext x
  constructor
  · rintro ⟨z, _, he⟩
    exact (interior_neq_base a j z x he).elim
  · exact False.elim

private lemma interior_openEmbedding (j : J) : IsOpenEmbedding (diskInterior a j) := by
  have hinc : IsOpenEmbedding (interiorInclusion n) :=
    .inclusion Metric.ball_subset_closedBall (Metric.isOpen_ball.preimage continuous_subtype_val)
  refine .of_continuous_injective_isOpenMap
    ((cellMap dim a j).continuous.comp hinc.continuous)
    (fun _ _ h => (interior_eq a h).2) ?_
  intro S hS
  apply (adjunction_isOpen a _).mpr
  refine ⟨by rw [interior_base_preimage]; exact isOpen_empty, fun k => ?_⟩
  rw [interior_preimage]
  split_ifs
  · exact hinc.isOpenMap _ hS
  · exact isOpen_empty

private lemma interior_image_isClosed (j : J) (S : Set (OpenDisk n))
    (hS : IsCompact S) : IsClosed (diskInterior a j '' S) := by
  apply (isClosed_iff dim a _).mpr
  refine ⟨by rw [interior_base_preimage]; exact isClosed_empty, fun k => ?_⟩
  rw [interior_preimage]
  split_ifs
  · exact (hS.image (continuous_subtype_val.subtype_mk _)).isClosed
  · exact isClosed_empty


open P202.Topology.DiskAttachmentProof (diskDirection collarDirection Collar diskDirection_boundary)

private def collarOpenSet (U : Set X) : Set Attach :=
  {y | match normalPoint dim a y with
    | .inl x => x ∈ U
    | .inr ⟨j, z⟩ => ∃ hz : (1 : ℝ) / 2 < ‖z.val‖,
        a j (diskDirection (interiorInclusion n z) hz) ∈ U}

private lemma collarOpenSet_base (U : Set X) (x : X) :
    inclusion dim a x ∈ collarOpenSet a U ↔ x ∈ U := by
  simp only [collarOpenSet, Set.mem_ofPred_eq, normal_base]

private lemma collarOpenSet_isOpen (U : Set X) (hU : IsOpen U) :
    IsOpen (collarOpenSet a U) := by
  apply (adjunction_isOpen a _).mpr
  refine ⟨?_, fun j => ?_⟩
  · have h : inclusion dim a ⁻¹' collarOpenSet a U = U := Set.ext (collarOpenSet_base a U)
    rwa [h]
  · have h : cellMap dim a j ⁻¹' collarOpenSet a U =
        (Subtype.val : Collar n → Disk n) '' ((a j).comp (collarDirection n) ⁻¹' U) := by
      ext w
      rcases disk_cases' w with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · change diskInterior a j z ∈ collarOpenSet a U ↔ _
        simp only [collarOpenSet, mem_ofPred_eq, normal_interior]
        constructor
        · rintro ⟨hz, hzU⟩
          exact ⟨⟨interiorInclusion n z, hz⟩, hzU, rfl⟩
        · rintro ⟨⟨_, hz⟩, hzU, rfl⟩
          exact ⟨hz, hzU⟩
      · rw [mem_preimage, boundary_chart, collarOpenSet_base]
        have hz : (1 : ℝ) / 2 < ‖(boundaryInclusion n z).val‖ := by
          rw [show ‖(boundaryInclusion n z).val‖ = 1 from
            by
              change ‖z.val‖ = 1
              simpa only [Metric.mem_sphere, dist_zero_right] using z.property]
          norm_num
        constructor
        · intro hzU
          refine ⟨⟨boundaryInclusion n z, hz⟩, ?_, rfl⟩
          change a j (diskDirection (boundaryInclusion n z) hz) ∈ U
          rwa [diskDirection_boundary]
        · rintro ⟨⟨_, hw⟩, hwU, rfl⟩
          change a j (diskDirection (boundaryInclusion n z) hw) ∈ U at hwU
          rwa [diskDirection_boundary] at hwU
    rw [h]
    exact (isOpen_lt continuous_const continuous_subtype_val.norm).isOpenMap_subtype_val _
      (hU.preimage ((a j).comp (collarDirection n)).continuous)

private lemma collarOpenSet_disjoint {U V : Set X} (h : Disjoint U V) :
    Disjoint (collarOpenSet a U) (collarOpenSet a V) := by
  rw [Set.disjoint_left] at h ⊢
  intro y hy hy'
  simp only [collarOpenSet, Set.mem_ofPred_eq] at hy hy'
  split at hy <;> rename_i x he
  · rw [he] at hy'
    exact h hy hy'
  · rw [he] at hy'
    obtain ⟨hz, hzU⟩ := hy
    obtain ⟨_, hzV⟩ := hy'
    exact h hzU hzV

private lemma separate_base_interior (x : X) (j : J) (z : OpenDisk n) :
    ∃ U V : Set Attach, IsOpen U ∧ IsOpen V ∧ inclusion dim a x ∈ U ∧
      diskInterior a j z ∈ V ∧ Disjoint U V := by
  have hz := normLt z
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  let B : Set (OpenDisk n) := {w | ‖w.val‖ ≤ r}
  let B' : Set (OpenDisk n) := {w | ‖w.val‖ < r}
  have hB : IsCompact B := by
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
    have hD : D ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right]
      exact hw.trans_lt hr
    have him : (Set.inclusion hD) '' (Set.univ : Set D) = B := by
      ext w
      constructor
      · rintro ⟨v, _, rfl⟩
        change ‖v.val‖ ≤ r
        have hv : dist v.val 0 ≤ r := v.property
        rwa [dist_zero_right] at hv
      · intro hw
        change ‖w.val‖ ≤ r at hw
        exact ⟨⟨w.val, by change dist w.val 0 ≤ r; rw [dist_zero_right]; exact hw⟩,
          mem_univ _, rfl⟩
    rw [← him]
    haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_univ.image (continuous_inclusion hD)
  let U := (diskInterior a j '' B)ᶜ
  let V := diskInterior a j '' B'
  refine ⟨U, V, (interior_image_isClosed a j B hB).isOpen_compl, ?_, ?_, ⟨z, hzr, rfl⟩, ?_⟩
  · exact (interior_openEmbedding a j).isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)
  · exact fun ⟨w, _, he⟩ => interior_neq_base a j w x he
  · exact Set.disjoint_left.mpr (fun _ hu ⟨w, hw, he⟩ => hu ⟨w, show w ∈ B from (show ‖w.val‖ ≤ r from le_of_lt hw), he⟩)

private theorem attachment_t2 [T2Space X] : T2Space Attach := by
  refine ⟨fun x y hxy => ?_⟩
  rcases attachment_cases a x with ⟨x, rfl⟩ | ⟨j, x, rfl⟩ <;>
    rcases attachment_cases a y with ⟨y, rfl⟩ | ⟨k, y, rfl⟩
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation
      (fun h => hxy (congrArg (inclusion dim a) h))
    exact ⟨collarOpenSet a U, collarOpenSet a V, collarOpenSet_isOpen a U hU,
      collarOpenSet_isOpen a V hV, (collarOpenSet_base a U x).mpr hx,
      (collarOpenSet_base a V y).mpr hy, collarOpenSet_disjoint a hd⟩
  · exact separate_base_interior a x k y
  · obtain ⟨U, V, hU, hV, hy, hx, hd⟩ := separate_base_interior a y j x
    exact ⟨V, U, hV, hU, hx, hy, hd.symm⟩
  · by_cases he : j = k
    · subst k
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation (fun h => hxy (congrArg (diskInterior a j) h))
      exact ⟨_, _, (interior_openEmbedding a j).isOpenMap U hU,
        (interior_openEmbedding a j).isOpenMap V hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
        Set.disjoint_image_of_injective (interior_openEmbedding a j).injective hd⟩
    · exact ⟨_, _, (interior_openEmbedding a j).isOpen_range,
        (interior_openEmbedding a k).isOpen_range, ⟨x, rfl⟩, ⟨y, rfl⟩,
        Set.disjoint_left.mpr (fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
          he ((interior_eq a (hz.trans hw.symm)).1))⟩

end DiskAdjunction


section AttachedCW

open KTheoryFoundations.Topology.DiskFamily

variable {X : TopCat.{u}} [CWStructure X] {J : Type u} {n : ℕ}
  (a : J → C(Sphere n, X))

local notation "dim" => (fun _ : J => n)
local notation "Attach" => Attached dim a
local notation "i" => inclusion dim a

@[instance_reducible] private def attachedCells : CellStructure Attach where
  Cell m := Cell X m ⊕ {j : J // n = m}
  characteristic
    | m, .inl c => (inclusion dim a).comp (characteristic X m c)
    | _, .inr ⟨j, rfl⟩ => cellMap dim a j

local instance attachedCellInstance : CellStructure Attach := attachedCells a

private def oldIndex (d : Σ m, Cell X m) : Σ m, Cell Attach m := ⟨d.1, .inl d.2⟩

private lemma oldInterior (m : ℕ) (c : Cell X m) :
    openCell Attach m (Sum.inl c) = i '' openCell X m c := by
  rw [openCell, openCell, ← Set.range_comp]
  rfl

private lemma newInterior (j : J) :
    openCell Attach n (Sum.inr (⟨j, rfl⟩ : {j : J // n = n})) = range (diskInterior a j) := rfl

private lemma oldSkeletonMaps (m : ℕ) :
    MapsTo i (skeletonLT X m) (skeletonLT Attach m) := by
  intro x hx
  obtain ⟨k, hk, c, hx⟩ : ∃ k, k < m ∧ ∃ c : Cell X k, x ∈ openCell X k c := by
    simpa only [skeletonLT, mem_iUnion, exists_prop] using hx
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr
    ⟨.inl c, (oldInterior a k c).symm ▸ ⟨x, hx, rfl⟩⟩⟩⟩

private lemma attachedInteriorEmbedding (m : ℕ) (c : Cell Attach m) :
    IsEmbedding (interiorMap Attach m c) := by
  rcases c with c | ⟨j, rfl⟩
  · exact (base_closedEmbedding a).isEmbedding.comp (CWStructure.interior_embedding m c)
  · exact (interior_openEmbedding a j).isEmbedding

private lemma attachedInteriorsDisjoint :
    (univ : Set (Σ m, Cell Attach m)).PairwiseDisjoint (fun d => openCell Attach d.1 d.2) := by
  intro d _ e _ hne
  rcases d with ⟨m, c | ⟨j, rfl⟩⟩ <;> rcases e with ⟨k, d | ⟨l, rfl⟩⟩
  · change Disjoint (openCell Attach m (.inl c)) (openCell Attach k (.inl d))
    rw [oldInterior a m c, oldInterior a k d]
    apply Set.disjoint_image_of_injective (inclusion_injective a)
    apply CWStructure.disjoint_interiors (X := X) (mem_univ ⟨m, c⟩) (mem_univ ⟨k, d⟩)
    exact fun he => hne (congrArg (oldIndex a) he)
  · change Disjoint (openCell Attach m (.inl c)) (openCell Attach n (.inr ⟨l, rfl⟩))
    rw [oldInterior a, newInterior a]
    exact Set.disjoint_left.mpr (fun _ ⟨v, _, hv⟩ ⟨z, hz⟩ =>
      interior_neq_base a l z v (hz.trans hv.symm))
  · change Disjoint (openCell Attach n (.inr ⟨j, rfl⟩)) (openCell Attach k (.inl d))
    rw [oldInterior a, newInterior a]
    exact Set.disjoint_left.mpr (fun _ ⟨z, hz⟩ ⟨v, _, hv⟩ =>
      interior_neq_base a j z v (hz.trans hv.symm))
  · change Disjoint (openCell Attach n (.inr ⟨j, rfl⟩)) (openCell Attach n (.inr ⟨l, rfl⟩))
    rw [newInterior a j, newInterior a l]
    exact Set.disjoint_left.mpr (fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
      hne (congrArg (fun q : J => (⟨n, .inr ⟨q, rfl⟩⟩ : Σ m, Cell Attach m))
        (interior_eq a (hz.trans hw.symm)).1))

private lemma attachedBoundary (ha : ∀ j, range (a j) ⊆ skeletonLT X n)
    (m : ℕ) (c : Cell Attach m) :
    MapsTo (boundaryMap Attach m c) univ (skeletonLT Attach m) := by
  rcases c with c | ⟨j, rfl⟩
  · intro z hz
    exact oldSkeletonMaps a m (CWStructure.boundary_lands m c hz)
  · intro z _
    change cellMap dim a j (boundaryInclusion n z) ∈ skeletonLT Attach n
    rw [boundary_chart]
    exact oldSkeletonMaps a n (ha j ⟨z, rfl⟩)

private def oldIndexEmbedding : (Σ m, Cell X m) ↪ (Σ m, Cell Attach m) :=
  ⟨oldIndex a, by
    rintro ⟨m, c⟩ ⟨k, d⟩ h
    obtain rfl : m = k := congrArg Sigma.fst h
    have hcd := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk m) (Sum.inl.inj hcd)⟩

private lemma oldFiniteSupport (F : Finset (Σ m, Cell X m)) {x : X}
    (hx : x ∈ ⋃ d ∈ F, openCell X d.1 d.2) :
    i x ∈ ⋃ d ∈ F.map (oldIndexEmbedding a), openCell Attach d.1 d.2 := by
  classical
  obtain ⟨d, hd, hdx⟩ := mem_iUnion₂.mp hx
  apply mem_iUnion₂.mpr
  refine ⟨oldIndex a d, Finset.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
  exact (oldInterior a d.1 d.2).symm ▸ ⟨x, hdx, rfl⟩

private lemma attachedClosureFinite (m : ℕ) (c : Cell Attach m) :
    ∃ F : Finset (Σ k, Cell Attach k), closedCell Attach m c ⊆
      ⋃ d ∈ F, openCell Attach d.1 d.2 := by
  classical
  rcases c with c | ⟨j, rfl⟩
  · obtain ⟨F, hF⟩ := CWStructure.closure_finite m c
    refine ⟨F.map (oldIndexEmbedding a), ?_⟩
    rintro _ ⟨w, rfl⟩
    exact oldFiniteSupport a F (hF ⟨w, rfl⟩)
  · haveI : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨B, hB, hb⟩ := P202.Topology.compactImageFiniteSupport (a j)
    let F := hB.toFinset
    let d : Σ m, Cell Attach m := ⟨n, .inr ⟨j, rfl⟩⟩
    refine ⟨insert d (F.map (oldIndexEmbedding a)), ?_⟩
    rintro _ ⟨w, rfl⟩
    rcases disk_cases' w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact mem_iUnion₂.mpr ⟨d, Finset.mem_insert_self _ _, ⟨z, rfl⟩⟩
    · change cellMap dim a j (boundaryInclusion n z) ∈ _
      rw [boundary_chart]
      have hz : a j z ∈ ⋃ d ∈ F, openCell X d.1 d.2 := by
        obtain ⟨k, c, hc⟩ := mem_iUnion₂.mp (hb ⟨z, rfl⟩)
        exact mem_iUnion₂.mpr ⟨⟨k, c.val⟩, hB.mem_toFinset.mpr c.property, hc⟩
      obtain ⟨e, he, hez⟩ := mem_iUnion₂.mp (oldFiniteSupport a F hz)
      exact mem_iUnion₂.mpr ⟨e, Finset.mem_insert_of_mem he, hez⟩

private lemma attachedWeakTopology (B : Set Attach) :
    IsClosed B ↔ ∀ m (c : Cell Attach m), IsClosed (characteristic Attach m c ⁻¹' B) := by
  constructor
  · exact fun h m c => h.preimage (characteristic Attach m c).continuous
  · intro h
    apply (isClosed_iff dim a B).mpr
    refine ⟨(CWStructure.weak_topology _).mpr ?_, fun j => h n (.inr ⟨j, rfl⟩)⟩
    exact fun m c => h m (.inl c)

private lemma attachedCellsCover :
    ⋃ (m : ℕ) (c : Cell Attach m), openCell Attach m c = univ := by
  apply Set.eq_univ_of_forall
  intro z
  rcases attachment_cases a z with ⟨x, rfl⟩ | ⟨j, w, rfl⟩
  · have hx : x ∈ ⋃ (m : ℕ) (c : Cell X m), openCell X m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m, c, hc⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨m, .inl c, (oldInterior a m c).symm ▸ ⟨x, hc, rfl⟩⟩
  · exact mem_iUnion₂.mpr ⟨n, .inr ⟨j, rfl⟩, ⟨w, rfl⟩⟩

@[instance_reducible] private def attachedCWStructure
    (ha : ∀ j, range (a j) ⊆ skeletonLT X n) : CWStructure Attach := by
  have := attachment_t2 a
  exact {
    toCellStructure := attachedCells a
    hausdorff := attachment_t2 a
    interior_embedding := attachedInteriorEmbedding a
    disjoint_interiors := attachedInteriorsDisjoint a
    cover := attachedCellsCover a
    boundary_lands := attachedBoundary a ha
    closure_finite := attachedClosureFinite a
    weak_topology := attachedWeakTopology a
    attachment_quotient := P202.Topology.skeletalAttachmentQuotient
      (attachedInteriorsDisjoint a) (attachedBoundary a ha)
      (attachedClosureFinite a) (attachedWeakTopology a) }

private lemma range_eq_oldCells :
    range i = ⋃ (m : ℕ) (c : {d : Cell Attach m // ∃ e, d = .inl e}), openCell Attach m c.val := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ∈ ⋃ (m : ℕ) (c : Cell X m), openCell X m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m, c, hc⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨m, ⟨.inl c, ⟨c, rfl⟩⟩, (oldInterior a m c).symm ▸ ⟨x, hc, rfl⟩⟩
  · intro hz
    obtain ⟨m, ⟨c, e, rfl⟩, hc⟩ := mem_iUnion₂.mp hz
    rw [oldInterior a m e] at hc
    exact image_subset_range _ _ hc

/-- Attaching a family whose boundaries are in the previous skeleton extends
the CW structure using the given characteristic maps. -/
def cwOfAttached (ha : ∀ j, range (a j) ⊆ skeletonLT X n) : AttachmentCW n a := by
  let cw := attachedCWStructure a ha
  letI := cw
  let A : Subcomplex Attach := {
    cells := fun m => {d | ∃ e, d = .inl e}
    contains_closures := by
      rintro m c ⟨d, rfl⟩
      refine (closure_minimal ?_ (base_closedEmbedding a).isClosed_range).trans
        (range_eq_oldCells a).le
      change openCell Attach m (.inl d) ⊆ range i
      rw [oldInterior a m d]
      exact image_subset_range _ _ }
  exact {
    cw := cw
    old := A
    old_carrier := (range_eq_oldCells a).symm
    oldEmbedding := base_closedEmbedding a
    labels := fun _ => Equiv.refl _
    old_label := fun _ _ => Iff.rfl
    old_chart := fun _ _ _ h => by subst_vars; rfl
    new_chart := fun _ _ h => by subst_vars; rfl }

end AttachedCW


section RelativeCells

open CoverHomologySpec
open scoped MonoidAlgebra

/-- Pulling a map back along an embedding gives the actual inverse-image
subspace with its induced topology. -/
def pullbackAsPreimage {X Y E : TopCat.{u}} (i : C(X,Y)) (p : C(E,Y))
    (hi : IsEmbedding i) :
    CoverPullback i p ≃ₜ (p ⁻¹' range i : Set E) := by
  let e := hi.toHomeomorph
  exact {
    toFun := fun z => ⟨z.val.2, z.val.1, z.property.symm⟩
    invFun := fun z => ⟨(e.symm ⟨p z.val, z.property⟩, z.val),
      congrArg Subtype.val (e.apply_symm_apply ⟨p z.val, z.property⟩).symm⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change (e.symm ⟨p z.val.2, _⟩, z.val.2) = z.val
      refine Prod.ext ?_ rfl
      apply e.injective
      exact (e.apply_symm_apply _).trans (Subtype.ext z.property)
    right_inv := fun _ => Subtype.ext rfl
    continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((e.symm.continuous.comp
      ((p.continuous.comp continuous_subtype_val).subtype_mk (fun z : (p ⁻¹' range i : Set E) => z.property))).prodMk
        continuous_subtype_val).subtype_mk _ }

private def diskOrientation (n : ℕ) : ℤ ≃ₗ[ℤ]
    relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} n) (n : ℤ) :=
  ((P202.Homology.DiskBridge.referenceDiskHomology ℤ ℤ n n).1 rfl).some.symm

variable {Y E : TopCat.{u}} {D : Type u} [Group D] [CWStructure Y]
  (p : C(E,Y)) (a : D →* deck p) (hr : IsRegular p a) (A : Subcomplex Y)

include hr

/-- A relative cellular group vanishes when there are no cells of its degree
outside the subcomplex. -/
theorem cellularDegreeIsZero (n : ℕ) (h : ∀ c : Cell Y n, c ∈ A.cells n) :
    IsZero ((cellularChains p a A).X n) := by
  let J := {c : Cell Y n // c ∉ A.cells n}
  haveI : IsEmpty J := ⟨fun j => j.property (h j.val)⟩
  obtain ⟨L, hL⟩ := (CoverHomology.cellularLayers p a hr A n).2.1
  obtain ⟨b, _⟩ := (CoverHomology.cellularLayers p a hr A n).1 (diskOrientation n) L hL
  exact ModuleCat.isZero_iff_subsingleton.mpr b.repr.injective.subsingleton

/-- The characteristic disk lift in each deck orbit gives the oriented basis
over the group ring. -/
theorem existsLiftedBasis (n : ℕ) {J : Type u} (label : J ≃ {c : Cell Y n // c ∉ A.cells n})
    (ω : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} n) (n : ℤ)) :
    Nonempty (LiftedBasis p a A n J) := by
  obtain ⟨L, hL⟩ := (CoverHomology.cellularLayers p a hr A n).2.1
  obtain ⟨b, hb⟩ := (CoverHomology.cellularLayers p a hr A n).1 ω L hL
  refine ⟨⟨label, fun j => L (label j), fun j => hL (label j), ω, b.reindex label.symm, ?_⟩⟩
  intro j
  simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using hb (label j)

end RelativeCells

section TwoCellCoverGeometry

open CoverHomologySpec P202Specs
open KTheoryFoundations.Topology.DiskFamily

variable {R : Type u} [Ring R] [(P R).Normal]
  {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
  (t : TwoCellPresentation R κ)

open private attached_pathConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

private theorem twoCellPathConnected : PathConnectedSpace t.W := by
  have := bgPathConnected (G R)
  exact attached_pathConnected _ t.attaching (fun _ => EdgePresentationSpec.twoDiskBoundaryPoint 0)

variable [CWStructure (BG (G R))] (cw₂ : AttachmentCW 2 t.attaching)
  (U : BasedUniversalCover t.W t.point)

local notation "p" => U.projection.map
local notation "preimage" => (p ⁻¹' cw₂.old.carrier : Set U.space)

private lemma base_mem_preimage :
    letI := cw₂.cw
    p U.point ∈ cw₂.old.carrier := by
  letI := cw₂.cw
  rw [cw₂.old_carrier, U.projection.point]
  exact ⟨bgPoint (G R), rfl⟩

private theorem preimageH1 (h : PlusCellModelSpec.elementaryClassifyingH1.{u})
    (hc : PlusCellModelSpec.twoCellCover.{u}) (hκ : EdgeFormula κ) :
    letI := cw₂.cw
    Subsingleton ((integralHomology 1).obj (TopCat.of preimage)) := by
  letI := cw₂.cw
  haveI : SimplyConnectedSpace U.space := U.simplyConnected
  obtain ⟨_, _, _, ⟨b⟩, _⟩ := hc R κ hκ t U.space U.point U.projection U.regular.1
  let e := (pullbackAsPreimage t.incl p cw₂.oldEmbedding.isEmbedding).trans
    (Homeomorph.setCongr (congrArg (Set.preimage p) cw₂.old_carrier.symm))
  let w : preimage := ⟨U.point, base_mem_preimage t cw₂ U⟩
  have hw : e (pullbackPoint t.basedIncl U.projection) = w := Subtype.ext rfl
  exact subsingletonHomologyOfBasedEquiv
    (transportPointedEquivalence (Y := TopCat.of (CoverPullback t.incl p))
      (Z := TopCat.of preimage) b e hw) 1 (h R)

private def twoCellLabel :
    letI := cw₂.cw
    P R ≃ {c : Cell t.W 2 // c ∉ cw₂.old.cells 2} := by
  letI := cw₂.cw
  let f : P R → {c : Cell t.W 2 // c ∉ cw₂.old.cells 2} := fun j =>
    ⟨(cw₂.labels 2).symm (.inr ⟨j, rfl⟩), by
      intro h
      obtain ⟨b, hb⟩ := (cw₂.old_label 2 _).mp h
      rw [Equiv.apply_symm_apply] at hb
      cases hb⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have he := congrArg (fun c => cw₂.labels 2 c.val) h
    change cw₂.labels 2 ((cw₂.labels 2).symm (.inr ⟨j, rfl⟩)) =
      cw₂.labels 2 ((cw₂.labels 2).symm (.inr ⟨k, rfl⟩)) at he
    simp only [Equiv.apply_symm_apply, Sum.inr.injEq, Subtype.mk.injEq] at he
    exact he
  · intro c
    cases he : cw₂.labels 2 c.val with
    | inl b => exact (c.property ((cw₂.old_label 2 c.val).mpr ⟨b, he⟩)).elim
    | inr j =>
      refine ⟨j.val, Subtype.ext ?_⟩
      exact (cw₂.labels 2).symm_apply_eq.mpr he.symm

end TwoCellCoverGeometry


private lemma boundaryPoint_surjective :
    Function.Surjective (fun t : I => EdgePresentationSpec.twoDiskBoundaryPoint t) := by
  intro z
  let H := P202.Topology.euclideanBoundaryCircleHomeomorph
  let y := H z
  let v := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm y
  let t := AddCircle.equivIco (1 : ℝ) 0 v
  have ht : ↑t ∈ Set.Icc (0 : ℝ) 1 := ⟨t.property.1, by simpa using t.property.2.le⟩
  refine ⟨⟨t.val, ht⟩, H.injective ?_⟩
  change H (P202.Topology.boundarySpherePoint t.val) = y
  rw [P202.Topology.boundarySpherePoint_circle, P202.Topology.circleCover_eq]
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (t.val : AddCircle (1 : ℝ)) = y
  rw [show (t.val : AddCircle (1 : ℝ)) = v from AddCircle.coe_equivIco]
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply y

private lemma simplex_in_realizedSkeleton {X : SSet.{u}} {n m : ℕ} (hm : m < n)
    (s : X _⦋m⦌) (z : realization.obj Δ[m]) :
    realization.map (SSet.yonedaEquiv.symm s) z ∈ range (realization.map (X.skeleton n).ι) := by
  have h := X.mem_skeleton s hm
  let s' : (X.skeleton n : SSet) _⦋m⦌ := ⟨s, h⟩
  refine ⟨realization.map (SSet.yonedaEquiv.symm s') z, ?_⟩
  change (realization.map (SSet.yonedaEquiv.symm s') ≫ realization.map (X.skeleton n).ι) z = _
  rw [← realization.map_comp, SSet.yonedaEquiv_symm_comp s' (X.skeleton n).ι]
  rfl

private lemma edge_in_skeletonLT {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.Edge x y) (z : TopCat.I.{u}) :
    letI := Topology.realizationCWStructure X
    edgePathMap e z ∈ skeletonLT (realization.obj X) 2 := by
  letI := Topology.realizationCWStructure X
  rw [← Topology.realizationSkeletonRange]
  exact simplex_in_realizedSkeleton (by omega) e.edge (SSet.stdSimplex.toTopObjIsoI.inv z)

private theorem firstAttachment {R : Type u} [Ring R] [(P R).Normal]
    (κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))) (hκ : EdgeFormula κ) :
    letI : CWStructure (BG (G R)) :=
      Topology.realizationCWStructure (CategoryTheory.nerve (GroupCategory (G R)))
    ∃ t : TwoCellPresentation R κ, Nonempty (AttachmentCW (X := BG (G R)) 2 t.attaching) := by
  letI : CWStructure (BG (G R)) :=
      Topology.realizationCWStructure (CategoryTheory.nerve (GroupCategory (G R)))
  obtain ⟨t, ht⟩ := twoCellPresentation κ hκ
  refine ⟨t, ⟨cwOfAttached (X := BG (G R)) t.attaching ?_⟩⟩
  rintro j _ ⟨z, rfl⟩
  obtain ⟨s, rfl⟩ := boundaryPoint_surjective z
  rw [t.attaching_eq, ht]
  exact edge_in_skeletonLT _ (ULift.up s)


section SphereApproximation

open P202Specs.SpheresDisks SphereHurewiczSpec
open private standardSimplex_boundary_range Positive from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
open private moveSpherePoint moveSpherePoint_apply from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SphereHurewicz

private abbrev tetraBoundary : SSet.{u} := (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex)

private abbrev tetraVertex : realization.obj tetraBoundary.{u} :=
  vertex (⟨SSet.stdSimplex.const 3 0 _, by
    apply (SSet.mem_boundary_iff_notMem_range _).mpr
    exact ⟨1, by simp [SSet.stdSimplex.const]⟩⟩ : tetraBoundary.{u} _⦋0⦌)

private def realizedTetrahedronBoundary : realization.obj tetraBoundary.{u} ≃ₜ
    (simplexPair 3).sub := by
  let f := realization.map (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι
  let h := SimplexCategory.toTopHomeo ⦋3⦌
  have hef := (Topology.realizationSubcomplexClosedEmbedding
    (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex)).isEmbedding
  have hr : range (h ∘ f) = (simplexPair 3).subspace := by
    rw [standardSimplex_boundary_range]
    ext z
    change (¬ ∀ i, 0 < z.weights i) ↔ ∃ i, z.weights i = 0
    push_neg
    exact exists_congr (fun i => ⟨fun hi => le_antisymm hi (z.nonneg i), fun hi => hi.le⟩)
  exact (h.isEmbedding.comp hef).toHomeomorph.trans (Homeomorph.setCongr hr)

private def realizedTwoSphere : realization.obj tetraBoundary.{u} ≃ₜ twoSphere.{u} :=
  let h := realizedTetrahedronBoundary.{u}.trans
    (P202.SpheresDisks.SimplexGeometry.simplexBoundaryHomeomorph 2)
  (h.trans (moveSpherePoint (h tetraVertex.{u}) sphereBasepoint.{u}.down)).trans Homeomorph.ulift.symm

private lemma realizedTwoSphere_point :
    realizedTwoSphere.{u} tetraVertex.{u} = sphereBasepoint.{u} :=
  ULift.ext (moveSpherePoint_apply _ _)

private lemma tetraVertex_mem_skeleton :
    letI := Topology.realizationCWStructure tetraBoundary.{u}
    tetraVertex.{u} ∈ skeleton (realization.obj tetraBoundary.{u}) 0 := by
  letI := Topology.realizationCWStructure tetraBoundary.{u}
  rw [← Int.natCast_zero, P202.Topology.skeletonIndexing 0, ← Topology.realizationSkeletonRange]
  exact simplex_in_realizedSkeleton (by omega) _ default

private theorem tetraBoundary_dim :
    letI := Topology.realizationCWStructure tetraBoundary.{u}
    HasDimensionLE (realization.obj tetraBoundary.{u}) 2 := by
  letI := Topology.realizationCWStructure tetraBoundary.{u}
  apply Set.eq_univ_of_forall
  intro z
  have hz : z ∈ ⋃ (m : ℕ) (c : Cell (realization.obj tetraBoundary.{u}) m),
      openCell (realization.obj tetraBoundary.{u}) m c := by rw [CWStructure.cover]; trivial
  obtain ⟨n, c, hc⟩ := mem_iUnion₂.mp hz
  have hn : n < 3 := by
    by_contra! h
    have hnd := SSet.nonDegenerate_eq_empty_of_hasDimensionLT tetraBoundary.{u} 3 n h
    exact ((Set.eq_empty_iff_forall_notMem.mp hnd) _ c.property)
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨c, hc⟩⟩⟩

/-- Keep the sphere basepoint fixed while moving the chosen homology
representative into the two-skeleton of the cover. -/
theorem sphereIntoTwoSkeleton (E : TopCat.{u}) [CWStructure E] (e : E)
    (he : e ∈ skeleton E 0) (f : BasedMap sphereBasepoint.{u} e) :
    ∃ g : BasedMap sphereBasepoint.{u} e, range g.map ⊆ skeletonLT E 3 ∧
      f.map.Homotopic g.map := by
  let S := realization.obj tetraBoundary.{u}
  letI : CWStructure S := Topology.realizationCWStructure tetraBoundary.{u}
  let H : C(S, twoSphere.{u}) := ⟨realizedTwoSphere, realizedTwoSphere.continuous⟩
  let H' : C(twoSphere.{u}, S) := ⟨realizedTwoSphere.symm, realizedTwoSphere.symm.continuous⟩
  have hb : H' sphereBasepoint.{u} = tetraVertex.{u} :=
    realizedTwoSphere.symm_apply_eq.mpr realizedTwoSphere_point.symm
  obtain ⟨g, hg, hg₀, ⟨hh⟩⟩ := P202.Topology.basedMapIntoSkeleton 2 (f.map.comp H)
    tetraVertex.{u} e tetraBoundary_dim tetraVertex_mem_skeleton he
    ((congrArg f.map realizedTwoSphere_point).trans f.point)
  refine ⟨⟨g.comp H', (congrArg g hb).trans hg₀⟩, ?_, ?_⟩
  · rw [← P202.Topology.skeletonIndexing (X := E) 2]
    rintro _ ⟨z, rfl⟩
    exact hg (mem_range_self (H' z))
  · refine ⟨(hh.toHomotopy.compContinuousMap H').cast ?_ rfl⟩
    ext z
    change f.map (realizedTwoSphere (realizedTwoSphere.symm z)) = f.map z
    rw [Homeomorph.apply_symm_apply]

end SphereApproximation


section PlusAttachments

open CoverHomologySpec SphereHurewiczSpec
open scoped MonoidAlgebra

private theorem bgPoint_in_zeroSkeleton (H : Type u) [Group H] :
    letI : CWStructure (BG H) := Topology.realizationCWStructure (CategoryTheory.nerve (GroupCategory H))
    bgPoint H ∈ skeleton (BG H) 0 := by
  let X := CategoryTheory.nerve (GroupCategory H)
  letI : CWStructure (realization.obj X) := Topology.realizationCWStructure X
  change vertex (X := X) (CategoryTheory.nerveEquiv.symm (groupObject H)) ∈
    skeleton (realization.obj X) 0
  rw [← Int.natCast_zero, P202.Topology.skeletonIndexing 0, ← Topology.realizationSkeletonRange]
  exact simplex_in_realizedSkeleton (by omega) _ default

variable {R : Type u} [Ring R] [(P R).Normal]
  {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
  (t : TwoCellPresentation R κ)
  [CWStructure (BG (G R))] (cw₂ : AttachmentCW (X := BG (G R)) 2 t.attaching)
  (U : BasedUniversalCover t.W t.point)

local notation "p" => U.projection.map
local notation "deckQ" => (MulEquiv.toMonoidHom (MulEquiv.trans t.piOne U.deckEquiv))
local notation "preimage" => (p ⁻¹' cw₂.old.carrier : Set U.space)

private lemma phaseRegular : CoverHomologySpec.IsRegular p deckQ := by
  refine ⟨U.regular.1, ?_⟩
  intro y x x'
  obtain ⟨g, hg, huniq⟩ := U.regular.2 y x x'
  refine ⟨t.piOne.symm g, ?_, ?_⟩
  · change deckFiber p y (U.deckEquiv (t.piOne (t.piOne.symm g))) x = x'
    rwa [t.piOne.apply_symm_apply]
  · intro q hq
    apply t.piOne.injective
    rw [t.piOne.apply_symm_apply]
    exact huniq _ hq

private lemma relativeOnlyTwo (n : ℕ) (hn : n ≠ 2) :
    letI := cw₂.cw
    CategoryTheory.Limits.IsZero ((cellularChains p deckQ cw₂.old).X n) := by
  letI := cw₂.cw
  refine cellularDegreeIsZero p deckQ (phaseRegular t U) cw₂.old n ?_
  intro c
  cases h : cw₂.labels n c with
  | inl e => exact (cw₂.old_label n c).mpr ⟨e, h⟩
  | inr j => exact (hn j.property.symm).elim

private lemma existsTwoCellBasis :
    letI := cw₂.cw
    ∃ b : LiftedBasis p deckQ cw₂.old 2 (P R),
      (∀ j, cw₂.labels 2 (b.cellLabel j).val = .inr ⟨j, rfl⟩) ∧
      ∀ j z, b.lift j (boundaryInclusion 2 z) ∈ preimage := by
  letI := cw₂.cw
  let e := twoCellLabel t cw₂
  -- Use the supplied labels explicitly to avoid selecting an unrelated basis.
  obtain ⟨L, hL⟩ := (CoverHomology.cellularLayers p deckQ (phaseRegular t U) cw₂.old 2).2.1
  obtain ⟨B, hB⟩ := (CoverHomology.cellularLayers p deckQ (phaseRegular t U) cw₂.old 2).1
    (diskOrientation 2) L hL
  let b' : LiftedBasis p deckQ cw₂.old 2 (P R) :=
    ⟨e, fun j => L (e j), fun j => hL (e j), diskOrientation 2, B.reindex e.symm,
      fun j => by simpa only [Module.Basis.reindex_apply, Equiv.symm_symm] using hB (e j)⟩
  have he (j : P R) : cw₂.labels 2 (b'.cellLabel j).val = .inr ⟨j, rfl⟩ :=
    (cw₂.labels 2).apply_symm_apply _
  refine ⟨b', he, fun j z => ?_⟩
  change p (b'.lift j (boundaryInclusion 2 z)) ∈ cw₂.old.carrier
  rw [show p (b'.lift j (boundaryInclusion 2 z)) =
    characteristic t.W 2 (e j).val (boundaryInclusion 2 z) from
      DFunLike.congr_fun (b'.projects j) (boundaryInclusion 2 z)]
  have hchart := cw₂.new_chart (e j).val j (he j)
  change cw₂.cw.characteristic 2 (e j).val (boundaryInclusion 2 z) ∈ _
  rw [hchart, cw₂.old_carrier]
  exact ⟨t.attaching j z, (cell_boundary (fun _ : P R => diskBoundary 2) t.attaching j z).symm⟩

private lemma preimagePointedEquiv (hc : PlusCellModelSpec.twoCellCover.{u})
    (hκ : EdgeFormula κ) :
    letI := cw₂.cw
    Nonempty (BasedHomotopyEquiv (bgPoint (P R)) (⟨U.point, base_mem_preimage t cw₂ U⟩ : preimage)) := by
  letI := cw₂.cw
  have := U.simplyConnected
  obtain ⟨_, _, _, ⟨b⟩, _⟩ := hc R κ hκ t U.space U.point U.projection U.regular.1
  let e := (pullbackAsPreimage t.incl p cw₂.oldEmbedding.isEmbedding).trans
    (Homeomorph.setCongr (congrArg (Set.preimage p) cw₂.old_carrier.symm))
  exact ⟨transportPointedEquivalence (Y := TopCat.of (CoverPullback t.incl p))
    (Z := TopCat.of preimage) b e (Subtype.ext rfl)⟩

private lemma firstAttachingSpheres
    (h₁ : letI := cw₂.cw; Subsingleton ((integralHomology 1).obj (TopCat.of preimage)))
    (h₀ : letI := cw₂.cw; t.point ∈ skeleton t.W 0) :
    letI := cw₂.cw
    ∀ (b : LiftedBasis p deckQ cw₂.old 2 (P R))
      (hb : ∀ j z, b.lift j (boundaryInclusion 2 z) ∈ preimage),
    ∃ (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj twoSphere.{u})
      (s : P R → BasedMap sphereBasepoint.{u} U.point),
      (∀ j, range (s j).map ⊆ p ⁻¹' skeletonLT t.W 3) ∧
      ∀ j, toRelativeH₂ U.space preimage
          ((integralHomology 2).map (TopCat.ofHom (s j).map) (ω 1)) =
        (relativeIntegralHomology 2).map (diskPairMap (b.lift j) (hb j)) (b.orientation 1) := by
  classical
  letI := cw₂.cw
  letI := CoverHomology.liftedCWStructure p U.regular.1
  have := U.simplyConnected
  intro b hb
  let c (j : P R) := (relativeIntegralHomology 2).map (diskPairMap (b.lift j) (hb j)) (b.orientation 1)
  obtain ⟨ω, s, hs⟩ := liftRelativeClassesToSpheres U.space U.point preimage h₁ c
  have he : U.point ∈ skeleton U.space 0 := by
    rw [← Int.natCast_zero, P202.Topology.skeletonIndexing 0,
      CoverHomology.liftedCellStructure_skeleton p U.regular.1]
    change p U.point ∈ skeletonLT t.W 1
    rw [U.projection.point, ← P202.Topology.skeletonIndexing (X := t.W) 0]
    exact h₀
  choose s' hsk hhom using fun j => sphereIntoTwoSkeleton U.space U.point he (s j)
  refine ⟨ω, s', ?_, fun j => ?_⟩
  · intro j
    rw [← CoverHomology.liftedCellStructure_skeleton p U.regular.1]
    exact hsk j
  · obtain ⟨H⟩ := hhom j
    have hm : (integralHomology 2).map (TopCat.ofHom (s j).map) =
        (integralHomology 2).map (TopCat.ofHom (s' j).map) :=
      (P202.PrismHomotopy.homology ℤ ℤ H 2).1
    rw [← hm]
    exact hs j

end PlusAttachments


section NestedSubcomplex

variable {X : TopCat.{u}} [CWStructure X] {J : Type u} {n : ℕ}
  {a : J → C(Sphere n, X)} (cw : AttachmentCW n a) (A : Subcomplex X)

local notation "W" => (Attached (fun _ : J => n) a)
local notation "incl" => (inclusion (fun _ : J => n) a)

private def oldCellsInAttachment (m : ℕ) :
    letI := cw.cw
    Set (Cell W m) :=
  {c | ∃ d ∈ A.cells m, cw.labels m c = .inl d}

private lemma chartForOldCell (m : ℕ) {c : cw.cw.Cell m} {d : Cell X m}
    (hd : cw.labels m c = .inl d) :
    letI := cw.cw
    openCell W m c = incl '' openCell X m d := by
  letI := cw.cw
  change range (cw.cw.characteristic m c ∘ interiorInclusion m) = _
  rw [cw.old_chart m c d hd, openCell, ← Set.range_comp]
  rfl

private lemma carrierOfOldCells :
    letI := cw.cw
    (⋃ (m : ℕ) (c : oldCellsInAttachment cw A m), openCell W m c.val) = incl '' A.carrier := by
  letI := cw.cw
  ext z
  constructor
  · intro hz
    obtain ⟨m, ⟨c, d, hd, hlabel⟩, hz⟩ := mem_iUnion₂.mp hz
    rw [chartForOldCell cw m hlabel] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, mem_iUnion₂.mpr ⟨m, ⟨d, hd⟩, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, ⟨d, hd⟩, hx⟩ := mem_iUnion₂.mp hx
    let c := (cw.labels m).symm (.inl d)
    have hc : cw.labels m c = .inl d := (cw.labels m).apply_symm_apply _
    refine mem_iUnion₂.mpr ⟨m, ⟨c, d, hd, hc⟩, ?_⟩
    rw [chartForOldCell cw m hc]
    exact ⟨x, hx, rfl⟩

/-- Preserve a closed subcomplex of the old space as a subcomplex after
adjoining cells. -/
def attachedSubcomplex :
    letI := cw.cw
    Subcomplex W := by
  letI := cw.cw
  refine ⟨oldCellsInAttachment cw A, ?_⟩
  rintro m c ⟨d, hd, hc⟩
  rw [carrierOfOldCells cw A, chartForOldCell cw m hc]
  exact closure_minimal (Set.image_mono (Subset.trans subset_closure (A.contains_closures m d hd)))
    (cw.oldEmbedding.isClosedMap _ (P202.Topology.subcomplexClosed A))

theorem attachedSubcomplex_carrier :
    letI := cw.cw
    (attachedSubcomplex cw A).carrier = incl '' A.carrier :=
  carrierOfOldCells cw A

end NestedSubcomplex

/-- For a map inducing an isomorphism on fundamental groups, the pullback of
the universal cover is itself the based universal cover. -/
theorem universalCoverComparison {X Y : TopCat.{u}} [CWStructure X]
    [PathConnectedSpace X] {x : X} {y : Y} (i : BasedMap x y)
    (U : BasedUniversalCover X x) (V : BasedUniversalCover Y y)
    (hi : Function.Bijective i.induced) :
    ∃ F : U.space ≃ₜ CoverPullback i.map V.projection.map,
      F U.point = pullbackPoint i V.projection ∧
      ∀ z, pullbackProjection i.map V.projection.map (F z) = U.projection.map z := by
  have := U.simplyConnected
  have := V.simplyConnected
  obtain ⟨hpath, hsemi⟩ := Topology.cwCoveringConditions X
  have hbot : U.projection.induced.range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, rfl⟩
    simp [Subsingleton.elim g 1]
  have hker : i.induced.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr hi.injective
  have hG := Topology.pullbackClassification i V.projection V.regular.1 hi.surjective
  have hF := P202.Topology.CoveringClassification.canonicalRepresentative
    U.space X hsemi U.point x U.projection U.regular.1
  rw [hker] at hG
  rw [hbot] at hF
  obtain ⟨G, hG, hG'⟩ := hG
  obtain ⟨F, hF, hF'⟩ := hF
  refine ⟨F.trans G.symm, ?_, fun z => ?_⟩
  · exact G.symm_apply_eq.mpr (hF.trans hG.symm)
  · change pullbackProjection i.map V.projection.map (G.symm (F z)) = U.projection.map z
    rw [← hF' z, ← hG' (G.symm (F z)), G.apply_symm_apply]

section ThirdAttachment

open private attached_pathConnected from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation

open SphereHurewiczSpec CoverHomologySpec
open KTheoryFoundations.Topology.DiskFamily

variable {R : Type u} [Ring R] [(P R).Normal]
  {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
  (t : TwoCellPresentation R κ)
  (U : BasedUniversalCover t.W t.point)
  (s : P R → BasedMap sphereBasepoint.{u} U.point)

private def projectedSpheres (j : P R) : C(Sphere 3, t.W) :=
  U.projection.map.comp ((s j).map.comp ⟨ULift.up, continuous_uliftUp⟩)

private abbrev plusSpace : TopCat.{u} :=
  TopCat.of (Attached (fun _ : P R => 3) (projectedSpheres t U s))

private abbrev plusIncl : C(t.W, plusSpace t U s) :=
  inclusion (fun _ : P R => 3) (projectedSpheres t U s)

private theorem plusPathConnected : PathConnectedSpace (plusSpace t U s) := by
  have := twoCellPathConnected t
  exact attached_pathConnected _ (projectedSpheres t U s) (fun _ => sphereBasepoint.{u}.down)

private theorem plusFundamentalGroup :
    ∃ e : Q R ≃* Pi1 (plusSpace t U s) (plusIncl t U s t.point),
      ∀ q, e q = (PointedMap.mk (plusIncl t U s) rfl).induced (t.piOne q) := by
  have := twoCellPathConnected t
  obtain ⟨e, he⟩ := Topology.attachedHigherCellFamily (fun _ : P R => 3)
    (fun _ => le_rfl) (projectedSpheres t U s) t.point
  exact ⟨t.piOne.trans e, fun q => he (t.piOne q)⟩

private def thirdAttachment [CWStructure t.W]
    (h : ∀ j, range (s j).map ⊆ U.projection.map ⁻¹' skeletonLT t.W 3) :
    AttachmentCW (X := t.W) 3 (projectedSpheres t U s) :=
  cwOfAttached (X := t.W) (projectedSpheres t U s) (fun j _ ⟨z, hz⟩ =>
    hz ▸ h j (mem_range_self (ULift.up z)))

end ThirdAttachment


section RelativeLiftBasis

open CoverHomologySpec
open scoped MonoidAlgebra

/-- Give the cellular basis determined by the prescribed lifts and orientation. -/
theorem chosenLiftBasis {Y E : TopCat.{u}} [CWStructure Y]
    {D J : Type u} [Group D] (p : C(E, Y)) (a : D →* deck p)
    (h : CoverHomologySpec.IsRegular p a) (A : Subcomplex Y) (n : ℕ)
    (e : J ≃ {c : Cell Y n // c ∉ A.cells n})
    (L : J → C(Disk n, E))
    (hL : ∀ j, p.comp (L j) = characteristic Y n (e j).val)
    (ω : ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} n) (n : ℤ)) :
    ∃ b : LiftedBasis p a A n J, b.cellLabel = e ∧ b.lift = L ∧ b.orientation = ω := by
  let L' := fun c => L (e.symm c)
  have hL' c : p.comp (L' c) = characteristic Y n c.val := by
    dsimp [L']
    rw [hL, e.apply_symm_apply]
  obtain ⟨B, hB⟩ := (CoverHomology.cellularLayers p a h A n).1 ω L' hL'
  refine ⟨⟨e, L, hL, ω, B.reindex e.symm, ?_⟩, rfl, rfl, rfl⟩
  intro j
  have he : L' (e j) = L j := congrArg L (e.symm_apply_apply j)
  simpa only [Module.Basis.reindex_apply, Equiv.symm_symm, he] using hB (e j)

/-- Orient a three-disk so the connecting map sends its generator to the
specified fundamental class of the boundary two-sphere. -/
def threeDiskOrientation (ω : ℤ ≃ₗ[ℤ]
    (integralHomology 2).obj SphereHurewiczSpec.twoSphere.{u}) :
    ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} 3) 3 :=
  let φ := P202.Homology.CellularDegrees.ConnectingBridge.referenceBoundarySphereHomeomorph.{u} 2
  let C := P202.Homology.CellularDegrees.ConnectingBridge.referenceDiskConnectingIso ℤ ℤ 2 (by decide)
  ω.trans (((integralHomology 2).mapIso (TopCat.isoOfHomeo φ)).symm.toLinearEquiv.trans
    C.symm.toLinearEquiv)

open private sphere_pathConnected from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

/-- Prescribing a lift of the attaching sphere prescribes the lift of its
characteristic three-disk. -/
theorem liftThreeDiskWithBoundary {Y E : TopCat.{u}} [CWStructure Y]
    (p : C(E, Y)) (hp : Covering p) (c : Cell Y 3) (g : C(Sphere 3, E))
    (h : ∀ z : Sphere 3, p (g z) = characteristic Y 3 c (boundaryInclusion 3 z)) :
    ∃ L : C(Disk 3, E), p.comp L = characteristic Y 3 c ∧
      ∀ z, L (boundaryInclusion 3 z) = g z := by
  let z := SphereHurewiczSpec.sphereBasepoint.{u}.down
  haveI : PathConnectedSpace (Sphere 3) := sphere_pathConnected _ (by decide)
  obtain ⟨L, ⟨hz, hL⟩, _⟩ := CoverHomology.characteristicLifts p hp 3 c
    (boundaryInclusion 3 z) (g z) (h z)
  refine ⟨L, hL, ?_⟩
  exact congrFun ((P202.Topology.covering_to_library hp).eq_of_comp_eq
    (L.continuous.comp (diskBoundary 3).continuous) g.continuous
    (funext (fun q => (DFunLike.congr_fun hL (boundaryInclusion 3 q)).trans (h q).symm))
    z hz)

end RelativeLiftBasis


section AttachedRelativeLabels

variable {X : TopCat.{u}} [CWStructure X] {J : Type u} {n : ℕ}
  {a : J → C(Sphere n, X)} (cw : AttachmentCW n a) (A : Subcomplex X)

local notation "W" => (Attached (fun _ : J => n) a)

private lemma nonOldLabel (m : ℕ) (c : cw.cw.Cell m) :
    letI := cw.cw
    c ∉ (attachedSubcomplex cw A).cells m ↔
      Sum.elim (fun d => d ∉ A.cells m) (fun _ => True) (cw.labels m c) := by
  letI := cw.cw
  change (¬ ∃ d ∈ A.cells m, cw.labels m c = .inl d) ↔ _
  cases h : cw.labels m c <;> simp [h]

/-- Enumerate the relative cells after a further attachment, keeping the
earlier relative cells and the new disks as separate summands. -/
def attachedRelativeLabels (m : ℕ) :
    letI := cw.cw
    {c : Cell W m // c ∉ (attachedSubcomplex cw A).cells m} ≃
      ({d : Cell X m // d ∉ A.cells m} ⊕ {j : J // n = m}) := by
  letI := cw.cw
  exact ((cw.labels m).subtypeEquiv (nonOldLabel cw A m)).trans
    (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeUnivEquiv fun _ => trivial)))

private lemma attachedRelativeLabels_symm_inl (m : ℕ)
    (d : {d : Cell X m // d ∉ A.cells m}) :
    cw.labels m ((attachedRelativeLabels cw A m).symm (.inl d)).val = .inl d.val := by
  change cw.labels m ((cw.labels m).symm (.inl d.val)) = _
  exact (cw.labels m).apply_symm_apply _

private lemma attachedRelativeLabels_symm_inr (m : ℕ) (j : {j : J // n = m}) :
    cw.labels m ((attachedRelativeLabels cw A m).symm (.inr j)).val = .inr j := by
  change cw.labels m ((cw.labels m).symm (.inr j)) = _
  exact (cw.labels m).apply_symm_apply _

end AttachedRelativeLabels

open CoverHomologySpec (IsRegular) in
private lemma coveringAction_reindex {D G : Type u} [Group D] [Group G]
    {E Y : TopCat.{u}} (p : C(E, Y)) (a : G →* deck p) (h : IsRegular p a) (e : D ≃* G) :
    IsRegular p (a.comp e.toMonoidHom) := by
  refine ⟨h.1, fun y x x' => ?_⟩
  obtain ⟨g, hg, hu⟩ := h.2 y x x'
  refine ⟨e.symm g, ?_, ?_⟩
  · change deckFiber p y (a (e (e.symm g))) x = x'
    rwa [e.apply_symm_apply]
  · intro r hr
    apply e.injective
    rw [e.apply_symm_apply]
    exact hu _ hr

section ThreeCellBasis

open CoverHomologySpec SphereHurewiczSpec
open scoped MonoidAlgebra

variable {R : Type u} [Ring R] [(P R).Normal]
  {κ : G R ≃* FundamentalGroup (BG (G R)) (bgPoint (G R))}
  (t : TwoCellPresentation R κ) [CWStructure (BG (G R))]
  (cw₂ : AttachmentCW (X := BG (G R)) 2 t.attaching)
  (U : BasedUniversalCover t.W t.point)
  (s : P R → BasedMap sphereBasepoint.{u} U.point)

variable (cw₃ : @AttachmentCW t.W cw₂.cw (P R) 3 (projectedSpheres t U s))

local notation "A" => (attachedSubcomplex cw₃ cw₂.old)
local notation "p" => U.projection.map
local notation "a₂" => (MulEquiv.toMonoidHom (MulEquiv.trans t.piOne U.deckEquiv))

private lemma stageTwoOld (m : ℕ) (hm : m ≠ 2) (c : cw₂.cw.Cell m) :
    letI := cw₂.cw
    c ∈ cw₂.old.cells m := by
  letI := cw₂.cw
  cases h : cw₂.labels m c with
  | inl d => exact (cw₂.old_label m c).mpr ⟨d, h⟩
  | inr d => exact (hm d.property.symm).elim

private lemma finalOnlyTwoThree (m : ℕ) (h₂ : m ≠ 2) (h₃ : m ≠ 3)
    : letI : CWStructure t.W := cw₂.cw
      letI := cw₃.cw
      ∀ c : cw₃.cw.Cell m, c ∈ Subcomplex.cells A m := by
  letI := cw₂.cw
  letI := cw₃.cw
  intro c
  by_contra hc
  cases h : cw₃.labels m c with
  | inl d =>
    have hd : d ∉ cw₂.old.cells m := by
      have hh := (nonOldLabel cw₃ cw₂.old m c).mp hc
      rwa [h] at hh
    exact hd (stageTwoOld t cw₂ m h₂ d)
  | inr j => exact h₃ j.property.symm

private def finalTwoLabel
    (b : letI := cw₂.cw; LiftedBasis p a₂ cw₂.old 2 (P R)) :
    letI := cw₂.cw
    letI := cw₃.cw
    P R ≃ {c : Cell (plusSpace t U s) 2 // c ∉ Subcomplex.cells A 2} := by
  letI := cw₂.cw
  letI := cw₃.cw
  letI : IsEmpty {j : P R // 3 = 2} := ⟨fun j => by omega⟩
  exact b.cellLabel.trans ((Equiv.sumEmpty _ _).symm.trans
    (attachedRelativeLabels cw₃ cw₂.old 2).symm)

private lemma finalTwoLabel_apply
    (b : letI := cw₂.cw; LiftedBasis p a₂ cw₂.old 2 (P R)) (j : P R) :
    letI := cw₂.cw
    letI := cw₃.cw
    cw₃.labels 2 ((finalTwoLabel t cw₂ U s cw₃ b) j).val = .inl (b.cellLabel j).val := by
  letI : CWStructure t.W := cw₂.cw
  exact attachedRelativeLabels_symm_inl cw₃ cw₂.old 2 (b.cellLabel j)

private def finalThreeLabel :
    letI := cw₂.cw
    letI := cw₃.cw
    P R ≃ {c : Cell (plusSpace t U s) 3 // c ∉ Subcomplex.cells A 3} := by
  letI := cw₂.cw
  letI := cw₃.cw
  letI : IsEmpty {d : Cell t.W 3 // d ∉ cw₂.old.cells 3} :=
    ⟨fun d => d.property (stageTwoOld t cw₂ 3 (by decide) d.val)⟩
  exact (Equiv.subtypeUnivEquiv (fun _ : P R => (rfl : 3 = 3))).symm.trans
    ((Equiv.emptySum _ _).symm.trans (attachedRelativeLabels cw₃ cw₂.old 3).symm)

private lemma finalThreeLabel_apply (j : P R) :
    letI := cw₂.cw
    letI := cw₃.cw
    cw₃.labels 3 (finalThreeLabel t cw₂ U s cw₃ j).val = .inr ⟨j, rfl⟩ := by
  letI : CWStructure t.W := cw₂.cw
  exact attachedRelativeLabels_symm_inr cw₃ cw₂.old 3 ⟨j, rfl⟩

variable (V : BasedUniversalCover (plusSpace t U s) (plusIncl t U s t.point))
  (k : C(U.space, V.space))

private lemma finalTwoDiskProjects
    (hk : V.projection.map.comp k = (plusIncl t U s).comp U.projection.map)
    (b : letI := cw₂.cw; LiftedBasis p a₂ cw₂.old 2 (P R)) (j : P R) :
    letI : CWStructure t.W := cw₂.cw
    letI := cw₃.cw
    V.projection.map.comp (k.comp (b.lift j)) =
      characteristic (plusSpace t U s) 2 ((finalTwoLabel t cw₂ U s cw₃ b) j).val := by
  letI : CWStructure t.W := cw₂.cw
  letI := cw₃.cw
  let e₂ := finalTwoLabel t cw₂ U s cw₃ b
  have hc := cw₃.old_chart 2 (e₂ j).val (b.cellLabel j).val
    (finalTwoLabel_apply t cw₂ U s cw₃ b j)
  change V.projection.map.comp (k.comp (b.lift j)) = cw₃.cw.characteristic 2 (e₂ j).val
  rw [hc, ← ContinuousMap.comp_assoc, hk, ContinuousMap.comp_assoc, b.projects]

private lemma finalThreeDiskLifts
    (hk : V.projection.map.comp k = (plusIncl t U s).comp U.projection.map) (j : P R) :
    letI : CWStructure t.W := cw₂.cw
    letI := cw₃.cw
    ∃ L : C(Disk 3, V.space),
      V.projection.map.comp L =
        characteristic (plusSpace t U s) 3 (finalThreeLabel t cw₂ U s cw₃ j).val ∧
      ∀ z, L (boundaryInclusion 3 z) = k ((s j).map (ULift.up z)) := by
  letI : CWStructure t.W := cw₂.cw
  letI := cw₃.cw
  let c := (finalThreeLabel t cw₂ U s cw₃ j).val
  let g := k.comp ((s j).map.comp
    (⟨ULift.up, continuous_uliftUp⟩ : C(Sphere 3, twoSphere.{u})))
  apply liftThreeDiskWithBoundary V.projection.map V.regular.1 c g
  intro z
  have hc := cw₃.new_chart c j (finalThreeLabel_apply t cw₂ U s cw₃ j)
  change V.projection.map (k ((s j).map (ULift.up z))) =
    cw₃.cw.characteristic 3 c (boundaryInclusion 3 z)
  rw [hc]
  exact (DFunLike.congr_fun hk ((s j).map (ULift.up z))).trans
    (cell_boundary (fun _ : P R => diskBoundary 3) (projectedSpheres t U s) j z).symm

private theorem finalTwoBasis
    (hk : V.projection.map.comp k = (plusIncl t U s).comp U.projection.map)
    (π : Q R ≃* Pi1 (plusSpace t U s) (plusIncl t U s t.point))
    (b : letI := cw₂.cw; LiftedBasis p a₂ cw₂.old 2 (P R)) :
    letI : CWStructure t.W := cw₂.cw
    letI := cw₃.cw
    let a := (π.trans V.deckEquiv).toMonoidHom
    ∃ b₂ : LiftedBasis V.projection.map a A 2 (P R),
      b₂.lift = (fun j => k.comp (b.lift j)) ∧ b₂.orientation = b.orientation := by
  letI : CWStructure t.W := cw₂.cw
  letI := cw₃.cw
  let a := (π.trans V.deckEquiv).toMonoidHom
  have hr : CoverHomologySpec.IsRegular V.projection.map a :=
    coveringAction_reindex V.projection.map V.deckEquiv.toMonoidHom V.regular π
  obtain ⟨B, _, hL, hω⟩ := chosenLiftBasis V.projection.map a hr A 2
    (finalTwoLabel t cw₂ U s cw₃ b) (fun j => k.comp (b.lift j))
    (finalTwoDiskProjects t cw₂ U s cw₃ V k hk b) b.orientation
  exact ⟨B, hL, hω⟩

private theorem finalThreeBasis
    (hk : V.projection.map.comp k = (plusIncl t U s).comp U.projection.map)
    (π : Q R ≃* Pi1 (plusSpace t U s) (plusIncl t U s t.point))
    (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj twoSphere.{u}) :
    letI : CWStructure t.W := cw₂.cw
    letI := cw₃.cw
    let a := (π.trans V.deckEquiv).toMonoidHom
    ∃ b₃ : LiftedBasis V.projection.map a A 3 (P R),
      b₃.cellLabel = finalThreeLabel t cw₂ U s cw₃ ∧
      b₃.orientation = threeDiskOrientation ω ∧
      ∀ j z, b₃.lift j (boundaryInclusion 3 z) = k ((s j).map (ULift.up z)) := by
  classical
  letI : CWStructure t.W := cw₂.cw
  letI := cw₃.cw
  let a := (π.trans V.deckEquiv).toMonoidHom
  have hr : CoverHomologySpec.IsRegular V.projection.map a :=
    coveringAction_reindex V.projection.map V.deckEquiv.toMonoidHom V.regular π
  choose L hL hs using fun j => finalThreeDiskLifts t cw₂ U s cw₃ V k hk j
  obtain ⟨B, hlabel, hB, hω⟩ := chosenLiftBasis V.projection.map a hr A 3
    (finalThreeLabel t cw₂ U s cw₃) L hL (threeDiskOrientation ω)
  refine ⟨B, hlabel, hω, ?_⟩
  intro j z
  exact (congrArg (fun (M : P R → C(Disk 3, V.space)) => M j (boundaryInclusion 3 z)) hB).trans
    (hs j z)

end ThreeCellBasis


section ConnectingOnClasses

open P202Specs.SingularChains P202Specs.ChainLES
open scoped MonoidAlgebra

private lemma connecting_class {B : Type*} [Ring B]
    {S : ShortComplex (ChainComplex (ModuleCat.{u} B) ℤ)}
    (hS : S.ShortExact) {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j)
    (z : S.X₃.cycles i) (w : S.X₁.cycles j) (x : S.X₂.X i)
    (hx : S.g.f i x = S.X₃.iCycles i z)
    (hw : S.f.f j (S.X₁.iCycles j w) = S.X₂.d i j x) :
    hS.δ i j hij (S.X₃.homologyπ i z) = S.X₁.homologyπ j w := by
  have hz : S.X₃.d i j (S.X₃.iCycles i z) = 0 :=
    congrArg (fun (f : S.X₃.cycles i ⟶ S.X₃.X j) => f z) (S.X₃.iCycles_d i j)
  have he := hS.δ_apply i j hij (S.X₃.iCycles i z) hz x hx
    (S.X₁.iCycles j w) hw ((ComplexShape.down ℤ).next j) rfl
  have hz' : S.X₃.cyclesMk (S.X₃.iCycles i z) j ((ComplexShape.down ℤ).next_eq' hij) hz = z := by
    apply (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).mp inferInstance
    exact S.X₃.i_cyclesMk _ _ _ _
  have hw' : S.X₁.cyclesMk (S.X₁.iCycles j w) ((ComplexShape.down ℤ).next j) rfl
      (hS.d_eq_zero_of_f_eq_d_apply i j x (S.X₁.iCycles j w) hw _) = w := by
    apply (ModuleCat.mono_iff_injective (S.X₁.iCycles j)).mp inferInstance
    exact S.X₁.i_cyclesMk _ _ _ _
  change hS.δ i j hij (S.X₃.homologyπ i
    (S.X₃.cyclesMk (S.X₃.iCycles i z) j ((ComplexShape.down ℤ).next_eq' hij) hz)) =
    S.X₁.homologyπ j (S.X₁.cyclesMk (S.X₁.iCycles j w) _ rfl _) at he
  simpa only [hz', hw'] using he

private abbrev integralRestriction (D : Type u) [Group D] :
    ModuleCat.{u} ℤ[D] ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℤ[D])

private abbrev forgetCoverChains (D : Type u) [Group D] :=
  (integralRestriction D).mapHomologicalComplex (ComplexShape.down ℤ)

private lemma restrictedHomology_natural {D : Type u} [Group D]
    {K L : ChainComplex (ModuleCat.{u} ℤ[D]) ℤ} (f : K ⟶ L) (i : ℤ) :
    homologyMap ((forgetCoverChains D).map f) i ≫ (CoverHomology.integralHomologyIso L i).hom =
      (CoverHomology.integralHomologyIso K i).hom ≫ (integralRestriction D).map (homologyMap f i) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ i).map f) (integralRestriction D)

private abbrev mapIntoCoverHomology {D : Type u} [Group D]
    {C : ChainComplex (ModuleCat.{u} ℤ) ℤ} {K : ChainComplex (ModuleCat.{u} ℤ[D]) ℤ}
    (f : C ⟶ (forgetCoverChains D).obj K) (i : ℤ) :=
  homologyMap f i ≫ (CoverHomology.integralHomologyIso K i).hom

private lemma coverHomology_class_of_cycle {D : Type u} [Group D]
    {C : ChainComplex (ModuleCat.{u} ℤ) ℤ} {K : ChainComplex (ModuleCat.{u} ℤ[D]) ℤ}
    (f : C ⟶ (forgetCoverChains D).obj K) (i : ℤ) (z : C.cycles i) :
    ∃ z' : K.cycles i, K.iCycles i z' = f.f i (C.iCycles i z) ∧
      K.homologyπ i z' = mapIntoCoverHomology f i (C.homologyπ i z) := by
  let V := integralRestriction D
  let S := K.sc i
  let T := S.leftHomologyData.map V
  let y := cyclesMap f i z
  let y' : K.cycles i := T.cyclesIso.hom y
  refine ⟨y', ?_, ?_⟩
  · have h₁ := congrArg (fun f => f y) T.cyclesIso_hom_comp_i
    have h₂ := congrArg (fun g => g z) (cyclesMap_i f i)
    exact h₁.trans h₂
  · have h₁ := congrArg (fun f => f y) T.homologyπ_comp_homologyIso_hom
    have h₂ := congrArg (fun g => g z) (homologyπ_naturality f i)
    change homologyMap f i (C.homologyπ i z) = (S.map V).homologyπ y at h₂
    change K.homologyπ i y' =
      (CoverHomology.integralHomologyIso K i).hom (homologyMap f i (C.homologyπ i z))
    change T.homologyIso.hom ((S.map V).homologyπ y) = V.map S.leftHomologyπ y' at h₁
    have h₃ : K.homologyπ i y' =
        V.map S.leftHomologyIso.hom (V.map S.leftHomologyπ y') :=
      congrArg (fun g => g y') (V.map_comp S.leftHomologyπ S.leftHomologyIso.hom)
    rw [h₃, ← h₁, ← h₂]
    change _ = (S.mapHomologyIso V).hom _
    rw [S.leftHomologyData.mapHomologyIso_eq V,
      ShortComplex.LeftHomologyData.homologyIso_leftHomologyData]
    rfl

/-- The connecting morphism is natural on integral cycles mapping to group-ring
chains, when the two comparison maps commute on the ends of the short exact
rows after restricting scalars. -/
private theorem connecting_restrictScalars {D : Type u} [Group D]
    {S : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℤ)}
    {T : ShortComplex (ChainComplex (ModuleCat.{u} ℤ[D]) ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (f₁ : S.X₁ ⟶ (forgetCoverChains D).obj T.X₁)
    (f₂ : S.X₂ ⟶ (forgetCoverChains D).obj T.X₂)
    (f₃ : S.X₃ ⟶ (forgetCoverChains D).obj T.X₃)
    (hf : S.f ≫ f₂ = f₁ ≫ (forgetCoverChains D).map T.f)
    (hg : S.g ≫ f₃ = f₂ ≫ (forgetCoverChains D).map T.g)
    {i j : ℤ} (hij : (ComplexShape.down ℤ).Rel i j) (z : S.X₃.homology i) :
    hT.δ i j hij (mapIntoCoverHomology f₃ i z) =
      mapIntoCoverHomology f₁ j (hS.δ i j hij z) := by
  obtain ⟨z₀, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance z
  have hgS : Epi (S.g.f i) := ((shortExact_iff_degreewise_shortExact _).mp hS i).epi_g
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).mp hgS (S.X₃.iCycles i z₀)
  have hd : S.g.f j (S.X₂.d i j c) = 0 := by
    have hh := congrArg (fun g => g c) (S.g.comm i j)
    change S.X₃.d i j (S.g.f i c) = S.g.f j (S.X₂.d i j c) at hh
    rw [hc] at hh
    exact hh.symm.trans (congrArg (fun (f : S.X₃.cycles i ⟶ S.X₃.X j) => f z₀) (S.X₃.iCycles_d i j))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((shortExact_iff_degreewise_shortExact _).mp hS j).exact _ hd
  change S.f.f j b = S.X₂.d i j c at hb
  let w := S.X₁.cyclesMk b ((ComplexShape.down ℤ).next j) rfl
    (hS.d_eq_zero_of_f_eq_d_apply i j c b hb _)
  have hw : S.X₁.iCycles j w = b := S.X₁.i_cyclesMk _ _ _ _
  have hδ := connecting_class hS hij z₀ w c hc (by rw [hw, hb])
  obtain ⟨z', hz', hzclass⟩ := coverHomology_class_of_cycle f₃ i z₀
  obtain ⟨w', hw', hwclass⟩ := coverHomology_class_of_cycle f₁ j w
  rw [hδ, ← hwclass, ← hzclass]
  apply connecting_class hT hij z' w' (f₂.f i c)
  · have hh := congrArg (fun F => F.f i c) hg
    change f₃.f i (S.g.f i c) = T.g.f i (f₂.f i c) at hh
    rw [hc, ← hz'] at hh
    exact hh.symm
  · have hh := congrArg (fun F => F.f j (S.X₁.iCycles j w)) hf
    change f₂.f j (S.f.f j (S.X₁.iCycles j w)) = T.f.f j (f₁.f j (S.X₁.iCycles j w)) at hh
    rw [← hw', hw, hb] at hh
    exact hh.symm.trans (congrArg (fun g => g c) (f₂.comm i j)).symm

end ConnectingOnClasses


section StageHomology

open CoverHomologySpec FilteredChainComparisonSpec P202Specs.SingularChains
open scoped MonoidAlgebra

open private coverFiltration stageIntegralIso integralScalarsIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
open private transition homology_dies_at_stage transition_self transition_succ
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.FilteredChainComparison

private lemma mapIntoCoverHomology_postcomp {D : Type u} [Group D]
    {C : ChainComplex (ModuleCat.{u} ℤ) ℤ} {K L : ChainComplex (ModuleCat.{u} ℤ[D]) ℤ}
    (f : C ⟶ (forgetCoverChains D).obj K) (g : K ⟶ L) (i : ℤ) :
    mapIntoCoverHomology (f ≫ (forgetCoverChains D).map g) i =
      mapIntoCoverHomology f i ≫ (integralRestriction D).map (homologyMap g i) := by
  simp only [mapIntoCoverHomology, homologyMap_comp, Category.assoc]
  rw [restrictedHomology_natural]

private theorem coverH₂_inject_from_stage_three
    {Y E : TopCat.{u}} [CWStructure Y] {D : Type u} [Group D]
    (p : C(E, Y)) (a : D →* deck p) (h : CoverHomologySpec.IsRegular p a) (A : Subcomplex Y)
    (h₃ : IsZero ((cellularChains p a A).X 3)) :
    Function.Injective (homologyMap
      (stageToTotalMap p a (skeletonLT Y 3) A.carrier) 2) := by
  let F := coverFiltration p a A h.1
  have step : ∀ m : ℕ, 3 ≤ m → Mono (homologyMap (F.step m) 2) := by
    intro m hm
    have hz : IsZero ((F.layer m).homology 3) := by
      by_cases hEq : m = 3
      · subst m
        exact h₃
      · exact (CoverHomology.cellularLayers p a h A m).2.2 3 (by omega)
    have hex := shortExact_of_degreewise_shortExact _ (F.sequence_exact m)
    exact (hex.homology_exact₁ 3 2 (by simp)).mono_g (hz.eq_of_src _ _)
  have hm : ∀ m, ∀ h : 3 ≤ m, Mono (homologyMap (transition F h) 2) := by
    intro m h
    induction m, h using Nat.le_induction with
    | base =>
      rw [transition_self, homologyMap_id]
      infer_instance
    | succ n hn ih =>
      rw [transition_succ F hn, homologyMap_comp]
      have := step n hn
      infer_instance
  let M := homologyMap (F.incl 3) 2
  change Function.Injective M
  intro x y hxy
  have hzero : M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨m, h, he⟩ := homology_dies_at_stage F 2 3 (x - y) hzero
  have hinj := (ModuleCat.mono_iff_injective _).mp (hm m h)
  apply sub_eq_zero.mp
  apply hinj
  rw [he, map_zero]

private def totalChainRestrictionIso {Y E : TopCat.{u}}
    {D : Type u} [Group D] (p : C(E, Y)) (a : D →* deck p) (A : Set Y) :
    (forgetCoverChains D).obj (singularChains p a A) ≅ ordinary ℤ ℤ (liftedPair p A) :=
  let ρ := (Functor.mapEnd (liftedPair p A) integralRelativeFunctor).comp (liftedPairAction p a A)
  Hom.isoOfComponents (fun i => integralScalarsIso (degreeAction ρ i)) (by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

private lemma stageToTotal_restriction {Y E : TopCat.{u}} [CWStructure Y]
    {D : Type u} [Group D] (p : C(E, Y)) (a : D →* deck p) (A : Subcomplex Y) (S : Set Y) :
    integralRelativeFunctor.map (stageToTotal p S A.carrier) ≫ (totalChainRestrictionIso p a A.carrier).inv =
      (stageIntegralIso p a A S).inv ≫ (forgetCoverChains D).map (stageToTotalMap p a S A.carrier) := by
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- When no relative three-cells intervene, a relative two-dimensional class in
the lifted two-skeleton can be checked in the whole cover. -/
private theorem integralH₂_inject_from_stage_three
    {Y E : TopCat.{u}} [CWStructure Y] {D : Type u} [Group D]
    (p : C(E, Y)) (a : D →* deck p) (h : CoverHomologySpec.IsRegular p a) (A : Subcomplex Y)
    (h₃ : IsZero ((cellularChains p a A).X 3)) :
    Function.Injective ((relativeIntegralHomology 2).map
      (stageToTotal p (skeletonLT Y 3) A.carrier)) := by
  let S := skeletonLT Y 3
  let J : ordinary ℤ ℤ (stagePair p S A.carrier) ⟶ ordinary ℤ ℤ (liftedPair p A.carrier) :=
    integralRelativeFunctor.map (stageToTotal p S A.carrier)
  let L := stageToTotalMap p a S A.carrier
  let e := (stageIntegralIso p a A S).symm
  let d := (totalChainRestrictionIso p a A.carrier).symm
  have hcomp : homologyMap J 2 ≫ mapIntoCoverHomology d.hom 2 =
      mapIntoCoverHomology e.hom 2 ≫ (integralRestriction D).map (homologyMap L 2) := by
    change homologyMap J 2 ≫ homologyMap d.hom 2 ≫ _ = _
    rw [← Category.assoc, ← homologyMap_comp]
    change homologyMap (J ≫ (totalChainRestrictionIso p a A.carrier).inv) 2 ≫ _ = _
    rw [show J ≫ (totalChainRestrictionIso p a A.carrier).inv = _ from stageToTotal_restriction p a A S]
    exact mapIntoCoverHomology_postcomp e.hom L 2
  have he : Function.Injective (mapIntoCoverHomology e.hom 2) :=
    (ConcreteCategory.bijective_of_isIso (homologyMap e.hom 2 ≫
      (CoverHomology.integralHomologyIso _ 2).hom)).injective
  have hL := coverH₂_inject_from_stage_three p a h A h₃
  intro x y hxy
  apply he
  apply hL
  exact (congrArg (fun f => f x) hcomp).symm.trans
    ((congrArg (mapIntoCoverHomology d.hom 2) hxy).trans (congrArg (fun f => f y) hcomp))

end StageHomology


section CellularBoundaryFormula

open CoverHomologySpec P202Specs.CellularChains P202Specs.SingularChains P202Specs.ChainLES
open scoped MonoidAlgebra

open private stageIntegralIso stageIntegralIso_natural characteristicBoundaryToStage
  absoluteDiskToLayer absoluteDiskToLayer_boundary
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

variable {Y E : TopCat.{u}} [CWStructure Y]
  {D : Type u} [Group D] (p : C(E, Y)) (a : D →* deck p) (A : Subcomplex Y)

private abbrev ordinarySingular := ordinaryFunctor.{0,0,u} ℤ ℤ

private abbrev stageProjection (m : ℕ) (Z : TopCat.{u})
    (s : Z ⟶ (stagePair p (skeletonLT Y m) A.carrier).space) :=
  ordinarySingular.map s ≫ projection ordinarySingular (stagePair p (skeletonLT Y m) A.carrier) ≫
    (stageIntegralIso p a A (skeletonLT Y m)).inv

private lemma basis_is_characteristic (n : ℕ) (c : Cell Y n) (L : C(Disk n, E))
    (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ))
    (x : (cellularChains p a A).X n)
    (hx : IsCharacteristicClass p a A n c L hL ω x) :
    x = CoverHomology.characteristicClass p a A n c L hL ω := by
  let R := referenceDiskPair.{u} n
  let i : ℤ := n
  let K := layer p a A n
  let f := CoverHomology.liftedDiskToLayer p a A n c L hL
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((ordinary ℤ ℤ R).homologyπ i)).mp
    inferInstance ω
  obtain ⟨F, hF, hx⟩ := hx
  obtain ⟨z₁, hz₁, h₁⟩ := hx z hz
  obtain ⟨z₂, hz₂, h₂⟩ := coverHomology_class_of_cycle f i z
  have he : z₁ = z₂ := by
    apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
    rw [hz₁, hz₂]
    obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective ((projection ordinarySingular R).f i)).mp
      inferInstance ((ordinary ℤ ℤ R).iCycles i z)
    obtain eq₁ := hF i t
    obtain eq₂ := CoverHomology.liftedDiskToLayer_apply p a A n c L hL i t
    change F.f i ((projection ordinarySingular R).f i t) = _ at eq₁
    change f.f i ((projection ordinarySingular R).f i t) = _ at eq₂
    rw [ht] at eq₁ eq₂
    exact eq₁.trans eq₂.symm
  change x = mapIntoCoverHomology f i ω
  rw [← hz, ← h₂, ← he, h₁]

/-- The cellular class of a lifted three-disk has boundary given by its
boundary sphere class in the previous lifted relative stage. -/
private lemma cellularBoundary_disk
    (c : Cell Y 3) (L : C(Disk 3, E)) (hL : p.comp L = characteristic Y 3 c)
    (x : relativeHomology ℤ ℤ (referenceDiskPair.{u} 3) 3) :
    cellularBoundary p a A 2 (CoverHomology.characteristicClass p a A 3 c L hL x) =
      mapIntoCoverHomology
        ((stageProjection p a A 3 _ (characteristicBoundaryToStage p A 3 c L hL)) ≫
          (forgetCoverChains D).map (cellularSequence p a A 2).g)
        2 (pairConnecting ℤ ℤ (referenceDiskPair.{u} 3) 2 x) := by
  let R := referenceDiskPair.{u} 3
  let T := cellularSequence p a A 3
  let b := characteristicBoundaryToStage p A 3 c L hL
  let d := characteristicToStage p A 3 c L hL
  let F₁ := stageProjection p a A 3 R.sub b
  let F₂ := stageProjection p a A 4 R.space d
  let F₃ := CoverHomology.liftedDiskToLayer p a A 3 c L hL
  let hS := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ R
  let hT := CoverHomology.cellularExact p a A 3
  let j := stageInclusion p (skeletonLT_subset Y (Nat.le_succ 3)) A.carrier
  have hj : R.inclusion ≫ d = b ≫ j.map := rfl
  have hf : inclusion ordinarySingular R ≫ F₂ = F₁ ≫ (forgetCoverChains D).map T.f := by
    change ordinarySingular.map R.inclusion ≫ F₂ = _
    dsimp only [F₁, F₂, stageProjection]
    rw [← Functor.map_comp_assoc, hj, Functor.map_comp, Category.assoc,
      ← projection_map_assoc]
    simp only [Category.assoc]
    have h := stageIntegralIso_natural p a A (skeletonLT_subset Y (Nat.le_succ 3))
    change relativeMap ordinarySingular j ≫ _ = _ at h
    exact congrArg (fun K => ordinarySingular.map b ≫
      projection ordinarySingular (stagePair p (skeletonLT Y 3) A.carrier) ≫ K) h
  have hg : projection ordinarySingular R ≫ F₃ = F₂ ≫ (forgetCoverChains D).map T.g := by
    exact cokernel.π_desc _ (absoluteDiskToLayer p a A 3 c L hL)
      (absoluteDiskToLayer_boundary p a A 3 c L hL)
  have hδ := connecting_restrictScalars
    (shortExact_of_degreewise_shortExact _ hS) (shortExact_of_degreewise_shortExact _ hT)
    F₁ F₂ F₃ hf hg (i := 3) (j := 2) (by simp) x
  unfold cellularBoundary cellularConnecting
  rw [dite_eq_left hT, pairConnecting_eq ℤ ℤ R 2 hS]
  let g := (cellularSequence p a A 2).g
  change homologyMap g 2
    ((shortExact_of_degreewise_shortExact _ hT).δ 3 2 _
      (mapIntoCoverHomology F₃ 3 x)) =
    mapIntoCoverHomology (F₁ ≫ (forgetCoverChains D).map g) 2
      ((shortExact_of_degreewise_shortExact _ hS).δ 3 2 _ x)
  refine (congrArg (homologyMap g 2) hδ).trans ?_
  exact congrArg (fun f => f ((shortExact_of_degreewise_shortExact _ hS).δ 3 2 (by simp) x))
    (mapIntoCoverHomology_postcomp F₁ g 2).symm

private def characteristicStagePairMap (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (hB : ∀ z, p (L (boundaryInclusion n z)) ∈ A.carrier) :
    referenceDiskPair.{u} n ⟶ stagePair p (skeletonLT Y (n + 1)) A.carrier where
  map := characteristicToStage p A n c L hL
  mapsTo z hz := by
    change ‖z.down.val‖ = 1 at hz
    exact hB ⟨z.down.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩

private lemma characteristicClass_from_stage (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (hB : ∀ z, p (L (boundaryInclusion n z)) ∈ A.carrier)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)) :
    CoverHomology.characteristicClass p a A n c L hL ω =
      mapIntoCoverHomology
        ((stageIntegralIso p a A (skeletonLT Y (n+1))).inv ≫
          (forgetCoverChains D).map (cellularSequence p a A n).g) (n : ℤ)
        ((relativeIntegralHomology (n : ℤ)).map (characteristicStagePairMap p A n c L hL hB) ω) := by
  let f := characteristicStagePairMap p A n c L hL hB
  let T := (stageIntegralIso p a A (skeletonLT Y (n+1))).inv ≫
    (forgetCoverChains D).map (cellularSequence p a A n).g
  have he : CoverHomology.liftedDiskToLayer p a A n c L hL = relativeMap ordinarySingular f ≫ T := by
    apply (cancel_epi (projection ordinarySingular (referenceDiskPair.{u} n))).mp
    have h₁ : projection ordinarySingular (referenceDiskPair.{u} n) ≫
        CoverHomology.liftedDiskToLayer p a A n c L hL =
        absoluteDiskToLayer p a A n c L hL := cokernel.π_desc _ _ _
    have h₂ := projection_map_assoc ordinarySingular f T
    exact h₁.trans h₂.symm
  dsimp only [CoverHomology.characteristicClass]
  rw [he, homologyMap_comp]
  rfl

end CellularBoundaryFormula


section SkeletalRepresentatives

open CoverHomologySpec P202Specs.SingularChains
open scoped MonoidAlgebra

private lemma toRelative_natural {X Y : SpacePair.{u}} (f : X ⟶ Y)
    (x : (integralHomology 2).obj X.space) :
    (relativeIntegralHomology 2).map f (toRelativeH₂ X.space X.subspace x) =
      toRelativeH₂ Y.space Y.subspace ((integralHomology 2).map f.map x) := by
  have h := congrArg (fun (F : ordinaryComplex ℤ ℤ X.space ⟶ ordinary ℤ ℤ Y) =>
    homologyMap F 2 x) (projection_map (ordinaryFunctor ℤ ℤ) f)
  let π := projection (ordinaryFunctor ℤ ℤ) X
  let π' := projection (ordinaryFunctor ℤ ℤ) Y
  let g := relativeMap (ordinaryFunctor ℤ ℤ) f
  let k := (ordinaryFunctor ℤ ℤ).map f.map
  exact (congrArg (fun F => F x) (homologyMap_comp π g 2)).symm.trans
    (h.trans (congrArg (fun F => F x) (homologyMap_comp k π' 2)))

private def intoLiftedStage {X Y E : TopCat.{u}} (p : C(E, Y))
    {S A : Set Y} (f : C(X, E)) (hf : range f ⊆ p ⁻¹' S) :
    X ⟶ (stagePair p S A).space :=
  TopCat.ofHom ⟨fun x => ⟨f x, hf (mem_range_self x)⟩, f.continuous.subtype_mk _⟩

private def classInLiftedStage {X Y E : TopCat.{u}} (p : C(E, Y)) {S A : Set Y}
    (f : C(X, E)) (hf : range f ⊆ p ⁻¹' S)
    (x : (integralHomology 2).obj X) :
    (relativeIntegralHomology 2).obj (stagePair p S A) :=
  let P := stagePair p S A
  toRelativeH₂ P.space P.subspace ((integralHomology 2).map (intoLiftedStage p f hf) x)

private lemma classInLiftedStage_total {X Y E : TopCat.{u}} (p : C(E, Y)) {S A : Set Y}
    (f : C(X, E)) (hf : range f ⊆ p ⁻¹' S)
    (x : (integralHomology 2).obj X) :
    (relativeIntegralHomology 2).map (stageToTotal p S A) (classInLiftedStage p f hf x) =
      toRelativeH₂ E (p ⁻¹' A) ((integralHomology 2).map (TopCat.ofHom f) x) := by
  rw [classInLiftedStage, toRelative_natural]
  congr 1
  have h : intoLiftedStage p f hf ≫ (stageToTotal p S A).map = TopCat.ofHom f := by
    ext z
    rfl
  exact (congrArg (fun g => g x) ((integralHomology 2).map_comp
    (intoLiftedStage p f hf) (stageToTotal p S A).map)).symm.trans
      (congrArg (fun g => (integralHomology 2).map g x) h)

private lemma characteristicStage_total {Y E : TopCat.{u}} [CWStructure Y]
    (p : C(E, Y)) (A : Subcomplex Y) (n : ℕ) (c : Cell Y n)
    (L : C(Disk n, E)) (hL : p.comp L = characteristic Y n c)
    (hB : ∀ z, p (L (boundaryInclusion n z)) ∈ A.carrier) :
    characteristicStagePairMap p A n c L hL hB ≫ stageToTotal p (skeletonLT Y (n + 1)) A.carrier =
      diskPairMap L hB := by
  apply PairMap.ext
  ext z
  rfl

/-- Equal degree-two classes in the full lifted pair are equal already in the
lifted two-skeleton when the pair has no relative three-cells. -/
private theorem sphereClass_eq_disk_in_stage {X Y E : TopCat.{u}} [CWStructure Y]
    {D : Type u} [Group D] (p : C(E, Y)) (a : D →* deck p)
    (hp : CoverHomologySpec.IsRegular p a) (A : Subcomplex Y)
    (h₃ : IsZero ((cellularChains p a A).X 3))
    (f : C(X, E)) (hf : range f ⊆ p ⁻¹' skeletonLT Y 3) (x : (integralHomology 2).obj X)
    (c : Cell Y 2) (L : C(Disk 2, E)) (hL : p.comp L = characteristic Y 2 c)
    (hB : ∀ z, p (L (boundaryInclusion 2 z)) ∈ A.carrier)
    (ω : relativeHomology ℤ ℤ (P202Specs.CellularChains.referenceDiskPair.{u} 2) 2)
    (he : toRelativeH₂ E (p ⁻¹' A.carrier) ((integralHomology 2).map (TopCat.ofHom f) x) =
      (relativeIntegralHomology 2).map (diskPairMap L hB) ω) :
    classInLiftedStage p f hf (A := A.carrier) x =
      (relativeIntegralHomology 2).map (characteristicStagePairMap p A 2 c L hL hB) ω := by
  apply integralH₂_inject_from_stage_three p a hp A h₃
  rw [classInLiftedStage_total, he]
  have h := (relativeIntegralHomology 2).map_comp (characteristicStagePairMap p A 2 c L hL hB)
    (stageToTotal p (skeletonLT Y 3) A.carrier)
  exact congrArg (fun f => f ω) ((congrArg ((relativeIntegralHomology 2).map)
    (characteristicStage_total p A 2 c L hL hB)).symm.trans h)

private def mapLiftedStage {Y Z E F : TopCat.{u}} (p : C(E, Y)) (q : C(F, Z))
    {S A : Set Y} {S' A' : Set Z} (k : C(E, F))
    (hs : MapsTo k (p ⁻¹' S) (q ⁻¹' S'))
    (ha : MapsTo k (p ⁻¹' A) (q ⁻¹' A')) :
    stagePair p S A ⟶ stagePair q S' A' where
  map := TopCat.ofHom ⟨fun z => ⟨k z.val, hs z.property⟩,
    (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
  mapsTo _ hz := ha hz

private lemma mapLiftedStage_sphereClass {X Y Z E F : TopCat.{u}} (p : C(E, Y)) (q : C(F, Z))
    {S A : Set Y} {S' A' : Set Z} (k : C(E, F))
    (hs : MapsTo k (p ⁻¹' S) (q ⁻¹' S')) (ha : MapsTo k (p ⁻¹' A) (q ⁻¹' A'))
    (f : C(X, E)) (hf : range f ⊆ p ⁻¹' S)
    (hf' : range (k.comp f) ⊆ q ⁻¹' S')
    (x : (integralHomology 2).obj X) :
    (relativeIntegralHomology 2).map (mapLiftedStage p q k hs ha) (classInLiftedStage p f hf (A := A) x) =
      classInLiftedStage q (k.comp f) hf' (A := A') x := by
  rw [classInLiftedStage, toRelative_natural, classInLiftedStage]
  congr 1
  have h : intoLiftedStage p f hf ≫ (mapLiftedStage p q k hs ha).map =
      intoLiftedStage q (k.comp f) hf' := by
    ext z
    rfl
  rw [← h, Functor.map_comp]
  rfl

end SkeletalRepresentatives


section SphereBoundaryEquation

open CoverHomologySpec SphereHurewiczSpec P202Specs.CellularChains P202Specs.SingularChains
open P202.Homology.CellularDegrees.ConnectingBridge
open scoped MonoidAlgebra

open private stageIntegralIso characteristicBoundaryToStage
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

private lemma threeDiskOrientation_boundary
    (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj twoSphere.{u}) (m : ℤ) :
    (integralHomology 2).map (TopCat.isoOfHomeo (X := (referenceDiskPair.{u} 3).sub) (Y := twoSphere.{u})
      (referenceBoundarySphereHomeomorph.{u} 2)).hom
      (pairConnecting ℤ ℤ (referenceDiskPair.{u} 3) 2 (threeDiskOrientation ω m)) = ω m := by
  let e := (integralHomology 2).mapIso (TopCat.isoOfHomeo (X := (referenceDiskPair.{u} 3).sub) (Y := twoSphere.{u})
      (referenceBoundarySphereHomeomorph.{u} 2))
  let i := referenceDiskConnectingIso.{0,0,u} ℤ ℤ 2 (by decide)
  change e.hom (i.hom (i.inv (e.inv (ω m)))) = ω m
  exact (congrArg e.hom (i.inv_hom_id_apply (e.inv (ω m)))).trans (e.inv_hom_id_apply _)

variable {Y E : TopCat.{u}} [CWStructure Y] {D J : Type u} [Group D]
  (p : C(E, Y)) (a : D →* deck p) (A : Subcomplex Y)
  (b₂ : LiftedBasis p a A 2 J) (b₃ : LiftedBasis p a A 3 J)

private theorem boundary_eq_basis_of_sphereClass (j : J)
    (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj twoSphere.{u})
    (f : C(twoSphere.{u}, E)) (hf : range f ⊆ p ⁻¹' skeletonLT Y 3)
    (hb : ∀ z : Sphere 2, p (b₂.lift j (boundaryInclusion 2 z)) ∈ A.carrier)
    (hω : b₃.orientation = threeDiskOrientation ω)
    (hs : ∀ z : Sphere 3, b₃.lift j (boundaryInclusion 3 z) = f (ULift.up z))
    (hc : classInLiftedStage p f hf (A := A.carrier) (ω 1) =
      (relativeIntegralHomology 2).map
        (characteristicStagePairMap p A 2 (b₂.cellLabel j).val (b₂.lift j) (b₂.projects j) hb)
        (b₂.orientation 1)) :
    cellularBoundary p a A 2 (b₃.basis j) = b₂.basis j := by
  let c₂ := (b₂.cellLabel j).val
  let c₃ := (b₃.cellLabel j).val
  let L₂ := b₂.lift j
  let L₃ := b₃.lift j
  let S := stagePair p (skeletonLT Y 3) A.carrier
  let b := characteristicBoundaryToStage p A 3 c₃ L₃ (b₃.projects j)
  let φ := TopCat.isoOfHomeo (X := (referenceDiskPair.{u} 3).sub) (Y := twoSphere.{u})
      (referenceBoundarySphereHomeomorph.{u} 2)
  let F := intoLiftedStage p f hf (A := A.carrier)
  let T := (stageIntegralIso p a A (skeletonLT Y 3)).inv ≫
    (forgetCoverChains D).map (cellularSequence p a A 2).g
  have hB : b = φ.hom ≫ F := by
    ext z : 1
    apply Subtype.ext
    have hz : ‖z.val.down.val‖ = 1 := z.property
    exact hs ⟨z.val.down.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
  have hb₂ := basis_is_characteristic p a A 2 c₂ L₂ (b₂.projects j) (b₂.orientation 1)
    (b₂.basis j) (b₂.characteristicClass j)
  have hb₃ := basis_is_characteristic p a A 3 c₃ L₃ (b₃.projects j) (b₃.orientation 1)
    (b₃.basis j) (b₃.characteristicClass j)
  have hthree := cellularBoundary_disk p a A c₃ L₃ (b₃.projects j) (b₃.orientation 1)
  have htwo := characteristicClass_from_stage p a A 2 c₂ L₂ (b₂.projects j) hb (b₂.orientation 1)
  change CoverHomology.characteristicClass p a A 2 c₂ L₂ (b₂.projects j) (b₂.orientation 1) =
    mapIntoCoverHomology T 2
      ((relativeIntegralHomology 2).map (characteristicStagePairMap p A 2 c₂ L₂ (b₂.projects j) hb)
        (b₂.orientation 1)) at htwo
  have htwo' := hb₂.trans (htwo.trans ((congrArg (mapIntoCoverHomology T 2) hc).symm))
  refine ((congrArg (cellularBoundary p a A 2) hb₃).trans hthree).trans (?_ : _ = b₂.basis j)
  refine Eq.trans ?_ htwo'.symm
  rw [hω]
  let H := ordinarySingular.map F ≫ projection ordinarySingular S ≫ T
  have hF : stageProjection p a A 3 _ b ≫
        (forgetCoverChains D).map (cellularSequence p a A 2).g =
        ordinarySingular.map φ.hom ≫ H := by
    rw [stageProjection, hB, Functor.map_comp]
    simp only [H, T, Category.assoc]
    rfl
  let x := pairConnecting ℤ ℤ (referenceDiskPair.{u} 3) 2 (threeDiskOrientation ω 1)
  change mapIntoCoverHomology (stageProjection p a A 3 _ b ≫
      (forgetCoverChains D).map (cellularSequence p a A 2).g) 2 x =
    mapIntoCoverHomology T 2 (classInLiftedStage p f hf (A := A.carrier) (ω 1))
  rw [hF]
  apply congrArg (CoverHomology.integralHomologyIso (layer p a A 2) 2).hom
  have hφ : homologyMap (ordinarySingular.map φ.hom) 2 x = ω 1 :=
    threeDiskOrientation_boundary ω 1
  exact (congrArg (fun g => g x) (homologyMap_comp (ordinarySingular.map φ.hom) H 2)).trans
    ((congrArg (homologyMap H 2) hφ).trans (by
      have h₁ := homologyMap_comp (ordinarySingular.map F) (projection ordinarySingular S ≫ T) 2
      have h₂ := homologyMap_comp (projection ordinarySingular S) T 2
      exact (congrArg (fun g => g (ω 1)) h₁).trans
        (congrArg (fun g => g (homologyMap (ordinarySingular.map F) 2 (ω 1))) h₂)))

end SphereBoundaryEquation


section CellTransport

open CoverHomologySpec P202Specs.CellularChains SphereHurewiczSpec
open scoped MonoidAlgebra

/-- The old-space inclusion takes each skeleton into the corresponding
skeleton of the attached space, with the same dimension cutoff. -/
private lemma attachmentMapsToSkeleton {X : TopCat.{u}} [CWStructure X] {J : Type u} {n : ℕ}
    {a : J → C(Sphere n, X)} (cw : AttachmentCW n a) (m : ℕ) :
    letI := cw.cw
    MapsTo (inclusion (fun _ : J => n) a) (skeletonLT X m)
      (skeletonLT (Attached (fun _ : J => n) a) m) := by
  letI := cw.cw
  intro z hz
  obtain ⟨k, hk, d, hd⟩ : ∃ k, k < m ∧ ∃ d : Cell X k, z ∈ openCell X k d := by
    simpa only [skeletonLT, mem_iUnion, exists_prop] using hz
  let c := (cw.labels k).symm (.inl d)
  have hc := chartForOldCell cw k ((cw.labels k).apply_symm_apply (.inl d))
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr
    ⟨c, hc.symm ▸ ⟨z, hd, rfl⟩⟩⟩⟩

private lemma mapLiftedStage_diskClass {Y Z E F : TopCat.{u}} [CWStructure Y] [CWStructure Z]
    (p : C(E, Y)) (q : C(F, Z)) (A : Subcomplex Y) (B : Subcomplex Z)
    (k : C(E, F))
    (hs : MapsTo k (p ⁻¹' skeletonLT Y 3) (q ⁻¹' skeletonLT Z 3))
    (ha : MapsTo k (p ⁻¹' A.carrier) (q ⁻¹' B.carrier))
    (c : Cell Y 2) (d : Cell Z 2)
    (L : C(Disk 2, E)) (hL : p.comp L = characteristic Y 2 c)
    (hL' : q.comp (k.comp L) = characteristic Z 2 d)
    (hB : ∀ z, p (L (boundaryInclusion 2 z)) ∈ A.carrier)
    (hB' : ∀ z, q (k.comp L (boundaryInclusion 2 z)) ∈ B.carrier)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} 2) 2) :
    (relativeIntegralHomology 2).map (mapLiftedStage p q k hs ha)
        ((relativeIntegralHomology 2).map (characteristicStagePairMap p A 2 c L hL hB) ω) =
      (relativeIntegralHomology 2).map
        (characteristicStagePairMap q B 2 d (k.comp L) hL' hB') ω := by
  let f := characteristicStagePairMap p A 2 c L hL hB
  let g := mapLiftedStage p q k hs ha
  have h : f ≫ g = characteristicStagePairMap q B 2 d (k.comp L) hL' hB' := by
    apply PairMap.ext
    ext z : 1
    exact Subtype.ext rfl
  exact (congrArg (fun f => f ω) ((relativeIntegralHomology 2).map_comp f g)).symm.trans
    (congrArg (fun f => (relativeIntegralHomology 2).map f ω) h)

private lemma coveringSkeletalMap {Y Y' E E' : TopCat.{u}} [CWStructure Y] [CWStructure Y']
    (p : C(E,Y)) (q : C(E',Y')) (i : C(Y,Y')) (k : C(E,E'))
    (h : q.comp k = i.comp p) {A : Set Y} {B : Set Y'} (hi : MapsTo i A B) :
    MapsTo k (p ⁻¹' A) (q ⁻¹' B) := by
  intro x hx
  change q (k x) ∈ B
  rw [show q (k x) = i (p x) from DFunLike.congr_fun h x]
  exact hi hx

set_option maxHeartbeats 450000 in
/-- Transport the equality between the spherical and disk classes to the
final lifted two-skeleton, then compute the cellular boundary there. -/
private theorem boundaryFromIntermediatePair {W Y E F : TopCat.{u}}
    [CWStructure W] [CWStructure Y] {D J : Type u} [Group D]
    (p : C(E, W)) (q : C(F, Y))
    (a : D →* deck p) (a' : D →* deck q)
    (hp : CoverHomologySpec.IsRegular p a)
    (A : Subcomplex W) (B : Subcomplex Y)
    (h₃ : IsZero ((cellularChains p a A).X 3))
    (k : C(E, F)) (hs : MapsTo k (p ⁻¹' skeletonLT W 3) (q ⁻¹' skeletonLT Y 3))
    (ha : MapsTo k (p ⁻¹' A.carrier) (q ⁻¹' B.carrier))
    (b : LiftedBasis p a A 2 J) (b₂ : LiftedBasis q a' B 2 J) (b₃ : LiftedBasis q a' B 3 J)
    (j : J) (ω : ℤ ≃ₗ[ℤ] (integralHomology 2).obj twoSphere.{u})
    (s : C(twoSphere.{u}, E)) (hsk : range s ⊆ p ⁻¹' skeletonLT W 3)
    (hb : ∀ z, p (b.lift j (boundaryInclusion 2 z)) ∈ A.carrier)
    (h₂ : b₂.lift j = k.comp (b.lift j))
    (hω₂ : b₂.orientation = b.orientation) (hω₃ : b₃.orientation = threeDiskOrientation ω)
    (hbd : ∀ z : Sphere 3, b₃.lift j (boundaryInclusion 3 z) = k (s (ULift.up z)))
    (hr : toRelativeH₂ E (p ⁻¹' A.carrier) ((integralHomology 2).map (TopCat.ofHom s) (ω 1)) =
      (relativeIntegralHomology 2).map (diskPairMap (b.lift j) hb) (b.orientation 1)) :
    cellularBoundary q a' B 2 (b₃.basis j) = b₂.basis j := by
  have hc := sphereClass_eq_disk_in_stage p a hp A h₃ s hsk (ω 1)
    (b.cellLabel j).val (b.lift j) (b.projects j) hb (b.orientation 1) hr
  have hsk' : range (k.comp s) ⊆ q ⁻¹' skeletonLT Y 3 := by
    rintro _ ⟨z, rfl⟩
    exact hs (hsk (mem_range_self z))
  have hb' : ∀ z, q (b₂.lift j (boundaryInclusion 2 z)) ∈ B.carrier := by
    intro z
    rw [h₂]
    exact ha (hb z)
  apply boundary_eq_basis_of_sphereClass q a' B b₂ b₃ j ω (k.comp s) hsk' hb' hω₃ hbd
  have h := congrArg ((relativeIntegralHomology 2).map (mapLiftedStage p q k hs ha)) hc
  have hL' : q.comp (k.comp (b.lift j)) = characteristic Y 2 (b₂.cellLabel j).val :=
    h₂ ▸ b₂.projects j
  have hB' : ∀ z, q (k.comp (b.lift j) (boundaryInclusion 2 z)) ∈ B.carrier :=
    h₂ ▸ hb'
  rw [mapLiftedStage_sphereClass p q k hs ha s hsk hsk',
    mapLiftedStage_diskClass p q A B k hs ha (b.cellLabel j).val (b₂.cellLabel j).val
      (b.lift j) (b.projects j) hL' hb hB'] at h
  rw [hω₂]
  have e : characteristicStagePairMap q B 2 (b₂.cellLabel j).val (k.comp (b.lift j)) hL' hB' =
      characteristicStagePairMap q B 2 (b₂.cellLabel j).val (b₂.lift j) (b₂.projects j) hb' := by
    apply PairMap.ext
    ext z : 1
    apply Subtype.ext
    exact congrArg (fun L : C(Disk 2,F) => L z.down) h₂.symm
  exact h.trans (congrArg (fun f => (relativeIntegralHomology 2).map f (b.orientation 1)) e)

end CellTransport


open SphereHurewiczSpec CoverHomologySpec in
set_option maxHeartbeats 6500000 in
theorem plusCellModel : PlusCellModelSpec.plusCellModel.{u} := by
  intro R _
  let h := elementarySubgroup_normal R
  letI := h
  obtain ⟨κ, hκ⟩ := Topology.groupFundamentalGroup (G R)
  let cwBG : CWStructure (BG (G R)) :=
    Topology.realizationCWStructure (CategoryTheory.nerve (GroupCategory (G R)))
  letI := cwBG
  obtain ⟨t, ⟨cw₂⟩⟩ := firstAttachment κ hκ
  letI : CWStructure t.W := cw₂.cw
  have hW := twoCellPathConnected t
  have hConnected : ConnectedSpace t.W := hW.connectedSpace
  obtain ⟨U⟩ := @existsBasedUniversalCover t.W cw₂.cw hConnected t.point
  let p := U.projection.map
  let A₂ := cw₂.old
  let a := (t.piOne.trans U.deckEquiv).toMonoidHom
  let B : Set U.space := p ⁻¹' A₂.carrier
  have h₁ := preimageH1 t cw₂ U elementaryClassifyingH1 twoCellCover hκ
  have hpEquiv := preimagePointedEquiv t cw₂ U twoCellCover hκ
  have h₀ : t.point ∈ skeleton t.W 0 := by
    rw [← Int.natCast_zero, P202.Topology.skeletonIndexing 0]
    apply attachmentMapsToSkeleton cw₂ 1
    rw [← P202.Topology.skeletonIndexing (X := BG (G R)) 0]
    exact bgPoint_in_zeroSkeleton (G R)
  obtain ⟨b, hlabel, hbd⟩ := existsTwoCellBasis t cw₂ U
  obtain ⟨ω, s, hsk, hs⟩ := firstAttachingSpheres t cw₂ U h₁ h₀ b hbd
  refine ⟨h, κ, hκ, cwBG, t, cw₂, U, hW, hpEquiv, h₁,
    relativeOnlyTwo t cw₂ U, surjective_toRelativeH₂ U.space B h₁,
    b, hbd, ω, s, hlabel, hs, ?_⟩
  obtain ⟨cw₃⟩ : Nonempty (AttachmentCW (X := t.W) 3 (projectedSpheres t U s)) :=
    ⟨thirdAttachment t U s hsk⟩
  let Y := plusSpace t U s
  letI : CWStructure Y := cw₃.cw
  let i := plusIncl t U s
  let A := attachedSubcomplex cw₃ A₂
  have hA : A.carrier = range (i.comp t.incl) := by
    change (attachedSubcomplex cw₃ cw₂.old).carrier = _
    rw [attachedSubcomplex_carrier, cw₂.old_carrier]
    exact (Set.range_comp i t.incl).symm
  have hY := plusPathConnected t U s
  obtain ⟨π, hπ⟩ := plusFundamentalGroup t U s
  have hcY : ConnectedSpace Y := hY.connectedSpace
  obtain ⟨V⟩ := @existsBasedUniversalCover Y cw₃.cw hcY (i t.point)
  let j : BasedMap t.point (i t.point) := ⟨i, rfl⟩
  let eπ := t.piOne.symm.trans π
  have hj : Function.Bijective j.induced := by
    have he : ⇑j.induced = ⇑eπ := funext fun x => by
      change j.induced x = π (t.piOne.symm x)
      rw [hπ, t.piOne.apply_symm_apply]
    rw [he]
    exact eπ.bijective
  obtain ⟨F, hF, hFp⟩ := universalCoverComparison j U V hj
  let q := V.projection.map
  let a' := (π.trans V.deckEquiv).toMonoidHom
  let k := (pullbackLift i q).comp (⟨F, F.continuous⟩ : C(U.space, CoverPullback i q))
  have hk : q.comp k = i.comp p := by
    ext x
    exact (F x).property.trans (congrArg i (hFp x))
  have hregular : CoverHomologySpec.IsRegular q a' :=
    coveringAction_reindex q V.deckEquiv.toMonoidHom V.regular π
  have hnone (n : ℕ) (h₂ : n ≠ 2) (h₃ : n ≠ 3) :
      IsZero ((cellularChains q a' A).X n) :=
    cellularDegreeIsZero q a' hregular A n (finalOnlyTwoThree t cw₂ U s cw₃ n h₂ h₃)
  obtain ⟨b₂, hb₂, hω₂⟩ := finalTwoBasis t cw₂ U s cw₃ V k hk π b
  obtain ⟨b₃, hb₃, hω₃, hS⟩ := finalThreeBasis t cw₂ U s cw₃ V k hk π ω
  have hlabel₃ (j : P R) : cw₃.labels 3 (b₃.cellLabel j).val = .inr ⟨j, rfl⟩ :=
    (congrArg (fun e => cw₃.labels 3 (e j).val) hb₃).trans
      (finalThreeLabel_apply t cw₂ U s cw₃ j)
  refine ⟨cw₃, A, hA, hY, π, V, hπ, F, hF, hFp, hnone,
    b₂, b₃, fun j => congrFun hb₂ j, hω₂, hlabel₃, hS, ?_⟩
  have hskel : MapsTo k (p ⁻¹' skeletonLT t.W 3) (q ⁻¹' skeletonLT Y 3) :=
    coveringSkeletalMap p q i k hk (attachmentMapsToSkeleton cw₃ 3)
  have hold : MapsTo k B (q ⁻¹' A.carrier) := by
    apply coveringSkeletalMap p q i k hk
    rw [attachedSubcomplex_carrier]
    exact Set.mapsTo_image _ _
  intro j
  exact boundaryFromIntermediatePair p q a a' (phaseRegular t U) A₂ A
    (relativeOnlyTwo t cw₂ U 3 (by decide)) k hskel hold b b₂ b₃
    j ω (s j).map (hsk j) (hbd j) (congrFun hb₂ j) hω₂ hω₃ (hS j) (hs j)

end KTheoryFoundations.Plus
