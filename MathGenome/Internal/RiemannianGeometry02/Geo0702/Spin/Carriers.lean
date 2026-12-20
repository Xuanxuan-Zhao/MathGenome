import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Carriers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.EuclideanNeighborhoodRetraction

open Set Topology P202.Cellular ContinuousMap
open scoped unitInterval

noncomputable section

namespace Geo0702.Spin.Carriers

section Skeleta

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]

private def skelInclusion {m n : ℕ} (h : m ≤ n) :
    C(skeletonLT X m, skeletonLT X n) :=
  ContinuousMap.inclusion (P202.Topology.skeletonLT_mono h)

private def diskAt {m n : ℕ} (h : m < n) (c : Cell X m) :
    C(Disk m, skeletonLT X n) :=
  ⟨fun x => skelInclusion (X := X) h (diskToSkeleton X CWStructure.boundary_lands m c x),
    (characteristic X m c).continuous.subtype_mk _⟩

private def Stage (good : ∀ m, Cell X m → C(Disk m, Y) → Prop) (n : ℕ) :=
  {f : C(skeletonLT X n, Y) // ∀ m (hm : m < n) c, good m c (f.comp (diskAt hm c))}

private theorem stageExtension (good : ∀ m, Cell X m → C(Disk m, Y) → Prop)
    (fill : ∀ n (f : Stage good n) (c : Cell X n),
      ∃ g : C(Disk n, Y), good n c g ∧
        ∀ z : Sphere n, g (boundaryInclusion n z) = f.1 (attachingMap n c z))
    (n : ℕ) (f : Stage good n) :
    ∃ g : Stage good (n + 1), ∀ x, g.1 (oldSkeletonInclusion X n x) = f.1 x := by
  choose g hg hboundary using fill n f
  obtain ⟨F, ⟨hOld, hNew⟩, _⟩ := P202.Topology.attachmentPushout n f.1 g hboundary
  refine ⟨⟨F, ?_⟩, hOld⟩
  intro m hm c
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
  · have he : F.comp (diskAt hm c) = f.1.comp (diskAt h c) := by
      ext x
      exact hOld (diskAt h c x)
    rw [he]
    exact f.2 m h c
  · have he : F.comp (diskAt hm c) = g c := by
      ext x
      exact hNew c x
    rw [he]
    exact hg c

/-- Compatible extension on each successive attachment gives a global map by the
weak topology. The predicate records conditions on the whole characteristic disk. -/
private theorem extendSkeleta (good : ∀ m, Cell X m → C(Disk m, Y) → Prop)
    (fill : ∀ n (f : Stage good n) (c : Cell X n),
      ∃ g : C(Disk n, Y), good n c g ∧
        ∀ z : Sphere n, g (boundaryInclusion n z) = f.1 (attachingMap n c z)) :
    ∃ F : C(X, Y), ∀ n c, good n c (F.comp (characteristic X n c)) := by
  classical
  let base : Stage good 0 :=
    ⟨⟨fun x => False.elim (by simpa [skeletonLT] using x.2), by
      have : IsEmpty (skeletonLT X 0) :=
        ⟨fun x => by simpa [skeletonLT] using x.2⟩
      exact continuous_of_discreteTopology⟩, fun _ hm => (Nat.not_lt_zero _ hm).elim⟩
  let F (n : ℕ) : Stage good n :=
    Nat.rec base (fun n f => (stageExtension good fill n f).choose) n
  have step (n : ℕ) (x : skeletonLT X n) :
      (F (n + 1)).1 (oldSkeletonInclusion X n x) = (F n).1 x :=
    (stageExtension good fill n (F n)).choose_spec x
  have stable {m n : ℕ} (h : m ≤ n) (x : skeletonLT X m) :
      (F n).1 (skelInclusion h x) = (F m).1 x := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact (step n (skelInclusion h x)).trans ih
  have covered (x : X) : ∃ n, x ∈ skeletonLT X n := by
    have hx : x ∈ ⋃ (n : ℕ) (c : Cell X n), openCell X n c := by
      rw [CWStructure.cover]
      trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n + 1, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self n, hn⟩⟩⟩
  let rank x := Nat.find (covered x)
  let map (x : X) := (F (rank x)).1 ⟨x, Nat.find_spec (covered x)⟩
  have agree (n : ℕ) (x : skeletonLT X n) : map x.1 = (F n).1 x :=
    (stable (Nat.find_min' (covered x.1) x.2) ⟨x.1, Nat.find_spec (covered x.1)⟩).symm
  have onDisk (n : ℕ) (c : Cell X n) :
      map ∘ characteristic X n c = (F (n + 1)).1 ∘ diskAt (Nat.lt_succ_self n) c :=
    funext fun x => agree (n + 1) (diskAt (Nat.lt_succ_self n) c x)
  have hc : Continuous map := (P202.Topology.continuityTest map).mpr fun n c => by
    rw [onDisk]
    exact (F (n + 1)).1.continuous.comp (diskAt (Nat.lt_succ_self n) c).continuous
  refine ⟨⟨map, hc⟩, fun n c => ?_⟩
  have he : (⟨map, hc⟩ : C(X, Y)).comp (characteristic X n c) =
      (F (n + 1)).1.comp (diskAt (Nat.lt_succ_self n) c) :=
    ContinuousMap.ext (congrFun (onDisk n c))
  rw [he]
  exact (F (n + 1)).2 n (Nat.lt_succ_self n) c

end Skeleta

section Fillings

open Metric
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [Nontrivial E] [TopologicalSpace Y] [ContractibleSpace Y]

private theorem fillBall (f : C(sphere (0 : E) 1, Y)) :
    ∃ F : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, F ⟨x.1, sphere_subset_closedBall x.2⟩ = f x := by
  apply P202.Duality.nullhomotopic_extends_closedBall f
  simpa only [ContinuousMap.id_comp] using (id_nullhomotopic Y).comp_left f

end Fillings

section Prism

open Metric
variable {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
variable (n : ℕ)

private abbrev PrismAmbient := EuclideanSpace ℝ (Fin n) × ℝ
private abbrev PrismBall := closedBall (0 : PrismAmbient n) 1
private abbrev PrismSphere := sphere (0 : PrismAmbient n) 1

private def toPrism : C(PrismBall n, Disk n × unitInterval) := by
  have hb (z : PrismBall n) : ‖z.1.1‖ ≤ 1 ∧ |z.1.2| ≤ 1 := by
    simpa only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      using z.2
  let a (z : PrismBall n) : Disk n := ⟨z.1.1, mem_closedBall_zero_iff.mpr (hb z).1⟩
  let b (z : PrismBall n) : unitInterval := ⟨(z.1.2 + 1) / 2, by
    obtain ⟨hl, hu⟩ := abs_le.mp (hb z).2
    exact ⟨by linarith, by linarith⟩⟩
  have ca : Continuous a := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have cb : Continuous b :=
    (((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const
      2).subtype_mk _
  exact ⟨fun z => (a z, b z), ca.prodMk cb⟩

private def fromPrism : C(Disk n × unitInterval, PrismBall n) := by
  let a (p : Disk n × unitInterval) : PrismAmbient n := (p.1.1, 2 * (p.2 : ℝ) - 1)
  have ha (p) : a p ∈ closedBall (0 : PrismAmbient n) 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨mem_closedBall_zero_iff.mp p.1.2,
      by change -1 ≤ 2 * (p.2 : ℝ) - 1; linarith [p.2.2.1],
      by change 2 * (p.2 : ℝ) - 1 ≤ 1; linarith [p.2.2.2]⟩
  have ca : Continuous a :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const)
  exact ⟨fun p => ⟨a p, ha p⟩, ca.subtype_mk _⟩

private theorem to_from_prism (p : Disk n × unitInterval) :
    toPrism n (fromPrism n p) = p := by
  apply Prod.ext
  · exact Subtype.ext rfl
  · apply Subtype.ext
    change (2 * (p.2 : ℝ) - 1 + 1) / 2 = (p.2 : ℝ)
    ring

private def sphereToPrism : C(PrismSphere n, Disk n × unitInterval) :=
  (toPrism n).comp (ContinuousMap.inclusion sphere_subset_closedBall)

set_option maxHeartbeats 500000 in
private theorem fillPrism (f g : C(Disk n, Y)) (side : C(Sphere n × unitInterval, Y))
    (hzero : ∀ z, side (z, 0) = f (boundaryInclusion n z))
    (hone : ∀ z, side (z, 1) = g (boundaryInclusion n z)) :
    ∃ H : C(Disk n × unitInterval, Y),
      (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = g x) ∧
        ∀ z t, H (boundaryInclusion n z, t) = side (z, t) := by
  classical
  let p := sphereToPrism n
  let S : Set (PrismSphere n) := {z | ‖z.1.1‖ = 1}
  let L : Set (PrismSphere n) := {z | (p z).2 = 0}
  let R : Set (PrismSphere n) := {z | (p z).2 = 1}
  have hS : IsClosed S := isClosed_eq (continuous_fst.comp continuous_subtype_val).norm
    continuous_const
  have hL : IsClosed L := isClosed_eq (continuous_snd.comp p.continuous) continuous_const
  have hR : IsClosed R := isClosed_eq (continuous_snd.comp p.continuous) continuous_const
  have cover (z : PrismSphere n) : z ∈ S ∪ L ∪ R := by
    have hz := z.2
    rw [mem_sphere, dist_zero_right, Prod.norm_def, max_eq_iff] at hz
    rcases hz with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact Or.inl (Or.inl hs)
    · rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rcases hs with hs | hs
      · right
        apply Subtype.ext
        change (z.1.2 + 1) / 2 = 1
        rw [hs]
        norm_num
      · left
        right
        apply Subtype.ext
        change (z.1.2 + 1) / 2 = 0
        rw [hs]
        norm_num
  let liftS (z : S) : Sphere n :=
    ⟨z.1.1.1, by simpa only [mem_sphere, dist_zero_right] using (show ‖z.1.1.1‖ = 1 from z.2)⟩
  let F (z : PrismSphere n) : Y :=
    if hs : z ∈ S then side (liftS ⟨z, hs⟩, (p z).2)
    else if z ∈ L then f (p z).1 else g (p z).1
  have eqS (z) (hz : z ∈ S) : F z = side (liftS ⟨z, hz⟩, (p z).2) :=
    dite_eq_left hz
  have eqL (z) (hz : z ∈ L) : F z = f (p z).1 := by
    change (p z).2 = 0 at hz
    by_cases hs : z ∈ S
    · rw [eqS z hs, hz, hzero]
      rfl
    · exact (dite_eq_right hs).trans (ite_eq_left hz)
  have eqR (z) (hz : z ∈ R) : F z = g (p z).1 := by
    change (p z).2 = 1 at hz
    by_cases hs : z ∈ S
    · rw [eqS z hs, hz, hone]
      rfl
    · exact (dite_eq_right hs).trans (ite_eq_right (by
        change (p z).2 ≠ 0
        rw [hz]
        exact one_ne_zero))
  have cS : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hLift : Continuous liftS :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
    have he : S.domRestrict F = fun z => side (liftS z, (p z.1).2) :=
      funext fun z => eqS z.1 z.2
    rw [he]
    exact side.continuous.comp
      (hLift.prodMk ((continuous_snd.comp p.continuous).comp continuous_subtype_val))
  have cL : ContinuousOn F L :=
    (f.continuous.comp (continuous_fst.comp p.continuous)).continuousOn.congr eqL
  have cR : ContinuousOn F R :=
    (g.continuous.comp (continuous_fst.comp p.continuous)).continuousOn.congr eqR
  have cF : Continuous F := by
    rw [← continuousOn_univ]
    exact ((cS.union_of_isClosed cL hS hL).union_of_isClosed cR
      (hS.union hL) hR).mono (fun z _ => cover z)
  obtain ⟨B, hB⟩ := fillBall (⟨F, cF⟩ : C(PrismSphere n, Y))
  have onBoundary (q : Disk n × unitInterval)
      (hq : (fromPrism n q).1 ∈ sphere (0 : PrismAmbient n) 1) :
      (B.comp (fromPrism n)) q = F ⟨(fromPrism n q).1, hq⟩ ∧
        p ⟨(fromPrism n q).1, hq⟩ = q :=
    ⟨hB ⟨(fromPrism n q).1, hq⟩, to_from_prism n q⟩
  refine ⟨B.comp (fromPrism n), ?_, ?_, ?_⟩
  · intro x
    have hq : (fromPrism n (x, 0)).1 ∈ sphere (0 : PrismAmbient n) 1 := by
      have hx := mem_closedBall_zero_iff.mp x.2
      rw [mem_sphere, dist_zero_right, Prod.norm_def]
      change max ‖x.1‖ ‖2 * ((0 : unitInterval) : ℝ) - 1‖ = 1
      simpa using max_eq_right hx
    obtain ⟨h, hp⟩ := onBoundary (x, 0) hq
    rw [h, eqL _ (congrArg Prod.snd hp), hp]
  · intro x
    have hq : (fromPrism n (x, 1)).1 ∈ sphere (0 : PrismAmbient n) 1 := by
      have hx := mem_closedBall_zero_iff.mp x.2
      rw [mem_sphere, dist_zero_right, Prod.norm_def]
      change max ‖x.1‖ ‖2 * ((1 : unitInterval) : ℝ) - 1‖ = 1
      norm_num [hx]
    obtain ⟨h, hp⟩ := onBoundary (x, 1) hq
    rw [h, eqR _ (congrArg Prod.snd hp), hp]
  · intro z t
    have hz : ‖z.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using z.2
    have hq : (fromPrism n (boundaryInclusion n z, t)).1 ∈
        sphere (0 : PrismAmbient n) 1 := by
      rw [mem_sphere, dist_zero_right, Prod.norm_def]
      change max ‖z.1‖ ‖2 * (t : ℝ) - 1‖ = 1
      rw [hz, max_eq_left_iff, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let q : PrismSphere n := ⟨(fromPrism n (boundaryInclusion n z, t)).1, hq⟩
    have hqS : q ∈ S := hz
    have hLift : liftS ⟨q, hqS⟩ = z := Subtype.ext rfl
    obtain ⟨h, hp⟩ := onBoundary (boundaryInclusion n z, t) hq
    calc
      _ = F q := h
      _ = side (liftS ⟨q, hqS⟩, (p q).2) := eqS q hqS
      _ = side (z, t) := by rw [hLift, show p q = _ from hp]

end Prism

section Simplicial

open P202.Topology

variable {V Z : Type*} {K : AbstractSimplicialComplex V} [TopologicalSpace Z]

/-- Evaluate an old-skeleton map at a cell boundary through the lower open cell
containing that point. Its supporting simplex is a face of the attaching simplex. -/
private theorem boundaryValue [CWStructure K.Realization]
    (label : ∀ n, Cell K.Realization n → K.Simplex)
    (hopen : ∀ n c, openCell K.Realization n c =
      K.simplexChart (label n c) '' K.simplexInterior (label n c))
    (hclosed : ∀ n c, closedCell K.Realization n c = range (K.simplexChart (label n c)))
    (n : ℕ) (c : Cell K.Realization n) (z : Sphere n) :
    ∃ (m : ℕ) (hm : m < n) (d : Cell K.Realization m) (x : Disk m),
      diskAt hm d x = attachingMap n c z ∧ (label m d).1 ⊆ (label n c).1 := by
  let p := attachingMap n c z
  obtain ⟨m, hm'⟩ := mem_iUnion.mp p.2
  obtain ⟨hm, hm'⟩ := mem_iUnion.mp hm'
  obtain ⟨d, hd⟩ := mem_iUnion.mp hm'
  have hs := (simplicialChart_interior K (label m d) p.1).mp (hopen m d ▸ hd)
  have hp : p.1 ∈ closedCell K.Realization n c := ⟨boundaryInclusion n z, rfl⟩
  have hc := (simplicialChart_range K (label n c) p.1).mp (hclosed n c ▸ hp)
  obtain ⟨x, hx⟩ := hd
  exact ⟨m, hm, d, interiorInclusion m x, Subtype.ext hx, hs ▸ hc⟩

private theorem chartRange_eq [CWStructure K.Realization] {n : ℕ}
    {c : Cell K.Realization n} {s : K.Simplex} (e : Disk n ≃ₜ K.GeometricSimplex s)
    (he : (characteristic K.Realization n c : Disk n → K.Realization) =
      K.simplexChart s ∘ e) :
    closedCell K.Realization n c = range (K.simplexChart s) := by
  change range (characteristic K.Realization n c : Disk n → K.Realization) = _
  rw [he, e.surjective.range_comp]

private theorem existsCarriedMap (C : Carrier K Z) (a : VertexChoices C) :
    ∃ f : C(K.Realization, Z), Carried C f ∧
      ∀ (s : K.Simplex) (hs : s.1.card = 1) (p : K.GeometricSimplex s),
        f (K.simplexChart s p) = (a s hs : Z) := by
  classical
  obtain ⟨S, indices, hS⟩ := simplicialRealizationCW K
  let := S
  let label (n : ℕ) (c : Cell K.Realization n) := (indices n c).1
  have hopen n c := (hS n c).1
  have hclosed (n) (c : Cell K.Realization n) :
      closedCell K.Realization n c = range (K.simplexChart (label n c)) := by
    obtain ⟨e, he⟩ := (hS n c).2
    exact chartRange_eq e he
  let good (n : ℕ) (c : Cell K.Realization n) (F : C(Disk n, Z)) :=
    (∀ x, F x ∈ C.sets (label n c)) ∧
      ∀ hn : (label n c).1.card = 1, ∀ x, F x = (a (label n c) hn : Z)
  have fill (n) (f : Stage good n) (c : Cell K.Realization n) :
      ∃ F : C(Disk n, Z), good n c F ∧
        ∀ z : Sphere n, F (boundaryInclusion n z) = f.1 (attachingMap n c z) := by
    cases n with
    | zero =>
      have hs : (label 0 c).1.card = 1 := (indices 0 c).2
      refine ⟨ContinuousMap.const _ (a (label 0 c) hs : Z), ⟨fun _ => (a _ hs).2,
        fun _ _ => rfl⟩, fun z => ?_⟩
      have hz := (attachingMap 0 c z).2
      simp [skeletonLT] at hz
    | succ n =>
      let : ContractibleSpace (C.sets (label (n + 1) c)) :=
        C.contractible _
      have hmem (z : Sphere (n + 1)) :
          f.1 (attachingMap (n + 1) c z) ∈ C.sets (label (n + 1) c) := by
        obtain ⟨m, hm, d, x, hx, hsub⟩ := boundaryValue label hopen hclosed (n + 1) c z
        rw [← hx]
        exact C.mono hsub ((f.2 m hm d).1 x)
      let b : C(Sphere (n + 1), C.sets (label (n + 1) c)) :=
        ⟨fun z => ⟨f.1 (attachingMap (n + 1) c z), hmem z⟩,
          (f.1.continuous.comp (attachingMap (n + 1) c).continuous).subtype_mk _⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
        (WithLp.equiv 2 ((Fin (n + 1)) → ℝ)).symm.injective.nontrivial
      obtain ⟨G, hG⟩ := fillBall b
      refine ⟨(ContinuousMap.subtypeVal _).comp G, ⟨fun x => (G x).2, ?_⟩,
        fun z => congrArg Subtype.val (hG z)⟩
      intro hs
      have hr := (indices (n + 1) c).2
      change (label (n + 1) c).1.card = n + 1 + 1 at hr
      omega
  obtain ⟨F, hF⟩ := extendSkeleta good fill
  have cell (s : K.Simplex) : ∃ (n : ℕ) (c : Cell K.Realization n), label n c = s := by
    have hpos := Finset.card_pos.mpr (K.nonempty _ s.2)
    let n := s.1.card - 1
    let d : {s : K.Simplex // s.1.card = n + 1} := ⟨s, by dsimp [n]; omega⟩
    exact ⟨n, (indices n).symm d, congrArg Subtype.val ((indices n).apply_symm_apply d)⟩
  refine ⟨F, ?_, ?_⟩
  · intro s x hx
    obtain ⟨n, c, rfl⟩ := cell s
    obtain ⟨z, rfl⟩ := (hclosed n c).symm ▸ hx
    exact (hF n c).1 z
  · intro s hs p
    obtain ⟨n, c, rfl⟩ := cell s
    have hx : K.simplexChart (label n c) p ∈ closedCell K.Realization n c := by
      rw [hclosed]
      exact mem_range_self p
    obtain ⟨z, hz⟩ := hx
    rw [← hz]
    exact (hF n c).2 hs z

end Simplicial

universe u v w

theorem carriedMap_conditional : Expected.carriedMap.{u,v,w} := by
  intro M ι Z _ _ _ _ U
  dsimp only
  intro C a
  exact existsCarriedMap C a

open P202.Topology in
private theorem existsCarriedHomotopy {V Z : Type*} {K : AbstractSimplicialComplex V}
    [TopologicalSpace Z] (C : Carrier K Z) (f g : C(K.Realization, Z))
    (hf : Carried C f) (hg : Carried C g) :
    ∃ H : f.Homotopy g, ∀ t : unitInterval, Carried C (fun x => H (t, x)) := by
  classical
  obtain ⟨S, indices, hS⟩ := simplicialRealizationCW K
  let := S
  let label (n : ℕ) (c : Cell K.Realization n) := (indices n c).1
  have hopen n c := (hS n c).1
  have hclosed (n) (c : Cell K.Realization n) :
      closedCell K.Realization n c = range (K.simplexChart (label n c)) := by
    obtain ⟨e, he⟩ := (hS n c).2
    exact chartRange_eq e he
  let good (n : ℕ) (c : Cell K.Realization n) (F : C(Disk n, C(unitInterval, Z))) :=
    (∀ x t, F x t ∈ C.sets (label n c)) ∧
      (∀ x, F x 0 = f (characteristic K.Realization n c x)) ∧
      (∀ x, F x 1 = g (characteristic K.Realization n c x))
  have fill (n) (h : Stage good n) (c : Cell K.Realization n) :
      ∃ F : C(Disk n, C(unitInterval, Z)), good n c F ∧
        ∀ z : Sphere n, F (boundaryInclusion n z) = h.1 (attachingMap n c z) := by
    let s := label n c
    let : ContractibleSpace (C.sets s) := C.contractible s
    let ch := characteristic K.Realization n c
    have hin (x : Disk n) : ch x ∈ range (K.simplexChart s) :=
      hclosed n c ▸ (mem_range_self x : ch x ∈ closedCell K.Realization n c)
    let F : C(Disk n, C.sets s) :=
      ⟨fun x => ⟨f (ch x), hf s (hin x)⟩, (f.continuous.comp ch.continuous).subtype_mk _⟩
    let G : C(Disk n, C.sets s) :=
      ⟨fun x => ⟨g (ch x), hg s (hin x)⟩, (g.continuous.comp ch.continuous).subtype_mk _⟩
    have old (z : Sphere n) :
        (∀ t, h.1 (attachingMap n c z) t ∈ C.sets s) ∧
        h.1 (attachingMap n c z) 0 = f (ch (boundaryInclusion n z)) ∧
        h.1 (attachingMap n c z) 1 = g (ch (boundaryInclusion n z)) := by
      obtain ⟨m, hm, d, x, hx, hsub⟩ := boundaryValue label hopen hclosed n c z
      have hx' : characteristic K.Realization m d x = ch (boundaryInclusion n z) :=
        congrArg Subtype.val hx
      obtain ⟨hmem, h0, h1⟩ := h.2 m hm d
      rw [← hx, ← hx']
      exact ⟨fun t => C.mono hsub (hmem x t), h0 x, h1 x⟩
    let side : C(Sphere n × unitInterval, C.sets s) :=
      ⟨fun q => ⟨h.1 (attachingMap n c q.1) q.2, (old q.1).1 q.2⟩,
        ((h.1.comp (attachingMap n c)).uncurry.continuous).subtype_mk _⟩
    obtain ⟨H, h0, h1, hside⟩ := fillPrism n F G side
      (fun z => Subtype.ext (old z).2.1) (fun z => Subtype.ext (old z).2.2)
    refine ⟨((ContinuousMap.subtypeVal _).comp H).curry, ?_, ?_⟩
    · exact ⟨fun x t => (H (x, t)).2, fun x => congrArg Subtype.val (h0 x),
        fun x => congrArg Subtype.val (h1 x)⟩
    · intro z
      exact ContinuousMap.ext fun t => congrArg Subtype.val (hside z t)
  obtain ⟨H, hH⟩ := extendSkeleta good fill
  have diskRep (s : K.Simplex) (x : K.Realization) (hx : x ∈ range (K.simplexChart s)) :
      ∃ (n : ℕ) (c : Cell K.Realization n) (p : Disk n),
        label n c = s ∧ characteristic K.Realization n c p = x := by
    have hpos := Finset.card_pos.mpr (K.nonempty _ s.2)
    let n := s.1.card - 1
    let d : {s : K.Simplex // s.1.card = n + 1} := ⟨s, by dsimp [n]; omega⟩
    let c := (indices n).symm d
    have he : label n c = s := congrArg Subtype.val ((indices n).apply_symm_apply d)
    have hm : x ∈ closedCell K.Realization n c := by rwa [hclosed, he]
    obtain ⟨p, hp⟩ := hm
    exact ⟨n, c, p, he, hp⟩
  have endpoints (x : K.Realization) : H x 0 = f x ∧ H x 1 = g x := by
    let s : K.Simplex := ⟨x.1.weights.support, x.2⟩
    obtain ⟨n, c, p, _, rfl⟩ := diskRep s x ((simplicialChart_range K s x).mpr (by rfl))
    exact ⟨(hH n c).2.1 p, (hH n c).2.2 p⟩
  refine ⟨⟨⟨fun q => H q.2 q.1, H.uncurry.continuous.comp continuous_swap⟩,
    fun x => (endpoints x).1, fun x => (endpoints x).2⟩, ?_⟩
  intro t s x hx
  obtain ⟨n, c, p, he, rfl⟩ := diskRep s x hx
  exact he ▸ (hH n c).1 p t

theorem carriedHomotopy_conditional : Expected.carriedHomotopy.{u,v,w} := by
  intro M ι Z _ _ _ _ U
  dsimp only
  intro C f g hf hg
  exact existsCarriedHomotopy C f g hf hg

end Geo0702.Spin.Carriers

universe v8_closure_cff05e0682880d46_u0 v8_closure_cff05e0682880d46_u1 v8_closure_cff05e0682880d46_u2
theorem _root_.«Geo0702».«Spin».«Carriers».«carriedHomotopy» : _root_.«Geo0702».«Spin».«Carriers».«Expected».«carriedHomotopy».{v8_closure_cff05e0682880d46_u0, v8_closure_cff05e0682880d46_u1, v8_closure_cff05e0682880d46_u2} :=
  @_root_.«Geo0702».«Spin».«Carriers».«carriedHomotopy_conditional».{v8_closure_cff05e0682880d46_u0, v8_closure_cff05e0682880d46_u1, v8_closure_cff05e0682880d46_u2}
theorem _root_.«Geo0702».«Spin».«Carriers».«carriedMap» : _root_.«Geo0702».«Spin».«Carriers».«Expected».«carriedMap».{v8_closure_cff05e0682880d46_u0, v8_closure_cff05e0682880d46_u1, v8_closure_cff05e0682880d46_u2} :=
  @_root_.«Geo0702».«Spin».«Carriers».«carriedMap_conditional».{v8_closure_cff05e0682880d46_u0, v8_closure_cff05e0682880d46_u1, v8_closure_cff05e0682880d46_u2}
