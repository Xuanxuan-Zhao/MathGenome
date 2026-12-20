import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeTopology
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConnectionForms

set_option autoImplicit false

namespace Geo0702.Causal.ConeTopology

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleOperationsData
open _root_.P202.MetricData (tangentStructure tangentRealization)
open _root_.P202.ConnectionData (tangentBundle originalField)
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ConeTopology
open Set Filter
open scoped Topology BigOperators

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}

noncomputable local instance totalTopology : TopologicalSpace (TotalSpace S) :=
  (tangentStructure S).topology

private theorem continuous_projection : Continuous (projection S) :=
  continuous_iff_continuousAt.mpr
    (fun z => (SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) z).1)

private theorem coordinates_pairing (m : PseudoMetric S) (i : TangentIndex S)
    (p : M) (hp : p ∈ (tangentBundle S).baseSet i) (u v : TangentSpace S p) :
    let T := (tangentBundle S).trivialization i
    m.form p u v = ∑ j, ∑ k,
      (T ⟨p, u⟩).2 j * ((T ⟨p, v⟩).2 k *
        m.form p (T.symm p (Pi.single j 1)) (T.symm p (Pi.single k 1))) := by
  classical
  let B := tangentBundle S
  let T := B.trivialization i
  let := B.linear i
  let L := T.linearEquivAt ℝ p (B.trivialization_baseSet i ▸ hp)
  have hexpand (x : TangentSpace S p) :
      x = ∑ j, (T ⟨p, x⟩).2 j • T.symm p (Pi.single j 1) := by
    have hsum (a : Euclidean n) : ∑ j, a j • (Pi.single j 1 : Euclidean n) = a := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Fintype.sum_eq_single k (fun j hj => by simp [Pi.single_eq_of_ne hj.symm]) |>.trans
        (by simp)
    have hx := congrArg L.symm (hsum (L x))
    rw [LinearEquiv.symm_apply_apply] at hx
    simpa only [map_sum, map_smul, L,
      Bundle.Trivialization.linearEquivAt_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply] using hx.symm
  dsimp only
  conv_lhs => rw [hexpand u, hexpand v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- Continuity of a smooth metric evaluated on continuous vectors over a common base. -/
theorem continuousAt_pairing (m : PseudoMetric S) {A : Type v} [TopologicalSpace A]
    (p : A → M) (X Y : (a : A) → TangentSpace S (p a)) {a : A}
    (hX : ContinuousAt (fun b => (⟨p b, X b⟩ : TotalSpace S)) a)
    (hY : ContinuousAt (fun b => (⟨p b, Y b⟩ : TotalSpace S)) a) :
    ContinuousAt (fun b => m.form (p b) (X b) (Y b)) a := by
  let R := tangentRealization S
  let B := tangentBundle S
  let F (z : TotalSpace S) : Bundle.TotalSpace (Euclidean n) (TangentSpace S) := ⟨z.1, z.2⟩
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun z =>
    (R.smooth_from_original z).1)
  have hp : ContinuousAt p a := continuous_projection.continuousAt.comp hX
  obtain ⟨i, hi⟩ := B.covers (p a)
  let T := B.trivialization i
  have hbase : p a ∈ T.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hcoord (Z : (b : A) → TangentSpace S (p b))
      (hZ : ContinuousAt (fun b => (⟨p b, Z b⟩ : TotalSpace S)) a) (j : Fin n) :
      ContinuousAt (fun b => (T ⟨p b, Z b⟩).2 j) a := by
    have hz : (⟨p a, Z a⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S)) ∈ T.source :=
      T.mem_source.mpr hbase
    have hFZ : ContinuousAt
        (fun b => (⟨p b, Z b⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) a :=
      hF.continuousAt.comp hZ
    have hTZ : ContinuousAt (fun b => T ⟨p b, Z b⟩) a :=
      (T.toOpenPartialHomeomorph.continuousAt hz).comp (f := fun b =>
        (⟨p b, Z b⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) hFZ
    exact (continuous_apply j).continuousAt.comp
      (f := fun b => (T ⟨p b, Z b⟩).2) hTZ.snd
  have hsum : ContinuousAt (fun b => ∑ j, ∑ k,
      (T ⟨p b, X b⟩).2 j * ((T ⟨p b, Y b⟩).2 k *
        m.form (p b) (T.symm (p b) (Pi.single j 1)) (T.symm (p b) (Pi.single k 1)))) a := by
    apply tendsto_finsetSum _ (fun j _ => ?_)
    apply tendsto_finsetSum _ (fun k _ => ?_)
    exact (hcoord X hX j).mul ((hcoord Y hY k).mul (((m.smooth i j k) _ hi).1.comp hp))
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hp (T.open_baseSet.mem_nhds hbase)] with b hb
  exact coordinates_pairing m i (p b) ((B.trivialization_baseSet i) ▸ hb) (X b) (Y b)

theorem localFutureField : LocalFutureFieldType.{u} := by
  intro n M _ S g o p w hw
  obtain ⟨X, hX⟩ :=
    P202.Geometry.ConnectionForms.section_evaluation_surjective (tangentBundle S) p w
  let Y := originalField S X
  have hcont : Continuous (fun q => (⟨q, Y.val q⟩ : TotalSpace S)) :=
    continuous_iff_continuousAt.mpr (fun q => (Y.smooth q).1)
  refine ⟨{q | Y.val q ∈ o.future q}, o.open_future.preimage hcont, ?_,
    Y.val, hX, fun q _ => Y.smooth q, fun q hq => hq⟩
  change X.val p ∈ o.future p
  simpa only [hX] using hw


/-- The orientation supplies a future vector at every point, so local existence
does not require a specified initial vector. -/
theorem existsLocalFutureField (o : TimeOrientation g) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ X : (q : M) → TangentSpace S q,
      ManifoldSmoothOn S.smoothStructure.val (tangentStructure S).manifold.smoothStructure.val
        (fun q => (⟨q, X q⟩ : TotalSpace S)) U ∧
      ∀ q ∈ U, X q ∈ o.future q := by
  obtain ⟨w, hw, he⟩ := o.component p
  have hwf : w ∈ o.future p := by
    rw [he]
    exact @mem_connectedComponentIn _ (fiberTopology S p) w _ hw
  obtain ⟨U, hU, hp, X, _, hX, hfuture⟩ := localFutureField o p w hwf
  exact ⟨U, hU, hp, X, hX, hfuture⟩

private theorem continuous_square (g : LorentzMetric S) :
    Continuous (fun z : TotalSpace S => g.toPseudoMetric.form z.1 z.2 z.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_pairing g.toPseudoMetric Sigma.fst Sigma.snd Sigma.snd
      continuousAt_id continuousAt_id

private theorem continuousAt_field_pairing (g : LorentzMetric S)
    (X : (p : M) → TangentSpace S p) (z : TotalSpace S)
    (hX : ContinuousAt (fun p => (⟨p, X p⟩ : TotalSpace S)) z.1) :
    ContinuousAt (fun y : TotalSpace S => g.toPseudoMetric.form y.1 (X y.1) y.2) z := by
  have hp : ContinuousAt (projection S) z := continuous_projection.continuousAt
  exact continuousAt_pairing g.toPseudoMetric Sigma.fst (fun y => X y.1) Sigma.snd
    (hX.comp hp) continuousAt_id

private theorem exists_local_sign_test (o : TimeOrientation g) (z : TotalSpace S) :
    ∃ f : TotalSpace S → ℝ, ContinuousAt f z ∧
      ∀ᶠ y in 𝓝 z, g.toPseudoMetric.form y.1 y.2 y.2 ≤ 0 →
        (y.2 ∈ o.closedFuture y.1 ↔ f y ≤ 0) ∧
        (y.2 ∈ @closure _ (fiberTopology S y.1) (o.past y.1) ↔ 0 ≤ f y) ∧
        (y.2 ∈ o.futureCausal y.1 ↔ f y < 0) ∧
        (y.2 ∈ @closure _ (fiberTopology S y.1) (o.past y.1) \ {0} ↔ 0 < f y) := by
  obtain ⟨U, hU, hzU, X, hX, hfuture⟩ := existsLocalFutureField o z.1
  refine ⟨fun y => g.toPseudoMetric.form y.1 (X y.1) y.2,
    continuousAt_field_pairing g X z (hX z.1 hzU).1, ?_⟩
  have hp : ContinuousAt (projection S) z := continuous_projection.continuousAt
  filter_upwards [hp (hU.mem_nhds hzU)] with y hy hq
  exact ConeAlgebra.timeDirectionSign o y.1 (X y.1) y.2 (hfuture y.1 hy) hq

private theorem cone_square_nonpos (o : TimeOrientation g) (p : M) (w : TangentSpace S p) :
    (w ∈ o.closedFuture p ∨ w ∈ @closure _ (fiberTopology S p) (o.past p)) →
      g.toPseudoMetric.form p w w ≤ 0 := by
  obtain ⟨e, he, _, _, hf, hp⟩ := ConeAlgebra.adaptedCoordinates o p
  rw [he, real_inner_self_eq_norm_sq]
  rintro (h | h)
  · have hle := (hf w).1 h
    have hs := sq_le_sq' (by linarith [norm_nonneg (e w).2] : -(e w).1 ≤ ‖(e w).2‖) hle
    linarith
  · have hle : ‖(e w).2‖ ≤ -(e w).1 := by linarith [(hp w).1 h]
    have hs := sq_le_sq' (by linarith [norm_nonneg (e w).2] : -(-(e w).1) ≤ ‖(e w).2‖) hle
    nlinarith

theorem closedTimeCones : ClosedTimeConesType.{u} := by
  intro n M _ S g o
  constructor <;> rw [← isOpen_compl_iff] <;> apply isOpen_iff_mem_nhds.2 <;> intro z hz
  · change z.2 ∉ o.closedFuture z.1 at hz
    by_cases hq : g.toPseudoMetric.form z.1 z.2 z.2 ≤ 0
    · obtain ⟨f, hf, hs⟩ := exists_local_sign_test o z
      have hfpos : 0 < f z := lt_of_not_ge (fun h => hz ((hs.self_of_nhds hq).1.mpr h))
      filter_upwards [hs, continuousAt_const.eventually_lt hf hfpos] with y hy hpos hyF
      exact hpos.not_ge ((hy (cone_square_nonpos o y.1 y.2 (Or.inl hyF))).1.mp hyF)
    · filter_upwards [continuousAt_const.eventually_lt
        (continuous_square g).continuousAt (lt_of_not_ge hq)] with y hy hyF
      exact hy.not_ge (cone_square_nonpos o y.1 y.2 (Or.inl hyF))
  · change z.2 ∉ @closure _ (fiberTopology S z.1) (o.past z.1) at hz
    by_cases hq : g.toPseudoMetric.form z.1 z.2 z.2 ≤ 0
    · obtain ⟨f, hf, hs⟩ := exists_local_sign_test o z
      have hfneg : f z < 0 := lt_of_not_ge (fun h => hz ((hs.self_of_nhds hq).2.1.mpr h))
      filter_upwards [hs, hf.eventually_lt continuousAt_const hfneg] with y hy hneg hyP
      exact hneg.not_ge ((hy (cone_square_nonpos o y.1 y.2 (Or.inr hyP))).2.1.mp hyP)
    · filter_upwards [continuousAt_const.eventually_lt
        (continuous_square g).continuousAt (lt_of_not_ge hq)] with y hy hyP
      exact hy.not_ge (cone_square_nonpos o y.1 y.2 (Or.inr hyP))

private theorem causal_nonzero_nonpos {p : M} (w : TangentSpace S p) (h : IsCausal g.toPseudoMetric w) :
    w ≠ 0 ∧ g.toPseudoMetric.form p w w ≤ 0 := by
  rcases h with ht | hn
  · exact ⟨ht.1, ht.2.le⟩
  · exact ⟨hn.1, hn.2.le⟩

theorem openTimeDirections : OpenTimeDirectionsType.{u} := by
  intro n M _ S g o
  let C := {z : TotalSpace S | IsCausal g.toPseudoMetric z.2}
  constructor <;> apply isOpen_iff_mem_nhds.2 <;> intro z hz
  · change z.val.2 ∈ o.futureCausal z.val.1 at hz
    obtain ⟨f, hf, hs⟩ := exists_local_sign_test o z.val
    have hneg := (hs.self_of_nhds (causal_nonzero_nonpos z.val.2 z.property).2).2.2.1.mp hz
    have h := hs.and (hf.eventually_lt continuousAt_const hneg)
    exact ((continuous_subtype_val.continuousAt (x := (z : C))).tendsto.eventually h).mono fun y ⟨hy, hsign⟩ =>
      (hy (causal_nonzero_nonpos y.val.2 y.property).2).2.2.1.mpr hsign
  · change z.val.2 ∈ @closure _ (fiberTopology S z.val.1) (o.past z.val.1) \ {0} at hz
    obtain ⟨f, hf, hs⟩ := exists_local_sign_test o z.val
    have hpos := (hs.self_of_nhds (causal_nonzero_nonpos z.val.2 z.property).2).2.2.2.mp hz
    have h := hs.and (continuousAt_const.eventually_lt hf hpos)
    exact ((continuous_subtype_val.continuousAt (x := (z : C))).tendsto.eventually h).mono fun y ⟨hy, hsign⟩ =>
      (hy (causal_nonzero_nonpos y.val.2 y.property).2).2.2.2.mpr hsign

theorem constantTimeDirection : ConstantTimeDirectionType.{u,v} := by
  intro n M _ S g o A _ J V hJ hV hcausal
  let C := {z : TotalSpace S | IsCausal g.toPseudoMetric z.2}
  let W (t : J) : C := ⟨V t, hcausal t t.property⟩
  have hW : Continuous W := hV.domRestrict.subtype_mk _
  let F : Set C := {z | z.val.2 ∈ o.futureCausal z.val.1}
  let P : Set C :=
    {z | z.val.2 ∈ @closure _ (fiberTopology S z.val.1) (o.past z.val.1) \ {0}}
  obtain ⟨hF, hP⟩ := openTimeDirections o
  have hpartition (z : C) : (z ∈ F ∨ z ∈ P) ∧ ¬ (z ∈ F ∧ z ∈ P) := by
    obtain ⟨t, ht, hcomp⟩ := o.component z.val.1
    have htF : t ∈ o.future z.val.1 := by
      rw [hcomp]
      exact @mem_connectedComponentIn _ (fiberTopology S z.val.1) t _ ht
    obtain ⟨hne, hle⟩ := causal_nonzero_nonpos z.val.2 z.property
    have hsign := ConeAlgebra.timeDirectionSign o z.val.1 t z.val.2 htF hle
    have hnonzero : g.toPseudoMetric.form z.val.1 t z.val.2 ≠ 0 := fun he =>
      (ConeAlgebra.timelikeOrthogonalPositive z.val.1 t z.val.2 ht hne he).not_ge hle
    change (z ∈ F ∨ z ∈ P) ∧ ¬ (z ∈ F ∧ z ∈ P)
    have hf : z ∈ F ↔ g.toPseudoMetric.form z.val.1 t z.val.2 < 0 := hsign.2.2.1
    have hp : z ∈ P ↔ 0 < g.toPseudoMetric.form z.val.1 t z.val.2 := hsign.2.2.2
    rw [hf, hp]
    exact ⟨hnonzero.lt_or_gt, fun h => h.1.not_gt h.2⟩
  have hdisj : Disjoint F P := Set.disjoint_left.mpr fun z hf hp =>
    (hpartition z).2 ⟨hf, hp⟩
  have hconn : IsPreconnected (range W) := by
    let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ
    exact isPreconnected_range hW
  rcases hconn.subset_or_subset hF hP hdisj (fun z _ => (hpartition z).1) with hf | hp
  · exact Or.inl fun t ht => hf (mem_range_self (⟨t, ht⟩ : J))
  · exact Or.inr fun t ht => hp (mem_range_self (⟨t, ht⟩ : J))


private theorem component_iff_pairing (p : M) (t w : TangentSpace S p)
    (ht : IsTimelike g.toPseudoMetric t) :
    w ∈ @connectedComponentIn _ (fiberTopology S p)
        {v | IsTimelike g.toPseudoMetric v} t ↔
      IsTimelike g.toPseudoMetric w ∧ g.toPseudoMetric.form p t w < 0 := by
  let : TopologicalSpace (TangentSpace S p) := fiberTopology S p
  let cover := S.smoothStructure.property.1.1 p
  let c := Classical.choose cover
  let hc := Classical.choose_spec cover
  let d := (tangentStructure S).fiberCoordinates.equiv c hc.1 p hc.2
  let f := d.toEquiv.toHomeomorphOfIsInducing (show Topology.IsInducing d from ⟨rfl⟩)
  let D : Set (TangentSpace S p) := {v | IsTimelike g.toPseudoMetric v}
  let B := g.toPseudoMetric.form p
  change w ∈ connectedComponentIn D t ↔ IsTimelike g.toPseudoMetric w ∧ B t w < 0
  constructor
  · intro hw
    have hB : Continuous (B t) := by
      have h := ((B t).comp d.symm.toLinearMap).continuous_of_finiteDimensional
      convert h.comp f.continuous using 1
      funext x
      change B t x = B t (d.symm (d x))
      rw [LinearEquiv.symm_apply_apply]
    refine ⟨connectedComponentIn_subset D t hw, ?_⟩
    apply isPreconnected_connectedComponentIn.gt_of_ne (f := B t) hB.continuousOn ?_ ?_ hw
    · intro x hx he
      have htx : IsTimelike g.toPseudoMetric x := connectedComponentIn_subset D t hx
      exact (ConeAlgebra.timelikeOrthogonalPositive p t x ht htx.1 he).not_gt htx.2
    · exact ⟨t, mem_connectedComponentIn ht, ht.2⟩
  · rintro ⟨hw, htw⟩
    let path (r : ℝ) := (1 - r) • t + r • w
    have hpath : Continuous path := by
      have h : Continuous (fun r : ℝ => (1 - r) • d t + r • d w) :=
        (continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)
      have heq (r : ℝ) : path r = f.symm ((1 - r) • d t + r • d w) := by
        change (1 - r) • t + r • w = d.symm _
        simp
      simpa only [Function.comp_def, ← heq] using f.symm.continuous.comp h
    have hD : path '' Icc (0 : ℝ) 1 ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      have hrt : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
      have hvr : B (path r) (path r) < 0 := by
        have htt : B t t < 0 := ht.2
        have hww : B w w < 0 := hw.2
        have hwt : B w t = B t w := g.toPseudoMetric.symmetric p w t
        have hcross := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrt hr.1) htw.le
        simp only [path, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hwt]
        rcases hrt.eq_or_lt with hzero | hpos
        · have hr1 : r = 1 := by linarith
          simpa [hr1] using hww
        · nlinarith [mul_neg_of_pos_of_neg (mul_pos hpos hpos) htt,
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hww.le]
      exact ⟨fun hz => by simp [hz] at hvr, hvr⟩
    have htImage : t ∈ path '' Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [path]⟩
    have hwImage : w ∈ path '' Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [path]⟩
    exact (isPreconnected_Icc.image path hpath.continuousOn).subset_connectedComponentIn
      htImage hD hwImage

theorem timeOrientationOfField : TimeOrientationOfFieldType.{u} := by
  intro n M _ S g X hX htime
  let F (p : M) : Set (TangentSpace S p) := @connectedComponentIn _ (fiberTopology S p)
    {v | IsTimelike g.toPseudoMetric v} (X p)
  refine ⟨⟨F, fun p => ⟨X p, htime p, rfl⟩, ?_⟩, fun _ => rfl⟩
  have hF : {z : TotalSpace S | z.2 ∈ F z.1} =
      {z | g.toPseudoMetric.form z.1 z.2 z.2 < 0} ∩
      {z | g.toPseudoMetric.form z.1 (X z.1) z.2 < 0} := by
    ext z
    change z.2 ∈ F z.1 ↔ g.toPseudoMetric.form z.1 z.2 z.2 < 0 ∧
      g.toPseudoMetric.form z.1 (X z.1) z.2 < 0
    rw [component_iff_pairing z.1 (X z.1) z.2 (htime z.1)]
    exact ⟨fun h => ⟨h.1.2, h.2⟩,
      fun h => ⟨⟨fun hz => by simpa [hz] using h.1, h.1⟩, h.2⟩⟩
  rw [hF]
  have hpair : Continuous (fun z : TotalSpace S => g.toPseudoMetric.form z.1 (X z.1) z.2) :=
    continuous_iff_continuousAt.mpr fun z => continuousAt_field_pairing g X z (hX z.1).1
  exact (isOpen_lt (continuous_square g) continuous_const).inter
    (isOpen_lt hpair continuous_const)

end Geo0702.Causal.ConeTopology
