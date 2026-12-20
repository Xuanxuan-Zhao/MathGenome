import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.NodalReduction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ShortJacobi
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.FiniteInertia
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

namespace Geo0702.Index.NodalReduction

open Set Filter MeasureTheory
open scoped ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.FrameData SmoothManifolds.BundleData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.GeodesicData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Index.ShortJacobi Specs.Geo0702.Index.NodalReduction
open Specs.Geo0702.Index.ParallelReduction
open Specs.Geo0702.Index.FormIndex (radical)
local notation "formIndex" => Specs.Geo0702.Index.FormIndex.index
local notation "formNullity" => Specs.Geo0702.Index.FormIndex.nullity
open Module (finrank)

universe u

section Algebra

variable {V N : Type u} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

omit [FiniteDimensional ℝ N] in
private theorem index_mono_of_negative_map {B : LinearMap.BilinForm ℝ V}
    {D : LinearMap.BilinForm ℝ N} (f : V →ₗ[ℝ] N)
    (hf : ∀ v, B v v < 0 → D (f v) (f v) < 0) : formIndex B ≤ formIndex D := by
  unfold Specs.Geo0702.Index.FormIndex.index
  apply iSup_le
  intro U
  let : FiniteDimensional ℝ U.val := U.property.1
  let L := f.comp U.val.subtype
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [eq_bot_iff]
    intro v hv
    by_contra hn
    have h := hf v (U.property.2 v v.property (fun hz => hn (Subtype.ext hz)))
    change f v.val = 0 at hv
    rw [hv, map_zero] at h
    exact (lt_irrefl 0) h
  let W : Submodule ℝ N := LinearMap.range L
  have hW : ∀ y ∈ W, y ≠ 0 → D y y < 0 := by
    rintro _ ⟨x, rfl⟩ h
    exact hf x (U.property.2 x x.property (fun hz => h (by simp [L, hz])))
  let T : {T : Submodule ℝ N // FiniteDimensional ℝ T ∧
      ∀ y ∈ T, y ≠ 0 → D y y < 0} := ⟨W, inferInstance, hW⟩
  have he := (LinearEquiv.ofInjective L hL).finrank_eq
  rw [he]
  exact le_iSup (fun T => (finrank ℝ T.val : ℕ∞)) T

private theorem reduction_algebra (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (ev : V →ₗ[ℝ] N) (j : N →ₗ[ℝ] V)
    (hj : ∀ x, ev (j x) = x)
    (hort : ∀ x (w : ev.ker), B (j x) w = 0)
    (hpos : ∀ w : ev.ker, w ≠ 0 → 0 < B w w) :
    let Q := B.compl₁₂ j j
    Q.IsSymm ∧ formIndex B = formIndex Q ∧ formNullity B = formNullity Q ∧
      FiniteDimensional ℝ (radical B) ∧
      ∃ U : Submodule ℝ V, FiniteDimensional ℝ U ∧
        (∀ v ∈ U, v ≠ 0 → B v v < 0) ∧ formIndex B = (finrank ℝ U : ℕ∞) := by
  let Q := B.compl₁₂ j j
  change Q.IsSymm ∧ _
  have hQ : Q.IsSymm := ⟨fun x y => hB.eq (j x) (j y)⟩
  let w (v : V) : ev.ker := ⟨v - j (ev v), by simp [hj]⟩
  have hw (v : V) : v = j (ev v) + (w v).val := by
    change v = j (ev v) + (v - j (ev v))
    abel
  have hdiag (v : V) : B v v = Q (ev v) (ev v) + B (w v) (w v) := by
    conv_lhs => rw [hw v]
    simp only [map_add, LinearMap.add_apply]
    have hs : B (w v) (j (ev v)) = B (j (ev v)) (w v) := hB.eq _ _
    rw [hort, hs, hort, add_zero, zero_add]
    rfl
  have hle : formIndex B ≤ formIndex Q := index_mono_of_negative_map ev fun v hv => by
    have hzero : 0 ≤ B (w v) (w v) := by
      by_cases hn : w v = 0
      · rw [hn]
        simp
      · exact (hpos _ hn).le
    linarith [hdiag v]
  obtain ⟨U, hU, hidx⟩ := Geo0702.Index.FiniteInertia.attainment_conditional Q hQ
  let T := U.map j
  have hjinj : Function.Injective j := Function.LeftInverse.injective hj
  let eU := Submodule.equivMapOfInjective j hjinj U
  have hT : ∀ v ∈ T, v ≠ 0 → B v v < 0 := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hU x hx (fun hz => h (by simp [hz]))
  have hdim : (finrank ℝ T : ℕ∞) = formIndex Q := by rw [← eU.finrank_eq, hidx]
  let witness : {T : Submodule ℝ V // FiniteDimensional ℝ T ∧
      ∀ v ∈ T, v ≠ 0 → B v v < 0} := ⟨T, inferInstance, hT⟩
  have hi : formIndex B = formIndex Q := le_antisymm hle (hdim ▸
    (le_iSup (fun T => (finrank ℝ T.val : ℕ∞)) witness))
  have hrad (x : N) : j x ∈ radical B ↔ x ∈ radical Q := by
    change B (j x) = 0 ↔ Q x = 0
    constructor
    · intro h
      ext y
      change B (j x) (j y) = 0
      rw [h, LinearMap.zero_apply]
    · intro h
      ext v
      change B (j x) v = 0
      rw [hw v, map_add, hort, add_zero]
      change Q x (ev v) = 0
      rw [h, LinearMap.zero_apply]
  have hwzero (v : radical B) : w v.val = 0 := by
    by_contra hn
    have hz : B v.val = 0 := v.property
    have hz' : B v.val (w v.val) = 0 := by rw [hz, LinearMap.zero_apply]
    conv at hz' => lhs; arg 1; rw [hw v.val]
    rw [map_add, LinearMap.add_apply, hort, zero_add] at hz'
    exact (ne_of_gt (hpos _ hn)) hz'
  let L : radical Q →ₗ[ℝ] radical B :=
    (j.comp (radical Q).subtype).codRestrict (radical B) fun x => (hrad x).2 x.property
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      exact Subtype.ext (hjinj (congrArg Subtype.val h))
    · intro v
      have hv : j (ev v.val) = v.val := by
        conv_rhs => rw [hw v.val]
        rw [hwzero v]
        simp
      have hm : ev v.val ∈ radical Q := (hrad _).1 (hv.symm ▸ v.property)
      exact ⟨⟨_, hm⟩, Subtype.ext hv⟩
  let e := LinearEquiv.ofBijective L hL
  let : FiniteDimensional ℝ (radical B) := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  exact ⟨hQ, hi, e.symm.rank_eq, inferInstance, T, inferInstance, hT, hi.trans hdim.symm⟩

private theorem assemble_nodal (J : Submodule ℝ V) (ev : V →ₗ[ℝ] N)
    (E : J ≃ₗ[ℝ] N) (hE : ∀ x : J, E x = ev x.val)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (horth : ∀ x : J, ∀ w : ev.ker, B x.val w.val = 0)
    (hpositive : ∀ w : ev.ker, w ≠ 0 → 0 < B w.val w.val) :
    NodalConclusion J ev B := by
  let j := J.subtype.comp E.symm.toLinearMap
  have hj (x : N) : ev (j x) = x := (hE _).symm.trans (E.apply_symm_apply x)
  have hsplit (V₀ : V) : ∃! p : J × ev.ker,
      p.1.val + p.2.val = V₀ := by
    let F := E.symm (ev V₀)
    let W : ev.ker := ⟨V₀ - F.val, by
      change ev (V₀ - j (ev V₀)) = 0
      rw [map_sub, hj, sub_self]⟩
    refine ⟨(F, W), ?_, ?_⟩
    · change F.val + (V₀ - F.val) = V₀
      abel
    · intro p hp
      have hp₂ : ev p.2.val = 0 := p.2.property
      have h₁ : p.1 = F := by
        apply E.injective
        have h := congrArg ev hp
        rw [map_add, hp₂, add_zero] at h
        exact (hE _).trans (h.trans (E.apply_symm_apply _).symm)
      apply Prod.ext h₁
      apply Subtype.ext
      change p.2.val = V₀ - F.val
      rw [← hp, h₁]
      abel
  refine ⟨E.symm, hj, hsplit, horth, hpositive, ?_⟩
  exact reduction_algebra B hB ev j hj (fun x w => horth (E.symm x) w) hpositive

end Algebra


section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}
  {γ : Segment C a b} (P : Partition a b)

open P202.Geometry.GeodesicCriticalityCorners (coefficientsAlong_congr_eqOn)
open private fieldRegular_mono from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

local notation "δ" => pieceSegment γ P

private theorem value_heq {X : Type*} {F : X → Type*} (f : (x : X) → F x)
    {s t : X} (h : s = t) : HEq (f s) (f t) := by
  subst t
  rfl

private theorem value_zero {X : Type*} {F : X → Type*} [∀ x, Zero (F x)]
    (f : (x : X) → F x) {s t : X} (h : s = t) (hs : f s = 0) : f t = 0 := by
  subst t
  exact hs

private theorem exists_piece (t : Icc a b) : ∃ i, t.val ∈ P.piece i :=
  P202.Geometry.IndexLemma.exists_closed_piece P.node P.strictMono.monotone
    (by simpa only [P.first, P.last] using t.property)

private theorem restrictedPhase (i : Fin (P.interiorNodes + 1)) :
    EqOn (δ i).phaseRepresentative γ.phaseRepresentative (P.piece i) := by
  intro s hs
  change γ.phase ⟨(projIcc _ _ (pieceOrder P i).le s).val, _⟩ =
    γ.phase (projIcc a b γ.ordered.le s)
  congr 1
  exact Subtype.ext ((congrArg Subtype.val (projIcc_of_mem (pieceOrder P i).le hs)).trans
    (congrArg Subtype.val (projIcc_of_mem γ.ordered.le (P.piece_subset i hs))).symm)

private theorem restrictedValue (i : Fin (P.interiorNodes + 1)) (V : γ.Field)
    {s : ℝ} (hs : s ∈ P.piece i) :
    HEq (extendField (δ i) (restrictField γ P i V) s) (extendField γ V s) := by
  have hsmall : P.node i.castSucc ≤ s ∧ s ≤ P.node i.succ := hs
  have ht : a ≤ s ∧ s ≤ b := P.piece_subset i hs
  simp only [extendField, ite_eq_left hsmall, ite_eq_left ht]
  let t := projIcc _ _ (pieceOrder P i).le s
  let t₀ : Icc a b := ⟨t, P.piece_subset i t.property⟩
  change HEq (V t₀) (V (projIcc a b γ.ordered.le s))
  have h : t₀ = projIcc a b γ.ordered.le s :=
    Subtype.ext ((congrArg Subtype.val (projIcc_of_mem (pieceOrder P i).le hs)).trans
      (congrArg Subtype.val (projIcc_of_mem γ.ordered.le ht)).symm)
  exact value_heq V h

private theorem restrict_regular (i : Fin (P.interiorNodes + 1)) (V : γ.Field)
    {m : ℕ∞} {K : Set ℝ} (hK : K ⊆ P.piece i) :
    FieldRegularOn m (δ i) (restrictField γ P i V) K ↔ FieldRegularOn m γ V K := by
  have hc : EqOn (baseCurve (δ i)) (baseCurve γ) K :=
    fun _ ht => congrArg (fun p : Phase S => p.1) (restrictedPhase P i (hK ht))
  have heq O hO (e : LocalFrame (tangentBundle S) O hO) :
      EqOn (P202.CurveConnectionData.coefficientsAlong e _ (extendField (δ i) (restrictField γ P i V)))
        (P202.CurveConnectionData.coefficientsAlong e _ (extendField γ V)) K :=
    coefficientsAlong_congr_eqOn e hc (fun _ ht => restrictedValue P i V (hK ht))
  constructor
  · intro h t ht O hO e hp
    obtain ⟨f, hf, hloc⟩ := h t ht O hO e ((hc ht).symm ▸ hp)
    exact ⟨f, hf, (heq O hO e).eventuallyEq_nhdsWithin.symm.trans hloc⟩
  · intro h t ht O hO e hp
    obtain ⟨f, hf, hloc⟩ := h t ht O hO e (hc ht ▸ hp)
    exact ⟨f, hf, (heq O hO e).eventuallyEq_nhdsWithin.trans hloc⟩

/-- Clip a finite partition to an arbitrary closed subinterval. -/
private theorem clip_partition (Q : Partition a b) {l r : ℝ} (hlr : l < r)
    (hs : Icc l r ⊆ Icc a b) :
    ∃ T : Partition l r, ∀ i, ∃ j, T.piece i ⊆ Q.piece j := by
  classical
  let A := insert l (insert r ((Finset.univ.image Q.node).filter (· ∈ Icc l r)))
  have hl : l ∈ A := Finset.mem_insert_self _ _
  have hr : r ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hA : ∀ s ∈ A, s ∈ Icc l r := by
    intro s h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact left_mem_Icc.mpr hlr.le
    rcases Finset.mem_insert.mp h with rfl | h
    · exact right_mem_Icc.mpr hlr.le
    exact (Finset.mem_filter.mp h).2
  have hcard : 2 ≤ A.card := by
    have hh : ({l, r} : Finset ℝ) ⊆ A := by simp [Finset.insert_subset_iff, hl, hr]
    simpa [Finset.card_pair hlr.ne] using Finset.card_le_card hh
  have hsize : A.card = (A.card - 2) + 2 := by omega
  let f := A.orderEmbOfFin hsize
  let T : Partition l r := {
    interiorNodes := A.card - 2
    node := f
    strictMono := f.strictMono
    first := by
      obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin A hsize).symm ▸ (show l ∈ (A : Set ℝ) from hl)
      exact le_antisymm (hk ▸ f.monotone (Fin.zero_le k)) (hA _ (A.orderEmbOfFin_mem hsize 0)).1
    last := by
      obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin A hsize).symm ▸ (show r ∈ (A : Set ℝ) from hr)
      exact le_antisymm (hA _ (A.orderEmbOfFin_mem hsize _)).2 (hk ▸ f.monotone (Fin.le_last k)) }
  refine ⟨T, fun i => ?_⟩
  let x := T.node i.castSucc
  let y := T.node i.succ
  have hxy : x < y := pieceOrder T i
  have hx := hA x (A.orderEmbOfFin_mem hsize i.castSucc)
  have hy := hA y (A.orderEmbOfFin_mem hsize i.succ)
  have hm : (x + y) / 2 ∈ Icc a b := hs ⟨by linarith [hx.1], by linarith [hy.2]⟩
  obtain ⟨j, hj⟩ := P202.Geometry.IndexLemma.exists_closed_piece Q.node Q.strictMono.monotone
    (by simpa only [Q.first, Q.last] using hm)
  have noNode (k : Fin (Q.interiorNodes + 2)) : Q.node k ∉ Ioo x y := by
    intro hk
    have hmem : Q.node k ∈ A := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        ⟨hx.1.trans hk.1.le, hk.2.le.trans hy.2⟩⟩
    obtain ⟨z, hz⟩ := (Finset.range_orderEmbOfFin A hsize).symm ▸
      (show Q.node k ∈ (A : Set ℝ) from hmem)
    have hz₁ : i.castSucc < z := f.lt_iff_lt.mp (hz.symm ▸ hk.1)
    have hz₂ : z < i.succ := f.lt_iff_lt.mp (hz.symm ▸ hk.2)
    change i.val < z.val at hz₁
    change z.val < i.val + 1 at hz₂
    omega
  exact ⟨j, Icc_subset_Icc
    (le_of_not_gt fun h => noNode _ ⟨h, by linarith [hj.1]⟩)
    (le_of_not_gt fun h => noNode _ ⟨by linarith [hj.2], h⟩)⟩

private theorem restrict_piecewise (i : Fin (P.interiorNodes + 1)) {m : ℕ∞} {V : γ.Field}
    (hV : IsPiecewiseRegular m γ V) : IsPiecewiseRegular m (δ i) (restrictField γ P i V) := by
  obtain ⟨Q, hQ⟩ := hV
  obtain ⟨T, hT⟩ := clip_partition Q (pieceOrder P i) (P.piece_subset i)
  refine ⟨T, fun k => ?_⟩
  obtain ⟨j, hj⟩ := hT k
  exact (restrict_regular P i V (T.piece_subset k)).mpr (fieldRegular_mono (hQ j) hj)

private theorem jacobi_regular_closed (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R) (γ : Segment C a b)
    (hpos : PositiveFixedIndex g R γ) (J : jacobiFields γ R) :
    FieldRegularOn ⊤ γ J.val (Icc a b) := by
  obtain ⟨I, q, hs, hq, heq⟩ := γ.extends_geodesic
  have hab := γ.ordered
  have hγ : γ = restrictSegmentValue C I q hq hab hs := by
    cases γ with
    | mk ordered phase _ =>
      dsimp [restrictSegmentValue] at heq ⊢
      congr 1
      exact funext fun t => (heq t).symm
  subst γ
  let γ := restrictSegmentValue C I q hq hab hs
  have hno := (Geo0702.Index.ShortJacobi.endpointInterpolation g C hC R hR γ hpos).1
  obtain ⟨F, O, hO, hb, hdom, U, hU, hsol⟩ :=
    Geo0702.Index.ShortJacobi.smoothInterpolation g C hC R hR I q hq hab hs hno
  let x := (F.atTime a).symm (J.val γ.left)
  let y := (F.atTime b).symm (J.val γ.right)
  obtain ⟨K, hKl, hKr, hK, huniq⟩ := hsol b hb hab hs x y
  have hJK : J = K := huniq J ((F.atTime a).apply_symm_apply _).symm ((F.atTime b).apply_symm_apply _).symm
  rw [hJK]
  apply (Geo0702.Index.ParallelReduction.field_regular_iff g hq hab hs F ⊤ K.val Subset.rfl).mpr
  have hsm : ContDiffOn ℝ ∞ (fun t => U t b (x, y)) I.carrier := by
    let f : ℝ → ℝ × ℝ × (Euclidean n × Euclidean n) := fun t => (t, b, (x, y))
    have hf : ContDiffOn ℝ ∞ f I.carrier :=
      contDiffOn_id.prodMk (contDiffOn_const (c := (b, (x, y))))
    exact hU.comp hf (fun _ ht => ⟨ht, hb, mem_univ _⟩)
  intro t ht
  refine ⟨_, hsm.contDiffAt (I.isOpen.mem_nhds (hs ht)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  change (F.atTime (projIcc a b hab.le s).val).symm (K.val (projIcc a b hab.le s)) = _
  rw [projIcc_of_mem hab.le hs', hK ⟨s, hs'⟩, LinearEquiv.symm_apply_apply]

private theorem all_node_eq (V W : FixedFields γ)
    (h : nodeEvaluation γ P V = nodeEvaluation γ P W) (k : Fin (P.interiorNodes + 2)) :
    V.val.val (nodeTime P k) = W.val.val (nodeTime P k) := by
  induction k using Fin.cases with
  | zero =>
    have ht : nodeTime P 0 = γ.left := Subtype.ext P.first
    rw [ht, V.property.1, W.property.1]
  | succ k =>
    induction k using Fin.lastCases with
    | last =>
      have ht : nodeTime P (Fin.last P.interiorNodes).succ = γ.right :=
        Subtype.ext (by exact P.last)
      rw [ht, V.property.2, W.property.2]
    | cast k =>
      exact congrFun h k

private theorem mem_broken_iff (R : CurvatureTensor S) (V : FixedFields γ) :
    V ∈ brokenJacobi γ P R ↔
      ∀ i, restrictField γ P i V.val.val ∈ jacobiFields (δ i) R := by
  simp only [brokenJacobi, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply,
    Submodule.subtype_apply]

private theorem evaluation_bijective (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (hpos : ∀ i, PositiveFixedIndex g R (δ i)) :
    Function.Bijective ((nodeEvaluation γ P).comp (brokenJacobi γ P R).subtype) := by
  classical
  choose E hE using fun i =>
    (Geo0702.Index.ShortJacobi.endpointInterpolation g C hC R hR (δ i) (hpos i)).2
  constructor
  · intro V W h
    have hnode := all_node_eq P V.val W.val h
    have hpieces (i : Fin (P.interiorNodes + 1)) :
        restrictField γ P i V.val.val = restrictField γ P i W.val.val := by
      let v : jacobiFields (δ i) R := ⟨_, (mem_broken_iff P R _).mp V.property i⟩
      let w : jacobiFields (δ i) R := ⟨_, (mem_broken_iff P R _).mp W.property i⟩
      apply congrArg Subtype.val ((E i).injective ?_ : v = w)
      rw [hE i v, hE i w]
      exact Prod.ext (hnode i.castSucc) (hnode i.succ)
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext t
    obtain ⟨i, hi⟩ := exists_piece P t
    exact congrFun (hpieces i) ⟨t, hi⟩
  · intro x
    let z : (k : Fin (P.interiorNodes + 2)) → TangentSpace S (γ.phase (nodeTime P k)).1 :=
      Fin.cases 0 (Fin.lastCases 0 x)
    have hz (k : Fin P.interiorNodes) : z k.succ.castSucc = x k := by
      change z k.castSucc.succ = x k
      simp [z]
    let J (i : Fin (P.interiorNodes + 1)) := (E i).symm (z i.castSucc, z i.succ)
    have hEnds (i : Fin (P.interiorNodes + 1)) :
        (J i).val (δ i).left = z i.castSucc ∧ (J i).val (δ i).right = z i.succ := by
      have h := (hE i (J i)).symm.trans ((E i).apply_symm_apply _)
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hagree (t : Icc a b) (i j : Fin (P.interiorNodes + 1))
        (hi : t.val ∈ P.piece i) (hj : t.val ∈ P.piece j) :
        (J i).val ⟨t, hi⟩ = (J j).val ⟨t, hj⟩ := by
      have adj (i j : Fin (P.interiorNodes + 1))
          (hi : t.val ∈ P.piece i) (hj : t.val ∈ P.piece j) (hij : i < j) :
          (J i).val ⟨t, hi⟩ = (J j).val ⟨t, hj⟩ := by
        have horder : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact hij
        have hle := P.strictMono.monotone horder
        have ht₁ : t.val = P.node i.succ := le_antisymm hi.2 (hle.trans hj.1)
        have hk : i.succ = j.castSucc := P.strictMono.injective (le_antisymm hle (hj.1.trans hi.2))
        have ht₂ : t.val = P.node j.castSucc := ht₁.trans (congrArg P.node hk)
        have he₁ : (⟨t, hi⟩ : Icc (P.node i.castSucc) (P.node i.succ)) = (δ i).right :=
          Subtype.ext ht₁
        have he₂ : (⟨t, hj⟩ : Icc (P.node j.castSucc) (P.node j.succ)) = (δ j).left :=
          Subtype.ext ht₂
        exact eq_of_heq ((value_heq (J i).val he₁).trans
          ((heq_of_eq (hEnds i).2).trans ((value_heq z hk).trans
            ((value_heq (J j).val he₂).trans (heq_of_eq (hEnds j).1)).symm)))
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact adj i j hi hj hij
      · rfl
      · exact (adj j i hj hi hij).symm
    let V : γ.Field := fun t => (J (exists_piece P t).choose).val
      ⟨t, (exists_piece P t).choose_spec⟩
    have hv (i : Fin (P.interiorNodes + 1)) : restrictField γ P i V = (J i).val := by
      funext t
      exact hagree ⟨t, P.piece_subset i t.property⟩ _ i _ t.property
    have hnodes (i : Fin (P.interiorNodes + 1)) :
        V (nodeTime P i.castSucc) = z i.castSucc ∧ V (nodeTime P i.succ) = z i.succ := by
      constructor
      · exact (congrFun (hv i) (δ i).left).trans (hEnds i).1
      · exact (congrFun (hv i) (δ i).right).trans (hEnds i).2
    have hreg : V ∈ piecewiseSmoothFields γ := ⟨P, fun i =>
      (restrict_regular P i V Subset.rfl).mp (by
        rw [hv]
        exact jacobi_regular_closed g hC R hR (δ i) (hpos i) (J i))⟩
    have ht₀ : nodeTime P (0 : Fin (P.interiorNodes + 1)).castSucc = γ.left :=
      Subtype.ext P.first
    have ht₁ : nodeTime P (Fin.last P.interiorNodes).succ = γ.right :=
      Subtype.ext P.last
    have hfix : V γ.left = 0 ∧ V γ.right = 0 :=
      ⟨value_zero V ht₀ (hnodes 0).1, value_zero V ht₁ (by
        exact (hnodes (Fin.last P.interiorNodes)).2.trans (by
          change z (Fin.last P.interiorNodes).succ = 0
          unfold z
          rw [Fin.cases_succ]
          simp))⟩
    let v : FixedFields γ := ⟨⟨V, hreg⟩, hfix⟩
    refine ⟨⟨v, (mem_broken_iff P R v).mpr (fun i => ?_)⟩, ?_⟩
    · change restrictField γ P i V ∈ jacobiFields (δ i) R
      rw [hv]
      exact (J i).property
    · funext k
      exact (hnodes k.castSucc).2.trans (hz k)

open P202.CurveConnectionData P202.SecondVariationData
open P202.Geometry.GeodesicCriticalityCorners
  (hasCovariantDerivativeWithinAt_congr_eqOn segmentVelocity_heq_of_eqOn cast_tangent_zero)

private theorem derivative_heq {c d : ℝ → M} {K : Set ℝ} {t : ℝ} (ht : t ∈ K)
    (hK : UniqueDiffWithinAt ℝ K t) {V : (s : ℝ) → TangentSpace S (c s)}
    {W : (s : ℝ) → TangentSpace S (d s)}
    (hc : EqOn c d K) (hv : ∀ s ∈ K, HEq (V s) (W s)) :
    HEq (covariantDerivativeWithin C c V K t) (covariantDerivativeWithin C d W K t) := by
  classical
  by_cases h : ∃ D, HasCovariantDerivativeWithinAt C c V K t D
  · have hd := P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_spec C h
    have he := hasCovariantDerivativeWithinAt_congr_eqOn C ht hc hv hd
    rw [P202.Geometry.CurveCovariantDerivative.covariantDerivativeWithin_eq C ht hK he]
    exact (cast_heq _ _).symm
  · have h' : ¬ ∃ D, HasCovariantDerivativeWithinAt C d W K t D := by
      rintro ⟨D, hD⟩
      exact h ⟨_, hasCovariantDerivativeWithinAt_congr_eqOn C ht hc.symm
        (fun s hs => (hv s hs).symm) hD⟩
    simp only [covariantDerivativeWithin, dite_eq_right h, dite_eq_right h']
    exact (cast_heq (congrArg (TangentSpace S) (hc ht)) (0 : TangentSpace S (c t))).symm.trans
      (heq_of_eq (cast_tangent_zero (hc ht)))

private theorem local_index (g : RiemannianMetric S) (R : CurvatureTensor S)
    (V W : γ.Field) (i : Fin (P.interiorNodes + 1)) :
    P202.SecondVariationData.indexForm g C R (baseCurve γ)
      (P.node i.castSucc) (P.node i.succ) (extendField γ V) (extendField γ W) =
    indexIntegral g R (δ i) (restrictField γ P i V) (restrictField γ P i W) := by
  let l := P.node i.castSucc
  let r := P.node i.succ
  have hc : EqOn (baseCurve (δ i)) (baseCurve γ) (Icc l r) :=
    fun _ ht => congrArg (fun p : Phase S => p.1) (restrictedPhase P i ht)
  unfold indexIntegral P202.SecondVariationData.indexForm
  apply intervalIntegral.integral_congr
  intro t ht
  have htr : t ∈ Icc l r := by
    rw [uIcc_of_le (pieceOrder P i).le] at ht
    exact ht
  have hdiff := uniqueDiffOn_Icc (pieceOrder P i) t htr
  have hv := restrictedValue P i V htr
  have hw := restrictedValue P i W htr
  have hv' := derivative_heq (C := C) htr hdiff hc (fun _ hs => restrictedValue P i V hs)
  have hw' := derivative_heq (C := C) htr hdiff hc (fun _ hs => restrictedValue P i W hs)
  have hT := segmentVelocity_heq_of_eqOn (S := S) (F := fun z : ℝ × ℝ => baseCurve (δ i) z.2)
    (G := fun z : ℝ × ℝ => baseCurve γ z.2) (pieceOrder P i) htr hc
  have hpair {p q : M} (hpq : p = q)
      {v w dv dw T : TangentSpace S p} {v₀ w₀ dv₀ dw₀ T₀ : TangentSpace S q}
      (hv : HEq v v₀) (hw : HEq w w₀) (hdv : HEq dv dv₀) (hdw : HEq dw dw₀)
      (ht : HEq T T₀) :
      pairing g p dv dw - pairing g p (R.val p v T T) w =
      pairing g q dv₀ dw₀ - pairing g q (R.val q v₀ T₀ T₀) w₀ := by
    subst q
    cases eq_of_heq hv
    cases eq_of_heq hw
    cases eq_of_heq hdv
    cases eq_of_heq hdw
    cases eq_of_heq ht
    rfl
  exact (hpair (hc htr) hv hw hv' hw' hT).symm

private theorem fixed_split (g : RiemannianMetric S) (R : CurvatureTensor S)
    (V W : FixedFields γ) :
    fixedIndexForm g R γ ⊤ (by simp) V W =
      ∑ i : Fin (P.interiorNodes + 1),
        indexIntegral g R (δ i) (restrictField γ P i V.val.val)
          (restrictField γ P i W.val.val) := by
  have hc1 (X : FixedFields γ) : X.val.val ∈ piecewiseC1Fields γ := by
    obtain ⟨Q, hQ⟩ := X.val.property
    exact ⟨Q, fun i t ht O hO e hp => by
      obtain ⟨f, hf, hr⟩ := hQ i t ht O hO e hp
      exact ⟨f, hf.of_le (by simp), hr⟩⟩
  let v : piecewiseC1Fields γ := ⟨_, hc1 V⟩
  let w : piecewiseC1Fields γ := ⟨_, hc1 W⟩
  let f := indexIntegrand g C R (baseCurve γ) a b (extendField γ v.val) (extendField γ w.val)
  have hf : IntervalIntegrable f volume a b := Geo0702.Index.IndexParts.indexIntegrable g R v w
  have hi (i : Fin (P.interiorNodes + 1)) :
      IntervalIntegrable f volume (P.node i.castSucc) (P.node i.succ) := by
    apply hf.mono_set
    rw [uIcc_of_le γ.ordered.le, uIcc_of_le (pieceOrder P i).le]
    exact P.piece_subset i
  let nodes (k : ℕ) := P.node ⟨min k (P.interiorNodes + 1), Nat.lt_succ_of_le (min_le_right ..)⟩
  have hn (i : Fin (P.interiorNodes + 1)) :
      nodes i.val = P.node i.castSucc ∧ nodes (i.val + 1) = P.node i.succ := by
    constructor <;> apply congrArg P.node <;> apply Fin.ext
    · exact min_eq_left (by omega)
    · exact min_eq_left (by omega)
  have hI (k : ℕ) (hk : k < P.interiorNodes + 1) :
      IntervalIntegrable f volume (nodes k) (nodes (k + 1)) := by
    rw [(hn ⟨k, hk⟩).1, (hn ⟨k, hk⟩).2]
    exact hi ⟨k, hk⟩
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals hI).symm
  rw [show nodes 0 = a by simpa [nodes] using P.first,
      show nodes (P.interiorNodes + 1) = b by
        exact (congrArg P.node (Fin.ext (min_self _))).trans P.last,
      ← Fin.sum_univ_eq_sum_range] at hsum
  change (∫ t in a..b, f t) = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hn i).1, (hn i).2]
  exact (Geo0702.Index.IndexParts.indexRestriction g R v w
    (nodeTime P i.castSucc).property.1 (pieceOrder P i)
    (nodeTime P i.succ).property.2).trans (local_index P g R V.val.val W.val.val i)

private def restrict_zero_nodes (W : (nodeEvaluation γ P).ker)
    (i : Fin (P.interiorNodes + 1)) : FixedFields (δ i) := by
  have hw : nodeEvaluation γ P W.val = nodeEvaluation γ P 0 := by
    rw [W.property, map_zero]
  exact ⟨⟨_, restrict_piecewise P i W.val.val.property⟩,
    all_node_eq P W.val 0 hw i.castSucc, all_node_eq P W.val 0 hw i.succ⟩

private theorem orthogonal (g : RiemannianMetric S) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (J : brokenJacobi γ P R) (W : (nodeEvaluation γ P).ker) :
    fixedIndexForm g R γ ⊤ (by simp) J.val W.val = 0 := by
  rw [fixed_split P]
  apply Finset.sum_eq_zero
  intro i _
  have h := (mem_broken_iff P R J.val).mp J.property i
  obtain ⟨D, hD⟩ := (show (δ i).IsJacobi R _ from h)
  let w := restrict_zero_nodes P W i
  have hleft : extendField (δ i) w.val.val (P.node i.castSucc) = 0 := by
    have ht : P.node i.castSucc ≤ P.node i.castSucc ∧ P.node i.castSucc ≤ P.node i.succ :=
      (δ i).left.property
    rw [extendField, ite_eq_left ht]
    unfold Segment.fieldRepresentative
    exact value_zero w.val.val (projIcc_of_mem (pieceOrder P i).le ht).symm w.property.1
  have hright : extendField (δ i) w.val.val (P.node i.succ) = 0 := by
    have ht : P.node i.castSucc ≤ P.node i.succ ∧ P.node i.succ ≤ P.node i.succ :=
      (δ i).right.property
    rw [extendField, ite_eq_left ht]
    unfold Segment.fieldRepresentative
    exact value_zero w.val.val (projIcc_of_mem (pieceOrder P i).le ht).symm w.property.2
  have hz := Geo0702.Index.IndexParts.jacobiGreen g hC R hR (m := ⊤) (by simp)
    _ D w.val hD
  rw [hright, hleft] at hz
  have hz' : indexIntegral g R (δ i) (restrictField γ P i J.val.val.val) w.val.val = 0 := by
    simpa only [P202.MetricData.pairing, map_zero, sub_self] using hz
  exact hz'

private theorem some_restriction_ne_zero (W : (nodeEvaluation γ P).ker)
    (hW : W ≠ 0) : ∃ i, restrict_zero_nodes P W i ≠ 0 := by
  by_contra! h
  have hfield : W.val.val.val = 0 := by
    funext t
    obtain ⟨i, hi⟩ := exists_piece P t
    have hres : restrictField γ P i W.val.val.val = 0 :=
      congrArg (fun X : FixedFields (δ i) => X.val.val) (h i)
    exact congrFun hres ⟨t, hi⟩
  exact hW (Subtype.ext (Subtype.ext (Subtype.ext hfield)))

private theorem positive_kernel (g : RiemannianMetric S) (R : CurvatureTensor S)
    (hpos : ∀ i, PositiveFixedIndex g R (δ i))
    (W : (nodeEvaluation γ P).ker) (hW : W ≠ 0) :
    0 < fixedIndexForm g R γ ⊤ (by simp) W.val W.val := by
  let w := restrict_zero_nodes P W
  let B (i : Fin (P.interiorNodes + 1)) := fixedIndexForm g R (δ i) ⊤ (by simp)
  let f (i : Fin (P.interiorNodes + 1)) := B i (w i) (w i)
  have hsum : fixedIndexForm g R γ ⊤ (by simp) W.val W.val = ∑ i, f i :=
    fixed_split P g R W.val W.val
  rw [hsum]
  obtain ⟨i, hi⟩ := some_restriction_ne_zero P W hW
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, hpos i (w i) hi⟩
  by_cases h : w j = 0
  · change 0 ≤ B j (w j) (w j)
    rw [h, map_zero]
  · exact (hpos j (w j) h).le

end Geometry

open private restrictedIndex restrictedNullity submoduleIndex submoduleNullity from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

theorem nodalReduction : Reduction.{u} := by
  intro n M _ S g C hC R hR a b γ P hpos
  let ev := nodeEvaluation γ P
  let L := ev.comp (brokenJacobi γ P R).subtype
  let E := LinearEquiv.ofBijective L (evaluation_bijective P g hC R hR hpos)
  let (i : Fin P.interiorNodes) : FiniteDimensional ℝ
      (TangentSpace S (γ.phase (interiorTime P i)).1) := by
    obtain ⟨O, hO, hp, ⟨f⟩⟩ :=
      SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S)
        (γ.phase (interiorTime P i)).1
    exact (f.basis ⟨_, hp⟩).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (NodalValues γ P) := FiniteDimensional.finiteDimensional_pi' ℝ _
  let B := fixedIndexForm g R γ ⊤ (by simp)
  have hB : B.IsSymm :=
    ⟨fun v w => (Geo0702.Index.IndexParts.indexSymmetric (γ := γ) g hC R hR (m := ⊤) le_top).2 v w⟩
  have horth := orthogonal (γ := γ) P g hC R hR
  have hpositive := positive_kernel (γ := γ) P g R hpos
  let F := fun t : Icc a b => TangentSpace S (γ.phase t).1
  let AG : AddCommGroup γ.Field :=
    @Pi.addCommGroup _ F (fun t => Submodule.addCommGroup (pointDerivations (germEvaluation S (γ.phase t).1)))
  let AM : @Module ℝ γ.Field _ AG.toAddCommMonoid :=
    @Pi.module _ F ℝ _ _ (fun t => Submodule.module (pointDerivations (germEvaluation S (γ.phase t).1)))
  let EG : AddCommGroup (piecewiseSmoothFields γ) :=
    @Submodule.addCommGroup ℝ γ.Field _ AG AM (piecewiseSmoothFields γ)
  let EM : @Module ℝ (piecewiseSmoothFields γ) _ EG.toAddCommMonoid :=
    @Submodule.module ℝ γ.Field _ AG.toAddCommMonoid AM (piecewiseSmoothFields γ)
  let VG : AddCommGroup (FixedFields γ) :=
    @Submodule.addCommGroup ℝ (piecewiseSmoothFields γ) _ EG EM (FixedFields γ)
  let VM : @Module ℝ (FixedFields γ) _ VG.toAddCommMonoid :=
    @Submodule.module ℝ (piecewiseSmoothFields γ) _ EG.toAddCommMonoid EM (FixedFields γ)
  let := VG
  let := VM
  have h := @assemble_nodal (FixedFields γ) (NodalValues γ P) VG VM
    Pi.addCommGroup (Pi.module _ _ ℝ) ‹FiniteDimensional ℝ (NodalValues γ P)›
    (brokenJacobi γ P R) ev E (fun _ => rfl) B hB horth hpositive
  obtain ⟨e, hev, hsplit, hort, hpos', hsymm, hi, hn, hfinite, U, hU, hneg, hdim⟩ := h
  let := hfinite
  let := hU
  simp only [nodalForm, fixedIndex, fixedNullity, restrictedIndex, restrictedNullity,
    submoduleIndex, submoduleNullity]
  exact ⟨e, hev, hsplit, hort, hpos', (LinearMap.BilinForm.isSymm_iff.mpr hsymm), hi, hn,
    Module.rank_lt_aleph0 ℝ (radical B), U, finrank ℝ U, (Module.finrank_eq_rank ℝ U).symm,
    hneg, hdim⟩

end Geo0702.Index.NodalReduction
