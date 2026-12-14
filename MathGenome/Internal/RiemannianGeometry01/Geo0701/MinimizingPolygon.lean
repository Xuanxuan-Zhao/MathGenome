import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MinimizingPolygon
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.BoundedPolygonReduction
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopClassTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopLength
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Semicontinuity.Basic

import MathGenome.Internal.RiemannianGeometry01.Geo0701.BoundedPolygonReduction
set_option autoImplicit false

namespace Geo0701.MinimizingPolygon

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.CompleteExponentialData P202.ConvexNormalData
open _root_.Specs.Geo0701.ShortLoopHomotopy
open Geo0701.ShortPolygons.Specs
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic nontrivial length constant)
open Set unitInterval
open scoped ENNReal Topology

universe u

private theorem node_zero (k : ℕ) : node (0 : Fin (k + 2)) = 0 := by simp [node]

private theorem node_last (k : ℕ) : node (Fin.last (k + 1)) = 1 := by
  simp [node, show (k : ℝ) + 1 ≠ 0 by positivity]

private theorem node_strictMono (k : ℕ) : StrictMono (@node k) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by exact_mod_cast hij)

private noncomputable def nodeI {k : ℕ} (i : Fin (k + 2)) : I :=
  ⟨node i, by
    constructor
    · simpa only [node_zero] using (node_strictMono k).monotone (Fin.zero_le i)
    · simpa only [node_last] using (node_strictMono k).monotone (Fin.le_last i)⟩

private theorem mem_edge {k : ℕ} (t : I) :
    ∃ i : Fin (k + 1), (t : ℝ) ∈ Icc (node i.castSucc) (node i.succ) := by
  let a : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  by_cases ht : (t : ℝ) = 1
  · refine ⟨Fin.last k, ?_, ?_⟩
    · rw [ht, ← node_last k]
      exact (node_strictMono k).monotone (Fin.le_last _)
    · simpa [ht] using (node_last k).ge
  · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    let i := ⌊a * (t : ℝ)⌋₊
    have hi₀ : (i : ℝ) ≤ a * t := Nat.floor_le (mul_nonneg ha.le t.2.1)
    have hi₁ : a * (t : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi : i < k + 1 := by
      have hh : (i : ℝ) < a := hi₀.trans_lt (by nlinarith [mul_pos ha (sub_pos.mpr ht')])
      dsimp [a] at hh
      exact_mod_cast hh
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · exact (div_le_iff₀ ha).2 (by simpa [mul_comm] using hi₀)
    · apply (le_div_iff₀ ha).2
      simpa [Nat.cast_succ, mul_comm] using hi₁.le

private theorem edgeTime_source {k : ℕ} (i : Fin (k + 1)) {t : I}
    (ht : (t : ℝ) = node i.castSucc) : edgeTime i t = 0 := by
  unfold edgeTime
  rw [ht]
  have ha : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have he : (((k + 1 : ℕ) : ℝ)) * node i.castSucc - i.val = 0 := by
    change (((k + 1 : ℕ) : ℝ)) * ((i.val : ℝ) / ((k + 1 : ℕ) : ℝ)) - i.val = 0
    field_simp
    ring
  rw [he]
  exact Subtype.ext (by simp [projIcc])

private theorem edgeTime_target {k : ℕ} (i : Fin (k + 1)) {t : I}
    (ht : (t : ℝ) = node i.succ) : edgeTime i t = 1 := by
  unfold edgeTime
  rw [ht]
  have ha : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have he : (((k + 1 : ℕ) : ℝ)) * node i.succ - i.val = 1 := by
    change (((k + 1 : ℕ) : ℝ)) * (((i.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) - i.val = 1
    push_cast
    field_simp
    ring
  rw [he]
  exact Subtype.ext (by simp [projIcc])

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {C : Connection (tangentBundle S)} {δ : ℝ}
  {connector : C(ClosePairs g δ × I, M)} {hδ : 0 < δ}

omit [PreconnectedSpace M] in
private theorem polygon_family (hc : IsShortConnector g C δ connector) (k : ℕ) :
    ∃ F : C(ShortTuples g δ k × I, M), ∀ v : ShortTuples g δ k,
      IsPolygon g hδ connector v (fun t => F (v, t)) ∧ F (v, 0) = F (v, 1) := by
  classical
  let A (i : Fin (k + 1)) : Set (ShortTuples g δ k × I) :=
    {z | (z.2 : ℝ) ∈ Icc (node i.castSucc) (node i.succ)}
  let f (i : Fin (k + 1)) (z : ShortTuples g δ k × I) :=
    connector (edgePair g hδ z.1 i, edgeTime i z.2)
  have hA : ⋃ i, A i = univ := eq_univ_of_forall fun z =>
    mem_iUnion.2 (mem_edge z.2)
  have hf : ∀ i, Continuous (f i) := by
    intro i
    apply connector.continuous.comp
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))
    · exact continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
  have overlap (i j : Fin (k + 1)) (z) (hi : z ∈ A i) (hj : z ∈ A j) : f i z = f j z := by
    have step (i j : Fin (k + 1)) (hi : z ∈ A i) (hj : z ∈ A j) (hij : i < j) :
        f i z = f j z := by
      have e : i.succ = j.castSucc := by
        apply le_antisymm
        · exact Nat.succ_le_of_lt hij
        · apply (node_strictMono k).le_iff_le.mp
          exact hj.1.trans hi.2
      have ht : (z.2 : ℝ) = node i.succ := le_antisymm hi.2 (e ▸ hj.1)
      have ht' : (z.2 : ℝ) = node j.castSucc := by rw [ht, e]
      dsimp [f]
      rw [edgeTime_target i ht, edgeTime_source j ht', hc.target, hc.source]
      exact congrArg (fun a => z.1.val (cyclicIndex a)) e
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact step i j hi hj hij
    · rfl
    · exact (step j i hj hi hji).symm
  let F := liftCover A (fun i z => f i z) (fun i j z hi hj => overlap i j z hi hj) hA
  have hF i z (hz : z ∈ A i) : F z = f i z := liftCover_of_mem hz
  have hFc : Continuous F := by
    refine (locallyFinite_of_finite A).continuous hA (fun i => ?_) (fun i => ?_)
    · exact isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)
    · exact (hf i).continuousOn.congr (hF i)
  refine ⟨⟨F, hFc⟩, fun v => ⟨fun i t ht => hF i (v, t) ht, ?_⟩⟩
  have h0 : (v, (0 : I)) ∈ A 0 := by
    change (0 : ℝ) ∈ Icc (node (0 : Fin (k + 1)).castSucc) _
    exact ⟨by simp [node], by unfold node; positivity⟩
  have h1 : (v, (1 : I)) ∈ A (Fin.last k) := by
    have he : (Fin.last k).succ = Fin.last (k + 1) := rfl
    change (1 : ℝ) ∈ Icc _ (node (Fin.last k).succ)
    rw [he, node_last]
    exact ⟨by simpa only [node_last] using
      (node_strictMono k).monotone (Fin.le_last (Fin.last k).castSucc), le_rfl⟩
  change F (v, 0) = F (v, 1)
  rw [hF _ _ h0, hF _ _ h1]
  dsimp [f]
  change connector (edgePair g hδ v 0, edgeTime 0 ↑(0 : I)) =
    connector (edgePair g hδ v (Fin.last k), edgeTime (Fin.last k) ↑(1 : I))
  rw [edgeTime_source (0 : Fin (k + 1)) (t := (0 : I)) (by simp [node]),
    edgeTime_target (Fin.last k) (t := (1 : I)) (node_last k).symm,
    hc.source, hc.target]
  apply congrArg v.val
  apply Fin.ext
  simp [cyclicIndex]

open Geo0701.LoopLength (arcLength)
open P202.Geometry.CompleteExponentialMinimizers

private theorem arc_mono {A : Type} [LinearOrder A] (f : A → M)
    {U V : Set A} (h : U ⊆ V) : arcLength g f U ≤ arcLength g f V := by
  unfold arcLength Geo0701.LoopLength.Specs.arcLength
  refine iSup_le fun p => ?_
  exact le_iSup_of_le ⟨p.1, ⟨p.2.1, p.2.2.1, fun i => h (p.2.2.2 i)⟩⟩ le_rfl

private theorem dist_le_arc {A : Type} [LinearOrder A] (f : A → M) {U : Set A}
    {s t : A} (hs : s ∈ U) (ht : t ∈ U) (hst : s ≤ t) :
    ENNReal.ofReal (lengthDistance g (f s) (f t)) ≤ arcLength g f U := by
  let p (i : ℕ) := if i = 0 then s else t
  have hp : Monotone p := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      simp [p, hi, hj]
    · by_cases hi : i = 0 <;> simp [p, hi, hj, hst]
  unfold arcLength Geo0701.LoopLength.Specs.arcLength
  refine le_iSup_of_le ⟨1, ⟨p, hp, fun i => by by_cases hi : i = 0 <;> simp [p, hi, hs, ht]⟩⟩ ?_
  simp [p, lengthDistance_comm]

private theorem connector_dist (hc : IsShortConnector g C δ connector)
    (z : ClosePairs g δ) (t : I) :
    lengthDistance g z.val.1 (connector (z, t)) ≤ lengthDistance g z.val.1 z.val.2 := by
  obtain ⟨c, J, q, hcmin, hJ, hq, heq⟩ := hc.realizes z
  have h := (dist_le_arc (g := g) (fun x : ℝ => c x)
    (U := Icc 0 1) (left_mem_Icc.mpr zero_le_one) t.2 t.2.1).trans
      (LoopLength.piecewiseC1_bound g c)
  rw [hcmin.1, ← (heq t).1] at h
  rw [hcmin.2.2.2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (lengthDistance_nonneg g _ _)).mp h

omit [PreconnectedSpace M] in
private theorem close_homotopy (hδ : 0 < δ) (hc : IsShortConnector g C δ connector)
    (α β : Loop M) (h : ∀ t : I, lengthDistance g (α.2 t) (β.2 t) ≤ δ) :
    freelyHomotopic α β := by
  let z (t : I) : ClosePairs g δ :=
    ⟨(α.2 t, β.2 t), (h t).trans (by linarith)⟩
  have hz : Continuous z := (α.2.continuous.prodMk β.2.continuous).subtype_mk _
  let H : C(I × I, M) :=
    ⟨fun st => connector (z st.2, st.1),
      connector.continuous.comp ((hz.comp continuous_snd).prodMk continuous_fst)⟩
  refine ⟨H, fun t => hc.source (z t), fun t => hc.target (z t), fun s => ?_⟩
  change connector (z 0, s) = connector (z 1, s)
  have hz01 : z 0 = z 1 := by
    apply Subtype.ext
    exact Prod.ext (α.2.source.trans α.2.target.symm) (β.2.source.trans β.2.target.symm)
  rw [hz01]

private theorem short_trivial (hδ : 0 < δ) (hc : IsShortConnector g C δ connector)
    (α : Loop M) (h : length g α ≤ ENNReal.ofReal δ) : ¬ nontrivial α := by
  intro hn
  refine hn ⟨α.1, close_homotopy hδ hc α (constant α.1) fun t => ?_⟩
  have hlen := (dist_le_arc (g := g) (fun t : I => α.2 t) (U := univ)
    (mem_univ (0 : I)) (mem_univ t) (unitInterval.nonneg' (t := t))).trans
      ((LoopLength.loop_length g α).ge.trans h)
  rw [α.2.source, lengthDistance_comm] at hlen
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hlen

private theorem polygon_finite {k : ℕ} (hc : IsShortConnector g C δ connector)
    (v : ShortTuples g δ k) (β : Loop M) (hβ : IsPolygon g hδ connector v (fun t => β.2 t)) :
    length g β < ⊤ := by
  let T (j : ℕ) : I := nodeI (⟨min j (k + 1), by omega⟩ : Fin (k + 2))
  have hm : Monotone T := by
    intro i j hij
    exact (node_strictMono k).monotone (min_le_min_right _ hij)
  have h0 : T 0 = 0 := Subtype.ext (by change node (⟨min 0 (k + 1), _⟩ : Fin (k + 2)) = 0; exact node_zero k)
  have h1 : T (k + 1) = 1 := Subtype.ext (by
    change node (⟨min (k + 1) (k + 1), _⟩ : Fin (k + 2)) = 1
    convert node_last k using 2
    exact Fin.ext (min_self _))
  have hu : Icc (T 0) (T (k + 1)) = univ := by
    rw [h0, h1]
    exact eq_univ_of_forall fun t => t.2
  rw [LoopLength.loop_length, ← hu, LoopLength.subdivision g _ T hm]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  let j : Fin (k + 1) := ⟨i, hi'⟩
  let ev (t : I) : ℝ := edgeTime j t
  have hevm : Monotone ev := by
    intro a b hab
    exact monotone_projIcc (a := (0 : ℝ)) zero_le_one
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab) (by positivity :
        0 ≤ ((k + 1 : ℕ) : ℝ))) (j.val : ℝ))
  have ht₀ : (T i : ℝ) = node j.castSucc := by
    change node (⟨min i (k + 1), _⟩ : Fin (k + 2)) = node j.castSucc
    congr 1
    exact Fin.ext (min_eq_left hi'.le)
  have ht₁ : (T (i + 1) : ℝ) = node j.succ := by
    change node (⟨min (i + 1) (k + 1), _⟩ : Fin (k + 2)) = node j.succ
    congr 1
    exact Fin.ext (min_eq_left (Nat.succ_le_of_lt hi'))
  obtain ⟨c, J, q, hcmin, hJ, hq, heq⟩ := hc.realizes (edgePair g hδ v j)
  have htrace : EqOn (fun t : I => β.2 t) ((fun x : ℝ => c x) ∘ ev)
      (Icc (T i) (T (i + 1))) := by
    intro t ht
    have hh : (t : ℝ) ∈ Icc (node j.castSucc) (node j.succ) :=
      ⟨ht₀ ▸ ht.1, ht₁ ▸ ht.2⟩
    exact (hβ j t hh).trans (heq (edgeTime j t)).1
  rw [LoopLength.monotone_parameter g (fun x : ℝ => c x) _ ev _
    (hevm.monotoneOn _) htrace]
  exact ((arc_mono (fun x : ℝ => c x) (g := g) (by
    rintro _ ⟨t, _, rfl⟩
    exact (edgeTime j t).2)).trans (LoopLength.piecewiseC1_bound g c)).trans_lt
      ENNReal.ofReal_lt_top

private def familyLoop {V : Type u} [TopologicalSpace V] (F : C(V × I, M))
    (hF : ∀ v, F (v, 0) = F (v, 1)) (v : V) : Loop M :=
  ⟨F (v, 0), {
    toContinuousMap := ⟨fun t => F (v, t),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    source' := rfl
    target' := (hF v).symm }⟩

private theorem node_width {k : ℕ} (i : Fin (k + 1)) :
    node i.succ - node i.castSucc = 1 / ((k + 1 : ℕ) : ℝ) := by
  simp only [node, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
  ring

omit [PreconnectedSpace M] in
private theorem sampled_start {k : ℕ} (α : Loop M) (i : Fin (k + 1)) :
    α.2 (nodeI (cyclicIndex i.castSucc).castSucc) = α.2 (nodeI i.castSucc) := by
  have hh : cyclicIndex i.castSucc = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hh]

omit [PreconnectedSpace M] in
private theorem sampled_end {k : ℕ} (α : Loop M) (i : Fin (k + 1)) :
    α.2 (nodeI (cyclicIndex i.succ).castSucc) = α.2 (nodeI i.succ) := by
  by_cases hi : i.val + 1 < k + 1
  · have he : (cyclicIndex i.succ).castSucc = i.succ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [he]
  · have hi' : i.val + 1 = k + 1 := by omega
    have he : i.succ = Fin.last (k + 1) := Fin.ext hi'
    rw [he]
    have hz : (cyclicIndex (Fin.last (k + 1))).castSucc = 0 := by
      apply Fin.ext
      simp [cyclicIndex]
    rw [hz]
    have h0 : nodeI (0 : Fin (k + 2)) = 0 := Subtype.ext (node_zero k)
    have h1 : nodeI (Fin.last (k + 1)) = 1 := Subtype.ext (node_last k)
    rw [h0, h1, α.2.source, α.2.target]

private theorem finite_representative (hδ : 0 < δ) (hc : IsShortConnector g C δ connector)
    (α : Loop M) : ∃ β : Loop M, freelyHomotopic α β ∧ length g β < ⊤ := by
  obtain ⟨d, htop, hd⟩ := lengthDistance_metric g
  let : MetricSpace M := d.replaceTopology htop.symm
  have huc := CompactSpace.uniformContinuous_of_continuous α.2.continuous
  obtain ⟨ε, hε, hε'⟩ := Metric.uniformContinuous_iff.mp huc (δ / 2) (by positivity)
  have hnear (s t : I) (hst : |(s : ℝ) - (t : ℝ)| < ε) :
      lengthDistance g (α.2 s) (α.2 t) < δ / 2 := by
    exact (hd _ _) ▸ hε' (show dist s t < ε from hst)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hwidth (i : Fin (k + 1)) : node i.succ - node i.castSucc < ε := by
    rw [node_width]
    simpa using hk
  let w (i : Fin (k + 1)) := α.2 (nodeI i.castSucc)
  have hedge (i : Fin (k + 1)) :
      lengthDistance g (w (cyclicIndex i.castSucc)) (w (cyclicIndex i.succ)) < δ / 2 := by
    dsimp [w]
    rw [sampled_start, sampled_end]
    apply hnear
    change |node i.castSucc - node i.succ| < ε
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((node_strictMono k).monotone
      (Nat.le_succ i.val)))]
    exact hwidth i
  let v : ShortTuples g δ k := ⟨w, fun i => (hedge i).le.trans (by linarith)⟩
  obtain ⟨F, hF⟩ := polygon_family (hδ := hδ) hc k
  let β := familyLoop F (fun w => (hF w).2) v
  have hp : IsPolygon g hδ connector v (fun t => β.2 t) := (hF v).1
  refine ⟨β, close_homotopy hδ hc α β ?_, polygon_finite hc v β hp⟩
  intro t
  obtain ⟨i, hi⟩ := mem_edge (k := k) t
  let z := edgePair g hδ v i
  have ha : lengthDistance g (α.2 t) (α.2 (nodeI i.castSucc)) < δ / 2 := by
    apply hnear
    change |(t : ℝ) - node i.castSucc| < ε
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
    exact (sub_le_sub_right hi.2 _).trans_lt (hwidth i)
  have hz : z.val.1 = α.2 (nodeI i.castSucc) := sampled_start α i
  have hb := (connector_dist hc z (edgeTime i t)).trans_lt (hedge i)
  rw [hz, ← hp i t hi] at hb
  exact (lengthDistance_triangle g _ _ _).trans (by linarith)

private theorem shortTuples_compact [CompactSpace M] (k : ℕ) :
    CompactSpace (ShortTuples g δ k) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {v : Fin (k + 1) → M | ∀ i : Fin (k + 1),
    lengthDistance g (v (cyclicIndex i.castSucc)) (v (cyclicIndex i.succ)) ≤ δ}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have hxy : Continuous (fun v : Fin (k + 1) → M =>
      (v (cyclicIndex i.castSucc), v (cyclicIndex i.succ))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact isClosed_le ((lengthDistance_continuous g).comp hxy) continuous_const

private theorem family_class_closed {V : Type u} [TopologicalSpace V]
    (hδ : 0 < δ) (hc : IsShortConnector g C δ connector) (F : C(V × I, M))
    (hF : ∀ v, F (v, 0) = F (v, 1)) (α : Loop M) :
    IsClosed {v | freelyHomotopic α (familyLoop F hF v)} := by
  let eqv := LoopClassTransport.freelyHomotopicEquivalence (M := M)
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun v hv => ?_
  let U : Set (V × I) := {z | lengthDistance g (F (v, z.2)) (F z) < δ}
  have hU : IsOpen U :=
    isOpen_lt ((lengthDistance_continuous g).comp
      ((F.continuous.comp (continuous_const.prodMk continuous_snd)).prodMk F.continuous))
      continuous_const
  have hvU : {v} ×ˢ (univ : Set I) ⊆ U := by
    rintro ⟨w, t⟩ ⟨hw, _⟩
    have hw' : w = v := hw
    subst w
    change lengthDistance g (F (v, t)) (F (v, t)) < δ
    simpa only [lengthDistance_self] using hδ
  obtain ⟨W, T, hW, hT, hvW, hIT, hWT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hvU
  refine ⟨W, ?_, hW, hvW rfl⟩
  intro w hw hαw
  have hβ := close_homotopy hδ hc (familyLoop F hF v) (familyLoop F hF w) fun t =>
    (show lengthDistance g (F (v, t)) (F (w, t)) < δ from
      hWT (show (w, t) ∈ W ×ˢ T from ⟨hw, hIT (mem_univ t)⟩)).le
  exact hv (eqv.trans hαw (eqv.symm hβ))

private theorem family_length_lsc {V : Type u} [TopologicalSpace V]
    (F : C(V × I, M)) (hF : ∀ v, F (v, 0) = F (v, 1)) :
    LowerSemicontinuous (fun v => length g (familyLoop F hF v)) := by
  unfold length
  apply lowerSemicontinuous_iSup
  intro p
  apply Continuous.lowerSemicontinuous
  apply continuous_finsetSum _
  intro i _
  exact ENNReal.continuous_ofReal.comp ((lengthDistance_continuous g).comp
    ((F.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      (F.continuous.comp (continuous_id.prodMk continuous_const))))

/-- Attainment conditional on the uniform bounded-length polygon reduction. -/
theorem minimize_conditional (reduce : BoundedPolygonReduction.Specs.reduceType.{u}) :
    Specs.minimizeType.{u} := by
  classical
  intro n M _ _ _ S g C δ hδ connector hsmall hc α hα
  let eqv := LoopClassTransport.freelyHomotopicEquivalence (M := M)
  obtain ⟨η, hηclass, hηfin⟩ := finite_representative hδ hc α
  let B := (length g η).toReal + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hηB : length g η ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hηfin.ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    linarith
  obtain ⟨k, hreduce⟩ := reduce g C hδ connector hsmall hc B hB
  obtain ⟨F, hF⟩ := polygon_family (hδ := hδ) hc k
  let β := familyLoop F (fun v => (hF v).2)
  let A : Set (ShortTuples g δ k) := {v | freelyHomotopic α (β v)}
  have hmem {γ : Loop M} (hγ : freelyHomotopic α γ)
      (hγB : length g γ ≤ ENNReal.ofReal B) :
      ∃ v ∈ A, length g (β v) ≤ length g γ := by
    obtain ⟨v, ξ, hp, hh, hlen⟩ := hreduce γ hγB
    have he : ∀ t : I, (β v).2 t = ξ.2 t := by
      intro t
      obtain ⟨i, hi⟩ := mem_edge (k := k) t
      exact ((hF v).1 i t hi).trans (hp i t hi).symm
    have hξβ : freelyHomotopic ξ (β v) := by
      refine close_homotopy hδ hc ξ (β v) (fun t => ?_)
      rw [he, lengthDistance_self]
      exact hδ.le
    refine ⟨v, eqv.trans hγ (eqv.trans hh hξβ), ?_⟩
    have hEq : length g (β v) = length g ξ := by
      unfold length
      simp_rw [he]
    exact hEq.le.trans hlen
  obtain ⟨w, hw, hwlen⟩ := hmem hηclass hηB
  let := shortTuples_compact (g := g) (δ := δ) k
  have hAc : IsCompact A := (family_class_closed hδ hc F _ α).isCompact
  obtain ⟨v, hv, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨w, hw⟩ hAc ((family_length_lsc (g := g) F _).lowerSemicontinuousOn A)
  have hβη := (hmin hw).trans hwlen
  have hβnt := (LoopClassTransport.nontrivial_iff_of_freelyHomotopic hv).mp hα
  have hβpos : 0 < length g (β v) := by
    by_contra! hle
    exact short_trivial hδ hc (β v) (hle.trans bot_le) hβnt
  refine ⟨k, v, β v, (hF v).1, hv, hβpos, fun γ hγ => ?_⟩
  by_cases hγB : length g γ ≤ ENNReal.ofReal B
  · obtain ⟨x, hx, hlen⟩ := hmem hγ hγB
    exact (hmin hx).trans hlen
  · exact (hβη.trans hηB).trans (le_of_not_ge hγB)

end Geo0701.MinimizingPolygon

universe v8_closure_54cb50a9950f24c4_u0
theorem _root_.«Geo0701».«MinimizingPolygon».«minimize» : _root_.«Geo0701».«MinimizingPolygon».«Specs».«minimizeType».{v8_closure_54cb50a9950f24c4_u0} :=
  @_root_.«Geo0701».«MinimizingPolygon».«minimize_conditional».{v8_closure_54cb50a9950f24c4_u0} (@_root_.«Geo0701».«BoundedPolygonReduction».«reduce».{v8_closure_54cb50a9950f24c4_u0})
