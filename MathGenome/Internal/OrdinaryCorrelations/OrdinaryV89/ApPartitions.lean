import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPartitions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter MeasureTheory Set
open scoped BigOperators Topology
open Specs.OrdinaryV89.ApPartitions

namespace OrdinaryV89.ApPartitions

universe u v w

noncomputable section
open Classical

variable {K : Type u} [MetricSpace K] [MeasurableSpace K]

private structure Level (K : Type u) [MeasurableSpace K] where
  size : ℕ
  code : K → Fin size
  surj : Function.Surjective code
  measurableCell : ∀ i, MeasurableSet (code ⁻¹' {i})

private def rootLevel [Nonempty K] : Level K where
  size := 1
  code := fun _ => 0
  surj := fun i => ⟨Classical.choice ‹Nonempty K›, Subsingleton.elim _ _⟩
  measurableCell := fun _ => measurable_const (measurableSet_singleton _)

private theorem ballCoding [BorelSpace K] [CompactSpace K] (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → K) (g : K → Fin k),
      (∀ i, MeasurableSet (g ⁻¹' {i})) ∧ ∀ x, x ∈ Metric.ball (c (g x)) ε := by
  obtain ⟨t, _, ht, hcover⟩ :=
    OrdinaryV89.ApCompact.finiteNet K univ isCompact_univ ε hε
  let : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  let c := fun i => (e.symm i).val
  have hex (x : K) : ∃ j : ℕ, ∃ h : j < Fintype.card t, x ∈ Metric.ball (c ⟨j, h⟩) ε := by
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hyt, hy⟩ := mem_iUnion.mp hy
    let i := e ⟨y, hyt⟩
    exact ⟨i.val, i.isLt, by simpa [c, i] using hy⟩
  let g (x : K) : Fin (Fintype.card t) := ⟨Nat.find (hex x), (Nat.find_spec (hex x)).choose⟩
  have hball (j : ℕ) : MeasurableSet
      {x | ∃ h : j < Fintype.card t, x ∈ Metric.ball (c ⟨j, h⟩) ε} := by
    by_cases h : j < Fintype.card t
    · have he : {x | ∃ h : j < Fintype.card t, x ∈ Metric.ball (c ⟨j, h⟩) ε} =
          Metric.ball (c ⟨j, h⟩) ε := by
        ext x
        exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩
      rw [he]
      exact Metric.isOpen_ball.measurableSet
    · have he : {x | ∃ h : j < Fintype.card t, x ∈ Metric.ball (c ⟨j, h⟩) ε} =
          ∅ := by
        ext x
        exact ⟨fun ⟨hj, _⟩ => (h hj).elim, False.elim⟩
      rw [he]
      exact MeasurableSet.empty
  refine ⟨_, c, g, fun i => ?_, fun x => (Nat.find_spec (hex x)).choose_spec⟩
  have heq : g ⁻¹' {i} =
      {x | ∃ h : i.val < Fintype.card t, x ∈ Metric.ball (c ⟨i.val, h⟩) ε} ∩
      ⋂ j : {j : ℕ // j < i.val},
        {x | ∃ h : j.val < Fintype.card t, x ∈ Metric.ball (c ⟨j.val, h⟩) ε}ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      mem_compl_iff, Subtype.forall]
    rw [← Fin.val_inj, Nat.find_eq_iff]
  rw [heq]
  exact (hball _).inter (MeasurableSet.iInter fun j => (hball j.val).compl)

private theorem refineLevel [BorelSpace K] [CompactSpace K] (L : Level K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : Level K) (p : Fin M.size → Fin L.size),
      (∀ x, p (M.code x) = L.code x) ∧
      ∀ i, Metric.diam (M.code ⁻¹' {i}) ≤ 2 * ε := by
  obtain ⟨k, c, g, hg, hball⟩ := ballCoding (K := K) ε hε
  let q (x : K) := (L.code x, g x)
  let : Fintype (range q) := Fintype.ofFinite _
  let e := Fintype.equivFin (range q)
  let M : Level K := {
    size := Fintype.card (range q)
    code := fun x => e ⟨q x, mem_range_self x⟩
    surj := fun i => by
      obtain ⟨x, hx⟩ := (e.symm i).property
      exact ⟨x, e.eq_symm_apply.mp (Subtype.ext hx)⟩
    measurableCell := fun i => by
      have heq : (fun x => e (⟨q x, mem_range_self x⟩ : range q)) ⁻¹' {i} =
          (L.code ⁻¹' {(e.symm i).val.1}) ∩ (g ⁻¹' {(e.symm i).val.2}) := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff,
          ← e.eq_symm_apply, Subtype.ext_iff, q]
        exact Prod.ext_iff
      rw [heq]
      exact (L.measurableCell _).inter (hg _) }
  refine ⟨M, fun i => (e.symm i).val.1, fun x => ?_, fun i => ?_⟩
  · simp [M, q]
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have hg' (z : K) (hz : z ∈ M.code ⁻¹' {i}) : g z = (e.symm i).val.2 := by
      exact congrArg (fun v : range q => v.val.2)
        (e.eq_symm_apply.mpr (show M.code z = i from hz))
    have hx' := Metric.mem_ball.mp (hball x)
    have hy' := Metric.mem_ball.mp (hball y)
    rw [hg' x hx] at hx'
    rw [hg' y hy] at hy'
    have hd := dist_triangle x (c (e.symm i).val.2) y
    rw [dist_comm (c (e.symm i).val.2) y] at hd
    linarith

private def radius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private def refinement [BorelSpace K] [CompactSpace K] (n : ℕ) (L : Level K) :=
  (refineLevel L (radius n) (radius_pos n)).choose

private def levels [BorelSpace K] [CompactSpace K] [Nonempty K] : ℕ → Level K
  | 0 => rootLevel
  | n + 1 => refinement n (levels n)

theorem existsPartitions : existsPartitionsType.{u} := by
  intro K _ _ _ _ _
  let L : ℕ → Level K := levels
  let h n := (refineLevel (L n) (radius n) (radius_pos n)).choose_spec
  have hie : ∀ n, Nonempty (Fin (L n).size) :=
    fun n => ⟨(L n).code (Classical.choice ‹Nonempty K›)⟩
  refine ⟨{
    size := fun n => (L n).size
    root := rfl
    code := fun n => (L n).code
    surjective := fun n => (L n).surj
    measurableCell := fun n => (L n).measurableCell
    parent := fun n => (h n).choose
    parent_code := fun n => (h n).choose_spec.1
    vanishing := ?_ }⟩
  have hlim : Tendsto (fun n => 2 * radius n) atTop (𝓝 0) := by
    have hh : Tendsto radius atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
      simpa [Nat.cast_add, Function.comp_def] using
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    simpa using hh.const_mul 2
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    let := hie (n + 1)
    exact le_ciSup_of_le (Finite.bddAbove_range _) (Classical.choice (hie (n + 1)))
      Metric.diam_nonneg
  · intro n
    let := hie (n + 1)
    exact ciSup_le (h n).choose_spec.2

theorem existsRepresentatives : existsRepresentativesType.{u} := by
  intro K _ _ P
  exact ⟨fun n i => (P.surjective n i).choose, fun n i => (P.surjective n i).choose_spec⟩

private theorem prefix_mono {P : Partitions K} (m : CellLaw P) (n : ℕ)
    (p : Fin (P.size n)) : Monotone (m.prefix n p) := by
  intro a b hab
  unfold CellLaw.prefix
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro j _ _
  split_ifs with h hp
  · exact m.nonneg _ _
  all_goals exact le_rfl

private theorem prefix_succ {P : Partitions K} (m : CellLaw P) (n : ℕ)
    (p : Fin (P.size n)) (i : Fin (P.size (n + 1))) :
    m.prefix n p (i.val + 1) =
      m.prefix n p i.val + (if P.parent n i = p then m.mass (n + 1) i else 0) := by
  simp only [CellLaw.prefix, Finset.sum_range_succ, dite_eq_left i.isLt]

private theorem prefix_total {P : Partitions K} (m : CellLaw P) (n : ℕ)
    (p : Fin (P.size n)) : m.prefix n p (P.size (n + 1)) = m.mass n p := by
  rw [← m.consistent n p, CellLaw.prefix, Finset.sum_fin_eq_sum_range]

variable {B : Type v}

private def left {P : Partitions K} (m : B → CellLaw P) :
    (n : ℕ) → Fin (P.size n) → B → ℝ
  | 0, _, _ => 0
  | n + 1, i, b => left m n (P.parent n i) b + (m b).prefix n (P.parent n i) i.val

private def interval {P : Partitions K} (m : B → CellLaw P) (n : ℕ) (b : B)
    (i : Fin (P.size n)) : Set ℝ :=
  Ico (left m n i b) (left m n i b + (m b).mass n i)

private theorem siblings {P : Partitions K} (m : B → CellLaw P) (n : ℕ) (b : B)
    (p : Fin (P.size n)) :
    ∀ t ∈ interval m n b p,
      ∃! i : Fin (P.size (n + 1)), P.parent n i = p ∧ t ∈ interval m (n + 1) b i := by
  intro t ht
  let a (j : ℕ) := left m n p b + (m b).prefix n p j
  have hmon : Monotone a := fun _ _ hab => add_le_add_right (prefix_mono _ _ _ hab) _
  have h0 : a 0 = left m n p b := by simp [a, CellLaw.prefix]
  have hend : a (P.size (n + 1)) = left m n p b + (m b).mass n p := by
    dsimp only [a]
    rw [prefix_total]
  have ha : t ∈ Ico (a 0) (a (P.size (n + 1))) := by
    rw [h0, hend]
    exact ht
  obtain ⟨j, hj⟩ := mem_iUnion.mp (Ico_subset_biUnion_Ico _ a ha)
  obtain ⟨hjN, hj⟩ := mem_iUnion.mp hj
  let i : Fin (P.size (n + 1)) := ⟨j, Finset.mem_range.mp hjN⟩
  have hstep (i : Fin (P.size (n + 1))) :
      a (i.val + 1) = a i.val + (if P.parent n i = p then (m b).mass (n + 1) i else 0) := by
    simp only [a, prefix_succ, add_assoc]
  have hi : P.parent n i = p := by
    by_contra h
    have hzero : a (j + 1) = a j := by
      simpa only [ite_eq_right h, add_zero] using hstep i
    exact (not_lt_of_ge hj.1) (hzero ▸ hj.2)
  have heq (i : Fin (P.size (n + 1))) (hi : P.parent n i = p) :
      interval m (n + 1) b i = Ico (a i.val) (a (i.val + 1)) := by
    simp only [interval, left, hi, hstep, ite_eq_left, a]
  refine ⟨i, ⟨hi, (heq i hi).symm ▸ hj⟩, fun k hk => ?_⟩
  have hk' := heq k hk.1 ▸ hk.2
  apply Fin.ext
  rcases lt_trichotomy (k : ℕ) (i : ℕ) with h | h | h
  · exact ((not_lt_of_ge ((hmon (Nat.succ_le_of_lt h)).trans hj.1)) hk'.2).elim
  · exact h
  · exact ((not_lt_of_ge ((hmon (Nat.succ_le_of_lt h)).trans hk'.1)) hj.2).elim

private theorem subset_parent_interval {P : Partitions K} (m : B → CellLaw P)
    (n : ℕ) (b : B) (i : Fin (P.size (n + 1))) :
    interval m (n + 1) b i ⊆ interval m n b (P.parent n i) := by
  have hlo := prefix_mono (m b) n (P.parent n i) (Nat.zero_le i.val)
  have hhi := prefix_mono (m b) n (P.parent n i) i.isLt
  rw [prefix_total, prefix_succ, ite_eq_left rfl] at hhi
  have hzero : (m b).prefix n (P.parent n i) 0 = 0 := by simp [CellLaw.prefix]
  rw [hzero] at hlo
  apply Ico_subset_Ico
  · simpa only [left, add_zero] using add_le_add_right hlo (left m n (P.parent n i) b)
  · simpa only [left, add_assoc] using add_le_add_right hhi (left m n (P.parent n i) b)

private theorem root_interval {P : Partitions K} (m : B → CellLaw P) (b : B)
    (i : Fin (P.size 0)) : interval m 0 b i = Ico 0 1 := by
  have : Subsingleton (Fin (P.size 0)) := by rw [P.root]; infer_instance
  have hm : (m b).mass 0 i = 1 := by
    rw [← (m b).total 0]
    symm
    apply Finset.sum_eq_single i
    · exact fun j _ hj => (hj (Subsingleton.elim _ _)).elim
    · simp
  simp [interval, left, hm]

private theorem interval_subset_unit {P : Partitions K} (m : B → CellLaw P) (b : B)
    (n : ℕ) (i : Fin (P.size n)) : interval m n b i ⊆ Ico 0 1 := by
  induction n with
  | zero => rw [root_interval]
  | succ n ih => exact (subset_parent_interval m n b i).trans (ih _)

private theorem unique_interval [Nonempty K] {P : Partitions K} (m : B → CellLaw P)
    (b : B) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∃! i, t ∈ interval m n b i := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (P.size 0)) := by rw [P.root]; infer_instance
    refine ⟨P.code 0 (Classical.choice ‹Nonempty K›), ?_, fun _ _ => Subsingleton.elim _ _⟩
    simpa only [root_interval] using ht
  | succ n ih =>
    obtain ⟨p, hp, hup⟩ := ih
    obtain ⟨i, hi, hui⟩ := siblings m n b p t hp
    exact ⟨i, hi.2, fun j hj => hui j ⟨hup _ (subset_parent_interval m n b j hj), hj⟩⟩

variable [MeasurableSpace B]

private theorem measurable_left {P : Partitions K} (m : B → CellLaw P)
    (hm : ∀ n i, Measurable (fun b => (m b).mass n i)) (n : ℕ)
    (i : Fin (P.size n)) : Measurable (left m n i) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine (ih _).add ?_
    unfold CellLaw.prefix
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j < P.size (n + 1)
    · simp only [dite_eq_left hj]
      split_ifs
      · exact hm _ _
      · exact measurable_const
    · simp only [dite_eq_right hj]
      exact measurable_const

private theorem measurable_comp_fibers {X : Type*} {Y : Type*} {ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable ι]
    (g : X → ι) (hg : ∀ i, MeasurableSet (g ⁻¹' {i})) (f : ι → Y) :
    Measurable (fun x => f (g x)) := by
  intro s _
  have heq : (fun x => f (g x)) ⁻¹' s =
      ⋃ i : {i // f i ∈ s}, g ⁻¹' {i.val} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx => ⟨g x, hx, rfl⟩, fun ⟨i, hi, h⟩ => h ▸ hi⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i => hg i.val

private theorem cell_mono {P : Partitions K} (n : ℕ) (i : Fin (P.size (n + 1))) :
    P.cell (n + 1) i ⊆ P.cell n (P.parent n i) := by
  intro x hx
  have hx' : P.code (n + 1) x = i := hx
  change P.code n x = P.parent n i
  rw [← P.parent_code n x, hx']

private theorem dist_le_mesh [CompactSpace K] (P : Partitions K) (n : ℕ)
    (i : Fin (P.size n)) {x y : K}
    (hx : x ∈ closure (P.cell n i)) (hy : y ∈ closure (P.cell n i)) :
    dist x y ≤ P.mesh n := by
  calc
    dist x y ≤ Metric.diam (closure (P.cell n i)) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx hy
    _ = Metric.diam (P.cell n i) := Metric.diam_closure _
    _ ≤ P.mesh n := le_ciSup
      (Finite.bddAbove_range (fun j => Metric.diam (P.cell n j))) i

theorem existsSampling : existsSamplingType.{u,v} := by
  intro K _ _ _ _ _ B _ P m r hm hr
  let x₀ := Classical.choice ‹Nonempty K›
  let idx (n : ℕ) (z : B × ℝ) : Fin (P.size n) :=
    if ht : z.2 ∈ Ico (0 : ℝ) 1 then
      (unique_interval m z.1 z.2 ht n).exists.choose
    else P.code n x₀
  have hidx n b t (ht : t ∈ Ico (0 : ℝ) 1) (i : Fin (P.size n)) :
      idx n (b, t) = i ↔ t ∈ interval m n b i := by
    let h := unique_interval m b t ht n
    have hh : t ∈ interval m n b (idx n (b, t)) := by
      simpa only [idx, dite_eq_left ht] using h.exists.choose_spec
    have hu : ∀ j, t ∈ interval m n b j → j = idx n (b, t) := by
      obtain ⟨j, _, hj⟩ := h
      exact fun k hk => (hj k hk).trans (hj _ hh).symm
    exact ⟨fun e => e ▸ hh, fun hi => (hu _ hi).symm⟩
  have hparent (n : ℕ) (z : B × ℝ) : P.parent n (idx (n + 1) z) = idx n z := by
    rcases z with ⟨b, t⟩
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · exact ((hidx n b t ht _).2 (subset_parent_interval m n b _
        ((hidx (n + 1) b t ht _).1 rfl))).symm
    · simpa only [idx, dite_eq_right ht] using P.parent_code n x₀
  have hmf n i : MeasurableSet (idx n ⁻¹' {i}) := by
    have hi : MeasurableSet {z : B × ℝ | z.2 ∈ interval m n z.1 i} :=
      (measurableSet_le ((measurable_left m hm n i).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd
          (((measurable_left m hm n i).add (hm n i)).comp measurable_fst))
    have hu : MeasurableSet {z : B × ℝ | z.2 ∈ Ico (0 : ℝ) 1} :=
      measurable_snd measurableSet_Ico
    have he : idx n ⁻¹' {i} =
        {z | z.2 ∈ interval m n z.1 i} ∪
          ({z | z.2 ∈ Ico (0 : ℝ) 1}ᶜ ∩ {z | P.code n x₀ = i}) := by
      ext ⟨b, t⟩
      by_cases ht : t ∈ Ico (0 : ℝ) 1
      · simpa only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff,
          mem_compl_iff, mem_ofPred_eq, ht, not_true_eq_false, false_and, or_false]
          using hidx n b t ht i
      · have hnot : t ∉ interval m n b i := fun h => ht (interval_subset_unit m b n i h)
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff,
          mem_compl_iff, mem_ofPred_eq, idx, ht, hnot, dite_false,
          false_or, not_false_eq_true, true_and]
    rw [he]
    have hc : MeasurableSet {z : B × ℝ | P.code n x₀ = i} :=
      by by_cases h : P.code n x₀ = i <;> simp [h]
    exact hi.union (hu.compl.inter hc)
  let rep (n : ℕ) (z : B × ℝ) := r n (idx n z)
  have hrep n : Measurable (rep n) := measurable_comp_fibers _ (hmf n) _
  have hnest (z : B × ℝ) {n k : ℕ} (hnk : n ≤ k) :
      P.cell k (idx k z) ⊆ P.cell n (idx n z) := by
    induction k, hnk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih =>
      have hs := cell_mono (P := P) k (idx (k + 1) z)
      rw [hparent] at hs
      exact hs.trans ih
  have hdist (z : B × ℝ) {n k l : ℕ} (hk : n ≤ k) (hl : n ≤ l) :
      dist (rep k z) (rep l z) ≤ P.mesh n :=
    dist_le_mesh P n (idx n z) (subset_closure (hnest z hk (hr _ _)))
      (subset_closure (hnest z hl (hr _ _)))
  have hlim (z : B × ℝ) : ∃ x : K, Tendsto (fun n => rep n z) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (P.vanishing.eventually (gt_mem_nhds hε)).exists
    exact ⟨n, fun k hk l hl => (hdist z hk hl).trans_lt hn⟩
  let s (z : B × ℝ) := (hlim z).choose
  have hs z : Tendsto (fun n => rep n z) atTop (𝓝 (s z)) := (hlim z).choose_spec
  have hcl (z : B × ℝ) n : s z ∈ closure (P.cell n (idx n z)) :=
    isClosed_closure.mem_of_tendsto (hs z)
      (eventually_atTop.mpr ⟨n, fun k hk => subset_closure (hnest z hk (hr _ _))⟩)
  refine ⟨{
    left := left m
    left_zero := fun _ _ => rfl
    left_succ := fun _ _ _ => rfl
    measurable_left := measurable_left m hm
    index := idx
    index_mem := hidx
    interval_subset := fun n b i => interval_subset_unit m b n i
    interval_parent := subset_parent_interval m
    measurable_index := hmf
    sample := s
    measurable_sample := measurable_of_tendsto_metrizable hrep (tendsto_pi_nhds.mpr hs)
    measurable_representative := hrep
    convergence := hs
    closure_point := fun b t _ n => hcl (b, t) n
    unique_closure_point := fun b t _ x hx => ?_ }⟩
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds P.vanishing
  exact fun n => dist_le_mesh P n (idx n (b, t)) (hx n) (hcl (b, t) n)

private theorem estimate [BorelSpace K] [CompactSpace K]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (g : X → K) (hg : Measurable g)
    (idx : X → ι) (hi : ∀ i, MeasurableSet (idx ⁻¹' {i})) (r : ι → K) (δ : ℝ)
    (hd : ∀ᵐ x ∂μ, dist (g x) (r (idx x)) ≤ δ)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : K → E) (hf : Continuous f) :
    ‖(∫ x, f (g x) ∂μ) - ∑ i, μ.real (idx ⁻¹' {i}) • f (r i)‖ ≤ modulus f δ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hbound x : ‖f x‖ ≤ C := hC x (mem_univ x)
  have hmod : BddAbove {a | ∃ x y, dist x y ≤ δ ∧ a = ‖f x - f y‖} := by
    refine ⟨C + C, ?_⟩
    rintro a ⟨x, y, _, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hbound x) (hbound y))
  have hfg : Integrable (fun x => f (g x)) μ :=
    Integrable.of_bound (hf.comp_aestronglyMeasurable hg.aestronglyMeasurable) C
      (Eventually.of_forall fun x => hbound (g x))
  let F (i : ι) := (idx ⁻¹' {i}).indicator (fun _ => f (r i))
  have hF i : Integrable (F i) μ := (integrable_const _).indicator (hi i)
  have he : (fun x => f (r (idx x))) = fun x => ∑ i, F i x := by
    funext x
    symm
    rw [Finset.sum_eq_single (idx x)]
    · simp [F]
    · intro i _ hne
      simp [F, Ne.symm hne]
    · simp
  have hfr : Integrable (fun x => f (r (idx x))) μ := by
    rw [he]
    exact integrable_finsetSum _ (fun i _ => hF i)
  have hint : (∫ x, f (r (idx x)) ∂μ) = ∑ i, μ.real (idx ⁻¹' {i}) • f (r i) := by
    rw [he, integral_finsetSum _ (fun i _ => hF i)]
    exact Finset.sum_congr rfl (fun i _ => integral_indicator_const _ (hi i))
  rw [← hint, ← integral_sub hfg hfr]
  have hnorm : ∀ᵐ x ∂μ, ‖f (g x) - f (r (idx x))‖ ≤ modulus f δ :=
    hd.mono fun x hx => le_csSup hmod ⟨g x, r (idx x), hx, rfl⟩
  simpa using norm_integral_le_of_norm_le_const hnorm

theorem measureEstimate : measureEstimateType.{u,w} := by
  intro K _ _ _ _ _ P r hr μ _ n E _ _ _ f hf
  exact estimate μ id measurable_id (P.code n) (P.measurableCell n) (r n)
    (P.mesh n) (Eventually.of_forall fun x =>
      dist_le_mesh P n (P.code n x) (subset_closure rfl)
        (subset_closure (hr n (P.code n x)))) f hf

private theorem uniform_probability : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform, Real.volume_Ico]⟩

theorem sampleLawProbability : sampleLawProbabilityType.{u,v} := by
  intro K _ _ B _ P m r S b
  have := uniform_probability
  infer_instance

theorem sampleIndexMass : sampleIndexMassType.{u,v} := by
  intro K _ _ B _ P m r S b n i
  let idx (t : ℝ) := S.index n (b, t)
  have hprod : Measurable (fun t : ℝ => (b, t)) :=
    measurable_const.prodMk measurable_id
  have hi : MeasurableSet (idx ⁻¹' {i}) := hprod (S.measurable_index n i)
  let J := Ico (S.left n i b) (S.left n i b + (m b).mass n i)
  have he : (idx ⁻¹' {i}) ∩ Ico 0 1 = J := by
    ext t
    exact ⟨fun ⟨hti, ht⟩ => (S.index_mem n b t ht i).1 hti,
      fun ht => ⟨(S.index_mem n b t (S.interval_subset n b i ht) i).2 ht,
        S.interval_subset n b i ht⟩⟩
  change uniform.real (idx ⁻¹' {i}) = _
  rw [uniform, measureReal_restrict_apply hi, he, measureReal_def, Real.volume_Ico]
  simp [ENNReal.toReal_ofReal, (m b).nonneg n i]

theorem sampleEndpointsNull : sampleEndpointsNullType.{u,v} := by
  intro K _ _ B _ P m r S b
  have h : (S.endpoints b).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ =>
      (countable_singleton _).union (countable_singleton _)
  refine ⟨h, ?_⟩
  rw [uniform, Measure.restrict_apply h.measurableSet]
  exact measure_mono_null inter_subset_left (h.measure_zero volume)

theorem sampleEstimate : sampleEstimateType.{u,v,w} := by
  intro K _ _ _ _ _ B _ P m r hr S b n E _ _ _ f hf
  have := uniform_probability
  let g (t : ℝ) := S.sample (b, t)
  let idx (t : ℝ) := S.index n (b, t)
  have hprod : Measurable (fun t : ℝ => (b, t)) :=
    measurable_const.prodMk measurable_id
  have hg : Measurable g := S.measurable_sample.comp hprod
  have hi i : MeasurableSet (idx ⁻¹' {i}) := hprod (S.measurable_index n i)
  have hd : ∀ᵐ t ∂uniform, dist (g t) (r n (idx t)) ≤ P.mesh n := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ico 0 1)
      measurableSet_Ico] with t ht
    exact dist_le_mesh P n (idx t) (S.closure_point b t ht n) (subset_closure (hr n _))
  have hmass (i : Fin (P.size n)) : uniform.real (idx ⁻¹' {i}) = (m b).mass n i :=
    sampleIndexMass K B P m r S b n i
  change ‖(∫ x, f x ∂(Measure.map g uniform)) - _‖ ≤ _
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]
  simpa only [hmass] using estimate uniform g hg idx hi (r n) (P.mesh n) hd f hf

end
end OrdinaryV89.ApPartitions
