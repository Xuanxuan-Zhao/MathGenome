import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.WholeSlabs
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TemporalOrder
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TemporalSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.IntermediateValue
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.TemporalSum

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.PartitionData
open Geo0701.PseudoMetricData.Specs (PseudoMetric gradient differential)
open Specs.Geo0702.Causal.TemporalSum
open Set Filter
open scoped Topology

open private smoothScalar scalarSmooth gradient_eq_sum from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SliceBumps
open private smooth_germ_val gradientLinear sum_past_or_zero from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SlabStep
open private past_add from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SingleLevelStep

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem gradient_constant (g : PseudoMetric S) (p : M) (r : ℝ) :
    gradient g (algebraMap ℝ (GlobalSmooth S) r) p = 0 := by
  have hd : differential (algebraMap ℝ (GlobalSmooth S) r) p = 0 := by
    ext v
    change v.val (P202.ConnectionData.scalarGerm S
      (algebraMap ℝ (GlobalSmooth S) r).val p) = 0
    have hg : P202.ConnectionData.scalarGerm S (algebraMap ℝ (GlobalSmooth S) r).val p =
        algebraMap ℝ (SmoothGerm S p) r := by
      apply Subtype.ext
      rw [smooth_germ_val]
      rfl
    rw [hg]
    exact SmoothManifolds.derivation_kills_constants (germEvaluation S p) v r
  simp [Geo0701.PseudoMetricData.Specs.gradient, hd]

/-- On every sufficiently small neighborhood the two constant tails cancel at the base point. -/
private theorem slab_local_finite (X : Spacetime S) (t : M → ℝ) (ht : Continuous t)
    (s : ℤ → GlobalSmooth S) (hs : IsWholeSlabFamily X t s) (p₀ p : M) (i : ℤ) :
    ∃ F : Finset ℤ, i ∈ F ∧
      ∀ᶠ q in 𝓝 p, ∀ k ∉ F, (s k).val q = (s k).val p₀ := by
  let l : ℤ := ⌊min (t p - 1) (t p₀)⌋ - 2
  let r : ℤ := ⌊max (t p + 1) (t p₀)⌋ + 3
  have hl : (l : ℝ) + 2 ≤ min (t p - 1) (t p₀) := by
    simpa [l] using Int.floor_le (min (t p - 1) (t p₀))
  have hr : max (t p + 1) (t p₀) ≤ (r : ℝ) - 2 := by
    change max (t p + 1) (t p₀) ≤ ((⌊max (t p + 1) (t p₀)⌋ + 3 : ℤ) : ℝ) - 2
    push_cast
    linarith only [Int.lt_floor_add_one (max (t p + 1) (t p₀))]
  refine ⟨insert i (Finset.Icc l r), Finset.mem_insert_self _ _, ?_⟩
  have hnear : ∀ᶠ q in 𝓝 p, t q ∈ Ioo (t p - 1) (t p + 1) :=
    ht.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hnear] with q hq
  intro k hk
  have hkr : k ∉ Finset.Icc l r := fun h => hk (Finset.mem_insert_of_mem h)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hkr
  rcases hkr with h | h
  · have h' : (k : ℝ) ≤ l := by exact_mod_cast h.le
    rw [(hs k).2.2.1 q (by linarith [hl.trans (min_le_left _ _), hq.1]),
      (hs k).2.2.1 p₀ (by linarith [hl.trans (min_le_right _ _)])]
  · have h' : (r : ℝ) ≤ k := by exact_mod_cast h.le
    rw [(hs k).2.1 q (by linarith [(le_max_left _ _).trans hr, hq.2]),
      (hs k).2.1 p₀ (by linarith [(le_max_right _ _).trans hr])]

private theorem strict_slab_index (X : Spacetime S) (t : M → ℝ)
    (s : ℤ → GlobalSmooth S) (hs : IsWholeSlabFamily X t s) (p : M) :
    ∃ k : ℤ, (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1 ∧
      gradient X.metric.toPseudoMetric (s k) p ∈ X.timeOrientation.past p := by
  let k : ℤ := ⌊t p⌋
  have h : (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1 :=
    ⟨by linarith [Int.floor_le (t p)], (Int.lt_floor_add_one (t p)).le⟩
  exact ⟨k, h.1, h.2, (hs k).2.2.2.2 p h⟩

private theorem exists_temporal_sum (X : Spacetime S) (t : M → ℝ) (ht : Continuous t)
    (s : ℤ → GlobalSmooth S) (hs : IsWholeSlabFamily X t s) (p₀ : M) :
    ∃ T : GlobalSmooth S,
      (∀ p, T.val p = ∑' k : ℤ, ((s k).val p - (s k).val p₀)) ∧ IsTemporalFunction X T := by
  classical
  let g := X.metric.toPseudoMetric
  let o := X.timeOrientation
  let f (k : ℤ) : GlobalSmooth S := s k - algebraMap ℝ (GlobalSmooth S) ((s k).val p₀)
  have hf (k : ℤ) (q : M) : (f k).val q = (s k).val q - (s k).val p₀ := rfl
  have hg (k : ℤ) (p : M) : gradient g (f k) p = gradient g (s k) p := by
    change gradientLinear g p (s k - _) = _
    rw [map_sub]
    change gradient g (s k) p - gradient g (algebraMap ℝ (GlobalSmooth S) ((s k).val p₀)) p = _
    rw [gradient_constant]
    exact sub_zero (gradient g (s k) p)
  let G (q : M) : ℝ := ∑' k : ℤ, (f k).val q
  have hlocal (p : M) (i : ℤ) : ∃ F : Finset ℤ, i ∈ F ∧
      (fun q => ∑ k ∈ F, (f k).val q) =ᶠ[𝓝 p] G := by
    obtain ⟨F, hi, hF⟩ := slab_local_finite X t ht s hs p₀ p i
    refine ⟨F, hi, ?_⟩
    filter_upwards [hF] with q hq
    exact (tsum_eq_sum (s := F) (fun k hk => by rw [hf, hq k hk, sub_self])).symm
  have hsm : ScalarSmooth S.smoothStructure.val G := by
    intro p
    obtain ⟨F, _, hF⟩ := hlocal p 0
    let A : GlobalSmooth S := ∑ k ∈ F, f k
    have hA (q : M) : A.val q = ∑ k ∈ F, (f k).val q := map_sum (globalEvaluation S q) f F
    apply SmoothManifolds.ScalarContDiffAt.congr (scalarSmooth A p)
    filter_upwards [hF] with q hq
    exact (hA q).trans hq
  let T := smoothScalar G hsm
  refine ⟨T, fun p => tsum_congr (fun k => hf k p), ?_⟩
  intro p
  obtain ⟨i, _, _, hstrict⟩ := strict_slab_index X t s hs p
  obtain ⟨F, hiF, hF⟩ := hlocal p i
  change gradient g T p ∈ o.past p
  rw [gradient_eq_sum g F f T p hF]
  simp_rw [hg]
  rw [← Finset.sum_erase_add _ _ hiF]
  have hrest := sum_past_or_zero o p (F.erase i) (fun k => gradient g (s k) p)
    (fun k _ => (hs k).2.2.2.1 p)
  rcases hrest with hz | hp
  · rwa [hz, zero_add]
  · rw [add_comm]
    exact past_add o p hstrict (Or.inr hp)

/-- Each full transition in the chosen block contributes two to the increment. -/
private theorem transition_bound (X : Spacetime S) (t : M → ℝ)
    (s : ℤ → GlobalSmooth S) (hs : IsWholeSlabFamily X t s) (p₀ : M)
    (T : GlobalSmooth S)
    (hT : ∀ p, T.val p = ∑' k : ℤ, ((s k).val p - (s k).val p₀))
    (hF : ∀ p : M, ∃ F : Finset ℤ, ∀ᶠ q in 𝓝 p, ∀ k ∉ F, (s k).val q = (s k).val p₀)
    {p q : M} (hmon : ∀ k, (s k).val p ≤ (s k).val q)
    (K : ℤ) (N : ℕ)
    (hp : t p ≤ (K : ℝ) - 2) (hq : (K : ℝ) + (N : ℝ) + 2 ≤ t q) :
    2 * (N : ℝ) ≤ T.val q - T.val p := by
  classical
  let J := Finset.Ico K (K + (N : ℤ))
  obtain ⟨A, hA⟩ := hF p
  obtain ⟨B, hB⟩ := hF q
  let D := A ∪ B ∪ J
  have hsub : J ⊆ D := Finset.subset_union_right
  have hpsum : T.val p = ∑ k ∈ D, ((s k).val p - (s k).val p₀) := by
    rw [hT]
    apply tsum_eq_sum
    intro k hk
    rw [hA.self_of_nhds k (fun ha => hk (Finset.mem_union_left _ (Finset.mem_union_left _ ha))),
      sub_self]
  have hqsum : T.val q = ∑ k ∈ D, ((s k).val q - (s k).val p₀) := by
    rw [hT]
    apply tsum_eq_sum
    intro k hk
    rw [hB.self_of_nhds k (fun hb => hk (Finset.mem_union_left _ (Finset.mem_union_right _ hb))),
      sub_self]
  have hdiff : T.val q - T.val p = ∑ k ∈ D, ((s k).val q - (s k).val p) := by
    rw [hpsum, hqsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hfull (k : ℤ) (hk : k ∈ J) : (s k).val q - (s k).val p = 2 := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
    have h₁' : (K : ℝ) ≤ k := by exact_mod_cast h₁
    have h₂' : (k : ℝ) < (K : ℝ) + (N : ℝ) := by exact_mod_cast h₂
    rw [(hs k).2.2.1 q (by linarith), (hs k).2.1 p (by linarith)]
    norm_num
  have hcard : J.card = N := by simp [J, Int.card_Ico]
  calc
    2 * (N : ℝ) = ∑ k ∈ J, ((s k).val q - (s k).val p) := by
      calc
        _ = ∑ _k ∈ J, (2 : ℝ) := by simp [hcard, mul_comm]
        _ = _ := Finset.sum_congr rfl (fun k hk => (hfull k hk).symm)
    _ ≤ T.val q - T.val p := by
      rw [hdiff]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sub_nonneg.mpr (hmon k))

private theorem time_monotone (X : Spacetime S) (t : M → ℝ) (ht : IsTimeFunction X t)
    {c : ℝ → M} {I : Set ℝ} (hc : IsFutureCausalOnInterval X.timeOrientation c I) :
    Monotone (fun r : I => t (c r)) := by
  intro a b hab
  change t (c a) ≤ t (c b)
  by_cases he : c a = c b
  · rw [he]
  · exact (ht.2 (c a) (c b)
      ⟨a, b, c, hc.2 a b hab (hc.1.out a.property b.property), rfl, rfl⟩ he).le

private theorem temporal_sum_ends (X : Spacetime S) (t : M → ℝ) (ht : IsCauchyTimeFunction X t)
    (s : ℤ → GlobalSmooth S) (hs : IsWholeSlabFamily X t s) (p₀ : M)
    (T : GlobalSmooth S)
    (hT : ∀ p, T.val p = ∑' k : ℤ, ((s k).val p - (s k).val p₀))
    (hF : ∀ p : M, ∃ F : Finset ℤ, ∀ᶠ q in 𝓝 p, ∀ k ∉ F, (s k).val q = (s k).val p₀)
    (hTemp : IsTemporalFunction X T)
    (c : ℝ → M) (I : Set ℝ) (hc : IsInextendibleFutureCausal X c I) :
    Tendsto (fun r : I => T.val (c r)) atTop atTop ∧
    Tendsto (fun r : I => T.val (c r)) atBot atBot := by
  have hsurj (z : ℝ) : ∃ a : I, t (c a) = z := by
    have hz : z ∈ (t ∘ c) '' I := by rw [ht.2 c I hc]; trivial
    obtain ⟨a, ha, h⟩ := hz
    exact ⟨⟨a, ha⟩, h⟩
  have hm := time_monotone X t ht.1 hc.2.1
  have hsteps (k : ℤ) := monotoneOn_causal_interval X (s k) (hs k).2.2.2.1 hc.2.1
  have hmono := monotoneOn_causal_interval X T (fun p => Or.inr (hTemp p)) hc.2.1
  obtain ⟨a, ha⟩ := hc.1
  let x : I := ⟨a, ha⟩
  let m : ℤ := ⌊t (c x)⌋
  have hm₁ : (m : ℝ) ≤ t (c x) := Int.floor_le _
  have hm₂ : t (c x) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (b - T.val (c x))
    let K : ℤ := m + 3
    have hK : (K : ℝ) = (m : ℝ) + 3 := by simp [K]
    obtain ⟨y, hy⟩ := hsurj ((K : ℝ) + (N : ℝ) + 2)
    have hxy : x ≤ y := by
      by_contra! h
      have hle := hm h.le
      linarith [show (0 : ℝ) ≤ N by positivity]
    have hbound := transition_bound X t s hs p₀ T hT hF
      (fun k => hsteps k x.property y.property hxy) K N (by linarith) hy.ge
    filter_upwards [eventually_ge_atTop y] with z hz
    have hle : T.val (c y) ≤ T.val (c z) := hmono y.property z.property hz
    linarith [show (0 : ℝ) ≤ N by positivity]
  · refine tendsto_atBot.2 fun b => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (T.val (c x) - b)
    let K : ℤ := m - 2 - (N : ℤ)
    have hK : (K : ℝ) = (m : ℝ) - 2 - (N : ℝ) := by simp [K]
    obtain ⟨y, hy⟩ := hsurj ((K : ℝ) - 2)
    have hyx : y ≤ x := by
      by_contra! h
      have hle := hm h.le
      linarith [show (0 : ℝ) ≤ N by positivity]
    have hbound := transition_bound X t s hs p₀ T hT hF
      (fun k => hsteps k y.property x.property hyx) K N hy.le (by linarith)
    filter_upwards [eventually_le_atBot y] with z hz
    have hle : T.val (c z) ≤ T.val (c y) := hmono z.property y.property hz
    linarith [show (0 : ℝ) ≤ N by positivity]

theorem temporalSum : TemporalSumConstruction.{u} := by
  intro n M _ S X t ht s hs p₀
  obtain ⟨T, hT, hTemp⟩ := exists_temporal_sum X t ht.1.1 s hs p₀
  have hF (p : M) : ∃ F : Finset ℤ, ∀ᶠ q in 𝓝 p, ∀ k ∉ F, (s k).val q = (s k).val p₀ := by
    obtain ⟨F, _, h⟩ := slab_local_finite X t ht.1.1 s hs p₀ p 0
    exact ⟨F, h⟩
  have hends := temporal_sum_ends X t ht s hs p₀ T hT hF hTemp
  have hrange : HasCauchyRange X T.val := by
    intro c I hc
    have : Nonempty I := hc.1.to_subtype
    have ⟨hup, hdown⟩ := hends c I hc
    have hmono := monotoneOn_causal_interval X T (fun p => Or.inr (hTemp p)) hc.2.1
    have hcont : Continuous T.val := continuous_iff_continuousAt.mpr fun p =>
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (scalarSmooth T p)).1
    apply eq_univ_of_forall
    intro b
    obtain ⟨x, hx⟩ := (tendsto_atBot.1 hdown (b - 1)).exists
    obtain ⟨y, hy⟩ := (tendsto_atTop.1 hup (b + 1)).exists
    have hxy : x ≤ y := by
      by_contra! hh
      have hle : T.val (c y) ≤ T.val (c x) := hmono y.property x.property hh.le
      linarith
    have hsub := hc.2.1.1.out x.property y.property
    have harc := hc.2.1.2 x y hxy hsub
    obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hxy
      (hcont.comp_continuousOn harc.2.1.1) (show b ∈ Icc (T.val (c x)) (T.val (c y)) from
        ⟨by linarith, by linarith⟩)
    exact ⟨z, hsub hz, heq⟩
  exact ⟨T, hT, hF, strict_slab_index X t s hs,
    ⟨hTemp, isCauchyTimeFunction_of_temporal X T hTemp hrange⟩, hends,
    strict_increase_on_causal_arc X T hTemp⟩

theorem existsCauchyTemporalOfCauchyTime : ExistsCauchyTemporalOfCauchyTime.{u} := by
  intro n M _ S X hX t ht
  let : ConnectedSpace M := X.connected
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  choose s hs using WholeSlabs.wholeSlabStep X hX t ht
  obtain ⟨T, _, _, _, hT, _, _⟩ := temporalSum X t ht s hs p₀
  exact ⟨T, hT⟩

end

end Geo0702.Causal.TemporalSum
