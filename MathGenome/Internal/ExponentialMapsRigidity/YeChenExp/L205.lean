import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L205
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBoundedTimeRank
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LLatticeRay
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LGroupCharts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L204
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L202
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LGroupCharts
open Set Filter
open scoped Topology
open Specs.YeChenExp
open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.Limits Specs.YeChenExp.LReturns Specs.YeChenExp.LInnerKernel
open Specs.YeChenExp.L205

namespace YeChenExp

open private diagonalChoice from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem positive_return_of_pos {c U r A} {t : SignedTime U}
    (ht : t ∈ signedReturnTimes c U r A) (hp : 0 < t) :
    PositiveReturnLimit c U r A t (returnAutomorphism c U r A t) := by
  have h := returnAutomorphism_spec.mpr ⟨ht, rfl⟩
  rcases h with h | ⟨h, _⟩ | h
  · exact h
  · exact (ne_of_gt hp h).elim
  · exact ((neg_pos.mp (PositiveReturnLimit.time_pos h)).not_gt hp).elim

private theorem translation_close_on_compact {c U r A J P Q}
    {T : AddSubgroup (SignedTime U)} {β : T →+ ℝ}
    (hP : D12Complex.BiholomorphicPair (returnStrip J) A P Q)
    (htranslate : ∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip J))
    {K : Set ℂ} (hK : IsCompact K) (hKA : K ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : T, |β t| < δ → ∀ z ∈ K,
      dist (LAut.toPlaneMap (returnAutomorphism c U r A t) z) z < ε := by
  have hPc : ContinuousOn P (returnStrip J) := fun z hz =>
    (hP.1.2 z hz).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q A := fun z hz =>
    (hP.2.1.2 z hz).continuousAt.continuousWithinAt
  let R := (fun x : ℂ × ℝ => x.1 + (x.2 : ℂ) * Complex.I) ''
    ((Q '' K) ×ˢ Icc (-1 : ℝ) 1)
  have hR : IsCompact R :=
    ((hK.image_of_continuousOn (hQc.mono hKA)).prod isCompact_Icc).image (by fun_prop)
  have hRS : R ⊆ returnStrip J := by
    rintro _ ⟨⟨_, b⟩, ⟨⟨z, hz, rfl⟩, _⟩, rfl⟩
    change (Q z + (b : ℂ) * Complex.I).re ∈ J
    have hq : (Q z).re ∈ J := hP.2.2.2.1 (hKA hz)
    simpa [Complex.add_re, Complex.mul_re] using hq
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.uniformContinuousOn_iff.mp (hR.uniformContinuousOn_of_continuous (hPc.mono hRS)) ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun t ht z hz => ?_⟩
  have hw := hP.2.2.2.1 (hKA hz)
  have h0 : Q z ∈ R :=
    ⟨(Q z, 0), ⟨⟨z, hz, rfl⟩, by norm_num⟩, by simp⟩
  have htI := abs_lt.mp (ht.trans_le (min_le_left 1 δ))
  have htR : Q z + (β t : ℂ) * Complex.I ∈ R :=
    ⟨(Q z, β t), ⟨⟨z, hz, rfl⟩, ⟨htI.1.le, htI.2.le⟩⟩, rfl⟩
  have hdist : dist (Q z + (β t : ℂ) * Complex.I) (Q z) < δ := by
    simpa [dist_eq_norm, norm_mul] using ht.trans_le (min_le_right 1 δ)
  have heq := htranslate t hw
  change Q (LAut.toPlaneMap (returnAutomorphism c U r A t) (P (Q z))) =
    Q z + (β t : ℂ) * Complex.I at heq
  rw [hP.2.2.2.2.2 (hKA hz)] at heq
  have hmap := Aut.mapsTo (returnAutomorphism c U r A t) (hKA hz)
  simpa only [← heq, hP.2.2.2.2.2 (hKA hz), hP.2.2.2.2.2 hmap] using
    hnear _ htR _ h0 hdist

/-- Positive returns bounded by a fixed positive return cannot approach the identity. -/
private theorem bounded_time_translation_gap {c μ U r d v J P Q}
    (h : LComponentData.LComponentData c μ U r d v)
    {T : AddSubgroup (SignedTime U)}
    (hT : (T : Set (SignedTime U)) = signedReturnTimes c U r (returnComponent c U r d v))
    {β : T →+ ℝ}
    (hP : D12Complex.BiholomorphicPair (returnStrip J) (returnComponent c U r d v) P Q)
    (htranslate : ∀ t : T,
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r (returnComponent c U r d v) t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip J))
    {u : T} (hu : 0 < (u : SignedTime U)) :
    ∃ δ > 0, ∀ t : T, 0 < (t : SignedTime U) → (t : SignedTime U) ≤ u → δ ≤ |β t| := by
  classical
  let A := returnComponent c U r d v
  have hA := hP.2.1.1
  let := hA.locallyCompactSpace
  let E := CompactExhaustion.choice A
  let K (k : ℕ) : Set ℂ := Subtype.val '' E k
  have hK (k : ℕ) : IsCompact (K k) := (E.isCompact k).image continuous_subtype_val
  have hKA (k : ℕ) : K k ⊆ A := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hKmono : Monotone K := fun _ _ hij => image_mono (E.subset hij)
  have hPos (t : T) (ht : 0 < (t : SignedTime U)) :
      PositiveReturnLimit c U r A t (returnAutomorphism c U r A t) :=
    positive_return_of_pos (hT ▸ t.property) ht
  obtain ⟨s, hsu, _, heff, _⟩ := hPos u hu
  obtain ⟨δ, hδ, hbound⟩ := heff
  by_contra! hno
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hchoose (k : ℕ) : ∃ i : ℕ → ℕ, ∀ᶠ n in freeFilter U,
      (0 < i n ∧ i n ≤ s n) ∧
        ∀ z ∈ K k, dist (Scales.rescaledIterate c r i n z) z < ε k + ε k := by
    obtain ⟨η, hη, hnear⟩ :=
      translation_close_on_compact hP htranslate (hK k) (hKA k) (hε k)
    obtain ⟨t, htpos, htle, htβ⟩ := hno η hη
    obtain ⟨i, hit, hipos, _, hilim⟩ := hPos t htpos
    have hle : signedOfNat U i ≤ signedOfNat U s := hit.trans_le (htle.trans_eq hsu.symm)
    have hil : ∀ᶠ n in freeFilter U, i n ≤ s n := by
      change ((fun n => (i n : ℤ)) : SignedTime U) ≤ ((fun n => (s n : ℤ)) : SignedTime U) at hle
      exact (Germ.coe_le.mp hle).mono fun _ hn => Int.ofNat_le.mp hn
    have hUni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mp hilim _ (hKA k) (hK k)
    refine ⟨i, ?_⟩
    filter_upwards [hipos, hil, Metric.tendstoUniformlyOn_iff.mp hUni (ε k) (hε k)]
      with n hnpos hnle hn
    refine ⟨⟨hnpos, hnle⟩, fun z hz => (dist_triangle _
      (LAut.toPlaneMap (returnAutomorphism c U r A t) z) _).trans_lt ?_⟩
    exact add_lt_add (by rw [dist_comm]; exact hn z hz) (hnear t htβ z hz)
  choose i hi using hchoose
  obtain ⟨level, hlevel, hgood⟩ := diagonalChoice
    (show Tendsto id (freeFilter U) atTop from tendsto_id'.mpr U.2) hi
  let j (n : ℕ) := i (level n) n
  apply h.2.2.2.2.2.2.2.2.2.2.2.2.2 (signedOfNat U j)
  refine ⟨j, rfl, hgood.mono (fun _ hn => hn.1.1), ⟨δ, hδ, ?_⟩, ?_⟩
  · filter_upwards [hbound, hgood] with n hn hg
    exact hn.trans (b_antitone c hg.1.2)
  · apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hA).mpr
    intro C hCA hC
    have hsubC : IsCompact (Subtype.val ⁻¹' C : Set A) := by
      exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC (by simpa using hCA)
    obtain ⟨k₀, hk₀⟩ := E.exists_superset_of_isCompact hsubC
    have hCK : C ⊆ K k₀ := fun z hz => ⟨⟨z, hCA hz⟩, hk₀ hz, rfl⟩
    refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
    have hεlim : Tendsto (fun k => ε k + ε k) atTop (𝓝 0) := by
      simpa only [zero_add] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
          tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hgood, hlevel.eventually_ge_atTop k₀,
      (hεlim.comp hlevel).eventually_lt_const hη] with n hn hnlevel hnε z hz
    have h1 := hn.2 z (hKmono hnlevel (hCK hz))
    change dist (Aut.toPlaneMap (1 : Aut A) z) (Scales.rescaledIterate c r j n z) < η
    rw [Aut.one_apply (hCA hz), dist_comm]
    exact h1.trans hnε

private def boundedTimes {U : FreeUltrafilter} (T : AddSubgroup (SignedTime U))
    (u : SignedTime U) : AddSubgroup T where
  carrier := {t | ∃ k : ℕ, |(t : SignedTime U)| ≤ k • u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (abs_add_le _ _).trans (by rw [add_nsmul]; exact add_le_add hm hn)⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by simpa only [AddSubgroup.coe_neg, abs_neg]⟩

private theorem discrete_of_norm_gap {E : Type*} [NormedAddCommGroup E]
    {B : AddSubgroup E} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : B, x ≠ 0 → δ ≤ ‖(x : E)‖) : DiscreteTopology B := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_contra hn
  exact (not_lt_of_ge (hgap x hn)) (by simpa [dist_eq_norm] using hx)

private theorem displacement_gap_of_positive_gap {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} (β : T →+ ℝ)
    {u : T} {δ : ℝ} (hgap : ∀ t : T, 0 < (t : SignedTime U) →
      (t : SignedTime U) ≤ u → δ ≤ |β t|)
    (t : T) (ht : t ≠ 0) (hle : |(t : SignedTime U)| ≤ u) : δ ≤ |β t| := by
  rcases lt_or_gt_of_ne (show (t : SignedTime U) ≠ 0 from fun h => ht (Subtype.ext h))
    with hn | hp
  · have hh : (-(t : SignedTime U)) ≤ u := (neg_le_abs _).trans hle
    simpa only [map_neg, abs_neg] using hgap (-t) (neg_pos.mpr hn) hh
  · exact hgap t hp ((le_abs_self _).trans hle)

private theorem exists_bounding_time {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} {β : T →+ ℝ}
    (hβ : Function.Injective β) (hnd : ¬ DiscreteTopology (Set.range β))
    (hgap : ∀ u : T, 0 < (u : SignedTime U) →
      ∃ δ > 0, ∀ t : T, t ≠ 0 → |(t : SignedTime U)| ≤ u → δ ≤ |β t|) :
    ∃ u : T, 0 < (u : SignedTime U) ∧ ∀ t : T, t ∈ boundedTimes T u := by
  classical
  have hne : ∃ x : T, x ≠ 0 := by
    by_contra! hf
    have : Subsingleton T := ⟨fun x y => (hf x).trans (hf y).symm⟩
    let : Subsingleton (Set.range β) :=
      ⟨by rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; exact Subtype.ext (congrArg β (Subsingleton.elim x y))⟩
    exact hnd inferInstance
  have habs (x : T) : |(x : SignedTime U)| ∈ T := by
    by_cases hx : 0 ≤ (x : SignedTime U)
    · rw [abs_of_nonneg hx]
      exact x.property
    · rw [abs_of_neg (lt_of_not_ge hx)]
      exact T.neg_mem x.property
  obtain ⟨x, hx⟩ := hne
  let u : T := ⟨|(x : SignedTime U)|, habs x⟩
  have hu : 0 < (u : SignedTime U) := abs_pos.mpr (fun h => hx (Subtype.ext h))
  by_cases hall : ∀ t : T, t ∈ boundedTimes T u
  · exact ⟨u, hu, hall⟩
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  let v : T := ⟨|(y : SignedTime U)|, habs y⟩
  have hvu : ∀ k : ℕ, k • (u : SignedTime U) < (v : SignedTime U) :=
    fun k => lt_of_not_ge (fun h => hy ⟨k, h⟩)
  have hv := by simpa using hvu 0
  refine ⟨v, hv, ?_⟩
  by_contra! hn
  obtain ⟨z, hz⟩ := hn
  let w : T := ⟨|(z : SignedTime U)|, habs z⟩
  have hwv : ∀ k : ℕ, k • (v : SignedTime U) < (w : SignedTime U) :=
    fun k => lt_of_not_ge (fun h => hz ⟨k, h⟩)
  have hw := by simpa using hwv 0
  obtain ⟨δ, hδ, hδgap⟩ := hgap w hw
  let B := boundedTimes T v
  let γ : B →+ ℝ := β.comp B.subtype
  have hγ : Function.Injective γ := hβ.comp Subtype.val_injective
  have hdisc : DiscreteTopology γ.range := by
    apply discrete_of_norm_gap hδ
    rintro ⟨_, ⟨t, rfl⟩⟩ ht
    obtain ⟨k, hk⟩ := t.property
    refine hδgap t (fun eq => ht (Subtype.ext ?_)) (hk.trans (hwv k).le)
    change β (t : T) = 0
    rw [eq, map_zero]
  have hcyc := AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hdisc
  obtain ⟨g, hg⟩ := γ.range.isAddCyclic_iff_exists_zmultiples_eq_top.mp hcyc
  have hgmem : g ∈ γ.range := hg ▸ (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul g⟩)
  obtain ⟨a, rfl⟩ := hgmem
  have hAmul (t : T) (ht : t ∈ B) : ∃ n : ℤ, n • (a : T) = t := by
    have hmem : γ ⟨t, ht⟩ ∈ AddSubgroup.zmultiples (γ a) :=
      hg.symm ▸ ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    refine ⟨n, congrArg (fun z : B => (z : T)) (hγ (a₁ := n • a) (a₂ := ⟨t, ht⟩) ?_)⟩
    simpa only [map_zsmul] using hn
  obtain ⟨m, hm⟩ := hAmul u ⟨1, by simpa [abs_of_pos hu] using (hvu 1).le⟩
  obtain ⟨n, hnv⟩ := hAmul v ⟨1, by simp [abs_of_pos hv]⟩
  have hmne : m ≠ 0 := by
    rintro rfl
    exact hu.ne' (by simpa using congrArg Subtype.val hm.symm)
  have hmu := congrArg (fun t : T => |(t : SignedTime U)|) hm
  have hnv' := congrArg (fun t : T => |(t : SignedTime U)|) hnv
  change |m • ((a : T) : SignedTime U)| = |(u : SignedTime U)| at hmu
  change |n • ((a : T) : SignedTime U)| = |(v : SignedTime U)| at hnv'
  rw [abs_zsmul, abs_of_pos hu] at hmu
  rw [abs_zsmul, abs_of_pos hv] at hnv'
  have ha : |((a : T) : SignedTime U)| ≤ u := by
    rw [← hmu]
    rw [← Int.natCast_natAbs, natCast_zsmul]
    simpa only [one_nsmul] using nsmul_le_nsmul_left (abs_nonneg ((a : T) : SignedTime U))
      (show 1 ≤ m.natAbs by omega)
  have hh : (v : SignedTime U) ≤ n.natAbs • (u : SignedTime U) := by
    rw [← hnv', ← Int.natCast_natAbs, natCast_zsmul]
    exact nsmul_le_nsmul_right ha _
  exact (hvu n.natAbs).not_ge hh

open LBoundedTimeRank (timeRatio)

private theorem signed_time_bound_iff {U : FreeUltrafilter} {f : ℕ → ℤ}
    {s : ℕ → ℕ} {k : ℕ} :
    |(f : SignedTime U)| ≤ k • signedOfNat U s ↔
      ∀ᶠ n in freeFilter U, |f n| ≤ (k : ℤ) * (s n : ℤ) := by
  rw [abs_le]
  change ((fun n => -(k • (s n : ℤ)) : ℕ → ℤ) : SignedTime U) ≤ (f : SignedTime U) ∧
      (f : SignedTime U) ≤ ((fun n => k • (s n : ℤ) : ℕ → ℤ) : SignedTime U) ↔ _
  simp only [Germ.coe_le, Filter.EventuallyLE, nsmul_eq_mul]
  rw [← eventually_and]
  exact eventually_congr (Eventually.of_forall (fun _ => abs_le.symm))

private theorem time_ratio_add {U : FreeUltrafilter} (s t u : SignedTime U) :
    timeRatio (s + t) u = timeRatio s u + timeRatio t u := by
  induction s, t, u using Germ.inductionOn₃ with
  | _ s t u =>
    change ((fun n => ((s n + t n : ℤ) : ℝ) / (u n : ℝ)) : Germ (freeFilter U) ℝ) =
      ((fun n => (s n : ℝ) / (u n : ℝ) + (t n : ℝ) / (u n : ℝ)) : Germ (freeFilter U) ℝ)
    exact Germ.coe_eq.mpr (Eventually.of_forall (fun n => by dsimp; rw [Int.cast_add, add_div]))

private theorem bounded_time_ratio_limit {U : FreeUltrafilter} {s : ℕ → ℕ}
    (hs : PositiveTime U s) {t : SignedTime U} {k : ℕ}
    (ht : |t| ≤ k • signedOfNat U s) :
    ∃ x : ℝ, (timeRatio t (signedOfNat U s)).Tendsto (𝓝 x) := by
  induction t using Germ.inductionOn with
  | _ t =>
    let F (n : ℕ) : ℝ := (t n : ℝ) / (s n : ℝ)
    have hb : ∀ᶠ n in freeFilter U, F n ∈ Icc (-(k : ℝ)) (k : ℝ) := by
      filter_upwards [hs, signed_time_bound_iff.mp ht] with n hn htn
      have hs' : (0 : ℝ) < s n := Nat.cast_pos.mpr hn
      have htn' : |(t n : ℝ)| ≤ (k : ℝ) * (s n : ℝ) := by exact_mod_cast htn
      apply abs_le.mp
      rw [show |F n| = |(t n : ℝ)| / (s n : ℝ) by simp [F, abs_div, abs_of_pos hs']]
      exact (div_le_iff₀ hs').mpr htn'
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.1.map F) hb
    exact ⟨x, hx⟩

private theorem time_bound_of_ratio_lt_one {U : FreeUltrafilter} {s : ℕ → ℕ}
    (hs : PositiveTime U s) {t : SignedTime U} {x : ℝ}
    (hx : (timeRatio t (signedOfNat U s)).Tendsto (𝓝 x)) (hlt : |x| < 1) :
    |t| ≤ signedOfNat U s := by
  induction t using Germ.inductionOn with
  | _ t =>
    have hlim : Tendsto (fun n => |(t n : ℝ) / (s n : ℝ)|) (freeFilter U) (𝓝 |x|) :=
      (Germ.coe_tendsto.mp hx).abs
    rw [← one_nsmul (signedOfNat U s)]
    apply signed_time_bound_iff.mpr
    filter_upwards [hs, hlim.eventually_lt_const hlt] with n hn htn
    have hs' : (0 : ℝ) < s n := Nat.cast_pos.mpr hn
    rw [abs_div, abs_of_pos hs', div_lt_iff₀ hs'] at htn
    exact_mod_cast htn.le

private theorem return_time_coordinate {U : FreeUltrafilter}
    {T : AddSubgroup (SignedTime U)} {u : T} {s : ℕ → ℕ}
    (hs : PositiveTime U s) (hsu : signedOfNat U s = (u : SignedTime U))
    (hu : ∀ t : T, t ∈ boundedTimes T u) :
    ∃ τ : T →+ ℝ, ∀ t : T, (timeRatio (t : SignedTime U) (signedOfNat U s)).Tendsto (𝓝 (τ t)) := by
  classical
  let : NeBot (freeFilter U) := U.1.neBot
  have hlim (t : T) : ∃ x : ℝ, (timeRatio (t : SignedTime U) (signedOfNat U s)).Tendsto (𝓝 x) := by
    obtain ⟨k, hk⟩ := hu t
    exact bounded_time_ratio_limit hs (hsu.symm ▸ hk)
  choose τ hlimit using hlim
  have unique_limit {f : Germ (freeFilter U) ℝ} {x y : ℝ}
      (hx : f.Tendsto (𝓝 x)) (hy : f.Tendsto (𝓝 y)) : x = y := by
    induction f using Germ.inductionOn with
    | _ f => exact tendsto_nhds_unique (Germ.coe_tendsto.mp hx) (Germ.coe_tendsto.mp hy)
  refine ⟨{ toFun := τ, map_zero' := ?_, map_add' := ?_ }, hlimit⟩
  · have hzero : (timeRatio (0 : SignedTime U) (signedOfNat U s)).Tendsto (𝓝 0) := by
      apply (Germ.coe_tendsto (f := fun n => ((0 : ℤ) : ℝ) / ((s n : ℤ) : ℝ))).mpr
      simp
    exact unique_limit (hlimit 0) hzero
  · have limit_add {f g : Germ (freeFilter U) ℝ} {x y : ℝ}
        (hf : f.Tendsto (𝓝 x)) (hg : g.Tendsto (𝓝 y)) : (f + g).Tendsto (𝓝 (x + y)) := by
      induction f, g using Germ.inductionOn₂ with
      | _ f g =>
        exact ((Germ.coe_tendsto.mp hf).add (Germ.coe_tendsto.mp hg)).germ_tendsto
    intro t v
    have hsum := hlimit (t + v)
    rw [AddSubgroup.coe_add, time_ratio_add] at hsum
    exact unique_limit hsum (limit_add (hlimit t) (hlimit v))

/-- The discrete time–displacement graph spans the plane. Otherwise its
integer rank is at most one, and the displacement image is cyclic. -/
private theorem time_graph_spans {W : Type*} [AddCommGroup W]
    (τ β : W →+ ℝ) (hnd : ¬ DiscreteTopology (Set.range β))
    [DiscreteTopology (τ.prod β).range.toIntSubmodule] :
    IsZLattice ℝ (τ.prod β).range.toIntSubmodule := by
  let L := (τ.prod β).range.toIntSubmodule
  change DiscreteTopology L at *
  have hspan : Submodule.span ℤ (L : Set (ℝ × ℝ)) = L :=
    Submodule.span_eq L
  have hrank := Real.finrank_eq_int_finrank_of_discrete (hspan.symm ▸
    (inferInstance : DiscreteTopology L))
  change Module.finrank ℝ (Submodule.span ℝ (L : Set (ℝ × ℝ))) =
    Module.finrank ℤ (Submodule.span ℤ (L : Set (ℝ × ℝ))) at hrank
  rw [hspan] at hrank
  constructor
  by_contra h
  change Submodule.span ℝ (L : Set (ℝ × ℝ)) ≠ ⊤ at h
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top, Module.finrank_prod] at hlt
  simp only [Module.finrank_self] at hlt
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp
    (show Module.finrank ℤ L ≤ 1 by omega)
  have hcyc : β.range = AddSubgroup.zmultiples v.val.2 := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨m, hm⟩ := hv ⟨(τ.prod β) t, ⟨t, rfl⟩⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr
        ⟨m, congrArg (fun w : L => w.val.2) hm⟩
    · apply AddSubgroup.zmultiples_le.mpr
      obtain ⟨t, ht⟩ := v.property
      exact ⟨t, congrArg Prod.snd ht⟩
  have : IsAddCyclic β.range :=
    β.range.isAddCyclic_iff_exists_zmultiples_eq_top.mpr ⟨_, hcyc.symm⟩
  exact hnd (AddSubgroup.isAddCyclic_iff_discreteTopology.mp this)

private theorem positive_time_of_ratio {U : FreeUltrafilter} {s : ℕ → ℕ}
    (hs : PositiveTime U s) {t : SignedTime U} {x : ℝ}
    (hx : (timeRatio t (signedOfNat U s)).Tendsto (𝓝 x)) (hpos : 0 < x) : 0 < t := by
  induction t using Germ.inductionOn with
  | _ t =>
    apply Germ.coe_lt.mpr
    filter_upwards [hs, (Germ.coe_tendsto.mp hx).eventually_const_lt hpos] with n hn ht
    have hs' : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hn
    exact_mod_cast (div_pos_iff_of_pos_right hs').mp ht

private theorem times_comparable_of_ratios {U : FreeUltrafilter} {s p q : ℕ → ℕ}
    (hs : PositiveTime U s) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : (timeRatio (signedOfNat U p) (signedOfNat U s)).Tendsto (𝓝 x))
    (hq : (timeRatio (signedOfNat U q) (signedOfNat U s)).Tendsto (𝓝 y)) :
    Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) := by
  have compare {p q : ℕ → ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (hp : (timeRatio (signedOfNat U p) (signedOfNat U s)).Tendsto (𝓝 x))
      (hq : (timeRatio (signedOfNat U q) (signedOfNat U s)).Tendsto (𝓝 y)) :
      EventuallyBoundedBy (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) := by
    have hupper : ∀ᶠ n in freeFilter U, (p n : ℝ) / (s n : ℝ) < x + 1 := by
      simpa only [Int.cast_natCast] using
        (Germ.coe_tendsto.mp hp).eventually_lt_const (show x < x + 1 by linarith)
    have hlower : ∀ᶠ n in freeFilter U, y / 2 < (q n : ℝ) / (s n : ℝ) := by
      simpa only [Int.cast_natCast] using
        (Germ.coe_tendsto.mp hq).eventually_const_lt (show y / 2 < y by linarith)
    refine ⟨(x + 1) / (y / 2), by positivity, ?_⟩
    filter_upwards [hs, hupper, hlower] with n hn hp' hq'
    have hn' : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hn
    have hhalf : 0 < y / 2 := by positivity
    calc
      (p n : ℝ) ≤ (x + 1) * (s n : ℝ) := (div_lt_iff₀ hn').mp hp' |>.le
      _ = ((x + 1) / (y / 2)) * ((y / 2) * (s n : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hn').mp hq').le
        (div_nonneg (by positivity) hhalf.le)
  exact ⟨compare hx hy hp hq, compare hy hx hq hp⟩

private theorem comparable_forward_return_basis {c μ U r d v J P Q}
    (h : LComponentData.LComponentData c μ U r d v)
    {T : AddSubgroup (SignedTime U)}
    (hT : (T : Set (SignedTime U)) = signedReturnTimes c U r (returnComponent c U r d v))
    {β : T →+ ℝ} (hβ : Function.Injective β) (hnd : ¬ DiscreteTopology (Set.range β))
    (hP : D12Complex.BiholomorphicPair (returnStrip J) (returnComponent c U r d v) P Q)
    (htranslate : ∀ t : T,
      EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r (returnComponent c U r d v) t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip J)) :
    ∃ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
      (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r (returnComponent c U r d v) ∧
      (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r (returnComponent c U r d v) ∧
      signedOfNat U p = (basis 0 : SignedTime U) ∧
      signedOfNat U q = (basis 1 : SignedTime U) ∧
      0 < β (basis 0) ∧ β (basis 1) < 0 ∧
      Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) := by
  have hgap (u : T) (hu : 0 < (u : SignedTime U)) :
      ∃ δ > 0, ∀ t : T, t ≠ 0 → |(t : SignedTime U)| ≤ u → δ ≤ |β t| := by
    obtain ⟨δ, hδ, hg⟩ := bounded_time_translation_gap h hT hP htranslate hu
    exact ⟨δ, hδ, displacement_gap_of_positive_gap β hg⟩
  obtain ⟨u, hu, hbounded⟩ := exists_bounding_time hβ hnd hgap
  have hPos (t : T) (ht : 0 < (t : SignedTime U)) :
      PositiveReturnLimit c U r (returnComponent c U r d v) t (returnAutomorphism c U r _ t) :=
    positive_return_of_pos (hT ▸ t.property) ht
  obtain ⟨s, hsu, hs, _, _⟩ := hPos u hu
  obtain ⟨τ, hτ⟩ := return_time_coordinate hs hsu hbounded
  obtain ⟨δ, hδ, hg⟩ := hgap u hu
  let F := τ.prod β
  let L := F.range.toIntSubmodule
  have hF : Function.Injective F := fun x y hxy => hβ (congrArg Prod.snd hxy)
  let e : T ≃ₗ[ℤ] L := LinearEquiv.ofInjective F.toIntLinearMap hF
  let : DiscreteTopology L := by
    apply @discrete_of_norm_gap (ℝ × ℝ) _ F.range (min 1 δ) (lt_min zero_lt_one hδ)
    rintro ⟨_, ⟨t, rfl⟩⟩ ht
    by_contra! hnorm
    have ht' : t ≠ 0 := fun hzero => ht (Subtype.ext (hzero ▸ F.map_zero))
    rw [Prod.norm_def, max_lt_iff] at hnorm
    have htBound := time_bound_of_ratio_lt_one hs (hτ t)
      (hnorm.1.trans_le (min_le_left _ _))
    exact (not_lt_of_ge (hg t ht' (htBound.trans_eq hsu)))
      (hnorm.2.trans_le (min_le_right _ _))
  let : IsZLattice ℝ L := time_graph_spans τ β hnd
  obtain ⟨b, hp₁, hq₁, hp₂, hq₂⟩ := latticeRayBasis L (by
    rintro ⟨_, ⟨t, rfl⟩⟩ ⟨_, ⟨t', rfl⟩⟩ h
    exact Subtype.ext (congrArg F (hβ h)))
  let basis := b.map e.symm
  have hb (i : Fin 2) : F (basis i) = (b i).val := by
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  have hpτ : 0 < τ (basis 0) := by rwa [← hb 0] at hp₁
  have hqτ : 0 < τ (basis 1) := by rwa [← hb 1] at hq₁
  have hp₀ := hPos (basis 0) (positive_time_of_ratio hs (hτ _) hpτ)
  have hq₀ := hPos (basis 1) (positive_time_of_ratio hs (hτ _) hqτ)
  obtain ⟨p, hp, hpp, hpeff, hpconv⟩ := hp₀
  obtain ⟨q, hq, hqp, hqeff, hqconv⟩ := hq₀
  refine ⟨basis, p, q, ⟨_, ⟨p, hp, hpp, hpeff, hpconv⟩⟩,
    ⟨_, ⟨q, hq, hqp, hqeff, hqconv⟩⟩, hp, hq, ?_, ?_, ?_⟩
  · rwa [← hb 0] at hp₂
  · rwa [← hb 1] at hq₂
  · have hrep (t : T) (k : ℕ → ℕ) (hk : signedOfNat U k = (t : SignedTime U)) :
        (timeRatio (signedOfNat U k) (signedOfNat U s)).Tendsto (𝓝 (τ t)) :=
      Eq.mpr (congrArg (fun i => (timeRatio i (signedOfNat U s)).Tendsto (𝓝 (τ t))) hk) (hτ t)
    exact times_comparable_of_ratios hs hpτ hqτ (hrep _ p hp) (hrep _ q hq)

/-- Proposition 20.5 from rotation exclusion, chart overlap and the return-group charts. -/
theorem limiting_automorphisms_parabolic_conditional
    (excludeRotations : Specs.YeChenExp.L202.exclusion_of_rotations_type)
    (chartOverlap : Specs.YeChenExp.L203.return_chart_overlap_type)
    (groupCharts : Specs.YeChenExp.LGroupCharts.return_group_charts_type) :
    limiting_automorphisms_parabolic_type := by
  classical
  intro c μ U r d v h A G I S hnonelliptic
  have hno : ¬ ∃ P Q, LRotationEntry.RotationChart c U r A P Q := by
    rcases hnonelliptic with hno | ⟨x, w, k, hE, hw, hlim, hmin⟩
    · exact hno
    · exact @excludeRotations c μ U r d v x w k h hE hw hlim hmin
  obtain ⟨T, hT, e, he, hrot | ⟨S₀, P, Q, β, hS₀, hP, hβ, hnd, htranslate⟩⟩ :=
    groupCharts h
  · exact (hno hrot).elim
  obtain ⟨J, hJ, hstrip⟩ : ∃ J : Set ℝ,
      (J = Ioo 0 Real.pi ∨ J = Ioi 0) ∧ returnStrip J = S₀ := by
    rcases hS₀ with hfinite | hhalf
    · exact ⟨Ioo 0 Real.pi, Or.inl rfl, hfinite.symm⟩
    · exact ⟨Ioi 0, Or.inr rfl, hhalf.symm⟩
  have hPair : D12Complex.BiholomorphicPair (returnStrip J) A P Q := by
    rw [hstrip]
    exact hP
  have hTrans (t : T) : EqOn
      (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r A t) ∘ P)
      (fun z => z + (β t : ℂ) * Complex.I) (returnStrip J) := by
    rw [hstrip]
    exact htranslate t
  obtain ⟨basis, p, q, hp, hq, hpRep, hqRep, hap, hbq, hcomparable⟩ :=
    comparable_forward_return_basis h hT hβ hnd hPair hTrans
  have hData := chartOverlap h T hT J P Q β hJ hPair hβ hnd hTrans basis p q
    hp hq hpRep hqRep hap hbq hcomparable
  let a := β (basis 0)
  let b := -β (basis 1)
  let chart := fun n z => (r n : ℂ) * P z
  let Φ := fun (V W : ℕ → Set ℂ) n =>
    annulusPhi (Exp.f c) (chart n) (V n) (W n) (p n) (q n) a b
  have hAnnulus {x σ V W}
      (hx : x ∈ J)
      (hAnn : IsSectionAnnulus U (Φ V W) chart (Exp.f c) p q a b J x σ) :
      (∀ M : ℝ, ∃ y ∈ J, M < σ * y) ∧ (J = Ioi 0 → σ = 1) := by
    have hResult := @inward_annulus_kernel c U r d p q J P a b x σ v V W
      h.1.1.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 ⟨Q, hPair⟩ hData hx hAnn
    exact hResult.2.2
  have hhalf : J = Ioi 0 := by
    rcases hJ with hfinite | hhalf
    · have hx : Real.pi / 2 ∈ J := by
        rw [hfinite]
        constructor <;> linarith [Real.pi_pos]
      obtain ⟨V, W, σ, hAnn⟩ := section_annulus_exists hData hx
      obtain ⟨y, hy, hlt⟩ := (hAnnulus hx hAnn).1 Real.pi
      rw [hfinite] at hy
      rcases hAnn.1 with hσ | hσ
      · rw [hσ, one_mul] at hlt
        exact False.elim (hy.2.not_gt hlt)
      · rw [hσ, neg_one_mul] at hlt
        linarith [hy.1, Real.pi_pos]
    · exact hhalf
  have heq : J = I := hhalf
  rw [heq] at hPair hTrans hData hAnnulus
  refine ⟨T, e, P, Q, β, hT, he, hPair, hβ, hnd, hTrans, ?_, ?_⟩
  · intro H hH
    let t : T := Multiplicative.toAdd (e.symm H)
    have hHt : e (Multiplicative.ofAdd t) = H := e.apply_symm_apply H
    refine ⟨β t, ?_, ?_⟩
    · intro ht
      have ht' : t = 0 := hβ (ht.trans β.map_zero.symm)
      apply hH
      rw [← hHt, ht']
      exact e.map_one
    · rw [← hHt, he t]
      exact hTrans t
  · refine ⟨basis, p, q, hp, hq, hpRep, hqRep, hData, ?_, ?_⟩
    · intro x hx
      obtain ⟨V, W, σ, hAnn⟩ := section_annulus_exists hData hx
      have hσ := (hAnnulus hx hAnn).2 rfl
      exact ⟨V, W, hσ ▸ hAnn⟩
    · intro x hx V W σ hAnn
      exact (hAnnulus hx hAnn).2 rfl

end YeChenExp

theorem _root_.«YeChenExp».«limiting_automorphisms_parabolic» : _root_.«Specs».«YeChenExp».«L205».«limiting_automorphisms_parabolic_type» :=
  @_root_.«YeChenExp».«limiting_automorphisms_parabolic_conditional» (@_root_.«YeChenExp».«exclusion_of_rotations») (@_root_.«YeChenExp».«return_chart_overlap») (@_root_.«YeChenExp».«return_group_charts»)
