import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFiniteGaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTExhaustGaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_08

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace A056.Transport.Profile
open SineModel Gaps Specs.A056.Transport.Gaps

variable {K N : ℝ} (hK : 0 < K) (hN : 1 < N)
local notation "L" => SineModel.length K N
include hK hN

private theorem gapProfile {C G : Set ℝ} (hg : G ∈ gaps L C) :
    ENNReal.ofReal (J K N ((m K N).real G)) ≤
      ENNReal.ofReal (w K N (sInf G)) + ENNReal.ofReal (w K N (sSup G)) := by
  have : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  have : NullSingletonClass (m K N) := by
    unfold m Specs.A056.Transport.SineModel.m Specs.A056.Transport.Distortion.modelMeasure
    infer_instance
  have hs : G ⊆ Icc 0 L := (gap_sub hg).trans sdiff_subset
  have hb := bddBelow_Icc.mono hs
  have hu := bddAbove_Icc.mono hs
  have hn := (gap_conn hg).nonempty
  have hi := closure_minimal hs isClosed_Icc (csInf_mem_closure hn hb)
  have hj := closure_minimal hs isClosed_Icc (csSup_mem_closure hn hu)
  have he : (m K N).real G = (m K N).real (Icc (sInf G) (sSup G)) :=
    le_antisymm (measureReal_mono (subset_Icc_csInf_csSup hb hu))
      ((measureReal_congr Ioo_ae_eq_Icc).symm.trans_le
        (measureReal_mono ((gap_conn hg).Ioo_csInf_csSup_subset hb hu)))
  rw [he]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  simpa using finiteGaps K N hK hN ({0} : Finset ℕ) (fun _ => sInf G) (fun _ => sSup G)
    (fun _ _ => ⟨hi.1,csInf_le_csSup hn hb hu,hj.2⟩) (by simp)

omit hK hN in
private theorem sum_bound {α : Type} (s : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

private theorem finiteUnion {C : Set ℝ} (hc : IsClosed C)
    (S : Finset (Set ℝ)) (hs : ↑S ⊆ gaps L C) :
    ENNReal.ofReal (J K N ((m K N).real (⋃ G ∈ S, G))) ≤
      ∑ G ∈ S, (ENNReal.ofReal (w K N (sInf G)) + ENNReal.ofReal (w K N (sSup G))) := by
  have : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  have hd : (S : Set (Set ℝ)).PairwiseDisjoint id := by
    intro G hg H hh h
    exact gap_disj _ _ (hs hg) (hs hh) h
  have hm (G : Set ℝ) (hg : G ∈ S) : MeasurableSet G := by
    obtain ⟨U,ho,rfl⟩ := gap_open hc (hs hg)
    exact measurableSet_Icc.inter ho.measurableSet
  have he : (m K N).real (⋃ G ∈ S, G) = ∑ G ∈ S, (m K N).real G :=
    measureReal_biUnion_finset (μ := m K N) hd hm
  have ht : (m K N).real (⋃ G ∈ S, G) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [he] at ht ⊢
  refine (ENNReal.ofReal_le_ofReal (J_sum K N hK hN S (m K N).real
    (fun _ _ => measureReal_nonneg) ht)).trans ((sum_bound S _).trans ?_)
  exact Finset.sum_le_sum fun G hg => gapProfile hK hN (hs hg)

theorem lowerBound (E : Set ℝ) (hm : MeasurableSet E) (he : E ⊆ Icc 0 L) :
    ENNReal.ofReal (J K N ((m K N).real E)) ≤ content K N E := by
  have : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simp [measureReal_def, (J_endpoints K N hK hN).1]
  rcases (measure_mono (μ := m K N) (subset_closure (s := E))).lt_or_eq with h|h
  · exact le_top.trans_eq ((Gaps.closureResult K N hK hN E hm he).2 h).symm
  obtain ⟨_,_,hu,_,⟨S,_,hs,_,hsu,_,_⟩,hb⟩ :=
    Gaps.exhaustion K N hK hN E hm he hne.closure h.symm
  change ⋃₀ gaps L (closure E) = Icc 0 L \ closure E at hu
  change (⋃ k, ↑(S k) : Set (Set ℝ)) = gaps L (closure E) at hsu
  let U (k : ℕ) := ⋃ G ∈ S k, G
  have hU : Monotone U := by
    intro i j hij
    exact iUnion₂_subset fun G hg => subset_iUnion₂_of_subset G (hs hij hg) Subset.rfl
  have hfull : (⋃ k, U k) = Icc 0 L \ closure E := by
    rw [← hu, ← hsu]
    ext x
    simp only [U, mem_iUnion, mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨k,G,hg,hx⟩
      exact ⟨G,⟨k,hg⟩,hx⟩
    · rintro ⟨G,⟨k,hg⟩,hx⟩
      exact ⟨k,G,hg,hx⟩
  have ht := tendsto_measure_iUnion_atTop (μ := m K N) hU
  rw [hfull] at ht
  have hr : Tendsto (fun k => (m K N).real (U k)) atTop
      (𝓝 ((m K N).real (Icc 0 L \ closure E))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  have hI : (m K N).real (Icc 0 L) = 1 := (F_ends hK hN).2
  have hC : (m K N).real (closure E) = (m K N).real E := congrArg ENNReal.toReal h.symm
  rw [measureReal_sdiff (closure_minimal he isClosed_Icc) isClosed_closure.measurableSet,
    hI,hC] at hr
  have hv (A : Set ℝ) : (m K N).real A ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hv' : 1 - (m K N).real E ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hv E).2,sub_le_self _ (hv E).1⟩
  have hj := ((J_regular hK hN).1 _ hv').tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun k => hv (U k)⟩)
  rw [(J_regular hK hN).2.1 _ (hv E)] at hj
  refine le_of_tendsto (ENNReal.tendsto_ofReal hj) (Eventually.of_forall fun k => ?_)
  have hsub : ↑(S k) ⊆ gaps L (closure E) := by
    rw [← hsu]
    exact fun G hg => mem_iUnion.mpr ⟨k,hg⟩
  exact (finiteUnion hK hN isClosed_closure (S k) hsub).trans (hb (S k) hsub).2

private theorem stripUpper {A : Set ℝ} (hm : MeasurableSet A) (ha : A ⊆ Icc 0 L)
    (z : ℝ) (cover : ∀ ε : ℝ, 0 < ε → ∃ T : Set ℝ, MeasurableSet T ∧
      neighborhood K N A ε \ A ⊆ T ∧ volume T = ENNReal.ofReal ε ∧
      ∀ x ∈ T, dist x z < ε) :
    content K N A ≤ ENNReal.ofReal (w K N z) := by
  have : IsProbabilityMeasure (m K N) := (model K N hK hN).2.2.2.2.2.2.1
  have ht : Tendsto (fun δ => ENNReal.ofReal (w K N z + δ))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (w K N z))) := by
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_const_nhds (x := w K N z)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  obtain ⟨r,hr,hw⟩ := (Metric.continuousAt_iff (a := z)).mp
    (Gaps.continuous_weight K hN).continuousAt δ hd
  unfold content Specs.A056.Transport.Profile.content
  refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with ε (hp : 0 < ε) he
  obtain ⟨T,hmT,hsub,hvol,hx⟩ := cover ε hp
  have hA : A ⊆ neighborhood K N A ε := fun x h => ⟨ha h,x,h,by simpa⟩
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr
  change m K N (neighborhood K N A ε) - m K N A ≤ _
  rw [← measure_sdiff hA hm.nullMeasurableSet (measure_ne_top _ _)]
  refine (measure_mono hsub).trans ?_
  change ((volume.restrict (Icc 0 L)).withDensity (fun x => ENNReal.ofReal (w K N x))) T ≤ _
  rw [withDensity_apply _ hmT]
  refine le_trans ?_ (mul_le_mul_right ((Measure.restrict_le_self (s := Icc 0 L)
    (μ := volume) T).trans_eq hvol) _)
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hmT
  intro x h
  apply ENNReal.ofReal_le_ofReal
  have ht' := hw ((hx x h).trans he)
  rw [Real.dist_eq, abs_lt] at ht'
  have hh : w K N x - w K N z < δ := ht'.2
  linarith

omit hK hN in
theorem endpointEquality : Specs.A056.Transport.Profile.endpointEquality := by
  intro K N hK hN v hv
  obtain ⟨_,_,_,hmap,_,hinv⟩ := F_bijection hK hN
  have hv' : 1-v ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
  let a := invF K N v
  let b := invF K N (1-v)
  have ha : a ∈ Icc 0 (length K N) := hmap hv
  have hb : b ∈ Icc 0 (length K N) := hmap hv'
  have hl : (m K N).real (Icc 0 a) = v := hinv hv
  have hr : (m K N).real (Icc b (length K N)) = v := by
    rw [mass_Icc K N hK hN _ _ hb.1 hb.2 le_rfl, (F_ends hK hN).2,
      show F K N b = 1-v from hinv hv', sub_sub_cancel]
  have sl : Icc 0 a ⊆ Icc 0 (length K N) := Icc_subset_Icc_right ha.2
  have sr : Icc b (length K N) ⊆ Icc 0 (length K N) := Icc_subset_Icc_left hb.1
  have ll := lowerBound hK hN _ measurableSet_Icc sl
  have lr := lowerBound hK hN _ measurableSet_Icc sr
  rw [hl] at ll
  rw [hr] at lr
  refine ⟨hl,le_antisymm ?_ ll,hr,le_antisymm ?_ lr⟩
  · apply stripUpper hK hN measurableSet_Icc sl a
    intro ε _
    refine ⟨Ioo a (a+ε),measurableSet_Ioo,?_,by rw [Real.volume_Ioo,add_sub_cancel_left],?_⟩
    · rintro x ⟨⟨hx,y,hy,hxy⟩,hn⟩
      rw [Real.dist_eq, abs_lt] at hxy
      exact ⟨lt_of_not_ge fun h => hn ⟨hx.1,h⟩, by linarith [hy.2]⟩
    · rintro x ⟨h1,h2⟩
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]
      linarith
  · change content K N (Icc b (length K N)) ≤ ENNReal.ofReal (J K N v)
    rw [← (J_regular hK hN).2.1 v hv]
    apply stripUpper hK hN measurableSet_Icc sr b
    intro ε _
    refine ⟨Ioo (b-ε) b,measurableSet_Ioo,?_,by rw [Real.volume_Ioo,sub_sub_cancel],?_⟩
    · rintro x ⟨⟨hx,y,hy,hxy⟩,hn⟩
      rw [Real.dist_eq, abs_lt] at hxy
      exact ⟨by linarith [hy.1],lt_of_not_ge fun h => hn ⟨h,hx.2⟩⟩
    · rintro x ⟨h1,h2⟩
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h2)]
      linarith

end A056.Transport.Profile
