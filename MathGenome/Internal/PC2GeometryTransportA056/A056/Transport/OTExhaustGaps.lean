import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTExhaustGaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTProfile
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyConnected
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace A056.Transport.Gaps
open Specs.A056.Transport Specs.A056.Transport.Gaps
open Specs.A056.Transport.SineModel Specs.A056.Transport.Profile

theorem same (K N : ℝ) (E : Set ℝ) (ε : ℝ) :
    neighborhood K N E ε = neighborhood K N (closure E) ε := by
  ext x
  simp only [neighborhood, mem_ofPred_eq, ← Metric.mem_thickening_iff, Metric.thickening_closure]

theorem closureResult : Specs.A056.Transport.Gaps.closureResult := by
  intro K N _ _ E _ hE
  refine ⟨fun ε _ => same K N E ε, fun h => top_unique ?_⟩
  have hn : m K N (closure E) - m K N E ≠ 0 := (tsub_pos_of_lt h).ne'
  have ht := ENNReal.Tendsto.div
    (tendsto_const_nhds (x := m K N (closure E) - m K N E)) (Or.inl hn)
    (ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))) (Or.inl ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_zero, ENNReal.div_zero hn] at ht
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  apply ENNReal.div_le_div_right
  apply tsub_le_tsub_right
  rw [same]
  exact measure_mono fun x hx => ⟨closure_minimal hE isClosed_Icc hx, x, hx, by simpa⟩

variable {L : ℝ} {C G : Set ℝ}

theorem gap_sub (hg : G ∈ gaps L C) : G ⊆ Icc 0 L \ C := by
  obtain ⟨x, _, rfl⟩ := hg
  exact connectedComponentIn_subset _ _

theorem gap_conn (hg : G ∈ gaps L C) : IsConnected G := by
  obtain ⟨x, hx, rfl⟩ := hg
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem gap_open (hc : IsClosed C) (hg : G ∈ gaps L C) :
    ∃ U : Set ℝ, IsOpen U ∧ G = Icc 0 L ∩ U := by
  obtain ⟨x, hx, rfl⟩ := hg
  refine ⟨connectedComponentIn Cᶜ x, hc.isOpen_compl.connectedComponentIn, Subset.antisymm
    (subset_inter ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (connectedComponentIn_mono _ (sdiff_subset_compl _ _))) ?_⟩
  exact (ordConnected_Icc.inter isPreconnected_connectedComponentIn.ordConnected).isPreconnected.subset_connectedComponentIn
    ⟨hx.1, mem_connectedComponentIn hx.2⟩ fun y hy =>
      ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩

theorem gap_disj (L : ℝ) (C : Set ℝ) : (gaps L C).PairwiseDisjoint id := by
  rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
  exact disjoint_left.mpr fun z hz hz' =>
    h ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

theorem gap_union (L : ℝ) (C : Set ℝ) : ⋃₀ gaps L C = Icc 0 L \ C := by
  exact Subset.antisymm (sUnion_subset fun _ => gap_sub) fun x hx =>
    mem_sUnion.mpr ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

theorem gap_interior (hl : 0 < L) (hc : IsClosed C) (hg : G ∈ gaps L C) :
    (interior G).Nonempty := by
  obtain ⟨x,hx⟩ := (gap_conn hg).nonempty
  obtain ⟨U,ho,rfl⟩ := gap_open hc hg
  have h : x ∈ closure (U ∩ Ioo 0 L) := ho.inter_closure
    ⟨hx.2, by rw [closure_Ioo hl.ne]; exact hx.1⟩
  exact (closure_nonempty_iff.mp ⟨_,h⟩).mono
    (interior_maximal (fun y hy => ⟨Ioo_subset_Icc_self hy.2, hy.1⟩) (ho.inter isOpen_Ioo))

private theorem join {A B : Set ℝ} (ha : intervals A) (hb : intervals B)
    (hd : Disjoint A B) : intervals (A ∪ B) := by
  obtain ⟨T,ft,dt,rfl,ht⟩ := ha
  obtain ⟨U,fu,du,rfl,hu⟩ := hb
  refine ⟨T ∪ U, ft.union fu, ?_, sUnion_union _ _, ?_⟩
  · rintro X (hx|hx) Y (hy|hy) h
    · exact dt hx hy h
    · exact hd.mono (subset_sUnion_of_mem hx) (subset_sUnion_of_mem hy)
    · exact hd.symm.mono (subset_sUnion_of_mem hx) (subset_sUnion_of_mem hy)
    · exact du hx hy h
  · rintro X (hx|hx)
    · exact ht X hx
    · exact hu X hx

theorem finitePieces (hc : IsClosed C) (S : Finset (Set ℝ)) (hs : ↑S ⊆ gaps L C)
    (A : Set ℝ) (ha : A ⊆ Icc 0 L) (hk : IsCompact A) (ho : OrdConnected A) :
    intervals (A \ ⋃ G ∈ S, G) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
    rcases A.eq_empty_or_nonempty with rfl|hn
    · exact ⟨∅, finite_empty, by simp, by simp, by simp⟩
    refine ⟨{A}, finite_singleton _, by simp, by simp, ?_⟩
    rintro _ (rfl : _ = A)
    have hb := bddBelow_Icc.mono ha
    have hu := bddAbove_Icc.mono ha
    have hi := hk.isClosed.csInf_mem hn hb
    have hj := hk.isClosed.csSup_mem hn hu
    exact ⟨_, _, le_csSup hu hi, Subset.antisymm (subset_Icc_csInf_csSup hb hu) (ho.out hi hj)⟩
  | @insert G S _ ih =>
    have hg := hs (Finset.mem_insert_self G S)
    have hs' : ↑S ⊆ gaps L C := fun _ h => hs (Finset.mem_insert_of_mem h)
    obtain ⟨x,hx⟩ := (gap_conn hg).nonempty
    have og := (gap_conn hg).isPreconnected.ordConnected
    have kc : IsCompact (A \ G) := by
      obtain ⟨U,hu,he⟩ := gap_open hc hg
      rw [he, show A \ (Icc 0 L ∩ U) = A \ U by grind]
      exact hk.inter_right hu.isClosed_compl
    have left : OrdConnected ((A \ G) ∩ Iic x) := by
      constructor
      intro a h b k y hy
      exact ⟨⟨ho.out h.1.1 k.1.1 hy, fun m => k.1.2 (og.out m hx ⟨hy.2,k.2⟩)⟩,
        hy.2.trans k.2⟩
    have right : OrdConnected ((A \ G) ∩ Ici x) := by
      constructor
      intro a h b k y hy
      exact ⟨⟨ho.out h.1.1 k.1.1 hy, fun m => h.1.2 (og.out hx m ⟨h.2,hy.1⟩)⟩,
        le_trans h.2 hy.1⟩
    have t := join (ih hs' _ (fun _ h => ha h.1.1) (kc.inter_right isClosed_Iic) left)
      (ih hs' _ (fun _ h => ha h.1.1) (kc.inter_right isClosed_Ici) right)
    rw [Finset.set_biUnion_insert]
    convert t (by
      apply disjoint_left.mpr
      intro y h k
      exact h.1.1.2 ((le_antisymm (show y ≤ x from h.1.2) k.1.2).symm ▸ hx)) using 1
    ext y
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ici]
    grind

private theorem enumerate {α : Type} {D : Set α} (hd : D.Countable) :
    ∃ S : ℕ → Finset α, S 0 = ∅ ∧ Monotone S ∧
      (∀ k, (S k).card ≤ k ∧ ((S k).card = k ∨ ↑(S k) = D)) ∧
      (⋃ k, (S k : Set α)) = D := by
  classical
  rcases D.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ => ∅, rfl, monotone_const, by simp, by simp⟩
  obtain ⟨f,hf⟩ := hd.exists_eq_range hn
  have hf' (n : ℕ) : f n ∈ D := hf.symm ▸ mem_range_self n
  have step (n : ℕ) (T : Finset α) : ∃ U : Finset α,
      T ⊆ U ∧ f n ∈ U ∧ (↑T ⊆ D → ↑U ⊆ D) ∧
      (((↑T ⊆ D → ↑T = D) ∧ U = T) ∨ (↑T ≠ D ∧ U.card = T.card + 1)) := by
    by_cases h : ↑T = D
    · exact ⟨T, le_rfl, show f n ∈ (T : Set α) by rw [h]; exact hf' n,
        id, Or.inl ⟨fun _ => h,rfl⟩⟩
    by_cases h' : f n ∈ T
    · by_cases sub : ↑T ⊆ D
      · obtain ⟨x,hx,ht⟩ := not_subset.mp (show ¬ D ⊆ ↑T from fun e => h (Subset.antisymm sub e))
        exact ⟨insert x T, Finset.subset_insert _ _, Finset.mem_insert_of_mem h',
          fun _ => by simpa using insert_subset hx sub, Or.inr ⟨h,Finset.card_insert_of_notMem ht⟩⟩
      · exact ⟨T, le_rfl,h',id,Or.inl ⟨fun e => (sub e).elim,rfl⟩⟩
    exact ⟨insert (f n) T, Finset.subset_insert _ _, Finset.mem_insert_self _ _,
      fun e => by simpa using insert_subset (hf' n) e, Or.inr ⟨h,Finset.card_insert_of_notMem h'⟩⟩
  choose g hg using step
  let S : ℕ → Finset α := Nat.rec (motive := fun _ => Finset α) ∅ g
  have hs (n : ℕ) : {x | x ∈ S n} ⊆ D := by
    induction n with
    | zero => simp [S]
    | succ n ih => exact (hg n (S n)).2.2.1 ih
  refine ⟨S,rfl,monotone_nat_of_le_succ (fun n => (hg n (S n)).1), ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change (g n (S n)).card ≤ _ ∧ _
      rcases (hg n (S n)).2.2.2 with ⟨he,ht⟩|⟨he,ht⟩
      · rw [show S (n+1) = S n from ht, ht]
        exact ⟨ih.1.trans (Nat.le_succ _), Or.inr (he (hs n))⟩
      · exact ⟨ht.le.trans (Nat.succ_le_succ ih.1), Or.inl (ht.trans (congrArg Nat.succ (ih.2.resolve_right he)))⟩
  · refine Subset.antisymm (iUnion_subset hs) ?_
    intro x hx
    obtain ⟨n,rfl⟩ := (show x ∈ range f from hf ▸ hx)
    exact mem_iUnion.mpr ⟨n+1,(hg n (S n)).2.1⟩

private theorem gap_nhds (hc : IsClosed C) (hg : G ∈ gaps L C)
    {z : ℝ} (hz : z ∈ closure G) (hn : z ∉ C) :
    ∃ U : Set ℝ, IsOpen U ∧ z ∈ U ∧ Icc 0 L ∩ U ⊆ G := by
  have hi := closure_minimal ((gap_sub hg).trans sdiff_subset) isClosed_Icc hz
  let H := connectedComponentIn (Icc 0 L \ C) z
  have hh : H ∈ gaps L C := ⟨z,⟨hi,hn⟩,rfl⟩
  obtain ⟨U,ho,he⟩ := gap_open hc hh
  have hu : z ∈ U := (show z ∈ Icc 0 L ∩ U by
    rw [← he]; exact mem_connectedComponentIn ⟨hi,hn⟩).2
  obtain ⟨x,hx,hg'⟩ := mem_closure_iff.mp hz U ho hu
  have eq : H = G := by
    by_contra h
    exact disjoint_left.mp (gap_disj L C hh hg h)
      (show x ∈ H by rw [he]; exact ⟨(gap_sub hg hg').1,hx⟩) hg'
  exact ⟨U,ho,hu,he.symm.le.trans eq.le⟩

private theorem gap_ends (hl : 0 < L) (hc : IsClosed C) (hg : G ∈ gaps L C) :
    sInf G < sSup G ∧ (sInf G ∈ C ∨ sInf G = 0) ∧ (sSup G ∈ C ∨ sSup G = L) := by
  have hsub := (gap_sub hg).trans sdiff_subset
  have hb := bddBelow_Icc.mono hsub
  have ha := bddAbove_Icc.mono hsub
  have hi := csInf_mem_closure (gap_conn hg).nonempty hb
  have hj := csSup_mem_closure (gap_conn hg).nonempty ha
  have hc' := closure_minimal hsub isClosed_Icc
  refine ⟨?_, or_iff_not_imp_left.mpr fun hn => ?_,or_iff_not_imp_left.mpr fun hn => ?_⟩
  · obtain ⟨x,hx⟩ := gap_interior hl hc hg
    obtain ⟨y,hy,hxy⟩ := mem_closure_iff.mp
      (show x ∈ closure (Ioi x) by simp) _ isOpen_interior hx
    exact (csInf_le hb (interior_subset hx)).trans_lt
      (lt_of_lt_of_le hxy (le_csSup ha (interior_subset hy)))
  · obtain ⟨U,ho,hu,hs⟩ := gap_nhds hc hg hi hn
    by_contra h
    obtain ⟨y,⟨hy,hy'⟩,hyx⟩ := mem_closure_iff.mp
      (show sInf G ∈ closure (Iio (sInf G)) by simp) _ (ho.inter isOpen_Ioi)
      ⟨hu,lt_of_le_of_ne (hc' hi).1 (Ne.symm h)⟩
    exact (not_lt_of_ge (csInf_le hb (hs ⟨⟨le_of_lt hy',le_trans (le_of_lt hyx) (hc' hi).2⟩,hy⟩))) hyx
  · obtain ⟨U,ho,hu,hs⟩ := gap_nhds hc hg hj hn
    by_contra h
    obtain ⟨y,⟨hy,hy'⟩,hyx⟩ := mem_closure_iff.mp
      (show sSup G ∈ closure (Ioi (sSup G)) by simp) _ (ho.inter isOpen_Iio)
      ⟨hu,lt_of_le_of_ne (hc' hj).2 h⟩
    exact (not_lt_of_ge (le_csSup ha (hs ⟨⟨le_trans (hc' hj).1 (le_of_lt hyx),le_of_lt hy'⟩,hy⟩))) hyx

variable {K N : ℝ}

theorem continuous_weight (K : ℝ) (hN : 1 < N) : Continuous (w K N) := by
  have hcont : Continuous (h K N) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact (hcont.rpow_const (p := N - 1) fun _ => Or.inr (sub_nonneg.mpr hN.le)).div_const _

private theorem strip (hN : 1 < N) {δ : ℝ} (hd : 0 < δ)
    (C : Set ℝ) (z : ℝ) (hz : z ∈ C ∨ w K N z = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : Set ℝ, MeasurableSet T →
      T ⊆ Icc 0 (length K N) → (∀ x ∈ T, dist x z < ε) →
      volume T = ENNReal.ofReal ε →
      ENNReal.ofReal (w K N z - δ) * ENNReal.ofReal ε ≤
        m K N (T ∩ neighborhood K N C ε) := by
  rcases hz with hz|hz
  · obtain ⟨r,hr,hw⟩ := (Metric.continuousAt_iff (a := z)).mp
      (continuous_weight K hN).continuousAt δ hd
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with ε he
    intro T hm ht hx hv
    rw [inter_eq_self_of_subset_left (show T ⊆ neighborhood K N C ε from
      fun x h => ⟨ht h,z,hz,hx x h⟩)]
    change _ ≤ ((volume.restrict (Icc 0 (length K N))).withDensity
      (fun x => ENNReal.ofReal (w K N x))) T
    rw [withDensity_apply _ hm]
    have hh : (volume.restrict (Icc 0 (length K N))) T = ENNReal.ofReal ε := by
      rw [Measure.restrict_apply hm, inter_eq_self_of_subset_left ht, hv]
    rw [← hh, ← setLIntegral_const]
    apply setLIntegral_mono' hm
    intro x h
    apply ENNReal.ofReal_le_ofReal
    have hx' := hw ((hx x h).trans he)
    rw [Real.dist_eq,abs_lt] at hx'
    linarith
  · exact Eventually.of_forall fun ε T _ _ _ _ => by
      rw [hz, ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
      exact bot_le

private theorem oneGap (hK : 0 < K) (hN : 1 < N) {δ : ℝ} (hd : 0 < δ)
    (hc : IsClosed C) (hg : G ∈ gaps (length K N) C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (ENNReal.ofReal (w K N (sInf G) - δ) + ENNReal.ofReal (w K N (sSup G) - δ)) *
        ENNReal.ofReal ε ≤ m K N (G ∩ neighborhood K N C ε) := by
  have hm := A056.Transport.SineModel.model K N hK hN
  obtain ⟨h0,hL⟩ := hm.2.2.2.2.2.2.2
  obtain ⟨hlt,ha,hb⟩ := gap_ends hm.1 hc hg
  have hs := (gap_sub hg).trans sdiff_subset
  have hi := (gap_conn hg).Ioo_csInf_csSup_subset (bddBelow_Icc.mono hs) (bddAbove_Icc.mono hs)
  let a := sInf G
  let b := sSup G
  have he : 0 < (b-a)/2 := half_pos (sub_pos.mpr hlt)
  filter_upwards [strip (K := K) hN hd C a (Or.imp_right (fun (e : sInf G = 0) => by rw [show a = 0 from e]; exact h0) ha),
    strip (K := K) hN hd C b (Or.imp_right (fun (e : sSup G = length K N) => by rw [show b = length K N from e]; exact hL) hb),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)]
    with ε h₁ h₂ (he' : ε < (b-a)/2)
  have hleft : Ioo a (a+ε) ⊆ G := fun x hx =>
    hi ⟨hx.1,hx.2.trans (show a+ε < b by linarith)⟩
  have hright : Ioo (b-ε) b ⊆ G := fun x hx =>
    hi ⟨lt_trans (show a < b-ε by linarith) hx.1,hx.2⟩
  have l := h₁ _ measurableSet_Ioo (hleft.trans hs) (by
    intro x hx
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2]) (by rw [Real.volume_Ioo,add_sub_cancel_left])
  have r := h₂ _ measurableSet_Ioo (hright.trans hs) (by
    intro x hx
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [hx.1]) (by rw [Real.volume_Ioo,sub_sub_cancel])
  have dis : Disjoint (Ioo a (a+ε)) (Ioo (b-ε) b) :=
    disjoint_left.mpr fun x hx hy => by linarith [hx.2,hy.1]
  have hn : MeasurableSet (neighborhood K N C ε) := by
    rw [show neighborhood K N C ε = Icc 0 (length K N) ∩ Metric.thickening ε C by
      ext; simp [neighborhood, Metric.mem_thickening_iff]]
    exact measurableSet_Icc.inter Metric.isOpen_thickening.measurableSet
  rw [add_mul]
  refine (add_le_add l r).trans ?_
  rw [← measure_union (dis.mono inter_subset_left inter_subset_left) (measurableSet_Ioo.inter hn)]
  exact measure_mono (union_subset (inter_subset_inter hleft Subset.rfl)
    (inter_subset_inter hright Subset.rfl))

private theorem boundary (hK : 0 < K) (hN : 1 < N) {E : Set ℝ}
    (hE : E ⊆ Icc 0 (length K N)) (hm : m K N (closure E) = m K N E)
    (S : Finset (Set ℝ)) (hs : ↑S ⊆ gaps (length K N) (closure E)) :
    (∑ G ∈ S, (ENNReal.ofReal (w K N (sInf G)) + ENNReal.ofReal (w K N (sSup G)))) ≤
        content K N E := by
  have : IsProbabilityMeasure (m K N) :=
    (A056.Transport.SineModel.model K N hK hN).2.2.2.2.2.2.1
  let v (G : Set ℝ) (δ : ℝ) :=
    ENNReal.ofReal (w K N (sInf G) - δ) + ENNReal.ofReal (w K N (sSup G) - δ)
  have ht (z : ℝ) : Tendsto (fun δ => ENNReal.ofReal (w K N z - δ))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (w K N z))) := by
    apply ENNReal.tendsto_ofReal
    simpa using (tendsto_const_nhds (x := w K N z)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  refine le_of_tendsto (tendsto_finsetSum (f := v) S
    (fun G _ => (ht (sInf G)).add (ht (sSup G)))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ G ∈ S,
      v G δ * ENNReal.ofReal ε ≤ m K N (G ∩ neighborhood K N (closure E) ε) :=
    (Finset.eventually_all S).mpr fun G h => oneGap hK hN hd isClosed_closure (hs h)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hev,self_mem_nhdsWithin] with ε hε (hp : 0 < ε)
  rw [same, ← hm]
  let A := neighborhood K N (closure E) ε
  have hn : MeasurableSet A := by
    rw [show A = Icc 0 (length K N) ∩ Metric.thickening ε (closure E) by
      ext; simp only [A,neighborhood, mem_ofPred_eq, mem_inter_iff, Metric.mem_thickening_iff]]
    exact measurableSet_Icc.inter Metric.isOpen_thickening.measurableSet
  have hsub : closure E ⊆ A := fun x hx =>
    ⟨closure_minimal hE isClosed_Icc hx,x,hx,by simpa⟩
  rw [← measure_sdiff hsub isClosed_closure.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hp).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum hε).trans ?_
  have d : (S : Set (Set ℝ)).PairwiseDisjoint (fun G => G ∩ A) := by
    intro G hg H hh h
    exact (gap_disj _ _ (hs hg) (hs hh) h).mono inter_subset_left inter_subset_left
  have meas (G : Set ℝ) (hg : G ∈ S) : MeasurableSet (G ∩ A) := by
    obtain ⟨U,ho,he⟩ := gap_open isClosed_closure (hs hg)
    rw [he]
    exact (measurableSet_Icc.inter ho.measurableSet).inter hn
  rw [← measure_biUnion_finset d meas]
  exact measure_mono (iUnion₂_subset fun G hg x hx => ⟨hx.2,(gap_sub (hs hg) hx.1).2⟩)

theorem exhaustion : Specs.A056.Transport.Gaps.exhaustion := by
  intro K N hK hN E _ hE C L D _ hm
  have hl : 0 < L := (A056.Transport.SineModel.model K N hK hN).1
  have hc : IsClosed C := isClosed_closure
  have hd : D.Countable := (gap_disj L C).countable_of_nonempty_interior
    fun G hg => gap_interior hl hc hg
  refine ⟨hd,gap_disj L C,gap_union L C,fun G hg =>
    ⟨(gap_conn hg).isPreconnected.ordConnected,gap_open hc hg⟩,?_,fun S hs =>
    ⟨finitePieces hc S hs _ Subset.rfl isCompact_Icc ordConnected_Icc,
     boundary hK hN hE hm S hs⟩⟩
  obtain ⟨S,hz,hm',hcard,hu⟩ := enumerate hd
  refine ⟨S,hz,hm',hcard,hu,?_,?_⟩
  · intro i j hij x hx
    exact ⟨hx.1, fun h => hx.2 (iUnion₂_mono' (fun G hg =>
      ⟨G,hm' hij hg,Subset.rfl⟩) h)⟩
  · have he : ⋃₀ D = Icc 0 L \ C := gap_union L C
    rw [← hu] at he
    have hi : C ⊆ Icc 0 L := closure_minimal hE isClosed_Icc
    ext x
    constructor
    · intro hx
      by_contra hn
      obtain ⟨G,hg,hxg⟩ := mem_sUnion.mp (he.symm.subset ⟨(mem_iInter.mp hx 0).1,hn⟩)
      obtain ⟨k,hk⟩ := mem_iUnion.mp hg
      exact (mem_iInter.mp hx k).2 (mem_iUnion₂.mpr ⟨G,hk,hxg⟩)
    · intro hx
      refine mem_iInter.mpr fun k => ⟨hi hx,fun h => ?_⟩
      obtain ⟨G,hg,hxg⟩ := mem_iUnion₂.mp h
      exact (he.subset (mem_sUnion.mpr ⟨G,mem_iUnion.mpr ⟨k,hg⟩,hxg⟩)).2 hx
end A056.Transport.Gaps
