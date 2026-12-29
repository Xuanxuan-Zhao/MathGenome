import Mathlib.Topology.Metrizable.ContinuousMap
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ConstrainedPaths
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PathCompactness
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace FourVolumes.EQ02.ConstrainedPaths
universe u
open private Approx commonLimit from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {F : E → Set E} {L : ℝ≥0}

private theorem appendStep {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h)
    {x : ℝ → E} (hk : MapsTo x (Icc 0 b) K) (hl : LipschitzOnWith L x (Icc 0 b))
    (ha : Approx K F (Icc 0 b) x (h * L))
    {v : E} (hv : v ∈ F (x b)) (hn : ‖v‖ ≤ L)
    (hs : ∀ r : ℝ, 0 ≤ r → r ≤ h → x b + r • v ∈ K) :
    ∃ y, MapsTo y (Icc 0 (b+h)) K ∧ LipschitzOnWith L y (Icc 0 (b+h)) ∧
      Approx K F (Icc 0 (b+h)) y (h * L) ∧ EqOn y x (Icc 0 b) := by
  let z := fun t : ℝ => x b + (t-b) • v
  let y := fun t => if t ≤ b then x t else z t
  have left : ∀ t, t ≤ b → y t = x t := fun t ht => ite_eq_left ht
  have right : ∀ t, b ≤ t → y t = z t := by
    intro t ht
    rcases ht.eq_or_lt with rfl|h'
    · simp [y,z]
    · exact ite_eq_right h'.not_ge
  have dl : ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → dist (y s) (y t) ≤ L * (t-s) := by
    intro s t h₁ h₂ h₃
    rw [left s (h₂.trans h₃), left t h₃]
    simpa only [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h₂)] using
      hl.dist_le_mul s ⟨h₁,h₂.trans h₃⟩ t ⟨h₁.trans h₂,h₃⟩
  have dr : ∀ s t, b ≤ s → s ≤ t → dist (y s) (y t) ≤ L * (t-s) := by
    intro s t h₁ h₂
    rw [right s h₁, right t (h₁.trans h₂), dist_comm, dist_eq_norm]
    simp only [z, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h₂)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr h₂)
  refine ⟨y, ?_, ?_, ?_, fun t ht => left t ht.2⟩
  · intro t ht
    rcases le_total t b with h'|h'
    · rw [left t h']
      exact hk ⟨ht.1,h'⟩
    rw [right t h']
    exact hs _ (sub_nonneg.mpr h') (by linarith [ht.2])
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs' t ht
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s]
      exact this t ht s hs' (le_of_not_ge hst)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    by_cases h' : t ≤ b
    · exact dl s t hs'.1 hst h'
    rcases le_total b s with h''|h''
    · exact dr s t h'' hst
    apply (dist_triangle _ (y b) _).trans
    exact (add_le_add (dl s b hs'.1 h'' le_rfl) (dr b t le_rfl (le_of_not_ge h'))).trans
      (by rw [← mul_add, sub_add_sub_cancel' ])
  · unfold Approx at *
    rw [← Icc_union_Icc_eq_Icc hb (le_add_of_nonneg_right hh.le), ae_restrict_union_iff]
    constructor
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at ha ⊢
      filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht hm
      obtain ⟨w, hw, hw'⟩ := ht
      exact ⟨w, hw.congr_of_eventuallyEq (by
        filter_upwards [gt_mem_nhds hm.2] with r hr using left r (le_of_lt hr)),
        by rwa [left t hm.2.le]⟩
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine ⟨v, ?_, x b, hk ⟨hb,le_rfl⟩, ?_, v, hv, by simp [mul_nonneg hh.le]⟩
      · have hd : HasDerivAt z v t := by
          simpa [z] using (((hasDerivAt_id' t).sub_const b).smul_const v).const_add (x b)
        apply hd.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds ht.1] with r hr using right r (le_of_lt hr)
      · have h' := dr b t le_rfl ht.1.le
        rw [left b le_rfl] at h'
        rw [mul_comm h]
        exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) L.coe_nonneg)

variable [FiniteDimensional ℝ E]

private theorem approxExtension (hc : CompactValuesOn K F)
    (step : ∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ L ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → x + h • v ∈ K)
    {a : ℝ} (ha : 0 ≤ a) {x : ℝ → E} (hx : InclusionPath K F (Icc 0 a) x)
    {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (T : ℝ) :
    ∃ y : C(ℝ,E), (∀ t, y t ∈ K) ∧ LipschitzWith L y ∧
      Approx K F (Icc 0 T) y (h * L) ∧ EqOn y x (Icc 0 a) := by
  have claim : ∀ n : ℕ, ∃ y : ℝ → E,
      MapsTo y (Icc 0 (a+n*h)) K ∧ LipschitzOnWith L y (Icc 0 (a+n*h)) ∧
      Approx K F (Icc 0 (a+n*h)) y (h * L) ∧ EqOn y x (Icc 0 a) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      refine ⟨x,hx.2.2.1,PathCompactness.lipschitz_of_speed hx ?_,?_,fun _ _ => rfl⟩
      · filter_upwards [ae_restrict_mem measurableSet_Icc,hx.2.2.2.2] with t ht hd
        obtain ⟨v,hv,hd⟩ := hd
        rw [hd.deriv]
        exact (step _ (hx.2.2.1 ht) v hv).1
      · unfold Approx
        filter_upwards [ae_restrict_mem measurableSet_Icc,hx.2.2.2.2] with t ht hd
        obtain ⟨v,hv,hd⟩ := hd
        have he := mul_nonneg hh.le L.coe_nonneg
        exact ⟨v,hd,x t,hx.2.2.1 ht,by simpa using he,v,hv,by simpa using he⟩
    | succ n ih =>
      obtain ⟨y,hk,hl,he,hy⟩ := ih
      have hab : a ≤ a + n*h := le_add_of_nonneg_right (by positivity)
      have hb := ha.trans hab
      obtain ⟨v,hv⟩ := (hc _ (hk ⟨hb,le_rfl⟩)).1
      obtain ⟨hn,hs⟩ := step _ (hk ⟨hb,le_rfl⟩) v hv
      obtain ⟨z,hz,hl',he',hy'⟩ := appendStep hb hh hk hl he hv hn
        (fun r hr hr' => hs r hr (hr'.trans h1))
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ⟨z,hz,hl',he',(hy'.mono (Icc_subset_Icc le_rfl hab)).trans hy⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T / h)
  obtain ⟨y,hk,hl,he,hy⟩ := claim n
  let b := a + n*h
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hT : T ≤ b := ((div_lt_iff₀ hh).mp hn).le.trans (le_add_of_nonneg_left ha)
  let c := fun t : ℝ => max 0 (min t b)
  have cm : ∀ t, c t ∈ Icc 0 b := fun t =>
    ⟨le_max_left _ _,max_le (ha.trans hab) (min_le_right _ _)⟩
  have ce : ∀ t ∈ Icc 0 b, c t = t := fun t ht => by
    simp only [c,min_eq_left ht.2,max_eq_right ht.1]
  have cl : LipschitzWith 1 c := (LipschitzWith.id.min_const b).const_max 0
  have yl : LipschitzWith L (y ∘ c) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact (hl.dist_le_mul _ (cm s) _ (cm t)).trans
      (mul_le_mul_of_nonneg_left (by simpa using cl.dist_le_mul s t) L.coe_nonneg)
  refine ⟨⟨_,yl.continuous⟩,fun t => hk (cm t),yl,?_,fun t ht => ?_⟩
  · unfold Approx at *
    apply ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hT)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at he ⊢
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hm
    obtain ⟨v,hv,hv'⟩ := ht
    have eq : y ∘ c =ᶠ[𝓝 t] y := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with r hr
      exact congrArg y (ce r (Ioo_subset_Icc_self hr))
    exact ⟨v,hv.congr_of_eventuallyEq eq,by simpa only [ContinuousMap.coe_mk, eq.eq_of_nhds] using hv'⟩
  · exact (congrArg y (ce t ⟨ht.1,ht.2.trans hab⟩)).trans (hy ht)

private theorem ascoli (hK : IsCompact K) (y : ℕ → C(ℝ,E))
    (hk : ∀ n t, y n t ∈ K) (hl : ∀ n, LipschitzWith L (y n)) :
    ∃ z : C(ℝ,E), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 z) := by
  have : T2Space (UniformOnFun ℝ E {s | IsCompact s}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun t =>
      mem_sUnion_of_mem (mem_singleton t) isCompact_singleton)
  have compact : IsCompact (closure (range y)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun p : C(ℝ,E) => ⇑p) (𝔖 := {s | IsCompact s})
      (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
    · intro B _
      apply Equicontinuous.equicontinuousOn
      refine Metric.equicontinuous_of_continuity_modulus (fun d => (L : ℝ) * d) ?_ _ ?_
      · simpa using (tendsto_const_nhds (x := (L : ℝ))).mul
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      · rintro t r ⟨_,n,rfl⟩
        exact (hl n).dist_le_mul t r
    · intro B _ t _
      refine ⟨K,hK,?_⟩
      rintro _ ⟨n,rfl⟩
      exact hk n t
  obtain ⟨z,_,φ,hm,ht⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨z,φ,hm,ht⟩

private theorem cofinalTimes {I : Set ℝ} (h : I.Nonempty) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ I) ∧ ∀ t ∈ I, ∀ᶠ n in atTop, t ≤ a n := by
  by_cases hb : BddAbove I
  · by_cases hs : sSup I ∈ I
    · exact ⟨fun _ => sSup I,fun _ => hs,fun _ ht => Eventually.of_forall fun _ =>
        le_csSup hb ht⟩
    obtain ⟨a,_,ha,hm⟩ := exists_seq_tendsto_sSup h hb
    refine ⟨a,hm,fun t ht => ?_⟩
    exact ha.eventually (le_mem_nhds (lt_of_le_of_ne (le_csSup hb ht) (by
      rintro rfl
      contradiction)))
  rw [not_bddAbove_iff] at hb
  choose a ha hgt using fun n : ℕ => hb n
  refine ⟨a,ha,fun t _ => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  exact hn.trans (hgt n).le

theorem extendPath (hK : IsCompact K) (hc : CompactValuesOn K F)
    (hv : ConvexValuesOn K F) (hu : InclusionUSCOn K F)
    (step : ∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ L ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → x + h • v ∈ K)
    (I : Set ℝ) (hi : 0 ∈ I) (hi' : I ⊆ Ici 0) (x : ℝ → E) (hx : InclusionPath K F I x) :
    ∃ y, InclusionPath K F (Ici 0) y ∧ EqOn y x I := by
  obtain ⟨a,ha,ht⟩ := cofinalTimes hx.2.1
  have ha0 : ∀ n, 0 ≤ a n := fun n => hi' (ha n)
  have hp : ∀ n, InclusionPath K F (Icc 0 (a n)) x := by
    intro n
    have sub := hx.1.out hi (ha n)
    exact ⟨inferInstance,nonempty_Icc.mpr (ha0 n),fun _ ht => hx.2.2.1 (sub ht),
      fun s t h => hx.2.2.2.1 s t (h.trans sub),
      ae_restrict_of_ae_restrict_of_subset sub hx.2.2.2.2⟩
  let h := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ n, h n ≤ 1 := fun n => div_le_one_of_le₀ (by simp) (by positivity)
  choose y hk hl he hy using fun n =>
    approxExtension hc step (ha0 n) (hp n) (show 0 < h n by unfold h; positivity) (h1 n) n
  obtain ⟨z,φ,hm,hz⟩ := ascoli hK y hk hl
  have pt : ∀ t, Tendsto (fun n => y (φ n) t) atTop (𝓝 (z t)) :=
    fun t => (continuous_eval_const t).continuousAt.tendsto.comp hz
  have zk : ∀ t, z t ∈ K := fun t =>
    hK.isClosed.mem_of_tendsto (pt t) (Eventually.of_forall fun n => hk (φ n) t)
  have sol : ∀ N : ℕ, InclusionPath K F (Icc 0 N) z := by
    intro N
    let ψ := fun n : ℕ => φ (n+N)
    have hψ : Tendsto ψ atTop atTop :=
      hm.tendsto_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)
    have hz' : Tendsto (y ∘ ψ) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)
    have unif := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hz'
      (Icc (0 : ℝ) N) isCompact_Icc
    have err : Tendsto (fun n => h (ψ n) * (L : ℝ)) atTop (𝓝 0) := by
      simpa using (hlim.comp hψ).mul_const (L : ℝ)
    have ap : ∀ n, Approx K F (Icc 0 N) (y (ψ n)) (h (ψ n) * L) := by
      intro n
      have hn : N ≤ ψ n := (Nat.le_add_left N n).trans (hm.id_le _)
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc le_rfl (Nat.cast_le.mpr hn)) (he (ψ n))
    exact (commonLimit hc hv hu (Nat.cast_nonneg N) err ap
      (fun n => (hl (ψ n)).lipschitzOnWith) unif (fun t _ => zk t)).1
  refine ⟨z,⟨inferInstance,nonempty_Ici,fun t _ => zk t,?_,?_⟩,?_⟩
  · intro s t hst
    obtain ⟨N,hN⟩ := exists_nat_ge (max s t)
    exact (sol N).2.2.2.1 _ _ fun r hr => ⟨hst hr,hr.2.trans hN⟩
  · have sub : Ici (0 : ℝ) ⊆ ⋃ n : ℕ, Icc (0 : ℝ) n := by
      intro t ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
    apply ae_restrict_of_ae_restrict_of_subset sub
    exact (ae_restrict_iUnion_iff _ _).mpr fun n => (sol n).2.2.2.2
  · intro t ht'
    apply tendsto_nhds_unique (pt t)
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.tendsto_atTop.eventually (ht t ht')] with n hn
    exact (hy _ ⟨hi' ht',hn⟩).symm

theorem constrainedPaths :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {G : E → Set E}, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ x ∈ K, G x ⊆ K ∧ (G x).Nonempty ∧ IsClosed (G x) ∧ Convex ℝ (G x)) →
    InclusionClosedGraphOn K G →
    let F := fun x => (fun g => g - x) '' G x
    CompactValuesOn K F ∧ ConvexValuesOn K F ∧ InclusionUSCOn K F ∧
    (∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ Metric.diam K ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → x + h • v ∈ K) ∧
    (∀ ξ ∈ K, ∃ x, InclusionPath K F (Ici 0) x ∧ x 0 = ξ) ∧
    (∀ I : Set ℝ, 0 ∈ I → I ⊆ Ici 0 → ∀ x, InclusionPath K F I x →
      ∃ y, InclusionPath K F (Ici 0) y ∧ EqOn y x I) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom K F T ξ)) ∧
      InclusionPathsUSCOn K F T) := by
  intro E _ _ _ K G _ hK hconv hg hgraph F
  let L : ℝ≥0 := ⟨Metric.diam K, Metric.diam_nonneg⟩
  have hc : CompactValuesOn K F := by
    intro x hx
    obtain ⟨hs,hne,hcl,_⟩ := hg x hx
    exact ⟨hne.image _, (hK.of_isClosed_subset hcl hs).image (continuous_id.sub continuous_const)⟩
  have hv : ConvexValuesOn K F := by
    intro x hx
    have eq : (fun g : E => g - x) = fun g => -x + g := by
      funext g
      rw [sub_eq_add_neg,add_comm]
    unfold F
    rw [eq]
    exact (hg x hx).2.2.2.translate _
  have step : ∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ L ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → x + h • v ∈ K := by
    rintro x hx _ ⟨g,hg',rfl⟩
    have hk := (hg x hx).1 hg'
    refine ⟨?_,fun h h₀ h₁ => hconv.add_smul_sub_mem hx hk ⟨h₀,h₁⟩⟩
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hK.isBounded hk hx
  have hu : InclusionUSCOn K F := by
    apply (D03_08.closingGraph hc).mpr
    constructor
    · let f : K × E → K × E := fun p => (p.1,p.2 + p.1.val)
      have hf : Continuous f := continuous_fst.prodMk
        (continuous_snd.add (continuous_subtype_val.comp continuous_fst))
      have eq : {p : K × E | p.2 ∈ F p.1} = f ⁻¹' {p : K × E | p.2 ∈ G p.1} := by
        ext p
        change (∃ g ∈ G p.1, g - p.1.val = p.2) ↔ p.2 + p.1.val ∈ G p.1
        simp only [sub_eq_iff_eq_add,exists_eq_right]
      unfold InclusionClosedGraphOn at *
      rw [eq]
      exact hgraph.preimage hf
    · intro x hx
      refine ⟨L,?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using fun v h => (step y hy v h).1
  have ex := extendPath hK hc hv hu step
  refine ⟨hc,hv,hu,step,?_,ex,?_⟩
  · intro ξ hξ
    obtain ⟨x,hx,he⟩ := ex {0} (mem_singleton _) (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl))
      (fun _ => ξ) (Inclusions.inclusionPath_singleton _ _ hξ)
    exact ⟨x,hx,he (mem_singleton _)⟩
  · intro T hT
    apply PathCompactness.pathCompactness hT hK.isClosed hc hv hu
    intro A _ _
    refine ⟨L,?_⟩
    intro x hx _
    filter_upwards [ae_restrict_mem measurableSet_Icc,hx.2.2.2.2] with t ht hd
    obtain ⟨v,hv',hd⟩ := hd
    rw [hd.deriv]
    exact (step _ (hx.2.2.1 ht) v hv').1

end FourVolumes.EQ02.ConstrainedPaths
