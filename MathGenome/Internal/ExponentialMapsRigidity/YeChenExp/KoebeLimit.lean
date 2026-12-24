import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Metrizable.ContinuousMap

open Set Filter Metric D12Complex
open scoped Topology

namespace YeChenExp

open private freeFilter_neBot from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
open private holomorphic_iteratedDeriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

private theorem univalent_restrict {V W : Set ℂ} {f : ℂ → ℂ}
    (hf : UnivalentOn V f) (hW : IsOpen W) (hWV : W ⊆ V) : UnivalentOn W f :=
  ⟨⟨hW, fun z hz => hf.1.2 z (hWV hz)⟩, hf.2.mono hWV⟩

/-- Bounds on a set, relative to the value and derivative at the moving mark. -/
private def Controlled {ι : Type*} (l : Filter ι) (f : ι → ℂ → ℂ) (a : ι → ℂ) (K : Set ℂ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in l, ∀ z ∈ K,
    ‖f n z - f n (a n)‖ ≤ C * ‖deriv (f n) (a n)‖ ∧
    c * ‖deriv (f n) (a n)‖ ≤ ‖deriv (f n) z‖ ∧
    ‖deriv (f n) z‖ ≤ C * ‖deriv (f n) (a n)‖

private theorem controlled_subdisk {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℂ} {a b : ι → ℂ}
    {x : ℂ} {r c C : ℝ} (hr : 0 < r) (hc : 0 < c) (hC : 0 < C)
    (hf : ∀ᶠ n in l, UnivalentOn (ball x r) (f n))
    (hb : ∀ᶠ n in l, b n ∈ closedBall x (r / 2) ∧
      ‖f n (b n) - f n (a n)‖ ≤ C * ‖deriv (f n) (a n)‖ ∧
      c * ‖deriv (f n) (a n)‖ ≤ ‖deriv (f n) (b n)‖ ∧
      ‖deriv (f n) (b n)‖ ≤ C * ‖deriv (f n) (a n)‖) :
    Controlled l f a (ball x (r / 2)) := by
  obtain ⟨m, M, hm, hM, htwo⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨m * c, max (M * C) (M * C * r + C), mul_pos hm hc,
    lt_of_lt_of_le (mul_pos hM hC) (le_max_left _ _), ?_⟩
  filter_upwards [hf, hb] with n hn hbn z hz
  have hrad : 1 / 2 * r = r / 2 := by ring
  have hpair := htwo (f n) x r hr hn (b n) (hrad ▸ hbn.1)
    z (hrad ▸ ball_subset_closedBall hz)
  have hl := mul_le_mul_of_nonneg_left hbn.2.2.1 hm.le
  have hu := mul_le_mul_of_nonneg_left hbn.2.2.2 hM.le
  have hu' : ‖deriv (f n) z‖ ≤ (M * C) * ‖deriv (f n) (a n)‖ := by
    rw [mul_assoc]
    exact hpair.1.2.trans hu
  have hsec : ‖f n z - f n (b n)‖ ≤ M * ‖deriv (f n) (b n)‖ * r := by
    by_cases he : b n = z
    · rw [he, sub_self, norm_zero]
      positivity
    have hd : ‖z - b n‖ ≤ r := by
      rw [← dist_eq_norm]
      have h₁ := mem_closedBall.mp hbn.1
      have h₂ := mem_ball.mp hz
      have h₃ := dist_triangle_right z (b n) x
      linarith
    have hp := (hpair.2 he).2
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  refine ⟨?_, ?_, hu'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · calc
      ‖f n z - f n (a n)‖ ≤ ‖f n z - f n (b n)‖ + ‖f n (b n) - f n (a n)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f n z) (f n (b n)) (f n (a n))
      _ ≤ (M * C * r + C) * ‖deriv (f n) (a n)‖ := by
        calc
          _ ≤ (M * (C * ‖deriv (f n) (a n)‖)) * r + C * ‖deriv (f n) (a n)‖ :=
            add_le_add (hsec.trans (mul_le_mul_of_nonneg_right hu hr.le)) hbn.2.1
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [mul_assoc]
    exact hl.trans hpair.1.1

private theorem controlled_on_compact {ι : Type*} (l : Filter ι)
    (O : ι → Set ℂ) (V : Set ℂ) (f : ι → ℂ → ℂ) (a : ι → ℂ) (x : ℂ)
    (hV : IsDomain V) (hx : x ∈ V) (ha : Tendsto a l (𝓝 x))
    (hf : ∀ᶠ n in l, UnivalentOn (O n) (f n))
    (hO : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ O n) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ V → Controlled l f a K := by
  have hball (z : ℂ) (hz : z ∈ V) :
      ∃ r > 0, closedBall z r ⊆ V ∧ ∀ᶠ n in l, UnivalentOn (ball z r) (f n) := by
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hV.2.1.mem_nhds hz)
    have hk := (closedBall_subset_ball (half_lt_self hs)).trans hsub
    refine ⟨s / 2, half_pos hs, hk, ?_⟩
    filter_upwards [hf, hO _ (isCompact_closedBall z (s / 2)) hk] with n hn hkn
    exact univalent_restrict hn isOpen_ball (ball_subset_closedBall.trans hkn)
  let G := {z : ℂ | ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ Controlled l f a W}
  have hgopen : IsOpen G := isOpen_iff_mem_nhds.mpr fun _ ⟨W, hW, hz, hctrl⟩ =>
    mem_of_superset (hW.mem_nhds hz) fun _ hy => ⟨W, hW, hy, hctrl⟩
  have hgx : x ∈ G := by
    obtain ⟨r, hr, _, hfr⟩ := hball x hx
    refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
    apply controlled_subdisk (b := a) hr zero_lt_one zero_lt_one hfr
    filter_upwards [ha.eventually (closedBall_mem_nhds x (half_pos hr))] with n hn
    exact ⟨hn, by simp, by simp, by simp⟩
  have hcl : closure G ∩ V ⊆ G := by
    intro z hz
    obtain ⟨r, hr, _, hfr⟩ := hball z hz.2
    obtain ⟨y, hy, hyg⟩ := mem_closure_iff_nhds.mp hz.1
      (ball z (r / 2)) (ball_mem_nhds z (half_pos hr))
    obtain ⟨W, _, hyW, c, C, hc, hC, hW⟩ := hyg
    refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (half_pos hr), ?_⟩
    apply controlled_subdisk (b := fun _ => y) hr hc hC hfr
    exact hW.mono fun _ hn => ⟨ball_subset_closedBall hy, hn y hyW⟩
  have hvg := hV.2.2.subset_of_closure_inter_subset hgopen ⟨x, hx, hgx⟩ hcl
  intro K hK hKV
  refine hK.induction_on (p := Controlled l f a) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall (by simp)⟩
  · rintro S T hST ⟨c, C, hc, hC, hT⟩
    exact ⟨c, C, hc, hC, hT.mono fun _ hn z hz => hn z (hST hz)⟩
  · rintro S T ⟨c, C, hc, hC, hS⟩ ⟨d, D, hd, hD, hT⟩
    refine ⟨min c d, max C D, lt_min hc hd, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    filter_upwards [hS, hT] with n hnS hnT z hz
    rcases hz with hz | hz
    · exact ⟨(hnS z hz).1.trans (by gcongr; exact le_max_left _ _),
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hnS z hz).2.1,
        (hnS z hz).2.2.trans (by gcongr; exact le_max_left _ _)⟩
    · exact ⟨(hnT z hz).1.trans (by gcongr; exact le_max_right _ _),
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans (hnT z hz).2.1,
        (hnT z hz).2.2.trans (by gcongr; exact le_max_right _ _)⟩
  · intro z hz
    obtain ⟨W, hW, hzW, hctrl⟩ := hvg (hKV hz)
    exact ⟨W, nhdsWithin_le_nhds (hW.mem_nhds hzW), hctrl⟩

theorem koebe_compact_bounds : Specs.YeChenExp.KoebeLimit.koebe_compact_bounds_type := by
  intro l O V f a x hV hx ha hf hO
  exact controlled_on_compact l O V f a x hV hx ha hf hO

theorem koebe_uniform_normalized_bounds {V K : Set ℂ} {x : ℂ} (hV : IsDomain V)
    (hx : x ∈ V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ f : ℂ → ℂ, UnivalentOn V f → f x = 0 → deriv f x = 1 → ∀ z ∈ K,
        ‖f z‖ ≤ C ∧ c ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ C := by
  let F := {f : ℂ → ℂ | UnivalentOn V f ∧ f x = 0 ∧ deriv f x = 1}
  obtain ⟨c, C, hc, hC, hb⟩ := controlled_on_compact (⊤ : Filter F) (fun _ => V) V
    Subtype.val (fun _ => x) x hV hx tendsto_const_nhds
    (Eventually.of_forall fun f => f.2.1)
    (fun _ _ h => Eventually.of_forall fun _ => h) K hK hKV
  refine ⟨c, C, hc, hC, fun f hfu hf0 hf1 z hz => ?_⟩
  simpa only [hf0, hf1, sub_zero, norm_one, mul_one] using
    eventually_top.mp hb ⟨f, hfu, hf0, hf1⟩ z hz

private theorem tendsto_at_moving_point {l : Filter ℕ} {K : Set ℂ}
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℕ → ℂ} {x : ℂ}
    (h : TendstoUniformlyOn f g l K) (hK : K ∈ 𝓝 x)
    (ha : Tendsto a l (𝓝 x)) (hg : ContinuousAt g x) :
    Tendsto (fun n => f n (a n)) l (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha.eventually hK, Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp (hg.tendsto.comp ha) _ (half_pos hε)] with n hn hfn hgn
  have hdist := dist_triangle_left (f n (a n)) (g x) (g (a n))
  have hfn' := hfn (a n) hn
  change dist (g (a n)) (g x) < ε / 2 at hgn
  linarith

theorem koebe_marked_ultralimit : Specs.YeChenExp.KoebeLimit.koebe_marked_ultralimit_type := by
  intro U O V f a x B A hV hx ha hB hA hA0 hf hO
  let := freeFilter_neBot U
  have hhol : ∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n) := hf.mono fun _ hn => hn.1.1
  obtain ⟨M, hM⟩ := hB.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := hA.isBounded.subset_closedBall 0
  have hb (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in freeFilter U, K ⊆ O n ∧ ∀ z ∈ K, ‖f n z‖ ≤ M := by
    obtain ⟨c, C, _, hC, hbound⟩ := koebe_compact_bounds (freeFilter U) O V f a x
      hV hx ha (hf.mono fun _ hn => hn.1) hO K hK hKV
    refine ⟨C * max N 0 + max M 0 + 1, by positivity, ?_⟩
    filter_upwards [hf, hO K hK hKV, hbound] with n hn hkn hbn
    have hval : ‖f n (a n)‖ ≤ M := by simpa using hM hn.2.1
    have hder : ‖deriv (f n) (a n)‖ ≤ N := by simpa using hN hn.2.2
    refine ⟨hkn, fun z hz => ?_⟩
    calc
      ‖f n z‖ ≤ ‖f n z - f n (a n)‖ + ‖f n (a n)‖ := norm_le_norm_sub_add _ _
      _ ≤ C * max N 0 + max M 0 :=
        add_le_add ((hbn z hz).1.trans
          (mul_le_mul_of_nonneg_left (hder.trans (le_max_left _ _)) hC.le))
          (hval.trans (le_max_left _ _))
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded U O V f hV hhol
    (fun K hK hKV => (hb K hK hKV).imp fun _ h => h.2)
  have hninf : ¬ EqOn G (fun _ => sphereInfty) V := by
    intro h
    obtain ⟨M, hM, hbound⟩ := hb {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have hp : 0 < 1 / Real.sqrt (1 + M ^ 2) := by positivity
    obtain ⟨n, hn, hc⟩ := (hbound.and
      ((hG {x} isCompact_singleton (singleton_subset_iff.mpr hx)).2 _ hp)).exists
    have hcx := hc x (mem_singleton x)
    change Chordal.chordal (G x) (sphereFinite (f n x)) < _ at hcx
    rw [h hx, (Chordal.chordal_infty.2 (f n x)).2] at hcx
    have hden : Real.sqrt (1 + ‖f n x‖ ^ 2) ≤ Real.sqrt (1 + M ^ 2) := by
      apply Real.sqrt_le_sqrt
      gcongr
      exact hn.2 x (mem_singleton x)
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hden)) hcx
  obtain ⟨_, hg⟩ := (finite_spherical_ultralimit U O V f G hV hhol hG).resolve_right hninf
  let g := scalarFinitePart G
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.2.1.mem_nhds hx)
  let K := closedBall x (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV : K ⊆ V := (closedBall_subset_ball (half_lt_self hr)).trans hrV
  have hKx : K ∈ 𝓝 x := closedBall_mem_nhds _ (half_pos hr)
  have h0 := tendsto_at_moving_point (hg.2.2 hK hKV).2 hKx ha (hg.1.2 x hx).continuousAt
  have hgd : ContinuousAt (deriv g) x := by
    simpa only [iteratedDeriv_one] using
      ((holomorphic_iteratedDeriv hg.1 1).2 x hx).continuousAt
  have hunif : TendstoUniformlyOn (fun n => deriv (f n)) (deriv g) (freeFilter U) K := by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_compactConvergesOn (freeFilter U) O V f g hg 1 hK hKV).2
  have h1 := tendsto_at_moving_point hunif hKx ha hgd
  have hg0 : g x ∈ B := hB.isClosed.mem_of_tendsto h0 (hf.mono fun _ hn => hn.2.1)
  have hg1 : deriv g x ∈ A := hA.isClosed.mem_of_tendsto h1 (hf.mono fun _ hn => hn.2.2)
  have hinj : InjOn g V := by
    apply (injective_or_constant_ultralimit U O V f g hV hg ?_).resolve_right
    · rintro ⟨c, hc⟩
      have heq : g =ᶠ[𝓝 x] fun _ => c :=
        (show ∀ᶠ z in 𝓝 x, z ∈ V from hV.2.1.mem_nhds hx).mono fun _ hz => hc hz
      have hz := heq.deriv_eq
      simp at hz
      exact hA0 (hz ▸ hg1)
    · intro L hL hLV
      filter_upwards [hf, hO L hL hLV] with n hn hLn
      exact hn.1.2.mono hLn
  exact ⟨g, ⟨hg.1, hinj⟩, hg0, hg1, hg⟩

theorem koebe_normalized_ultralimit :
    Specs.YeChenExp.KoebeLimit.koebe_normalized_ultralimit_type := by
  intro U O V f a x hV hx ha hf hO
  simpa only [mem_singleton_iff] using
    koebe_marked_ultralimit U O V f a x {0} {1} hV hx ha isCompact_singleton
      isCompact_singleton (by simp)
      (hf.mono fun _ hn => ⟨hn.1, mem_singleton_iff.mpr hn.2.1, mem_singleton_iff.mpr hn.2.2⟩) hO

private theorem subsequence_of_holomorphic_ultralimit {U : FreeUltrafilter}
    {O : ℕ → Set ℂ} {V : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hg : HolomorphicConvergesOn (freeFilter U) O V f g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HolomorphicConvergesOn atTop (O ∘ φ) V (f ∘ φ) g := by
  let := hg.1.1.locallyCompactSpace
  let E := CompactExhaustion.choice V
  let K (k : ℕ) : Set ℂ := Subtype.val '' E k
  have hK (k : ℕ) : IsCompact (K k) ∧ K k ⊆ V :=
    ⟨(E.isCompact k).image continuous_subtype_val, fun _ ⟨z, _, hz⟩ => hz ▸ z.2⟩
  have hmono : Monotone K := fun _ _ h => image_mono (E.subset h)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let A (k : ℕ) : Set ℕ :=
    {n | HolomorphicOn (O n) (f n) ∧ K k ⊆ O n ∧ ∀ z ∈ K k, dist (g z) (f n z) < ε k}
  have hA (k : ℕ) (hk : 0 < k) : A k ∈ freeFilter U :=
    hg.2.1.and ((hg.2.2 (hK k).1 (hK k).2).1.and
      (Metric.tendstoUniformlyOn_iff.mp (hg.2.2 (hK k).1 (hK k).2).2 _ (by positivity)))
  obtain ⟨φ, hφ, hmem⟩ := subsequence_mem_eventually U A hA
  refine ⟨φ, hφ, hg.1,
    (hmem 1 Nat.one_pos).mono (fun _ hn => hn.1), ?_⟩
  intro L hL hLV
  have himage : (Subtype.val : V → ℂ) '' (Subtype.val ⁻¹' L) = L := by
    rw [Subtype.image_preimage_val, inter_eq_right.mpr hLV]
  have hc : IsCompact ((Subtype.val : V → ℂ) ⁻¹' L) :=
    Subtype.isCompact_iff.mpr (himage.symm ▸ hL)
  obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact hc
  have hLK : L ⊆ K k := himage ▸ image_mono hk
  refine ⟨(hmem (k + 1) (Nat.succ_pos k)).mono
    (fun _ hn => (hLK.trans (hmono (Nat.le_succ k))).trans hn.2.1), ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hj⟩ := eventually_atTop.mp (he.eventually_lt_const hδ)
  let m := max (k + 1) j
  filter_upwards [hmem m (Nat.succ_pos k |>.trans_le (le_max_left _ _))] with n hn z hz
  exact (hn.2.2 z (hmono (le_trans (Nat.le_succ k) (le_max_left _ _)) (hLK hz))).trans
    (hj m (le_max_right _ _))

theorem koebe_normalized_subsequence :
    Specs.YeChenExp.KoebeLimit.koebe_normalized_subsequence_type := by
  intro O V f a x hV hx ha hf hO
  obtain ⟨U⟩ := freeUltrafilter_nonempty
  obtain ⟨g, hgu, hg0, hg1, hg⟩ :=
    koebe_normalized_ultralimit U O V f a x hV hx (ha.mono_left U.2) (U.2 hf)
      fun K hK hKV => U.2 (hO K hK hKV)
  obtain ⟨φ, hφ, hconv⟩ := subsequence_of_holomorphic_ultralimit hg
  exact ⟨φ, g, hφ, hgu, hg0, hg1, hconv⟩

theorem koebe_marked_family_compact :
    Specs.YeChenExp.KoebeLimit.koebe_marked_family_compact_type := by
  classical
  intro V x B A hV hx hB hA hA0
  let := hV.2.1.locallyCompactSpace
  apply IsSeqCompact.isCompact
  intro u hu
  choose f hfu hfinj hf0 hf1 using hu
  obtain ⟨U⟩ := freeUltrafilter_nonempty
  obtain ⟨g, hgu, hg0, hg1, hg⟩ :=
    koebe_marked_ultralimit U (fun _ => V) V f (fun _ => x) x B A hV hx tendsto_const_nhds
      hB hA hA0 (Eventually.of_forall fun n => ⟨hfinj n, hf0 n, hf1 n⟩)
      (fun _ _ hKV => Eventually.of_forall fun _ => hKV)
  obtain ⟨φ, hφ, hgφ⟩ := subsequence_of_holomorphic_ultralimit hg
  let v : ContinuousMap V ℂ :=
    ⟨fun z => g z, continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => (hgu.1.2 z hz).continuousAt.continuousWithinAt)⟩
  refine ⟨v, ⟨g, fun _ => rfl, hgu, hg0, hg1⟩, φ, hφ, ?_⟩
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro L hL
  have hLV : Subtype.val '' L ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hconv := (hgφ.2.2 (hL.image continuous_subtype_val) hLV).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with n hn z hz
  change dist (g z) (u (φ n) z) < ε
  simpa only [Function.comp_apply, ← hfu (φ n) z] using
    hn (z : ℂ) (mem_image_of_mem Subtype.val hz)

/-- On compact test sets the compact-open topology is the topology of
uniform convergence, so this also gives the precompact restrictions. -/
theorem koebe_marked_family_restrictions_compact {V K : Set ℂ} {x : ℂ} {B A : Set ℂ}
    (hKV : K ⊆ V) (hV : IsDomain V) (hx : x ∈ V) (hB : IsCompact B)
    (hA : IsCompact A) (hA0 : (0 : ℂ) ∉ A) :
    IsCompact ((fun u : ContinuousMap V ℂ =>
      u.comp (⟨Set.inclusion hKV, continuous_inclusion hKV⟩ : ContinuousMap K V)) ''
      {u : ContinuousMap V ℂ | ∃ g : ℂ → ℂ,
        (∀ z : V, g z = u z) ∧ UnivalentOn V g ∧ g x ∈ B ∧ deriv g x ∈ A}) :=
  (koebe_marked_family_compact V x B A hV hx hB hA hA0).image
    (ContinuousMap.continuous_precomp _)

theorem koebe_normalized_family_compact {V : Set ℂ} {x : ℂ}
    (hV : IsDomain V) (hx : x ∈ V) :
    IsCompact {u : ContinuousMap V ℂ | ∃ g : ℂ → ℂ,
      (∀ z : V, g z = u z) ∧ UnivalentOn V g ∧ g x = 0 ∧ deriv g x = 1} := by
  simpa only [mem_singleton_iff] using koebe_marked_family_compact V x {0} {1}
    hV hx isCompact_singleton isCompact_singleton (by simp)

theorem entire_univalent_affine : Specs.YeChenExp.KoebeLimit.entire_univalent_affine_type := by
  intro g hg
  have hdomain : IsDomain (univ : Set ℂ) := ⟨univ_nonempty, isOpen_univ, isPreconnected_univ⟩
  have hd : deriv g 0 ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      _ _ hdomain hg.1 hg.2 _ (mem_univ _)
  obtain ⟨C, hC, hquot⟩ := koebe_halfDiskQuotients
  refine ⟨g 0, deriv g 0, hd, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have heq : ((g z - g 0) / z) / deriv g 0 = 1 := by
    by_contra hne
    have ht : 0 < ‖((g z - g 0) / z) / deriv g 0 - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let R := 2 * ‖z‖ + C * ‖z‖ / ‖((g z - g 0) / z) / deriv g 0 - 1‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hzR : z ∈ closedBall (0 : ℂ) (R / 2) := by
      rw [mem_closedBall, dist_zero_right]
      dsimp [R]
      have : 0 ≤ C * ‖z‖ / ‖((g z - g 0) / z) / deriv g 0 - 1‖ := by positivity
      linarith
    have hb := (hquot g 0 R hR (univalent_restrict hg isOpen_ball (subset_univ _))
      0 (mem_closedBall_self (half_pos hR).le) z hzR).2 (Ne.symm hz)
    simp only [sub_zero] at hb
    have hb' : ‖((g z - g 0) / z) / deriv g 0 - 1‖ * R ≤ C * ‖z‖ := by
      apply (le_div_iff₀ hR).mp
      simpa [mul_div_assoc] using hb
    have ht' := (div_mul_cancel₀ (C * ‖z‖) ht.ne')
    have hh : ‖((g z - g 0) / z) / deriv g 0 - 1‖ * (2 * ‖z‖ + 1) > 0 := by positivity
    dsimp [R] at hb'
    rw [mul_add, mul_add, mul_comm _ (C * ‖z‖ / _), ht'] at hb'
    nlinarith
  have hleft := (div_eq_iff hd).mp heq
  rw [one_mul] at hleft
  have hr := (div_eq_iff hz).mp hleft
  exact sub_eq_iff_eq_add.mp hr |>.trans (add_comm _ _)

theorem koebe_normalized_entire_ultralimit (U : FreeUltrafilter) (O : ℕ → Set ℂ)
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (x : ℂ) (ha : Tendsto a (freeFilter U) (𝓝 x))
    (hf : ∀ᶠ n in freeFilter U, UnivalentOn (O n) (f n) ∧
      f n (a n) = 0 ∧ deriv (f n) (a n) = 1)
    (hO : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in freeFilter U, K ⊆ O n) :
    HolomorphicConvergesOn (freeFilter U) O univ f (fun z => z - x) := by
  obtain ⟨g, hgu, hg0, hg1, hconv⟩ :=
    koebe_normalized_ultralimit U O univ f a x
      ⟨univ_nonempty, isOpen_univ, isPreconnected_univ⟩ (mem_univ _) ha hf
      (fun K hK _ => hO K hK)
  obtain ⟨b, d, _, he⟩ := entire_univalent_affine g hgu
  have hd : deriv g x = d := by
    rw [show g = (fun z => b + d * z) from funext he]
    exact ((hasDerivAt_id x).const_mul d |>.const_add b).deriv.trans (mul_one d)
  have hd1 : d = 1 := hd.symm.trans hg1
  have hb : b = -x := by
    have := (he x).symm.trans hg0
    rw [hd1, one_mul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hge : g = fun z => z - x := funext fun z => by
    rw [he z, hb, hd1, one_mul, sub_eq_add_neg, add_comm]
  exact hge ▸ hconv

end YeChenExp
