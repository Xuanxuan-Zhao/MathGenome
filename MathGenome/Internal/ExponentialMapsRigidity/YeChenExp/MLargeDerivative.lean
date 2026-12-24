import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLargeDerivative
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MUni
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Mathlib.Topology.Metrizable.ContinuousMap

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MUni
open Filter Set Metric Function D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MLargeDerivative
open Specs.YeChenExp.MUni (return_univalence_type)

private theorem rescaled_entire_at (c : ℂ) (r : ℕ → ℝ) (j : ℕ → ℕ) (k : ℕ) :
    Differentiable ℂ (rescaledIterate c r j k) := by
  have hf : Differentiable ℂ (f c) := fun z => (hasDerivAt_f c z).differentiableAt
  have hrs : Differentiable ℂ (fun z : ℂ => (r k : ℂ) * z) := by fun_prop
  exact ((hf.iterate (j k)).comp hrs).div_const _

private theorem rescaled_return_estimates (huni : return_univalence_type)
    (c : ℂ) (μ : ℂ → ℂ) (hc : Specs.YeChenExp.MRegime.MRegime c μ) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : ℝ) (n j : ℕ → ℕ),
        IsScale U r → 0 < δ →
        (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
        (∀ᶠ k in freeFilter U, 1 ≤ j k ∧ j k ≤ n k) →
        ∀ᶠ k in freeFilter U,
          UnivalentOn (ball 0 (κ * δ)) (rescaledIterate c r j k) ∧
          0 ∉ rescaledIterate c r j k '' ball 0 (κ * δ) ∧
          ‖D c (j k)‖ ≤ 4 * ‖rescaledOrbit c r j k‖ / (κ * δ) := by
  obtain ⟨κ, C, hκ, -, h⟩ := huni c μ hc
  refine ⟨κ, hκ, ?_⟩
  intro U r δ n j hr hδ hn hj
  filter_upwards [hn, hj] with k hnk hjk
  have hp : 0 < r k := hr.1 k
  have hrc : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hbs : δ * r k ≤ (b c (j k)).toReal := by
    have hb := (le_cutoffTime_iff c r δ k (j k) hc.2 hp hδ).mp (hjk.2.trans hnk)
    simpa [ENNReal.toReal_ofReal (mul_pos hδ hp).le] using
      ENNReal.toReal_mono (b_finite c hjk.1).ne hb
  have hju := (h (j k) hjk.1).2.1
  have hmap : MapsTo (fun z : ℂ => (r k : ℂ) * z) (ball 0 (κ * δ))
      (ball 0 (κ * (b c (j k)).toReal)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    calc
      r k * ‖z‖ < r k * (κ * δ) := mul_lt_mul_of_pos_left hz hp
      _ = κ * (δ * r k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbs hκ.le
  have hu : UnivalentOn (ball 0 (κ * δ)) (rescaledIterate c r j k) := by
    refine ⟨⟨isOpen_ball, fun _ _ => rescaled_entire_at c r j k _⟩, ?_⟩
    intro x hx y hy hxy
    change (f c)^[j k] ((r k : ℂ) * x) / (r k : ℂ) =
      (f c)^[j k] ((r k : ℂ) * y) / (r k : ℂ) at hxy
    exact mul_left_cancel₀ hrc (hju.2 (hmap hx) (hmap hy)
      ((div_left_inj' hrc).mp hxy))
  have homit : 0 ∉ rescaledIterate c r j k '' ball 0 (κ * δ) := by
    rintro ⟨z, -, hz⟩
    exact (div_ne_zero (iterate_ne_zero hc.1.1 hjk.1 _) hrc) hz
  refine ⟨hu, homit, ?_⟩
  have hquarter := quarter (rescaledIterate c r j k) 0 (κ * δ) (mul_pos hκ hδ) hu
  have hnot := fun hm => homit (hquarter hm)
  have hle : κ * δ * ‖D c (j k)‖ / 4 ≤ ‖rescaledOrbit c r j k‖ := by
    by_contra! hh
    apply hnot
    change dist (0 : ℂ) (rescaledIterate c r j k 0) < _
    rwa [dist_zero_left, rescaledIterate_zero, deriv_rescaledIterate_zero c r j k hp.ne']
  apply (le_div_iff₀ (mul_pos hκ hδ)).mpr
  linarith

theorem boundary_representative_estimates_conditional (huni : return_univalence_type) :
    boundary_representative_estimates_type := by
  intro c μ hc
  obtain ⟨κ, hκ, h⟩ := rescaled_return_estimates huni c μ hc
  exact ⟨κ, hκ, fun U r δ n j _ hr hδ hn _ hj _ => h U r δ n j hr hδ hn hj⟩

private theorem compact_subsequence_on_disk {R : ℝ} (hR : 0 < R)
    {B A : Set ℂ} (hB : IsCompact B) (hA : IsCompact A) (hA0 : 0 ∉ A)
    (q : ℕ → ℂ → ℂ)
    (hq : ∀ m, UnivalentOn (ball 0 R) (q m) ∧ q m 0 ∈ B ∧ deriv (q m) 0 ∈ A) :
    ∃ (φ : ℕ → ℕ) (Q : ℂ → ℂ), StrictMono φ ∧
      UnivalentOn (ball 0 R) Q ∧ deriv Q 0 ∈ A ∧
      TendstoUniformlyOn (fun m => q (φ m)) Q atTop (closedBall 0 (R / 2)) := by
  let V := ball (0 : ℂ) R
  let L := closedBall (0 : ℂ) (R / 2)
  have hLV : L ⊆ V := closedBall_subset_ball (half_lt_self hR)
  have h0 : (0 : ℂ) ∈ V := mem_ball_self hR
  have hV : IsDomain V := ⟨⟨0, h0⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩
  let := hV.2.1.locallyCompactSpace
  let u (m : ℕ) : ContinuousMap V ℂ :=
    ⟨fun z => q m z, continuousOn_iff_continuous_domRestrict.mp
      (fun z hz => ((hq m).1.1.2 z hz).continuousAt.continuousWithinAt)⟩
  have hu (m : ℕ) : u m ∈ {v : ContinuousMap V ℂ | ∃ g : ℂ → ℂ,
      (∀ z : V, g z = v z) ∧ UnivalentOn V g ∧ g 0 ∈ B ∧ deriv g 0 ∈ A} :=
    ⟨q m, fun _ => rfl, hq m⟩
  obtain ⟨v, ⟨Q, hQv, hQu, -, hQa⟩, φ, hφ, hv⟩ :=
    (koebe_marked_family_compact V 0 B A hV h0 hB hA hA0).tendsto_subseq hu
  refine ⟨φ, Q, hφ, hQu, hQa, ?_⟩
  have hrange : L ⊆ range (Subtype.val : V → ℂ) := fun z hz => ⟨⟨z, hLV hz⟩, rfl⟩
  have hcomp : IsCompact (Subtype.val ⁻¹' L : Set V) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset hrange]
    exact isCompact_closedBall _ _
  have hconv := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hv _ hcomp
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with m hm z hz
  let z' : V := ⟨z, hLV hz⟩
  have hz' := hm z' (show z' ∈ Subtype.val ⁻¹' L from hz)
  change dist (v z') (q (φ m) z) < ε at hz'
  rwa [← hQv z'] at hz'

/-- At each precision one can choose an ordered pair on an ultrafilter-large set. -/
private theorem select_close_returns
    (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (n : ℕ → ℕ) (L : Set ℂ)
    (j : ℕ → ℕ → ℕ) (ζ : ℕ → ℂ) (q : ℕ → ℂ → ℂ) (Q : ℂ → ℂ)
    (hζ : Injective ζ)
    (hj : ∀ m, ∀ᶠ k in freeFilter U, 1 ≤ j m k ∧ j m k ≤ n k)
    (hcent : ∀ m, Tendsto (rescaledOrbit c r (j m)) (freeFilter U) (𝓝 (ζ m)))
    (hq : ∀ m, TendstoUniformlyOn (rescaledIterate c r (j m)) (q m) (freeFilter U) L)
    (hQ : TendstoUniformlyOn q Q atTop L) :
    ∃ i j : ℕ → ℕ, (∀ᶠ k in freeFilter U, 1 ≤ i k ∧ i k < j k ∧ j k ≤ n k) ∧
      TendstoUniformlyOn (rescaledIterate c r i) Q (freeFilter U) L ∧
      TendstoUniformlyOn (rescaledIterate c r j) Q (freeFilter U) L := by
  classical
  let close (ε : ℝ) (k t : ℕ) := ∀ z ∈ L,
    dist (Q z) (rescaledIterate c r (fun _ => t) k z) < ε
  have hpairs (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in freeFilter U, ∃ a b, (1 ≤ a ∧ a < b ∧ b ≤ n k) ∧
        close ε k a ∧ close ε k b := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hQ _ (half_pos hε))
    let d := dist (ζ m) (ζ (m + 1))
    have hd : 0 < d := dist_pos.mpr (fun he => (Nat.ne_of_lt (Nat.lt_succ_self m)) (hζ he))
    have near (s : ℕ) (hs : m ≤ s) : ∀ᶠ k in freeFilter U, close ε k (j s k) := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hq s) _ (half_pos hε)] with k hk z hz
      have h₁ := hm s hs z hz
      have h₂ := hk z hz
      change dist (Q z) (rescaledIterate c r (j s) k z) < ε
      exact (dist_triangle _ (q s z) _).trans_lt (by linarith)
    filter_upwards [near m le_rfl, near (m + 1) (Nat.le_succ _), hj m, hj (m + 1),
      Metric.tendsto_nhds.mp (hcent m) (d / 3) (by positivity),
      Metric.tendsto_nhds.mp (hcent (m + 1)) (d / 3) (by positivity)] with k ha hb hja hjb hca hcb
    have hne : j m k ≠ j (m + 1) k := by
      intro he
      have hsame : rescaledOrbit c r (j m) k = rescaledOrbit c r (j (m + 1)) k := by
        change a c (j m k) / (r k : ℂ) = a c (j (m + 1) k) / (r k : ℂ)
        rw [he]
      have htri := dist_triangle (ζ m) (rescaledOrbit c r (j m) k) (ζ (m + 1))
      rw [dist_comm (ζ m) (rescaledOrbit c r (j m) k)] at htri
      change d ≤ _ at htri
      rw [← hsame] at hcb
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨j m k, j (m + 1) k, ⟨hja.1, hlt, hjb.2⟩, ha, hb⟩
    · exact ⟨j (m + 1) k, j m k, ⟨hjb.1, hlt, hja.2⟩, hb, ha⟩
  let A (m : ℕ) := {k | ∃ a b, (1 ≤ a ∧ a < b ∧ b ≤ n k) ∧
    close (1 / ((m : ℝ) + 1)) k a ∧ close (1 / ((m : ℝ) + 1)) k b}
  let s := diagonalIndex A
  have hs : Tendsto s (freeFilter U) atTop :=
    tendsto_diagonalIndex U A (fun m _ => hpairs _ (by positivity))
  have hchoice (k : ℕ) : ∃ a b, 0 < s k → (1 ≤ a ∧ a < b ∧ b ≤ n k) ∧
      close (1 / ((s k : ℝ) + 1)) k a ∧ close (1 / ((s k : ℝ) + 1)) k b := by
    by_cases hk : 0 < s k
    · obtain ⟨a, b, hab⟩ := (diagonalIndex_greatest A k).1.2 (s k) hk le_rfl
      exact ⟨a, b, fun _ => hab⟩
    · exact ⟨0, 0, fun h => (hk h).elim⟩
  choose i j hij using hchoice
  have hpos := (tendsto_atTop.mp hs) 1
  refine ⟨i, j, hpos.mono (fun k hk => (hij k hk).1), ?_, ?_⟩
  all_goals
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hpos, (tendsto_atTop.mp hs) m] with k hk hmk z hz
    have hle : (1 : ℝ) / ((s k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmk)
    first
    | exact (((hij k hk).2.1 z hz).trans_le hle).trans hm
    | exact (((hij k hk).2.2 z hz).trans_le hle).trans hm

/-- Local inverse branches of the earlier times use a fixed source disk.
There their outputs can be tested against the uniform error of both iterates. -/
private theorem no_close_ordered_returns
    (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (δ R : ℝ) (n i j : ℕ → ℕ)
    (hc : c ≠ 0) (hrec : Recurs c) (hr : IsScale U r) (hδ : 0 < δ) (hR : 0 < R)
    (hn : ∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k)
    (hij : ∀ᶠ k in freeFilter U, 1 ≤ i k ∧ i k < j k ∧ j k ≤ n k)
    (Q : ℂ → ℂ) (hQ : HolomorphicOn (ball 0 R) Q) (hQd : deriv Q 0 ≠ 0)
    (hbd : Q 0 ∈ frontier (singularComplementComponent c U r n))
    (hi : TendstoUniformlyOn (rescaledIterate c r i) Q (freeFilter U) (closedBall 0 (R / 2)))
    (hj : TendstoUniformlyOn (rescaledIterate c r j) Q (freeFilter U) (closedBall 0 (R / 2))) :
    False := by
  let : (freeFilter U).NeBot := U.1.neBot
  let V := ball (0 : ℂ) (R / 2)
  have hV : V ⊆ closedBall 0 (R / 2) := ball_subset_closedBall
  have hVR : V ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have h0 : (0 : ℂ) ∈ V := mem_ball_self (half_pos hR)
  have hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => V) V (rescaledIterate c r i) Q :=
    ⟨⟨isOpen_ball, fun z hz => hQ.2 z (hVR hz)⟩,
      Eventually.of_forall fun k => ⟨isOpen_ball, fun z _ => rescaled_entire_at c r i k z⟩,
      fun {_} _ hKV => ⟨Eventually.of_forall fun _ => hKV, hi.mono (hKV.trans hV)⟩⟩
  obtain ⟨s, t, _, ht, hsV, _, G, _, _, _, _, hG, _, _⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => V) V
      (rescaledIterate c r i) Q 0 V hconv h0 hQd isOpen_ball h0
  let l (k : ℕ) := j k - i k
  have hl : ∀ᶠ k in freeFilter U, 1 ≤ l k ∧ l k ≤ n k := hij.mono fun k hk =>
    ⟨Nat.sub_pos_of_lt hk.2.1, (Nat.sub_le _ _).trans hk.2.2⟩
  have hcomp := rescaledIterate_sub_comp c U r i j hr (hij.mono fun _ hk => hk.2.1.le)
  let T := ball (Q 0) t
  have hmeet : (T ∩ singularComplementComponent c U r n).Nonempty := by
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hbd) t ht
    exact ⟨z, by simpa [T, mem_ball, dist_comm] using hdist, hz⟩
  apply no_identity_limit_on_singular_complement c U r δ n l (Q 0) t
    hc hrec hr hδ ht hn hl hmeet
  refine ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩,
    Eventually.of_forall fun k => ⟨isOpen_ball, fun z _ => rescaled_entire_at c r l k z⟩, ?_⟩
  intro L _ hLT
  refine ⟨Eventually.of_forall fun _ => hLT, ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hG, hcomp, Metric.tendstoUniformlyOn_iff.mp hi _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hj _ (half_pos hε)] with k hg hcompk hik hjk z hz
  have hzT := hLT hz
  have hx := hV (hsV (ball_subset_closedBall (hg.2.2.1 hzT))).1
  have hright := hg.2.2.2 hzT
  have hval : rescaledIterate c r j k (G k z) = rescaledIterate c r l k z := by
    rw [hcompk, comp_apply, hright]
  have h₁ := hik (G k z) hx
  have h₂ := hjk (G k z) hx
  rw [hright, dist_comm] at h₁
  rw [hval] at h₂
  change dist z (rescaledIterate c r l k z) < ε
  exact (dist_triangle z (Q (G k z)) _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem finite_boundary_large_derivative_conditional (huni : return_univalence_type) :
    finite_boundary_large_derivative_type := by
  intro c μ U r δ n M K hc hr hδ hM hK hn
  classical
  let : (freeFilter U).NeBot := U.1.neBot
  by_contra hfin
  let e := Set.Infinite.natEmbedding _ hfin
  let ζ (m : ℕ) : ℂ := (e m).val
  have hζ : Injective ζ := fun _ _ h => e.injective (Subtype.ext h)
  have hfront (m : ℕ) : ζ m ∈ frontier (singularComplementComponent c U r n) :=
    (e m).property.1
  have hnorm (m : ℕ) : ‖ζ m‖ ≤ (M : ℝ) := (e m).property.2.1
  choose j d hj hcent hd hlow using fun m => (e m).property.2.2
  obtain ⟨κ, hκ, hret⟩ := rescaled_return_estimates huni c μ hc
  let R := κ * δ
  have hR : 0 < R := mul_pos hκ hδ
  let V := ball (0 : ℂ) R
  let L := closedBall (0 : ℂ) (R / 2)
  have hLV : L ⊆ V := closedBall_subset_ball (half_lt_self hR)
  have h0 : (0 : ℂ) ∈ V := mem_ball_self hR
  have hL0 : (0 : ℂ) ∈ L := mem_closedBall_self (half_pos hR).le
  have hV : IsDomain V := ⟨⟨0, h0⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let B := closedBall (0 : ℂ) ((M : ℝ) + 1)
  let A := closedBall (0 : ℂ) (4 * ((M : ℝ) + 1) / R) ∩ {z : ℂ | 1 / (2 * (K : ℝ)) ≤ ‖z‖}
  have hB : IsCompact B := isCompact_closedBall _ _
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA0 : (0 : ℂ) ∉ A := by
    intro hz
    have hpos : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by positivity
    exact (not_le_of_gt hpos) (by simpa using hz.2)
  have hlim (m : ℕ) : ∃ q : ℂ → ℂ, UnivalentOn V q ∧ q 0 = ζ m ∧ deriv q 0 ∈ A ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => V) V (rescaledIterate c r (j m)) q := by
    have hb : ∀ᶠ k in freeFilter U, ‖rescaledOrbit c r (j m) k‖ < (M : ℝ) + 1 :=
      ((hcent m).norm.eventually_lt_const (by linarith [hnorm m]))
    have hdl : ∀ᶠ k in freeFilter U, 1 / (2 * (K : ℝ)) < ‖D c (j m k)‖ := by
      apply (hd m).eventually_const_lt
      refine lt_of_lt_of_le ?_ (hlow m)
      exact one_div_lt_one_div_of_lt hKpos (by linarith)
    have hevent : ∀ᶠ k in freeFilter U, UnivalentOn V (rescaledIterate c r (j m) k) ∧
        rescaledIterate c r (j m) k 0 ∈ B ∧ deriv (rescaledIterate c r (j m) k) 0 ∈ A := by
      filter_upwards [hret U r δ n (j m) hr hδ hn (hj m), hb, hdl] with k hk hbk hdk
      rw [rescaledIterate_zero, deriv_rescaledIterate_zero c r (j m) k (hr.1 k).ne']
      refine ⟨hk.1, mem_closedBall_zero_iff.mpr hbk.le, ?_, hdk.le⟩
      apply mem_closedBall_zero_iff.mpr
      exact hk.2.2.trans (by gcongr)
    obtain ⟨q, hqu, -, hqa, hq⟩ := koebe_marked_ultralimit U (fun _ => V) V
      (rescaledIterate c r (j m)) (fun _ => 0) 0 B A hV h0 tendsto_const_nhds hB hA hA0
      hevent (fun _ _ hLV => Eventually.of_forall fun _ => hLV)
    have hq0 := ((hq.2.2 isCompact_singleton (singleton_subset_iff.mpr h0)).2).tendsto_at
      (mem_singleton (0 : ℂ))
    simp only [rescaledIterate_zero] at hq0
    exact ⟨q, hqu, tendsto_nhds_unique hq0 (hcent m), hqa, hq⟩
  choose q hqu hq0 hqa hqconv using hlim
  have hqB (m : ℕ) : q m 0 ∈ B := by
    rw [hq0 m]
    exact mem_closedBall_zero_iff.mpr (by linarith [hnorm m])
  obtain ⟨φ, Q, hφ, hQu, hQa, hconv⟩ :=
    compact_subsequence_on_disk hR hB hA hA0 q (fun m => ⟨hqu m, hqB m, hqa m⟩)
  have hQ0 : Q 0 ∈ frontier (singularComplementComponent c U r n) := by
    apply isClosed_frontier.mem_of_tendsto (hconv.tendsto_at hL0)
    exact Eventually.of_forall fun m => hq0 (φ m) ▸ hfront (φ m)
  obtain ⟨i, j', hij, hi, hj'⟩ := select_close_returns c U r n L (fun m => j (φ m))
    (ζ ∘ φ) (q ∘ φ) Q (hζ.comp hφ.injective) (fun m => hj (φ m)) (fun m => hcent (φ m))
    (fun m => ((hqconv (φ m)).2.2 (isCompact_closedBall _ _) hLV).2) hconv
  exact no_close_ordered_returns c U r δ R n i j' hc.1.1 hc.2 hr hδ hR hn hij Q hQu.1
    (fun he => hA0 (he ▸ hQa)) hQ0 hi hj'

end YeChenExp

theorem _root_.«YeChenExp».«boundary_representative_estimates» : _root_.«Specs».«YeChenExp».«MLargeDerivative».«boundary_representative_estimates_type» :=
  @_root_.«YeChenExp».«boundary_representative_estimates_conditional» (@_root_.«YeChenExp».«return_univalence»)
theorem _root_.«YeChenExp».«finite_boundary_large_derivative» : _root_.«Specs».«YeChenExp».«MLargeDerivative».«finite_boundary_large_derivative_type» :=
  @_root_.«YeChenExp».«finite_boundary_large_derivative_conditional» (@_root_.«YeChenExp».«return_univalence»)
