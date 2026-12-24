import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLimitSheets
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Analysis.Normed.Module.Connected

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularBoundary
noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MRegular (regularLocus)
open Specs.YeChenExp.MSingularSet (PositiveRational)
open Specs.YeChenExp.Base (UnivalentOn)

private theorem effectiveTime_le_rationalCutoff {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {i : ℕ → ℕ} (hc : Recurs c) (hr : IsScale U r)
    (hi : i ∈ effectiveTimes c U r) :
    ∃ δ : PositiveRational, ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r (δ.1 : ℝ) n := by
  obtain ⟨d, hd, h⟩ := hi
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hd
  have hq' : 0 < q := by exact_mod_cast hq
  refine ⟨⟨q, hq'⟩, ?_⟩
  filter_upwards [h] with n hn
  exact (le_cutoffTime_iff c r q n (i n) hc (hr.1 n) hq).2
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hqd.le (hr.1 n).le)).trans hn)

private theorem regularLocus_subset_cutoffComplement {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {μ : ℂ → ℂ}
    (h : Disjoint (regularLocus U r μ) (closedSingularSet c U r)) (δ : PositiveRational) :
    regularLocus U r μ ⊆ (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ := by
  intro z hz hz'
  apply Set.disjoint_left.mp h hz
  apply subset_closure
  rcases Set.mem_insert_iff.mp hz' with rfl | hzδ
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨δ, hzδ⟩)

private theorem isPathConnected_cutoffComplement_of_countable {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {δ : ℝ} (h : (cutoffSingularSet c U r δ).Countable) :
    IsPathConnected (insert 0 (cutoffSingularSet c U r δ))ᶜ := by
  exact (h.insert 0).isPathConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)

private theorem eventually_rescaledOrbit_avoids_compact {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {t : ℕ → ℕ} {K : Set ℂ}
    (hK : IsCompact K) (hKS : Disjoint K (singularSet c U r t)) :
    ∀ᶠ n in freeFilter U,
      ∀ j : ℕ, 1 ≤ j → j ≤ t n → rescaledOrbit c r (fun _ => j) n ∉ K := by
  let L : Set D12Complex.RiemannSphere := D12Complex.sphereFinite '' K
  have hL : IsClosed L := (hK.image OnePoint.continuous_coe).isClosed
  have hsub : (singularOrbitLimit c U r t : Set D12Complex.RiemannSphere) ⊆ Lᶜ := by
    intro p hp hpL
    obtain ⟨z, hz, rfl⟩ := hpL
    exact Set.disjoint_left.mp hKS hz hp
  filter_upwards [(tendsto_singularOrbitCompacts c U r t).eventually_mem
    ((NonemptyCompacts.isOpen_subsets_of_isOpen hL.isOpen_compl).mem_nhds hsub)] with n hn
  intro j hj hjt hjK
  exact hn (Set.mem_insert_of_mem _ ⟨j, Finset.mem_Icc.mpr ⟨hj, hjt⟩, rfl⟩)
    ⟨_, hjK, rfl⟩

private theorem eventually_avoids_rescaledSingularMarks {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {i : ℕ → ℕ} {δ : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hKX : K ⊆ (insert 0 (cutoffSingularSet c U r δ))ᶜ)
    (hi : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r δ n) :
    ∀ᶠ n in freeFilter U, ∀ j < i n, rescaledOrbit c r (fun _ => j) n ∉ K := by
  have hdisj : Disjoint K (singularSet c U r (cutoffTime c r δ)) :=
    Set.disjoint_left.mpr fun _ hz hzS => hKX hz (Set.mem_insert_of_mem _ hzS)
  filter_upwards [eventually_rescaledOrbit_avoids_compact hK hdisj, hi] with n hn hin
  intro j hj
  cases j with
  | zero =>
    simpa [rescaledOrbit, Specs.YeChenExp.Scales.rescaledOrbit, a]
      using (fun hz : (0 : ℂ) ∈ K => hKX hz (Set.mem_insert _ _))
  | succ j => exact hn (j + 1) (Nat.succ_pos j) (hj.le.trans hin)

private theorem isOpen_cutoffComplement (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (δ : ℝ) :
    IsOpen (insert 0 (cutoffSingularSet c U r δ))ᶜ := by
  have hclosed : IsClosed (cutoffSingularSet c U r δ) :=
    ((singularOrbitLimit c U r (cutoffTime c r δ)).isCompact.isClosed).preimage
      OnePoint.continuous_coe
  exact (isClosed_singleton.union hclosed).isOpen_compl

private theorem exists_rescaledMarkedInverse {c : ℂ} (hc : c ≠ 0)
    {r : ℕ → ℝ} {i : ℕ → ℕ} {n : ℕ} (hr : r n ≠ 0)
    {V : Set ℂ} (hV : D12Complex.IsDomain V) (hsc : IsSimplyConnected V)
    (havoid : ∀ j < i n, rescaledOrbit c r (fun _ => j) n ∉ V)
    {w x : ℂ} (hw : w ∈ V) (hx : rescaledIterate c r i n x = w) :
    ∃ g : ℂ → ℂ, UnivalentOn V g ∧ g w = x ∧
      RightInvOn g (rescaledIterate c r i n) V := by
  let R : ℂ := (r n : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let e : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ R hR
  have hV' : D12Complex.IsDomain (e '' V) :=
    ⟨hV.1.image e, e.isOpenMap _ hV.2.1, hV.2.2.image e e.continuous.continuousOn⟩
  let : SimplyConnectedSpace (e '' V) := (e.isSimplyConnected_image.mpr hsc).simplyConnectedSpace
  have ha : ∀ j < i n, Specs.YeChenExp.Exp.a c j ∉ e '' V := by
    intro j hj
    rintro ⟨v, hv, h⟩
    apply havoid j hj
    have he : R * v = Specs.YeChenExp.Exp.a c j := h
    have hval : rescaledOrbit c r (fun _ => j) n = v := by
      change Specs.YeChenExp.Exp.a c j / R = v
      rw [← he, mul_comm, mul_div_cancel_right₀ _ hR]
    exact hval.symm ▸ hv
  have hx' : (Specs.YeChenExp.Exp.f c)^[i n] (R * x) = e w := by
    change (Specs.YeChenExp.Exp.f c)^[i n] (R * x) = R * w
    rw [mul_comm R w]
    exact (div_eq_iff hR).mp hx
  obtain ⟨g, hg, -, -⟩ :=
    MarkedLog.exists_markedInverseBranch hc hV' ‹SimplyConnectedSpace (e '' V)› ha
      (mem_image_of_mem e hw) hx'
  obtain ⟨-, hgx, hgu, hginv⟩ := hg
  refine ⟨fun z => g (R * z) / R, ⟨⟨hV.2.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ((hgu.1.2 (e z) (mem_image_of_mem e hz)).comp z
      (differentiableAt_id.const_mul R)).div_const R
  · intro u hu v hv huv
    apply e.injective
    apply hgu.2 (mem_image_of_mem e hu) (mem_image_of_mem e hv)
    exact (div_left_inj' hR).mp huv
  · change g (e w) / R = x
    rw [hgx, mul_comm, mul_div_cancel_right₀ _ hR]
  · intro z hz
    change (Specs.YeChenExp.Exp.f c)^[i n] (R * (g (e z) / R)) / R = z
    rw [mul_div_cancel₀ _ hR]
    have heq : (Specs.YeChenExp.Exp.f c)^[i n] (g (e z)) = e z :=
      hginv (mem_image_of_mem e hz)
    rw [heq]
    change R * z / R = z
    rw [mul_comm, mul_div_cancel_right₀ _ hR]

private theorem deriv_mul_deriv_of_rightInvOn {V : Set ℂ} {F g : ℂ → ℂ}
    {w : ℂ} (hF : DifferentiableAt ℂ F (g w)) (hg : D12Complex.HolomorphicOn V g)
    (h : RightInvOn g F V) (hw : w ∈ V) :
    deriv F (g w) * deriv g w = 1 := by
  have hcomp := (hF.hasDerivAt.comp w (hg.2 w hw).hasDerivAt)
  have heqOn : EqOn id (F ∘ g) V := fun _ hz => (h hz).symm
  have heq := heqOn.eventuallyEq_of_mem (hg.1.mem_nhds hw)
  simpa using (hcomp.congr_of_eventuallyEq heq).deriv.symm

private theorem extend_rescaledInverse_disk {c : ℂ} (hc : c ≠ 0) {U : FreeUltrafilter}
    {r : ℕ → ℝ} (hr : IsScale U r) {i : ℕ → ℕ} {δ : ℝ}
    (hi : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r δ n)
    {b : ℂ} {s : ℝ}
    (hX : Metric.closedBall b s ⊆ (insert 0 (cutoffSingularSet c U r δ))ᶜ)
    {V : Set ℂ} {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {w : ℂ}
    (hw : w ∈ V) (hwb : w ∈ Metric.ball b s) (hd : deriv g w ≠ 0)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => V) V G g)
    (hInv : ∀ᶠ n in freeFilter U, RightInvOn (G n) (rescaledIterate c r i n) V) :
    ∃ g' : ℂ → ℂ, ∃ G' : ℕ → ℂ → ℂ,
      UnivalentOn (Metric.ball b s) g' ∧ g' w = g w ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => Metric.ball b s) (Metric.ball b s) G' g' ∧
      (∀ᶠ n in freeFilter U, RightInvOn (G' n) (rescaledIterate c r i n) (Metric.ball b s)) := by
  classical
  let : NeBot (freeFilter U) := U.1.neBot
  let D := Metric.ball b s
  let F := rescaledIterate c r i
  have hdiff (n : ℕ) : Differentiable ℂ (F n) := by
    have hf : Differentiable ℂ (Specs.YeChenExp.Exp.f c) :=
      Complex.differentiable_exp.const_mul c
    exact (((hf.iterate (i n)).comp (differentiable_id.const_mul (r n : ℂ))).div_const _)
  have hdom : D12Complex.IsDomain D :=
    ⟨⟨w, hwb⟩, Metric.isOpen_ball, (convex_ball b s).isPreconnected⟩
  let : ContractibleSpace D := (convex_ball b s).contractibleSpace hdom.1
  have hsc : IsSimplyConnected D := (inferInstance : SimplyConnectedSpace D)
  have hmarked : ∀ᶠ n in freeFilter U, ∃ k : ℂ → ℂ,
      UnivalentOn D k ∧ k w = G n w ∧ RightInvOn k (F n) D := by
    filter_upwards [eventually_avoids_rescaledSingularMarks (isCompact_closedBall b s) hX hi,
      hInv] with n hn hnin
    exact exists_rescaledMarkedInverse hc (hr.1 n).ne' hdom hsc
      (fun j hj hm => hn j hj (Metric.ball_subset_closedBall hm)) hwb (hnin hw)
  let G' (n : ℕ) : ℂ → ℂ :=
    if h : ∃ k : ℂ → ℂ, UnivalentOn D k ∧ k w = G n w ∧ RightInvOn k (F n) D
    then h.choose else fun _ => 0
  have hG' : ∀ᶠ n in freeFilter U,
      UnivalentOn D (G' n) ∧ G' n w = G n w ∧ RightInvOn (G' n) (F n) D := by
    filter_upwards [hmarked] with n hn
    simpa [G', hn] using hn.choose_spec
  have hval : Tendsto (fun n => G n w) (freeFilter U) (𝓝 (g w)) :=
    (hconv.2.2 (isCompact_singleton (x := w)) (singleton_subset_iff.mpr hw)).2.tendsto_at (by simp)
  have hval' : Tendsto (fun n => G' n w) (freeFilter U) (𝓝 (g w)) :=
    hval.congr' (hG'.mono fun n hn => hn.2.1.symm)
  have hderiv : Tendsto (fun n => deriv (G n) w) (freeFilter U) (𝓝 (deriv g w)) := by
    have ht := iteratedDeriv_compactConvergesOn (freeFilter U) (fun _ => V) V G g hconv 1
    simpa only [iteratedDeriv_one] using
      (ht (isCompact_singleton (x := w)) (singleton_subset_iff.mpr hw)).2.tendsto_at
        (mem_singleton w)
  have hderiv' : Tendsto (fun n => deriv (G' n) w) (freeFilter U) (𝓝 (deriv g w)) := by
    apply hderiv.congr'
    filter_upwards [hG', hconv.2.1, hInv] with n hn hhol hin
    have h₁ := deriv_mul_deriv_of_rightInvOn (hdiff n _) hhol hin hw
    have h₂ := deriv_mul_deriv_of_rightInvOn (hdiff n _) hn.1.1 hn.2.2 hwb
    rw [hn.2.1] at h₂
    have hF' : deriv (F n) (G n w) ≠ 0 := by
      rintro hzero
      rw [hzero, zero_mul] at h₁
      exact zero_ne_one h₁
    exact mul_left_cancel₀ hF' (h₁.trans h₂.symm)
  let B := Metric.closedBall (g w) 1
  let M := Metric.closedBall (deriv g w) (‖deriv g w‖ / 2)
  have hM : 0 < ‖deriv g w‖ / 2 := half_pos (norm_pos_iff.mpr hd)
  have hM₀ : (0 : ℂ) ∉ M := by
    intro hz
    have hdpos : 0 < ‖deriv g w‖ := norm_pos_iff.mpr hd
    have hle : ‖deriv g w‖ ≤ ‖deriv g w‖ / 2 := by
      simpa [M, Metric.mem_closedBall, dist_eq_norm] using hz
    linarith
  have hdata : ∀ᶠ n in freeFilter U, UnivalentOn D (G' n) ∧
      G' n w ∈ B ∧ deriv (G' n) w ∈ M := by
    filter_upwards [hG', hval'.eventually_mem (Metric.closedBall_mem_nhds _ zero_lt_one),
      hderiv'.eventually_mem (Metric.closedBall_mem_nhds _ hM)] with n hn hb hm
    exact ⟨hn.1, hb, hm⟩
  obtain ⟨g', hg', -, -, hgconv⟩ :=
    koebe_marked_ultralimit U (fun _ => D) D G' (fun _ => w) w B M hdom hwb
      tendsto_const_nhds (isCompact_closedBall _ _) (isCompact_closedBall _ _) hM₀
      hdata (fun _ _ h => Eventually.of_forall fun _ => h)
  have hgmark := (hgconv.2.2 (isCompact_singleton (x := w))
    (singleton_subset_iff.mpr hwb)).2.tendsto_at (mem_singleton w)
  exact ⟨g', G', hg', tendsto_nhds_unique hgmark hval', hgconv, hG'.mono fun _ hn => hn.2.2⟩

private theorem forward_limit_on_sheet {U : FreeUltrafilter} {V : Set ℂ}
    {g : ℂ → ℂ} {G F : ℕ → ℂ → ℂ} (hg : UnivalentOn V g)
    (hconv : HolomorphicConvergesOn (freeFilter U) (fun _ => V) V G g)
    (hInv : ∀ᶠ n in freeFilter U, RightInvOn (G n) (F n) V)
    (hF : ∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn univ (F n)) :
    ∃ H : ℂ → ℂ,
      D12Complex.BiholomorphicPair V (g '' V) g H ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (g '' V) F H := by
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨O, H, I, hO, -, hpair, hipair, hilim, -⟩ :=
    inverseOnCompacta (freeFilter U) (fun _ => V) V G g hconv hg.2
  refine ⟨H, hpair, hpair.2.1, hF, ?_⟩
  intro K hK hKsub
  obtain ⟨hKO, hI⟩ := hilim.2.2 hK hKsub
  refine ⟨Eventually.of_forall fun _ => subset_univ _, ?_⟩
  apply hI.congr
  filter_upwards [hKO, hipair, hInv] with n hn hpairn hin
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hn hx
  exact (hpairn.2.2.2.2.1 hy).trans (hin ((hO n hy).1)).symm

/-- Points admitting a noncritical local uniform limit with values in the target. -/
private def convergenceLocus (U : FreeUltrafilter) (F : ℕ → ℂ → ℂ) (X : Set ℂ) : Set ℂ :=
  {x | ∃ (V : Set ℂ) (H : ℂ → ℂ), x ∈ V ∧
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V F H ∧
    (∀ y ∈ V, deriv H y ≠ 0) ∧ MapsTo H V X}

private theorem limit_at_point {U : FreeUltrafilter} {V : Set ℂ}
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (h : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V F G)
    {x : ℂ} (hx : x ∈ V) :
    Tendsto (fun n => F n x) (freeFilter U) (𝓝 (G x)) :=
  (h.2.2 (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)).2.tendsto_at
    (mem_singleton x)

private theorem convergenceLocus_limit (U : FreeUltrafilter) (F : ℕ → ℂ → ℂ) (X : Set ℂ)
    (hF : ∀ᶠ n in freeFilter U, D12Complex.HolomorphicOn univ (F n)) :
    let W := convergenceLocus U F X
    ∃ H : ℂ → ℂ, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W F H ∧
      (∀ x ∈ W, deriv H x ≠ 0) ∧ MapsTo H W X := by
  let : NeBot (freeFilter U) := U.1.neBot
  let W := convergenceLocus U F X
  let H (x : ℂ) := lim (map (fun n => F n x) (freeFilter U))
  have heq {V : Set ℂ} {G : ℂ → ℂ}
      (h : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V F G) :
      EqOn H G V := fun _ hx => lim_eq (limit_at_point h hx)
  have hopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨V, G, hx, hv, hd, hm⟩
    exact mem_of_superset (hv.1.1.mem_nhds hx) fun _ hy => ⟨V, G, hy, hv, hd, hm⟩
  have hlocal : ∀ x ∈ W, ∃ V ∈ 𝓝 x, TendstoUniformlyOn F H (freeFilter U) V := by
    rintro x ⟨V, G, hx, hv, -, -⟩
    obtain ⟨K, ⟨hKnhds, hK⟩, hKV⟩ := (compact_basis_nhds x).mem_iff.mp (hv.1.1.mem_nhds hx)
    exact ⟨K, hKnhds, (hv.2.2 hK hKV).2.congr_right (fun _ hz => (heq hv (hKV hz)).symm)⟩
  have hlam : TendstoLocallyUniformlyOn F H (freeFilter U) W :=
    tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => by
      obtain ⟨V, hV, hconv⟩ := hlocal x hx
      exact ⟨V, nhdsWithin_le_nhds hV, hconv⟩
  refine ⟨H, ⟨⟨hopen, ?_⟩, hF, ?_⟩, ?_, ?_⟩
  · rintro x ⟨V, G, hx, hv, -, -⟩
    exact (hv.1.2 x hx).congr_of_eventuallyEq
      ((heq hv).eventuallyEq_of_mem (hv.1.1.mem_nhds hx))
  · intro K hK hKW
    exact ⟨Eventually.of_forall fun _ => subset_univ _,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp hlam K hKW hK⟩
  · rintro x ⟨V, G, hx, hv, hd, -⟩
    rw [((heq hv).eventuallyEq_of_mem (hv.1.1.mem_nhds hx)).deriv_eq]
    exact hd x hx
  · rintro x ⟨V, G, hx, hv, -, hm⟩
    rw [heq hv hx]
    exact hm hx

private theorem inverse_sheet_at {c : ℂ} (hc : c ≠ 0) {U : FreeUltrafilter}
    {r : ℕ → ℝ} (hr : IsScale U r) {i : ℕ → ℕ} {δ : ℝ}
    (hi : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r δ n)
    {H : ℂ → ℂ}
    (hH : HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
      (convergenceLocus U (rescaledIterate c r i) (insert 0 (cutoffSingularSet c U r δ))ᶜ)
      (rescaledIterate c r i) H)
    {x b : ℂ} {s : ℝ}
    (hx : x ∈ convergenceLocus U (rescaledIterate c r i) (insert 0 (cutoffSingularSet c U r δ))ᶜ)
    (hd : deriv H x ≠ 0) (hb : H x ∈ Metric.ball b s)
    (hX : Metric.closedBall b s ⊆ (insert 0 (cutoffSingularSet c U r δ))ᶜ) :
    ∃ g : ℂ → ℂ, UnivalentOn (Metric.ball b s) g ∧ g (H x) = x ∧
      MapsTo g (Metric.ball b s)
        (convergenceLocus U (rescaledIterate c r i) (insert 0 (cutoffSingularSet c U r δ))ᶜ) ∧
      D12Complex.BiholomorphicPair (Metric.ball b s) (g '' Metric.ball b s) g H := by
  let : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨p, q, hp, hq, hsub, g, G, hu, hm, hInv, hgmark, he, hconv, -⟩ :=
    regularInverseGermConvergence _ _ _ _ H x univ hH hx hd isOpen_univ trivial
  have hw := Metric.mem_ball_self (x := H x) hq
  have hderiv_ne : deriv g (H x) ≠ 0 := by
    have hdiff : DifferentiableAt ℂ H (g (H x)) := hgmark.symm ▸ hH.1.2 x hx
    have hmul := deriv_mul_deriv_of_rightInvOn hdiff hconv.1 hInv hw
    rintro hzero
    rw [hzero, mul_zero] at hmul
    exact zero_ne_one hmul
  obtain ⟨k, K, hk, hkw, hK, hKinv⟩ :=
    extend_rescaledInverse_disk hc hr hi hX hw hb hderiv_ne hconv
      (he.mono fun _ hn => hn.2.2.2)
  obtain ⟨J, hJ, hJlim⟩ := forward_limit_on_sheet hk hK hKinv hH.2.1
  have htarget : MapsTo J (k '' Metric.ball b s) (insert 0 (cutoffSingularSet c U r δ))ᶜ :=
    fun _ hy => hX (Metric.ball_subset_closedBall (hJ.2.2.2.1 hy))
  have hJd : ∀ y ∈ k '' Metric.ball b s, deriv J y ≠ 0 := by
    rintro _ ⟨v, hv, rfl⟩
    have hmul := deriv_mul_deriv_of_rightInvOn (hJ.2.1.2 _ (mem_image_of_mem k hv))
      hk.1 hJ.2.2.2.2.1 hv
    rintro hzero
    rw [hzero, zero_mul] at hmul
    exact zero_ne_one hmul
  have hJsub : (k '' Metric.ball b s) ⊆
      convergenceLocus U (rescaledIterate c r i) (insert 0 (cutoffSingularSet c U r δ))ᶜ :=
    fun _ hy => ⟨_, J, hy, hJlim, hJd, htarget⟩
  have heq : EqOn H J (k '' Metric.ball b s) :=
    fun _ hy => tendsto_nhds_unique (limit_at_point hH (hJsub hy)) (limit_at_point hJlim hy)
  exact ⟨k, hk, hkw.trans hgmark, fun _ hy => hJsub (mem_image_of_mem k hy),
    hk.1, ⟨hJ.2.1.1, fun y hy => hH.1.2 y (hJsub hy)⟩,
    hJ.2.2.1, fun y hy => heq hy ▸ hJ.2.2.2.1 hy,
    fun y hy => (heq (mem_image_of_mem k hy)).trans (hJ.2.2.2.2.1 hy),
    fun y hy => (congrArg k (heq hy)).trans (hJ.2.2.2.2.2 hy)⟩

open private evenlyCovered_of_sections from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover

private def subtypePreimageHomeomorph {S T : Set ℂ} (h : S ⊆ T) :
    (Subtype.val ⁻¹' S : Set T) ≃ₜ S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem covering_of_disk_sections {W X : Set ℂ} {H : ℂ → ℂ}
    (hX : IsOpen X) (hconn : IsConnected X) (hW : W.Nonempty) (hm : MapsTo H W X)
    (hsheet : ∀ b s, 0 < s → Metric.closedBall b s ⊆ X →
      ∀ x ∈ W, H x ∈ Metric.ball b s →
        ∃ g : ℂ → ℂ, g (H x) = x ∧ MapsTo g (Metric.ball b s) W ∧
          D12Complex.BiholomorphicPair (Metric.ball b s) (g '' Metric.ball b s) g H) :
    Surjective (hm.restrict H W X) ∧ IsCoveringMap (hm.restrict H W X) := by
  let p := hm.restrict H W X
  have hball (b : X) : ∃ s, 0 < s ∧ Metric.closedBall (b : ℂ) s ⊆ X :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hX.mem_nhds b.property)
  have hloc : IsLocalHomeomorph p := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨s, hs, hsub⟩ := hball (p x)
    obtain ⟨g, hg, hmap, hpair⟩ :=
      hsheet (p x) s hs hsub x x.property (Metric.mem_ball_self hs)
    let D := Metric.ball (p x : ℂ) s
    let T := g '' D
    have hxT : (x : ℂ) ∈ T := ⟨H x, Metric.mem_ball_self hs, hg⟩
    have hTW : T ⊆ W := fun _ ⟨_, hz, he⟩ => he ▸ hmap hz
    refine ⟨Subtype.val ⁻¹' T, (hpair.2.1.1.preimage continuous_subtype_val).mem_nhds hxT, ?_⟩
    let e := D12Complex.PlanarEquivalences.biholomorphicPairHomeomorph hpair
    have hinc : IsOpenEmbedding (inclusion (Metric.ball_subset_closedBall.trans hsub)) :=
      IsOpenEmbedding.inclusion _ (Metric.isOpen_ball.preimage continuous_subtype_val)
    exact (hinc.comp e.symm.isOpenEmbedding).comp (subtypePreimageHomeomorph hTW).isOpenEmbedding
  have hcov : IsCoveringMap p := by
    intro b
    obtain ⟨s, hs, hsub⟩ := hball b
    let D := Metric.ball (b : ℂ) s
    let V : Set X := Subtype.val ⁻¹' D
    have hV : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
    apply evenlyCovered_of_sections hloc hV (Metric.mem_ball_self hs)
    let : PreconnectedSpace D :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball (b : ℂ) s).isPreconnected
    let e : V ≃ₜ D := subtypePreimageHomeomorph (Metric.ball_subset_closedBall.trans hsub)
    let : PreconnectedSpace V := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    intro a x he
    have hHa : H x = (a.1 : ℂ) := congrArg Subtype.val he
    have hxD : H x ∈ D := hHa ▸ a.property
    obtain ⟨g, hg, hmap, hpair⟩ := hsheet b s hs hsub x x.property hxD
    let γ : ContinuousMap V W :=
      ⟨fun y => ⟨g y.1, hmap y.property⟩, by
        apply Continuous.subtype_mk
        have hcont : ContinuousOn g D := fun z hz =>
          (hpair.1.2 z hz).continuousAt.continuousWithinAt
        exact hcont.domRestrict.comp
          (subtypePreimageHomeomorph (Metric.ball_subset_closedBall.trans hsub)).continuous⟩
    have hγ₀ : γ a = x := by
      apply Subtype.ext
      change g (a.1 : ℂ) = x
      rw [← hHa, hg]
    have hγp : p ∘ γ = Subtype.val := by
      funext y
      exact Subtype.ext (hpair.2.2.2.2.1 y.property)
    refine ⟨γ, ⟨hγ₀, hγp⟩, ?_⟩
    rintro η ⟨hη₀, hηp⟩
    exact ContinuousMap.ext fun y => congr_fun
      ((T2Space.isSeparatedMap p).eq_of_comp_eq hloc.isLocallyInjective η.continuous
        γ.continuous (hηp.trans hγp.symm) a (hη₀.trans hγ₀.symm)) y
  have hcl : IsClosed (range p) := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro b hb
    obtain ⟨s, hs, hsub⟩ := hball b
    refine mem_of_superset ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (Metric.mem_ball_self (x := (b : ℂ)) hs)) ?_
    intro y hy hy'
    obtain ⟨x, rfl⟩ := hy'
    obtain ⟨g, -, hmap, hpair⟩ := hsheet b s hs hsub x x.property hy
    have hbD := Metric.mem_ball_self (x := (b : ℂ)) hs
    exact hb ⟨⟨g b, hmap hbD⟩, Subtype.ext (hpair.2.2.2.2.1 hbD)⟩
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hconn.2
  have hrange : range p = univ := IsClopen.eq_univ
    ⟨hcl, by simpa using hloc.isOpenMap univ isOpen_univ⟩
    (by obtain ⟨x, hx⟩ := hW; exact ⟨p ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩)
  exact ⟨range_eq_univ.mp hrange, hcov⟩

/-- Inverse continuation covers the component containing the initial image. -/
private theorem limitCover_on_cutoffComponent
    (hboundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {a : ℂ} {i : ℕ → ℕ} {z : ℂ} {ρ : ℝ} {G : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (hρ : 0 < ρ) (δ : PositiveRational)
    (hcut : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r (δ.1 : ℝ) n) :
    let A := connectedComponentIn (regularLocus U r μ) a
    let D := Metric.ball z ρ
    let X := (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ
    D ⊆ A →
    (∃ x ∈ D, ∃ y ∈ D, G x ≠ G y) →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) G →
    ∃ (W : Set ℂ) (H : ℂ → ℂ),
      IsOpen W ∧ IsConnected W ∧ D ⊆ W ∧ EqOn H G D ∧
      PlaneHolomorphicCover W (connectedComponentIn X (G z)) H ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W (rescaledIterate c r i) H ∧
      MapsTo H (W ∩ A) (regularLocus U r μ) := by
  intro A D X hDA hnc hG
  let : NeBot (freeFilter U) := U.1.neBot
  have hc : c ≠ 0 := hreg.1.1
  let F := rescaledIterate c r i
  let V := convergenceLocus U F X
  have hXopen : IsOpen X := isOpen_cutoffComplement c U r δ.1
  have hRX : regularLocus U r μ ⊆ X :=
    regularLocus_subset_cutoffComplement (hboundary c μ Γ U r hreg hΓ hr).1 δ
  have hz : z ∈ D := Metric.mem_ball_self hρ
  have hDpre : IsPreconnected D := (convex_ball z ρ).isPreconnected
  have hDdom : D12Complex.IsDomain D := ⟨⟨z, hz⟩, Metric.isOpen_ball, hDpre⟩
  obtain ⟨hGd, hGreg, -⟩ := rescaledIterate_preserves_regularField c U r i
    (Specs.YeChenExp.Julia.J c) D μ G hc hr hreg.1.2.2.2 hDdom hnc hG
  have hDV : D ⊆ V := fun x hx =>
    ⟨D, G, hx, hG, hGd, fun y hy =>
      hRX ((hGreg y hy).mp (connectedComponentIn_subset _ _ (hDA hy)))⟩
  obtain ⟨H, hH, hHd, hm⟩ := convergenceLocus_limit U F X hG.2.1
  let W := connectedComponentIn V z
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hDW : D ⊆ W := hDpre.subset_connectedComponentIn hz hDV
  have hzW : z ∈ W := hDW hz
  have hWopen : IsOpen W := hH.1.1.connectedComponentIn
  have hWconn : IsConnected W := ⟨⟨z, hzW⟩, isPreconnected_connectedComponentIn⟩
  have hHW : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W F H :=
    ⟨⟨hWopen, fun y hy => hH.1.2 y (hWV hy)⟩, hH.2.1,
      fun _ hK hKW => hH.2.2 hK (hKW.trans hWV)⟩
  have hEq : EqOn H G D :=
    fun _ hx => tendsto_nhds_unique (limit_at_point hHW (hDW hx)) (limit_at_point hG hx)
  have hWnc : ∃ x ∈ W, ∃ y ∈ W, H x ≠ H y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    exact ⟨x, hDW hx, y, hDW hy, by rwa [hEq hx, hEq hy]⟩
  have hsheet : ∀ b s, 0 < s → Metric.closedBall b s ⊆ X →
      ∀ x ∈ W, H x ∈ Metric.ball b s →
        ∃ g : ℂ → ℂ, g (H x) = x ∧ MapsTo g (Metric.ball b s) W ∧
          D12Complex.BiholomorphicPair (Metric.ball b s) (g '' Metric.ball b s) g H := by
    intro b s hs hsub x hx hxD
    obtain ⟨g, hg, hgx, hgV, hpair⟩ :=
      inverse_sheet_at hc hr hcut hH (hWV hx) (hHd x (hWV hx)) hxD hsub
    have hpre : IsPreconnected (g '' Metric.ball b s) :=
      (convex_ball b s).isPreconnected.image _ (fun y hy =>
        (hg.1.2 y hy).continuousAt.continuousWithinAt)
    have himageV : g '' Metric.ball b s ⊆ V := fun _ ⟨y, hy, hye⟩ => hye ▸ hgV hy
    have hximage : x ∈ g '' Metric.ball b s := ⟨H x, hxD, hgx⟩
    have hsubW : g '' Metric.ball b s ⊆ W := by
      change g '' Metric.ball b s ⊆ connectedComponentIn V z
      rw [connectedComponentIn_eq hx]
      exact hpre.subset_connectedComponentIn hximage himageV
    exact ⟨g, hgx, fun y hy => hsubW (mem_image_of_mem _ hy), hpair⟩
  let Y := connectedComponentIn X (G z)
  have hmark : G z ∈ H '' W := ⟨z, hzW, hEq hz⟩
  have himageX : H '' W ⊆ X := (hm.mono_left hWV).image_subset
  have hYopen : IsOpen Y := hXopen.connectedComponentIn
  have hYconn : IsConnected Y := isConnected_connectedComponentIn_iff.mpr (himageX hmark)
  have hHcont : ContinuousOn H W :=
    fun y hy => (hHW.1.2 y hy).continuousAt.continuousWithinAt
  have hmY : MapsTo H W Y :=
    fun y hy => (hWconn.2.image H hHcont).subset_connectedComponentIn hmark
      himageX (mem_image_of_mem H hy)
  obtain ⟨hsurj, hcov⟩ := covering_of_disk_sections hYopen hYconn hWconn.1 hmY
    (fun b s hs hsub => hsheet b s hs (hsub.trans (connectedComponentIn_subset _ _)))
  have hcover := Cover.plane_cover_of_noncritical hYopen ⟨hHW.1, fun y hy => hHd y (hWV hy)⟩
    hmY hsurj hcov
  have hWdom : D12Complex.IsDomain W := ⟨hWconn.1, hWopen, hWconn.2⟩
  obtain ⟨-, hregW, -⟩ := rescaledIterate_preserves_regularField c U r i
    (Specs.YeChenExp.Julia.J c) W μ H hc hr hreg.1.2.2.2 hWdom hWnc hHW
  exact ⟨W, H, hWopen, hWconn, hDW, hEq, hcover, hHW,
    fun y hy => (hregW y hy.1).mp (connectedComponentIn_subset _ _ hy.2)⟩

/-- For a fixed admissible cutoff, the full covering exists exactly when its
target is connected. Inverse continuation supplies the sufficiency direction. -/
private theorem limitCover_at_cutoff_iff_connected
    (hboundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {a : ℂ} {i : ℕ → ℕ} {z : ℂ} {ρ : ℝ} {G : ℂ → ℂ}
    (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hΓ : Specs.YeChenExp.CPuzzleDef.PuzzleBoundary c Γ)
    (hr : IsScale U r) (hρ : 0 < ρ) (δ : PositiveRational)
    (hcut : ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r (δ.1 : ℝ) n) :
    let A := connectedComponentIn (regularLocus U r μ) a
    let D := Metric.ball z ρ
    let X := (insert 0 (cutoffSingularSet c U r (δ.1 : ℝ)))ᶜ
    D ⊆ A →
    (∃ x ∈ D, ∃ y ∈ D, G x ≠ G y) →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) G →
    (IsConnected X ↔ ∃ (W : Set ℂ) (H : ℂ → ℂ),
      IsOpen W ∧ IsConnected W ∧ D ⊆ W ∧ EqOn H G D ∧
      PlaneHolomorphicCover W X H ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W (rescaledIterate c r i) H ∧
      MapsTo H (W ∩ A) (regularLocus U r μ)) := by
  intro A D X hDA hnc hG
  constructor
  · intro hX
    obtain ⟨W, H, hWopen, hWconn, hDW, hEq, hcover, hHW, hmap⟩ :=
      limitCover_on_cutoffComponent hboundary hreg hΓ hr hρ δ hcut hDA hnc hG
    have hzD : z ∈ D := Metric.mem_ball_self hρ
    have hGzX : G z ∈ X := by
      obtain ⟨hm, -⟩ := hcover.2.2.1
      rw [← hEq hzD]
      exact connectedComponentIn_subset _ _ (hm (hDW hzD))
    rw [hX.2.connectedComponentIn hGzX] at hcover
    exact ⟨W, H, hWopen, hWconn, hDW, hEq, hcover, hHW, hmap⟩
  · rintro ⟨W, H, -, hWconn, -, -, hcover, hHW, -⟩
    obtain ⟨hm, hsurj, -⟩ := hcover.2.2.1
    have hcont : ContinuousOn H W := fun x hx =>
      (hHW.1.2 x hx).continuousAt.continuousWithinAt
    have himage : H '' W = X := by
      refine (hm.image_subset).antisymm ?_
      intro y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨x, x.property, congrArg Subtype.val hx⟩
    exact himage ▸ hWconn.image H hcont

/-- Connectedness of the cutoff complement upgrades the component cover to the
full covering in Appendix F.2. -/
private theorem limitCover_of_countable_cutoffs
    (hboundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type)
    (hcount : ∀ (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
      Specs.YeChenExp.MRegime.MRegime c μ → IsScale U r →
        ∀ δ : PositiveRational, (cutoffSingularSet c U r (δ.1 : ℝ)).Countable) :
    Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type := by
  intro c μ Γ U r a i z ρ G hreg hΓ hr ha hi hip hρ A D hDA hnc hG
  obtain ⟨δ, hcut⟩ := effectiveTime_le_rationalCutoff hreg.2 hr hi
  refine ⟨δ, hcut, (limitCover_at_cutoff_iff_connected hboundary
    hreg hΓ hr hρ δ hcut hDA hnc hG).mp ?_⟩
  exact (isPathConnected_cutoffComplement_of_countable (hcount c μ U r hreg hr δ)).isConnected

/-- Appendix F.2, conditional on the countability of cutoff singular sets and
the disjointness of the regular locus from their closure with zero adjoined. -/
theorem rescaledIterate_limitCover_conditional
    (h153 : Specs.YeChenExp.M153.countability_and_exclusion_of_identity_limits_type)
    (hboundary : Specs.YeChenExp.MRegularBoundary.regularLocus_disjoint_closedSingularSet_type) :
    Specs.YeChenExp.MLimitSheets.rescaledIterate_limitCover_type :=
  limitCover_of_countable_cutoffs hboundary fun c μ U r hreg hr δ => by
    have hδ : 0 < (δ.1 : ℝ) := by exact_mod_cast δ.2
    exact (h153 c μ U r hreg hr).2.1 _ hδ

end YeChenExp

theorem _root_.«YeChenExp».«rescaledIterate_limitCover» : _root_.«Specs».«YeChenExp».«MLimitSheets».«rescaledIterate_limitCover_type» :=
  @_root_.«YeChenExp».«rescaledIterate_limitCover_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«regularLocus_disjoint_closedSingularSet»)
