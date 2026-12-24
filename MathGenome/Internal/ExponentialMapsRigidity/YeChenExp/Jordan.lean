import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Jordan
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.IndentedHalfDisk
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology D12Complex
open scoped unitInterval ContDiff BigOperators
open Specs.YeChenExp.Jordan
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open Specs.YeChenExp.Winding (ComplexCurve turn)
open D12Complex.IndentedHalfDisk (pathCycle pathCycle_trace pathCycle_index)

namespace YeChenExp

private theorem trace_eq_range {p : PiecewiseC1Path} {γ : ComplexCurve}
    (ha : p.path.a = 0) (hb : p.path.b = 1) (hp : ∀ t : I, p t = γ t) :
    p.trace = range γ := by
  change p '' Icc p.path.a p.path.b = range γ
  rw [ha, hb]
  ext z
  exact ⟨fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, (hp ⟨t, ht⟩).symm.trans he⟩,
    fun ⟨t, ht⟩ => ⟨t, t.2, (hp t).trans ht⟩⟩

private theorem cycle_index_eq_winding (p : PiecewiseC1Path) (hc : p.IsClosed)
    {z : ℂ} (hz : z ∉ p.trace) :
    (pathCycle p hc).index z = (winding (affineTraversal p.path) z : ℂ) := by
  rw [IntegralCycle.index_eq_integral _ _ (by simpa using hz),
    IndentedHalfDisk.pathCycle_integral, winding_integral p z hc hz]
  rfl

/-- A closed continuous traversal has smooth polynomial approximants fixing both endpoints. -/
private theorem smooth_close_loop (γ : ComplexCurve) (hc : γ 1 = γ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PiecewiseC1Path, p.path.a = 0 ∧ p.path.b = 1 ∧ p.IsClosed ∧
      ∀ t : I, dist (p t) (γ t) < ε := by
  have hev := (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform γ)) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let n := N + 1
  have hn : n ≠ 0 := by simp [n]
  have hdist := hN n (by simp [n])
  let p : ℝ → ℂ := fun x => ∑ j : Fin (n + 1),
    ((n.choose j : ℝ) * x ^ (j : ℕ) * (1 - x) ^ (n - j)) •
      γ (bernstein.z j)
  have hp : ContDiff ℝ 1 p := by unfold p; fun_prop
  have he (t : I) : p t = bernsteinApproximation n γ t := by
    simp only [p, bernsteinApproximation.apply, bernstein_apply]
  let q : ComplexPath := ⟨0, 1, zero_le_one, p, hp.continuous.continuousOn⟩
  refine ⟨⟨q, ⟨C1Partition.single q hp.contDiffOn⟩⟩, rfl, rfl, ?_, ?_⟩
  · change p (1 : ℝ) = p (0 : ℝ)
    have h₁ := he (1 : I)
    have h₀ := he (0 : I)
    rw [bernsteinApproximation.apply_one hn] at h₁
    rw [bernsteinApproximation.apply_zero] at h₀
    exact h₁.trans (hc.trans h₀.symm)
  · intro t
    change dist (p t) (γ t) < ε
    rw [he]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hdist

private def straightHomotopy (γ δ : ComplexCurve) : C(I × I, ℂ) :=
  ⟨fun p => γ p.1 + (p.2 : ℝ) • (δ p.1 - γ p.1), by fun_prop⟩

private theorem straightHomotopy_stays (γ δ : ComplexCurve) {ε : ℝ}
    (hδ : ∀ t, dist (δ t) (γ t) < ε) :
    ∀ q, straightHomotopy γ δ q ∈ Metric.thickening ε (range γ) := by
  intro q
  refine Metric.mem_thickening_iff.mpr ⟨γ q.1, mem_range_self _, ?_⟩
  rw [dist_eq_norm]
  change ‖γ q.1 + (q.2 : ℝ) • (δ q.1 - γ q.1) - γ q.1‖ < ε
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg q.2.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) q.2.2.2).trans_lt
    (by simpa only [dist_eq_norm] using hδ q.1)

private theorem winding_straight (γ δ : ComplexCurve) (hγ : γ 1 = γ 0)
    (hδ : δ 1 = δ 0) (z : ℂ) (hz : ∀ q, straightHomotopy γ δ q ≠ z) :
    winding γ z = winding δ z := by
  apply winding_homotopy γ δ z (straightHomotopy γ δ) hz
  · intro s
    change γ 1 + (s : ℝ) • (δ 1 - γ 1) = γ 0 + (s : ℝ) • (δ 0 - γ 0)
    rw [hγ, hδ]
  · intro t
    change γ t + (0 : ℝ) • (δ t - γ t) = _
    simp
  · intro t
    change γ t + (1 : ℝ) • (δ t - γ t) = _
    simp

private theorem winding_sub_target (γ δ : ComplexCurve) (w : ℂ)
    (hγ : γ 1 = γ 0) (hδ : δ 1 = δ 0) (he : ∀ t, δ t = γ t - w)
    (hw : ∀ t, γ t ≠ w) :
    winding δ 0 = winding γ w := by
  obtain ⟨L, ⟨_, hL⟩, _⟩ := logContinuation γ w (Complex.log (γ 0 - w)) hw
    (Complex.exp_log (sub_ne_zero.mpr (hw 0)))
  have hL' : IsLogLift δ 0 L := by
    intro t
    rw [he, sub_zero]
    exact hL t
  have h := (winding_log_jump δ 0 L hδ hL').symm.trans (winding_log_jump γ w L hγ hL)
  have hturn : turn ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact_mod_cast (mul_right_cancel₀ hturn h)

private theorem image_cycle_winding {p : PiecewiseC1Path} (hc : p.IsClosed)
    (ha : p.path.a = 0) (hb : p.path.b = 1)
    {Ω : Set ℂ} {f : ℂ → ℂ} {w : ℂ} (hf : HolomorphicOn Ω f)
    (htrace : p.trace ⊆ Ω) (hw : ∀ z ∈ p.trace, f z ≠ w)
    (hfc : ContinuousOn f (range (affineTraversal p.path))) :
    (pathCycle p hc).integral
        (Specs.D12Complex.Ch09.LogarithmicDerivative.Objects.coefficient
          (sphereFinite ∘ fun z => f z - w)) /
      (2 * (Real.pi : ℂ) * Complex.I) =
      (winding (imageTraversal (affineTraversal p.path) f hfc) w : ℂ) := by
  let F := sphereFinite ∘ fun z => f z - w
  have hg : HolomorphicOn Ω (fun z => f z - w) := ⟨hf.1, fun z hz => (hf.2 z hz).sub_const w⟩
  let Γ := pathCycle p hc
  have hΓ : Γ.trace = p.trace := pathCycle_trace _ _
  obtain ⟨g, hgEq, Δ, hΔ, h0, heq⟩ := ArgumentPrinciple.image_index Ω F Γ
    (Rouche.meromorphic_of_holomorphic hg) (hΓ ▸ htrace)
    (fun z hz => ⟨fun h => hw z (hΓ ▸ hz) (sub_eq_zero.mp (OnePoint.coe_injective h)),
      OnePoint.coe_ne_infty _⟩)
  have hp : p ∈ Γ.chain.support := by simp [Γ, pathCycle, IntegralCycle.chain]
  obtain ⟨hga, hgb, hge⟩ := hgEq p hp
  have hgc : (g p).IsClosed := Δ.property (g p) (by
    change g p ∈ Δ.chain.support
    rw [hΔ]
    simp [Γ, pathCycle, IntegralCycle.chain])
  have hΔ' : Δ = pathCycle (g p) hgc := by
    apply Subtype.ext
    change Δ.chain = _
    rw [hΔ]
    simp [Γ, pathCycle, IntegralCycle.chain]
  rw [hΔ', pathCycle_trace] at h0
  rw [heq, hΔ', cycle_index_eq_winding _ _ h0]
  congr 1
  let δ := affineTraversal (g p).path
  let η := imageTraversal (affineTraversal p.path) f hfc
  have hη (t : I) : η t = f (p t) := by
    change f (p (p.path.a + (p.path.b - p.path.a) * (t : ℝ))) = f (p t)
    simp [ha, hb]
  have hδ (t : I) : δ t = η t - w := by
    change g p ((g p).path.a + ((g p).path.b - (g p).path.a) * (t : ℝ)) = _
    simpa [hga, hgb, ha, hb, F, scalarFinitePart, finiteCoordinate_sphereFinite, hη] using hge t
  have hpc : p 1 = p 0 := by
    simpa only [PiecewiseC1Path.IsClosed, ComplexPath.IsClosed, ComplexPath.target,
      ComplexPath.source, ha, hb] using hc
  have hηc : η 1 = η 0 := by
    rw [hη, hη]
    exact congrArg f hpc
  exact winding_sub_target η δ w hηc (by rw [hδ, hδ, hηc]) hδ
    (fun t => hη t ▸ hw _ ⟨t, by simp [ha, hb], rfl⟩)

theorem boundaryArgumentPrinciple : boundaryArgumentPrinciple_type := by
  classical
  intro γ D Ω f k w hc hD hb hfront hcl hf hk hinside hout havoid
  have htrace : range γ ⊆ Ω := by
    rw [← hfront]
    exact frontier_subset_closure.trans hcl
  let V := Ω ∩ f ⁻¹' ({w}ᶜ : Set ℂ)
  have hfcont : ContinuousOn f Ω := fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt
  have hV : IsOpen V := hfcont.isOpen_inter_preimage hf.1 isClosed_singleton.isOpen_compl
  have hγV : range γ ⊆ V := fun z hz => ⟨htrace hz, havoid z hz⟩
  obtain ⟨ε, hε, hthick⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open hV hγV
  obtain ⟨p, ha, hbp, hpclosed, hpdist⟩ := smooth_close_loop γ hc hε
  let δ := affineTraversal p.path
  have hp (t : I) : p t = δ t := by
    change p t = p (p.path.a + (p.path.b - p.path.a) * (t : ℝ))
    simp [ha, hbp]
  have hδc : δ 1 = δ 0 := by
    rw [← hp, ← hp]
    change p (1 : ℝ) = p (0 : ℝ)
    simpa only [PiecewiseC1Path.IsClosed, ComplexPath.IsClosed, ComplexPath.target,
      ComplexPath.source, ha, hbp] using hpclosed
  have hδtr : p.trace = range δ := trace_eq_range ha hbp hp
  let H := straightHomotopy γ δ
  have hH (q : I × I) : H q ∈ V :=
    hthick (straightHomotopy_stays γ δ (ε := ε) (by simpa only [← hp] using hpdist) q)
  have hδV (t : I) : δ t ∈ V := by
    simpa [H, straightHomotopy] using hH (t, 1)
  let Γ := pathCycle p hpclosed
  have hΓV : Γ.trace ⊆ V := by
    rw [pathCycle_trace, hδtr]
    rintro _ ⟨t, rfl⟩
    exact hδV t
  have hΓΩ : Γ.trace ⊆ Ω := fun z hz => (hΓV hz).1
  have hind (a : ℂ) (haz : a ∉ V) : Γ.index a = (Specs.YeChenExp.Winding.winding γ a : ℂ) := by
    have hmiss : a ∉ p.trace := by simpa [Γ] using (fun h => haz (hΓV h))
    rw [cycle_index_eq_winding p hpclosed hmiss]
    exact_mod_cast (winding_straight γ δ hc hδc a (fun q h => haz (h ▸ hH q))).symm
  have hΓout : ∀ a ∉ Ω, Γ.index a = 0 := by
    intro a ha
    rw [hind a (fun hz => ha hz.1), hout a (fun hz => ha (hcl hz)), Int.cast_zero]
  let F := sphereFinite ∘ fun z => f z - w
  have hg : HolomorphicOn Ω (fun z => f z - w) :=
    ⟨hf.1, fun z hz => (hf.2 z hz).sub_const w⟩
  have hF := Rouche.meromorphic_of_holomorphic hg
  have hFfin (a : ℂ) : F a ≠ sphereInfty := OnePoint.coe_ne_infty _
  have hFzero (a : ℂ) : F a = sphereFinite 0 ↔ f a = w :=
    ⟨fun h => sub_eq_zero.mp (OnePoint.coe_injective h),
      fun h => congrArg sphereFinite (sub_eq_zero.mpr h)⟩
  have hreg : ∀ z ∈ Γ.trace, F z ≠ sphereFinite 0 ∧ F z ≠ sphereInfty :=
    fun z hz => ⟨fun he => (hΓV hz).2 ((hFzero z).mp he), hFfin z⟩
  obtain ⟨horders, hfinite, heq⟩ :=
    ArgumentPrinciple.argument_principle Ω F Γ hF hΓΩ hreg hΓout
      (fun _ ha hi => Rouche.component_nonzero_of_trace Γ hf.1 hΓΩ hΓout
        F (sphereFinite 0) (fun z hz => (hreg z hz).1) ha hi)
  let W := ArgumentPrinciple.weightedOrder F Γ
  have hweight (a : ℂ) (hi : Γ.index a ≠ 0) :
      W a = Γ.index a * (analyticOrderNatAt (fun z => f z - w) a : ℂ) ∧
        (W a ≠ 0 ↔ f a = w) := by
    have ha : a ∈ Ω := by by_contra hn; exact hi (hΓout a hn)
    obtain ⟨m, hm⟩ := horders a ha hi
    obtain ⟨hm0, ho, _⟩ := Rouche.holomorphic_signed_order hg ha hm
    have hmo : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hm0
    have hpos := (ArgumentPrinciple.order_classification Ω F hF a ha m hm).1
    have hh : W a = Γ.index a * (m : ℂ) := by
      simp [W, ArgumentPrinciple.weightedOrder, ArgumentPrinciple.order, hm]
    refine ⟨by rw [hh, ho, hmo], ?_⟩
    rw [hh, mul_ne_zero_iff, and_iff_right hi, Int.cast_ne_zero, ← hFzero a, hpos]
    omega
  have hmem (a : ℂ) : a ∈ hfinite.toFinset ↔ a ∈ D ∧ f a = w := by
    rw [hfinite.mem_toFinset, Function.mem_support]
    change W a ≠ 0 ↔ a ∈ D ∧ f a = w
    have hi0 : Γ.index a = 0 → W a = 0 := fun h => by
      simp [W, ArgumentPrinciple.weightedOrder, h]
    have hk0 : (k : ℂ) ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
    constructor
    · intro hWa
      have hi : Γ.index a ≠ 0 := fun h => hWa (hi0 h)
      have hz := (hweight a hi).2.mp hWa
      have hnotV : a ∉ V := fun h => h.2 hz
      have hac : a ∈ closure D := by
        by_contra hn
        exact hi (by rw [hind a hnotV, hout a hn, Int.cast_zero])
      refine ⟨?_, hz⟩
      by_contra hn
      have haf : a ∈ frontier D := by rw [frontier, hD.interior_eq]; exact ⟨hac, hn⟩
      exact havoid a (hfront ▸ haf) hz
    · rintro ⟨had, hz⟩
      have hi : Γ.index a = (k : ℂ) := by
        rw [hind a (fun h => h.2 hz), hinside _ had]
      exact (hweight a (by rwa [hi])).2.mpr hz
  let n := ∑ a ∈ hfinite.toFinset, analyticOrderNatAt (fun z => f z - w) a
  have hsum : (∑ᶠ a, W a) = (k : ℂ) * (n : ℂ) := by
    rw [finsum_eq_sum_of_support_subset _ (fun a ha => hfinite.mem_toFinset.mpr ha)]
    simp only [n, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨had, hz⟩ := (hmem a).mp ha
    have hi : Γ.index a = (k : ℂ) := by
      rw [hind a (fun h => h.2 hz), hinside _ had]
    have hn : Γ.index a ≠ 0 := by rw [hi]; rcases hk with rfl | rfl <;> norm_num
    change W a = _
    rw [(hweight a hn).1, hi]
  refine ⟨n, ⟨hfinite.toFinset, hmem, ?_, rfl⟩, ?_⟩
  · intro a ha
    by_contra! hn
    have hWa : W a ≠ 0 := hfinite.mem_toFinset.mp ha
    have hi : Γ.index a ≠ 0 := fun h => hWa (by simp [W, ArgumentPrinciple.weightedOrder, h])
    exact hWa (by rw [(hweight a hi).1, Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero])
  · intro hfc
    have hfδ : ContinuousOn f (range δ) := hfcont.mono (fun _ ⟨t, ht⟩ => ht ▸ (hδV t).1)
    have hcount := image_cycle_winding hpclosed ha hbp hf
      (pathCycle_trace p hpclosed ▸ hΓΩ)
      (fun z hz => (hΓV (pathCycle_trace p hpclosed ▸ hz)).2) hfδ
    have hsum' : (∑ᶠ a, ArgumentPrinciple.weightedOrder F Γ a) =
        (k : ℂ) * (n : ℂ) := hsum
    change Γ.integral (LogarithmicDerivative.coefficient F) / _ =
      (winding (imageTraversal δ f hfδ) w : ℂ) at hcount
    rw [heq, hsum'] at hcount
    let Hf : C(I × I, ℂ) := ⟨f ∘ H, hfcont.comp_continuous H.continuous
      (fun q => (hH q).1)⟩
    have him := winding_homotopy (imageTraversal γ f hfc) (imageTraversal δ f hfδ) w Hf
      (fun q => (hH q).2) (fun s => by
        change f (γ 1 + (s : ℝ) • (δ 1 - γ 1)) = f (γ 0 + (s : ℝ) • (δ 0 - γ 0))
        rw [hc, hδc])
      (fun t => by change f (γ t + (0 : ℝ) • (δ t - γ t)) = f (γ t); simp)
      (fun t => by change f (γ t + (1 : ℝ) • (δ t - γ t)) = f (δ t); simp)
    change winding (imageTraversal γ f hfc) w = _
    rw [him]
    exact_mod_cast hcount.symm

private theorem count_zero {D : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (h : PreimageCount D f w 0) : ∀ z ∈ D, f z ≠ w := by
  obtain ⟨S, hS, hpos, hsum⟩ := h
  intro z hz he
  have hzS := (hS z).mpr ⟨hz, he⟩
  have hle := Finset.single_le_sum (f := fun p => analyticOrderNatAt (fun v => f v - w) p)
    (fun i _ => Nat.zero_le _) hzS
  have hpositive := hpos z hzS
  omega

private theorem count_one {D : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (h : PreimageCount D f w 1) : ∃! z, z ∈ D ∧ f z = w := by
  classical
  obtain ⟨S, hS, hpos, hsum⟩ := h
  have hne : S.Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hsum
    omega
  obtain ⟨z, hz⟩ := hne
  refine ⟨z, (hS z).mp hz, ?_⟩
  intro y hy
  by_contra hne
  have hyS := (hS y).mpr hy
  have hle : (∑ v ∈ ({y, z} : Finset ℂ), analyticOrderNatAt (fun p => f p - w) v) ≤
      ∑ v ∈ S, analyticOrderNatAt (fun p => f p - w) v :=
    Finset.sum_le_sum_of_subset (by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hyS
      · exact Finset.mem_singleton.mp hv ▸ hz)
  rw [Finset.sum_pair hne] at hle
  have h1 := hpos z hz
  have h2 := hpos y hyS
  omega

/-- A count of one supplies both the unique preimage and its simple order. -/
theorem preimageCount_one {D : Set ℂ} {f : ℂ → ℂ} {w : ℂ}
    (h : PreimageCount D f w 1) :
    ∃ z ∈ D, f z = w ∧ analyticOrderNatAt (fun p => f p - w) z = 1 ∧
      ∀ y ∈ D, f y = w → y = z := by
  classical
  obtain ⟨z, hz, huniq⟩ := count_one h
  obtain ⟨S, hS, _, hsum⟩ := h
  have hsingleton : S = {z} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(hS z).mpr hz, fun y hy => huniq y ((hS y).mp hy)⟩
  rw [hsingleton, Finset.sum_singleton] at hsum
  exact ⟨z, hz.1, hz.2, hsum.symm, fun y hy he => huniq y ⟨hy, he⟩⟩

open Specs.YeChenExp.JordanSides (ParameterCircle lift)
open D13Unified.Ch21.IndexProperties (Loop circleLoop index period circle_trace
  index_zero_outside_ball circle_parameter_eq period_ne_zero)
open D13Unified.Ch21.IndexJump (local_index_difference_limit local_avoids_normal_references
  index_eq_of_scaled_displacement index_constant_on_preconnected)
open private crossing_near_midpoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides

/-- A continuous loop with one transverse crossing of the imaginary axis at zero
has two nearby normal reference points whose indices differ by one. -/
private theorem transverse_jump (α : Loop) (l m r : I)
    (hl : l < m) (hr : m < r) (hm : α m = 0)
    (hunique : ∀ t : I, α t = 0 → t = m)
    (haxis : ∀ t ∈ Icc l r, (α t).re = 0 → t = m)
    (hleft : (α l).re < 0) (hright : 0 < (α r).re) :
    ∃ ε : ℝ, 0 < ε ∧ ((ε : ℂ) * Complex.I) ∉ range α ∧
      (-((ε : ℂ) * Complex.I)) ∉ range α ∧
      index α ((ε : ℂ) * Complex.I) - index α (-((ε : ℂ) * Complex.I)) = 1 := by
  let T : Set I := Icc 0 l ∪ Icc r 1
  let K := α '' T
  have hK : IsCompact K := (isCompact_Icc.union isCompact_Icc).image α.map.continuous
  have hzero : (0 : ℂ) ∈ Kᶜ := by
    rintro ⟨t, ht, hz⟩
    rcases hunique t hz with rfl
    exact ht.elim (fun h => hl.not_ge h.2) (fun h => hr.not_ge h.1)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 hzero
  have htend := local_index_difference_limit α l m r hl hr hm hunique haxis hleft hright
  have hnear := (Metric.tendsto_nhds.mp htend) ‖period‖ (norm_pos_iff.mpr period_ne_zero)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < ε₀ :=
    (show ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < ε₀ from Iio_mem_nhds hε₀).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨hεnear, hε⟩, hεlt⟩ := ((hnear.and hpositive).and hsmall).exists
  change 0 < ε at hε
  have hav (t : I) : α t ≠ (ε : ℂ) * Complex.I ∧ α t ≠ -((ε : ℂ) * Complex.I) := by
    by_cases ht : t ∈ Icc l r
    · obtain ⟨h₁, h₂⟩ := local_avoids_normal_references hm haxis hε t ht
      exact ⟨sub_ne_zero.mp h₁, fun h => h₂ (by rw [h, neg_add_cancel])⟩
    · have ht' : t ∈ T := by
        by_cases htl : t ≤ l
        · exact Or.inl ⟨t.2.1, htl⟩
        · exact Or.inr ⟨le_of_not_ge (fun htr => ht ⟨(not_le.mp htl).le, htr⟩), t.2.2⟩
      have h₁ : ((ε : ℂ) * Complex.I) ∈ Kᶜ := hball (by
        simpa [Metric.mem_ball, dist_zero_right, norm_mul, abs_of_pos hε] using hεlt)
      have h₂ : (-((ε : ℂ) * Complex.I)) ∈ Kᶜ := hball (by
        simpa [Metric.mem_ball, dist_zero_right, norm_mul, abs_of_pos hε] using hεlt)
      exact ⟨fun h => h₁ ⟨t, ht', h⟩, fun h => h₂ ⟨t, ht', h⟩⟩
  refine ⟨ε, hε, fun ⟨t, ht⟩ => (hav t).1 ht, fun ⟨t, ht⟩ => (hav t).2 ht, ?_⟩
  let j := index α ((ε : ℂ) * Complex.I) - index α (-((ε : ℂ) * Complex.I))
  change dist ((j : ℂ) * period) period < ‖period‖ at hεnear
  have hdist : ‖((j - 1 : ℤ) : ℂ)‖ < 1 := by
    have h : ((j : ℂ) * period - period) = ((j - 1 : ℤ) : ℂ) * period := by push_cast; ring
    rw [dist_eq_norm, h, norm_mul] at hεnear
    have hp : 0 < ‖period‖ := norm_pos_iff.mpr period_ne_zero
    apply (mul_lt_mul_iff_right₀ hp).mp
    simpa only [one_mul, mul_one, mul_comm ‖period‖ _] using hεnear
  have hreal : |((j - 1 : ℤ) : ℝ)| < 1 := by simpa only [Complex.norm_intCast] using hdist
  have hlo : (-1 : ℤ) < j - 1 := by exact_mod_cast (abs_lt.mp hreal).1
  have hhi : j - 1 < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hreal).2
  change j = 1
  omega

private theorem circle_index_jump (c : C(ParameterCircle, ℂ))
    (hinj : Function.Injective c) (hreg : HasRegularPoint c) :
    ∃ p q, p ∉ range c ∧ q ∉ range c ∧
      index (circleLoop c) p - index (circleLoop c) q = 1 := by
  obtain ⟨t, hdiff, hd⟩ := hreg
  let a : ℝ := 1 / 2
  let s := t - a
  let m : I := ⟨a, by constructor <;> norm_num [a]⟩
  let d := deriv (lift c) t
  let z := lift c t
  let b : C(ParameterCircle, ℂ) :=
    ⟨fun x => c (x + (s : ParameterCircle)), c.continuous.comp (continuous_id.add continuous_const)⟩
  let β := circleLoop b
  let α : Loop := ⟨⟨fun x => d⁻¹ * (β x - z),
    continuous_const.mul (β.map.continuous.sub continuous_const)⟩,
    congrArg (fun y => d⁻¹ * (y - z)) β.closed⟩
  have hb (x : ℝ) : lift b x = lift c (x + s) := by
    simp only [lift, b, ContinuousMap.coe_mk, AddCircle.coe_add]
  have ha : a + s = t := by dsimp [s]; ring
  have hz : α m = 0 := by
    change d⁻¹ * (lift b a - z) = 0
    rw [hb, ha]
    simp [z]
  have hu (x : I) (hx : α x = 0) : x = m := by
    change d⁻¹ * (b (x : ℝ) - z) = 0 at hx
    have he : b (x : ℝ) = b (a : ℝ) := by
      change lift b (x : ℝ) = lift b a
      rw [hb, hb, ha]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (inv_ne_zero hd))
    have hbInj : Function.Injective b := fun _ _ h => add_right_cancel (hinj h)
    obtain ⟨k, hk⟩ := (circle_parameter_eq (x : ℝ) a).mp (hbInj he)
    have hk' : (x : ℝ) = 1 / 2 + (k : ℝ) := hk
    have hlow : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by
        have hx0 := unitInterval.nonneg x
        linarith)
    have hhigh : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by
        have hx1 := unitInterval.le_one x
        linarith)
    have hk0 : k = 0 := by omega
    exact Subtype.ext (by simpa [m, hk0] using hk)
  let G (x : ℝ) := (d⁻¹ * (lift b x - z)).re
  have hDeriv : HasDerivAt G 1 a := by
    have h₁ : HasDerivAt (lift b) d a := by
      have h := hdiff.hasDerivAt.scomp_of_eq a ((hasDerivAt_id a).add_const s) ha.symm
      rwa [one_smul, show (lift c ∘ fun x => id x + s) = lift b by funext x; exact (hb x).symm] at h
    have h₂ := (h₁.sub_const z).const_mul d⁻¹
    rw [inv_mul_cancel₀ hd] at h₂
    simpa [G, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt a h₂
  obtain ⟨l, r, hl₀, hl, hr, hr₁, hleft, hright, haxis⟩ :=
    crossing_near_midpoint hDeriv (by norm_num) (show G a = 0 by
      change (α m).re = 0
      rw [hz, Complex.zero_re])
  let lI : I := ⟨l, hl₀, by linarith⟩
  let rI : I := ⟨r, by linarith, hr₁⟩
  obtain ⟨ε, hε, hp, hn, hjump⟩ := transverse_jump α lI m rI hl hr hz hu
    (fun x hx he => Subtype.ext (haxis x ⟨hx.1, hx.2⟩ he)) hleft hright
  let p := z + d * ((ε : ℂ) * Complex.I)
  let q := z + d * (-((ε : ℂ) * Complex.I))
  have hRange : range β = range c := by
    rw [circle_trace]
    change range (c ∘ fun x : ParameterCircle => x + (s : ParameterCircle)) = range c
    rw [range_comp, (add_right_surjective (s : ParameterCircle)).range_eq, image_univ]
  have hscale (v : ℂ) (x : I) : α x - v = d⁻¹ * (β x - (z + d * v)) := by
    change d⁻¹ * (β x - z) - v = _
    have hs : d⁻¹ * (d * v) = v := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    rw [mul_sub d⁻¹ (β x) (z + d * v), mul_add, hs]
    ring
  have htransport (v : ℂ) (hv : v ∉ range α) :
      z + d * v ∉ range c ∧ index α v = index (circleLoop c) (z + d * v) := by
    have havoid (x : I) : β x ≠ z + d * v := fun he => hv ⟨x, by
      have h := hscale v x
      rw [he, sub_self, mul_zero] at h
      exact sub_eq_zero.mp h⟩
    have hmiss : z + d * v ∉ range c := fun h => by
      obtain ⟨x, hx⟩ := hRange.symm ▸ h
      exact havoid x hx
    let H : C(I × I, ℂ) := ⟨fun u => lift c ((u.2 : ℝ) + (u.1 : ℝ) * s), by
      apply c.continuous.comp ((AddCircle.continuous_mk' _).comp _); fun_prop⟩
    have hshift : index (circleLoop c) (z + d * v) = index β (z + d * v) := by
      apply D13Unified.Ch21.IndexProperties.homotopy_invariant (circleLoop c) β _ H
      · intro x
        change lift c ((x : ℝ) + 0 * s) = lift c x
        rw [zero_mul, add_zero]
      · intro x
        change lift c ((x : ℝ) + 1 * s) = lift b x
        rw [one_mul, hb]
      · intro u
        change c ((((0 : ℝ) + (u : ℝ) * s) : ℝ) : ParameterCircle) =
          c ((((1 : ℝ) + (u : ℝ) * s) : ℝ) : ParameterCircle)
        rw [zero_add, add_comm (1 : ℝ), AddCircle.coe_add_period]
      · exact fun _ _ he => hmiss ⟨_, he⟩
    exact ⟨hmiss, (index_eq_of_scaled_displacement α β _ _ _ (inv_ne_zero hd) havoid
      (hscale v)).trans hshift.symm⟩
  obtain ⟨hp', hip⟩ := htransport _ hp
  obtain ⟨hq', hiq⟩ := htransport _ hn
  exact ⟨p, q, hp', hq', by rwa [← hip, ← hiq]⟩

private theorem circle_winding_sides (c : C(ParameterCircle, ℂ)) {D E : Set ℂ}
    (hinj : Function.Injective c) (hreg : HasRegularPoint c) (h : JordanBoundarySides (range c) D E) :
    (∀ z ∈ E, Specs.YeChenExp.Winding.winding (circleTraversal c) z = 0) ∧
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
      ∀ z ∈ D, Specs.YeChenExp.Winding.winding (circleTraversal c) z = k := by
  let γ := circleLoop c
  have hD : D ⊆ (range γ)ᶜ := by
    rw [circle_trace]
    exact fun _ hz => h.union_eq ▸ Or.inl hz
  have hE : E ⊆ (range γ)ᶜ := by
    rw [circle_trace]
    exact fun _ hz => h.union_eq ▸ Or.inr hz
  obtain ⟨p, hp⟩ := h.connected_inside.nonempty
  let k := index γ p
  have hd := fun z hz => index_constant_on_preconnected γ D h.connected_inside.isPreconnected hD z hz p hp
  obtain ⟨R, _, hzero⟩ := index_zero_outside_ball γ
  have hfar : ∃ q ∈ E, R < ‖q‖ := by
    by_contra! hn
    exact h.unbounded_outside (Metric.isBounded_closedBall.subset
      (fun z hz => show z ∈ Metric.closedBall (0 : ℂ) R by simpa [Metric.mem_closedBall] using hn z hz))
  obtain ⟨q, hq, hqR⟩ := hfar
  have he : ∀ z ∈ E, index γ z = 0 := fun z hz =>
    (index_constant_on_preconnected γ E h.connected_outside.isPreconnected hE z hz q hq).trans
      (hzero q hqR).2
  obtain ⟨u, v, hu, hv, hj⟩ := circle_index_jump c hinj hreg
  have huS : u ∈ D ∪ E := h.union_eq.symm ▸ (show u ∈ (range c)ᶜ from hu)
  have hvS : v ∈ D ∪ E := h.union_eq.symm ▸ (show v ∈ (range c)ᶜ from hv)
  change index γ u - index γ v = 1 at hj
  refine ⟨he, k, ?_, hd⟩
  rcases huS with huD | huE <;> rcases hvS with hvD | hvE
  · rw [hd _ huD, hd _ hvD] at hj
    omega
  · rw [hd _ huD, he _ hvE] at hj
    omega
  · rw [he _ huE, hd _ hvD] at hj
    omega
  · rw [he _ huE, he _ hvE] at hj
    omega


private theorem circle_closed (c : C(ParameterCircle, ℂ)) :
    (circleTraversal c) 1 = (circleTraversal c) 0 := (circleLoop c).closed.symm

private theorem circle_range (c : C(ParameterCircle, ℂ)) :
    range (circleTraversal c) = range c := circle_trace c

private theorem boundary_sides_of_regular {c : RegularJordanLoop} {D E : Set ℂ}
    (h : IsJordanSides c D E) : JordanBoundarySides (range c.curve) D E :=
  ⟨h.open_inside, h.open_outside, h.connected_inside, h.connected_outside, h.bounded_inside,
    h.unbounded_outside, h.disjoint, h.union_eq, h.frontier_inside, h.frontier_outside⟩

private theorem closure_boundary_side {K D E : Set ℂ} (h : JordanBoundarySides K D E) :
    closure D = D ∪ K := by
  rw [← h.frontier_inside, closure_eq_self_union_frontier]

private theorem exterior_boundary_side {K D E : Set ℂ} (h : JordanBoundarySides K D E) :
    (closure D)ᶜ = E := by
  rw [closure_boundary_side h]
  ext z
  constructor
  · intro hz
    have hu : z ∈ D ∪ E := h.union_eq.symm ▸ (fun ht => hz (Or.inr ht))
    exact hu.resolve_left (fun hd => hz (Or.inl hd))
  · intro hz hz'
    exact hz'.elim (fun hd => disjoint_left.mp h.disjoint hd hz)
      (fun ht => (show z ∈ Kᶜ from h.union_eq ▸ Or.inr hz) ht)

theorem jordanArgumentPrinciple : jordanArgumentPrinciple_type := by
  intro c D E Ω f w h hcl hf hw
  obtain ⟨he, k, hk, hd, _⟩ := regularJordanWinding c D E h
  refine ⟨k, hk, hd, ?_⟩
  apply boundaryArgumentPrinciple c.traversal D Ω f k w (circle_closed c.curve)
    h.open_inside h.bounded_inside (h.frontier_inside.trans (circle_range c.curve).symm)
    hcl hf hk hd
  · exact fun z hz => he z (exterior_boundary_side (boundary_sides_of_regular h) ▸ hz)
  · change ∀ z ∈ range (circleTraversal c.curve), f z ≠ w
    rw [circle_range c.curve]
    exact hw

private theorem fills_boundary (U : Set ℂ) (hU : IsDomain U) (hs : SimplyConnectedSpace U)
    (d : C(ParameterCircle, ℂ)) {A : Set ℂ}
    (htr : range d ⊆ U) (j : ℤ) (hj : j = 1 ∨ j = -1)
    (ha : ∀ z ∈ A, Specs.YeChenExp.Winding.winding (circleTraversal d) z = j) :
    A ⊆ U := by
  intro z hz
  by_contra hn
  obtain ⟨L, hL, hexp⟩ := exists_holomorphicLog U hU hs (fun x => x - z)
    ⟨hU.2.1, fun _ _ => differentiableAt_id.sub_const z⟩
    (fun x hx he => hn (sub_eq_zero.mp he ▸ hx))
  let γ := circleTraversal d
  have hγ (t : I) : γ t ∈ U := htr ⟨_, rfl⟩
  have hLc : ContinuousOn L U := fun w hw => (hL.2 w hw).continuousAt.continuousWithinAt
  let logLift := imageTraversal γ L (hLc.mono (range_subset_iff.mpr hγ))
  have hLift : IsLogLift γ z logLift := fun t => hexp _ (hγ t)
  have h := winding_log_jump γ z logLift (circle_closed d) hLift
  change L (γ 1) - L (γ 0) = _ at h
  rw [circle_closed d, sub_self] at h
  have hturn : turn ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcast := (mul_eq_zero.mp h.symm).resolve_right hturn
  have hzero : Specs.YeChenExp.Winding.winding γ z = 0 := by exact_mod_cast hcast
  have hj0 : j = 0 := (ha z hz).symm.trans hzero
  omega

private theorem image_from_boundary_count
    (c d : C(ParameterCircle, ℂ)) (D E A B Ω : Set ℂ) (f : ℂ → ℂ)
    (hdinj : Function.Injective d)
    (hc : JordanBoundarySides (range c) D E) (hd : JordanBoundarySides (range d) A B)
    (hcl : closure D ⊆ Ω) (hf : HolomorphicOn Ω f)
    (hparam : ∀ t, d t = f (c t)) (k j : ℤ) (hk : k = 1 ∨ k = -1) (hj : j = 1 ∨ j = -1)
    (hdk : ∀ z ∈ D, Specs.YeChenExp.Winding.winding (circleTraversal c) z = k)
    (hec : ∀ z ∈ E, Specs.YeChenExp.Winding.winding (circleTraversal c) z = 0)
    (ha : ∀ z ∈ A, Specs.YeChenExp.Winding.winding (circleTraversal d) z = j)
    (hb : ∀ z ∈ B, Specs.YeChenExp.Winding.winding (circleTraversal d) z = 0) :
    BijOn f (closure D) (closure A) ∧ (∃ g, BiholomorphicPair D A f g) ∧
      ∀ U : Set ℂ, IsDomain U → SimplyConnectedSpace U → range d ⊆ U → f '' closure D ⊆ U := by
  have htrace : f '' (range c) = (range d) := by
    ext z
    exact ⟨fun ⟨_, ⟨t, rfl⟩, ht⟩ => ⟨t, (hparam t).trans ht⟩,
      fun ⟨t, ht⟩ => ⟨c t, mem_range_self t, (hparam t).symm.trans ht⟩⟩
  have hboundaryInj : InjOn f (range c) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    exact congrArg c (hdinj ((hparam s).trans (hst.trans (hparam t).symm)))
  have htc : (range c) ⊆ closure D := by rw [← hc.frontier_inside]; exact frontier_subset_closure
  have hfc : ContinuousOn f (range (circleTraversal c)) :=
    fun z hz => (hf.2 z (hcl (htc (circle_range c ▸ hz)))).continuousAt.continuousWithinAt
  have hparam' : imageTraversal (circleTraversal c) f hfc = (circleTraversal d) := by
    ext t
    exact (hparam _).symm
  have hcountFor (w : ℂ) (hw : w ∉ range d) :
      ∃ n : ℕ, PreimageCount D f w n ∧ Specs.YeChenExp.Winding.winding (circleTraversal d) w = k * (n : ℤ) := by
    have havo : ∀ z ∈ range (circleTraversal c), f z ≠ w := fun z hz he =>
      hw (htrace ▸ ⟨z, circle_range c ▸ hz, he⟩)
    have hfe : frontier D = range (circleTraversal c) := hc.frontier_inside.trans (circle_range c).symm
    obtain ⟨n, hn, he⟩ := boundaryArgumentPrinciple (circleTraversal c) D Ω f k w
      (circle_closed c) hc.open_inside hc.bounded_inside hfe hcl hf hk hdk
      (fun z hz => hec z (exterior_boundary_side hc ▸ hz)) havo
    exact ⟨n, hn, hparam' ▸ he hfc⟩
  have hBout : ∀ w ∈ B, ∀ z ∈ D, f z ≠ w := by
    intro w hw
    have hm : w ∉ (range d) := (show w ∈ (range d)ᶜ from hd.union_eq ▸ (Or.inr hw : w ∈ A ∪ B))
    obtain ⟨n, hn, hi⟩ := hcountFor w hm
    rw [hb w hw] at hi
    have hn0 : n = 0 := by rcases hk with rfl | rfl <;> omega
    exact count_zero (hn0 ▸ hn)
  have hAin : ∀ w ∈ A, ∃! z, z ∈ D ∧ f z = w := by
    intro w hw
    have hm : w ∉ (range d) := (show w ∈ (range d)ᶜ from hd.union_eq ▸ (Or.inl hw : w ∈ A ∪ B))
    obtain ⟨n, hn, hi⟩ := hcountFor w hm
    rw [ha w hw] at hi
    have hn1 : n = 1 := by rcases hk with rfl | rfl <;> rcases hj with rfl | rfl <;> omega
    exact count_one (hn1 ▸ hn)
  have hDD : IsDomain D := ⟨hc.connected_inside.nonempty, hc.open_inside, hc.connected_inside.isPreconnected⟩
  have hfD : HolomorphicOn D f := ⟨hc.open_inside, fun z hz => hf.2 z (hcl (subset_closure hz))⟩
  have hnonconst : ¬ ∃ v, ∀ z ∈ D, f z = v := by
    rintro ⟨v, hv⟩
    have hsingle : A ⊆ {v} := by
      intro w hw
      obtain ⟨z, hz, _⟩ := hAin w hw
      exact hz.2.symm.trans (hv z hz.1)
    obtain ⟨w, hw⟩ := hd.connected_inside.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hd.open_inside w hw
    have hwv : w = v := hsingle hw
    have hwr : w + (r / 2 : ℝ) ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have he : w + (r / 2 : ℝ) = v := hsingle (hball hwr)
    rw [← hwv, add_eq_left, Complex.ofReal_eq_zero] at he
    linarith
  have hopen := OpenMapping.image_open_of_nonconstant D f hDD hfD hnonconst D hc.open_inside Subset.rfl
  have hnoB : Disjoint (f '' D) B := by
    rw [disjoint_left]
    rintro v ⟨z, hz, rfl⟩ hv
    exact hBout _ hv z hz rfl
  have hsubset : f '' D ⊆ A := by
    intro w hw
    have hnb : w ∉ B := fun hb => disjoint_left.mp hnoB hw hb
    have hnt : w ∉ (range d) := by
      intro ht
      have hclB : w ∈ closure B := frontier_subset_closure (hd.frontier_outside.symm ▸ ht)
      obtain ⟨u, hu, hub⟩ := (mem_closure_iff.mp hclB) (f '' D) hopen hw
      exact disjoint_left.mp hnoB hu hub
    exact (show w ∈ A ∪ B from hd.union_eq.symm ▸ (show w ∈ (range d)ᶜ from hnt)).resolve_right hnb
  have hIm : f '' D = A := by
    refine Subset.antisymm hsubset ?_
    intro w hw
    obtain ⟨z, hz, _⟩ := hAin w hw
    exact ⟨z, hz.1, hz.2⟩
  have hinj : InjOn f D := by
    intro z hz y hy he
    obtain ⟨x, _, huniq⟩ := hAin (f y) (hsubset (mem_image_of_mem f hy))
    exact (huniq z ⟨hz, he⟩).trans (huniq y ⟨hy, rfl⟩).symm
  have himcl : f '' closure D = closure A := by
    rw [closure_boundary_side hc, closure_boundary_side hd, image_union, hIm, htrace]
  have hBij : BijOn f (closure D) (closure A) := by
    refine ⟨fun z hz => himcl ▸ mem_image_of_mem f hz, ?_, fun z hz => himcl.symm ▸ hz⟩
    rw [closure_boundary_side hc]
    intro x hx y hy he
    have hdis : Disjoint A (range d) := disjoint_left.mpr (fun z hz ht =>
      (show z ∈ (range d)ᶜ from hd.union_eq ▸ Or.inl hz) ht)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hinj hx hy he
    · exact False.elim (disjoint_left.mp hdis (hsubset (mem_image_of_mem f hx))
        (he.symm ▸ (htrace ▸ mem_image_of_mem f hy)))
    · exact False.elim (disjoint_left.mp hdis (hsubset (mem_image_of_mem f hy))
        (he ▸ (htrace ▸ mem_image_of_mem f hx)))
    · exact hboundaryInj hx hy he
  obtain ⟨g, hg, _⟩ := UnivalentHolomorphicInverse.injective_holomorphic_inverse D f hDD hfD hinj
  refine ⟨hBij, ⟨g, hIm ▸ hg⟩, ?_⟩
  intro U hU hs htr
  rw [himcl, closure_boundary_side hd]
  exact union_subset (fills_boundary U hU hs d htr j hj ha) htr



theorem jordanImage : jordanImage_type := by
  intro c d D E A B Ω f hc hd hcl hf hparam
  obtain ⟨he, k, hk, hD, _⟩ := regularJordanWinding c D E hc
  obtain ⟨hb, j, hj, hA, _⟩ := regularJordanWinding d A B hd
  exact image_from_boundary_count c.curve d.curve D E A B Ω f d.injective
    (boundary_sides_of_regular hc) (boundary_sides_of_regular hd) hcl hf hparam
    k j hk hj hD he hA hb

theorem c1JordanArgumentPrinciple : c1JordanArgumentPrinciple_type := by
  intro c D E Ω f w hinj hreg h hcl hf hw
  obtain ⟨he, k, hk, hd⟩ := circle_winding_sides c hinj hreg h
  refine ⟨k, hk, hd, ?_⟩
  apply boundaryArgumentPrinciple (circleTraversal c) D Ω f k w (circle_closed c)
    h.open_inside h.bounded_inside (h.frontier_inside.trans (circle_range c).symm) hcl hf hk hd
  · exact fun z hz => he z (exterior_boundary_side h ▸ hz)
  · rw [circle_range]
    exact hw

theorem c1JordanImage : c1JordanImage_type := by
  intro c d D E A B Ω f hci hdi hcr hdr hc hd hcl hf hparam
  obtain ⟨he, k, hk, hD⟩ := circle_winding_sides c hci hcr hc
  obtain ⟨hb, j, hj, hA⟩ := circle_winding_sides d hdi hdr hd
  exact image_from_boundary_count c d D E A B Ω f hdi hc hd hcl hf hparam
    k j hk hj hD he hA hb

private theorem lift_injOn_unit (c : C(ParameterCircle, ℂ)) (hc : Function.Injective c) :
    InjOn (lift c) (Ioo 0 1) := by
  intro x hx y hy he
  obtain ⟨k, hk⟩ := (circle_parameter_eq x y).mp (hc he)
  have hlow : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hx.1, hy.2])
  have hhigh : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [hx.2, hy.1])
  have hk0 : k = 0 := by omega
  simpa [hk0] using hk

private theorem regularPoint_of_open_arc (c : C(ParameterCircle, ℂ)) (hc : Function.Injective c)
    {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (lift c) t) :
    HasRegularPoint c := by
  unfold HasRegularPoint
  by_contra! hn
  have hz : EqOn (deriv (lift c)) 0 (Ioo a b) := fun t ht => hn t (h t ht)
  obtain ⟨t, hat, htb⟩ := exists_between hab
  obtain ⟨u, htu, hub⟩ := exists_between htb
  have ht : t ∈ Ioo a b := ⟨hat, htb⟩
  have hu : u ∈ Ioo a b := ⟨hat.trans htu, hub⟩
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun v hv => (h v hv).differentiableWithinAt) hz ht hu
  exact htu.ne (lift_injOn_unit c hc ⟨ha.trans_lt hat, htb.trans_le hb⟩
    ⟨ha.trans_lt hu.1, hub.trans_le hb⟩ he)

theorem regularPointOfPiecewiseC1 : regularPointOfPiecewiseC1_type := by
  intro c p hc h0 h1 he
  let P := p.partition
  have hn : 0 < P.count := by
    by_contra! h
    have hi : Fin.last P.count = 0 := Fin.ext (by simp [Nat.eq_zero_of_le_zero h])
    have he := P.last
    rw [hi, P.first, h0, h1] at he
    norm_num at he
  let i : Fin P.count := ⟨0, hn⟩
  have hlt : P.node i.castSucc < P.node i.succ :=
    P.strictMono (by exact Fin.lt_def.mpr (Nat.lt_succ_self _))
  have ha : 0 ≤ P.node i.castSucc := h0 ▸ P.first ▸ P.strictMono.monotone (Fin.zero_le _)
  have hb : P.node i.succ ≤ 1 := h1 ▸ P.last ▸ P.strictMono.monotone (Fin.le_last _)
  apply regularPoint_of_open_arc c hc hlt ha hb
  intro t ht
  have hI : Ioo (P.node i.castSucc) (P.node i.succ) ⊆ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨ha.trans hz.1.le, hz.2.le.trans hb⟩
  have hd : DifferentiableAt ℝ p t := ((P.smooth i).mono Ioo_subset_Icc_self).differentiableOn
    (by simp) |>.differentiableAt (isOpen_Ioo.mem_nhds ht)
  exact hd.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
    exact (he (hI hz)).symm)

private theorem regular_loop_open_arc (c : RegularJordanLoop) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ t ∈ Ioo 0 b, DifferentiableAt ℝ (lift c.curve) t := by
  obtain ⟨δ, l, r, hδ, hl, hr, hel, her, hdl, hdr, hnorm⟩ := c.regular_joins 0
  let b := min δ 1
  have hsub : Ioo 0 b ⊆ Ioo (0 - δ) (0 + δ) := fun x hx =>
    ⟨by linarith [hx.1], by simpa using hx.2.trans_le (min_le_left δ 1)⟩
  refine ⟨b, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro t ht
  have hdiff := (hr.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).differentiableAt (by simp)
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (her ⟨hx.1.le, (hsub hx).2.le⟩).symm

theorem jordanImageTrace : jordanImageTrace_type := by
  intro c d D E A B Ω f hc hd hcl hf hinj htrace
  have htc : c.trace ⊆ Ω := by
    rw [← hc.frontier_inside]
    exact frontier_subset_closure.trans hcl
  have hcont : ContinuousOn f Ω := fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt
  let e : C(ParameterCircle, ℂ) := ⟨f ∘ c.curve,
    hcont.comp_continuous c.curve.continuous (fun t => htc (mem_range_self t))⟩
  have heinj : Function.Injective e := fun x y he =>
    c.injective (hinj (mem_range_self x) (mem_range_self y) he)
  have heTrace : range e = range d.curve := by
    change range (f ∘ c.curve) = range d.curve
    rw [range_comp]
    exact htrace
  obtain ⟨b, hb, hb₁, hcd⟩ := regular_loop_open_arc c
  have hcReg : HasRegularPoint c.curve :=
    regularPoint_of_open_arc c.curve c.injective hb le_rfl hb₁ hcd
  have heReg : HasRegularPoint e := by
    apply regularPoint_of_open_arc e heinj hb le_rfl hb₁
    intro t ht
    change DifferentiableAt ℝ (f ∘ lift c.curve) t
    exact ((hf.2 _ (htc (mem_range_self (t : ParameterCircle)))).restrictScalars ℝ).comp t (hcd t ht)
  exact c1JordanImage c.curve e D E A B Ω f c.injective heinj hcReg heReg
    (boundary_sides_of_regular hc) (heTrace.symm ▸ boundary_sides_of_regular hd)
    hcl hf (fun _ => rfl) |>.imp_right (fun h => h.imp_right (fun hr U hU hs htr =>
      hr U hU hs (heTrace.symm ▸ htr)))

/-- The actual bounded and unbounded complementary sides are available for
every continuously embedded circle, independently of its differentiability. -/
theorem jordanBoundarySides_exists (c : C(ParameterCircle, ℂ))
    (hc : Function.Injective c) : ∃ D E, JordanBoundarySides (range c) D E := by
  let e := Complex.orthonormalBasisOneI.repr
  let g := e.toContinuousLinearEquiv.toHomeomorph
  let P := P202Specs.PlanarRegionTopology.Plane
  let embed : ℂ → OnePoint P := fun z => (g z : OnePoint P)
  have hemb : IsOpenEmbedding embed := OnePoint.isOpenEmbedding_coe.comp g.isOpenEmbedding
  obtain ⟨h⟩ := P202.PlanarRegionTopology.compactificationSphere
  obtain ⟨q⟩ := P202.PlanarRegionTopology.parameterCircleSphere
  let j := h ∘ embed ∘ c ∘ q.symm
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hj : IsEmbedding j := h.isEmbedding.comp (hemb.isEmbedding.comp
    ((c.continuous.isClosedEmbedding hc).isEmbedding.comp q.symm.isEmbedding))
  obtain ⟨⟨E⟩, hfront⟩ := P202.JordanBrouwer.separation 2 (by omega) j hj
  let := P202.JordanBrouwer.sphere_locallyConnected 2
  obtain ⟨A, B, hA, hB, hcA, hcB, hd, hu, hfA, hfB⟩ :=
    P202.PlanarRegionComponents.two_sides_of_components
      (P202.JordanBrouwer.sphere_range_closed hj) E hfront
  have hr : h ⁻¹' range j = embed '' range c := by
    rw [show range j = h '' (embed '' range c) by
      simp only [j, range_comp, q.symm.surjective.range_eq, image_univ],
      preimage_image_eq _ h.injective]
  have hinfty : (OnePoint.infty : OnePoint P) ∈ (embed '' range c)ᶜ := by
    rintro ⟨z, hz, he⟩
    exact OnePoint.coe_ne_infty _ he
  have part (S U : Set (OnePoint P)) (hS : IsOpen S) (hU : IsOpen U)
      (hcS : IsConnected S) (hcU : IsConnected U) (hd : Disjoint S U)
      (hu : S ∪ U = (embed '' range c)ᶜ)
      (hsf : frontier S = embed '' range c) (huf : frontier U = embed '' range c)
      (hi : (OnePoint.infty : OnePoint P) ∈ U) :
      JordanBoundarySides (range c) (embed ⁻¹' S) (embed ⁻¹' U) := by
    have hSbound := P202.PlanarRegionComponents.planarPart_bounded_of_not_infty
      (show (OnePoint.infty : OnePoint P) ∉ frontier S from hsf.symm ▸ hinfty)
      (fun hs => disjoint_left.mp hd hs hi)
    have hUunbound := P202.PlanarRegionComponents.planarPart_unbounded_of_infty hU hi
    refine ⟨hS.preimage hemb.continuous, hU.preimage hemb.continuous,
      g.isConnected_preimage.mpr (P202.PlanarRegionComponents.planarPart_connected hS hcS),
      g.isConnected_preimage.mpr (P202.PlanarRegionComponents.planarPart_connected hU hcU),
      ?_, ?_, hd.preimage _, ?_, ?_, ?_⟩
    · exact e.symm.isometry.lipschitzWith.isBounded_image hSbound |>.subset
        (fun z hz => ⟨g z, hz, e.symm_apply_apply z⟩)
    · intro hb
      apply hUunbound
      exact (e.isometry.lipschitzWith.isBounded_image hb).subset
        (fun z hz => ⟨g.symm z, show embed (g.symm z) ∈ U by
          change (z : OnePoint P) ∈ U at hz
          simpa [embed] using hz,
          g.apply_symm_apply z⟩)
    · rw [← preimage_union, hu, preimage_compl, preimage_image_eq _ hemb.injective]
    · rw [← hemb.isOpenMap.preimage_frontier_eq_frontier_preimage hemb.continuous,
        hsf, preimage_image_eq _ hemb.injective]
    · rw [← hemb.isOpenMap.preimage_frontier_eq_frontier_preimage hemb.continuous,
        huf, preimage_image_eq _ hemb.injective]
  have hsu : h ⁻¹' A ∪ h ⁻¹' B = (embed '' range c)ᶜ := by
    rw [← preimage_union, hu, preimage_compl, hr]
  have hs : frontier (h ⁻¹' A) = embed '' range c := by rw [← h.preimage_frontier, hfA, hr]
  have hb : frontier (h ⁻¹' B) = embed '' range c := by rw [← h.preimage_frontier, hfB, hr]
  rcases (hsu.symm ▸ hinfty : (OnePoint.infty : OnePoint P) ∈ h ⁻¹' A ∪ h ⁻¹' B) with ha | hb'
  · exact ⟨_, _, part _ _ (hB.preimage h.continuous) (hA.preimage h.continuous)
      (h.isConnected_preimage.mpr hcB) (h.isConnected_preimage.mpr hcA) (hd.symm.preimage _)
      ((union_comm _ _).trans hsu) hb hs ha⟩
  · exact ⟨_, _, part _ _ (hA.preimage h.continuous) (hB.preimage h.continuous)
      (h.isConnected_preimage.mpr hcA) (h.isConnected_preimage.mpr hcB) (hd.preimage _)
      hsu hs hb hb'⟩

end YeChenExp
