import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NormalUltra
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Hurwitz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Set Filter Metric D12Complex
open scoped Topology

namespace YeChenExp

def SphericalCompactConvergesOn : Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn_type :=
  Specs.YeChenExp.NormalUltra.SphericalCompactConvergesOn

private theorem ball_domain (z : ℂ) {r : ℝ} (hr : 0 < r) : IsDomain (ball z r) :=
  ⟨⟨z, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩

private theorem eventually_on_compact {l : Filter ℕ} {K : Set ℂ} {P : ℕ → ℂ → Prop}
    (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ V, P n z) :
    ∀ᶠ n in l, ∀ z ∈ K, P n z := by
  classical
  choose V hV hP using h
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' V hV
  have he : ∀ᶠ n in l, ∀ x ∈ s, ∀ z ∈ V x.1 x.2, P n z :=
    (eventually_all_finset s).2 fun x _ => hP x.1 x.2
  filter_upwards [he] with n hn z hz
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hs hz)
  exact hn x hx z hzx

@[instance_reducible] private def sphereMetric : MetricSpace Sphere :=
  (Classical.choose Chordal.chordal_metric).replaceTopology
    (Classical.choose_spec Chordal.chordal_metric).1.symm

section SphereMetric

attribute [local instance] sphereMetric

private theorem sphere_dist (p q : Sphere) : dist p q = Chordal.chordal p q :=
  (Classical.choose_spec (show Specs.YeChenExp.Base.chordal_metric_type from chordal_metric)).2.1 p q

/-- Normality supplies finite uniform approximations on a compact set.
If no ball for the uniform distance is large, successive finite intersections
produce a separated sequence, contrary to normality. -/
private theorem uniform_of_normal_tail (U : FreeUltrafilter)
    {V K : Set ℂ} {A : Set ℕ} {f : ℕ → ℂ → ℂ} {G : ℂ → Sphere}
    (hV : IsDomain V) (hA : A ∈ freeFilter U)
    (hf : ∀ n ∈ A, HolomorphicOn V (f n))
    (hN : NormalOn V (f '' A)) (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ∀ z, Tendsto (fun n => sphereFinite (f n z)) (freeFilter U) (𝓝 (G z))) :
    TendstoUniformlyOn (fun n => sphereFinite ∘ f n) G (freeFilter U) K := by
  classical
  have : (freeFilter U).NeBot := U.1.neBot
  have hball (ε : ℝ) (hε : 0 < ε) :
      ∃ j ∈ A, ∀ᶠ n in freeFilter U,
        ∀ z ∈ K, dist (sphereFinite (f j z)) (sphereFinite (f n z)) < ε := by
    by_contra! h
    let R (i j : ℕ) := ¬ ∀ z ∈ K, dist (sphereFinite (f i z)) (sphereFinite (f j z)) < ε
    have : Std.Symm R := ⟨fun i j hij hji => hij fun z hz => by
      simpa only [dist_comm] using hji z hz⟩
    obtain ⟨s, hs, hsep⟩ := exists_seq_of_forall_finset_exists' (· ∈ A) R
      (fun B hB => by
        have hE : ∀ᶠ n in freeFilter U, ∀ j ∈ B, R j n :=
          (eventually_all_finset B).2 fun j hj => 
            (U.1.frequently_iff_eventually.mp (h j (hB j hj))).mono fun _ hn hgood => by
              obtain ⟨z, hz, hbad⟩ := hn
              exact (not_lt_of_ge hbad) (hgood z hz)
        exact (hE.and hA).exists.imp fun _ hn => ⟨hn.2, hn.1⟩)
    obtain ⟨φ, H, hφ, hconv, _⟩ :=
      normal_subsequence V (f '' A) hV (by rintro _ ⟨i, hi, rfl⟩; exact hf i hi)
        hN (f ∘ s) (fun i => ⟨s i, hs i, rfl⟩)
    have he := (hconv K hK hKV (ε / 2) (half_pos hε))
    obtain ⟨m, hm⟩ := eventually_atTop.mp he
    apply hsep (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self m)))
    intro z hz
    have h₁ := hm m le_rfl z hz
    have h₂ := hm (m + 1) (Nat.le_succ m) z hz
    simp only [← sphere_dist, Function.comp_apply] at h₁ h₂
    exact (dist_triangle_left _ _ (H z)).trans_lt (by linarith)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨j, _, hj⟩ := hball (ε / 3) (by positivity)
  have hclose : ∀ z ∈ K, dist (G z) (sphereFinite (f j z)) ≤ ε / 3 := by
    intro z hz
    exact isClosed_closedBall.mem_of_tendsto (hG z) <|
      hj.mono fun n hn => by
        rw [mem_closedBall, dist_comm]
        exact (hn z hz).le
  filter_upwards [hj] with n hn z hz
  change dist (G z) (sphereFinite (f n z)) < ε
  exact (dist_triangle _ (sphereFinite (f j z)) _).trans_lt
    (by have := hclose z hz; have := hn z hz; linarith)

theorem spherical_ultralimit_of_normal :
    Specs.YeChenExp.NormalUltra.spherical_ultralimit_of_normal_type := by
  intro U O D f hD hlocal
  choose G hG using fun z : ℂ =>
    (ultralimit_existsUnique U.1 (fun n => sphereFinite (f n z))).exists
  refine ⟨G, fun K hK hKD => ⟨?_, ?_⟩⟩
  · apply eventually_on_compact hK
    intro z hz
    obtain ⟨r, A, hr, _, hA, hAO, _⟩ := hlocal z (hKD hz)
    exact ⟨ball z r, ball_mem_nhds _ hr, (show ∀ᶠ n in freeFilter U, n ∈ A from hA).mono fun n hn => (hAO n hn).1⟩
  · intro ε hε
    apply eventually_on_compact hK
    intro z hz
    obtain ⟨r, A, hr, _, hA, hAO, hN⟩ := hlocal z (hKD hz)
    have hsub : closedBall z (r / 2) ⊆ ball z r := closedBall_subset_ball (half_lt_self hr)
    have h := uniform_of_normal_tail U (ball_domain z hr) hA
      (fun n hn => (hAO n hn).2) hN (isCompact_closedBall z (r / 2)) hsub hG
    refine ⟨closedBall z (r / 2), closedBall_mem_nhds _ (half_pos hr), ?_⟩
    simpa only [sphere_dist, Function.comp_apply, Specs.YeChenExp.Base.chordal] using Metric.tendstoUniformlyOn_iff.mp h ε hε

end SphereMetric

theorem spherical_ultralimit_of_bounded :
    Specs.YeChenExp.NormalUltra.spherical_ultralimit_of_bounded_type := by
  intro U O D f hD hf hb
  apply spherical_ultralimit_of_normal U O D f hD
  intro z hz
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp (hD.2.1.mem_nhds hz)
  have hsub : closedBall z (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrD
  obtain ⟨M, hM⟩ := hb _ (isCompact_closedBall z (r / 2)) hsub
  let A := {n | HolomorphicOn (O n) (f n) ∧
    closedBall z (r / 2) ⊆ O n ∧ ∀ y ∈ closedBall z (r / 2), ‖f n y‖ ≤ M}
  have hA : A ∈ freeFilter U := hf.and hM
  have hmaps : ∀ n ∈ A, ball z (r / 2) ⊆ O n ∧ HolomorphicOn (ball z (r / 2)) (f n) := by
    intro n hn
    have hsub' : ball z (r / 2) ⊆ O n := ball_subset_closedBall.trans hn.2.1
    exact ⟨hsub', isOpen_ball, fun y hy => hn.1.2 y (hsub' hy)⟩
  refine ⟨r / 2, A, half_pos hr, hsub, hA, hmaps, ?_⟩
  apply normal_of_locally_bounded _ _ (ball_domain z (half_pos hr))
  · rintro _ ⟨n, hn, rfl⟩
    exact (hmaps n hn).2
  · intro K hK hKB
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    rintro _ ⟨n, hn, rfl⟩ y hy
    exact (hn.2.2 y (ball_subset_closedBall (hKB hy))).trans (le_max_left _ _)

private theorem holomorphic_iteratedDeriv {D : Set ℂ} {g : ℂ → ℂ}
    (hg : HolomorphicOn D g) (k : ℕ) : HolomorphicOn D (iteratedDeriv k g) := by
  have hd : DifferentiableOn ℂ g D := fun z hz => (hg.2 z hz).differentiableWithinAt
  have ha (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j g) D := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hd.analyticOnNhd hg.1
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact fun z hz => (ih z hz).deriv
  exact ⟨hg.1, fun z hz => (ha k z hz).differentiableAt⟩

theorem iteratedDeriv_compactConvergesOn :
    Specs.YeChenExp.NormalUltra.iteratedDeriv_compactConvergesOn_type := by
  intro ι l O D f g h k K hK hKD
  refine ⟨(h.2.2 hK hKD).1, ?_⟩
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open h.1.1 hKD
  let V := thickening δ K
  have hVK : V ⊆ cthickening δ K := thickening_subset_cthickening δ K
  have hO := h.2.2 hK.cthickening hthick
  have hhol : ∀ᶠ n in l, HolomorphicOn V (f n) := by
    filter_upwards [h.2.1, hO.1] with n hn hsub
    exact ⟨isOpen_thickening, fun z hz => hn.2 z (hsub (hVK hz))⟩
  have hconv : TendstoLocallyUniformlyOn f g l V :=
    hO.2.tendstoLocallyUniformlyOn.mono hVK
  have hk : ∀ j : ℕ,
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (f n)) (iteratedDeriv j g) l V := by
    intro j
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hconv
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      apply ih.deriv _ isOpen_thickening
      filter_upwards [hhol] with n hn z hz
      exact ((holomorphic_iteratedDeriv hn j).2 z hz).differentiableWithinAt
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_thickening).mp
    (hk k) K (self_subset_thickening hδ K) hK


/-- Select one index for each positive precision, keeping any fixed large event. -/
private theorem select_uniform_sequence {Y : Type*} [PseudoMetricSpace Y] {l : Filter ℕ}
    [l.NeBot] {K : Set ℂ} {f : ℕ → ℂ → Y} {g : ℂ → Y} {P : ℕ → Prop}
    (h : TendstoUniformlyOn f g l K) (hP : ∀ᶠ n in l, P n) :
    ∃ s : ℕ → ℕ, (∀ j, P (s j)) ∧ TendstoUniformlyOn (f ∘ s) g atTop K := by
  have h₁ (j : ℕ) : ∃ n, P n ∧ ∀ z ∈ K, dist (g z) (f n z) < 1 / ((j : ℝ) + 1) :=
    (hP.and (Metric.tendstoUniformlyOn_iff.mp h _ (by positivity))).exists
  choose s hs hclose using h₁
  refine ⟨s, hs, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  have he : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε
  filter_upwards [he] with j hj z hz
  exact (hclose j z hz).trans hj

section SphereMetric

attribute [local instance] sphereMetric

private theorem spherical_sequence_on_ball (U : FreeUltrafilter)
    {O : ℕ → Set ℂ} {D : Set ℂ} {f : ℕ → ℂ → ℂ} {G : ℂ → Sphere}
    {x : ℂ} {r : ℝ} {P : ℕ → Prop}
    (hB : closedBall x r ⊆ D)
    (hf : ∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n))
    (hc : SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G)
    (hP : ∀ᶠ n in freeFilter U, P n) :
    ∃ s : ℕ → ℕ, (∀ n, P (s n)) ∧ (∀ n, HolomorphicOn (ball x r) (f (s n))) ∧
      SphericalLimits.SphericalLocallyUniformOn (fun n => sphereFinite ∘ f (s n)) G (ball x r) := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨hsub, hconv⟩ := hc _ (isCompact_closedBall x r) hB
  have hmetric : TendstoUniformlyOn (fun n => sphereFinite ∘ f n) G (freeFilter U) (closedBall x r) :=
    Metric.tendstoUniformlyOn_iff.2 (by simpa only [sphere_dist, Specs.YeChenExp.Base.chordal] using hconv)
  obtain ⟨s, hs, hsconv⟩ := select_uniform_sequence hmetric (hP.and (hf.and hsub))
  refine ⟨s, fun n => (hs n).1, fun n => ⟨isOpen_ball, ?_⟩, ?_⟩
  · intro z hz
    exact (hs n).2.1.2 z ((hs n).2.2 (ball_subset_closedBall hz))
  · intro K _ hK ε hε
    simpa only [sphere_dist, Function.comp_apply] using Metric.tendstoUniformlyOn_iff.mp
      (hsconv.mono (hK.trans ball_subset_closedBall)) ε hε

end SphereMetric

theorem finite_spherical_ultralimit :
    Specs.YeChenExp.NormalUltra.finite_spherical_ultralimit_type := by
  intro U O D f G hD hf hc
  have hball (x : ℂ) (hx : x ∈ D) : ∃ r > 0, closedBall x r ⊆ D := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hD.2.1.mem_nhds hx)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  have hclass {x : ℂ} {r : ℝ} (hr : 0 < r) :=
    fun {s : ℕ → ℕ} (hs : ∀ n, HolomorphicOn (ball x r) (f (s n)))
      (hsc : SphericalLimits.SphericalLocallyUniformOn
        (fun n => sphereFinite ∘ f (s n)) G (ball x r)) =>
      finite_spherical_limit (ball x r) (f ∘ s) G (ball_domain x hr) hs hsc
  have hlocal (x : ℂ) (hx : x ∈ D) :
      ∃ r > 0, closedBall x r ⊆ D ∧
        (((∀ z ∈ ball x r, G z ≠ sphereInfty) ∧ HolomorphicOn (ball x r) (scalarFinitePart G)) ∨
          EqOn G (fun _ => sphereInfty) (ball x r)) := by
    obtain ⟨r, hr, hsub⟩ := hball x hx
    obtain ⟨s, _, hs, hsc⟩ := spherical_sequence_on_ball U hsub hf hc
      (Eventually.of_forall (fun _ => trivial : ∀ n : ℕ, True))
    exact ⟨r, hr, hsub, (hclass hr hs hsc).imp (fun h => ⟨h.1, h.2.1⟩) id⟩
  let A := {x ∈ D | G x = sphereInfty}
  let B := {x ∈ D | G x ≠ sphereInfty}
  have hA : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hxi⟩
    obtain ⟨r, hr, hsub, hrclass⟩ := hlocal x hx
    refine ⟨r, hr, fun z hz => ⟨hsub (ball_subset_closedBall hz), ?_⟩⟩
    exact hrclass.elim (fun h => False.elim (h.1 x (mem_ball_self hr) hxi)) (fun h => h hz)
  have hB : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hxi⟩
    obtain ⟨r, hr, hsub, hrclass⟩ := hlocal x hx
    refine ⟨r, hr, fun z hz => ⟨hsub (ball_subset_closedBall hz), ?_⟩⟩
    exact hrclass.elim (fun h => h.1 z hz) (fun h => False.elim (hxi (h (mem_ball_self hr))))
  have hd : Disjoint A B := Set.disjoint_left.2 fun _ ha hb => hb.2 ha.2
  have hcover : D ⊆ A ∪ B := by
    intro x hx
    by_cases h : G x = sphereInfty
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  rcases hD.2.2.subset_or_subset hA hB hd hcover with ha | hb
  · exact Or.inr fun x hx => (ha hx).2
  left
  have hfin : ∀ z ∈ D, G z ≠ sphereInfty := fun z hz => (hb hz).2
  refine ⟨hfin, ⟨hD.2.1, ?_⟩, hf, fun K hK hKD => ⟨(hc K hK hKD).1, ?_⟩⟩
  · intro x hx
    obtain ⟨r, hr, _, hrclass⟩ := hlocal x hx
    exact hrclass.elim (fun h => h.2.2 x (mem_ball_self hr))
      (fun h => False.elim (hfin x hx (h (mem_ball_self hr))))
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    apply eventually_on_compact hK
    intro x hx
    obtain ⟨r, hr, hsub⟩ := hball x (hKD hx)
    have hsmall : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
    refine ⟨closedBall x (r / 2), closedBall_mem_nhds _ (half_pos hr), ?_⟩
    by_contra h
    have hbad := U.1.eventually_not.2 h
    obtain ⟨s, hsbad, hs, hsc⟩ := spherical_sequence_on_ball U hsub hf hc hbad
    rcases hclass hr hs hsc with hfinite | hinfty
    · have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hfinite.2.2
          _ hsmall (isCompact_closedBall x (r / 2))
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hh ε hε).exists
      exact hsbad n hn
    · exact hfin x (hKD hx) (hinfty (mem_ball_self hr))

private theorem sub_moving_const_uniform {l : Filter ℕ} {K : Set ℂ}
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℕ → ℂ} {b : ℂ}
    (h : TendstoUniformlyOn f g l K) (ha : Tendsto a l (𝓝 b)) :
    TendstoUniformlyOn (fun n z => f n z - a n) (fun z => g z - b) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp ha (ε / 2) (half_pos hε)] with n hn han z hz
  have hle : dist (g z - b) (f n z - a n) ≤ dist (g z) (f n z) + dist (a n) b := by
    simp only [dist_eq_norm]
    convert norm_add_le (g z - f n z) (a n - b) using 1
    ring_nf
  exact hle.trans_lt (by have := hn z hz; linarith)

private theorem const_of_omits_near (U : FreeUltrafilter)
    {O : ℕ → Set ℂ} {D : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    {a : ℕ → ℂ} {x : ℂ} {r : ℝ}
    (hD : IsDomain D) (h : HolomorphicConvergesOn (freeFilter U) O D f g)
    (hr : 0 < r) (hsub : closedBall x r ⊆ D)
    (ha : Tendsto a (freeFilter U) (𝓝 (g x)))
    (homit : ∀ᶠ n in freeFilter U, ∀ z ∈ ball x r, f n z ≠ a n) :
    EqOn g (fun _ => g x) D := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨hdom, hc⟩ := h.2.2 (isCompact_closedBall x r) hsub
  obtain ⟨s, hs, hsconv⟩ :=
    select_uniform_sequence (sub_moving_const_uniform hc ha) (h.2.1.and (hdom.and homit))
  have hsh (n : ℕ) : HolomorphicOn (ball x r) (fun z => f (s n) z - a (s n)) :=
    ⟨isOpen_ball, fun z hz => ((hs n).1.2 z ((hs n).2.1 (ball_subset_closedBall hz))).sub_const _⟩
  have hgh : HolomorphicOn (ball x r) (fun z => g z - g x) :=
    ⟨isOpen_ball, fun z hz => (h.1.2 z (hsub (ball_subset_closedBall hz))).sub_const _⟩
  have hzero := Hurwitz.zero_free_or_identically_zero (ball x r) (fun n z => f (s n) z - a (s n))
    (fun z => g z - g x) (ball_domain x hr) hsh hgh
    (hsconv.tendstoLocallyUniformlyOn.mono ball_subset_closedBall)
    (fun n z hz => sub_ne_zero.mpr ((hs n).2.2 z hz))
  rcases hzero with hne | hzero
  · exact False.elim (hne x (mem_ball_self hr) (sub_self _))
  · have hg : DifferentiableOn ℂ g D := fun z hz => (h.1.2 z hz).differentiableWithinAt
    apply (hg.analyticOnNhd h.1.1).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hD.2.2 (hsub (ball_subset_closedBall (mem_ball_self hr)))
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact sub_eq_zero.mp (hzero hz)

theorem omitted_moving_value_ultralimit :
    Specs.YeChenExp.NormalUltra.omitted_moving_value_ultralimit_type := by
  intro U O D f g a b hD h ha ho
  by_cases hne : ∀ z ∈ D, g z ≠ b
  · exact Or.inl hne
  right
  obtain ⟨x, hx, hxb⟩ : ∃ x ∈ D, g x = b := by
    simpa only [not_forall, not_imp, not_ne_iff, exists_prop] using hne
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hD.2.1.mem_nhds hx)
  have hk : closedBall x (r / 2) ⊆ D := (closedBall_subset_ball (half_lt_self hr)).trans hsub
  rw [← hxb] at ha ⊢
  apply const_of_omits_near U hD h (half_pos hr) hk ha
  filter_upwards [ho, (h.2.2 (isCompact_closedBall x (r / 2)) hk).1] with n hn hkn z hz
  exact hn z (hkn (ball_subset_closedBall hz))

theorem injective_or_constant_ultralimit :
    Specs.YeChenExp.NormalUltra.injective_or_constant_ultralimit_type := by
  intro U O D f g hD h hInj
  by_cases hg : InjOn g D
  · exact Or.inl hg
  right
  have hpair : ∃ x ∈ D, ∃ y ∈ D, g x = g y ∧ x ≠ y := by
    simpa only [not_forall, not_imp, exists_prop] using (show ¬ ∀ x ∈ D, ∀ y ∈ D, g x = g y → x = y from hg)
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hpair
  obtain ⟨r, hr, hsub⟩ :=
    Metric.mem_nhds_iff.mp ((hD.2.1.inter isClosed_singleton.isOpen_compl).mem_nhds
      (show x ∈ D ∩ {y}ᶜ from ⟨hx, hne⟩))
  have hk : closedBall x (r / 2) ⊆ D ∩ {y}ᶜ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hsub
  have hak := (h.2.2 isCompact_singleton (singleton_subset_iff.mpr hy)).2
  have ha : Tendsto (fun n => f n y) (freeFilter U) (𝓝 (g x)) :=
    hxy ▸ hak.tendsto_at (mem_singleton y)
  refine ⟨g x, const_of_omits_near U hD h (half_pos hr) (hk.trans inter_subset_left) ha ?_⟩
  have hK : {y} ∪ closedBall x (r / 2) ⊆ D :=
    union_subset (singleton_subset_iff.mpr hy) (hk.trans inter_subset_left)
  filter_upwards [hInj _ (isCompact_singleton.union (isCompact_closedBall _ _)) hK] with n hn z hz
  intro he
  have heq := hn (Or.inr (ball_subset_closedBall hz)) (Or.inl (mem_singleton y)) he
  exact (hk (ball_subset_closedBall hz)).2 heq


section SphereMetric

attribute [local instance] sphereMetric

private theorem section_close_to_finite_center (U : FreeUltrafilter)
    {O : ℕ → Set ℂ} {D : Set ℂ} {a : ℕ → ℂ → Sphere} {A : ℂ → Sphere}
    (hD : IsOpen D)
    (ha : ∀ᶠ n in freeFilter U, PlaneSphereHolomorphicOn (O n) (a n))
    (hc : SphericalCompactConvergesOn (freeFilter U) O D a A)
    {x : ℂ} (hx : x ∈ D) (hfin : A x ≠ sphereInfty) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, closedBall x r ⊆ D ∧ ∀ᶠ n in freeFilter U, ∀ z ∈ closedBall x r,
      a n z ≠ sphereInfty ∧ ‖scalarFinitePart (a n) z - scalarFinitePart A x‖ < ε := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hconv : TendstoLocallyUniformlyOn a A (freeFilter U) D := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).2 fun K hKD hK => ?_
    exact Metric.tendstoUniformlyOn_iff.mpr (by
      simpa only [sphere_dist, Specs.YeChenExp.Base.chordal] using (hc K hK hKD).2)
  have hcont : ContinuousOn A D := by
    intro y hy
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hy)
    have hKD : closedBall y (r / 2) ⊆ D :=
      (closedBall_subset_ball (half_lt_self hr)).trans hsub
    have hK := isCompact_closedBall y (r / 2)
    have hconK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp hconv _ hKD hK
    have hca : ∀ᶠ n in freeFilter U, ContinuousOn (a n) (closedBall y (r / 2)) := by
      filter_upwards [ha, (hc _ hK hKD).1] with n hn hkn
      exact (planeSphereHolomorphicOn_continuousOn _ _ hn).mono hkn
    have hyc : ContinuousWithinAt A (closedBall y (r / 2)) y :=
      hconK.continuousOn hca.frequently y (mem_closedBall_self (half_pos hr).le)
    exact (hyc.continuousAt (closedBall_mem_nhds _ (half_pos hr))).continuousWithinAt
  have hu : IsOpen (finiteChart.source : Set Sphere) := finiteChart_homeomorph.1
  have hs : A x ∈ finiteChart.source := hfin
  have hfincont : ContinuousAt finiteCoordinate (A x) :=
    (continuousOn_finiteCoordinate _ hs).continuousAt (hu.mem_nhds hs)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hs) (hfincont (ball_mem_nhds (finiteCoordinate (A x)) hε)))
  have hAx := (hcont x hx).continuousAt (hD.mem_nhds hx)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hD.mem_nhds hx) (hAx (ball_mem_nhds (A x) (half_pos hδ))))
  have hclose : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have hKD : closedBall x (r / 2) ⊆ D := hclose.trans (hsub.trans inter_subset_left)
  refine ⟨r / 2, half_pos hr, hKD, ?_⟩
  have he := (hc _ (isCompact_closedBall x (r / 2)) hKD).2 (δ / 2) (half_pos hδ)
  filter_upwards [he] with n hn z hz
  have hAz : dist (A z) (A x) < δ / 2 := (hsub (hclose hz)).2
  have haz : dist (a n z) (A z) < δ / 2 := by
    rw [dist_comm, sphere_dist]
    exact hn z hz
  have hh := hδsub (show a n z ∈ ball (A x) δ from
    (dist_triangle _ (A z) _).trans_lt (by linarith [hAz, haz]))
  exact ⟨hh.1, by
    simpa only [mem_preimage, mem_ball, dist_eq_norm, scalarFinitePart] using hh.2⟩

end SphereMetric

private theorem norm_deriv_bounded_on_compact {V K : Set ℂ} {a : ℕ → ℂ → ℂ}
    {T : Set ℕ} {M : ℝ} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (ha : ∀ n ∈ T, HolomorphicOn V (a n))
    (hM : ∀ n ∈ T, ∀ z ∈ V, ‖a n z‖ ≤ M) :
    ∃ C : ℝ, ∀ n ∈ T, ∀ z ∈ K, ‖deriv (a n) z‖ ≤ C := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  refine ⟨M / δ, fun n hn z hz => ?_⟩
  have hsub := (closedBall_subset_cthickening hz δ).trans hδV
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
  · exact (show DifferentiableOn ℂ (a n) V from fun y hy =>
      ((ha n hn).2 y hy).differentiableWithinAt).diffContOnCl_ball hsub
  · exact fun y hy => hM n hn y (hsub (sphere_subset_closedBall hy))

/-- The affine normalization sends the two finite omitted sections to zero
and one and fixes infinity. Uniform bounds for its coefficients and the
reciprocal scale transfer Marty's derivative estimates. -/
private theorem normal_of_omits_bounded_sections {V : Set ℂ} {T : Set ℕ}
    {f a b : ℕ → ℂ → ℂ} {c M : ℝ} (hV : IsDomain V) (hc : 0 < c) (hM : 0 ≤ M)
    (hf : ∀ n ∈ T, HolomorphicOn V (f n))
    (ha : ∀ n ∈ T, HolomorphicOn V (a n))
    (hb : ∀ n ∈ T, HolomorphicOn V (b n))
    (hab : ∀ n ∈ T, ∀ z ∈ V, ‖a n z‖ ≤ M ∧ c ≤ ‖b n z‖ ∧ ‖b n z‖ ≤ M)
    (homit : ∀ n ∈ T, ∀ z ∈ V, f n z ≠ a n z ∧ f n z ≠ a n z + b n z) :
    NormalOn V (f '' T) := by
  let g : ℕ → ℂ → ℂ := fun n z => (f n z - a n z) / b n z
  have hne (n : ℕ) (hn : n ∈ T) (z : ℂ) (hz : z ∈ V) : b n z ≠ 0 :=
    norm_pos_iff.mp (hc.trans_le (hab n hn z hz).2.1)
  have hg (n : ℕ) (hn : n ∈ T) : HolomorphicOn V (g n) :=
    ⟨hV.2.1, fun z hz => ((hf n hn).2 z hz |>.sub ((ha n hn).2 z hz)).div
      ((hb n hn).2 z hz) (hne n hn z hz)⟩
  have hfamily {F : ℕ → ℂ → ℂ} (hF : ∀ n ∈ T, HolomorphicOn V (F n)) :
      ∀ w ∈ F '' T, HolomorphicOn V w := by
    rintro _ ⟨n, hn, rfl⟩
    exact hF n hn
  have hnorm := normal_of_omits_two V (g '' T) 0 1 hV zero_ne_one (hfamily hg) (by
    rintro _ ⟨n, hn, rfl⟩ z hz
    refine ⟨div_ne_zero (sub_ne_zero.mpr (homit n hn z hz).1) (hne n hn z hz), ?_⟩
    intro he
    have hh := (div_eq_iff (hne n hn z hz)).mp he
    exact (homit n hn z hz).2 (by simp only [one_mul] at hh; exact sub_eq_iff_eq_add'.mp hh))
  apply (normal_iff_sphericalDeriv_bounded V _ hV (hfamily hf)).2
  intro K hK hKV
  obtain ⟨B, hB⟩ :=
    (normal_iff_sphericalDeriv_bounded V _ hV (hfamily hg)).1 hnorm K hK hKV
  obtain ⟨C₁, hC₁⟩ := norm_deriv_bounded_on_compact hV.2.1 hK hKV ha
    (fun n hn z hz => (hab n hn z hz).1)
  obtain ⟨C₂, hC₂⟩ := norm_deriv_bounded_on_compact hV.2.1 hK hKV hb
    (fun n hn z hz => (hab n hn z hz).2.2)
  let L := (1 + M) / c
  have hL : 0 ≤ L := div_nonneg (by linarith) hc.le
  refine ⟨max C₁ 0 + max C₂ 0 * (2 * L) + M * (max B 0 * (1 + 2 * L ^ 2)), ?_⟩
  rintro _ ⟨n, hn, rfl⟩ z hz
  have hzV := hKV hz
  have ha₀ := (hab n hn z hzV).1
  have hb₀ := (hab n hn z hzV).2.1
  have hb₁ := (hab n hn z hzV).2.2
  have heq (y : ℂ) (hy : y ∈ V) : a n y + b n y * g n y = f n y := by
    dsimp [g]
    rw [mul_comm (b n y), div_mul_cancel₀ _ (hne n hn y hy)]
    ring
  have hd := (((ha n hn).2 z hzV).hasDerivAt.add
      (((hb n hn).2 z hzV).hasDerivAt.mul ((hg n hn).2 z hzV).hasDerivAt)).congr_of_eventuallyEq
        ((show ∀ᶠ y in 𝓝 z, y ∈ V from hV.2.1.mem_nhds hzV).mono fun y hy => (heq y hy).symm)
  have hfd := hd.deriv
  have hg₁ : ‖g n z‖ ≤ L * (1 + ‖f n z‖) := by
    calc
      ‖g n z‖ = ‖f n z - a n z‖ / ‖b n z‖ := norm_div _ _
      _ ≤ (‖f n z‖ + M) / c :=
        div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add le_rfl ha₀)) hc hb₀
      _ ≤ L * (1 + ‖f n z‖) := by
        dsimp [L]
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hc.le
        nlinarith [norm_nonneg (f n z)]
  have hg₂ : ‖g n z‖ ≤ (2 * L) * (1 + ‖f n z‖ ^ 2) := by
    refine hg₁.trans ?_
    have hh : 1 + ‖f n z‖ ≤ 2 * (1 + ‖f n z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖f n z‖ - 1)]
    calc
      _ ≤ L * (2 * (1 + ‖f n z‖ ^ 2)) := mul_le_mul_of_nonneg_left hh hL
      _ = _ := by ring
  have hg₃ : 1 + ‖g n z‖ ^ 2 ≤ (1 + 2 * L ^ 2) * (1 + ‖f n z‖ ^ 2) := by
    have hh : (1 + ‖f n z‖) ^ 2 ≤ 2 * (1 + ‖f n z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖f n z‖ - 1)]
    calc
      _ ≤ 1 + (L * (1 + ‖f n z‖)) ^ 2 := by gcongr
      _ = 1 + L ^ 2 * (1 + ‖f n z‖) ^ 2 := by ring
      _ ≤ 1 + L ^ 2 * (2 * (1 + ‖f n z‖ ^ 2)) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖f n z‖]
  have hgd : ‖deriv (g n) z‖ ≤ max B 0 * ((1 + 2 * L ^ 2) * (1 + ‖f n z‖ ^ 2)) := by
    have ht := (hB _ (mem_image_of_mem _ hn) z hz).trans (le_max_left B 0)
    change ‖deriv (g n) z‖ / (1 + ‖g n z‖ ^ 2) ≤ max B 0 at ht
    exact ((div_le_iff₀ (by positivity)).mp ht).trans
      (mul_le_mul_of_nonneg_left hg₃ (le_max_right _ _))
  change ‖deriv (f n) z‖ / (1 + ‖f n z‖ ^ 2) ≤ _
  apply (div_le_iff₀ (by positivity)).2
  rw [hfd]
  calc
    _ ≤ ‖deriv (a n) z‖ + (‖deriv (b n) z‖ * ‖g n z‖ + ‖b n z‖ * ‖deriv (g n) z‖) := by
      have hterms := norm_add_le (deriv (b n) z * g n z) (b n z * deriv (g n) z)
      rw [norm_mul, norm_mul] at hterms
      exact (norm_add_le _ _).trans (add_le_add le_rfl hterms)
    _ ≤ max C₁ 0 * (1 + ‖f n z‖ ^ 2) +
        (max C₂ 0 * (2 * L * (1 + ‖f n z‖ ^ 2)) +
          M * (max B 0 * ((1 + 2 * L ^ 2) * (1 + ‖f n z‖ ^ 2)))) := by
      gcongr
      · exact (hC₁ n hn z hz).trans ((le_max_left _ _).trans
          (le_mul_of_one_le_right (le_max_right _ _) (by simp)))
      · exact (hC₂ n hn z hz).trans (le_max_left _ _)
    _ = _ := by ring

private theorem two_finite_values {p : Fin 3 → Sphere} (hp : Function.Injective p) :
    ∃ i j, i ≠ j ∧ p i ≠ sphereInfty ∧ p j ≠ sphereInfty := by
  by_cases h₀ : p 0 = sphereInfty
  · refine ⟨1, 2, by decide, ?_, ?_⟩
    · exact fun h => (show (1 : Fin 3) ≠ 0 by decide) (hp (h.trans h₀.symm))
    · exact fun h => (show (2 : Fin 3) ≠ 0 by decide) (hp (h.trans h₀.symm))
  by_cases h₁ : p 1 = sphereInfty
  · exact ⟨0, 2, by decide, h₀, fun h =>
      (show (2 : Fin 3) ≠ 1 by decide) (hp (h.trans h₁.symm))⟩
  · exact ⟨0, 1, by decide, h₀, h₁⟩

theorem spherical_ultralimit_of_omits_sections :
    Specs.YeChenExp.NormalUltra.spherical_ultralimit_of_omits_sections_type := by
  intro U O D f a A hD hf hsec hdisj homit
  apply spherical_ultralimit_of_normal U O D f hD
  intro x hx
  obtain ⟨i, j, hij, hif, hjf⟩ := two_finite_values (hdisj x hx)
  let p := scalarFinitePart (A i) x
  let q := scalarFinitePart (A j) x
  have hp : A i x = sphereFinite p := sphere_eq_finiteCoordinate_of_ne_infty hif
  have hq : A j x = sphereFinite q := sphere_eq_finiteCoordinate_of_ne_infty hjf
  have hpq : q ≠ p := fun he => hij ((hdisj x hx) (hp.trans (he ▸ hq.symm)))
  let ε := ‖q - p‖ / 4
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq)) (by norm_num)
  obtain ⟨r₁, hr₁, hr₁D, he₁⟩ :=
    section_close_to_finite_center U hD.2.1 (hsec i).1 (hsec i).2 hx hif hε
  obtain ⟨r₂, hr₂, _, he₂⟩ :=
    section_close_to_finite_center U hD.2.1 (hsec j).1 (hsec j).2 hx hjf hε
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hri : closedBall x r ⊆ closedBall x r₁ := closedBall_subset_closedBall (min_le_left _ _)
  have hrj : closedBall x r ⊆ closedBall x r₂ := closedBall_subset_closedBall (min_le_right _ _)
  have hrD := hri.trans hr₁D
  let V := ball x r
  let a₁ n := scalarFinitePart (a i n)
  let a₂ n := scalarFinitePart (a j n)
  let b n z := a₂ n z - a₁ n z
  let T := {n | V ⊆ O n ∧ HolomorphicOn V (f n) ∧
    PlaneSphereHolomorphicOn (O n) (a i n) ∧ PlaneSphereHolomorphicOn (O n) (a j n) ∧
    (∀ z ∈ V, a i n z ≠ sphereInfty ∧ ‖a₁ n z - p‖ < ε) ∧
    (∀ z ∈ V, a j n z ≠ sphereInfty ∧ ‖a₂ n z - q‖ < ε) ∧
    ∀ z ∈ O n, ∀ k, sphereFinite (f n z) ≠ a k n z}
  have hT : T ∈ freeFilter U := by
    filter_upwards [((hsec i).2 _ (isCompact_closedBall x r) hrD).1,
      hf, (hsec i).1, (hsec j).1, he₁, he₂, homit] with n hn hfn hi hj h₁ h₂ ho
    have hs : V ⊆ O n := ball_subset_closedBall.trans hn
    exact ⟨hs, ⟨isOpen_ball, fun z hz => hfn.2 z (hs hz)⟩, hi, hj,
      fun z hz => h₁ z (hri (ball_subset_closedBall hz)),
      fun z hz => h₂ z (hrj (ball_subset_closedBall hz)), ho⟩
  refine ⟨r, T, hr, hrD, hT, fun n hn => ⟨hn.1, hn.2.1⟩, ?_⟩
  have ha₁ (n : ℕ) (hn : n ∈ T) : HolomorphicOn V (a₁ n) :=
    ⟨isOpen_ball, fun z hz =>
      (planeSphereHolomorphicAt_finite (hn.2.2.1.2 z (hn.1 hz)) (hn.2.2.2.2.1 z hz).1).differentiableAt⟩
  have ha₂ (n : ℕ) (hn : n ∈ T) : HolomorphicOn V (a₂ n) :=
    ⟨isOpen_ball, fun z hz =>
      (planeSphereHolomorphicAt_finite (hn.2.2.2.1.2 z (hn.1 hz)) (hn.2.2.2.2.2.1 z hz).1).differentiableAt⟩
  have hb (n : ℕ) (hn : n ∈ T) : HolomorphicOn V (b n) :=
    ⟨isOpen_ball, fun z hz => ((ha₂ n hn).2 z hz).sub ((ha₁ n hn).2 z hz)⟩
  have hεn : 0 ≤ ε := hε.le
  apply normal_of_omits_bounded_sections (a := a₁) (b := b)
    (M := ‖p‖ + ‖q‖ + 2 * ε) (ball_domain x hr) hε (by positivity)
    (fun n hn => hn.2.1) ha₁ hb
  · intro n hn z hz
    have h₁ := (hn.2.2.2.2.1 z hz).2
    have h₂ := (hn.2.2.2.2.2.1 z hz).2
    have ha₁bound := norm_sub_norm_le (a₁ n z) p
    have ha₂bound := norm_sub_norm_le (a₂ n z) q
    have hupper : ‖b n z‖ ≤ ‖a₂ n z‖ + ‖a₁ n z‖ := norm_sub_le _ _
    have hlower : ‖q - p‖ ≤ ‖q - a₂ n z‖ + (‖b n z‖ + ‖a₁ n z - p‖) := by
      calc
        ‖q - p‖ = ‖(q - a₂ n z) + ((a₂ n z - a₁ n z) + (a₁ n z - p))‖ := by
          congr 1
          ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    rw [norm_sub_rev q (a₂ n z)] at hlower
    refine ⟨by linarith [norm_nonneg q], ?_, by linarith⟩
    have hεeq : ‖q - p‖ = 4 * ε := by dsimp [ε]; ring
    linarith
  · intro n hn z hz
    have h₁ := hn.2.2.2.2.1 z hz
    have h₂ := hn.2.2.2.2.2.1 z hz
    have he₁' : a i n z = sphereFinite (a₁ n z) :=
      sphere_eq_finiteCoordinate_of_ne_infty h₁.1
    have he₂' : a j n z = sphereFinite (a₂ n z) :=
      sphere_eq_finiteCoordinate_of_ne_infty h₂.1
    have ho := hn.2.2.2.2.2.2 z (hn.1 hz)
    constructor
    · exact fun he => ho i (he₁'.symm ▸ congrArg sphereFinite he)
    · intro he
      have he' : f n z = a₂ n z := by dsimp [b] at he; linear_combination he
      exact ho j (he₂'.symm ▸ congrArg sphereFinite he')

theorem spherical_ultralimit_of_omits_triples :
    Specs.YeChenExp.NormalUltra.spherical_ultralimit_of_omits_triples_type := by
  intro U O D f a A hD hf hO ha hi ho
  apply spherical_ultralimit_of_omits_sections U O D f (fun i n _ => a i n) (fun i _ => A i) hD hf
  · intro i
    refine ⟨hf.mono (fun n hn => planeSphereHolomorphicOn_const _ _ hn.1), ?_⟩
    intro K hK hKD
    refine ⟨hO K hK hKD, fun ε hε => ?_⟩
    have he : ∀ᶠ n in freeFilter U, Chordal.chordal (A i) (a i n) < ε := by
      let : MetricSpace Sphere := sphereMetric
      filter_upwards [Metric.tendsto_nhds.mp (ha i) ε hε] with n hn
      rwa [Chordal.chordal_comm, ← sphere_dist]
    exact he.mono fun _ hn _ _ => hn
  · exact fun _ _ => hi
  · exact ho

end YeChenExp
