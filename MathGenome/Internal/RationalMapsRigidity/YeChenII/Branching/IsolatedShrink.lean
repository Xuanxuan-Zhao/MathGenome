import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolatedShrink
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits

open Filter Set Metric Function
open scoped Topology

namespace YeChenII.IsolatedShrink

open IsolatedShrinkSpec
open LimitSpec (ordinaryFilter freeFilter jointFilter chartInverse)
open GermSpec (Model Holomorphic)
open D12Complex (SphereCoordinate sphereCoordinate)
open private holomorphic_restrict chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private componentwiseNonconstant_of_injOn degree_one_of_injOn
  injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private sphericalDist_triangle sphericalDist_comm sphericalDist_le_half_pi
  physicalChart_injective physicalChart_holomorphic exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

noncomputable section

set_option linter.style.haveILetI false

private theorem prefix_at_add {f : S → S} {P : ℂ → S} (j i : ℕ) (z : ℂ) :
    physicalPrefix f P (j + i) z = (f^[j]) (physicalPrefix f P i z) :=
  iterate_add_apply f j i (P z)

private theorem prefixes_omit_critical {d : ℕ} (f : Rat d) {h : ℕ}
    {P : ℂ → S} {a : ℝ} (hP : PlaneSphereHolomorphicOn (disk 0 a) P)
    (hh : InjOn (physicalPrefix f.val P h) (disk 0 a)) {i : ℕ} (hi : i < h) :
    PlaneSphereUnivalentOn (disk 0 a) (physicalPrefix f.val P i) ∧
      Disjoint (physicalPrefix f.val P i '' disk 0 a) (criticalSet univ f.val) := by
  let H := physicalPrefix f.val P
  have hinj {k : ℕ} (hk : k ≤ h) : InjOn (H k) (disk 0 a) := by
    intro x hx y hy he
    apply hh hx hy
    rw [← Nat.sub_add_cancel hk, prefix_at_add, prefix_at_add]
    exact congrArg (f.val^[h-k]) he
  obtain ⟨g, hg⟩ := rat_iterate f i
  have hhol : Holomorphic (M := .plane) (N := .sphere) (disk 0 a) (H i) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hP (show Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[i]) by
        rw [← show g.val = f.val^[i] from hg]
        exact rat_holomorphic g) (mapsTo_univ _ _)
  refine ⟨⟨hhol, hinj hi.le⟩, disjoint_left.mpr ?_⟩
  rintro p ⟨z, hz, rfl⟩ hp
  have hopen : IsOpen (H i '' disk 0 a) :=
    Germs.open_image hhol (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere) isOpen_ball (hinj hi.le))
      isOpen_ball Subset.rfl
  have hfhol : Holomorphic (M := .sphere) (N := .sphere) (H i '' disk 0 a) f.val :=
    holomorphic_restrict (rat_holomorphic f) hopen (subset_univ _)
  have hfinj : InjOn f.val (H i '' disk 0 a) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have hxy : x = y := hinj (Nat.succ_le_of_lt hi) hx hy (show H (i + 1) x = H (i + 1) y by
      change physicalPrefix _ _ (i + 1) x = physicalPrefix _ _ (i + 1) y
      rw [Nat.add_comm i 1, prefix_at_add, prefix_at_add, iterate_one]
      exact he)
    rw [hxy]
  have hone : localDegree f.val (H i z) = 1 :=
    degree_one_of_injOn hfhol hfinj (mem_image_of_mem _ hz)
  have hhcrit : 1 < localDegree f.val (H i z) := hp.2
  omega

/-- A proper prefix cannot meet a forward image on the smaller disk at a
positive time below the return time, even across the return. -/
private theorem disjoint_forward {f : S → S} {P : ℂ → S} {M : ℂ → ℂ}
    {B D : Set ℂ} {h i j : ℕ} (hi : i < h) (hj : j < h) (hj0 : 0 < j)
    (hBD : B ⊆ D) (hM : MapsTo M B D)
    (hret : EqOn (physicalPrefix f P h) (P ∘ M) B)
    (hiso : IsolatedUpTo f h (P '' D)) :
    Disjoint (physicalPrefix f P i '' B) ((f^[j]) '' (physicalPrefix f P i '' B)) := by
  have hsub : ∀ k, physicalPrefix f P k '' D = (f^[k]) '' (P '' D) :=
    fun k => (image_image (f^[k]) P D).symm
  have hdis {k : ℕ} (hk : k < h) (hne : i ≠ k) :
      Disjoint (physicalPrefix f P i '' D) (physicalPrefix f P k '' D) := by
    rw [hsub, hsub]
    rcases lt_or_gt_of_ne hne with hik | hki
    · exact hiso.2 i k hik hk
    · exact (hiso.2 k i hki hi).symm
  apply Disjoint.mono_left (image_mono hBD)
  by_cases hjih : j + i < h
  · refine (hdis hjih (by omega)).mono_right ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hBD hz, prefix_at_add j i z⟩
  · let k := j + i - h
    have hk : k + h = j + i := by dsimp [k]; omega
    refine (hdis (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega)).mono_right ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨M z, hM hz, ?_⟩
    rw [← prefix_at_add, ← hk, prefix_at_add, hret hz]
    rfl

private theorem diameter_bound {W : Set S} {x : S} {r : ℝ} (hr : 0 ≤ r)
    (hW : W ⊆ sphericalDisk x r) : sphericalDiam W ≤ 2 * r := by
  let E := {d | ∃ p ∈ W, ∃ q ∈ W, d = sphericalDist p q}
  change sSup E ≤ 2 * r
  by_cases hn : E.Nonempty
  · apply csSup_le hn
    rintro _ ⟨p, hp, q, hq, rfl⟩
    have hp' : sphericalDist x p < r := hW hp
    have hq' : sphericalDist x q < r := hW hq
    have ht := sphericalDist_triangle p x q
    rw [sphericalDist_comm p x] at ht
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    positivity

/-- If positive-size prefixes persist, take a cluster point of their centers
and scales. A fixed spherical disk then returns at one chosen time and has
no return at that same time along arbitrarily late members of the filter. -/
private theorem derivative_shrink {ι : Type} (L : Filter ι) {f : S → S}
    {h : ι → ℕ} {x y : ι → ℕ → S} {β : ι → ℕ → ℝ} {W : ι → ℕ → Set S}
    {A B : ℝ} (hA : 0 < A) (hh : Tendsto h L atTop)
    (hdata : ∀ᶠ n in L, 0 < h n ∧ ∀ i < h n,
      0 < β n i ∧ β n i ≤ B ∧
      sphericalDisk (x n i) (A * β n i) ⊆ W n i ∧
      sphericalDist (x n i) (y n i) ≤ A / 8 * β n i ∧
      (f^[h n]) (x n i) = y n i ∧
      ∀ j, 0 < j → j < h n → Disjoint (W n i) ((f^[j]) '' W n i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in L, ∀ i < h n, β n i < ε := by
  classical
  intro ε hε
  by_contra hfail
  have hbad : ∃ᶠ n in L, ∃ i < h n, ε ≤ β n i := by
    simpa only [not_forall, not_lt, exists_prop] using (Filter.not_eventually.mp hfail)
  let k : ι → ℕ := fun n => if hn : ∃ i < h n, ε ≤ β n i then hn.choose else 0
  let T : Set ι := {n | ∃ i < h n, ε ≤ β n i}
  let F := L ⊓ 𝓟 T
  have : F.NeBot := frequently_mem_iff_neBot.mp hbad
  have hFL : F ≤ L := inf_le_left
  have hk : ∀ᶠ n in F, k n < h n ∧ ε ≤ β n (k n) := by
    have ht : ∀ᶠ n in F, n ∈ T := (show F ≤ 𝓟 T from inf_le_right) (mem_principal_self T)
    filter_upwards [ht] with n hn
    change ∃ i < h n, ε ≤ β n i at hn
    simpa only [k, dite_eq_left hn] using hn.choose_spec
  have hd := hdata.filter_mono hFL
  obtain ⟨m, _, hm, hcompact⟩ := sphericalMetric
  letI : MetricSpace S := m
  letI : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
  letI : CompactSpace S := hcompact
  let u : ι → S × ℝ := fun n => (x n (k n), β n (k n))
  have hK : IsCompact ((univ : Set S) ×ˢ Icc ε B) := isCompact_univ.prod isCompact_Icc
  have huK : ∀ᶠ n in F, u n ∈ (univ : Set S) ×ˢ Icc ε B := by
    filter_upwards [hk, hd] with n hn hn'
    exact ⟨mem_univ _, hn.2, (hn'.2 _ hn.1).2.1⟩
  obtain ⟨p, hp, hcl⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr
    (show ((univ : Set S) ×ˢ Icc ε B) ∈ map u F from huK))
  let t : ℝ := p.2
  have ht : 0 < t := hε.trans_le hp.2.1
  let V := sphericalDisk p.1 (A * t / 2)
  have hnear : ∃ᶠ n in F,
      sphericalDist p.1 (x n (k n)) < A * t / 8 ∧
      |β n (k n) - t| < t / 4 := by
    have hb₁ := Metric.ball_mem_nhds p.1 (show 0 < A * t / 8 by positivity)
    have hb₂ := Metric.ball_mem_nhds t (show 0 < t / 4 by positivity)
    have hb := Filter.prod_mem_prod hb₁ hb₂
    have hnh := hcl.frequently (show ∀ᶠ z in 𝓝 p, z ∈
        Metric.ball p.1 (A * t / 8) ×ˢ Metric.ball t (t / 4) by
      rw [nhds_prod_eq]
      exact hb)
    apply hnh.mono
    intro n hn
    have h₁ := Metric.mem_ball.mp hn.1
    have h₂ := Metric.mem_ball.mp hn.2
    exact ⟨by rw [dist_comm, hm] at h₁; exact h₁, by simpa [Real.dist_eq] using h₂⟩
  have hgood : ∃ᶠ n in F, V ⊆ W n (k n) ∧ x n (k n) ∈ V ∧
      (f^[h n]) (x n (k n)) ∈ V := by
    apply ((hnear.and_eventually hk).and_eventually hd).mono
    rintro n ⟨⟨⟨hn, hnβ⟩, hnk, _⟩, _, hnd⟩
    obtain ⟨_, _, hsub, hxy, hret, _⟩ := hnd (k n) hnk
    have hβ := abs_lt.mp hnβ
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      apply hsub
      have hz' : sphericalDist p.1 z < A * t / 2 := hz
      have htri := sphericalDist_triangle (x n (k n)) p.1 z
      rw [sphericalDist_comm (x n (k n)) p.1] at htri
      change sphericalDist (x n (k n)) z < A * β n (k n)
      nlinarith
    · change sphericalDist p.1 (x n (k n)) < A * t / 2
      nlinarith
    · rw [hret]
      change sphericalDist p.1 (y n (k n)) < A * t / 2
      have htri := sphericalDist_triangle p.1 (x n (k n)) (y n (k n))
      nlinarith
  obtain ⟨n₀, ⟨_, hx₀, hy₀⟩, h₀, _⟩ := (hgood.and_eventually hd).exists
  have hlarge : ∀ᶠ n in F, h n₀ < h n :=
    ((tendsto_atTop.1 hh (h n₀ + 1)).mono fun _ hn => Nat.lt_of_succ_le hn).filter_mono hFL
  obtain ⟨n, hall⟩ :=
    (((hgood.and_eventually hk).and_eventually hd).and_eventually hlarge).exists
  have hsub := hall.1.1.1.1
  have hkn := hall.1.1.2.1
  have hdn := hall.1.2.2
  exact disjoint_left.mp ((hdn _ hkn).2.2.2.2.2 (h n₀) h₀ hall.2)
    (hsub hy₀) ⟨_, hsub hx₀, rfl⟩

theorem physicalShrink : physicalShrink_type := by
  intro R r δ η hδ hδr hrR hη
  let a := δ / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a < δ := by dsimp [a]; linarith
  have har : a < r := haδ.trans_le hδr
  have haR : a < R := har.trans hrR
  have hcenter : closedBall (0 : ℂ) 0 ⊆ disk 0 a :=
    closedBall_subset_ball ha
  obtain ⟨c, C, r₀, hc, hC, hr₀, hballs⟩ :=
    sphericalDistortionDisks 0 0 a 0 η ha le_rfl hη hcenter
  obtain ⟨⟨B, _, hB, _, hder⟩, _⟩ :=
    sphericalDistortionDerivatives 0 0 a 0 η ha le_rfl hη hcenter
  let b := min a r₀ / 2
  have hb : 0 < b := half_pos (lt_min ha hr₀)
  have hba : b < a := by
    dsimp [b]
    linarith [min_le_left a r₀]
  have hbr₀ : b < r₀ := by
    dsimp [b]
    linarith [min_le_right a r₀]
  let e := min b (c * b / (8 * C)) / 2
  have he : 0 < e := half_pos (lt_min hb (by positivity))
  have heb : e < b := by
    dsimp [e]
    linarith [min_le_left b (c * b / (8 * C))]
  have heC : C * e ≤ c * b / 8 := by
    have he' : e ≤ c * b / (8 * C) := by
      dsimp [e]
      linarith [min_le_right b (c * b / (8 * C)), show 0 < c * b / (8 * C) by positivity]
    have hh := (le_div_iff₀ (show 0 < 8 * C by positivity)).mp he'
    linarith
  refine ⟨a, b, e, hb, hba, haδ, he, ?_⟩
  intro d f hsep ι L h P M hh hinput
  obtain ⟨p, hp, q, hq, hpq⟩ := hsep
  let H n i := physicalPrefix f.val (P n) i
  let β n i := planeSphericalDeriv (H n i) 0
  let W n i := H n i '' disk 0 b
  have hzero : (0 : ℂ) ∈ closedBall 0 0 := mem_closedBall_self le_rfl
  have hfamily : ∀ᶠ n in L, ∀ i < h n, H n i ∈ GeomDistortionSpec.family (disk 0 a) η := by
    filter_upwards [hinput] with n hn i hi
    obtain ⟨hP, hret, _, hM, _, _⟩ := hn
    have har' : disk (0 : ℂ) a ⊆ disk 0 r := ball_subset_ball har.le
    have hP' : PlaneSphereHolomorphicOn (disk 0 a) (P n) :=
      ⟨isOpen_ball, fun z hz => hP.1.2 z (ball_subset_ball haR.le hz)⟩
    have hinj : InjOn (H n (h n)) (disk 0 a) := by
      intro z hz w hw hzw
      apply hM hz hw
      apply hP.2 (hret.2.1 (har' hz)) (hret.2.1 (har' hw))
      exact (hret.2.2 (har' hz)).symm.trans (hzw.trans (hret.2.2 (har' hw)))
    obtain ⟨huni, homit⟩ := prefixes_omit_critical f hP' hinj hi
    exact ⟨huni, p, q, fun hm => disjoint_left.mp homit hm hp,
      fun hm => disjoint_left.mp homit hm hq, hpq⟩
  have hβ : ∀ ε > (0 : ℝ), ∀ᶠ n in L, ∀ i < h n, β n i < ε := by
    apply derivative_shrink L (f := f.val) (h := h) (β := β) (W := W)
      (x := fun n i => H n i 0) (y := fun n i => H n i (M n 0))
      (A := c * b) (B := B) (mul_pos hc hb) hh
    filter_upwards [hfamily, hinput] with n hfn hn
    obtain ⟨_, hret, hiso, _, hnear, hmaps⟩ := hn
    refine ⟨hiso.1, fun i hi => ?_⟩
    have hf := hfn i hi
    have hp := (hder _ hf 0 hzero).1
    refine ⟨hp, (hder _ hf 0 hzero).2.1,
      (hballs _ hf 0 hzero b hb hbr₀).1, ?_, ?_, ?_⟩
    · have hmem : M n 0 ∈ disk 0 e := hnear
      have hout : sphericalDist (H n i 0) (H n i (M n 0)) < C * e * β n i :=
        (hballs _ hf 0 hzero e he (heb.trans hbr₀)).2 (mem_image_of_mem _ hmem)
      exact hout.le.trans (mul_le_mul_of_nonneg_right heC hp.le)
    · change (f.val^[h n]) (physicalPrefix f.val (P n) i 0) = _
      rw [← prefix_at_add, Nat.add_comm (h n) i, prefix_at_add]
      have heq : physicalPrefix f.val (P n) (h n) 0 = P n (M n 0) :=
        hret.2.2 (mem_ball_self (ha.trans har))
      rw [heq]
      rfl
    · intro j hj hjh
      exact disjoint_forward hi hjh hj (ball_subset_ball (hba.trans haδ).le) hmaps
        (hret.2.2.mono (ball_subset_ball (hba.trans har).le)) hiso
  refine ⟨hfamily, ?_, ?_⟩
  · intro ε hε
    have hCb : 0 < 2 * (C * b) := by positivity
    filter_upwards [hfamily, hβ (ε / (2 * (C * b))) (div_pos hε hCb)] with n hn hsmall i hi
    have hp := (hder _ (hn i hi) 0 hzero).1
    refine (diameter_bound (by positivity) (hballs _ (hn i hi) 0 hzero b hb hbr₀).2).trans_lt ?_
    have hlt := (lt_div_iff₀ hCb).mp (hsmall i hi)
    linarith
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hfamily, hinput, hβ ε hε] with n hn hinputn ht
    have h0 := hinputn.2.2.1.1
    have hp : 0 < β n 0 := (hder _ (hn 0 h0) 0 hzero).1
    change dist (β n 0) 0 < ε
    simpa [Real.dist_eq, abs_of_pos hp] using ht 0 h0

open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem return_tests {ι : Type} {L : Filter ι} {M : ι → ℂ → ℂ}
    {D : ι → Set ℂ} {r a b δ e : ℝ} (ha : a < r) (hb : b < r) (hbδ : b < δ)
    (he : 0 < e) (hr : 0 < r)
    (hhol : ∀ᶠ n in L, HolomorphicOn (disk 0 r) (M n))
    (hlim : LimitSpec.TendstoLocallyUniformlyOn L dist D M (disk 0 r) id) :
    ∀ᶠ n in L, InjOn (M n) (disk 0 a) ∧ dist (M n 0) 0 < e ∧
      MapsTo (M n) (disk 0 b) (disk 0 δ) := by
  have hu : _root_.TendstoLocallyUniformlyOn M id L (disk 0 r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen (disk (0 : ℂ) r) from isOpen_ball)]
    intro K hKU hK
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (hlim.2 K hK hKU ε hε).mono fun n hn x hx => by
        rw [dist_comm]
        exact hn x hx
  have hdiff : ∀ᶠ n in L, DifferentiableOn ℂ (M n) (disk 0 r) :=
    hhol.mono fun _ hn z hz => (hn.2 z hz).differentiableWithinAt
  have hder := hu.deriv hdiff isOpen_ball
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen (disk (0 : ℂ) r) from isOpen_ball)] at hder
  have hclose := Metric.tendstoUniformlyOn_iff.mp
    (hder (closedBall 0 a) (closedBall_subset_ball ha) (isCompact_closedBall 0 a))
    (1 / 2) (by norm_num)
  have hnear := hlim.2 {0} isCompact_singleton
    (singleton_subset_iff.mpr (mem_ball_self hr)) e he
  have hmaps := hlim.2 (closedBall 0 b) (isCompact_closedBall 0 b)
    (closedBall_subset_ball hb) (δ - b) (sub_pos.mpr hbδ)
  filter_upwards [hhol, hclose, hnear, hmaps] with n hn hcn hnn hmn
  refine ⟨(injOn_of_derivative_close (convex_closedBall (0 : ℂ) a) one_ne_zero
    (fun z hz => (show DifferentiableAt ℂ (M n) z from hn.2 z (closedBall_subset_ball ha hz)))
    (fun z hz => ?_)).mono ball_subset_closedBall, hnn 0 (mem_singleton 0), ?_⟩
  · have H := hcn z hz
    rw [dist_comm, dist_eq_norm] at H
    simpa only [comp_apply, deriv_id, norm_one] using H.le
  · intro z hz
    have h₁ := hmn z (ball_subset_closedBall hz)
    have h₂ := dist_triangle (M n z) z (0 : ℂ)
    have hz' : dist z 0 < b := hz
    change dist (M n z) 0 < δ
    simp only [id_eq] at h₁
    linarith

private theorem physicalChart_univalent {c : SphereCoordinate} {u : UnitPhase} {y : S}
    {s : ℝ} (hs : 0 < s) :
    PlaneSphereUnivalentOn univ (A c u y s) :=
  ⟨⟨isOpen_univ, fun z _ => physicalChart_holomorphic c u y s hs z⟩,
    (physicalChart_injective c u y s hs).injOn⟩

private theorem chartReturn_holomorphic {d : ℕ} (f : Rat d) {h : ℕ}
    {P : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hP : PlaneSphereUnivalentOn univ P)
    (hr : ChartReturnOn f.val h P (chartPrefix f.val P univ h) univ U) :
    HolomorphicOn U (chartPrefix f.val P univ h) := by
  obtain ⟨g, hg⟩ := rat_iterate f h
  have hh : Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[h]) := by
    rw [← show g.val = f.val^[h] from hg]
    exact rat_holomorphic g
  have hH : Holomorphic (M := .plane) (N := .sphere) U (physicalPrefix f.val P h) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (holomorphic_restrict hP.1 hU (subset_univ _)) hh (mapsTo_univ _ _)
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane) hH
    (inverse_holomorphic hP.1 hP.2) (fun z hz => ⟨chartPrefix f.val P univ h z,
      mem_univ _, (hr.2.2 hz).symm⟩)

private theorem isolated_mono {f : S → S} {h : ℕ} {D U : Set S}
    (hiso : IsolatedUpTo f h D) (hU : U ⊆ D) : IsolatedUpTo f h U :=
  ⟨hiso.1, fun i j hij hj => (hiso.2 i j hij hj).mono (image_mono hU) (image_mono hU)⟩

theorem fixedShrink : fixedShrink_type := by
  intro d f h c phase y s R δ H hh
  let P := fun n => A (c n) (phase n) (y n) (s n)
  let M := fun n => chartPrefix f.val (P n) univ (h n)
  obtain ⟨hd, hR, hδ, hs, hdata, hlim⟩ := H
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  obtain ⟨m, _, hm, _⟩ := sphericalMetric
  letI : MetricSpace S := m
  let η := sphericalDist p q
  have hη : 0 < η := by
    change 0 < DiskSpec.sphericalDist p q
    rw [← hm]
    exact dist_pos.mpr hpq
  let r := min R δ / 2
  have hr : 0 < r := half_pos (lt_min hR hδ)
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right R δ]
  obtain ⟨a, b, e, hb, hba, har, he, hshrink⟩ := physicalShrink R r r η
    hr le_rfl hrR hη
  have hrestrict : disk (0 : ℂ) r ⊆ disk 0 R := ball_subset_ball hrR.le
  have hhol : ∀ᶠ n in ordinaryFilter, HolomorphicOn (disk 0 r) (M n) := by
    filter_upwards [hdata] with n hn
    obtain ⟨_, hp', hret, _⟩ := hn
    exact chartReturn_holomorphic f isOpen_ball (physicalChart_univalent hp')
      ⟨subset_univ _, hret.2.1.mono_left hrestrict, hret.2.2.mono hrestrict⟩
  have hlim' : LimitSpec.TendstoLocallyUniformlyOn ordinaryFilter dist
      (fun n => chartPrefixDomain f.val (P n) univ (h n)) M (disk 0 r) id :=
    ⟨fun K hK hKr => hlim.1 K hK (hKr.trans hrestrict),
      fun K hK hKr => hlim.2 K hK (hKr.trans hrestrict)⟩
  have htests := return_tests har (hba.trans har) (hba.trans har) he hr hhol hlim'
  have hinput : ∀ᶠ n in ordinaryFilter,
      PlaneSphereUnivalentOn (disk 0 R) (P n) ∧
      ChartReturnOn f.val (h n) (P n) (M n) (disk 0 R) (disk 0 r) ∧
      IsolatedUpTo f.val (h n) (P n '' disk 0 r) ∧
      InjOn (M n) (disk 0 a) ∧ dist (M n 0) 0 < e ∧ MapsTo (M n) (disk 0 b) (disk 0 r) := by
    -- The return chart is global, so first use a compact disk inside the
    -- original convergence disk to bound the return values.
    have hmap := hlim.2 (closedBall 0 r) (isCompact_closedBall 0 r)
      (closedBall_subset_ball hrR) (R - r) (sub_pos.mpr hrR)
    filter_upwards [hdata, htests, hmap] with n hn ht hm'
    obtain ⟨_, hs', hret, hiso⟩ := hn
    have hPu : PlaneSphereUnivalentOn univ (P n) := physicalChart_univalent hs'
    refine ⟨⟨⟨isOpen_ball, fun z _ => hPu.1.2 z (mem_univ _)⟩,
      hPu.2.mono (subset_univ _)⟩,
      ⟨hrestrict, ?_, hret.2.2.mono hrestrict⟩,
      isolated_mono hiso (image_mono (ball_subset_ball hrδ.le)), ht⟩
    intro z hz
    have h₁ := hm' z (ball_subset_closedBall hz)
    have h₂ := dist_triangle (M n z) z (0 : ℂ)
    have hz' : dist z 0 < r := hz
    change dist (M n z) 0 < R
    change dist (M n z) z < R - r at h₁
    linarith
  obtain ⟨_, hdiam, _⟩ := hshrink f ⟨p, hp, q, hq, le_rfl⟩ ordinaryFilter h P M hh hinput
  have hbδ := (hba.trans har).trans hrδ
  refine ⟨b, hbδ.le, hd, hs, ⟨hb, (hba.trans har).trans hrR, ?_, hlim⟩, hdiam⟩
  filter_upwards [hdata] with n hn
  exact ⟨hn.1, hn.2.1, hn.2.2.1,
    isolated_mono hn.2.2.2 (image_mono (ball_subset_ball hbδ.le))⟩

open private twoPoint_subdisk from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion

private theorem image_physical_disk {c : SphereCoordinate} {phase : UnitPhase}
    {y : S} (hy : y ∈ (sphereCoordinate c).source) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht : 0 ≤ t) :
    A c phase y s '' disk 0 t = sphericalDisk y (Real.arctan (s * t)) := by
  have he := physicalChart_disk c phase y hy s hs (Real.arctan (s * t))
    (Real.arctan_nonneg.mpr (mul_nonneg hs.le ht)) (Real.arctan_lt_pi_div_two _)
  rw [Real.tan_arctan, mul_div_cancel_left₀ t hs.ne'] at he
  exact he

private theorem half_le_arctan {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  have h := Real.sin_le (Real.arctan_nonneg.mpr hx)
  rw [Real.sin_arctan] at h
  have hs := Real.sqrt_pos.2 (show 0 < 1 + x ^ 2 by positivity)
  have hb : Real.sqrt (1 + x ^ 2) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  exact ((le_div_iff₀ hs).2 (by nlinarith)).trans h

/-- Quantitative change of coordinates. The image of the small normalized disk
has preimages in the central part of the physical disk. The forward transition
is uniformly Lipschitz there. -/
private theorem normalized_transition {a b η : ℝ} (hb : 0 < b) (hba : b < a)
    (hη : 0 < η) :
    ∃ u v ρ κ K : ℝ, 0 < u ∧ u < v / 2 ∧ v < b ∧ 0 < ρ ∧ 0 < κ ∧ 0 < K ∧
      ∀ (P : ℂ → S) (c : SphereCoordinate) (phase : UnitPhase),
        P ∈ GeomDistortionSpec.family (disk 0 a) η →
        P 0 ∈ (sphereCoordinate c).source →
        let s := planeSphericalDeriv P 0
        let Q := A c phase (P 0) s
        let B := chartInverse univ Q ∘ P
        0 < s → s < κ →
        Q '' disk 0 ρ ⊆ P '' disk 0 u ∧
        P '' disk 0 v ⊆ Q '' univ ∧
        ∀ z ∈ closedBall 0 (v / 2), ∀ w ∈ closedBall 0 (v / 2),
          dist (B z) (B w) ≤ K * dist z w := by
  have ha := hb.trans hba
  have hcenter : closedBall (0 : ℂ) 0 ⊆ disk 0 a := closedBall_subset_ball ha
  obtain ⟨c₀, C, r₀, hc₀, hC, hr₀, hdist⟩ :=
    sphericalDistortionDisks 0 0 a 0 η ha le_rfl hη hcenter
  let v := min b r₀ / 2
  have hv : 0 < v := half_pos (lt_min hb hr₀)
  have hvb : v < b := by dsimp [v]; linarith [min_le_left b r₀]
  have hvr₀ : v < r₀ := by dsimp [v]; linarith [min_le_right b r₀]
  let u := v / 4
  have hu : 0 < u := by dsimp [u]; positivity
  have huv : u < v / 2 := by dsimp [u]; linarith
  let ρ := c₀ * u / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let T := 2 * C * v
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨J, hJ, hLip⟩ := twoPoint_subdisk (a := 0) hv
    (show 0 ≤ v / 2 by positivity) (half_lt_self hv)
  let K := J * J * (4 * T / v)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨u, v, ρ, 1 / T, K, hu, huv, hvb, hρ, by positivity, hK, ?_⟩
  intro P c phase hP hy s Q B hs hsmall
  have hQ : PlaneSphereUnivalentOn univ Q := physicalChart_univalent hs
  have hz : (0 : ℂ) ∈ closedBall 0 0 := mem_closedBall_self le_rfl
  have huv' : u < v := huv.trans (half_lt_self hv)
  have hsub₁ : Q '' disk 0 ρ ⊆ P '' disk 0 u := by
    rw [show Q '' disk 0 ρ = sphericalDisk (P 0) (Real.arctan (s * ρ)) from
      image_physical_disk hy hs hρ.le]
    apply Subset.trans _ (hdist P hP 0 hz u hu (huv'.trans hvr₀)).1
    intro x hx
    have hx' : sphericalDist (P 0) x < Real.arctan (s * ρ) := hx
    change sphericalDist (P 0) x < c₀ * u * s
    have hle := Real.arctan_le_self (show 0 ≤ s * ρ by positivity)
    apply hx'.trans_le (hle.trans ?_)
    dsimp [ρ]
    have hp : 0 ≤ c₀ * u * s := by positivity
    calc
      s * (c₀ * u / 2) = c₀ * u * s / 2 := by ring
      _ ≤ c₀ * u * s := by linarith
  have hsub₂ : P '' disk 0 v ⊆ Q '' disk 0 T := by
    rw [show Q '' disk 0 T = sphericalDisk (P 0) (Real.arctan (s * T)) from
      image_physical_disk hy hs hT.le]
    apply Subset.trans (hdist P hP 0 hz v hv hvr₀).2
    intro x hx
    have hx' : sphericalDist (P 0) x < C * v * s := hx
    have ht := half_le_arctan (show 0 ≤ s * T by positivity)
      ((lt_div_iff₀ hT).mp hsmall).le
    change sphericalDist (P 0) x < Real.arctan (s * T)
    dsimp [T] at ht
    linarith
  have hsub₃ : P '' disk 0 v ⊆ Q '' univ := hsub₂.trans (image_mono (subset_univ _))
  have hBmem : MapsTo B (disk 0 v) (disk 0 T) := by
    intro z hz'
    obtain ⟨w, hw, he⟩ := hsub₂ (mem_image_of_mem P hz')
    change chartInverse univ Q (P z) ∈ disk 0 T
    rw [← he, show chartInverse univ Q (Q w) = w from
      hQ.2.leftInvOn_invFunOn (mem_univ w)]
    exact hw
  have hBh : HolomorphicOn (disk 0 v) B :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
      (holomorphic_restrict hP.1.1 isOpen_ball (ball_subset_ball (hvb.trans hba).le))
      (inverse_holomorphic hQ.1 hQ.2) (mapsTo_iff_image_subset.mpr hsub₃)
  have hBi : InjOn B (disk 0 v) := by
    intro x hx y hy' he
    apply hP.1.2 (ball_subset_ball (hvb.trans hba).le hx)
      (ball_subset_ball (hvb.trans hba).le hy')
    exact (invFunOn_eq (hsub₃ (mem_image_of_mem P hx))).symm.trans
      ((congrArg Q he).trans (invFunOn_eq (hsub₃ (mem_image_of_mem P hy'))))
  have hB0 : B 0 = 0 := by
    have hQ0 : Q 0 = P 0 := by
      change DiskSpec.A c phase (P 0) s 0 = P 0
      unfold DiskSpec.A
      rw [mul_zero, rotationAt_center c phase (P 0) hy]
    change chartInverse univ Q (P 0) = 0
    rw [← hQ0]
    exact hQ.2.leftInvOn_invFunOn (mem_univ 0)
  have hbound : ‖deriv B 0‖ ≤ 4 * T / v := by
    have hout : (T : ℂ) ∉ B '' disk 0 v := by
      rintro ⟨z, hz, he⟩
      have hh := mem_ball_zero_iff.mp (hBmem hz)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT] at hh
      exact lt_irrefl T hh
    have hq : v * ‖deriv B 0‖ / 4 ≤ T := by
      by_contra! hlt
      apply hout
      have ht : (T : ℂ) ∈ disk (B 0) (v * ‖deriv B 0‖ / 4) := by
        rw [hB0]
        exact mem_ball_zero_iff.mpr (by simpa [Complex.norm_real, abs_of_pos hT] using hlt)
      exact quarter B 0 v hv ⟨hBh, hBi⟩ ht
    apply (le_div_iff₀ hv).2
    linarith
  refine ⟨hsub₁, hsub₃, ?_⟩
  intro z hz' w hw
  have hh := (hLip B ⟨hBh, hBi⟩ z hz' w hw).2
  rw [dist_eq_norm]
  refine hh.trans ?_
  have hCw := (hLip B ⟨hBh, hBi⟩ w hw 0
    (mem_closedBall_self (show 0 ≤ v / 2 by positivity))).1
  dsimp [K]
  calc
    _ ≤ J * (J * (4 * T / v)) * dist z w := by
      have hb' : ‖deriv B w‖ ≤ J * (4 * T / v) :=
        hCw.trans (mul_le_mul_of_nonneg_left hbound (by linarith))
      gcongr
    _ = _ := by ring

private theorem diameter_mono {U V : Set S} (hU : U.Nonempty) (hUV : U ⊆ V) :
    sphericalDiam U ≤ sphericalDiam V := by
  apply csSup_le_csSup
  · exact ⟨Real.pi / 2, by rintro _ ⟨x, _, y, _, rfl⟩; exact sphericalDist_le_half_pi x y⟩
  · obtain ⟨x, hx⟩ := hU
    exact ⟨sphericalDist x x, x, hx, x, hx, rfl⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hUV hx, y, hUV hy, rfl⟩

set_option maxHeartbeats 1200000 in
theorem jointShrink : jointShrink_type := by
  classical
  intro d f outer inner h P M R r δ H
  let L := freeFilter outer
  let N := freeFilter inner
  let J := jointFilter L N
  let F := fun n : ℕ × ℕ => (f n.1).val
  let s := fun n => planeSphericalDeriv (P n) 0
  obtain ⟨hsep, hδ, hδr, hrR, htime, hdata, hlim⟩ := H
  have hsep' := hsep
  obtain ⟨_, η, hη, hpair⟩ := hsep'
  obtain ⟨a, b, e, hb, hba, haδ, he, hshrink⟩ :=
    physicalShrink R r δ η hδ hδr hrR hη
  have har := haδ.trans_le hδr
  have hbr := hba.trans har
  have hr := hδ.trans_le hδr
  have htests := return_tests har hbr (hba.trans haδ) he hr
    (hdata.mono fun _ hn => hn.2.1) hlim
  have hinput : ∀ᶠ n in J,
      PlaneSphereUnivalentOn (disk 0 R) (P n) ∧
      ChartReturnOn (F n) (h n) (P n) (M n) (disk 0 R) (disk 0 r) ∧
      IsolatedUpTo (F n) (h n) (P n '' disk 0 δ) ∧
      InjOn (M n) (disk 0 a) ∧ dist (M n 0) 0 < e ∧
      MapsTo (M n) (disk 0 b) (disk 0 δ) := by
    filter_upwards [htests, hdata] with n ht hn using ⟨hn.1, hn.2.2.1, hn.2.2.2, ht⟩
  have hinner : ∀ᶠ l in L,
      (∀ᶠ n in N, ∀ i < h (l, n),
        physicalPrefix (f l).val (P (l, n)) i ∈ GeomDistortionSpec.family (disk 0 a) η) ∧
      PrefixDiametersShrink N (fun _ => (f l).val) (fun n => h (l, n))
        (fun n => P (l, n)) (disk 0 b) ∧ Tendsto (fun n => s (l, n)) N (𝓝 0) := by
    filter_upwards [eventually_curry_iff.mp hinput, htime] with l hd hl
    exact hshrink (f l) (hpair l) N (fun n => h (l, n)) (fun n => P (l, n))
      (fun n => M (l, n)) hl hd
  refine ⟨b, hb, hba.trans haδ, hinner.mono (fun _ hn => hn.2.1), ?_⟩
  obtain ⟨u, v, ρ, κ, K, hu, huv, hvb, hρ, hκ, hK, htrans⟩ :=
    normalized_transition hb hba hη
  obtain ⟨p, _, hp⟩ := compactJointUltralimit outer.val inner.val
    (univ : Set S) (fun l n => P (l, n) 0) isCompact_univ (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨c₀, phase₀, hpc, _⟩ := exists_rotation_center p
  let c : ℕ × ℕ → SphereCoordinate := fun _ => c₀
  let phase : ℕ × ℕ → UnitPhase := fun _ => phase₀
  let Q : ℕ × ℕ → ℂ → S := fun n => A (c n) (phase n) (P n 0) (s n)
  let B : ℕ × ℕ → ℂ → ℂ := fun n => chartInverse univ (Q n) ∘ P n
  let δ' := ρ / 2
  have hδ' : 0 < δ' := half_pos hρ
  have hδ'ρ : δ' < ρ := half_lt_self hρ
  have hc : ∀ᶠ n in J, P n 0 ∈ (sphereCoordinate (c n)).source :=
    hp.eventually ((chart_open (M := .sphere) c₀).mem_nhds hpc)
  have hfam : ∀ᶠ n in J, P n ∈ GeomDistortionSpec.family (disk 0 a) η := by
    apply eventually_curry_iff.mpr
    filter_upwards [hinner, eventually_curry_iff.mp hinput] with l hl hd
    filter_upwards [hl.1, hd] with n hn hd'
    exact hn 0 hd'.2.2.1.1
  have hs : Tendsto s J (𝓝 0) := Tendsto.curry (hinner.mono fun _ hn => hn.2.2)
  have hpos : ∀ᶠ n in J, 0 < s n := by
    have ha := hb.trans hba
    obtain ⟨⟨_, _, _, _, hbound⟩, _⟩ := sphericalDistortionDerivatives
      0 0 a 0 η ha le_rfl hη (closedBall_subset_ball ha)
    exact hfam.mono fun n hn => (hbound (P n) hn 0 (mem_closedBall_self le_rfl)).1
  have hgeom : ∀ᶠ n in J,
      Q n '' disk 0 ρ ⊆ P n '' disk 0 u ∧
      P n '' disk 0 v ⊆ Q n '' univ ∧
      ∀ z ∈ closedBall 0 (v / 2), ∀ w ∈ closedBall 0 (v / 2),
        dist (B n z) (B n w) ≤ K * dist z w := by
    filter_upwards [hfam, hc, hpos, hs.eventually_lt_const hκ] with n hn hcn hpn hsn
    exact htrans (P n) (c n) (phase n) hn hcn hpn hsn
  have hv : 0 < v := by linarith
  have huv' : u < v := huv.trans (half_lt_self hv)
  have hub := huv'.trans hvb
  have hur := hub.trans hbr
  have hmaps : ∀ᶠ n in J, MapsTo (M n) (disk 0 u) (disk 0 (v / 2)) := by
    have he := hlim.2 (closedBall 0 u) (isCompact_closedBall 0 u)
      (closedBall_subset_ball hur) (v / 2 - u) (sub_pos.mpr huv)
    filter_upwards [he] with n hn z hz
    have hh := hn z (ball_subset_closedBall hz)
    change dist (M n z) z < v / 2 - u at hh
    have hm := dist_triangle (M n z) z (0 : ℂ)
    have hzu : dist z 0 < u := hz
    change dist (M n z) 0 < v / 2
    linarith
  have hphys : ∀ᶠ n in J, ∀ z ∈ disk 0 ρ,
      ∃ w ∈ disk 0 u, P n w = Q n z ∧
        physicalPrefix (F n) (Q n) (h n) z = P n (M n w) ∧
        M n w ∈ disk 0 (v / 2) := by
    filter_upwards [hgeom, hmaps, hinput] with n hg hm hd z hz
    obtain ⟨w, hw, he⟩ := hg.1 (mem_image_of_mem _ hz)
    refine ⟨w, hw, he, ?_, hm hw⟩
    have he' : physicalPrefix (F n) (P n) (h n) w = P n (M n w) :=
      hd.2.1.2.2 (ball_subset_ball hur.le hw)
    exact ((congrArg ((F n)^[h n]) he).symm).trans he'
  have hret : ∀ᶠ n in J,
      ChartReturnOn (F n) (h n) (Q n) (chartPrefix (F n) (Q n) univ (h n))
        univ (disk 0 ρ) := by
    filter_upwards [hgeom, hphys] with n hg hp
    refine ⟨subset_univ _, mapsTo_univ _ _, ?_⟩
    intro z hz
    obtain ⟨w, _, _, he, hm⟩ := hp z hz
    have hmem := hg.2.1 (mem_image_of_mem (P n) (ball_subset_ball (half_lt_self hv).le hm))
    change physicalPrefix (F n) (Q n) (h n) z =
      Q n (chartInverse univ (Q n) (physicalPrefix (F n) (Q n) (h n) z))
    rw [he]
    exact (invFunOn_eq hmem).symm
  refine ⟨c, phase, ρ, δ', hsep, htime, ⟨hδ', hδ'ρ, ?_, ?_⟩,
    hinner.mono (fun _ hn => hn.2.2), ?_⟩
  · filter_upwards [hc, hpos, hret, hgeom, hinput] with n hcn hn hret' hg hd
    refine ⟨hcn, hn, hret', isolated_mono hd.2.2.1 ?_⟩
    exact ((image_mono (ball_subset_ball hδ'ρ.le)).trans hg.1).trans
      (image_mono (ball_subset_ball (hub.trans (hba.trans haδ)).le))
  · refine ⟨?_, ?_⟩
    · intro E hE hEρ
      filter_upwards [hret] with n hn z hz
      exact ⟨mem_univ _, ⟨_, mem_univ _, (hn.2.2 (hEρ hz)).symm⟩⟩
    · intro E hE hEρ ε hε
      have hsmall := hlim.2 (closedBall 0 u) (isCompact_closedBall 0 u)
        (closedBall_subset_ball hur) (ε / K) (div_pos hε hK)
      filter_upwards [hsmall, hphys, hgeom, hpos] with n ht hp hg hn z hz
      obtain ⟨w, hw, he, hr, hm⟩ := hp z (hEρ hz)
      have hBw : B n w = z := by
        change chartInverse univ (Q n) (P n w) = z
        rw [he]
        exact (physicalChart_univalent hn :
          PlaneSphereUnivalentOn univ (Q n)).2.leftInvOn_invFunOn (mem_univ z)
      change dist (chartInverse univ (Q n) (physicalPrefix (F n) (Q n) (h n) z)) z < ε
      rw [hr, ← hBw]
      change dist (B n (M n w)) (B n w) < ε
      refine (hg.2.2 _ (ball_subset_closedBall hm) _
        (ball_subset_closedBall (ball_subset_ball huv.le hw))).trans_lt ?_
      have ht' := (lt_div_iff₀ hK).mp (ht w (ball_subset_closedBall hw))
      simpa only [id_eq, mul_comm K] using ht'
  · filter_upwards [eventually_curry_iff.mp hgeom, hinner] with l hl hs'
    intro ε hε
    filter_upwards [hl, hs'.2.1 ε hε] with n hg hsmall i hi
    have hsub : Q (l, n) '' disk 0 δ' ⊆ P (l, n) '' disk 0 b :=
      ((image_mono (ball_subset_ball hδ'ρ.le)).trans hg.1).trans
        (image_mono (ball_subset_ball hub.le))
    have himage : physicalPrefix (f l).val (Q (l, n)) i '' disk 0 δ' ⊆
        physicalPrefix (f l).val (P (l, n)) i '' disk 0 b := by
      change ((f l).val^[i] ∘ Q (l, n)) '' disk 0 δ' ⊆
        ((f l).val^[i] ∘ P (l, n)) '' disk 0 b
      simpa only [image_image, Function.comp_def] using
        (image_mono (f := (f l).val^[i]) hsub)
    exact (diameter_mono ⟨_, mem_image_of_mem _ (mem_ball_self hδ')⟩ himage).trans_lt
      (hsmall i hi)

end
end YeChenII.IsolatedShrink
