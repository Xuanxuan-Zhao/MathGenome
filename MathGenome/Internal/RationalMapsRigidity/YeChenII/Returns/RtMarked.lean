import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtMarked
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtIdentityData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Dynamics.PeriodicPts.Defs
import Batteries.Tactic.OpenPrivate

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace YeChenII

private theorem return_ne_of_nonperiodic {degree : ℕ} (f : Rat degree) {x : S}
    (hx : ¬ DynSpec.IsPeriodic f x) {j : ℕ} (hj : 0 < j) :
    RatdefsSpec.ratIterate f j x ≠ x := by
  intro he
  have hfp : Function.IsPeriodicPt f.val j x := he
  apply hx
  refine ⟨Function.minimalPeriod f.val x, hfp.minimalPeriod_pos hj,
    Function.isPeriodicPt_minimalPeriod f.val x, ?_⟩
  intro m hm hlt he'
  exact (not_le_of_gt hlt) ((show Function.IsPeriodicPt f.val m x from he').minimalPeriod_le hm)

theorem identityReturnMinimum : RtMarkedSpec.identityReturnMinimum_type := by
  classical
  intro degree hd f μ l U Y h V ν c R z₀ D displacement ε ρ hyp hD hz hder
  rcases hyp with ⟨_, _, hY, _, _, hh, hH⟩
  have hsub : ∀ᶠ n in l, D ⊆ identityReturnDomain f (U n) (Y n) (h n) :=
    hH.1 D (isCompact_closedBall c R) hD.2
  have hclose (a : ℝ) (ha : 0 < a) :
      ∀ᶠ n in l, ∀ z ∈ D, ‖identityReturnMap f (U n) (Y n) (h n) z - z‖ < a := by
    simpa only [dist_eq_norm, id_eq] using hH.2 D (isCompact_closedBall c R) hD.2 a ha
  have hzD {z : ℂ} (hz : z ∈ disk c (R / 2)) : z ∈ D :=
    le_of_lt ((mem_ball.mp hz).trans (half_lt_self hD.1))
  have hdisp : Tendsto (fun n => ‖displacement n (h n)‖) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hz, hclose a ha] with n hn hc
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), displacement,
      RtIdentityDataSpec.identityReturnDisplacement] using hc (z₀ n) (hzD hn.1)
  have hroot := Real.continuous_sqrt.continuousAt (x := 0).tendsto.comp hdisp
  rw [Real.sqrt_zero] at hroot
  have hε : Tendsto ε l (𝓝 0) := by
    simpa [ε, RtIdentityDataSpec.identityReturnEpsilon] using hroot.max hder
  have hmin : ∀ᶠ n in l, ∃ p,
      IsMinimizingIdentityReturn f (U n) (Y n) D (z₀ n) (h n) p ∧
      0 < ‖displacement n p‖ ∧ ‖displacement n p‖ ≤ ‖displacement n (h n)‖ ∧
      ‖displacement n (h n)‖ ≤ ε n ^ 2 ∧ 0 < ρ n p ∧
      ρ n p ≤ ε n * Real.sqrt (ε n) := by
    filter_upwards [hsub, hz, hclose (R / 2) (half_pos hD.1)] with n hn hzn hclose
    have hxD := hzD hzn.1
    have hDU : D ⊆ U n := fun z hz => (hn hz).1
    have hland {j : ℕ} (hj : RatdefsSpec.ratIterate f j (Y n (z₀ n)) ∈ Y n '' U n) :
        Y n (identityReturnMap f (U n) (Y n) j (z₀ n)) =
          RatdefsSpec.ratIterate f j (Y n (z₀ n)) :=
      Function.invFunOn_eq hj
    have hHmem : identityReturnMap f (U n) (Y n) (h n) (z₀ n) ∈ D := by
      apply mem_closedBall.mpr
      calc
        dist _ c ≤ dist (identityReturnMap f (U n) (Y n) (h n) (z₀ n)) (z₀ n) +
            dist (z₀ n) c := dist_triangle _ _ _
        _ ≤ R := by
          have h₁ := hclose _ hxD
          have h₂ := mem_ball.mp hzn.1
          simp only [dist_eq_norm] at h₂ ⊢
          linarith
    let T := identityReturnTimes f (Y n) D (z₀ n) (h n)
    have hT : h n ∈ T := ⟨hh n, le_rfl, _, hHmem, hland (hn hxD).2⟩
    have hfin : T.Finite := (Set.finite_Icc 1 (h n)).subset fun j hj => ⟨hj.1, hj.2.1⟩
    obtain ⟨p, hp, hbest⟩ := Set.exists_min_image T (fun j => ‖displacement n j‖) hfin ⟨_, hT⟩
    have hpos : 0 < ‖displacement n p‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have he : identityReturnMap f (U n) (Y n) p (z₀ n) = z₀ n := sub_eq_zero.mp hzero
      have hright := hland (image_mono hDU hp.2.2)
      rw [he] at hright
      exact return_ne_of_nonperiodic f hzn.2 hp.1 hright.symm
    have hsmall := hbest _ hT
    have hle : Real.sqrt ‖displacement n (h n)‖ ≤ ε n := le_max_left _ _
    have hεpos : 0 < ε n :=
      (Real.sqrt_pos.2 (hpos.trans_le hsmall)).trans_le hle
    have hsq : ‖displacement n (h n)‖ ≤ ε n ^ 2 := by
      calc
        ‖displacement n (h n)‖ = (Real.sqrt ‖displacement n (h n)‖) ^ 2 :=
          (Real.sq_sqrt (norm_nonneg _)).symm
        _ ≤ ε n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle _
    refine ⟨p, ⟨hDU hxD, hDU, hp, hbest⟩, hpos, hsmall, hsq,
      div_pos hpos (Real.sqrt_pos.2 hεpos), ?_⟩
    change ‖displacement n p‖ / Real.sqrt (ε n) ≤ ε n * Real.sqrt (ε n)
    apply (div_le_iff₀ (Real.sqrt_pos.2 hεpos)).2
    calc
      ‖displacement n p‖ ≤ ε n ^ 2 := hsmall.trans hsq
      _ = ε n * Real.sqrt (ε n) * Real.sqrt (ε n) := by
        rw [mul_assoc, ← pow_two (Real.sqrt (ε n)), Real.sq_sqrt hεpos.le, pow_two]
  let p (n : ℕ) := if hn : ∃ p,
      IsMinimizingIdentityReturn f (U n) (Y n) D (z₀ n) (h n) p ∧
      0 < ‖displacement n p‖ ∧ ‖displacement n p‖ ≤ ‖displacement n (h n)‖ ∧
      ‖displacement n (h n)‖ ≤ ε n ^ 2 ∧ 0 < ρ n p ∧
      ρ n p ≤ ε n * Real.sqrt (ε n) then Classical.choose hn else 0
  have hp : ∀ᶠ n in l, IsMinimizingIdentityReturn f (U n) (Y n) D (z₀ n) (h n) (p n) ∧
      0 < ‖displacement n (p n)‖ ∧ ‖displacement n (p n)‖ ≤ ‖displacement n (h n)‖ ∧
      ‖displacement n (h n)‖ ≤ ε n ^ 2 ∧ 0 < ρ n (p n) ∧
      ρ n (p n) ≤ ε n * Real.sqrt (ε n) := by
    filter_upwards [hmin] with n hn
    simpa only [p, dite_eq_left hn] using Classical.choose_spec hn
  refine ⟨p, hp, hε, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ?_ (hp.mono fun _ hn => hn.2.2.2.2.1.le)
    (hp.mono fun _ hn => hn.2.2.2.2.2)⟩
  simpa using hε.mul (Real.continuous_sqrt.continuousAt (x := 0).tendsto.comp hε)

theorem identityReturnSelect : RtMarkedSpec.identityReturnSelect_type := by
  intro l hl c R z₀ d x hz
  let a (n : ℕ) : ℂ × S × ℂ := (z₀ n, x n, d n / (‖d n‖ : ℂ))
  let K : Set (ℂ × S × ℂ) := closedBall c (R / 2) ×ˢ (univ ×ˢ sphere 0 1)
  have hK : IsCompact K :=
    (isCompact_closedBall c (R / 2)).prod (isCompact_univ.prod (isCompact_sphere 0 1))
  have hmem : ∀ᶠ n in l, a n ∈ K := by
    filter_upwards [hz] with n hn
    refine ⟨ball_subset_closedBall hn.1, mem_univ _, ?_⟩
    change dist (d n / (‖d n‖ : ℂ)) 0 = 1
    simp [dist_zero_right, Complex.norm_real,
      norm_ne_zero_iff.mpr hn.2]
  obtain ⟨⟨z, w, v⟩, hzwv, hcluster⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  obtain ⟨l', hle, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨l'.toFilter, z, w, v, inferInstance, hle, hzwv.1, ?_, ?_, ?_, ?_⟩
  · simpa [dist_zero_right] using hzwv.2.2
  · exact continuous_fst.continuousAt.tendsto.comp ht
  · exact (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht
  · exact (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht


open GermSpec (Model Holomorphic)
open private univalent_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood
open private holomorphic_restrict chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem sphereChart_degree_one {W : Set ℂ} {Y : ℂ → S}
    (hY : PlaneSphereUnivalentOn W Y) {z : ℂ} (hz : z ∈ W) :
    GermSpec.degree (M := .plane) (N := .sphere) Y z = 1 := by
  let k := GermSpec.chosenChart .sphere (Y z)
  obtain ⟨r, B, φ, ψ, hr, hpos, _, hB, _, _, _, _, hfib, _⟩ :=
    Germs.power_normal_form (M := .plane) (N := .sphere) () k hY.1
      (univalent_nonconstant hY.1.1 hY.2) hz (mem_univ z) (Germs.chart_valid .sphere (Y z))
  let a := GermSpec.chart (M := .sphere) k (Y z)
  let R := r ^ GermSpec.degree (M := .plane) (N := .sphere) Y z
  have hR : 0 < R := pow_pos hr _
  let y := a + ((R / 2 : ℝ) : ℂ)
  have hy : y ∈ Metric.ball a R := by
    rw [Metric.mem_ball, show dist y a = R / 2 by simp [y, dist_eq_norm, hR.le]]
    exact half_lt_self hR
  have hy' : y ≠ a := by
    simp [y, hR.ne']
  obtain ⟨hfin, hcard⟩ := hfib y hy hy'
  have hle := (Set.ncard_le_one hfin).mpr (by
    intro u hu v hv
    have hu' := (hB hu.1).2
    have hv' := (hB hv.1).2
    apply hY.2 hu'.1 hv'.1
    exact (GermSpec.chart (M := .sphere) k).injOn hu'.2 hv'.2 (hu.2.trans hv.2.symm))
  rw [hcard] at hle
  exact Nat.le_antisymm hle hpos

private theorem sphereChart_inverse {W : Set ℂ} {Y : ℂ → S}
    (hY : PlaneSphereUnivalentOn W Y) :
    Holomorphic (M := .sphere) (N := .plane) (Y '' W) (Function.invFunOn Y W) := by
  have hnc := univalent_nonconstant hY.1.1 hY.2
  have ho := Germs.open_image (M := .plane) (N := .sphere) hY.1 hnc hY.1.1 Subset.rfl
  apply (Germs.holomorphic_iff (M := .sphere) (N := .plane) _ _).mpr
  refine ⟨ho, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨W', T, g, _, hzT, hsub, _, hg, _, hgmap, _, hright⟩ :=
    Germs.local_inverse (M := .plane) (N := .sphere) hY.1 hz (sphereChart_degree_one hY hz)
  have hg' := (Germs.holomorphic_iff (M := .sphere) (N := .plane) T g).mp hg
  have hge : ∀ᶠ q in 𝓝 (Y z), g q = Function.invFunOn Y W q := by
    filter_upwards [hg'.1.mem_nhds hzT] with q hq
    calc
      g q = Function.invFunOn Y W (Y (g q)) :=
        (hY.2.leftInvOn_invFunOn (hsub (hgmap hq))).symm
      _ = _ := by rw [hright hq]
  refine ⟨(hg'.2 _ hzT).1.congr hge, ?_⟩
  intro a b ha hb
  obtain ⟨B, hB, hBo, hBd⟩ := (hg'.2 _ hzT).2 a b ha (mem_univ _)
  have heq : ∀ᶠ u in 𝓝 (GermSpec.chart (M := .sphere) a (Y z)),
      GermSpec.coordinateMap (M := .sphere) (N := .plane) a b g u =
        GermSpec.coordinateMap (M := .sphere) (N := .plane) a b (Function.invFunOn Y W) u := by
    have hi := (chart_inverse_continuous (M := .sphere) a
      ((GermSpec.chart a).map_source ha)).tendsto
    rw [(GermSpec.chart a).left_inv ha] at hi
    exact (hi.eventually hge).mono fun u hu => congrArg (GermSpec.chart b) hu
  obtain ⟨B', hB's, hB'o, hB'a⟩ := _root_.mem_nhds_iff.mp (heq.and (hBo.mem_nhds hB))
  exact ⟨B', hB'a, hB'o, fun u hu => (hBd u (hB's hu).2).congr_of_eventuallyEq
    (show GermSpec.coordinateMap a b (Function.invFunOn Y W) =ᶠ[𝓝 u]
      GermSpec.coordinateMap a b g from
      (show ∀ᶠ v in 𝓝 u, v ∈ B' from hB'o.mem_nhds hu).mono fun v hv => (hB's hv).1.symm)⟩

private theorem sphereIterate_holomorphic {degree : ℕ} (f : Rat degree) (j : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f j) := by
  obtain ⟨g, hg⟩ := rat_iterate f j
  change DiskSpec.SphereHolomorphicOn univ _
  rw [← hg]
  exact rat_holomorphic g

private theorem larger_closedBall {V : Set ℂ} (ho : IsOpen V) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hD : closedBall c R ⊆ V) :
    ∃ R' > R, closedBall c R' ⊆ V := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open ho hD
  refine ⟨R + δ, by linarith, ?_⟩
  intro z hz
  let w := c + (↑(R / (R + δ)) : ℂ) * (z - c)
  have hRδ : 0 < R + δ := add_pos hR hδ
  have hw : w ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm, show w - c = (↑(R / (R + δ)) : ℂ) * (z - c) by
      dsimp [w]; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hRδ.le)]
    exact (mul_le_mul_of_nonneg_left (show ‖z - c‖ ≤ R + δ from by simpa only [dist_eq_norm] using mem_closedBall.mp hz) (div_nonneg hR.le hRδ.le)).trans
      (by rw [div_mul_cancel₀ _ hRδ.ne'])
  apply hδsub (closedBall_subset_cthickening hw δ ?_)
  rw [mem_closedBall, dist_eq_norm, show z - w = (↑(δ / (R + δ)) : ℂ) * (z - c) by
    have he : (1 : ℂ) - (↑(R / (R + δ)) : ℂ) = (↑(δ / (R + δ)) : ℂ) := by
      exact_mod_cast (show 1 - R / (R + δ) = δ / (R + δ) by field_simp; ring)
    rw [← he]; dsimp [w]; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hδ.le hRδ.le)]
  exact (mul_le_mul_of_nonneg_left (show ‖z - c‖ ≤ R + δ from by simpa only [dist_eq_norm] using mem_closedBall.mp hz) (div_nonneg hδ.le hRδ.le)).trans
    (by rw [div_mul_cancel₀ _ hRδ.ne'])

theorem identityReturnPrefixes : RtMarkedSpec.identityReturnPrefixes_type := by
  intro degree hd f μ l U Y h V ν c R hyp hD
  rcases hyp with ⟨_, _, hY, hν, _, _, hlim⟩
  let H n := identityReturnMap f (U n) (Y n) (h n)
  obtain ⟨R₁, hR₁, hsub₁⟩ := larger_closedBall hν.1 hD.1 hD.2
  let R₂ := (R + R₁) / 2
  have hR₂ : R < R₂ := by dsimp [R₂]; linarith
  have hR₂₁ : R₂ < R₁ := by dsimp [R₂]; linarith
  have ha := hlim.1 _ (isCompact_closedBall c R₁) hsub₁
  have hHol : ∀ᶠ n in l, DiskSpec.HolomorphicOn (disk c R₁) (H n) := by
    filter_upwards [ha] with n hn
    have hU : disk c R₁ ⊆ U n := fun z hz => (hn (ball_subset_closedBall hz)).1
    have hy := holomorphic_restrict (M := .plane) (N := .sphere) (hY n).1 isOpen_ball hU
    have hF := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hy (sphereIterate_holomorphic f (h n)) (mapsTo_univ _ _)
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
      hF (sphereChart_inverse (hY n)) (fun z hz => (hn (ball_subset_closedBall hz)).2)
  have hLoc : _root_.TendstoLocallyUniformlyOn H id l (disk c R₁) := by
    change _root_.TendstoLocallyUniformlyOn H id l (ball c R₁)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKsub hK
    exact Metric.tendstoUniformlyOn_iff.mpr (fun a ha =>
      (hlim.2 K hK (hKsub.trans (ball_subset_closedBall.trans hsub₁)) a ha).mono
        fun _ hn z hz => by simpa only [dist_comm] using hn z hz)
  have hDer := hLoc.deriv (hHol.mono fun n hn z hz => (hn.2 z hz).differentiableWithinAt)
    isOpen_ball
  have hDer₂ (a : ℝ) (ha : 0 < a) :
      ∀ᶠ n in l, ∀ z ∈ closedBall c R₂, ‖deriv (H n) z - 1‖ < a := by
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hDer _
      (closedBall_subset_ball hR₂₁) (isCompact_closedBall c R₂)
    simpa only [dist_eq_norm, norm_sub_rev, Function.comp_apply, deriv_id] using (Metric.tendstoUniformlyOn_iff.mp hu a ha)
  refine ⟨⟨R₂, hR₂, ?_⟩, ?_⟩
  · filter_upwards [ha, hHol, hDer₂ (1 / 2) (by norm_num)] with n hn hHol hDer
    have hsub : disk c R₂ ⊆ disk c R₁ := ball_subset_ball hR₂₁.le
    have hDom : disk c R₂ ⊆ identityReturnDomain f (U n) (Y n) (h n) :=
      hsub.trans (ball_subset_closedBall.trans hn)
    have hDiff (z) (hz : z ∈ disk c R₂) := hHol.2 z (hsub hz)
    have hInj : InjOn (H n) (disk c R₂) := by
      intro u hu v hv huv
      have hb (z) (hz : z ∈ disk c R₂) :
          ‖deriv (fun w => H n w - w) z‖ ≤ 1 / 2 := by
        change ‖deriv (H n - id) z‖ ≤ 1 / 2
        rw [deriv_sub (hDiff z hz) differentiableAt_id, deriv_id]
        exact (hDer z (ball_subset_closedBall hz)).le
      have he := (convex_ball c R₂).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hDiff z hz).sub differentiableAt_id) hb hu hv
      have hl : ‖v - u‖ ≤ 1 / 2 * ‖v - u‖ := by
        calc
          ‖v - u‖ = ‖H n v - v - (H n u - u)‖ := by rw [huv, ← norm_neg]; congr 1; ring
          _ ≤ _ := he
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v - u)])) |>.symm
    have hPrefix (j : ℕ) : Holomorphic (M := .plane) (N := .sphere)
        (disk c R₂) (RatdefsSpec.ratIterate f j ∘ Y n) :=
      Germs.holomorphic_comp
        (holomorphic_restrict (M := .plane) (N := .sphere) (hY n).1 isOpen_ball
          (fun z hz => (hDom hz).1))
        (sphereIterate_holomorphic f j) (mapsTo_univ _ _)
    have hi (j : ℕ) (hj : j ≤ h n) : InjOn (RatdefsSpec.ratIterate f j ∘ Y n) (disk c R₂) := by
      intro u hu v hv he
      apply hInj hu hv
      change Function.invFunOn (Y n) (U n) (f.val^[h n] (Y n u)) =
        Function.invFunOn (Y n) (U n) (f.val^[h n] (Y n v))
      rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply, Function.iterate_add_apply]
      exact congrArg (fun w => Function.invFunOn (Y n) (U n) (f.val^[h n - j] w)) he
    refine ⟨hDom, ⟨⟨isOpen_ball, hDiff⟩, hInj⟩, fun j hj => ⟨⟨hPrefix j, hi j hj.le⟩, ?_⟩⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hcrit
    have hnc := univalent_nonconstant isOpen_ball (hi 0 (Nat.zero_le _))
    have hcomp := Germs.degree_comp (M := .plane) (N := .sphere) (P := .sphere)
      (hPrefix 0) (sphereIterate_holomorphic f (h n)) (mapsTo_univ _ _) hnc
      (fun x _ he => by
        obtain ⟨g, hg⟩ := rat_iterate f (h n)
        apply rat_nonconstant g
        refine ⟨RatdefsSpec.ratIterate f (h n) x, funext fun y => ?_⟩
        simpa [hg] using he (show y ∈ connectedComponentIn (univ : Set S) x by
          simp [connectedComponentIn_univ])) hz
    have he := sphereChart_degree_one ⟨hPrefix (h n), hi (h n) le_rfl⟩ hz
    have hloc : DegreeDefsSpec.localDegree (RatdefsSpec.ratIterate f (h n)) (Y n z) = 1 := by
      change GermSpec.degree (M := .sphere) (N := .sphere) _ _ = 1
      exact Nat.eq_one_of_dvd_one ⟨_, (hcomp.symm.trans he).symm.trans (mul_comm _ _)⟩
    rw [rat_iterate_localDegree] at hloc
    exact (not_lt_of_ge (le_of_eq ((Finset.prod_eq_one_iff.mp hloc) j (Finset.mem_range.mpr hj)))) hcrit.2
  · apply Metric.tendsto_nhds.mpr
    intro a ha
    filter_upwards [hDer₂ (a / 2) (half_pos ha)] with n hn
    let I := (fun z => ‖deriv (H n) z - 1‖) '' closedBall c R
    have hI : I.Nonempty := ⟨_, c, mem_closedBall_self hD.1.le, rfl⟩
    have hb : ∀ t ∈ I, t ≤ a / 2 := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hn z (closedBall_subset_closedBall hR₂.le hz)).le
    have h0 : 0 ≤ sSup I := by
      obtain ⟨t, ht⟩ := hI
      obtain ⟨z, hz, rfl⟩ := ht
      exact (norm_nonneg _).trans (le_csSup ⟨_, hb⟩ ⟨z, hz, rfl⟩)
    change dist (sSup I) 0 < a
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact (csSup_le hI hb).trans_lt (half_lt_self ha)


open D12Complex.Mobius (Coefficients Regular mobiusMap mobiusMap_bijective mobiusMap_holomorphic)

private theorem finiteCoordinate_univalent {D : Set ℂ} {F : ℂ → S}
    (hF : PlaneSphereUnivalentOn D F) (hfinite : MapsTo F D D12Complex.finiteChart.source) :
    UnivalentOn D (finiteChart ∘ F) := by
  refine ⟨⟨hF.1.1, ?_⟩, fun a ha b hb hab =>
    hF.2 ha hb (D12Complex.finiteChart.injOn (hfinite ha) (hfinite hb) hab)⟩
  intro z hz
  have hhol := (Germs.holomorphic_iff (M := .plane) (N := .sphere) D F).mp hF.1
  obtain ⟨B, hzB, _, hB⟩ := (hhol.2 z hz).2 () .finite (mem_univ z) (hfinite hz)
  exact hB z hzB

theorem identityReturnPhysicalChart : RtMarkedSpec.identityReturnPhysicalChart_type := by
  intro degree hd f l Y z₀ c R x₀ hR hx hY
  obtain ⟨p, q, hpq, hp, hq⟩ := rat_exists_two_critical hd f
  wlog hpx : p ≠ x₀ generalizing p q
  · exact this q p hpq.symm hq hp (by simpa [not_ne_iff.mp hpx] using hpq.symm)
  obtain ⟨A, hA, hAp⟩ := exists_mobius_pole p
  let M := mobiusMap A
  have hi : Function.Injective M := (mobiusMap_bijective A hA).1
  have hh : Holomorphic (M := .sphere) (N := .sphere) univ M := mobiusMap_holomorphic A hA
  have hMx : M x₀ ∈ D12Complex.finiteChart.source := by
    change M x₀ ≠ sphereInfty
    exact fun he => hpx (hi (hAp.trans he.symm))
  have htM : Tendsto (fun n => M (Y n (z₀ n))) l (𝓝 (M x₀)) :=
    ((mobiusMap_holomorphic A hA).2 x₀ (mem_univ _)).1.tendsto.comp hx
  have hfin : ContinuousAt (finiteChart : S → ℂ) (M x₀) :=
    D12Complex.continuousOn_finiteCoordinate.continuousAt
      (D12Complex.finiteChart_homeomorph.1.mem_nhds hMx)
  have ht := hfin.tendsto.comp htM
  let b := finiteChart (M q)
  let a := finiteChart (M x₀)
  let C := 8 * (dist b a + 1) / R
  have hB : ∀ᶠ n in l, dist (finiteChart (M (Y n (z₀ n)))) a < 1 :=
    (Metric.tendsto_nhds.mp ht) 1 zero_lt_one
  refine ⟨p, A, C, hp, hpx, hA, hAp, ht, ?_⟩
  filter_upwards [hY, hB] with n hn hb
  let D := disk c R
  let F := finiteChart ∘ M ∘ Y n
  have hmiss (w : S) (hw : w ∈ DegreeDefsSpec.criticalSet univ f.val) : w ∉ Y n '' D :=
    fun he => (Set.disjoint_left.mp hn.2.2) he hw
  have hfinite : MapsTo (M ∘ Y n) D D12Complex.finiteChart.source := by
    intro z hz
    change M (Y n z) ≠ sphereInfty
    exact fun he => hmiss p hp ⟨z, hz, hi (he.trans hAp.symm)⟩
  have hqfinite : M q ∈ D12Complex.finiteChart.source := by
    change M q ≠ sphereInfty
    exact fun he => hpq (hi (hAp.trans he.symm))
  have hv : UnivalentOn D F := finiteCoordinate_univalent
    ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hn.2.1.1 hh (mapsTo_univ _ _), fun a ha b hb he => hn.2.1.2 ha hb (hi he)⟩
    hfinite
  have hqmiss : b ∉ F '' D := by
    rintro ⟨z, hz, he⟩
    exact hmiss q hq ⟨z, hz, hi (D12Complex.finiteChart.injOn (hfinite hz) hqfinite he)⟩
  have hdisk : disk (z₀ n) (R / 2) ⊆ D := by
    intro z hz
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hn.1
    exact (dist_triangle z (z₀ n) c).trans_lt (by linarith)
  have hquarter := quarter F (z₀ n) (R / 2) (half_pos hR)
    ⟨⟨isOpen_ball, fun z hz => hv.1.2 z (hdisk hz)⟩, hv.2.mono hdisk⟩
  have hrad : R / 2 * ‖deriv F (z₀ n)‖ / 4 ≤ dist b (F (z₀ n)) :=
    le_of_not_gt fun he => hqmiss (image_mono hdisk (hquarter he))
  have htri := (dist_triangle b a (F (z₀ n))).trans_lt
    (show dist b a + dist a (F (z₀ n)) < dist b a + 1 from
      by linarith [show dist a (F (z₀ n)) < 1 from by simpa [dist_comm, F] using hb])
  change ‖deriv F (z₀ n)‖ ≤ C
  apply (le_div_iff₀ hR).2
  nlinarith


private theorem regularRepresentative {V : Set ℂ} {ν : PlaneCoefficient V}
    (hν : PlaneCoefficientRegular ν) :
    ∃ ω : ℂ → ℂ, ContinuousOn ω V ∧ (∀ z ∈ V, ‖ω z‖ = 1) ∧
      (ν : ℂ → ℂ) =ᵐ[planeArea.restrict V] ω := by
  classical
  have hlocal (p : V) : ∃ (W : Set ℂ) (a : ℂ → ℂ), (p : ℂ) ∈ W ∧ W ⊆ V ∧
      IsOpen W ∧ ContinuousOn a W ∧ (∀ z ∈ W, ‖a z‖ = 1) ∧
      (ν : ℂ → ℂ) =ᵐ[planeArea.restrict W] a := by
    obtain ⟨W, g, u, hp, hWV, hG, hAE⟩ := hν.2 p p.2
    let a := CoefficientSpec.planeBeltramiPull g (fun _ => (u : ℂ))
    have hdiff : DifferentiableOn ℂ g W := fun z hz => (hG.1.2 z hz).differentiableWithinAt
    have hder : ContinuousOn (deriv g) W :=
      (hdiff.contDiffOn hG.1.1).continuousOn_deriv_of_isOpen hG.1.1 (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)
    have hne (z) (hz : z ∈ W) : deriv g z ≠ 0 := by
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hG.1.1.mem_nhds hz)
      exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
        (ball z r) g ⟨⟨z, mem_ball_self hr⟩, isOpen_ball,
          (convex_ball z r).isPreconnected⟩
        ⟨isOpen_ball, fun w hw => hG.1.2 w (hsub hw)⟩ (hG.2.mono hsub) z (mem_ball_self hr)
    refine ⟨W, a, hp, hWV, hG.1.1, ?_, ?_, hAE⟩
    · exact continuousOn_const.mul
        ((Complex.continuous_conj.continuousOn.comp hder (mapsTo_univ _ _) |> fun hc =>
          (show ContinuousOn (fun z => star (deriv g z)) W from hc)).div hder hne)
    · intro z hz
      change ‖(u : ℂ) * (star (deriv g z) / deriv g z)‖ = 1
      simp [norm_ne_zero_iff.mpr (hne z hz), u.property]
  choose W a hp hWV ho hc hu hae using hlocal
  let ω (z : ℂ) := if hz : z ∈ V then a ⟨z, hz⟩ z else 0
  have hagree (p : V) : EqOn ω (a p) (W p) := by
    intro z hz
    have hzV := hWV p hz
    let q : V := ⟨z, hzV⟩
    have hi : z ∈ W q ∩ W p := ⟨hp q, hz⟩
    have heq : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict (W q ∩ W p)] a q :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae q)
    have hep : (ν : ℂ → ℂ) =ᵐ[planeArea.restrict (W q ∩ W p)] a p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae p)
    have he := heq.symm.trans hep
    change a q =ᵐ[(volume : Measure ℂ).restrict (W q ∩ W p)] a p at he
    have hq := Measure.eqOn_open_of_ae_eq he ((ho q).inter (ho p))
      ((hc q).mono inter_subset_left) ((hc p).mono inter_subset_right) hi
    simpa [ω, hzV, q] using hq
  have hcover : (⋃ p : V, W p) = V := by
    refine (iUnion_subset hWV).antisymm fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hp ⟨z, hz⟩⟩
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable W ho
  refine ⟨ω, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · let p : V := ⟨z, hz⟩
    have he : ∀ᶠ w in 𝓝 z, a p w = ω w :=
      (show ∀ᶠ w in 𝓝 z, w ∈ W p from (ho p).mem_nhds (hp p)).mono
        fun _ hw => (hagree p hw).symm
    exact (((hc p z (hp p)).continuousAt ((ho p).mem_nhds (hp p))).congr he).continuousWithinAt
  · simpa [ω, hz] using hu ⟨z, hz⟩ z (hp ⟨z, hz⟩)
  · let v : ℂ → ℂ := ν
    change v =ᵐ[planeArea.restrict V] ω
    rw [← hcover, ← hT, ae_eq_restrict_biUnion_iff W hTc]
    exact fun p _ => (hae p).trans ((ae_restrict_mem (ho p).measurableSet).mono
      fun _ hz => (hagree p hz).symm)

theorem identityReturnGoodCenters : RtMarkedSpec.identityReturnGoodCenters_type := by
  classical
  intro degree hd f μ l U Y h V ν c R hl hyp hD
  obtain ⟨hμ, _, hY, hν, hL, _, _⟩ := hyp
  obtain ⟨ω, hω, hunit, hae⟩ := regularRepresentative hν
  let D := disk c R
  let K := closedBall c R
  have hDK : D ⊆ K := ball_subset_closedBall
  have hDV := hDK.trans hD.2
  obtain ⟨hint, hconv⟩ := hL.2 K (isCompact_closedBall c R) hD.2
  let P n := CoefficientSpec.planeSphereBeltramiPull (Y n) μ
  let e n := ∫ z in D, ‖P n z - ω z‖ ∂planeArea
  have hvInt : IntegrableOn ω D planeArea :=
    (hint.mono_set hDK).congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hDV hae)
  have hi := hconv.1.mono fun n hn => hn.mono_set hDK
  have heq (n : ℕ) : (∫ z in K, ‖P n z - ω z‖ ∂planeArea) =
      ∫ z in K, ‖P n z - ν z‖ ∂planeArea :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hD.2 hae).mono fun z hz => by simp only [hz])
  have hel : Tendsto e l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv.2
    · exact Eventually.of_forall fun n => integral_nonneg (fun _ => norm_nonneg _)
    · filter_upwards [hconv.1] with n hn
      rw [← heq]
      exact setIntegral_mono_set
        ((hn.sub (hint.congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hD.2 hae))).norm)
        (ae_of_all _ (fun _ => norm_nonneg _)) (Eventually.of_forall hDK)
  have hchart : ∀ᶠ n in l, PlaneSphereUnivalentOn D (Y n) := by
    filter_upwards [hL.1 K (isCompact_closedBall c R) hD.2] with n hn
    exact ⟨holomorphic_restrict (M := .plane) (N := .sphere) (hY n).1 isOpen_ball
      (hDK.trans hn), (hY n).2.mono (hDK.trans hn)⟩
  have havail (t : ℝ) (ht : 0 < t) : ∀ᶠ n in l,
      ∃ z, IsIdentityReturnCenter f μ (Y n) ω t c R z := by
    by_contra! hbad
    have hf : ∃ᶠ n in l, ¬ ∃ z, IsIdentityReturnCenter f μ (Y n) ω t c R z := hbad.mono fun _ hn ⟨z, hz⟩ => hn z hz
    have hsmall (k : ℕ) : ∃ n, PlaneSphereUnivalentOn D (Y n) ∧
        IntegrableOn (P n) D planeArea ∧ e n < 1 / ((k : ℝ) + 1) ∧
        ¬ ∃ z, IsIdentityReturnCenter f μ (Y n) ω t c R z :=
      (hf.and_eventually (hchart.and (hi.and (hel.eventually_lt_const (by positivity :
        (0 : ℝ) < 1 / ((k : ℝ) + 1)))))).exists.imp fun _ hn =>
          ⟨hn.2.1, hn.2.2.1, hn.2.2.2, hn.1⟩
    choose n hs using hsmall
    have htend : Tendsto (fun k => e (n k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => (hs k).2.2.1.le)
    obtain ⟨tol, B, _, htol, _, hBl, hg, _⟩ := centers_good hd f μ D (fun k => Y (n k))
      ω isOpen_ball isBounded_ball (fun k => (hs k).1) (hω.mono hDV)
      (fun z hz => hunit z (hDV hz)) hμ
      (fun k => ((hs k).2.1.sub hvInt).norm) htend
    let Dhalf := disk c (R / 2)
    have harea : 0 < planeArea Dhalf := by
      change 0 < (volume : Measure ℂ) (ball c (R / 2))
      exact isOpen_ball.measure_pos _ ⟨c, mem_ball_self (half_pos hD.1)⟩
    obtain ⟨k, hk, hkB⟩ := ((htol.eventually_lt_const ht).and
      (hBl.eventually_lt_const harea)).exists
    have hnot : ¬ Dhalf ⊆ B k := fun he => not_le_of_gt hkB (measure_mono he)
    obtain ⟨z, hz, hzB⟩ := not_subset.mp hnot
    have hzD : z ∈ D := ball_subset_ball (half_lt_self hD.1).le hz
    have hgood := hg k z ⟨hzD, hzB⟩
    exact (hs k).2.2.2 ⟨z, hz, hgood.1, hgood.2.1, hgood.2.2.1,
      fun r hr => (hgood.2.2.2 r hr).trans (by gcongr)⟩
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let L (n : ℕ) := (Finset.range (n + 1)).filter
    (fun k => ∃ z, IsIdentityReturnCenter f μ (Y n) ω (t k) c R z)
  let depth (n : ℕ) := if hL : (L n).Nonempty then (L n).max' hL else 0
  have hmem (k : ℕ) : ∀ᶠ n in l, k ∈ L n := by
    filter_upwards [havail (t k) (by dsimp [t]; positivity),
      hl (eventually_ge_atTop k)] with n hn hkn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hn⟩
  have hdepth : Tendsto depth l atTop := tendsto_atTop.mpr fun k =>
    (hmem k).mono fun n hn => by
      simp only [depth, dite_eq_left (show (L n).Nonempty from ⟨k, hn⟩)]
      exact Finset.le_max' _ _ hn
  have hex : ∀ᶠ n in l, ∃ z, IsIdentityReturnCenter f μ (Y n) ω (t (depth n)) c R z := by
    filter_upwards [hmem 0] with n hn
    have hne : (L n).Nonempty := ⟨0, hn⟩
    simpa only [depth, dite_eq_left hne] using (Finset.mem_filter.mp ((L n).max'_mem hne)).2
  let z₀ (n : ℕ) := if he : ∃ z, IsIdentityReturnCenter f μ (Y n) ω (t (depth n)) c R z
    then Classical.choose he else c
  refine ⟨ω, z₀, t ∘ depth, hω, hunit, hae,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hdepth, ?_⟩
  filter_upwards [hex, hi] with n hn hni
  exact ⟨by change 0 < t (depth n); dsimp [t]; positivity,
    by
      change IsIdentityReturnCenter f μ (Y n) ω (t (depth n)) c R (z₀ n)
      rw [show z₀ n = Classical.choose hn from dite_eq_left hn]
      exact Classical.choose_spec hn, hni⟩


private def markAffine (z : ℂ) (s : ℝ) (u : ℂ) : ℂ := z + (s : ℂ) * u

private theorem markAffine_deriv (z : ℂ) (s : ℝ) (u : ℂ) :
    HasDerivAt (markAffine z s) (s : ℂ) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := u) (s := {u}ᶜ)] with w hw
  have hwu : w - u ≠ 0 := sub_ne_zero.mpr hw
  change (s : ℂ) = (w - u)⁻¹ • (markAffine z s w - markAffine z s u)
  rw [smul_eq_mul, show markAffine z s w - markAffine z s u = (w - u) * (s : ℂ) by
    unfold markAffine; ring, ← mul_assoc, inv_mul_cancel₀ hwu, one_mul]

private theorem markAffine_dist (z : ℂ) {s : ℝ} (hs : 0 < s) (u : ℂ) :
    dist (markAffine z s u) z = s * ‖u‖ := by
  simp [markAffine, dist_eq_norm, abs_of_pos hs]

private theorem markAffine_image_ball (z : ℂ) {s : ℝ} (hs : 0 < s) (T : ℝ) :
    markAffine z s '' ball 0 T = ball z (s * T) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ball, markAffine_dist z hs]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hs
  · intro hw
    let u := (w - z) / (s : ℂ)
    have he : markAffine z s u = w := by
      dsimp [markAffine, u]
      field_simp
      ring
    have hd := markAffine_dist z hs u
    rw [he] at hd
    exact ⟨u, mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_left
      (hd ▸ mem_ball.mp hw) hs.le), he⟩

private theorem markAffine_pull {D : Set ℂ} {Y : ℂ → S} (hY : PlaneSphereHolomorphicOn D Y)
    (μ : S → ℂ) (z : ℂ) {s : ℝ} (hs : 0 < s) {u : ℂ} (hu : markAffine z s u ∈ D) :
    CoefficientSpec.planeSphereBeltramiPull (Y ∘ markAffine z s) μ u =
      CoefficientSpec.planeSphereBeltramiPull Y μ (markAffine z s u) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  by_cases hp : Y (markAffine z s u) = sphereInfty
  · simp [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
      Function.comp_apply, hp]
  have hh := (Germs.holomorphic_iff (M := .plane) (N := .sphere) D Y).mp hY
  obtain ⟨B, hB, _, hd⟩ := (hh.2 _ hu).2 () .finite (mem_univ _) hp
  have hdiff : DifferentiableAt ℂ (finiteChart ∘ Y) (markAffine z s u) := hd _ hB
  have hder : deriv (finiteChart ∘ (Y ∘ markAffine z s)) u =
      deriv (finiteChart ∘ Y) (markAffine z s u) * (s : ℂ) :=
    (hdiff.hasDerivAt.comp u (markAffine_deriv z s u)).deriv
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    Function.comp_apply, hp, ite_false, hder, CoefficientSpec.beltramiPullValue, one_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [mul_comm (s : ℂ), mul_div_mul_right _ _ hsc]

private theorem markAffine_integral (z : ℂ) {s : ℝ} (hs : 0 < s)
    (B : Set ℂ) (hB : MeasurableSet B) :
    (∀ g : ℂ → ℝ, (∫ w in markAffine z s '' B, g w ∂planeArea) =
      s ^ 2 * (∫ u in B, g (markAffine z s u) ∂planeArea)) ∧
    (∀ g : ℂ → ℂ, IntegrableOn g (markAffine z s '' B) planeArea →
      IntegrableOn (g ∘ markAffine z s) B planeArea) := by
  let A := markAffine z s
  have hI : Function.Injective A := fun u v huv =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (add_left_cancel huv)
  have hF (u : ℂ) := (markAffine_deriv z s u).differentiableAt
  have hJ (u : ℂ) : |(fderiv ℝ A u).det| = s ^ 2 := by
    rw [Change.abs_det_complex _ _ (hF u), (markAffine_deriv z s u).deriv,
      Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hW (u : ℂ) (_ : u ∈ B) : HasFDerivWithinAt A (fderiv ℝ A u) B u :=
    ((hF u).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  refine ⟨fun g => ?_, fun g hg => ?_⟩
  · change (∫ w in A '' B, g w ∂volume) = s ^ 2 * (∫ u in B, g (A u) ∂volume)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hB hW hI.injOn]
    simp_rw [hJ]
    exact integral_const_mul _ _
  · have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hB hW hI.injOn g).mp hg
    simp_rw [hJ] at hj
    exact (integrable_smul_iff (pow_ne_zero _ hs.ne') _).mp hj

theorem identityReturnGoodZoom : RtMarkedSpec.identityReturnGoodZoom_type := by
  intro degree f μ l Y ω z₀ tol c R zlim hR hlim hω hunit hz htol hgood
  refine ⟨hunit zlim hlim, fun s hs hs₀ => ?_⟩
  let A n := markAffine (z₀ n) (s n)
  let W := disk c R
  let P n := CoefficientSpec.planeSphereBeltramiPull (Y n) μ
  let G n := CoefficientSpec.planeSphereBeltramiPull (Y n ∘ A n) μ
  have hunif (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ) :
      ∀ᶠ n in l, ∀ u ∈ ball (0 : ℂ) T, dist (A n u) zlim < δ := by
    have hsmall := (Metric.tendsto_nhds.mp (hs₀.mul_const T)) (δ / 2) (half_pos hδ)
    have hnear := (Metric.tendsto_nhds.mp hz) (δ / 2) (half_pos hδ)
    filter_upwards [hs, hsmall, hnear] with n hsn hsm hnr u hu
    have hbound : s n * ‖u‖ < δ / 2 := by
      calc
        s n * ‖u‖ < s n * T := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hsn
        _ < δ / 2 := by simpa [Real.dist_eq, abs_of_pos hsn, abs_of_pos hT] using hsm
    exact (dist_triangle (A n u) (z₀ n) zlim).trans_lt (by
      rw [markAffine_dist _ hsn]; linarith)
  have hAW (T : ℝ) (hT : 0 < T) : ∀ᶠ n in l, MapsTo (A n) (ball 0 T) W := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hlim)
    exact (hunif T δ hT hδ).mono fun n hn u hu => hsub (hn u hu)
  have hclose (T a : ℝ) (hT : 0 < T) (ha : 0 < a) :
      ∀ᶠ n in l, ∀ u ∈ ball (0 : ℂ) T, ‖ω (A n u) - ω zlim‖ < a := by
    have hcont := (hω zlim hlim).continuousAt (isOpen_ball.mem_nhds hlim)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.mp hcont.tendsto) a ha)
    exact (hunif T δ hT hδ).mono fun n hn u hu => by
      have he : dist (ω (A n u)) (ω zlim) < a := hsub (hn u hu)
      rwa [dist_eq_norm] at he
  have hloc (T : ℝ) (hT : 0 < T) :
      ∀ᶠ n in l, MapsTo (A n) (ball 0 T) W ∧
        EqOn (G n) (P n ∘ A n) (ball 0 T) ∧ IntegrableOn (G n) (ball 0 T) planeArea ∧
        IntegrableOn (ω ∘ A n) (ball 0 T) planeArea ∧
        (∫ u in ball 0 T, ‖G n u - ω (A n u)‖ ∂planeArea) ≤ tol n * (Real.pi * T ^ 2) := by
    filter_upwards [hs, hgood, hAW T hT] with n hsn hn hmap
    let B : Set ℂ := ball 0 T
    have hB : MeasurableSet B := isOpen_ball.measurableSet
    have hsub : A n '' B ⊆ W := image_subset_iff.mpr hmap
    have hEq : EqOn (G n) (P n ∘ A n) B :=
      fun u hu => markAffine_pull hn.1.1 μ (z₀ n) hsn (hmap hu)
    obtain ⟨hint, hcomp⟩ := markAffine_integral (z₀ n) hsn B hB
    have hP := hcomp (P n) (hn.2.2.mono_set hsub)
    have himg : A n '' B = ball (z₀ n) (s n * T) := markAffine_image_ball (z₀ n) hsn T
    have hom : IntegrableOn ω (A n '' B) planeArea := by
      have hm : MeasurableSet (A n '' B) := himg ▸ isOpen_ball.measurableSet
      have hfin : planeArea (A n '' B) ≠ ∞ := by
        rw [himg]
        exact (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne
      have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (A n '' B) planeArea :=
        integrableOn_const hfin
      apply hconst.mono' ((hω.mono hsub).aestronglyMeasurable hm)
      exact (ae_restrict_mem hm).mono fun w hw => (hunit w (hsub hw)).le

    refine ⟨hmap, hEq, hP.congr_fun hEq.symm hB, hcomp ω hom, ?_⟩
    have herr := hn.2.1.2.2.2.2 (s n * T) (mul_pos hsn hT)
    change (∫ w in ball (z₀ n) (s n * T) ∩ W, ‖P n w - ω w‖ ∂planeArea) ≤ _ at herr
    rw [inter_eq_left.mpr (himg ▸ hsub), ← himg, hint] at herr
    rw [setIntegral_congr_fun hB (fun u hu => by rw [hEq hu])]
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hsn))
    change s n ^ 2 * (∫ u in B, ‖P n (A n u) - ω (A n u)‖ ∂planeArea) ≤ _
    convert herr using 1
    ring
  have hcompact (K : Set ℂ) (hK : IsCompact K) : ∃ T > 0, K ⊆ ball 0 T := by
    obtain ⟨T, hT⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hT.trans (ball_subset_ball (le_max_left _ _))⟩
  refine ⟨fun K hK _ => ?_, fun K hK _ => ?_⟩
  · obtain ⟨T, hT, hKB⟩ := hcompact K hK
    exact (hAW T hT).mono fun _ hn => hKB.trans hn
  · obtain ⟨T, hT, hKB⟩ := hcompact K hK
    let B : Set ℂ := ball 0 T
    let m := planeArea.real B
    have hBm : planeArea B ≠ ∞ := (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne
    have hcB : IntegrableOn (fun _ : ℂ => ω zlim) B planeArea := integrableOn_const hBm
    refine ⟨hcB.mono_set hKB, (hloc T hT).mono (fun _ hn => hn.2.2.1.mono_set hKB), ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have htol' : Tendsto (fun n => tol n * (Real.pi * T ^ 2)) l (𝓝 0) := by
      simpa using htol.mul_const (Real.pi * T ^ 2)
    have ha' : 0 < a / (2 * (m + 1)) := by positivity
    filter_upwards [hloc T hT, hclose T _ hT ha', htol'.eventually_lt_const (half_pos ha)]
      with n hn hcl ht
    let F := fun u => ‖G n u - ω zlim‖
    have hiF : IntegrableOn F B planeArea := (hn.2.2.1.sub hcB).norm
    have hi1 := (hn.2.2.1.sub hn.2.2.2.1).norm
    have hi2 := (hn.2.2.2.1.sub hcB).norm
    have h₂ : (∫ u in B, ‖ω (A n u) - ω zlim‖ ∂planeArea) ≤ a / 2 := by
      calc
        _ ≤ ∫ _ in B, a / (2 * (m + 1)) ∂planeArea :=
          setIntegral_mono_on hi2 (integrableOn_const hBm) isOpen_ball.measurableSet
            (fun u hu => (hcl u hu).le)
        _ = m * (a / (2 * (m + 1))) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ a / 2 := by
          have hm : 0 ≤ m := ENNReal.toReal_nonneg
          rw [mul_comm, div_mul_eq_mul_div]
          exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have htri : ∀ u ∈ B, F u ≤ ‖G n u - ω (A n u)‖ + ‖ω (A n u) - ω zlim‖ := by
      intro u _
      simpa only [F, ← sub_add_sub_cancel (G n u) (ω (A n u)) (ω zlim)] using
        norm_add_le (G n u - ω (A n u)) (ω (A n u) - ω zlim)
    have hIB : (∫ u in B, F u ∂planeArea) < a := by
      refine (setIntegral_mono_on hiF (hi1.add hi2) isOpen_ball.measurableSet htri).trans_lt ?_
      change (∫ u in B, ‖G n u - ω (A n u)‖ + ‖ω (A n u) - ω zlim‖ ∂planeArea) < a
      have hadd : (∫ u in B, ‖G n u - ω (A n u)‖ + ‖ω (A n u) - ω zlim‖ ∂planeArea) =
          (∫ u in B, ‖G n u - ω (A n u)‖ ∂planeArea) +
            (∫ u in B, ‖ω (A n u) - ω zlim‖ ∂planeArea) := integral_add hi1 hi2
      rw [hadd]
      have h₁ := hn.2.2.2.2
      change (∫ u in B, ‖G n u - ω (A n u)‖ ∂planeArea) ≤ _ at h₁
      linarith
    have hIK := setIntegral_mono_set hiF (ae_of_all _ (fun _ => norm_nonneg _))
      (Eventually.of_forall hKB)
    change dist (∫ u in K, F u ∂planeArea) 0 < a
    have hnonneg : 0 ≤ ∫ u in K, F u ∂planeArea := integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hIK.trans_lt hIB

end YeChenII
