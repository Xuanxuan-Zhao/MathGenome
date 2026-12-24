import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClNoescape
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
import Mathlib.Dynamics.PeriodicPts.Defs

noncomputable section

open Set Filter Function
open scoped ENNReal Topology

namespace YeChenII

open ClNoescapeSpec GermSpec
open private sphericalSpace sphericalSpace_dist pointwise_of_compact_convergence
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private iterate_continuous iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private iterate_fixed_finite sphere_dist_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private diskBall_compact from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric

attribute [local instance] sphericalSpace

private theorem normal_covers {U : Set S} {P : ℕ → ℂ → S}
    (hInf : Uᶜ.Infinite)
    (hP : ∀ n, Holomorphic (M := .plane) (N := .sphere) unitDisk (P n))
    (hmap : ∀ n, MapsTo (P n) unitDisk U) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → S), StrictMono σ ∧
      LimitSpec.TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => unitDisk)
        (P ∘ σ) unitDisk g := by
  classical
  obtain ⟨a, ha⟩ := hInf.nonempty
  obtain ⟨b, hb, hba⟩ := hInf.exists_notMem_finite (finite_singleton a)
  obtain ⟨c, hc, hcab⟩ := hInf.exists_notMem_finite ((finite_singleton b).insert a)
  have hab : a ≠ b := fun e => hba (by simp [e])
  have hac : a ≠ c := fun e => hcab (by simp [e])
  have hbc : b ≠ c := fun e => hcab (by simp [e])
  let t : MobiusTriple := ⟨(a, b, c), hab, hac, hbc⟩
  let ε := min (sphericalDist a b) (min (sphericalDist a c) (sphericalDist b c))
  have hε : 0 < ε :=
    lt_min (sphere_dist_pos hab) (lt_min (sphere_dist_pos hac) (sphere_dist_pos hbc))
  have hsep : MobiusSpec.tripleSeparation ε t :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hD : IsOpen unitDisk := Metric.isOpen_ball
  obtain ⟨σ, g, hσ, _, hg⟩ :=
    (separatedOmissions (M := .plane) ε hD hε).1.2 P (fun n =>
      ⟨hP n, t, hsep, fun w hw =>
        ⟨fun e => ha ((show P n w = a from e) ▸ hmap n hw),
          fun e => hb ((show P n w = b from e) ▸ hmap n hw),
          fun e => hc ((show P n w = c from e) ▸ hmap n hw)⟩⟩)
  exact ⟨σ, g, hσ, hg⟩

/-- Without an interior accumulation point, compact convergence of centered covers
forces successive spherical orbit distances to vanish. -/
private theorem small_steps {U : Set S} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hInf : Uᶜ.Infinite) (hcover : ∀ y ∈ U, ∃ p, CoverdefsSpec.IsPointedDiskCover U y p)
    {G : S → S} (hG : Holomorphic (M := .sphere) (N := .sphere) U G)
    (hGU : MapsTo G U U)
    {u : ℕ → S} (hu : ∀ n, u n ∈ U) (hstep : ∀ n, G (u n) = u (n + 1))
    (hno : ¬ ∃ a ∈ U, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a)) :
    Tendsto (fun n => dist (u n) (u (n + 1))) atTop (𝓝 0) := by
  classical
  choose P hP using fun n => hcover (u n) (hu n)
  have hC n : connectedComponentIn U (u n) = U := hconn.connectedComponentIn (hu n)
  have hPh n : Holomorphic (M := .plane) (N := .sphere) unitDisk (P n) :=
    (hP n).2.1.1
  have hmap n : MapsTo (P n) unitDisk U :=
    (hP n).2.1.2.2.1.choose.mono_right (connectedComponentIn_subset _ _)
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  let D := MetricSpec.domainDistance (M := .sphere) U
  have hH : RadiusSpec.Hyperbolic (M := .sphere) U := ⟨hU, hcover⟩
  have hcontract n : D (u (n + 1)) (u (n + 2)) ≤ D (u n) (u (n + 1)) := by
    have h := distance_contract (M := .sphere) (N := .sphere) hH hH hG
      hGU _ (hu n) _ (hu (n + 1))
    rwa [hstep (n + 1), hstep n] at h
  have hbnd n : D (u n) (u (n + 1)) ≤ D (u 0) (u 1) :=
    (antitone_nat_of_succ_le (f := fun k => D (u k) (u (k + 1))) hcontract) (Nat.zero_le n)
  have hlift n := distance_lift (M := .sphere) (hP n) 0 hzero (u (n + 1))
    (by rw [hC n]; exact hu (n + 1))
  have hfin : D (u 0) (u 1) ≠ ⊤ := by
    have h := (hlift 0).2
    rw [(hP 0).2.2] at h
    exact h
  let R := (D (u 0) (u 1)).toReal
  let zeroD : unitDisk := ⟨0, hzero⟩
  let K : Set ℂ := Subtype.val '' {b : unitDisk | SchwarzSpec.diskDistance zeroD b ≤ R}
  have hK : IsCompact K := (diskBall_compact zeroD R).image continuous_subtype_val
  have hKD : K ⊆ unitDisk := by rintro _ ⟨b, _, rfl⟩; exact b.property
  have hl n : ∃ b ∈ K, P n b = u (n + 1) := by
    obtain ⟨b, hb, he, hr⟩ := (hlift n).1.1
    refine ⟨b, ⟨⟨b, hb⟩, ?_, rfl⟩, he⟩
    change SchwarzSpec.diskDistance 0 b ≤ R
    rw [← hr, (hP n).2.2]
    exact ENNReal.toReal_mono hfin (hbnd n)
  choose b hb he using hl
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  obtain ⟨τ, hτ, hτbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨σ, g, hσ, hg⟩ := normal_covers (P := P ∘ τ) hInf
    (fun n => hPh (τ n)) (fun n => hmap (τ n))
  have hcenter : Tendsto (u ∘ (τ ∘ σ)) atTop (𝓝 (g 0)) := by
    change Tendsto (fun i => u (τ (σ i))) atTop (𝓝 (g 0))
    simpa only [Function.comp_apply, (hP _).2.2] using
      pointwise_of_compact_convergence hg hzero
  have hout : g 0 ∉ U := fun hgU => hno ⟨g 0, hgU, τ ∘ σ, hτ.comp hσ, hcenter⟩
  -- The center of the limit is an omitted value of every cover.
  have hconst : EqOn g (fun _ => g 0) unitDisk := by
    by_contra hnc
    have hcw : ComponentwiseNonconstant unitDisk g := by
      intro w hw hwconst
      have hdisk : IsPreconnected unitDisk := Metric.isPreconnected_ball
      rw [hdisk.connectedComponentIn hw] at hwconst
      exact hnc (fun v hv => (hwconst hv).trans (hwconst hzero).symm)
    have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .sphere)
        atTop (fun _ : ℕ => unitDisk) ((P ∘ τ) ∘ σ) unitDisk g :=
      ⟨Metric.isOpen_ball, Eventually.of_forall fun n => hPh (τ (σ n)), hg⟩
    exact omittedValuePersistence (g 0) hconv hcw
      (Eventually.of_forall fun n w hw e => hout (e ▸ hmap (τ (σ n)) hw)) 0 hzero rfl
  obtain ⟨n, hn⟩ := ((hg.2 K hK hKD (ε / 2) (by positivity)).and
    (Metric.tendsto_nhds.mp hcenter (ε / 2) (by positivity))).exists
  have hy := hn.1 (b (τ (σ n))) (hb (τ (σ n)))
  change sphericalDist (P (τ (σ n)) (b (τ (σ n)))) (g (b (τ (σ n)))) < ε / 2 at hy
  rw [he, hconst (hKD (hb _)), ← sphericalSpace_dist] at hy
  have hdist := dist_triangle (u (τ (σ n))) (g 0) (u (τ (σ n) + 1))
  rw [dist_comm (g 0)] at hdist
  have hfirst := hn.2
  change dist (u (τ (σ n))) (g 0) < ε / 2 at hfirst
  apply hτbad (σ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  linarith

/-- Any subsequential limit of an orbit with vanishing successive distances
is a fixed point of the orbit map. -/
private theorem limit_fixed {X : Type*} [MetricSpace X] {F : X → X}
    (hF : Continuous F) {u : ℕ → X} (hstep : ∀ n, F (u n) = u (n + 1))
    (hsmall : Tendsto (fun n => dist (u n) (u (n + 1))) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {a : X} (ha : Tendsto (u ∘ σ) atTop (𝓝 a)) :
    F a = a := by
  have hnext : Tendsto (fun n => u (σ n + 1)) atTop (𝓝 (F a)) := by
    have h : Tendsto (fun n => F (u (σ n))) atTop (𝓝 (F a)) :=
      hF.continuousAt.tendsto.comp ha
    simpa only [hstep] using h
  have hd := ha.dist hnext
  exact dist_eq_zero.mp (tendsto_nhds_unique hd (hsmall.comp hσ.tendsto_atTop)) |>.symm

/-- The orbit eventually avoids a compact annulus free of fixed points.
Once it enters the inner ball, its small steps keep it there. -/
private theorem tail_stays_near {X : Type*} [MetricSpace X] [CompactSpace X] {F : X → X}
    (hF : Continuous F) {u : ℕ → X} (hstep : ∀ n, F (u n) = u (n + 1))
    (hsmall : Tendsto (fun n => dist (u n) (u (n + 1))) atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {a : X} (ha : Tendsto (u ∘ σ) atTop (𝓝 a))
    {r : ℝ} (hr : 0 < r)
    (hisol : ∀ y, F y = y → dist y a < 3 * r → y = a) :
    ∀ᶠ n in atTop, dist (u n) a < r := by
  let K : Set X := {y | dist y a ∈ Icc r (2 * r)}
  have hK : IsCompact K := (isClosed_Icc.preimage (continuous_id.dist continuous_const)).isCompact
  have hav : ∀ᶠ n in atTop, u n ∉ K := by
    by_contra hb
    obtain ⟨y, hy, τ, hτ, hlim⟩ := hK.tendsto_subseq' (by
      simpa only [not_not] using not_eventually.mp hb)
    have hyfix := limit_fixed hF hstep hsmall hτ hlim
    have hym : dist y a ∈ Icc r (2 * r) := hy
    have e := hisol y hyfix (by linarith [hym.2])
    simp [e, not_le_of_gt hr] at hym
  have hlt : ∀ᶠ n in atTop, dist (u n) (u (n + 1)) < r := by
    filter_upwards [Metric.tendsto_nhds.mp hsmall r hr] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hav.and hlt)
  obtain ⟨j, hj, hjr⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (Metric.tendsto_nhds.mp ha r hr)).exists
  have hstay (k : ℕ) : dist (u (σ j + k)) a < r := by
    induction k with
    | zero => simpa using hjr
    | succ k ih =>
      have hh := hN (σ j + k) (by omega)
      have hnext := hN (σ j + k + 1) (by omega)
      have hd := dist_triangle (u (σ j + k + 1)) (u (σ j + k)) a
      rw [dist_comm (u (σ j + k + 1)) (u (σ j + k))] at hd
      by_contra hb
      exact hnext.1 ⟨le_of_not_gt hb, by linarith [hh.2]⟩
  exact eventually_atTop.mpr ⟨σ j, fun n hn => by
    simpa only [Nat.add_sub_of_le hn] using hstay (n - σ j)⟩

private theorem expanding_near_return {d : ℕ} (f : Rat d) {m : ℕ} {a : S}
    (hfix : ratIterate f m a = a) (hrep : 1 < ‖returnMultiplier f a m‖) :
    ∃ δ > 0, ∀ y : S, dist y a < δ → y ≠ a →
      dist y a < dist (ratIterate f m y) a := by
  let c := chosenChart .sphere a
  have hc := Germs.chart_valid .sphere a
  have hc' : ratIterate f m a ∈ (chart c).source := by rwa [hfix]
  have hf := iterate_holomorphic f m
  have hnorm := Germs.derivative_norm_in_charts c c hf (mem_univ a) hc hc'
  rw [hfix, mul_div_cancel_right₀ _ (show density .sphere (chart c a) ≠ 0 by
    change (1 + ‖chart c a‖ ^ 2)⁻¹ ≠ 0
    positivity)] at hnorm
  change derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f m) a =
    ‖returnMultiplier f a m‖ at hnorm
  have hl := Germs.derivative_norm_distance_limit hf (mem_univ a)
  rw [hnorm] at hl
  have hn : ∀ᶠ y in 𝓝[≠] a, 1 < dist (ratIterate f m y) a / dist y a := by
    simpa only [GermSpec.distance, hfix, sphericalSpace_dist] using
      hl.eventually (lt_mem_nhds hrep)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, fun y hy hya => ?_⟩
  have hh := hsub ⟨hδV hy, hya⟩
  simpa only [one_mul] using (lt_div_iff₀ (dist_pos.mpr hya)).mp hh

theorem periodicFatou_noEscape : periodicFatou_noEscape_type := by
  intro d f hd hneutral z hz m hm U hret _hleast _hnoAttract x hx
  classical
  let G := ratIterate f m
  let u : ℕ → S := fun n => ratIterate f (m * n) x
  change ∃ a ∈ U, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a)
  by_contra hno
  have hU := fatouComponent_open f z
  have hconn : IsPreconnected U := isPreconnected_connectedComponentIn
  have hGU : MapsTo G U U := mapsTo_iff_image_subset.mpr hret.subset
  have hstep (n : ℕ) : G (u n) = u (n + 1) := by
    change f.val^[m] (f.val^[m * n] x) = f.val^[m * (n + 1)] x
    rw [Nat.mul_succ, Nat.add_comm (m * n) m, iterate_add_apply]
  have hu (n : ℕ) : u n ∈ U := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [← hstep n]; exact hGU ih
  have hInf : Uᶜ.Infinite := (juliaSet_infinite f hd).mono
    (compl_subset_compl.mpr (connectedComponentIn_subset _ _))
  have hcover := fatouComponent_diskCover f hd hz
  have hsmall := small_steps hU hconn hInf hcover
    (holomorphic_restrict (iterate_holomorphic f m) hU (subset_univ U)) hGU hu hstep hno
  have hG := iterate_continuous f m
  obtain ⟨a, σ, hσ, ha⟩ := CompactSpace.tendsto_subseq u
  have haU : a ∉ U := fun h => hno ⟨a, h, σ, hσ, ha⟩
  have haF : a ∉ fatouSet f := by
    intro h
    have haC : a ∈ fatouComponent f a := mem_connectedComponentIn h
    obtain ⟨j, hj⟩ := (ha.eventually ((fatouComponent_open f a).mem_nhds haC)).exists
    have heq := (connectedComponentIn_eq hj).trans (connectedComponentIn_eq (hu (σ j))).symm
    apply haU
    change a ∈ connectedComponentIn (DynSpec.fatouSet f) z
    rw [← heq]
    exact haC
  have hfix := limit_fixed hG hstep hsmall hσ ha
  let p := minimalPeriod f.val a
  have hper : IsPeriodicPt f.val m a := hfix
  have hp : HasExactPeriod f a p := ⟨hper.minimalPeriod_pos hm, iterate_minimalPeriod,
    fun _ hpos hlt => not_isPeriodicPt_of_pos_of_lt_minimalPeriod hpos.ne' hlt⟩
  have hpRep : 1 < ‖returnMultiplier f a p‖ := by
    have hn := hneutral a p hp
    have hna : ¬ ‖returnMultiplier f a p‖ < 1 :=
      fun h => haF (fatouComponent_attracting f hp h).1
    exact lt_of_le_of_ne (le_of_not_gt hna) (Ne.symm hn)
  have hmRep : 1 < ‖returnMultiplier f a m‖ := by
    obtain ⟨k, hk⟩ := hper.minimalPeriod_dvd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    change m = p * k at hk
    change 1 < ‖CyclesSpec.returnMultiplier f a m‖
    rw [hk, multiplier_power f a p k hp.2.1, norm_pow]
    exact one_lt_pow₀ hpRep hk0
  obtain ⟨δ, hδ, hexpand⟩ := expanding_near_return f hfix hmRep
  let E := {y | G y = y} \ {a}
  have hE : IsClosed E :=
    ((iterate_fixed_finite f hd m hm).subset sdiff_subset).isClosed
  have haE : a ∈ Eᶜ := fun h => h.2 rfl
  obtain ⟨s, hs, hsE⟩ := Metric.isOpen_iff.mp hE.isOpen_compl a haE
  let r := min s δ / 3
  have hr : 0 < r := div_pos (lt_min hs hδ) (by norm_num)
  have hrs : 3 * r ≤ s := by dsimp [r]; linarith [min_le_left s δ]
  have hrδ : r ≤ δ := by dsimp [r]; linarith [min_le_right s δ]
  have hisol (y : S) (hy : G y = y) (hyr : dist y a < 3 * r) : y = a := by
    by_contra hya
    exact hsE (Metric.mem_ball.mpr (hyr.trans_le hrs)) ⟨hy, hya⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tail_stays_near hG hstep hsmall hσ ha hr hisol)
  have hne (n : ℕ) : u n ≠ a := fun e => haU (e ▸ hu n)
  have hinc (n : ℕ) : dist (u (N + n)) a ≤ dist (u (N + (n + 1))) a := by
    have hh := hexpand (u (N + n)) ((hN _ (by omega)).trans_le hrδ) (hne _)
    change _ < dist (G (u (N + n))) a at hh
    rw [hstep] at hh
    exact hh.le
  have hpos := dist_pos.mpr (hne N)
  obtain ⟨j, hj, hdist⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (Metric.tendsto_nhds.mp ha _ hpos)).exists
  have hle := (monotone_nat_of_le_succ hinc) (Nat.zero_le (σ j - N))
  simp only [Nat.add_zero, Nat.add_sub_of_le hj] at hle
  exact (not_lt_of_ge hle) hdist

end YeChenII
