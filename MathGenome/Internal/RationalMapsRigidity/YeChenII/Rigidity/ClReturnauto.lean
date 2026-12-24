import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClReturnauto
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open ClReturnautoSpec
open GermSpec (Holomorphic Model)
open LimitSpec (TendstoLocallyUniformlyOn)
open MetricSpec (domainDistance)
open RadiusSpec (Hyperbolic PointedDiskCover)
open private normalOn_fatouSet pointwise_at iterate_holomorphic iterate_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
open private holomorphic_restrict identity_of_germ holomorphic_id
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem return_iterate {d : ℕ} (f : Rat d) (m n : ℕ) :
    (ratIterate f m)^[n] = ratIterate f (m * n) :=
  (iterate_mul f.val m n).symm

private theorem fatou_iterate_preimage {d : ℕ} (f : Rat d) (m : ℕ) :
    ratIterate f m ⁻¹' DynSpec.fatouSet f = DynSpec.fatouSet f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (f.val^[m + 1]) ⁻¹' DynSpec.fatouSet f = DynSpec.fatouSet f
    rw [iterate_succ, preimage_comp]
    change f.val ⁻¹' (ratIterate f m ⁻¹' DynSpec.fatouSet f) = DynSpec.fatouSet f
    rw [ih, fatouSet_preimage f]

private theorem fatou_return_proper {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (m : ℕ)
    (hper : DynSpec.fatouComponent f (ratIterate f m x) = DynSpec.fatouComponent f x) :
    ProperSpec.ProperOn (M := .sphere) (N := .sphere)
      (DynSpec.fatouComponent f x) (DynSpec.fatouComponent f x) (ratIterate f m) ∧
      SurjOn (ratIterate f m) (DynSpec.fatouComponent f x) (DynSpec.fatouComponent f x) := by
  have hnon : ∃ a b, f.val a ≠ f.val b := by
    by_contra! h
    exact rat_nonconstant f ⟨f.val x, funext fun y => h y x⟩
  have hx' : ratIterate f m x ∈ DynSpec.fatouSet f := by
    change x ∈ ratIterate f m ⁻¹' DynSpec.fatouSet f
    rwa [fatou_iterate_preimage]
  have h := Proper.iterate_components (f := f.val) (V := DynSpec.fatouSet f) (x := x)
    (j := m) (k := m) (rat_holomorphic f) hnon (fatouSet_open f) le_rfl hx'
  change ProperSpec.ProperOn (M := .sphere) (N := .sphere)
      (connectedComponentIn (ratIterate f m ⁻¹' DynSpec.fatouSet f) x)
      (connectedComponentIn ((f.val^[m-m]) ⁻¹' DynSpec.fatouSet f) (ratIterate f m x))
      (ratIterate f m) ∧ _ at h
  have hpre : (f.val^[m]) ⁻¹' DynSpec.fatouSet f = DynSpec.fatouSet f :=
    fatou_iterate_preimage f m
  rw [fatou_iterate_preimage, hpre, Nat.sub_self, iterate_zero, preimage_id] at h
  change ProperSpec.ProperOn (M := .sphere) (N := .sphere)
    (DynSpec.fatouComponent f x) (DynSpec.fatouComponent f (ratIterate f m x)) (ratIterate f m) ∧
    SurjOn (ratIterate f m) (DynSpec.fatouComponent f x)
      (DynSpec.fatouComponent f (ratIterate f m x)) at h
  rwa [hper] at h

/-- A pointwise identity limit of positive powers of a surjective holomorphic
self-map gives a holomorphic inverse. -/
private theorem return_inverse {U : Set S} {G : S → S}
    (hG : Holomorphic (M := .sphere) (N := .sphere) U G)
    (hm : MapsTo G U U) (hs : SurjOn G U U)
    {l : ℕ → ℕ} (hl : ∀ j, 0 < l j)
    (hlim : TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
      (fun j => G^[l j]) U id) :
    ∃ inv : S → S, Holomorphic (M := .sphere) (N := .sphere) U inv ∧
      MapsTo inv U U ∧ LeftInvOn inv G U ∧ RightInvOn inv G U := by
  have hi : InjOn G U := by
    intro y hy z hz he
    have hseq : (fun j => G^[l j] y) = (fun j => G^[l j] z) := by
      funext j
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hl j).ne'
      rw [hk, iterate_succ_apply, iterate_succ_apply, he]
    have hy' := pointwise_at hlim hy
    rw [hseq] at hy'
    exact tendsto_nhds_unique hy' (pointwise_at hlim hz)
  have hImage : G '' U = U := Subset.antisymm hm.image_subset hs
  have hInv := inverse_holomorphic hG hi
  rw [hImage] at hInv
  refine ⟨LimitSpec.chartInverse U G, hInv, ?_, hi.leftInvOn_invFunOn, ?_⟩
  · intro y hy
    exact invFunOn_mem (hs hy)
  · intro y hy
    exact invFunOn_eq (hs hy)

/-- Consecutive differences of recurrent return times bring the limit point
back to itself, by contraction for the hyperbolic distance. -/
private theorem difference_times_tendsto {U : Set S} {G : S → S} {x a : S}
    (hh : Hyperbolic (M := .sphere) U) (hU : IsConnected U)
    (hm : MapsTo G U U)
    (hg : ∀ k : ℕ, Holomorphic (M := .sphere) (N := .sphere) U (G^[k]))
    (hx : x ∈ U) (ha : a ∈ U)
    {n : ℕ → ℕ} (hn : StrictMono n)
    (ht : Tendsto (fun j => G^[n j] x) atTop (𝓝 a)) :
    Tendsto (fun j => G^[n (j+1) - n j] a) atTop (𝓝 a) := by
  have hmetric := distance_complete hh a ha
  dsimp only at hmetric
  rw [hU.2.connectedComponentIn ha] at hmetric
  obtain ⟨md, hmd, htop, _, _⟩ := hmetric
  let y (j : ℕ) : U := ⟨G^[n j] x, hm.iterate _ hx⟩
  let z : U := ⟨a, ha⟩
  let w (j : ℕ) : U := ⟨G^[n (j+1) - n j] a, hm.iterate _ ha⟩
  have hy : Tendsto y atTop (𝓝 z) := tendsto_subtype_rng.mpr ht
  have hys : Tendsto (fun j => y (j+1)) atTop (𝓝 z) :=
    hy.comp (tendsto_add_atTop_nat 1)
  suffices hw : Tendsto w atTop (𝓝 z) from continuous_subtype_val.continuousAt.tendsto.comp hw
  have hy' : Tendsto y atTop (@nhds U md.toUniformSpace.toTopologicalSpace z) := by
    rw [htop]
    exact hy
  have hys' : Tendsto (fun j => y (j+1)) atTop
      (@nhds U md.toUniformSpace.toTopologicalSpace z) := by
    rw [htop]
    exact hys
  suffices hw : Tendsto w atTop (@nhds U md.toUniformSpace.toTopologicalSpace z) by
    rw [htop] at hw
    exact hw
  let : MetricSpace U := md
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy' (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hys' (ε / 2) (by positivity)
  refine ⟨max N M, fun j hj => ?_⟩
  have hrew : G^[n (j+1) - n j] (y j).val = (y (j+1)).val := by
    change G^[n (j+1) - n j] (G^[n j] x) = G^[n (j+1)] x
    rw [← iterate_add_apply, Nat.sub_add_cancel (hn (Nat.lt_succ_self j)).le]
  have hle := distance_contract hh hh (hg (n (j+1) - n j)) (hm.iterate _)
    z.val z.property (y j).val (y j).property
  change domainDistance (M := .sphere) U (w j).val _ ≤ _ at hle
  rw [hrew, ← hmd, ← hmd] at hle
  have hle' : dist (w j) (y (j+1)) ≤ dist z (y j) :=
    (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
  calc
    dist (w j) z ≤ dist (w j) (y (j+1)) + dist (y (j+1)) z := dist_triangle _ _ _
    _ < ε := by
      rw [dist_comm z (y j)] at hle'
      linarith [hN j (le_trans (le_max_left _ _) hj), hM j (le_trans (le_max_right _ _) hj)]

open private eq_germ_of_frequent derivative_norm_chosen density_pos
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private cover_mapsTo cover_norm_pos disk_deriv_eq
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

private theorem power_member {d : ℕ} (f : Rat d) (m n : ℕ) :
    (ratIterate f m)^[n] ∈ DynSpec.iterateFamily f :=
  ⟨m * n, (return_iterate f m n).symm⟩

/-- A normal limit fixes the orbit of the recurrent point. If the point is
nonperiodic, that orbit accumulates at a fixed point in the domain. -/
private theorem return_limit_nonperiodic {d : ℕ} (f : Rat d) (m : ℕ)
    {U : Set S} (hU : IsOpen U) (hc : IsPreconnected U)
    (hnorm : NormalOn U (DynSpec.iterateFamily f))
    (hm : MapsTo (ratIterate f m) U U) {a : S} (ha : a ∈ U)
    (haper : ∀ k : ℕ, 0 < k → (ratIterate f m)^[k] a ≠ a)
    {l : ℕ → ℕ} (hl : ∀ j, 0 < l j)
    (ht : Tendsto (fun j => (ratIterate f m)^[l j] a) atTop (𝓝 a)) :
    ∃ b : ℕ → ℕ, (∀ j, 0 < b j) ∧
      TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
        (fun j => (ratIterate f m)^[b j]) U id := by
  let G := ratIterate f m
  let F (j : ℕ) := G^[l j]
  obtain ⟨σ, H, hσ, _, hlim⟩ := hnorm.2 F (fun j => power_member f m (l j))
  have hhol : Holomorphic (M := .sphere) (N := .sphere) U H := by
    apply holomorphicLimit (l := (atTop : Filter ℕ)) (M := .sphere) (N := .sphere)
    exact ⟨hU, Eventually.of_forall fun j => by
      change Holomorphic (M := .sphere) (N := .sphere) U (G^[l (σ j)])
      rw [return_iterate]
      exact holomorphic_restrict (iterate_holomorphic f _) hU (subset_univ _), hlim⟩
  have hfix (k : ℕ) : H (G^[k] a) = G^[k] a := by
    apply tendsto_nhds_unique (pointwise_at hlim (hm.iterate k ha))
    have hcont : Continuous (G^[k]) := (iterate_continuous f m).iterate k
    have h := hcont.continuousAt.tendsto.comp (ht.comp hσ.tendsto_atTop)
    exact h.congr (fun j => (Function.Commute.iterate_iterate_self G k (l (σ j))) a)
  have ht' : Tendsto (fun j => G^[l j] a) atTop (𝓝[≠] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (Eventually.of_forall fun j => haper (l j) (hl j))
  have hfreq : ∃ᶠ y in 𝓝[≠] a, H y = id y := by
    apply Frequently.filter_mono _ ht'
    rw [frequently_map]
    exact (Eventually.of_forall fun j => hfix (l j)).frequently
  have hid := holomorphic_restrict (holomorphic_id (M := .sphere)) hU (subset_univ U)
  have he := identity_of_germ hhol hid hc Subset.rfl ha
    (eq_germ_of_frequent hhol hid ha hfreq)
  refine ⟨l ∘ σ, fun j => hl (σ j), hlim.1, ?_⟩
  intro K hK hKU ε hε
  filter_upwards [hlim.2 K hK hKU ε hε] with j hj y hy
  simpa only [he (hKU hy), F, G, comp_apply, sphericalDist] using hj y hy

private theorem norm_return_ge_one {d : ℕ} (f : Rat d) {a : S} {k : ℕ}
    (hk : 0 < k) (hfix : ratIterate f k a = a)
    (ha : ∀ p : ℕ, DynSpec.HasExactPeriod f a p → 1 ≤ ‖CyclesSpec.returnMultiplier f a p‖) :
    1 ≤ ‖CyclesSpec.returnMultiplier f a k‖ := by
  have hp : IsPeriodicPt f.val k a := hfix
  let p := minimalPeriod f.val a
  have hpos : 0 < p := hp.minimalPeriod_pos hk
  have hper : IsPeriodicPt f.val p a := isPeriodicPt_minimalPeriod f.val a
  have hexact : DynSpec.HasExactPeriod f a p := by
    refine ⟨hpos, hper, fun j hj hjp => ?_⟩
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj.ne' hjp
  obtain ⟨r, hr⟩ := hp.minimalPeriod_dvd
  rw [hr, multiplier_power f a p r hper, norm_pow]
  exact one_le_pow₀ (ha p hexact)

private theorem unit_power_recurrence {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ l : ℕ → ℕ, (∀ j, 0 < l j) ∧ Tendsto (fun j => c ^ l j) atTop (𝓝 1) := by
  have hmem (k : ℕ) : c ^ k ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [norm_pow, hc]
  obtain ⟨v, hv, σ, hσ, ht⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hmem
  have hv' : v ≠ 0 := by
    intro e
    simp [e] at hv
  have hs : Tendsto (fun j => c ^ σ (j+1)) atTop (𝓝 v) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hquot := hs.div ht hv'
  rw [div_self hv'] at hquot
  refine ⟨fun j => σ (j+1) - σ j, fun j => Nat.sub_pos_of_lt (hσ (Nat.lt_succ_self j)), ?_⟩
  apply hquot.congr
  intro j
  have hc' : c ≠ 0 := by
    intro e
    simp [e] at hc
  change c ^ σ (j+1) / c ^ σ j = c ^ (σ (j+1) - σ j)
  apply (div_eq_iff (pow_ne_zero _ hc')).mpr
  rw [← pow_add, Nat.sub_add_cancel (hσ (Nat.lt_succ_self j)).le]

/-- A return fixing an interior periodic point lifts to a rotation. The
multiplier bound forces equality in Schwarz–Pick. -/
private theorem return_limit_periodic {d : ℕ} (f : Rat d) (m : ℕ)
    {U : Set S} (hU : IsOpen U) (hc : IsConnected U)
    (hnorm : NormalOn U (DynSpec.iterateFamily f))
    (hm : MapsTo (ratIterate f m) U U) {a : S} (ha : a ∈ U)
    {p : ℕ} (hp : 0 < p) (hfix : (ratIterate f m)^[p] a = a)
    (hmult : 1 ≤ ‖CyclesSpec.returnMultiplier f a (m * p)‖)
    {π : ℂ → S} (hπ : PointedDiskCover (M := .sphere) U a π) :
    ∃ l : ℕ → ℕ, (∀ j, 0 < l j) ∧
      TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
        (fun j => (ratIterate f m)^[l j]) U id := by
  let G := ratIterate f m
  let F := G^[p]
  let D := DiskSpec.unitDisk
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
  have hcov := hπ.2.1
  rw [hc.2.connectedComponentIn ha] at hcov
  have hπmap := cover_mapsTo hcov
  have hFa : F a = a := hfix
  have hFmap : MapsTo F U U := hm.iterate _
  have hFhol : Holomorphic (M := .sphere) (N := .sphere) U F := by
    change Holomorphic (M := .sphere) (N := .sphere) U (G^[p])
    rw [return_iterate]
    exact holomorphic_restrict (iterate_holomorphic f _) hU (subset_univ _)
  obtain ⟨g, hghol, hgmap, hg0, hcomm, _⟩ :=
    Lift.pointed_holomorphic_lift (show IsSimplyConnected D from Lift.unitDisk_simplyConnected) hcov
      (Germs.holomorphic_comp hcov.1 hFhol hπmap) (hFmap.comp hπmap) h0 h0
      (by change π 0 = F (π 0); rw [hπ.2.2, hFa])
  have hFnorm : 1 ≤ GermSpec.derivativeNorm (M := .sphere) (N := .sphere) F a := by
    rw [derivative_norm_chosen, hFa]
    have hden := density_pos .sphere (GermSpec.chart (GermSpec.chosenChart .sphere a) a)
    rw [mul_div_cancel_right₀ _ hden.ne']
    rw [show F = ratIterate f (m * p) from return_iterate f m p]
    exact hmult
  have he := disk_deriv_eq (M := .sphere)
    (hcomm.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds h0))
  rw [Germs.derivative_norm_comp hghol hcov.1 hgmap h0,
    Germs.derivative_norm_comp hcov.1 hFhol hπmap h0, hg0, hπ.2.2] at he
  have hy : ‖deriv g 0‖ = GermSpec.derivativeNorm (M := .sphere) (N := .sphere) F a := by
    apply mul_left_cancel₀ (cover_norm_pos hcov h0).ne'
    simpa only [GermSpec.derivativeNorm, mul_comm] using he
  have hSchwarz := (diskSchwarzPick g hghol hgmap 0 h0).2
  rw [hg0] at hSchwarz
  have hdc : 0 < SchwarzSpec.diskDensity 0 := by norm_num [SchwarzSpec.diskDensity]
  have hn : ‖deriv g 0‖ = 1 := by
    apply le_antisymm _ (hy.symm ▸ hFnorm)
    apply le_of_mul_le_mul_left _ hdc
    simpa only [mul_one] using hSchwarz
  have hbij := ((diskSchwarzPick_eq_iff g hghol hgmap 0 h0).2).mp (by rw [hg0, hn, mul_one])
  obtain ⟨c, hcn, hrot⟩ := (diskAutomorphism_fix_zero g hg0).mp hbij
  obtain ⟨b, hb, hbt⟩ := unit_power_recurrence hcn
  let l (j : ℕ) := p * b j
  have hsem (k : ℕ) (z : ℂ) (hz : z ∈ D) : F^[k] (π z) = π (c ^ k * z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hz' : c ^ k * z ∈ D := by
        change dist (c ^ k * z) 0 < 1
        change dist z 0 < 1 at hz
        simpa [dist_zero_right, norm_mul, norm_pow, hcn] using hz
      rw [iterate_succ_apply', ih]
      have hs : π (g (c ^ k * z)) = F (π (c ^ k * z)) := hcomm hz'
      rw [← hs, hrot hz', pow_succ', mul_assoc]
  have hpoint (y : S) (hyU : y ∈ U) :
      Tendsto (fun j => G^[l j] y) atTop (𝓝 y) := by
    obtain ⟨qmap, hsurj, _⟩ := hcov.2.2.1
    obtain ⟨z, hz⟩ := hsurj ⟨y, hyU⟩
    have hezy : π z = y := congrArg Subtype.val hz
    have ht : Tendsto (fun j => c ^ b j * (z : ℂ)) atTop (𝓝 (z : ℂ)) := by
      simpa only [one_mul] using hbt.mul_const (z : ℂ)
    have hcont := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) D π).mp hcov.1).2 z z.property |>.1
    rw [← hezy]
    apply (hcont.tendsto.comp ht).congr
    intro j
    change π (c ^ b j * (z : ℂ)) = G^[p * b j] (π z)
    rw [iterate_mul]
    exact (hsem (b j) z z.property).symm
  refine ⟨l, fun j => Nat.mul_pos hp (hb j), fun _ _ hK => Eventually.of_forall fun _ => hK, ?_⟩
  intro K hK hKU ε hε
  by_contra h
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨τ, H, hτ, _, hlim⟩ := hnorm.2 (fun j => G^[l (σ j)])
    (fun j => power_member f m (l (σ j)))
  have he (y : S) (hy : y ∈ U) : H y = y :=
    tendsto_nhds_unique (pointwise_at hlim hy)
      ((hpoint y hy).comp (hσ.tendsto_atTop.comp hτ.tendsto_atTop))
  obtain ⟨j, hj⟩ := (hlim.2 K hK hKU ε hε).exists
  exact hbad (τ j) fun y hy => by simpa only [he y (hKU hy), comp_apply, id, G, sphericalDist] using hj y hy

theorem periodicFatouReturnAutomorphism : periodicFatouReturnAutomorphism_type := by
  intro d f hd x hx m hmpos U G hperiod _ hno ⟨a, n, ha, hn, ht⟩
  obtain ⟨⟨hm, _⟩, hs⟩ := fatou_return_proper f hx m hperiod
  have hU : IsOpen U := fatouComponent_open f x
  have hc : IsConnected U := isConnected_connectedComponentIn_iff.mpr hx
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hh : Hyperbolic (M := .sphere) U :=
    ⟨hU, fatouComponent_diskCover f hd hx⟩
  have hnorm := NormalOn.mono (normalOn_fatouSet f) hU (connectedComponentIn_subset _ _)
  have hg (k : ℕ) : Holomorphic (M := .sphere) (N := .sphere) U (G^[k]) := by
    change Holomorphic (M := .sphere) (N := .sphere) U ((ratIterate f m)^[k])
    rw [return_iterate]
    exact holomorphic_restrict (iterate_holomorphic f _) hU (subset_univ _)
  have hrec : ∃ l : ℕ → ℕ, (∀ j, 0 < l j) ∧
      TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
        (fun j => G^[l j]) U id := by
    by_cases hp : ∃ p : ℕ, 0 < p ∧ G^[p] a = a
    · obtain ⟨p, hp, hfix⟩ := hp
      obtain ⟨π, hπ⟩ := hh.2 a ha
      have hfix' : ratIterate f (m * p) a = a :=
        (congrFun (return_iterate f m p).symm a).trans hfix
      exact return_limit_periodic f m hU hc hnorm hm ha hp hfix
        (norm_return_ge_one f (Nat.mul_pos hmpos hp) hfix' (hno a ha)) hπ
    · push Not at hp
      exact return_limit_nonperiodic f m hU hc.2 hnorm hm ha hp
        (fun j => Nat.sub_pos_of_lt (hn (Nat.lt_succ_self j)))
        (difference_times_tendsto hh hc hm hg hxU ha hn ht)
  obtain ⟨l, hl, hlim⟩ := hrec
  have hG : Holomorphic (M := .sphere) (N := .sphere) U G :=
    iterate_one G ▸ hg 1
  exact ⟨⟨l, hl, hlim⟩, hG, hm, return_inverse hG hm hs hl hlim⟩

end YeChenII
