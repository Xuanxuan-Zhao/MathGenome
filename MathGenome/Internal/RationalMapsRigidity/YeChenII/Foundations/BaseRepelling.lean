import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.BaseRepelling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Rescaling
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.MetricSpace.Perfect

noncomputable section

set_option linter.style.haveILetI false

open Set Filter
open Function (IsPeriodicPt minimalPeriod isPeriodicPt_minimalPeriod
  isPeriodicPt_iff_minimalPeriod_dvd Injective Surjective comp_apply)
open scoped Topology

namespace YeChenII

open GermSpec CompactConvergenceSpec
open private cycle_is_finite orbit_step iterate_mul_fixed iterate_add
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphere_dist_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private affine_holomorphic affine_rescale_derivative comp_holomorphic_univ
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Rescaling
open private iterate_holomorphic iterate_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private coordinate_order coordinate_holomorphic analytic_germ coordinate_degree_id coordinate_deriv_comp
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private hits_ball from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem perfect_open_not_countable {J U : Set S} (hJ : Perfect J)
    (hU : IsOpen U) (hne : (U ∩ J).Nonempty) : ¬ (U ∩ J).Countable := by
  letI : MetricSpace S := sphericalSpace
  haveI : CompleteSpace S := inferInstance
  obtain ⟨x, hxU, hxJ⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  have hc := hJ.closure_nhds_inter x hxJ (Metric.mem_ball_self hr) Metric.isOpen_ball
  have hsub : closure (Metric.ball x r ∩ J) ⊆ U ∩ J := by
    refine subset_inter ?_ (closure_minimal inter_subset_right hJ.closed)
    exact (closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall).trans hball
  obtain ⟨e, he, _, hi⟩ := hc.1.exists_nat_bool_injection hc.2
  haveI : Uncountable (ℕ → Bool) := by
    rw [uncountable_iff_forall_not_surjective]
    intro F hF
    obtain ⟨n, hn⟩ := hF fun n => !(F n n)
    have h := congrFun hn n
    exact (Bool.eq_not_self _).mp h
  intro hcnt
  haveI : Countable (U ∩ J : Set S) := hcnt
  exact not_injective_uncountable_countable
    (fun i => (⟨e i, hsub (he (mem_range_self i))⟩ : ↥(U ∩ J)))
    (fun _ _ h => hi (congrArg Subtype.val h))

private theorem componentwiseNonconstant_univ {X Y : Type} [TopologicalSpace X]
    [PreconnectedSpace X] {g : X → Y} (hg : ¬ ∃ c, g = fun _ => c) :
    ComponentwiseNonconstant univ g := by
  intro x _ h
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] at h
  exact hg ⟨g x, funext fun y => h (mem_univ y)⟩

private theorem julia_in_limit_image {d : ℕ} {f : Rat d} (hd : 2 ≤ d) {g : ℂ → S}
    (hg : Holomorphic (M := .plane) (N := .sphere) univ g)
    (hg0 : DiskSpec.planeSphericalDeriv g 0 = 1) :
    (range g ∩ juliaSet f).Nonempty := by
  classical
  by_contra h
  have H : ∀ w : ℂ, g w ∉ juliaSet f := fun w hw => h ⟨g w, mem_range_self w, hw⟩
  have hJ := juliaSet_infinite f hd
  obtain ⟨a, ha⟩ := hJ.nonempty
  obtain ⟨b, hb, hba⟩ := hJ.exists_notMem_finite (finite_singleton a)
  obtain ⟨c, hc, hcab⟩ := hJ.exists_notMem_finite ((finite_singleton b).insert a)
  have hab : a ≠ b := fun h => hba (mem_singleton_iff.mpr h.symm)
  have hac : a ≠ c := fun h => hcab (mem_insert_iff.mpr (Or.inl h.symm))
  have hbc : b ≠ c := fun h => hcab (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h.symm)))
  let T : MobiusTriple := ⟨(a, b, c), hab, hac, hbc⟩
  let ε := min (sphericalDist a b) (min (sphericalDist a c) (sphericalDist b c))
  have hε : 0 < ε :=
    lt_min (sphere_dist_pos hab) (lt_min (sphere_dist_pos hac) (sphere_dist_pos hbc))
  have hT : MobiusSpec.tripleSeparation ε T :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨B, hB⟩ := (separatedOmissions (M := .plane) ε isOpen_univ hε).2
    {0} isCompact_singleton (subset_univ _)
  let t : ℝ := max B 0 + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let G := fun w : ℂ => g (0 + (t : ℂ) * w)
  have hG : Holomorphic (M := .plane) (N := .sphere) univ G :=
    comp_holomorphic_univ (affine_holomorphic 0 (t : ℂ)) hg
  have hbound := hB G ⟨hG, T, hT, fun w _ =>
    ⟨fun h => H _ (show g (0 + (t : ℂ) * w) ∈ juliaSet f by change G w ∈ juliaSet f; rwa [show G w = a from h]),
     fun h => H _ (show g (0 + (t : ℂ) * w) ∈ juliaSet f by change G w ∈ juliaSet f; rwa [show G w = b from h]),
     fun h => H _ (show g (0 + (t : ℂ) * w) ∈ juliaSet f by change G w ∈ juliaSet f; rwa [show G w = c from h])⟩⟩
    0 (mem_singleton 0)
  change DiskSpec.planeSphericalDeriv G 0 ≤ B at hbound
  rw [affine_rescale_derivative hg 0 0 ht, mul_zero, add_zero, hg0, one_mul] at hbound
  exact (not_le_of_gt ((le_max_left B 0).trans_lt (lt_add_one _))) hbound

private theorem regular_backward_image {d : ℕ} (f : Rat d) (hd : 2 ≤ d) {a : S}
    (ha : a ∈ juliaSet f) {g : ℂ → S}
    (hg : Holomorphic (M := .plane) (N := .sphere) univ g)
    (hg0 : DiskSpec.planeSphericalDeriv g 0 = 1)
    (hgn : ¬ ∃ c, g = fun _ => c) :
    ∃ k : ℕ, ∃ w : ℂ, ratIterate f k (g w) = a ∧ degree (M := .plane) (N := .sphere) g w = 1 := by
  have hn := componentwiseNonconstant_univ hgn
  have hO : IsOpen (range g) := by
    rw [← image_univ]
    exact Germs.open_image hg hn isOpen_univ (subset_univ _)
  let E := g '' criticalPoints (M := .plane) (N := .sphere) univ g
  have hE : E.Countable := (Germs.discrete_critical hg hn).2.image g
  have hj := julia_in_limit_image (f := f) hd hg hg0
  have hunc := perfect_open_not_countable (juliaSet_perfect f hd) hO hj
  obtain ⟨b, hb, hbE⟩ : ((range g ∩ juliaSet f) \ E).Nonempty := by
    by_contra! hempty
    exact hunc (hE.mono (Set.sdiff_eq_empty.mp hempty))
  obtain ⟨v, hv⟩ := hb.1
  have hvreg : degree (M := .plane) (N := .sphere) g v = 1 := by
    have hpos := (coordinate_order hg hn (mem_univ v)
      (Germs.chart_valid .plane v) (Germs.chart_valid .sphere (g v))).2
    have hnot : ¬ 1 < degree (M := .plane) (N := .sphere) g v :=
      fun h => hbE ⟨v, ⟨mem_univ _, h⟩, hv⟩
    omega
  let c := chosenChart .sphere (g v)
  let D := coordinateDomain (M := .plane) (N := .sphere) () c univ g
  let G := coordinateMap (M := .plane) (N := .sphere) () c g
  have hD := coordinate_holomorphic hg () c
  have hvD : v ∈ D := ⟨trivial, mem_univ _, Germs.chart_valid .sphere (g v)⟩
  have hder (w : ℂ) (hw : w ∈ D) :
      (1 < degree (M := .plane) (N := .sphere) g w) ↔ deriv G w = 0 := by
    have h := (Germs.derivative_order (M := .plane) () c hg hn (mem_univ w) trivial hw.2.2).2
    exact ⟨fun hl => h.mp ⟨mem_univ _, hl⟩, fun hr => (h.mpr hr).2⟩
  have hvDer : deriv G v ≠ 0 := fun h => by
    have hlt := (hder v hvD).mpr h
    omega
  have hdiff : DifferentiableOn ℂ G D := fun w hw => (hD.2 w hw).differentiableWithinAt
  have hcont : ContinuousAt (deriv G) v :=
    (hdiff.analyticOnNhd hD.1 v hvD).deriv.continuousAt
  have hN : D ∩ {w | deriv G w ≠ 0} ∈ 𝓝 v :=
    inter_mem (hD.1.mem_nhds hvD)
      (hcont (isOpen_compl_singleton.mem_nhds hvDer))
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_ball.mem_iff.mp hN
  let O := Metric.ball v r
  have hvO : v ∈ O := Metric.mem_ball_self hr
  have hOreg (w : ℂ) (hw : w ∈ O) : degree (M := .plane) (N := .sphere) g w = 1 := by
    have hs := hrD hw
    have hpos := (coordinate_order hg hn (mem_univ w) (c := ())
      (d := c) trivial hs.1.2.2).2
    have hnot := (hder w hs.1).not.mpr hs.2
    omega
  obtain ⟨b', hb', ⟨k, hk⟩⟩ : (g '' O ∩ backwardOrbit f a).Nonempty := by
    apply mem_closure_iff.mp ?_ (g '' O) (Germs.open_image hg hn Metric.isOpen_ball (subset_univ _))
      ⟨v, hvO, hv⟩
    change b ∈ closure (DynSpec.backwardOrbit f a)
    rw [julia_backwardOrbit_closure f hd ha]
    exact hb.2
  obtain ⟨w, hw, rfl⟩ := hb'
  exact ⟨k, w, hk, hOreg w hw⟩

private theorem iterate_componentwiseNonconstant {d : ℕ} (f : Rat d) (k : ℕ) :
    ComponentwiseNonconstant univ (ratIterate f k) := by
  obtain ⟨R, hR⟩ := rat_iterate f k
  apply componentwiseNonconstant_univ
  change R.val = ratIterate f k at hR
  rw [← hR]
  exact rat_nonconstant R

private theorem regular_iterate_at {d : ℕ} (f : Rat d) {a : S}
    (ha : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ n, ratIterate f n c ≠ a)
    (k : ℕ) (x : S) (hx : ratIterate f k x = a) :
    degree (M := .sphere) (N := .sphere) (ratIterate f k) x = 1 := by
  induction k generalizing x with
  | zero =>
    change degree (M := .sphere) (N := .sphere) id x = 1
    exact coordinate_degree_id (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere x)
  | succ k ih =>
    rw [iterate_add] at hx ⊢
    have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
    have hfx : degree (M := .sphere) (N := .sphere) f.val x = 1 := by
      have hp := (coordinate_order hf (iterate_componentwiseNonconstant f 1)
        (mem_univ x) (Germs.chart_valid .sphere x) (Germs.chart_valid .sphere (f.val x))).2
      have hc : ¬ 1 < degree (M := .sphere) (N := .sphere) f.val x := by
        intro h
        exact ha x ⟨mem_univ _, h⟩ (k+1) (by rwa [iterate_add])
      omega
    change degree (M := .sphere) (N := .sphere) (ratIterate f k ∘ f.val) x = 1
    rw [Germs.degree_comp hf (iterate_holomorphic f k)
      (mapsTo_univ _ _) (iterate_componentwiseNonconstant f 1)
      (iterate_componentwiseNonconstant f k) (mem_univ x), hfx, ih (f.val x) hx, one_mul]

private theorem postcompose_spherical_convergence {F : ℕ → ℂ → S} {g : ℂ → S}
    (h : HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => univ) F univ g)
    {Q : S → S} (hQ : Holomorphic (M := .sphere) (N := .sphere) univ Q) :
    HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => univ) (fun n => Q ∘ F n) univ (Q ∘ g) := by
  letI : MetricSpace S := sphericalSpace
  have hc : Continuous Q := continuous_iff_continuousAt.mpr fun x =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ Q).mp hQ).2 x (mem_univ x) |>.1
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc)
  refine ⟨isOpen_univ, h.2.1.mono (fun _ hF => comp_holomorphic_univ hF hQ),
    fun K _ _ => Eventually.of_forall (fun _ => subset_univ K), ?_⟩
  intro K hK hKU ε hε
  obtain ⟨δ, hδ, huδ⟩ := hu ε hε
  filter_upwards [h.2.2.2 K hK hKU δ hδ] with n hn w hw
  change sphericalDist (Q (F n w)) (Q (g w)) < ε
  rw [← sphericalSpace_dist]
  apply huδ
  rw [sphericalSpace_dist]
  exact hn w hw

open D12Complex.Mobius (mobiusMap Regular mobiusMap_one)

private theorem finite_source (z : ℂ) :
    sphereFinite z ∈ (chart (M := .sphere) .finite).source :=
  OnePoint.coe_ne_infty z

private theorem affine_eventually_close {z : ℕ → ℂ} {t : ℕ → ℝ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 0))
    (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ K, dist (z n + (t n : ℂ) * w) a < ε := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hR' : ∀ w ∈ K, ‖w‖ ≤ max R 0 + 1 := fun w hw =>
    (hR w hw).trans ((le_max_left R 0).trans (le_add_of_nonneg_right zero_le_one))
  have hRp : 0 < max R 0 + 1 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hz) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp ht) (ε / 2 / (max R 0 + 1)) (div_pos (half_pos hε) hRp)] with n hn hm w hw
  rw [Real.dist_eq, sub_zero] at hm
  calc
    dist (z n + (t n : ℂ) * w) a ≤ dist (z n) a + ‖(t n : ℂ) * w‖ := by
      simpa [dist_eq_norm, add_sub_right_comm] using
        (norm_add_le (z n - a) ((t n : ℂ) * w))
    _ < ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hh := (lt_div_iff₀ hRp).mp hm
      have hh' := mul_le_mul_of_nonneg_left (hR' w hw) (abs_nonneg (t n))
      linarith

private theorem moving_affine_intersection
    {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {D : ℕ → Set ℂ} {V : Set ℂ}
    {z : ℕ → ℂ} {t : ℕ → ℝ} {a w : ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) atTop D F V G)
    (hz : Tendsto z atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 0))
    (hw : w ∈ V) (hGa : G w = a) (hG' : deriv G w ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ n v, v ∈ D n ∧ F n v = z n + (t n : ℂ) * v ∧
      dist (z n + (t n : ℂ) * v) a < ε ∧ t n < ‖deriv (F n) v‖ := by
  let A := fun n (v : ℂ) => z n + (t n : ℂ) * v
  let L := fun v => G v - a
  let Ls := fun n v => F n v - A n v
  have hL : D12Complex.HolomorphicOn V L := by
    have hG := holomorphicLimit h
    exact ⟨hG.1, fun x hx => (hG.2 x hx).sub (differentiableAt_const a)⟩
  have hLs : ∀ᶠ n in atTop, D12Complex.HolomorphicOn (D n) (Ls n) :=
    h.2.1.mono fun n hn => ⟨hn.1, fun x hx =>
      (hn.2 x hx).sub ((affine_holomorphic (z n) (t n : ℂ)).2 x (mem_univ x))⟩
  have hLconv : LimitSpec.TendstoLocallyUniformlyOn atTop dist D Ls V L := by
    refine ⟨h.2.2.1, ?_⟩
    intro K hK hKV δ hδ
    filter_upwards [h.2.2.2 K hK hKV (δ/2) (half_pos hδ),
      affine_eventually_close hz ht K hK (δ/2) (half_pos hδ)] with n hn hm v hv
    have h1 := hn v hv
    have h2 := hm v hv
    change dist (F n v) (G v) < δ/2 at h1
    change dist (Ls n v) (L v) < δ
    rw [dist_eq_norm] at h1 h2 ⊢
    change ‖(F n v - A n v) - (G v - a)‖ < δ
    rw [sub_sub_sub_comm]
    have h3 := norm_sub_le (F n v - G v) (A n v - a)
    linarith
  have hdiff : DifferentiableOn ℂ G V := fun x hx =>
    ((holomorphicLimit h).2 x hx).differentiableWithinAt
  have hGA := hdiff.analyticOnNhd h.1 w hw
  have hLA : AnalyticAt ℂ L w := hGA.sub analyticAt_const
  have hLw : L w = 0 := sub_eq_zero.mpr hGa
  have hpunct := hLA.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro he
    have he' : L =ᶠ[𝓝 w] (fun _ => 0) := he
    have hl := he'.deriv_eq
    have hd := (hGA.differentiableAt.hasDerivAt.sub_const a).deriv
    exact hG' (hd.symm.trans (hl.trans (deriv_const _ _))))
  have hpunct' : ∀ᶠ v in 𝓝 w, v ∈ ({w}ᶜ : Set ℂ) → L v ≠ 0 :=
    eventually_nhdsWithin_iff.mp hpunct
  let η := ‖deriv G w‖ / 3
  have hη : 0 < η := div_pos (norm_pos_iff.mpr hG') (by norm_num)
  have hnbr := inter_mem (h.1.mem_nhds hw) (inter_mem hpunct'
    (hGA.deriv.continuousAt (Metric.ball_mem_nhds (deriv G w) hη)))
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnbr
  let K := Metric.closedBall w r
  have hKV : K ⊆ V := fun v hv => (hrsub hv).1
  obtain ⟨s, hs, hhit⟩ := hits_ball hLs hL hLconv hr hKV (fun v hv => by
    rw [hLw]
    exact (hrsub (Metric.sphere_subset_closedBall hv)).2.1 (by
      intro he
      have hvw : v = w := he
      subst v
      exact hr.ne' (by simpa [Metric.mem_sphere] using (Metric.mem_sphere.mp hv).symm)))
  have hdom (W : Set ℂ) (q : ℂ → ℂ) :
      coordinateDomain (M := .plane) (N := .plane) () () W q = W := by
    ext x
    change (True ∧ x ∈ W ∧ True) ↔ x ∈ W
    simp
  have hD : LimitSpec.TendstoLocallyUniformlyOn atTop dist D
      (fun i => deriv (F i)) V (deriv G) := by
    have hmap (q : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () q = q := rfl
    simpa only [hdom, hmap, iteratedDeriv_one] using coordinateDerivativeConvergence h () () 1
  have hev : ∀ᶠ n in atTop, ∃ v, v ∈ D n ∧ F n v = A n v ∧
      dist (A n v) a < ε ∧ t n < ‖deriv (F n) v‖ := by
    filter_upwards [hhit, hD.2 K (isCompact_closedBall w r) hKV η hη,
      affine_eventually_close hz ht K (isCompact_closedBall w r) ε hε,
      (tendsto_order.mp ht).2 η hη] with n hn hd hclose ht'
    obtain ⟨v, hv, hLv⟩ := hn.2 (Metric.mem_ball_self (x := L w) hs)
    have hvK : v ∈ K := Metric.ball_subset_closedBall hv
    have hnear : dist (deriv G v) (deriv G w) < η := (hrsub hvK).2.2
    have hnear' : dist (deriv (F n) v) (deriv G v) < η := hd v hvK
    have htri := dist_triangle (deriv G w) (deriv G v) (deriv (F n) v)
    rw [dist_comm (deriv G w) (deriv G v), dist_comm (deriv G v) (deriv (F n) v)] at htri
    refine ⟨v, hn.1 hvK, sub_eq_zero.mp (hLv.trans hLw), hclose v hvK, ?_⟩
    have hdist : dist (deriv G w) (deriv (F n) v) < 2 * η := by linarith
    have hnorm' : ‖deriv G w‖ ≤ dist (deriv G w) (deriv (F n) v) + ‖deriv (F n) v‖ := by
      rw [dist_eq_norm]
      convert norm_add_le (deriv G w - deriv (F n) v) (deriv (F n) v) using 1
      rw [sub_add_cancel]
    dsimp [η] at *
    linarith
  obtain ⟨n, v, hv⟩ := hev.exists
  exact ⟨n, v, hv⟩

private theorem cycleOf_repelling_of_return {d : ℕ} (f : Rat d) {x : S} {n : ℕ}
    (hn : 0 < n) (hfix : ratIterate f n x = x)
    (hrep : 1 < ‖returnMultiplier f x n‖) :
    ∃ C : Cycle f, x ∈ C.val ∧ IsRepellingCycle C := by
  have hper : IsPeriodicPt f.val n x := hfix
  let p := minimalPeriod f.val x
  have hp : 0 < p := hper.minimalPeriod_pos hn
  have hpfix : ratIterate f p x = x := isPeriodicPt_minimalPeriod _ _
  have hexact : HasExactPeriod f x p := ⟨hp, hpfix, fun m hm hmp h =>
    (not_le_of_gt hmp) ((show IsPeriodicPt f.val m x from h).minimalPeriod_le hm)⟩
  let C := cycleOf f x ⟨p, hexact⟩
  have hx : x ∈ C.val := ⟨0, rfl⟩
  refine ⟨C, hx, ?_⟩
  obtain ⟨k, rfl⟩ := (isPeriodicPt_iff_minimalPeriod_dvd.mp hper : p ∣ n)
  change 1 < ‖CyclesSpec.cycleMultiplier C‖
  rw [← multiplier_cycle C hx hexact]
  change 1 < ‖CyclesSpec.returnMultiplier f x (p*k)‖ at hrep
  rw [multiplier_power f x p k hpfix, norm_pow] at hrep
  by_contra! h
  exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) h)) hrep

private theorem repelling_cycle_in_open {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {U : Set S} (hU : IsOpen U) (hUJ : (U ∩ juliaSet f).Nonempty) :
    ∃ C : Cycle f, IsRepellingCycle C ∧ (U ∩ C.val).Nonempty := by
  classical
  let B : Set S := {x | ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val,
    ∃ m n : ℕ, ratIterate f m x = ratIterate f n c} ∪ {sphereInfty}
  have hB : B.Countable := (critical_grand_orbit_countable f hd).union (countable_singleton _)
  have hne : ((U ∩ juliaSet f) \ B).Nonempty := by
    by_contra! h
    exact perfect_open_not_countable (juliaSet_perfect f hd) hU hUJ
      (hB.mono (sdiff_eq_empty.mp h))
  obtain ⟨A, ⟨hAU, hAJ⟩, hAB⟩ := hne
  have hpost : ∀ c ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ n, ratIterate f n c ≠ A := by
    intro c hc n h
    exact hAB (Or.inl ⟨c, hc, 0, n, h.symm⟩)
  have hAn : A ≠ sphereInfty := fun h => hAB (Or.inr (mem_singleton_iff.mpr h))
  obtain ⟨a, rfl⟩ : ∃ a : ℂ, sphereFinite a = A := by
    induction A using OnePoint.rec with
    | infty => exact (hAn rfl).elim
    | coe a => exact ⟨a, rfl⟩
  let r := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hM : Regular 1 := by simp [Regular]
  have hAJ' : mobiusMap 1 (DiskSpec.sphereFinite a) ∈ DynSpec.juliaSet f := by
    rw [mobiusMap_one]
    exact hAJ
  obtain ⟨k, z, t, σ, g, hmax, _, hz, ht, _, _, hσ, hconv, hg, hg0, hgn⟩ :=
    juliaRescaling f hd 1 hM a hAJ' r hr hr0
  let F : ℕ → ℂ → S := fun n w =>
    ratIterate f (k (σ n)) (sphereFinite (z (σ n) + (t (σ n) : ℂ) * w))
  have hF : HolomorphicConvergence (M := .plane) (N := .sphere) atTop
      (fun _ => univ) F univ g := by
    change HolomorphicConvergence (M := .plane) (N := .sphere) atTop (fun _ => univ)
      (fun n w => RatdefsSpec.ratIterate f (k (σ n))
        (DiskSpec.sphereFinite (z (σ n) + (t (σ n) : ℂ) * w))) univ g
    simpa only [mobiusMap_one, Function.comp_def, id_eq] using hconv
  obtain ⟨l, w, hw, hwreg⟩ := regular_backward_image f hd hAJ hg hg0 hgn
  let Q := ratIterate f l
  let c : Model.Chart .sphere := chosenChart .sphere (g w)
  let e : Model.Chart .sphere := .finite
  have hQ := iterate_holomorphic f l
  have hQc : Q (g w) ∈ (chart e).source := by
    rw [show Q (g w) = sphereFinite a from hw]
    exact finite_source a
  have hwc := Germs.chart_valid .sphere (g w)
  have hG' : deriv (coordinateMap (M := .plane) (N := .sphere) () e (Q ∘ g)) w ≠ 0 := by
    have hgAt := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) univ g).mp hg).2 w (mem_univ w)
    have hQAt := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ Q).mp hQ).2 (g w) (mem_univ _)
    have hgD : deriv (coordinateMap (M := .plane) (N := .sphere) () c g) w ≠ 0 := by
      intro he
      have hc := (Germs.derivative_order (M := .plane) (N := .sphere) () c hg
        (componentwiseNonconstant_univ hgn)
        (mem_univ w) trivial hwc).2.mpr he
      exact (Nat.lt_irrefl 1) (hwreg ▸ hc.2)
    have hQD : deriv (coordinateMap c e Q) (chart c (g w)) ≠ 0 := by
      intro he
      have hc := (Germs.derivative_order c e hQ (iterate_componentwiseNonconstant f l)
        (mem_univ (g w)) hwc hQc).2.mpr he
      have hdeg := regular_iterate_at f hpost l (g w) hw
      exact (Nat.lt_irrefl 1) (hdeg ▸ hc.2)
    have hmul := coordinate_deriv_comp (c := ()) (d := c) (e := e)
      hgAt.1 trivial hwc (hgAt.2 () c trivial hwc) (hQAt.2 c e hwc hQc)
    change deriv (coordinateMap (M := .plane) (N := .sphere) () e (Q ∘ g)) w = _ at hmul
    rw [hmul]
    exact mul_ne_zero hQD hgD
  have hcoords := holomorphicConvergence_in_charts (postcompose_spherical_convergence hF hQ) () e
  have hwD : w ∈ coordinateDomain (M := .plane) (N := .sphere) () e univ (Q ∘ g) :=
    ⟨trivial, mem_univ _, hQc⟩
  have hwa : coordinateMap (M := .plane) (N := .sphere) () e (Q ∘ g) w = a := by
    change chart e (Q (g w)) = a
    rw [show Q (g w) = sphereFinite a from hw]
    rfl
  have hfiniteCont : Continuous (sphereFinite : ℂ → S) := OnePoint.continuous_coe
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hfiniteCont.continuousAt (hU.mem_nhds hAU))
  obtain ⟨n, v, hv, hvfix, hvU, hvder⟩ :=
    moving_affine_intersection hcoords (hz.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop)
      hwD hwa hG' ε hε
  let b := z (σ n) + (t (σ n) : ℂ) * v
  let p := l + k (σ n)
  let T : ℂ → ℂ := coordinateMap (M := .sphere) (N := .sphere) e e (ratIterate f p)
  have hTs : ratIterate f p (sphereFinite b) ∈ (chart e).source := by
    rw [show p = l + k (σ n) from rfl, iterate_add]
    exact hv.2.2
  have hfix : ratIterate f p (sphereFinite b) = sphereFinite b := by
    apply (chart e).injOn hTs (finite_source b)
    rw [show p = l + k (σ n) from rfl, iterate_add]
    exact hvfix
  have hdiff : DifferentiableAt ℂ T b := by
    have h := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ
      (ratIterate f p)).mp (iterate_holomorphic f p)).2 (sphereFinite b) (mem_univ _)
    exact (h.2 e e (finite_source b) hTs).differentiableAt
  have hchain : HasDerivAt (coordinateMap (M := .plane) (N := .sphere) () e (Q ∘ F n))
      (deriv T b * (t (σ n) : ℂ)) v := by
    have hAff : HasDerivAt (fun w : ℂ => z (σ n) + (t (σ n) : ℂ) * w)
        (t (σ n) : ℂ) v := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id v).const_mul (t (σ n) : ℂ)).const_add (z (σ n)))
    have hcomp := hdiff.hasDerivAt.comp v hAff
    convert hcomp using 1
    funext w
    change chart e (Q (F n w)) = chart e (ratIterate f p (sphereFinite _))
    rw [show p = l + k (σ n) from rfl, iterate_add]
    rfl
  have htn : 0 < t (σ n) := (hmax (σ n)).2.2.1
  rw [hchain.deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htn] at hvder
  have hrep : 1 < ‖returnMultiplier f (sphereFinite b) p‖ := by
    have hcanon : degreeCoordinate (sphereFinite b) = .finite := by
      change DegreeDefsSpec.degreeCoordinate (sphereFinite b) = .finite
      simp [DegreeDefsSpec.degreeCoordinate, show sphereFinite b ≠ DiskSpec.sphereInfty from
        OnePoint.coe_ne_infty b]
    change 1 < ‖returnMultiplierIn
      (D12Complex.sphereCoordinate (degreeCoordinate (sphereFinite b))) f (sphereFinite b) p‖
    rw [hcanon]
    change 1 < ‖deriv T b‖
    by_contra! h
    have hle := mul_le_mul_of_nonneg_right h htn.le
    rw [one_mul] at hle
    exact (not_lt_of_ge hle) hvder
  have hp : 0 < p := by
    by_contra! hp
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
    have he := multiplier_power f (sphereFinite b) 0 0 rfl
    change CyclesSpec.returnMultiplier f (sphereFinite b) (0*0) =
      CyclesSpec.returnMultiplier f (sphereFinite b) 0 ^ 0 at he
    change 1 < ‖CyclesSpec.returnMultiplier f (sphereFinite b) p‖ at hrep
    rw [hp0] at hrep
    simp only [Nat.zero_mul, pow_zero] at he
    simp [he] at hrep
  obtain ⟨C, hbC, hrepC⟩ := cycleOf_repelling_of_return f hp hfix hrep
  exact ⟨C, hrepC, sphereFinite b, hεU hvU, hbC⟩

private theorem cycle_eq_forwardOrbit {d : ℕ} {f : Rat d} {C : Cycle f}
    {x : S} (hx : x ∈ C.val) : C.val = forwardOrbit f x := by
  obtain ⟨a, p, hp, hC⟩ := C.property
  have hx' := hx
  rw [hC] at hx'
  obtain ⟨n, rfl⟩ := hx'
  apply Subset.antisymm
  · have hle : n ≤ p * n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ p from hp.1)
    have ha : a ∈ forwardOrbit f (ratIterate f n a) := by
      refine ⟨p*n-n, ?_⟩
      change ratIterate f (p*n-n) (ratIterate f n a) = a
      calc
        ratIterate f (p*n-n) (ratIterate f n a) =
            ratIterate f ((p*n-n)+n) a := (congrFun (iterate_add f _ _) a).symm
        _ = a := by rw [Nat.sub_add_cancel hle, iterate_mul_fixed f a p hp.2.1]
    rw [hC]
    obtain ⟨m, hm⟩ := ha
    rintro y ⟨k, rfl⟩
    change ratIterate f m (ratIterate f n a) = a at hm
    exact ⟨k+m, by change ratIterate f (k+m) (ratIterate f n a) = ratIterate f k a
                   rw [iterate_add, comp_apply, hm]⟩
  · rintro y ⟨k, rfl⟩
    exact orbit_step hC hx k

private theorem cycles_hitting_orbit_finite {d : ℕ} (f : Rat d) (x : S) :
    {C : Cycle f | ¬ Disjoint C.val (forwardOrbit f x)}.Finite := by
  apply Set.Subsingleton.finite
  intro B hB C hC
  obtain ⟨b, hb, m, rfl⟩ := Set.not_disjoint_iff.mp hB
  obtain ⟨c, hc, n, rfl⟩ := Set.not_disjoint_iff.mp hC
  have later {B : Cycle f} {m n : ℕ} (hmn : m ≤ n)
      (hb : ratIterate f m x ∈ B.val) : ratIterate f n x ∈ B.val := by
    have h := orbit_step B.property.choose_spec.choose_spec.2 hb (n-m)
    rwa [← comp_apply (f := ratIterate f (n-m)), ← iterate_add, Nat.sub_add_cancel hmn] at h
  apply Subtype.ext
  rcases le_total m n with h | h
  · exact (cycle_eq_forwardOrbit (later h hb)).trans (cycle_eq_forwardOrbit hc).symm
  · exact (cycle_eq_forwardOrbit hb).trans (cycle_eq_forwardOrbit (later h hc)).symm

private theorem infinite_cycles_of_local_existence {d : ℕ} (f : Rat d)
    (hex : ∀ {U : Set S}, IsOpen U → (U ∩ juliaSet f).Nonempty →
      ∃ C : Cycle f, IsRepellingCycle C ∧ (U ∩ C.val).Nonempty)
    (hJ : Perfect (juliaSet f)) {U : Set S} (hU : IsOpen U) (hUJ : (U ∩ juliaSet f).Nonempty) (P : Finset S) :
    Set.Infinite {C : Cycle f | IsRepellingCycle C ∧ (U ∩ C.val).Nonempty ∧
      ∀ x ∈ P, Disjoint C.val (forwardOrbit f x)} := by
  classical
  intro hgood
  let B : Set (Cycle f) := ⋃ x ∈ (P : Set S), {C | ¬ Disjoint C.val (forwardOrbit f x)}
  have hB : B.Finite := P.finite_toSet.biUnion fun x _ => cycles_hitting_orbit_finite f x
  let A := {C : Cycle f | IsRepellingCycle C ∧ (U ∩ C.val).Nonempty ∧
      ∀ x ∈ P, Disjoint C.val (forwardOrbit f x)} ∪ B
  have hA : A.Finite := hgood.union hB
  let E : Set S := ⋃ C ∈ A, C.val
  have hE : E.Finite := hA.biUnion fun C _ => cycle_is_finite C
  have hsub : ∀ C ∈ A, C.val ⊆ E := fun C hC => subset_biUnion_of_mem hC
  -- The caller supplies local existence in every neighborhood of the Julia set.
  suffices hne : ((U \ E) ∩ juliaSet f).Nonempty by
    obtain ⟨C, hr, y, hyU, hyC⟩ := hex (hU.sdiff hE.isClosed) hne
    have hCA : C ∈ A := by
      by_cases h : ∀ x ∈ P, Disjoint C.val (forwardOrbit f x)
      · exact Or.inl ⟨hr, ⟨y, hyU.1, hyC⟩, h⟩
      · push Not at h
        obtain ⟨x, hx, hdx⟩ := h
        exact Or.inr (mem_iUnion₂.mpr ⟨x, hx, hdx⟩)
    exact hyU.2 (hsub C hCA hyC)
  by_contra h
  apply perfect_open_not_countable hJ hU hUJ
  apply hE.countable.mono
  intro y hy
  by_contra hyE
  exact h ⟨y, ⟨hy.1, hyE⟩, hy.2⟩

theorem repellingCycles_infinite : BaseRepellingSpec.repellingCycles_infinite_type := by
  intro d f hd U hU hUJ P
  exact infinite_cycles_of_local_existence f (repelling_cycle_in_open f hd)
    (juliaSet_perfect f hd) hU hUJ P

end YeChenII
