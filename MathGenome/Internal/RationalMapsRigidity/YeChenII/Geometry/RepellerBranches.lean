import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.RepellerBranches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Set Filter D12Complex
open scoped Topology

set_option linter.style.haveILetI false

namespace YeChenII

open GermSpec (Model chart chosenChart Holomorphic coordinateMap degree criticalPoints)
open private sphericalSpace from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private homeChart homeChart_equiv chart_open chart_continuous chart_inverse_continuous
  chart_target_open analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private iterate_holo iterate_cont iterate_add exact_period_iterate iterate_mul_fixed
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private iterate_componentwiseNonconstant regular_iterate_at
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling

-- Global criticality is closed, since in each pair of charts it is the vanishing of a derivative.
private theorem criticalSet_finite {d : ℕ} (f : Rat d) :
    (DegreeDefsSpec.criticalSet univ f.val).Finite := by
  let C := criticalPoints (M := .sphere) (N := .sphere) univ f.val
  change C.Finite
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hnc : GermSpec.ComponentwiseNonconstant univ f.val :=
    iterate_componentwiseNonconstant f 1
  have hdisc := (Germs.discrete_critical hf hnc).1
  have hcl : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    let c := chosenChart .sphere x
    let e := chosenChart .sphere (f.val x)
    have hc : x ∈ (chart c).source := Germs.chart_valid .sphere x
    have he : f.val x ∈ (chart e).source := Germs.chart_valid .sphere (f.val x)
    have hAt := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp hf).2 x (mem_univ _)
    have ha := analytic_germ.mp (hAt.2 c e hc he)
    have hd : deriv (coordinateMap c e f.val) (chart c x) ≠ 0 :=
      mt (Germs.derivative_order c e hf hnc (mem_univ x) hc he).2.mpr hx
    have hn : ∀ᶠ y in 𝓝 (chart c x), deriv (coordinateMap c e f.val) y ≠ 0 :=
      ha.deriv.continuousAt.eventually_ne hd
    filter_upwards [(chart_open c).mem_nhds hc, hAt.1 ((chart_open e).mem_nhds he),
      chart_continuous c hc hn] with y hy hy' hny
    exact mt (Germs.derivative_order c e hf hnc (mem_univ y) hy hy').2.mp hny
  exact hcl.isCompact.finite hdisc

private theorem selectOrbitLimits {d : ℕ} (f : Rat d) (A : Set S) (hA : A.Finite) :
    ∃ L : S → S, (L '' A).Finite ∧
      ∀ x ∈ A, ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => ratIterate f (n i) x) atTop (𝓝 (L x)) := by
  letI := sphericalSpace
  have h (x : S) := CompactSpace.tendsto_subseq (fun n => ratIterate f n x)
  choose L n hn hL using h
  exact ⟨L, hA.image L, fun x _ => ⟨n x, hn x, hL x⟩⟩

private theorem iterate_mapsTo {d : ℕ} {f : Rat d} {K : Set S}
    (hf : MapsTo f.val K K) (n : ℕ) : MapsTo (ratIterate f n) K K :=
  hf.iterate n

private theorem selectRepellingReturn {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {K E' : Set S} (hK : IsCompact K) (hproper : K ⊂ juliaSet f)
    (hforw : MapsTo f.val K K) (hE' : E'.Finite) :
    ∃ a ∈ juliaSet f, ∃ k : ℕ, HasExactPeriod f a k ∧
      1 < ‖returnMultiplier f a k‖ ∧
      (∀ j, ratIterate f j a ∉ K ∪ E') ∧
      (∀ x ∈ DegreeDefsSpec.criticalSet univ f.val, ∀ j, ratIterate f j x ≠ a) ∧
      ∀ x ∈ E', ∀ j, ratIterate f j x ≠ a := by
  classical
  have hne : (Kᶜ ∩ juliaSet f).Nonempty := by
    obtain ⟨a, ha, haK⟩ := Set.exists_of_ssubset hproper
    exact ⟨a, haK, ha⟩
  let P := (hE'.union (criticalSet_finite f)).toFinset
  obtain ⟨C, hC⟩ :=
    (repellingCycles_infinite f hd hK.isClosed.isOpen_compl hne P).nonempty
  obtain ⟨hrep, ⟨a, haK, haC⟩, havoid⟩ := hC
  let b := C.property.choose
  let p := C.property.choose_spec.choose
  obtain ⟨hp, hCb⟩ := C.property.choose_spec.choose_spec
  change C.val = forwardOrbit f b at hCb
  change HasExactPeriod f b p at hp
  have haC' : a ∈ forwardOrbit f b := by rw [← hCb]; exact haC
  obtain ⟨i, hai⟩ := haC'
  have ha : HasExactPeriod f a p := hai ▸ exact_period_iterate hp i
  have hmul : 1 < ‖returnMultiplier f a p‖ := by
    change 1 < ‖CyclesSpec.returnMultiplier f a p‖
    rw [multiplier_cycle C haC ha]
    exact hrep
  have hCycle (j : ℕ) : ratIterate f j a ∈ C.val := by
    rw [hCb]
    refine ⟨j + i, ?_⟩
    change ratIterate f (j + i) b = ratIterate f j a
    change ratIterate f i b = a at hai
    rw [iterate_add, Function.comp_apply, hai]
  have avoid (x : S) (hx : x ∈ P) (j : ℕ) {z : S} (hz : z ∈ C.val) :
      ratIterate f j x ≠ z := by
    intro heq
    exact Set.disjoint_left.mp (havoid x hx) hz ⟨j, heq⟩
  refine ⟨a, repellingPoint_mem_juliaSet f hd ha hmul, p, ha, hmul, ?_, ?_, ?_⟩
  · intro j hj
    rcases hj with hj | hj
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j ha.1)
      have hret := iterate_mul_fixed f a p ha.2.1 j
      apply haK
      rw [hq, Nat.add_comm, iterate_add, Function.comp_apply] at hret
      exact hret ▸ iterate_mapsTo hforw q hj
    · exact avoid (ratIterate f j a) (by simpa [P] using Or.inl hj) 0 (hCycle j) rfl
  · intro x hx j
    exact avoid x (by simpa [P] using Or.inr hx) j haC
  · intro x hx j
    exact avoid x (by simpa [P] using Or.inl hx) j haC

private theorem distinctBackwardReturn {d : ℕ} (f : Rat d) (hd : 2 ≤ d) {a : S}
    {k : ℕ} (hk : 0 < k) (ha : a ∈ juliaSet f)
    {U : Set S} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ y ∈ U, ∃ l : ℕ, y ≠ a ∧ 0 < l ∧ ratIterate f (k * l) y = a := by
  obtain ⟨T, hT⟩ := rat_iterate f k
  change T.val = ratIterate f k at hT
  have hdeg : 2 ≤ d ^ k := by
    simpa using hd.trans (Nat.le_self_pow hk.ne' d)
  have hj := juliaSet_iterate f hk T hT
  have hperfect := juliaSet_perfect f hd
  have hacc : AccPt a (𝓟 (juliaSet f)) := hperfect.2 a ha
  obtain ⟨w, hw, hwa⟩ := accPt_iff_nhds.mp hacc U (hU.mem_nhds haU)
  have hne : ((U \ {a}) ∩ juliaSet f).Nonempty := ⟨w, ⟨hw.1, hwa⟩, hw.2⟩
  change juliaSet T = juliaSet f at hj
  have hcl := julia_backwardOrbit_closure T hdeg (show a ∈ juliaSet T by rwa [hj])
  change closure (backwardOrbit T a) = juliaSet T at hcl
  rw [hj] at hcl
  obtain ⟨z, hzU, hzJ⟩ := hne
  have hz := mem_closure_iff.mp (hcl ▸ hzJ) _ (hU.sdiff isClosed_singleton) hzU
  obtain ⟨y, hy, l, hl⟩ := hz
  have hya : y ≠ a := hy.2
  have hl' : ratIterate f (k * l) y = a := by
    change (T.val^[l]) y = a at hl
    rw [hT] at hl
    change ((f.val^[k])^[l]) y = a at hl
    rwa [← Function.iterate_mul] at hl
  exact ⟨y, hy.1, l, hya, Nat.pos_of_ne_zero (fun h => hya (by subst l; exact hl')), hl'⟩


private abbrev sphereChart (c : SphereCoordinate) := chart (M := .sphere) c

private theorem inverseInChart {d : ℕ} (f : Rat d) (n : ℕ) {x : S}
    (c : SphereCoordinate) (hx : x ∈ (sphereChart c).source)
    (hy : ratIterate f n x ∈ (sphereChart c).source)
    (hreg : degree (M := .sphere) (N := .sphere) (ratIterate f n) x = 1) :
    ∃ g : ℂ → ℂ, g (sphereChart c (ratIterate f n x)) = sphereChart c x ∧
      ∀ᶠ z in 𝓝 (sphereChart c (ratIterate f n x)),
        AnalyticAt ℂ g z ∧ g z ∈ (sphereChart c).target ∧
        ratIterate f n ((sphereChart c).symm (g z)) = (sphereChart c).symm z := by
  let e := sphereChart c
  obtain ⟨W,V,G,hxW,hyV,_,_,hG,_,_,hleft,hright⟩ :=
    Germs.local_inverse (iterate_holo f n) (mem_univ x) hreg
  have hGx := hleft hxW
  let g := coordinateMap (M := .sphere) (N := .sphere) c c G
  have hGdata := (Germs.holomorphic_iff V G).mp hG
  have ht : e (ratIterate f n x) ∈ e.target := e.map_source hy
  have hsym := e.left_inv hy
  have hGnhds : ∀ᶠ z in 𝓝 (e (ratIterate f n x)), e.symm z ∈ V ∧ G (e.symm z) ∈ e.source := by
    have hcont := chart_inverse_continuous (M := .sphere) c ht
    refine hcont (U := V ∩ G ⁻¹' e.source) ?_
    rw [hsym]
    exact inter_mem (hGdata.1.mem_nhds hyV)
      ((hGdata.2 _ hyV).1 ((chart_open (M := .sphere) c).mem_nhds (hGx.symm ▸ hx)))
  refine ⟨g, ?_, ?_⟩
  · change e (G (e.symm (e (ratIterate f n x)))) = e x
    rw [hsym, hGx]
  · filter_upwards [hGnhds, (chart_target_open (M := .sphere) c).mem_nhds ht] with z hz hzt
    have hz' : e (e.symm z) = z := e.right_inv hzt
    refine ⟨?_, e.map_source hz.2, ?_⟩
    · have hg := analytic_germ.mp ((hGdata.2 _ hz.1).2 c c (e.map_target hzt) hz.2)
      rwa [hz'] at hg
    · change ratIterate f n (e.symm (e (G (e.symm z)))) = e.symm z
      rw [e.left_inv hz.2, hright hz.1]

private theorem inverseDerivative {d : ℕ} (f : Rat d) (k : ℕ) (a : S)
    (hreturn : ratIterate f k a = a) (c : SphereCoordinate)
    (hc : a ∈ (sphereChart c).source) (g : ℂ → ℂ)
    (hfix : g (sphereChart c a) = sphereChart c a)
    (h : ∀ᶠ z in 𝓝 (sphereChart c a),
      AnalyticAt ℂ g z ∧ g z ∈ (sphereChart c).target ∧
      ratIterate f k ((sphereChart c).symm (g z)) = (sphereChart c).symm z) :
    deriv (coordinateMap (M := .sphere) (N := .sphere) c c (ratIterate f k)) (sphereChart c a) *
      deriv g (sphereChart c a) = 1 := by
  let e := sphereChart c
  let T := coordinateMap (M := .sphere) (N := .sphere) c c (ratIterate f k)
  have hT : AnalyticAt ℂ T (e a) := analytic_germ.mp
    (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ _).mp (iterate_holo f k)).2 a (mem_univ _)
      |>.2 c c hc (hreturn.symm ▸ hc))
  have hEq : T ∘ g =ᶠ[𝓝 (e a)] id := by
    filter_upwards [h, (chart_target_open (M := .sphere) c).mem_nhds (e.map_source hc)] with z hz ht
    change e (ratIterate f k (e.symm (g z))) = z
    rw [hz.2.2, e.right_inv ht]
  have hg := h.self_of_nhds.1.differentiableAt.hasDerivAt
  have hT' : HasDerivAt T (deriv T (e a)) (g (e a)) := hfix.symm ▸ hT.differentiableAt.hasDerivAt
  have hcomp := hT'.comp (e a) hg
  simpa only [deriv_id] using (hcomp.congr_of_eventuallyEq hEq.symm).deriv.symm

private theorem iterateInverse {d : ℕ} (f : Rat d) (k : ℕ) {D : Set ℂ}
    {g : ℂ → ℂ} {ψ : ℂ → S} (hg : MapsTo g D D)
    (hi : EqOn (fun z => ratIterate f k (ψ (g z))) ψ D)
    (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    ratIterate f (k * n) (ψ ((g^[n]) z)) = ψ z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterate_add, Function.comp_apply, Function.iterate_succ_apply']
    exact (congrArg (ratIterate f (k * n)) (hi ((hg.iterate n) hz))).trans (ih hz)

private theorem inversePhase {d : ℕ} (f : Rat d) {k : ℕ} {D : Set ℂ}
    {g : ℂ → ℂ} {ψ : ℂ → S} {B : Set S} (hg : MapsTo g D D)
    (hi : EqOn (fun z => ratIterate f k (ψ (g z))) ψ D)
    (havoid : ∀ j < k, ∀ z ∈ D, ratIterate f j (ψ z) ∉ B)
    (m j : ℕ) (hj : j < k * m) {z : ℂ} (hz : z ∈ D) :
    ratIterate f j (ψ ((g^[m]) z)) ∉ B := by
  have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
  let t := j / k
  let s := j % k
  have hs : s < k := Nat.mod_lt _ hk
  have hj' : s + k * t = j := Nat.mod_add_div _ _
  have ht : t ≤ m := Nat.le_of_lt (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj))
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ht
  rw [← hj', hv, iterate_add, Function.comp_apply, Function.iterate_add_apply,
    iterateInverse f k hg hi t ((hg.iterate v) hz)]
  exact havoid s hs _ ((hg.iterate v) hz)

private theorem analyticIterateBound {g : ℂ → ℂ} {a : ℂ} {D : Set ℂ} {q : ℝ}
    (hg : MapsTo g D D)
    (hAnalytic : AnalyticOnNhd ℂ g D) (hbound : ∀ z ∈ D, ‖deriv g z‖ ≤ q)
    (hLip : ∀ z ∈ D, ‖g z - a‖ ≤ q * ‖z - a‖) (hq : 0 ≤ q)
    (n : ℕ) {z : ℂ} (hz : z ∈ D) :
    AnalyticAt ℂ (g^[n]) z ∧ ‖deriv (g^[n]) z‖ ≤ q ^ n ∧
      ‖(g^[n]) z - a‖ ≤ q ^ n * ‖z - a‖ := by
  induction n with
  | zero => simp [analyticAt_id]
  | succ n ih =>
    have hgn := (hg.iterate n) hz
    have hd := (hAnalytic _ hgn).differentiableAt.hasDerivAt.comp z
      ih.1.differentiableAt.hasDerivAt
    rw [Function.iterate_succ']
    refine ⟨(hAnalytic _ hgn).comp ih.1, ?_, ?_⟩
    · rw [hd.deriv, norm_mul, pow_succ']
      exact mul_le_mul (hbound _ hgn) ih.2.1 (norm_nonneg _) hq
    · rw [pow_succ', mul_assoc]
      exact (hLip _ hgn).trans (mul_le_mul_of_nonneg_left ih.2.2 hq)


private theorem phaseNeighborhood {d : ℕ} (f : Rat d) (n : ℕ) {B : Set S}
    (hB : IsClosed B) {x : S} (hx : ∀ j < n, ratIterate f j x ∉ B) :
    ∀ᶠ y in 𝓝 x, ∀ j < n, ratIterate f j y ∉ B := by
  apply (Set.finite_lt_nat n).eventually_all.mpr
  intro j hj
  exact (iterate_cont f j).continuousAt (hB.isOpen_compl.mem_nhds (hx j hj))

private theorem chooseReturnDisk {d : ℕ} (f : Rat d) (k : ℕ) (a : S)
    (ha : ratIterate f k a = a) (hrep : 1 < ‖returnMultiplier f a k‖)
    (hreg : degree (M := .sphere) (N := .sphere) (ratIterate f k) a = 1)
    {B : Set S} (hB : IsClosed B) (havoid : ∀ j < k, ratIterate f j a ∉ B) :
    let c := chosenChart .sphere a
    let e := sphereChart c
    let A := e a
    ∃ (R q : ℝ) (g : ℂ → ℂ), 0 < R ∧ 0 < q ∧ q < 1 ∧
      Metric.ball A R ⊆ e.target ∧ MapsTo g (Metric.ball A R) (Metric.ball A R) ∧
      EqOn (fun z => ratIterate f k (e.symm (g z))) e.symm (Metric.ball A R) ∧
      AnalyticOnNhd ℂ g (Metric.ball A R) ∧
      (∀ z ∈ Metric.ball A R, ‖deriv g z‖ ≤ q ∧ ‖g z - A‖ ≤ q * ‖z - A‖) ∧
      ∀ j < k, ∀ z ∈ Metric.ball A R, ratIterate f j (e.symm z) ∉ B := by
  dsimp only
  let c := chosenChart .sphere a
  let e := sphereChart c
  let A := e a
  have hc : a ∈ e.source := Germs.chart_valid .sphere a
  have ht : A ∈ e.target := e.map_source hc
  obtain ⟨g, hgfix, hglocal⟩ := inverseInChart f k c hc (ha.symm ▸ hc) hreg
  rw [ha] at hgfix hglocal
  have heq := inverseDerivative f k a ha c hc g hgfix hglocal
  have hnorm := congrArg (fun z : ℂ => ‖z‖) heq
  rw [norm_mul, norm_one] at hnorm
  change ‖returnMultiplier f a k‖ * ‖deriv g A‖ = 1 at hnorm
  have hlt : ‖deriv g A‖ < 1 := by nlinarith [norm_nonneg (deriv g A)]
  obtain ⟨q, hq, hq1⟩ := exists_between hlt
  have hq0 : 0 < q := (norm_nonneg _).trans_lt hq
  have hav : ∀ᶠ z in 𝓝 A, ∀ j < k, ratIterate f j (e.symm z) ∉ B := by
    have hcont := chart_inverse_continuous (M := .sphere) c ht
    exact hcont.eventually (show ∀ᶠ y in 𝓝 (e.symm A), _ by
      rw [e.left_inv hc]
      exact phaseNeighborhood f k hB havoid)
  have hder : ∀ᶠ z in 𝓝 A, ‖deriv g z‖ < q :=
    hglocal.self_of_nhds.1.deriv.continuousAt.norm (gt_mem_nhds hq)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    ((hglocal.and ((chart_target_open (M := .sphere) c).mem_nhds ht)).and (hder.and hav))
  have hdata (z : ℂ) (hz : z ∈ Metric.ball A R) := hball hz
  have hdif (z : ℂ) (hz : z ∈ Metric.ball A R) : ‖g z - A‖ ≤ q * ‖z - A‖ := by
    change g A = A at hgfix
    simpa only [hgfix] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hdata w hw).1.1.1.differentiableAt)
      (fun w hw => (hdata w hw).2.1.le) (convex_ball A R) (Metric.mem_ball_self hR) hz
  refine ⟨R, q, g, hR, hq0, hq1, fun z hz => (hdata z hz).1.2, ?_,
    fun z hz => (hdata z hz).1.1.2.2, fun z hz => (hdata z hz).1.1.1,
    fun z hz => ⟨(hdata z hz).2.1.le, hdif z hz⟩, fun j hj z hz => (hdata z hz).2.2 j hj⟩
  intro z hz
  have hdist := hdif z hz
  have hz' : ‖z - A‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  simpa only [Metric.mem_ball, dist_eq_norm] using
    hdist.trans_lt ((mul_lt_mul_of_pos_left hz' hq0).trans (by nlinarith))

theorem contractingInverseBranches : RepellerBranchesSpec.contractingInverseBranches_type := by
  classical
  intro d f hd K hK hproper hforw E
  obtain ⟨b, hb⟩ := juliaSet_nonempty f hd
  let C := DegreeDefsSpec.criticalSet univ f.val
  let labels := ((E : Set S) ∪ C ∪ {b})
  obtain ⟨L, hLfin, hL⟩ := selectOrbitLimits f labels
    ((E.finite_toSet.union (criticalSet_finite f)).union (finite_singleton b))
  let E' := L '' labels
  refine ⟨b, hb, L, E', rfl, hLfin, hL, ?_⟩
  obtain ⟨a, haJ, k, hk, hrep, haavoid, hcrit, hE'⟩ :=
    selectRepellingReturn f hd hK hproper hforw hLfin
  let B := K ∪ E'
  have hB : IsClosed B := hK.isClosed.union hLfin.isClosed
  let c := chosenChart .sphere a
  let e := sphereChart c
  let A := e a
  have haS : a ∈ e.source := Germs.chart_valid .sphere a
  have haT : A ∈ e.target := e.map_source haS
  obtain ⟨R, q, g, hR, hq, hq1, htarget, hg, hginv, hga, hgb, hgavoid⟩ :=
    chooseReturnDisk f k a hk.2.1 hrep (regular_iterate_at f hcrit k a hk.2.1)
      hB (fun j _ => haavoid j)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  let U := e.source ∩ e ⁻¹' Metric.ball A r
  have hU : IsOpen U := by
    dsimp only [U]
    rw [show e = (homeChart (M := .sphere) c).toPartialEquiv from (homeChart_equiv c).symm]
    exact (homeChart (M := .sphere) c).isOpen_inter_preimage Metric.isOpen_ball
  have haU : a ∈ U := ⟨haS, Metric.mem_ball_self hr⟩
  obtain ⟨y, hy, l, hya, hl, hly⟩ := distinctBackwardReturn f hd hk.1 haJ hU haU
  let Y := e y
  have hY : Y ∈ Metric.ball A r := hy.2
  have hYA : Y ≠ A := fun heq => hya (e.injOn hy.1 haS heq)
  have hsep : 0 < dist A Y := dist_pos.mpr hYA.symm
  let η := dist A Y / 3
  have hη : 0 < η := by dsimp [η]; positivity
  -- Every point of the finite return segment advances to the chosen repeller.
  have hyavoid : ∀ j < k*l, ratIterate f j y ∉ B := by
    intro j hj hjB
    have hre := hly
    conv at hre => lhs; rw [← Nat.sub_add_cancel hj.le, iterate_add, Function.comp_apply]
    rcases hjB with hjK | hjE
    · exact haavoid 0 (Or.inl (hre ▸ iterate_mapsTo hforw (k*l-j) hjK))
    · exact hE' _ hjE _ hre
  obtain ⟨u, huY, hulocal⟩ :=
    inverseInChart f (k*l) c hy.1 (hly.symm ▸ haS) (regular_iterate_at f hcrit _ y hly)
  rw [hly] at huY hulocal
  change u A = Y at huY
  have hua := hulocal.self_of_nhds.1
  have huavoid : ∀ᶠ z in 𝓝 A, ∀ j < k*l, ratIterate f j (e.symm (u z)) ∉ B := by
    have hcont : ContinuousAt (e.symm ∘ u) A :=
      (chart_inverse_continuous (M := .sphere) c (e.map_source hy.1)).comp_of_eq
        hua.continuousAt huY
    simpa only [Function.comp_apply] using hcont.eventually
      (p := fun w => ∀ j < k*l, ratIterate f j w ∉ B) (by
        have hYback : e.symm Y = y := e.left_inv hy.1
        simpa only [Function.comp_apply, huY, hYback] using
          phaseNeighborhood f (k*l) hB hyavoid)
  have hloc : ∀ᶠ z in 𝓝 A, u z ∈ Metric.ball A r ∩ Metric.ball Y η :=
    hua.continuousAt.eventually (show Metric.ball A r ∩ Metric.ball Y η ∈ 𝓝 (u A) by
      rw [huY]
      exact inter_mem (Metric.isOpen_ball.mem_nhds hY) (Metric.ball_mem_nhds _ hη))
  let M := ‖deriv u A‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hdu : ∀ᶠ z in 𝓝 A, ‖deriv u z‖ < M :=
    hua.deriv.continuousAt.norm (gt_mem_nhds (by dsimp [M]; linarith))
  obtain ⟨δ, hδ, hδdata⟩ := Metric.mem_nhds_iff.mp
    (hulocal.and (huavoid.and (hloc.and hdu)))
  have hqpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hqpowR : Tendsto (fun m : ℕ => q ^ m * R) atTop (𝓝 0) := by
    simpa using hqpow.mul_const R
  have hqpowM : Tendsto (fun m : ℕ => M * q ^ m) atTop (𝓝 0) := by
    simpa using hqpow.const_mul M
  obtain ⟨m, hmδ, hmη, hmr, hmM, hmQuarter⟩ :=
    ((hqpowR.eventually_lt_const hδ).and ((hqpowR.eventually_lt_const hη).and
      ((hqpowR.eventually_lt_const hr).and ((hqpowM.eventually_lt_const
        (by norm_num : (0:ℝ) < 1/4)).and (hqpow.eventually_lt_const
        (by norm_num : (0:ℝ) < 1/4)))))).exists
  -- Use the same total return time for the branch via y and the branch fixing a.
  let g₀ := g^[m+l]
  let g₁ := u ∘ (g^[m])
  have closedIn : Metric.closedBall A r ⊆ Metric.ball A R :=
    Metric.closedBall_subset_ball hrR
  have hIter (j : ℕ) (z : ℂ) (hz : z ∈ Metric.ball A R) :=
    analyticIterateBound hg hga (fun w hw => (hgb w hw).1) (fun w hw => (hgb w hw).2)
      hq.le j hz
  have hsmall (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball A R) (hmn : m ≤ n) :
      ‖(g^[n]) z - A‖ ≤ q ^ m * R := by
    refine (hIter n z hz).2.2.trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · exact pow_le_pow_of_le_one hq.le hq1.le hmn
    · exact (show ‖z - A‖ < R by simpa [Metric.mem_ball, dist_eq_norm] using hz).le
  have hgm (z : ℂ) (hz : z ∈ Metric.ball A R) : (g^[m]) z ∈ Metric.ball A δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hsmall m z hz le_rfl).trans_lt hmδ
  have h0r : MapsTo g₀ (Metric.ball A R) (Metric.ball A r) := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hsmall (m+l) z hz (Nat.le_add_right _ _)).trans_lt hmr
  have h1r : MapsTo g₁ (Metric.ball A R) (Metric.ball A r) :=
    fun z hz => (hδdata (hgm z hz)).2.2.1.1
  have h0a : AnalyticOnNhd ℂ g₀ (Metric.ball A R) :=
    fun z hz => (hIter (m+l) z hz).1
  have h1a : AnalyticOnNhd ℂ g₁ (Metric.ball A R) :=
    fun z hz => (hδdata (hgm z hz)).1.1.comp (hIter m z hz).1
  have hsplit : k * (m+l) = k*m + k*l := Nat.mul_add _ _ _
  have hInv1 : EqOn (fun z => ratIterate f (k*(m+l)) (e.symm (g₁ z))) e.symm
      (Metric.ball A R) := by
    intro z hz
    change ratIterate f (k*(m+l)) (e.symm (u ((g^[m]) z))) = e.symm z
    rw [hsplit, iterate_add, Function.comp_apply, (hδdata (hgm z hz)).1.2.2]
    exact iterateInverse f k hg hginv m hz
  have hAvoid1 (j : ℕ) (hj : j < k*(m+l)) (z : ℂ) (hz : z ∈ Metric.ball A R) :
      ratIterate f j (e.symm (g₁ z)) ∉ B := by
    by_cases h : j < k*l
    · exact (hδdata (hgm z hz)).2.1 j h
    · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      have hv' : v < k*m := by omega
      change ratIterate f j (e.symm (u ((g^[m]) z))) ∉ B
      rw [hv, Nat.add_comm, iterate_add, Function.comp_apply, (hδdata (hgm z hz)).1.2.2]
      exact inversePhase f hg hginv hgavoid m v hv' hz
  have htarget' : Metric.ball A r ⊆ e.target :=
    (Metric.ball_subset_ball hrR.le).trans htarget
  have hdisj : Disjoint (g₀ '' Metric.closedBall A r) (g₁ '' Metric.closedBall A r) := by
    rw [Set.disjoint_left]
    rintro w ⟨z, hz, rfl⟩ ⟨x, hx, heq⟩
    have h₀ : dist (g₀ z) A < η := by
      rw [dist_eq_norm]
      exact (hsmall (m+l) z (closedIn hz) (Nat.le_add_right _ _)).trans_lt hmη
    have h₁ : dist (g₀ z) Y < η := heq ▸ (hδdata (hgm x (closedIn hx))).2.2.1.2
    have ht := dist_triangle_left A Y (g₀ z)
    dsimp [η] at h₀ h₁
    linarith
  refine ⟨k*(m+l), c, A, r, R, g₀, g₁, Nat.mul_pos hk.1 (by omega), hr, hrR, htarget, hdisj, ?_⟩
  intro i
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    refine ⟨h0a, fun z hz => htarget' (h0r hz), fun z hz => iterateInverse f k hg hginv (m+l) hz,
      (isCompact_closedBall A r).image_of_continuousOn (h0a.continuousOn.mono closedIn),
      h0r.mono_left closedIn, ?_, ?_⟩
    · intro z hz
      exact ((hIter (m+l) z (closedIn hz)).2.1.trans
        (pow_le_pow_of_le_one hq.le hq1.le (Nat.le_add_right m l))).trans_lt hmQuarter
    · intro j hj
      refine Set.disjoint_left.mpr ?_
      rintro w ⟨z, hz, rfl⟩ hw
      exact inversePhase f hg hginv hgavoid (m+l) j hj (closedIn hz) hw
  · simp only [hi, ↓reduceIte]
    refine ⟨h1a, fun z hz => htarget' (h1r hz), hInv1,
      (isCompact_closedBall A r).image_of_continuousOn (h1a.continuousOn.mono closedIn),
      h1r.mono_left closedIn, ?_, ?_⟩
    · intro z hz
      have hdat := hδdata (hgm z (closedIn hz))
      have hh := hIter m z (closedIn hz)
      have hd₁ := hdat.1.1.differentiableAt.hasDerivAt.comp z hh.1.differentiableAt.hasDerivAt
      change ‖deriv g₁ z‖ < _
      rw [hd₁.deriv, norm_mul]
      exact (mul_le_mul hdat.2.2.2.le hh.2.1 (norm_nonneg _) hM.le).trans_lt hmM
    · intro j hj
      refine Set.disjoint_left.mpr ?_
      rintro w ⟨z, hz, rfl⟩ hw
      exact hAvoid1 j hj z (closedIn hz) hw

end YeChenII
