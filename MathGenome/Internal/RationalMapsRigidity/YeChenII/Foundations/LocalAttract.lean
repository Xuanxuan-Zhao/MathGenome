import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LocalAttract
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Cycles
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter D12Complex
open scoped Topology
open GermSpec (Model chart chosenChart Holomorphic coordinateMap)
open private homeChart homeChart_equiv coordinate_deriv_comp coordinate_at
  transition_deriv_ne_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private rat_identity from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps

private theorem iterate_add {d : ℕ} (f : Rat d) (m n : ℕ) :
    ratIterate f (m + n) = ratIterate f m ∘ ratIterate f n :=
  Function.iterate_add _ _ _

private theorem iterate_comm {d : ℕ} (f : Rat d) (m n : ℕ) (a : S) :
    ratIterate f m (ratIterate f n a) = ratIterate f n (ratIterate f m a) := by
  rw [← Function.comp_apply (f := ratIterate f m), ← iterate_add, Nat.add_comm, iterate_add]
  rfl

private theorem iterate_holo {d : ℕ} (f : Rat d) (n : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f n) := by
  obtain ⟨r, hr⟩ := rat_iterate f n
  change r.val = ratIterate f n at hr
  exact hr ▸ (rat_holomorphic r : Holomorphic (M := .sphere) (N := .sphere) univ r.val)

private theorem iterate_cont {d : ℕ} (f : Rat d) (n : ℕ) :
    Continuous (ratIterate f n) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((Germs.holomorphic_iff univ _).mp (iterate_holo f n)).2 x (mem_univ _) |>.1

private abbrev canonical (a : S) := chosenChart .sphere a

private theorem chosen_valid (a : S) : a ∈ (chart (canonical a)).source :=
  Germs.chart_valid .sphere a

private def iterateDeriv {d : ℕ} (f : Rat d) (n : ℕ) (a : S) : ℂ :=
  deriv (coordinateMap (canonical a) (canonical (ratIterate f n a)) (ratIterate f n))
    (chart (canonical a) a)

private theorem iterateDeriv_return {d : ℕ} (f : Rat d) (n : ℕ) (a : S)
    (h : ratIterate f n a = a) : iterateDeriv f n a = returnMultiplier f a n := by
  unfold iterateDeriv
  rw [h]
  rfl

private theorem iterateDeriv_add {d : ℕ} (f : Rat d) (m n : ℕ) (a : S) :
    iterateDeriv f (m + n) a = iterateDeriv f m (ratIterate f n a) * iterateDeriv f n a := by
  let b := ratIterate f n a
  let c := ratIterate f m b
  have hn := ((Germs.holomorphic_iff univ _).mp (iterate_holo f n)).2 a (mem_univ a)
  have hm := ((Germs.holomorphic_iff univ _).mp (iterate_holo f m)).2 b (mem_univ b)
  unfold iterateDeriv
  rw [iterate_add]
  exact coordinate_deriv_comp (M := .sphere) (N := .sphere) (P := .sphere)
    hn.1 (chosen_valid a) (chosen_valid b)
    (hn.2 _ _ (chosen_valid a) (chosen_valid b)) (hm.2 _ _ (chosen_valid b) (chosen_valid c))

theorem multiplier_chart : LocalAttractSpec.multiplier_chart_type := by
  intro d f a p e ha he
  change ratIterate f p a = a at ha
  let c := canonical a
  let F := coordinateMap c c (ratIterate f p)
  let T : ℂ → ℂ := fun z => e ((chart c).symm z)
  have hc := chosen_valid a
  obtain ⟨hex, hec, hce⟩ := he
  change HolomorphicGermAt T (chart c a) at hce
  have hh := ((Germs.holomorphic_iff univ _).mp (iterate_holo f p)).2 a (mem_univ a)
  have hc' : ratIterate f p a ∈ (chart c).source := by rw [ha]; exact hc
  have hF := hh.2 c c hc hc'
  have hFa : F (chart c a) = chart c a := (coordinate_at hc).trans (congrArg (chart c) ha)
  have hTa : T (chart c a) = e a := congrArg e ((chart c).left_inv hc)
  have hT' : deriv T (chart c a) ≠ 0 := by
    have H := transition_deriv_ne_zero (a := homeChart c) (b := e) (x := a)
    have hE := homeChart_equiv c
    have hE' : (homeChart c).symm.toPartialEquiv = (chart c).symm := congrArg PartialEquiv.symm hE
    change a ∈ (homeChart c).toPartialEquiv.source → a ∈ e.source →
      HolomorphicGermAt (fun z => e ((homeChart c).symm.toPartialEquiv z))
        ((homeChart c).toPartialEquiv a) →
      HolomorphicGermAt (fun z => (homeChart c).toPartialEquiv (e.symm z)) (e a) →
      deriv (fun z => e ((homeChart c).symm.toPartialEquiv z))
        ((homeChart c).toPartialEquiv a) ≠ 0 at H
    rw [hE, hE'] at H
    exact H hc hex hce hec
  let G : ℂ → ℂ := fun z => e (ratIterate f p (e.symm z))
  have he' : GermSpec.ConformalChartAt (M := .sphere) e (ratIterate f p a) := by
    rw [ha]
    exact ⟨hex, hec, hce⟩
  have hG := (Germs.conformal_chart_change (M := .sphere) (N := .sphere) e e
    (iterate_holo f p) (mem_univ a) ⟨hex, hec, hce⟩ he').1
  have heq : T ∘ F =ᶠ[𝓝 (chart c a)] G ∘ T := by
    have hcont : Tendsto (chart c).symm (𝓝 (chart c a)) (𝓝 a) := by
      rw [← homeChart_equiv c] at hc ⊢
      change Tendsto (homeChart c).symm (𝓝 (homeChart c a)) (𝓝 a)
      have H := ((homeChart c).continuousAt_symm ((homeChart c).map_source hc)).tendsto
      rw [(homeChart c).left_inv hc] at H
      exact H
    have hopen : IsOpen (chart c).source := by
      rw [← homeChart_equiv]; exact (homeChart c).open_source
    filter_upwards [hcont (e.open_source.mem_nhds hex),
      (hh.1.tendsto.comp hcont) (ha.symm ▸ hopen.mem_nhds hc)] with z hz hzf
    change e ((chart c).symm (chart c (ratIterate f p ((chart c).symm z)))) =
      e (ratIterate f p (e.symm (e ((chart c).symm z))))
    change ratIterate f p ((chart c).symm z) ∈ (chart c).source at hzf
    rw [(chart c).left_inv hzf, e.left_inv hz]
  have ht : DifferentiableAt ℂ T (F (chart c a)) := hFa.symm ▸ hce.differentiableAt
  have hg : DifferentiableAt ℂ G (T (chart c a)) := hTa.symm ▸ hG.differentiableAt
  have h := heq.deriv_eq
  rw [deriv_comp _ ht hF.differentiableAt, deriv_comp _ hg hce.differentiableAt,
    hFa, hTa, mul_comm (deriv T _)] at h
  exact (mul_right_cancel₀ hT' h).symm

private theorem iterate_mul_fixed {d : ℕ} (f : Rat d) (a : S) (p : ℕ)
    (h : ratIterate f p a = a) (k : ℕ) : ratIterate f (p * k) a = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iterate_add, Function.comp_apply, h, ih]

theorem multiplier_power : LocalAttractSpec.multiplier_power_type := by
  intro d f a p k h
  change ratIterate f p a = a at h
  change returnMultiplier f a (p*k) = returnMultiplier f a p ^ k
  induction k with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    change deriv (coordinateMap (canonical a) (canonical a) id) (chart (canonical a) a) = 1
    have hc := chosen_valid a
    have ht : IsOpen (chart (canonical a)).target := by
      rw [← homeChart_equiv]; exact (homeChart (canonical a)).open_target
    have he : coordinateMap (canonical a) (canonical a) id =ᶠ[𝓝 (chart (canonical a) a)] id := by
      filter_upwards [ht.mem_nhds ((chart (canonical a)).map_source hc)] with z hz
      exact (chart (canonical a)).right_inv hz
    rw [he.deriv_eq, deriv_id]
  | succ k ih =>
    rw [← iterateDeriv_return _ _ _ (iterate_mul_fixed f a p h (k + 1)), Nat.mul_succ,
      iterateDeriv_add, h, iterateDeriv_return _ _ _ h,
      iterateDeriv_return _ _ _ (iterate_mul_fixed f a p h k), ih, pow_succ]

private theorem exact_period_iterate {d : ℕ} {f : Rat d} {a : S} {p : ℕ}
    (ha : HasExactPeriod f a p) (k : ℕ) : HasExactPeriod f (ratIterate f k a) p := by
  obtain ⟨hp, hfix, hmin⟩ := ha
  refine ⟨hp, (iterate_comm f p k a).trans (congrArg (ratIterate f k) hfix), ?_⟩
  intro m hm hmp h
  have hundo : ratIterate f (p * k) a = a := iterate_mul_fixed f a p hfix k
  have hk : k ≤ p * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ p by omega)
  apply hmin m hm hmp
  let l := p * k - k
  have hl : l + k = p * k := Nat.sub_add_cancel hk
  have e : ratIterate f l (ratIterate f k a) = a := by
    rw [← Function.comp_apply (f := ratIterate f l), ← iterate_add, hl, hundo]
  calc
    ratIterate f m a = ratIterate f m (ratIterate f l (ratIterate f k a)) := congrArg _ e.symm
    _ = ratIterate f l (ratIterate f m (ratIterate f k a)) := iterate_comm f m l _
    _ = a := by rw [h, e]

private theorem multiplier_next {d : ℕ} (f : Rat d) (a : S) (p : ℕ)
    (hp : 0 < p) (ha : ratIterate f p a = a) :
    returnMultiplier f (ratIterate f 1 a) p = returnMultiplier f a p := by
  have hb := (iterate_comm f p 1 a).trans (congrArg (ratIterate f 1) ha)
  let l := p - 1
  have h₁ : l + 1 = p := Nat.sub_add_cancel hp
  have h₂ : 1 + l = p := (Nat.add_comm ..).trans h₁
  have h₃ : ratIterate f l (ratIterate f 1 a) = a := by
    rw [← Function.comp_apply (f := ratIterate f l), ← iterate_add, h₁, ha]
  rw [← iterateDeriv_return f p _ ha, ← iterateDeriv_return f p _ hb]
  conv_lhs => rw [← h₂, iterateDeriv_add, h₃]
  conv_rhs => rw [← h₁, iterateDeriv_add]
  exact mul_comm _ _

private theorem exact_period_unique {d : ℕ} {f : Rat d} {a : S} {p q : ℕ}
    (hp : HasExactPeriod f a p) (hq : HasExactPeriod f a q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact (hq.2.2 p hp.1 h hp.2.1).elim
  · exact h
  · exact (hp.2.2 q hq.1 h hq.2.1).elim

theorem multiplier_cycle : LocalAttractSpec.multiplier_cycle_type := by
  intro d f C a p ha hp
  let b := C.property.choose
  let q := C.property.choose_spec.choose
  obtain ⟨hq, hC⟩ := C.property.choose_spec.choose_spec
  change HasExactPeriod f b q at hq
  change C.val = forwardOrbit f b at hC
  rw [hC] at ha
  obtain ⟨k, rfl⟩ := ha
  have hq' := exact_period_iterate hq k
  have he := exact_period_unique hp hq'
  subst p
  change returnMultiplier f (ratIterate f k b) q = returnMultiplier f b q
  clear hp hq'
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm k 1, iterate_add, Function.comp_apply,
      multiplier_next f _ q hq.1 (exact_period_iterate hq k).2.1]
    exact ih

private theorem iterate_fixed_finite {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (p : ℕ)
    (hp : 0 < p) : {x | ratIterate f p x = x}.Finite := by
  obtain ⟨r, hr⟩ := rat_iterate f p
  obtain ⟨i, hi⟩ := rat_identity
  have hni : r.val ≠ id := by
    intro e
    have he := rat_degree_unique r i (e.trans hi.symm)
    have hh : 1 < d ^ p := one_lt_pow₀ (by omega) hp.ne'
    omega
  change r.val = ratIterate f p at hr
  exact hr ▸ rat_fixedPoints_finite r hni

theorem preperiodic_countable : LocalAttractSpec.preperiodic_countable_type := by
  intro d f hd
  apply Set.Countable.mono (s₂ := ⋃ n : ℕ, ⋃ p : ℕ, ⋃ y ∈ {z | ratIterate f (p+1) z = z},
    {z | ratIterate f n z = y})
  · intro x hx
    obtain ⟨n, p, hp⟩ := hx
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨p-1, ?_⟩⟩
    refine mem_iUnion.mpr ⟨ratIterate f n x, mem_iUnion.mpr ⟨?_, rfl⟩⟩
    rw [mem_ofPred_eq, Nat.sub_add_cancel hp.1]
    exact hp.2.1
  · refine countable_iUnion fun n => countable_iUnion fun p => ?_
    apply (iterate_fixed_finite f hd (p+1) (by omega)).countable.biUnion
    intro y _
    obtain ⟨r, hr⟩ := rat_iterate f n
    change r.val = ratIterate f n at hr
    exact hr ▸ (rat_fibers_finite r y).countable

theorem critical_grand_orbit_countable : LocalAttractSpec.critical_grand_orbit_countable_type := by
  intro d f _
  have hnc : GermSpec.ComponentwiseNonconstant (univ : Set S) f.val := by
    intro x _ h
    apply rat_nonconstant f
    refine ⟨f.val x, funext fun y => h ?_⟩
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hcrit := (Germs.discrete_critical (M := .sphere) (N := .sphere) (rat_holomorphic f) hnc).2
  change {x | ∃ c : S, c ∈ DegreeDefsSpec.criticalSet univ f.val ∧
    ∃ m n : ℕ, ratIterate f m x = ratIterate f n c}.Countable
  rw [show {x | ∃ c : S, c ∈ DegreeDefsSpec.criticalSet univ f.val ∧
      ∃ m n : ℕ, ratIterate f m x = ratIterate f n c} =
      ⋃ c ∈ GermSpec.criticalPoints (M := .sphere) (N := .sphere) univ f.val, ⋃ m : ℕ, ⋃ n : ℕ,
        {x | ratIterate f m x = ratIterate f n c} by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, GermSpec.criticalPoints, Germs.sphere_degree]
    simp only [DegreeDefsSpec.criticalSet, mem_ofPred_eq, show DegreeDefsSpec.localDegree = localDegree from rfl, exists_prop]]
  refine hcrit.biUnion fun c _ => countable_iUnion fun m => countable_iUnion fun n => ?_
  obtain ⟨r, hr⟩ := rat_iterate f m
  have hfib := (rat_fibers_finite r (ratIterate f n c)).countable
  rw [hr] at hfib
  exact hfib

theorem parabolic_tangent : LocalAttractSpec.parabolic_tangent_type := by
  intro d f C hd hc a p ha hp
  obtain ⟨k, hk, hroot⟩ := hc
  refine ⟨k, hk, iterate_mul_fixed f a p hp.2.1 k, ?_, ?_⟩
  · rw [multiplier_power f a p k hp.2.1, multiplier_cycle C ha hp, hroot]
  · intro h
    have hfin := iterate_fixed_finite f hd (p*k) (Nat.mul_pos hp.1 hk)
    have hmem : {x | ratIterate f (p*k) x = x} ∈ 𝓝 a := h
    have hopen := isOpen_singleton_of_finite_mem_nhds a hmem hfin
    exact singleton_ne_univ a (IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ (singleton_nonempty a))


attribute [local instance] RatdefsSpec.chordalMetric

private theorem chordal_topology :
    RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace S) :=
  (Classical.choose_spec Chordal.chordal_metric).1

private theorem sphere_dist_formula (x y : S) : sphericalDist x y = Real.arcsin (dist x y) :=
  congrArg Real.arcsin ((Classical.choose_spec Chordal.chordal_metric).2.1 x y).symm

private theorem sphere_dist_self (x : S) : sphericalDist x x = 0 := by
  rw [sphere_dist_formula, dist_self, Real.arcsin_zero]

private theorem sphere_dist_symm (x y : S) : sphericalDist x y = sphericalDist y x := by
  rw [sphere_dist_formula, sphere_dist_formula, dist_comm]

private theorem sphere_dist_nonneg (x y : S) : 0 ≤ sphericalDist x y :=
  Real.arcsin_nonneg.mpr (Chordal.chordal_nonneg _ _)

private theorem sphere_dist_pos {x y : S} (h : x ≠ y) : 0 < sphericalDist x y :=
  Real.arcsin_pos.mpr (lt_of_le_of_ne (Chordal.chordal_nonneg _ _)
    (Ne.symm ((Chordal.chordal_eq_zero_iff _ _).not.mpr h)))

private theorem sphere_dist_cont (a : S) : Continuous (fun x => sphericalDist x a) := by
  change Continuous (fun x => Real.arcsin (Chordal.chordal x a))
  simp only [Chordal.chordal_half_chord]
  exact Real.continuous_arcsin.comp
    ((Chordal.continuous_stereographic.dist continuous_const).div_const 2)

private theorem sphere_disk_open (a : S) (r : ℝ) : IsOpen (sphericalDisk a r) := by
  have he : sphericalDisk a r = {x | sphericalDist x a < r} := by
    ext x
    change sphericalDist a x < r ↔ sphericalDist x a < r
    rw [sphere_dist_symm a x]
  rw [he]
  exact isOpen_lt (sphere_dist_cont a) continuous_const

private theorem sphere_disk_basis (a : S) {U : Set S} (hU : U ∈ 𝓝 a) :
    ∃ r > (0 : ℝ), ∀ x, sphericalDist x a < r → x ∈ U := by
  have hUm : U ∈ @nhds S RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace a := by
    rw [chordal_topology]
    exact hU
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hUm
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  refine ⟨Real.arcsin δ', Real.arcsin_pos.mpr hδ', fun x hx => hsub ?_⟩
  change dist x a < δ
  suffices h : dist x a < δ' from (lt_min_iff.mp h).1
  by_contra! hle
  exact (not_le_of_gt ((by simpa only [sphere_dist_formula] using hx : Real.arcsin (dist x a) < Real.arcsin δ')))
    (Real.arcsin_le_arcsin hle)

theorem attracting_return_disk : LocalAttractSpec.attracting_return_disk_type := by
  intro d f a p ha hattr
  change ratIterate f p a = a at ha
  change ‖returnMultiplier f a p‖ < 1 at hattr
  let q : ℝ := (1 + ‖returnMultiplier f a p‖) / 2
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by dsimp [q]; linarith
  have hqattr : ‖returnMultiplier f a p‖ < q := by dsimp [q]; linarith
  have hf := iterate_holo f p
  have hl := Germs.derivative_norm_distance_limit (M := .sphere) (N := .sphere) hf (mem_univ a)
  have hca := chosen_valid a
  have hcfa : ratIterate f p a ∈ (chart (canonical a)).source := by rw [ha]; exact hca
  have hnorm := Germs.derivative_norm_in_charts (canonical a) (canonical a) hf (mem_univ a) hca hcfa
  rw [ha, mul_div_cancel_right₀ _ (show GermSpec.density .sphere (chart (canonical a) a) ≠ 0 by
    change (1 + ‖chart (canonical a) a‖ ^ 2)⁻¹ ≠ 0
    positivity)] at hnorm
  change GermSpec.derivativeNorm (M := .sphere) (N := .sphere) (ratIterate f p) a =
    ‖returnMultiplier f a p‖ at hnorm
  rw [hnorm] at hl
  have hlocal : ∀ᶠ x in 𝓝[≠] a, sphericalDist (ratIterate f p x) a / sphericalDist x a < q := by
    have h := hl.eventually (gt_mem_nhds hqattr)
    simpa only [GermSpec.distance, ha] using h
  have hcontract : {x | sphericalDist (ratIterate f p x) a ≤ q * sphericalDist x a} ∈ 𝓝 a := by
    have hpunct : ∀ᶠ x in 𝓝[≠] a, sphericalDist (ratIterate f p x) a ≤ q * sphericalDist x a := by
      filter_upwards [hlocal, self_mem_nhdsWithin] with x hx hxa
      exact (div_lt_iff₀ (sphere_dist_pos (show x ≠ a from hxa))).mp hx |>.le
    rw [nhds_eq_nhdsWithin_sup_nhdsWithin (b := a) (I₁ := {a}ᶜ) (I₂ := {a}) (compl_union_self _).symm,
      mem_sup, nhdsWithin_singleton]
    exact ⟨hpunct, by simp [ha, sphere_dist_self]⟩
  obtain ⟨R, hR, hsmall⟩ := sphere_disk_basis a hcontract
  refine ⟨R, hR, fun r hr => ⟨?_, ?_⟩⟩
  · intro x hx
    change sphericalDist x a ≤ r at hx
    change sphericalDist a (ratIterate f p x) < r
    rw [sphere_dist_symm]
    exact (hsmall x (hx.trans_lt hr.2)).trans_lt
      ((mul_le_mul_of_nonneg_left hx hq₀).trans_lt (by nlinarith [hr.1]))
  · have hbound : ∀ n x, sphericalDist x a ≤ r →
        sphericalDist (ratIterate f (p * n) x) a ≤ q ^ n * r ∧
        sphericalDist (ratIterate f (p * n) x) a ≤ r := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [Nat.mul_zero, pow_zero, one_mul]
        exact ⟨hx, hx⟩
      | succ n ih =>
        intro x hx
        obtain ⟨hb, hstay⟩ := ih x hx
        have h := hsmall _ (hstay.trans_lt hr.2)
        rw [Nat.mul_succ, Nat.add_comm (p*n) p, iterate_add, Function.comp_apply]
        refine ⟨h.trans ?_, h.trans ?_⟩
        · rw [pow_succ, mul_comm (q^n) q, mul_assoc]
          exact mul_le_mul_of_nonneg_left hb hq₀
        · exact (mul_le_mul_of_nonneg_left hstay hq₀).trans (by nlinarith [hr.1])
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => q ^ n * r) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const r
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
    exact (hbound n x hx).1.trans_lt hn


private theorem orbit_step {d : ℕ} {f : Rat d} {a : S} {C : Cycle f}
    (hC : C.val = forwardOrbit f a) {x : S} (hx : x ∈ C.val) (n : ℕ) :
    ratIterate f n x ∈ C.val := by
  rw [hC] at hx ⊢
  obtain ⟨m, rfl⟩ := hx
  exact ⟨n+m, congrFun (iterate_add f n m) a⟩

private theorem cycle_period_at {d : ℕ} {f : Rat d} {C : Cycle f} {a b : S} {p : ℕ}
    (ha : a ∈ C.val) (hb : b ∈ C.val) (hp : HasExactPeriod f a p) :
    HasExactPeriod f b p := by
  obtain ⟨x, q, hq, hC⟩ := C.property
  rw [hC] at ha hb
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  rw [exact_period_unique hp (exact_period_iterate hq m)]
  exact exact_period_iterate hq n

private theorem cycle_is_finite {d : ℕ} {f : Rat d} (C : Cycle f) : C.val.Finite := by
  obtain ⟨a, p, hp, hC⟩ := C.property
  apply ((finite_Iio p).image (fun j => ratIterate f j a)).subset
  rw [hC]
  rintro _ ⟨n, rfl⟩
  refine ⟨n % p, Nat.mod_lt _ hp.1, ?_⟩
  change ratIterate f (n % p) a = ratIterate f n a
  calc
    ratIterate f (n % p) a =
        ratIterate f (n % p) (ratIterate f (p * (n / p)) a) := by
      rw [iterate_mul_fixed f a p hp.2.1]
    _ = ratIterate f n a := by rw [← Function.comp_apply (f := ratIterate f (n % p)),
      ← iterate_add, Nat.mod_add_div]

private theorem mul_tendsto_atTop (p : ℕ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => p * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    change n ≤ p * n
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ p from hp)) tendsto_id

private theorem distToCycle_nonneg {d : ℕ} {f : Rat d} (C : Cycle f) (y : S) :
    0 ≤ sphericalDistToSet y C.val := by
  apply Real.sInf_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact sphere_dist_nonneg _ _

private theorem distToCycle_le {d : ℕ} {f : Rat d} {C : Cycle f} (y : S) {z : S}
    (hz : z ∈ C.val) : sphericalDistToSet y C.val ≤ sphericalDist y z := by
  apply csInf_le _ (mem_image_of_mem _ hz)
  exact ⟨0, by rintro _ ⟨w, _, rfl⟩; exact sphere_dist_nonneg _ _⟩

private theorem basin_phase_neighborhood {d : ℕ} {f : Rat d} (C : Cycle f)
    (hattr : IsAttractingCycle C) {x a : S} {p : ℕ} (hx : x ∈ cycleBasin C)
    (ha : a ∈ C.val) (hp : HasExactPeriod f a p) :
    ∃ (U : Set S) (b : S), IsOpen U ∧ x ∈ U ∧ b ∈ C.val ∧
      ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y ∈ U,
        sphericalDist (ratIterate f (p * n + j) y) (ratIterate f j b) < ε := by
  have htrap (b : S) (hb : b ∈ C.val) : ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, sphericalDist y b ≤ r →
        sphericalDist (ratIterate f (p*n) y) b < ε := by
    have hpb := cycle_period_at ha hb hp
    have hμ : ‖returnMultiplier f b p‖ < 1 := by
      have h : returnMultiplier f b p = cycleMultiplier C := multiplier_cycle C hb hpb
      rw [h]
      exact hattr
    obtain ⟨R, hR, hr⟩ := attracting_return_disk f b p hpb.2.1 hμ
    exact ⟨R, hR, fun r h => (hr r h).2⟩
  choose R hR htrap using htrap
  have hradius : ∃ r > (0 : ℝ), ∀ b (hb : b ∈ C.val), r < R b hb := by
    have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b (hb : b ∈ C.val), r < R b hb := by
      let : Finite C.val := (cycle_is_finite C).to_subtype
      have h' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b : C.val, r < R b b.property :=
        eventually_all.mpr fun b => nhdsWithin_le_nhds (gt_mem_nhds (hR b b.property))
      exact h'.mono fun r hr b hb => hr ⟨b, hb⟩
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 := self_mem_nhdsWithin
    obtain ⟨r, hr₁, hr₂⟩ := (hpos.and h).exists
    exact ⟨r, hr₁, hr₂⟩
  obtain ⟨r, hr, hrR⟩ := hradius
  change Tendsto (fun n => sphericalDistToSet (ratIterate f n x) C.val) atTop (𝓝 0) at hx
  obtain ⟨N, hN⟩ := ((hx.comp (mul_tendsto_atTop p hp.1)).eventually (gt_mem_nhds hr)).exists
  have hentry : ∃ b ∈ C.val, sphericalDist (ratIterate f (p*N) x) b < r := by
    by_contra! h
    have hne : (sphericalDist (ratIterate f (p*N) x) '' C.val).Nonempty := ⟨_, a, ha, rfl⟩
    have hl : r ≤ sphericalDistToSet (ratIterate f (p*N) x) C.val := by
      apply le_csInf hne
      rintro _ ⟨b, hb, rfl⟩
      exact h b hb
    exact hl.not_gt hN
  obtain ⟨b, hb, hbentry⟩ := hentry
  let U := (ratIterate f (p*N)) ⁻¹' sphericalDisk b r
  have hU : IsOpen U := (sphere_disk_open _ _).preimage (iterate_cont f _)
  have hxU : x ∈ U := by
    change sphericalDist b (ratIterate f (p*N) x) < r
    rw [sphere_dist_symm]
    exact hbentry
  refine ⟨U, b, hU, hxU, hb, ?_⟩
  intro j ε hε
  have hnear : {z | sphericalDist (ratIterate f j z) (ratIterate f j b) < ε} ∈ 𝓝 b := by
    have hOpen := isOpen_lt ((sphere_dist_cont (ratIterate f j b)).comp (iterate_cont f j))
      (continuous_const (y := ε))
    exact hOpen.mem_nhds (by simpa only [mem_ofPred_eq, Function.comp_apply, sphere_dist_self] using hε)
  obtain ⟨δ, hδ, hsub⟩ := sphere_disk_basis b hnear
  have htail := (tendsto_sub_atTop_nat N).eventually
    (htrap b hb r ⟨hr, hrR b hb⟩ δ hδ)
  filter_upwards [htail, eventually_ge_atTop N] with n hn hnN y hy
  have hy' : sphericalDist (ratIterate f (p*N) y) b ≤ r := by
    change sphericalDist b (ratIterate f (p*N) y) < r at hy
    rw [sphere_dist_symm] at hy
    exact hy.le
  have he : p * (n - N) + p * N = p * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hnN]
  have h := hsub _ (hn _ hy')
  change sphericalDist (ratIterate f j (ratIterate f (p*(n-N)) (ratIterate f (p*N) y)))
    (ratIterate f j b) < ε at h
  rw [← Function.comp_apply (f := ratIterate f (p*(n-N))), ← iterate_add, he,
    ← Function.comp_apply (f := ratIterate f j), ← iterate_add, Nat.add_comm j] at h
  exact h

private theorem normal_from_phases {d : ℕ} {f : Rat d} {U : Set S} {p : ℕ} {b : S}
    (hp : 0 < p) (hU : IsOpen U)
    (hphase : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y ∈ U,
        sphericalDist (ratIterate f (p * n + j) y) (ratIterate f j b) < ε) :
    NormalOn U (iterateFamily f) := by
  refine ⟨hU, ?_⟩
  intro F hF
  choose k hk using hF
  change ∀ i, ratIterate f (k i) = F i at hk
  by_cases hf : ∃ m : ℕ, ∃ᶠ i in atTop, k i = m
  · obtain ⟨m, hm⟩ := hf
    obtain ⟨σ, hσ, hconst⟩ := extraction_of_frequently_atTop hm
    refine ⟨σ, ratIterate f m, hσ, (iterate_cont f m).continuousOn, ?_, ?_⟩
    · exact fun K _ hK => Eventually.of_forall fun _ => hK
    · intro K _ _ ε hε
      exact Eventually.of_forall fun i y _ => by
        change sphericalDist (F (σ i) y) (ratIterate f m y) < ε
        rw [← hk, hconst, sphere_dist_self]
        exact hε
  · push Not at hf
    have hkTop : Tendsto k atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [(finite_Iio m).eventually_all.mpr fun i _ => hf i] with i hi
      exact le_of_not_gt fun h => hi (k i) h rfl
    have hres : ∃ j ∈ Iio p, ∃ᶠ i in atTop, k i % p = j := by
      apply (finite_Iio p).frequently_exists.mp
      exact (Eventually.of_forall fun i => ⟨k i % p, Nat.mod_lt _ hp, rfl⟩).frequently
    obtain ⟨j, _, hj⟩ := hres
    obtain ⟨σ, hσ, hsame⟩ := extraction_of_frequently_atTop hj
    have hdiv : Tendsto (fun i => k (σ i) / p) atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [(hkTop.comp hσ.tendsto_atTop).eventually_ge_atTop (m * p)] with i hi
      exact (Nat.le_div_iff_mul_le hp).mpr hi
    refine ⟨σ, fun _ => ratIterate f j b, hσ, continuousOn_const, ?_, ?_⟩
    · exact fun K _ hK => Eventually.of_forall fun _ => hK
    · intro K _ hK ε hε
      filter_upwards [hdiv.eventually (hphase j ε hε)] with i hi y hy
      change sphericalDist (F (σ i) y) (ratIterate f j b) < ε
      rw [← hk]
      have he := Nat.div_add_mod (k (σ i)) p
      rw [hsame i] at he
      exact he ▸ hi y (hK hy)

private theorem phase_basin {d : ℕ} {f : Rat d} {C : Cycle f} {U : Set S} {p : ℕ} {b : S}
    (hC : ∃ a, C.val = forwardOrbit f a) (hp : 0 < p) (hb : b ∈ C.val)
    (hphase : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y ∈ U,
        sphericalDist (ratIterate f (p * n + j) y) (ratIterate f j b) < ε) :
    U ⊆ cycleBasin C := by
  obtain ⟨a, ha⟩ := hC
  intro y hy
  change Tendsto (fun n => sphericalDistToSet (ratIterate f n y) C.val) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply Eventually.atTop_of_arithmetic hp.ne'
  intro j _
  filter_upwards [hphase j ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (distToCycle_nonneg C _)]
  exact (distToCycle_le _ (orbit_step ha hb j)).trans_lt (hn y hy)

theorem attracting_basin : LocalAttractSpec.attracting_basin_type := by
  intro d f C hC
  obtain ⟨a, p, hp, hCa⟩ := C.property
  have ha : a ∈ C.val := by rw [hCa]; exact ⟨0, rfl⟩
  have neigh {x : S} (hx : x ∈ cycleBasin C) :
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ cycleBasin C ∧ NormalOn U (iterateFamily f) := by
    obtain ⟨U, b, hU, hxU, hb, hphase⟩ := basin_phase_neighborhood C hC hx ha hp
    exact ⟨U, hU, hxU, phase_basin ⟨a, hCa⟩ hp.1 hb hphase, normal_from_phases hp.1 hU hphase⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    change Tendsto (fun n => sphericalDistToSet (ratIterate f n b) C.val) atTop (𝓝 0)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
    funext n
    apply le_antisymm _ (distToCycle_nonneg C _)
    exact (distToCycle_le _ (orbit_step hCa hb n)).trans_eq (sphere_dist_self _)
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, hxU, hsub, _⟩ := neigh hx
    exact mem_of_superset (hU.mem_nhds hxU) hsub
  · intro x hx
    obtain ⟨U, _, hxU, _, hnorm⟩ := neigh hx
    exact mem_sUnion.mpr ⟨U, hnorm, hxU⟩
  · intro x hx a' p' ha' hp'
    obtain ⟨U, b, hU, hxU, hb, hphase⟩ := basin_phase_neighborhood C hC hx ha' hp'
    refine ⟨U, b, hU, hxU, phase_basin ⟨a, hCa⟩ hp'.1 hb hphase, hb, ?_⟩
    intro j _
    refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K _ hK ε hε
    exact (hphase j ε hε).mono fun n hn y hy => hn y (hK hy)

end YeChenII
