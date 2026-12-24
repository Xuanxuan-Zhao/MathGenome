import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.UnitProjection
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Batteries.Tactic.OpenPrivate

open Function Set Metric Filter
open scoped Topology BigOperators

namespace YeChenExp

abbrev unitMultiplierParameters :=
  Specs.YeChenExp.UnitProjection.unitMultiplierParameters

open private periodicEquation_diff analyticOrder_ne_top periodicEquation_ne_zero
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots

private theorem multiplier_norm_product (c : ℂ) (n : ℕ) (z : ℂ) :
    ‖multiplier c n z‖ = ∏ j ∈ Finset.range n, ‖(f c)^[j + 1] z‖ := by
  rw [multiplier, (hasDerivAt_iterate c n z).deriv, norm_prod]

private theorem exists_small_cycle_point {c z : ℂ} {n : ℕ}
    (hn : 0 < n) (hm : ‖multiplier c n z‖ = 1) :
    ∃ k < n, ‖(f c)^[k + 1] z‖ ≤ 1 := by
  by_contra! h
  rw [multiplier_norm_product] at hm
  have hprod := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.range n)
    (f := fun _ => (1 : ℝ)) (g := fun j => ‖(f c)^[j + 1] z‖)
    (fun _ _ => zero_lt_one) (fun j hj => h j (Finset.mem_range.mp hj))
    (Finset.nonempty_range_iff.mpr hn.ne')
  rw [Finset.prod_const_one, hm] at hprod
  exact (lt_irrefl _ hprod)

/-- From a chosen small orbit point, each point in the cycle can be reached
in a positive number of steps at most twice the return time. -/
private theorem cycle_reach {c z : ℂ} {n k j : ℕ} (hz : (f c)^[n] z = z)
    (hk : k < n) (hj : 0 < j) (hjn : j ≤ n) :
    ∃ t, 0 < t ∧ t ≤ 2 * n ∧ (f c)^[t] ((f c)^[k + 1] z) = (f c)^[j] z := by
  let t := n + j - (k + 1)
  have ht : t + (k + 1) = j + n := by dsimp [t]; omega
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, ?_⟩
  rw [← iterate_add_apply, ht, iterate_add_apply, hz]

private theorem norm_f_le {M B : ℝ} {c w : ℂ} (hc : ‖c‖ ≤ M)
    (hw : ‖w‖ ≤ B) :
    ‖f c w‖ ≤ M * Real.exp B := by
  rw [f, norm_mul, Complex.norm_exp]
  exact mul_le_mul hc (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw))
    (Real.exp_nonneg _) ((norm_nonneg c).trans hc)

private theorem bounded_iterates (M : ℝ) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (c w : ℂ), ‖c‖ ≤ M → ‖w‖ ≤ 1 →
      ∀ t ≤ N, ‖(f c)^[t] w‖ ≤ B := by
  induction N with
  | zero => exact ⟨1, le_rfl, fun c w _ hw t ht => by
      simpa [Nat.eq_zero_of_le_zero ht] using hw⟩
  | succ N ih =>
      obtain ⟨B, hB, hbound⟩ := ih
      refine ⟨max B (M * Real.exp B), hB.trans (le_max_left _ _), ?_⟩
      intro c w hc hw t ht
      cases t with
      | zero => simpa using hw.trans (hB.trans (le_max_left B (M * Real.exp B)))
      | succ t =>
          rw [iterate_succ_apply']
          exact (norm_f_le hc (hbound c w hc hw t (Nat.le_of_succ_le_succ ht))).trans
            (le_max_right _ _)

private theorem no_unit_multiplier_small {n : ℕ} (hn : 0 < n) {c z : ℂ}
    (hc : c ≠ 0) (hcsmall : ‖c‖ < (Real.exp 1)⁻¹) (hz : (f c)^[n] z = z) :
    ‖multiplier c n z‖ ≠ 1 := by
  intro hm
  obtain ⟨k, hk, hsmall⟩ := exists_small_cycle_point hn hm
  let w := (f c)^[k + 1] z
  have hstep (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖f c x‖ < 1 := by
    calc
      ‖f c x‖ ≤ ‖c‖ * Real.exp 1 := norm_f_le le_rfl hx
      _ < (Real.exp 1)⁻¹ * Real.exp 1 :=
        mul_lt_mul_of_pos_right hcsmall (Real.exp_pos _)
      _ = 1 := inv_mul_cancel₀ (Real.exp_ne_zero _)
  have hiter (t : ℕ) : ‖(f c)^[t + 1] w‖ < 1 := by
    induction t with
    | zero => simpa using hstep w hsmall
    | succ t ih =>
        rw [iterate_succ_apply']
        exact hstep _ ih.le
  have hnorm (j : ℕ) (hj : j ∈ Finset.range n) : ‖(f c)^[j + 1] z‖ < 1 := by
    obtain ⟨t, ht, _, he⟩ :=
      cycle_reach hz hk (Nat.succ_pos j) (Finset.mem_range.mp hj)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [← he]
    exact hiter u
  have hprod := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.range n)
    (f := fun j => ‖(f c)^[j + 1] z‖) (g := fun _ => (1 : ℝ))
    (fun j _ => norm_pos_iff.mpr (iterate_ne_zero hc (Nat.succ_pos j) z))
    hnorm (Finset.nonempty_range_iff.mpr hn.ne')
  rw [multiplier_norm_product] at hm
  rw [Finset.prod_const_one, hm] at hprod
  exact lt_irrefl _ hprod

private theorem exists_root_free_circle {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n)
    (B : ℝ) :
    ∃ r > B, ∀ z ∈ sphere (0 : ℂ) r, periodicEquation c n z ≠ 0 := by
  let Z := {z : ℂ | periodicEquation c n z = 0}
  have hZclosed : IsClosed Z :=
    isClosed_singleton.preimage (periodicEquation_diff c n).continuous
  have hZdiscrete : IsDiscrete Z := by
    change IsDiscrete {z : ℂ | (f c)^[n] z - z = 0}
    simpa only [sub_eq_zero] using periodic_fiber_discrete hc hn
  have hfin : (closedBall (0 : ℂ) (B + 1) ∩ Z).Finite :=
    ((isCompact_closedBall _ _).inter_right hZclosed).finite
      (hZdiscrete.mono inter_subset_right)
  obtain ⟨r, hr, hr'⟩ := ((hfin.image fun z => ‖z‖).countable.dense_compl ℝ).inter_open_nonempty
    (Ioo B (B + 1)) isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
  refine ⟨r, hr.1, fun z hz he => ?_⟩
  have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  exact hr' ⟨z, ⟨mem_closedBall_zero_iff.mpr (hzr ▸ hr.2.le), he⟩, hzr⟩

private theorem shifted_product_eq_sum (s : Multiset ℂ) (ζ : ℂ) :
    (s.map (fun x => x - ζ)).prod =
      ∑ j ∈ Finset.range (s.card + 1), s.esymm j * (-ζ) ^ (s.card - j) := by
  have h := congrArg (Polynomial.evalRingHom (-ζ)) (Multiset.prod_X_add_C_eq_sum_esymm s)
  simpa [← Multiset.prod_hom', Multiset.map_map, Function.comp_def, sub_eq_add_neg, add_comm]
    using h

theorem unitMultiplierParameters_locally_zero :
    Specs.YeChenExp.UnitProjection.unitMultiplierParameters_locally_zero_type := by
  classical
  intro n ζ hn hζ c₀ hc₀
  obtain ⟨B, hB, hbound⟩ := bounded_iterates (‖c₀‖ + 1) (2 * n)
  obtain ⟨r, hrB, hb⟩ := exists_root_free_circle hc₀ hn B
  obtain ⟨ε, s, hε, hnonzero, hroots, _, hesymm⟩ :=
    periodicRootMoments c₀ 0 r n hc₀ (by linarith) hn hb
  let V := ball c₀ (min ε 1)
  have hV : V ⊆ ball c₀ ε := ball_subset_ball (min_le_left _ _)
  let g (c : ℂ) := (((s c).map fun z => multiplier c n z - ζ)).prod
  refine ⟨min ε 1, g, lt_min hε zero_lt_one, hV.trans hnonzero, ?_, ?_⟩
  · let d := (s c₀).card
    have hdiff : DifferentiableOn ℂ
        (fun c => ∑ j ∈ Finset.range (d + 1),
          ((s c).map (multiplier c n)).esymm j * (-ζ) ^ (d - j)) V :=
      DifferentiableOn.fun_sum fun j _ => ((hesymm j).1.mono hV).mul_const _
    apply hdiff.congr
    intro c hc
    have hcard : ((s c).map (multiplier c n)).card = d := by
      rw [Multiset.card_map, (hroots c (hV hc)).2.2]
    simpa only [hcard, Multiset.map_map, Function.comp_def, g] using
      shifted_product_eq_sum ((s c).map (multiplier c n)) ζ
  · intro c hc
    have hcn : c ≠ 0 := hnonzero (hV hc)
    have hcounts := (hroots c (hV hc)).2.1
    have hmem (z : ℂ) : z ∈ s c ↔ z ∈ ball (0 : ℂ) r ∧ periodicEquation c n z = 0 := by
      by_cases hz : z ∈ ball (0 : ℂ) r
      · have horder := analyticOrder_ne_top (periodicEquation_diff c n)
          (periodicEquation_ne_zero hcn hn) z
        rw [← Multiset.count_pos, (hcounts z).1 hz]
        simp only [hz, true_and]
        rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
          Nat.cast_analyticOrderNatAt horder]
        exact ((periodicEquation_diff c n).analyticAt z).analyticOrderAt_ne_zero
      · simp [hz, ← Multiset.count_pos, (hcounts z).2 hz]
    have hg : g c = 0 ↔ ∃ z ∈ s c, multiplier c n z = ζ := by
      simp only [g, Multiset.prod_eq_zero_iff, Multiset.mem_map, sub_eq_zero]
    rw [hg]
    constructor
    · rintro ⟨_, z, ⟨_, hz⟩, hm⟩
      change (f c)^[n] z = z at hz
      change multiplier c n z = ζ at hm
      have hnorm : ‖c‖ ≤ ‖c₀‖ + 1 := by
        have hc' := (ball_subset_ball (min_le_right ε 1)) hc
        rw [mem_ball, dist_eq_norm] at hc'
        calc
          ‖c‖ = ‖c - c₀ + c₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖c - c₀‖ + ‖c₀‖ := norm_add_le _ _
          _ ≤ ‖c₀‖ + 1 := by linarith
      obtain ⟨k, hk, hsmall⟩ := exists_small_cycle_point (c := c) (z := z) hn (by rw [hm, hζ])
      obtain ⟨t, _, ht, he⟩ := cycle_reach hz hk hn le_rfl
      have hzB := hbound c _ hnorm hsmall t ht
      rw [he, hz] at hzB
      exact ⟨z, (hmem z).2 ⟨mem_ball_zero_iff.mpr (hzB.trans_lt hrB),
        sub_eq_zero.mpr hz⟩, hm⟩
    · rintro ⟨z, hz, hm⟩
      exact ⟨hcn, z, ⟨hn, sub_eq_zero.mp ((hmem z).1 hz).2⟩, hm⟩

theorem unitMultiplierParameters_empty_interior :
    Specs.YeChenExp.UnitProjection.unitMultiplierParameters_empty_interior_type := by
  intro n ζ hn hζ
  let S := unitMultiplierParameters n ζ
  let U := ({0} : Set ℂ)ᶜ
  change interior S = ∅
  by_contra h
  have hSU : S ⊆ U := fun _ hc => hc.1
  have hclosed : U ∩ closure (interior S) ⊆ interior S := by
    rintro c ⟨hc, hcl⟩
    obtain ⟨ε, g, hε, _, hg, hzero⟩ :=
      unitMultiplierParameters_locally_zero n ζ hn hζ c hc
    let V := ball c ε
    have hcV : c ∈ V := mem_ball_self hε
    obtain ⟨b, hbV, hbS⟩ := mem_closure_iff.mp hcl V isOpen_ball hcV
    have hev : ∀ᶠ x in 𝓝 b, g x = 0 := by
      filter_upwards [isOpen_ball.mem_nhds hbV, isOpen_interior.mem_nhds hbS] with x hxV hxS
      exact (hzero x hxV).mp (interior_subset hxS)
    have hvanish := (hg.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball c ε).isPreconnected hbV hev
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds c hε) fun x hx => (hzero x hx).mpr (hvanish hx))
  have hcover : U ⊆ interior S ∪ (closure (interior S))ᶜ := by
    intro c hc
    by_cases hcl : c ∈ closure (interior S)
    · exact Or.inl (hclosed ⟨hc, hcl⟩)
    · exact Or.inr hcl
  have hmeet : (U ∩ interior S).Nonempty := by
    obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr h
    exact ⟨c, hSU (interior_subset hc), hc⟩
  have hconn : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (0 : ℂ)).isPreconnected
  have hfull : U ⊆ interior S := hconn.subset_left_of_subset_union isOpen_interior
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.mpr subset_closure)
    hcover hmeet
  let ρ : ℝ := (Real.exp 1)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (Real.exp_pos _)
  let c : ℂ := (↑(ρ / 2) : ℂ)
  have hcn : c ≠ 0 := by
    change (↑(ρ / 2) : ℂ) ≠ 0
    exact_mod_cast (show ρ / 2 ≠ 0 by linarith)
  have hsmall : ‖c‖ < (Real.exp 1)⁻¹ := by
    change ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
    exact half_lt_self hρ
  obtain ⟨_, z, ⟨_, hz⟩, hm⟩ := interior_subset (hfull (show c ∈ U from hcn))
  change multiplier c n z = ζ at hm
  exact no_unit_multiplier_small hn hcn hsmall hz (by rw [hm, hζ])

end YeChenExp
