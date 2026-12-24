import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FatouComponents
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WanderingData
import Mathlib.MeasureTheory.Measure.OpenPos

open Set Function Filter MeasureTheory D12Complex Metric
open scoped Topology

namespace YeChenExp

theorem wandering_tail : Specs.YeChenExp.WanderingData.wandering_tail_type := by
  intro c z hc hz hinj
  let V := fun j : ℕ => fatouComponent c ((f c)^[j] z)
  have hcomp {i j : ℕ} {w : ℂ} (hi : w ∈ V i) (hj : w ∈ V j) : i = j :=
    hinj ((connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm)
  have hfat (n : ℕ) : (f c)^[n] z ∈ Fatou c := by
    induction n with
    | zero => exact hz
    | succ n ih =>
        rw [iterate_succ_apply']
        exact (Set.ext_iff.mp (preimage_fatou c hc) _).mpr ih
  suffices h : ∃ N : ℕ, ∀ j, 0 ∉ V (j + N) by
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun i j hij => Nat.add_right_cancel (hinj hij), ?_, hN, ?_⟩
    · intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj =>
        hij (Nat.add_right_cancel (hcomp (w := w) hi hj))
    · intro j
      have hs : (f c)^[(j + 1) + N] z = f c ((f c)^[j + N] z) := by
        rw [show (j + 1) + N = (j + N) + 1 by omega, iterate_succ_apply']
      change IsBiholomorphism (V (j + N)) (fatouComponent c ((f c)^[(j + 1) + N] z)) (f c)
      rw [hs]
      apply fatouComponent_biholomorphism c hc _ (hfat (j + N))
      change 0 ∉ fatouComponent c (f c ((f c)^[j + N] z))
      rw [← hs]
      exact hN (j + 1)
  by_cases h : ∃ n, 0 ∈ V n
  · obtain ⟨n, hn⟩ := h
    exact ⟨n + 1, fun j hj => by have he := hcomp hj hn; omega⟩
  · exact ⟨0, fun j hj => h ⟨j + 0, hj⟩⟩

theorem wandering_disks : Specs.YeChenExp.WanderingData.wandering_disks_type := by
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let y := x + ((R / 2 : ℝ) : ℂ)
  have hxy : dist x y = R / 2 := by
    rw [dist_comm, dist_eq_norm, show y - x = ((R / 2 : ℝ) : ℂ) by dsimp [y]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R / 2)]
  refine ⟨x, y, R / 8, R / 8, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro w hw
    exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith)))
  · intro w hw
    apply hball
    apply mem_ball.mpr
    rw [dist_comm x y] at hxy
    linarith [dist_triangle w y x, mem_closedBall.mp hw]
  · refine Set.disjoint_left.mpr fun w hw hxw => ?_
    have hw' := mem_closedBall.mp hw
    rw [dist_comm w x] at hw'
    linarith [dist_triangle x w y, mem_closedBall.mp hxw]

private theorem measurable_pullback_of_measurable {g ν : ℂ → ℂ}
    (hg : Measurable g) (hν : Measurable ν) : Measurable (pullback g ν) :=
  (hν.comp hg).mul
    ((Complex.continuous_conj.measurable.comp (measurable_deriv g)).div (measurable_deriv g))

private theorem pullback_combination (g μ ν : ℂ → ℂ) (a b z : ℂ) :
    pullback g (fun w => a * μ w + b * ν w) z =
      a * pullback g μ z + b * pullback g ν z := by
  simp only [Specs.YeChenExp.Field.pullback]
  ring

private noncomputable def assemble (S : ℕ → Set ℂ) (b : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  open Classical in
  if h : ∃ i, z ∈ S i then b (Classical.choose h) z else 0

private theorem assemble_on {S : ℕ → Set ℂ} (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (b : ℕ → ℂ → ℂ) {i : ℕ} {z : ℂ} (hz : z ∈ S i) : assemble S b z = b i z := by
  classical
  have h : ∃ j, z ∈ S j := ⟨i, hz⟩
  rw [assemble, dite_eq_left h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.mp (hd hne) (Classical.choose_spec h) hz

private theorem assemble_off {S : ℕ → Set ℂ} (b : ℕ → ℂ → ℂ) {z : ℂ}
    (hz : ∀ i, z ∉ S i) : assemble S b z = 0 := by
  classical
  exact dite_eq_right (not_exists.mpr hz)

private theorem measurable_assemble {S : ℕ → Set ℂ} {b : ℕ → ℂ → ℂ}
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hS : ∀ i, MeasurableSet (S i)) (hb : ∀ i, Measurable (b i)) :
    Measurable (assemble S b) := by
  intro t ht
  have heq : assemble S b ⁻¹' t =
      (⋃ i, S i ∩ b i ⁻¹' t) ∪ ((⋃ i, S i)ᶜ ∩ (fun _ => (0 : ℂ)) ⁻¹' t) := by
    ext z
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff]
    constructor
    · intro hz
      by_cases h : ∃ i, z ∈ S i
      · obtain ⟨i, hi⟩ := h
        exact Or.inl ⟨i, hi, assemble_on hd b hi ▸ hz⟩
      · exact Or.inr ⟨h, assemble_off b (not_exists.mp h) ▸ hz⟩
    · rintro (⟨i, hi, ht⟩ | ⟨hn, ht⟩)
      · rwa [assemble_on hd b hi]
      · rwa [assemble_off b (not_exists.mp hn)]
  rw [heq]
  exact (MeasurableSet.iUnion fun i => (hS i).inter (hb i ht)).union
    ((MeasurableSet.iUnion hS).compl.inter (measurable_const ht))

private theorem exists_measurable_inverse {U V : Set ℂ} {F : ℂ → ℂ}
    (h : IsBiholomorphism U V F) :
    ∃ g : ℂ → ℂ, Measurable g ∧ BiholomorphicPair U V F g := by
  classical
  obtain ⟨g, hF, hg, hmap, hgmap, hleft, hright⟩ := h
  let g' := V.piecewise g (fun _ => 0)
  have heq : EqOn g' g V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hgc : ContinuousOn g V := fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt
  refine ⟨g', hgc.measurable_piecewise continuousOn_const hg.1.measurableSet, hF,
    ⟨hg.1, fun z hz => (hg.2 z hz).congr_of_eventuallyEq (heq.eventuallyEq_of_mem
      (hg.1.mem_nhds hz))⟩, hmap, ?_, ?_, ?_⟩
  · intro z hz
    simpa only [heq hz] using hgmap hz
  · intro z hz
    exact (heq (hmap hz)).trans (hleft hz)
  · intro z hz
    exact (congrArg F (heq hz)).trans (hright hz)

private theorem extend_wandering_seed {c : ℂ} (hc : c ≠ 0) {U : ℕ → Set ℂ}
    (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hiso : ∀ j, IsBiholomorphism (U j) (U (j + 1)) (f c))
    {seed : ℂ → ℂ} (hseed : Measurable seed)
    (hbound : ∀ z ∈ U 0, ‖seed z‖ ≤ 1) :
    ∃ (μ : ℂ → ℂ) (β : ℕ → ℂ → ℂ),
      Measurable μ ∧ (∀ z, ‖μ z‖ ≤ 1) ∧ (∀ z, pullback (f c) μ z = μ z) ∧
      EqOn μ seed (U 0) ∧ (∀ j, Measurable (β j)) ∧ β 0 = seed ∧
      (∀ j, EqOn (pullback (f c) (β (j + 1))) (β j) (U j)) ∧
      (∀ z n j, (f c)^[n] z ∈ U j → (∀ k < n, (f c)^[k] z ∉ ⋃ i, U i) →
        μ z = pullback ((f c)^[n]) (β j) z) ∧
      (∀ z, (∀ n : ℕ, (f c)^[n] z ∉ ⋃ i, U i) → μ z = 0) := by
  classical
  choose g hgmeas hg using fun j => exists_measurable_inverse (hiso j)
  let β : ℕ → ℂ → ℂ := Nat.rec seed fun j ν => pullback (g j) ν
  have hβmeas (j : ℕ) : Measurable (β j) := by
    induction j with
    | zero => exact hseed
    | succ j ih => exact measurable_pullback_of_measurable (hgmeas j) ih
  have hβstep (j : ℕ) : EqOn (pullback (f c) (β (j + 1))) (β j) (U j) :=
    (pullback_inverse _ _ _ _ (β j) (β (j + 1)) (hg j)).1
  have hnonderiv (z : ℂ) : deriv (f c) z ≠ 0 :=
    (hasDerivAt_f c z).deriv.symm ▸ f_ne_zero hc z
  have hβnorm (j : ℕ) (z : ℂ) (hz : z ∈ U j) : ‖β j z‖ ≤ 1 := by
    induction j generalizing z with
    | zero => exact hbound z hz
    | succ j ih =>
      have hw := (hg j).2.2.2.1 hz
      have hnorm := norm_pullback (f c) (β (j + 1)) (g j z) (hnonderiv _)
      change ‖pullback (f c) (β (j + 1)) (g j z)‖ = ‖β (j + 1) (f c (g j z))‖ at hnorm
      rw [hβstep j hw, (hg j).2.2.2.2.2 hz] at hnorm
      rw [← hnorm]
      exact ih _ hw
  have hFc : Continuous (f c) := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_f c z).continuousAt
  let T := ⋃ j, U j
  let ν := assemble U β
  have hνmeas : Measurable ν :=
    measurable_assemble hd (fun j => (hg j).1.1.measurableSet) hβmeas
  have hνstep (z : ℂ) (hz : z ∈ T) : f c z ∈ T ∧ pullback (f c) ν z = ν z := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    have hj' := (hg j).2.2.1 hj
    refine ⟨mem_iUnion.mpr ⟨j + 1, hj'⟩, ?_⟩
    rw [show ν z = β j z from assemble_on hd β hj, ← hβstep j hj]
    simp only [Specs.YeChenExp.Field.pullback, show ν (f c z) = β (j + 1) (f c z)
      from assemble_on hd β hj']
  -- Each cell records the first time the orbit reaches the forward union.
  let E := fun n : ℕ => {z | (f c)^[n] z ∈ T ∧ ∀ k < n, (f c)^[k] z ∉ T}
  have hEmeas (n : ℕ) : MeasurableSet (E n) := by
    have hT : MeasurableSet T := MeasurableSet.iUnion fun j => (hg j).1.1.measurableSet
    have hpre (k : ℕ) : MeasurableSet ((f c)^[k] ⁻¹' T) :=
      (hFc.iterate k).measurable hT
    have heq : E n = (f c)^[n] ⁻¹' T ∩ ⋂ k : Fin n, ((f c)^[k.val] ⁻¹' T)ᶜ := by
      ext z
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
      exact and_congr_right fun _ => ⟨fun h k => h k.val k.isLt, fun h k hk => h ⟨k, hk⟩⟩
    rw [heq]
    exact (hpre n).inter (MeasurableSet.iInter fun k => (hpre k.val).compl)
  have hEd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hj.2 i hlt hi.1
    · exact hi.2 j hlt hj.1
  have hEntry {z : ℂ} (h : ∃ n, (f c)^[n] z ∈ T) : ∃ n, z ∈ E n :=
    ⟨Nat.find h, Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩
  let μ := assemble E (fun n => pullback ((f c)^[n]) ν)
  have hμon {n : ℕ} {z : ℂ} (hz : z ∈ E n) : μ z = pullback ((f c)^[n]) ν z :=
    assemble_on hEd _ hz
  have hμoff (z : ℂ) (hz : ∀ n : ℕ, (f c)^[n] z ∉ T) : μ z = 0 :=
    assemble_off _ fun n hn => hz n hn.1
  have hμzero {z : ℂ} (hz : z ∈ T) : μ z = ν z := by
    have hz' : z ∈ E 0 := ⟨hz, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    simp [hμon hz', Specs.YeChenExp.Field.pullback]
  have hμentry (z : ℂ) (n j : ℕ) (hz : (f c)^[n] z ∈ U j)
      (hn : ∀ k < n, (f c)^[k] z ∉ T) : μ z = pullback ((f c)^[n]) (β j) z := by
    rw [hμon (show z ∈ E n from ⟨mem_iUnion.mpr ⟨j, hz⟩, hn⟩)]
    simp only [Specs.YeChenExp.Field.pullback, show ν ((f c)^[n] z) = β j ((f c)^[n] z)
      from assemble_on hd β hz]
  refine ⟨μ, β, measurable_assemble hEd hEmeas
    (fun n => measurable_pullback_of_measurable (hFc.iterate n).measurable hνmeas), ?_,
    ?_, ?_, hβmeas, rfl, hβstep, hμentry, hμoff⟩
  · intro z
    by_cases h : ∃ n, (f c)^[n] z ∈ T
    · obtain ⟨n, hn⟩ := hEntry h
      obtain ⟨j, hj⟩ := mem_iUnion.mp hn.1
      rw [hμentry z n j hj hn.2, norm_pullback _ _ _
        ((iterate_conformal hc n).2 z (mem_univ z))]
      exact hβnorm j _ hj
    · rw [hμoff z (not_exists.mp h), norm_zero]
      exact zero_le_one
  · intro z
    by_cases h : ∃ n, (f c)^[n] z ∈ T
    · obtain ⟨n, hn⟩ := hEntry h
      cases n with
      | zero =>
        have hz : z ∈ T := hn.1
        obtain ⟨hfz, hstep⟩ := hνstep z hz
        rw [hμzero hz, ← hstep]
        simp only [Specs.YeChenExp.Field.pullback, hμzero hfz]
      | succ n =>
        have hfz : f c z ∈ E n := by
          refine ⟨?_, fun k hk => ?_⟩
          · simpa only [iterate_succ_apply] using hn.1
          · simpa only [iterate_succ_apply] using hn.2 (k + 1) (Nat.succ_lt_succ hk)
        rw [hμon hn, iterate_succ]
        have hcomp := pullback_comp univ univ (f c) ((f c)^[n]) ν
          ⟨isOpen_univ, fun w _ => (hasDerivAt_f c w).differentiableAt⟩
          (iterate_conformal hc n).1 (mapsTo_univ _ _) (mem_univ z)
        change pullback ((f c)^[n] ∘ f c) ν z =
          pullback (f c) (pullback ((f c)^[n]) ν) z at hcomp
        rw [hcomp]
        simp only [Specs.YeChenExp.Field.pullback, hμon hfz]
    · have hfz (n : ℕ) : (f c)^[n] (f c z) ∉ T := by
        rw [← iterate_succ_apply]
        exact (not_exists.mp h) _
      simp only [Specs.YeChenExp.Field.pullback, hμoff z (not_exists.mp h), hμoff _ hfz, zero_mul]
  · intro z hz
    exact (hμzero (mem_iUnion.mpr ⟨0, hz⟩)).trans (assemble_on hd β hz)

private theorem constant_zero_on_disk {μ : ℂ → ℂ} (hμ : μ =ᵐ[planeArea] 0)
    {x a : ℂ} {r : ℝ} (hr : 0 < r) (heq : EqOn μ (fun _ => a) (closedBall x r)) :
    a = 0 := by
  by_contra hne
  have hnull := ae_iff.mp hμ
  have hle : ball x r ⊆ {z | ¬ μ z = (0 : ℂ)} := by
    intro z hz
    change μ z ≠ 0
    rwa [heq (ball_subset_closedBall hz)]
  have hzero := measure_mono_null hle hnull
  exact (measure_ball_pos planeArea x hr).ne' hzero

theorem wandering_coefficients :
    Specs.YeChenExp.WanderingData.wandering_coefficients_type := by
  intro c U hc hd hiso x y r s hr hs A B hA hB hAB
  let seed (D : Set ℂ) := D.indicator (fun _ => (1 : ℂ))
  have hseed (D : Set ℂ) (hD : MeasurableSet D) : Measurable (seed D) :=
    measurable_const.indicator hD
  have hseedbound (D : Set ℂ) (z : ℂ) : ‖seed D z‖ ≤ 1 := by
    by_cases hz : z ∈ D <;> simp [seed, hz]
  obtain ⟨μ₁, β₁, hm₁, hn₁, hi₁, hμ₁, hb₁, hβ₁, ht₁, he₁, hz₁⟩ :=
    extend_wandering_seed hc hd hiso (hseed A isClosed_closedBall.measurableSet)
      (fun z _ => hseedbound A z)
  obtain ⟨μ₂, β₂, hm₂, hn₂, hi₂, hμ₂, hb₂, hβ₂, ht₂, he₂, hz₂⟩ :=
    extend_wandering_seed hc hd hiso (hseed B isClosed_closedBall.measurableSet)
      (fun z _ => hseedbound B z)
  have hseedval (D : Set ℂ) (a z : ℂ) :
      a * seed D z = D.indicator (fun _ => a) z := by
    by_cases hz : z ∈ D <;> simp [seed, hz]
  refine ⟨μ₁, μ₂, ?_, ?_⟩
  · intro a b
    refine ⟨(measurable_const.mul hm₁).add (measurable_const.mul hm₂), ?_, ?_, ?_,
      fun j z => a * β₁ j z + b * β₂ j z,
      fun j => (measurable_const.mul (hb₁ j)).add (measurable_const.mul (hb₂ j)),
      ?_, ?_, ?_, ?_⟩
    · intro z
      calc
        ‖a * μ₁ z + b * μ₂ z‖ ≤ ‖a * μ₁ z‖ + ‖b * μ₂ z‖ := norm_add_le _ _
        _ ≤ ‖a‖ + ‖b‖ := by
          rw [norm_mul, norm_mul]
          simpa only [mul_one] using
            add_le_add (mul_le_mul_of_nonneg_left (hn₁ z) (norm_nonneg a))
              (mul_le_mul_of_nonneg_left (hn₂ z) (norm_nonneg b))
    · exact Eventually.of_forall fun z => by
        change pullback (f c) (fun w => a * μ₁ w + b * μ₂ w) z = a * μ₁ z + b * μ₂ z
        rw [pullback_combination, hi₁ z, hi₂ z]
    · intro z hz
      change a * μ₁ z + b * μ₂ z = A.indicator (fun _ => a) z + B.indicator (fun _ => b) z
      rw [hμ₁ hz, hμ₂ hz, hseedval, hseedval]
    · intro z _
      change a * β₁ 0 z + b * β₂ 0 z = A.indicator (fun _ => a) z + B.indicator (fun _ => b) z
      rw [hβ₁, hβ₂, hseedval, hseedval]
    · intro j z hz
      change pullback (f c) (fun w => a * β₁ (j + 1) w + b * β₂ (j + 1) w) z =
        a * β₁ j z + b * β₂ j z
      rw [pullback_combination, ht₁ j hz, ht₂ j hz]
    · intro z n j hz hn
      change a * μ₁ z + b * μ₂ z = pullback ((f c)^[n]) (fun w => a * β₁ j w + b * β₂ j w) z
      rw [pullback_combination, he₁ z n j hz hn, he₂ z n j hz hn]
    · intro z hz
      simp [hz₁ z hz, hz₂ z hz]
  · intro a b hab
    refine ⟨constant_zero_on_disk (x := x) hab hr ?_, constant_zero_on_disk (x := y) hab hs ?_⟩
    · intro z hz
      change z ∈ A at hz
      have hn : z ∉ B := fun hw => Set.disjoint_left.mp hAB hz hw
      change a * μ₁ z + b * μ₂ z = a
      rw [hμ₁ (hA hz), hμ₂ (hA hz)]
      simp [seed, hz, hn]
    · intro z hz
      change z ∈ B at hz
      have hn : z ∉ A := fun hw => Set.disjoint_left.mp hAB hw hz
      change a * μ₁ z + b * μ₂ z = b
      rw [hμ₁ (hB hz), hμ₂ (hB hz)]
      simp [seed, hz, hn]

end YeChenExp
