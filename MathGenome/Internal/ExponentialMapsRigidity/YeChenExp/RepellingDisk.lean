import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.RepellingDisk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.UnitProjection
import Mathlib.Analysis.Complex.AbsMax
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Metric Filter Function
open scoped Topology NNReal

namespace YeChenExp

open private periodicEquation_diff analyticOrder_ne_top periodicEquation_ne_zero
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots

/-- A unit complex number is an extreme point of the closed unit disk.
This is the equality case for a finite average, with multiplicities. -/
private theorem eq_of_mem_of_sum_eq_card_mul {m : Multiset ℂ} {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (hnorm : ∀ w ∈ m, ‖w‖ ≤ 1)
    (hsum : m.sum = (m.card : ℂ) * ζ) {w : ℂ} (hw : w ∈ m) : w = ζ := by
  have hζ₀ : ζ ≠ 0 := by
    intro h
    simp [h] at hζ
  let reScaled : ℂ →+ ℝ :=
    Complex.reCLM.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.mulRight ζ⁻¹)
  have hre (x : ℂ) : reScaled x = (x / ζ).re := by
    simp [reScaled, div_eq_mul_inv]
  have hle (x : ℂ) (hx : x ∈ m) : reScaled x ≤ 1 := by
    rw [hre]
    exact (Complex.re_le_norm _).trans (by simpa [norm_div, hζ] using hnorm x hx)
  have hrealSum : (m.map reScaled).sum = (m.card : ℝ) := by
    rw [← map_multiset_sum, hsum, hre, mul_div_cancel_right₀ _ hζ₀]
    simp
  have hsumZero : (m.map (fun x => 1 - reScaled x)).sum = 0 := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, hrealSum]
    simp
  have he := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
    (s := m.map (fun x => 1 - reScaled x))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact sub_nonneg.mpr (hle y hy))
    hsumZero _ (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)
  have hreal : (w / ζ).re = 1 := by
    rw [← hre]
    linarith
  have hn : ‖w / ζ‖ ≤ 1 := by simpa [norm_div, hζ] using hnorm w hw
  have him : (w / ζ).im = 0 := by
    have hs := Complex.sq_norm (w / ζ)
    rw [Complex.normSq_apply, hreal] at hs
    nlinarith [norm_nonneg (w / ζ), sq_nonneg (w / ζ).im]
  have hdiv : w / ζ = 1 := Complex.ext (by simpa using hreal) (by simpa using him)
  simpa using (div_eq_iff hζ₀).mp hdiv

/-- If all multipliers in a holomorphic root cluster lie outside the open
unit disk, then a cluster beginning at one unit multiplier stays there. -/
private theorem cluster_multipliers_eq {c₀ ζ : ℂ} {δ : ℝ} {m : ℂ → Multiset ℂ}
    (hδ : 0 < δ) (hζ : ‖ζ‖ = 1)
    (hcard : ∀ c ∈ ball c₀ δ, (m c).card = (m c₀).card)
    (hbase : ∀ w ∈ m c₀, w = ζ)
    (hnorm : ∀ c ∈ ball c₀ δ, ∀ w ∈ m c, 1 ≤ ‖w‖)
    (hprod : DifferentiableOn ℂ (fun c => (m c).prod) (ball c₀ δ))
    (hsum : DifferentiableOn ℂ (fun c => (m c).sum) (ball c₀ δ)) :
    ∀ c ∈ ball c₀ δ, ∀ w ∈ m c, w = ζ := by
  let P (c : ℂ) := (m c).prod
  let S (c : ℂ) := (m c).sum
  have hc₀ : c₀ ∈ ball c₀ δ := mem_ball_self hδ
  have hrep := Multiset.eq_replicate_card.mpr hbase
  have hP₀ : ‖P c₀‖ = 1 := calc
    ‖P c₀‖ = ‖(Multiset.replicate (m c₀).card ζ).prod‖ :=
      congrArg (fun s : Multiset ℂ => ‖s.prod‖) hrep
    _ = 1 := by simp [norm_pow, hζ]
  have hnormProd (c : ℂ) : ‖P c‖₊ = ((m c).map nnnorm).prod := (m c).nnnorm_prod
  have hnorms (c : ℂ) (hc : c ∈ ball c₀ δ) :
      ∀ v ∈ (m c).map nnnorm, 1 ≤ v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hv
    exact_mod_cast hnorm c hc w hw
  have hP (c : ℂ) (hc : c ∈ ball c₀ δ) : 1 ≤ ‖P c‖ := by
    have hp : 1 ≤ ‖P c‖₊ := hnormProd c ▸ Multiset.one_le_prod_of_one_le (hnorms c hc)
    exact_mod_cast hp
  have hInv : DifferentiableOn ℂ (fun c => (P c)⁻¹) (ball c₀ δ) :=
    hprod.inv (fun c hc => norm_pos_iff.mp (zero_lt_one.trans_le (hP c hc)))
  have hInvMax : IsMaxOn (norm ∘ fun c => (P c)⁻¹) (ball c₀ δ) c₀ := by
    intro c hc
    change ‖(P c)⁻¹‖ ≤ ‖(P c₀)⁻¹‖
    rw [norm_inv, norm_inv, hP₀, inv_one]
    exact inv_le_one_of_one_le₀ (hP c hc)
  have hInvConst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball c₀ δ).isPreconnected isOpen_ball hInv hc₀ hInvMax
  have hunit (c : ℂ) (hc : c ∈ ball c₀ δ) (w : ℂ) (hw : w ∈ m c) : ‖w‖ = 1 := by
    have he : P c = P c₀ := inv_injective (hInvConst hc)
    have hmapProd : ((m c).map nnnorm).prod = 1 := by
      rw [← hnormProd, he]
      exact NNReal.coe_eq_one.mp hP₀
    have hw₁ : ‖w‖₊ = 1 :=
      Multiset.all_one_of_le_one_le_of_prod_eq_one (hnorms c hc) hmapProd _
        (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)
    exact NNReal.coe_eq_one.mpr hw₁
  have hS₀ : S c₀ = ((m c₀).card : ℂ) * ζ := calc
    S c₀ = (Multiset.replicate (m c₀).card ζ).sum := congrArg Multiset.sum hrep
    _ = ((m c₀).card : ℂ) * ζ := by simp [nsmul_eq_mul]
  have hSMax : IsMaxOn (norm ∘ S) (ball c₀ δ) c₀ := by
    intro c hc
    change ‖S c‖ ≤ ‖S c₀‖
    have hmap : (m c).map norm = Multiset.replicate (m c).card (1 : ℝ) :=
      (Multiset.map_congr rfl (hunit c hc)).trans (Multiset.map_const' _ _)
    calc
      ‖S c‖ ≤ ((m c).map norm).sum := norm_multiset_sum_le _
      _ = ‖S c₀‖ := by simp [hmap, hS₀, hζ, hcard c hc]
  have hSConst : EqOn S (const ℂ (S c₀)) (ball c₀ δ) := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball c₀ δ).isPreconnected isOpen_ball hsum hc₀ hSMax
  intro c hc w hw
  exact eq_of_mem_of_sum_eq_card_mul hζ (fun v hv => (hunit c hc v hv).le)
    (calc
      (m c).sum = S c₀ := hSConst hc
      _ = _ := by rw [hS₀, hcard c hc]) hw

/-- An indifferent periodic point in an open set free of attracting parameters
would force its multiplier to occur throughout a parameter neighborhood. -/
private theorem neighborhood_of_unit_multiplier {U : Set ℂ} (hU : IsOpen U)
    (hU₀ : U ⊆ ({0} : Set ℂ)ᶜ)
    (hNoAttract : ∀ c : Parameter, (c : ℂ) ∈ U → ¬ Hyperbolic c)
    {c₀ z₀ : ℂ} (hc₀ : c₀ ∈ U) {n : ℕ} (hz₀ : PeriodicPoint c₀ n z₀)
    (hζ : ‖multiplier c₀ n z₀‖ = 1) :
    c₀ ∈ interior (unitMultiplierParameters n (multiplier c₀ n z₀)) := by
  classical
  let ζ := multiplier c₀ n z₀
  have hc₀ne : c₀ ≠ 0 := hU₀ hc₀
  have hzero : periodicEquation c₀ n z₀ = 0 := sub_eq_zero.mpr hz₀.2
  let F := periodicEquation c₀ n
  have hF := (periodicEquation_diff c₀ n).analyticAt z₀
  have hisol : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ 0 :=
    hF.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => analyticOrder_ne_top (periodicEquation_diff c₀ n)
        (periodicEquation_ne_zero hc₀ne hz₀.1) z₀ (analyticOrderAt_eq_top.mpr h))
  obtain ⟨R, hR, hsmall⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hisol)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hclosed : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hcircle : ∀ z ∈ sphere z₀ r, periodicEquation c₀ n z ≠ 0 := by
    intro z hz
    have hne : z ≠ z₀ := by
      rintro rfl
      exact hr.ne (by simpa using hz)
    exact hsmall (hclosed (sphere_subset_closedBall hz)) hne
  obtain ⟨ε, roots, hε, hnonzero, hroots, _, hesymm⟩ :=
    periodicRootMoments c₀ z₀ r n hc₀ne hr hz₀.1 hcircle
  have hmem (c : ℂ) (hc : c ∈ ball c₀ ε) (z : ℂ) :
      z ∈ roots c ↔ z ∈ ball z₀ r ∧ periodicEquation c n z = 0 := by
    have hcounts := (hroots c hc).2.1
    by_cases hz : z ∈ ball z₀ r
    · rw [← Multiset.count_pos, (hcounts z).1 hz]
      simp only [hz, true_and]
      have horder := analyticOrder_ne_top (periodicEquation_diff c n)
        (periodicEquation_ne_zero (hnonzero hc) hz₀.1) z
      rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
        Nat.cast_analyticOrderNatAt horder]
      exact ((periodicEquation_diff c n).analyticAt z).analyticOrderAt_ne_zero
    · simp [hz, ← Multiset.count_pos, (hcounts z).2 hz]
  have hzMem : z₀ ∈ roots c₀ :=
    (hmem c₀ (mem_ball_self hε) z₀).mpr ⟨mem_ball_self hr, hzero⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds c₀ hε) (hU.mem_nhds hc₀))
  have hδε : ball c₀ δ ⊆ ball c₀ ε := hδsub.trans inter_subset_left
  let m (c : ℂ) := (roots c).map (multiplier c n)
  have hcard (c : ℂ) (hc : c ∈ ball c₀ δ) : (m c).card = (m c₀).card := by
    simp [m, (hroots c (hδε hc)).2.2]
  have hbase (w : ℂ) (hw : w ∈ m c₀) : w = ζ := by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨hzB, hzF⟩ := (hmem c₀ (mem_ball_self hε) z).mp hz
    have he : z = z₀ := by
      by_contra hne
      exact hsmall (hclosed (ball_subset_closedBall hzB)) hne hzF
    subst z
    rfl
  have hnorm (c : ℂ) (hc : c ∈ ball c₀ δ) (w : ℂ) (hw : w ∈ m c) : 1 ≤ ‖w‖ := by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    exact le_of_not_gt (fun hlt => hNoAttract ⟨c, hnonzero (hδε hc)⟩ (hδsub hc).2
      ⟨n, z, ⟨hz₀.1, sub_eq_zero.mp ((hmem c (hδε hc) z).mp hz).2⟩, hlt⟩)
  have hprod : DifferentiableOn ℂ (fun c => (m c).prod) (ball c₀ δ) := by
    apply ((hesymm (m c₀).card).1.mono hδε).congr
    intro c hc
    change (m c).prod = (m c).esymm (m c₀).card
    rw [← hcard c hc, Multiset.esymm, Multiset.powersetCard_self]
    simp
  have hsum : DifferentiableOn ℂ (fun c => (m c).sum) (ball c₀ δ) := by
    apply ((hesymm 1).1.mono hδε).congr
    intro c hc
    change (m c).sum = (m c).esymm 1
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]
  have hconstant := cluster_multipliers_eq hδ hζ hcard hbase hnorm hprod hsum
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds c₀ hδ)
  intro c hc
  have hpos : 0 < (roots c).card := by
    rw [(hroots c (hδε hc)).2.2]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨z₀, hzMem⟩
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  have he := hconstant c hc (multiplier c n z) (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
  exact ⟨hnonzero (hδε hc), z,
    ⟨hz₀.1, sub_eq_zero.mp ((hmem c (hδε hc) z).mp hz).2⟩, he⟩

theorem periodicPoints_repelling_on_disk :
    Specs.YeChenExp.RepellingDisk.periodicPoints_repelling_on_disk_type := by
  intro c₀ R _ hclosure hNoAttract c hc n z hz
  have hsub : ball c₀ R ⊆ ({0} : Set ℂ)ᶜ := ball_subset_closedBall.trans hclosure
  have hle : 1 ≤ ‖multiplier c n z‖ := le_of_not_gt (fun hlt =>
    hNoAttract ⟨c, hsub hc⟩ hc ⟨n, z, hz, hlt⟩)
  refine ⟨hz, lt_of_le_of_ne hle ?_⟩
  intro he
  have hmem := neighborhood_of_unit_multiplier isOpen_ball hsub hNoAttract hc hz he.symm
  rw [unitMultiplierParameters_empty_interior n (multiplier c n z) hz.1 he.symm] at hmem
  exact hmem

end YeChenExp
