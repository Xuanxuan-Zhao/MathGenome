import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLocalTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLimconv
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReverse
import Mathlib.Topology.Order.LiminfLimsup
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineLocalTransfer

open AffineConvolutionsSpec (reverseCoefficient unitPhase)
open private Q_nonneg mean_nonneg mean_mono cube_mean mass_bounds A_bounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLimconv

private theorem Q_bounds {s m : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) {R : ℝ} (hR : 2 ≤ R) :
    0 ≤ Q s m b R ∧ Q s m b R ≤ 2 := by
  refine ⟨Q_nonneg hs hb hR, limsup_le_of_le ?_ ?_⟩
  · apply isCoboundedUnder_le_of_le
    intro x
    rw [← cube_mean]
    exact mean_nonneg hR fun n => (A_bounds (m := m) hs hb n).1
  · filter_upwards [mass_bounds hR] with x hx
    rw [← cube_mean]
    exact (mean_mono hR fun n _ => (A_bounds (m := m) hs hb n).2).trans hx.2

private theorem liminf_bounds {ι : Type*} {l : Filter ι} [NeBot l] {a : ι → ℝ}
    (ha : ∀ᶠ i in l, 0 ≤ a i ∧ a i ≤ 2) :
    0 ≤ liminf a l ∧ liminf a l ≤ 2 := by
  have h₀ := ha.mono fun _ h => h.1
  have h₂ := ha.mono fun _ h => h.2
  exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l h₂) h₀,
    liminf_le_of_frequently_le h₂.frequently (isBoundedUnder_of_eventually_ge h₀)⟩

private theorem eventually_Q_bounds {s : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) (m : ℕ) :
    ∀ᶠ R : ℝ in atTop, 0 ≤ Q s m b R ∧ Q s m b R ≤ 2 :=
  (eventually_ge_atTop 2).mono fun _ hR => Q_bounds hs hb hR

private theorem u_bounds {s : ℕ} (hs : 0 < s) {b : ArithmeticSequence}
    (hb : OneBounded b) (m : ℕ) : 0 ≤ u s m b ∧ u s m b ≤ 2 :=
  liminf_bounds (eventually_Q_bounds hs hb m)

/-- Pass a comparison through a lower limit on a common filter. -/
private theorem map_liminf_le {ι : Type*} {l : Filter ι} [NeBot l] {a b : ι → ℝ}
    (ha : ∀ᶠ i in l, 0 ≤ a i ∧ a i ≤ 2) (hb : ∀ᶠ i in l, 0 ≤ b i ∧ b i ≤ 2)
    {F G : ℝ → ℝ} (hF : Monotone F) (hG : Monotone G)
    (hcF : Continuous F) (hcG : Continuous G)
    (hle : ∀ᶠ i in l, F (a i) ≤ G (b i)) :
    F (liminf a l) ≤ G (liminf b l) := by
  have ha₂ := ha.mono fun _ h => h.2
  have ha₀ := ha.mono fun _ h => h.1
  have hb₂ := hb.mono fun _ h => h.2
  have hb₀ := hb.mono fun _ h => h.1
  rw [hF.map_liminf_of_continuousAt a hcF.continuousAt
        (isCoboundedUnder_ge_of_eventually_le l ha₂) (isBoundedUnder_of_eventually_ge ha₀),
      hG.map_liminf_of_continuousAt b hcG.continuousAt
        (isCoboundedUnder_ge_of_eventually_le l hb₂) (isBoundedUnder_of_eventually_ge hb₀)]
  exact liminf_le_liminf hle
    (isBoundedUnder_of_eventually_ge (ha₀.mono fun _ h => hF h))
    (isCoboundedUnder_ge_of_eventually_le l (hb₂.mono fun _ h => hG h))

private theorem tendsto_divisor_tail (c : ℕ → ℝ) :
    Tendsto (fun D : ℕ => ∑' d : ℕ, if D < d then c d else 0) atTop (𝓝 0) := by
  have hcut : Tendsto (fun D : ℕ => Finset.range (D + 1)) atTop atTop :=
    tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  refine ((tendsto_tsum_compl_atTop_zero c).comp hcut).congr fun D => ?_
  change (∑' d : ({d : ℕ | d ∉ Finset.range (D + 1)} : Set ℕ), c d) = _
  rw [tsum_subtype]
  simp only [Set.indicator, Set.mem_ofPred_eq, Finset.mem_range, not_lt, Nat.succ_le_iff]

theorem affine_local_transfer : AffineLocalTransferSpec.affineLocalTransferStatement := by
  intro s hs b hb hmul hdeficit hlocal
  let v := unitPhase b
  let c (d : ℕ) := ‖reverseCoefficient b d‖ / (d : ℝ)
  let T (D : ℕ) := ∑' d : ℕ, if D < d then c d else 0
  have hv : OneBounded v := fun n hn =>
    (AffineUnitPhase.norm_unitPhase b hb hmul n hn).le
  have hc : Summable c := by
    apply (summable_nat_add_iff (f := c) 1).mp
    simpa only [c, Nat.cast_add, Nat.cast_one] using
      (AffineReverse.reverse_convolution b hb hmul hdeficit).2.2
  have hs₀ : 0 < s := by omega
  obtain ⟨K, hK, hconv⟩ := AffineLimconv.affine_limconv s hs
  let p : ℕ := 2 ^ s
  let r : ℝ := ((2 : ℝ) ^ s)⁻¹
  have hp : p ≠ 0 := by positivity
  have hr : 0 < r := by positivity
  -- The positive part extends both powers monotonically to the real line.
  let F (x : ℝ) := (max 0 x) ^ p
  have hF : Monotone F := fun _ _ h =>
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) _
  have hcF : Continuous F := (continuous_const.max continuous_id).pow p
  let L := liminf (fun m : ℕ => u s m v) atTop
  have hL : 0 ≤ L := (liminf_bounds (Eventually.of_forall (u_bounds hs₀ hv))).1
  have htail (D : ℕ) (hD : 0 < D) : L ^ p ≤ K * T D := by
    let S := ∑ d ∈ Finset.Icc 1 D, c d
    let G (x : ℝ) := K * (S * (max 0 x) ^ r + T D)
    have hS : 0 ≤ S := Finset.sum_nonneg fun d _ => by dsimp [c]; positivity
    have hG : Monotone G := fun _ _ h =>
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl h) hr.le) hS) _) hK.le
    have hcG : Continuous G := continuous_const.mul
      ((continuous_const.mul ((Real.continuous_rpow_const hr.le).comp
        (continuous_const.max continuous_id))).add continuous_const)
    have hR (m : ℕ) (hm : 0 < m) : F (u s (D.factorial * m) v) ≤ G (u s m b) := by
      apply map_liminf_le (eventually_Q_bounds hs₀ hv (D.factorial * m))
        (eventually_Q_bounds hs₀ hb m) hF hG hcF hcG
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      simpa only [F, G, max_eq_right (Q_nonneg hs₀ hv hR),
        max_eq_right (Q_nonneg hs₀ hb hR)] using hconv b hb hmul hc D m hD hm R hR
    have houter := map_liminf_le
      (Eventually.of_forall fun m => u_bounds hs₀ hv (D.factorial * m))
      (Eventually.of_forall (u_bounds hs₀ hb)) hF hG hcF hcG
      ((eventually_ge_atTop (1 : ℕ)).mono fun m hm => hR m hm)
    have hscale : Tendsto (fun m : ℕ => D.factorial * m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (Nat.factorial_pos D)) tendsto_id
    have hsub : L ≤ liminf (fun m : ℕ => u s (D.factorial * m) v) atTop := by
      exact hscale.liminf_le_liminf_comp
        (isCoboundedUnder_ge_of_le _ fun m => (u_bounds hs₀ hv m).2)
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun m => (u_bounds hs₀ hv m).1))
    change liminf (fun m : ℕ => u s m b) atTop = 0 at hlocal
    have h := (hF hsub).trans houter
    rw [hlocal] at h
    simpa only [F, G, max_eq_right hL, max_self, Real.zero_rpow hr.ne', mul_zero,
      zero_add] using h
  have hzero : L ^ p ≤ 0 :=
    ge_of_tendsto (by simpa only [mul_zero] using (tendsto_divisor_tail c).const_mul K)
      ((eventually_ge_atTop (1 : ℕ)).mono fun D hD => htail D hD)
  exact (pow_eq_zero_iff hp).mp (le_antisymm hzero (pow_nonneg hL p))

end OrdinaryV89.AffineLocalTransfer
