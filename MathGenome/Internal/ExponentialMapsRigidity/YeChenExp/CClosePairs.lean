import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CClosePairs
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMoments
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp.CClosePairs
open Specs.YeChenExp.CShiftData
open Specs.YeChenExp.CMomentDef (momentTime)

-- Use the definitions that occur in the Specs when normalizing arithmetic.
local notation "shiftBlock" => Specs.YeChenExp.CShiftData.shiftBlock
local notation "shiftLag" => Specs.YeChenExp.CShiftData.shiftLag
local notation "momentTerm" => Specs.YeChenExp.CMomentDef.momentTerm

theorem closePartners_symmetric {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {L : ℝ} {i j : ℕ}
    (hi : i ∈ shiftMiddle c Γ s g) (hj : j ∈ shiftMiddle c Γ s g) :
    j ∈ closePartners c Γ s g L i ↔ i ∈ closePartners c Γ s g L j := by
  classical
  simp [closePartners, hi, hj, ne_comm, max_comm, min_comm]

theorem momentTerm_mul_eq_zero_of_time_le {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ} {i j : ℕ} {K : ℝ}
    {ξ : Specs.YeChenExp.Base.T}
    (h : momentTime c Γ s g (i + shiftBlock g) ≤ momentTime c Γ s g j) :
    momentTerm c Γ s g U i K ξ * momentTerm c Γ s g U j K ξ = 0 := by
  classical
  unfold Specs.YeChenExp.CMomentDef.momentTerm
  split
  · rename_i hi
    rw [ite_eq_right (fun hj => (not_lt_of_ge (h.trans hj.1)) hi.2), mul_zero]
  · rw [zero_mul]

theorem close_partner_lag_span {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {L : ℝ} {i j k : ℕ} (hdiv : g.d ∣ g.T)
    (hj : j ∈ insert i (closePartners c Γ s g L i))
    (hk : k ∈ insert i (closePartners c Γ s g L i)) :
    shiftLag g (j + shiftBlock g) ≤ shiftLag g (k + shiftBlock g) + 2 * g.T := by
  classical
  have within (q : ℕ) (hq : q ∈ insert i (closePartners c Γ s g L i)) :
      q ≤ i + shiftBlock g ∧ i ≤ q + shiftBlock g := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · omega
    · have h := (Finset.mem_filter.mp hq).2.2.1
      rcases le_total i q with hle | hle
      · rw [max_eq_right hle, min_eq_left hle] at h
        omega
      · rw [max_eq_left hle, min_eq_right hle] at h
        omega
  have hidx : j + shiftBlock g ≤ (k + shiftBlock g) + 2 * shiftBlock g := by
    have hj' := (within j hj).1
    have hk' := (within k hk).2
    omega
  have hmono := Nat.mul_le_mul_right g.d hidx
  simp only [Nat.add_mul, Nat.mul_assoc] at hmono
  have hblock : shiftBlock g * g.d = g.T := Nat.div_mul_cancel hdiv
  rw [hblock] at hmono
  simp only [Specs.YeChenExp.CShiftData.shiftLag, Nat.add_mul] at ⊢
  omega

private theorem closePair_mul_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  apply (hf2.add hg2).mono' (hf.mul hg).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
    nlinarith [sq_nonneg (f x - g x), mul_nonneg (hf0 x) (hg0 x)]

/-- An unordered pair costs at most the sum of its two diagonal terms. -/
theorem diagonal_add_pair_integrals_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (I : Finset ℕ) (P : ℕ → Finset ℕ) (A : ℕ → X → ℝ)
    (hPI : ∀ i ∈ I, P i ⊆ I)
    (hsymm : ∀ i ∈ I, ∀ j ∈ I, j ∈ P i ↔ i ∈ P j)
    (hA : ∀ i ∈ I, Measurable (A i) ∧ (∀ x, 0 ≤ A i x) ∧
      Integrable (fun x => A i x ^ 2) μ)
    {B : ℝ} (hcard : ∀ i ∈ I, ((P i).card : ℝ) ≤ B) :
    (∑ i ∈ I, ∫ x, A i x ^ 2 ∂μ) +
      2 * (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), ∫ x, A i x * A j x ∂μ) ≤
      (1 + B) * (∑ i ∈ I, ∫ x, A i x ^ 2 ∂μ) := by
  classical
  let d : ℕ → ℝ := fun i => ∫ x, A i x ^ 2 ∂μ
  have hd (i : ℕ) : 0 ≤ d i := integral_nonneg fun x => sq_nonneg _
  have hpair (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) :
      2 * (∫ x, A i x * A j x ∂μ) ≤ d i + d j := by
    obtain ⟨him, hi0, hi2⟩ := hA i hi
    obtain ⟨hjm, hj0, hj2⟩ := hA j hj
    have hmul := closePair_mul_integrable him hjm hi0 hj0 hi2 hj2
    have h := integral_mono (hmul.const_mul 2) (hi2.add hj2)
      (fun x => show 2 * (A i x * A j x) ≤ A i x ^ 2 + A j x ^ 2 by
        nlinarith [sq_nonneg (A i x - A j x)])
    simpa only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, integral_const_mul,
      integral_add hi2 hj2, d] using h
  have hswap :
      (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), d j) =
        ∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => j < i), d i := by
    have hfilter (i : ℕ) (hi : i ∈ I) (r : ℕ → Prop) [DecidablePred r] :
        (P i).filter r = I.filter (fun j => j ∈ P i ∧ r j) := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hPI i hi h.1, h⟩, And.right⟩
    calc
      _ = ∑ i ∈ I, ∑ j ∈ I, if j ∈ P i ∧ i < j then d j else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hfilter i hi, Finset.sum_filter]
      _ = ∑ i ∈ I, ∑ j ∈ I, if i ∈ P j ∧ j < i then d i else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hfilter i hi, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [(hsymm i hi j hj).symm]
  have hcost :
      (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), (d i + d j)) ≤
        B * ∑ i ∈ I, d i := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_union]
    · calc
        _ ≤ ∑ _ ∈ P i, d i := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (fun _ _ _ => hd i)
        _ = ((P i).card : ℝ) * d i := by simp
        _ ≤ B * d i := mul_le_mul_of_nonneg_right (hcard i hi) (hd i)
    · rw [Finset.disjoint_left]
      intro j hj hj'
      exact (lt_asymm (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2)
  change (∑ i ∈ I, d i) + _ ≤ (1 + B) * ∑ i ∈ I, d i
  have htwo : 2 * (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j),
        ∫ x, A i x * A j x ∂μ) =
      ∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), 2 * (∫ x, A i x * A j x ∂μ) := by
    simp_rw [Finset.mul_sum]
  rw [htwo]
  calc
    _ ≤ (∑ i ∈ I, d i) + (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), (d i + d j)) :=
      add_le_add_right (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hpair i j hi (hPI i hi (Finset.mem_filter.mp hj).1)) _
    _ ≤ _ := by rw [add_mul, one_mul]; linarith [hcost]

/-- A local multiplicity bound on each dyadic radius band gives a logarithmic
bound on the number of indices, with no injectivity assumption on the marks. -/
theorem card_le_of_dyadic_radius_bounds {ι : Type*} (P : Finset ι) (r : ι → ℝ)
    {lo hi M : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M)
    (hr : ∀ j ∈ P, lo ≤ r j ∧ r j ≤ hi)
    (hfiber : ∀ u : ℝ, 0 < u →
      (((P.filter fun j => u ≤ r j ∧ r j ≤ 2 * u).card) : ℝ) ≤ M) :
    (P.card : ℝ) ≤ M * (Real.logb 2 (hi / lo) + 1) := by
  classical
  let band (j : ι) := ⌊Real.logb 2 (r j / lo)⌋₊
  let N := ⌊Real.logb 2 (hi / lo)⌋₊ + 1
  have base : (1 : ℝ) < 2 := by norm_num
  have hlog {x : ℝ} (hx : lo ≤ x) : 0 ≤ Real.logb 2 (x / lo) :=
    Real.logb_nonneg base ((le_div_iff₀ hlo).2 (by simpa))
  have hmap : Set.MapsTo band (↑P : Set ι) (↑(Finset.range N) : Set ℕ) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := hr j hj
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (Real.logb_le_logb_of_le base
      (div_pos (hlo.trans_le h₁) hlo) (div_le_div_of_nonneg_right h₂ hlo.le)))
  have hcount (k : ℕ) :
      (((P.filter fun j => band j = k).card) : ℝ) ≤ M := by
    let u := lo * (2 : ℝ) ^ k
    have hu : 0 < u := by positivity
    apply le_trans _ (hfiber u hu)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hk⟩ := Finset.mem_filter.mp hj
    have h₁ := (hr j hj).1
    have hx : 0 < r j / lo := div_pos (hlo.trans_le h₁) hlo
    have hleft := Nat.floor_le (hlog h₁)
    have hright := Nat.lt_floor_add_one (Real.logb 2 (r j / lo))
    change band j = k at hk
    change (band j : ℝ) ≤ _ at hleft
    change _ < (band j : ℝ) + 1 at hright
    rw [hk] at hleft hright
    have hₗ := (Real.le_logb_iff_rpow_le base hx).mp hleft
    have hᵤ := (Real.logb_lt_iff_lt_rpow base hx).mp hright
    rw [Real.rpow_natCast] at hₗ
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast, pow_succ] at hᵤ
    have hl := (le_div_iff₀ hlo).mp hₗ
    have hh := (div_lt_iff₀ hlo).mp hᵤ
    exact Finset.mem_filter.mpr ⟨hj, by simpa [u, mul_comm, mul_left_comm, mul_assoc] using hl,
      by simpa [u, mul_comm, mul_left_comm, mul_assoc] using hh.le⟩
  have hN : (N : ℝ) ≤ Real.logb 2 (hi / lo) + 1 := by
    simpa [N] using add_le_add_right (Nat.floor_le (hlog hhi)) (1 : ℝ)
  calc
    (P.card : ℝ) = ∑ k ∈ Finset.range N, (((P.filter fun j => band j = k).card) : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ Finset.range N, M := Finset.sum_le_sum fun k _ => hcount k
    _ = M * N := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN hM

/-- Inject the indices in a band into the lag-count finset from (4.1). -/
theorem shifted_band_card_le {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {P : Finset ℕ} {u v : ℕ} {η M : ℝ}
    (hprog : IsShiftProgression c Γ s g)
    (hM : Specs.YeChenExp.CEnergyDef.ShortIntervalMultiplicityBound
      c Γ s.x s.q s.m s.lo s.hi η M)
    (hu : s.lo ≤ u) (huv : u ≤ v) (hv : v ≤ s.hi)
    (hshort : (v : ℝ) ≤ (1 + η) * (u : ℝ))
    (hindex : ∀ j ∈ P, j + shiftBlock g ≤ g.N)
    (hlag : ∀ j ∈ P, shiftLag g (j + shiftBlock g) ∈ Finset.Icc u v)
    (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ j ∈ P, ‖shiftPoint c s g j - z‖ ≤ 5 *
      Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (j + shiftBlock g))) :
    let ρ := fun j =>
      Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m (shiftLag g (j + shiftBlock g))
    (((P.filter fun j => r ≤ ρ j ∧ ρ j ≤ 2 * r).card) : ℝ) ≤ M := by
  classical
  intro ρ
  let lag := fun j => shiftLag g (j + shiftBlock g)
  let B := (Finset.Icc u v).filter fun t =>
    0 ∈ Specs.YeChenExp.CPuzzleDef.lagPiece c Γ s.x s.q s.m t ∧
      ‖Specs.YeChenExp.CPuzzleDef.lagPoint c s.x s.q t - z‖ ≤ 10 * r ∧
      r ≤ Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m t ∧
      Specs.YeChenExp.CHeightDef.lagRadius c Γ s.x s.q s.m t ≤ 2 * r
  have hmaps : Set.MapsTo lag (↑(P.filter fun j => r ≤ ρ j ∧ ρ j ≤ 2 * r) : Set ℕ)
      (↑B : Set ℕ) := by
    intro j hj
    obtain ⟨hj, hrj₁, hrj₂⟩ := Finset.mem_filter.mp hj
    have hzero := (hprog.2.2.2.2.2.1 _ (hindex j hj)).2.2
    have hdistj := hdist j hj
    change ‖Specs.YeChenExp.CPuzzleDef.lagPoint c s.x s.q (lag j) - z‖ ≤ 5 * ρ j at hdistj
    exact Finset.mem_filter.mpr ⟨hlag j hj, hzero,
      hdistj.trans (by linarith), hrj₁, hrj₂⟩
  have hinj : Function.Injective lag := by
    intro i j h
    change g.t₀ + (i + shiftBlock g) * g.d = g.t₀ + (j + shiftBlock g) * g.d at h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hprog.2.2.1 (Nat.add_left_cancel h))
  exact (Nat.cast_le.mpr (Finset.card_le_card_of_injOn lag hmaps hinj.injOn)).trans
    (hM u v hu huv hv hshort z r hr)

open Specs.YeChenExp.Geometry (IsRiemannComponent green conformalRadius normalizedRiemannPair)
open Specs.YeChenExp.Base (unitDisk)

private theorem component_eq_of_simplyConnected {V : Set ℂ}
    (hV : IsSimplyConnected V) {x : ℂ} (hx : x ∈ V) : connectedComponentIn V x = V :=
  (connectedComponentIn_subset _ _).antisymm
    (hV.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl)

/-- A large extended Green value gives Euclidean proximity at the conformal
radius scale, and comparable radii at both marks. This includes the pole. -/
theorem close_green_distortion :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (V : Set ℂ) (x y : ℂ) (L : ℝ),
        IsOpen V → IsSimplyConnected V → V ≠ univ → x ∈ V → y ∈ V →
        Real.log 2 ≤ L → ENNReal.ofReal L < green V x y →
        a * conformalRadius V x ≤ conformalRadius V y ∧
        conformalRadius V y ≤ C * conformalRadius V x ∧
        ‖x - y‖ ≤ C * Real.exp (-L) * conformalRadius V x := by
  obtain ⟨a, C, ha, hC, hdist⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  refine ⟨min (3 / 4 * a) 1, max C 1, lt_min (by positivity) zero_lt_one,
    zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro V x y L hV hsc hproper hx hy hL hG
  have hcompX := component_eq_of_simplyConnected hsc hx
  have hcompY := component_eq_of_simplyConnected hsc hy
  have hxR := isRiemannComponent_of_domain hV hsc hproper hx
  have hyR := isRiemannComponent_of_domain hV hsc hproper hy
  have hR := conformalRadius_pos hxR
  by_cases hxy : y = x
  · subst y
    exact ⟨mul_le_of_le_one_left hR.le (min_le_right _ _),
      le_mul_of_one_le_left hR.le (le_max_right _ _), by simp; positivity⟩
  let ψ := (normalizedRiemannPair V x).1
  let φ := (normalizedRiemannPair V x).2
  obtain ⟨_, hp, hψ0, _⟩ := normalized_riemann_pair hxR
  rw [hcompX] at hp
  change ψ 0 = x at hψ0
  have hbp : D12Complex.BiholomorphicPair unitDisk V ψ φ := hp
  let w := φ y
  have hw : w ∈ unitDisk := hbp.2.2.2.1 hy
  have hψw : ψ w = y := hbp.2.2.2.2.2 hy
  have hwne : w ≠ 0 := by
    intro h
    exact hxy (by simpa only [h, hψ0] using hψw.symm)
  have hpositive : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hlog : L < -Real.log ‖w‖ := by
    change ENNReal.ofReal L < Specs.YeChenExp.Geometry.green V x y at hG
    unfold Specs.YeChenExp.Geometry.green at hG
    rw [ite_eq_right (not_not.mpr hx), ite_eq_right hxy, ite_eq_left ⟨hxR, hcompX.symm ▸ hy⟩] at hG
    exact lt_of_not_ge fun hab => (not_lt_of_ge (ENNReal.ofReal_le_ofReal hab)) hG
  have hwsmall : ‖w‖ ≤ Real.exp (-L) := by
    rw [← Real.log_le_log_iff hpositive (Real.exp_pos _), Real.log_exp]
    linarith
  have hhalf : Real.exp (-L) ≤ 1 / 2 := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hL)
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] using h
  have hu : Specs.YeChenExp.Base.UnivalentOn unitDisk ψ :=
    ⟨hbp.1, (D12Complex.biholomorphicPair_bijOn _ _ _ _ hbp).1.injOn⟩
  have hz : (0 : ℂ) ∈ Metric.closedBall 0 ((1 / 2 : ℝ) * 1) := by
    apply Metric.mem_closedBall_self
    norm_num
  have hw' : w ∈ Metric.closedBall 0 ((1 / 2 : ℝ) * 1) := by
    simpa using hwsmall.trans hhalf
  obtain ⟨⟨hlow, hupp⟩, hquot⟩ := hdist ψ 0 1 zero_lt_one hu 0 hz w hw'
  have hscDisk : IsSimplyConnected unitDisk := by
    let : ContractibleSpace (↥unitDisk) := Metric.contractibleSpace_ball zero_lt_one
    exact inferInstanceAs (SimplyConnectedSpace (↥unitDisk))
  have hproperDisk : unitDisk ≠ univ := by
    intro h
    have hOne : (1 : ℂ) ∈ unitDisk := h.symm ▸ Set.mem_univ _
    change (1 : ℂ) ∈ Metric.ball 0 1 at hOne
    rw [Metric.mem_ball, dist_zero_right] at hOne
    norm_num at hOne
  have hyR' : IsRiemannComponent V (ψ w) := by simpa only [hψw] using hyR
  have hcov := conformalRadius_covariance (U := unitDisk) (V := V) (x := w) (f := ψ)
    (isRiemannComponent_of_domain Metric.isOpen_ball hscDisk hproperDisk hw) hyR'
  have hphi : D12Complex.IsBiholomorphism (connectedComponentIn unitDisk w)
      (connectedComponentIn V (ψ w)) ψ := by
    rw [hψw, hcompY, component_eq_of_simplyConnected hscDisk hw]
    exact ⟨φ, hbp⟩
  have hRy := hcov hphi
  rw [hψw, conformalRadius_unitDisk hw] at hRy
  change conformalRadius V y = _ at hRy
  have hRx : conformalRadius V x = ‖deriv ψ 0‖ := rfl
  rw [hRx]
  have hfac : 3 / 4 ≤ 1 - ‖w‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hwsmall.trans hhalf)) (norm_nonneg w)]
  have hfac' : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith
  have hdist' := (hquot (Ne.symm hwne)).2
  rw [hψw, hψ0, sub_zero, norm_div] at hdist'
  have hdist'' := (div_le_iff₀ hpositive).mp hdist'
  refine ⟨?_, ?_, ?_⟩
  · rw [hRy]
    have hbound : (3 / 4) * ‖deriv ψ w‖ ≤ ‖deriv ψ w‖ * (1 - ‖w‖ ^ 2) := by
      rw [mul_comm (3 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    refine le_trans ?_ hbound
    calc
      _ ≤ (3 / 4 * a) * ‖deriv ψ 0‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      _ = (3 / 4) * (a * ‖deriv ψ 0‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by norm_num)
  · rw [hRy]
    exact (mul_le_of_le_one_right (norm_nonneg _) hfac').trans
      (hupp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · rw [norm_sub_rev]
    calc
      _ ≤ C * ‖deriv ψ 0‖ * ‖w‖ := hdist''
      _ ≤ max C 1 * ‖deriv ψ 0‖ * Real.exp (-L) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          hwsmall (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Transfer the two intermediate-radius bounds to the scale of a fixed
outer radius. The cutoff constant enforces the distance condition in (4.1). -/
theorem close_partner_radius_bounds {a k C θ C₀ Rₚ R Rq ρ d : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hC : 0 < C)
    (hθ : 0 < θ) (h₀ : 0 < C₀) (hR : 0 ≤ R)
    (hcut : C / (5 * a * k) ≤ C₀)
    (hRlower : a * θ * Rₚ ≤ R) (hRupper : R ≤ Rₚ)
    (hqLower : k * R ≤ Rq) (hqUpper : Rq ≤ C * R)
    (hρLower : a * θ * Rq ≤ ρ) (hρUpper : ρ ≤ Rq)
    (hd : d ≤ C * θ * R / C₀) :
    a * k * θ * R ≤ ρ ∧ ρ ≤ C * R ∧
      a ^ 2 * k * θ ^ 2 * Rₚ ≤ ρ ∧ ρ ≤ C * Rₚ ∧ d ≤ 5 * ρ := by
  have h₁ : a * k * θ * R ≤ ρ := by
    have h := mul_le_mul_of_nonneg_left hqLower (show 0 ≤ a * θ by positivity)
    calc
      _ = a * θ * (k * R) := by ring
      _ ≤ a * θ * Rq := h
      _ ≤ _ := hρLower
  have h₂ : ρ ≤ C * R := hρUpper.trans hqUpper
  have h₃ : a ^ 2 * k * θ ^ 2 * Rₚ ≤ ρ := by
    calc
      _ = a * k * θ * (a * θ * Rₚ) := by ring
      _ ≤ a * k * θ * R := mul_le_mul_of_nonneg_left hRlower (by positivity)
      _ ≤ _ := h₁
  refine ⟨h₁, h₂, h₃, h₂.trans (mul_le_mul_of_nonneg_left hRupper hC.le), ?_⟩
  have hfac : C ≤ 5 * a * k * C₀ := by
    simpa only [mul_comm C₀] using
      (div_le_iff₀ (show 0 < 5 * a * k by positivity)).mp hcut
  have hfac' : C / C₀ ≤ 5 * a * k := (div_le_iff₀ h₀).mpr hfac
  calc
    d ≤ C * θ * R / C₀ := hd
    _ = C / C₀ * (θ * R) := by ring
    _ ≤ (5 * a * k) * (θ * R) := mul_le_mul_of_nonneg_right hfac' (by positivity)
    _ = 5 * (a * k * θ * R) := by ring
    _ ≤ 5 * ρ := mul_le_mul_of_nonneg_left h₁ (by norm_num)

theorem close_pair_moment_scale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (I : Finset ℕ) (P : ℕ → Finset ℕ) (A : ℕ → X → ℝ)
    (hPI : ∀ i ∈ I, P i ⊆ I)
    (hsymm : ∀ i ∈ I, ∀ j ∈ I, j ∈ P i ↔ i ∈ P j)
    (hA : ∀ i ∈ I, Measurable (A i) ∧ (∀ x, 0 ≤ A i x) ∧
      Integrable (fun x => A i x ^ 2) μ)
    {C₁ C₂ θ L : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hθ : 0 < θ) (hL : 1 ≤ L)
    (hcard : ∀ i ∈ I, ((P i).card : ℝ) ≤ C₁ * L)
    (hdiag : (∑ i ∈ I, ∫ x, A i x ^ 2 ∂μ) ≤ C₂ * θ⁻¹ * L) :
    (∑ i ∈ I, ∫ x, A i x ^ 2 ∂μ) +
      2 * (∑ i ∈ I, ∑ j ∈ (P i).filter (fun j => i < j), ∫ x, A i x * A j x ∂μ) ≤
      (1 + C₁) * C₂ * θ⁻¹ * L ^ 2 := by
  have hcoef : 1 + C₁ * L ≤ (1 + C₁) * L := by linarith
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  calc
    _ ≤ (1 + C₁ * L) * (∑ i ∈ I, ∫ x, A i x ^ 2 ∂μ) :=
      diagonal_add_pair_integrals_le μ I P A hPI hsymm hA hcard
    _ ≤ (1 + C₁ * L) * (C₂ * θ⁻¹ * L) :=
      mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ ≤ (1 + C₁) * L * (C₂ * θ⁻¹ * L) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

/-- The dyadic count in the radius band from Appendix C.4 is uniform in the
outer radius and in the shift cutoff parameter (C_0). -/
theorem card_le_log_of_relative_radius_bounds {ι : Type*} {a C M : ℝ}
    (ha : 0 < a) (haC : a ≤ C) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (P : Finset ι) (r : ι → ℝ) {R θ C₀ : ℝ},
        0 < R → 0 < θ → θ ≤ 1 → Real.exp 1 ≤ C₀ →
        (∀ j ∈ P, a * θ ^ 2 * R ≤ r j ∧ r j ≤ C * R) →
        (∀ u : ℝ, 0 < u →
          (((P.filter fun j => u ≤ r j ∧ r j ≤ 2 * u).card) : ℝ) ≤ M) →
        (P.card : ℝ) ≤ K * Real.log (C₀ / θ) := by
  have hC : 0 < C := ha.trans_le haC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (|Real.log (C / a)| + 2) / Real.log 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨M * (K + 1), by positivity, ?_⟩
  intro P r R θ C₀ hR hθ hθ₁ hC₀ hr hfiber
  have hC₀pos : 0 < C₀ := (Real.exp_pos 1).trans_le hC₀
  have hlogC₀ := Real.log_le_log (Real.exp_pos 1) hC₀
  rw [Real.log_exp] at hlogC₀
  have hlogθ := Real.log_nonpos hθ.le hθ₁
  let L := Real.log (C₀ / θ)
  have hL : L = Real.log C₀ - Real.log θ := Real.log_div hC₀pos.ne' hθ.ne'
  have hL₁ : 1 ≤ L := by linarith
  have hLθ : -Real.log θ ≤ L := by linarith
  have hlow : 0 < a * θ ^ 2 * R := by positivity
  have hband : a * θ ^ 2 * R ≤ C * R := by
    have hpow : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ₁
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right ha.le hpow).trans haC) hR.le
  have hcount := card_le_of_dyadic_radius_bounds P r hlow hband hM hr hfiber
  have heq : C * R / (a * θ ^ 2 * R) = (C / a) / θ ^ 2 := by field_simp
  have hlog :
      Real.log (C * R / (a * θ ^ 2 * R)) = Real.log (C / a) - 2 * Real.log θ := by
    rw [heq, Real.log_div (div_pos hC ha).ne' (pow_pos hθ _).ne', Real.log_pow]
    norm_num
  have hnum : Real.log (C / a) - 2 * Real.log θ ≤ (|Real.log (C / a)| + 2) * L := by
    have hlogabs := le_abs_self (Real.log (C / a))
    have habs := le_mul_of_one_le_right (abs_nonneg (Real.log (C / a))) hL₁
    linarith
  have hsum : Real.logb 2 (C * R / (a * θ ^ 2 * R)) + 1 ≤ (K + 1) * L := by
    rw [Real.logb, hlog]
    have hdiv := div_le_div_of_nonneg_right hnum hlog2.le
    have hdiv' : (Real.log (C / a) - 2 * Real.log θ) / Real.log 2 ≤ K * L := by
      dsimp [K]
      convert hdiv using 1
      ring
    rw [add_mul, one_mul]
    exact add_le_add hdiv' hL₁
  exact hcount.trans ((mul_le_mul_of_nonneg_left hsum hM).trans_eq (by ring))

private theorem radius_mono_of_simplyConnected_subset {U V : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hUp : U ≠ univ)
    (hV : IsOpen V) (hVsc : IsSimplyConnected V) (hVp : V ≠ univ)
    (hUV : U ⊆ V) (hz : z ∈ U) :
    conformalRadius U z ≤ conformalRadius V z := by
  have hzV := hUV hz
  have h := conformalRadius_comp_le (f := id)
    (isRiemannComponent_of_domain hU hUsc hUp hz)
    (isRiemannComponent_of_domain hV hVsc hVp hzV)
  rw [id_eq, component_eq_of_simplyConnected hUsc hz,
    component_eq_of_simplyConnected hVsc hzV] at h
  simpa only [deriv_id, norm_one, one_mul] using h ⟨hU, fun _ _ => differentiableAt_id⟩ hUV

/-- The radius comparison of (4.13) from a radius-ratio lower bound on the
two endpoints, valid also when an inclusion is equality. -/
theorem intermediate_radius_bounds {U V W : Set ℂ} {z : ℂ} {a θ : ℝ}
    (hU : IsOpen U) (hUsc : IsSimplyConnected U) (hUp : U ≠ univ)
    (hV : IsOpen V) (hVsc : IsSimplyConnected V) (hVp : V ≠ univ)
    (hW : IsOpen W) (hWsc : IsSimplyConnected W) (hWp : W ≠ univ)
    (hUV : U ⊆ V) (hVW : V ⊆ W) (hz : z ∈ U)
    (hratio : a * θ ≤ conformalRadius U z / conformalRadius W z) :
    a * θ * conformalRadius W z ≤ conformalRadius U z ∧
      conformalRadius U z ≤ conformalRadius V z ∧
      conformalRadius V z ≤ conformalRadius W z := by
  have hRp := conformalRadius_pos (isRiemannComponent_of_domain hW hWsc hWp (hVW (hUV hz)))
  exact ⟨(le_div_iff₀ hRp).mp hratio,
    radius_mono_of_simplyConnected_subset hU hUsc hUp hV hVsc hVp hUV hz,
    radius_mono_of_simplyConnected_subset hV hVsc hVp hW hWsc hWp hVW (hUV hz)⟩

private theorem prefix_energy_le_of_block_bound {P : ℕ → ℝ} {b N : ℕ} {B : ℝ}
    (hP : Monotone P) (hP0 : P 0 = 0) (hb : 0 < b) (hbN : b ≤ N) (hB : 0 ≤ B)
    (hblock : ∀ i, i + b ≤ N → P (i + b) - P i ≤ B) :
    ∀ i ≤ N, P i ≤ ((i : ℝ) / (b : ℝ) + 1) * B := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hbi : b ≤ i
    · have hd : i - b + b = i := Nat.sub_add_cancel hbi
      have hstep := hblock (i - b) (hd.symm ▸ hi)
      rw [hd] at hstep
      have hprev := ih (i - b) (by omega) (by omega)
      rw [Nat.cast_sub hbi, sub_div, div_self hb'.ne'] at hprev
      linarith
    · have hstep := hblock 0 (by simpa using hbN)
      rw [zero_add, hP0, sub_zero] at hstep
      have hdiv : 0 ≤ (i : ℝ) / (b : ℝ) := by positivity
      exact (hP (by omega : i ≤ b)).trans
        (hstep.trans (le_mul_of_one_le_left hB (by linarith)))

/-- A block energy bound and a positive prefix give the short-interval
condition for a group spanning at most (2T). -/
theorem short_lag_interval_of_prefix_energy {P : ℕ → ℝ} {g : ShiftProgression}
    {B X η : ℝ} {i j : ℕ}
    (hP : Monotone P) (hP0 : P 0 = 0) (hT : 0 < g.T) (hd : 0 < g.d)
    (hdiv : g.d ∣ g.T) (hbN : shiftBlock g ≤ g.N)
    (hB : 0 < B) (hη : 0 < η)
    (hblock : ∀ k, k + shiftBlock g ≤ g.N → P (k + shiftBlock g) - P k ≤ B)
    (hi : i ≤ g.N) (hX : X ≤ P i) (hsmall : (1 + 2 / η) * B ≤ X)
    (hspan : shiftLag g j ≤ shiftLag g i + 2 * g.T) :
    (shiftLag g j : ℝ) ≤ (1 + η) * (shiftLag g i : ℝ) := by
  let b := shiftBlock g
  have hbT : b * g.d = g.T := Nat.div_mul_cancel hdiv
  have hb : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hbT
    omega
  have hprefix := prefix_energy_le_of_block_bound hP hP0 hb hbN hB.le hblock i hi
  have hreal : (2 : ℝ) / η ≤ (i : ℝ) / (b : ℝ) := by
    have h := (mul_le_mul_iff_of_pos_right hB).mp (hsmall.trans (hX.trans hprefix))
    linarith
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hiη : 2 * (b : ℝ) ≤ η * (i : ℝ) := by
    have h := (le_div_iff₀ hb').mp hreal
    rw [mul_comm η]
    apply (div_le_iff₀ hη).mp
    calc
      2 * (b : ℝ) / η = (2 / η) * (b : ℝ) := by ring
      _ ≤ _ := h
  have hbT' : (b : ℝ) * (g.d : ℝ) = g.T := by exact_mod_cast hbT
  have hilag : (i : ℝ) * (g.d : ℝ) ≤ shiftLag g i := by
    unfold Specs.YeChenExp.CShiftData.shiftLag
    push_cast
    exact le_add_of_nonneg_left (by positivity)
  have hηlag : 2 * (g.T : ℝ) ≤ η * (shiftLag g i : ℝ) := by
    calc
      _ = (2 * (b : ℝ)) * (g.d : ℝ) := by rw [← hbT']; ring
      _ ≤ (η * (i : ℝ)) * (g.d : ℝ) :=
        mul_le_mul_of_nonneg_right hiη (by positivity)
      _ = η * ((i : ℝ) * (g.d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hilag hη.le
  have hspan' : (shiftLag g j : ℝ) ≤ (shiftLag g i : ℝ) + 2 * (g.T : ℝ) := by
    exact_mod_cast hspan
  rw [add_mul, one_mul]
  linarith

/-- The centered distortion estimate can start in either ordering of the pair. -/
theorem close_green_distortion_either_order :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (V : Set ℂ) (x y : ℂ) (L : ℝ),
        IsOpen V → IsSimplyConnected V → V ≠ univ → x ∈ V → y ∈ V →
        Real.log 2 ≤ L → (ENNReal.ofReal L < green V x y ∨ ENNReal.ofReal L < green V y x) →
        a * conformalRadius V x ≤ conformalRadius V y ∧
        conformalRadius V y ≤ C * conformalRadius V x ∧
        ‖x - y‖ ≤ C * Real.exp (-L) * conformalRadius V x := by
  obtain ⟨a, C, ha, hC, h⟩ := close_green_distortion
  let a' := min a (1 / C)
  let C' := max C (max (1 / a) (C / a))
  have ha' : 0 < a' := lt_min ha (by positivity)
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨a', C', ha', hC', ?_⟩
  intro V x y L ho hs hp hx hy hL hG
  have hx₀ := (conformalRadius_pos (isRiemannComponent_of_domain ho hs hp hx)).le
  rcases hG with hG | hG
  · obtain ⟨hlow, hup, hdist⟩ := h V x y L ho hs hp hx hy hL hG
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hx₀).trans hlow,
      hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx₀),
      hdist.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hx₀)⟩
  · obtain ⟨hlow, hup, hdist⟩ := h V y x L ho hs hp hy hx hL hG
    have hmin : 1 / C * conformalRadius V x ≤ conformalRadius V y := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hup)
    have hmax : conformalRadius V y ≤ 1 / a * conformalRadius V x := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hlow)
    refine ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hx₀).trans hmin,
      hmax.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hx₀), ?_⟩
    rw [norm_sub_rev]
    calc
      _ ≤ C * Real.exp (-L) * conformalRadius V y := hdist
      _ ≤ C * Real.exp (-L) * (1 / a * conformalRadius V x) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = C / a * Real.exp (-L) * conformalRadius V x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
        hx₀

open Specs.YeChenExp.CEnergyDef (ShortIntervalMultiplicityBound)
open Specs.YeChenExp.CHeightDef (lagRadius)

theorem card_le_log_of_short_shifted_lags {a C M : ℝ}
    (ha : 0 < a) (haC : a ≤ C) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
        {η θ C₀ R : ℝ} (P : Finset ℕ) (z : ℂ),
        0 < R → 0 < θ → θ ≤ 1 → Real.exp 1 ≤ C₀ →
        IsShiftProgression c Γ s g →
        ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi η M →
        (∀ j ∈ P, j + shiftBlock g ≤ g.N) →
        (∀ j ∈ P, ∀ k ∈ P, (shiftLag g (j + shiftBlock g) : ℝ) ≤
          (1 + η) * (shiftLag g (k + shiftBlock g) : ℝ)) →
        (∀ j ∈ P, let ρ := lagRadius c Γ s.x s.q s.m (shiftLag g (j + shiftBlock g))
          a * θ ^ 2 * R ≤ ρ ∧ ρ ≤ C * R ∧ ‖shiftPoint c s g j - z‖ ≤ 5 * ρ) →
        (P.card : ℝ) ≤ K * Real.log (C₀ / θ) := by
  classical
  obtain ⟨K, hK, hbound⟩ := card_le_log_of_relative_radius_bounds (ι := ℕ) ha haC hM
  refine ⟨K, hK, ?_⟩
  intro c Γ s g η θ C₀ R P z hR hθ hθ₁ hC₀ hprog hmult hindex hshort hr
  let lag := fun j => shiftLag g (j + shiftBlock g)
  let ρ := fun j => lagRadius c Γ s.x s.q s.m (lag j)
  refine hbound P ρ hR hθ hθ₁ hC₀ (fun j hj => ⟨(hr j hj).1, (hr j hj).2.1⟩) ?_
  intro r hrpos
  by_cases hP : P.Nonempty
  · let Q := P.image lag
    have hQ : Q.Nonempty := hP.image _
    let u := Q.min' hQ
    let v := Q.max' hQ
    obtain ⟨i, hi, hui⟩ := Finset.mem_image.mp (Q.min'_mem hQ)
    obtain ⟨j, hj, hvj⟩ := Finset.mem_image.mp (Q.max'_mem hQ)
    change lag i = u at hui
    change lag j = v at hvj
    have hi' := Finset.mem_Icc.mp (hprog.2.2.2.2.2.1 _ (hindex i hi)).1
    have hj' := Finset.mem_Icc.mp (hprog.2.2.2.2.2.1 _ (hindex j hj)).1
    have hu : s.lo ≤ u := by
      rw [← hui]
      change s.lo ≤ shiftLag g (i + shiftBlock g)
      exact (Nat.le_add_right s.lo _).trans hi'.1
    have hv : v ≤ s.hi := by
      rw [← hvj]
      exact hj'.2
    have huv : u ≤ v := Q.min'_le _ (Q.max'_mem hQ)
    have hratio : (v : ℝ) ≤ (1 + η) * (u : ℝ) := by
      rw [← hui, ← hvj]
      exact hshort j hj i hi
    have hbox (k : ℕ) (hk : k ∈ P) : lag k ∈ Finset.Icc u v :=
      Finset.mem_Icc.mpr ⟨Q.min'_le _ (Finset.mem_image_of_mem lag hk),
        Q.le_max' _ (Finset.mem_image_of_mem lag hk)⟩
    exact shifted_band_card_le hprog hmult hu huv hv hratio hindex hbox z hrpos
      (fun k hk => (hr k hk).2.2)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP, hM]

open Specs.YeChenExp.CPuzzleDef (PuzzleBoundary PuzzleAdmissible PuzzlePieceDefined
  centralPiece centralRadius)

private theorem shiftPiece_domain {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ s.x s.q s.m) (hprog : IsShiftProgression c Γ s g)
    {i : ℕ} (hi : i ≤ g.N) :
    Specs.YeChenExp.CChainDef.IsChainDomain (shiftPiece c Γ s g i) ∧
      shiftMark c s g i ∈ shiftPiece c Γ s g i := by
  obtain ⟨_, hlag, hz⟩ := hprog.2.2.2.2.2.1 i hi
  have hdef := hadm _ hlag
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hdef
  exact ⟨⟨hdom.2.1, hsc, hproper, hz⟩, mem_connectedComponentIn hdef⟩

theorem shiftPiece_antitoneOn {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hΓ : PuzzleBoundary c Γ)
    (hprog : IsShiftProgression c Γ s g) :
    AntitoneOn (shiftPiece c Γ s g) (Set.Iic g.N) := by
  intro i hi j hj hij
  have hlag : shiftLag g i ≤ shiftLag g j := by
    unfold Specs.YeChenExp.CShiftData.shiftLag
    exact Nat.add_le_add_left (Nat.mul_le_mul_right g.d hij) _
  have hdepth : s.m + shiftLag g i ≤ s.m + shiftLag g j := Nat.add_le_add_left hlag _
  have hzeroI := (hprog.2.2.2.2.2.1 i hi).2.2
  have hzeroJ := (hprog.2.2.2.2.2.1 j hj).2.2
  exact puzzlePiece_nested hΓ hdepth ⟨0, hzeroJ, hzeroI⟩

/-- Repeated domain times are allowed. The strict upper endpoint of the
support is what rules out overlap at separation at least one block. -/
theorem momentTerm_mul_eq_zero_of_block_le {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {U : ℝ → Set ℂ} {i j : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ s.x s.q s.m)
    (hstart : PuzzlePieceDefined c Γ (s.m + s.lo) 0) (hprog : IsShiftProgression c Γ s g)
    (hij : i + shiftBlock g ≤ j) (hj : j ≤ g.N)
    (K : ℝ) (ξ : Specs.YeChenExp.Base.T) :
    momentTerm c Γ s g U i K ξ * momentTerm c Γ s g U j K ξ = 0 := by
  have hi := hij.trans hj
  obtain ⟨⟨hoi, hsi, hpi, hzi⟩, _⟩ := shiftPiece_domain hΓ hadm hprog hi
  obtain ⟨⟨hoj, hsj, hpj, hzj⟩, _⟩ := shiftPiece_domain hΓ hadm hprog hj
  have hsub := shiftPiece_antitoneOn hΓ hprog hi hj hij
  have hR := radius_mono_of_simplyConnected_subset hoj hsj hpj hoi hsi hpi hsub hzj
  have hRi := conformalRadius_pos (isRiemannComponent_of_domain hoi hsi hpi hzi)
  have hRj := conformalRadius_pos (isRiemannComponent_of_domain hoj hsj hpj hzj)
  obtain ⟨hstarto, hstarts, hstartp⟩ := puzzlePiece_domain hΓ hstart
  have hR₀ : 0 < centralRadius c Γ (s.m + s.lo) :=
    conformalRadius_pos (isRiemannComponent_of_domain hstarto.2.1 hstarts hstartp
      (mem_connectedComponentIn hstart))
  apply momentTerm_mul_eq_zero_of_time_le
  exact Real.log_le_log (div_pos hR₀ hRi) (div_le_div_of_nonneg_left hR₀.le hRj hR)

private theorem radii_after_shift_in_common_piece {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ s.x s.q s.m) (hprog : IsShiftProgression c Γ s g)
    {i j : ℕ} (hij : i ≤ j) (hji : j ≤ i + shiftBlock g) (hi : i + shiftBlock g ≤ g.N)
    {A θ : ℝ} (hRatio : A * θ ≤ shiftRadiusRatio c Γ s g i (shiftBlock g)) :
    let z := shiftPoint c s g i
    let Rᵢ := conformalRadius (shiftPiece c Γ s g i) z
    let R := conformalRadius (shiftPiece c Γ s g j) z
    let ρ := lagRadius c Γ s.x s.q s.m (shiftLag g (i + shiftBlock g))
    z ∈ shiftPiece c Γ s g j ∧ 0 < Rᵢ ∧ 0 < R ∧
      A * θ * Rᵢ ≤ ρ ∧ ρ ≤ R ∧ R ≤ Rᵢ := by
  intro z Rᵢ R ρ
  have hj := hji.trans hi
  have hi' := hij.trans hj
  have hnested := shiftPiece_antitoneOn hΓ hprog
  have hsub₁ := hnested hj hi hji
  have hsub₂ := hnested hi' hj hij
  obtain ⟨⟨ho₁, hs₁, hp₁, _⟩, hz₁⟩ := shiftPiece_domain hΓ hadm hprog hi
  obtain ⟨⟨ho₂, hs₂, hp₂, _⟩, _⟩ := shiftPiece_domain hΓ hadm hprog hj
  obtain ⟨⟨ho₃, hs₃, hp₃, _⟩, _⟩ := shiftPiece_domain hΓ hadm hprog hi'
  have hz₂ : z ∈ shiftPiece c Γ s g j := hsub₁ hz₁
  have hz₃ : z ∈ shiftPiece c Γ s g i := hsub₂ hz₂
  exact ⟨hz₂, conformalRadius_pos (isRiemannComponent_of_domain ho₃ hs₃ hp₃ hz₃),
    conformalRadius_pos (isRiemannComponent_of_domain ho₂ hs₂ hp₂ hz₂),
    intermediate_radius_bounds ho₁ hs₁ hp₁ ho₂ hs₂ hp₂ ho₃ hs₃ hp₃ hsub₁ hsub₂ hz₁ hRatio⟩

open Specs.YeChenExp.CMomentDef (momentLagGreen)

/-- Apply Koebe in the common puzzle piece, using the endpoint radius
lower bounds from the preceding one-shift estimate. -/
theorem close_partner_radii_in_common_piece {A : ℝ} (hA : 0 < A) :
    ∃ a C C₀min : ℝ, 0 < a ∧ 0 < C ∧ 0 < C₀min ∧
      ∀ {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression}
        {θ C₀ : ℝ} {i j : ℕ},
        let L := Real.log (C₀ / θ)
        let V := shiftPiece c Γ s g (max i j)
        let z := shiftPoint c s g
        let Rᵢ := conformalRadius (shiftPiece c Γ s g i) (z i)
        let R := conformalRadius V (z i)
        let ρ := lagRadius c Γ s.x s.q s.m (shiftLag g (j + shiftBlock g))
        0 < θ → θ ≤ 1 → C₀min ≤ C₀ →
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ s.x s.q s.m →
        IsShiftProgression c Γ s g → i ∈ shiftMiddle c Γ s g →
        j ∈ closePartners c Γ s g L i →
        i + shiftBlock g ≤ g.N → j + shiftBlock g ≤ g.N →
        A * θ ≤ shiftRadiusRatio c Γ s g i (shiftBlock g) →
        A * θ ≤ shiftRadiusRatio c Γ s g j (shiftBlock g) →
        z i ∈ V ∧ z j ∈ V ∧ 0 < Rᵢ ∧
        a * θ * Rᵢ ≤ R ∧ R ≤ Rᵢ ∧
        a * θ * R ≤ ρ ∧ ρ ≤ C * R ∧
        a * θ ^ 2 * Rᵢ ≤ ρ ∧ ρ ≤ C * Rᵢ ∧
        ‖z i - z j‖ ≤ C * θ * R / C₀ ∧ ‖z i - z j‖ ≤ 5 * ρ := by
  obtain ⟨k, C, hk, hC, hdist⟩ := close_green_distortion_either_order
  let a := min A (min (A * k) (A ^ 2 * k))
  let C₀min := max 2 (C / (5 * A * k))
  have ha : 0 < a := lt_min hA (lt_min (by positivity) (by positivity))
  have hC₀min : 0 < C₀min := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨a, C, C₀min, ha, hC, hC₀min, ?_⟩
  intro c Γ s g θ C₀ i j L V z Rᵢ R ρ hθ hθ₁ hcut hΓ hadm hprog hi hj hiN hjN hRi hRj
  have hjI : j ∈ shiftMiddle c Γ s g := (Finset.mem_filter.mp hj).1
  obtain ⟨_, hgap, hgreen⟩ := (Finset.mem_filter.mp hj).2
  have hmaxi : max i j ≤ i + shiftBlock g := by omega
  have hmaxj : max i j ≤ j + shiftBlock g := by omega
  obtain ⟨hzi, hRip, hRp, hRi₁, hRi₂, hRi₃⟩ :=
    radii_after_shift_in_common_piece hΓ hadm hprog (le_max_left i j) hmaxi hiN hRi
  obtain ⟨hzj, _, _, hRj₁, hRj₂, hRj₃⟩ :=
    radii_after_shift_in_common_piece hΓ hadm hprog (le_max_right i j) hmaxj hjN hRj
  obtain ⟨⟨ho, hs, hp, _⟩, _⟩ :=
    shiftPiece_domain hΓ hadm hprog (hmaxi.trans hiN)
  have hgreen' : ENNReal.ofReal L < green V (z i) (z j) ∨
      ENNReal.ofReal L < green V (z j) (z i) := by
    rcases le_total i j with h | h
    · right
      simpa [V, z, Specs.YeChenExp.CMomentDef.momentLagGreen, max_eq_right h, min_eq_left h, hjI,
        Nat.sub_sub_self h] using hgreen
    · left
      simpa [V, z, Specs.YeChenExp.CMomentDef.momentLagGreen, max_eq_left h, min_eq_right h, hi,
        Nat.sub_sub_self h] using hgreen
  have hC₀ : 0 < C₀ := hC₀min.trans_le hcut
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hθ).mpr
      ((mul_le_of_le_one_right (by norm_num) hθ₁).trans ((le_max_left _ _).trans hcut))
  have hexp : Real.exp (-L) = θ / C₀ := by
    simp only [L, Real.exp_neg, Real.exp_log (div_pos hC₀ hθ), inv_div]
  obtain ⟨hk₁, hk₂, hk₃⟩ := hdist V (z i) (z j) L ho hs hp hzi hzj hL hgreen'
  have hdist' : ‖z i - z j‖ ≤ C * θ * R / C₀ := by
    rw [hexp] at hk₃
    exact hk₃.trans_eq (by ring)
  have hRlower : A * θ * Rᵢ ≤ R := hRi₁.trans hRi₂
  obtain ⟨hρ₁, hρ₂, hρ₃, hρ₄, hdist₅⟩ := close_partner_radius_bounds hA hk hC hθ hC₀
    hRp.le ((le_max_right _ _).trans hcut) hRlower hRi₃ hk₁ hk₂ ((mul_le_mul_of_nonneg_left hRj₃ (by positivity)).trans hRj₁) hRj₂ hdist'
  have ha₁ : a ≤ A := min_le_left _ _
  have ha₂ : a ≤ A * k := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ A ^ 2 * k := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hzi, hzj, hRip,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ hθ.le) hRip.le).trans hRlower,
    hRi₃,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₂ hθ.le) hRp.le).trans hρ₁,
    hρ₂,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₃ (sq_nonneg θ)) hRip.le).trans hρ₃,
    hρ₄, hdist', hdist₅⟩

private theorem eventually_close_pair_block_small_for_family {l : Filter ℕ}
    {p : ShiftParameters} {cs : ℕ → ℂ} {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval}
    (h : IsShiftComparisonFamily l p cs Γs S)
    {κ D η : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ n in l,
      (1 + 2 / η) * (D * shiftSigma (cs n) (Γs n) (S n) ^ (1 / 2 : ℝ)) ≤
        κ * shiftEnergy (cs n) (Γs n) (S n) := by
  obtain ⟨hE₀, _, _, _, _, _, hdata, hlim, ho⟩ := h
  let B := (1 + 2 / η) * D
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ : 0 < κ * p.E₀ / B := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    ho.bound hδ] with n hsmall hn
  obtain ⟨_, _, _, _, hE, hEE, hσ⟩ := hdata n
  let E := shiftEnergy (cs n) (Γs n) (S n)
  let θ := shiftTheta p (cs n) (Γs n) (S n)
  let σ := shiftSigma (cs n) (Γs n) (S n)
  have hθ₀ : 0 < θ := div_pos hE (by positivity)
  have hθ₁ : θ ≤ 1 := (div_le_one (show 0 < p.E₀ by positivity)).mpr hEE
  have hsmall' : σ ≤ 1 := hsmall.le
  have hpowers : σ ^ (1 / 2 : ℝ) ≤ σ ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hσ hsmall' (by norm_num)
  change ‖σ ^ (1 / 8 : ℝ)‖ ≤ κ * p.E₀ / B * ‖θ ^ 4‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  have ht : θ ^ 4 ≤ θ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hθ₀.le hθ₁ (show 1 ≤ 4 by decide)
  have hEq : p.E₀ * θ = E := by
    change p.E₀ * (E / p.E₀) = E
    field_simp
  calc
    _ = B * σ ^ (1 / 2 : ℝ) := by dsimp [B, σ]; ring
    _ ≤ B * σ ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left hpowers hB.le
    _ ≤ B * (κ * p.E₀ / B * θ ^ 4) := mul_le_mul_of_nonneg_left hn hB.le
    _ = κ * p.E₀ * θ ^ 4 := by field_simp
    _ ≤ κ * p.E₀ * θ := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = κ * E := by rw [mul_assoc, hEq]

theorem eventually_close_pair_block_small {l : Filter ℕ} {p : ShiftParameters} {c : ℂ}
    {Γ : Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparison l p c Γ S)
    {κ D η : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ n in l,
      (1 + 2 / η) * (D * shiftSigma c Γ (S n) ^ (1 / 2 : ℝ)) ≤
        κ * shiftEnergy c Γ (S n) :=
  eventually_close_pair_block_small_for_family
    (cs := fun _ => c) (Γs := fun _ => Γ) h hκ hD hη

open Specs.YeChenExp.CEnergyDef (EnergyInterval)

private theorem shiftPrefixEnergy_monotone (c : ℂ) (Γ : Set ℂ) (s : ShiftInterval)
    (g : ShiftProgression) : Monotone (shiftPrefixEnergy c Γ s g) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun k _ _ => sq_nonneg (shiftHeight c Γ s g k))

/-- Counts close partners and bounds their contribution to the second moment
in Appendix C.4. -/
theorem comparison_close_pairs_family : comparison_close_pairs_family_type := by
  classical
  intro ε κ D hε hκ hD
  obtain ⟨jM, hjM, hMomBounds⟩ := comparison_moments_family ε κ D hε hκ hD
  obtain ⟨jO, hjO, hOne⟩ := one_shift_family ε κ D hε hκ hD
  refine ⟨min jM jO, lt_min hjM hjO, ?_⟩
  intro E₀ η M hE₀ hη hM
  obtain ⟨CM, hCM, hMom⟩ := hMomBounds E₀ hE₀
  obtain ⟨radiusFactor, _, hRadiusFactor, _, hShift⟩ := hOne E₀ hE₀
  obtain ⟨a, C, C₀min, ha, hC, hC₀min, hRadii⟩ :=
    close_partner_radii_in_common_piece hRadiusFactor
  let C' := max C a
  obtain ⟨K, hK, hCount⟩ :=
    card_le_log_of_short_shifted_lags (a := a) (C := C') (M := M) ha (le_max_right _ _)
      (zero_le_one.trans hM)
  let Cfinal := max C' (max K ((1 + K) * CM))
  refine ⟨C₀min, a, Cfinal, hC₀min, ha,
    hC.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro l p cs Γs S hp hEeq hηeq hMeq hj hcut
  have hηp : 0 < p.η := hηeq ▸ hη
  have hcut' : Real.exp 1 ≤ p.C₀ := hp.2.2.2.2.1
  filter_upwards [hMom l p cs Γs S hp hEeq (hj.trans (min_le_left _ _)),
    hShift l p cs Γs S hp hEeq (hj.trans (min_le_right _ _)),
    eventually_close_pair_block_small_for_family hp hκ hD hηp] with n hMom_n hShift_n hsmall
  intro c Γ s E σ θ L g χ b j₁ j₂ P I z ρ partners hret hprog hcover hχ hI hj₂ hblock henergy
  obtain ⟨hs, hdef, hmult, _, hE, hEupper, hσ⟩ := hp.2.2.2.2.2.2.1 n
  have hs' : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar := hs
  have hstart : PuzzlePieceDefined c Γ (s.m + s.lo) 0 := by
    intro hbad
    exact hdef (puzzleBoundaryAt_mono hs'.1 (show s.m + s.lo ≤ s.m + s.hi by
      have := hs'.2.2.2.1
      omega) hbad)
  have hθ₀ : 0 < θ := div_pos hE (by rw [hEeq]; positivity)
  have hθ₁ : θ ≤ 1 := (div_le_one (by rw [hEeq]; positivity)).mpr hEupper
  have hL : 1 ≤ L := by
    rw [show L = Real.log (p.C₀ / θ) by rfl, ← Real.log_exp 1]
    have hpos : 0 < p.C₀ := (Real.exp_pos _).trans_le hcut'
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hθ₀).mpr
      ((mul_le_of_le_one_right (Real.exp_pos _).le hθ₁).trans hcut'))
  have hmid (i : ℕ) (hi : i ∈ I) : j₁ ≤ i ∧ i ≤ j₂ := by
    have hI' : (shiftMiddle c Γ s g).Nonempty := hI
    exact ⟨by
      simpa only [j₁, Specs.YeChenExp.CShiftData.shiftMiddleFirst, dite_eq_left hI'] using
        I.min'_le i hi, by
      simpa only [j₂, Specs.YeChenExp.CShiftData.shiftMiddleLast, dite_eq_left hI'] using
        I.le_max' i hi⟩
  obtain ⟨_, _, hRatio⟩ := hShift_n g χ hret hprog hcover hχ hI hj₂ hblock henergy
  have hbnd (i : ℕ) (hi : i ∈ I) : i + b ≤ g.N := by
    have := (hmid i hi).2
    omega
  have hri (i : ℕ) (hi : i ∈ I) : radiusFactor * θ ≤ shiftRadiusRatio c Γ s g i b := by
    have hm := hmid i hi
    have hlo : j₁ - b ≤ i := by omega
    have hhi : i ≤ j₂ + b := by omega
    exact (hRatio i hlo hhi).2.2
  have hPI (i : ℕ) (hi : i ∈ I) : partners i ⊆ I :=
    fun _ hj => (Finset.mem_filter.mp hj).1
  have hgeom (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ partners i) :=
    hRadii (c := c) (Γ := Γ) (s := s) (g := g) (i := i) (j := j) hθ₀ hθ₁ hcut
      hs'.1 hs'.2.1 hprog hi hj (hbnd i hi) (hbnd j (hPI i hi hj)) (hri i hi)
      (hri j (hPI i hi hj))
  have hcard (i : ℕ) (hi : i ∈ I) : ((partners i).card : ℝ) ≤ K * L := by
    by_cases hP : (partners i).Nonempty
    · obtain ⟨j, hj⟩ := hP
      have hRip := (hgeom i hi j hj).2.2.1
      apply hCount (partners i) (z i) hRip hθ₀ hθ₁ hcut' hprog
      · simpa only [hMeq, hηeq] using hmult
      · exact fun j hj => hbnd j (hPI i hi hj)
      · intro j hj k hk
        rw [← hηeq]
        have hkI := hPI i hi hk
        have hmk := hmid k hkI
        have hpre := (henergy k (by omega) (by omega)).1
        have hT := hprog.1
        have hd := hprog.2.2.1
        have hdiv := hprog.2.2.2.1
        have hspan := close_partner_lag_span hdiv (Finset.mem_insert_of_mem hj)
          (Finset.mem_insert_of_mem hk)
        have hspan' : shiftLag g (j + b) ≤ shiftLag g (k + b) + 2 * g.T := hspan
        have hpre' : κ * E ≤ P (k + b) :=
          hpre.trans (shiftPrefixEnergy_monotone c Γ s g (Nat.le_add_right _ _))
        exact short_lag_interval_of_prefix_energy (shiftPrefixEnergy_monotone c Γ s g)
          (by simp [Specs.YeChenExp.CShiftData.shiftPrefixEnergy]) hT hd hdiv (by omega)
          (mul_pos hD (Real.rpow_pos_of_pos hσ _)) hηp hblock (hbnd k hkI) hpre' hsmall hspan'
      · intro j hj
        obtain ⟨_, _, _, _, _, _, _, hlo, hup, _, hd⟩ := hgeom i hi j hj
        exact ⟨hlo, hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRip.le),
          by simpa only [norm_sub_rev] using hd⟩
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hK (zero_le_one.trans hL)
  refine ⟨?_, ?_⟩
  · intro i hi
    refine ⟨(hcard i hi).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans hL)), ?_, ?_⟩
    · intro j hj
      obtain ⟨hzi, hzj, hRip, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hgeom i hi j hj
      let V := shiftPiece c Γ s g (max i j)
      have hRpos : 0 ≤ conformalRadius V (z i) :=
        (mul_nonneg (mul_nonneg ha.le hθ₀.le) hRip.le).trans h₁
      have hCW : C ≤ Cfinal := (le_max_left _ _).trans (le_max_left _ _)
      exact ⟨hzi, hzj, h₁, h₂, h₃, h₄.trans (mul_le_mul_of_nonneg_right hCW hRpos), h₅,
        h₆.trans (mul_le_mul_of_nonneg_right hCW hRip.le), h₇.trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW hθ₀.le) hRpos)
            (hC₀min.trans_le hcut).le), h₈⟩
    · exact fun _ hj _ hk => close_partner_lag_span hprog.2.2.2.1 hj hk
  · intro U ν Ω J ω F hU hν
    obtain ⟨hF, _, _, _, hd₁, hd₂⟩ :=
      hMom_n g χ hret hprog hcover hχ hI hj₂ hblock henergy U ν hU hν
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij hgap q
      exact momentTerm_mul_eq_zero_of_block_le hs'.1 hs'.2.1 hstart hprog
        (by omega) (by have := hbnd j hj; omega) q.1 q.2
    · have hM := close_pair_moment_scale ω I partners F hPI
        (fun i hi j hj => closePartners_symmetric hi hj)
        (fun i hi => ⟨(hF i hi).1, (hF i hi).2.1, (hF i hi).2.2.2⟩)
        hK hCM.le hθ₀ hL hcard (hd₁.trans hd₂)
      exact hM.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hθ₀.le)) (sq_nonneg L))

/-- Fixed-map and fixed-boundary specialization of the family estimate. -/
theorem comparison_close_pairs : comparison_close_pairs_type := by
  intro ε κ D E₀ η M hε hκ hD hE₀ hη hM
  obtain ⟨j₀, hj₀, hbounds⟩ := comparison_close_pairs_family ε κ D hε hκ hD
  obtain ⟨C₀min, a, C, hC₀min, ha, hC, hfamily⟩ := hbounds E₀ η M hE₀ hη hM
  refine ⟨j₀, C₀min, a, C, hj₀, hC₀min, ha, hC, ?_⟩
  intro l p c Γ S hcomp hE hη hM hj hcut
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hE hη hM hj hcut

end YeChenExp
