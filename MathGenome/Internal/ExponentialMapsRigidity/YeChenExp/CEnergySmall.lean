import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergySmall
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPacking
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CManyShifts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMiddle
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set D12Complex Asymptotics
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open CShiftData CEnergySmall
open Specs.YeChenExp.Geometry (conformalRadius IsRiemannComponent)
open private shift_lag_data shift_piece_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
open private piece_riemann central_defined_mono central_nested from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSpacing
open private maxHeight_le_sigma from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression

private theorem radius_le_of_subset {U V : Set ℂ} {x : ℂ}
    (hU : IsRiemannComponent U x) (hV : IsRiemannComponent V x)
    (hsub : connectedComponentIn U x ⊆ connectedComponentIn V x) :
    conformalRadius U x ≤ conformalRadius V x := by
  simpa only [id_eq, deriv_id, norm_one, one_mul] using
    conformalRadius_comp_le (f := id) hU hV
      ⟨hU.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩ hsub

private theorem chart_norm_bound {V : Set ℂ} {x y : ℂ} {ψ φ : ℂ → ℂ} {u : ℝ}
    (hV : IsRiemannComponent V x) (hconn : connectedComponentIn V x = V)
    (hpair : BiholomorphicPair Base.unitDisk V ψ φ) (hψ : ψ 0 = x) (hy : y ∈ V)
    (hu : 0 < u) (hG : ENNReal.ofReal u ≤ Geometry.green V x y) :
    ‖φ y‖ ≤ Real.exp (-u) := by
  by_cases hxy : y = x
  · have hφ := hpair.2.2.2.2.1 (show (0 : ℂ) ∈ Base.unitDisk by simp [Base.unitDisk, Base.disk])
    rw [hψ] at hφ
    simp [hxy, hφ, (Real.exp_pos _).le]
  have hp : 0 < ‖φ y‖ := norm_pos_iff.mpr fun hzero =>
    hxy (by rw [← hpair.2.2.2.2.2 hy, hzero, hψ])
  rw [planeGreenExtended_eq_riemann hV (by simpa only [hconn] using hpair) hψ
    (by rwa [hconn]) hxy, ENNReal.ofReal_le_ofReal_iff'] at hG
  have hG := hG.resolve_right hu.not_ge
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem packed_shifts {a B C₀ θ : ℝ} {K : ℕ}
    {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval} {g : ShiftProgression} {χ : ShiftCharts}
    {η M : ℝ} (hpack : ∀ (x : ℂ) (q m lo hi lo' hi' : ℕ)
            (η θ C₀ : ℝ) (V : Set ℂ) (S : Finset ℕ) (ψ φ : ℂ → ℂ),
            0 < η → ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
            lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi →
            (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
            S ⊆ Finset.Icc lo' hi' →
            IsOpen V → IsSimplyConnected V → V ≠ univ →
            BiholomorphicPair Base.unitDisk V ψ φ →
            0 < θ → θ ≤ 1 → Real.exp 1 ≤ C₀ →
            (∀ t ∈ S, 0 ∈ lagPiece c Γ x q m t ∧ lagPoint c x q t ∈ V ∧
              a * θ * conformalRadius V (lagPoint c x q t) ≤ lagRadius c Γ x q m t ∧
              lagRadius c Γ x q m t ≤ conformalRadius V (lagPoint c x q t)) →
            (∀ t ∈ S, ‖φ (lagPoint c x q t)‖ ≤ 1 - (a / (1 + a)) * θ) →
            (S.card : ℝ) ≤ B * θ⁻¹ ^ 3 * Real.log (C₀ / θ))
    (ha : 0 < a) (hη : 0 < η) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hC₀ : Real.exp 1 ≤ C₀) (hKE : θ ≤ shiftEnergy c Γ s) (hK : 1 ≤ K)
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hm : ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi η M)
    (hg : IsShiftProgression c Γ s g) (hχ : IsShiftChartFamily c Γ s g χ)
    (hshort : ∀ i j, shiftMiddleFirst c Γ s g - shiftBlock g ≤ i → i ≤ j →
        j ≤ g.N → j - i ≤ (K + 2) * shiftBlock g →
          (shiftLag g j : ℝ) ≤ (1 + η) * shiftLag g i)
    (hshift : ∀ k, 1 ≤ k → k ≤ K →
      shiftMiddleFirst c Γ s g + shiftOffset g k ≤ g.N ∧
      ENNReal.ofReal (a * shiftEnergy c Γ s) ≤
        shiftGreen c Γ s g (shiftMiddleFirst c Γ s g) (shiftOffset g k) ∧
      a * θ ≤ shiftRadiusRatio c Γ s g (shiftMiddleFirst c Γ s g) (shiftOffset g k)) :
    (K : ℝ) ≤ B * θ⁻¹ ^ 3 * Real.log (C₀ / θ) := by
  classical
  let i := shiftMiddleFirst c Γ s g
  let j := i + shiftOffset g K
  let lag := fun k => shiftLag g (i + shiftOffset g k)
  let V := shiftPiece c Γ s g i
  have hj : j ≤ g.N := (hshift K hK le_rfl).1
  have hij : i ≤ j := Nat.le_add_right _ _
  have hi := hij.trans hj
  have hlag : StrictMono (shiftLag g) := fun k l h =>
    Nat.add_lt_add_left ((Nat.mul_lt_mul_right hg.2.2.1).2 h) _
  have hb : 0 < shiftBlock g := Nat.div_pos (Nat.le_of_dvd hg.1 hg.2.2.2.1) hg.2.2.1
  have hmono : StrictMono lag := fun k l h =>
    hlag (Nat.add_lt_add_left ((Nat.mul_lt_mul_right hb).2 h) _)
  obtain ⟨hVo, hVs, hVp, hVzero, hVx, _, hilag⟩ := shift_lag_data he hg hi
  have hconn : ∀ z ∈ V, connectedComponentIn V z = V := fun z hz =>
    (connectedComponentIn_subset _ _).antisymm
      (hVs.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hz subset_rfl)
  have hV : ∀ z ∈ V, IsRiemannComponent V z := by
    intro z hz
    exact ⟨hVo, hz, by rwa [hconn z hz], by rwa [hconn z hz]⟩
  have hp := (hχ.1 i hi).1
  have hψ := (hχ.1 i hi).2
  let S := (Finset.Icc 1 K).map ⟨lag, hmono.injective⟩
  have hcard : S.card = K := by simp [S, Nat.card_Icc]
  have hmem : ∀ t ∈ S, ∃ k, 1 ≤ k ∧ k ≤ K ∧ lag k = t := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, rfl⟩
  have hshort' : (shiftLag g j : ℝ) ≤ (1 + η) * shiftLag g i := by
    apply hshort i j (Nat.sub_le ..) hij hj
    simpa [j, shiftOffset, CShiftData.shiftOffset] using Nat.mul_le_mul_right (shiftBlock g) (show K ≤ K + 2 by omega)
  have hpack' := hpack s.x s.q s.m s.lo s.hi (shiftLag g i) (shiftLag g j)
    η θ C₀ V S (χ.forward i) (χ.inverse i) hη hm (Finset.mem_Icc.mp hilag).1
    (hlag.monotone hij) (Finset.mem_Icc.mp (shift_lag_data he hg hj).2.2.2.2.2.2).2
    hshort' ?_ hVo hVs hVp hp hθ hθ₁ hC₀ ?_ ?_
  · simpa only [hcard] using hpack'
  · intro t ht
    obtain ⟨k, _, hk, rfl⟩ := hmem t ht
    exact Finset.mem_Icc.mpr ⟨hlag.monotone (Nat.le_add_right _ _), hmono.monotone hk⟩
  · intro t ht
    obtain ⟨k, hk₁, hk, rfl⟩ := hmem t ht
    obtain ⟨hn, _, hr⟩ := hshift k hk₁ hk
    let u := i + shiftOffset g k
    obtain ⟨hUo, hUs, hUp, hUzero, hx, _, _⟩ := shift_lag_data he hg hn
    have hsub := shift_piece_nested he.1 (Nat.le_add_right i (shiftOffset g k)) hVzero hUzero
    have hxV := hsub hx
    have hconnU := (connectedComponentIn_subset _ _).antisymm
      (hUs.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl)
    have hU : IsRiemannComponent (shiftPiece c Γ s g u) (shiftMark c s g u) :=
      ⟨hUo, hx, by rwa [hconnU], by rwa [hconnU]⟩
    have hpos := conformalRadius_pos (hV _ hxV)
    refine ⟨hUzero, hxV, (le_div_iff₀ hpos).mp hr, radius_le_of_subset hU (hV _ hxV) ?_⟩
    change connectedComponentIn (shiftPiece c Γ s g u) (shiftMark c s g u) ⊆
      connectedComponentIn V (shiftMark c s g u)
    rwa [hconnU, hconn _ hxV]
  · intro t ht
    obtain ⟨k, hk₁, hk, rfl⟩ := hmem t ht
    obtain ⟨hn, hG, _⟩ := hshift k hk₁ hk
    obtain ⟨_, _, _, hz, hx, _, _⟩ := shift_lag_data he hg hn
    have hxV := shift_piece_nested he.1 (Nat.le_add_right i (shiftOffset g k)) hVzero hz hx
    have hG' : ENNReal.ofReal (a * θ) ≤ Geometry.green V (shiftMark c s g i)
        (shiftMark c s g (i + shiftOffset g k)) := by
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKE ha.le)).trans
        (by simpa only [shiftGreen, CShiftData.shiftGreen, ite_eq_left hn] using hG)
    refine (chart_norm_bound (hV _ hVx) (hconn _ hVx) hp hψ hxV (mul_pos ha hθ) hG').trans ?_
    have hexp : Real.exp (-(a * θ)) ≤ (1 + a * θ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      simpa only [add_comm] using Real.add_one_le_exp (a * θ)
    have hfrac : a / (1 + a) * θ ≤ a * θ / (1 + a * θ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith [show (1 + a * θ)⁻¹ = 1 - a * θ / (1 + a * θ) by field_simp; ring]

private theorem shift_max_lower_bound {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {p : ShiftParameters} (hE₀ : 1 ≤ p.E₀) (hC₀ : Real.exp 1 ≤ p.C₀)
    (hA : 1 ≤ p.A) (hE : 0 < shiftEnergy c Γ s) (hEbound : shiftEnergy c Γ s ≤ p.E₀) :
    let θ := shiftTheta p c Γ s
    let F := θ⁻¹ ^ 3 * shiftLog p c Γ s
    0 < θ ∧ θ ≤ 1 ∧ θ ≤ shiftEnergy c Γ s ∧ 0 < F ∧
      1 ≤ shiftMax p c Γ s ∧ p.A * F ≤ (shiftMax p c Γ s : ℝ) := by
  let θ := shiftTheta p c Γ s
  let L := shiftLog p c Γ s
  have hθ : 0 < θ := div_pos hE (by linarith)
  have hθ₁ : θ ≤ 1 := (div_le_one (by linarith : 0 < p.E₀)).2 hEbound
  have hθE : θ ≤ shiftEnergy c Γ s := div_le_self hE.le hE₀
  have hC₀' : 1 < p.C₀ := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hC₀
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hθ).2 (by simpa using hθ₁.trans_lt hC₀'))
  have hfactor : 0 < θ⁻¹ ^ 3 * L := mul_pos (pow_pos (inv_pos.mpr hθ) _) hL
  have hceil : p.A * (θ⁻¹ ^ 3 * L) ≤ (shiftMax p c Γ s : ℝ) := by
    change p.A * (θ⁻¹ ^ 3 * L) ≤ (Nat.ceil (p.A * θ ^ (-3 : ℤ) * L) : ℝ)
    have hpow : θ⁻¹ ^ 3 = θ ^ (-3 : ℤ) := by
      rw [zpow_neg, inv_pow]
      exact congrArg Inv.inv (zpow_natCast θ 3).symm
    rw [hpow, ← mul_assoc]
    exact Nat.le_ceil _
  refine ⟨hθ, hθ₁, hθE, hfactor, ?_, hceil⟩
  apply Nat.one_le_iff_ne_zero.mpr
  intro hk
  rw [hk, Nat.cast_zero] at hceil
  exact (not_lt_of_ge hceil) (mul_pos (zero_lt_one.trans_le hA) hfactor)

private def GoodInterval (c : ℂ) (Γ : Set ℂ) (E₀ η M j : ℝ) (s : ShiftInterval) : Prop :=
  EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar ∧
  PuzzlePieceDefined c Γ (s.m + s.hi) 0 ∧
  ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi η M ∧
  shiftRadiusDrop c Γ s ≤ j ∧ shiftEnergy c Γ s ≤ E₀

private theorem sigma_nonneg_of_interval {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hc : PuzzlePieceDefined c Γ (s.m + s.hi) 0) : 0 ≤ shiftSigma c Γ s := by
  obtain ⟨t, _, ht⟩ := (intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi he.2.2.2.1).1
  exact (show 0 ≤ intervalMaxHeight c Γ s.x s.q s.m s.lo s.hi by rw [ht]; exact ENNReal.toReal_nonneg).trans (maxHeight_le_sigma he hc)

private theorem energy_eq_zero_of_sigma_eq_zero {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    (he : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hc : PuzzlePieceDefined c Γ (s.m + s.hi) 0) (hz : shiftSigma c Γ s = 0) :
    shiftEnergy c Γ s = 0 := by
  change (∑ t ∈ Finset.Icc s.lo s.hi, (lagHeight c Γ s.x s.q s.m t).toReal ^ 2) = 0
  apply Finset.sum_eq_zero
  intro t ht
  have hh := ((intervalMaxHeight_spec c Γ s.x s.q s.m s.lo s.hi he.2.2.2.1).2 t ht).trans
    (maxHeight_le_sigma he hc)
  rw [hz] at hh
  rw [le_antisymm hh ENNReal.toReal_nonneg, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem energy_bound_of_no_comparison {ι : Type}
    (c : ι → ℂ) (Γ : ι → Set ℂ) (sData : ι → ShiftInterval)
    {E₀ η M j C₀ A : ℝ}
    (hE₀ : 1 ≤ E₀) (hη : 0 < η) (hM : 1 ≤ M)
    (hj : 0 < j) (hC₀ : Real.exp 1 ≤ C₀) (hA : 1 ≤ A)
    (hno : ∀ S : ℕ → ι, ¬ IsShiftComparisonFamily atTop ⟨E₀, η, M, j, C₀, A⟩
      (c ∘ S) (Γ ∘ S) (sData ∘ S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, GoodInterval (c i) (Γ i) E₀ η M j (sData i) →
      shiftEnergy (c i) (Γ i) (sData i) ≤
        C * shiftSigma (c i) (Γ i) (sData i) ^ (1 / 32 : ℝ) := by
  by_contra! hfail
  have hbad (n : ℕ) : ∃ s, GoodInterval (c s) (Γ s) E₀ η M j (sData s) ∧
      (n + 1 : ℝ) * shiftSigma (c s) (Γ s) (sData s) ^ (1 / 32 : ℝ) < shiftEnergy (c s) (Γ s) (sData s) :=
    hfail _ (by positivity)
  choose S hS hlt using hbad
  let p : ShiftParameters := ⟨E₀, η, M, j, C₀, A⟩
  let E := fun n => shiftEnergy (c (S n)) (Γ (S n)) (sData (S n))
  let σ := fun n => shiftSigma (c (S n)) (Γ (S n)) (sData (S n))
  let θ := fun n => shiftTheta p (c (S n)) (Γ (S n)) (sData (S n))
  let f := fun n => σ n ^ (1 / 32 : ℝ)
  have hσ n := sigma_nonneg_of_interval (hS n).1 (hS n).2.1
  have hσpos n : 0 < σ n := by
    by_contra! hh
    have hz := le_antisymm hh (hσ n)
    have hn := hlt n
    change (n + 1 : ℝ) * σ n ^ (1 / 32 : ℝ) < shiftEnergy (c (S n)) (Γ (S n)) (sData (S n)) at hn
    rw [energy_eq_zero_of_sigma_eq_zero (hS n).1 (hS n).2.1 hz, hz,
      Real.zero_rpow (by norm_num : (1 / 32 : ℝ) ≠ 0), mul_zero] at hn
    exact (lt_irrefl _ hn)
  have hf n : 0 ≤ f n := Real.rpow_nonneg (hσ n) _
  have hEpos n : 0 < E n := lt_of_le_of_lt (mul_nonneg (by positivity) (hf n)) (hlt n)
  have hpow n : σ n = f n ^ (32 : ℕ) := by
    dsimp only [f]
    rw [← Real.rpow_mul_natCast (show 0 ≤ σ n from hσ n)]
    norm_num
  have hf₀ : Tendsto f atTop (𝓝 0) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat E₀).comp
      (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun n : ℕ => E₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
    refine squeeze_zero hf (fun n => ?_) ht'
    exact (le_div_iff₀ (by positivity)).2
      ((mul_comm ..).trans_le ((hlt n).le.trans (hS n).2.2.2.2))
  have hσ₀ : Tendsto σ atTop (𝓝 0) := by
    have ht : Tendsto (fun n => f n ^ (32 : ℕ)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (by decide : (32 : ℕ) ≠ 0)] using hf₀.pow 32
    exact ht.congr (fun n => (hpow n).symm)
  have ho : (fun n => σ n ^ (1 / 8 : ℝ)) =o[atTop] (fun n => θ n ^ 4) := by
    apply Asymptotics.isLittleO_iff.2
    intro e he
    obtain ⟨N, hN⟩ := exists_nat_ge (E₀ / e ^ (1 / 4 : ℝ))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hp : 0 < e ^ (1 / 4 : ℝ) := by positivity
    have hfac : E₀ ≤ e ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) := by
      have hh := (div_le_iff₀ hp).1 hN
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc
        E₀ ≤ (N : ℝ) * e ^ (1 / 4 : ℝ) := hh
        _ ≤ ((n : ℝ) + 1) * e ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hp.le
        _ = _ := mul_comm ..
    have hθ n : 0 < θ n := div_pos (hEpos n) (by linarith)
    have h₁ : f n ≤ e ^ (1 / 4 : ℝ) * θ n := by
      apply (le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) + 1 by positivity))
      calc
        _ ≤ E n := (hlt n).le
        _ = E₀ * θ n := by
          change E n = E₀ * (E n / E₀)
          field_simp
        _ ≤ _ := by
          rw [← mul_assoc, mul_comm ((n : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_right hfac (hθ n).le
    have hp4 := pow_le_pow_left₀ (hf n) h₁ 4
    rw [mul_pow, ← Real.rpow_mul_natCast he.le] at hp4
    norm_num at hp4
    have hpow4 : f n ^ (4 : ℕ) = σ n ^ (1 / 8 : ℝ) := by
      dsimp [f]
      rw [← Real.rpow_mul_natCast (show 0 ≤ σ n from hσ n)]
      norm_num
    rw [hpow4] at hp4
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ σ n from hσ n) (1 / 8 : ℝ)),
      abs_of_nonneg (pow_nonneg (hθ n).le _)] using hp4
  exact hno S ⟨hE₀, hη, hM, hj, hC₀, hA,
    fun n => by
      obtain ⟨he, hc, hm, hJ, hEmax⟩ := hS n
      exact ⟨he, hc, hm, hJ, hEpos n, hEmax, hσpos n⟩, hσ₀, ho⟩

/-- The cumulative radius drop can pay for each split at the first lag
where the drop from the left endpoint exceeds the small-drop threshold. -/
private theorem interval_sum_bound {w R : ℕ → ℝ} {lo hi : ℕ} {j U : ℝ}
    (hj : 0 < j) (hU : 0 ≤ U) (hle : lo ≤ hi)
    (hR : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → R b ≤ R a)
    (hlocal : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → R a - R b ≤ j →
      ∑ t ∈ Finset.Icc a b, w t ≤ U) :
    ∑ t ∈ Finset.Icc lo hi, w t ≤ (1 + (R lo - R hi) / j) * U := by
  have aux : ∀ n a b, b - a = n → lo ≤ a → a ≤ b → b ≤ hi →
      ∑ t ∈ Finset.Icc a b, w t ≤ (1 + (R a - R b) / j) * U := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn ha hab hb
      by_cases hsmall : R a - R b ≤ j
      · exact (hlocal a b ha hab hb hsmall).trans
          (le_mul_of_one_le_left hU (by have := div_nonneg (sub_nonneg.mpr (hR a b ha hab hb)) hj.le; linarith))
      have hex : ∃ k, a ≤ k ∧ k ≤ b ∧ j < R a - R k :=
        ⟨b, hab, le_rfl, lt_of_not_ge hsmall⟩
      let k := Nat.find hex
      obtain ⟨hak, hkb, hdrop⟩ := Nat.find_spec hex
      change a ≤ k at hak
      change k ≤ b at hkb
      change j < R a - R k at hdrop
      have hak' : a < k := lt_of_le_of_ne hak (fun heq => by rw [← heq, sub_self] at hdrop; linarith)
      have hkprev : R a - R (k - 1) ≤ j := by
        by_contra! hh
        exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by omega, hh⟩
      have hfirst := hlocal a (k - 1) ha (by omega) (by omega) hkprev
      have hlast := ih (b - k) (by omega) k b rfl (by omega) hkb hb
      have hunion : Finset.Icc a (k - 1) ∪ Finset.Icc k b = Finset.Icc a b := by
        ext t
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hdis : Disjoint (Finset.Icc a (k - 1)) (Finset.Icc k b) :=
        Finset.disjoint_left.mpr (fun t h₁ h₂ => by
          have := (Finset.mem_Icc.mp h₁).2
          have := (Finset.mem_Icc.mp h₂).1
          omega)
      rw [← hunion, Finset.sum_union hdis]
      calc
        _ ≤ U + (1 + (R k - R b) / j) * U := add_le_add hfirst hlast
        _ = (2 + (R k - R b) / j) * U := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have hratio : 1 < (R a - R k) / j := (lt_div_iff₀ hj).2 (by simpa using hdrop)
          rw [show R a - R b = (R a - R k) + (R k - R b) by ring, add_div]
          linarith) hU
  exact aux _ _ _ rfl le_rfl hle le_rfl

private theorem central_radius_positive {c : ℂ} {Γ : Set ℂ} {n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hd : PuzzlePieceDefined c Γ n 0) :
    0 < centralRadius c Γ n :=
  conformalRadius_pos (piece_riemann hΓ hd (mem_connectedComponentIn hd))

private theorem central_radius_antitone {c : ℂ} {Γ : Set ℂ} {m n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hmn : m ≤ n) (hd : PuzzlePieceDefined c Γ n 0) :
    centralRadius c Γ n ≤ centralRadius c Γ m := by
  have hd' := central_defined_mono hΓ hmn hd
  exact radius_le_of_subset (piece_riemann hΓ hd (mem_connectedComponentIn hd))
    (piece_riemann hΓ hd' (mem_connectedComponentIn hd'))
    (connectedComponentIn_mono 0 (central_nested hΓ hmn hd))

private theorem energy_bounds_of_small_drop {c : ℂ} {Γ : Set ℂ} {E₀ η M j C : ℝ}
    (hj : 0 < j) (hC : 0 < C)
    (bound : ∀ s, GoodInterval c Γ E₀ η M j s →
      shiftEnergy c Γ s ≤ C * shiftSigma c Γ s ^ (1 / 32 : ℝ)) :
    ∀ (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ),
      EnergyInterval c Γ x q m lo hi rStar →
      PuzzlePieceDefined c Γ (m + hi) 0 →
      ShortIntervalMultiplicityBound c Γ x q m lo hi η M →
      intervalEnergy c Γ x q m lo hi ≤ E₀ →
      centralLogRadiusDrop c Γ m lo hi ≤ 1 →
      intervalEnergy c Γ x q m lo hi ≤
        ((1 + 1 / j) * C) * intervalSigma c Γ x q m lo hi rStar ^ (1 / 32 : ℝ) ∧
      intervalEnergy c Γ x q m lo hi ≤
        max ((1 + 1 / j) * C) E₀ * intervalSigma c Γ x q m lo hi rStar ^ (1 / 200 : ℝ) := by
  let B := (1 + 1 / j) * C
  have hB : 0 < B := by dsimp [B]; positivity
  intro x q m lo hi rStar he hc hm hEb hJ
  let s : ShiftInterval := ⟨x, q, m, lo, hi, rStar⟩
  let R := fun n => centralRadius c Γ (m + n)
  let logR := fun n => Real.log (R n)
  let σ := shiftSigma c Γ s
  have hσ := sigma_nonneg_of_interval (s := s) he hc
  have hle : lo ≤ hi := he.2.2.2.1
  have hd t (ht : t ≤ hi) : PuzzlePieceDefined c Γ (m + t) 0 :=
    central_defined_mono he.1 (Nat.add_le_add_left ht m) hc
  have hR t (ht : t ≤ hi) : 0 < R t := central_radius_positive he.1 (hd t ht)
  have hRm a b (hab : a ≤ b) (hb : b ≤ hi) : R b ≤ R a :=
    central_radius_antitone he.1 (Nat.add_le_add_left hab m) (hd b hb)
  have hlog a b (hab : a ≤ b) (hb : b ≤ hi) : logR b ≤ logR a :=
    Real.log_le_log (hR b hb) (hRm a b hab hb)
  have hdrop a b (ha : a ≤ hi) (hb : b ≤ hi) :
      centralLogRadiusDrop c Γ m a b = logR a - logR b :=
    Real.log_div (hR a ha).ne' (hR b hb).ne'
  have hlocal a b (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi)
      (hsmall : logR a - logR b ≤ j) :
      ∑ t ∈ Finset.Icc a b, (lagHeight c Γ x q m t).toReal ^ 2 ≤
        C * σ ^ (1 / 32 : ℝ) := by
    let s' : ShiftInterval := ⟨x, q, m, a, b, rStar⟩
    have hsub : Finset.Icc a b ⊆ Finset.Icc lo hi := fun t ht =>
      Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans hb⟩
    have he' : EnergyInterval c Γ x q m a b rStar :=
      ⟨he.1, he.2.1, he.2.2.1.trans ha, hab, hb.trans he.2.2.2.2.1,
        he.2.2.2.2.2.1, fun t ht => he.2.2.2.2.2.2 t (hsub ht)⟩
    have hm' : ShortIntervalMultiplicityBound c Γ x q m a b η M :=
      fun u v hu huv hv => hm u v (ha.trans hu) huv (hv.trans hb)
    have hEb' : shiftEnergy c Γ s' ≤ E₀ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
        sq_nonneg (lagHeight c Γ x q m t).toReal).trans hEb
    have hJ' : shiftRadiusDrop c Γ s' ≤ j :=
      (hdrop a b (hab.trans hb) hb).trans_le hsmall
    have hmax : intervalMaxHeight c Γ x q m a b ≤ intervalMaxHeight c Γ x q m lo hi := by
      obtain ⟨t, ht, hval⟩ := (intervalMaxHeight_spec c Γ x q m a b hab).1
      exact hval.trans_le ((intervalMaxHeight_spec c Γ x q m lo hi hle).2 t (hsub ht))
    have hJmono : centralLogRadiusDrop c Γ m a b ≤ centralLogRadiusDrop c Γ m lo hi := by
      rw [hdrop a b (hab.trans hb) hb, hdrop lo hi hle le_rfl]
      exact sub_le_sub (hlog lo a ha (hab.trans hb)) (hlog b hi hb le_rfl)
    have hσ' : shiftSigma c Γ s' ≤ σ := by
      apply add_le_add hmax (min_le_min hJmono ?_)
      exact div_le_div_of_nonneg_right (hRm lo a ha (hab.trans hb)) he.2.2.2.2.2.1.le
    exact (bound s' ⟨he', hd b hb, hm', hJ', hEb'⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sigma_nonneg_of_interval (s := s') he' (hd b hb))
        hσ' (by norm_num)) hC.le)
  have hsum := interval_sum_bound hj (show 0 ≤ C * σ ^ (1 / 32 : ℝ) from
    mul_nonneg hC.le (Real.rpow_nonneg hσ _)) hle (fun a b _ hab hb => hlog a b hab hb) hlocal
  have hfinal : shiftEnergy c Γ s ≤ B * σ ^ (1 / 32 : ℝ) := calc
    _ ≤ (1 + (logR lo - logR hi) / j) * (C * σ ^ (1 / 32 : ℝ)) := hsum
    _ ≤ (1 + 1 / j) * (C * σ ^ (1 / 32 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC.le (Real.rpow_nonneg hσ _))
      exact add_le_add_right (div_le_div_of_nonneg_right ((hdrop lo hi hle le_rfl).symm.trans_le hJ)
        hj.le) _
    _ = _ := by dsimp [B]; ring
  refine ⟨hfinal, ?_⟩
  change shiftEnergy c Γ s ≤ max B E₀ * σ ^ (1 / 200 : ℝ)
  by_cases hsmall : σ ≤ 1
  · exact hfinal.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_ge' hσ hsmall (by norm_num) (by norm_num))
      (Real.rpow_nonneg hσ _) (hB.le.trans (le_max_left ..)))
  · exact hEb.trans ((le_max_right B E₀).trans
      (le_mul_of_one_le_right (hB.le.trans (le_max_left ..))
        (Real.one_le_rpow (le_of_not_ge hsmall) (by norm_num))))

/-- The uniform exclusion of varying comparison sequences suffices for both energy bounds. -/
private theorem energy_small_of_no_varying_comparison
    (exclude : ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ j C₀ A : ℝ, 0 < j ∧ Real.exp 1 ≤ C₀ ∧ 1 ≤ A ∧
        ∀ c Γ S, ¬ IsShiftComparisonFamily atTop ⟨E₀, η, M, j, C₀, A⟩ c Γ S) :
    energy_small_type := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro E₀ η M hE hη hM
  obtain ⟨j, C₀, A, hj, hC₀, hA, hno⟩ := exclude E₀ η M hE hη hM
  obtain ⟨C, hC, bound⟩ := energy_bound_of_no_comparison
    (ι := ℂ × Set ℂ × ShiftInterval) Prod.fst (fun i => i.2.1) (fun i => i.2.2)
    hE hη hM hj hC₀ hA (fun _ => hno _ _ _)
  let B := (1 + 1 / j) * C
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, max B E₀, hB, hB.trans_le (le_max_left ..), fun c Γ => ?_⟩
  exact energy_bounds_of_small_drop hj hC (fun s => bound (c, Γ, s))

/-- The interval data used by the final packing argument. -/
private def HasPackingData (p : ShiftParameters) (a : ℝ) (c : ℂ) (Γ : Set ℂ)
    (s : ShiftInterval) : Prop :=
  ∃ g : ShiftProgression, ∃ χ : ShiftCharts,
    IsShiftProgression c Γ s g ∧ IsShiftChartFamily c Γ s g χ ∧
    (∀ i j, shiftMiddleFirst c Γ s g - shiftBlock g ≤ i → i ≤ j →
      j ≤ g.N → j - i ≤ (shiftMax p c Γ s + 2) * shiftBlock g →
        (shiftLag g j : ℝ) ≤ (1 + p.η) * shiftLag g i) ∧
    ∀ k, 1 ≤ k → k ≤ shiftMax p c Γ s →
      shiftMiddleFirst c Γ s g + shiftOffset g k ≤ g.N ∧
      ENNReal.ofReal (a * shiftEnergy c Γ s) ≤
        shiftGreen c Γ s g (shiftMiddleFirst c Γ s g) (shiftOffset g k) ∧
      a * shiftTheta p c Γ s ≤
        shiftRadiusRatio c Γ s g (shiftMiddleFirst c Γ s g) (shiftOffset g k)

/-- The middle and repeated-shift data suffice interval by interval for
the uniform packing contradiction. -/
private theorem energy_small_of_varying_shift_data
    (produce : ∀ E₀ η M : ℝ, 1 ≤ E₀ → 0 < η → 1 ≤ M →
      ∃ j C₀ a : ℝ, 0 < j ∧ Real.exp 1 ≤ C₀ ∧ 0 < a ∧
        ∀ (A : ℝ) (_ : 1 ≤ A) (c : ℕ → ℂ) (Γ : ℕ → Set ℂ) (S : ℕ → ShiftInterval),
          let p : ShiftParameters := ⟨E₀, η, M, j, C₀, A⟩
          IsShiftComparisonFamily atTop p c Γ S →
            ∀ᶠ n in atTop, HasPackingData p a (c n) (Γ n) (S n)) :
    energy_small_type := by
  apply energy_small_of_no_varying_comparison
  intro E₀ η M hE₀ hη hM
  obtain ⟨j, C₀, a, hj, hC₀, ha, hproduce⟩ := produce E₀ η M hE₀ hη hM
  obtain ⟨κ, hκ, packing⟩ := commonDomain_packing a (a / (1 + a)) ha (by positivity)
  obtain ⟨B, hB, pack⟩ := packing κ hκ le_rfl M hM
  let A := B + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  refine ⟨j, C₀, A, hj, hC₀, hA, ?_⟩
  intro c Γ S hs
  obtain ⟨n, g, χ, hg, hχ, hshort, hshift⟩ := (hproduce A hA c Γ S hs).exists
  obtain ⟨he, _, hm, _, hE, hEmax, _⟩ := hs.2.2.2.2.2.2.1 n
  let p : ShiftParameters := ⟨E₀, η, M, j, C₀, A⟩
  let θ := shiftTheta p (c n) (Γ n) (S n)
  let L := shiftLog p (c n) (Γ n) (S n)
  obtain ⟨hθ, hθ₁, hθE, hfactor, hK, hceil⟩ :=
    shift_max_lower_bound (p := p) hE₀ hC₀ hA hE hEmax
  have hp := packed_shifts (pack (c n) (Γ n)) ha hη hθ hθ₁ hC₀ hθE hK
    he hm hg hχ hshort hshift
  have hle : A * (θ⁻¹ ^ 3 * L) ≤ B * (θ⁻¹ ^ 3 * L) := calc
    _ ≤ (shiftMax p (c n) (Γ n) (S n) : ℝ) := hceil
    _ ≤ B * θ⁻¹ ^ 3 * L := hp
    _ = _ := mul_assoc ..
  have hab := le_of_mul_le_mul_right hle hfactor
  dsimp [A] at hab
  linarith

/-- Uniform energy bounds of Theorem 9.2 and Appendix C.4. -/
theorem energy_small_uniform : energy_small_type := by
  apply energy_small_of_varying_shift_data
  obtain ⟨ε, jMiddle, B, κ, hε, hjMiddle, hB, hκ, middle⟩ := shift_middle_family
  obtain ⟨jShifts, hjShifts, shifts⟩ :=
    many_shifts_family ε κ (2 * B) hε hκ (by positivity)
  intro E₀ η M hE₀ hη hM
  obtain ⟨C₀, _, a, hC₀, _, ha, hshifts⟩ := shifts E₀ η M hE₀ hη hM
  refine ⟨min jMiddle jShifts, C₀, a, lt_min hjMiddle hjShifts, hC₀, ha, ?_⟩
  intro A hA cs Γs S
  dsimp only
  let p : ShiftParameters := ⟨E₀, η, M, min jMiddle jShifts, C₀, A⟩
  intro hcomp
  change IsShiftComparisonFamily atTop p cs Γs S at hcomp
  obtain ⟨g, hdata, _, _, _⟩ := middle atTop p cs Γs S hcomp (min_le_left ..)
  have hrepeat :=
    hshifts atTop p cs Γs S hcomp rfl rfl rfl (min_le_right ..) rfl 1 zero_lt_one
  filter_upwards [hdata, hrepeat] with n hm hs
  dsimp only at hm hs
  obtain ⟨hT, hg, _, _, _, hcovers, ⟨χ, hχ⟩, hblock, hnon, hmove, hside, _, hshort⟩ := hm
  obtain ⟨_, _, _, _, hE, hEbound, hσpos⟩ := hcomp.2.2.2.2.2.2.1 n
  let s := S n
  let c := cs n
  let Γ := Γs n
  let h := g n
  let K := shiftMax p c Γ s
  obtain ⟨_, _, _, _, hK, _⟩ := shift_max_lower_bound (p := p) hE₀ hC₀ hA hE hEbound
  have hP : Monotone (shiftPrefixEnergy c Γ s h) :=
    monotone_nat_of_le_succ (fun i => by
      change (∑ t ∈ Finset.range i, shiftHeight c Γ s h t ^ 2) ≤
        ∑ t ∈ Finset.range (i + 1), shiftHeight c Γ s h t ^ 2
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have hblock' i (hi : i + shiftBlock h ≤ h.N) :
      shiftPrefixEnergy c Γ s h (i + shiftBlock h) - shiftPrefixEnergy c Γ s h i ≤
        2 * B * shiftSigma c Γ s ^ (1 / 2 : ℝ) := by
    have hh := hblock 1 (hK.trans (Nat.le_add_right K 2)) i
      (by simpa only [one_mul] using hi)
    simp only [one_mul, Nat.cast_add, Nat.cast_one] at hh
    calc
      _ ≤ shiftPrefixEnergy c Γ s h (i + shiftBlock h + 1) -
            shiftPrefixEnergy c Γ s h i := sub_le_sub_right (hP (Nat.le_succ _)) _
      _ ≤ B * (1 + 1) * shiftSigma c Γ s ^ (1 / 2 : ℝ) := hh
      _ = _ := by ring
  have hh := hs h χ hT hg hcovers hχ hnon
    (fun i hi => (hmove i hi).2) hblock'
    (fun k hk i hi => (hblock k (hk.trans (Nat.le_add_right _ _)) i hi).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (k + 1)))
        (Real.rpow_nonneg hσpos.le _))) hside
  refine ⟨h, χ, hg, hχ, hshort, ?_⟩
  intro k hk hk'
  obtain ⟨_, _, _, _, _, hr, hradius⟩ := hh k hk hk'
  obtain ⟨hn, hG, _, _⟩ := hr _ le_rfl
  exact ⟨hn, hG, hradius⟩

/-- The energy bounds with the map and puzzle boundary fixed. -/
theorem energy_small : energy_small_fixed_map_type := by
  obtain ⟨j₀, hj₀, h⟩ := energy_small_uniform
  refine ⟨j₀, hj₀, ?_⟩
  intro c Γ E₀ η M hE₀ hη hM
  obtain ⟨C, C', hC, hC', hbound⟩ := h E₀ η M hE₀ hη hM
  exact ⟨C, C', hC, hC', hbound c Γ⟩

theorem energy_small_fixed_map : energy_small_fixed_map_type := energy_small

end YeChenExp
