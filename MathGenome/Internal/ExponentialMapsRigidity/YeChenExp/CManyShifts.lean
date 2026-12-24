import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CManyShifts
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMiddle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CShiftCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMassShift
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp CShiftData CShiftCompare CManyShifts

open private comparison_pos comparison_energy from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMiddle
open private prefix_shift exp_gap exponential_deficit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift

private theorem shifted_sum_bound {I J : Finset ℕ} {m : ℕ → ℝ} {b k : ℕ} {B : ℝ}
    (hshift : ∀ j ∈ J, ∀ t < k, j + t * b ∈ I)
    (hB : (∑ j ∈ I, |m j - m (j + b)|) ≤ B) :
    (∑ j ∈ J, |m j - m (j + k * b)|) ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : J.map ⟨fun j => j + k * b, fun x y h => by dsimp at h; omega⟩ ⊆ I := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
      exact hshift x hx k (Nat.lt_succ_self _)
    have hstep : (∑ j ∈ J, |m (j + k * b) - m (j + k * b + b)|) ≤ B := by
      calc
        _ = ∑ j ∈ J.map ⟨fun j => j + k * b, fun x y h => by dsimp at h; omega⟩,
              |m j - m (j + b)| := by rw [Finset.sum_map]; rfl
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => abs_nonneg _)).trans hB
    calc
      _ ≤ ∑ j ∈ J, (|m j - m (j + k * b)| + |m (j + k * b) - m (j + k * b + b)|) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Nat.succ_mul, ← Nat.add_assoc, ← sub_add_sub_cancel (m j) (m (j + k * b))]
        exact abs_add_le ..
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (ih (fun j hj t ht => hshift j hj t (by omega))) hstep

private theorem many_shift_scales {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparisonFamily l p cs Γs S)
    {C q : ℝ} (hC : 0 < C) (hq : 0 < q) :
    ∀ᶠ n in l,
      let E := shiftEnergy (cs n) (Γs n) (S n)
      let σ := shiftSigma (cs n) (Γs n) (S n)
      let K := shiftMax p (cs n) (Γs n) (S n)
      C * (K : ℝ) * Real.sqrt E * σ ^ (1 / 8 : ℝ) ≤ q * E := by
  have ht := shift_count_limit_family l p cs Γs S h
  filter_upwards [ht.eventually_le_const (div_pos hq hC)] with n hn
  obtain ⟨hE, _, hθ, _⟩ := comparison_pos h n
  let E := shiftEnergy (cs n) (Γs n) (S n)
  let θ := shiftTheta p (cs n) (Γs n) (S n)
  let K : ℝ := shiftMax p (cs n) (Γs n) (S n)
  let r := shiftSigma (cs n) (Γs n) (S n) ^ (1 / 8 : ℝ)
  have hθE : θ ≤ E := div_le_self hE.le h.1
  have hh : K * r ≤ q / C * Real.sqrt θ := (div_le_iff₀ (Real.sqrt_pos.2 hθ)).mp hn
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθE)
    (div_nonneg hq.le hC.le))
  change C * K * Real.sqrt E * r ≤ q * E
  calc
    _ = C * Real.sqrt E * (K * r) := by ring
    _ ≤ C * Real.sqrt E * (q / C * Real.sqrt E) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = q * E := by field_simp; rw [Real.sq_sqrt hE.le]

private theorem prefix_nondecreasing (m : ℕ → ℝ) (hm : ∀ j, 0 ≤ m j) :
    Monotone fun i => ∑ j ∈ Finset.range i, m j :=
  monotone_nat_of_le_succ fun i => by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hm i)

set_option maxHeartbeats 1800000 in
/-- Accumulate the single-block comparison over all offsets in the middle third.
The backward prefix controls the radius ratio at the same first index for every offset. -/
theorem many_shifts_family : many_shifts_family_type := by
  classical
  intro ε δ D hε hδ hD
  obtain ⟨j₀, hj₀, hmass⟩ := mass_shift_family ε δ D hε hδ hD
  obtain ⟨gain, loss, hgain, hloss, hcompare⟩ := shift_compare_family
  let aY := loss / 4
  have haY : 0 < aY := by dsimp [aY]; positivity
  obtain ⟨Cv, _, hcmp⟩ := hcompare aY haY
  refine ⟨j₀, hj₀, ?_⟩
  intro E₀ η M hE₀ hη hM
  obtain ⟨C₀, Cm, hC₀, hCm, hmass⟩ := hmass E₀ η M hE₀ hη hM
  let m := gain / 4
  let aR := m * E₀ / (1 + m * E₀)
  let C := max Cm Cv
  let a := min (1 / 4) (min aY aR)
  have hE₀pos : 0 < E₀ := zero_lt_one.trans_le hE₀
  have hm : 0 < m := by dsimp [m]; positivity
  have haR : 0 < aR := by dsimp [aR]; positivity
  have hC : 0 < C := hCm.trans_le (le_max_left _ _)
  have ha : 0 < a := lt_min (by norm_num) (lt_min haY haR)
  refine ⟨C₀, C, a, hC₀, hC, ha, ?_⟩
  intro l p cs Γs S hs hpE hpη hpM hpj hpC ρ hρ
  let q := min ρ (1 / 24)
  have hq : 0 < q := lt_min hρ (by norm_num)
  filter_upwards [hmass l p cs Γs S hs hpE hpη hpM hpj hpC 1 zero_lt_one,
    hcmp l p cs Γs S hs 1 zero_lt_one, many_shift_scales hs hC hq,
    (comparison_energy hs hD).bound (half_pos hq)] with n hnMass hnCmp hnDiff hnBlock
  let c := cs n
  let Γ := Γs n
  let s := S n
  let E := shiftEnergy c Γ s
  let σ := shiftSigma c Γ s
  let θ := shiftTheta p c Γ s
  let K := shiftMax p c Γ s
  obtain ⟨he, _, hθ, _⟩ := comparison_pos hs n
  obtain ⟨_, _, _, _, _, heUpper, _⟩ := hs.2.2.2.2.2.2.1 n
  have heUpper' : E ≤ E₀ := by simpa only [hpE] using heUpper
  have hθeq : θ = E / E₀ := by
    change E / p.E₀ = _
    rw [hpE]
  let B := D * σ ^ (1 / 2 : ℝ)
  have hB₀ : 0 ≤ B := by dsimp [B, σ]; positivity
  have hBig : (K + 3 : ℕ) * B ≤ q / 2 * E := by
    change ‖D * (K + 3 : ℕ) * σ ^ (1 / 2 : ℝ)‖ ≤ q / 2 * ‖E‖ at hnBlock
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg he.le] at hnBlock
    calc
      _ = D * (K + 3 : ℕ) * σ ^ (1 / 2 : ℝ) := by dsimp [B]; ring
      _ ≤ _ := hnBlock
  have hBlockSmall {k : ℕ} (hk : k ≤ K) : (k + 1 : ℕ) * B ≤ q / 2 * E :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ K + 3 by omega)) hB₀).trans hBig
  have hSmall : B ≤ q / 2 * E := by simpa using hBlockSmall (Nat.zero_le K)
  have hq24 : q ≤ 1 / 24 := min_le_right ..
  have hqρ : q ≤ ρ := min_le_left ..
  intro _ _ _ _ _ _ _ g χ _ _ _ _ _ _ hret hg hcov hχ hI hmargin hbblock hblock hside
  let b := shiftBlock g
  let β := shiftHeight c Γ s g
  let F := shiftPrefixEnergy c Γ s g
  let I := shiftMiddle c Γ s g
  let j₁ := shiftMiddleFirst c Γ s g
  let j₂ := shiftMiddleLast c Γ s g
  have hβ (j : ℕ) : 0 ≤ β j := ENNReal.toReal_nonneg
  have hF : Monotone F := prefix_nondecreasing _ fun j => sq_nonneg (β j)
  have hF0 : F 0 = 0 := Finset.sum_range_zero _
  have hmem (j : ℕ) : j ∈ I ↔ j ≤ g.N ∧ E / 3 ≤ F j ∧ F j ≤ 2 * E / 3 := by
    simp [I, Specs.YeChenExp.CShiftData.shiftMiddle, E, F]
  have hfirst : j₁ = I.min' hI := by
    change (if h : I.Nonempty then I.min' h else 0) = _
    rw [dite_eq_left hI]
  have hlast : j₂ = I.max' hI := by
    change (if h : I.Nonempty then I.max' h else 0) = _
    rw [dite_eq_left hI]
  have hfirstI : j₁ ∈ I := hfirst ▸ Finset.min'_mem I hI
  have hlastI : j₂ ∈ I := hlast ▸ Finset.max'_mem I hI
  have hfirst_le {j} (hj : j ∈ I) : j₁ ≤ j := hfirst ▸ Finset.min'_le I j hj
  have hle_last {j} (hj : j ∈ I) : j ≤ j₂ := hlast ▸ Finset.le_max' I j hj
  have hfirstN := (hmem _).mp hfirstI
  have hlastN := (hmem _).mp hlastI
  have hright : j₂ + (K + 2) * b ≤ g.N := hmargin _ hlastI
  have hb : 0 < b := by
    have hh : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
    by_contra! hz
    have hb0 : b = 0 := by omega
    simp [hb0] at hh
    exact (Nat.ne_of_gt hg.1) hh.symm
  have hright₂ : j₂ + 2 * b ≤ g.N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega : 2 ≤ K + 2)) _).trans hright
  have hIco : I = Finset.Ico j₁ (j₂ + 1) := by
    ext j
    rw [Finset.mem_Ico]
    exact ⟨fun hj => ⟨hfirst_le hj, by have := hle_last hj; omega⟩,
      fun ⟨hj, hj'⟩ => (hmem j).mpr ⟨by omega, hfirstN.2.1.trans (hF hj),
        (hF (by omega)).trans hlastN.2.2⟩⟩
  have hsumI : (∑ j ∈ I, β j ^ 2) = F (j₂ + 1) - F j₁ := by
    rw [hIco, Finset.sum_Ico_eq_sub _ (by have := hfirst_le hlastI; omega)]
    rfl
  have hsingle (j : ℕ) (hj : j ≤ g.N) : F (j + 1) - F j ≤ B := by
    simpa [B] using hblock 0 (Nat.zero_le K) j (by simpa using hj)
  have hj₁pos : 0 < j₁ := by
    by_contra! hz
    have hz' : j₁ = 0 := by omega
    have he' := hfirstN.2.1
    rw [hz', hF0] at he'
    linarith
  have hbefore : F (j₁ - 1) < E / 3 := by
    by_contra! hh
    have hj : j₁ - 1 ∈ I := (hmem _).2 ⟨by omega, hh,
      (hF (by omega)).trans hfirstN.2.2⟩
    have := hfirst_le hj
    omega
  have hafter : 2 * E / 3 < F (j₂ + 1) := by
    by_contra! hh
    have hj : j₂ + 1 ∈ I := (hmem _).2 ⟨by omega,
      hlastN.2.1.trans (hF (by omega)), hh⟩
    have := hle_last hj
    omega
  have hmid : |(∑ j ∈ I, β j ^ 2) - E / 3| ≤ B := by
    rw [hsumI, abs_le]
    have hb' := hsingle (j₁ - 1) (by omega)
    rw [show j₁ - 1 + 1 = j₁ by omega] at hb'
    have ha' := hsingle j₂ hlastN.1
    constructor <;> linarith [hfirstN.2.1, hlastN.2.2]
  have hmass := (hnMass g χ hret hg hcov hχ hI hright₂ hbblock hside).2.2.2.2.2
  intro k hk hkK
  change k ≤ K at hkK
  let Q := k * b
  let J := I.filter fun j => j + Q ∈ I
  have hQK : Q ≤ (K + 2) * b := Nat.mul_le_mul_right b (by omega)
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  have hQavail : j₂ + Q ≤ g.N := by omega
  -- Only the last block of indices can be lost when imposing the shifted membership.
  have htail : (∑ j ∈ I \ J, β j ^ 2) ≤ (k + 1 : ℕ) * B := by
    let t := j₂ - Q
    have hsub : I \ J ⊆ Finset.Ico t (t + Q + 1) := by
      intro j hj
      obtain ⟨hjI, hjJ⟩ := Finset.mem_sdiff.mp hj
      have hjq : j₂ < j + Q := by
        by_contra! hh
        apply hjJ
        exact Finset.mem_filter.mpr ⟨hjI, by
          rw [hIco, Finset.mem_Ico]
          have := hfirst_le hjI
          omega⟩
      have := hle_last hjI
      exact Finset.mem_Ico.mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩
    calc
      _ ≤ ∑ j ∈ Finset.Ico t (t + Q + 1), β j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => sq_nonneg (β j)
      _ = F (t + Q + 1) - F t := by rw [Finset.sum_Ico_eq_sub _ (by omega)]; rfl
      _ ≤ _ := by
        have ht : t + k * b ≤ g.N := by change t + Q ≤ g.N; dsimp [t]; omega
        simpa only [B, mul_comm D, mul_assoc] using hblock k hkK t ht
  have hretained : |(∑ j ∈ J, β j ^ 2) - E / 3| ≤ q * E := by
    have hh := Finset.sum_sdiff hJsub (f := fun j => β j ^ 2)
    rw [abs_le] at hmid ⊢
    have htail₀ := Finset.sum_nonneg (s := I \ J) (fun j _ => sq_nonneg (β j))
    constructor <;> linarith [htail.trans (hBlockSmall hkK)]
  have hdiff : (∑ j ∈ J, |β j ^ 2 - β (j + Q) ^ 2|) ≤
      C * (K : ℝ) * Real.sqrt E * σ ^ (1 / 8 : ℝ) := by
    have hh := shifted_sum_bound (I := I) (J := J) (m := fun j => β j ^ 2)
      (b := b) (k := k) (fun j hj t ht => by
        obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
        rw [hIco, Finset.mem_Ico] at hj hj' ⊢
        have ht' := Nat.mul_le_mul_right b ht.le
        exact ⟨by omega, by have htop := hj'.2; dsimp [Q] at htop; omega⟩) hmass
    refine hh.trans ?_
    have hkc : (k : ℝ) ≤ K := by exact_mod_cast hkK
    calc
      _ = (k * Cm) * (Real.sqrt E * σ ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (K * C) * (Real.sqrt E * σ ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkc (le_max_left _ _) hCm.le (by positivity))
          (by positivity)
      _ = _ := by ring
  have hdiff' : (∑ j ∈ J, |β j ^ 2 - β (j + Q) ^ 2|) ≤ q * E :=
    hdiff.trans hnDiff
  have hcross : E / 4 ≤ ∑ j ∈ J, β j * β (j + Q) := by
    have hh : (∑ j ∈ J, (β j ^ 2 - |β j ^ 2 - β (j + Q) ^ 2|)) ≤
        ∑ j ∈ J, β j * β (j + Q) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : β j ≤ β (j + Q)
      · exact (sub_le_self _ (abs_nonneg _)).trans
          (by simpa [pow_two] using mul_le_mul_of_nonneg_left h (hβ j))
      · have hh := le_abs_self (β j ^ 2 - β (j + Q) ^ 2)
        have hh' : β (j + Q) ^ 2 ≤ β j * β (j + Q) := by
          simpa [pow_two] using mul_le_mul_of_nonneg_right (le_of_not_ge h) (hβ (j + Q))
        linarith
    rw [Finset.sum_sub_distrib] at hh
    have hqE := mul_le_mul_of_nonneg_right hq24 he.le
    linarith [(abs_le.mp hretained).1]
  have hpref : E / 4 ≤ ∑ j ∈ Finset.range j₁, β (j + Q) ^ 2 := by
    rw [prefix_shift]
    change E / 4 ≤ F (Q + j₁) - F Q
    have hb' := hblock k hkK 0 (by simpa [Q] using (show Q ≤ g.N by omega))
    have hh : F Q ≤ (k + 1 : ℕ) * B := by
      have hh' := hF (show Q ≤ 0 + k * b + 1 by dsimp [Q]; omega)
      change F (0 + k * b + 1) - F 0 ≤ _ at hb'
      rw [hF0, sub_zero] at hb'
      exact hh'.trans (by simpa only [B, σ, mul_comm D, mul_assoc] using hb')
    linarith [hh.trans (hBlockSmall hkK), hfirstN.2.1,
      hF (Nat.le_add_left j₁ Q), mul_le_mul_of_nonneg_right hq24 he.le]
  have hcmp (i : ℕ) (hi : i + Q ≤ g.N) := hnCmp g hg hcov k hk hkK i hi
  have hgreen (i : ℕ) (hi : i ≤ j₁) : ENNReal.ofReal (aY * E) ≤ shiftGreen c Γ s g i Q := by
    have hij : i ≤ j₂ := hi.trans (hfirst_le hlastI)
    have hsum := shift_green_sum_lower (s := s) (c := c) (Γ := Γ) (g := g)
      (Q := Q) (loss := loss) hij (fun j hj => by
        have hj' := (Finset.mem_Icc.mp hj).2
        have hh := hcmp j (by omega)
        exact hh.2.2.2.2.1.trans hh.2.2.2.1)
    have hsub : J ⊆ Finset.Icc i j₂ := fun j hj =>
      Finset.mem_Icc.mpr ⟨hi.trans (hfirst_le (hJsub hj)), hle_last (hJsub hj)⟩
    have hsum' := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun j => β j * β (j + Q)) (fun j _ _ => mul_nonneg (hβ j) (hβ (j + Q)))
    refine (ENNReal.ofReal_le_ofReal ?_).trans hsum
    dsimp [aY]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hcross.trans hsum') hloss.le
  have hvsmall (i : ℕ) (hi : i ≤ j₁) :
      (shiftGreenAtZero c Γ s g i Q).toReal ≤ 1 :=
    ((hcmp i (by have := hfirst_le hlastI; omega)).2.2.2.2.2.1 (hgreen i hi)).2
  have hvbound (i : ℕ) (hi : i ≤ j₁) :
      (shiftGreenAtZero c Γ s g i Q).toReal ≤ C * β i / θ := by
    have hiQ : i + Q ≤ g.N := by have := hfirst_le hlastI; omega
    have hv := ((hcmp i hiQ).2.2.2.2.2.1 (hgreen i hi)).1
    exact hv.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right Cm Cv) (hβ i)) hθ.le)
  let e := fun j => shiftRadiusRatio c Γ s g j Q
  let W := ∑ j ∈ Finset.range j₁, β (j + Q) ^ 2
  have hExp : 1 - e j₁ ≤ Real.exp (-gain * W) := by
    have hj₁₂ := hfirst_le hlastI
    exact exponential_deficit (e := e) (w := fun j => β (j + Q) ^ 2)
      ((hcmp 0 (by omega)).2.1.le)
      (fun j hj => (hcmp j (by omega)).2.2.1)
      (fun j hj => (hcmp j (by omega)).2.2.2.2.2.2
        (by change j + Q < g.N; omega) (hvsmall j hj.le))
  have heLo : aR * θ ≤ e j₁ := by
    have hgap := exp_gap (x := m * E) (K := m * E₀) (by positivity)
      (mul_le_mul_of_nonneg_left heUpper' hm.le)
    have hcompareExp : Real.exp (-gain * W) ≤ Real.exp (-(m * E)) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hpref hgain.le
      change gain * (E / 4) ≤ gain * W at hh
      dsimp [m]
      linarith
    have heq : m * E / (1 + m * E₀) = aR * θ := by
      rw [hθeq]
      dsimp only [aR]
      field_simp
    rw [heq] at hgap
    linarith [hExp.trans hcompareExp]
  have ha₁ : a ≤ 1 / 4 := min_le_left ..
  have ha₂ : a ≤ aY := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ aR := (min_le_right _ _).trans (min_le_right _ _)
  have hqρE := mul_le_mul_of_nonneg_right hqρ he.le
  have haE := mul_le_mul_of_nonneg_right ha₁ he.le
  rw [div_mul_eq_mul_div, one_mul] at haE
  exact ⟨hretained.trans hqρE, hdiff, hdiff'.trans hqρE, haE.trans hcross,
    haE.trans hpref, fun i hi => ⟨by
      change i ≤ j₁ at hi
      change i + Q ≤ g.N
      have := hfirst_le hlastI
      omega,
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha₂ he.le)).trans (hgreen i hi),
      hvbound i hi, hvsmall i hi⟩, (mul_le_mul_of_nonneg_right ha₃ hθ.le).trans heLo⟩

/-- The fixed-pair estimates follow by taking both families to be constant. -/
theorem many_shifts : many_shifts_type := by
  intro ε δ D E₀ η M hε hδ hD hE₀ hη hM
  obtain ⟨j₀, hj₀, hfamily⟩ := many_shifts_family ε δ D hε hδ hD
  obtain ⟨C₀, C, a, hC₀, hC, ha, hbounds⟩ := hfamily E₀ η M hE₀ hη hM
  refine ⟨j₀, C₀, C, a, hj₀, hC₀, hC, ha, ?_⟩
  intro l p c Γ S hcomp
  exact hbounds l p (fun _ => c) (fun _ => Γ) S hcomp

end YeChenExp
