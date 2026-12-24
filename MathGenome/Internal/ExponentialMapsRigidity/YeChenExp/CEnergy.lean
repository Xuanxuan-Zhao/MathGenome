import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergySmall
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

namespace YeChenExp

open Set
open Specs.YeChenExp.CEnergy Specs.YeChenExp.CEnergySmall

private theorem energy_subinterval {c x : ℂ} {Γ : Set ℂ} {q m lo hi a b : ℕ}
    {r : ℝ} (h : EnergyInterval c Γ x q m lo hi r)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ hi) :
    EnergyInterval c Γ x q m a b r := by
  obtain ⟨hΓ, hadm, hlo, _, hhi, hr, hmarks⟩ := h
  refine ⟨hΓ, hadm, hlo.trans ha, hab, hb.trans hhi, hr, ?_⟩
  intro t ht
  obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht
  exact hmarks t (Finset.mem_Icc.mpr ⟨ha.trans hat, htb.trans hb⟩)

private theorem energy_pieceDefined_mono {c : ℂ} {Γ : Set ℂ} {a b : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hab : a ≤ b)
    (hb : PuzzlePieceDefined c Γ b 0) : PuzzlePieceDefined c Γ a 0 :=
  fun h => hb (puzzleBoundaryAt_mono hΓ hab h)

private theorem central_riemann_for_energy {c : ℂ} {Γ : Set ℂ} {n : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hn : PuzzlePieceDefined c Γ n 0) :
    IsRiemannComponent (centralPiece c Γ n) 0 := by
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hn
  exact isRiemannComponent_of_domain hdom.2.1 hsc hproper (mem_connectedComponentIn hn)

private theorem energy_radius_antitone {c : ℂ} {Γ : Set ℂ} {a b : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hab : a ≤ b) (hb : PuzzlePieceDefined c Γ b 0) :
    centralRadius c Γ b ≤ centralRadius c Γ a := by
  have ha := energy_pieceDefined_mono hΓ hab hb
  have hsub : centralPiece c Γ b ⊆ centralPiece c Γ a :=
    puzzlePiece_nested hΓ hab ⟨0, mem_connectedComponentIn hb, mem_connectedComponentIn ha⟩
  change Specs.YeChenExp.Geometry.conformalRadius (centralPiece c Γ b) 0 ≤
    Specs.YeChenExp.Geometry.conformalRadius (centralPiece c Γ a) 0
  simpa only [id_eq, deriv_id, norm_one, one_mul] using
    (conformalRadius_comp_le (f := id) (central_riemann_for_energy hΓ hb)
      (central_riemann_for_energy hΓ ha)
      ⟨(central_riemann_for_energy hΓ hb).1.connectedComponentIn,
        fun _ _ => differentiableAt_id⟩ (connectedComponentIn_mono 0 hsub))

private theorem energy_height_sq_le {c x : ℂ} {Γ : Set ℂ} {q m lo hi t : ℕ} {r : ℝ}
    (h : EnergyInterval c Γ x q m lo hi r) (ht : t ∈ Finset.Icc lo hi)
    (hd : PuzzlePieceDefined c Γ (m + t) 0) :
    (lagHeight c Γ x q m t).toReal ^ 2 ≤ centralRadius c Γ (m + t) / r := by
  obtain ⟨hΓ, hadm, _, _, hhi, hr, hmarks⟩ := h
  have hn : 0 < ‖lagPoint c x q t‖ := hr.trans_le (hmarks t ht)
  have hn' : lagPoint c x q t ≠ 0 := norm_pos_iff.mp hn
  have hR := conformalRadius_pos (central_riemann_for_energy hΓ hd)
  have hu := lagHeight_le_sqrt hΓ hadm ((Finset.mem_Icc.mp ht).2.trans hhi) hn' hd
  calc
    _ ≤ (Real.sqrt (centralRadius c Γ (m + t) / ‖lagPoint c x q t‖)) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hu 2
    _ = centralRadius c Γ (m + t) / ‖lagPoint c x q t‖ :=
      Real.sq_sqrt (div_nonneg hR.le hn.le)
    _ ≤ _ := div_le_div_of_nonneg_left hR.le hr (hmarks t ht)

/-- Sum a geometric bound on the fibers of a monotone index on a finite interval. -/
private theorem sum_monotone_fibers {lo hi : ℕ} {index : ℕ → ℕ} {w : ℕ → ℝ}
    {B r : ℝ} (hindex : MonotoneOn index (Set.Icc lo hi))
    (hB : 0 ≤ B) (hr : 0 ≤ r) (hr1 : r < 1)
    (hblock : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → index a = index b →
      ∑ t ∈ Finset.Icc a b, w t ≤ B * r ^ index a) :
    ∑ t ∈ Finset.Icc lo hi, w t ≤ B / (1 - r) := by
  classical
  let I := Finset.Icc lo hi
  let K := Finset.range (index hi + 1)
  have hmap : ∀ t ∈ I, index t ∈ K := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have hle := hindex ht' ⟨ht'.1.trans ht'.2, le_rfl⟩ ht'.2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ n ∈ K, B * r ^ n := by
      apply Finset.sum_le_sum
      intro n _
      let F := I.filter (fun t => index t = n)
      change ∑ t ∈ F, w t ≤ _
      by_cases hF : F.Nonempty
      · let a := F.min' hF
        let b := F.max' hF
        have ha := Finset.mem_filter.mp (Finset.min'_mem F hF)
        have hb := Finset.mem_filter.mp (Finset.max'_mem F hF)
        have hab := Finset.le_max' F a (Finset.min'_mem F hF)
        have heq : F = Finset.Icc a b := by
          ext t
          constructor
          · intro ht
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le F t ht, Finset.le_max' F t ht⟩
          · intro ht
            obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht
            have ht' : t ∈ Set.Icc lo hi :=
              ⟨(Finset.mem_Icc.mp ha.1).1.trans hat, htb.trans (Finset.mem_Icc.mp hb.1).2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ht', ?_⟩
            exact le_antisymm
              ((hindex ht' (Finset.mem_Icc.mp hb.1) htb).trans_eq hb.2)
              (ha.2.symm.le.trans (hindex (Finset.mem_Icc.mp ha.1) ht' hat))
        rw [heq, ← ha.2]
        exact hblock a b (Finset.mem_Icc.mp ha.1).1 hab (Finset.mem_Icc.mp hb.1).2
          (ha.2.trans hb.2.symm)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
        positivity
    _ ≤ B / (1 - r) := by
      rw [← Finset.mul_sum]
      have hgeom : ∑ i ∈ K, r ^ i ≤ 1 / (1 - r) := by
        simpa only [Nat.Ico_zero_eq_range, pow_zero] using
          (geom_sum_Ico_le_of_lt_one (m := 0) (n := index hi + 1) hr hr1)
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hgeom hB

private theorem bounded_interval_energy {c x : ℂ} {Γ : Set ℂ} {q m lo hi : ℕ}
    {r η M j C : ℝ} (hj : 0 < j) (hC : 0 < C)
    (hsmall : ∀ (x : ℂ) (q m a b : ℕ) (r : ℝ),
      EnergyInterval c Γ x q m a b r →
      PuzzlePieceDefined c Γ (m + b) 0 →
      ShortIntervalMultiplicityBound c Γ x q m a b η M →
      intervalEnergy c Γ x q m a b ≤ 2 →
      centralLogRadiusDrop c Γ m a b ≤ j →
      intervalEnergy c Γ x q m a b ≤ C * intervalSigma c Γ x q m a b r ^ (1 / 32 : ℝ))
    (h : EnergyInterval c Γ x q m lo hi r)
    (hd : PuzzlePieceDefined c Γ (m + hi) 0)
    (hmult : ShortIntervalMultiplicityBound c Γ x q m lo hi η M)
    (hs : centralRadius c Γ (m + lo) / r ≤ 1)
    (hE : intervalEnergy c Γ x q m lo hi ≤ 2) :
    intervalEnergy c Γ x q m lo hi ≤
      (C * (2 : ℝ) ^ (1 / 32 : ℝ) / (1 - Real.exp (-j / 64))) *
        (centralRadius c Γ (m + lo) / r) ^ (1 / 64 : ℝ) := by
  let R (t : ℕ) := centralRadius c Γ (m + t)
  let s := R lo / r
  let D (t : ℕ) := Real.log (R lo / R t)
  let index (t : ℕ) := ⌊D t / j⌋₊
  let w (t : ℕ) := (lagHeight c Γ x q m t).toReal ^ 2
  let Q := Real.exp (-j / 64)
  let B := C * (2 : ℝ) ^ (1 / 32 : ℝ) * s ^ (1 / 64 : ℝ)
  have hr := h.2.2.2.2.2.1
  have hd' (t : ℕ) (ht : t ≤ hi) : PuzzlePieceDefined c Γ (m + t) 0 :=
    energy_pieceDefined_mono h.1 (Nat.add_le_add_left ht _) hd
  have hR (t : ℕ) (ht : t ≤ hi) : 0 < R t :=
    conformalRadius_pos (central_riemann_for_energy h.1 (hd' t ht))
  have hRle {a b : ℕ} (hab : a ≤ b) (hb : b ≤ hi) : R b ≤ R a :=
    energy_radius_antitone h.1 (Nat.add_le_add_left hab _) (hd' b hb)
  have hlo := h.2.2.2.1
  have hspos : 0 < s := div_pos (hR lo hlo) hr
  have hD {t : ℕ} (ht : t ∈ Set.Icc lo hi) : 0 ≤ D t :=
    Real.log_nonneg ((one_le_div (hR t ht.2)).mpr (hRle ht.1 ht.2))
  have hband {t : ℕ} (ht : t ∈ Set.Icc lo hi) :
      (index t : ℝ) * j ≤ D t ∧ D t < ((index t : ℝ) + 1) * j := by
    refine ⟨(le_div_iff₀ hj).mp (Nat.floor_le (div_nonneg (hD ht) hj.le)), ?_⟩
    exact (div_lt_iff₀ hj).mp (Nat.lt_floor_add_one _)
  have hindex : MonotoneOn index (Set.Icc lo hi) := by
    intro a ha b hb hab
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hj.le
    exact Real.log_le_log (div_pos (hR lo hlo) (hR a ha.2))
      (div_le_div_of_nonneg_left (hR lo hlo).le (hR b hb.2) (hRle hab hb.2))
  have hQ : Q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hQ0 : 0 < Q := Real.exp_pos _
  have hsum : ∑ t ∈ Finset.Icc lo hi, w t ≤ B / (1 - Q) := by
    refine sum_monotone_fibers hindex (by dsimp [B]; positivity) hQ0.le hQ ?_
    intro a b ha hab hb heq
    have haI : a ∈ Set.Icc lo hi := ⟨ha, hab.trans hb⟩
    have hbI : b ∈ Set.Icc lo hi := ⟨ha.trans hab, hb⟩
    have hdrop :
        centralLogRadiusDrop c Γ m a b = D b - D a := by
      change Real.log (R a / R b) = Real.log (R lo / R b) - Real.log (R lo / R a)
      rw [Real.log_div (hR a haI.2).ne' (hR b hb).ne',
        Real.log_div (hR lo hlo).ne' (hR b hb).ne',
        Real.log_div (hR lo hlo).ne' (hR a haI.2).ne']
      ring
    have hJ : centralLogRadiusDrop c Γ m a b ≤ j := by
      rw [hdrop]
      have h1 := (hband haI).1
      have h2 := (hband hbI).2
      rw [← heq] at h2
      linarith
    have hJ0 : 0 ≤ centralLogRadiusDrop c Γ m a b :=
      Real.log_nonneg ((one_le_div (hR b hb)).mpr (hRle hab hb))
    let v := s * Real.exp (-(index a : ℝ) * j)
    have hv : 0 < v := mul_pos hspos (Real.exp_pos _)
    have hv1 : v ≤ 1 := by
      apply (mul_le_of_le_one_right hspos.le _).trans hs
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hj.le
    have hRa : R a / r ≤ v := by
      have hexp : Real.exp ((index a : ℝ) * j) ≤ R lo / R a :=
        (Real.le_log_iff_exp_le (div_pos (hR lo hlo) (hR a haI.2))).mp (hband haI).1
      have hmul := (le_div_iff₀ (hR a haI.2)).mp hexp
      dsimp [v, s]
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [div_mul_eq_mul_div, mul_comm (R a)]
      exact div_le_div_of_nonneg_right hmul hr.le
    have hsub := energy_subinterval h ha hab hb
    have hEsub : intervalEnergy c Γ x q m a b ≤ 2 := by
      apply le_trans _ hE
      change ∑ t ∈ Finset.Icc a b, w t ≤ ∑ t ∈ Finset.Icc lo hi, w t
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro t ht
      exact Finset.mem_Icc.mpr ⟨ha.trans (Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2.trans hb⟩
    obtain ⟨t, ht, hmax⟩ := (intervalMaxHeight_spec c Γ x q m a b hab).1
    have ht' := Finset.mem_Icc.mp ht
    have hmax0 : 0 ≤ intervalMaxHeight c Γ x q m a b :=
      hmax.symm ▸ ENNReal.toReal_nonneg
    have hmax_le : intervalMaxHeight c Γ x q m a b ≤ Real.sqrt v := by
      rw [hmax]
      apply Real.le_sqrt_of_sq_le
      exact (energy_height_sq_le hsub ht (hd' t (ht'.2.trans hb))).trans
        ((div_le_div_of_nonneg_right (hRle ht'.1 (ht'.2.trans hb)) hr.le).trans hRa)
    have hσ0 : 0 ≤ intervalSigma c Γ x q m a b r :=
      add_nonneg hmax0 (le_min hJ0 (div_nonneg (hR a haI.2).le hr.le))
    have hσ : intervalSigma c Γ x q m a b r ≤ 2 * Real.sqrt v := by
      change intervalMaxHeight c Γ x q m a b + min (centralLogRadiusDrop c Γ m a b)
        (R a / r) ≤ _
      have hh := (min_le_right (centralLogRadiusDrop c Γ m a b) (R a / r)).trans
        (hRa.trans (Real.le_sqrt_self_iff.mpr hv1))
      linarith
    have hlocal := hsmall x q m a b r hsub (hd' b hb)
      (shortIntervalMultiplicityBound_mono ha hb hmult) hEsub hJ
    calc
      _ ≤ C * intervalSigma c Γ x q m a b r ^ (1 / 32 : ℝ) := hlocal
      _ ≤ C * (2 * Real.sqrt v) ^ (1 / 32 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hσ0 hσ (by norm_num)) hC.le
      _ = B * Q ^ index a := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg v),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le, show (1 / 2 : ℝ) * (1 / 32) = 1 / 64 by norm_num]
        dsimp only [v, B, Q]
        rw [Real.mul_rpow hspos.le (Real.exp_pos _).le, ← Real.exp_mul,
          show -(index a : ℝ) * j * (1 / 64) = (index a : ℝ) * (-j / 64) by ring,
          Real.exp_nat_mul]
        ring
  change ∑ t ∈ Finset.Icc lo hi, w t ≤
    (C * (2 : ℝ) ^ (1 / 32 : ℝ) / (1 - Q)) * s ^ (1 / 64 : ℝ)
  convert hsum using 1
  dsimp only [B]
  ring

/-- Every prefix remains below the a priori energy cutoff when the initial scale is small. -/
private theorem energy_with_central_prefix {c x : ℂ} {Γ : Set ℂ}
    {q m lo hi : ℕ} {r K : ℝ}
    (h : EnergyInterval c Γ x q m lo hi r)
    (hd : PuzzlePieceDefined c Γ (m + hi) 0)
    (hs : centralRadius c Γ (m + lo) / r ≤ 1)
    (hK : K < 1)
    (hbounded : ∀ b, lo ≤ b → b ≤ hi → intervalEnergy c Γ x q m lo b ≤ 2 →
      intervalEnergy c Γ x q m lo b ≤ K) :
    intervalEnergy c Γ x q m lo hi ≤ K := by
  have hheight {t : ℕ} (ht : t ∈ Finset.Icc lo hi) :
      (lagHeight c Γ x q m t).toReal ^ 2 ≤ 1 := by
    obtain ⟨hlt, hth⟩ := Finset.mem_Icc.mp ht
    have htdef := energy_pieceDefined_mono h.1 (Nat.add_le_add_left hth _) hd
    exact (energy_height_sq_le h ht htdef).trans
      ((div_le_div_of_nonneg_right (energy_radius_antitone h.1
        (Nat.add_le_add_left hlt _) htdef) h.2.2.2.2.2.1.le).trans hs)
  have hprefix : ∀ b, lo ≤ b → b ≤ hi → intervalEnergy c Γ x q m lo b ≤ K := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      intro hhi
      apply hbounded lo le_rfl hhi
      have hu := hheight (Finset.mem_Icc.mpr ⟨le_rfl, hhi⟩)
      change ∑ t ∈ Finset.Icc lo lo, (lagHeight c Γ x q m t).toReal ^ 2 ≤ 2
      simpa using hu.trans (by norm_num : (1 : ℝ) ≤ 2)
    | succ b hb ih =>
      intro hhi
      apply hbounded (b + 1) (by omega) hhi
      have hu := hheight (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
      have hprev := ih (by omega)
      change ∑ t ∈ Finset.Icc lo b, (lagHeight c Γ x q m t).toReal ^ 2 ≤ K at hprev
      change ∑ t ∈ Finset.Icc lo (b + 1), (lagHeight c Γ x q m t).toReal ^ 2 ≤ 2
      have hins : Finset.Icc lo (b + 1) = insert (b + 1) (Finset.Icc lo b) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      linarith
  exact hprefix hi h.2.2.2.1 le_rfl

private theorem energy_of_small (small : energy_small_type) : energy_uniform_type := by
  obtain ⟨j, hj, hsmall⟩ := small
  intro η M hη hM
  obtain ⟨C, _, hC, _, hlocal⟩ := hsmall 2 η M (by norm_num) hη hM
  let A := C * (2 : ℝ) ^ (1 / 32 : ℝ) / (1 - Real.exp (-j / 64))
  have hA : 0 < A := by
    unfold A
    apply div_pos (by positivity)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let p : ℝ := 1 / 64
  let k : ℝ := 1 / (2 * A)
  have hp : 0 < p := by norm_num [p]
  have hk : 0 < k := by positivity
  refine ⟨min 1 (k ^ p⁻¹), A, A, lt_min zero_lt_one (Real.rpow_pos_of_pos hk _), hA, hA, ?_⟩
  intro c Γ x q m lo hi r h hstart hmult hs
  let s := centralRadius c Γ (m + lo) / r
  change s ≤ min 1 (k ^ p⁻¹) at hs
  have hs1 := hs.trans (min_le_left _ _)
  have hs0 : 0 < s :=
    div_pos (conformalRadius_pos (central_riemann_for_energy h.1 hstart)) h.2.2.2.2.2.1
  have hpow : s ^ p ≤ k := calc
    s ^ p ≤ (k ^ p⁻¹) ^ p := Real.rpow_le_rpow hs0.le (hs.trans (min_le_right _ _)) hp.le
    _ = k := Real.rpow_inv_rpow hk.le hp.ne'
  have hK : A * s ^ p < 1 := calc
    _ ≤ A * k := mul_le_mul_of_nonneg_left hpow hA.le
    _ = 1 / 2 := by dsimp [k]; field_simp
    _ < 1 := by norm_num
  suffices hstrong : intervalEnergy c Γ x q m lo hi ≤ A * s ^ p by
    refine ⟨hstrong.trans (mul_le_mul_of_nonneg_left ?_ hA.le), hstrong⟩
    exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by norm_num [p])
  classical
  let F := (Finset.Icc lo hi).filter (fun t => 0 ∈ lagPiece c Γ x q m t)
  have hzero {t : ℕ} (ht : t ≤ hi) (hactive : 0 ∉ lagPiece c Γ x q m t) :
      (lagHeight c Γ x q m t).toReal ^ 2 = 0 := by
    have htq := ht.trans h.2.2.2.2.1
    have hz : lagHeight c Γ x q m t = 0 :=
      (lagHeight_inactive h.1 h.2.1 htq (fun ha => hactive ha.2)).1
    simp [hz]
  by_cases hF : F.Nonempty
  · let b := F.max' hF
    have hbF := Finset.max'_mem F hF
    obtain ⟨hb, hbActive⟩ := Finset.mem_filter.mp hbF
    obtain ⟨hlb, hbh⟩ := Finset.mem_Icc.mp hb
    have hbdef : PuzzlePieceDefined c Γ (m + b) 0 :=
      connectedComponentIn_subset _ _ hbActive
    have heq : intervalEnergy c Γ x q m lo hi = intervalEnergy c Γ x q m lo b := by
      unfold intervalEnergy Specs.YeChenExp.CEnergyDef.intervalEnergy
      symm
      apply Finset.sum_subset
      · intro t ht
        obtain ⟨hlt, htb⟩ := Finset.mem_Icc.mp ht
        exact Finset.mem_Icc.mpr ⟨hlt, htb.trans hbh⟩
      · intro t ht ht'
        apply hzero (Finset.mem_Icc.mp ht).2
        intro htactive
        have htb := Finset.le_max' F t (Finset.mem_filter.mpr ⟨ht, htactive⟩)
        exact ht' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, htb⟩)
    rw [heq]
    apply energy_with_central_prefix (energy_subinterval h le_rfl hlb hbh) hbdef hs1 hK
    intro d hld hdb hEd
    have hdh := hdb.trans hbh
    exact bounded_interval_energy hj hC
      (fun x q m a b r hi hd hm he hJ => (hlocal c Γ x q m a b r hi hd hm he hJ).1)
      (energy_subinterval h le_rfl hld hdh)
      (energy_pieceDefined_mono h.1 (Nat.add_le_add_left hdb _) hbdef)
      (shortIntervalMultiplicityBound_mono le_rfl hdh hmult) hs1 hEd
  · have heq : intervalEnergy c Γ x q m lo hi = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      apply hzero (Finset.mem_Icc.mp ht).2
      intro hactive
      exact hF ⟨t, Finset.mem_filter.mpr ⟨ht, hactive⟩⟩
    rw [heq]
    positivity

/-- The arbitrary-interval energy estimates with constants uniform in the puzzle. -/
theorem energy_uniform : energy_uniform_type :=
  energy_of_small energy_small_uniform

/-- The arbitrary-interval energy estimates for a fixed map and puzzle boundary. -/
theorem energy : energy_type := by
  intro c Γ η M hη hM
  obtain ⟨ε, C, C', hε, hC, hC', hbound⟩ := energy_uniform η M hη hM
  exact ⟨ε, C, C', hε, hC, hC', hbound c Γ⟩

end YeChenExp
