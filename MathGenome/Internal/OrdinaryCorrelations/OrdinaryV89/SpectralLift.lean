import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralLift
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralReach
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicPrimes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lift
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralReach
open Filter Asymptotics LocalUniformity
open scoped Classical BigOperators

namespace OrdinaryV89.SpectralLift

open LiftSpec SpRecordsSpec SpExpandSpec SpReachSpec SpRootsSpec SpRelationSpec SpScaleSpec

open private compareScales from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
open private envelope_mono envelope_one_le inv_bound cut_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpReach
open private band_eq envelope_power scale_lower closure_budget obstruction_mono
  sum_abs_dominates restrict_eventually paste_indexed_lift
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lift

set_option maxHeartbeats 2000000 in
/-- Specialize the seed and composite assembly arguments to the given reach
estimate and the ordinary prime band counts at `delta0`. -/
private theorem liftingFixed.{a,u,v,w,z}
    (reach : SpectralReachSpec.reachStatement.{a,u,v,w,z}) :
  ∀ (D k d : ℕ), 1 ≤ D → 1 ≤ k → d ≤ D →
    ∃ bg : ℝ, IsGraphExponent D delta0 bg ∧
    ∀ {ι : Type a} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ {N : ι → NilpotentLieGroup.{u,v}} {X : ∀ j, FilteredNilmanifold (N j) k}
      {V : ι → Type w} {E : ι → Type z} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ B ∧ cₕ * L (x j) ^ (10 * B + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
      IndexedLift l x D delta0 G := by
  intro D k d hD hk hd
  have hstruct : StructuralParametersAdmissible D k delta0 :=
    ⟨hD, hk, by norm_num [delta0, OrdinaryV89.rho0]⟩
  have hwidth : delta0 ≤ WidthSpec.delta := by
    norm_num [delta0, OrdinaryV89.rho0, WidthSpec.delta]
  obtain ⟨bgB, _, _, hbgB, _, _, _, hterminal⟩ :=
    Budget.terminalBudget_conditional OrdinaryV89.dyadicPrimes D k delta0 hstruct hwidth
  obtain ⟨_, _, hreach⟩ := reach
  obtain ⟨bgR, _, hgraphs⟩ := hreach D k hD hk
  refine ⟨max bgB bgR, hbgB.trans_le (le_max_left ..), ?_⟩
  intro ι l x bStar B hx hbg hB N X V E instV instE C G H hY hh hT Q₀ K d₀ hQ₀ hinit
  let Y := fun j => (G j).Y
  let h := fun j => (G j).windows.length
  let T := fun j => (G j).T
  let s := fun j => S (Y j) (h j)
  let m := fun j => (primeCount (T j) : ℝ)
  let n := fun j => graphScale (G j)
  have hn (j : ι) : 0 < n j := div_pos (G j).Y_pos (G j).windows.length_pos
  have hLb : Tendsto (fun j => L (x j)) l atTop := Real.tendsto_log_atTop.comp hx
  have ht : Tendsto (fun j => tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hLb)
  have hge := ht.eventually_ge_atTop 1
  obtain ⟨_, hequiv, hsubpower, _⟩ := Budget.logarithmicBudget l x Y h hx hY hh
  have hs := hequiv.symm.tendsto_atTop hLb
  have hcmp := compareScales hx hequiv
  obtain ⟨cₕ, hcₕ, hband⟩ := hT
  obtain ⟨hterm, hgram⟩ := hterminal l x Y h T bStar B cₕ hx hY hh
    (by linarith [le_max_left bgB bgR]) hB hcₕ hband
  have hterminal' : ∀ᶠ j in l, 2 ≤ s j ∧ s j ≤ T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      s j ^ (1000 : ℕ) ≤ m j ∧ Real.exp 1 ≤ T j := by
    filter_upwards [hterm, hs.eventually_ge_atTop (max 2 (Real.exp 1))] with j hj hsj
    have hs2 := (le_max_left _ _).trans hsj
    have hb1 : 1 ≤ bgB := by
      have := (le_max_left _ _).trans_lt hbgB
      linarith
    have hst := (show s j ≤ s j ^ bgB by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ s j by linarith) hb1).trans hj.1
    have hcount := (hj.2.2 true false).2.2
    rw [← band_eq _ (G j).T_pos] at hcount
    change (s j) ^ ((1000 : ℕ) : ℝ) ≤ m j at hcount
    rw [Real.rpow_natCast] at hcount
    exact ⟨hs2, hst, hj.2.1, hcount, ((le_max_right _ _).trans hsj).trans hst⟩
  have hvol := hinit.mono fun _ hj => hj.2.2.2.2
  obtain ⟨Cmix, hCmix, hmix, hsets⟩ :=
    hgraphs l x bStar B hx (by linarith [le_max_right bgB bgR]) hB (fun _ => hd) C G
      hY hh ⟨cₕ, hcₕ, hband⟩ Q₀ hQ₀ (hinit.mono fun _ hj => hj.2.2.2.1)
  obtain ⟨cStar, dStar, hcStar, hdStar, hcutoff⟩ := hsets K d₀ hvol
  obtain ⟨Qd, hQd, hdBound⟩ := hdStar
  obtain ⟨Qc, hQc, hcBound⟩ := hcStar
  obtain ⟨Qmix, hQmix, hmixBound⟩ := hCmix
  -- The seed budget uses the lower density bound, before choosing the cutoff.
  let Qseed := max Q₀ Qd
  have hQseed : 0 < Qseed := hQ₀.trans_le (le_max_left ..)
  let Rseed := fun j => spectralEnvelope Qseed (x j)
  have hRseed : IsSpectralBound l x Rseed :=
    ⟨Qseed, hQseed, Eventually.of_forall fun j => by
      simp [Rseed, abs_of_pos (Real.exp_pos _), spectralEnvelope]⟩
  obtain ⟨Kseed, hKseed, hseeds⟩ :=
    (SpSeeds.producingSeeds : SpSeedsSpec.producingSeedsStatement.{u,v,w,z,a}) k d
  let c₀ := fun j => (2 * Rseed j ^ Kseed)⁻¹
  let c₂ := fun j => (Rseed j ^ Kseed)⁻¹
  let Qc₀ := Qseed + 1
  have hQc₀ : 0 < Qc₀ := by dsimp [Qc₀]; linarith
  have hc₀Bound : ∀ᶠ j in l, (spectralEnvelope Qc₀ (x j))⁻¹ ≤ c₀ j := by
    filter_upwards [ht.eventually_ge_atTop (2 + Real.log 2 + Kseed)] with j hj
    exact inv_anti₀ (mul_pos (by norm_num) (pow_pos (Real.exp_pos _) _))
      (envelope_power hQseed.le (by norm_num) Kseed hj)
  obtain ⟨t₀, c₁, Qt, Q₁, p, hQt, hQ₁, hp, hreachData⟩ := hcutoff c₀ Qc₀ hQc₀ hc₀Bound
  let q := max (max Qc₀ Qmix) (max (max Qc Qd) (max Qt Q₁))
  have hq0 : Qc₀ ≤ q := by dsimp [q]; exact (le_max_left ..).trans (le_max_left ..)
  have hqmix : Qmix ≤ q := by dsimp [q]; exact (le_max_right ..).trans (le_max_left ..)
  have hqc : Qc ≤ q := by dsimp [q]; exact (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hqd : Qd ≤ q := by dsimp [q]; exact (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hq1 : Q₁ ≤ q := by dsimp [q]; exact (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hq : 0 < q := hQc₀.trans_le hq0
  let r := fun j => spectralEnvelope q (x j)
  let R := fun j => spectralEnvelope (q + 1) (x j)
  let K' := max 1 K
  let Kbig := max 8 (max K' (4 * K' / cutConstant))
  have hKb : 1 ≤ Kbig := (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left ..)
  have hKK : K ≤ Kbig := (le_max_right 1 K).trans ((le_max_left ..).trans (le_max_right ..))
  let β := fun j => (4 * K' / cutConstant * r j ^ (2 : ℕ))⁻¹
  have hlarge : ∀ᶠ j in l, Kbig * r j ^ (2 : ℕ) ≤ R j := by
    filter_upwards [ht.eventually_ge_atTop (2 + Real.log Kbig + (2 : ℕ))] with j hj
    exact envelope_power hq.le hKb 2 hj
  have hR : IsSpectralBound l x R :=
    ⟨q + 1, by linarith, Eventually.of_forall fun j => by
      simp [R, abs_of_pos (Real.exp_pos _), spectralEnvelope]⟩
  have hR2 : ∀ᶠ j in l, 2 ≤ R j := by
    filter_upwards [hlarge, hge] with j hj htj
    have hr : 1 ≤ r j := envelope_one_le htj
    exact (show (2 : ℝ) ≤ Kbig * r j ^ (2 : ℕ) by
      have he : 8 ≤ Kbig := le_max_left ..; nlinarith [sq_nonneg (r j - 1)]).trans hj
  have hseedScale : ∀ᶠ j in l, 2 ≤ Rseed j ∧ 0 < T j ∧ T j ^ (10 : ℕ) ≤ h j ∧
      s j ^ (1000 : ℕ) ≤ m j := by
    filter_upwards [ht.eventually_ge_atTop 2, hterminal'] with j htj hdata
    have hz : tStar (x j) ^ Qseed ≥ 1 := Real.one_le_rpow (by linarith) hQseed.le
    refine ⟨?_, (G j).T_pos, hdata.2.2.1, hdata.2.2.2.1⟩
    exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans (Real.exp_le_exp.mpr hz)
  have hseedData := hseeds l x Y h T Rseed hx hY hh hRseed hseedScale
  obtain ⟨Aexp, b, hAexp, hb, hroot⟩ := (SpRoots.rootsSpectral : rootsSpectralStatement.{a,u,v,w,z}) k d
  have hrootScale : ∀ᶠ j in l,
      2 ≤ R j ∧ Real.exp (Real.exp (tStar (x j)) / 2) ≤ s j ∧
      s j ≤ T j ∧ T j ^ (10 : ℕ) ≤ h j ∧ s j ^ (1000 : ℕ) ≤ m j := by
    filter_upwards [hR2, hcmp, hLb.eventually_ge_atTop 4, hge, hterminal'] with j hRj hc hj htj hdata
    exact ⟨hRj, scale_lower hj hc.2.2.1, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1⟩
  obtain ⟨Qr, hQr, hrootData⟩ := hroot l x R p hx hR hp
  let Q := max Qr (q + 1)
  have hQ : 0 < Q := hQr.trans_le (le_max_left ..)
  refine ⟨Cmix, cStar, dStar, ⟨Qmix, hQmix, hmixBound⟩, ⟨Qc, hQc, hcBound⟩, ⟨Qd, hQd, hdBound⟩, hmix, c₁, Q, ?_, hQ, hgram, ?_, ?_⟩
  · refine ⟨Q₁, hQ₁, ?_⟩
    filter_upwards [hreachData] with j hj
    have hc1 := (inv_pos.mpr (Real.exp_pos _)).trans_le hj.2.2.2.1
    rw [abs_of_pos (inv_pos.mpr hc1)]
    exact (inv_le_comm₀ hc1 (show 0 < spectralEnvelope Q₁ (x j) from Real.exp_pos _)).mpr hj.2.2.2.1
  · filter_upwards [hreachData] with j hj
    exact ⟨(inv_pos.mpr (Real.exp_pos _)).trans_le hj.2.2.2.1, hj.2.2.2.2.2.2.1⟩
  · intro Ch hCh
    have hsmallR := hsubpower (fun j => spectralEnvelope Qr (x j))
      ⟨Qr, hQr, Eventually.of_forall fun j => abs_of_pos (Real.exp_pos _) |>.le⟩ 1 one_pos
    have hsmallBig := hsubpower R hR 1 one_pos
    obtain ⟨Bh, hBh, hhh⟩ := hh
    have hshort : ∀ᶠ j in l, h j < n j ^ Ch := by
      have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hs).bound
        (show 0 < Ch / (4 * (Bh + 1)) by positivity)
      filter_upwards [hcmp, hhh, hlog] with j hj hhj hl
      have hs' : 0 < s j := by dsimp [s]; linarith [hj.1]
      have hL' : 0 < L (x j) := by linarith [hj.2.1]
      have hLlog : Real.log (L (x j)) ≤ 2 * Real.log (s j) := by
        have h₁ := Real.log_le_log hL' hj.2.2.1
        rw [Real.log_mul (by norm_num) hs'.ne'] at h₁
        have h₂ := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (show 2 ≤ s j from hj.1)
        linarith
      have hl' : Real.log (s j) ≤ Ch / (4 * (Bh + 1)) * s j :=
        (le_abs_self _).trans (by
          change ‖Real.log (s j)‖ ≤ _ * ‖s j‖ at hl
          simpa only [Real.norm_eq_abs, abs_of_pos hs'] using hl)
      have hmul := mul_le_mul_of_nonneg_left hLlog hBh
      have hmul₂ := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 * Bh by positivity)
      have hbound : 2 * Bh * (Ch / (4 * (Bh + 1)) * s j) ≤ Ch * s j / 2 := by
        have he : Bh / (Bh + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc
          _ = (Ch * s j / 2) * (Bh / (Bh + 1)) := by
            have hBh' : Bh + 1 ≠ 0 := by positivity
            field_simp
            ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) he
      refine hhj.2.trans_lt ?_
      rw [Real.rpow_def_of_pos hL', Real.rpow_def_of_pos (hn j)]
      apply Real.exp_lt_exp.mpr
      change Real.log (L (x j)) * Bh < s j * Ch
      nlinarith only [hmul, hmul₂, hbound, mul_pos hCh hs']
    filter_upwards [hinit, hreachData, hrootData, hrootScale, hseedData, hterminal', hge, hlarge, hc₀Bound,
      hdBound, hcBound, hmixBound, hmix, hR2, hsmallR, hsmallBig,
      hshort, hs.eventually_ge_atTop (Ch + 2)] with j hi hreachj hrootj hrootScalej hseedj htj htj'
      hlargej hc₀j hdst hcst hcm hmixj hRj hRs hRbig hshortj hChs
    intro hobs
    obtain ⟨hcSpos, hdSpos, ht₀j, hc₁j, _, hcut, ⟨U, hU⟩, hlayers⟩ := hreachj
    obtain ⟨hmodel, hH, hD, hJ, _, hsize, _, _⟩ := hi
    obtain ⟨hbal, L₀, _, hL₀, hLayer⟩ := hlayers U hU
    have he : 0 < r j := Real.exp_pos _
    have he1 : 1 ≤ r j := envelope_one_le htj'
    have hRpos : 0 < R j := Real.exp_pos _
    have hRseedj : 0 < Rseed j := Real.exp_pos _
    have hrR : r j ≤ R j := envelope_mono htj' (by linarith)
    have hseedR : Rseed j ≤ r j := envelope_mono htj' (by dsimp [Qc₀] at hq0; linarith)
    have hseed₀ : spectralEnvelope Q₀ (x j) ≤ Rseed j := envelope_mono htj' (le_max_left ..)
    have hdSeed : (Rseed j)⁻¹ ≤ dStar j :=
      inv_bound hRseedj hdSpos (hdst.trans (envelope_mono htj' (le_max_right ..)))
    have hdm : (r j)⁻¹ ≤ density (G j) U :=
      ((inv_anti₀ hRseedj hseedR).trans hdSeed).trans hU.2.2.2.1
    have hcS : (r j)⁻¹ ≤ cStar j := inv_bound he hcSpos (hcst.trans (envelope_mono htj' hqc))
    have hc1 : (r j)⁻¹ ≤ c₁ j :=
      (inv_anti₀ (Real.exp_pos _) (envelope_mono htj' hq1)).trans hc₁j
    have hcut' : c₁ j * n j ≤ c₀ j * (U.card : ℝ) := by
      have hc0pos : 0 < c₀ j := (inv_pos.mpr (Real.exp_pos _)).trans_le hc₀j
      have hleft := (lt_min_iff.mp hcut).1.le
      have hmin : min (c₀ j) (t₀ j) ≤ c₀ j := min_le_left ..
      have h1 : c₁ j ≤ cStar j * c₀ j := by
        have hu := mul_le_mul_of_nonneg_left hmin hcSpos.le
        linarith only [hleft, hu, mul_nonneg hcSpos.le hc0pos.le]
      calc
        _ ≤ (cStar j * c₀ j) * n j := mul_le_mul_of_nonneg_right h1 (hn j).le
        _ = c₀ j * (cStar j * n j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hU.2.2.1 hc0pos.le
    have hUpos : 0 < (U.card : ℝ) :=
      (mul_pos hcSpos (hn j)).trans_le hU.2.2.1
    have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUpos)
    have hnU : n j ≤ r j * (U.card : ℝ) := by
      rw [mul_comm]
      apply (div_le_iff₀ he).mp
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_right hcS (hn j).le).trans hU.2.2.1
    have hKn : 0 ≤ K := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ (Fintype.card (V j) : ℝ)).trans hsize) (hn j)
    have hcardR : (Fintype.card (V j) : ℝ) ≤ R j * (U.card : ℝ) := calc
      _ ≤ K * n j := hsize
      _ ≤ K * (r j * (U.card : ℝ)) := mul_le_mul_of_nonneg_left hnU hKn
      _ = (K * r j) * (U.card : ℝ) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hUpos.le
        exact (mul_le_mul hKK (by simpa using le_self_pow₀ he1 (by omega : 2 ≠ 0))
          he.le (by positivity)).trans hlargej
    have hRsPow : 2 * Rseed j ^ Kseed ≤ R j := by
      have hle : (R j)⁻¹ ≤ (2 * Rseed j ^ Kseed)⁻¹ :=
        (inv_anti₀ (Real.exp_pos _) (envelope_mono htj' (hq0.trans (by linarith)))).trans hc₀j
      exact (inv_le_inv₀ hRpos (by positivity : 0 < 2 * Rseed j ^ Kseed)).mp hle
    have hSeedPow : Rseed j ^ Kseed ≤ R j :=
      (le_mul_of_one_le_left (pow_nonneg hRseedj.le _) (by norm_num)).trans hRsPow
    have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left ..)
    have hβden : 0 < 4 * K' / cutConstant * r j ^ (2 : ℕ) :=
      mul_pos (div_pos (mul_pos (by norm_num) hK') cut_pos) (pow_pos he _)
    have hβ : (R j)⁻¹ ≤ β j := by
      apply inv_anti₀ hβden
      exact (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right K' _) (le_max_right (8 : ℝ) _)) (sq_nonneg (r j))).trans hlargej
    have hβcut : β j * (U.card : ℝ) * m j ^ 2 ≤
        cutConstant * density (G j) U * c₁ j * n j * m j ^ 2 / 4 := by
      have hnk : (U.card : ℝ) ≤ K' * n j :=
        ((by exact_mod_cast Finset.card_le_univ U : (U.card : ℝ) ≤ Fintype.card (V j)).trans hsize).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 K) (hn j).le)
      have hrewrite : β j * K' = cutConstant * (r j)⁻¹ * (r j)⁻¹ / 4 := by
        dsimp only [β]
        field_simp
      have heβ : 0 ≤ β j := (inv_pos.mpr hβden).le
      have hiβ : β j * (U.card : ℝ) ≤ cutConstant * density (G j) U * c₁ j * n j / 4 := calc
        _ ≤ β j * (K' * n j) := mul_le_mul_of_nonneg_left hnk heβ
        _ = (β j * K') * n j := by ring
        _ = (cutConstant * ((r j)⁻¹ * (r j)⁻¹)) * n j / 4 := by rw [hrewrite]; ring
        _ ≤ _ := by
          have hp := mul_le_mul hdm hc1 (by positivity : 0 ≤ (r j)⁻¹) ((inv_pos.mpr he).trans_le hdm).le
          linarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp cut_pos.le) (hn j).le]
      linarith only [mul_le_mul_of_nonneg_right hiβ (sq_nonneg (m j))]
    obtain ⟨D₀, hD₀, hd₀, good, hgood, hgcard, hgoodSeeds⟩ :=
      hseedj (G j) U (H j) (dStar j) rfl rfl rfl hmodel (hH.trans hseed₀) (hD.trans hseed₀)
        (hJ.trans hseed₀) (by simpa only [one_div] using hdSeed) hU.2.2.2.1
    have hseeds' : ∀ ell ∈ good, ∃ U₀ : Finset (V j), U₀ ⊆ U ∧
        2 * c₀ j * (U.card : ℝ) ≤ (U₀.card : ℝ) ∧
          ∀ v ∈ U₀, ∃ F : Finset (V j × ℕ),
            F ⊆ SpSupportSpec.members (G j) U ∧ (v, ell) ∈ F ∧
              c₂ j * m j ≤ (F.card : ℝ) ∧
              IsCluster (G j).windows (G j).basis (G j).lattice (T j) D₀ F := by
      intro ell hell
      obtain ⟨U₀, hU₀, hU₀card, hcluster⟩ := hgoodSeeds ell hell
      refine ⟨U₀, hU₀, ?_, fun v hv => ?_⟩
      · have heq : 2 * c₀ j * (U.card : ℝ) = (U.card : ℝ) / Rseed j ^ Kseed := by
          dsimp only [c₀]
          field_simp
        exact heq.trans_le hU₀card
      · obtain ⟨F, hmem, hsub, hcsize, hclus⟩ := hcluster v hv
        refine ⟨F, fun a ha => ?_, hmem, ?_, hclus⟩
        · apply Finset.mem_product.mpr
          refine ⟨hsub a ha, ?_⟩
          obtain ⟨Ee, γ, hcomp⟩ := hclus.2 a ha a ha
          have he := hcomp.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr he.2.2), he⟩
        · simpa [c₂, div_eq_inv_mul] using hcsize
    let seeds (ell : ℕ) := if hell : ell ∈ good then (hseeds' ell hell).choose else ∅
    have hseeds (ell : ℕ) (hell : ell ∈ good) := (hseeds' ell hell).choose_spec
    have hseeds'' : ∀ ell ∈ good, seeds ell ⊆ U ∧
        2 * c₀ j * (U.card : ℝ) ≤ ((seeds ell).card : ℝ) ∧
        ∀ v ∈ seeds ell, ∃ F : Finset (V j × ℕ),
          F ⊆ SpSupportSpec.members (G j) U ∧ (v, ell) ∈ F ∧ c₂ j * m j ≤ (F.card : ℝ) ∧
            IsCluster (G j).windows (G j).basis (G j).lattice (T j) D₀ F := by
      intro ell hell
      simpa only [seeds, dite_eq_left hell] using hseeds ell hell
    have hobs' (a : V j) (_ : a ∈ U) : ¬ GridDSpec.UnitGridObstruction (X j) (G j).basis
        ((G j).windows.trajectory a) (window (G j).windows a) (spectralEnvelope Qr (x j)) := by
      intro ha
      exact hobs a (obstruction_mono (envelope_mono htj' (le_max_left Qr (q + 1))) ha)
    let P := R j ^ (Aexp * (L₀ + 3)^2)
    have hRp : H j ≤ R j := ((hH.trans hseed₀).trans hseedR).trans hrR
    have hJp : ((G j).J₀ : ℝ) ≤ R j := ((hJ.trans hseed₀).trans hseedR).trans hrR
    have hCmixp : Cmix j ≤ R j :=
      (le_abs_self _).trans ((hcm.trans (envelope_mono htj' hqmix)).trans hrR)
    have hgoodP : m j / R j ≤ (good.card : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hRseedj _) hSeedPow).trans hgcard
    obtain ⟨hRtwo, hsLower, hsBand, hbandLength, hprimeSupply⟩ := hrootScalej
    obtain ⟨hboundP, hroots⟩ := hrootj (G j) hRtwo hsLower hsBand hbandLength hprimeSupply
      U (H j) D₀ (c₀ j) (c₂ j) (β j) (c₁ j) (cStar j) (dStar j)
      (Cmix j) (t₀ j) L₀ good seeds hL₀ hmodel hUne hRp hD₀ (hd₀.trans hSeedPow) hJp hcardR
      (by exact inv_anti₀ (by dsimp [Rseed]; positivity) hRsPow)
      (inv_anti₀ (pow_pos hRseedj _) hSeedPow) hβ
      hgood hgoodP hseeds'' hU hmixj.2 ((inv_anti₀ he hrR).trans hdm) hmixj.1.le hCmixp
      hLayer hcut' hbal hβcut hobs'
    have hms : 0 < m j := (pow_pos (by linarith [htj.1] : 0 < s j) _).trans_le htj.2.2.2.1
    -- The fixed obstruction envelope also bounds the matching budget.
    have hPb : P ^ b ≤ s j := by
      refine hboundP.trans ?_
      simpa [abs_of_pos (Real.exp_pos _), spectralEnvelope] using hRs
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith : 1 ≤ R j)
    have hPs : P ≤ s j :=
      (le_self_pow₀ hP1 hb.ne').trans hPb
    have hsjd : (s j)⁻¹ ≤ density (G j) U :=
      (inv_anti₀ hRpos (by simpa [Real.rpow_one, abs_of_pos (Real.exp_pos _), R, spectralEnvelope] using hRbig)).trans
        ((inv_anti₀ he hrR).trans hdm)
    have hTlog : 1 ≤ Real.log (T j) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) htj.2.2.2.2
    have hT1 : 1 < T j := (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 < Real.exp 1).trans_le htj.2.2.2.2
    have hh1 : 1 ≤ h j := (one_le_pow₀ hT1.le).trans htj.2.2.1
    obtain ⟨henough, hbudget⟩ := closure_budget htj.1 hCh hChs hTlog (G j).T_pos (hn j) rfl hh1
      htj.2.2.2.1 (zero_lt_one.trans_le hP1) hPs (pow_nonneg (by positivity) _) hPb hsjd
    refine ⟨U, hU, ?_, Lift.assemble (G j) U good P (P ^ b) Ch (s j)⁻¹
      hT1 hh1 hCh (zero_lt_one.trans_le hP1) (pow_nonneg (by positivity) _)
      ((inv_pos.mpr he).trans_le hdm) hUne hms (inv_nonneg.mpr (by linarith [htj.1])) ?_ hshortj henough hbudget hroots⟩
    · have hbig : 8 * r j ≤ R j :=
        (mul_le_mul (le_max_left ..) (by simpa using le_self_pow₀ he1 (by omega : 2 ≠ 0))
          he.le (by exact zero_le_one.trans hKb)).trans hlargej
      have h₁ := inv_anti₀ (by positivity : 0 < 8 * r j)
        (hbig.trans (envelope_mono htj' (le_max_right Qr (q + 1))))
      have heq : (8 * r j)⁻¹ = (r j)⁻¹ / 8 := by ring
      exact h₁.trans (heq.trans_le (div_le_div_of_nonneg_right hdm (by norm_num)))
    · simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) htj.1

set_option maxHeartbeats 900000 in
theorem lifting_conditional.{a,u,v,w,z}
    (reach : SpectralReachSpec.reachStatement.{a,u,v,w,z}) :
    SpectralLiftSpec.liftingStatement.{a,u,v,w,z} := by
  intro D kMax hD hkMax
  let Shape := Fin kMax × Fin (D + 1)
  let origin : Shape := (⟨0, hkMax⟩, 0)
  -- Restrict to each numerical degree and dimension. The original graph
  -- and all of its factors are pulled back along the subtype inclusion.
  have hfixed (a : Shape) :=
    liftingFixed reach D (a.1.val + 1) a.2.val
      hD (Nat.succ_pos _) (Nat.le_of_lt_succ a.2.isLt)
  choose bg hbg hfamily using hfixed
  let bgBig := ∑ a, |bg a|
  have hbgBig (a : Shape) : bg a ≤ bgBig := sum_abs_dominates bg a
  refine ⟨bgBig, (hbg origin).trans_le (hbgBig origin), ?_⟩
  intro ι l x bStar B hx hbgB hB shape N X V E instV instE C G H hY hh hT Q₀ K d₀ hQ₀ hinit
  have ht : ∀ᶠ j in l, 1 ≤ tStar (x j) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hx))).eventually_ge_atTop 1
  refine paste_indexed_lift l x D delta0 shape G ht fun a => ?_
  let J := {j // shape j = a}
  let l' := l.comap (Subtype.val : J → ι)
  let x' := fun j : J => x j.val
  let H' := fun j : J => H j.val
  let d₀' := fun j : J => d₀ j.val
  have hx' : Tendsto x' l' atTop := hx.comp tendsto_comap
  have hconst : (fun j : J => shape j.val) = fun _ => a := funext Subtype.property
  have htransfer (sh : J → Shape) (hsh : sh = fun _ => a)
      (X' : ∀ j : J, FilteredNilmanifold (N j.val) ((sh j).1.val + 1))
      (G' : ∀ j : J, ComparisonGraph (X' j) (sh j).2.val (V j.val) (E j.val) C)
      (hY' : IsLogarithmicScale l' x' (fun j => (G' j).Y))
      (hh' : HasFixedLogPowerSize l' x' (fun j => (G' j).windows.length))
      (hT' : ∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l', L (x' j) ^ bStar / 2 ≤ (G' j).T ∧
        (G' j).T ≤ L (x' j) ^ B ∧ cₕ * L (x' j) ^ (10 * B + 2) ≤ (G' j).windows.length)
      (hin' : ∀ᶠ j in l',
        let R := spectralEnvelope Q₀ (x' j)
        GridDSpec.ControlledModel (X' j) (G' j).lattice (G' j).basis (H' j) ∧
        H' j ≤ R ∧ (G' j).diameter ≤ R ∧ ((G' j).J₀ : ℝ) ≤ R ∧
        graphScale (G' j) / R ≤ (Fintype.card (V j.val) : ℝ) ∧
        (Fintype.card (V j.val) : ℝ) ≤ K * graphScale (G' j) ∧
        R⁻¹ ≤ d₀' j ∧ d₀' j ≤ density (G' j) Finset.univ) :
      IndexedLift l' x' D delta0 G' := by
    subst sh
    exact hfamily a l' x' bStar B hx' (by linarith [hbgBig a]) hB G' H' hY' hh' hT'
      Q₀ K d₀' hQ₀ hin'
  apply htransfer _ hconst (fun (j : J) => X j.val) (fun (j : J) => G j.val)
  · obtain ⟨b, hb, hY⟩ := hY
    exact ⟨b, hb, restrict_eventually l shape hY a⟩
  · obtain ⟨b, hb, hh⟩ := hh
    exact ⟨b, hb, restrict_eventually l shape hh a⟩
  · obtain ⟨cₕ, hcₕ, hT⟩ := hT
    exact ⟨cₕ, hcₕ, restrict_eventually l shape hT a⟩
  · exact restrict_eventually l shape hinit a

end OrdinaryV89.SpectralLift

universe v8_closure_60d07c2db7553bb4_u0 v8_closure_60d07c2db7553bb4_u1 v8_closure_60d07c2db7553bb4_u2 v8_closure_60d07c2db7553bb4_u3 v8_closure_60d07c2db7553bb4_u4
theorem _root_.«OrdinaryV89».«SpectralLift».«lifting» : _root_.«OrdinaryV89».«SpectralLiftSpec».«liftingStatement».{v8_closure_60d07c2db7553bb4_u0, v8_closure_60d07c2db7553bb4_u1, v8_closure_60d07c2db7553bb4_u2, v8_closure_60d07c2db7553bb4_u3, v8_closure_60d07c2db7553bb4_u4} :=
  @_root_.«OrdinaryV89».«SpectralLift».«lifting_conditional».{v8_closure_60d07c2db7553bb4_u0, v8_closure_60d07c2db7553bb4_u1, v8_closure_60d07c2db7553bb4_u2, v8_closure_60d07c2db7553bb4_u3, v8_closure_60d07c2db7553bb4_u4} (@_root_.«OrdinaryV89».«SpectralReach».«reach».{v8_closure_60d07c2db7553bb4_u0, v8_closure_60d07c2db7553bb4_u1, v8_closure_60d07c2db7553bb4_u2, v8_closure_60d07c2db7553bb4_u3, v8_closure_60d07c2db7553bb4_u4})
