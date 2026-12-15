import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralCharacter
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TranslatedWindows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterTest
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory
open scoped BigOperators RealInnerProductSpace MatrixOrder Topology

namespace OrdinaryV89.SpectralCharacter

open LocalUniformity
open SpGaussianSpec SpGapsSpec CharacterTestSpec

open private gram_limit primeBand_nonempty eventual_scale_estimate gram_eventually_two
  gram_fallback band_eq translatedBound gaussian_matrix gaussian_defect_bound
  gaussian_window_failure_bound window_height sqrt_log_le scaled_mass_bound cutoff_cap
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CharacterTest

noncomputable section

/-- Transfer the adopted window estimate from functions of the real scale to a
family indexed by an arbitrary filter. -/
private theorem eventual_translatedBound (windows : TranslatedWindowsSpec.translatedWindowsStatement)
    {D : ℕ} {L K H : ℝ}
    (hL : 0 < L) (hK : L ≤ K) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (l : Filter ι) (N T : ι → ℝ),
      Tendsto N l atTop → (∀ᶠ i in l, 0 < T i) →
      SpScaleSpec.GramRequirement l D delta0 (fun i => Real.log (N i)) T →
      ∀ᶠ i in l, translatedBound L K (SpScaleSpec.A1 D) H C (N i) (T i) := by
  have hΔ : 0 < delta0 := by norm_num [delta0, rho0]
  let a : ℝ := SpScaleSpec.A1 D
  have ha : 100 ≤ a := by dsimp [a, SpScaleSpec.A1]; norm_cast; omega
  obtain ⟨C, hC, h⟩ := windows a L K H ha hL hK hH
  obtain ⟨fallback, hf₂, hf₀⟩ := gram_fallback hΔ a
  refine ⟨C, hC, fun l N T hN hT hGram => ?_⟩
  have hg := gram_limit hN hGram
  refine eventual_scale_estimate N T (fun x y => GramSpec.kappa delta0 x y * Real.log x ^ (2 * a))
    (translatedBound L K a H C) fallback hf₂ hf₀ ?_ hN (gram_eventually_two hΔ hN hT hg) hg
  intro F hF₂ hF₀
  filter_upwards [h F hF₂ hF₀] with x hx
  intro n M m z u b V hpos hV hbnd hb hsum
  simpa only [primeCount, ← band_eq, neg_mul] using hx true false n M z (fun _ => 1)
    m (fun j => Icc (u j - V) (u j + V)) u b V hpos (fun _ => by simp) hV
    (fun j => ⟨Ioo_subset_Icc_self, Subset.rfl, hbnd j⟩) hb hsum

universe u

set_option maxHeartbeats 1200000 in
/-- Appendix F.1 with the translated-window estimate at the adopted width. -/
theorem character_test : SpectralCharacterSpec.characterTestStatement.{u} := by
  classical
  intro d
  refine ⟨2 * (d : ℝ) + 4, by positivity, ?_⟩
  intro m D b C K H hD hb hC hK hH
  have hΔ : 0 < delta0 := by norm_num [delta0, rho0]
  let a₀ : ℝ := SpScaleSpec.a0 D
  let a : ℝ := SpScaleSpec.A1 D
  let k : ℝ := SpScaleSpec.K0 D
  let g := a₀ + 2 * a + 4
  let R₀ := Real.sqrt (2 * g / Real.pi)
  let Qe := C * (1 + b + a₀ + a)
  let J := 2 * H + k + 2
  let Kτ := (2 : ℝ) ^ ((d : ℝ) / 2)
  let Kcap := (d.factorial : ℝ) * (2 * (R₀ * ((d : ℝ) + 1) + 10)) ^ d
  have ha₀ : 0 ≤ a₀ := Nat.cast_nonneg _
  have ha : a = 100 + 10 * a₀ := by
    simp only [a, a₀, SpScaleSpec.A1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have ha' : 0 ≤ a := by linarith
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hg : 0 < g := by dsimp [g]; linarith
  have hR₀ : 0 < R₀ := Real.sqrt_pos.2 (by positivity)
  have hQe : 0 ≤ Qe := by
    have hc' : 0 ≤ C := le_trans (by positivity) hC
    dsimp only [Qe]
    positivity
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hL : 1 / K ≤ K := (div_le_self zero_le_one hK).trans hK
  obtain ⟨L, hLpos, hwin⟩ :=
    eventual_translatedBound TranslatedWindows.translated_windows (one_div_pos.mpr hKp) hL
      (zero_le_one.trans hJ)
  obtain ⟨Φ, hΦ, hmajor, hsupp⟩ := PositionalSquare.bandlimitedMajorant (-K) K
  let c₀ := (∫ x : ℝ, Φ x) / (2 * Real.pi) * L
  have hc₀ : 0 ≤ c₀ := by
    have hi : 0 ≤ ∫ x : ℝ, Φ x := integral_nonneg hΦ
    dsimp [c₀]
    positivity
  refine ⟨1 / Real.pi, R₀ / 5, by positivity, by positivity, ?_⟩
  intro ι l N T r c ε U n z E A W M latticeIndex hN hGram hdata
  have hT : ∀ᶠ i in l, 0 < T i := hdata.mono fun i hi => hi.1.1.2.2.1
  have hS := Real.tendsto_log_atTop.comp hN
  have hrₙ : ∀ᶠ x : ℝ in atTop, K * Real.log x ≤ x :=
    ((Real.isLittleO_log_id_atTop.def (show 0 < K⁻¹ by positivity)).and
      (eventually_ge_atTop 1)).mono fun x ⟨hx, hx1⟩ => by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hx1)] at hx
      exact (le_inv_mul_iff₀ hKp).mp hx
  have hs₁ := (tendsto_rpow_neg_atTop (show 0 < -(a₀ + 2 - 2 * a) by linarith)).comp hS
  have hs₁' : Tendsto (fun i => Real.log (N i) ^ (a₀ + 2 - 2 * a)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using hs₁
  have hs₂ : Tendsto (fun i => Real.log (N i) ^ (-3 : ℝ)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 by norm_num)).comp hS
  let F (s : ℝ) := c₀ * (2 * (1 + Kτ) * (K + 1) * K ^ 2 * s ^ (a₀ + 2 - 2 * a) +
      K ^ 2 * (Kcap + Kτ) * s ^ (-3 : ℝ))
  have hF : Tendsto (fun i => F (Real.log (N i))) l (𝓝 0) := by
    simpa only [F, mul_zero, zero_add] using
      ((hs₁'.const_mul (2 * (1 + Kτ) * (K + 1) * K ^ 2)).add
        (hs₂.const_mul (K ^ 2 * (Kcap + Kτ)))).const_mul c₀
  have hFsmall : ∀ᶠ i in l, F (Real.log (N i)) < Real.exp (-Real.pi / 100) := by
    exact (Metric.tendsto_nhds.mp hF _ (Real.exp_pos _)).mono fun i hi =>
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hi)
  filter_upwards [hdata, hwin l N T hN hT hGram, gram_eventually_two hΔ hN hT (gram_limit hN hGram),
      hS.eventually_ge_atTop 1, hN.eventually hrₙ, hFsmall,
      hN.eventually_ge_atTop (8 * Real.pi * R₀ + 1)] with i hi hwindow hTi hs hrn hsmall hbound
  let s := Real.log (N i)
  let Q := s ^ Qe
  have hs1 : 1 ≤ s := hs
  have hs0 := zero_lt_one.trans_le hs1
  have hq : 1 ≤ Q := Real.one_le_rpow hs1 hQe
  change ‖M i‖ ≤ Q ∨ _
  by_cases hMq : ‖M i‖ ≤ Q
  · exact Or.inl hMq
  right
  by_contra hfail
  obtain ⟨hlist, hselection, hmass, hσ⟩ := hi.1
  rcases hi.2 with ⟨hA, hAop, hAiop, hWbound, hMbound, hdef⟩
  have hretained := hlist
  obtain ⟨_, hNi, _, hn', hr1, hrS, hnN, _⟩ := hretained
  have hN0 := zero_lt_one.trans hNi
  have hr0 := zero_lt_one.trans_le hr1
  have hrN : r i ≤ N i := hrS.trans hrn
  have hn : 0 < (n i : ℝ) := by exact_mod_cast hn'
  have hprime : 0 < (primeCount (T i) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (primeBand_nonempty hTi)
  have hε : |ε i| = 1 := hselection.2.1.elim (fun h => by rw [h, abs_one])
    (fun h => by rw [h, abs_neg, abs_one])
  have hU' : s ^ (-k) / 2 ≤ U i := hselection.2.2.1
  have hU : 0 < U i := (div_pos (Real.rpow_pos_of_pos hs0 _) (by norm_num)).trans_le hU'
  have hsinv : (U i)⁻¹ ≤ 2 * (N i) ^ k := by
    have hsn : s ≤ N i := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
    have hl := inv_anti₀ (show 0 < s ^ (-k) / 2 by positivity) hU'
    rw [Real.rpow_neg hs0.le, inv_div, div_inv_eq_mul] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le hsn hk) (by norm_num))
  let B := 10 * s ^ b
  let R := R₀ * Real.sqrt (Real.log s)
  let τ := Kτ * Real.exp (-Real.pi * R ^ 2 / 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRs : R ≤ R₀ * s ^ b :=
    mul_le_mul_of_nonneg_left ((sqrt_log_le hs1).trans (Real.self_le_rpow_of_one_le hs1 hb)) hR₀.le
  have hRB : R ≤ R₀ * B := hRs.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity : 0 ≤ s ^ b) (by norm_num : (1 : ℝ) ≤ 10)) hR₀.le)
  obtain ⟨P, hP, hquad⟩ := gaussian_matrix (M i)
  let cap := (2 * (R * ((d : ℝ) + 1) + B)) ^ d / (covolume (A i) * Q)
  have hcov : 0 < covolume (A i) := abs_pos.mpr hA
  have hτ' : τ = Kτ * s ^ (-g) := by
    dsimp only [τ, R, R₀]
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Real.log_nonneg hs1),
      Real.rpow_def_of_pos hs0]
    congr 2
    field_simp [Real.pi_pos.ne']
  have hcap : cap ≤ Kcap * s ^ (-g) :=
    cutoff_cap (A i) hA hs1 hb ha₀ ha' hC hR hR₀.le hRs hAiop
  have hfail' : ¬ ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter (A i) χ ∧ ‖χ‖ ≤ Q ∧
      |inner ℝ χ (W i)| ≤ 1 / Real.pi * (U i / r i) ∧
      ∀ e ∈ E i, |inner ℝ χ (defect (N i) (z i) (c i) (ε i) (U i)
        (A i) (W i) (latticeIndex i) e)| ≤ R / 5 := by
    rintro ⟨χ, hχ, hdual, hnorm, hχW, hχe⟩
    refine hfail ⟨χ, hχ, hdual, hnorm, hχW, fun e he => ?_⟩
    convert hχe e he using 1
    dsimp [R]
    ring
  have height₀ : N i / r i ≤ (N i) ^ J :=
    (div_le_self hN0.le hr1).trans (Real.self_le_rpow_of_one_le hNi.le hJ)
  have hupper := gaussian_window_failure_bound hA hP hwindow hLpos hB hR hq hU hε
    hs0.le ((le_div_iff₀ hr0).mpr (by simpa using hrN))
    (z i) (E i) hlist Φ hΦ hmajor hsupp (W i) (M i) (lt_of_not_ge hMq)
    (latticeIndex i) hquad
    (fun e he => gaussian_defect_bound (hquad _) (by
      dsimp only [B]
      rw [show 10 * s ^ b / 10 = s ^ b by ring]
      exact hdef e he))
    height₀
    (fun ξ hξ => window_height hP hB hRB hR₀.le hNi.le hH hk hU hsinv hr1 hε
      hbound (W i) (M i) hWbound hMbound hquad ξ hξ) hfail'
  have hscaled := scaled_mass_bound hs1 hN0 hr1 hrS hn
    hnN hK hprime hc₀ (by dsimp [Kτ]; positivity)
    (by dsimp [Kcap]; positivity) hg.le hτ'.le hcap rfl
  let mass := s ^ (-a₀) * (n i : ℝ) * (primeCount (T i) : ℝ) ^ 2
  have hm0 : 0 < mass := by dsimp only [mass]; positivity
  have hlower : Real.exp (-Real.pi / 100) * mass ≤ Real.exp (-Real.pi / 100) * (E i).card :=
    mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le
  have hrhs :
      (∫ x : ℝ, Φ x) / (2 * Real.pi * (N i / r i)) *
        (L * (primeCount (T i) : ℝ) ^ 2) =
      c₀ * (r i / N i) * (primeCount (T i) : ℝ) ^ 2 := by
    dsimp only [c₀]
    field_simp
  dsimp only at hupper
  rw [← mul_assoc, hrhs] at hupper
  have hle : Real.exp (-Real.pi / 100) * mass ≤ mass * F s :=
    hlower.trans (hupper.trans hscaled)
  exact (not_le_of_gt hsmall) ((mul_le_mul_iff_left₀ hm0).mp (by simpa only [mul_comm] using hle))


end

end OrdinaryV89.SpectralCharacter
