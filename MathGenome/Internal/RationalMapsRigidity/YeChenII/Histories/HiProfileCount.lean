import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiProfileCount
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfile
import Mathlib.Data.Int.Log

open Set Metric Filter

noncomputable section

namespace YeChenII

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec
open HiProfileSpec HiProfileCountSpec GermSpec

open private profile_patch_convergence radial_finite_convergence radial_finite_injective
  plane_deriv_ne_zero profile_nonzero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfile
open private componentwiseNonconstant_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}

private theorem radial_profile_univalent (data : RadialData h)
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {C : HistoryCriticalPoint f → S → S} (hC : IsRadialCriticalCoordinates C)
    {c : HistoryCriticalPoint f} {P : ℂ → ℂ} (hP : IsRadialProfile data C c P) :
    UnivalentOn unitDisk P := by
  let : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨hnc, l, hl, hp⟩ := hP
  have hpatch := profile_patch_convergence hh
  exact ⟨holomorphicLimit (radial_finite_convergence data hC hpatch hl hp),
    radial_finite_injective data hC hpatch hl hp hnc⟩

private theorem radial_profile_nonzero (data : RadialData h)
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    {C : HistoryCriticalPoint f → S → S} (hC : IsRadialCriticalCoordinates C)
    {c : HistoryCriticalPoint f} {P : ℂ → ℂ} (hP : IsRadialProfile data C c P)
    {z : ℂ} (hz : z ∈ unitDisk) : P z ≠ 0 := by
  let : (freeFilter u).NeBot := u.val.neBot
  have hPu := radial_profile_univalent data hh hC hP
  obtain ⟨_, l, hl, hlim⟩ := hP
  exact omittedValuePersistence (0 : ℂ)
    (radial_finite_convergence data hC (profile_patch_convergence hh) hl hlim)
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hPu.1.1 hPu.2)
    (Eventually.of_forall fun _ _ hw => profile_nonzero data hw) z hz

private theorem affine_gap_upper {M ε t : ℝ} {a : ℝ} {b x y D E : ℂ}
    (hM : 1 ≤ M) (ht : 0 < t) (hE : t ≤ ‖E‖)
    (hx : ‖x‖ ≤ M) (hxy : dist x y < ε)
    (hDE : dist (D / (t : ℂ)) (E / (t : ℂ)) < ε)
    (ha : (a : ℂ) = D / E) (hb : (a : ℂ) * x + b = y) :
    |a - 1| + ‖b‖ < (2 + M) * ε := by
  have hE0 : E ≠ 0 := norm_pos_iff.mp (ht.trans_le hE)
  have hscaled : ‖D - E‖ / t < ε := by
    simpa only [dist_eq_norm, ← sub_div, norm_div, Complex.norm_of_nonneg ht.le] using hDE
  have hnorm : ‖(a : ℂ) - 1‖ = |a - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have ha' : |a - 1| < ε := by
    calc
      |a - 1| = ‖(D - E) / E‖ := by
        rw [← hnorm, ha, sub_div, div_self hE0]
      _ = ‖D - E‖ / ‖E‖ := norm_div _ _
      _ ≤ ‖D - E‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hE
      _ < ε := hscaled
  have hb' : b = (y - x) - ((a : ℂ) - 1) * x := by rw [← hb]; ring
  have hbnd : ‖b‖ ≤ dist x y + |a - 1| * M := by
    rw [hb']
    calc
      _ ≤ ‖y - x‖ + ‖((a : ℂ) - 1) * x‖ := norm_sub_le _ _
      _ ≤ dist x y + |a - 1| * M := by
        rw [← dist_eq_norm, dist_comm y x, norm_mul, hnorm]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) _
  have hm : |a - 1| * M ≤ ε * M := mul_le_mul_of_nonneg_right ha'.le (by linarith)
  linarith [show (2 + M) * ε = ε + ε + ε * M by ring]

theorem radialProfileBin_bound : radialProfileBin_bound_type := by
  classical
  intro M σ hM hσ
  let ε := σ / (2 + M)
  have hε : 0 < ε := div_pos hσ (by linarith)
  have hεσ : (2 + M) * ε = σ := by
    dsimp [ε]
    rw [mul_comm, div_mul_cancel₀ _ (by linarith : 2 + M ≠ 0)]
  let K := closedBall (0 : ℂ) M ×ˢ closedBall (0 : ℂ) 2
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 2) (by positivity)
  let : Fintype s := hs.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro d f u h data C hh hC hgap c v _ k
  let Bin := radialProfileBin data C c M v k
  change Bin.encard ≤ _
  have hmem (p : Bin) := p.property
  simp only [Bin, radialProfileBin, mem_ofPred_eq] at hmem
  choose P hP hrep hz hv hpos hlo hhi using hmem
  let t := (2 : ℝ) ^ k
  have ht : 0 < t := zpow_pos (by norm_num) _
  let D := fun p : Bin => radialProfileDerivative data (P p) p.val.2
  let X := fun p : Bin => data.parametrization p.val.2
  let point := fun p : Bin => (X p, D p / (t : ℂ))
  have hpoint (p : Bin) : point p ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr (hpos p), mem_closedBall_zero_iff.mpr ?_⟩
    rw [norm_div, Complex.norm_of_nonneg ht.le]
    apply (div_le_iff₀ ht).mpr
    calc
      ‖D p‖ ≤ (2 : ℝ) ^ (k + 1) := (hhi p).le
      _ = 2 * t := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hcenter (p : Bin) : ∃ q : s, dist (point p) q.val < ε / 2 := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover (hpoint p))
    obtain ⟨hqs, hq⟩ := mem_iUnion.mp hq
    exact ⟨⟨q, hqs⟩, hq⟩
  choose center hcenter using hcenter
  have no_close (p q : Bin) (hpq : ¬ EqOn (P p) (P q) unitDisk)
      (hpx : dist (X p) (X q) < ε)
      (hpd : dist (D p / (t : ℂ)) (D q / (t : ℂ)) < ε) : False := by
    obtain ⟨hnp, l, hl, hPl⟩ := hP p
    obtain ⟨hnq, l', hl', hQl⟩ := hP q
    have ordered_contradiction (p q : Bin) (l l' : ℕ → ℕ)
        (hnp : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, P p x ≠ P p y)
        (hnq : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, P q x ≠ P q y)
        (hl : IsRadialPastTime h l) (hl' : IsRadialPastTime h l')
        (hPl : HasRadialFiniteLimit data C c l (P p))
        (hQl : HasRadialFiniteLimit data C c l' (P q))
        (hne : ¬ EqOn (P p) (P q) unitDisk) (hlt : ∀ᶠ n in freeFilter u, l n < l' n)
        (hpx : dist (X p) (X q) < ε)
        (hpd : dist (D p / (t : ℂ)) (D q / (t : ℂ)) < ε) : False := by
      obtain ⟨j, V, a, b, _, hj, _, hV, hmap, hrel, hb, ha, hratio⟩ :=
        radialProfile_overlap data C hh hC c l l' (P p) (P q) hl hl' hPl hQl hnp hnq
          hne hlt p.val.2 (hz p) q.val.2 (hz q) ((hv p).trans (hv q).symm)
      have hlower := hgap (Quotient.mk _ j) V a b hj ha hV hmap hrel
      have hupper := affine_gap_upper hM ht (hlo q) (hpos p) hpx hpd hratio hb
      exact (not_lt_of_ge hlower) (hεσ ▸ hupper)
    rcases radialProfile_times_order data C c l l' (P p) (P q) hPl hQl hpq with hlt | hlt
    · exact ordered_contradiction p q l l' hnp hnq hl hl' hPl hQl hpq hlt hpx hpd
    · exact ordered_contradiction q p l' l hnq hnp hl' hl hQl hPl
        (fun he => hpq he.symm) hlt (by simpa only [dist_comm] using hpx)
        (by simpa only [dist_comm] using hpd)
  have hinj : Function.Injective center := by
    intro p q he
    have hclose : dist (point p) (point q) < ε := by
      have hp := hcenter p
      rw [he] at hp
      have hq := hcenter q
      have htri := dist_triangle_right (point p) (point q) (center q).val
      linarith
    have hboth : dist (X p) (X q) < ε ∧ dist (D p / (t : ℂ)) (D q / (t : ℂ)) < ε :=
      max_lt_iff.mp hclose
    have hsame : EqOn (P p) (P q) unitDisk := by
      by_contra hne
      exact no_close p q hne hboth.1 hboth.2
    apply Subtype.ext
    apply Prod.ext
    · rw [hrep p, hrep q]
      exact funext fun z => hsame z.property
    · exact (radial_profile_univalent data hh hC (hP p)).2 (hz p) (hz q)
        ((hv p).trans ((hv q).symm.trans (hsame (hz q)).symm))
  simpa only [ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card (α := s)] using
    ENat.card_le_card_of_injective hinj

theorem radialProfiles_countable : radialProfiles_countable_type := by
  classical
  intro d f u h data C hh hC hgap c
  obtain ⟨_, σ, hσ, hgap⟩ := hgap
  obtain ⟨denseValues, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let : Countable denseValues := hcount
  let bins := fun (v : denseValues) (m : ℕ) (k : ℤ) =>
    Prod.fst '' radialProfileBin data C c (m + 1) v.val k
  have hbins (v : denseValues) (m : ℕ) (k : ℤ) : (bins v m k).Countable := by
    by_cases hv : v.val = 0
    · apply Set.countable_empty.mono
      rintro _ ⟨p, hp, _⟩
      obtain ⟨P, hP, _, hz, hpv, _⟩ := hp
      exact (radial_profile_nonzero data hh hC hP hz) (hpv.trans hv)
    · have hm : (1 : ℝ) ≤ m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      obtain ⟨N, hN⟩ := radialProfileBin_bound (m + 1) σ hm hσ
      exact (finite_of_encard_le_coe (hN data C hh hC hgap c v.val hv k)).countable.image _
  apply (countable_iUnion fun v => countable_iUnion fun m => countable_iUnion (hbins v m)).mono
  intro p hp
  obtain ⟨P, hP, hp⟩ := hp
  have hPu := radial_profile_univalent data hh hC hP
  have hopen : IsOpen (P '' unitDisk) :=
    Germs.open_image (M := .plane) (N := .plane) hPu.1
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hPu.1.1 hPu.2)
      isOpen_ball Subset.rfl
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self (by norm_num)
  obtain ⟨v, ⟨z, hz, hval⟩, hvD⟩ :=
    hdense.inter_open_nonempty _ hopen ⟨P 0, mem_image_of_mem _ hzero⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ‖data.parametrization z‖
  have hPn : P z ≠ 0 := radial_profile_nonzero data hh hC hP hz
  have hD : 0 < ‖radialProfileDerivative data P z‖ := by
    apply norm_pos_iff.mpr
    exact div_ne_zero (plane_deriv_ne_zero hPu hz)
      (mul_ne_zero hPn (plane_deriv_ne_zero data.parametrization_univalent hz))
  let k := Int.log 2 ‖radialProfileDerivative data P z‖
  have hlo : (2 : ℝ) ^ k ≤ ‖radialProfileDerivative data P z‖ := by
    simpa [k] using Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) hD
  have hhi : ‖radialProfileDerivative data P z‖ < (2 : ℝ) ^ (k + 1) := by
    simpa [k] using Int.lt_zpow_succ_log_self (by decide : 1 < (2 : ℕ))
      ‖radialProfileDerivative data P z‖
  refine mem_iUnion.mpr ⟨⟨v, hvD⟩, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, ?_⟩⟩⟩
  exact ⟨(p, z), ⟨P, hP, hp, hz, hval, by linarith, hlo, hhi⟩, rfl⟩

end YeChenII
