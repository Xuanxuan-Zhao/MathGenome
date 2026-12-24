import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShiftWidth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstLoss
noncomputable section

namespace YeChenII

open Set Function DiskSpec RatdefsSpec CoverdefsSpec HistorySpec HiBandSpec
open GermSpec (Holomorphic derivativeNorm)
open HiShiftWidthSpec RbLocalSpec HiFirstLossSpec
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "historyRadius" => HistorySpec.historyRadius
local notation "historyWidth" => HistorySpec.historyWidth
local notation "historyInverseScale" => HistorySpec.historyInverseScale
local notation "historyDistance" => HistorySpec.historyDistance
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "coveringRadius" => CoverdefsSpec.coveringRadius

open private history_width_antitone history_iterate_segment from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
open private spherical_center_mem sphericalDisk_mono inverse_scale_at_mark
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private sphericalDist_nonneg sphericalDisk_open exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private physical_derivative physical_holomorphic physical_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private thick_hyperbolic iterate_holomorphic radius_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem bandFirstCrossing {n : ℕ} {W : Fin (n + 1) → ℝ}
    {a l : Fin (n + 1)} {β H : ℝ} (hβ : 0 < β)
    (hpos : ∀ i, 0 < W i)
    (hratio : ∀ i : Fin n, β ≤ W i.succ / W i.castSucc)
    (hal : a ≤ l) (ha : H < W a) (hl : W l ≤ H) :
    ∃ s, IsLeast {i | a ≤ i ∧ W i ≤ H} s ∧ a < s ∧ s ≤ l ∧ β * H ≤ W s := by
  let F : Set (Fin (n + 1)) := {i | a ≤ i ∧ W i ≤ H}
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image F id (Set.toFinite F)
    ⟨l, hal, hl⟩
  have hs' : a ≤ s ∧ W s ≤ H := hs
  have has : a < s := lt_of_le_of_ne hs'.1 (fun he => ha.not_ge (he ▸ hs'.2))
  let j : Fin n := ⟨s.val - 1, by have := s.isLt; omega⟩
  have hjs : j.succ = s := by
    apply Fin.ext
    have hh : a.val < s.val := has
    dsimp [j]
    omega
  have haj : a ≤ j.castSucc := by
    have hh : a.val < s.val := has
    change a.val ≤ s.val - 1
    omega
  have hj : H < W j.castSucc := by
    apply lt_of_not_ge
    intro h
    have hc : s ≤ j.castSucc := hmin _ ⟨haj, h⟩
    have hv : s.val ≤ j.val := hc
    have ht : a.val < s.val := has
    dsimp [j] at hv
    omega
  have hstep := (le_div_iff₀ (hpos j.castSucc)).mp (hratio j)
  rw [hjs] at hstep
  exact ⟨s, ⟨hs, hmin⟩, has, hmin _ ⟨hal, hl⟩,
    (mul_le_mul_of_nonneg_left hj.le hβ.le).trans hstep⟩

/-- The physical chart provides a test disk for the covering-radius Schwarz lemma. -/
private theorem sphericalDisk_inverse_deriv_bound
    {x : S} {r : ℝ} {V : Set S} {J : S → S} (hr : 0 < r)
    (hV : IsHyperbolic V)
    (hJ : Holomorphic (M := .sphere) (N := .sphere) (sphericalDisk x r) J)
    (hmap : MapsTo J (sphericalDisk x r) V) :
    sphereSphericalDeriv J x * r ≤ coveringRadius V (J x) := by
  obtain ⟨c, u, hx, _⟩ := exists_rotation_center x
  let P := A c u x r
  have hP0 : P 0 = x := physical_center c u x hx r
  have hp : MapsTo P unitDisk (sphericalDisk x r) := by
    intro z hz
    change DiskSpec.sphericalDist x (DiskSpec.A c u x r z) < r
    rw [physicalChart_dist c u x hx r hr]
    have hz' : ‖z‖ < 1 := by
      simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
    exact (Real.arctan_le_self (by positivity)).trans_lt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hz' hr)
  have hPh : Holomorphic (M := .plane) (N := .sphere) unitDisk P := physical_holomorphic c u x r hr unitDisk Metric.isOpen_ball
  have hz : (0 : ℂ) ∈ unitDisk := by simp [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball]
  have hder := Germs.derivative_norm_comp hPh hJ hp hz
  have hpder : derivativeNorm (M := .plane) (N := .sphere) P 0 = r := by
    simpa [P] using physical_derivative c u x hx r hr 0
  rw [hP0, hpder] at hder
  change derivativeNorm (M := .plane) (N := .sphere) (J ∘ P) 0 =
    sphereSphericalDeriv J x * r at hder
  exact (coveringRadius_isGreatest (M := .sphere) hV
    (hmap (spherical_center_mem x hr))).2
    ⟨J ∘ P, Germs.holomorphic_comp hPh hJ hp, hmap.comp hp, by simp [hP0], hder.symm⟩

private theorem shiftedEndpointDerivative {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (q l : Fin (N + 1)) (hql : q ≤ l)
    (hq : 0 < historyWidth h q) :
    historyRadius h l * sphereSphericalDeriv (ratIterate f (l.val - q.val)) (h.mark l) =
      historyInverseScale h q * historyWidth h l := by
  let p := l.val - q.val
  have hsum : p + q.val = l.val := Nat.sub_add_cancel hql
  have hmark : ratIterate f p (h.mark l) = h.mark q := by
    have hh := history_iterate_segment h q.val p (hsum.trans_le (Nat.le_of_lt_succ l.isLt))
    have he : (⟨p + q.val, by omega⟩ : Fin (N + 1)) = l := Fin.ext hsum
    rwa [he] at hh
  have hcmp : ratIterate f q.val ∘ ratIterate f p = ratIterate f l.val := by
    change f.val^[q.val] ∘ f.val^[p] = f.val^[l.val]
    rw [← Function.iterate_add, Nat.add_comm, hsum]
  let D := sphereSphericalDeriv (ratIterate f q.val) (h.mark q)
  let D' := sphereSphericalDeriv (ratIterate f p) (h.mark l)
  have hchain := Germs.derivative_norm_comp (iterate_holomorphic f p)
    (iterate_holomorphic f q.val) (mapsTo_univ _ _) (mem_univ (h.mark l))
  rw [hcmp, hmark] at hchain
  change sphereSphericalDeriv (ratIterate f l.val) (h.mark l) = D * D' at hchain
  have hqw : historyWidth h q = historyRadius h q * D := rfl
  have hscale : D * historyInverseScale h q = 1 := by
    change D * (historyRadius h q / historyWidth h q) = 1
    rw [← mul_div_assoc, mul_comm D (historyRadius h q), ← hqw]
    exact div_self hq.ne'
  change historyRadius h l * D' =
    historyInverseScale h q * (historyRadius h l * sphereSphericalDeriv (ratIterate f l.val) (h.mark l))
  rw [hchain]
  calc
    _ = (D * historyInverseScale h q) * (historyRadius h l * D') := by rw [hscale, one_mul]
    _ = _ := by ring

private theorem shiftedTerminalCap {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (q l : Fin (N + 1))
    (g : BackwardHistory f U (N - q.val))
    (hm : g.mark = HiShiftSpec.shiftedHistoryMark h q.val (Nat.le_of_lt_succ q.isLt))
    (p : Fin (N - q.val + 1)) (hp : p.val + q.val = l.val)
    {κ : ℝ} (hκ : 0 < κ) (hW : 0 < historyWidth g p)
    (hρ : 0 < historyRadius h q) (hw : 0 < historyWidth h q)
    (hball : sphericalDisk (h.mark q) (κ * historyRadius h q) ⊆ U q.val)
    {J : S → S} (hJ : IsHistoryInverseBranch g p 0 (κ * historyWidth g p) J) :
    (κ / 2) * min (historyWidth g p) (historyRadius h q) ≤
      historyInverseScale h q * historyWidth h l := by
  have hg0 : g.mark 0 = h.mark q := by
    rw [hm]
    change h.mark ⟨0 + q.val, _⟩ = h.mark q
    exact congrArg h.mark (Fin.ext (Nat.zero_add _))
  have hgp : g.mark p = h.mark l := by
    rw [hm]
    change h.mark ⟨p.val + q.val, _⟩ = h.mark l
    exact congrArg h.mark (Fin.ext hp)
  have hJscale := inverse_scale_at_mark hJ hW
  let r := (κ / 2) * min (historyWidth g p) (historyRadius h q)
  have hr : 0 < r := mul_pos (by positivity) (lt_min hW hρ)
  have hsmall (v : ℝ) (hv : 0 ≤ v) (hmin : min (historyWidth g p) (historyRadius h q) ≤ v) :
      r ≤ κ * v := calc
    r ≤ (κ / 2) * v := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ ≤ κ * v := mul_le_mul_of_nonneg_right (by linarith) hv
  have hsub : sphericalDisk (g.mark 0) r ⊆ sphericalDisk (g.mark 0) (κ * historyWidth g p) :=
    sphericalDisk_mono (hsmall _ hW.le (min_le_left ..))
  have hsub' : sphericalDisk (g.mark 0) r ⊆ U q.val := by
    rw [hg0]
    exact (sphericalDisk_mono (hsmall _ hρ.le (min_le_right ..))).trans hball
  obtain ⟨_, _, _, hhol, _, hJ0, hright⟩ := hJ
  have hmap : MapsTo J (sphericalDisk (g.mark 0) r) (U l.val) := by
    intro z hz
    have himg := hright (hsub hz)
    have hidx : p.val - (0 : Fin (N - q.val + 1)).val = p.val := Nat.sub_zero _
    change ratIterate f (p.val - (0 : Fin (N - q.val + 1)).val) (J z) = z at himg
    rw [hidx] at himg
    have hiter : ratIterate f l.val (J z) = ratIterate f q.val z := by
      change f.val^[l.val] (J z) = _
      rw [← hp, Nat.add_comm, Function.iterate_add_apply]
      exact congrArg (ratIterate f q.val) himg
    rw [h.system.2.1 l.val, mem_preimage, hiter, ← mem_preimage, ← h.system.2.1 q.val]
    exact hsub' hz
  have hbound := sphericalDisk_inverse_deriv_bound hr
    (thick_hyperbolic h.system.2.2 (mem_range_self l.val))
    (holomorphic_restrict hhol.1 (sphericalDisk_open _ _) hsub) hmap
  rw [hJscale, hJ0, hgp] at hbound
  change historyRadius g p / historyWidth g p * r ≤ historyRadius h l at hbound
  let D := sphereSphericalDeriv (ratIterate f p.val) (h.mark l)
  have he : historyWidth g p = historyRadius g p * D := by
    change historyRadius g p * sphereSphericalDeriv (ratIterate f p.val) (g.mark p) = _
    rw [hgp]
  have hR : 0 < historyRadius g p :=
    radius_positive (thick_hyperbolic g.system.2.2 (mem_range_self p.val)) (g.mem_level p)
  have hD : 0 < D := by
    rw [he] at hW
    exact pos_of_mul_pos_right hW hR.le
  have hdiv : historyRadius g p / historyWidth g p = 1 / D := by
    rw [he]
    field_simp [hR.ne', hD.ne']
  rw [hdiv, one_div, ← div_eq_inv_mul, div_le_iff₀ hD] at hbound
  have hlen : p.val = l.val - q.val := by omega
  change r ≤ _
  calc
    r ≤ historyRadius h l * D := hbound
    _ = _ := by
      dsimp [D]
      rw [hlen]
      exact shiftedEndpointDerivative h q l (by change q.val ≤ l.val; omega) hw


set_option maxHeartbeats 600000 in
theorem historyMinimizingShiftWidths_conditional
    (firstLoss : historyBandFirstLoss_type) : historyMinimizingShiftWidths_type := by
  intro d f 𝒰 h𝒰 η ε hη hε
  obtain ⟨βLocal, κ, sep, c, C, M, L, hβLocal, hκ, _, hc, hC, hM, hL, hlocal⟩ :=
    historyLocalEstimates f 𝒰 h𝒰 (η / 2) ε (by positivity) hε
  obtain ⟨δReturn, hδReturn, _, _, hshift⟩ :=
    shiftedHistory_clearance f h𝒰 η ε hη hε
  let C₀ := 2 / κ
  have hC₀ : 0 < C₀ := div_pos (by norm_num) hκ.1
  refine ⟨κ, c, C, M, C₀, hκ, hc, hC, hM, hC₀, ?_⟩
  intro ξ hξ
  obtain ⟨βFirst, σ, _, hβFirst, hσ, _, hfirst⟩ :=
    firstLoss f 𝒰 h𝒰 (η / 2) ε ξ (by positivity) hε hξ
  let β := min βFirst βLocal
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hβFirst.1 hβLocal.1, (min_le_left ..).trans_lt hβFirst.2⟩
  refine ⟨β, hβ, σ, hσ, ?_⟩
  let bStar := β * σ / 8
  change ∀ K₀ T C₃ : ℝ, 1 ≤ K₀ → 2 ≤ T → 1 ≤ C₃ → _
  intro K₀ T C₃ hK₀ hT hC₃
  have hb : 0 < bStar := div_pos (mul_pos hβ.1 hσ.1) (by norm_num)
  have hbFirst : bStar ≤ βFirst * σ / 8 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) hσ.1.le)
      (by norm_num)
  let L₀ := L * (K₀ / bStar + 1)
  let B := K₀ + C₃ * L₀
  have hB : 0 < B := by dsimp [B, L₀]; positivity
  refine ⟨B, δReturn / B, hB, div_pos hδReturn hB, ?_⟩
  intro A hA hAb hAC N U h hU cutoffs units hclear e₀ k a l hband ha hstatus E hsmall
  have hclear' : HasHistoryClearance h (η / 2) ε cutoffs units := by
    refine ⟨by positivity, hε, ?_⟩
    intro i hi cr
    refine ⟨fun he => ?_, (hclear.2.2 i hi cr).2⟩
    have hR0 := radius_positive
      (thick_hyperbolic h𝒰 (hU (mem_range_self 0))) (h.mem_level 0)
    exact (mul_le_mul_of_nonneg_right (by linarith : η / 2 ≤ η) hR0.le).trans
      ((hclear.2.2 i hi cr).1 he)
  obtain ⟨hw, _, _, I, hsegments, _, _, hR⟩ := hlocal h hU cutoffs units hclear'
  have hE : 0 < E := hw a
  obtain ⟨m, r, J, hm, hml, hwm, _⟩ :=
    hfirst A hA (hAb.trans_le hbFirst) h hU cutoffs units hclear' e₀ k a l hband ha hstatus
  have hmE : bStar * E ≤ historyWidth h m := (mul_le_mul_of_nonneg_right hbFirst hE.le).trans hwm
  refine ⟨m, hm, hml, hmE, ?_⟩
  let eligible := historyWideShifts h a m T
  let cost := fun q => historyDistance h q + C₃ * historyInverseScale h q * E
  change (∃ q ∈ eligible, historyDistance h q ≤ K₀ * E) → _
  rintro ⟨q₀, hq₀, hd₀⟩
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image eligible cost (Set.toFinite eligible) ⟨q₀, hq₀⟩
  have hposRadius (i : Fin (N + 1)) : 0 < historyRadius h i :=
    radius_positive (thick_hyperbolic h𝒰 (hU (mem_range_self i.val))) (h.mem_level i)
  have hposScale (i : Fin (N + 1)) : 0 < historyInverseScale h i :=
    div_pos (hposRadius i) (hw i)
  have hnonnegDist (i : Fin (N + 1)) : 0 ≤ historyDistance h i :=
    sphericalDist_nonneg _ _
  have hwide₀ := hq₀
  rcases hwide₀ with ⟨_, hq₀m, _⟩
  have hq₀m' : q₀ ≤ m := by change q₀.val ≤ m.val; omega
  have hw₀ : bStar * E ≤ historyWidth h q₀ := hmE.trans (history_width_antitone h hq₀m')
  have hℓ₀ : historyInverseScale h q₀ ≤ L₀ := by
    have hK₀b : K₀ * E ≤ (K₀ / bStar) * historyWidth h q₀ := by
      calc
        K₀ * E = (K₀ / bStar) * (bStar * E) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hw₀ (by positivity)
    apply (div_le_iff₀ (hw q₀)).mpr
    calc
      historyRadius h q₀ ≤ L * (historyDistance h q₀ + historyWidth h q₀) := hR q₀
      _ ≤ L * ((K₀ / bStar) * historyWidth h q₀ + historyWidth h q₀) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hd₀.trans hK₀b) _) hL.le
      _ = _ := by dsimp [L₀]; ring
  have hcost : cost q ≤ B * E := calc
    cost q ≤ cost q₀ := hmin q₀ hq₀
    _ ≤ K₀ * E + C₃ * L₀ * E :=
      add_le_add hd₀ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hℓ₀ (by linarith)) hE.le)
    _ = B * E := by dsimp [B]; ring
  let ℓ := historyInverseScale h q
  have hℓ := hposScale q
  have hd : historyDistance h q ≤ B * E :=
    (le_add_of_nonneg_right (show 0 ≤ C₃ * ℓ * E by positivity)).trans hcost
  have hℓB : ℓ ≤ B := by
    apply (mul_le_mul_iff_left₀ hE).mp
    calc
      ℓ * E ≤ C₃ * ℓ * E :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hℓ.le hC₃) hE.le
      _ ≤ cost q := le_add_of_nonneg_left (hnonnegDist q)
      _ ≤ B * E := hcost
  have hdSmall : historyDistance h q < δReturn * historyRadius h 0 := calc
    _ ≤ B * E := hd
    _ < B * (δReturn / B * historyRadius h 0) := mul_lt_mul_of_pos_left hsmall hB
    _ = _ := by field_simp
  have ⟨_, hqa, hwide⟩ := hq
  have hml' : m.val < l.val := hml
  have hqN := Nat.le_of_lt_succ q.isLt
  let aq : Fin (N - q.val + 1) := ⟨a.val, by omega⟩
  let lq : Fin (N - q.val + 1) := ⟨l.val - q.val, by omega⟩
  have hlq : lq.val + q.val = l.val := by dsimp [lq]; omega
  have haqlq : aq ≤ lq := by change a.val ≤ l.val - q.val; omega
  obtain ⟨g, hg⟩ := shiftedHistory_exists h q.val hqN
  obtain ⟨hgclear, _, _⟩ := hshift h cutoffs units hU hclear q.val hqN g hg hdSmall
  obtain ⟨hW, _, hratios, J', hJ', _, _, _⟩ := hlocal g hU cutoffs units hgclear
  let W := historyWidth g
  have hWeq (i : Fin (N - q.val + 1)) :
      W i = ℓ * HiShiftSpec.shiftedHistoryWidth h q.val hqN i :=
    (shiftedHistoryWidth_eq h q.val hqN g hg (hw q).ne' i).2
  have hratios' (i : Fin (N - q.val)) : β ≤ W i.succ / W i.castSucc :=
    (min_le_right ..).trans (hratios i).1
  have hWa : 2 * T * ℓ * E < W aq := by
    rw [hWeq]
    calc
      _ = ℓ * (2 * T * E) := by ring
      _ < _ := mul_lt_mul_of_pos_left hwide hℓ
  have hcap : (κ / 2) * min (W lq) (historyRadius h q) ≤ ℓ * historyWidth h l := by
    have hball := (hsegments q q le_rfl).2.2.1
    have hinv := (hJ' lq 0 (Fin.zero_le _)).2.2.2.2.2.2.1
    exact shiftedTerminalCap h q l g hg lq hlq hκ.1 (hW lq) (hposRadius q) (hw q)
      hball hinv
  have hminEnd : min (W lq) (historyRadius h q) ≤ C₀ * ℓ * historyWidth h l := by
    apply (mul_le_mul_iff_right₀ (div_pos hκ.1 (by norm_num : 0 < (2 : ℝ)))).mp
    calc
      _ = (κ / 2) * min (W lq) (historyRadius h q) := by ring
      _ ≤ ℓ * historyWidth h l := hcap
      _ = _ := by dsimp [C₀]; field_simp [hκ.1.ne']
  have heE : historyBandScale e₀ k ≤ E := hband.2.2.2.2.1.1
  have hlE : historyWidth h l ≤ E / A :=
    hband.2.2.2.2.2.1.2.trans (div_le_div_of_nonneg_right heE (by linarith))
  have hEndSmall : C₀ * ℓ * historyWidth h l < bStar * ℓ * E / 2 := by
    have hcoef : C₀ / A < bStar / 2 := by
      have hApos : 0 < A := by linarith
      have hh := (div_lt_iff₀ hb).mp hAC
      apply (div_lt_iff₀ hApos).mpr
      linarith
    calc
      _ ≤ C₀ * ℓ * (E / A) := mul_le_mul_of_nonneg_left hlE (by positivity)
      _ = (C₀ / A) * (ℓ * E) := by ring
      _ < (bStar / 2) * (ℓ * E) := mul_lt_mul_of_pos_right hcoef (mul_pos hℓ hE)
      _ = _ := by ring
  have hqρ : ℓ * historyWidth h q = historyRadius h q := div_mul_cancel₀ _ (hw q).ne'
  have hρlo : bStar * ℓ * E ≤ historyRadius h q := calc
    _ = ℓ * (bStar * E) := by ring
    _ ≤ ℓ * historyWidth h q :=
      mul_le_mul_of_nonneg_left (hmE.trans (history_width_antitone h
        (show q ≤ m by change q.val ≤ m.val; omega))) hℓ.le
    _ = _ := hqρ
  have hWl : W lq ≤ C₀ * ℓ * historyWidth h l := by
    rcases min_le_iff.mp hminEnd with hwEnd | hradEnd
    · exact hwEnd
    · linarith [mul_pos (mul_pos hb hℓ) hE]
  refine ⟨q, hq, hmin, hd, hℓB, hℓ, hqN, aq, lq, rfl, rfl,
    g, hg, hgclear, ⟨J', hJ'⟩, hWeq, hW, history_width_antitone g,
    hratios', hWa, hWl, ?_⟩
  have hEnd : W lq < bStar * ℓ * E / 2 := hWl.trans_lt hEndSmall
  have hcoef : bStar / 2 ≤ T := by
    dsimp [bStar]
    have := mul_le_mul hβ.2.le hσ.2.le hσ.1.le (by norm_num : 0 ≤ (1 : ℝ))
    nlinarith
  have hEnd₁ : W lq ≤ T * ℓ * E := calc
    _ ≤ bStar * ℓ * E / 2 := hEnd.le
    _ = (bStar / 2) * (ℓ * E) := by ring
    _ ≤ T * (ℓ * E) := mul_le_mul_of_nonneg_right hcoef (mul_pos hℓ hE).le
    _ = _ := by ring
  have hStart₁ : T * ℓ * E < W aq := by
    have ht : 0 < T * ℓ * E := by positivity
    linarith
  obtain ⟨s, hs, has, hsl, hWs⟩ :=
    bandFirstCrossing hβ.1 hW hratios' haqlq hStart₁ hEnd₁
  have hsUpper : W s ≤ T * ℓ * E := hs.1.2
  have hsLower : β * T * ℓ * E ≤ W s := by
    calc
      _ = β * (T * ℓ * E) := by ring
      _ ≤ _ := hWs
  have hEnd₂ : W lq ≤ σ * W s / 8 := calc
    _ ≤ bStar * ℓ * E / 2 := hEnd.le
    _ ≤ bStar * T * ℓ * E := by
      have h := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ T by linarith)
        (mul_pos (mul_pos hb hℓ) hE).le
      linarith
    _ = σ * (β * T * ℓ * E) / 8 := by dsimp [bStar]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsLower hσ.1.le)
      (by norm_num)
  have hStart₂ : σ * W s / 8 < W s := by
    have h := mul_lt_mul_of_pos_right hσ.2 (hW s)
    linarith [hW s]
  obtain ⟨t, ht, hst, htl, hWt⟩ :=
    bandFirstCrossing hβ.1 hW hratios' hsl hStart₂ hEnd₂
  refine ⟨s, t, hs, ⟨⟨hst, ht.1.2⟩, fun i hi => ht.2 ⟨hi.1.le, hi.2⟩⟩,
    has, hst, htl, hsLower, hsUpper, ?_, ht.1.2⟩
  calc
    _ = β * (σ * W s / 8) := by ring
    _ ≤ _ := hWt

end YeChenII

theorem _root_.«YeChenII».«historyMinimizingShiftWidths» : _root_.«YeChenII».«HiShiftWidthSpec».«historyMinimizingShiftWidths_type» :=
  @_root_.«YeChenII».«historyMinimizingShiftWidths_conditional» (@_root_.«YeChenII».«historyBandFirstLoss»)
