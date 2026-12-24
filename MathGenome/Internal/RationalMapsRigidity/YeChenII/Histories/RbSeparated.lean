import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbSeparated
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOneBand
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnLayers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiOneBand
open Set Filter
open scoped Topology

noncomputable section

namespace YeChenII

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoverdefsSpec HistorySpec LeveldefsSpec
open HiBandSpec LimitSpec GreenSpec
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

attribute [local instance] sphericalSpace

private theorem separated_grid {r t : ℝ} (ht : 0 < t) (htr : t ≤ r) :
    ∃ k, t ≤ HiBandSpec.historyBandScale r k ∧ HiBandSpec.historyBandScale r k < 2 * t := by
  have hex : ∃ k, HiBandSpec.historyBandScale r k < 2 * t := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / (2 * t)) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨k, (div_lt_iff₀ (by positivity)).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < 2 * t)).mp hk)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => simpa [HiBandSpec.historyBandScale, hk] using htr
  | succ j =>
    have hj := le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))
    change t ≤ r / (2 : ℝ) ^ (j + 1)
    rw [pow_succ, ← div_div]
    change 2 * t ≤ r / (2 : ℝ) ^ j at hj
    linarith

private theorem separated_widths {N : ℕ} {w : Fin (N + 1) → ℝ} {β : ℝ}
    (hβ : β ∈ Ioo 0 1) (hw : ∀ i, 0 < w i)
    (hstep : ∀ i : Fin N, β ≤ w i.succ / w i.castSucc ∧ w i.succ / w i.castSucc ≤ 1) :
    Antitone w ∧ ∀ i, β ^ i.val * w 0 ≤ w i := by
  constructor
  · exact Fin.antitone_iff_succ_le.mpr fun i => by
      simpa using (div_le_iff₀ (hw i.castSucc)).mp (hstep i).2
  · intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      change β ^ (i.val + 1) * w 0 ≤ w i.succ
      rw [pow_succ, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right ih hβ.1.le).trans
        (by simpa [mul_comm] using (le_div_iff₀ (hw i.castSucc)).mp (hstep i).1)

private theorem separated_endpoints {N : ℕ} {w : Fin (N + 1) → ℝ} {β A e : ℝ}
    (hβ : 0 < β) (hA : 2 < A) (he : 0 < e) (hw : ∀ i, 0 < w i)
    (hstep : ∀ i : Fin N, β ≤ w i.succ / w i.castSucc ∧ w i.succ / w i.castSucc ≤ 1)
    (hinit : e ≤ w 0) (hfinal : w (Fin.last N) ≤ e / A) :
    ∃ a l, IsGreatest {i | e ≤ w i} a ∧ IsLeast {i | a < i ∧ w i ≤ e / A} l ∧
      w a ≤ e / β ∧ β * (e / A) ≤ w l := by
  classical
  let starts := Finset.univ.filter (fun i : Fin (N + 1) => e ≤ w i)
  have hs : starts.Nonempty := ⟨0, by simpa [starts] using hinit⟩
  let a := starts.max' hs
  have ha : IsGreatest {i | e ≤ w i} a := by
    simpa [starts, Finset.coe_filter] using starts.isGreatest_max' hs
  have hAe : e / A < e := div_lt_self he (by linarith)
  have haN : a < Fin.last N := by
    refine lt_of_le_of_ne (Fin.le_last _) ?_
    intro heq
    exact hAe.not_ge ((heq ▸ ha.1 : e ≤ w (Fin.last N)).trans hfinal)
  let ends := Finset.univ.filter (fun i : Fin (N + 1) => a < i ∧ w i ≤ e / A)
  have hf : ends.Nonempty := ⟨Fin.last N, by simp [ends, haN, hfinal]⟩
  let l := ends.min' hf
  have hl : IsLeast {i | a < i ∧ w i ≤ e / A} l := by
    simpa [ends, Finset.coe_filter] using ends.isLeast_min' hf
  have hlow (i : Fin N) : β * w i.castSucc ≤ w i.succ :=
    (le_div_iff₀ (hw _)).mp (hstep i).1
  refine ⟨a, l, ha, hl, ?_, ?_⟩
  · let i := a.castLT (Fin.lt_def.mp haN)
    have hic : i.castSucc = a := Fin.ext rfl
    have hlt : a < i.succ := hic ▸ (Fin.castSucc_lt_succ (i := i))
    have he' : w i.succ < e := lt_of_not_ge fun hj => hlt.not_ge (ha.2 hj)
    apply (le_div_iff₀ hβ).2
    simpa [mul_comm, hic] using (hlow i).trans he'.le
  · have hal : a < l := hl.1.1
    have hl0 : l ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt hal)
    let i := l.pred hl0
    have his : i.succ = l := Fin.succ_pred l hl0
    have hil : i.castSucc < l := his ▸ (Fin.castSucc_lt_succ (i := i))
    have hai : a ≤ i.castSucc := by
      have hvals : i.val + 1 = l.val := congrArg Fin.val his
      change a.val ≤ i.val
      have hv : a.val < l.val := hal
      omega
    have hi : e / A ≤ w i.castSucc := by
      rcases hai.eq_or_lt with heq | hlt
      · rw [← heq]
        exact hAe.le.trans ha.1
      · exact le_of_not_gt fun hn => hil.not_ge (hl.2 ⟨hlt, hn.le⟩)
    rw [← his]
    exact (mul_le_mul_of_nonneg_left hi hβ.le).trans (hlow i)

private theorem restrict_history_inverse {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    {h : HistorySpec.BackwardHistory f U N} {i j : Fin (N + 1)} {r t : ℝ} {I : S → S}
    (ht : 0 < t) (htr : t ≤ r)
    (hI : HistorySpec.IsHistoryInverseBranch h i j r I) :
    HistorySpec.IsHistoryInverseBranch h i j t I := by
  have hs : sphericalDisk (h.mark j) t ⊆ sphericalDisk (h.mark j) r :=
    fun _ hx => (show _ < t from hx).trans_le htr
  rcases hI with ⟨hij, _, hU, ⟨hhol, hinj⟩, hmap, hmark, heq⟩
  exact ⟨hij, ht, hs.trans hU, ⟨⟨by
      convert (Metric.isOpen_ball : IsOpen (Metric.ball (h.mark j) t)) using 1
      ext p
      simp only [Metric.mem_ball, dist_comm p (h.mark j), sphericalSpace_dist]
      rfl,
    fun p hp => hhol.2 p (hs hp)⟩, hinj.mono hs⟩,
    hmap.mono_left hs, hmark, heq.mono hs⟩

private theorem separated_choose {F : Filter ℕ} (hF : F ≤ atTop)
    {X : ℕ → Type*} (default : ∀ n, X n) (P : (n : ℕ) → X n → ℕ → Prop)
    (h : ∀ k, ∀ᶠ n in F, ∃ x, ∀ j ≤ k, P n x j) :
    ∃ x : ∀ n, X n, ∀ j, ∀ᶠ n in F, P n (x n) j := by
  classical
  -- Choose a witness that passes the longest available initial list of tests.
  let depths (n : ℕ) := (Finset.range (n + 1)).filter fun k => ∃ x, ∀ j < k, P n x j
  have hnonempty (n : ℕ) : (depths n).Nonempty := ⟨0, by
    simp only [depths, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, default n, fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  let depth (n : ℕ) := (depths n).max' (hnonempty n)
  have hdepth (n : ℕ) : depth n ∈ depths n := (depths n).max'_mem (hnonempty n)
  have hpick (n : ℕ) : ∃ x, ∀ j < depth n, P n x j :=
    (Finset.mem_filter.mp (hdepth n)).2
  choose x hx using hpick
  refine ⟨x, fun j => ?_⟩
  filter_upwards [h j, hF (eventually_ge_atTop (j + 1))] with n hn hnj
  apply hx n j
  refine Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ((depths n).le_max' _ ?_)
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    hn.imp fun x hx k hk => hx k (Nat.le_of_lt_succ hk)⟩

private theorem separated_green {d : ℕ} {f : Rat d} {H : Set S} {F : Filter ℕ}
    (hthick : IsUniformlyThick (range (LeveldefsSpec.levelDomain f H)))
    (hshrink : ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ n ≥ M, ∀ z ∈ juliaSet f,
      LeveldefsSpec.levelRadius f H n z < ε)
    (bands : ℕ → HiBandSpec.HistoryBandData f)
    (hlevels : ∀ n, (bands n).levels = LeveldefsSpec.levelDomain f H)
    (hJ : ∀ n i, (bands n).history.mark i ∈ juliaSet f)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n i, 0 < i.val →
      δ ≤ sphericalDistToSet ((bands n).history.mark i) (DegreeDefsSpec.criticalSet univ f.val))
    (ha : Tendsto (fun n => (bands n).a.val) F atTop) :
    Tendsto (fun n => let b := bands n
      HiBandSpec.historyBandGreenHeight b.history b.cutoffs b.a b.l) F (𝓝 0) := by
  classical
  obtain ⟨_, B, _, hB, hcomp⟩ := hthick.2
  obtain ⟨hgreen, _, _, _, hsuper⟩ := uniformlyThick_green hthick
  obtain ⟨_, _, _, _, _, _, hgreen⟩ := hgreen
  apply Metric.tendsto_nhds.2
  intro ε hε
  -- The Green superlevel bound puts a mark within a constant times its boundary distance.
  obtain ⟨C, hC, hCbound⟩ := hsuper (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := hshrink (δ / (C * B)) (div_pos hδ (mul_pos hC hB))
  filter_upwards [tendsto_atTop.1 ha M] with n hn
  let b := bands n
  let V := HiBandSpec.historyBandGreenValues b.history b.cutoffs b.a b.l
  have hb : ∀ v ∈ V, 0 ≤ v ∧ v ≤ ε / 2 := by
    rintro v ⟨i, c, hai, _, _, rfl⟩
    let U := b.levels b.a.val
    let y := b.history.mark i
    have hU : U ∈ range (LeveldefsSpec.levelDomain f H) := ⟨b.a.val, (congrFun (hlevels n) _).symm⟩
    have hy : y ∈ U := b.history.system.1 hai.le (b.history.mem_level i)
    change 0 ≤ GreenSpec.sphereGreen U c.val y ∧ GreenSpec.sphereGreen U c.val y ≤ ε / 2
    by_cases hc : y ∈ connectedComponentIn U c.val \ {c.val}
    · have hx : c.val ∈ U := by
        by_contra hx
        rw [connectedComponentIn_eq_empty hx] at hc
        exact hc.1
      have hg := (hgreen U hU c.val hx).1
      refine ⟨((sphereGreen_isLeast hg).1.2.2.2.2 y hc).le, ?_⟩
      by_contra! hv
      have hd := hCbound U hU c.val hx y (by
        unfold GreenSpec.sphereGreenExtended
        rw [ite_eq_right (fun he => hc.2 he.1)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hv)
      have hclose : sphericalDist c.val y ≤ C * CoverdefsSpec.boundaryDistance U y :=
        hd.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
      have hr := hM b.a.val hn y (hJ n i)
      have hd' := ((hcomp U hU).2 y hy).2
      rw [show U = LeveldefsSpec.levelDomain f H b.a.val from congrFun (hlevels n) _] at hd'
      change CoverdefsSpec.boundaryDistance (LeveldefsSpec.levelDomain f H b.a.val) y ≤ B * LeveldefsSpec.levelRadius f H b.a.val y at hd'
      have hdlt := mul_lt_mul_of_pos_left
        (hd'.trans_lt (mul_lt_mul_of_pos_left hr hB)) hC
      have hsep' := hsep n i (by
        have : b.a.val < i.val := hai
        omega)
      have hinf : sphericalDistToSet y (DegreeDefsSpec.criticalSet univ f.val) ≤ sphericalDist c.val y := by
        simpa only [CoverdefsSpec.boundaryDistance, compl_compl, sphericalSpace_dist, dist_comm] using
          (show CoverdefsSpec.boundaryDistance (DegreeDefsSpec.criticalSet univ f.val)ᶜ y ≤ dist c.val y by
            rw [boundary_eq_infDist, compl_compl, dist_comm]
            exact Metric.infDist_le_dist_of_mem c.property)
      rw [show U = LeveldefsSpec.levelDomain f H b.a.val from congrFun (hlevels n) _] at hclose
      have hcancel : C * (B * (δ / (C * B))) = δ := by field_simp
      rw [hcancel] at hdlt
      exact (hsep'.trans hinf).not_gt (hclose.trans_lt hdlt)
    · have hz : GreenSpec.sphereGreen U c.val y = 0 := sphereGreen_eq_zero hc
      exact ⟨hz.ge, hz.le.trans (half_pos hε).le⟩
  change dist (if V.Nonempty then sSup V else 0) (0 : ℝ) < ε
  split_ifs with hv
  · have hupper : sSup V ≤ ε / 2 := csSup_le hv fun v hv => (hb v hv).2
    obtain ⟨v, hvm⟩ := hv
    have hlower := (hb v hvm).1.trans
      (le_csSup (show BddAbove V from ⟨ε / 2, fun t ht => (hb t ht).2⟩) hvm)
    simpa [Real.dist_eq, abs_of_nonneg hlower] using hupper.trans_lt (half_lt_self hε)
  · simpa using hε

private theorem separated_chart {c : SphereCoordinate} {u : UnitPhase} {x : S}
    (hx : x ∈ (sphereCoordinate c).source) {s R τ : ℝ} (hs : 0 < s) (_hR : 0 < R)
    (hτ : 0 ≤ τ) (hsmall : s * (R + τ) < Real.pi / 4)
    {G : S → S} (hdisp : ∀ Z ∈ Metric.ball (0 : ℂ) R,
      sphericalDist (G (DiskSpec.A c u x s Z)) (DiskSpec.A c u x s Z) ≤ τ * s) :
    let A := DiskSpec.A c u x s
    MapsTo (G ∘ A) (Metric.ball (0 : ℂ) R) (A '' univ) ∧
      ∀ Z ∈ Metric.ball (0 : ℂ) R, ‖chartInverse univ A (G (A Z)) - Z‖ ≤ 2 * τ := by
  let A := DiskSpec.A c u x s
  have hresult (Z : ℂ) (hZ : Z ∈ Metric.ball (0 : ℂ) R) :
      G (A Z) ∈ A '' univ ∧ ‖chartInverse univ A (G (A Z)) - Z‖ ≤ 2 * τ := by
    have hZR : ‖Z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hZ
    have hzdist : sphericalDist x (A Z) < R * s := by
      change DiskSpec.sphericalDist x (DiskSpec.A c u x s Z) < _
      rw [physicalChart_dist c u x hx s hs]
      exact (Real.arctan_le_self (by positivity)).trans_lt (by nlinarith)
    have hgdist : sphericalDist x (G (A Z)) < Real.pi / 4 := by
      have htri := dist_triangle x (A Z) (G (A Z))
      rw [dist_comm (A Z) (G (A Z))] at htri
      simp only [sphericalSpace_dist] at htri
      linarith [hdisp Z hZ]
    have himage := physicalChart_disk c u x hx s hs (Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos])
    have hmem : G (A Z) ∈ A '' disk 0 (Real.tan (Real.pi / 4) / s) := by
      rw [show A = DiskSpec.A c u x s from rfl, himage]
      exact hgdist
    obtain ⟨W, hW, hWG⟩ := hmem
    refine ⟨⟨W, mem_univ _, hWG⟩, ?_⟩
    have hi : Function.Injective A := by
      intro a b hab
      have hco := (rotationAt_isometry c u x).1.injective hab
      have hm := OnePoint.coe_injective hco
      exact mul_left_cancel₀ (by exact_mod_cast hs.ne') hm
    rw [← hWG]
    change ‖Function.invFunOn A univ (A W) - Z‖ ≤ 2 * τ
    rw [hi.injOn.leftInvOn_invFunOn (mem_univ W)]
    have hW : s * ‖W‖ < 1 := by
      have hh : ‖W‖ < 1 / s := by
        simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right, Real.tan_pi_div_four] using hW
      simpa only [mul_comm] using (lt_div_iff₀ hs).mp hh
    have hZ : s * ‖Z‖ < 1 := by
      apply Real.arctan_strictMono.lt_iff_lt.mp
      rw [Real.arctan_one, ← physicalChart_dist c u x hx s hs Z]
      exact hzdist.trans (by nlinarith)
    have hscomplex : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
    have hsqrt (z : ℂ) (hz : s * ‖z‖ < 1) :
        Real.sqrt (1 + ‖(s : ℂ) * z‖ ^ 2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      rw [norm_mul, hscomplex]
      nlinarith [mul_nonneg hs.le (norm_nonneg z)]
    let den := Real.sqrt (1 + ‖(s : ℂ) * W‖ ^ 2) * Real.sqrt (1 + ‖(s : ℂ) * Z‖ ^ 2)
    have hden : den ≤ 2 := calc
      den ≤ Real.sqrt 2 * Real.sqrt 2 :=
        mul_le_mul (hsqrt W hW) (hsqrt Z hZ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
    have hd := (sphericalChordalBounds (A W) (A Z)).2.2.trans (hWG ▸ hdisp Z ‹_›)
    change D12Complex.Chordal.chordal (DiskSpec.rotationAt c u x (sphereFinite ((s : ℂ) * W)))
      (DiskSpec.rotationAt c u x (sphereFinite ((s : ℂ) * Z))) ≤ τ * s at hd
    rw [rotationAt_chordal, D12Complex.Chordal.chordal_finite, ← mul_sub, norm_mul, hscomplex] at hd
    change s * ‖W - Z‖ / den ≤ τ * s at hd
    have hdenpos : 0 < den := by dsimp [den]; positivity
    have hmul := ((div_le_iff₀ hdenpos).mp hd).trans
      (mul_le_mul_of_nonneg_left hden (mul_nonneg hτ hs.le))
    apply le_of_mul_le_mul_left _ hs
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  exact ⟨fun Z hZ => (hresult Z hZ).1, fun Z hZ => (hresult Z hZ).2⟩

set_option maxHeartbeats 1500000 in
theorem historySeparatedRepetition_conditional
    (hone : HiOneBandSpec.historyOneBandRepetition_type) :
    RbSeparatedSpec.historySeparatedRepetition_type := by
  classical
  intro d f H hH F hF N h s hJ hcrit hterm hs hbig
  by_cases hbot : F = ⊥
  · subst F
    exact ⟨1, 1, one_pos, one_pos, fun _ => 0, fun _ => id, by simp, by simp⟩
  have : F.NeBot := ⟨hbot⟩
  obtain ⟨δ, hδ, hsep⟩ := hcrit
  obtain ⟨δ₀, hδ₀, hsep₀⟩ := hterm
  obtain ⟨hthick, _, _, hshrink, _⟩ := levelLayers f H hH
  obtain ⟨L₀, B₀, hL₀, hB₀, hgeo⟩ := hthick.2
  let U := LeveldefsSpec.levelDomain f H
  let w (n : ℕ) := HistorySpec.historyWidth (h n)
  let ρ (n : ℕ) := HistorySpec.historyRadius (h n) 0
  let lo := δ₀ / B₀
  have hlo : 0 < lo := div_pos hδ₀ hB₀
  have hρ (n : ℕ) : lo ≤ ρ n := by
    have hub := ((hgeo (U 0) (mem_range_self 0)).2 _ ((h n).mem_level 0)).2
    have heq : CoverdefsSpec.boundaryDistance (U 0) ((h n).mark 0) =
        sphericalDistToSet ((h n).mark 0) H := by
      simp [U, LeveldefsSpec.levelDomain, RatdefsSpec.ratIterate,
        CoverdefsSpec.boundaryDistance]
    rw [heq] at hub
    apply (div_le_iff₀ hB₀).2
    rw [mul_comm]
    exact (hsep₀ n).trans hub
  have hw₀ (n : ℕ) : w n 0 = ρ n := historyWidth_zero (h n)
  let M := Real.pi / (2 * L₀)
  have hM : 0 < M := div_pos Real.pi_pos (by positivity)
  have hrbound (i : ℕ) (c : S) : CoverdefsSpec.coveringRadius (U i) c ≤ M := by
    by_cases hci : c ∈ U i
    · obtain ⟨σ, hσ, htr⟩ := hthick.1
      obtain ⟨p, hp, _⟩ := htr (U i) (mem_range_self i)
      have hd : CoverdefsSpec.boundaryDistance (U i) c ≤ sphericalDist c p := by
        rw [boundary_eq_infDist, ← sphericalSpace_dist]
        exact Metric.infDist_le_dist_of_mem hp
      have hl := ((hgeo (U i) (mem_range_self i)).2 c hci).1
      have hh := hl.trans (hd.trans (sphericalDist_le_half_pi c p))
      dsimp [M]
      apply (le_div_iff₀ (by positivity : 0 < 2 * L₀)).2
      linarith
    · have hz := levelRadius_eq_zero_of_not_mem f H i c hci
      exact hz.le.trans hM.le
  let m : HistorySpec.HistoryCutoffs f := fun _ => 0
  let units : HistorySpec.HistoryUnits f := fun _ => ⟨M, hM⟩
  let ε₀ := δ / M
  have hε₀ : 0 < ε₀ := div_pos hδ hM
  have hclear (n : ℕ) : HistorySpec.HasHistoryClearance (h n) 1 ε₀ m units := by
    refine ⟨one_pos, hε₀, fun i hi c => ⟨?_, ?_⟩⟩
    · exact fun hc => (not_lt_of_ge zero_le) hc |>.elim
    · intro _
      refine ⟨?_, hrbound i.val c.val⟩
      change δ / M * M ≤ sphericalDist ((h n).mark i) c.val
      rw [div_mul_cancel₀ _ hM.ne']
      apply (hsep n i (by omega)).trans
      have hbd : CoverdefsSpec.boundaryDistance (DegreeDefsSpec.criticalSet univ f.val)ᶜ ((h n).mark i) ≤
          dist ((h n).mark i) c.val := by
        rw [boundary_eq_infDist, compl_compl]
        exact Metric.infDist_le_dist_of_mem c.property
      simpa [CoverdefsSpec.boundaryDistance, sphericalSpace_dist] using hbd
  obtain ⟨β, _, _, _, _, _, _, hβ, _, _, _, _, _, _, hlocal⟩ :=
    historyLocalEstimates f (range U) hthick 1 ε₀ one_pos hε₀
  have hlw (n : ℕ) := hlocal (h n) (Subset.rfl) m units (hclear n)
  have hwidth (n : ℕ) : Antitone (w n) ∧ ∀ i, β ^ i.val * w n 0 ≤ w n i :=
    separated_widths hβ (hlw n).1 (hlw n).2.2.1
  obtain ⟨A, κ, κ₀, hA, hκ, hκ₀, hrepetition⟩ :=
    hone f (range U) hH.1 hthick 1 ε₀ one_pos hε₀
  have hApos : 0 < A := by linarith
  obtain ⟨C, hCnonneg, hC⟩ := hbig.2.exists_nonneg
  let K := A * (C + 1)
  have hK : 0 < K := mul_pos hApos (by linarith [hCnonneg])
  let b := β * (K / A)
  have hb : 0 < b := mul_pos hβ.1 (div_pos hK hApos)
  let R := min (κ₀ * K) (κ * b)
  have hR : 0 < R := lt_min (mul_pos hκ₀ hK) (mul_pos hκ.1 hb)
  have hKs : Tendsto (fun n => 2 * K * s n) F (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * K)).mul hs
  let good (n : ℕ) := 0 < s n ∧ w n (Fin.last (N n)) ≤ C * s n ∧
    2 * K * s n < β * lo
  have hgood : ∀ᶠ n in F, good n := by
    filter_upwards [hbig.1, hC.bound, hKs.eventually_lt_const (mul_pos hβ.1 hlo)] with n hsn hn ht
    have hp : 0 < HistorySpec.historyWidth (h n) (Fin.last (N n)) := (hlw n).1 _
    refine ⟨hsn, ?_, ht⟩
    simpa [w, Real.norm_eq_abs, abs_of_pos hsn, abs_of_pos hp] using hn
  obtain ⟨n₀, hn₀⟩ := hgood.exists
  -- The frozen band interface requires a complete band at every index.
  let g (n : ℕ) := if good n then n else n₀
  have hg (n : ℕ) : good (g n) := by dsimp [g]; split_ifs with hh <;> assumption
  have hgeq : g =ᶠ[F] id := hgood.mono fun n hn => ite_eq_left hn
  have hs' : Tendsto (s ∘ g) F (𝓝 0) :=
    hs.congr' (hgeq.mono fun n hn => congrArg s hn.symm)
  have hsmall (n : ℕ) : ∃ k, let t := K * s (g n)
      t ≤ HiBandSpec.historyBandScale (ρ (g n)) k ∧
        HiBandSpec.historyBandScale (ρ (g n)) k < 2 * t := by
    have hp := hg n
    apply separated_grid (mul_pos hK hp.1)
    have ht : 0 < K * s (g n) := mul_pos hK hp.1
    have hβlo := mul_lt_of_lt_one_left hlo hβ.2
    exact (show K * s (g n) ≤ lo by linarith [hp.2.2]).trans (hρ _)
  choose grid hgrid using hsmall
  let e (n : ℕ) := HiBandSpec.historyBandScale (ρ (g n)) (grid n)
  have hend (n : ℕ) :
      ∃ a l, HiBandSpec.IsCompleteHistoryBand (h (g n)) A (ρ (g n)) (grid n) a l ∧
        1 ≤ a.val ∧ w (g n) a ≤ e n / β ∧ β * (e n / A) ≤ w (g n) l := by
    have hp := hg n
    have he : 0 < e n := (mul_pos hK hp.1).trans_le (hgrid n).1
    have hupper : e n < β * lo := (by
      simpa [e, mul_assoc] using (hgrid n).2 : e n < 2 * K * s (g n)).trans hp.2.2
    have hinit : e n ≤ w (g n) 0 := by
      rw [hw₀]
      exact (hupper.trans (mul_lt_of_lt_one_left hlo hβ.2)).le.trans (hρ _)
    have hfinal : w (g n) (Fin.last (N (g n))) ≤ e n / A := by
      apply (le_div_iff₀ hApos).2
      calc
        w (g n) (Fin.last (N (g n))) * A ≤ (C * s (g n)) * A :=
          mul_le_mul_of_nonneg_right hp.2.1 hApos.le
        _ ≤ K * s (g n) := by dsimp [K]; nlinarith [mul_pos hApos hp.1]
        _ ≤ e n := (hgrid n).1
    obtain ⟨a, l, ha, hl, hwa, hwl⟩ :=
      separated_endpoints hβ.1 hA he (hlw (g n)).1 (hlw (g n)).2.2.1 hinit hfinal
    refine ⟨a, l, ⟨hA, by linarith [hlo.trans_le (hρ (g n))], le_rfl, hfinal, ha, hl⟩,
      ?_, hwa, hwl⟩
    have hN : 0 < N (g n) := by
      have hh : a.val < l.val := hl.1.1
      omega
    let i : Fin (N (g n) + 1) := ⟨1, by omega⟩
    have hwi := (hwidth (g n)).2 i
    change β ^ 1 * w (g n) 0 ≤ w (g n) i at hwi
    rw [pow_one, hw₀] at hwi
    have hei := hupper.le.trans ((mul_le_mul_of_nonneg_left (hρ _) hβ.1.le).trans hwi)
    exact ha.2 hei
  choose a l hbdata using hend
  let bands (n : ℕ) : HiBandSpec.HistoryBandData f :=
    ⟨N (g n), U, h (g n), m, units, ρ (g n), grid n, a n, l n⟩
  have hwa (n : ℕ) : w (g n) (a n) ≤ (2 * K / β) * s (g n) := by
    apply ((hbdata n).2.2.1).trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hβ.1.le
    simpa [e, mul_assoc] using (hgrid n).2.le
  have hwa_zero : Tendsto (fun n => w (g n) (a n)) F (𝓝 0) := by
    have hlim : Tendsto (fun n => (2 * K / β) * s (g n)) F (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * K / β)).mul hs'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => ((hlw (g n)).1 _).le) hwa
  have ha_inf : Tendsto (fun n => (a n).val) F atTop := by
    apply tendsto_atTop.2
    intro j
    have hpos : 0 < β ^ j * lo := mul_pos (pow_pos hβ.1 _) hlo
    filter_upwards [hwa_zero.eventually_lt_const hpos] with n hn
    by_contra! ha'
    have hpow : β ^ j ≤ β ^ (a n).val :=
      calc
        β ^ j = β ^ (a n).val * β ^ (j - (a n).val) := by
          rw [← pow_add, Nat.add_sub_of_le ha'.le]
        _ ≤ β ^ (a n).val :=
          mul_le_of_le_one_right (pow_nonneg hβ.1.le _) (pow_le_one₀ hβ.1.le hβ.2.le)
    have hh := (hwidth (g n)).2 (a n)
    rw [hw₀] at hh
    exact hn.not_ge ((mul_le_mul hpow (hρ (g n)) hlo.le (pow_nonneg hβ.1.le _)).trans hh)
  have hbs : HiBandSpec.IsSmallGreenBandSequence F 1 ε₀ A bands := by
    refine ⟨hA, ?_, fun n => ⟨hclear _, (hbdata n).1, (hbdata n).2.1,
      fun c => Or.inr (fun i _ _ => zero_le)⟩, ?_, ?_⟩
    · have heq : {V | ∃ n i, (bands n).levels i = V} = range U := by
        ext V
        constructor
        · rintro ⟨_, i, rfl⟩
          exact mem_range_self i
        · rintro ⟨i, rfl⟩
          exact ⟨0, i, rfl⟩
      exact heq ▸ hthick
    · change Tendsto (fun n => w (g n) (a n) / ρ (g n)) F (𝓝 0)
      have hlim : Tendsto (fun n => w (g n) (a n) / lo) F (𝓝 0) := by
        simpa using hwa_zero.div_const lo
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => div_nonneg ((hlw _).1 _).le (hlo.trans_le (hρ _)).le)
        (fun n => div_le_div_of_nonneg_left ((hlw _).1 _).le hlo (hρ _))
    · exact separated_green hthick hshrink bands (fun _ => rfl)
        (fun n i => hJ (g n) i) hδ (fun n i => hsep (g n) i) ha_inf
  let X (n : ℕ) := Fin (N n + 1) × (S → S)
  let valid (n : ℕ) (p : X n) :=
    0 < p.1.val ∧ p.1.val < N n ∧ b * s n ≤ w n p.1 ∧
      HistorySpec.IsHistoryInverseBranch (h n) p.1 0 (R * s n) p.2
  let small (n : ℕ) (p : X n) (j : ℕ) :=
    ∀ z ∈ sphericalDisk ((h n).mark 0) (R * s n),
      sphericalDist (p.2 z) z + sphericalDist (ratIterate f p.1.val z) z ≤
        (1 / ((j : ℝ) + 1)) * s n
  have hpick (k : ℕ) : ∀ᶠ n in F, ∃ p : X n, ∀ j ≤ k, valid n p ∧ small n p j := by
    let τ := (1 / ((k : ℝ) + 1)) / (2 * K)
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hrep := hrepetition F bands (fun _ => Subset.rfl) hbs τ hτ
    filter_upwards [hrep, hgood] with n hn hgn
    have heq : g n = n := ite_eq_left hgn
    suffices aux : ∃ p : X (g n), ∀ j ≤ k, valid (g n) p ∧ small (g n) p j by
      rwa [heq] at aux
    rcases hn with ⟨_, _, L, D, I, hLa, hD, hLD, hI, _, _, hdisp⟩
    change 0 < D.val at hD
    have hDl : D ≤ l n := by
      change D.val ≤ (l n).val
      change L.val + D.val ≤ (l n).val at hLD
      omega
    have hLN : (l n).val ≤ N (g n) := by
      have := (l n).isLt
      omega
    have hDlt : D.val < N (g n) := by
      have hL : 0 < L.val := (Nat.zero_le _).trans_lt hLa
      exact (show D.val < L.val + D.val by omega).trans_le (hLD.trans hLN)
    have hws : b * s (g n) ≤ w (g n) D := calc
      b * s (g n) = β * ((K * s (g n)) / A) := by dsimp [b]; ring
      _ ≤ β * (e n / A) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hgrid n).1 hApos.le) hβ.1.le
      _ ≤ w (g n) (l n) := (hbdata n).2.2.2
      _ ≤ w (g n) D := (hwidth _).1 hDl
    have hsn := (hg n).1
    have hRs : R * s (g n) ≤ κ * w (g n) D :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hsn.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hws hκ.1.le)
    have hRs' : R * s (g n) ≤ κ₀ * e n :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hsn.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hgrid n).1 hκ₀.le)
    refine ⟨⟨D, I D⟩, fun j hj => ⟨⟨hD, hDlt, hws,
      restrict_history_inverse (mul_pos hR hsn) hRs hI⟩, ?_⟩⟩
    intro z hz
    have hh := hdisp z ((show _ < R * s (g n) from hz).trans_le hRs')
    have heupper : e n ≤ (2 * K) * s (g n) := by
      simpa [e, mul_assoc] using (hgrid n).2.le
    have hcanc : τ * ((2 * K) * s (g n)) = (1 / ((k : ℝ) + 1)) * s (g n) := by
      dsimp [τ]
      field_simp
    apply hh.trans ((mul_le_mul_of_nonneg_left heupper hτ.le).trans _)
    rw [hcanc]
    gcongr
  obtain ⟨p, hp⟩ := separated_choose hF (fun _ => (0, id) : ∀ n, X n)
    (fun n p j => valid n p ∧ small n p j) hpick
  refine ⟨b, R, hb, hR, fun n => (p n).1, fun n => (p n).2,
    (hp 0).mono fun _ hn => hn.1, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  let t := 1 / ((k : ℝ) + 1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htε : 4 * t < ε := by
    have hden : 0 < (k : ℝ) + 1 := by positivity
    have hk' := (div_lt_iff₀ hε).mp hk
    have : 4 / ((k : ℝ) + 1) < ε := (div_lt_iff₀ hden).2 (by nlinarith)
    rwa [show 4 * t = 4 / ((k : ℝ) + 1) by dsimp [t]; ring]
  have hlarge : Tendsto (fun n => s n * (R + t)) F (𝓝 0) := by
    simpa using hs.mul_const (R + t)
  filter_upwards [hp k, hbig.1, hlarge.eventually_lt_const (by positivity : 0 < Real.pi / 4)]
    with n hpn hsn hsmalln
  intro c u hx
  let C := DiskSpec.A c u ((h n).mark 0) (s n)
  let P := ratIterate f (p n).1.val
  have hphysical (Z : ℂ) (hZ : Z ∈ Metric.ball (0 : ℂ) R) :
      C Z ∈ sphericalDisk ((h n).mark 0) (R * s n) := by
    have hZn : ‖Z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hZ
    change DiskSpec.sphericalDist ((h n).mark 0) (DiskSpec.A c u ((h n).mark 0) (s n) Z) < R * s n
    rw [physicalChart_dist c u _ hx _ hsn]
    exact (Real.arctan_le_self (by positivity)).trans_lt (by nlinarith)
  have hI := separated_chart (u := u) hx hsn hR ht hsmalln (G := (p n).2)
    fun Z hZ => (le_add_of_nonneg_right
      (by simpa only [← sphericalSpace_dist] using (dist_nonneg (x := P (C Z)) (y := C Z)))).trans
        (hpn.2 (C Z) (hphysical Z hZ))
  have hP := separated_chart (u := u) hx hsn hR ht hsmalln (G := P)
    fun Z hZ => (le_add_of_nonneg_left
      (by simpa only [← sphericalSpace_dist] using (dist_nonneg (x := (p n).2 (C Z)) (y := C Z)))).trans
        (hpn.2 (C Z) (hphysical Z hZ))
  refine ⟨hI.1, hP.1, fun Z hZ => ?_⟩
  exact (add_le_add (hI.2 Z hZ) (hP.2 Z hZ)).trans_lt (by linarith)

end YeChenII

theorem _root_.«YeChenII».«historySeparatedRepetition» : _root_.«YeChenII».«RbSeparatedSpec».«historySeparatedRepetition_type» :=
  @_root_.«YeChenII».«historySeparatedRepetition_conditional» (@_root_.«YeChenII».«historyOneBandRepetition»)
