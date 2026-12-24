import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSeparatedAffine
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAwayWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAffineTimes
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.TwoBands
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import Mathlib.Topology.MetricSpace.Thickening

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAwayWidth
open Filter Function Set Metric
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.CPuzzleDef
open Specs.YeChenExp.CWidthDef
open Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.CInverse
open Specs.YeChenExp.MAwayWidth
open Specs.YeChenExp.MSeparatedAffine
open MCompactSetup MAffineTimes

local notation "expMap" => Specs.YeChenExp.Exp.f
local notation "chart" => Specs.YeChenExp.MCompactSetup.tau
local notation "chartInv" => Specs.YeChenExp.MCompactSetup.tauInv
local notation "orbitMap" => Specs.YeChenExp.MCompactSetup.phi
local notation "returnMap" => Specs.YeChenExp.MCompactSetup.normalizedReturn
local notation "times" => Specs.YeChenExp.MCompactSetup.intermediateTimes
local notation "signedMap" => Specs.YeChenExp.MCompactSetup.signedIterate

noncomputable section

variable {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}

private theorem backward_mem (d : CompactData c μ) (i : ℕ) :
    (d.g^[i]) d.x ∈ d.K := by
  refine MapsTo.iterate (f := d.g) ?_ i d.x_mem_K
  intro z hz
  rw [← d.inverse_image_K]
  exact mem_image_of_mem _ hz

private theorem forward_backward (d : CompactData c μ) (i : ℕ) {z : ℂ} (hz : z ∈ d.K) :
    (expMap c)^[i] ((d.g^[i]) z) = z := by
  have hg : MapsTo d.g d.K d.K := fun w hw => d.inverse_image_K ▸ mem_image_of_mem _ hw
  have hr : LeftInvOn (expMap c) d.g d.K :=
    fun w hw => d.inversePair.2.2.2.2.2 (d.subset_stepDomain hw).2
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply (expMap c), iterate_succ_apply' d.g, hr (hg.iterate i hz), ih]

private theorem backward_sub (d : CompactData c μ) (n i : ℕ) (hi : i ≤ n) :
    (expMap c)^[n - i] ((d.g^[n]) d.x) = (d.g^[i]) d.x := by
  have heq : (d.g^[n]) d.x = (d.g^[n - i]) ((d.g^[i]) d.x) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hi]
  rw [heq, forward_backward d _ (backward_mem d i)]

private theorem fixed_cut (d : CompactData c μ) :
    ∃ Γ : Set ℂ, PuzzleBoundary c Γ ∧ CentralOrbitAvoids c Γ ∧ Disjoint d.K Γ := by
  obtain ⟨k₁, k₂, _, _, habove, _, k, hk, hΓ, ha, _⟩ :=
    two_bands d.standing.1 d.K d.isCompact_K
  refine ⟨_, hΓ, ha, disjoint_left.mpr ?_⟩
  intro z hz hzΓ
  rcases (show k = k₁ ∨ k = k₂ by simpa using hk) with rfl | rfl
  · exact (lt_irrefl _)
      (habove z hz z (Or.inl (by
        change z ∈ ⋂ j : ℕ, _ at hzΓ
        simpa using mem_iInter.mp hzΓ 0)))
  · exact (lt_irrefl _)
      (habove z hz z (Or.inr (by
        change z ∈ ⋂ j : ℕ, _ at hzΓ
        simpa using mem_iInter.mp hzΓ 0)))

private theorem orbit_away (d : CompactData c μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ d.K, δ ≤ ‖z‖ := by
  have h0 : (0 : ℂ) ∉ d.K := by
    rw [← d.image_K]
    rintro ⟨w, _, hw⟩
    exact f_ne_zero d.standing.1 w hw
  refine ⟨infDist 0 d.K, (d.isCompact_K.isClosed.notMem_iff_infDist_pos
    ⟨d.x, d.x_mem_K⟩).mp h0, ?_⟩
  intro w hw
  simpa [dist_comm] using infDist_le_dist_of_mem (x := (0 : ℂ)) hw

/-- A frequently bounded endpoint ratio would yield an ordinary sequence of
short returns contradicting the separation at the marked point. -/
private theorem separated_width_diverges (short : awayWidthReturn_type)
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ)
    {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ) (ha : CentralOrbitAvoids c Γ)
    {δ w₀ c₁ : ℝ} (hδ : 0 < δ) (hw₀ : 0 < w₀) (hc₁ : 0 < c₁)
    (haway : ∀ k, AwaySegment c Γ δ ((d.g^[n k]) d.x) (n k))
    (hw : ∀ k, additiveWidth c Γ ((d.g^[n k]) d.x) (n k) 0 0 = w₀)
    (hsep : ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale s k ≤ ‖(d.g^[j]) d.x - d.x‖) :
    Tendsto (fun k => additiveWidth c Γ ((d.g^[n k]) d.x) (n k) 0 (n k) / scale s k)
      (freeFilter ultra) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  by_contra hB
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbad : ∃ᶠ k in freeFilter ultra,
      (∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale s k ≤ ‖(d.g^[j]) d.x - d.x‖) ∧
      scale s k ≤ C ∧
      additiveWidth c Γ ((d.g^[n k]) d.x) (n k) 0 (n k) ≤ C * scale s k := by
    apply (not_eventually.mp hB).mp
    filter_upwards [hsep, s.tendsto_norm.eventually (gt_mem_nhds hC)] with k hs he hk
    exact ⟨hs, he.le, (div_le_iff₀ (scale_pos s k)).mp
      ((lt_of_not_ge hk).le.trans (le_max_right _ _))⟩
  have hselect (l : ℕ) := (hbad.and_eventually
    (s.tendsto_norm.eventually (gt_mem_nhds (Nat.one_div_pos_of_nat (n := l))))).exists
  choose σ hb hσ using hselect
  let e := scale s ∘ σ
  have he : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun k => (scale_pos s (σ k)).le) (fun k => (hσ k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall fun k => scale_pos s (σ k)⟩
  have hzero : Tendsto (fun k => w₀ / e k) atTop atTop := by
    simpa only [div_eq_mul_inv, comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp hpos).const_mul_atTop hw₀
  obtain ⟨r, hr, hs⟩ := short c Γ δ C hΓ ha (by simp [d.standing.2.1]) hδ hC
  obtain ⟨t, g, hg, ht, _, hlim⟩ :=
    hs (fun k => (d.g^[n (σ k)]) d.x) (n ∘ σ) e
      (Eventually.of_forall fun k => ⟨haway _, scale_pos s _, (hb k).2.1⟩)
      (by
        change Tendsto (fun k => Specs.YeChenExp.CWidthDef.additiveWidth c Γ
          ((d.g^[n (σ k)]) d.x) (n (σ k)) 0 0 / e k) atTop atTop
        have hfun : (fun k => Specs.YeChenExp.CWidthDef.additiveWidth c Γ
          ((d.g^[n (σ k)]) d.x) (n (σ k)) 0 0 / e k) = (fun k => w₀ / e k) := by
          funext k
          exact congrArg (fun w : ℝ => w / e k) (hw (σ k))
        rw [hfun]
        exact hzero) (Or.inl (Eventually.of_forall fun k => (hb k).2.2))
  have h0 : (0 : ℂ) ∈ disk 0 r := mem_ball_self hr
  have hsmall := (Metric.tendsto_nhds.mp (hlim.tendsto_at h0)) c₁ hc₁
  have hless := ht.eventually (gt_mem_nhds zero_lt_one)
  have := (hg.and (hsmall.and hless)).exists
  obtain ⟨k, ⟨ht₁, htn, _, hmark, _⟩, hsm, hlt⟩ := this
  have htlt : t k < n (σ k) := by
    by_contra! hh
    have heq : t k = n (σ k) := le_antisymm htn hh
    have hp : (n (σ k) : ℝ) ≠ 0 := by exact_mod_cast (show n (σ k) ≠ 0 by omega)
    simp [heq, hp] at hlt
  have hk := (hb k).1 (t k) ht₁ htlt
  simp only [comp_apply] at hmark
  rw [backward_sub d (n (σ k)) (t k) htn] at hmark
  have hx : (expMap c)^[n (σ k)] ((d.g^[n (σ k)]) d.x) = d.x :=
    forward_backward d _ d.x_mem_K
  change dist ((g k ((e k : ℂ) * 0) - (expMap c)^[n (σ k)] ((d.g^[n (σ k)]) d.x)) /
    (e k : ℂ)) 0 < c₁ at hsm
  rw [mul_zero, hmark, hx, dist_zero_right, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (show 0 < e k from scale_pos s (σ k))] at hsm
  exact (not_lt_of_ge hk) ((div_lt_iff₀ (scale_pos s (σ k))).mp hsm)

private theorem scaled_univalent {h : ℂ → ℂ} {x η : ℂ} {r : ℝ}
    (hη : η ≠ 0) (hu : UnivalentOn (disk 0 r) h) :
    UnivalentOn (disk 0 (r / ‖η‖)) (fun z => (h (η * z) - x) / η) := by
  have hm : MapsTo (η * ·) (disk 0 (r / ‖η‖)) (disk 0 r) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [norm_mul, mul_comm]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hη)).mp (mem_ball_zero_iff.mp hz)
  refine ⟨⟨isOpen_ball, fun z hz => ?_⟩, fun z hz w hw heq => ?_⟩
  · exact (((hu.1.2 _ (hm hz)).comp z (differentiableAt_id.const_mul η)).sub
      (differentiableAt_const x)).div_const _
  · have h' := (div_left_inj' hη).mp heq
    have h'' := hu.2 (hm hz) (hm hw) (sub_left_inj.mp h' )
    exact mul_left_cancel₀ hη h''

private theorem univalent_restrict_disk {h : ℂ → ℂ} {r R : ℝ} (hr : r ≤ R)
    (hh : UnivalentOn (disk 0 R) h) : UnivalentOn (disk 0 r) h :=
  ⟨⟨isOpen_ball, fun z hz => hh.1.2 z (ball_subset_ball hr hz)⟩,
    hh.2.mono (ball_subset_ball hr)⟩

private theorem step_neighborhood (d : CompactData c μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w, infDist w d.K < ε → w ∈ stepDomain d := by
  obtain ⟨ε, hε, hsub⟩ := d.isCompact_K.exists_cthickening_subset_open
    (d.inversePair.1.1.inter d.inversePair.2.1.1) d.subset_stepDomain
  exact ⟨ε, hε, fun w hw => hsub (thickening_subset_cthickening ε d.K ((mem_thickening_iff_infDist_lt ⟨d.x, d.x_mem_K⟩).mpr hw))⟩

/-- A common omitted point bounds the marked derivatives by the quarter
theorem. The two-point bound then controls displacement on a smaller disk. -/
private theorem close_to_mark {p : ℂ} {h : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hu : UnivalentOn (disk 0 r) h) (hp : p ∉ h '' disk 0 r)
    {C : ℝ} (hC : 0 < C)
    (hq : ∀ z ∈ closedBall (0 : ℂ) (1 / 2 * r), z ≠ 0 →
      ‖(h z - h 0) / z‖ ≤ C * ‖deriv h 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    ‖h z - h 0‖ ≤ 4 * C * ‖p - h 0‖ * (‖z‖ / r) := by
  have hquarter : r * ‖deriv h 0‖ / 4 ≤ ‖p - h 0‖ := by
    by_contra! hlt
    exact hp (quarter h 0 r hr hu (mem_ball.mpr (by simpa [dist_eq_norm] using hlt)))
  by_cases h0 : z = 0
  · simp [h0]
  have hz' := hq z (by simpa [mem_closedBall, dist_zero_right, div_eq_mul_inv, mul_comm] using hz) h0
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h0)] at hz'
  apply hz'.trans
  have hh : ‖deriv h 0‖ ≤ 4 * ‖p - h 0‖ / r := by
    rw [le_div_iff₀ hr]
    nlinarith
  calc
      C * ‖deriv h 0‖ * ‖z‖ ≤ C * (4 * ‖p - h 0‖ / r) * ‖z‖ := by gcongr
      _ = _ := by ring

/-- The quarter theorem and orbit reversal exclude unbounded derivatives.
The half-disk quotient estimate then identifies the limit from the values
and derivatives at the mark. -/
private theorem affine_limit_of_expanding_disks
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ)
    (hn : ∀ᶠ k in freeFilter ultra, 0 < n k)
    (hu : ∀ R : ℝ, 0 < R → ∀ᶠ k in freeFilter ultra,
      UnivalentOn (disk 0 R) (returnMap d s k (n k)))
    (hdom : ∀ R : ℝ, 0 < R → ∀ᶠ k in freeFilter ultra,
      closedBall 0 R ⊆ orbitDomain d s k (n k))
    {B : ℝ} (hB : ∀ᶠ k in freeFilter ultra, ‖returnMap d s k (n k) 0‖ ≤ B) :
    ∃ a b : ℂ, a ≠ 0 ∧ NormalizedConverges d s (fun k => (n k : ℤ)) (fun z => a * z + b) := by
  let F := fun k => returnMap d s k (n k)
  let A := fun k => deriv (F k) 0
  let b₀ := fun k => F k 0
  have hnonzero : ∀ᶠ k in freeFilter ultra, ((n k : ℕ) : ℤ) ≠ 0 :=
    hn.mono fun k hk => by exact_mod_cast (Nat.ne_of_gt hk)
  have hbounded : ∃ D : ℝ, ∀ᶠ k in freeFilter ultra, ‖A k‖ ≤ D := by
    by_contra h
    push Not at h
    have hinf : Tendsto (fun k => ‖A k‖) (freeFilter ultra) atTop := by
      rw [Filter.tendsto_atTop]
      intro D
      exact ((Ultrafilter.frequently_iff_eventually (f := ultra.1)).mp
        (h D)).mono fun k hk => hk.le
    have hneg : NormalizedConverges d s (fun k => -(n k : ℤ)) (fun _ => 0) := by
      have himage (R ρ : ℝ) (hρ : 0 < ρ) :
          ∀ᶠ k in freeFilter ultra, ∀ w ∈ closedBall (0 : ℂ) R,
            w ∈ orbitDomain d s k (-(n k : ℤ)) ∧
            returnMap d s k (-(n k : ℤ)) w ∈ disk 0 ρ := by
        filter_upwards [hu ρ hρ, hdom ρ hρ, hB,
          (Filter.tendsto_atTop.mp hinf) (4 * (R + B + 1) / ρ)] with k hU hD hbk hk w hw
        have hq := quarter (F k) 0 ρ hρ hU
        have hwm : w ∈ disk (F k 0) (ρ * ‖A k‖ / 4) := by
          change dist w (F k 0) < _
          have hh : dist w (F k 0) ≤ R + B := by
            simpa using (dist_triangle w 0 (F k 0)).trans
              (add_le_add (mem_closedBall.mp hw) (by simpa using hbk))
          rw [div_le_iff₀ hρ] at hk
          nlinarith
        obtain ⟨z, hz, rfl⟩ := hq hwm
        obtain ⟨hrev, hpath⟩ := reverse_orbit d s k (n k) z (hD (ball_subset_closedBall hz))
        refine ⟨hrev, ?_⟩
        have ht : -(n k : ℤ) ∈ times (-(n k : ℤ)) := by
          change min 0 (-(n k : ℤ)) ≤ -(n k : ℤ) ∧ -(n k : ℤ) ≤ max 0 (-(n k : ℤ))
          exact ⟨min_le_right _ _, le_max_right _ _⟩
        have heq := hpath (-(n k : ℤ)) ht
        change orbitMap d s k (-(n k : ℤ)) (F k z) = orbitMap d s k _ z at heq
        rw [add_neg_cancel] at heq
        have hphi : orbitMap d s k 0 z = chart d.x s k z := by
          simp [Specs.YeChenExp.MCompactSetup.phi, Specs.YeChenExp.MCompactSetup.signedIterate]
        rw [hphi] at heq
        simpa [Specs.YeChenExp.MCompactSetup.normalizedReturn, heq] using hz
      apply (normalizedConverges_iff_closedBall ..).2
      intro R hR
      refine ⟨(himage R 1 zero_lt_one).mono fun k hk w hw => (hk w hw).1, ?_⟩
      rw [tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [himage R ε hε] with k hk z hz
      simpa [dist_comm] using (mem_ball.mp (hk z hz).2)
    have hnot := no_contracting_limit d s (fun k => -(n k : ℤ)) 0 0
      (hnonzero.mono fun k hk => neg_ne_zero.mpr hk) (by simpa using hneg)
    norm_num at hnot
  obtain ⟨D, hD⟩ := hbounded
  have compact_limit (v : ℕ → ℂ) (L : ℝ) (hv : ∀ᶠ k in freeFilter ultra, ‖v k‖ ≤ L) :
      ∃ z, Tendsto v (freeFilter ultra) (𝓝 z) := by
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) L).ultrafilter_le_nhds'
      (ultra.1.map v) (by change ∀ᶠ k in freeFilter ultra, v k ∈ closedBall 0 L; simpa using hv)
    exact ⟨z, hz⟩
  obtain ⟨a, ha⟩ := compact_limit A D hD
  obtain ⟨b, hb⟩ := compact_limit b₀ B hB
  obtain ⟨C, hC, hquot⟩ := koebe_halfDiskQuotients
  have hconv : NormalizedConverges d s (fun k => (n k : ℤ)) (fun z => a * z + b) := by
    apply (normalizedConverges_iff_closedBall ..).2
    intro R hR
    refine ⟨hdom R hR, ?_⟩
    rw [tendstoUniformlyOn_iff]
    intro ε hε
    let L := max 1 D
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hL' : D ≤ L := le_max_right _ _
    let Q := 2 * R + 1 + 4 * C * L * R^2 / ε
    have hQ : 0 < Q := by positivity
    filter_upwards [hu Q hQ, hD,
      Metric.tendsto_nhds.mp ha (ε / (4 * R)) (by positivity),
      Metric.tendsto_nhds.mp hb (ε / 4) (by positivity)] with k hk hdk hak hbk z hz
    change dist (a * z + b) (F k z) < ε
    have hzR : ‖z‖ ≤ R := by simpa using hz
    have hhalf : z ∈ closedBall (0 : ℂ) (Q / 2) := by
      simpa using hzR.trans (show R ≤ Q / 2 by
        dsimp [Q]; linarith [show 0 ≤ 4 * C * L * R^2 / ε by positivity])
    have hA : A k ≠ 0 :=
      D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
        _ _ ⟨⟨0, mem_ball_self hQ⟩, isOpen_ball, (convex_ball (0 : ℂ) Q).isPreconnected⟩
        hk.1 hk.2 0 (mem_ball_self hQ)
    have herr : ‖F k z - (A k * z + b₀ k)‖ ≤ ε / 4 := by
      by_cases hz0 : z = 0
      · simp [hz0, b₀, show 0 ≤ ε / 4 by positivity]
      have hq := (hquot (F k) 0 (Q) hQ hk 0
        (mem_closedBall_self (by positivity)) z hhalf).2 (Ne.symm hz0)
      have hq' : ‖F k z - (A k * z + b₀ k)‖ ≤ C * (‖z‖ / Q) * (‖z‖ * ‖A k‖) := by
        simp only [sub_zero] at hq
        have heq : ((F k z - F k 0) / z) / A k - 1 =
            (F k z - (A k * z + b₀ k)) / (z * A k) := by
          rw [div_div]
          field_simp
          simp [b₀]
          ring
        rw [heq, norm_div, norm_mul, div_le_iff₀ (by positivity)] at hq
        exact hq
      apply hq'.trans
      calc
        C * (‖z‖ / Q) * (‖z‖ * ‖A k‖) ≤ C * (R / Q) * (R * L) := by
          gcongr
          exact hdk.trans hL'
        _ ≤ ε / 4 := by
          rw [show C * (R / Q) * (R * L) = (C * L * R^2) / Q by ring,
            div_le_iff₀ hQ]
          have := (div_le_iff₀ hε).mp (show 4 * C * L * R^2 / ε ≤ Q by dsimp [Q]; linarith)
          nlinarith
    have hlinear : ‖(A k * z + b₀ k) - (a * z + b)‖ < ε / 2 := by
      rw [show A k * z + b₀ k - (a * z + b) = (A k - a) * z + (b₀ k - b) by ring]
      apply (norm_add_le _ _).trans_lt
      rw [norm_mul]
      have hmul : ‖A k - a‖ * ‖z‖ ≤ (ε / (4 * R)) * R := by
        gcongr
        exact (by simpa [dist_eq_norm] using hak.le : ‖A k - a‖ ≤ ε / (4 * R))
      have hmul' : (ε / (4 * R)) * R = ε / 4 := by field_simp
      rw [hmul'] at hmul
      simp only [dist_eq_norm] at hbk
      linarith
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A k * z + b₀ k) _).trans_lt (by linarith)
  have ha₁ := no_contracting_limit d s (fun k => (n k : ℤ)) a b hnonzero hconv
  refine ⟨a, b, ?_, hconv⟩
  intro h
  norm_num [h] at ha₁

theorem separatedAffine_conditional (bounds : awayWidthBounds_type) (short : awayWidthReturn_type) :
    separatedAffine_type := by
  intro c μ ultra d s n hn hb hsep
  obtain ⟨B, _, hb⟩ := hb
  obtain ⟨c₁, hc₁, hsep⟩ := hsep
  obtain ⟨Γ, hΓ, ha, hdisj⟩ := fixed_cut d
  have hxΓ : d.x ∉ Γ := fun h => disjoint_left.mp hdisj d.x_mem_K h
  obtain ⟨p, hp⟩ := hΓ.2.1
  have hJ : 0 ∈ Specs.YeChenExp.Julia.J c := by rw [d.standing.2.1]; trivial
  obtain ⟨δ, hδ, hmin⟩ := orbit_away d
  let y := fun i : ℕ => (d.g^[i]) d.x
  let W := fun k => additiveWidth c Γ (y (n k)) (n k) 0
  have hmark (k i : ℕ) (hi : i ≤ n k) :
      lagPoint c (y (n k)) (n k) i = y i :=
    backward_sub d (n k) i hi
  have haway (k : ℕ) : AwaySegment c Γ δ (y (n k)) (n k) := by
    refine ⟨?_, ?_⟩
    · change (expMap c)^[n k] ((d.g^[n k]) d.x) ∉ Γ
      rwa [forward_backward d _ d.x_mem_K]
    intro j hj
    have hh := backward_sub d (n k) (n k - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at hh
    change δ ≤ ‖(expMap c)^[j] ((d.g^[n k]) d.x)‖
    rw [hh]
    exact hmin _ (backward_mem d _)
  have hadm (k : ℕ) : PuzzleAdmissible c Γ (y (n k)) (n k) 0 := by
    apply (puzzleAdmissible_iff c Γ (y (n k)) (n k) 0).mpr
    change lagPoint c (y (n k)) (n k) 0 ∉ Γ
    rwa [hmark k 0 (Nat.zero_le _)]
  have hsteps (k : ℕ) : (∀ i ≤ n k, 0 < W k i) ∧
      (∀ i j, i ≤ j → j ≤ n k → W k j ≤ W k i) := by
    obtain ⟨hpos, hmono, _⟩ := width_steps false c Γ (y (n k)) (n k) 0 hΓ (hadm k) (by simp)
    exact ⟨fun i hi => hpos i (Nat.zero_le _) hi, fun i j hij hj => hmono i j (Nat.zero_le _) hij hj⟩
  have heq (k : ℕ) : W k 0 =
      Specs.YeChenExp.Geometry.conformalRadius (puzzlePiece c Γ 0 d.x) d.x := by
    change additiveWidth c Γ (y (n k)) (n k) 0 0 = _
    simp only [additiveWidth, Finset.range_zero, Finset.prod_empty, mul_one]
    change Specs.YeChenExp.Geometry.conformalRadius
      (puzzlePiece c Γ 0 (lagPoint c (y (n k)) (n k) 0))
      (lagPoint c (y (n k)) (n k) 0) = _
    rw [hmark k 0 (Nat.zero_le _)]
    rfl
  have hw₀ := (heq 0) ▸ (hsteps 0).1 0 (Nat.zero_le _)
  have hlarge := separated_width_diverges short d s n hΓ ha hδ hw₀ hc₁ haway heq hsep
  obtain ⟨M, _, hM, _, hheight, _⟩ := bounds c Γ δ hΓ ha hJ hδ
  obtain ⟨a, _, _, ha₀, _, _, hins⟩ := additiveInverseDisks M hM
  have hbranches (k : ℕ) := hins hΓ (hadm k) (n k) le_rfl
    ((hheight _ _ (haway k)).1 0 (Nat.zero_le _))
    (fun j hj => (hheight _ _ (haway k)).1 j (Finset.mem_Ico.mp hj).2.le)
  choose h hhcoh _ hh using hbranches
  let ρ := fun k => a * W k (n k)
  let r := fun k => ρ k / scale s k
  have hρ (k : ℕ) : 0 < ρ k := mul_pos ha₀ ((hsteps k).1 _ le_rfl)
  have hr : Tendsto r (freeFilter ultra) atTop := by
    simpa [r, ρ, mul_div_assoc] using hlarge.const_mul_atTop ha₀
  have hmono (k i : ℕ) (hi : i ≤ n k) : ρ k ≤ a * W k i :=
    mul_le_mul_of_nonneg_left ((hsteps k).2 i (n k) hi le_rfl) ha₀.le
  have hInv (k i : ℕ) (hi : i ≤ n k) :=
    (hh k i hi).1
  have hcenter (k i : ℕ) (hi : i ≤ n k) : h k i 0 = y i :=
    (hInv k i hi).2.1.trans (hmark k i hi)
  have hu (k i : ℕ) (hi : i ≤ n k) : UnivalentOn (disk 0 (ρ k)) (h k i) :=
    univalent_restrict_disk (hmono k i hi) (hInv k i hi).2.2.1
  have homit (k i : ℕ) (hi : i ≤ n k) : p ∉ h k i '' disk 0 (ρ k) := by
    rintro ⟨v, hv, rfl⟩
    have hm := (hInv k i hi).2.2.2.1 (ball_subset_ball (hmono k i hi) hv)
    have hout := connectedComponentIn_subset _ _ hm
    exact hout (hΓ.2.2.2.1.iterate (0 + i) hp)
  obtain ⟨T, hT⟩ := d.isCompact_K.isBounded.exists_norm_le
  obtain ⟨_, C, _, hC, hdist⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  have hclose (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
      ∀ᶠ k in freeFilter ultra, ∀ z ∈ closedBall (0 : ℂ) R,
        s.eta k * z ∈ disk 0 (ρ k) ∧
        ∀ i ≤ n k, ‖h k i (s.eta k * z) - y i‖ < ε := by
    let P := max 1 (‖p‖ + T)
    have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [(Filter.tendsto_atTop.mp hr) (2 * R + 1 + 4 * C * P * R / ε)] with k hk z hz
    have he := scale_pos s k
    have hρk := hρ k
    have hrk : 0 < r k := div_pos hρk he
    have hRk : 2 * R + 1 ≤ r k := by
      linarith [show 0 ≤ 4 * C * P * R / ε by positivity]
    have hz₀ : ‖z‖ ≤ R := by simpa using hz
    have hv : ‖s.eta k * z‖ ≤ ρ k / 2 := by
      rw [norm_mul, show ‖s.eta k‖ = scale s k from rfl]
      have h := (le_div_iff₀ he).mp hRk
      nlinarith [mul_le_mul_of_nonneg_left hz₀ he.le]
    refine ⟨mem_ball_zero_iff.mpr (hv.trans_lt (by linarith [hρ k])), ?_⟩
    intro i hi
    have hq (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) (1 / 2 * ρ k)) (hv₀ : v ≠ 0) :
        ‖(h k i v - h k i 0) / v‖ ≤ C * ‖deriv (h k i) 0‖ := by
      simpa using ((hdist (h k i) 0 (ρ k) (hρ k) (hu k i hi) 0
        (mem_closedBall_self (by positivity)) v hv).2 (Ne.symm hv₀)).2
    rw [← hcenter k i hi]
    apply (close_to_mark (hρ k) (hu k i hi) (homit k i hi) hC hq hv).trans_lt
    have hP' : ‖p - h k i 0‖ ≤ P := by
      rw [hcenter k i hi]
      exact (norm_sub_le _ _).trans ((add_le_add_right (hT _ (backward_mem d i)) ‖p‖).trans (le_max_right _ _))
    have hquot : ‖s.eta k * z‖ / ρ k ≤ R / r k := by
      have hh : r k = ρ k / ‖s.eta k‖ := rfl
      rw [hh, div_div_eq_mul_div, norm_mul, mul_comm ‖s.eta k‖]
      gcongr
    calc
      4 * C * ‖p - h k i 0‖ * (‖s.eta k * z‖ / ρ k) ≤ 4 * C * P * (R / r k) := by
        gcongr
      _ < ε := by
        rw [show 4 * C * P * (R / r k) = (4 * C * P * R) / r k by ring,
          div_lt_iff₀ (by positivity : 0 < r k)]
        have hh : 4 * C * P * R / ε < r k := by linarith
        rw [div_lt_iff₀ hε] at hh
        simpa only [mul_comm ε] using hh
  obtain ⟨ε₀, hε₀, hstep⟩ := step_neighborhood d
  -- The projection identities agree with the fixed inverse on the common
  -- neighborhood of the compact orbit.
  have hpath (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
      ∀ᶠ k in freeFilter ultra, ∀ z ∈ closedBall (0 : ℂ) R,
        ∀ i ≤ n k, (d.g^[i]) (chart d.x s k z) = h k i (s.eta k * z) ∧
          h k i (s.eta k * z) ∈ stepDomain d ∧
          infDist (h k i (s.eta k * z)) d.K < ε := by
    filter_upwards [hclose R (min ε ε₀) hR (lt_min hε hε₀)] with k hk z hz
    obtain ⟨hv, hdist⟩ := hk z hz
    have hnear (i : ℕ) (hi : i ≤ n k) :
        infDist (h k i (s.eta k * z)) d.K < min ε ε₀ :=
      (infDist_le_dist_of_mem (backward_mem d i)).trans_lt (by simpa [dist_eq_norm] using hdist i hi)
    have hm (i : ℕ) (hi : i ≤ n k) : h k i (s.eta k * z) ∈ stepDomain d :=
      hstep _ ((hnear i hi).trans_le (min_le_right _ _))
    intro i hi
    refine ⟨?_, hm i hi, (hnear i hi).trans_le (min_le_left _ _)⟩
    induction i with
    | zero =>
      simp [Specs.YeChenExp.MCompactSetup.tau, (hhcoh k).1, hmark, y, Specs.YeChenExp.CWidthDef.additiveTerminal]
    | succ i ih =>
      have hil : i ≤ n k := Nat.le_of_succ_le hi
      have hproj : expMap c (h k (i + 1) (s.eta k * z)) = h k i (s.eta k * z) := by
        by_cases h0 : i = 0
        · subst i
          have hp := (hInv k 1 hi).2.2.2.2 (ball_subset_ball (hmono k 1 hi) hv)
          simpa [hmark, (hhcoh k).1] using hp
        · have he := (hhcoh k).2 (i + 1) hi i (Nat.le_succ _) (Nat.pos_of_ne_zero h0)
            (show s.eta k * z ∈ _ ∩ _ from
              ⟨ball_subset_ball (hmono k (i + 1) hi) hv, ball_subset_ball (hmono k i hil) hv⟩)
          simpa [show i + 1 - i = 1 by omega] using he
      rw [iterate_succ_apply', ih hil, ← hproj, d.inversePair.2.2.2.2.1 (hm _ hi).1]
  have htranslate (k : ℕ) {j : ℤ} (hj : j ∈ times (n k)) (z : ℂ) :
      j.toNat ≤ n k ∧ orbitMap d s k j z = (d.g^[j.toNat]) (chart d.x s k z) := by
    have h : 0 ≤ j ∧ j ≤ (n k : ℤ) := by simpa [Specs.YeChenExp.MCompactSetup.intermediateTimes] using hj
    exact ⟨by omega, by simp [Specs.YeChenExp.MCompactSetup.phi, Specs.YeChenExp.MCompactSetup.signedIterate, h.1]⟩
  have hdom (R : ℝ) (hR : 0 < R) :
      ∀ᶠ k in freeFilter ultra, closedBall 0 R ⊆ orbitDomain d s k (n k) := by
    filter_upwards [hpath R 1 hR zero_lt_one] with k hk z hz j hj
    obtain ⟨hjn, heq⟩ := htranslate k hj z
    obtain ⟨hp, hm, _⟩ := hk z hz j.toNat hjn
    rwa [heq, hp]
  have hnear : IntermediateNear d s (fun k => (n k : ℤ)) := by
    intro R hR ε hε
    filter_upwards [hpath R ε hR hε] with k hk j hj z hz
    obtain ⟨hjn, heq⟩ := htranslate k hj z
    obtain ⟨hp, _, hn⟩ := hk z hz j.toNat hjn
    simpa [heq, hp] using hn
  have huniv (R : ℝ) (hR : 0 < R) : ∀ᶠ k in freeFilter ultra,
      UnivalentOn (disk 0 R) (returnMap d s k (n k)) := by
    filter_upwards [hpath R 1 hR zero_lt_one, (Filter.tendsto_atTop.mp hr) R] with k hk hrk
    have hU := univalent_restrict_disk hrk (scaled_univalent (x := d.x) (s.eta_ne_zero k) (hu k (n k) le_rfl))
    have heq : EqOn (returnMap d s k (n k))
        (fun z => (h k (n k) (s.eta k * z) - d.x) / s.eta k) (disk 0 R) := by
      intro z hz
      have h := (hk z (ball_subset_closedBall hz) (n k) le_rfl).1
      simpa [Specs.YeChenExp.MCompactSetup.normalizedReturn, Specs.YeChenExp.MCompactSetup.phi, Specs.YeChenExp.MCompactSetup.signedIterate, Specs.YeChenExp.MCompactSetup.tauInv] using
        congrArg (chartInv d.x s k) h
    exact ⟨⟨isOpen_ball, fun z hz =>
      (hU.1.2 z hz).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))⟩,
      fun z hz w hw hzw => hU.2 hz hw ((heq hz).symm.trans (hzw.trans (heq hw)))⟩
  have hB' : ∀ᶠ k in freeFilter ultra, ‖returnMap d s k (n k) 0‖ ≤ B := by
    filter_upwards [hb] with k hk
    change ‖(d.g^[n k]) d.x - d.x‖ ≤ B * ‖s.eta k‖ at hk
    simpa [Specs.YeChenExp.MCompactSetup.normalizedReturn, Specs.YeChenExp.MCompactSetup.phi,
      Specs.YeChenExp.MCompactSetup.signedIterate, Specs.YeChenExp.MCompactSetup.tau,
      Specs.YeChenExp.MCompactSetup.tauInv, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (s.eta_ne_zero k))] using hk
  obtain ⟨A, b, hA, hlim⟩ := affine_limit_of_expanding_disks d s n hn huniv hdom hB'
  have hf : HasAffineLimit d s (fun k => (n k : ℤ)) A b := ⟨hA, hnear, hlim⟩
  exact ⟨A, b, affine_slope_sign d s _ A b hf, hf⟩

end
end YeChenExp

theorem _root_.«YeChenExp».«separatedAffine» : _root_.«Specs».«YeChenExp».«MSeparatedAffine».«separatedAffine_type» :=
  @_root_.«YeChenExp».«separatedAffine_conditional» (@_root_.«YeChenExp».«awayWidthBounds») (@_root_.«YeChenExp».«awayWidthReturn»)
