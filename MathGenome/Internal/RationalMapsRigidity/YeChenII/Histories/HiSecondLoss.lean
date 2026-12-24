import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSecondLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftWidth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import Batteries.Tactic.OpenPrivate

open Set Function
open scoped BigOperators
noncomputable section

namespace YeChenII
namespace HiSecondLoss

open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec HiFirstLossSpec
open HiPullLossSpec HiShiftWidthSpec HiShiftSpec HiSecondLossSpec
open DegreeDefsSpec GreenSpec BranchdefsSpec
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "historyRadius" => HistorySpec.historyRadius
local notation "historyDistance" => HistorySpec.historyDistance
local notation "historyWidth" => HistorySpec.historyWidth
local notation "historyInverseScale" => HistorySpec.historyInverseScale
local notation "historyBallPullback" => HiPullLossSpec.historyBallPullback
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "sphereGreen" => GreenSpec.sphereGreen
local notation "criticalSet" => DegreeDefsSpec.criticalSet
local notation "firstLossDiskWidth" => HiFirstLossSpec.firstLossDiskWidth
local notation "historyBandGreenHeight" => HiBandSpec.historyBandGreenHeight

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDisk_open sphericalDist_le_half_pi sphericalDist_comm sphericalDist_nonneg
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private spherical_center_mem sphericalDisk_mono sphericalDisk_preconnected
  history_segment_mark inverse_scale_at_mark from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private history_step_value iterate_holomorphic thick_hyperbolic thick_compl_nonempty
  radius_positive from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private boundary_le_dist le_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private firstLossContinuous local_disk_dist_bound restrict_inverse firstLoss_sum_bound
  inverse_image_component green_nonneg_at firstLoss_finsum from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFirstLoss
open private sphere_triangle from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShift
open private shiftedEndpointDerivative sphericalDisk_inverse_deriv_bound from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftWidth
open private thick_union thick_subfamily ball_simplyConnected iterate_add_eq
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss

private theorem uniform_intersection_components {𝒜 : Set (Set S)} (h𝒜 : IsUniformlyThick 𝒜) :
    IsUniformlyThick {Y | ∃ V ∈ 𝒜, ∃ W ∈ 𝒜, ∃ x ∈ V ∩ W,
      Y = connectedComponentIn (V ∩ W) x} := by
  classical
  let 𝓘 : Set (Set S) := {I | ∃ V ∈ 𝒜, ∃ W ∈ 𝒜, I = V ∩ W}
  have h𝓘 : IsUniformlyThick 𝓘 := by
    apply thick_subfamily (enThick_stable h𝒜)
    rintro I ⟨V, hV, W, hW, rfl⟩
    refine Or.inr ⟨{V, W}, by simp, ?_, by simp⟩
    intro L hL
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hL
    rcases hL with rfl | rfl
    · exact hV
    · exact hW
  apply thick_subfamily (enThick_stable h𝓘)
  rintro Y ⟨V, hV, W, hW, x, hx, rfl⟩
  exact Or.inl ⟨V ∩ W, ⟨V, hV, W, hW, rfl⟩, x, hx, rfl⟩

private theorem uniform_ball_pullback_geometry {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (𝒰 : Set (Set S)) (h𝒰 : IsUniformlyThick 𝒰) :
    ∃ 𝒲 : Set (Set S), 𝒰 ⊆ 𝒲 ∧ IsUniformlyThick 𝒲 ∧
      ∀ {N : ℕ} {U : ℕ → Set S} (g : BackwardHistory f U N), range U ⊆ 𝒰 →
        ∀ p r, 0 < r → r < Real.pi / 2 → sphericalDisk p r ⊆ U 0 →
        ∀ i, ratIterate f i.val (g.mark i) ∈ sphericalDisk p r →
        let D := historyBallPullback f p r i.val (g.mark i)
        D ∈ 𝒲 ∧ ∀ j : ℕ, g.mark i ∈ D ∩ U j →
          connectedComponentIn (D ∩ U j) (g.mark i) ∈ 𝒲 := by
  obtain ⟨τ, hτ, homit⟩ := h𝒰.1
  let pullbacks := EnPullthickSpec.pullbackFamily f 𝒰 τ
  let 𝒜 := pullbacks ∪ 𝒰
  let components := {Y | ∃ V ∈ 𝒜, ∃ W ∈ 𝒜, ∃ x ∈ V ∩ W, Y = connectedComponentIn (V ∩ W) x}
  have h𝒜 : IsUniformlyThick 𝒜 := thick_union (en_pullthick hd f 𝒰 h𝒰 τ hτ) h𝒰
  refine ⟨𝒜 ∪ components, fun _ h => Or.inl (Or.inr h),
    thick_union h𝒜 (uniform_intersection_components h𝒜), ?_⟩
  intro N U g hU p r hr hrπ hB i hi D
  have hD : D ∈ pullbacks := by
    refine ⟨sphericalDisk p r, i.val, g.mark i, sphericalDisk_open _ _,
      Or.inr (ball_simplyConnected p hr hrπ), hi, rfl, ?_⟩
    intro j hj
    have hsub : ratIterate f j '' D ⊆ U (i.val - j) := by
      rintro _ ⟨z, hz, rfl⟩
      have hm : z ∈ ratIterate f i.val ⁻¹' sphericalDisk p r :=
        connectedComponentIn_subset (ratIterate f i.val ⁻¹' sphericalDisk p r) (g.mark i) hz
      rw [g.system.2.1 (i.val - j)]
      change ratIterate f (i.val - j) (ratIterate f j z) ∈ U 0
      rw [← comp_apply (f := ratIterate f (i.val - j)), ← iterate_add_eq, Nat.sub_add_cancel hj]
      exact hB hm
    obtain ⟨a, ha, b, hb, c, hc, hs⟩ := homit _ (hU (mem_range_self (i.val - j)))
    exact ⟨a, fun h => ha (hsub h), b, fun h => hb (hsub h), c, fun h => hc (hsub h), hs⟩
  exact ⟨Or.inl (Or.inl hD), fun j hx =>
    Or.inr ⟨D, Or.inl hD, U j, Or.inr (hU (mem_range_self j)), g.mark i, hx, rfl⟩⟩

private theorem intersection_radius {𝒲 : Set (Set S)} (h𝒲 : IsUniformlyThick 𝒲)
    {L H : ℝ} (hL : 0 < L)
    (hcomp : ∀ V ∈ 𝒲, IsOpen V ∧ ∀ x ∈ V, L * coveringRadius V x ≤ boundaryDistance V x ∧
      boundaryDistance V x ≤ H * coveringRadius V x)
    {D V : Set S} {x : S} (hD : D ∈ 𝒲) (hV : V ∈ 𝒲) (hx : x ∈ D ∩ V)
    (hY : connectedComponentIn (D ∩ V) x ∈ 𝒲) :
    L * min (coveringRadius D x) (coveringRadius V x) ≤
      coveringRadius (connectedComponentIn (D ∩ V) x) x ∧
    coveringRadius (connectedComponentIn (D ∩ V) x) x ≤ coveringRadius V x := by
  let Y := connectedComponentIn (D ∩ V) x
  have hYhyp := thick_hyperbolic h𝒲 hY
  have hxY : x ∈ Y := mem_connectedComponentIn hx
  have hYsub : Y ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_right
  have hd := (hcomp D hD).2 x hx.1 |>.1
  have hv := (hcomp V hV).2 x hx.2 |>.1
  let r := L * min (coveringRadius D x) (coveringRadius V x)
  have hr : 0 < r := mul_pos hL
    (lt_min (radius_positive (thick_hyperbolic h𝒲 hD) hx.1)
      (radius_positive (thick_hyperbolic h𝒲 hV) hx.2))
  have hrD : r ≤ boundaryDistance D x :=
    (mul_le_mul_of_nonneg_left (min_le_left ..) hL.le).trans hd
  have hrV : r ≤ boundaryDistance V x :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) hL.le).trans hv
  have hrπ : r ≤ Real.pi / 2 := by
    obtain ⟨z, hz⟩ := thick_compl_nonempty h𝒲 hV
    exact hrV.trans ((boundary_le_dist (x := x) hz).trans (sphericalDist_le_half_pi x z))
  have hball : sphericalDisk x r ⊆ D ∩ V := by
    intro y hy
    constructor
    · by_contra hn
      exact (not_lt_of_ge (hrD.trans (boundary_le_dist (x := x) hn))) hy
    · by_contra hn
      exact (not_lt_of_ge (hrV.trans (boundary_le_dist (x := x) hn))) hy
  have hsub : sphericalDisk x r ⊆ Y :=
    (sphericalDisk_preconnected hr hrπ).subset_connectedComponentIn (spherical_center_mem x hr) hball
  have hlow : r ≤ boundaryDistance Y x :=
    le_boundary (thick_compl_nonempty h𝒲 hY) (fun y hy => le_of_not_gt (fun hb => hy (hsub hb)))
  exact ⟨hlow.trans (boundaryDistance_le_coveringRadius hYhyp (thick_compl_nonempty h𝒲 hY) x hxY),
    coveringRadius_mono (M := .sphere) hYhyp (thick_hyperbolic h𝒲 hV) hYsub x⟩

private theorem ball_inverse_subset {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    {g : BackwardHistory f U n} {i : Fin (n + 1)} {r R : ℝ} {I : S → S}
    (hr : 0 < r) (hrπ : r ≤ Real.pi / 2) (hle : r ≤ R)
    (hI : IsHistoryInverseBranch g i 0 R I)
    {u : ℝ} (hru : r ≤ u) :
    MapsTo I (sphericalDisk (g.mark 0) r) (historyBallPullback f (g.mark 0) u i.val (g.mark i)) := by
  obtain ⟨_, _, _, hhol, _, hctr, heq⟩ := restrict_inverse hr hle hI
  let V := sphericalDisk (g.mark 0) r
  let P := ratIterate f i.val ⁻¹' sphericalDisk (g.mark 0) u
  have hIP : I '' V ⊆ P := by
    rintro _ ⟨y, hy, rfl⟩
    change ratIterate f i.val (I y) ∈ sphericalDisk (g.mark 0) u
    have he : ratIterate f i.val (I y) = y := by simpa using heq hy
    rw [he]
    exact sphericalDisk_mono hru hy
  have hImage := (sphericalDisk_preconnected hr hrπ).image I (firstLossContinuous hhol.1)
  apply mapsTo_iff_image_subset.mpr
  apply hImage.subset_connectedComponentIn _ hIP
  exact ⟨g.mark 0, spherical_center_mem _ hr, hctr⟩

private theorem marked_width_loss {d : ℕ} (f : Rat d) (hd : 2 ≤ d) :
    ∃ c₀ > (0 : ℝ), ∀ {n : ℕ} (D : Fin (n + 1) → Set S) (z : Fin (n + 1) → S),
      (∀ i, z i ∈ D i) → (∀ i : Fin n, f.val (z i.succ) = z i.castSucc) →
      (∀ i : Fin n, IsProperAnalyticBoundaryMap (D i.succ) (D i.castSucc) f.val) →
      (∀ i : Fin n, z i.succ ∉ criticalSet univ f.val) →
      ∀ (s t : Fin (n + 1)) (H : ℝ), s < t → 0 < H →
      let w := fun i : Fin (n + 1) => coveringRadius (D i) (z i) *
        sphereSphericalDeriv (ratIterate f i.val) (z i)
      H / 2 ≤ w s → w t ≤ H / 8 →
      ∃ c : HistoryCriticalPoint f,
        c₀ ≤ ∑ i ∈ Finset.Ioc s t, sphereGreen (D i) (z i) c.val ^ 2 ∧
        ∃ j ∈ Finset.Ioc s t, c.val ∈ D j := by
  classical
  obtain ⟨Crit, hCrit, _⟩ := rat_total_ramification hd f
  let K := ((d : ℝ) - 1)^2
  have hK : 0 < K := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact pow_pos (by linarith : 0 < (d : ℝ) - 1) _
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let denom : ℝ := K * ((Crit.card : ℝ) + 1)
  have hdenom : 0 < denom := mul_pos hK (by positivity)
  refine ⟨Real.log 4 / denom, div_pos hlog hdenom, ?_⟩
  intro n D z hz hstep hproper hregular s t H hst hH w hs ht
  have hloss (j : Fin n) := historyPullbackWidthLoss f D z hd hz hstep hproper j
    (fun i _ => hregular i)
  have hpos (i : Fin (n + 1)) : 0 < w i := by
    by_cases hi : i = 0
    · subst i
      have hn : 0 < n := by have := t.isLt; have : s.val < t.val := hst; omega
      exact (hloss ⟨0, hn⟩).1
    · rw [← Fin.succ_pred i hi]
      exact (hloss (i.pred hi)).2.1
  let Sums := fun c : S => ∑ i ∈ Finset.Ioc s t, sphereGreen (D i) (z i) c ^ 2
  have hloss' (j : Fin n) :
      Real.log (w j.castSucc / w j.succ) ≤ K * ∑ c ∈ Crit, sphereGreen (D j.succ) (z j.succ) c ^ 2 := by
    refine (hloss j).2.2.2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have hf : (criticalSet (D j.succ) f.val).Finite :=
      Crit.finite_toSet.subset (fun c hc => (hCrit c).mpr ⟨mem_univ _, hc.2⟩)
    rw [firstLoss_finsum hf (fun c => sphereGreen (D j.succ) (z j.succ) c ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun c hc => (hCrit c).mpr ⟨mem_univ _, (hf.mem_toFinset.mp hc).2⟩)
      (fun c _ _ => sq_nonneg _)
  have htotal : Real.log 4 ≤ K * ∑ c ∈ Crit, Sums c := by
    have h := firstLoss_sum_bound
      (H := fun i => K * ∑ c ∈ Crit, sphereGreen (D i) (z i) c ^ 2)
      hpos hst.le (fun j _ _ => hloss' j)
    rw [← Finset.mul_sum, Finset.sum_comm] at h
    refine le_trans ?_ h
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ (hpos t)).mpr (by linarith))
  have hn : Crit.Nonempty := by
    by_contra! h
    exact hlog.not_ge (by simpa [h] using htotal)
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Crit Sums hn
  have hnon : 0 ≤ Sums c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have havg : Real.log 4 / denom ≤ Sums c := by
    apply (div_le_iff₀ hdenom).mpr
    calc
      Real.log 4 ≤ K * ∑ p ∈ Crit, Sums p := htotal
      _ ≤ K * ∑ _p ∈ Crit, Sums c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmax) hK.le
      _ ≤ Sums c * denom := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        dsimp [denom]
        nlinarith [mul_nonneg hK.le hnon]
  refine ⟨⟨c, (hCrit c).mp hc⟩, havg, ?_⟩
  by_contra! hnmem
  have hz' : Sums c = 0 := Finset.sum_eq_zero fun i hi => by
    have hnot : c ∉ connectedComponentIn (D i) (z i) \ {z i} :=
      fun hm => hnmem i hi (connectedComponentIn_subset _ _ hm.1)
    exact (congrArg (fun v : ℝ => v ^ 2) (sphereGreen_eq_zero hnot)).trans (by norm_num)
  exact (div_pos hlog hdenom).not_ge (hz' ▸ havg)


private theorem history_iterate_to_zero {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    (g : BackwardHistory f U n) (i : Fin (n + 1)) :
    ratIterate f i.val (g.mark i) = g.mark 0 :=
  (history_segment_mark g i i.val le_rfl).trans (congrArg g.mark (Fin.ext (Nat.sub_self _)))

private theorem clear_marks_regular {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    {g : BackwardHistory f U n} {η ε : ℝ} {cutoffs : HistoryCutoffs f} {units : HistoryUnits f}
    (hclear : HasHistoryClearance g η ε cutoffs units) (hρ : 0 < historyRadius g 0)
    (i : Fin n) : g.mark i.succ ∉ criticalSet univ f.val := by
  intro hc
  let c : HistoryCriticalPoint f := ⟨g.mark i.succ, hc⟩
  obtain ⟨he, hl⟩ := hclear.2.2 i.succ (Nat.succ_pos _) c
  have hzero (x : S) : sphericalDist x x = 0 := by
    let : MetricSpace S := sphericalSpace
    exact (sphericalSpace_dist x x).symm.trans (dist_self x)
  rcases lt_or_ge (i.succ.val : ℕ∞) (cutoffs c) with h | h
  · have ht := he h
    change η * historyRadius g 0 ≤ sphericalDist (ratIterate f i.succ.val (g.mark i.succ)) _ at ht
    rw [history_iterate_to_zero, hzero] at ht
    exact (mul_pos hclear.1 hρ).not_ge ht
  · have ht := (hl h).1
    change ε * (units c).val ≤ sphericalDist (g.mark i.succ) (g.mark i.succ) at ht
    rw [hzero] at ht
    exact (mul_pos hclear.2.1 (units c).2).not_ge ht

private theorem shifted_inverse_disk_small {d n : ℕ} {f : Rat d} {U : ℕ → Set S}
    {g : BackwardHistory f U n} {i : Fin (n + 1)} {κ σ ξ c C M : ℝ}
    (hκ : 0 < κ) (hσκ : σ ≤ κ) (hM : 1 ≤ M)
    (hξ : M * σ ≤ ξ) (hρ : 0 < historyRadius g i) (hW : 0 < historyWidth g i)
    {I : S → S} (hI : IsHistoryInverseBranch g i 0 (κ * historyWidth g i) I)
    (hb : HiLiftsSpec.HasDiskBounds I (g.mark 0) (g.mark i)
      (historyWidth g i) (historyRadius g i) κ c C M) :
    MapsTo I (sphericalDisk (g.mark 0) (σ * historyWidth g i))
      (sphericalDisk (g.mark i) (ξ * historyRadius g i)) := by
  let W := historyWidth g i
  let ρ := historyRadius g i
  have hmult : 0 < M * (ρ / W) := mul_pos (zero_lt_one.trans_le hM) (div_pos hρ hW)
  have hctr := spherical_center_mem (g.mark 0) (mul_pos hκ hW)
  have hder := inverse_scale_at_mark hI hW
  have hBnd : ∀ y ∈ sphericalDisk (g.mark 0) (κ * W),
      sphereSphericalDeriv I y ≤ M * (ρ / W) := by
    intro y hy
    obtain ⟨hpos, hratio⟩ := hb.1 y hy _ hctr
    change sphereSphericalDeriv I (g.mark 0) = ρ / W at hder
    rw [← hder]
    exact (div_le_iff₀ hpos).1 hratio
  intro y hy
  have hy' := sphericalDisk_mono (mul_le_mul_of_nonneg_right hσκ hW.le) hy
  have hdist := local_disk_dist_bound hI.2.2.2.1.1 hy' hBnd
  change sphericalDist (g.mark i) (I y) < ξ * ρ
  rw [← hI.2.2.2.2.2.1]
  refine hdist.trans_lt ((mul_lt_mul_of_pos_left hy hmult).trans_le ?_)
  calc
    M * (ρ / W) * (σ * W) = (M * σ) * (ρ / W * W) := by ring
    _ = (M * σ) * ρ := by rw [div_mul_cancel₀ _ (show W ≠ 0 from hW.ne')]
    _ ≤ ξ * ρ := mul_le_mul_of_nonneg_right hξ hρ.le

set_option maxHeartbeats 1400000 in
private theorem secondLoss : historyBandSecondLoss_type := by
  classical
  intro d f 𝒰 hd h𝒰
  obtain ⟨𝒲, h𝒰𝒲, h𝒲, hgeom⟩ := uniform_ball_pullback_geometry f hd 𝒰 h𝒰
  obtain ⟨L, H, hL, _, hcomp⟩ := h𝒲.2
  obtain ⟨c₀, hc₀, hloss⟩ := marked_width_loss f hd
  refine ⟨𝒲, L, h𝒰𝒲, h𝒲, hL, ?_⟩
  intro η ξ κ M β σ cStar hη hξ hκ hM hβ hσ hσκ hσM hstar
  have hσp : 0 < σ := hσ.1
  let c := σ / 4
  let bStar := β * σ / 8
  let c₅ := c * bStar * β
  have hc : 0 < c := by dsimp [c]; positivity
  have hbStar : 0 < bStar := by exact div_pos (mul_pos hβ.1 hσ.1) (by norm_num)
  have hc₅ : 0 < c₅ := mul_pos (mul_pos hc hbStar) hβ.1
  refine ⟨c₅, c₀, hc₅, hc₀, ?_⟩
  intro T B hT hB
  let K := B * (1 + σ * T)
  let μ := min η L
  let δ := μ / (2 * K)
  have hTp : 0 < T := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hμ : 0 < μ := lt_min hη hL
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro N U h hU cutoffs units ε hclear a l q ha hq hstatus E ℓ bStar' γ
    hE hsmall hqW hℓ hℓB hdQ hrange g hmarkg hgclear hlocal W hWanti s t has hst htl
    hsL hsU htL htU
  change bStar * W s ≤ W t at htL
  let n := N - q.val
  let J (i : Fin (n + 1)) : Fin (N + 1) :=
    ⟨i.val + q.val, by have := i.isLt; have := q.isLt; dsimp [n] at *; omega⟩
  have hJq (i : Fin (n + 1)) : q ≤ J i := by change q.val ≤ i.val + q.val; omega
  have hJmark (i : Fin (n + 1)) : g.mark i = h.mark (J i) := congrFun hmarkg i
  have hJ0 : J 0 = q := Fin.ext (Nat.zero_add _)
  have hg0 : g.mark 0 = h.mark q := (hJmark 0).trans (congrArg h.mark hJ0)
  have hindices {i : Fin (n + 1)} (hi : s < i) (hit : i ≤ t) : a < J i ∧ J i ≤ l := by
    have hh : s.val < i.val := hi
    have hh' : i.val ≤ t.val := hit
    change a.val < i.val + q.val ∧ i.val + q.val ≤ l.val
    omega
  have hρ₀ : 0 < historyRadius h 0 := radius_positive
    (thick_hyperbolic h𝒲 (h𝒰𝒲 (hU (mem_range_self 0)))) (h.mem_level 0)
  have hρg₀ : 0 < historyRadius g 0 := radius_positive
    (thick_hyperbolic h𝒲 (h𝒰𝒲 (hU (mem_range_self 0)))) (g.mem_level 0)
  obtain ⟨cDisk, CDisk, I, hI⟩ := hlocal
  have hloc (i : Fin (n + 1)) := hI i 0 (Fin.zero_le _)
  simp only [Fin.val_zero, Nat.sub_zero] at hloc
  have hW (i : Fin (n + 1)) : 0 < W i := (hloc i).2.1
  have hWs : 0 < W s := hW s
  have hR (i : Fin (n + 1)) : 0 < historyRadius g i := (hloc i).1
  have hInv (i : Fin (n + 1)) : IsHistoryInverseBranch g i 0 (κ * W i) (I i 0) :=
    (hloc i).2.2.2.2.2.2.1
  have hmargin : historyDistance h q + σ * W s < μ * historyRadius h 0 / 2 := by
    have hσW : σ * W s ≤ σ * T * B * E := by
      have h₁ := mul_le_mul_of_nonneg_left hsU hσ.1.le
      have h₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hℓB (mul_nonneg hσ.1.le hTp.le)) hE.le
      nlinarith only [h₁, h₂]
    calc
      historyDistance h q + σ * W s ≤ K * E := by dsimp [K]; linarith [hdQ]
      _ < K * (δ * historyRadius h 0) := mul_lt_mul_of_pos_left hsmall hK
      _ = μ * historyRadius h 0 / 2 := by dsimp [δ]; field_simp
  have hδcomp : L * historyRadius h 0 ≤ boundaryDistance (U 0) (h.mark 0) :=
    (hcomp _ (h𝒰𝒲 (hU (mem_range_self 0)))).2 _ (h.mem_level 0) |>.1
  have hδπ : boundaryDistance (U 0) (h.mark 0) ≤ Real.pi / 2 := by
    obtain ⟨z, hz⟩ := thick_compl_nonempty h𝒲 (h𝒰𝒲 (hU (mem_range_self 0)))
    exact (boundary_le_dist (x := h.mark 0) hz).trans (sphericalDist_le_half_pi _ _)
  have hdist0 : 0 ≤ historyDistance h q := sphericalDist_nonneg _ _
  have hmarginL : historyDistance h q + σ * W s < L * historyRadius h 0 :=
    hmargin.trans_le (by
      have hm := mul_le_mul_of_nonneg_right (min_le_right η L) hρ₀.le
      linarith [mul_pos hL hρ₀])
  have hmarginη : historyDistance h q + σ * W s < η * historyRadius h 0 :=
    hmargin.trans_le (by
      have hm := mul_le_mul_of_nonneg_right (min_le_left η L) hρ₀.le
      linarith [mul_pos hη hρ₀])
  have hlim : σ * W s < Real.pi / 2 := by linarith
  obtain ⟨r, hr, hrp, hrπ, hrU, hrx, hregular⟩ :=
    historyBallRegularRadius (N := n) f U (g.mark 0) (g.mark 0) (σ / 2 * W s) (σ * W s)
      (by linarith [mul_pos hσ.1 (hW s)]) (by
        intro r hr
        have hrp : 0 < r := (by positivity : 0 < σ / 2 * W s).trans hr.1
        refine ⟨hrp, hr.2.trans hlim, ?_, spherical_center_mem _ hrp⟩
        intro y hy
        by_contra hnot
        have hu := boundary_le_dist (x := h.mark 0) hnot
        have ht := sphere_triangle (h.mark 0) (g.mark 0) y
        rw [hg0, sphericalDist_comm (h.mark 0) (h.mark q)] at ht
        change sphericalDist (g.mark 0) y < r at hy
        rw [hg0] at hy
        change sphericalDist (h.mark q) (h.mark 0) + σ * W s < _ at hmarginL
        exact (hδcomp.trans hu).not_gt (by linarith only [hy, hr.2, hmarginL, ht]))
  let V := sphericalDisk (g.mark 0) r
  let D := fun i : Fin (n + 1) => historyBallPullback f (g.mark 0) r i.val (g.mark i)
  let Y := fun i : Fin (n + 1) => connectedComponentIn (D i ∩ U (J i).val) (g.mark i)
  let w := firstLossDiskWidth g r
  have hmemV (i) : ratIterate f i.val (g.mark i) ∈ V := by
    rw [history_iterate_to_zero]
    exact hrx
  have hsub (i) : D i ⊆ U i.val := by
    rw [g.system.2.1 i.val]
    exact (connectedComponentIn_subset _ _).trans (preimage_mono hrU)
  obtain ⟨hD0, hDa, hArrow⟩ :=
    historyBallAnalyticArrows f (g.mark 0) r g.mark hrp hrπ hrx (history_step_value g) hregular
  have hDmem (i) : D i ∈ 𝒲 := (hgeom g hU _ _ hrp hrπ hrU i (hmemV i)).1
  have hDhyp (i) := thick_hyperbolic h𝒲 (hDmem i)
  change D 0 = V at hD0
  have hVmem : V ∈ 𝒲 := hD0 ▸ hDmem 0
  have hVhyp : IsHyperbolic V := thick_hyperbolic h𝒲 hVmem
  have hDpos (i) := radius_positive (hDhyp i) (hDa i).1
  have hwle (i) : w i ≤ W i :=
    mul_le_mul_of_nonneg_right (coveringRadius_mono (M := .sphere) (hDhyp i)
      (thick_hyperbolic h𝒲 (h𝒰𝒲 (hU (mem_range_self i.val)))) (hsub i) _)
      (le_of_lt (pos_of_mul_pos_right (hW i) (hR i).le))
  have hsInv : IsHistoryInverseBranch g s 0 r (I s 0) :=
    restrict_inverse hrp (hr.2.le.trans (mul_le_mul_of_nonneg_right hσκ (hW s).le)) (hInv s)
  have hsmallInv (ζ : ℝ) (hζ : M * σ ≤ ζ) :
      MapsTo (I s 0) V (sphericalDisk (g.mark s) (ζ * historyRadius g s)) :=
    (shifted_inverse_disk_small hκ.1 hσκ hM hζ (hR s) (hW s)
      (hInv s) (hloc s).2.2.2.2.2.2.2).mono_left (sphericalDisk_mono hr.2.le)
  have hDeq : D s = I s 0 '' V := by
    have hcenter := hsInv.2.2.2.2.2.1
    change connectedComponentIn (ratIterate f s.val ⁻¹' V) (g.mark s) = _
    rw [← hcenter]
    exact inverse_image_component (sphericalDisk_open _ _) (sphericalDisk_open _ _)
      (sphericalDisk_preconnected hrp hrπ.le) hrx
      (continuousOn_univ.mp (firstLossContinuous (iterate_holomorphic f s.val)))
      (firstLossContinuous hsInv.2.2.2.1.1) (hloc s).2.2.2.1.2
      (hsmallInv κ (hσM.trans (min_le_right _ _))) (by simpa using hsInv.2.2.2.2.2.2)
  have hDsmall : D s ⊆ sphericalDisk (g.mark s) (ξ * historyRadius g s) := by
    rw [hDeq]
    exact (hsmallInv ξ (hσM.trans (min_le_left _ _))).image_subset
  have hwidthS : w s = coveringRadius V (g.mark 0) := by
    have hF := holomorphic_restrict (M := .sphere) (N := .sphere) (iterate_holomorphic f s.val)
      (hDa s).2.1 (subset_univ _)
    have hFmap : MapsTo (ratIterate f s.val) (D s) V := connectedComponentIn_subset _ _
    have hUp := coveringRadius_comp_le (M := .sphere) (N := .sphere) (hDhyp s) hVhyp
      hF hFmap _ (hDa s).1
    rw [history_iterate_to_zero] at hUp
    have hImap : MapsTo (I s 0) V (D s) := by
      rw [hDeq]
      exact mapsTo_image _ _
    have hLow := coveringRadius_comp_le (M := .sphere) (N := .sphere) hVhyp (hDhyp s)
      hsInv.2.2.2.1.1 hImap _ hrx
    have hscale := inverse_scale_at_mark (hInv s) (hW s)
    change sphereSphericalDeriv (I s 0) (g.mark 0) * coveringRadius V (g.mark 0) ≤
      coveringRadius (D s) (I s 0 (g.mark 0)) at hLow
    rw [hscale, hsInv.2.2.2.2.2.1] at hLow
    let F := sphereSphericalDeriv (ratIterate f s.val) (g.mark s)
    have hFpos : 0 < F := pos_of_mul_pos_right (hW s) (hR s).le
    change F * coveringRadius (D s) (g.mark s) ≤ coveringRadius V (g.mark 0) at hUp
    apply le_antisymm ((mul_comm _ _).trans_le hUp)
    change (historyRadius g s / (historyRadius g s * F)) * coveringRadius V (g.mark 0)
      ≤ coveringRadius (D s) (g.mark s) at hLow
    change coveringRadius V (g.mark 0) ≤ coveringRadius (D s) (g.mark s) * F
    calc
      coveringRadius V (g.mark 0) =
          ((historyRadius g s / (historyRadius g s * F)) * coveringRadius V (g.mark 0)) * F := by
            field_simp [(hR s).ne', hFpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hLow hFpos.le
  have hsLow : σ * W s / 2 ≤ w s := by
    rw [hwidthS]
    have hVc := thick_compl_nonempty h𝒲 hVmem
    have hb : r ≤ boundaryDistance V (g.mark 0) :=
      le_boundary hVc (fun _ hz => le_of_not_gt hz)
    exact (by linarith [hr.1] : σ * W s / 2 ≤ r).trans
      (hb.trans (boundaryDistance_le_coveringRadius hVhyp hVc _ hrx))
  have hearly (i : Fin (n + 1)) (hip : 1 ≤ i.val) (p : HistoryCriticalPoint f)
      (he : (i.val : ℕ∞) < cutoffs p) : p.val ∉ D i := by
    intro hp
    -- Use the early test at time i with the original terminal point.
    have hfin : i.val < N + 1 := by have := i.isLt; dsimp [n] at *; omega
    have hfar := (hclear.2.2 ⟨i.val, hfin⟩ hip p).1 he
    have hpre : p.val ∈ ratIterate f i.val ⁻¹' V :=
      connectedComponentIn_subset (ratIterate f i.val ⁻¹' V) (g.mark i) hp
    have hnear : sphericalDist (g.mark 0) (ratIterate f i.val p.val) < r := hpre
    rw [hg0] at hnear
    have htri := sphere_triangle (ratIterate f i.val p.val) (g.mark 0) (h.mark 0)
    rw [sphericalDist_comm (ratIterate f i.val p.val) (g.mark 0), hg0] at htri
    change sphericalDist (h.mark q) (h.mark 0) + σ * W s < _ at hmarginη
    change η * historyRadius h 0 ≤ sphericalDist (ratIterate f i.val p.val) (h.mark 0) at hfar
    linarith [hr.2]
  refine ⟨r, hr, hrπ, hrU, hregular, hD0, fun i => ⟨(hDa i).1, (hDa i).2, hsub i⟩,
    hArrow, hDsmall, hwidthS.trans (congrArg (fun B => coveringRadius B (g.mark 0)) hD0.symm),
    hsLow, hwle t, htU, hearly, fun i j hij => (hsub j).trans (g.system.1 hij), ?_, ?_⟩
  · intro i hi hit
    dsimp only
    obtain ⟨hai, hil⟩ := hindices hi hit
    have hia : a.val ≤ i.val := by have : s.val < i.val := hi; omega
    have hXi : g.mark i ∈ U (J i).val := hJmark i ▸ h.mem_level (J i)
    have hiY := (hgeom g hU _ _ hrp hrπ hrU i (hmemV i)).2 _
      ⟨(hDa i).1, hXi⟩
    have hrho : 0 < historyRadius h (J i) := radius_positive
      (thick_hyperbolic h𝒲 (h𝒰𝒲 (hU (mem_range_self (J i).val)))) (h.mem_level (J i))
    have hwc : c * W i ≤ w i := by
      let u := c * W i
      have hu : 0 < u := mul_pos hc (hW i)
      have hcu : c ≤ κ := (by dsimp [c]; linarith [hσ.1] : c ≤ σ).trans hσκ
      have huku : u ≤ κ * W i := mul_le_mul_of_nonneg_right hcu (hW i).le
      have hur : u ≤ r := calc
        u ≤ c * W s := mul_le_mul_of_nonneg_left (hWanti hi.le) hc.le
        _ ≤ σ / 2 * W s := by dsimp [c]; linarith [mul_pos hσ.1 (hW s)]
        _ ≤ r := hr.1.le
      have hmap := ball_inverse_subset hu (hur.trans hrπ.le) huku (hInv i) hur
      have hIi := restrict_inverse hu huku (hInv i)
      have hbound := sphericalDisk_inverse_deriv_bound hu (hDhyp i) hIi.2.2.2.1.1 hmap
      rw [inverse_scale_at_mark (hInv i) (hW i), hIi.2.2.2.2.2.1] at hbound
      let F := sphereSphericalDeriv (ratIterate f i.val) (g.mark i)
      have hF : 0 < F := pos_of_mul_pos_right (hW i) (hR i).le
      change (historyRadius g i / (historyRadius g i * F)) * u ≤ _ at hbound
      calc
        c * W i = ((historyRadius g i / (historyRadius g i * F)) * u) * F := by
          change u = _
          field_simp [(hR i).ne', hF.ne']
        _ ≤ w i := mul_le_mul_of_nonneg_right hbound hF.le
    have hF : 0 < sphereSphericalDeriv (ratIterate f i.val) (g.mark i) :=
      pos_of_mul_pos_right (hW i) (hR i).le
    have hid :
        historyRadius h (J i) * sphereSphericalDeriv (ratIterate f i.val) (g.mark i) =
          ℓ * historyWidth h (J i) := by
      have he : (J i).val - q.val = i.val := Nat.add_sub_cancel _ _
      have hh := shiftedEndpointDerivative h q (J i) (hJq i) hqW
      simpa only [he, ← hJmark] using hh
    let r' := coveringRadius (D i) (g.mark i)
    let R := coveringRadius (Y i) (g.mark i)
    let ρ := historyRadius h (J i)
    have heq : r' / ρ = w i / (ℓ * historyWidth h (J i)) := by
      rw [← hid]
      change r' / ρ = r' * sphereSphericalDeriv (ratIterate f i.val) (g.mark i) /
        (ρ * sphereSphericalDeriv (ratIterate f i.val) (g.mark i))
      field_simp [show ρ ≠ 0 from hrho.ne', hF.ne']
    obtain ⟨hwl, hwu⟩ := hrange (J i) hai.le hil
    have hden : 0 < ℓ * historyWidth h (J i) :=
      mul_pos hℓ ((mul_pos hstar.1 hE).trans_le hwl)
    have hlo : c₅ * T ≤ r' / ρ := by
      rw [heq, le_div_iff₀ hden]
      calc
        c₅ * T * (ℓ * historyWidth h (J i)) ≤ c₅ * T * (ℓ * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwu hℓ.le) (by positivity)
        _ = c * (bStar * (β * T * ℓ * E)) := by dsimp [c₅]; ring
        _ ≤ c * (bStar * W s) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsL hbStar.le) hc.le
        _ ≤ c * W i := mul_le_mul_of_nonneg_left (htL.trans (hWanti hit)) hc.le
        _ ≤ w i := hwc
    have hup : r' / ρ ≤ T / cStar := by
      rw [heq, div_le_iff₀ hden]
      calc
        w i ≤ W s := (hwle i).trans (hWanti hi.le)
        _ ≤ T * ℓ * E := hsU
        _ = (T / cStar) * (ℓ * (cStar * E)) := by field_simp [hstar.1.ne']
        _ ≤ (T / cStar) * (ℓ * historyWidth h (J i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwl hℓ.le) (div_nonneg hTp.le hstar.1.le)
    have hUV := h𝒰𝒲 (hU (mem_range_self (J i).val))
    obtain ⟨hYlo, hYup⟩ := intersection_radius h𝒲 hL hcomp (hDmem i) hUV
      ⟨(hDa i).1, hXi⟩ hiY
    have hYlo' : L * min r' ρ ≤ R := by
      simpa only [R, r', ρ, HistorySpec.historyRadius, ← hJmark] using hYlo
    have hYup' : R ≤ ρ := by
      simpa only [R, ρ, HistorySpec.historyRadius, ← hJmark] using hYup
    refine ⟨hDmem i, hiY, (hsub i).trans (g.system.1 hia), ⟨(hDa i).1, hXi⟩,
      hDpos i, hrho, hlo, hup, ?_, ?_⟩
    · refine le_trans ?_ hYlo'
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply le_min
      · exact mul_le_of_le_one_left (hDpos i).le (min_le_left ..)
      · have h := (div_le_div_iff₀ hrho hstar.1).mp hup
        exact (mul_le_mul_of_nonneg_right (min_le_right ..) (hDpos i).le).trans
          ((div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ hTp).mpr (by linarith only [h])))
    · exact hYup'.trans ((le_div_iff₀ (mul_pos hc₅ hTp)).mpr (by
        have h := (le_div_iff₀ hrho).mp hlo
        linarith only [h]))
  · obtain ⟨p, hpS, j, hj, hpj⟩ :=
      hloss D g.mark (fun i => (hDa i).1) (history_step_value g) (fun i => (hArrow i).1)
        (clear_marks_regular hgclear hρg₀) s t (σ * W s) hst (mul_pos hσ.1 (hW s))
        hsLow ((hwle t).trans htU)
    have hsj := (Finset.mem_Ioc.mp hj).1
    have hjt := (Finset.mem_Ioc.mp hj).2
    have haj : a.val ≤ j.val := by have : s.val < j.val := hsj; omega
    have hjl : j.val ≤ l.val := by have : j.val ≤ t.val := hjt; omega
    let j₀ : Fin (N + 1) := ⟨j.val, hjl.trans_lt l.isLt⟩
    have hjpos : 1 ≤ j.val := by have : s.val < j.val := hsj; omega
    have hlateJ : cutoffs p ≤ (j.val : ℕ∞) :=
      le_of_not_gt (fun he => hearly j hjpos p he hpj)
    have hlate : cutoffs p ≤ (a.val : ℕ∞) := by
      rcases hstatus p with he | hl
      · exact ((he j₀ haj hjl).not_ge hlateJ).elim
      · exact hl a le_rfl (haj.trans hjl)
    have hpU : p.val ∈ U a.val := g.system.1 haj (hsub j hpj)
    obtain ⟨ag, cg, Cg, _, _, _, hGreen⟩ := (uniformlyThick_green h𝒰).1
    obtain ⟨Crit, hCrit, _⟩ := rat_total_ramification hd f
    have hvalsFin : (historyBandGreenValues h cutoffs a l).Finite := by
      let : Finite (HistoryCriticalPoint f) := (Crit.finite_toSet.subset
        (fun p hp => (hCrit p).mpr hp) : (criticalSet univ f.val).Finite).to_subtype
      refine (Set.finite_range (fun z : Fin (N + 1) × HistoryCriticalPoint f =>
        sphereGreen (U a.val) z.2.val (h.mark z.1))).subset ?_
      rintro _ ⟨i, c, _, _, _, rfl⟩
      exact ⟨(i, c), rfl⟩
    have hv (i) (hsi : s < i) (hit : i ≤ t) :
        sphereGreen (U a.val) p.val (g.mark i) ≤ γ ∧
        0 ≤ sphereGreen (D i) (g.mark i) p.val ∧ sphereGreen (D i) (g.mark i) p.val ≤ γ := by
      have hsub' : D i ⊆ U a.val := (hsub i).trans (g.system.1 (by
        have : s.val < i.val := hsi
        omega))
      have hxi := hsub' (hDa i).1
      have hGi := (hGreen _ (hU (mem_range_self a.val)) _ hxi).1
      have hmono := sphereGreenMonotone (hDhyp i) hsub' (hDa i).1 hGi
      obtain ⟨hai, hil⟩ := hindices hsi hit
      have hpLate : cutoffs p ≤ ((J i).val : ℕ∞) :=
        hlate.trans (by exact_mod_cast (show a.val ≤ (J i).val from hai.le))
      have hGmem : sphereGreen (U a.val) p.val (g.mark i) ∈ historyBandGreenValues h cutoffs a l :=
        ⟨J i, p, hai, hil, hpLate, congrArg (sphereGreen (U a.val) p.val) (hJmark i)⟩
      have hγ : sphereGreen (U a.val) p.val (g.mark i) ≤ γ := by
        change _ ≤ HiBandSpec.historyBandGreenHeight h cutoffs a l
        unfold HiBandSpec.historyBandGreenHeight
        dsimp only
        rw [ite_eq_left (show (historyBandGreenValues h cutoffs a l).Nonempty from ⟨_, hGmem⟩)]
        exact le_csSup hvalsFin.bddAbove hGmem
      exact ⟨hγ, green_nonneg_at hmono.1, (hmono.2 p.val).trans
        ((sphereGreenSymmetric (thick_hyperbolic h𝒰 (hU (mem_range_self a.val)))
          hxi hpU hGi).2.trans_le hγ)⟩
    have hγpos : 0 < γ := by
      by_contra! hn
      have hz (i) (hi : i ∈ Finset.Ioc s t) : sphereGreen (D i) (g.mark i) p.val ^ 2 = 0 := by
        obtain ⟨_, hnon, hupper⟩ := hv i (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hi).2
        rw [le_antisymm (hupper.trans hn) hnon]
        norm_num
      rw [Finset.sum_eq_zero hz] at hpS
      exact hc₀.not_ge hpS
    exact ⟨p, hlate, hpU, hγpos, hv, hpS⟩

end HiSecondLoss

theorem historyBandSecondLoss : HiSecondLossSpec.historyBandSecondLoss_type :=
  HiSecondLoss.secondLoss

end YeChenII
