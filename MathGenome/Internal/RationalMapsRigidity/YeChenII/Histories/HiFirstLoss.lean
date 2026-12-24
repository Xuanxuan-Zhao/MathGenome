import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPullLoss
noncomputable section

namespace YeChenII

open Set Filter Function Metric
open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec HiPullLossSpec
open HiFirstLossSpec DegreeDefsSpec GreenSpec
open scoped Topology BigOperators

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDisk_open sphericalDist_le_half_pi sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private spherical_center_mem sphericalDisk_mono sphericalDisk_preconnected
  history_segment_mark from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
open private history_step_value iterate_holomorphic thick_hyperbolic thick_compl_nonempty
  critical_dist_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private boundaryDistance_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
open private boundary_le_dist le_boundary from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private derivativeNorm_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

attribute [local instance] sphericalSpace

private theorem firstLossContinuous {J : S → S} {W : Set S}
    (hJ : SphereHolomorphicOn W J) : ContinuousOn J W :=
  fun y hy => (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp hJ).2 y hy).1.continuousWithinAt

-- Integrate the bound on the metric derivative along the radial geodesic.
private theorem local_disk_dist_bound {J : S → S} {x y : S} {r B : ℝ}
    (hJ : SphereHolomorphicOn (sphericalDisk x r) J)
    (hy : y ∈ sphericalDisk x r)
    (hB : ∀ z ∈ sphericalDisk x r, sphereSphericalDeriv J z ≤ B) :
    DiskSpec.sphericalDist (J x) (J y) ≤ B * DiskSpec.sphericalDist x y := by
  let b := dist x y
  have hb : 0 ≤ b := dist_nonneg
  obtain ⟨g, hg0, hgb, hg⟩ := sphericalGeodesic x y
  have hbEq : b = DiskSpec.sphericalDist x y := sphericalSpace_dist x y
  rw [← hbEq] at hgb hg
  have hd (s t : ℝ) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
      dist (g s) (g t) = |s - t| := (sphericalSpace_dist _ _).trans (hg s hs t ht)
  have hgMem : MapsTo g (Icc 0 b) (sphericalDisk x r) := by
    intro t ht
    change DiskSpec.sphericalDist x (g t) < r
    have hw : dist x (g t) < r := by
      rw [← hg0, hd 0 t ⟨le_rfl, hb⟩ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (hbEq.trans_lt hy)
    exact lt_of_eq_of_lt (sphericalSpace_dist x (g t)).symm hw
  have hLip : LipschitzOnWith 1 g (Icc 0 b) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by rw [hd s t hs ht, Real.dist_eq]; simp
  let F : ℝ → ℝ := fun t => dist (J (g t)) (J x)
  have hF : ContinuousOn F (Icc 0 b) :=
    continuous_dist.comp_continuousOn
      (((firstLossContinuous hJ).comp hLip.continuousOn hgMem).prodMk continuousOn_const)
  have hF0 : F 0 ≤ B * 0 := by simp [F, hg0]
  have hslope : ∀ t ∈ Ico 0 b, ∀ R, B < R → ∃ᶠ s in 𝓝[>] t, slope F t s < R := by
    intro t ht R hBR
    have ht' : t ∈ Icc 0 b := ⟨ht.1, ht.2.le⟩
    have hmem : ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds ht.2))
    have hmem' : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 b :=
      hmem.mono fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩
    have hlim : Tendsto g (𝓝[>] t) (𝓝[≠] (g t)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hwithin : Tendsto id (𝓝[>] t) (𝓝[Icc 0 b] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds) hmem'
        have hcontg : Tendsto g (𝓝[Icc 0 b] t) (𝓝 (g t)) := hLip.continuousOn t ht'
        exact hcontg.comp hwithin
      · filter_upwards [hmem, hmem'] with s hs hs'
        show g s ≠ g t
        intro he
        have h := hd s t hs' ht'
        rw [he, dist_self, abs_of_pos (sub_pos.mpr hs.1)] at h
        linarith [hs.1]
    have hdlim := (Germs.derivative_norm_distance_limit (M := .sphere) (N := .sphere) hJ (hgMem ht')).comp hlim
    have hlt := hdlim.eventually (Iio_mem_nhds ((hB _ (hgMem ht')).trans_lt hBR))
    apply Eventually.frequently
    filter_upwards [hlt, hmem, hmem'] with s hs hs' hs''
    change DiskSpec.sphericalDist (J (g s)) (J (g t)) / DiskSpec.sphericalDist (g s) (g t) < R at hs
    have hh : dist (J (g s)) (J (g t)) / dist (g s) (g t) < R :=
      lt_of_eq_of_lt (congrArg₂ (· / ·) (sphericalSpace_dist (J (g s)) (J (g t)))
        (sphericalSpace_dist (g s) (g t))) hs
    rw [hd s t hs'' ht', abs_of_pos (sub_pos.mpr hs'.1)] at hh
    rw [slope_def_field]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hs'.1.le)) hh
    dsimp [F]
    linarith [dist_triangle (J (g s)) (J (g t)) (J x)]
  have h := image_le_of_liminf_slope_right_le_deriv_boundary hF hF0
    (continuousOn_const.mul continuousOn_id) (B' := fun _ => B)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul B).hasDerivWithinAt) hslope
    (x := b) ⟨hb, le_rfl⟩
  change g b = y at hgb
  change dist (J (g b)) (J x) ≤ B * b at h
  rw [hgb, dist_comm (J y), hbEq] at h
  exact le_of_eq_of_le (sphericalSpace_dist (J x) (J y)).symm h


private theorem restrict_inverse {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    {h : BackwardHistory f U N} {a : Fin (N + 1)} {I : S → S} {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (hI : IsHistoryInverseBranch h a 0 t I) :
    IsHistoryInverseBranch h a 0 r I := by
  obtain ⟨ha, _, hsub, hhol, hmap, hmark, heq⟩ := hI
  have hs := sphericalDisk_mono (x := h.mark 0) hrt
  exact ⟨ha, hr, hs.trans hsub,
    ⟨holomorphic_restrict (M := .sphere) (N := .sphere) hhol.1 (sphericalDisk_open _ _) hs, hhol.2.mono hs⟩,
    hmap.mono_left hs, hmark, heq.mono hs⟩

private theorem first_crossing {N : ℕ} {w : Fin (N + 1) → ℝ} {β t : ℝ}
    {a l : Fin (N + 1)} (hpos : ∀ i, 0 < w i) (hβ : 0 < β)
    (hstep : ∀ j : Fin N, β ≤ w j.succ / w j.castSucc)
    (hal : a < l) (ha : t < w a) (hl : w l < β * t) (hlt : w l ≤ t) :
    ∃ m, IsLeast {i | a < i ∧ w i ≤ t} m ∧ m < l ∧ β * t ≤ w m := by
  obtain ⟨m, hm⟩ := exists_minimal_of_wellFoundedLT
    (fun i => a < i ∧ w i ≤ t) ⟨l, hal, hlt⟩
  have hmin : IsLeast {i | a < i ∧ w i ≤ t} m :=
    ⟨hm.1, fun _ hi => le_of_not_gt fun hlt => (hm.2 hi hlt.le).not_gt hlt⟩
  have hm0 : m ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt hm.1.1)
  let j := m.pred hm0
  have hj : j.succ = m := Fin.succ_pred m hm0
  have hjlt : j.castSucc < m := hj ▸ Fin.castSucc_lt_succ
  have haj : a ≤ j.castSucc := by
    have h₁ : a.val < m.val := hm.1.1
    have h₂ : j.val + 1 = m.val := congrArg Fin.val hj
    change a.val ≤ j.val
    omega
  have hjt : t < w j.castSucc := by
    rcases haj.eq_or_lt with he | hh
    · simpa [← he] using ha
    · by_contra! hn
      exact hjlt.not_ge (hmin.2 (show j.castSucc ∈ _ from ⟨hh, hn⟩))
  have hbw : β * t ≤ w m := by
    calc
      β * t ≤ β * w j.castSucc := mul_le_mul_of_nonneg_left hjt.le hβ.le
      _ ≤ w m := hj ▸ (le_div_iff₀ (hpos _)).mp (hstep j)
  exact ⟨m, hmin, lt_of_le_of_ne (hmin.2 ⟨hal, hlt⟩)
    (fun h => (not_lt_of_ge hbw) (h ▸ hl)), hbw⟩

private theorem firstLoss_sum_bound {N : ℕ} {a m : Fin (N + 1)}
    {w H : Fin (N + 1) → ℝ} (hpos : ∀ i, 0 < w i) (ham : a ≤ m)
    (hstep : ∀ j : Fin N, a < j.succ → j.succ ≤ m →
      Real.log (w j.castSucc / w j.succ) ≤ H j.succ) :
    Real.log (w a / w m) ≤ ∑ i ∈ Finset.Ioc a m, H i := by
  classical
  have h : ∀ k : Fin (N + 1), k ≤ m → a ≤ k →
      Real.log (w a / w k) ≤ ∑ i ∈ Finset.Ioc a k, H i := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro hkm hak
      rcases hak.eq_or_lt with rfl | hak
      · simp [(hpos a).ne']
      have hk0 : k ≠ 0 := ne_of_gt ((Fin.zero_le a).trans_lt hak)
      let j := k.pred hk0
      have hj : j.succ = k := Fin.succ_pred k hk0
      have hjlt : j.castSucc < k := hj ▸ Fin.castSucc_lt_succ
      have haj : a ≤ j.castSucc := by
        have h₁ : a.val < k.val := hak
        have h₂ : j.val + 1 = k.val := congrArg Fin.val hj
        change a.val ≤ j.val
        omega
      have hins : Finset.Ioc a k = insert k (Finset.Ioc a j.castSucc) := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        have h₂ : j.val + 1 = k.val := congrArg Fin.val hj
        simp only [← Fin.val_fin_lt, ← Fin.val_fin_le, Fin.val_castSucc, ← Fin.val_inj]
        omega
      have hs := hstep j (hj.symm ▸ hak) (hj.symm ▸ hkm)
      rw [hj] at hs
      have hi := ih j.castSucc hjlt (hjlt.le.trans hkm) haj
      rw [hins, Finset.sum_insert (fun hk => hjlt.not_ge (Finset.mem_Ioc.mp hk).2)]
      rw [Real.log_div (hpos a).ne' (hpos _).ne'] at hi ⊢
      rw [Real.log_div (hpos _).ne' (hpos _).ne'] at hs
      linarith
  exact h m le_rfl ham

private theorem inverse_image_component {T J : S → S} {V W : Set S} {x : S}
    (hV : IsOpen V) (hW : IsOpen W) (hVc : IsPreconnected V) (hx : x ∈ V)
    (hT : Continuous T) (hJ : ContinuousOn J V) (hinj : InjOn T W)
    (hmap : MapsTo J V W) (hsection : EqOn (T ∘ J) id V) :
    connectedComponentIn (T ⁻¹' V) (J x) = J '' V := by
  let P := T ⁻¹' V
  have him : J '' V ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    change T (J z) ∈ V
    rw [show T (J z) = z from hsection hz]
    exact hz
  have hxP : J x ∈ P := him (mem_image_of_mem _ hx)
  have hpre : J '' V ⊆ connectedComponentIn P (J x) :=
    (hVc.image J hJ).subset_connectedComponentIn (mem_image_of_mem _ hx) him
  have he : J '' V = W ∩ P := by
    refine Subset.antisymm (subset_inter hmap.image_subset him) ?_
    intro y hy
    refine ⟨T y, hy.2, hinj (hmap hy.2) hy.1 ?_⟩
    exact hsection hy.2
  have hopen : IsOpen (J '' V) := he ▸ hW.inter (hV.preimage hT)
  let Q : Set P := Subtype.val ⁻¹' (J '' V)
  have heq : Q = {z : P | J (T z.val) = z.val} := by
    ext z
    constructor
    · rintro ⟨y, hy, hh⟩
      change J (T z.val) = z.val
      rw [← hh, show T (J y) = y from hsection hy]
    · intro hz
      exact ⟨T z.val, z.property, hz⟩
  -- Relative closedness follows from the fixed-point equation for the section.
  have hc : IsClopen Q := by
    refine ⟨?_, hopen.preimage continuous_subtype_val⟩
    rw [heq]
    exact isClosed_eq (hJ.comp_continuous (hT.comp continuous_subtype_val) (fun z => z.property))
      continuous_subtype_val
  refine Subset.antisymm ?_ hpre
  rw [connectedComponentIn_eq_image hxP]
  rintro _ ⟨z, hz, rfl⟩
  exact hc.connectedComponent_subset (show (⟨J x, hxP⟩ : P) ∈ Q from mem_image_of_mem _ hx) hz

private theorem green_nonneg_at {V : Set S} {x c : S} (hG : HasSphereGreen V x) :
    0 ≤ sphereGreen V x c := by
  by_cases hc : c ∈ connectedComponentIn V x \ {x}
  · exact (sphereGreen_isLeast hG).1.2.2.2.2 c hc |>.le
  · rw [sphereGreen_eq_zero hc]

private theorem firstLoss_finsum {X : Type*} {D : Set X} (hD : D.Finite) (v : X → ℝ) :
    (∑ᶠ c : D, v c) = ∑ c ∈ hD.toFinset, v c := by
  classical
  let := hD.fintype
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype hD.toFinset (fun _ => hD.mem_toFinset) v).symm


set_option maxHeartbeats 1200000 in
theorem historyBandFirstLoss_conditional
    (regularRadius : historyBallRegularRadius_type)
    (analyticArrows : historyBallAnalyticArrows_type)
    (pullbacksThick : historyBallPullbacksThick_type)
    (widthLoss : historyPullbackWidthLoss_type) :
    historyBandFirstLoss_type := by
  classical
  intro d f 𝒰 h𝒰 η ε ξ hη hε hξ
  obtain ⟨β, κ, sep, c, C, M, L, hβ, hκ, hsep, hc, hC, hM, hL, hlocal⟩ :=
    historyLocalEstimates f 𝒰 h𝒰 (η / 2) ε (half_pos hη) hε
  obtain ⟨q, H, hq, hH, hgeom⟩ := h𝒰.2
  let ζ := min ξ κ
  have hζ : 0 < ζ := lt_min hξ hκ.1
  let σ := min (min κ η) (min (q / 2) (ζ / M)) / 2
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hspos : 0 < min (min κ η) (min (q / 2) (ζ / M)) :=
    lt_min (lt_min hκ.1 hη) (lt_min (half_pos hq) (div_pos hζ hMp))
  have hσ : 0 < σ := half_pos hspos
  have hσκ : σ ≤ κ :=
    (half_le_self hspos.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hση : σ ≤ η :=
    (half_le_self hspos.le).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσq : σ ≤ q / 2 :=
    (half_le_self hspos.le).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσM : σ * M ≤ ζ :=
    (le_div_iff₀ hMp).1
      ((half_le_self hspos.le).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let K := ((d : ℝ) - 1)^2
  let B := (2 * (d : ℝ) - 2)
  let c₀ := Real.log 4 / (K * B)
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK (hd : 2 ≤ d) : 0 < K := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [K]
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have hB (hd : 2 ≤ d) : 0 < B := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [B]
    linarith
  -- Degree zero or one has no histories in this section.
  by_cases hd : 2 ≤ d
  · refine ⟨β, σ, c₀, hβ, ⟨hσ, hσκ.trans_lt hκ.2⟩, div_pos hlog (mul_pos (hK hd) (hB hd)), ?_⟩
    intro A hA hAσ N U h hU cutoffs units hclear e₀ k a l hband ha hstatus
    dsimp only
    have hclear' : HasHistoryClearance h (η / 2) ε cutoffs units := by
      refine ⟨half_pos hη, hε, ?_⟩
      intro i hi p
      obtain ⟨hearly, hlate⟩ := hclear.2.2 i hi p
      have hrho : 0 ≤ historyRadius h 0 :=
        (boundaryDistance_nonneg _ _).trans (boundaryDistance_le_coveringRadius
          (thick_hyperbolic h𝒰 (hU (mem_range_self 0)))
          (thick_compl_nonempty h𝒰 (hU (mem_range_self 0))) _ (h.mem_level 0))
      exact ⟨fun hp =>
        (mul_le_mul_of_nonneg_right (half_le_self hη.le) hrho).trans (hearly hp), hlate⟩
    obtain ⟨hw, hsep', hratios, J, hJ, _, hder, _⟩ := hlocal h hU cutoffs units hclear'
    let E := historyWidth h a
    let ρ := historyRadius h a
    have hE : 0 < E := hw a
    have hstep : ∀ i : Fin N, β ≤ historyWidth h i.succ / historyWidth h i.castSucc :=
      fun i => (hratios i).1
    have hant : Antitone (historyWidth h) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      exact (div_le_iff₀ (hw i.castSucc)).mp (hratios i).2 |>.trans_eq (one_mul _)
    have hEρ : E ≤ historyRadius h 0 :=
      (hant (Fin.zero_le a)).trans_eq (historyWidth_zero h)
    obtain ⟨_, _, _, _, hGreat, hLeast⟩ := hband
    have hal : a < l := hLeast.1.1
    have heE : historyBandScale e₀ k ≤ E := hGreat.1
    have hwlt : historyWidth h l < β * (σ * E / 8) := by
      calc
        historyWidth h l ≤ historyBandScale e₀ k / A := hLeast.1.2
        _ ≤ E / A := div_le_div_of_nonneg_right heE (by linarith)
        _ = (1 / A) * E := by ring
        _ < β * (σ * E / 8) := by nlinarith [mul_lt_mul_of_pos_right hAσ hE]
    have hthresh : 0 < σ * E / 8 := by positivity
    obtain ⟨m, hm, hml, hmw⟩ := first_crossing hw hβ.1 hstep hal
      (show σ * E / 8 < E by nlinarith [mul_lt_mul_of_pos_right (hσκ.trans_lt hκ.2) hE])
      hwlt (hwlt.le.trans (mul_le_of_le_one_left hthresh.le hβ.2.le))
    have ham : a < m := hm.1.1
    let I := J a 0
    obtain ⟨hρ, _, _, huniv, _, _, hInv, hInvBounds⟩ := hJ a 0 (Fin.zero_le a)
    change 0 < ρ at hρ
    simp only [Fin.val_zero, Nat.sub_zero] at huniv hInv hInvBounds
    change IsHistoryInverseBranch h a 0 (κ * E) I at hInv
    have hInvσ := restrict_inverse (mul_pos hσ hE)
      (mul_le_mul_of_nonneg_right hσκ hE.le) hInv
    have hsmall : MapsTo I (sphericalDisk (h.mark 0) (σ * E))
        (sphericalDisk (h.mark a) (ζ * ρ)) := by
      intro z hz
      have hz' := sphericalDisk_mono (mul_le_mul_of_nonneg_right hσκ hE.le) hz
      have hctr := spherical_center_mem (h.mark 0) (mul_pos hκ.1 hE)
      have hd : sphereSphericalDeriv I (h.mark 0) = ρ / E := hder a
      have hBnd : ∀ y ∈ sphericalDisk (h.mark 0) (κ * E),
          sphereSphericalDeriv I y ≤ M * (ρ / E) := by
        intro y hy
        obtain ⟨hpos, hratio⟩ := hInvBounds.1 y hy _ hctr
        rw [← hd]
        exact (div_le_iff₀ hpos).1 hratio
      have hdist := local_disk_dist_bound hInv.2.2.2.1.1 hz' hBnd
      change sphericalDist (h.mark a) (I z) < ζ * ρ
      rw [← hInv.2.2.2.2.2.1]
      refine hdist.trans_lt ((mul_lt_mul_of_pos_left hz (by positivity : 0 < M * (ρ / E))).trans_le ?_)
      calc
        M * (ρ / E) * (σ * E) = (σ * M) * ρ := by field_simp
        _ ≤ ζ * ρ := mul_le_mul_of_nonneg_right hσM hρ.le
    have hlim : σ * E < Real.pi / 2 := by
      have hb := (hgeom _ (hU (mem_range_self 0))).2 _ (h.mem_level 0)
      obtain ⟨z, hz⟩ := thick_compl_nonempty h𝒰 (hU (mem_range_self 0))
      have hbπ := (boundary_le_dist (x := h.mark 0) hz).trans (sphericalDist_le_half_pi _ _)
      have hqr : q * historyRadius h 0 ≤ Real.pi / 2 := hb.1.trans hbπ
      have hse : σ * E ≤ (q * historyRadius h 0) / 2 := by
        calc
          σ * E ≤ (q / 2) * historyRadius h 0 :=
            mul_le_mul hσq hEρ hE.le (by positivity)
          _ = _ := by ring
      linarith [Real.pi_pos]
    have hinterval : σ / 2 * E < σ * E := by nlinarith [mul_pos hσ hE]
    obtain ⟨r, hr, hr₀, hrπ, hrU, hrx, hregular⟩ :=
      regularRadius (N := N) f U (h.mark 0) (h.mark 0) _ _ hinterval (by
        intro r hr
        have hr₀ : 0 < r := (by positivity : 0 < σ / 2 * E).trans hr.1
        exact ⟨hr₀, hr.2.trans hlim,
          (sphericalDisk_mono hr.2.le).trans hInvσ.2.2.1,
          spherical_center_mem _ hr₀⟩)
    let V := sphericalDisk (h.mark 0) r
    let D := fun i : Fin (N + 1) => historyBallPullback f (h.mark 0) r i.val (h.mark i)
    have hmark (i : Fin (N + 1)) : RatdefsSpec.ratIterate f i.val (h.mark i) = h.mark 0 := by
      have he : (⟨i.val - i.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (N + 1)) = 0 :=
        Fin.ext (Nat.sub_self _)
      exact (history_segment_mark h i i.val le_rfl).trans (congrArg h.mark he)
    have hsub (i : Fin (N + 1)) : D i ⊆ U i.val := by
      change connectedComponentIn _ _ ⊆ _
      rw [h.system.2.1 i.val]
      exact (connectedComponentIn_subset _ _).trans (preimage_mono hrU)
    obtain ⟨hD0, hDa, hArrow⟩ :=
      analyticArrows f (h.mark 0) r h.mark hr₀ hrπ hrx (history_step_value h) hregular
    change D 0 = V at hD0
    have hsys := pullbacksThick f U hd h.system
    have hDF (i : Fin (N + 1)) : IsHyperbolic (D i) := by
      apply thick_hyperbolic hsys
      exact Or.inl ⟨h.mark 0, r, i.val, h.mark i, hr₀, hrπ, hrU, (by rw [hmark]; exact hrx), rfl⟩
    have hcompD (i : Fin (N + 1)) : (D i)ᶜ.Nonempty :=
      (thick_compl_nonempty h𝒰 (hU (mem_range_self i.val))).mono (compl_subset_compl.mpr (hsub i))
    let w := firstLossDiskWidth h r
    have hwle (i : Fin (N + 1)) : w i ≤ historyWidth h i :=
      mul_le_mul_of_nonneg_right (coveringRadius_mono (M := .sphere) (hDF i)
        (thick_hyperbolic h𝒰 (hU (mem_range_self i.val))) (hsub i) _)
        (derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _)
    have hI_r := restrict_inverse hr₀ hr.2.le hInvσ
    obtain ⟨_, _, _, hIhol, hImap, hIcenter, hIeq⟩ := hI_r
    simp only [Fin.val_zero, Nat.sub_zero] at hIeq
    have hThol := iterate_holomorphic f a.val
    have hTcont : Continuous (ratIterate f a.val) :=
      continuousOn_univ.mp (firstLossContinuous hThol)
    have hDeq : D a = I '' V := by
      change connectedComponentIn (ratIterate f a.val ⁻¹' V) (h.mark a) = _
      rw [← hIcenter]
      exact inverse_image_component (sphericalDisk_open _ _) (sphericalDisk_open _ _)
        (sphericalDisk_preconnected hr₀ hrπ.le) hrx hTcont
        (firstLossContinuous hIhol.1) huniv.2
        ((hsmall.mono_left (sphericalDisk_mono hr.2.le)).mono_right
          (sphericalDisk_mono (mul_le_mul_of_nonneg_right (min_le_right ξ κ) hρ.le))) hIeq
    have hVhyp : IsHyperbolic V := hD0 ▸ hDF 0
    have hVcomp : Vᶜ.Nonempty := hD0 ▸ hcompD 0
    have hwa : w a = coveringRadius (D 0) (h.mark 0) := by
      have hTV : MapsTo (ratIterate f a.val) (D a) V := connectedComponentIn_subset _ _
      have hID : MapsTo I V (D a) := by rw [hDeq]; exact mapsTo_image _ _
      have hTF := holomorphic_restrict (M := .sphere) (N := .sphere) hThol (hDa a).2.1 (subset_univ _)
      have hle := coveringRadius_comp_le (M := .sphere) (N := .sphere)
        (hDF a) hVhyp hTF hTV (h.mark a) (hDa a).1
      have hge := coveringRadius_comp_le (M := .sphere) (N := .sphere)
        hVhyp (hDF a) hIhol.1 hID (h.mark 0) hrx
      rw [hD0]
      apply le_antisymm
      · rw [hmark] at hle
        exact (mul_comm _ _).trans_le hle
      · change sphereSphericalDeriv I (h.mark 0) * coveringRadius V (h.mark 0) ≤
          coveringRadius (D a) (I (h.mark 0)) at hge
        have hscale : sphereSphericalDeriv I (h.mark 0) = ρ / E := hder a
        rw [hscale, hIcenter] at hge
        have hEeq : E = ρ * sphereSphericalDeriv (ratIterate f a.val) (h.mark a) := rfl
        have ht : 0 < sphereSphericalDeriv (ratIterate f a.val) (h.mark a) := by
          apply pos_of_mul_pos_right (hEeq ▸ hE) hρ.le
        calc
          coveringRadius V (h.mark 0) =
              ((ρ / E) * coveringRadius V (h.mark 0)) *
                sphereSphericalDeriv (ratIterate f a.val) (h.mark a) := by
                  rw [hEeq]; field_simp
          _ ≤ w a := mul_le_mul_of_nonneg_right hge ht.le
    have hwa' : σ * E / 2 ≤ w a := by
      rw [hwa, hD0]
      have hb : r ≤ boundaryDistance V (h.mark 0) :=
        le_boundary hVcomp (fun _ hz => le_of_not_gt hz)
      have hh := boundaryDistance_le_coveringRadius hVhyp hVcomp (h.mark 0) hrx
      exact (by linarith [hr.1] : σ * E / 2 ≤ r).trans (hb.trans hh)
    have hearly (i : Fin (N + 1)) (hai : a ≤ i) (p : HistoryCriticalPoint f)
        (hp : (i.val : ℕ∞) < cutoffs p) : p.val ∉ D i := by
      intro hmD
      have hi : 1 ≤ i.val := ha.trans (show a.val ≤ i.val from hai)
      have hfar := (hclear.2.2 i hi p).1 hp
      have hpre : p.val ∈ RatdefsSpec.ratIterate f i.val ⁻¹' V :=
        connectedComponentIn_subset _ _ hmD
      have hnear : DiskSpec.sphericalDist (h.mark 0) (RatdefsSpec.ratIterate f i.val p.val) < r := hpre
      have hσE : σ * E ≤ η * historyRadius h 0 := mul_le_mul hση hEρ hE.le hη.le
      rw [sphericalDist_comm] at hnear
      exact hfar.not_gt (hnear.trans (hr.2.trans_le hσE))
    have hreg (i : Fin N) : h.mark i.succ ∉ criticalSet univ f.val := by
      intro hcrit
      have hs := hsep' i.succ (Nat.succ_pos _)
      have hd0 : DiskSpec.sphericalDistToSet (h.mark i.succ) (DegreeDefsSpec.criticalSet univ f.val) = 0 := by
        rw [critical_dist_eq]
        exact Metric.infDist_zero_of_mem hcrit
      rw [hd0] at hs
      have hrho : 0 < historyRadius h i.succ := (hJ i.succ 0 (Fin.zero_le _)).1
      exact (mul_pos hsep hrho).not_ge hs
    have hloss (i : Fin N) :=
      widthLoss f D h.mark hd (fun j => (hDa j).1) (history_step_value h)
        (fun j => (hArrow j).1) i (fun j _ => hreg j)
    have hwpos (i : Fin (N + 1)) : 0 < w i := by
      by_cases hi : i = 0
      · subst i
        have h0N : 0 < N := by have hh := m.isLt; have hl : a.val < m.val := ham; omega
        exact (hloss ⟨0, h0N⟩).1
      · let j := i.pred hi
        rw [← Fin.succ_pred i hi]
        exact (hloss j).2.1
    have hdrop : Real.log 4 ≤ Real.log (w a / w m) := by
      apply Real.log_le_log (by norm_num)
      apply (le_div_iff₀ (hwpos m)).mpr
      have hwmt := (hwle m).trans hm.1.2
      linarith
    obtain ⟨Crit, hCrit, hram⟩ := rat_total_ramification hd f
    have hcard : (Crit.card : ℝ) ≤ B := by
      have hcN : Crit.card ≤ 2 * d - 2 := by
        rw [← hram]
        calc
          Crit.card = ∑ _p ∈ Crit, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun p hp => by
            have hh : 1 < DegreeDefsSpec.localDegree f.val p := ((hCrit p).mp hp).2
            exact Nat.le_sub_of_add_le hh
      have hnat : 2 ≤ 2 * d := by omega
      have hcast : ((2 * d - 2 : ℕ) : ℝ) = B := by
        rw [Nat.cast_sub hnat]
        simp [B]
      exact (Nat.cast_le.mpr hcN).trans_eq hcast
    let v := fun (i : Fin (N + 1)) (p : S) => sphereGreen (D i) (h.mark i) p
    have hsum (i : Fin N) :
        Real.log (w i.castSucc / w i.succ) ≤ K * ∑ p ∈ Crit, v i.succ p ^ 2 := by
      refine (hloss i).2.2.2.trans (mul_le_mul_of_nonneg_left ?_ (hK hd).le)
      have hFin : (criticalSet (D i.succ) f.val).Finite :=
        Crit.finite_toSet.subset (fun p hp => (hCrit p).mpr ⟨mem_univ _, hp.2⟩)
      have he := firstLoss_finsum hFin (fun p => v i.succ p ^ 2)
      change (∑ᶠ p : criticalSet (D i.succ) f.val, v i.succ p ^ 2) ≤ _
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => (hCrit p).mpr ⟨mem_univ _, (hFin.mem_toFinset.mp hp).2⟩)
        (fun p _ _ => sq_nonneg _)
    -- Sum over the common finite set of critical labels, then choose the largest contribution.
    have htotal : Real.log 4 ≤ K * ∑ p ∈ Crit, ∑ i ∈ Finset.Ioc a m, v i p ^ 2 := by
      apply hdrop.trans
      have ht := firstLoss_sum_bound (H := fun i => K * ∑ p ∈ Crit, v i p ^ 2) hwpos ham.le (fun j _ _ => hsum j)
      rw [← Finset.mul_sum, Finset.sum_comm] at ht
      exact ht
    have hCritne : Crit.Nonempty := by
      by_contra! hn
      exact hlog.not_ge (by simpa [hn] using htotal)
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image Crit
      (fun p => ∑ i ∈ Finset.Ioc a m, v i p ^ 2) hCritne
    have hpS : c₀ ≤ ∑ i ∈ Finset.Ioc a m, v i p ^ 2 := by
      apply (div_le_iff₀ (mul_pos (hK hd) (hB hd))).mpr
      have hpnn : 0 ≤ ∑ i ∈ Finset.Ioc a m, v i p ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc
        Real.log 4 ≤ K * ∑ c ∈ Crit, ∑ i ∈ Finset.Ioc a m, v i c ^ 2 := htotal
        _ ≤ K * ((Crit.card : ℝ) * ∑ i ∈ Finset.Ioc a m, v i p ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (hK hd).le
          simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun c hc => hpmax c hc)
        _ ≤ K * (B * ∑ i ∈ Finset.Ioc a m, v i p ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpnn) (hK hd).le
        _ = _ := by ring
    have hposS : 0 < ∑ i ∈ Finset.Ioc a m, v i p ^ 2 :=
      (div_pos hlog (mul_pos (hK hd) (hB hd))).trans_le hpS
    have hpD : ∃ i ∈ Finset.Ioc a m, p ∈ D i := by
      by_contra! hn
      have hz (i) (hi : i ∈ Finset.Ioc a m) : v i p ^ 2 = 0 := by
        change sphereGreen _ _ _ ^ 2 = 0
        rw [sphereGreen_eq_zero fun hmem => hn i hi (connectedComponentIn_subset _ _ hmem.1), zero_pow (by decide)]
      rw [Finset.sum_eq_zero hz] at hposS
      exact (lt_irrefl _ hposS)
    let pLabel : HistoryCriticalPoint f := ⟨p, (hCrit p).mp hp⟩
    obtain ⟨j, hj, hjp⟩ := hpD
    have hlateJ : cutoffs pLabel ≤ (j.val : ℕ∞) :=
      le_of_not_gt (fun he => hearly j (Finset.mem_Ioc.mp hj).1.le pLabel he hjp)
    have hpLate : cutoffs pLabel ≤ (a.val : ℕ∞) := by
      rcases hstatus pLabel with he | hl
      · exact ((he j (Finset.mem_Ioc.mp hj).1.le ((Finset.mem_Ioc.mp hj).2.trans hml.le)).not_ge hlateJ).elim
      · exact hl a le_rfl (ham.le.trans hml.le)
    have hpU : p ∈ U a.val :=
      h.system.1 (show a.val ≤ j.val from (Finset.mem_Ioc.mp hj).1.le) (hsub j hjp)
    have hGF := (uniformlyThick_green h𝒰).1
    obtain ⟨ag, cg, Cg, hag, hcg, hCg, hGF⟩ := hGF
    have hvalsFin : (historyBandGreenValues h cutoffs a l).Finite := by
      let : Finite (HistoryCriticalPoint f) := ((Crit.finite_toSet :
        (↑Crit : Set S).Finite).subset (fun p hp => (hCrit p).mpr hp)).to_subtype
      refine (Set.finite_range (fun z : Fin (N + 1) × HistoryCriticalPoint f =>
        sphereGreen (U a.val) z.2.val (h.mark z.1))).subset ?_
      rintro _ ⟨i, c, _, _, _, rfl⟩
      exact ⟨(i,c), rfl⟩
    have hv (i) (hai : a < i) (him : i ≤ m) :
        0 ≤ v i p ∧ v i p ≤ historyBandGreenHeight h cutoffs a l := by
      have hxi : h.mark i ∈ U a.val := h.system.1 hai.le (h.mem_level i)
      have hGi := (hGF _ (hU (mem_range_self a.val)) _ hxi).1
      have hmono := sphereGreenMonotone (hDF i)
        ((hsub i).trans (h.system.1 hai.le)) (hDa i).1 hGi
      have hLate : cutoffs pLabel ≤ (i.val : ℕ∞) :=
        hpLate.trans (by exact_mod_cast (show a.val ≤ i.val from hai.le))
      have hGmem : sphereGreen (U a.val) p (h.mark i) ∈ historyBandGreenValues h cutoffs a l :=
        ⟨i, pLabel, hai, him.trans hml.le, hLate, rfl⟩
      have hγ : sphereGreen (U a.val) p (h.mark i) ≤ historyBandGreenHeight h cutoffs a l := by
        change _ ≤ HiBandSpec.historyBandGreenHeight h cutoffs a l
        unfold HiBandSpec.historyBandGreenHeight
        dsimp only
        rw [ite_eq_left (show (HiBandSpec.historyBandGreenValues h cutoffs a l).Nonempty from ⟨_, hGmem⟩)]
        exact le_csSup hvalsFin.bddAbove hGmem
      exact ⟨green_nonneg_at hmono.1,
        (hmono.2 p).trans ((sphereGreenSymmetric
          (thick_hyperbolic h𝒰 (hU (mem_range_self a.val))) hxi hpU hGi).2.trans_le hγ)⟩
    have hγpos : 0 < historyBandGreenHeight h cutoffs a l := by
      by_contra! hn
      have hz (i) (hi : i ∈ Finset.Ioc a m) : v i p ^ 2 = 0 := by
        obtain ⟨hlo, hup⟩ := hv i (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hi).2
        rw [le_antisymm (hup.trans hn) hlo, zero_pow (by decide)]
      rw [Finset.sum_eq_zero hz] at hposS
      exact lt_irrefl _ hposS
    exact ⟨m, r, I, hm, hml, by simpa only [mul_div_assoc, div_mul_eq_mul_div, mul_assoc] using hmw,
      hr, hrπ, hregular, hInvσ, hsmall.mono_right
        (sphericalDisk_mono (mul_le_mul_of_nonneg_right (min_le_left ξ κ) hρ.le)),
      hDeq, hwa, hwa', hwle m, hm.1.2, fun i hi _ p => hearly i hi p,
      pLabel, hpLate, hpU, hv, hpS, hγpos⟩
  · refine ⟨β, σ, 1, hβ, ⟨hσ, hσκ.trans_lt hκ.2⟩, one_pos, ?_⟩
    intro A _ _ N U h
    exact (hd h.degree_ge_two).elim

end YeChenII

theorem _root_.«YeChenII».«historyBandFirstLoss» : _root_.«YeChenII».«HiFirstLossSpec».«historyBandFirstLoss_type» :=
  @_root_.«YeChenII».«historyBandFirstLoss_conditional» (@_root_.«YeChenII».«historyBallRegularRadius») (@_root_.«YeChenII».«historyBallAnalyticArrows») (@_root_.«YeChenII».«historyBallPullbacksThick») (@_root_.«YeChenII».«historyPullbackWidthLoss»)
