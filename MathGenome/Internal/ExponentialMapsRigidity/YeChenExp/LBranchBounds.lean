import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Dynamics.PeriodicPts.Defs

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
noncomputable section

open Filter Function Set Metric Specs.YeChenExp
open scoped ENNReal Topology

namespace YeChenExp

open LBranchBounds

private theorem terminal_neighborhood {c : ℂ} {Γ : Set ℂ} (m : ℕ)
    (hΓ : PuzzleBoundary c Γ) (hc : Exp.Recurs c) :
    ∃ t : ℝ, 0 < t ∧
      ∀ x q, let y := lagPoint c x q 0
        ‖y‖ < t → y ≠ 0 →
        PuzzleAdmissible c Γ x q m ∧ lagPiece c Γ x q m 0 = centralPiece c Γ m ∧
        1 ≤ (lagHeight c Γ x q m 0).toReal := by
  let V := centralPiece c Γ m
  have hd : PuzzlePieceDefined c Γ m 0 := recurs_centralOrbitAvoids hΓ hc m
  have hz : (0 : ℂ) ∈ V := mem_connectedComponentIn hd
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ hd
  have hV : IsRiemannComponent V 0 :=
    isRiemannComponent_of_domain hdom.2.1 hsc hproper hz
  obtain ⟨_, hp, hψ, _⟩ := normalized_riemann_pair hV
  let ψ := (normalizedRiemannPair V 0).1
  let φ := (normalizedRiemannPair V 0).2
  change D12Complex.BiholomorphicPair unitDisk (connectedComponentIn V 0) ψ φ at hp
  have hcomp : connectedComponentIn V 0 = V := hdom.2.2.connectedComponentIn hz
  have hz' : (0 : ℂ) ∈ connectedComponentIn V 0 := by simpa only [hcomp] using hz
  have hφ0 : φ 0 = 0 := by
    calc
      φ 0 = φ (ψ 0) := congrArg φ hψ.symm
      _ = 0 := hp.2.2.2.2.1 (mem_ball_self zero_lt_one)
  have hcont : ContinuousAt φ 0 := (hp.2.1.2 _ hz').continuousAt
  have he : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ V ∧ ‖φ y‖ < Real.exp (-1) := by
    filter_upwards [hdom.2.1.mem_nhds hz,
      hcont.norm.eventually_lt_const (by simpa [hφ0] using Real.exp_pos (-1 : ℝ))] with y hy hφ
    exact ⟨hy, hφ⟩
  obtain ⟨t, ht, htV⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨t, ht, ?_⟩
  intro x q y hy hy₀
  obtain ⟨hyV, hφlt⟩ := htV (by simpa using hy)
  have hyoff : y ∉ puzzleBoundaryAt c Γ m := connectedComponentIn_subset _ _ hyV
  have hadm := (puzzleAdmissible_iff c Γ x q m).2 hyoff
  have heq : lagPiece c Γ x q m 0 = V :=
    (connectedComponentIn_eq hyV).symm
  refine ⟨hadm, heq, ?_⟩
  change 1 ≤ (Geometry.green (lagPiece c Γ x q m 0) 0 y).toReal
  rw [heq]
  change 1 ≤ Specs.YeChenExp.Green.planeGreen V 0 y
  have hyV' : y ∈ connectedComponentIn V 0 := by simpa only [hcomp] using hyV
  rw [planeGreen_eq_riemann hV hp hψ hyV' hy₀]
  have hφne : φ y ≠ 0 := by
    intro hf
    have hinv := hp.2.2.2.2.2 hyV'
    rw [hf] at hinv
    exact hy₀ (hinv.symm.trans hψ)
  have hlog := Real.log_lt_log (norm_pos_iff.mpr hφne) hφlt
  rw [Real.log_exp] at hlog
  linarith

private theorem rescale_univalent {r : ℝ} {a : ℂ} {ρ : ℝ} {h : ℂ → ℂ}
    (hr : (r : ℂ) ≠ 0) (ha : a ≠ 0) (hU : Base.UnivalentOn (disk 0 ρ) h) :
    let T : ℂ → ℂ := fun z => z / a - 1
    MapsTo T (disk a (‖a‖ * ρ)) (disk 0 ρ) ∧
      Base.UnivalentOn (disk a (‖a‖ * ρ)) (fun z => h (T z) / (r : ℂ)) := by
  intro T
  have hT : MapsTo T (disk a (‖a‖ * ρ)) (disk 0 ρ) := by
    intro z hz
    change dist (z / a - 1) 0 < ρ
    rw [← div_self ha, ← sub_div, dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha)]
    simpa [Base.disk, dist_eq_norm, mul_comm] using hz
  refine ⟨hT, ⟨⟨isOpen_ball, ?_⟩, ?_⟩⟩
  · intro z hz
    exact ((hU.1.2 _ (hT hz)).comp z (by dsimp [T]; fun_prop)).div_const _
  · intro z hz z' hz' he
    have ht := hU.2 (hT hz) (hT hz') ((div_left_inj' hr).mp he)
    exact (div_left_inj' ha).mp (sub_left_inj.mp ht)

/-- The quantitative bounds depend on a lower bound for the rescaled terminal
modulus and on a bound for the ratio of terminal to earlier moduli. -/
private theorem bounds_near_zero (scale : M141.singular_orbit_scale_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} (m : ℕ)
    (hreg : MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ)
    {A K : ℝ} (hA : 0 < A) (hK : 1 ≤ K) :
    ∃ t H c₀ C : ℝ, 0 < t ∧ 0 < H ∧ 0 < c₀ ∧ 0 < C ∧
      ∀ x q (r : ℝ), 0 < r → ‖lagPoint c x q 0‖ < t →
        A ≤ ‖rescaledLagPoint c x r q 0‖ →
        (∀ i, 1 ≤ i → i ≤ q → ‖lagPoint c x q 0‖ ≤ K * ‖lagPoint c x q i‖) →
        ∃ ρ h, HasRescaledBranchBounds c Γ x q m r H c₀ C ρ h := by
  obtain ⟨t, ht, hterm⟩ := terminal_neighborhood m hΓ hreg.2
  obtain ⟨_, _, _, _, _, _, _, hheight⟩ := scale c μ Γ hreg hΓ
  obtain ⟨H, hH, hheight⟩ := hheight K hK
  obtain ⟨B, hB, hrad⟩ := lagRadius_le_of_height_le H hH.le
  obtain ⟨δ, _, D, hδ, _, hD, hinv⟩ := relativeInverseDisks H hH.le
  obtain ⟨_, J, _, hJ, hkoebe⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let C := D * B / A
  have hC : 0 < C := div_pos (mul_pos hD hB) hA
  let c₀ := min (A * δ / 2) (1 / (2 * (J * C)))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨t, H, c₀, C, ht, hH, hc₀, hC, ?_⟩
  intro x q r hr hsmall hbound hratio
  let y := lagPoint c x q
  let a := rescaledLagPoint c x r q 0
  let W := relativeWidth c Γ x q m
  have hrℂ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ha : a ≠ 0 := norm_pos_iff.mp (hA.trans_le hbound)
  have hy₀ : y 0 ≠ 0 := by
    intro hy
    exact ha (by simp [a, LMarkedBranches.rescaledLagPoint, ← show y 0 = lagPoint c x q 0 from rfl, hy])
  obtain ⟨hadm, hpiece, hlarge⟩ := hterm x q hsmall hy₀
  have hypos (i : ℕ) (hi : 1 ≤ i) (hq : i ≤ q) : y i ≠ 0 := by
    intro hy
    have h := hratio i hi hq
    change ‖y 0‖ ≤ K * ‖y i‖ at h
    rw [hy, norm_zero, mul_zero] at h
    exact (norm_pos_iff.mpr hy₀).not_ge h
  have hHlag i (hi : 1 ≤ i) (hq : i ≤ q) :
      lagHeight c Γ x q m i ≤ ENNReal.ofReal H := by
    have helig : x ≠ 0 ∨ i < q := by
      by_cases he : i = q
      · left
        simpa [y, he, CPuzzleDef.lagPoint] using hypos i hi hq
      · exact Or.inr (lt_of_le_of_ne hq he)
    exact (hheight x q m i hadm hi hq helig (hratio i hi hq)).2
  by_cases hq : q = 0
  · refine ⟨fun _ => 1, fun _ => relativeTerminal (y 0), ⟨hadm, hy₀, rfl, ?_⟩,
      rescaledHistoryBranch_zero r a _, ?_⟩ <;> omega
  obtain ⟨h, g, hcoh, _, _, hbranches⟩ :=
    hinv hΓ hadm q le_rfl (Nat.one_le_iff_ne_zero.mpr hq) hpiece hlarge
      (fun j hj => hHlag j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le)
  let ρ : ℕ → ℝ := fun i => if i = 0 then δ else δ * min 1 (W i)
  have hh : IsRelativeBranchHistory c Γ x q m ρ h :=
    ⟨hadm, hy₀, hcoh.1, fun i hi hq => (hbranches i hi hq).1⟩
  let γ := rescaledHistoryBranch r a h
  refine ⟨ρ, h, hh, rescaledHistoryBranch_zero r a h, ?_⟩
  intro i hi hiq
  have hi₀ : i ≠ 0 := by omega
  obtain ⟨hρ, _, huni, hmap, _⟩ := (hbranches i hi hiq).1
  have hρ' : ρ i = δ * min 1 (W i) := ite_eq_right hi₀
  change 0 < ρ i at hρ
  have hmin : 0 < min 1 (W i) := pos_of_mul_pos_right (hρ' ▸ hρ) hδ.le
  have hW : 0 < W i := hmin.trans_le (min_le_right _ _)
  let R := c₀ * min 1 (W i)
  let Rlarge := ‖a‖ * ρ i
  have hR : 0 < R := mul_pos hc₀ hmin
  have hRl : 0 < Rlarge := mul_pos (norm_pos_iff.mpr ha) hρ
  have hRle : R ≤ Rlarge / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (A * δ / 2) (1 / (2 * (J * C)))) hmin.le
    have h2 := mul_le_mul_of_nonneg_right hbound (mul_nonneg hδ.le hmin.le)
    dsimp [R, Rlarge]
    rw [hρ']
    dsimp [c₀]
    linarith only [h1, h2]
  have hsub : disk a R ⊆ disk a Rlarge := ball_subset_ball (by linarith)
  have hγeq (z : ℂ) : γ i z = h i (z / a - 1) / (r : ℂ) :=
    ite_eq_right hi₀
  obtain ⟨hT, hγ⟩ := rescale_univalent hrℂ ha (show Base.UnivalentOn (disk 0 (ρ i)) (h i) from huni)
  have hγuni : Base.UnivalentOn (disk a Rlarge) (γ i) := by
    rw [funext hγeq]
    exact hγ
  have hmark : γ i a = rescaledLagPoint c x r q i :=
    rescaledHistoryBranch_mark c Γ x q m ρ h r i hr.ne' hh hiq
  have hder : ‖deriv (γ i) a‖ ≤ C * (‖γ i a‖ / W i) := by
    have hcoord : a / a - 1 = 0 := by rw [div_self ha, sub_self]
    have htder := ((hasDerivAt_id a).div_const a).sub_const 1
    have hhder := (huni.1.2 0 (mem_ball_self hρ)).hasDerivAt
    have hhder' : HasDerivAt (h i) (deriv (h i) 0) (a / a - 1) := by
      simpa only [hcoord] using hhder
    have hchain := ((hhder'.comp a htder).div_const (r : ℂ)).deriv
    have hder_eq : deriv (γ i) a = (deriv (h i) 0 * (1 / a)) / (r : ℂ) := by
      rw [funext hγeq]
      exact hchain
    rw [hder_eq, norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, hmark]
    change ‖deriv (h i) 0‖ * (1 / ‖a‖) / r ≤ C * (‖y i / (r : ℂ)‖ / W i)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hhd := (hbranches i hi hiq).2.2.2.1
    have hradius := hrad hΓ hadm hiq (hHlag i hi hiq)
    have htmp : ‖deriv (h i) 0‖ ≤ D * (B * ‖y i‖ / W i) :=
      hhd.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hradius hW.le) hD.le)
    have hrecip := one_div_le_one_div_of_le hA hbound
    calc
      _ ≤ (D * (B * ‖y i‖ / W i)) * (1 / A) / r :=
        div_le_div_of_nonneg_right
          (mul_le_mul htmp hrecip (by positivity) (by positivity)) hr.le
      _ = _ := by dsimp [C]; ring
  refine ⟨hHlag i hi hiq, hR, le_trans hRle (by linarith), ⟨⟨isOpen_ball,
    fun z hz => hγuni.1.2 z (hsub hz)⟩, hγuni.2.mono hsub⟩, hmark,
    (rescaledHistoryBranch_inverse c Γ x q m ρ h (fun _ => r) 0 i hr.ne' hh hiq).mono hsub,
    ?_, hder, ?_⟩
  · intro z hz
    change (r : ℂ) * γ i z ∈ lagPiece c Γ x q m i
    rw [hγeq, mul_div_cancel₀ _ hrℂ]
    exact hmap (hT (hsub hz))
  · intro z hz
    change z ∈ disk a R at hz
    have hγne : γ i a ≠ 0 := by
      rw [hmark]
      exact div_ne_zero (hypos i hi hiq) hrℂ
    have hvar : ‖γ i z - γ i a‖ ≤ ‖γ i a‖ / 2 := by
      by_cases he : z = a
      · rw [he, sub_self, norm_zero]
        positivity
      have hz' : z ∈ closedBall a (1 / 2 * Rlarge) := by
        rw [mem_closedBall, one_div_mul_eq_div]
        exact (mem_ball.mp hz).le.trans hRle
      have ha' : a ∈ closedBall a (1 / 2 * Rlarge) := mem_closedBall_self (by positivity)
      have hq := (hkoebe (γ i) a Rlarge hRl hγuni a ha' z hz').2 (Ne.symm he)
      rw [norm_div] at hq
      have hdpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hdist : ‖z - a‖ ≤ R := by simpa [Base.disk, dist_eq_norm] using (mem_ball.mp hz).le
      have hc : J * C * c₀ ≤ 1 / 2 := by
        calc
          _ ≤ J * C * (1 / (2 * (J * C))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = _ := by field_simp
      calc
        _ ≤ J * ‖deriv (γ i) a‖ * ‖z - a‖ := (div_le_iff₀ hdpos).mp hq.2
        _ ≤ J * (C * (‖γ i a‖ / W i)) * R :=
          mul_le_mul (mul_le_mul_of_nonneg_left hder hJ.le) hdist (norm_nonneg _) (by positivity)
        _ ≤ ‖γ i a‖ / 2 := by
          have hm : min 1 (W i) / W i ≤ 1 := (div_le_one hW).mpr (min_le_right _ _)
          calc
            _ = (J * C * c₀) * (min 1 (W i) / W i) * ‖γ i a‖ := by dsimp [R]; ring
            _ ≤ (1 / 2) * 1 * ‖γ i a‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hc hm (by positivity) (by norm_num)) (norm_nonneg _)
            _ = _ := by ring
    refine ⟨hvar, ?_⟩
    intro hzero
    change γ i z = 0 at hzero
    rw [hzero, zero_sub, norm_neg] at hvar
    linarith [norm_pos_iff.mpr hγne]

private theorem lagNorm_eq_scale_mul {c x : ℂ} {r : ℝ} {q i : ℕ} (hr : 0 < r) :
    ‖lagPoint c x q i‖ = r * ‖rescaledLagPoint c x r q i‖ := by
  change ‖lagPoint c x q i‖ = r * ‖lagPoint c x q i / (r : ℂ)‖
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_comm r, div_mul_cancel₀ _ hr.ne']

theorem rescaledBranchBounds_conditional (scale : M141.singular_orbit_scale_type) :
    rescaledBranchBounds_type := by
  intro ι L c μ Γ m w d hreg hΓ hw hd
  let A : ℝ := ‖w‖ / 2
  let B : ℝ := ‖w‖ + 1
  let K := max 1 (B / d)
  have hA : 0 < A := div_pos (norm_pos_iff.mpr hw) (by norm_num)
  obtain ⟨t, H, c₀, C, ht, hH, hc₀, hC, hlocal⟩ :=
    bounds_near_zero scale m hreg hΓ hA (le_max_left 1 (B / d))
  refine ⟨H, c₀, C, hH, hc₀, hC, ?_⟩
  intro r x q hr hr₀ ha hprev
  let a : ι → ℂ := fun n => rescaledLagPoint c (x n) (r n) (q n) 0
  have hlt : ∀ᶠ n in L, ‖a n‖ < B :=
    ha.norm.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  have hlow : ∀ᶠ n in L, A ≤ ‖a n‖ :=
    ha.norm.eventually_const_le (by dsimp [A]; linarith [norm_pos_iff.mpr hw])
  have hsmall : ∀ᶠ n in L, r n * ‖a n‖ < t := by
    exact (hr₀.mul ha.norm).eventually_lt_const (by simpa using ht)
  filter_upwards [hr, hprev, hlt, hlow, hsmall] with n hn hprevn hl hnlow hs
  apply hlocal (x n) (q n) (r n) hn
  · rw [lagNorm_eq_scale_mul hn]
    exact hs
  · exact hnlow
  · intro i hi hiq
    have hKd : B ≤ K * d := (div_le_iff₀ hd).mp (le_max_right 1 (B / d))
    rw [lagNorm_eq_scale_mul hn]
    calc
      _ ≤ r n * B := mul_le_mul_of_nonneg_left hl.le hn.le
      _ ≤ K * (d * r n) := by
        rw [← mul_assoc, mul_comm _ (r n)]
        exact mul_le_mul_of_nonneg_left hKd hn.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprevn i hi hiq)
        (zero_le_one.trans (le_max_left _ _))

private theorem orbit_points_ne_of_accumulates {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0)
    (hacc : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(Exp.f c)^[k] x‖ < ε)
    {k l : ℕ} (hkl : k < l) :
    (Exp.f c)^[k] x ≠ (Exp.f c)^[l] x := by
  intro he
  let p := l - k
  let y := (Exp.f c)^[k] x
  have hp : 0 < p := Nat.sub_pos_of_lt hkl
  have hperiod : Function.IsPeriodicPt (Exp.f c) p y := by
    change (Exp.f c)^[p] ((Exp.f c)^[k] x) = _
    rw [← iterate_add_apply, Nat.sub_add_cancel hkl.le]
    exact he.symm
  let orbit := Set.range (fun j : Fin p => (Exp.f c)^[j.val] y)
  have horbit (n : ℕ) (hn : k ≤ n) : (Exp.f c)^[n] x ∈ orbit := by
    refine ⟨⟨(n - k) % p, Nat.mod_lt _ hp⟩, ?_⟩
    change (Exp.f c)^[(n - k) % p] y = _
    rw [hperiod.iterate_mod_apply, show y = (Exp.f c)^[k] x from rfl,
      ← iterate_add_apply, Nat.sub_add_cancel hn]
  have hzero : (0 : ℂ) ∉ orbit := by
    rintro ⟨j, hj⟩
    change (Exp.f c)^[j.val] ((Exp.f c)^[k] x) = 0 at hj
    rw [← iterate_add_apply] at hj
    generalize j.val + k = n at hj
    cases n with
    | zero => exact hx hj
    | succ n =>
      rw [iterate_succ_apply'] at hj
      exact mul_ne_zero hc (Complex.exp_ne_zero _) hj
  have hopen : IsOpen orbitᶜ := (Set.finite_range _).isClosed.isOpen_compl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨n, hn, hsmall⟩ := hacc ε hε k
  exact (hsub (by simpa using hsmall)) (horbit n hn)

theorem markedRescaledBranchBounds_conditional (scale : M141.singular_orbit_scale_type) :
    markedRescaledBranchBounds_type := by
  intro c μ Γ E m U r α ν w hreg hΓ hE hr hα
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  let A := α * Real.exp (-1)
  have hA : 0 < A := mul_pos hαpos (Real.exp_pos _)
  obtain ⟨t, H, c₀, C, ht, hH, hc₀, hC, hlocal⟩ :=
    bounds_near_zero scale m hreg hΓ hA (le_refl (1 : ℝ))
  obtain ⟨δ, hδ, hrecords⟩ := firstEntryRecordBounds hΓ.1 hE hα 1 zero_lt_one
  refine ⟨H, c₀, C, hH, hc₀, hC, ?_⟩
  intro x hx
  have htsmall : ∀ᶠ n in Limits.freeFilter U, α * r n < t :=
    (tendsto_const_nhds.mul hr.2).eventually_lt_const (by simpa using ht)
  filter_upwards [hr.2.eventually_lt_const hδ, htsmall] with n hn htn
  let q := LEntries.orbitFirstEntryTime c r α n (x n)
  let a := LEntries.rescaledFirstEntry c r α n (x n)
  have hmark : rescaledLagPoint c (x n) (r n) q 0 = a :=
    rescaledLagPoint_firstEntry c r α n (x n)
  obtain ⟨_, hhit, _⟩ := firstEntryTime hE hr hα n (x n) (hx.2.1 n)
  obtain ⟨hprev, hlow, _⟩ := hrecords n (hr.1 n) hn (x n) (hx.2.1 n)
  have hsmall : ‖lagPoint c (x n) q 0‖ < t := by
    simpa only [CPuzzleDef.lagPoint, Nat.sub_zero] using hhit.trans_lt htn
  obtain ⟨ρ, h, hb⟩ := hlocal (x n) q (r n) (hr.1 n) hsmall (hmark.symm ▸ hlow)
    (by
      intro i hi hiq
      rw [one_mul]
      have h := hprev (q - i) (by omega)
      simpa only [CPuzzleDef.lagPoint, Nat.sub_zero] using hhit.trans h.le)
  refine ⟨ρ, h, hb, ?_⟩
  intro j hj hjq
  have hγ := rescaledHistoryBranch_mark c Γ (x n) q m ρ h (r n) j (hr.1 n).ne' hb.1 hjq
  rw [hmark] at hγ
  change 0 < ‖rescaledHistoryBranch (r n) a h j a - a‖
  rw [hγ, ← hmark]
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  have hxn : x n ≠ 0 := fun he =>
    hE.2.2.2.1 (he ▸ subset_closure (hx.2.1 n))
  have hacc := (hE.2.2.2.2.1 (x n) (hx.2.1 n)).2.2.2
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')).ne.mpr
    (orbit_points_ne_of_accumulates hΓ.1 hxn hacc (show q - j < q - 0 by omega))

end YeChenExp

theorem _root_.«YeChenExp».«markedRescaledBranchBounds» : _root_.«Specs».«YeChenExp».«LBranchBounds».«markedRescaledBranchBounds_type» :=
  @_root_.«YeChenExp».«markedRescaledBranchBounds_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)
theorem _root_.«YeChenExp».«rescaledBranchBounds» : _root_.«Specs».«YeChenExp».«LBranchBounds».«rescaledBranchBounds_type» :=
  @_root_.«YeChenExp».«rescaledBranchBounds_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)
