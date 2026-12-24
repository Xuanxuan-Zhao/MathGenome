import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164FiniteDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CLossDef (B H)
open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.Base Specs.YeChenExp.Geometry
open private energy_height_sq_le energy_radius_antitone from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CEnergy
open private mem_activeIntervalLags from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCount

/-- A final value greater than three quarters stays above one half at the
left endpoint if each single loss and each sum of losses on a terminal
interval above one half have the indicated bounds. -/
private theorem derivative_ge_half_of_small_losses
    (a l : ℕ) (lam e : ℕ → ℝ) (hal : a ≤ l) (hl : 3 / 4 < lam l)
    (hstep : ∀ i, a ≤ i → i < l → lam (i + 1) - lam i ≤ e i)
    (hone : ∀ i, a ≤ i → i < l → e i ≤ 1 / 8)
    (hsum : ∀ t, a ≤ t → t ≤ l →
      (∀ i, t ≤ i → i ≤ l → 1 / 2 ≤ lam i) →
      (∑ i ∈ Finset.Ico t l, e i) ≤ 1 / 8)
    (hmono : ∀ i, a ≤ i → i < l → lam i ≤ lam (i + 1)) :
    1 / 2 ≤ lam a := by
  classical
  let P (i : ℕ) := a ≤ i ∧ i ≤ l ∧ 1 / 2 ≤ lam i
  have hex : ∃ i, P i := ⟨l, hal, le_rfl, by linarith⟩
  let t := Nat.find hex
  have ht : P t := Nat.find_spec hex
  obtain ⟨hat, htl, htval⟩ := ht
  have htail (i : ℕ) (hti : t ≤ i) (hil : i ≤ l) : 1 / 2 ≤ lam i := by
    induction i, hti using Nat.le_induction with
    | base => exact htval
    | succ j htj ih =>
      have hjlt : j < l := hil
      exact (ih hjlt.le).trans (hmono j (hat.trans htj) hjlt)
  have htel (j : ℕ) (htj : t ≤ j) (hjl : j ≤ l) :
      lam j - lam t ≤ ∑ i ∈ Finset.Ico t j, e i := by
    induction j, htj using Nat.le_induction with
    | base => simp
    | succ j htj ih =>
      rw [Finset.sum_Ico_succ_top htj]
      have hjlt : j < l := hjl
      linarith [ih hjlt.le, hstep j (hat.trans htj) hjlt]
  have hstrong : 5 / 8 < lam t := by
    linarith [htel l htl le_rfl, hsum t hat htl htail]
  by_contra! hfail
  have hta : a < t := lt_of_le_of_ne hat (fun h =>
    (not_lt_of_ge (h ▸ hfail).le) (lt_trans (by norm_num) hstrong))
  have hprev : t - 1 + 1 = t := by omega
  have hprevlt : t - 1 < t := by omega
  have haprev : a ≤ t - 1 := by omega
  have hprevval : 1 / 2 ≤ lam (t - 1) := by
    have hstep' := hstep (t - 1) haprev (hprevlt.trans_le htl)
    rw [hprev] at hstep'
    linarith [hone (t - 1) haprev (hprevlt.trans_le htl)]
  exact (Nat.find_min hex hprevlt) ⟨haprev, hprevlt.le.trans htl, hprevval⟩

/-- On the range of a disk hyperbolic derivative, the one-step decrease
is bounded by the corresponding logarithmic loss. -/
private theorem derivative_loss_le_log {s t u : ℝ} (ht : t ≤ 1) (ht₀ : 0 ≤ t)
    (hu : 0 ≤ u) (hs : s = t * B u) :
    s ≤ t ∧ t - s ≤ H u := by
  have hb : 0 < B u ∧ B u ≤ 1 := by
    rcases eq_or_lt_of_le hu with h | h
    · norm_num [Specs.YeChenExp.CLossDef.B, ← h]
    · change 0 < (if u = 0 then 1 else u / Real.sinh u) ∧
        (if u = 0 then 1 else u / Real.sinh u) ≤ 1
      rw [ite_eq_right h.ne']
      have hSinh := Real.sinh_pos_iff.mpr h
      exact ⟨div_pos h hSinh, (div_le_one hSinh).mpr (Real.self_le_sinh_iff.mpr hu)⟩
  obtain ⟨hpos, hle⟩ := hb
  refine ⟨?_, ?_⟩
  · simpa [hs] using mul_le_mul_of_nonneg_left hle ht₀
  calc
    t - s = t * (1 - B u) := by rw [hs]; ring
    _ ≤ 1 - B u := by simpa using mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hle)
    _ ≤ H u := by
      change 1 - B u ≤ -Real.log (B u)
      linarith only [Real.log_le_sub_one_of_pos hpos]

/-- The energy estimate gives a positive threshold for the central
radius at the first lag. The threshold depends on the disk factor. -/
private theorem derivative_ge_half_of_disjoint_disks
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ θ > 0, ∀ (c x : ℂ) (Γ : Set ℂ) (q m a l : ℕ) (rStar : ℝ) (lam : ℕ → ℝ),
      EnergyInterval c Γ x q m a l rStar →
      (∀ i, PuzzlePieceDefined c Γ (m + i) 0) →
      centralRadius c Γ (m + a) / rStar ≤ θ →
      (∀ i, a ≤ i → i ≤ l → lam i ∈ Icc 0 1) →
      3 / 4 < lam l →
      (∀ i, a ≤ i → i < l →
        lam i = lam (i + 1) * B (lagHeight c Γ x q m i).toReal) →
      (∀ i j, a ≤ i → i < j → j ≤ l → 1 / 2 ≤ lam i → 1 / 2 ≤ lam j →
        Disjoint (disk (lagPoint c x q i) (κ * lagRadius c Γ x q m i))
          (disk (lagPoint c x q j) (κ * lagRadius c Γ x q m j))) →
      1 / 2 ≤ lam a := by
  let M : ℝ := ((10 + κ) / κ) ^ 2
  have hM : 1 ≤ M := by
    have hh : 1 ≤ (10 + κ) / κ := (le_div_iff₀ hκ).2 (by linarith)
    dsimp [M]
    nlinarith
  obtain ⟨ε, C, C', hε, hC, _, henergy⟩ := energy_uniform 1 M one_pos hM
  obtain ⟨k, K, _, hK, hquad⟩ := H_quadratic_on 1 zero_le_one
  let p : ℝ := 1 / 400
  have hp : 0 < p := by norm_num [p]
  have hlim : Tendsto (fun θ : ℝ => K * (C * θ ^ p)) (𝓝 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
    simpa [Real.zero_rpow hp.ne'] using (hc.const_mul C |>.const_mul K).tendsto
  have hsmall := hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hθmem : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      θ < ε ∧ θ < 1 ∧ θ < 1 / (8 * K) ∧ K * (C * θ ^ p) < 1 / 8 := by
    exact ((eventually_lt_nhds hε).and ((eventually_lt_nhds zero_lt_one).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (8 * K))).and
        hsmall))).filter_mono nhdsWithin_le_nhds
  have hposEvent : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ :=
    self_mem_nhdsWithin
  obtain ⟨θ, hθpos, hθε, hθone, hθK, hθenergy⟩ := (hposEvent.and hθmem).exists
  refine ⟨θ, hθpos, ?_⟩
  intro c x Γ q m a l rStar lam hinterval hcentral hratio hlam hlast hstep hdisj
  rcases hinterval with ⟨hΓ, hadm, ha, hal, hlq, hrStar, hmarks⟩
  have hR (i : ℕ) (hai : a ≤ i) : centralRadius c Γ (m + i) ≤ centralRadius c Γ (m + a) :=
    energy_radius_antitone hΓ (Nat.add_le_add_left hai m) (hcentral i)
  let u (i : ℕ) := (lagHeight c Γ x q m i).toReal
  have hheight (i : ℕ) (hai : a ≤ i) (hil : i ≤ l) : u i ∈ Icc 0 1 ∧ u i ^ 2 ≤ θ := by
    have hsq : u i ^ 2 ≤ θ :=
      (energy_height_sq_le ⟨hΓ, hadm, ha, hal, hlq, hrStar, hmarks⟩
        (Finset.mem_Icc.mpr ⟨hai, hil⟩) (hcentral i)).trans
        ((div_le_div_of_nonneg_right (hR i hai) hrStar.le).trans hratio)
    have hu : 0 ≤ u i := ENNReal.toReal_nonneg
    exact ⟨⟨hu, by nlinarith⟩, hsq⟩
  have hlocal (i : ℕ) (hai : a ≤ i) (hil : i < l) :
      lam i ≤ lam (i + 1) ∧ lam (i + 1) - lam i ≤ K * u i ^ 2 :=
    let ⟨hn, hb⟩ := hlam (i + 1) (by omega) (by omega)
    let ⟨hm, hd⟩ := derivative_loss_le_log hb hn ENNReal.toReal_nonneg (hstep i hai hil)
    ⟨hm, hd.trans (hquad (u i) (hheight i hai hil.le).1).2⟩
  apply derivative_ge_half_of_small_losses a l lam (fun i => K * u i ^ 2) hal hlast
    (fun i hai hil => (hlocal i hai hil).2) ?_ ?_ (fun i hai hil => (hlocal i hai hil).1)
  · intro i hai hil
    have hb : K * θ < 1 / 8 := by
      have h := (lt_div_iff₀ (show 0 < 8 * K by positivity)).1 hθK
      linarith
    exact (mul_le_mul_of_nonneg_left (hheight i hai hil.le).2 hK.le).trans hb.le
  · intro t hat htl htail
    have hdisjoint : (↑(activeIntervalLags c Γ x q m t l) : Set ℕ).PairwiseDisjoint
        (fun i => disk (lagPoint c x q i) (κ * lagRadius c Γ x q m i)) := by
      intro i hi j hj hij
      obtain ⟨hit, hil⟩ := (mem_activeIntervalLags.mp hi).1
      obtain ⟨hjt, hjl⟩ := (mem_activeIntervalLags.mp hj).1
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj i j (hat.trans hit) h hjl (htail i hit hil) (htail j hjt hjl)
      · exact (hdisj j i (hat.trans hjt) h hil (htail j hjt hjl) (htail i hit hil)).symm
    have hmult := shortIntervalMultiplicityBound_of_disjoint hκ hdisjoint 1
    have hint : EnergyInterval c Γ x q m t l rStar :=
      ⟨hΓ, hadm, ha.trans hat, htl, hlq, hrStar, fun i hi =>
        hmarks i (Finset.mem_Icc.mpr
          ⟨hat.trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)⟩
    have hratiot : centralRadius c Γ (m + t) / rStar ≤ θ :=
      (div_le_div_of_nonneg_right (hR t hat) hrStar.le).trans hratio
    have henergy' := (henergy c Γ x q m t l rStar hint (hcentral t) hmult
      (hratiot.trans hθε.le)).1
    rw [← Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.Ico t l, u i ^ 2 ≤ intervalEnergy c Γ x q m t l :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => let ⟨ht, hl⟩ := Finset.mem_Ico.mp hi; Finset.mem_Icc.mpr ⟨ht, hl.le⟩)
        (fun _ _ _ => sq_nonneg _)
    have hrpow := Real.rpow_le_rpow
      (div_nonneg (norm_nonneg _) hrStar.le) hratiot hp.le
    calc
      _ ≤ K * intervalEnergy c Γ x q m t l := mul_le_mul_of_nonneg_left hsum hK.le
      _ ≤ K * (C * (centralRadius c Γ (m + t) / rStar) ^ p) :=
        mul_le_mul_of_nonneg_left henergy' hK.le
      _ ≤ K * (C * θ ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow hC.le) hK.le
      _ ≤ _ := hθenergy.le

open Function D12Complex
open private lagPiece_mapsTo_iterate f_differentiable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private deriv_eq_of_eqOn_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

/-- Moving the source mark in its chart preserves every puzzle piece. -/
private theorem moved_mark_pieces {c : ℂ} {Γ : Set ℂ} {x x' : ℂ} {q m : ℕ}
    (hadm : PuzzleAdmissible c Γ x q m) (hx' : x' ∈ lagPiece c Γ x q m q) :
    PuzzleAdmissible c Γ x' q m ∧
      ∀ i ≤ q, lagPiece c Γ x' q m i = lagPiece c Γ x q m i := by
  have hmem (i : ℕ) (hi : i ≤ q) : lagPoint c x' q i ∈ lagPiece c Γ x q m i :=
    lagPiece_mapsTo_iterate hadm hi le_rfl hx'
  exact ⟨fun i hi => connectedComponentIn_subset _ _ (hmem i hi),
    fun i hi => (connectedComponentIn_eq (hmem i hi)).symm⟩

/-- A disjointness comparison in the scaled images also holds for the
physical dynamical images. -/
private theorem disjoint_unscaled_images {r : ℝ} {F G : ℂ → ℂ} {D : Set ℂ}
    (hd : Disjoint ((fun w => F w / (r : ℂ)) '' D)
      ((fun w => G w / (r : ℂ)) '' D)) :
    Disjoint (F '' D) (G '' D) := by
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
  exact hd ⟨v, hv, rfl⟩ ⟨w, hw, by simp only [hwv]⟩

open Specs.YeChenExp.Exp (f)
open private isOpen_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private disk_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws

private theorem chart_conformalRadius {V : Set ℂ} {χ φ : ℂ → ℂ} {w : ℂ}
    (hV : IsSimplyConnected V) (hproper : V ≠ univ)
    (hχ : BiholomorphicPair unitDisk V χ φ) (hw : w ∈ unitDisk) :
    conformalRadius V (χ w) = ‖deriv χ w‖ * (1 - ‖w‖ ^ 2) := by
  have hDproper : unitDisk ≠ univ := by
    intro he
    have hone : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
    change (1 : ℂ) ∈ Metric.ball 0 1 at hone
    simp only [Metric.mem_ball, dist_zero_right, norm_one, lt_self_iff_false] at hone
  have hDs := disk_simplyConnected
  have hwV := hχ.2.2.1 hw
  have hDcomp := hDs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hw
  have hVcomp := hV.isPathConnected.isConnected.isPreconnected.connectedComponentIn hwV
  have hi : IsBiholomorphism (connectedComponentIn unitDisk w)
      (connectedComponentIn V (χ w)) χ := by
    rw [hDcomp, hVcomp]
    exact ⟨φ, hχ⟩
  exact (conformalRadius_covariance
    (isRiemannComponent_of_domain isOpen_unitDisk hDs hDproper hw)
    (isRiemannComponent_of_domain hχ.2.1.1 hV hproper hwV) hi).trans
    (congrArg (‖deriv χ w‖ * ·) (conformalRadius_unitDisk hw))

open Specs.YeChenExp.MImages (SourceDiskData)

/-- Express the disk hyperbolic derivative in the physical image coordinate. -/
private theorem source_derivative_radius_ratio
    {c : ℂ} {Γ : Set ℂ} {m : ℕ} {D : SourceDiskData} {n i : ℕ} {z : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hi : i ≤ D.q n)
    (hadm : PuzzleAdmissible c Γ (D.x n) (D.q n) m)
    (hq : IsLagRiemannPair c Γ (D.x n) (D.q n) m (D.q n)
      (D.chart n (D.q n)) (D.invChart n (D.q n)))
    (hiχ : IsLagRiemannPair c Γ (D.x n) (D.q n) m i (D.chart n i) (D.invChart n i))
    (hz : z ∈ unitDisk) :
    let F := (f c)^[D.q n - i] ∘ D.chart n (D.q n)
    let V := lagPiece c Γ (D.x n) (D.q n) m i
    sourceHyperbolicDeriv c D n i z = (1 - ‖z‖ ^ 2) * ‖deriv F z‖ /
      conformalRadius V (F z) := by
  dsimp only
  let ψ := sourceTransition c D n i
  let F := (f c)^[D.q n - i] ∘ D.chart n (D.q n)
  let V := lagPiece c Γ (D.x n) (D.q n) m i
  have hmaps : MapsTo F unitDisk V :=
    (lagPiece_mapsTo_iterate hadm hi le_rfl).comp hq.1.2.2.1
  have he : EqOn (D.chart n i ∘ ψ) F unitDisk :=
    fun w hw => hiχ.1.2.2.2.2.2 (hmaps hw)
  obtain ⟨hhol, hself, _⟩ := sourceTransition_on_disk c Γ m D n i hi hadm hq hiχ
  obtain ⟨_, hsc, hp⟩ := puzzlePiece_domain hΓ (hadm i hi)
  have hR := chart_conformalRadius hsc hp hiχ.1 (hself hz)
  have hRpos := conformalRadius_pos
    (isRiemannComponent_of_domain hiχ.1.2.1.1 hsc hp (hmaps hz))
  have hFeq : D.chart n i (ψ z) = F z := he hz
  change conformalRadius V (D.chart n i (ψ z)) =
    ‖deriv (D.chart n i) (ψ z)‖ * (1 - ‖ψ z‖ ^ 2) at hR
  rw [hFeq] at hR
  have hd := deriv_eq_of_eqOn_open isOpen_unitDisk hz he
  rw [deriv_comp z (hiχ.1.1.2 _ (hself hz)) (hhol.2 _ hz)] at hd
  have hχne : ‖deriv (D.chart n i) (ψ z)‖ ≠ 0 := by
    intro hzero
    linarith [show conformalRadius V (F z) = 0 by rw [hR, hzero, zero_mul]]
  change (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2) =
    (1 - ‖z‖ ^ 2) * ‖deriv F z‖ / conformalRadius V (F z)
  rw [← hd, norm_mul, hR]
  rw [show (1 - ‖z‖ ^ 2) * (‖deriv (D.chart n i) (ψ z)‖ * ‖deriv ψ z‖) =
    ‖deriv (D.chart n i) (ψ z)‖ * ((1 - ‖z‖ ^ 2) * ‖deriv ψ z‖) by ring,
    mul_div_mul_left _ _ hχne]

/-- Apply the one-step factor to the derivative at a displaced source mark. -/
private theorem moved_derivative_step
    {c : ℂ} {Γ : Set ℂ} {m : ℕ} {D : SourceDiskData} {n i : ℕ} {z : ℂ}
    (hΓ : PuzzleBoundary c Γ) (hi : i < D.q n)
    (hadm : PuzzleAdmissible c Γ (D.x n) (D.q n) m)
    (hχ : ∀ j ≤ D.q n, IsLagRiemannPair c Γ (D.x n) (D.q n) m j
      (D.chart n j) (D.invChart n j))
    (hz : z ∈ unitDisk) :
    sourceHyperbolicDeriv c D n i z = sourceHyperbolicDeriv c D n (i + 1) z *
      B (movingLagHeight c Γ (D.x n) (D.q n) m (D.q n) i
        (D.chart n (D.q n)) z).toReal := by
  let V (j : ℕ) := lagPiece c Γ (D.x n) (D.q n) m j
  let F (j : ℕ) := (f c)^[D.q n - j] ∘ D.chart n (D.q n)
  let R (j : ℕ) := conformalRadius (V j) (F j z)
  have his : i + 1 ≤ D.q n := hi
  have hF : F i = f c ∘ F (i + 1) := by
    funext w
    change (f c)^[D.q n - i] _ = f c ((f c)^[D.q n - (i + 1)] _)
    rw [show D.q n - i = D.q n - (i + 1) + 1 by omega, iterate_succ_apply']
  have hmaps : MapsTo (F (i + 1)) unitDisk (V (i + 1)) :=
    (lagPiece_mapsTo_iterate hadm his le_rfl).comp (hχ _ le_rfl).1.2.2.1
  obtain ⟨hdom, hsc, hp⟩ := puzzlePiece_domain hΓ (hadm (i + 1) his)
  have hrpos : 0 < R (i + 1) :=
    conformalRadius_pos (isRiemannComponent_of_domain hdom.2.1 hsc hp (hmaps hz))
  have hdiff : DifferentiableAt ℂ (F (i + 1)) z :=
    ((f_differentiable c).iterate _).differentiableAt.comp z ((hχ _ le_rfl).1.1.2 _ hz)
  have hderiv : ‖deriv (F i) z‖ =
      ‖deriv (f c) (F (i + 1) z)‖ * ‖deriv (F (i + 1)) z‖ := by
    rw [hF, deriv_comp z (f_differentiable c _ ) hdiff, norm_mul]
  have hstep := (movingLagStep_factor hΓ hadm hi le_rfl (hχ _ le_rfl) hz).2
  change ‖deriv (f c) (F (i + 1) z)‖ * R (i + 1) /
    conformalRadius (V i) (f c (F (i + 1) z)) =
      B (movingLagHeight c Γ (D.x n) (D.q n) m (D.q n) i
        (D.chart n (D.q n)) z).toReal at hstep
  rw [← show F i z = f c (F (i + 1) z) from congrFun hF z] at hstep
  rw [source_derivative_radius_ratio hΓ hi.le hadm (hχ _ le_rfl) (hχ i hi.le) hz,
    source_derivative_radius_ratio hΓ his hadm (hχ _ le_rfl) (hχ _ his) hz, ← hstep]
  change (1 - ‖z‖ ^ 2) * ‖deriv (F i) z‖ / R i =
    (1 - ‖z‖ ^ 2) * ‖deriv (F (i + 1)) z‖ / R (i + 1) *
      (‖deriv (f c) (F (i + 1) z)‖ * R (i + 1) / R i)
  rw [hderiv]
  field_simp [hrpos.ne']

private theorem source_derivative_mem_Icc
    {c : ℂ} {Γ : Set ℂ} {m : ℕ} {D : SourceDiskData} {n i : ℕ} {z : ℂ}
    (hi : i ≤ D.q n) (hadm : PuzzleAdmissible c Γ (D.x n) (D.q n) m)
    (hχ : ∀ j ≤ D.q n, IsLagRiemannPair c Γ (D.x n) (D.q n) m j
      (D.chart n j) (D.invChart n j))
    (hz : z ∈ unitDisk) :
    sourceHyperbolicDeriv c D n i z ∈ Icc 0 1 := by
  obtain ⟨hhol, hmaps, _⟩ :=
    sourceTransition_on_disk c Γ m D n i hi hadm (hχ _ le_rfl) (hχ _ hi)
  let ψ := sourceTransition c D n i
  have hpos : 0 < 1 - ‖z‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) (by omega))
  have hp : 0 < 1 - ‖ψ z‖ ^ 2 := sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hmaps hz)) (by omega))
  have hb := D12Complex.SchwarzPick.derivative_le ψ hhol hmaps z hz
  change 0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2) ∧
    (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2) ≤ 1
  rw [mul_div_assoc]
  exact ⟨mul_nonneg hpos.le (div_nonneg (norm_nonneg _) hp.le),
    by simpa only [mul_comm] using (le_div_iff₀ hpos).mp hb⟩

/-- Finite-history conclusion of Appendix F.1, on a displaced mark. -/
theorem source_derivative_ge_half_of_finite_disks :
    Specs.YeChenExp.M164FiniteDerivative.source_derivative_ge_half_of_finite_disks_type := by
  intro κ hκ
  obtain ⟨θ, hθ, hfinite⟩ := derivative_ge_half_of_disjoint_disks κ hκ
  refine ⟨θ, hθ, ?_⟩
  intro c Γ r D n m a l cStar z A hΓ hrec hadm hχ hz hr hcStar ha hal hlq
    hratio hmod hdis hball hlast
  let x' := D.chart n (D.q n) z
  let lam (i : ℕ) := sourceHyperbolicDeriv c D n i z
  let F (i : ℕ) := (f c)^[D.q n - i] ∘ D.chart n (D.q n)
  have hmoved : PuzzleAdmissible c Γ x' (D.q n) m ∧
      ∀ i ≤ D.q n, lagPiece c Γ x' (D.q n) m i = lagPiece c Γ (D.x n) (D.q n) m i :=
    moved_mark_pieces hadm ((hχ _ le_rfl).1.2.2.1 hz)
  obtain ⟨hadm', hpieces⟩ := hmoved
  have hcentral (i : ℕ) : PuzzlePieceDefined c Γ (m + i) 0 :=
    recurs_centralOrbitAvoids hΓ hrec (m + i)
  have hinter : EnergyInterval c Γ x' (D.q n) m a l (cStar * r n) := by
    refine ⟨hΓ, hadm', ha, hal, hlq, mul_pos hcStar hr, fun i hi => ?_⟩
    have hb := hmod i (Finset.mem_Icc.mp hi).2
    change cStar ≤ ‖lagPoint c x' (D.q n) i / (r n : ℂ)‖ at hb
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hb
    exact (le_div_iff₀ hr).mp hb
  apply hfinite c x' Γ (D.q n) m a l (cStar * r n) lam hinter hcentral hratio
    (fun i _ hil => source_derivative_mem_Icc (hil.trans hlq) hadm hχ hz) hlast
  · intro i hai hil
    have hi := hil.trans_le hlq
    have he := moved_derivative_step hΓ hi hadm hχ hz
    unfold movingLagHeight at he
    change lam i = lam (i + 1) * B
      (green (lagPiece c Γ (D.x n) (D.q n) m i) 0 (F i z)).toReal at he
    change lam i = lam (i + 1) * B
      (green (lagPiece c Γ x' (D.q n) m i) 0 (F i z)).toReal
    rw [hpieces i hi.le]
    exact he
  · intro i j hai hij hjl hval_i hval_j
    have hil := hij.le.trans hjl
    have hsub (k : ℕ) (hkl : k ≤ l) (hak : 1 ≤ k) (hv : 1 / 2 ≤ lam k) :
        disk (lagPoint c x' (D.q n) k) (κ * lagRadius c Γ x' (D.q n) m k) ⊆ F k '' A := by
      change disk (F k z) (κ * conformalRadius (lagPiece c Γ x' (D.q n) m k)
        (F k z)) ⊆ F k '' A
      rw [hpieces k (hkl.trans hlq)]
      exact hball k hkl hak hv
    exact (disjoint_unscaled_images (hdis i hil j hjl hij)).mono
      (hsub i hil (ha.trans hai) hval_i) (hsub j hjl (ha.trans (hai.trans hij.le)) hval_j)

end YeChenExp
