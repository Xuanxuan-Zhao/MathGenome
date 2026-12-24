import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Filter Function
open GermSpec (Holomorphic derivativeNorm)
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "disk" => DiskSpec.disk
local notation "unitDisk" => DiskSpec.unitDisk
local notation "planeSphericalDeriv" => DiskSpec.planeSphericalDeriv
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "hyperbolicDistance" => CoverdefsSpec.hyperbolicDistance
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "historyRadius" => HistorySpec.historyRadius
local notation "historyWidth" => HistorySpec.historyWidth
local notation "historyInverseScale" => HistorySpec.historyInverseScale
open HiShiftSpec hiding shiftedHistoryMark shiftedHistoryWidth
open scoped Topology ENNReal

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_lip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private pointed_exists cover_mapsTo density_eq derivativeNorm_nonneg holContinuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private diskDistance_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private thick_hyperbolic radius_positive history_step_value
  history_preimage iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios
open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram

private abbrev shiftMetric : MetricSpace S := sphericalSpace
attribute [local instance] shiftMetric

private theorem shift_dist (x y : S) : dist x y = sphericalDist x y :=
  sphericalSpace_dist x y

private theorem sphere_triangle (x y z : S) :
    sphericalDist x z ≤ sphericalDist x y + sphericalDist y z := by
  simpa only [shift_dist] using (dist_triangle x y z)

private theorem sphere_dist_comm (x y : S) : sphericalDist x y = sphericalDist y x := by
  simpa only [shift_dist] using (dist_comm x y)

theorem coveringRadius_ratioNear : coveringRadius_ratioNear_type := by
  intro F hF ε hε
  obtain ⟨r, hr, hr1, huniv⟩ := thick_coverUnivalent hF
  obtain ⟨σ, hσ, htrip⟩ := hF.1
  obtain ⟨κ, C, hκ, hC, hball⟩ := thick_smallBall hF
  have hclosed : Metric.closedBall (0 : ℂ) (r / 2) ⊆ disk 0 r := by
    intro z hz
    exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
  obtain ⟨_, hder⟩ := sphericalDistortionDerivatives 0 0 r (r / 2) σ hr
    (by positivity) hσ hclosed
  obtain ⟨δ, hδ, hder⟩ := hder (ε / 2) (by positivity)
  let a := min (r / 2) (min δ (ε / 2))
  have ha : 0 < a := lt_min (by positivity) (lt_min hδ (by positivity))
  have har : a ≤ r / 2 := min_le_left _ _
  have haδ : a ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha1 : a < 1 := by linarith
  have hL : 0 < Real.artanh a := by
    rw [← Real.artanh_zero]
    exact Real.artanh_lt_artanh (by norm_num) ha1 ha
  let t := min κ (Real.artanh a / C)
  have ht : 0 < t := lt_min hκ (div_pos hL hC)
  have htC : C * t ≤ Real.artanh a := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨t, ht, ?_⟩
  intro U hU x hx y hxy
  obtain ⟨p, hp⟩ := pointed_exists (M := .sphere) (thick_hyperbolic hF hU) hx
  obtain ⟨a₀, ha₀, b₀, hb₀, _, _, hab, _, _⟩ := htrip U hU
  have hpU : MapsTo p unitDisk U := (cover_mapsTo hp.2.1).mono_right
    (connectedComponentIn_subset U x)
  have hpF : p ∈ GeomDistortionSpec.family (disk 0 r) σ := by
    refine ⟨huniv U hU x p hp, a₀, b₀, ?_, ?_, hab⟩
    all_goals
      rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < r := by simpa [DiskSpec.disk, Metric.mem_ball] using hz
      have hzD : z ∈ unitDisk := by
        simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz'.trans hr1
      first | exact ha₀ (hpU hzD) | exact hb₀ (hpU hzD)
  obtain ⟨hsub, hmetric⟩ := hball U hU x hx t ht (min_le_left _ _)
  have hp0 := pointedDiskCover_radius hp
  have hR : 0 < coveringRadius U x := hp0.2
  have hxB : x ∈ sphericalDisk x (t * coveringRadius U x) := by
    change sphericalDist x x < _
    rw [← shift_dist, dist_self]
    exact mul_pos ht hR
  have hyB : y ∈ sphericalDisk x (t * coveringRadius U x) := hxy
  have hy := hsub hyB
  have hd := hmetric x hxB y hyB
  obtain ⟨⟨⟨z, hz, rfl, hzdist⟩, _⟩, _⟩ := distance_lift hp 0
    (Metric.mem_ball_self zero_lt_one) y hy
  rw [hp.2.2] at hzdist
  have hnorm : ‖z‖ < a := by
    have hle : (hyperbolicDistance U x (p z)).toReal ≤ C * t :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le ht.le) hd
    change (hyperbolicDistance U x (p z)).toReal = _ at hzdist
    rw [hzdist, diskDistance_zero] at hle
    have hz1 : ‖z‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
    by_contra! h
    have := Real.artanh_le_artanh (by linarith : -1 < a) hz1 h
    linarith
  have hzclosed : z ∈ Metric.closedBall (0 : ℂ) (r / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm.le.trans har
  have h0closed : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (r / 2) :=
    Metric.mem_closedBall_self (by positivity)
  have hratio := hder p hpF z hzclosed 0 h0closed (by
    rw [dist_zero_right]; exact hnorm.trans_le haδ)
  have hgap : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z, mul_pos (show 0 < 1 - ‖z‖ by linarith) (show 0 < 1 + ‖z‖ by positivity)]
  have hform := coveringRadius_liftedDensity hp z hz
  rw [density_eq] at hform
  change 2 / coveringRadius U (p z) * planeSphericalDeriv p z = _ at hform
  have hyU := hpU hz
  have hRy := radius_positive (thick_hyperbolic hF hU) hyU
  have heq : coveringRadius U (p z) = (1 - ‖z‖ ^ 2) * planeSphericalDeriv p z := by
    field_simp [hRy.ne', hgap.ne'] at hform
    linarith
  refine ⟨hyU, ?_⟩
  have h0 : coveringRadius U x = planeSphericalDeriv p 0 := hp0.1
  rw [heq, h0, mul_div_assoc]
  have herr : (1 - ‖z‖ ^ 2) * (planeSphericalDeriv p z / planeSphericalDeriv p 0) - 1 =
      (1 - ‖z‖ ^ 2) * (planeSphericalDeriv p z / planeSphericalDeriv p 0 - 1) + (-‖z‖ ^ 2) := by ring
  rw [herr]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos hgap, abs_neg (‖z‖ ^ 2), abs_of_nonneg (sq_nonneg ‖z‖)]
  have hfirst := mul_le_mul_of_nonneg_right (show 1 - ‖z‖ ^ 2 ≤ 1 by nlinarith)
    (abs_nonneg (planeSphericalDeriv p z / planeSphericalDeriv p 0 - 1))
  have hsecond : ‖z‖ ^ 2 ≤ ‖z‖ := by
    nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1 - ‖z‖ by linarith)]
  linarith [hnorm.trans_le haε]

theorem coveringRadius_ratio_tendsto : coveringRadius_ratio_tendsto_type := by
  intro ι l F hF U x y hmem hdist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := coveringRadius_ratioNear hF ε hε
  filter_upwards [hmem, hdist.eventually (Iio_mem_nhds hδ)] with n hn hd
  have hR := radius_positive (thick_hyperbolic hF hn.1) hn.2
  rw [Real.dist_eq]
  exact (h (U n) hn.1 (x n) hn.2 (y n) ((div_lt_iff₀ hR).mp hd)).2

abbrev shiftedHistoryMark : HiShiftSpec.shiftedHistoryMark_type := @HiShiftSpec.shiftedHistoryMark
abbrev shiftedHistoryWidth : HiShiftSpec.shiftedHistoryWidth_type := @HiShiftSpec.shiftedHistoryWidth

private theorem julia_of_image_mem {d : ℕ} (f : Rat d) {x : S}
    (hx : f.val x ∈ DynSpec.juliaSet f) : x ∈ DynSpec.juliaSet f := by
  classical
  intro hfat
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hfat
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV.1 x hxV
  let B := Metric.ball x (r / 2)
  let K := Metric.closedBall x (r / 2)
  let W := f.val '' B
  have hKV : K ⊆ V := by
    intro z hz
    exact hball ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr))
  have hW : NormalSpec.NormalOn W (DynSpec.iterateFamily f) := by
    refine ⟨Germs.open_image (M := .sphere) (N := .sphere) (rat_holomorphic f)
      (rat_componentwiseNonconstant f) Metric.isOpen_ball (subset_univ _), ?_⟩
    intro g hg
    let a := fun n => g n ∘ f.val
    have ha : ∀ n, a n ∈ DynSpec.iterateFamily f := by
      intro n
      obtain ⟨k, hk⟩ := hg n
      refine ⟨k + 1, ?_⟩
      change ratIterate f k = g n at hk
      change ratIterate f (k + 1) = g n ∘ f.val
      rw [← hk]
      rfl
    obtain ⟨b, G, hb, _, hconv⟩ := hV.2 a ha
    let inv := invFunOn f.val B
    let L := G ∘ inv
    have hL : TendstoUniformlyOn (g ∘ b) L atTop W := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [hconv.2 K Metric.isClosed_closedBall.isCompact hKV ε hε] with n hn z hz
      have hpre : ∃ w ∈ B, f.val w = z := hz
      have hInv : inv z ∈ K := Metric.ball_subset_closedBall (invFunOn_mem hpre)
      have he : f.val (inv z) = z := invFunOn_eq hpre
      have hpoint := hn (inv z) hInv
      change sphericalDist (g (b n) (f.val (inv z))) (L z) < ε at hpoint
      rw [he, ← shift_dist, dist_comm] at hpoint
      exact hpoint
    have hgcon (n : ℕ) : Continuous (g n) := by
      obtain ⟨k, hk⟩ := hg n
      change ratIterate f k = g n at hk
      rw [← hk]
      exact continuousOn_univ.mp (holContinuous (iterate_holomorphic f k))
    refine ⟨b, L, hb, hL.continuousOn ((Eventually.of_forall (fun n => (hgcon (b n)).continuousOn)).frequently),
      fun A _ hAW => Eventually.of_forall (fun _ => hAW), ?_⟩
    intro A _ hAW ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hL ε hε] with n hn z hz
    rw [sphere_dist_comm]
    exact shift_dist _ _ ▸ hn z (hAW hz)
  exact hx (Set.mem_sUnion.mpr ⟨W, hW, mem_image_of_mem _ (Metric.mem_ball_self (half_pos hr))⟩)

private theorem history_mark_mem_julia {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (i : Fin (N + 1)) : h.mark i ∈ DynSpec.juliaSet f := by
  refine Fin.induction h.terminal_mem_julia (fun j hj => julia_of_image_mem f ?_) i
  rwa [history_step_value h j]

theorem shiftedHistory_exists : shiftedHistory_exists_type := by
  intro d N f U h u hu
  let hx : BackwardHistory f U (N - u) := {
    degree_ge_two := h.degree_ge_two
    system := h.system
    mark := shiftedHistoryMark h u hu
    mem_level := by
      intro i
      let j : Fin (N + 1) := ⟨i.val + u, by have := i.isLt; omega⟩
      exact h.system.1 (show i.val ≤ j.val from Nat.le_add_right _ _) (h.mem_level j)
    terminal_mem_julia := by
      change h.mark ⟨(0 : Fin (N - u + 1)).val + u, _⟩ ∈ DynSpec.juliaSet f
      simpa only [Fin.val_zero, Nat.zero_add] using history_mark_mem_julia h ⟨u, by omega⟩
    step := by
      intro i
      let j : Fin N := ⟨i.val + u, by have := i.isLt; omega⟩
      have he : (⟨i.succ.val + u, by have := i.succ.isLt; omega⟩ : Fin (N + 1)) =
          j.succ := by apply Fin.ext; simp [j]; omega
      change ratIterate f 1 (h.mark ⟨i.succ.val + u, _⟩) = h.mark j.castSucc
      rw [he]
      exact h.step j }
  exact ⟨hx, rfl⟩

private theorem history_iterate_segment {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (u i : ℕ) (hi : i + u ≤ N) :
    ratIterate f i (h.mark ⟨i + u, by omega⟩) = h.mark ⟨u, by omega⟩ := by
  induction i with
  | zero =>
    change h.mark ⟨0 + u, _⟩ = h.mark ⟨u, _⟩
    congr 1
    exact Fin.ext (Nat.zero_add u)
  | succ i ih =>
    let j : Fin N := ⟨i + u, by omega⟩
    have he : (⟨i + 1 + u, by omega⟩ : Fin (N + 1)) = j.succ := by
      apply Fin.ext
      simp [j]
      omega
    change f.val^[i + 1] (h.mark ⟨i + 1 + u, _⟩) = _
    rw [he, Function.iterate_succ_apply, history_step_value h j]
    exact ih (by omega)

private theorem shiftedWidth_expression {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (u : ℕ) (hu : u ≤ N) (i : Fin (N - u + 1)) :
    shiftedHistoryWidth h u hu i =
      (coveringRadius (U i.val) (shiftedHistoryMark h u hu i) *
        sphereSphericalDeriv (ratIterate f i.val) (shiftedHistoryMark h u hu i)) *
        sphereSphericalDeriv (ratIterate f u) (h.mark ⟨u, by omega⟩) := by
  let j : Fin (N + 1) := ⟨i.val + u, by have := i.isLt; omega⟩
  have hR := radius_positive (thick_hyperbolic h.system.2.2 (mem_range_self j.val)) (h.mem_level j)
  have hchain := Germs.derivative_norm_comp (iterate_holomorphic f i.val)
    (iterate_holomorphic f u) (mapsTo_univ _ _) (mem_univ (h.mark j))
  have he : ratIterate f u ∘ ratIterate f i.val = ratIterate f j.val := by
    change f.val^[u] ∘ f.val^[i.val] = f.val^[i.val + u]
    rw [Nat.add_comm i.val u, Function.iterate_add]
  -- The two iterate lengths use the same original marked point.
  rw [he] at hchain
  change sphereSphericalDeriv (ratIterate f j.val) (h.mark j) =
    sphereSphericalDeriv (ratIterate f u) (ratIterate f i.val (h.mark j)) *
      sphereSphericalDeriv (ratIterate f i.val) (h.mark j) at hchain
  rw [history_iterate_segment h u i.val (by have := i.isLt; omega)] at hchain
  change coveringRadius (U i.val) (h.mark j) / coveringRadius (U j.val) (h.mark j) *
      (coveringRadius (U j.val) (h.mark j) * sphereSphericalDeriv (ratIterate f j.val) (h.mark j)) = _
  have hj : shiftedHistoryMark h u hu i = h.mark j := rfl
  rw [hchain, hj]
  field_simp [hR.ne']

theorem shiftedHistoryWidth_eq : shiftedHistoryWidth_eq_type := by
  intro d N f U h u hu h' hm
  dsimp only
  intro hw i
  let j : Fin (N + 1) := ⟨u, by omega⟩
  have hR := radius_positive (thick_hyperbolic h.system.2.2 (mem_range_self u)) (h.mem_level j)
  let D := sphereSphericalDeriv (ratIterate f u) (h.mark j)
  change historyWidth h j ≠ 0 at hw
  change shiftedHistoryWidth h u hu i = historyWidth h' i / historyInverseScale h j ∧
    historyWidth h' i = historyInverseScale h j * shiftedHistoryWidth h u hu i
  have hw' : historyWidth h j = historyRadius h j * D := rfl
  have hD : D ≠ 0 := by
    intro hzero
    exact hw (by rw [hw', hzero, mul_zero])
  have hscale : historyInverseScale h j = 1 / D := by
    change historyRadius h j / historyWidth h j = _
    rw [hw']
    have hR' : historyRadius h j ≠ 0 := hR.ne'
    field_simp [hR', hD]
  have hi : shiftedHistoryWidth h u hu i = historyWidth h' i * D := by
    rw [shiftedWidth_expression]
    change _ = (coveringRadius (U i.val) (h'.mark i) *
      sphereSphericalDeriv (ratIterate f i.val) (h'.mark i)) * D
    rw [hm]
  rw [hscale, hi]
  constructor <;> field_simp [hD]

private theorem history_width_antitone {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) : Antitone (historyWidth h) := by
  rw [Fin.antitone_iff_succ_le]
  intro i
  have hUh := thick_hyperbolic h.system.2.2 (mem_range_self (i.val + 1))
  have hVh := thick_hyperbolic h.system.2.2 (mem_range_self i.val)
  have hmaps : MapsTo f.val (U (i.val + 1)) (U i.val) := by
    rw [history_preimage h]
    exact fun _ hz => hz
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hfu := holomorphic_restrict hf hUh.1 (subset_univ _)
  have hs := coveringRadius_comp_le (M := .sphere) (N := .sphere)
    hUh hVh hfu hmaps (h.mark i.succ) (h.mem_level i.succ)
  rw [history_step_value h i] at hs
  have hc := Germs.derivative_norm_comp hf (iterate_holomorphic f i.val)
    (mapsTo_univ _ _) (mem_univ (h.mark i.succ))
  change sphereSphericalDeriv (ratIterate f (i.val + 1)) (h.mark i.succ) =
    sphereSphericalDeriv (ratIterate f i.val) (f.val (h.mark i.succ)) *
    sphereSphericalDeriv f.val (h.mark i.succ) at hc
  rw [history_step_value h i] at hc
  change coveringRadius (U (i.val + 1)) (h.mark i.succ) * _ ≤
    coveringRadius (U i.val) (h.mark i.castSucc) * sphereSphericalDeriv (ratIterate f i.val) _
  rw [Fin.val_succ, hc]
  have hn : 0 ≤ sphereSphericalDeriv (ratIterate f i.val) (h.mark i.castSucc) :=
    derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _
  change sphereSphericalDeriv f.val (h.mark i.succ) *
    coveringRadius (U (i.val + 1)) (h.mark i.succ) ≤ coveringRadius (U i.val) (h.mark i.castSucc) at hs
  convert mul_le_mul_of_nonneg_right hs hn using 1
  ring

theorem shiftedHistoryWidth_antitone : shiftedHistoryWidth_antitone_type := by
  intro d N f U h u hu
  obtain ⟨h', hm⟩ := shiftedHistory_exists h u hu
  have he (i : Fin (N - u + 1)) :
      shiftedHistoryWidth h u hu i = historyWidth h' i *
        sphereSphericalDeriv (ratIterate f u) (h.mark ⟨u, by omega⟩) := by
    rw [shiftedWidth_expression]
    change _ = (coveringRadius (U i.val) (h'.mark i) *
      sphereSphericalDeriv (ratIterate f i.val) (h'.mark i)) * _
    rw [hm]
  intro i j hij
  change shiftedHistoryWidth h u hu j ≤ shiftedHistoryWidth h u hu i
  rw [he j, he i]
  exact mul_le_mul_of_nonneg_right (history_width_antitone h' hij)
    (derivativeNorm_nonneg (M := .sphere) (N := .sphere) _ _)

theorem shiftedHistory_clearance : shiftedHistory_clearance_type := by
  intro d f F hF η ε hη hε
  obtain ⟨δ, hδ, hnear⟩ := coveringRadius_ratioNear hF (1 / 2) (by norm_num)
  obtain ⟨β, hβ, hratios⟩ := historyWidthRatios f F hF (η / 2) ε (by positivity) hε
  let t := min δ (η / 4)
  refine ⟨t, lt_min hδ (by positivity), β, hβ, ?_⟩
  intro N U h m s hU hcl u hu h' hm hd
  let j : Fin (N + 1) := ⟨u, by omega⟩
  let R := historyRadius h 0
  have hR : 0 < R := radius_positive
    (thick_hyperbolic hF (hU (mem_range_self 0))) (h.mem_level 0)
  have hm0 : h'.mark 0 = h.mark j := by
    rw [hm]
    change h.mark ⟨(0 : Fin (N - u + 1)).val + u, _⟩ = h.mark j
    congr 1
    apply Fin.ext
    simp [j]
  change sphericalDist (h.mark j) (h.mark 0) < t * R at hd
  rw [← hm0] at hd
  have hδd : sphericalDist (h.mark 0) (h'.mark 0) < δ * R := by
    rw [sphere_dist_comm]
    exact hd.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have hηd : sphericalDist (h'.mark 0) (h.mark 0) ≤ (η / 4) * R :=
    hd.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have hnear' := (hnear (U 0) (hU (mem_range_self 0)) (h.mark 0) (h.mem_level 0)
    (h'.mark 0) hδd).2
  change |historyRadius h' 0 / R - 1| < 1 / 2 at hnear'
  have hR' : historyRadius h' 0 ≤ (3 / 2) * R := by
    apply (div_le_iff₀ hR).mp
    linarith [(abs_lt.mp hnear').2]
  have hshift : HasHistoryClearance h' (η / 2) ε m s := by
    refine ⟨by positivity, hε, ?_⟩
    intro i hi c
    let k : Fin (N + 1) := ⟨i.val + u, by have := i.isLt; omega⟩
    have hik : i.val ≤ k.val := Nat.le_add_right _ _
    constructor
    · intro he
      let i' : Fin (N + 1) := ⟨i.val, by have := i.isLt; omega⟩
      have hclear := (hcl.2.2 i' hi c).1 he
      change η * R ≤ sphericalDist (ratIterate f i.val c.val) (h.mark 0) at hclear
      have htri := sphere_triangle (ratIterate f i.val c.val) (h'.mark 0) (h.mark 0)
      calc
        η / 2 * historyRadius h' 0 ≤ η / 2 * (3 / 2 * R) :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
        _ ≤ sphericalDist (ratIterate f i.val c.val) (h'.mark 0) := by linarith
    · intro hl
      have hki : (i.val : ℕ∞) ≤ (k.val : ℕ∞) := by exact_mod_cast hik
      have hdist := ((hcl.2.2 k (hi.trans hik) c).2 (hl.trans hki)).1
      refine ⟨?_, ((hcl.2.2 ⟨i.val, by have := i.isLt; omega⟩ hi c).2 hl).2⟩
      rw [hm]
      exact hdist
  obtain ⟨hp, hr⟩ := hratios h' hU m s hshift
  exact ⟨hshift, hp, fun i => (hr i).1⟩

theorem history_nestedRadiusComparison : history_nestedRadiusComparison_type := by
  intro F hF
  obtain ⟨δ, hδ, hnear⟩ := coveringRadius_ratioNear hF (1 / 2) (by norm_num)
  obtain ⟨l, b, hl, hb, hthick⟩ := hF.2
  refine ⟨δ / 20, by positivity, 2, by norm_num, ?_⟩
  intro ξ hξ C hC
  have hξp : 0 < ξ := hξ.1
  refine ⟨min (l / (4 * (C + 1))) (ξ * l / (2 * b * (C + 1))),
    lt_min (by positivity) (by positivity), ?_⟩
  intro α hα d N f U h hU i j hij y hy z hz hzj
  let x := h.mark j
  let R := coveringRadius (U i.val) y
  let A := coveringRadius (U i.val) x
  let D := sphericalDist y x
  let ρ := historyRadius h j
  have hUi := thick_hyperbolic hF (hU (mem_range_self i.val))
  have hUj := thick_hyperbolic hF (hU (mem_range_self j.val))
  have hx := h.system.1 hij (h.mem_level j)
  have hR : 0 < R := radius_positive hUi hy
  have hρ : 0 < ρ := radius_positive hUj (h.mem_level j)
  have hnest : ρ ≤ A  := coveringRadius_mono (M := .sphere) hUj hUi (h.system.1 hij) x
  have hbd : l * ρ ≤ b * R + D := calc
    l * ρ ≤ l * A := mul_le_mul_of_nonneg_left hnest hl.le
    _ ≤ boundaryDistance (U i.val) x := ((hthick _ (hU (mem_range_self i.val))).2 x hx).1
    _ ≤ boundaryDistance (U i.val) y + D := by
      simpa only [D, sphere_dist_comm x y] using boundary_lip (U i.val) y x
    _ ≤ b * R + D := add_le_add ((hthick _ (hU (mem_range_self i.val))).2 y hy |>.2) le_rfl
  have htri : D ≤ ξ * R + C * α * ρ :=
    (sphere_triangle y z x).trans (add_le_add (show sphericalDist y z < ξ * R from hz).le hzj)
  have hm₁ : 4 * (C + 1) * α ≤ l := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hα.2.trans (min_le_left _ _))
  have hm₂ : 2 * b * (C + 1) * α ≤ ξ * l := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hα.2.trans (min_le_right _ _))
  have hCa : 0 ≤ C * α := mul_nonneg hC hα.1.le
  have hD : 0 ≤ D := by
    change 0 ≤ sphericalDist y x
    rw [← shift_dist]
    exact dist_nonneg
  have hh₁ : (C * α) * D ≤ l / 4 * D := by
    apply mul_le_mul_of_nonneg_right _ hD
    nlinarith
  have hh₂ : (C * α) * (b * R) ≤ (ξ * l / 2) * R := by
    have hp := mul_nonneg hb.le hα.1.le
    have hcoef : (C * α) * b ≤ ξ * l / 2 := by nlinarith
    calc
      _ = (C * α * b) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hR.le
  have hp := mul_le_mul_of_nonneg_left hbd hCa
  have htri' := mul_le_mul_of_nonneg_left htri hl.le
  have hfinal : D ≤ 2 * ξ * R := by
    apply (mul_le_mul_iff_right₀ hl).mp
    nlinarith only [hp, htri', hh₁, hh₂]
  have hdSmall : D < δ * R := hfinal.trans_lt (mul_lt_mul_of_pos_right
    (show 2 * ξ < δ by linarith [hξ.2]) hR)
  have hr := (hnear _ (hU (mem_range_self i.val)) y hy x hdSmall).2
  have hr' : |A / R - 1| < 1 / 2 := hr
  have hlow : R / 2 ≤ A := by
    have : 1 / 2 ≤ A / R := by linarith [(abs_lt.mp hr').1]
    linarith [(le_div_iff₀ hR).mp this]
  have hupp : A ≤ 2 * R := by
    apply (div_le_iff₀ hR).mp
    linarith [(abs_lt.mp hr').2]
  exact ⟨hfinal, hupp, by linarith⟩

end YeChenII
