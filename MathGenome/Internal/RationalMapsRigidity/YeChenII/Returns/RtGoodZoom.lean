import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtGoodZoom
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable section

namespace YeChenII

namespace GoodZoomProof

open RtOppDataSpec RtGoodZoomSpec
open DiskSpec (disk planeArea)
open RtRectangleDefSpec (trimmedRectangle)

private theorem re_distance (x y : ℂ) : |x.re - y.re| ≤ dist x y :=
  by simpa [dist_eq_norm] using Complex.abs_re_le_norm (x - y)

private theorem im_distance (x y : ℂ) : |x.im - y.im| ≤ dist x y :=
  by simpa [dist_eq_norm] using Complex.abs_im_le_norm (x - y)

private theorem disk_in_rectangle {A : OppositeChoice} {x : ℂ} {m : ℝ}
    (hx : |x.re| + m ≤ 3 / 2 + 24 * Real.sqrt A.a)
    (hl : A.zMinus.im - 20 * Real.sqrt A.a ≤ x.im - m)
    (hu : x.im + m ≤ A.zPlus.im + 20 * Real.sqrt A.a) :
    disk x m ⊆ oppositeRectangle A 0 := by
  intro y hy
  change dist y x < m at hy
  have hr := (re_distance y x).trans_lt hy
  have hi := (im_distance y x).trans_lt hy
  have hre : |y.re| ≤ |y.re - x.re| + |x.re| := by
    simpa only [sub_add_cancel] using abs_add_le (y.re - x.re) x.re
  change |y.re| < _ ∧ _ < y.im ∧ y.im < _
  rw [abs_lt] at hi
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem rectangle_convex (A : OppositeChoice) (t : ℝ) : Convex ℝ (oppositeRectangle A t) := by
  let H := 3 / 2 + 24 * Real.sqrt A.a - t
  let L := A.zMinus.im - 20 * Real.sqrt A.a + t
  let U := A.zPlus.im + 20 * Real.sqrt A.a - t
  have heq : oppositeRectangle A t =
      Complex.reCLM ⁻¹' Ioo (-H) H ∩ Complex.imCLM ⁻¹' Ioo L U := by
    ext x
    change (|x.re| < H ∧ L < x.im ∧ x.im < U) ↔
      (-H < x.re ∧ x.re < H) ∧ L < x.im ∧ x.im < U
    rw [abs_lt]
  rw [heq]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

private abbrev budgetRectangle (A : OppositeChoice) : Set ℂ :=
  oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a))

private theorem rectangle_mono_trim {A : OppositeChoice} {s t : ℝ} (h : s ≤ t) :
    oppositeRectangle A t ⊆ oppositeRectangle A s := by
  intro x hx
  rcases hx with ⟨hx, hl, hu⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem rectangle_subset_budget {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} (hA : IsOppositeChoice f I A) :
    oppositeRectangle A 0 ⊆ budgetRectangle A := by
  have ha := hA.1
  have hb := hA.2.2.1
  exact rectangle_mono_trim (by linarith [Real.sqrt_nonneg A.a])

private theorem budget_rectangle_data {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} (hA : IsOppositeChoice f I A) :
    budgetRectangle A ⊆ A.changeDomain ∧
    ∀ x ∈ budgetRectangle A, ‖A.change x - x‖ ≤ I.a₀ ∧ ‖deriv A.change x - 1‖ ≤ I.a₀ := by
  rcases hA with ⟨ha, -, -, -, -, -, -, -, hU, -, -, -, -, hbudget, -⟩
  refine ⟨hU, fun x hx => ?_⟩
  have h := max_le_iff.mp (hbudget x hx)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem differentiable_of_holomorphic {U : Set ℂ} {f : ℂ → ℂ}
    (h : DiskSpec.HolomorphicOn U f) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℂ f z :=
  h.2 z hz

private theorem change_distance {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} (hA : IsOppositeChoice f I A)
    {x y : ℂ} (hx : x ∈ budgetRectangle A) (hy : y ∈ budgetRectangle A) :
    dist (A.change y) (A.change x) ≤ (1 + I.a₀) * dist y x := by
  obtain ⟨hdom, hbound⟩ := budget_rectangle_data hA
  have hhol := hA.2.2.2.2.2.2.2.1.1
  simp only [dist_eq_norm]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => differentiable_of_holomorphic hhol (hdom hz)) _ (rectangle_convex A _) hx hy
  intro z hz
  calc
    ‖deriv A.change z‖ = ‖(deriv A.change z - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖deriv A.change z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + I.a₀ := by simpa [add_comm] using add_le_add_right (hbound z hz).2 1

/-- A small derivative error gives disk inclusion by solving the inverse equation
on a complete closed disk. -/
private theorem disk_image_of_deriv {C : ℂ → ℂ} {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ z ∈ Metric.closedBall x ρ, DifferentiableAt ℂ C z)
    (he : ∀ z ∈ Metric.closedBall x ρ, ‖deriv C z - 1‖ ≤ 1 / 4) :
    disk (C x) (ρ / 2) ⊆ C '' disk x ρ := by
  intro w hw
  change dist w (C x) < ρ / 2 at hw
  let F : ℂ → ℂ := fun z => w - (C z - z)
  let D := Metric.closedBall x ρ
  have hdiff (z : ℂ) (hz : z ∈ D) :
      HasDerivAt F (-(deriv C z - 1)) z :=
    (hasDerivAt_const z w).sub ((hd z hz).hasDerivAt.sub (hasDerivAt_id z))
      |>.congr_deriv (by simp)
  have hLip : LipschitzOnWith (1 / 4 : ℝ≥0) F D := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le _ _ (convex_closedBall x ρ)
    · exact fun z hz => (hdiff z hz).differentiableAt
    · intro z hz
      change ‖deriv F z‖ ≤ ((1 / 4 : ℝ≥0) : ℝ)
      rw [(hdiff z hz).deriv, norm_neg]
      simpa [NNReal.coe_div] using he z hz
  have hx : x ∈ D := Metric.mem_closedBall_self hρ.le
  have hFx : dist (F x) x = dist w (C x) := by
    simp only [F, dist_eq_norm]
    congr 1
    ring
  have hstrict (z : ℂ) (hz : z ∈ D) : dist (F z) x < ρ := by
    have hh := hLip.dist_le_mul z hz x hx
    have hz' : dist z x ≤ ρ := hz
    rw [NNReal.coe_div] at hh
    norm_num at hh
    nlinarith [dist_triangle (F z) (F x) x]
  have hmap : MapsTo F D D := fun z hz => (hstrict z hz).le
  have hcontr : ContractingWith (1 / 4 : ℝ≥0) (hmap.restrict F D D) :=
    ⟨by norm_num, fun a b => hLip a.2 b.2⟩
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hmap hx (edist_ne_top _ _)
  have heq : F y = y := hfix
  refine ⟨y, ?_, ?_⟩
  · change dist y x < ρ
    rw [← heq]
    exact hstrict y hy
  · dsimp [F] at heq
    linear_combination -heq

private theorem planeArea_disk_real (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea.real (disk x r) = Real.pi * r ^ 2 := by
  change (volume (Metric.ball x r)).toReal = _
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private theorem a₀_small {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d}
    {μ : CoefficientSpec.SphereCoefficient univ} {l : Filter ℕ} {ν : DiskSpec.UnitPhase}
    {I : ℕ → OppositeInitialData} (hI : OppositeInitialSequence hd f μ l ν I) :
    ∀ᶠ n in l, (I n).a₀ < 1 / 10000 := by
  filter_upwards [hI.2.2.1, hI.2.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 8 * (1 / 10000) by norm_num))]
    with n hn hb
  exact lt_of_mul_lt_mul_left (hn.2.2.1.trans_lt hb) (by norm_num : (0 : ℝ) ≤ 8)

private theorem mark_bounds {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} (hI : IsOppositeInitialData f μ ν I)
    (hA : IsOppositeChoice f I A) (he : I.a₀ < 1 / 10000) :
    |A.zMinus.re| < 1 / 50 ∧ |A.zPlus.re| < 1 / 50 ∧
    |A.zMinus.im + 1| < 1 / 50 ∧ |A.zPlus.im - 1| < 1 / 50 := by
  obtain ⟨-, hd⟩ := budget_rectangle_data hA
  have hsub := rectangle_subset_budget hA
  rcases hA with ⟨-, -, -, -, -, -, -, -, -, hm, hp, hcm, hcp, -⟩
  rcases hI with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcm', hcp', -⟩
  have h₁ : dist A.zMinus (-Complex.I) < 1 / 50 := by
    have hh := (hd A.zMinus (hsub hm)).1
    rw [hcm, ← dist_eq_norm, dist_comm] at hh
    have hmark : dist I.cMinus (-Complex.I) < 1 / 100 := hcm'.1
    linarith [dist_triangle A.zMinus I.cMinus (-Complex.I)]
  have h₂ : dist A.zPlus Complex.I < 1 / 50 := by
    have hh := (hd A.zPlus (hsub hp)).1
    rw [hcp, ← dist_eq_norm, dist_comm] at hh
    have hmark : dist I.cPlus Complex.I < 1 / 100 := hcp'.1
    linarith [dist_triangle A.zPlus I.cPlus Complex.I]
  exact ⟨by simpa using (re_distance _ _).trans_lt h₁,
    by simpa using (re_distance _ _).trans_lt h₂,
    by simpa using (im_distance _ _).trans_lt h₁,
    by simpa using (im_distance _ _).trans_lt h₂⟩

private theorem change_image_disk {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} (hA : IsOppositeChoice f I A)
    (he : I.a₀ < 1 / 10000) {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall x ρ ⊆ oppositeRectangle A 0) :
    disk (A.change x) (ρ / 2) ⊆ A.change '' disk x ρ := by
  obtain ⟨hD, hbd⟩ := budget_rectangle_data hA
  have hsub' := hsub.trans (rectangle_subset_budget hA)
  exact disk_image_of_deriv hρ
    (fun z hz => differentiable_of_holomorphic hA.2.2.2.2.2.2.2.1.1 (hD (hsub' hz)))
    (fun z hz => (hbd z (hsub' hz)).2.trans (by linarith))

private theorem mem_initial_square_at_trim {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} (hI : IsOppositeInitialData f μ ν I)
    (hA : IsOppositeChoice f I A) (he : I.a₀ < 1 / 10000) {z : ℂ} {t : ℝ}
    (ht : -1 ≤ t) (hsub : oppositeRectangle A t ⊆ budgetRectangle A)
    (hz : z ∈ oppositeRectangle A t) : A.change z ∈ trimmedRectangle 5 5 0 := by
  obtain ⟨-, -, hmd, hpd⟩ := mark_bounds hI hA he
  have ha := hA.1
  have hs : Real.sqrt A.a < 1 / 100 := by
    have hh := Real.sq_sqrt ha.le
    nlinarith [hA.2.1, Real.sqrt_nonneg A.a]
  have hzs : |z.re| < 3 ∧ |z.im| < 3 := by
    obtain ⟨hr, hl, hu⟩ := hz
    simp only [abs_lt] at hmd hpd hr ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hh : dist (A.change z) z ≤ I.a₀ :=
    by simpa only [dist_eq_norm] using ((budget_rectangle_data hA).2 z (hsub hz)).1
  have hre := (re_distance (A.change z) z).trans hh
  have him := (im_distance (A.change z) z).trans hh
  change |(A.change z).re| < _ ∧ |(A.change z).im| < _
  simp only [abs_lt, abs_le] at hzs hre him ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem budget_image_in_square {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} (hI : IsOppositeInitialData f μ ν I)
    (hA : IsOppositeChoice f I A) (he : I.a₀ < 1 / 10000) (hb : I.b₀ < 1 / 100) :
    MapsTo A.change (budgetRectangle A) (trimmedRectangle 5 5 0) := by
  have hsq := Real.sq_sqrt hA.1.le
  have hs : Real.sqrt A.a < 1 / 100 := by
    nlinarith [hA.2.1, Real.sqrt_nonneg A.a]
  have htrim : -1 ≤ -(8 * A.b + 5 * Real.sqrt A.a) := by linarith [hA.2.2.2.1]
  exact fun _ hx => mem_initial_square_at_trim hI hA he htrim Subset.rfl hx

private theorem square_in_initial_domain {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} (hI : IsOppositeInitialData f μ ν I) :
    trimmedRectangle 5 5 0 ⊆ I.domain := by
  obtain ⟨δ, hδ, hpow⟩ := hI.2.2.2.2.2.2.2.1
  intro x hx
  apply hpow.1
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem budget_subset_chart {d : ℕ} {f : RatdefsSpec.Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} (hI : IsOppositeInitialData f μ ν I)
    (hA : IsOppositeChoice f I A) (he : I.a₀ < 1 / 10000) (hb : I.b₀ < 1 / 100) :
    budgetRectangle A ⊆ oppositeChartDomain I A :=
  fun _ hx => ⟨(budget_rectangle_data hA).1 hx,
    square_in_initial_domain hI (budget_image_in_square hI hA he hb hx)⟩

end GoodZoomProof

open GoodZoomProof
open RtRectangleDefSpec (trimmedRectangle)
open DiskSpec (disk)

theorem centralGoodCenter : RtGoodZoomSpec.centralGoodCenter_type := by
  intro d hd f μ l ν I A hI hA
  filter_upwards [hI.2.2.1, hA, a₀_small hI] with n hi ha he
  let J := I n
  let B := A n
  change IsOppositeInitialData f μ ν J at hi
  change IsOppositeChoice f J B at ha
  change J.a₀ < 1 / 10000 at he
  obtain ⟨-, -, hm, hp⟩ := mark_bounds hi ha he
  have hs := Real.sqrt_nonneg B.a
  have hball : disk 0 (1 / 2) ⊆ oppositeRectangle B 0 := by
    rw [abs_lt] at hm hp
    apply disk_in_rectangle <;> simp <;> linarith
  have hclosed : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ oppositeRectangle B 0 :=
    (Metric.closedBall_subset_ball (by norm_num)).trans hball
  have hD := (rectangle_subset_budget ha).trans (budget_rectangle_data ha).1
  have hc := hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw : J.cStar ∈ disk (B.change 0) ((1 / 4) / 2) := by
    have hc' : dist J.cStar 0 < 1 / 100 := hc.1
    have hC := (budget_rectangle_data ha).2 0 (rectangle_subset_budget ha (hball (Metric.mem_ball_self (by norm_num)))) |>.1
    change dist J.cStar (B.change 0) < _
    rw [← dist_eq_norm, dist_comm] at hC
    linarith [dist_triangle J.cStar 0 (B.change 0)]
  obtain ⟨x, hx, hCx⟩ := change_image_disk ha he (by norm_num) hclosed hw
  have hxD := hD (hclosed (Metric.ball_subset_closedBall hx))
  have hInv : LimitSpec.chartInverse B.changeDomain B.change J.cStar = x := by
    rw [← hCx]
    exact ha.2.2.2.2.2.2.2.1.2.leftInvOn_invFunOn hxD
  change B.change (LimitSpec.chartInverse B.changeDomain B.change J.cStar) = J.cStar ∧ _
  rw [hInv]
  refine ⟨hCx, ?_, by rw [hCx]; exact hc.2⟩
  intro w hw
  apply hball
  change dist w x < 1 / 4 at hw
  change dist x 0 < 1 / 4 at hx
  exact (dist_triangle w x 0).trans_lt (by linarith)

theorem goodCentersAtHeights : RtGoodZoomSpec.goodCentersAtHeights_type := by
  intro d hd f μ l ν I A hI hA
  filter_upwards [hI.2.2.1, hA, a₀_small hI] with n hi ha he upper
  let J := I n
  let B := A n
  let r := Real.sqrt B.a
  let p := if upper then B.zPlus else B.zMinus
  let c := if upper then J.cPlus else J.cMinus
  let t := if upper then B.zPlus + (12 * r : ℝ) * Complex.I
    else B.zMinus - (12 * r : ℝ) * Complex.I
  change IsOppositeInitialData f μ ν J at hi
  change IsOppositeChoice f J B at ha
  change J.a₀ < 1 / 10000 at he
  change disk (B.change t) (r / 4) ⊆ B.change '' disk t (r / 2) ∧
    disk (B.change t) (r / 4) ⊆ disk c (14 * r) ∧
    ∃ u ∈ disk t (r / 2), B.change u ∈ trimmedRectangle 5 5 0 \ J.exceptional ∧
      disk u (7 * r) ⊆ oppositeRectangle B 0
  obtain ⟨hmr, hpr, hmi, hpi⟩ := mark_bounds hi ha he
  have hr : 0 < r := Real.sqrt_pos.2 ha.1
  have ht : disk t (8 * r) ⊆ oppositeRectangle B 0 := by
    have hmi' := abs_lt.mp hmi
    have hpi' := abs_lt.mp hpi
    cases upper <;> apply disk_in_rectangle <;>
      simp [t, Complex.mul_re, Complex.mul_im] <;> linarith
  have htR := ht (Metric.mem_ball_self (show 0 < 8 * r by positivity))
  have htclosed : Metric.closedBall t (r / 2) ⊆ oppositeRectangle B 0 :=
    (Metric.closedBall_subset_ball (by linarith)).trans ht
  have hdist : dist t p = 12 * r := by
    cases upper
    · simp only [t, p, Bool.false_eq_true, ite_false, dist_eq_norm]
      have hrew : B.zMinus - (↑(12 * r) : ℂ) * Complex.I - B.zMinus =
          -((↑(12 * r) : ℂ) * Complex.I) := by ring
      rw [hrew, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · simp [t, p, dist_eq_norm, Complex.norm_real, abs_of_pos hr]
  have ha' := ha
  obtain ⟨-, -, -, -, -, -, -, -, -, hm, hp, hcm, hcp, -⟩ := ha'
  have hpR : p ∈ oppositeRectangle B 0 := by cases upper <;> simp_all [p]
  have hpc : B.change p = c := by cases upper <;> simp_all [p, c]
  have himg : disk (B.change t) (r / 4) ⊆ B.change '' disk t (r / 2) := by
    convert change_image_disk ha he (show 0 < r / 2 by positivity) htclosed using 1
    ring_nf
  have hbig : disk (B.change t) (r / 4) ⊆ disk c (14 * r) := by
    intro w hw
    have hsub := rectangle_subset_budget ha
    have h := change_distance ha (hsub hpR) (hsub htR)
    rw [hpc, hdist] at h
    change dist w (B.change t) < r / 4 at hw
    change dist w c < 14 * r
    have hm := mul_le_mul_of_nonneg_right he.le (show 0 ≤ 12 * r by positivity)
    linarith [dist_triangle w (B.change t) c]
  refine ⟨himg, hbig, ?_⟩
  have hdens : GoodCentersSpec.HasSmallExceptionalDensity J.exceptional (1 / 10^6) c := by
    rcases hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, hu⟩
    cases upper <;> simp_all [c]
  have hex : ∃ w ∈ disk (B.change t) (r / 4), w ∉ J.exceptional := by
    by_contra! hbad
    have hsub : disk (B.change t) (r / 4) ⊆ J.exceptional ∩ disk c (14 * r) :=
      fun w hw => ⟨hbad w hw, hbig hw⟩
    have hfinite : DiskSpec.planeArea (J.exceptional ∩ disk c (14 * r)) ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne
        (measure_mono inter_subset_right)
    have hmeas := measureReal_mono (μ := DiskSpec.planeArea) hsub hfinite
    rw [planeArea_disk_real _ (by positivity)] at hmeas
    have h := hmeas.trans (hdens (14 * r) (by positivity))
    have hpos : 0 < Real.pi * r ^ 2 := by positivity
    nlinarith [h]
  obtain ⟨w, hw, hwb⟩ := hex
  obtain ⟨u, hu, rfl⟩ := himg hw
  have huR := htclosed (Metric.ball_subset_closedBall hu)
  refine ⟨u, hu, ⟨mem_initial_square_at_trim hi ha he (by norm_num) (rectangle_subset_budget ha) huR, hwb⟩, ?_⟩
  intro v hv
  apply ht
  change dist v t < 8 * r
  change dist v u < 7 * r at hv
  change dist u t < r / 2 at hu
  exact (dist_triangle v u t).trans_lt (by linarith)

namespace GoodZoomProof

open DiskSpec (planeArea)
open GermSpec (Holomorphic ComponentwiseNonconstant)
open CoefficientSpec
open CoefficientLawsSpec (coefficientPull coefficientDeriv)

private theorem nonconstant_of_injOn {D : Set ℂ} {F : ℂ → ℂ}
    (hD : IsOpen D) (hF : InjOn F D) : ComponentwiseNonconstant D F := by
  intro x hx h
  have hsubset := connectedComponentIn_subset D x
  have heq : connectedComponentIn D x = {x} :=
    Subset.antisymm (fun y hy => hF (hsubset hy) hx (h hy))
      (singleton_subset_iff.2 (mem_connectedComponentIn hx))
  exact not_isOpen_singleton x (heq ▸ hD.connectedComponentIn)

private theorem phase_error {a u v : ℂ} {e : ℝ}
    (ha : ‖a - 1‖ ≤ e) (he : e ≤ 1 / 2) (hu : ‖u‖ = 1) :
    1 / 2 ≤ ‖a‖ ∧ a ≠ 0 ∧ ‖beltramiPullValue a v - u‖ ≤ ‖v - u‖ + 4 * e := by
  have hl : 1 / 2 ≤ ‖a‖ := by
    have h := norm_add_le (1 - a) a
    simp only [sub_add_cancel, norm_one, norm_sub_rev (1 : ℂ) a] at h
    linarith
  have hn : a ≠ 0 := fun h => by rw [h, norm_zero] at hl; linarith
  let k := star a / a
  have hk : ‖k‖ = 1 := by rw [show ‖k‖ = ‖star a‖ / ‖a‖ by simp [k], norm_star,
    div_self (norm_ne_zero_iff.mpr hn)]
  have hka : ‖k - 1‖ ≤ 4 * e := by
    have hh : ‖star a - a‖ ≤ 2 * e := by
      have h := norm_sub_le (star a - 1) (a - 1)
      rw [sub_sub_sub_cancel_right] at h
      have hs : star a - 1 = star (a - 1) := by simp
      rw [hs, norm_star] at h
      linarith
    have hrew : k - 1 = (star a - a) / a := by
      dsimp [k]
      rw [sub_div, div_self hn]
    rw [hrew, norm_div, div_le_iff₀ (by linarith : 0 < ‖a‖)]
    nlinarith [mul_nonneg (norm_nonneg (a - 1)) (show 0 ≤ ‖a‖ - 1 / 2 by linarith),
      mul_nonneg (show 0 ≤ e - ‖a - 1‖ by linarith) (show 0 ≤ ‖a‖ - 1 / 2 by linarith)]
  refine ⟨hl, hn, ?_⟩
  change ‖v * k - u‖ ≤ _
  have hsplit : v * k - u = (v - u) * k + u * (k - 1) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_mul, hk, hu, mul_one, one_mul] using add_le_add (le_refl ‖v - u‖) hka

private theorem phase_mul_pos_real (a v : ℂ) {s : ℝ} (hs : 0 < s) :
    beltramiPullValue (a * (s : ℂ)) v = beltramiPullValue a v := by
  change v * (star (a * (s : ℂ)) / (a * (s : ℂ))) = v * (star a / a)
  have hstar : star (s : ℂ) = (s : ℂ) := by simp
  rw [star_mul, hstar, mul_comm (s : ℂ) (star a),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

private theorem zoom_estimate {d : ℕ} {f : RatdefsSpec.Rat d}
    {μ : CoefficientSpec.SphereCoefficient univ} {ν : DiskSpec.UnitPhase}
    {I : OppositeInitialData} {A : OppositeChoice} (hi : IsOppositeInitialData f μ ν I)
    (ha : IsOppositeChoice f I A) (he : I.a₀ < 1 / 10000) (hb : I.b₀ < 1 / 100)
    {z : ℂ} {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hz : A.change z ∈ trimmedRectangle 5 5 0 \ I.exceptional)
    (hR : MapsTo (fun x : ℂ => z + (s : ℂ) * x) (disk 0 M) (budgetRectangle A))
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ disk 0 M)
    (hOld : IntegrableOn (planeSphereBeltramiPull I.chart μ)
      (trimmedRectangle 5 5 0) planeArea) :
    let P := fun w : ℂ => oppositeChart I A (z + (s : ℂ) * w)
    IntegrableOn (planeSphereBeltramiPull P μ) K planeArea ∧
    (∫ w in K, ‖planeSphereBeltramiPull P μ w - (ν : ℂ)‖ ∂planeArea) ≤
      (16 * Real.pi * M ^ 2) * I.goodError + (4 * planeArea.real K) * I.a₀ := by
  let D := disk 0 M
  let Q := trimmedRectangle 5 5 0
  let H : ℂ → ℂ := fun x => z + (s : ℂ) * x
  let F : ℂ → ℂ := A.change ∘ H
  let u : ℂ := ν
  let old : ℂ → ℂ := planeSphereBeltramiPull I.chart μ
  let new : ℂ → ℂ := planeSphereBeltramiPull (I.chart ∘ F) μ
  let g : ℂ → ℝ := fun x => ‖old x - u‖
  let W := disk (A.change z) (2 * s * M) ∩ Q
  let J : ℂ → ℝ := fun x => |(fderiv ℝ F x).det|
  let c : ℝ := s ^ 2 / 4
  change IntegrableOn new K planeArea ∧
    (∫ x in K, ‖new x - u‖ ∂planeArea) ≤ _
  have hKK : planeArea K ≠ ∞ := hK.measure_ne_top (μ := (volume : Measure ℂ))
  have hDopen : IsOpen D := Metric.isOpen_ball
  obtain ⟨hCDom, hbudget⟩ := budget_rectangle_data ha
  have hPdom := budget_subset_chart hi ha he hb
  have hAhol := ha.2.2.2.2.2.2.2.1.1
  have hHd (x : ℂ) : HasDerivAt H (s : ℂ) x := by
    simpa [H] using ((hasDerivAt_id x).const_mul (s : ℂ)).const_add z
  have hFd (x : ℂ) (hx : x ∈ D) : HasDerivAt F (deriv A.change (H x) * (s : ℂ)) x :=
    (differentiable_of_holomorphic hAhol (hCDom (hR hx))).hasDerivAt.comp x (hHd x)
  have hFhol : Holomorphic (M := .plane) (N := .plane) D F :=
    ⟨hDopen, fun x hx => (hFd x hx).differentiableAt⟩
  have hFinj : InjOn F D := by
    intro x hx y hy hxy
    have hh := ha.2.2.2.2.2.2.2.1.2 (hCDom (hR hx)) (hCDom (hR hy)) hxy
    change z + (s : ℂ) * x = z + (s : ℂ) * y at hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (add_left_cancel hh)
  have hMap : MapsTo F D I.domain := fun x hx => (hPdom (hR hx)).2
  have hIhol : Holomorphic (M := .plane) (N := .sphere) I.domain I.chart := hi.1.1
  have hPhol := Germs.holomorphic_comp hFhol hIhol hMap
  have hco := coefficientPull_coordinates
  have hcomp := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere) (μ : DiskSpec.S → ℂ)
    hFhol (nonconstant_of_injOn hDopen hFinj) hIhol hMap
  rw [hco.2.1, hco.1, hco.2.1] at hcomp
  have hcompK := ae_mono (Measure.restrict_mono hKD le_rfl) hcomp
  have hmeasP := coefficientPull_measurable hPhol
  have hnewD : AEMeasurable new (planeArea.restrict D) := by
    change AEMeasurable (CoefficientSpec.planeSphereBeltramiPull (I.chart ∘ F) μ) _
    rw [← hco.2.1]
    have harg : AEMeasurable (I.chart ∘ F) (planeArea.restrict D) := hmeasP.1
    have hweight : AEMeasurable (fun x : ℂ => CoefficientSpec.beltramiPullValue
        (CoefficientLawsSpec.coefficientDeriv (M := .plane) (N := .sphere) (I.chart ∘ F) x) 1)
        (planeArea.restrict D) := hmeasP.2
    have hweight' : AEMeasurable (fun x : ℂ =>
        let b := CoefficientLawsSpec.coefficientDeriv (M := .plane) (N := .sphere) (I.chart ∘ F) x
        star b / b) (planeArea.restrict D) := by
      simpa only [CoefficientSpec.beltramiPullValue, one_mul] using hweight
    exact (μ.measurable.comp_aemeasurable harg).mul hweight'
  have hnewK := hnewD.mono_measure (Measure.restrict_mono hKD le_rfl)
  have hzR : z ∈ budgetRectangle A := by
    have hh := hR (Metric.mem_ball_self hM)
    simpa [H] using hh
  have hFW : F '' K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hxD := hKD hx
    have hdist : dist (H x) z < s * M := by
      change dist x 0 < M at hxD
      rw [dist_zero_right] at hxD
      simpa [H, dist_eq_norm, norm_mul, Complex.norm_real, abs_of_pos hs] using
        (mul_lt_mul_of_pos_left hxD hs)
    have h := change_distance ha hzR (hR hxD)
    refine ⟨?_, budget_image_in_square hi ha he hb (hR hxD)⟩
    change dist (F x) (A.change z) < 2 * s * M
    have hpos : 0 < s * M := mul_pos hs hM
    calc
      _ ≤ (1 + I.a₀) * dist (H x) z := h
      _ ≤ 2 * dist (H x) z := by
        gcongr
        linarith
      _ < _ := by linarith
  have hVolQ : planeArea Q ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure ℂ))).ne
      (measure_mono (t := Metric.ball 0 11) ?_)
    intro x hx
    obtain ⟨hr, hi⟩ := hx
    change dist x 0 < 11
    rw [dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im x).trans_lt (by linarith)
  have hgQ : IntegrableOn g Q planeArea :=
    (hOld.sub (integrableOn_const hVolQ)).norm
  have hgW : IntegrableOn g W planeArea := hgQ.mono_set inter_subset_right
  have hDiff (x : ℂ) (hx : x ∈ K) : DifferentiableAt ℂ F x :=
    (hFd x (hKD hx)).differentiableAt
  have hderiv := fun x hx => ((hDiff x hx).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt (s := K)
  have hInj := hFinj.mono hKD
  have hchg := Change.plane_change F K (fderiv ℝ F) hK.measurableSet hInj hderiv
  have hgJ : IntegrableOn (fun x => J x * g (F x)) K planeArea :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure ℂ) hK.measurableSet
      hderiv hInj g).1 (hgW.mono_set hFW)
  have holdIntegral : (∫ x in K, J x * g (F x) ∂planeArea) ≤ I.goodError * Real.pi * (2 * s * M) ^ 2 := by
    have hgood := hi.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.change z) hz
    have hEq : (∫ x in F '' K, g x ∂planeArea) = (∫ x in K, J x * g (F x) ∂planeArea) :=
      hchg.2.2 g
    rw [← hEq]
    exact (setIntegral_mono_set hgW (Eventually.of_forall fun x => norm_nonneg _) hFW.eventuallyLE).trans
      (hgood.2.2.2 (2 * s * M) (by positivity))
  have hc : 0 < c := by dsimp [c]; positivity
  let B : ℂ → ℝ := fun x => J x * g (F x) + c * (4 * I.a₀)
  have hBi : IntegrableOn B K planeArea := hgJ.add (integrableOn_const hKK)
  have hpoint : ∀ᵐ x ∂planeArea.restrict K, c * ‖new x - u‖ ≤ B x := by
    filter_upwards [hcompK, ae_restrict_mem hK.measurableSet] with x hxcomp hxK
    have hx := hKD hxK
    have hE := (hbudget (H x) (hR hx)).2
    have hde := (hFd x hx).deriv
    obtain ⟨hn, -, herr⟩ := phase_error hE (by linarith) ν.property (v := old (F x))
    have hfactor : ‖new x - u‖ ≤ g (F x) + 4 * I.a₀ := by
      change new x = planeBeltramiPull F old x at hxcomp
      rw [hxcomp]
      change ‖beltramiPullValue (deriv F x) (old (F x)) - u‖ ≤ _
      rwa [hde, phase_mul_pos_real _ _ hs]
    have hJac : c ≤ J x := by
      dsimp [J, c]
      rw [Change.abs_det_complex F x (hDiff x hxK), hde, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        mul_pow]
      calc
        s ^ 2 / 4 = (1 / 2 : ℝ) ^ 2 * s ^ 2 := by ring
        _ ≤ ‖deriv A.change (H x)‖ ^ 2 * s ^ 2 := by gcongr
    calc
      _ ≤ c * (g (F x) + 4 * I.a₀) := mul_le_mul_of_nonneg_left hfactor hc.le
      _ ≤ _ := by
        dsimp [B]
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hJac (norm_nonneg _)) le_rfl
  have hdiffm : AEMeasurable (fun x => new x - u) (planeArea.restrict K) :=
    hnewK.sub aemeasurable_const
  have hm := hdiffm.norm
  have hScaled : IntegrableOn (fun x => c * ‖new x - u‖) K planeArea :=
    hBi.mono' (aemeasurable_const.mul hm).aestronglyMeasurable (by
      filter_upwards [hpoint] with x hx
      simpa only [Real.norm_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hx)
  have hUnscaled : IntegrableOn (fun x => ‖new x - u‖) K planeArea :=
    (hScaled.const_mul c⁻¹).congr (Eventually.of_forall fun x => by
      change c⁻¹ * (c * ‖new x - u‖) = ‖new x - u‖
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  refine ⟨((integrable_norm_iff hdiffm.aestronglyMeasurable).1
    hUnscaled).add (integrableOn_const hKK) |>.congr (Eventually.of_forall fun x => sub_add_cancel _ _), ?_⟩
  have h := integral_mono_ae hScaled hBi hpoint
  rw [integral_const_mul, show (∫ x in K, B x ∂planeArea) =
    (∫ x in K, J x * g (F x) ∂planeArea) + planeArea.real K * (c * (4 * I.a₀)) by
      rw [show B = fun x => J x * g (F x) + c * (4 * I.a₀) from rfl,
        integral_add hgJ (integrableOn_const hKK), setIntegral_const, smul_eq_mul]] at h
  refine le_of_mul_le_mul_left ?_ hc
  calc
    _ ≤ I.goodError * Real.pi * (2 * s * M) ^ 2 + planeArea.real K * (c * (4 * I.a₀)) :=
      h.trans (add_le_add holdIntegral le_rfl)
    _ = _ := by dsimp [c]; ring

end GoodZoomProof

open DiskSpec (planeArea)
open CoefficientSpec (planeSphereBeltramiPull)

private theorem a₀_tendsto {d : ℕ} {hd : 2 ≤ d} {f : RatdefsSpec.Rat d}
    {μ : CoefficientSpec.SphereCoefficient univ} {l : Filter ℕ} {ν : DiskSpec.UnitPhase}
    {I : ℕ → OppositeInitialData} (hI : OppositeInitialSequence hd f μ l ν I) :
    Tendsto (fun n => (I n).a₀) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun n => (I n).b₀ / 8) l (𝓝 0) from ?_)
  · exact hI.2.2.1.mono fun _ hi => hi.2.1.le
  · exact hI.2.2.1.mono fun _ hi => by linarith [hi.2.2.1]
  · simpa using hI.2.2.2.1.div_const 8

private theorem zoom_disk_eventually {l : Filter ℕ} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice}
    {z : ℕ → ℂ} {s m : ℕ → ℝ}
    (hz : ∀ᶠ n in l, 0 < s n ∧ 0 < m n ∧ disk (z n) (m n) ⊆ budgetRectangle (A n) ∧
      (A n).change (z n) ∈ trimmedRectangle 5 5 0 \ (I n).exceptional)
    (hsm : Tendsto (fun n => s n / m n) l (𝓝 0)) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n in l, MapsTo (fun w : ℂ => z n + (s n : ℂ) * w)
      (disk 0 M) (budgetRectangle (A n)) := by
  filter_upwards [hz, hsm.eventually (gt_mem_nhds (show 0 < 1 / M by positivity))]
    with n hn hrel
  obtain ⟨hs, hm, hsub, -⟩ := hn
  have hrel' : s n * M < m n := by
    have hh := (div_lt_iff₀ hm).1 hrel
    calc
      s n * M < (1 / M * m n) * M := mul_lt_mul_of_pos_right hh hM
      _ = m n := by field_simp
  intro w hw
  apply hsub
  change dist (z n + (s n : ℂ) * w) (z n) < m n
  change dist w 0 < M at hw
  rw [dist_zero_right] at hw
  simpa [dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] using
    (mul_lt_mul_of_pos_left hw hs).trans hrel'

theorem goodCenterZoom : RtGoodZoomSpec.goodCenterZoom_type := by
  intro d hd f μ l ν I A z s m hI hA hz _ hsm
  have hb := hI.2.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num))
  constructor
  · intro K hK _
    obtain ⟨M, hM, hKM⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    filter_upwards [hI.2.2.1, hA, a₀_small hI, hb, zoom_disk_eventually hz hsm hM]
      with n hi ha he hbn hmap w hw
    exact budget_subset_chart hi ha he hbn (hmap (hKM hw))
  · intro K hK _
    obtain ⟨M, hM, hKM⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    have hKK : planeArea K ≠ ∞ := hK.measure_ne_top (μ := (volume : Measure ℂ))
    have hQsub : trimmedRectangle 5 5 0 ⊆ RtOppDataSpec.closedCoordinateSquare 5 :=
      fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hSQclosed : IsClosed (RtOppDataSpec.closedCoordinateSquare 5) :=
      (isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)
    have hSQcompact : IsCompact (RtOppDataSpec.closedCoordinateSquare 5) := by
      refine (isCompact_closedBall (0 : ℂ) 10).of_isClosed_subset hSQclosed ?_
      intro x hx
      change dist x 0 ≤ 10
      rw [dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im x).trans (by linarith [hx.1, hx.2])
    have hOld := (hI.2.2.2.2.2.2.2.2 (RtOppDataSpec.closedCoordinateSquare 5)
      hSQcompact Subset.rfl).2.1
    have hmain := zoom_disk_eventually hz hsm hM
    have hest : ∀ᶠ n in l,
        let P := fun w : ℂ => oppositeChart (I n) (A n) (z n + (s n : ℂ) * w)
        IntegrableOn (planeSphereBeltramiPull P μ) K planeArea ∧
        (∫ w in K, ‖planeSphereBeltramiPull P μ w - (ν : ℂ)‖ ∂planeArea) ≤
          (16 * Real.pi * M ^ 2) * (I n).goodError + (4 * planeArea.real K) * (I n).a₀ := by
      filter_upwards [hI.2.2.1, hA, a₀_small hI, hb, hz, hmain, hOld]
        with n hi ha he hbn hn hr ho
      obtain ⟨hs, -, -, hg⟩ := hn
      exact zoom_estimate hi ha he hbn hs hM hg hr hK hKM (ho.mono_set hQsub)
    refine ⟨integrableOn_const hKK, hest.mono fun n hn => hn.1, ?_⟩
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      (hest.mono fun n hn => hn.2)
    have hh := ((hI.2.2.2.2.2.1.const_mul (16 * Real.pi * M ^ 2)).add
      ((a₀_tendsto hI).const_mul (4 * planeArea.real K)))
    simpa using hh

theorem goodCenterStepZoom : RtGoodZoomSpec.goodCenterStepZoom_type := by
  intro d hd f μ l ν I A z hI hA hz
  have ha0 : Tendsto (fun n => (A n).a) l (𝓝 0) :=
    squeeze_zero' (hA.mono fun _ hn => hn.1.le) (hA.mono fun _ hn => hn.2.1)
      (a₀_tendsto hI)
  have hmargin : ∀ᶠ n in l, 0 < (A n).a ∧ 0 < 7 * Real.sqrt (A n).a ∧
      disk (z n) (7 * Real.sqrt (A n).a) ⊆ budgetRectangle (A n) ∧
      (A n).change (z n) ∈ trimmedRectangle 5 5 0 \ (I n).exceptional := by
    filter_upwards [hA, hz] with n ha hzn
    exact ⟨ha.1, mul_pos (by norm_num) (Real.sqrt_pos.2 ha.1),
      hzn.1.trans (rectangle_subset_budget ha), hzn.2⟩
  refine goodCenterZoom hI hA hmargin ha0 ?_
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp ha0
  have ht : Tendsto (fun n => Real.sqrt (A n).a / 7) l (𝓝 0) := by
    simpa [Function.comp_def] using hsqrt.div_const 7
  refine ht.congr' ?_
  filter_upwards [hA] with n ha
  have hr := Real.sqrt_pos.2 ha.1
  calc
    Real.sqrt (A n).a / 7 = (Real.sqrt (A n).a) ^ 2 / (7 * Real.sqrt (A n).a) := by
      field_simp
    _ = _ := by rw [Real.sq_sqrt ha.1.le]

end YeChenII
