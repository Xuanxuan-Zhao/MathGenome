import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPropagate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace YeChenII

namespace RtPropagate

open DiskSpec (S sphereFinite finiteChart)
open RtCylDataSpec (CylinderGraph FixedCylinderWindows
  CylinderStopLongReturnBound CylinderEarlierReturnMargin)
open RtPropagateSpec (NoShortReturn)
open IsolationSpec (IsolatedUpTo)

private theorem iterate_sphereFinite (r : RtCylDataSpec.CylinderReturn) {a : ℕ} {z : ℂ}
    (hz : r.iterate a z ∈ finiteChart.source) :
    sphereFinite (r.finiteIterate a z) = r.iterate a z :=
  finiteChart.left_inv hz

private theorem finiteChart_sphereFinite (z : ℂ) :
    finiteChart (sphereFinite z) = z := rfl

private theorem iterate_comm (r : RtCylDataSpec.CylinderReturn) (a b : ℕ) (z : S) :
    (r.affineMap.map.val^[a]) ((r.affineMap.map.val^[b]) z) =
      (r.affineMap.map.val^[b]) ((r.affineMap.map.val^[a]) z) := by
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm a b]

private theorem chart_inverseChart (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) (y : ℝ)
    (hd : C.step r y ≠ 0) (z : ℂ) :
    C.chart r y (C.inverseChart r y z) = z := by
  unfold RtCylDataSpec.CylinderData.chart RtCylDataSpec.CylinderData.inverseChart
  field_simp
  ring

private theorem inverseChart_chart (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) (y : ℝ)
    (hd : C.step r y ≠ 0) (u : ℂ) :
    C.inverseChart r y (C.chart r y u) = u := by
  unfold RtCylDataSpec.CylinderData.chart RtCylDataSpec.CylinderData.inverseChart
  field_simp
  ring

/-- Returning by the long iterate places the smaller disk inside the disk
where proper returns have been excluded. -/
private theorem isolated_of_noShortReturn (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) (y δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ / 3 ≤ 100) (hτ : C.τ ≤ δ / 3) (hd : C.step r y ≠ 0)
    (hlong : CylinderStopLongReturnBound r C.τ (C.center y))
    (hno : NoShortReturn r C y δ) :
    IsolatedUpTo r.affineMap.map.val r.h
      ((sphereFinite ∘ C.chart r y) '' ball (0 : ℂ) (δ / 3)) := by
  have hmaps : ∀ u ∈ ball (0 : ℂ) (δ / 3), ∃ v ∈ ball (0 : ℂ) δ,
      r.iterate r.h (C.chart r y u) = sphereFinite (C.chart r y v) := by
    intro u hu
    have hu' : ‖u‖ < δ / 3 := mem_ball_zero_iff.mp hu
    obtain ⟨hfinit, hb⟩ := hlong u (mem_closedBall_zero_iff.mpr (hu'.le.trans hδ'))
    change ‖r.finiteIterate r.h (C.chart r y u) - C.chart r y u‖ ≤ C.τ * ‖C.step r y‖ at hb
    let v := C.inverseChart r y (r.finiteIterate r.h (C.chart r y u))
    have hv' : ‖v - u‖ ≤ C.τ := by
      have heq : C.step r y * (v - u) =
          r.finiteIterate r.h (C.chart r y u) - C.chart r y u := by
        have he := chart_inverseChart r C y hd (r.finiteIterate r.h (C.chart r y u))
        change C.chart r y v = _ at he
        unfold RtCylDataSpec.CylinderData.chart at he ⊢
        linear_combination he
      rw [← heq, norm_mul] at hb
      exact le_of_mul_le_mul_left (by simpa [mul_comm] using hb) (norm_pos_iff.mpr hd)
    refine ⟨v, mem_ball_zero_iff.mpr ?_, ?_⟩
    · calc
        ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le ..
        _ < δ := by linarith
    · rw [chart_inverseChart r C y hd]
      exact (iterate_sphereFinite r hfinit).symm
  refine ⟨lt_trans r.times.1 r.times.2, ?_⟩
  intro i j hij hjh
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨u, hu, rfl⟩, hx⟩ ⟨_, ⟨v, hv, rfl⟩, hy⟩
  have he := congrArg (r.affineMap.map.val^[r.h - i]) (hy.trans hx.symm)
  simp only [Function.comp_apply, ← iterate_add_apply] at he
  have h₁ : r.h - i + j = (j - i) + r.h := by omega
  have h₂ : r.h - i + i = r.h := by omega
  rw [h₁, h₂, iterate_add_apply] at he
  obtain ⟨u', hu', eu⟩ := hmaps u hu
  obtain ⟨v', hv', ev⟩ := hmaps v hv
  change (r.affineMap.map.val^[j - i]) (r.iterate r.h (C.chart r y v)) =
    r.iterate r.h (C.chart r y u) at he
  rw [eu, ev] at he
  exact hno (j - i) (by omega) (by omega) v' hv' u' hu' he

private def normalizedPrefix (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) (y : ℝ) (a : ℕ)
    (u : ℂ) : ℂ :=
  C.inverseChart r y (r.finiteIterate a (C.chart r y u))

private theorem prefix_univalent (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) (y : ℝ)
    (a : ℕ) (ha : a ≤ r.h) (hd : C.step r y ≠ 0) {R : ℝ} (hR : 0 < R)
    (hsize : ‖C.step r y‖ * R ≤ r.radius (C.center y)) :
    MapsTo (r.iterate a ∘ C.chart r y) (ball 0 R) finiteChart.source ∧
      DiskSpec.UnivalentOn (ball 0 R) (normalizedPrefix r C y a) := by
  have hρ : 0 < r.radius (C.center y) :=
    (mul_pos (norm_pos_iff.mpr hd) hR).trans_le hsize
  obtain ⟨hfinite, huni⟩ := iterateUnivalenceRadius_prefix_univalent
    r.affineMap.map r.h r.affineMap.degree_ge_two r.affineMap.infinity_critical
    (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) (C.center y) hρ a ha
  have hmap : MapsTo (C.chart r y) (ball 0 R)
      (DiskSpec.disk (C.center y) (r.radius (C.center y))) := by
    intro u hu
    have hu' := mem_ball_zero_iff.mp hu
    change dist (C.center y + C.step r y * u) (C.center y) < _
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
    exact (mul_lt_mul_of_pos_left hu' (norm_pos_iff.mpr hd)).trans_le hsize
  have hpoly : Differentiable ℂ (C.chart r y) :=
    (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
  have hinv : Differentiable ℂ (C.inverseChart r y) :=
    (differentiable_id.sub (differentiable_const _)).div_const _
  have hhol : DifferentiableOn ℂ (r.finiteIterate a) (DiskSpec.disk (C.center y)
      (r.radius (C.center y))) := fun z hz => (huni.1.2 z hz).differentiableWithinAt
  have hdiff : DifferentiableOn ℂ (normalizedPrefix r C y a) (ball 0 R) :=
    hinv.differentiableOn.comp (hhol.comp hpoly.differentiableOn hmap) (mapsTo_univ ..)
  refine ⟨hfinite.comp hmap, ⟨⟨isOpen_ball, fun z hz =>
    (hdiff z hz).differentiableAt (isOpen_ball.mem_nhds hz)⟩, ?_⟩⟩
  intro u hu v hv he
  have he' := congrArg (C.chart r y) he
  simp only [normalizedPrefix, chart_inverseChart r C y hd] at he'
  have hr := huni.2 (hmap hu) (hmap hv) he'
  simpa only [inverseChart_chart r C y hd] using congrArg (C.inverseChart r y) hr

private theorem prefix_sphere (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData) {y : ℝ} {a : ℕ}
    (hd : C.step r y ≠ 0) {u : ℂ}
    (hu : r.iterate a (C.chart r y u) ∈ finiteChart.source) :
    r.iterate a (C.chart r y u) = sphereFinite (C.chart r y (normalizedPrefix r C y a u)) := by
  rw [normalizedPrefix, chart_inverseChart r C y hd]
  exact (iterate_sphereFinite r hu).symm

/-- A secant close to one controls the derivative at its base point. -/
private theorem derivative_at_base {D T : ℂ} {e b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ 1 / 2) (hT : ‖T - 1‖ ≤ e) (hD : ‖T / D - 1‖ ≤ b)
    (hD' : D ≠ 0) : ‖D - 1‖ ≤ 2 * (e + b) := by
  have hprod : (T / D - 1) * D = T - D := by field_simp
  have hTD : ‖T - D‖ ≤ b * ‖D‖ := by
    rw [← hprod, norm_mul]
    gcongr
  have h₁ : ‖D - 1‖ ≤ b * ‖D‖ + e := by
    calc
      ‖D - 1‖ = ‖(D - T) + (T - 1)‖ := by congr 1; ring
      _ ≤ ‖D - T‖ + ‖T - 1‖ := norm_add_le ..
      _ ≤ _ := by rw [norm_sub_rev D T]; gcongr
  have h₂ : ‖D‖ ≤ ‖D - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (D - 1) (1 : ℂ)
  have h₃ : b * ‖D‖ ≤ (1 / 2 : ℝ) * ‖D - 1‖ + b := by
    calc
      _ ≤ b * (‖D - 1‖ + 1) := mul_le_mul_of_nonneg_left h₂ hb
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hb') (norm_nonneg (D - 1))]
  linarith

/-- Convert a complex derivative bound into a bound on the change of
displacement along any chord of a disk. -/
private theorem displacement_variation {Q : ℂ → ℂ} {R e : ℝ}
    (hQ : DifferentiableOn ℂ Q (ball 0 R))
    (hder : ∀ z ∈ ball (0 : ℂ) R, ‖deriv Q z - 1‖ ≤ e)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) R) (hv : v ∈ ball (0 : ℂ) R) :
    ‖(Q v - v) - (Q u - u)‖ ≤ e * ‖v - u‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℂ => Q z - z) (fun z hz => ((hQ z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).sub differentiableAt_id) ?_ (convex_ball ..) hu hv
  intro z hz
  have hd := ((hQ z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub
    (hasDerivAt_id z)
  change HasDerivAt (fun z : ℂ => Q z - z) _ z at hd
  rw [hd.deriv]
  exact hder z hz

private theorem secant_estimate {Q G : ℂ → ℂ} {u η : _}
    (hη : (0 : ℝ) ≤ η) (hη' : η ≤ 1 / 100000)
    (hu : ‖G u - (u + 1)‖ ≤ η)
    (hv : ‖G (Q u) - (Q u + 1)‖ ≤ η)
    (hcomm : Q (G u) = G (Q u)) :
    G u ≠ u ∧ ‖(Q (G u) - Q u) / (G u - u) - 1‖ ≤ 4 * η := by
  have he₁ : ‖(G u - u) - 1‖ ≤ η := by simpa only [sub_add_eq_sub_sub] using hu
  have he₂ : ‖(G (Q u) - Q u) - 1‖ ≤ η := by simpa only [sub_add_eq_sub_sub] using hv
  have hlow : 1 / 2 ≤ ‖G u - u‖ := by
    have he' := norm_add_le (1 - (G u - u)) (G u - u)
    rw [sub_add_cancel, norm_one, norm_sub_rev (1 : ℂ) (G u - u)] at he'
    linarith
  have hne : G u - u ≠ 0 := fun h => by norm_num [h] at hlow
  refine ⟨sub_ne_zero.mp hne, ?_⟩
  rw [hcomm, div_sub_one hne, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
  calc
    _ = ‖((G (Q u) - Q u) - 1) - ((G u - u) - 1)‖ := by congr 1; ring
    _ ≤ 2 * η := by linarith [norm_sub_le ((G (Q u) - Q u) - 1) ((G u - u) - 1)]
    _ ≤ _ := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hlow)]

private theorem prefix_derivative_of_return
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {y R K η : ℝ} {a : ℕ} {u : ℂ}
    (hR : 40 ≤ R) (hK : 0 < K) (hKR : K * (20 / R) ≤ 1 / 100000)
    (hKoebe : ∀ (f : ℂ → ℂ) (c : ℂ) (s : ℝ), 0 < s →
      DiskSpec.UnivalentOn (DiskSpec.disk c s) f →
      ∀ z ∈ closedBall c (s / 2), ∀ w ∈ closedBall c (s / 2),
        ‖deriv f z / deriv f w - 1‖ ≤ K * (‖z - w‖ / s) ∧
        (z ≠ w → ‖((f z - f w) / (z - w)) / deriv f w - 1‖ ≤ K * (‖z - w‖ / s)))
    (ha : a ≤ r.h) (hd : C.step r y ≠ 0) (hscale : ‖C.step r y‖ * R ≤ r.radius (C.center y))
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 100000)
    (hG : ∀ v ∈ closedBall (0 : ℂ) 4, ‖normalizedPrefix r C y r.k v - (v + 1)‖ ≤ η)
    (hu : ‖u‖ ≤ 4) (hQu : ‖normalizedPrefix r C y a u‖ ≤ 4) :
    ∀ z ∈ ball (0 : ℂ) 10,
      ‖deriv (normalizedPrefix r C y a) z - 1‖ ≤ 8 * η + 4 * (K * (20 / R)) := by
  let Q := normalizedPrefix r C y a
  let G := normalizedPrefix r C y r.k
  have hRpos : 0 < R := by linarith
  obtain ⟨hQf, hQuv⟩ := prefix_univalent r C y a ha hd hRpos hscale
  obtain ⟨hGf, _⟩ := prefix_univalent r C y r.k r.times.2.le hd hRpos hscale
  have hG₁ : ‖G u - (u + 1)‖ ≤ η := hG u (mem_closedBall_zero_iff.mpr hu)
  have hG₂ : ‖G (Q u) - (Q u + 1)‖ ≤ η := hG (Q u) (mem_closedBall_zero_iff.mpr hQu)
  have hGu : ‖G u‖ ≤ 6 := by
    calc
      ‖G u‖ = ‖(G u - (u + 1)) + (u + 1)‖ := by rw [sub_add_cancel]
      _ ≤ ‖G u - (u + 1)‖ + ‖u + 1‖ := norm_add_le ..
      _ ≤ 6 := by linarith [norm_add_le u (1 : ℂ), (norm_one : ‖(1 : ℂ)‖ = 1)]
  have hcomm : Q (G u) = G (Q u) := by
    have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have hGuR : G u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have hQuR : Q u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
    have eq := iterate_comm r a r.k (sphereFinite (C.chart r y u))
    change (r.affineMap.map.val^[a]) (r.iterate r.k (C.chart r y u)) =
      (r.affineMap.map.val^[r.k]) (r.iterate a (C.chart r y u)) at eq
    rw [prefix_sphere r C hd (hGf huR), prefix_sphere r C hd (hQf huR)] at eq
    change r.iterate a (C.chart r y (G u)) = r.iterate r.k (C.chart r y (Q u)) at eq
    exact congrArg (C.inverseChart r y ∘ finiteChart) eq
  obtain ⟨hne, hsec⟩ := secant_estimate hη hη' hG₁ hG₂ hcomm
  let D := deriv Q u
  let T := (Q (G u) - Q u) / (G u - u)
  have huB : u ∈ closedBall (0 : ℂ) (R / 2) := mem_closedBall_zero_iff.mpr (by linarith)
  have hGuB : G u ∈ closedBall (0 : ℂ) (R / 2) := mem_closedBall_zero_iff.mpr (by linarith)
  have hsmall (v : ℂ) (hv : ‖v‖ ≤ 10) : K * (‖v - u‖ / R) ≤ K * (20 / R) := by
    gcongr
    linarith [norm_sub_le v u]
  have hratio : ‖T / D - 1‖ ≤ K * (20 / R) :=
    ((hKoebe Q 0 R hRpos hQuv (G u) hGuB u huB).2 hne).trans (hsmall _ (by linarith))
  have hD : D ≠ 0 := by
    intro he
    have hb := hratio.trans hKR
    rw [he, div_zero, zero_sub, norm_neg, norm_one] at hb
    norm_num at hb
  have hbase := derivative_at_base (by positivity : 0 ≤ K * (20 / R))
    (hKR.trans (by norm_num)) hsec hratio hD
  have hDnorm : ‖D‖ ≤ 2 := by
    have h := norm_add_le (D - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  have hzB : z ∈ closedBall (0 : ℂ) (R / 2) := mem_closedBall_zero_iff.mpr (by linarith)
  have hr := (hKoebe Q 0 R hRpos hQuv z hzB u huB).1 |>.trans (hsmall z hz'.le)
  change ‖deriv Q z / D - 1‖ ≤ _ at hr
  have heq : (deriv Q z / D - 1) * D = deriv Q z - D := by field_simp
  have hdif : ‖deriv Q z - D‖ ≤ (K * (20 / R)) * 2 := by
    rw [← heq, norm_mul]
    gcongr
  change ‖deriv Q z - 1‖ ≤ _
  calc
    _ = ‖(deriv Q z - D) + (D - 1)‖ := by congr 1; ring
    _ ≤ _ := by linarith [norm_add_le (deriv Q z - D) (D - 1)]

/-- Invert a fixed normalized window at the images of the smaller disk. -/
private theorem local_lift {X Q : ℂ → ℂ} {η : ℝ}
    (hη : η ≤ 1 / 100000)
    (hX : DifferentiableOn ℂ X (ball 0 10))
    (hXi : InjOn X (closedBall 0 8))
    (hX₀ : X 0 = 0)
    (hXval : ∀ v ∈ closedBall (0 : ℂ) 8, ‖X v - v‖ ≤ η)
    (hXder : ∀ v ∈ ball (0 : ℂ) 8, ‖deriv X v - 1‖ ≤ η)
    (hQ : DifferentiableOn ℂ Q (ball 0 10))
    (hQder : ∀ v ∈ ball (0 : ℂ) 10, ‖deriv Q v - 1‖ ≤ 1 / 1000)
    (hQ₀ : ‖Q 0‖ < 1 / 10) :
    ∃ V : ℂ → ℂ, DifferentiableOn ℂ V (ball 0 2) ∧
      ∀ u ∈ ball (0 : ℂ) 2, X (V u) = Q (X u) ∧
        ‖(V u - u) - Q 0‖ ≤ 1 / 200 ∧ ‖V u - u‖ < 1 / 4 := by
  have hXdiff {v : ℂ} (hv : v ∈ ball (0 : ℂ) 8) : DifferentiableAt ℂ X v :=
    (hX v (ball_subset_ball (by norm_num) hv)).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hv))
  have hXnz {v : ℂ} (hv : v ∈ ball (0 : ℂ) 8) : deriv X v ≠ 0 := by
    have hb := hXder v hv
    intro hz
    rw [hz, zero_sub, norm_neg, norm_one] at hb
    linarith
  have hXC : DiffContOnCl ℂ X (ball (0 : ℂ) 8) :=
    DiffContOnCl.mk_ball (hX.mono (ball_subset_ball (by norm_num)))
      (hX.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  have him : ball (0 : ℂ) 3 ⊆ X '' closedBall (0 : ℂ) 8 := by
    have hb := hXC.ball_subset_image_closedBall (ε := 6) (by norm_num) (fun z hz => ?_) ?_
    · norm_num [hX₀] at hb
      exact hb
    · have hz' : ‖z‖ = 8 := by simpa using mem_sphere.mp hz
      have hval := hXval z (mem_closedBall_zero_iff.mpr hz'.le)
      have he := norm_sub_le z (X z)
      rw [norm_sub_rev z (X z)] at he
      rw [hX₀, sub_zero]
      have he' := norm_add_le (z - X z) (X z)
      rw [sub_add_cancel, norm_sub_rev z (X z)] at he'
      linarith
    · by_contra hc
      have he : X =ᶠ[𝓝 (0 : ℂ)] (fun _ : ℂ => X 0) := by
        change ∀ᶠ x in 𝓝 (0 : ℂ), X x = X 0
        simpa only [not_frequently, not_not] using hc
      exact hXnz (mem_ball_self (by norm_num)) (he.deriv_eq.trans (deriv_const _ _))
  let U := invFunOn X (closedBall 0 8)
  let V := U ∘ Q ∘ X
  have hXsmall {u : ℂ} (hu : u ∈ ball (0 : ℂ) 2) : ‖X u‖ < 5 / 2 := by
    have h := hXval u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
    have he := norm_add_le (X u - u) u
    rw [sub_add_cancel] at he
    linarith [mem_ball_zero_iff.mp hu]
  have hdata : ∀ u ∈ ball (0 : ℂ) 2, V u ∈ ball 0 8 ∧ X (V u) = Q (X u) ∧
        ‖(V u - u) - Q 0‖ ≤ 1 / 200 ∧ ‖V u - u‖ < 1 / 4 := by
    intro u hu
    have hXu := hXsmall hu
    have hXu₁ : X u ∈ ball (0 : ℂ) 10 := mem_ball_zero_iff.mpr (by linarith)
    have hdisp := displacement_variation hQ hQder (mem_ball_self (by norm_num)) hXu₁
    simp only [sub_zero] at hdisp
    have hval := hXval u (ball_subset_closedBall (ball_subset_ball (by norm_num) hu))
    have hQXu : Q (X u) ∈ ball (0 : ℂ) 3 := by
      apply mem_ball_zero_iff.mpr
      have he := norm_add_le (Q (X u) - X u - Q 0) (X u + Q 0)
      have he' : Q (X u) - X u - Q 0 + (X u + Q 0) = Q (X u) := by ring
      rw [he'] at he
      linarith [norm_add_le (X u) (Q 0)]
    obtain ⟨w, hw, he⟩ := him hQXu
    have hVclosed : V u ∈ closedBall (0 : ℂ) 8 := invFunOn_mem ⟨w, hw, he⟩
    have hVeq : X (V u) = Q (X u) := invFunOn_eq ⟨w, hw, he⟩
    have hVerr := hXval _ hVclosed
    have hB : ‖(V u - u) - Q 0‖ ≤ 1 / 200 := by
      have he' : V u - u - Q 0 =
          (V u - X (V u)) + ((Q (X u) - X u - Q 0) + (X u - u)) := by rw [hVeq]; ring
      rw [he']
      have hT := norm_add_le (V u - X (V u)) ((Q (X u) - X u - Q 0) + (X u - u))
      rw [norm_sub_rev (V u) (X (V u))] at hT
      linarith [norm_add_le (Q (X u) - X u - Q 0) (X u - u)]
    have hclose : ‖V u - u‖ < 1 / 4 := by
      have he' := norm_add_le (V u - u - Q 0) (Q 0)
      rw [sub_add_cancel] at he'
      linarith
    refine ⟨mem_ball_zero_iff.mpr ?_, hVeq, hB, hclose⟩
    have h := norm_add_le (V u - u) u
    rw [sub_add_cancel] at h
    linarith [mem_ball_zero_iff.mp hu]
  refine ⟨V, ?_, fun u hu => (hdata u hu).2⟩
  intro u hu
  obtain ⟨hv, hEq, _, _⟩ := hdata u hu
  have hs : HasStrictDerivAt X (deriv X (V u)) (V u) :=
    ((hX.analyticOnNhd isOpen_ball (V u) (ball_subset_ball (by norm_num) hv)).contDiffAt
      (n := (1 : WithTop ℕ∞))).hasStrictDerivAt (by norm_num)
  have hleft : ∀ᶠ v in 𝓝 (V u), U (X v) = v :=
    mem_of_superset (isOpen_ball.mem_nhds hv) fun v hv =>
      hXi.leftInvOn_invFunOn (ball_subset_closedBall hv)
  have hi := (hs.to_local_left_inverse (hXnz hv) hleft).hasDerivAt.differentiableAt
  rw [hEq] at hi
  have hq := (hQ (X u) (mem_ball_zero_iff.mpr (lt_trans (hXsmall hu) (by norm_num)))).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_trans (hXsmall hu) (by norm_num))))
  exact (hi.comp u (hq.comp u (hXdiff (ball_subset_ball (by norm_num) hu)))).differentiableWithinAt

private def horizontalMean (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, B (z + (x : ℂ))

private theorem horizontal_segment_mem {c z : ℂ} (hz : z ∈ ball c (1 / 2))
    {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : z + (x : ℂ) ∈ ball c 2 := by
  rw [uIcc_of_le (by norm_num)] at hx
  have he : ‖(x : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hx.1] using hx.2
  apply mem_ball_iff_norm.mpr
  have h := norm_add_le (z - c) (x : ℂ)
  have hr : z + (x : ℂ) - c = z - c + (x : ℂ) := by ring
  rw [hr]
  linarith [mem_ball_iff_norm.mp hz]

/-- On the smaller disk, integrate a primitive along the horizontal segment.
The period relation annihilates the derivative of the primitive difference. -/
private theorem horizontalMean_eq {B : ℂ → ℂ} {c : ℂ}
    (hB : DifferentiableOn ℂ B (ball c 2))
    (hperiod : ∀ z ∈ ball c (1 / 2), B (z + 1) = B z)
    {z : ℂ} (hz : z ∈ ball c (1 / 2)) :
    horizontalMean B z = horizontalMean B c := by
  obtain ⟨A, hA⟩ := hB.isExactOn_ball
  have hA₁ (v : ℂ) (hv : v ∈ ball c (1 / 2)) : v + 1 ∈ ball c 2 := by
    simpa using horizontal_segment_mem hv (right_mem_uIcc (a := (0 : ℝ)) (b := 1))
  have hA₀ (v : ℂ) (hv : v ∈ ball c (1 / 2)) : v ∈ ball c 2 :=
    ball_subset_ball (by norm_num) hv
  have hdiff (v : ℂ) (hv : v ∈ ball c (1 / 2)) :
      HasDerivAt (fun z : ℂ => A (z + 1) - A z) 0 v := by
    have h₁ := (hA (v + 1) (hA₁ v hv)).comp v ((hasDerivAt_id v).add_const 1)
    have h₂ := hA v (hA₀ v hv)
    have hh := h₁.sub h₂
    change HasDerivAt (fun z : ℂ => A (z + 1) - A z) (B (v + 1) * 1 - B v) v at hh
    simpa only [mul_one, hperiod v hv, sub_self] using hh
  have hmean (v : ℂ) (hv : v ∈ ball c (1 / 2)) :
      horizontalMean B v = A (v + 1) - A v := by
    have hd (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x : ℝ => A (v + (x : ℂ))) (B (v + (x : ℂ))) x := by
      have h := (hA (v + (x : ℂ)) (horizontal_segment_mem hv hx)).comp
        (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_add v)
      simpa only [Function.comp_apply, id_eq, mul_one] using h.comp_ofReal (z := x)
    have hc : ContinuousOn (fun x : ℝ => B (v + (x : ℂ))) (uIcc 0 1) :=
      hB.continuousOn.comp (by fun_prop) (fun x hx => horizontal_segment_mem hv hx)
    simpa only [horizontalMean, Complex.ofReal_zero, Complex.ofReal_one, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hc : c ∈ ball c (1 / 2) := mem_ball_self (by norm_num)
  rw [hmean z hz, hmean c hc]
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun v : ℂ => A (v + 1) - A v) (C := 0)
    (fun v hv => (hdiff v hv).differentiableAt) (fun v hv => by rw [(hdiff v hv).deriv, norm_zero])
    (convex_ball c _) hc hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))

private theorem horizontalMean_close {B : ℂ → ℂ} {c b : ℂ}
    (hB : DifferentiableOn ℂ B (ball c 2))
    (hb : ∀ z ∈ ball c 2, ‖B z - b‖ ≤ 1 / 200) :
    ‖horizontalMean B c - b‖ ≤ 1 / 200 := by
  have hc : c ∈ ball c (1 / 2) := mem_ball_self (by norm_num)
  have hc' : ContinuousOn (fun x : ℝ => B (c + (x : ℂ))) (uIcc 0 1) :=
    hB.continuousOn.comp (by fun_prop) (fun x hx => horizontal_segment_mem hc hx)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (fun x hx => hb (c + (x : ℂ)) (horizontal_segment_mem hc (uIoc_subset_uIcc hx)))
  rw [intervalIntegral.integral_sub hc'.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  simpa [horizontalMean] using h

private theorem lift_in_window
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {y η : ℝ} {a : ℕ}
    (hy : y ∈ C.heights.withEnds) (hd : C.step r y ≠ 0) (hη : η ≤ 1 / 100000)
    (hwin : FixedCylinderWindows r C η)
    (hQ : DifferentiableOn ℂ (normalizedPrefix r C y a) (ball 0 10))
    (hQfin : MapsTo (r.iterate a ∘ C.chart r y) (ball 0 10) finiteChart.source)
    (hQder : ∀ z ∈ ball (0 : ℂ) 10, ‖deriv (normalizedPrefix r C y a) z - 1‖ ≤ 1 / 1000)
    (hQ₀ : ‖normalizedPrefix r C y a 0‖ < 1 / 10) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (C.graph y) 2) ∧
      ∀ z ∈ ball (C.graph y) 2,
        r.iterate a (C.W z) = sphereFinite (C.W (L z)) ∧
        ‖(L z - z) - normalizedPrefix r C y a 0‖ ≤ 1 / 200 ∧ ‖L z - z‖ < 1 / 4 := by
  let c := C.graph y
  let X := fun u : ℂ => C.inverseChart r y (C.W (c + u))
  obtain ⟨⟨hW, hwindows⟩, hval, hder, _, _⟩ := hwin
  obtain ⟨hdom, hWinj⟩ := hwindows y hy
  have hadd {u : ℂ} {R : ℝ} (hu : u ∈ closedBall (0 : ℂ) R) :
      c + u ∈ closedBall c R := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hu
  have hsub {z : ℂ} {R : ℝ} (hz : z ∈ ball c R) :
      z - c ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
  have hXd (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) 10) :
      HasDerivAt X (deriv C.W (c + u) / C.step r y) u := by
    have hW' := (hW.2 _ (hdom (hadd hu))).hasDerivAt
    have ht' := (hasDerivAt_id u).const_add c
    have he := (((hW'.comp u ht').sub_const (C.center y)).div_const (C.step r y))
    simpa only [X, RtCylDataSpec.CylinderData.inverseChart, Function.comp_apply, id_eq, mul_one] using he
  have hX₀ : X 0 = 0 := by
    simp [X, c, RtCylDataSpec.CylinderData.inverseChart, RtCylDataSpec.CylinderData.center]
  have hXin : InjOn X (closedBall 0 8) := by
    intro u hu v hv h
    have he := congrArg (C.chart r y) h
    simp only [X, chart_inverseChart r C y hd] at he
    exact add_left_cancel (hWinj (hadd (closedBall_subset_closedBall (by norm_num) hu))
      (hadd (closedBall_subset_closedBall (by norm_num) hv)) he)
  obtain ⟨V, hV, hVdata⟩ := local_lift hη
    (fun u hu => (hXd u (ball_subset_closedBall hu)).differentiableAt.differentiableWithinAt)
    hXin hX₀
    (fun u hu => hval y hy u (closedBall_subset_closedBall (by norm_num) hu))
    (fun u hu => by
      have hu' := ball_subset_closedBall (ball_subset_ball (by norm_num : (8 : ℝ) ≤ 10) hu)
      rw [(hXd u hu').deriv]
      exact hder y hy u hu')
    hQ hQder hQ₀
  let L := fun z : ℂ => c + V (z - c)
  refine ⟨L, ?_, ?_⟩
  · intro z hz
    have hVd := (hV _ (hsub hz)).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
    exact ((differentiableAt_const _).add (hVd.comp z (differentiableAt_id.sub
      (differentiableAt_const _)))).differentiableWithinAt
  · intro z hz
    obtain ⟨he, herr, hclose⟩ := hVdata (z - c) (hsub hz)
    have hzc : c + (z - c) = z := by ring
    have hL : L z - z = V (z - c) - (z - c) := by dsimp [L]; ring
    rw [hL]
    refine ⟨?_, herr, hclose⟩
    have heW := congrArg (C.chart r y) he
    simp only [X, chart_inverseChart r C y hd] at heW
    change C.W (L z) = C.chart r y (normalizedPrefix r C y a (X (z - c))) at heW
    have hinput : C.chart r y (X (z - c)) = C.W z := by
      simp [X, chart_inverseChart r C y hd, hzc]
    have hxball : X (z - c) ∈ ball (0 : ℂ) 10 := by
      have h := hval y hy (z - c)
        (ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 10) (hsub hz)))
      change ‖X (z - c) - (z - c)‖ ≤ η at h
      have he' := norm_add_le (X (z - c) - (z - c)) (z - c)
      rw [sub_add_cancel] at he'
      exact mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hsub hz)])
    rw [heW, ← prefix_sphere r C hd (hQfin hxball), hinput]

private def shortLift (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    (a : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ v : ℂ, r.iterate a (C.W z) = sphereFinite (C.W v) ∧ ‖v - z‖ < 1 / 4
    then Classical.choose h else z

private theorem shortLift_eq
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {y : ℝ} {a : ℕ} {z v : ℂ}
    (hWinj : InjOn C.W (closedBall (C.graph y) 10))
    (hz : z ∈ ball (C.graph y) 2)
    (he : r.iterate a (C.W z) = sphereFinite (C.W v)) (hv : ‖v - z‖ < 1 / 4) :
    shortLift r C a z = v := by
  have hex : ∃ v : ℂ, r.iterate a (C.W z) = sphereFinite (C.W v) ∧ ‖v - z‖ < 1 / 4 :=
    ⟨v, he, hv⟩
  rw [shortLift, dite_eq_left hex]
  obtain ⟨he', hv'⟩ := Classical.choose_spec hex
  have hmem {w : ℂ} (hw : ‖w - z‖ < 1 / 4) : w ∈ closedBall (C.graph y) 10 := by
    apply mem_closedBall_iff_norm.mpr
    have he' := norm_add_le (w - z) (z - C.graph y)
    rw [sub_add_sub_cancel] at he'
    linarith [mem_ball_iff_norm.mp hz]
  exact hWinj (hmem hv') (hmem hv) (OnePoint.coe_injective (he'.symm.trans he))

private theorem compatibility
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {y η : ℝ} {a : ℕ} (hy : y ∈ C.heights.withEnds) (hwin : FixedCylinderWindows r C η)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (ball (C.graph y) 2))
    (hLdata : ∀ z ∈ ball (C.graph y) 2,
        r.iterate a (C.W z) = sphereFinite (C.W (L z)) ∧
        ‖(L z - z) - normalizedPrefix r C y a 0‖ ≤ 1 / 200 ∧ ‖L z - z‖ < 1 / 4) :
    let B := fun z => shortLift r C a z - z
    DifferentiableOn ℂ B (ball (C.graph y) 2) ∧
    (∀ z ∈ ball (C.graph y) 2, ‖B z - normalizedPrefix r C y a 0‖ ≤ 1 / 200) ∧
    (∀ z ∈ ball (C.graph y) (1 / 2), B (z + 1) = B z) := by
  obtain ⟨⟨_, hWin⟩, _, _, htrans, _⟩ := hwin
  have hInj := (hWin y hy).2
  have heq : EqOn (shortLift r C a) L (ball (C.graph y) 2) :=
    fun z hz => shortLift_eq r C hInj hz (hLdata z hz).1 (hLdata z hz).2.2
  refine ⟨(hL.congr heq).sub differentiable_id.differentiableOn, ?_, ?_⟩
  · intro z hz
    simpa only [heq hz] using (hLdata z hz).2.1
  · intro z hz
    have hz₂ := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 2) hz
    have hz₁ : z + 1 ∈ ball (C.graph y) 2 := by
      simpa using horizontal_segment_mem hz (right_mem_uIcc (a := (0 : ℝ)) (b := 1))
    have hLz : L z ∈ ball (C.graph y) 9 := by
      apply mem_ball_iff_norm.mpr
      have h := norm_add_le (L z - z) (z - C.graph y)
      rw [sub_add_sub_cancel] at h
      linarith [(hLdata z hz₂).2.2, mem_ball_iff_norm.mp hz]
    have hcomm := iterate_comm r a r.k (sphereFinite (C.W z))
    change (r.affineMap.map.val^[a]) (r.iterate r.k (C.W z)) =
      (r.affineMap.map.val^[r.k]) (r.iterate a (C.W z)) at hcomm
    rw [(htrans y hy z (ball_subset_ball (by norm_num) hz₂)).2.2,
      (hLdata z hz₂).1] at hcomm
    change r.iterate a (C.W (z + 1)) = r.iterate r.k (C.W (L z)) at hcomm
    rw [(htrans y hy (L z) hLz).2.2] at hcomm
    have hs : shortLift r C a (z + 1) = L z + 1 :=
      shortLift_eq r C hInj hz₁ hcomm (by simpa using (hLdata z hz₂).2.2)
    change shortLift r C a (z + 1) - (z + 1) = shortLift r C a z - z
    rw [hs, heq hz₂]
    ring

/-- A local invariant within a uniform error of the normalized displacement
keeps a small displacement small on the full connected height interval. -/
private theorem propagate_mean {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {b m : Y → ℂ} (hb : Continuous b)
    (hlocal : ∀ y, ‖b y‖ < 1 / 10 → (∀ᶠ v in 𝓝 y, m v = m y))
    (hclose : ∀ y, ‖b y‖ < 1 / 10 → ‖m y - b y‖ ≤ 1 / 200)
    {y₀ : Y} (hy₀ : ‖b y₀‖ < 1 / 40) :
    ∀ y, ‖b y‖ < 1 / 15 := by
  let E : Set Y := {y | ‖b y‖ < 1 / 10 ∧ m y = m y₀}
  have hsmall : ∀ y ∈ E, ‖b y‖ < 1 / 15 := by
    intro y hy
    obtain ⟨hy, hm⟩ := hy
    have h₁ := hclose y hy
    rw [hm, norm_sub_rev] at h₁
    have h₂ := hclose y₀ (by linarith)
    have h₃ := norm_add_le (b y - m y₀) (m y₀ - b y₀)
    rw [sub_add_sub_cancel] at h₃
    have h₄ := norm_add_le (b y - b y₀) (b y₀)
    rw [sub_add_cancel] at h₄
    linarith
  have hop : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, hm⟩
    have h := hb.norm.continuousAt (x := y).eventually (gt_mem_nhds hy)
    filter_upwards [h, hlocal y hy] with v hv hv'
    exact ⟨hv, hv'.trans hm⟩
  have hcl : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    by_cases hy' : (1 / 15 : ℝ) < ‖b y‖
    · have h := hb.norm.continuousAt (x := y).eventually (lt_mem_nhds hy')
      filter_upwards [h] with v hv
      exact fun hE => (not_lt_of_ge (hsmall v hE).le) hv
    · have hy'' : ‖b y‖ < 1 / 10 := by linarith [le_of_not_gt hy']
      have hne : m y ≠ m y₀ := fun h => hy ⟨hy'', h⟩
      filter_upwards [hlocal y hy''] with v hv
      exact fun hE => hne (hv.symm.trans hE.2)
  have hE : IsClopen E := ⟨hcl, hop⟩
  have hall := hE.eq_univ ⟨y₀, by exact ⟨by linarith, rfl⟩⟩
  intro y
  exact hsmall y (hall ▸ mem_univ y)

private theorem height_preconnected (C : RtCylDataSpec.CylinderData) :
    IsPreconnected C.heights.withEnds := by
  apply Set.OrdConnected.isPreconnected
  rw [ordConnected_iff]
  intro x hx y hy _ z hz
  exact ⟨hx.1.trans (EReal.coe_le_coe hz.1), (EReal.coe_le_coe hz.2).trans hy.2⟩

private theorem continuousOn_graph
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    (h : CylinderGraph r C) : ContinuousOn C.graph C.heights.withEnds := by
  have hx := h.2.2.2.1.continuousOn
  exact (Complex.continuous_ofReal.comp_continuousOn hx).add
    ((Complex.continuous_ofReal.comp continuous_id).continuousOn.mul continuousOn_const)

private theorem continuousOn_center
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {η : ℝ} (h : CylinderGraph r C) (hw : FixedCylinderWindows r C η) :
    ContinuousOn C.center C.heights.withEnds :=
  (show ContinuousOn C.W C.windowDomain from
    fun z hz => (hw.1.1.2 z hz).continuousAt.continuousWithinAt).comp (continuousOn_graph r C h)
      (fun y hy => (hw.1.2 y hy).1 (mem_closedBall_self (by norm_num)))

private theorem continuousOn_prefix_center
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    {η : ℝ} (h : CylinderGraph r C) (hw : FixedCylinderWindows r C η)
    (hρ : ∀ y ∈ C.heights.withEnds, 0 < r.radius (C.center y))
    {a : ℕ} (ha : a ≤ r.h) :
    ContinuousOn (fun y => normalizedPrefix r C y a 0) C.heights.withEnds := by
  have hc := continuousOn_center r C h hw
  have hdiff (i : ℕ) (hi : i ≤ r.h) :
      ContinuousOn (fun y => r.finiteIterate i (C.center y)) C.heights.withEnds := by
    intro y hy
    have hU := (iterateUnivalenceRadius_prefix_univalent r.affineMap.map r.h
      r.affineMap.degree_ge_two r.affineMap.infinity_critical
      (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) (C.center y) (hρ y hy) i hi).2
    exact (hU.1.2 _ (mem_ball_self (hρ y hy))).continuousAt.comp_continuousWithinAt (hc y hy)
  have hd : ContinuousOn (C.step r) C.heights.withEnds := (hdiff r.k r.times.2.le).sub hc
  have hne : ∀ y ∈ C.heights.withEnds, C.step r y ≠ 0 := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact fun y hy => (h y hy).2.2
  change ContinuousOn (fun y =>
    (r.finiteIterate a (C.center y + C.step r y * 0) - C.center y) / C.step r y) _
  simp only [mul_zero, add_zero]
  exact ((hdiff a ha).sub hc).div hd hne

private theorem initial_margin
    (r : RtCylDataSpec.CylinderReturn) (C : RtCylDataSpec.CylinderData)
    (hcenter : C.center 0 = r.p)
    (hk : r.iterate r.k (C.center 0) ∈ finiteChart.source)
    (hd : C.step r 0 ≠ 0)
    (hinit : RtTwoSpec.EarlierReturnDisplacement r.affineMap.map.val r.h r.k r.p)
    {a : ℕ} (ha : 0 < a) (hah : a < r.h) :
    1 / 2 ≤ ‖normalizedPrefix r C 0 a 0‖ := by
  have hinit' : RtTwoSpec.EarlierReturnDisplacement r.affineMap.map.val r.h r.k (C.center 0) :=
    hcenter.symm ▸ hinit
  obtain ⟨q, hq, hb⟩ := hinit' a ha hah
  change r.iterate a (C.center 0) = sphereFinite q at hq
  have hq' : r.finiteIterate a (C.center 0) = q := by
    change finiteChart (r.iterate a (C.center 0)) = q
    rw [hq, finiteChart_sphereFinite]
  have he : RtTwoSpec.returnStep r.affineMap.map.val r.k (C.center 0) = C.step r 0 := by
    change OnePoint.elim (r.iterate r.k (C.center 0)) 0 (fun z => z - C.center 0) =
      C.step r 0
    rw [← iterate_sphereFinite r hk]
    rfl
  rw [he] at hb
  change _ ≤ ‖(r.finiteIterate a (C.center 0 + C.step r 0 * 0) - C.center 0) / C.step r 0‖
  rw [mul_zero, add_zero, hq', norm_div, le_div_iff₀ (norm_pos_iff.mpr hd)]
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hb

end RtPropagate

open RtPropagate

/-- The small-return exclusion propagates over all heights, giving both
the displacement margin and isolation of the smaller physical windows. -/
theorem propagateShortReturns : RtPropagateSpec.propagateShortReturns_type := by
  obtain ⟨K, hK, hKoebe⟩ := koebeHalfDiskQuotients
  let R : ℝ := 40 + 2000000 * K
  have hR : 40 ≤ R := by dsimp [R]; linarith
  have hRpos : 0 < R := by linarith
  have hKR : K * (20 / R) ≤ 1 / 100000 := by
    rw [← mul_div_assoc, div_le_iff₀ hRpos]
    dsimp [R]
    linarith
  let ε : ℝ := min (1 / 100000) R⁻¹
  have hε : 0 < ε := lt_min (by norm_num) (inv_pos.mpr hRpos)
  have he₁ : ε ≤ 1 / 100000 := min_le_left _ _
  have he₂ : ε * R ≤ 1 := by
    calc
      _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hRpos.le
      _ = 1 := inv_mul_cancel₀ hRpos.ne'
  refine ⟨1 / 1000, by norm_num, ε, hε, ?_⟩
  intro r C hgraph hwin hinitial hstop
  let Y := C.heights.withEnds
  have hzeroInterior : (0 : ℝ) ∈ C.heights.interior := hgraph.2.1
  have hzero : (0 : ℝ) ∈ Y := ⟨hzeroInterior.1.le, hzeroInterior.2.le⟩
  have hcenter : C.center 0 = r.p := by
    rcases hgraph with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    exact h
  have hgraphData : ∀ y ∈ Y, r.iterate r.k (C.center y) ∈ DiskSpec.finiteChart.source ∧
      C.step r y ≠ 0 := by
    rcases hgraph with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact fun y hy => (h y hy).2
  have hrho (y : ℝ) (hy : y ∈ Y) : 0 < r.radius (C.center y) :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr (hgraphData y hy).2).trans_le (hstop y hy).1) hε.le
  have hscale (y : ℝ) (hy : y ∈ Y) : ‖C.step r y‖ * R ≤ r.radius (C.center y) := by
    calc
      _ ≤ (ε * r.radius (C.center y)) * R := mul_le_mul_of_nonneg_right (hstop y hy).1 hRpos.le
      _ = (ε * R) * r.radius (C.center y) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₂ (hrho y hy).le
  have hpre (y : ℝ) (hy : y ∈ Y) (a : ℕ) (ha : a ≤ r.h) :
      MapsTo (r.iterate a ∘ C.chart r y) (ball 0 10) DiskSpec.finiteChart.source ∧
      DifferentiableOn ℂ (normalizedPrefix r C y a) (ball 0 10) := by
    obtain ⟨hf, hQ⟩ := prefix_univalent r C y a ha (hgraphData y hy).2 hRpos (hscale y hy)
    have hsub : ball (0 : ℂ) 10 ⊆ ball 0 R := ball_subset_ball (by linarith)
    exact ⟨hf.mono_left hsub, fun u hu => (hQ.1.2 u (hsub hu)).differentiableWithinAt⟩
  have hder (y : ℝ) (hy : y ∈ Y) (a : ℕ) (ha : a ≤ r.h) (u : ℂ)
      (hu : ‖u‖ ≤ 4) (hQu : ‖normalizedPrefix r C y a u‖ ≤ 4) :
      ∀ z ∈ ball (0 : ℂ) 10, ‖deriv (normalizedPrefix r C y a) z - 1‖ ≤ 1 / 1000 := by
    intro z hz
    have hd := prefix_derivative_of_return r C hR hK hKR hKoebe ha (hgraphData y hy).2
      (hscale y hy) hε.le he₁ (fun v hv => ((hstop y hy).2 v hv).2) hu hQu z hz
    linarith
  have hno (y : ℝ) (hy : y ∈ Y) : RtPropagateSpec.NoShortReturn r C y (1 / 1000) := by
    intro a ha hah u hu v hv he
    let b : Y → ℂ := fun w => normalizedPrefix r C w.val a 0
    let B : ℂ → ℂ := fun z => shortLift r C a z - z
    let m : Y → ℂ := fun w => horizontalMean B (C.graph w.val)
    have hmap := (hpre y hy a hah.le).1
    have hu' := mem_ball_zero_iff.mp hu
    have hv' := mem_ball_zero_iff.mp hv
    have hu₁ : u ∈ ball (0 : ℂ) 10 := mem_ball_zero_iff.mpr (by linarith)
    have heQ : normalizedPrefix r C y a u = v := by
      change C.inverseChart r y (DiskSpec.finiteChart (r.iterate a (C.chart r y u))) = v
      simpa only [Function.comp_apply, finiteChart_sphereFinite,
        inverseChart_chart r C y (hgraphData y hy).2] using
          congrArg (C.inverseChart r y ∘ DiskSpec.finiteChart) he
    have hQder := hder y hy a hah.le u (by linarith) (by rw [heQ]; linarith)
    have hvar := displacement_variation (hpre y hy a hah.le).2 hQder hu₁
      (mem_ball_self (by norm_num))
    rw [heQ, sub_zero, zero_sub, norm_neg] at hvar
    have hby : ‖b ⟨y, hy⟩‖ < 1 / 40 := by
      dsimp [b]
      have he' := norm_add_le (normalizedPrefix r C y a 0 - (v - u)) (v - u)
      rw [sub_add_cancel] at he'
      linarith [norm_sub_le v u]
    have : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp (height_preconnected C)
    have hb : Continuous b := continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_prefix_center r C hgraph hwin hrho hah.le)
    have hlocal (w : Y) (hw : ‖b w‖ < 1 / 10) :
        DifferentiableOn ℂ B (ball (C.graph w.val) 2) ∧
        (∀ z ∈ ball (C.graph w.val) 2, ‖B z - b w‖ ≤ 1 / 200) ∧
        (∀ z ∈ ball (C.graph w.val) (1 / 2), B (z + 1) = B z) := by
      have hDb := hder w.val w.property a hah.le 0 (by simp) (by change ‖b w‖ ≤ 4; linarith)
      obtain ⟨hp, hQ⟩ := hpre w.val w.property a hah.le
      obtain ⟨L, hL, hL'⟩ := lift_in_window r C w.property (hgraphData _ w.property).2
        he₁ hwin hQ hp hDb hw
      exact compatibility r C w.property hwin hL hL'
    have hgraphC : Continuous (fun w : Y => C.graph w.val) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_graph r C hgraph)
    have hconst (w : Y) (hw : ‖b w‖ < 1 / 10) : ∀ᶠ v in 𝓝 w, m v = m w := by
      have hevent := hgraphC.continuousAt (x := w).eventually
        (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
      filter_upwards [hevent] with v hv
      exact horizontalMean_eq (hlocal w hw).1 (hlocal w hw).2.2 hv
    have hmean (w : Y) (hw : ‖b w‖ < 1 / 10) : ‖m w - b w‖ ≤ 1 / 200 :=
      horizontalMean_close (hlocal w hw).1 (hlocal w hw).2.1
    have hsmall := propagate_mean hb hconst hmean hby (⟨0, hzero⟩ : Y)
    have hinit := initial_margin r C hcenter (hgraphData 0 hzero).1 (hgraphData 0 hzero).2
      hinitial ha hah
    change ‖normalizedPrefix r C 0 a 0‖ < 1 / 15 at hsmall
    linarith
  refine ⟨hno, ?_, fun _ hτ hlong y hy =>
    isolated_of_noShortReturn r C y _ (by norm_num) (by norm_num)
      hτ (hgraphData y hy).2 (hlong y hy) (hno y hy)⟩
  intro y hy a ha hah
  have hu : (0 : ℂ) ∈ ball (0 : ℂ) 10 := mem_ball_self (by norm_num)
  have hf := (hpre y hy a hah.le).1 hu
  have hchart : C.chart r y 0 = C.center y := by simp [RtCylDataSpec.CylinderData.chart]
  rw [Function.comp_apply, hchart] at hf
  refine ⟨hf, ?_⟩
  have hnorm : (1 / 1000 : ℝ) ≤ ‖normalizedPrefix r C y a 0‖ := by
    by_contra! hsmall
    exact hno y hy a ha hah 0 (mem_ball_self (by norm_num)) (normalizedPrefix r C y a 0)
      (mem_ball_zero_iff.mpr hsmall) (prefix_sphere r C (hgraphData y hy).2 (hchart.symm ▸ hf))
  rw [normalizedPrefix, RtCylDataSpec.CylinderData.inverseChart, hchart, norm_div] at hnorm
  exact (le_div_iff₀ (norm_pos_iff.mpr (hgraphData y hy).2)).mp hnorm

end YeChenII
