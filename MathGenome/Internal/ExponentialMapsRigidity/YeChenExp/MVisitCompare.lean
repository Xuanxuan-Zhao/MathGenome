import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVisitCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.Analysis.Normed.Affine.AddTorsor
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MObstruction

noncomputable section

open Function Set Metric
open scoped ENNReal Topology

namespace YeChenExp

private theorem visit_iterate_add (c : ℂ) (j k : ℕ) (x : ℂ) :
    (f c)^[j + k] x = (f c)^[j] ((f c)^[k] x) :=
  Function.iterate_add_apply _ _ _ _

private theorem visit_iterate_differentiable (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((f c)^[n]) :=
  fun x => (hasDerivAt_iterate c n x).differentiableAt

private theorem visit_deriv_pos {c : ℂ} (hc : c ≠ 0) (n : ℕ) (x : ℂ) :
    0 < ‖deriv ((f c)^[n]) x‖ := by
  rw [(hasDerivAt_iterate c n x).deriv]
  exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr
    (fun j _ => iterate_ne_zero hc (Nat.succ_pos j) x))

private theorem visit_D_succ (c : ℂ) (n : ℕ) :
    ‖D c (n + 1)‖ = ‖a c (n + 1)‖ * ‖D c n‖ := by
  have h := (hasDerivAt_f c (a c n)).comp 0
    ((visit_iterate_differentiable c n 0).hasDerivAt)
  have he : (f c ∘ (f c)^[n]) = (f c)^[n + 1] := by
    rw [iterate_succ']
  rw [show f c (a c n) = a c (n + 1) by
    change _ = (f c)^[n + 1] 0
    rw [iterate_succ_apply']
    rfl] at h
  rw [he] at h
  exact congrArg norm h.deriv |>.trans (norm_mul _ _)

private theorem visit_inverse_deriv {F g : ℂ → ℂ} {U : Set ℂ} {w : ℂ}
    (hU : IsOpen U) (hw : w ∈ U) (hg : DifferentiableAt ℂ g w)
    (hF : DifferentiableAt ℂ F (g w)) (hr : RightInvOn g F U) :
    ‖deriv F (g w)‖ * ‖deriv g w‖ = 1 := by
  have he : (F ∘ g) =ᶠ[𝓝 w] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hw, hr⟩
  have hd := (hF.hasDerivAt.comp w hg.hasDerivAt).congr_of_eventuallyEq he.symm
  have hn := congrArg norm (hd.deriv.symm.trans (hasDerivAt_id w).deriv)
  simpa only [norm_mul, norm_one] using hn

private theorem visit_univalent_prefix {c : ℂ} {U : Set ℂ} (hU : IsOpen U)
    {i j : ℕ} (hij : i ≤ j) (h : InjOn ((f c)^[j]) U) :
    Specs.YeChenExp.Base.UnivalentOn U ((f c)^[i]) := by
  refine ⟨⟨hU, fun z _ => visit_iterate_differentiable c i z⟩, ?_⟩
  intro x hx y hy hxy
  apply h hx hy
  rw [← Nat.sub_add_cancel hij, visit_iterate_add, visit_iterate_add, hxy]

private theorem visit_glue_inverse {c : ℂ} (hc : c ≠ 0) {j : ℕ}
    {y v : ℂ} {δ t R : ℝ} (hδt : δ < t) (hv : v ∈ ball y t)
    (hR : 0 < R) {G H : ℂ → ℂ}
    (hG : Specs.YeChenExp.Base.UnivalentOn (ball y t) G)
    (hH : Specs.YeChenExp.Base.UnivalentOn (ball v R) H)
    (hrG : RightInvOn G ((f c)^[j]) (ball y t))
    (hrH : RightInvOn H ((f c)^[j]) (ball v R)) (hmark : G v = H v) :
    ∃ g : ℂ → ℂ, Specs.YeChenExp.Base.UnivalentOn (ball y δ ∪ ball v R) g ∧
      RightInvOn g ((f c)^[j]) (ball y δ ∪ ball v R) ∧
      EqOn g G (ball y δ) ∧ EqOn g H (ball v R) := by
  classical
  let A := ball y t
  let B := ball v R
  have he : EqOn G H (A ∩ B) := by
    apply MarkedLog.iterate_lifts_eqOn hc j
      (((convex_ball y t).inter (convex_ball v R)).isPreconnected)
      (show v ∈ A ∩ B from ⟨hv, mem_ball_self hR⟩)
    · exact ContinuousOn.mono (fun x hx => (hG.1.2 x hx).continuousAt.continuousWithinAt :
          ContinuousOn G A) inter_subset_left
    · exact ContinuousOn.mono (fun x hx => (hH.1.2 x hx).continuousAt.continuousWithinAt :
          ContinuousOn H B) inter_subset_right
    · exact fun x hx => (hrG hx.1).trans (hrH hx.2).symm
    · exact hmark
  let g := piecewise B H G
  have hgB : EqOn g H B := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hgA : EqOn g G A := by
    intro x hx
    by_cases hb : x ∈ B
    · exact (hgB hb).trans (he ⟨hx, hb⟩).symm
    · exact piecewise_eq_of_notMem _ _ _ hb
  have hsub : ball y δ ⊆ A := ball_subset_ball hδt.le
  have hr : RightInvOn g ((f c)^[j]) (ball y δ ∪ B) := by
    rintro x (hx | hx)
    · rw [hgA (hsub hx)]
      exact hrG (hsub hx)
    · rw [hgB hx]
      exact hrH hx
  refine ⟨g, ⟨⟨isOpen_ball.union isOpen_ball, ?_⟩, ?_⟩, hr, hgA.mono hsub, hgB⟩
  · rintro x (hx | hx)
    · exact (hG.1.2 x (hsub hx)).congr_of_eventuallyEq
        (hgA.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hx)))
    · exact (hH.1.2 x hx).congr_of_eventuallyEq
        (hgB.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  · intro x hx z hz hxz
    rw [← hr hx, ← hr hz, hxz]

private theorem visit_secant_upper {g : ℂ → ℂ} {z w : ℂ} {C : ℝ}
    (h : z ≠ w → ‖(g w - g z) / (w - z)‖ ≤ C) :
    ‖g w - g z‖ ≤ C * dist w z := by
  by_cases hz : z = w
  · subst w
    simp
  · have hw : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
    simpa only [norm_div, div_le_iff₀ hw, dist_eq_norm] using h hz

/-- Apply disk distortion twice, using a common point on the segment. -/
private theorem visit_segment_distortion {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {g : ℂ → ℂ} {v y : ℂ} {δ : ℝ}, 0 < δ → dist v y = δ →
        Specs.YeChenExp.Base.UnivalentOn (ball y δ ∪ ball v (η * δ)) g →
        segment ℝ v y ⊆ ball y δ ∪ ball v (η * δ) ∧
        (∀ w ∈ segment ℝ v y,
          ‖deriv g y‖ ≤ B * ‖deriv g w‖ ∧ ‖deriv g w‖ ≤ B * ‖deriv g y‖) ∧
        ‖g y - g v‖ ≤ B * (δ * ‖deriv g y‖) ∧
        (∀ w ∈ closedBall v (η * δ / 2),
          ‖g w - g v‖ ≤ B * ‖deriv g v‖ * dist w v) := by
  let q := 1 - η / 2
  obtain ⟨_, C₁, _, hC₁, h₁⟩ := koebe_twoPoint q (by dsimp [q]; linarith)
    (by dsimp [q]; linarith)
  obtain ⟨_, C₂, _, hC₂, h₂⟩ := koebe_twoPoint (1 / 2) (by norm_num) (by norm_num)
  let B := 1 + C₁ + C₂ + C₁ * C₂ + C₂ * (C₂ * C₁)
  have hc12 : 0 ≤ C₁ * C₂ := by positivity
  have hc221 : 0 ≤ C₂ * (C₂ * C₁) := by positivity
  have hb₁ : C₁ ≤ B := by dsimp [B]; nlinarith
  have hb₂ : C₂ ≤ B := by dsimp [B]; nlinarith
  have hb₁₂ : C₁ * C₂ ≤ B := by dsimp [B]; linarith
  refine ⟨B, by dsimp [B]; nlinarith, ?_⟩
  intro g v y δ hδ hdist hg
  let W := AffineMap.lineMap v y (η / 2)
  have hvy : v ≠ y := by
    intro he
    simp [he] at hdist
    linarith
  have hp₁ : 0 < η * δ := mul_pos hη hδ
  have hp₂ : q * δ < δ := by
    simpa using mul_lt_mul_of_pos_right (show q < 1 by dsimp [q]; linarith) hδ
  have hp₃ : η * δ / 2 < η * δ := by linarith
  have ha : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (AffineMap.lineMap v y t) v = t * δ ∧
      dist (AffineMap.lineMap v y t) y = (1 - t) * δ := by
    intro t ht
    rw [dist_lineMap_left, dist_lineMap_right, hdist, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact ⟨rfl, rfl⟩
  obtain ⟨hWv, hWy⟩ := ha (η / 2) ⟨by linarith, by linarith⟩
  have hWy' : W ∈ closedBall y (q * δ) := mem_closedBall.mpr (le_of_eq hWy)
  have hWv' : W ∈ closedBall v (η * δ / 2) := mem_closedBall.mpr
    (le_of_eq (hWv.trans (by ring)))
  have hy' : y ∈ closedBall y (q * δ) :=
    mem_closedBall_self (mul_nonneg (by dsimp [q]; linarith) hδ.le)
  have hv' : v ∈ closedBall v (η * δ / 2) := mem_closedBall_self (by positivity)
  have hyw := h₁ g y δ hδ
    ⟨⟨isOpen_ball, fun z hz => hg.1.2 z (Or.inl hz)⟩, hg.2.mono subset_union_left⟩
  have hvw := h₂ g v (η * δ) hp₁
    ⟨⟨isOpen_ball, fun z hz => hg.1.2 z (Or.inr hz)⟩, hg.2.mono subset_union_right⟩
  simp only [one_div_mul_eq_div] at hvw
  have hvL : ∀ w ∈ closedBall v (η * δ / 2),
      ‖g w - g v‖ ≤ C₂ * ‖deriv g v‖ * dist w v := by
    intro w hw
    exact visit_secant_upper (fun h => ((hvw v hv' w hw).2 h).2)
  have hyW := (hyw y hy' W hWy').1.2
  have hvW := (hvw W hWv' v hv').1.2
  have hW_y := (hyw W hWy' y hy').1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    rintro w ⟨t, ht, rfl⟩
    obtain ⟨hdv, hdy⟩ := ha t ht
    by_cases h : t ≤ η / 2
    · exact Or.inr (mem_ball.mpr (by rw [hdv]; nlinarith))
    · exact Or.inl (mem_ball.mpr (by rw [hdy]; nlinarith))
  · rw [segment_eq_image_lineMap]
    rintro w ⟨t, ht, rfl⟩
    obtain ⟨hdv, hdy⟩ := ha t ht
    by_cases h : t ≤ η / 2
    · have hw : AffineMap.lineMap v y t ∈ closedBall v (η * δ / 2) :=
        mem_closedBall.mpr (by rw [hdv]; nlinarith)
      constructor
      · calc
          _ ≤ C₁ * ‖deriv g W‖ := hW_y
          _ ≤ (C₁ * C₂) * ‖deriv g (AffineMap.lineMap v y t)‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hvw _ hw W hWv').1.2 hC₁.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hb₁₂ (norm_nonneg _)
      · calc
          _ ≤ C₂ * ‖deriv g W‖ := (hvw W hWv' _ hw).1.2
          _ ≤ (C₁ * C₂) * ‖deriv g y‖ := by
            rw [mul_comm C₁ C₂, mul_assoc]
            exact mul_le_mul_of_nonneg_left hyW hC₂.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hb₁₂ (norm_nonneg _)
    · have hw : AffineMap.lineMap v y t ∈ closedBall y (q * δ) :=
        mem_closedBall.mpr (by rw [hdy]; dsimp [q]; nlinarith)
      exact ⟨(hyw _ hw y hy').1.2.trans
        (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _)),
        (hyw y hy' _ hw).1.2.trans (mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _))⟩
  · have hsec := visit_secant_upper (fun h => ((hyw y hy' W hWy').2 h).2)
    have hvsec := hvL W hWv'
    rw [hWy] at hsec
    rw [hWv] at hvsec
    have hcomp : ‖deriv g v‖ ≤ C₂ * C₁ * ‖deriv g y‖ := by
      rw [mul_assoc]
      exact hvW.trans (mul_le_mul_of_nonneg_left hyW hC₂.le)
    calc
      ‖g y - g v‖ ≤ ‖g y - g W‖ + ‖g W - g v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₁ * ‖deriv g y‖ * ((1 - η / 2) * δ) +
          C₂ * (C₂ * C₁ * ‖deriv g y‖) * (η / 2 * δ) := by
        rw [norm_sub_rev (g y)]
        exact add_le_add hsec (hvsec.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcomp hC₂.le) (by positivity)))
      _ ≤ B * (δ * ‖deriv g y‖) := by
        calc
          _ ≤ C₁ * ‖deriv g y‖ * δ + C₂ * (C₂ * C₁ * ‖deriv g y‖) * δ := by
            gcongr
            all_goals nlinarith
          _ = (C₁ + C₂ * (C₂ * C₁)) * (δ * ‖deriv g y‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith) (by positivity)
  · intro w hw
    exact (hvL w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _)) dist_nonneg)


private theorem visit_restrict_univalent {g : ℂ → ℂ} {U V : Set ℂ}
    (hg : Specs.YeChenExp.Base.UnivalentOn U g) (hV : IsOpen V) (h : V ⊆ U) :
    Specs.YeChenExp.Base.UnivalentOn V g :=
  ⟨⟨hV, fun x hx => hg.1.2 x (h hx)⟩, hg.2.mono h⟩

private theorem visit_centered_inverse {c : ℂ} {j : ℕ} {R S : ℝ}
    (hR : 0 < R) (h : S ≤ R * ‖D c j‖ / 4)
    (hF : Specs.YeChenExp.Base.UnivalentOn (ball 0 R) ((f c)^[j])) :
    ∃ H : ℂ → ℂ, Specs.YeChenExp.Base.UnivalentOn (ball (a c j) S) H ∧
      RightInvOn H ((f c)^[j]) (ball (a c j) S) ∧ H (a c j) = 0 := by
  let F := (f c)^[j]
  have hzero : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsub : ball (a c j) S ⊆ F '' ball 0 R :=
    (ball_subset_ball h).trans (quarter F 0 R hR hF)
  have hdom : D12Complex.IsDomain (ball (0 : ℂ) R) :=
    ⟨⟨0, hzero⟩, isOpen_ball, (convex_ball 0 R).isPreconnected⟩
  obtain ⟨H, hh, _⟩ := D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
    (ball 0 R) F hdom hF.1 hF.2
  have hinj : InjOn H (F '' ball 0 R) := hh.2.2.2.2.2.injOn
  exact ⟨H, ⟨⟨isOpen_ball, fun z hz => hh.2.1.2 z (hsub hz)⟩, hinj.mono hsub⟩,
    hh.2.2.2.2.2.mono hsub, hh.2.2.2.2.1 hzero⟩

private theorem visit_iterate_comp_norm {c : ℂ} {g₀ g : ℂ → ℂ} {U : Set ℂ}
    {x : ℂ} {n : ℕ} (hU : IsOpen U) (hx : x ∈ U)
    (hg₀ : DifferentiableAt ℂ g₀ x) (he : EqOn g ((f c)^[n] ∘ g₀) U) :
    ‖deriv g x‖ = ‖deriv ((f c)^[n]) (g₀ x)‖ * ‖deriv g₀ x‖ := by
  have hd := ((visit_iterate_differentiable c n (g₀ x)).hasDerivAt.comp x
    hg₀.hasDerivAt).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (hU.mem_nhds hx))
  rw [hd.deriv, norm_mul]

private theorem visit_iterate_deriv_succ (c : ℂ) (n : ℕ) (x : ℂ) :
    ‖deriv ((f c)^[n + 1]) x‖ =
      ‖(f c)^[n + 1] x‖ * ‖deriv ((f c)^[n]) x‖ := by
  have h := (hasDerivAt_f c ((f c)^[n] x)).comp x
    ((visit_iterate_differentiable c n x).hasDerivAt)
  rw [← iterate_succ' (f c) n, ← iterate_succ_apply' (f c) n x] at h
  rw [h.deriv, norm_mul]

private theorem visit_segment_point {g : ℂ → ℂ} {v y : ℂ} {U : Set ℂ}
    {δ r γ η B K : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hγ : 0 < γ)
    (hγ₁ : γ ≤ η / 2) (hγ₂ : γ * (B * K) ≤ 1 / 2)
    (hB : 0 < B) (hdist : dist v y = δ)
    (hseg : segment ℝ v y ⊆ U) (hg : Specs.YeChenExp.Base.UnivalentOn U g)
    (hv : g v = 0) (hy : r ≤ ‖g y‖)
    (hDv : δ * ‖deriv g v‖ ≤ K * r)
    (hlip : ∀ w ∈ closedBall v (η * δ / 2),
      ‖g w - g v‖ ≤ B * ‖deriv g v‖ * dist w v) :
    ∃ z ∈ segment ℝ v y, z ∈ closedBall y ((1 - γ) * δ) ∧
      ‖g z‖ = r / 2 ∧ γ * δ ≤ ‖z - v‖ := by
  have hcont : ContinuousOn (fun z => ‖g z‖) (segment ℝ v y) :=
    (fun z hz => (hg.1.2 z (hseg hz)).continuousAt.continuousWithinAt.norm)
  obtain ⟨z, hz, hgz⟩ := (convex_segment (𝕜 := ℝ) v y).isPreconnected.intermediate_value
    (left_mem_segment ℝ v y) (right_mem_segment ℝ v y) hcont
      (show r / 2 ∈ Icc ‖g v‖ ‖g y‖ by rw [hv, norm_zero]; exact ⟨by linarith, by linarith⟩)
  change ‖g z‖ = r / 2 at hgz
  have hgap : γ * δ ≤ dist z v := by
    by_contra! hsmall
    have hzv : z ∈ closedBall v (η * δ / 2) := mem_closedBall.mpr
      (hsmall.le.trans (by nlinarith only [mul_le_mul_of_nonneg_right hγ₁ hδ.le]))
    have hb := hlip z hzv
    rw [hv, sub_zero, hgz] at hb
    have hpos : 0 < B * ‖deriv g v‖ :=
      pos_of_mul_pos_left (by linarith only [hb, hr]) dist_nonneg
    have hlt := mul_lt_mul_of_pos_left hsmall hpos
    have hbound := mul_le_mul_of_nonneg_left hDv (show 0 ≤ B * γ by positivity)
    have hbound' := mul_le_mul_of_nonneg_right hγ₂ hr.le
    nlinarith only [hb, hlt, hbound, hbound']
  have hsum : dist z v + dist z y = δ := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [dist_lineMap_left, dist_lineMap_right, hdist, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
  exact ⟨z, hz, mem_closedBall.mpr (by linarith only [hgap, hsum]),
    hgz, by simpa only [dist_eq_norm] using hgap⟩

set_option maxHeartbeats 800000 in
/-- Compare the derivatives on the glued inverse and find a point whose return
has modulus half the record scale. -/
theorem compare_obstructed_visits :
    Specs.YeChenExp.MVisitCompare.compare_obstructed_visits_type := by
  intro c μ Γ hreg hΓ
  have hc : c ≠ 0 := hreg.1.1
  obtain ⟨s₀, ε, A, C₀, C₄, hs₀, hε, hA, hC₀, _, hob⟩ := earlier_visit_from_obstruction c μ Γ hreg hΓ
  let κ := A / 4
  have hκ : 0 < κ := by positivity
  let H := κ / 8
  have hH : 0 < H := by dsimp [H]; positivity
  let η := min 1 (H / (2 * C₀))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηC : η * C₀ ≤ H / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * C₀ by positivity)).mp
      (min_le_right (1 : ℝ) (H / (2 * C₀)))
    linarith only [h]
  obtain ⟨B, hB₁, hdistort⟩ := visit_segment_distortion hη hη₁
  have hB : 0 < B := by linarith
  let K := 4 * C₀
  have hK : 0 < K := by positivity
  let γ := min (η / 2) (1 / (2 * (B * K)))
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγη : γ ≤ η / 2 := min_le_left _ _
  have hγ₁ : γ ≤ 1 := by linarith
  have hγK : γ * (B * K) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (B * K) by positivity)).mp
      (min_le_right (η / 2) (1 / (2 * (B * K))))
    linarith only [h]
  obtain ⟨T, V, hT, hV, hkoebe⟩ := koebe_twoPoint (1 - γ) (by linarith) (by linarith)
  let Dlo := 1 / (B * (2 * C₀))
  let Dhi := B * K / A
  let Ilo := T * A / (2 * (B * (B * K)))
  let Ihi := (V * (2 * C₀)) * (B * B) / 2
  have hDlo : 0 < Dlo := by positivity
  have hDhi : 0 < Dhi := by positivity
  have hIlo : 0 < Ilo := by positivity
  have hIhi : 0 < Ihi := by positivity
  let L := min A (min H (min B⁻¹ (min Dlo (min γ Ilo))))
  let C := max C₀ (max B (max K (max Dhi (max (V * (2 * C₀)) (max Ihi (B * (B * K)))))))
  have hL : 0 < L := by dsimp [L]; positivity
  have hLA : L ≤ A := min_le_left _ _
  have hLH : L ≤ H := (min_le_right _ _).trans (min_le_left _ _)
  have hLB : L ≤ B⁻¹ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLD : L ≤ Dlo := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hLγ : L ≤ γ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hLI : L ≤ Ilo := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hCB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : K ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCD : Dhi ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCV : V * (2 * C₀) ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hCI : Ihi ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))
  have hCa : B * (B * K) ≤ C := by
    dsimp only [C]
    simp only [le_max_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))
  refine ⟨s₀, ε, L, C, hs₀, hε, hL, hC₀.trans_le hCC₀, ?_⟩
  intro s hs hs'
  obtain ⟨p₀, hp₀, hfirst, hrEq, hrs, hrs', hp⟩ := hob s hs hs'
  let r := (b c p₀).toReal
  have hr : 0 < r := (mul_pos hA hs).trans_le hrs
  refine ⟨p₀, hp₀, hfirst, hrEq,
    (mul_le_mul_of_nonneg_right hLA hs.le).trans hrs, hrs', ?_⟩
  intro hsmall
  obtain ⟨p, d, hp₁, hpp₀, hd₁, hdp, _, hmp, _, hrp, hpa, δ, hδ, hδ₁,
    hδA, hδC, hrad, g₀, G, t, v, hδt, hg₀, hG, hGe, hvδ, hGv, hvk, _, hkDp,
    hkHalf, hmk, hrk, hka⟩ := hp hsmall
  let k := p - d
  let y := a c (p - 1)
  change v = a c (k - 1) at hvk
  subst v
  let v := a c (k - 1)
  change 1 - C₄ * ‖D c p₀‖ ≤ ‖D c k‖ / ‖D c p‖ at hkDp
  change δ ≤ C₀ * ‖D c p‖ at hδC
  change A * ‖D c p‖ ≤ δ at hδA
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hd₀ : d ≤ p₀ := hdp.le.trans hpp₀
  have hkd : k - 1 + d = p - 1 := by dsimp [k]; omega
  have hy₀ : y ∈ ball y δ := mem_ball_self hδ
  have hvDist : dist v y = δ := mem_sphere.mp hvδ
  have hvt : v ∈ ball y t := by rw [mem_ball, hvDist]; exact hδt
  have haₚ : ‖a c p‖ ≤ 2 * r := by
    change 0 < 2 * r - ‖a c p‖ at hmp
    linarith only [hmp]
  have haₖ : ‖a c k‖ ≤ 2 * r := by
    change 0 < 2 * r - ‖a c k‖ at hmk
    linarith only [hmk]
  have hkp : ‖D c p‖ / 2 ≤ ‖D c k‖ := by
    have hDp : 0 < ‖D c p‖ := visit_deriv_pos hc p 0
    have h := (le_div_iff₀ hDp).mp (hkHalf.trans hkDp)
    linarith only [h]
  have hDk : 0 < ‖D c k‖ := visit_deriv_pos hc k 0
  have hDprev (n : ℕ) (hn : 1 ≤ n) :
      ‖D c n‖ = ‖a c n‖ * ‖D c (n - 1)‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    simpa only [Nat.sub_add_cancel hn] using visit_D_succ c (n - 1)
  have hg₀U : Specs.YeChenExp.Base.UnivalentOn (ball y δ) g₀ := hg₀.1
  have hg₀y : g₀ y = 0 := hg₀.2.2
  have hg₀R : RightInvOn g₀ ((f c)^[p - 1]) (ball y δ) := hg₀.2.1
  have hQeq : δ * ‖deriv g₀ y‖ * ‖D c p‖ = δ * ‖a c p‖ := by
    have hi := visit_inverse_deriv isOpen_ball hy₀ (hg₀U.1.2 y hy₀)
      (visit_iterate_differentiable c (p - 1) (g₀ y)) hg₀R
    rw [hg₀y] at hi
    change ‖D c (p - 1)‖ * ‖deriv g₀ y‖ = 1 at hi
    rw [hDprev p hp₁]
    linear_combination (δ * ‖a c p‖) * hi
  have hDp : 0 < ‖D c p‖ := visit_deriv_pos hc p 0
  have hQlo : A * r ≤ δ * ‖deriv g₀ y‖ := by
    apply le_of_mul_le_mul_right _ hDp
    rw [hQeq]
    calc
      _ = (A * ‖D c p‖) * r := by ring
      _ ≤ δ * ‖a c p‖ := mul_le_mul hδA (hrp.trans hpa) hr.le hδ.le
  have hQhi : δ * ‖deriv g₀ y‖ ≤ (2 * C₀) * r := by
    apply le_of_mul_le_mul_right _ hDp
    rw [hQeq]
    calc
      _ ≤ (C₀ * ‖D c p‖) * (2 * r) :=
        mul_le_mul hδC haₚ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- The quarter theorem on the marked inverse also supplies the forward disk.
  have hpreimage : ball 0 (κ * r) ⊆ g₀ '' ball y δ := by
    apply Subset.trans _ (quarter g₀ y δ hδ hg₀U)
    rw [hg₀y]
    apply ball_subset_ball
    dsimp [κ]
    linarith only [hQlo]
  have hpU : Specs.YeChenExp.Base.UnivalentOn (ball 0 (κ * r)) ((f c)^[p - 1]) := by
    refine ⟨⟨isOpen_ball, fun w _ => visit_iterate_differentiable c (p - 1) w⟩, ?_⟩
    rintro x hx w hw he
    obtain ⟨u, hu, rfl⟩ := hpreimage hx
    obtain ⟨v, hv, rfl⟩ := hpreimage hw
    rw [hg₀R hu, hg₀R hv] at he
    rw [he]
  have hkU : Specs.YeChenExp.Base.UnivalentOn (ball 0 (κ * r)) ((f c)^[k - 1]) :=
    visit_univalent_prefix isOpen_ball (by dsimp [k]; omega) hpU.2
  have hkR : H * ‖D c k‖ ≤ κ * r * ‖D c (k - 1)‖ / 4 := by
    rw [hDprev k hk]
    dsimp [H]
    have h := mul_le_mul_of_nonneg_right haₖ
      (show 0 ≤ κ * ‖D c (k - 1)‖ by positivity)
    nlinarith only [h]
  obtain ⟨J, hJU, hJR, hJv⟩ := visit_centered_inverse (mul_pos hκ hr) hkR hkU
  have hGcenter : (f c)^[k - 1] (a c d) = y := by
    change (f c)^[k - 1] ((f c)^[d] 0) = _
    rw [← visit_iterate_add, hkd]
    rfl
  have hGU : Specs.YeChenExp.Base.UnivalentOn (ball y t) G := hGcenter ▸ hG.1
  have hGR : RightInvOn G ((f c)^[k - 1]) (ball y t) := hGcenter ▸ hG.2.1
  obtain ⟨g, hg, hgR, hge, hgj⟩ := visit_glue_inverse hc hδt hvt (mul_pos hH hDk)
    hGU hJU hGR hJR (hGv.trans hJv.symm)
  let U := ball y δ ∪ ball v (H * ‖D c k‖)
  have hgv : g v = 0 := (hgj (mem_ball_self (mul_pos hH hDk))).trans hJv
  have hgEq : EqOn g ((f c)^[d] ∘ g₀) (ball y δ) := hge.trans hGe
  have hgy : g y = a c d := by
    rw [hgEq hy₀, comp_apply, hg₀y]
    rfl
  have hηδ : η * δ ≤ H * ‖D c k‖ := by
    have h₁ := mul_le_mul_of_nonneg_left hδC hη.le
    have h₂ := mul_le_mul_of_nonneg_right hηC (norm_nonneg (D c p))
    have h₃ := mul_le_mul_of_nonneg_left hkp hH.le
    nlinarith only [h₁, h₂, h₃]
  have hU' : ball y δ ∪ ball v (η * δ) ⊆ U :=
    union_subset_union Subset.rfl (ball_subset_ball hηδ)
  obtain ⟨hseg, hcmp, hsec, hlip⟩ := hdistort hδ hvDist
    (visit_restrict_univalent hg (isOpen_ball.union isOpen_ball) hU')
  have hvseg := left_mem_segment ℝ v y
  have hyseg := right_mem_segment ℝ v y
  have hdb : r ≤ (b c d).toReal :=
    ENNReal.toReal_mono (b_finite c (by omega)).ne (b_antitone c hd₀)
  have hdba : (b c d).toReal ≤ ‖a c d‖ := by
    have hb : b c d ≤ ENNReal.ofReal ‖a c d‖ :=
      Finset.inf_le (Finset.mem_Icc.mpr ⟨hd₁, le_rfl⟩)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb)
  have hgyv : ‖a c d‖ = ‖g y - g v‖ := by rw [hgv, hgy, sub_zero]
  have hElo : r ≤ B * (δ * ‖deriv g y‖) := hdb.trans (hdba.trans (hgyv.trans_le hsec))
  have hVeq : δ * ‖deriv g v‖ = δ * ‖a c k‖ / ‖D c k‖ := by
    have hi := visit_inverse_deriv hg.1.1 (hU' (hseg hvseg)) (hg.1.2 v (hU' (hseg hvseg)))
      (visit_iterate_differentiable c (k - 1) (g v)) hgR
    rw [hgv] at hi
    change ‖D c (k - 1)‖ * ‖deriv g v‖ = 1 at hi
    apply (eq_div_iff hDk.ne').mpr
    rw [hDprev k hk]
    linear_combination δ * ‖a c k‖ * hi
  have hVhi : δ * ‖deriv g v‖ ≤ K * r := by
    rw [hVeq, div_le_iff₀ hDk]
    have hδk : δ ≤ 2 * C₀ * ‖D c k‖ := by
      have h := mul_le_mul_of_nonneg_left hkp hC₀.le
      linarith only [h, hδC]
    calc
      δ * ‖a c k‖ ≤ (2 * C₀ * ‖D c k‖) * (2 * r) := by gcongr
      _ = K * r * ‖D c k‖ := by dsimp [K]; ring
  have hEhi : δ * ‖deriv g y‖ ≤ (B * K) * r := by
    have h := mul_le_mul_of_nonneg_left (hcmp v hvseg).1 hδ.le
    have h' := mul_le_mul_of_nonneg_left hVhi hB.le
    nlinarith only [h, h']
  have haUpper : ‖a c d‖ ≤ C * r := by
    calc
      ‖a c d‖ ≤ B * (δ * ‖deriv g y‖) := hgyv.trans_le hsec
      _ ≤ B * ((B * K) * r) := mul_le_mul_of_nonneg_left hEhi hB.le
      _ = (B * (B * K)) * r := by ring
      _ ≤ C * r := mul_le_mul_of_nonneg_right hCa hr.le
  have hEy : δ * ‖deriv g y‖ = ‖D c d‖ * (δ * ‖deriv g₀ y‖) := by
    rw [visit_iterate_comp_norm isOpen_ball hy₀ (hg₀U.1.2 y hy₀) hgEq, hg₀y]
    change δ * (‖D c d‖ * _) = _
    ring
  have hDdlo : Dlo ≤ ‖D c d‖ := by
    apply (div_le_iff₀ (show 0 < B * (2 * C₀) by positivity)).mpr
    apply le_of_mul_le_mul_right _ hr
    calc
      1 * r ≤ B * (δ * ‖deriv g y‖) := by simpa using hElo
      _ ≤ (‖D c d‖ * (B * (2 * C₀))) * r := by
        rw [hEy, show ‖D c d‖ * (B * (2 * C₀)) * r =
          B * (‖D c d‖ * ((2 * C₀) * r)) by ring]
        gcongr
  have hDdhi : ‖D c d‖ ≤ Dhi := by
    apply (le_div_iff₀ hA).mpr
    apply le_of_mul_le_mul_right _ hr
    calc
      _ = ‖D c d‖ * (A * r) := by ring
      _ ≤ ‖D c d‖ * (δ * ‖deriv g₀ y‖) := by gcongr
      _ ≤ _ := hEy ▸ hEhi
  have hdU : Specs.YeChenExp.Base.UnivalentOn (ball 0 (L * r)) ((f c)^[d]) :=
    visit_restrict_univalent (visit_univalent_prefix isOpen_ball (show d ≤ p - 1 by omega) hpU.2)
      isOpen_ball (ball_subset_ball (mul_le_mul_of_nonneg_right
        (hLH.trans (by dsimp [H]; linarith)) hr.le))
  have hLcmp : ∀ w ∈ segment ℝ v y, L * ‖deriv g y‖ ≤ ‖deriv g w‖ := by
    intro w hw
    apply (mul_le_mul_of_nonneg_right hLB (norm_nonneg _)).trans
    rw [mul_comm B⁻¹, ← div_eq_mul_inv]
    exact (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using (hcmp w hw).1)
  have hUfinal : ball y δ ∪ ball v (L * ‖D c k‖) ⊆ U :=
    union_subset_union Subset.rfl (ball_subset_ball
      (mul_le_mul_of_nonneg_right hLH (norm_nonneg _)))
  refine ⟨p, d, hd₁, hdp, hpp₀, δ, hδ, hδ₁,
    (mul_le_mul_of_nonneg_right hLA (norm_nonneg _)).trans hδA,
    hδC.trans (mul_le_mul_of_nonneg_right hCC₀ (norm_nonneg _)), hrad,
    g₀, g, hg₀, visit_restrict_univalent hg (isOpen_ball.union isOpen_ball) hUfinal,
    hgR.mono hUfinal, hgEq, hgv, hvδ,
    (fun w hw => ⟨hLcmp w hw, (hcmp w hw).2.trans
      (mul_le_mul_of_nonneg_right hCB (norm_nonneg _))⟩),
    hdb, hdba, hgyv, (hgyv.trans_le hsec).trans
      (mul_le_mul_of_nonneg_right hCB (by positivity)),
    ?_, ?_, hVeq, hVhi.trans (mul_le_mul_of_nonneg_right hCK hr.le),
    haUpper, hLD.trans hDdlo, hDdhi.trans hCD, hdU, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hLcmp v hvseg) hδ.le
  · have h := mul_le_mul_of_nonneg_left (hcmp v hvseg).2 hδ.le
    change δ * ‖deriv g v‖ ≤ C * (δ * ‖deriv g y‖)
    calc
      _ ≤ B * (δ * ‖deriv g y‖) := by linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB (by positivity)
  obtain ⟨z, hz, hzy, hgz, hzv⟩ := visit_segment_point hδ hr hγ hγη hγK
    hB hvDist (hseg.trans hU') hg hgv (hgy ▸ hdb.trans hdba) hVhi hlip
  have hzball : z ∈ ball y δ := closedBall_subset_ball
    (by nlinarith only [mul_pos hγ hδ]) hzy
  have hyq : y ∈ closedBall y ((1 - γ) * δ) :=
    mem_closedBall_self (mul_nonneg (sub_nonneg.mpr hγ₁) hδ.le)
  have hkz := hkoebe g₀ y δ hδ hg₀U y hyq z hzy
  have hx : ‖g₀ z‖ ≤ C * r := by
    have h := visit_secant_upper (fun h => (hkz.2 h).2)
    rw [hg₀y, sub_zero] at h
    calc
      _ ≤ V * ‖deriv g₀ y‖ * dist z y := h
      _ ≤ V * (δ * ‖deriv g₀ y‖) := by
        calc
          _ ≤ V * ‖deriv g₀ y‖ * δ :=
            mul_le_mul_of_nonneg_left (mem_ball.mp hzball).le (by positivity)
          _ = _ := by ring
      _ ≤ (V * (2 * C₀)) * r := by rw [mul_assoc]; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hCV hr.le
  have hfx : ‖(f c)^[d] (g₀ z)‖ = r / 2 := by
    rw [← hgz, hgEq hzball, comp_apply]
  let P := ‖deriv ((f c)^[d - 1]) (g₀ z)‖
  have hP : 0 < P := visit_deriv_pos hc _ _
  have hzprod : (δ * ‖deriv g z‖) * P⁻¹ = (r / 2) * (δ * ‖deriv g₀ z‖) := by
    have h := visit_iterate_deriv_succ c (d - 1) (g₀ z)
    rw [Nat.sub_add_cancel hd₁, hfx] at h
    rw [visit_iterate_comp_norm isOpen_ball hzball (hg₀U.1.2 z hzball) hgEq, h]
    change (δ * (r / 2 * P * ‖deriv g₀ z‖)) * P⁻¹ = _
    field_simp [hP.ne']
  have hzElo : r ≤ (B * B) * (δ * ‖deriv g z‖) := by
    have h := mul_le_mul_of_nonneg_left (hcmp z hz).1 (show 0 ≤ B * δ by positivity)
    nlinarith only [h, hElo]
  have hzEhi : δ * ‖deriv g z‖ ≤ (B * (B * K)) * r := by
    have h := mul_le_mul_of_nonneg_left (hcmp z hz).2 hδ.le
    have h' := mul_le_mul_of_nonneg_left hEhi hB.le
    nlinarith only [h, h']
  have hzQlo : (T * A) * r ≤ δ * ‖deriv g₀ z‖ := by
    have h := mul_le_mul_of_nonneg_left hkz.1.1 hδ.le
    have h' := mul_le_mul_of_nonneg_left hQlo hT.le
    nlinarith only [h, h']
  have hzQhi : δ * ‖deriv g₀ z‖ ≤ (V * (2 * C₀)) * r := by
    have h := mul_le_mul_of_nonneg_left hkz.1.2 hδ.le
    have h' := mul_le_mul_of_nonneg_left hQhi hV.le
    nlinarith only [h, h']
  have hInvLo : Ilo * r ≤ P⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hzEhi (inv_nonneg.mpr hP.le)
    have h' := mul_le_mul_of_nonneg_left hzQlo (show 0 ≤ r / 2 by positivity)
    rw [hzprod] at h
    have hI : Ilo * (B * (B * K)) = T * A / 2 := by
      dsimp [Ilo]
      field_simp
    apply le_of_mul_le_mul_right _ (show 0 < (B * (B * K)) * r by positivity)
    calc
      _ = (r / 2) * ((T * A) * r) := by linear_combination r ^ 2 * hI
      _ ≤ (B * (B * K) * r) * P⁻¹ := h'.trans h
      _ = _ := by ring
  have hInvHi : P⁻¹ ≤ Ihi * r := by
    have h := mul_le_mul_of_nonneg_right hzElo (inv_nonneg.mpr hP.le)
    have h' := mul_le_mul_of_nonneg_left hzQhi (show 0 ≤ r / 2 by positivity)
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ (B * B) * ((δ * ‖deriv g z‖) * P⁻¹) := by simpa only [mul_assoc] using h
      _ ≤ (B * B) * ((r / 2) * ((V * (2 * C₀)) * r)) := by rw [hzprod]; gcongr
      _ = _ := by dsimp [Ihi]; ring
  exact ⟨z, hz, hzball, hgz, (mul_le_mul_of_nonneg_right hLγ hδ.le).trans hzv,
    hx, hfx, (mul_le_mul_of_nonneg_right hLI hr.le).trans hInvLo,
    hInvHi.trans (mul_le_mul_of_nonneg_right hCI hr.le)⟩

end YeChenExp
