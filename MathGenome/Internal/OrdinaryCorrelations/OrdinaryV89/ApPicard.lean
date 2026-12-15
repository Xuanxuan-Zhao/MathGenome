import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPicard
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Metric Function Filter intervalIntegral
open scoped ContDiff NNReal Topology

namespace OrdinaryV89.ApPicard

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
private theorem solveOn
    (f : E × P → E) (x₀ : P → E) (B : Set E) (U : Set P)
    (hB : IsClosed B) (T : ℝ) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ)
    (L M A : ℝ≥0)
    (hsmall : T * (L : ℝ) ≤ 1 / 2) (hmarg : T * (M : ℝ) < δ)
    (hinit : ∀ u ∈ U, closedBall (x₀ u) δ ⊆ B)
    (hM : ∀ u ∈ U, ∀ y ∈ B, ‖f (y, u)‖ ≤ M)
    (hL : LipschitzOnWith L f (B ×ˢ U)) (hA : LipschitzOnWith A x₀ U) :
    let I := Icc (-T) T
    ∃ x : P → ℝ → E, ∃ a : ℕ → P → ℝ → E,
      (∀ u ∈ U, ContinuousOn (x u) I ∧ MapsTo (x u) I B ∧
        ∀ t ∈ I, x u t = x₀ u + ∫ v in (0 : ℝ)..t, f (x u v, u)) ∧
      (∀ u ∈ U, ∀ n, ContinuousOn (a n u) I ∧ MapsTo (a n u) I B) ∧
      (∀ u ∈ U, ∀ t ∈ I, a 0 u t = x₀ u) ∧
      (∀ u ∈ U, ∀ n, ∀ t ∈ I,
        a (n + 1) u t = x₀ u + ∫ v in (0 : ℝ)..t, f (a n u v, u)) ∧
      (∀ u ∈ U, ∀ n, ∀ t ∈ I,
        dist (a (n + 1) u t) (a n u t) ≤ T * (M : ℝ) * (1 / 2 : ℝ) ^ n ∧
        dist (a n u t) (x u t) ≤ 2 * (T * (M : ℝ)) * (1 / 2 : ℝ) ^ n) ∧
      (∀ u ∈ U, ∀ y : ℝ → E, ContinuousOn y I → MapsTo y I B →
        (∀ t ∈ I, y t = x₀ u + ∫ v in (0 : ℝ)..t, f (y v, u)) →
        EqOn y (x u) I) ∧
      (∀ u ∈ U, ∀ w ∈ U, ∀ t ∈ I,
        dist (x u t) (x w t) ≤ (2 * ((A : ℝ) + T * (L : ℝ))) * dist u w) := by
  classical
  dsimp only
  let I := Icc (-T) T
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, hT.le⟩
  have hinterval : -T ≤ T := by linarith
  let π : ℝ → I := projIcc (-T) T hinterval
  have hπ : Continuous π := continuous_projIcc
  have hπval (t : I) : π t = t := projIcc_val hinterval t
  have huIcc {t : ℝ} (ht : t ∈ I) : uIcc 0 t ⊆ I := uIcc_subset_Icc h0 ht
  have habs {t : ℝ} (ht : t ∈ I) : |t| ≤ T := abs_le.mpr ht
  let S : Set C(I, E) := {p | ∀ t, p t ∈ B}
  have hS : IsClosed S := by
    rw [show S = ⋂ t : I, (fun p : C(I, E) ↦ p t) ⁻¹' B by ext p; simp [S]]
    exact isClosed_iInter fun t ↦ hB.preimage (continuous_eval_const t)
  let Path := ↥S
  have : CompleteSpace Path := hS.completeSpace_coe
  have : Nonempty I := ⟨⟨0, h0⟩⟩
  let extend (p : Path) (t : ℝ) : E := p.val (π t)
  have hext (p : Path) : Continuous (extend p) := p.val.continuous.comp hπ
  have hmem (p : Path) (t : ℝ) : extend p t ∈ B := p.property (π t)
  let start (u : U) : Path :=
    ⟨ContinuousMap.const I (x₀ u), fun _ ↦ hinit u u.property (mem_closedBall_self hδ.le)⟩
  let g (u : U) (p : Path) (t : ℝ) : E := f (extend p t, u)
  have hg (u : U) (p : Path) : Continuous (g u p) :=
    hL.continuousOn.comp_continuous ((hext p).prodMk continuous_const)
      (fun t ↦ ⟨hmem p t, u.property⟩)
  have intBound {F : ℝ → E} {D t : ℝ} (hD : 0 ≤ D) (ht : t ∈ I)
      (h : ∀ v ∈ uIcc 0 t, ‖F v‖ ≤ D) :
      ‖∫ v in (0 : ℝ)..t, F v‖ ≤ T * D := by
    calc
      _ ≤ D * |t - 0| := norm_integral_le_of_norm_le_const (fun v hv ↦ h v (uIoc_subset_uIcc hv))
      _ ≤ T * D := by rw [sub_zero, mul_comm T]; exact mul_le_mul_of_nonneg_left (habs ht) hD
  have hprimitive (u : U) (p : Path) :
      ContinuousOn (fun t ↦ ∫ v in (0 : ℝ)..t, g u p v) I := by
    have h := continuousOn_primitive_interval' (μ := MeasureTheory.volume) ((hg u p).intervalIntegrable (-T) T)
      (Icc_subset_uIcc h0)
    simpa only [uIcc_of_le hinterval] using h
  let next (u : U) (p : Path) : Path :=
    ⟨⟨fun t ↦ x₀ u + ∫ v in (0 : ℝ)..(t : ℝ), g u p v,
        (continuousOn_const.add (hprimitive u p)).domRestrict⟩,
      fun t ↦ hinit u u.property (by
        rw [mem_closedBall, dist_eq_norm]
        change ‖x₀ u + (∫ v in (0 : ℝ)..(t : ℝ), g u p v) - x₀ u‖ ≤ δ
        rw [add_sub_cancel_left]
        exact (intBound M.coe_nonneg t.property (fun v _ ↦ hM u u.property _ (hmem p v))).trans hmarg.le)⟩
  have next_apply (u : U) (p : Path) (t : I) :
      (next u p).val t = x₀ u + ∫ v in (0 : ℝ)..(t : ℝ), g u p v := rfl
  have hdist (u w : U) (p q : Path) (D : ℝ) (hD : 0 ≤ D)
      (hgdist : ∀ v : ℝ, dist (g u p v) (g w q v) ≤ D) :
      dist (next u p) (next w q) ≤ dist (x₀ u) (x₀ w) + T * D := by
    change dist (next u p).val (next w q).val ≤ _
    apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro t
    rw [next_apply, next_apply]
    calc
      _ ≤ dist (x₀ u) (x₀ w) +
          dist (∫ v in (0 : ℝ)..(t : ℝ), g u p v) (∫ v in (0 : ℝ)..(t : ℝ), g w q v) :=
        dist_add_add_le _ _ _ _
      _ ≤ _ := by
        rw [dist_eq_norm (∫ v in (0 : ℝ)..(t : ℝ), g u p v),
          ← integral_sub ((hg u p).intervalIntegrable 0 t) ((hg w q).intervalIntegrable 0 t)]
        exact add_le_add le_rfl
          (intBound (F := fun v ↦ g u p v - g w q v) hD t.property
            (fun v _ ↦ by simpa only [← dist_eq_norm] using hgdist v))
  have hcontra (u : U) : ContractingWith (1 / 2) (next u) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    calc
      _ ≤ T * ((L : ℝ) * dist p q) := by
        simpa only [dist_self, zero_add] using
          hdist u u p q (L * dist p q) (mul_nonneg L.coe_nonneg dist_nonneg) (fun v ↦ by
            have h := hL.dist_le_mul (extend p v, u.val) ⟨hmem p v, u.property⟩ (extend q v, u.val) ⟨hmem q v, u.property⟩
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
            exact h.trans (mul_le_mul_of_nonneg_left
              (ContinuousMap.dist_apply_le_dist (π v)) L.coe_nonneg))
      _ ≤ _ := by rw [← mul_assoc]; push_cast; exact mul_le_mul_of_nonneg_right hsmall dist_nonneg
  let sol (u : U) : Path :=
    have : Nonempty Path := ⟨start u⟩
    (hcontra u).fixedPoint (next u)
  have hfix (u : U) : IsFixedPt (next u) (sol u) := by
    have : Nonempty Path := ⟨start u⟩
    exact (hcontra u).fixedPoint_isFixedPt
  let a (n : ℕ) (u : U) := (next u)^[n] (start u)
  have hstart (u : U) : dist (start u) (next u (start u)) ≤ T * (M : ℝ) := by
    rw [dist_comm]
    change dist (next u (start u)).val (start u).val ≤ _
    apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro t
    rw [next_apply]
    rw [dist_eq_norm]
    change ‖x₀ u + _ - x₀ u‖ ≤ _
    rw [add_sub_cancel_left]
    exact intBound M.coe_nonneg t.property fun v _ ↦ hM u u.property _ (hmem (start u) v)
  have hrecur (u : U) (p : Path) {t : ℝ} (ht : t ∈ I) :
      extend (next u p) t = x₀ u + ∫ v in (0 : ℝ)..t, f (extend p v, u) := by
    change (next u p).val (π t) = _
    rw [show π t = ⟨t, ht⟩ from hπval ⟨t, ht⟩]
    exact next_apply u p ⟨t, ht⟩
  refine ⟨fun u t ↦ if hu : u ∈ U then extend (sol ⟨u, hu⟩) t else 0,
    fun n u t ↦ if hu : u ∈ U then extend (a n ⟨u, hu⟩) t else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [dite_eq_left hu]
    refine ⟨(hext _).continuousOn, fun t _ ↦ hmem _ t, fun t ht ↦ ?_⟩
    rw [← hrecur ⟨u, hu⟩ (sol ⟨u, hu⟩) ht, (hfix ⟨u, hu⟩).eq]
  · intro u hu n
    simp only [dite_eq_left hu]
    exact ⟨(hext _).continuousOn, fun t _ ↦ hmem _ t⟩
  · intro u hu t ht
    simp only [dite_eq_left hu]
    rfl
  · intro u hu n t ht
    simp only [dite_eq_left hu, a, iterate_succ_apply']
    exact hrecur ⟨u, hu⟩ _ ht
  · intro u hu n t ht
    simp only [dite_eq_left hu]
    let v : U := ⟨u, hu⟩
    have : Nonempty Path := ⟨start v⟩
    constructor
    · calc
        _ ≤ dist (a (n + 1) v) (a n v) := ContinuousMap.dist_apply_le_dist (π t)
        _ ≤ _ := by
          rw [dist_comm (a (n + 1) v)]
          have h := (hcontra v).toLipschitzWith.dist_iterate_succ_le_geometric (start v) n
          exact h.trans (mul_le_mul_of_nonneg_right (hstart v) (by positivity))
    · calc
        _ ≤ dist (a n v) (sol v) := ContinuousMap.dist_apply_le_dist (π t)
        _ ≤ _ := by
          have h := (hcontra v).apriori_dist_iterate_fixedPoint_le (start v) n
          refine h.trans ?_
          norm_num [div_eq_mul_inv]
          calc
            _ ≤ T * (M : ℝ) * (1 / 2 : ℝ) ^ n * 2 := by gcongr; exact hstart v
            _ = _ := by ring
  · intro u hu y hycont hymem hyeq t ht
    simp only [dite_eq_left hu]
    let v : U := ⟨u, hu⟩
    let p : Path := ⟨⟨fun s ↦ y s, hycont.domRestrict⟩, fun s ↦ hymem s.property⟩
    have heq (s : ℝ) (hs : s ∈ I) : extend p s = y s := by
      change y (π s : ℝ) = y s
      rw [show π s = ⟨s, hs⟩ from hπval ⟨s, hs⟩]
    have hp : IsFixedPt (next v) p := by
      apply Subtype.ext
      ext s
      rw [next_apply]
      change x₀ u + (∫ z in (0 : ℝ)..(s : ℝ), f (extend p z, u)) = y s
      rw [hyeq s s.property]
      congr 1
      exact integral_congr fun z hz ↦ by rw [heq z (huIcc s.property hz)]
    rw [← (hcontra v).fixedPoint_unique' hp (hfix v)]
    exact (heq t ht).symm
  · intro u hu w hw t ht
    simp only [dite_eq_left hu, dite_eq_left hw]
    let v : U := ⟨u, hu⟩
    let z : U := ⟨w, hw⟩
    calc
      _ ≤ dist (sol v) (sol z) := ContinuousMap.dist_apply_le_dist (π t)
      _ ≤ (((A : ℝ) + T * (L : ℝ)) * dist u w) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) := by
        apply (hcontra v).dist_fixedPoint_fixedPoint_of_dist_le' (next z) (hfix v) (hfix z)
        intro p
        calc
          _ ≤ dist (x₀ u) (x₀ w) + T * ((L : ℝ) * dist u w) := by
            apply hdist v z p p _ (mul_nonneg L.coe_nonneg dist_nonneg)
            intro s
            have h := hL.dist_le_mul (extend p s, u) ⟨hmem p s, hu⟩ (extend p s, w) ⟨hmem p s, hw⟩
            simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h
          _ ≤ _ := by
            rw [add_mul, mul_assoc]
            exact add_le_add (hA.dist_le_mul u hu w hw) le_rfl
      _ = _ := by norm_num; ring


/-- The integral equation has a unique local solution on a common interval for
nearby parameters, with uniform geometric convergence of the Picard iterates. -/
theorem localSolution : statement := by
  intro E P _ _ _ _ _ f x₀ u₀ K hf hx₀ hK
  let c := x₀ u₀
  let z₀ : E × P := (c, u₀)
  have hf₁ : ContDiffAt ℝ 1 f z₀ := hf.of_le (by simp)
  have hx₁ : ContDiffAt ℝ 1 x₀ u₀ := hx₀.of_le (by simp)
  let L : ℝ≥0 := ‖fderiv ℝ f z₀‖₊ + 1
  let M : ℝ≥0 := ‖f z₀‖₊ + 1
  have hL₀ : ‖fderiv ℝ f z₀‖₊ < L := by simp [L]
  have hM₀ : ‖f z₀‖₊ < M := by simp [M]
  obtain ⟨S, hS, hLip⟩ := hf₁.exists_lipschitzOnWith_of_nnnorm_lt L hL₀
  obtain ⟨A, V, hV, hInitLip⟩ := hx₁.exists_lipschitzOnWith
  obtain ⟨W, hW, hDiff⟩ := hf₁.contDiffOn (m := 1) le_rfl (by simp)
  have hDbound : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ f z‖₊ < L :=
    (hf₁.continuousAt_fderiv (by simp)).nnnorm.eventually_lt continuousAt_const hL₀
  have hFbound : ∀ᶠ z in 𝓝 z₀, ‖f z‖₊ < M :=
    hf₁.continuousAt.nnnorm.eventually_lt continuousAt_const hM₀
  have hNbhd : S ∩ W ∩ {z | ‖fderiv ℝ f z‖₊ < L} ∩ {z | ‖f z‖₊ < M} ∈ 𝓝 z₀ :=
    inter_mem (inter_mem (inter_mem hS hW) hDbound) hFbound
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hNbhd
  have hc : K ∈ 𝓝 c := mem_interior_iff_mem_nhds.mp hK
  obtain ⟨R', hR', hR'K⟩ := Metric.mem_nhds_iff.mp hc
  let r := min R R' / 2
  let δ := r / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hrR : r < R := by
    have := min_le_left R R'
    dsimp [r]
    linarith
  have hrR' : r < R' := by
    have := min_le_right R R'
    dsimp [r]
    linarith
  have hxNear : ∀ᶠ u in 𝓝 u₀, x₀ u ∈ ball c δ :=
    hx₁.continuousAt (ball_mem_nhds c hδ)
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hxNear)
  let ρ := min ρ₁ r
  have hρ : 0 < ρ := lt_min hρ₁ hr
  let B := closedBall c r
  let U := ball u₀ ρ
  have hUB : U ⊆ V ∩ {u | x₀ u ∈ ball c δ} :=
    (ball_subset_ball (min_le_left _ _)).trans hρ₁sub
  have hBU : B ×ˢ U ⊆ ball z₀ R := by
    rw [show ball z₀ R = ball c R ×ˢ ball u₀ R from (ball_prod_same c u₀ R).symm]
    exact Set.prod_mono (closedBall_subset_ball hrR)
      (ball_subset_ball ((min_le_right ρ₁ r).trans hrR.le))
  have hfield := hBU.trans hRsub
  have hmargin : ∀ u ∈ U, closedBall (x₀ u) δ ⊆ B := by
    intro u hu y hy
    have huc : dist (x₀ u) c < δ := (hUB hu).2
    change dist y c ≤ r
    calc
      dist y c ≤ dist y (x₀ u) + dist (x₀ u) c := dist_triangle _ _ _
      _ ≤ r := by
        have hy' : dist y (x₀ u) ≤ δ := hy
        dsimp [δ] at huc hy'
        linarith
  have hbound : ∀ u ∈ U, ∀ y ∈ B, ‖f (y, u)‖ ≤ M ∧
      ‖fderiv ℝ (fun z ↦ f (z, u)) y‖ ≤ L := by
    intro u hu y hy
    have h := hfield (show (y, u) ∈ B ×ˢ U from ⟨hy, hu⟩)
    have hd : DifferentiableAt ℝ f (y, u) := by
      have hcont : ContDiffOn ℝ 1 f (ball z₀ R) := hDiff.mono fun _ hz ↦ (hRsub hz).1.1.2
      have hz : (y, u) ∈ ball z₀ R := hBU ⟨hy, hu⟩
      exact ((hcont (y, u) hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt_one
    refine ⟨h.2.le, ?_⟩
    have hpartial : HasFDerivAt (fun y ↦ f (y, u))
        ((fderiv ℝ f (y, u)).comp (ContinuousLinearMap.inl ℝ E P)) y :=
      hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y u)
    rw [hpartial.fderiv]
    calc
      _ ≤ ‖fderiv ℝ f (y, u)‖ * ‖ContinuousLinearMap.inl ℝ E P‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L : ℝ) * 1 := mul_le_mul h.1.2.le
        (ContinuousLinearMap.norm_inl_le_one ℝ E P) (norm_nonneg _) L.coe_nonneg
      _ = _ := mul_one _
  let T := min (1 / (2 * ((L : ℝ) + 1))) (δ / (2 * ((M : ℝ) + 1)))
  have hT : 0 < T := by dsimp [T]; positivity
  have hsmall : T * (L : ℝ) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * ((L : ℝ) + 1) by positivity)).mp
      (min_le_left (1 / (2 * ((L : ℝ) + 1))) (δ / (2 * ((M : ℝ) + 1))))
    change T * (2 * ((L : ℝ) + 1)) ≤ 1 at h
    nlinarith
  have hmarg : T * (M : ℝ) < δ := by
    have h := (le_div_iff₀ (show 0 < 2 * ((M : ℝ) + 1) by positivity)).mp
      (min_le_right (1 / (2 * ((L : ℝ) + 1))) (δ / (2 * ((M : ℝ) + 1))))
    change T * (2 * ((M : ℝ) + 1)) ≤ δ at h
    nlinarith [mul_nonneg hT.le M.coe_nonneg]
  let C := 2 * ((A : ℝ) + T * (L : ℝ))
  refine ⟨r, ρ, T, δ, L, M, C, hr, hρ, hT, hδ, L.coe_nonneg, M.coe_nonneg,
    by dsimp [C]; positivity, (closedBall_subset_ball hrR').trans hR'K,
    hsmall, hmarg, hmargin, hbound, ?_⟩
  exact solveOn f x₀ B U isClosed_closedBall T hT δ hδ L M A hsmall hmarg hmargin
    (fun u hu y hy ↦ (hbound u hu y hy).1)
    (hLip.mono fun _ h ↦ (hfield h).1.1.1) (hInitLip.mono fun _ h ↦ (hUB h).1)

end OrdinaryV89.ApPicard
