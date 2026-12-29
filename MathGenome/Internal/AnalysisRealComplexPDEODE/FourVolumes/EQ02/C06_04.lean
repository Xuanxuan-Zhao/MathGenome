import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Extremes

open Set Metric Filter
open scoped Topology
namespace FourVolumes.EQ02

/-- A continuous selection has the common derivative of the branches
that meet it at the point, even if it switches infinitely often. -/
private theorem selection {a b y : ℝ → ℝ} {I : Set ℝ} {r d : ℝ}
    (ha : ContinuousWithinAt a I r) (hb : ContinuousWithinAt b I r)
    (hy : ContinuousWithinAt y I r) (pick : ∀ t, y t = a t ∨ y t = b t)
    (da : y r = a r → HasDerivWithinAt a d I r)
    (db : y r = b r → HasDerivWithinAt b d I r) :
    HasDerivWithinAt y d I r := by
  by_cases ea : y r = a r
  · by_cases eb : y r = b r
    · have A : HasDerivWithinAt y d (I ∩ {t | y t = a t}) r :=
        (da ea).congr_mono (fun _ ht => ht.2) ea inter_subset_left
      have B : HasDerivWithinAt y d (I ∩ {t | y t = b t}) r :=
        (db eb).congr_mono (fun _ ht => ht.2) eb inter_subset_left
      exact (A.union B).mono fun t ht =>
        (pick t).imp (fun h => ⟨ht,h⟩) (fun h => ⟨ht,h⟩)
    apply (da ea).congr_of_eventuallyEq _ ea
    filter_upwards [(hy.sub hb).tendsto.eventually_ne (sub_ne_zero.mpr eb)] with t h
    exact (pick t).resolve_right (sub_ne_zero.mp h)
  have eb := (pick r).resolve_left ea
  apply (db eb).congr_of_eventuallyEq _ eb
  filter_upwards [(hy.sub ha).tendsto.eventually_ne (sub_ne_zero.mpr ea)] with t h
  exact (pick t).resolve_left (sub_ne_zero.mp h)

theorem lowerExample : AttainmentTypes.lowerExample := by
  intro s
  let f := fun _ y : ℝ => 2 * Real.sqrt |y|
  let u := fun t : ℝ => (t-s)^2
  have hf : Continuous (Function.uncurry f) :=
    continuous_const.mul continuous_snd.abs.sqrt
  have hi : SolutionInterval (Ici s) :=
    ⟨ordConnected_Ici, s, by simp, s+1, by simp, by linarith⟩
  have du (t) (ht : t ∈ Ici s) : HasDerivWithinAt u (f t (u t)) (Ici s) t := by
    have h := ((hasDerivAt_id' t).sub_const s).fun_pow 2
    simpa [u, f, abs_of_nonneg (sq_nonneg (t-s)), Real.sqrt_sq (sub_nonneg.mpr ht)]
      using! h.hasDerivWithinAt (s := Ici s)
  have cu : Continuous u := (continuous_id.sub continuous_const).pow 2
  refine ⟨hf, ⟨⟨hi, fun _ _ => trivial, cu.continuousOn,
    (hf.comp (continuous_id.prodMk cu)).continuousOn, du⟩, by simp, by simp⟩,
    ⟨⟨hi, fun _ _ => trivial, continuousOn_const, continuousOn_const, ?_⟩, by simp, rfl⟩,
    ⟨hi, fun _ _ => trivial, fun t ht => (du t ht).differentiableWithinAt⟩,
    by simp, ?_, fun t ht => sq_pos_of_pos (sub_pos.mpr ht)⟩
  · intro t _
    simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Ici s)
  · intro t ht
    exact (sub_eq_zero.mpr ((du t ht).derivWithin (uniqueDiffOn_Ici s t ht))).le

theorem attainable : AttainmentTypes.attainable := by
  intro U f s η hU hf
  obtain ⟨h,b,M,hh,hb,hm,room,box,bd,lo,hi,L,H,disp,order,upper,lower⟩ :=
    extremes hU hf
  refine ⟨h,b,M,hh,hb,hm,room,box,bd,lo,hi,L,H,disp,order,upper,lower,?_,?_⟩
  · intro t ht
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact order x hx t ht
    intro hz
    let I := Icc s (s+h)
    -- Freeze time outside I and evaluate the field only inside the strip.
    let τ := fun r : ℝ => max s (min r (s+h))
    have tc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
    have tm (r) : τ r ∈ I :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have te (r) (hr : r ∈ I) : τ r = r := by
      unfold τ
      rw [min_eq_left hr.2, max_eq_right hr.1]
    let C := fun r w => max (lo r) (min w (hi r))
    have strip (r) (hr : r ∈ I) (w) : C r w ∈ closedBall η b := by
      have hle := (mul_le_mul_of_nonneg_left (show r-s ≤ h by linarith [hr.2]) hm).trans room.le
      have hl := (disp r hr).1.trans hle
      have hu := (disp r hr).2.trans hle
      rw [Real.dist_eq, abs_le] at hl hu
      rw [Real.closedBall_eq_Icc]
      exact ⟨le_trans (by linarith [hl.1] : η-b ≤ lo r) (le_max_left _ _),
        max_le (by linarith [hl.2]) ((min_le_right _ _).trans (by linarith [hu.2]))⟩
    let P := fun p : ℝ × ℝ => (τ p.1, C (τ p.1) p.2)
    have pc : Continuous P := by
      have ca := L.1.2.2.1.comp_continuous (tc.comp (show Continuous (Prod.fst : ℝ × ℝ → ℝ) from continuous_fst)) (fun p => tm p.1)
      have cb := H.1.2.2.1.comp_continuous (tc.comp (show Continuous (Prod.fst : ℝ × ℝ → ℝ) from continuous_fst)) (fun p => tm p.1)
      exact (tc.comp (show Continuous (Prod.fst : ℝ × ℝ → ℝ) from continuous_fst)).prodMk (ca.max (continuous_snd.min cb))
    have pm (p) : P p ∈ I ×ˢ closedBall η b := ⟨tm _, strip _ (tm _) _⟩
    let g := fun r w => f (τ r) (C (τ r) w)
    have gc : Continuous (Function.uncurry g) := hf.comp_continuous pc (fun p => box (pm p))
    obtain ⟨x,hx,_,ex⟩ := peano_box (s := t) (ξ := z) hh hb hh le_rfl room.le
      gc.continuousOn (fun p _ => bd _ (pm p))
    have sub : I ⊆ Icc (t-h) (t+h) := by
      intro r hr
      constructor <;> linarith [ht.1,ht.2,hr.1,hr.2]
    let y := fun r => C r (x r)
    have cx := hx.2.2.1.mono sub
    have cm := cx.inf H.1.2.2.1
    have cy : ContinuousOn y I := L.1.2.2.1.sup cm
    have gy : GraphIn U I y := fun r hr => box ⟨hr, strip r hr (x r)⟩
    refine ⟨y, ⟨⟨L.1.1, gy, cy, hf.comp (continuousOn_id.prodMk cy) gy, ?_⟩,
      L.2.1, ?_⟩, ?_⟩
    · intro r hr
      apply selection (L.1.2.2.1 r hr) (cm r hr) (cy r hr) (fun _ => max_choice _ _)
      · intro e
        rw [e]
        exact L.1.2.2.2.2 r hr
      · intro e
        apply selection (cx r hr) (H.1.2.2.1 r hr) (cm r hr) (fun _ => min_choice _ _)
        · intro _
          have dx := (hx.2.2.2.2 r (sub hr)).mono sub
          unfold g at dx
          rw [te r hr] at dx
          exact dx
        · intro e'
          rw [e.trans e']
          exact H.1.2.2.2.2 r hr
    · unfold y C
      rw [L.2.2, H.2.2, max_eq_left (min_le_right _ _)]
    · unfold y C
      rw [ex, min_eq_left hz.2, max_eq_right hz.1]
  · intro eq x y hx hy r hr
    have a := order x hx r hr
    have b' := order y hy r hr
    exact le_antisymm (a.2.trans ((eq hr).ge.trans b'.1)) (b'.2.trans ((eq hr).ge.trans a.1))

end FourVolumes.EQ02
