import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StripGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D03.KmsDef
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Linarith

namespace IndexGeometry.AN10.StripGluing
open Complex Set Filter Topology
open scoped Interval

private abbrev S (a b : ℝ) := im ⁻¹' Icc a b
private abbrev U (a b : ℝ) := im ⁻¹' Ioo a b

private theorem op (a b : ℝ) : IsOpen (U a b) := isOpen_Ioo.preimage continuous_im

/-- Split each oriented rectangle at height c. The horizontal integrals there cancel. -/
private theorem glue {a c b : ℝ} {f : ℂ → ℂ} (ha : a < c) (hb : c < b)
    (cl : ContinuousOn f (S a c)) (cr : ContinuousOn f (S c b))
    (dl : DifferentiableOn ℂ f (U a c)) (dr : DifferentiableOn ℂ f (U c b)) :
    ContinuousOn f (S a b) ∧ DifferentiableOn ℂ f (U a b) := by
  have hc : ContinuousOn f (S a b) := by
    apply (cl.union_of_isClosed cr (isClosed_Icc.preimage continuous_im)
      (isClosed_Icc.preimage continuous_im)).mono
    intro z hz
    exact (le_total z.im c).imp (fun h => ⟨hz.1,h⟩) (fun h => ⟨h,hz.2⟩)
  refine ⟨hc, (isConservativeOn_and_continuousOn_iff_isDifferentiableOn (op a b)).mp
    ⟨?_, hc.mono (preimage_mono Ioo_subset_Icc_self)⟩⟩
  intro z w hw
  have hz : z.im ∈ Ioo a b := hw ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hw' : w.im ∈ Ioo a b := hw ⟨right_mem_uIcc, right_mem_uIcc⟩
  have part (p q : ℂ) (hp : p.im ∈ Ioo a b) (hq : q.im ∈ Ioo a b)
      (he : p.im = c ∨ q.im = c) :
      wedgeIntegral p q f + wedgeIntegral q p f = 0 := by
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    · apply hc.mono
      intro x hx
      exact uIcc_subset_Icc (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hq) hx.2
    · intro x hx
      have hl := hx.2.1
      have hr := hx.2.2
      rcases hp with ⟨h₁,h₂⟩
      rcases hq with ⟨h₃,h₄⟩
      by_cases h : x.im < c
      · exact (dl.differentiableAt ((op a c).mem_nhds
          (show x ∈ U a c from ⟨lt_trans (lt_min h₁ h₃) hl,h⟩))).differentiableWithinAt
      · have hh : c < x.im := by grind
        exact (dr.differentiableAt ((op c b).mem_nhds
          (show x ∈ U c b from ⟨hh,lt_trans hr (max_lt h₂ h₄)⟩))).differentiableWithinAt
  have h₁ := part z ⟨w.re,c⟩ hz ⟨ha,hb⟩ (.inr rfl)
  have h₂ := part ⟨z.re,c⟩ w ⟨ha,hb⟩ hw' (.inl rfl)
  have int (r u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      IntervalIntegrable (fun y : ℝ => f (r + y * I)) MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    apply hc.comp (f := fun y : ℝ => (r : ℂ) + y * I) (by fun_prop)
    intro y hy
    change ((r : ℂ) + y * I).im ∈ Icc a b
    simpa using uIcc_subset_Icc hu hv hy
  have split (r : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (int r z.im c (Ioo_subset_Icc_self hz) ⟨ha.le,hb.le⟩)
    (int r c w.im ⟨ha.le,hb.le⟩ (Ioo_subset_Icc_self hw'))
  rw [← add_eq_zero_iff_eq_neg]
  rw [wedgeIntegral_add_wedgeIntegral_eq] at h₁ h₂ ⊢
  dsimp only at h₁ h₂
  rw [← split w.re, ← split z.re, smul_add, smul_add]
  exact (by linear_combination (norm := abel) h₁ + h₂)

private theorem vanish {a b : ℝ} {f : ℂ → ℂ}
    (h : ContinuousOn f (S a b) ∧ DifferentiableOn ℂ f (U a b))
    {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlt : l < r)
    (he : EqOn f (fun _ => 0) (S l r)) : EqOn f (fun _ => 0) (S a b) := by
  obtain ⟨t,ht,ht'⟩ := exists_between hlt
  have hv : Convex ℝ (U a b) := (convex_Ioo a b).linear_preimage imLm
  have hz : (⟨0,t⟩ : ℂ) ∈ U a b := ⟨hl.trans_lt ht, ht'.trans_le hr⟩
  have he' : f =ᶠ[𝓝 (⟨0,t⟩ : ℂ)] fun _ => 0 := by
    filter_upwards [(op l r).mem_nhds (show (⟨0,t⟩ : ℂ) ∈ U l r from ⟨ht,ht'⟩)] with z hz'
    exact he (Ioo_subset_Icc_self hz')
  have eq := (h.2.analyticOnNhd (op a b)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hv.isPreconnected hz he'
  apply eq.of_subset_closure h.1 continuousOn_const (preimage_mono Ioo_subset_Icc_self)
  rw [U, closure_preimage_im, closure_Ioo (hl.trans_lt (hlt.trans_le hr)).ne]

/-- Extend the difference by zero across the boundary where the traces agree. -/
theorem unique : Spec.unique := by
  classical
  intro a b hab f g cf df cg dg he
  let F := fun z => if z ∈ S a b then f z - g z else 0
  have eq : EqOn F (fun z => f z - g z) (S a b) := fun z hz => ite_eq_left hz
  have hc : ContinuousOn F (S a b) := (cf.sub cg).congr eq
  have hd : DifferentiableOn ℂ F (U a b) :=
    (df.sub dg).congr (fun _ hz => eq (Ioo_subset_Icc_self hz))
  suffices h : EqOn F (fun _ => 0) (S a b) by
    intro z hz
    exact sub_eq_zero.mp ((eq hz).symm.trans (h hz))
  rcases he with he | he
  · have el : EqOn F (fun _ => 0) (S (a-1) a) := by
      intro z hz
      by_cases h : z ∈ S a b
      · exact (eq h).trans (sub_eq_zero.mpr (he z (le_antisymm hz.2 h.1)))
      exact ite_eq_right h
    have e := glue (show a-1 < a by linarith) hab (continuousOn_const.congr el) hc
      ((differentiableOn_const (0 : ℂ)).congr (fun _ hz => el (Ioo_subset_Icc_self hz))) hd
    intro z hz
    exact vanish (r := a) e le_rfl hab.le (by linarith) el (show z ∈ S (a-1) b from
      ⟨(sub_le_self a zero_le_one).trans hz.1,hz.2⟩)
  · have er : EqOn F (fun _ => 0) (S b (b+1)) := by
      intro z hz
      by_cases h : z ∈ S a b
      · exact (eq h).trans (sub_eq_zero.mpr (he z (le_antisymm h.2 hz.1)))
      exact ite_eq_right h
    have e := glue hab (show b < b+1 by linarith) hc (continuousOn_const.congr er)
      hd ((differentiableOn_const (0 : ℂ)).congr (fun _ hz => er (Ioo_subset_Icc_self hz)))
    intro z hz
    exact vanish (l := b) e hab.le le_rfl (by linarith) er (show z ∈ S a (b+1) from
      ⟨hz.1,hz.2.trans (le_add_of_nonneg_right zero_le_one)⟩)

/-- The matching traces make the periodic extension entire, including at integer heights. -/
theorem constant : Spec.constant := by
  intro f hB hc hd he
  obtain ⟨C,hC⟩ := hB
  let T (r : ℝ) (z : ℂ) := z - r * I
  let F (z : ℂ) := f (T ⌊z.im⌋ z)
  have eq (n : ℤ) : EqOn F (f ∘ T n) (S n (n+1)) := by
    intro z hz
    change (n : ℝ) ≤ z.im ∧ z.im ≤ n+1 at hz
    change f (T ⌊z.im⌋ z) = f (T n z)
    rcases hz.2.eq_or_lt with h|h
    · have hn : ⌊z.im⌋ = n+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hn]
      have low : T (↑(n+1 : ℤ)) z = z.re := by
        apply Complex.ext <;> simp [T,h]
      have high : T n z = z.re + I := by
        apply Complex.ext <;> simp [T,h]
      rw [low,high]
      exact he _
    · rw [Int.floor_eq_iff.mpr ⟨hz.1,h⟩]
  have reg (n : ℤ) : ContinuousOn F (S n (n+1)) ∧ DifferentiableOn ℂ F (U n (n+1)) := by
    have dt : Differentiable ℂ (T n) := by unfold T; fun_prop
    constructor
    · refine (hc.comp dt.continuous.continuousOn ?_).congr (eq n)
      intro z hz
      have ⟨h,k⟩ := hz
      simp [T]
      constructor <;> linarith
    · refine (hd.comp dt.differentiableOn ?_).congr (fun _ hz => eq n (Ioo_subset_Icc_self hz))
      intro z hz
      have ⟨h,k⟩ := hz
      simp [T]
      constructor <;> linarith
  have entire : Differentiable ℂ F := by
    intro z
    let n := ⌊z.im⌋
    have h : (n : ℝ) ≤ z.im ∧ z.im < n + 1 := Int.floor_eq_iff.mp rfl
    have l := reg (n-1)
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at l
    have r := reg n
    have d := glue (show (n : ℝ)-1 < n by linarith) (show (n : ℝ) < n+1 by linarith)
      l.1 r.1 l.2 r.2
    exact d.2.differentiableAt ((op _ _).mem_nhds
      (show z ∈ U ((n : ℝ)-1) (n+1) from ⟨by linarith,h.2⟩))
  have bd : Bornology.IsBounded (range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z,rfl⟩
    apply hC (T ⌊z.im⌋ z) <;> simp [T]
    exact (Int.fract_lt_one _).le
  have agree : EqOn F f (S 0 1) := by simpa [T,Function.comp_def] using eq 0
  intro z hz hz'
  exact (agree (show z ∈ S 0 1 from ⟨hz,hz'⟩)).symm.trans
    ((entire.apply_eq_apply_of_bounded bd z 0).trans (agree (by simp [S])))

/-- In the KMS condition, taking the second argument to be the unit gives equal traces. -/
theorem invariant : Spec.invariant := by
  intro H _ _ _ M hM φ α hk t x
  obtain ⟨f,hb,hc,hd,ht⟩ := hk.2.2 x 1
  simp only [mul_one, one_mul] at ht
  have h := constant f hb hc hd (fun s => (ht s).1.trans (ht s).2.symm) t (by simp) (by simp)
  have h0 := (ht 0).1
  rw [ofReal_zero, hk.2.1.1 x] at h0
  exact (ht t).1.symm.trans (h.trans h0)

end IndexGeometry.AN10.StripGluing
