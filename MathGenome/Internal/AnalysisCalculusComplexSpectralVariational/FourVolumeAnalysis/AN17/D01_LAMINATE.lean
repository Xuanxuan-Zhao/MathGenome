import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_LAMINATE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_TESTS
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_POLYCONVEX
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Laminate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Set
open scoped Topology InnerProductSpace
namespace FourVolumeAnalysis.AN17
open Laminate
open private compactRadius measurablePhase cubeFin from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Laminate
variable {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {C : ℝ} {f : Gradient m n → ℝ}

omit [NeZero n] in
private lemma split_estimate {U V S : Set (Domain n)} {g : Domain n → ℝ} {a b L : ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hs : MeasurableSet S)
    (hvu : V ⊆ U) (hsv : S ⊆ V) (hfin : volume U ≠ ⊤)
    (hi : IntegrableOn g U)
    (hg : ∀ᵐ x ∂volume.restrict U, g x ≤ L ∧
      (x ∈ V → (x ∈ S → g x = a) ∧ (x ∉ S → g x = b))) :
    (∫ x in U, g x) ≤ volume.real S * a + volume.real (V \ S) * b +
      volume.real (U \ V) * L := by
  rw [ae_restrict_iff' hu] at hg
  have ha : (∫ x in S, g x) = volume.real S * a := by
    rw [setIntegral_congr_ae (g := fun _ => a) hs
      (hg.mono fun x hx h => ((hx (hvu (hsv h))).2 (hsv h)).1 h), setIntegral_const, smul_eq_mul]
  have hb : (∫ x in V \ S, g x) = volume.real (V \ S) * b := by
    rw [setIntegral_congr_ae (g := fun _ => b) (hv.diff hs)
      (hg.mono fun x hx h => ((hx (hvu h.1)).2 h.1).2 h.2), setIntegral_const, smul_eq_mul]
  have hl : (∫ x in U \ V, g x) ≤ ∫ _ in U \ V, L := by
    apply integral_mono_ae (hi.mono_set sdiff_subset)
      (integrableOn_const (measure_ne_top_of_subset sdiff_subset hfin))
    exact (ae_restrict_iff' (hu.diff hv)).mpr (hg.mono fun x hx h => (hx h.1).1)
  rw [setIntegral_sdiff hv hi hvu, setIntegral_const, smul_eq_mul] at hl
  rw [setIntegral_sdiff hs (hi.mono_set hvu) hsv] at hb
  linarith

private lemma unit_segment (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hg : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) (hq : IsQuasiconvex f)
    (A B : Gradient m n) (a : State m) (ν : State n) (hn : ‖ν‖ = 1)
    (hab : B - A = rankOne a ν) (θ : ℝ) (ht : 0 < θ) (ht' : θ < 1) :
    f (θ • A + (1 - θ) • B) ≤ θ * f A + (1 - θ) * f B := by
  let Z := θ • A + (1 - θ) • B
  obtain ⟨e,D,_,hu,H⟩ := construct p hp A B a ν hn
    (fun i j => congrArg (fun X : Gradient m n => X (i,j)) hab) θ ht ht'
  let U := cube e 0
  have ne : (U : Set (Domain n)).Nonempty := by
    refine ⟨0, ?_⟩
    simp [U, cube, radius]
  have bd : Bornology.IsBounded (U : Set (Domain n)) :=
    (compactRadius e (1/2 - 0)).isBounded.subset fun x hx =>
      (show radius e x < 1/2 - 0 from hx).le
  let L := |C| * (1 + |D| ^ p.real)
  have hL : 0 ≤ L := by unfold L; positivity
  have aux (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/4) :
      f Z ≤ θ * (1 - 2*δ)^n * f A + (1 - θ) * (1 - 2*δ)^n * f B +
        2 * n * δ * L := by
    let V : Set (Domain n) := cube e δ
    let S := fun k : ℝ => V ∩ {x | k * ⟪ν,x⟫_ℝ ∈ phase θ}
    obtain ⟨hv,hl,ha,hb,T⟩ := H δ hd hd'
    rw [← hv]
    apply ge_of_tendsto (((ha.mul_const (f A)).add (hb.mul_const (f B))).add_const
      (2 * n * δ * L))
    filter_upwards [eventually_ge_atTop (1 / δ)] with k hk
    obtain ⟨u,hu0,hx⟩ := T k ((div_le_iff₀ hd).mp hk)
    obtain ⟨hi,hq'⟩ := (quasiconvex_iff_zero_tests hp hf hg).mp hq U ne bd Z ⟨u,hu0⟩
    change volume.real (U : Set (Domain n)) = 1 at hu
    rw [hu, div_one] at hq'
    have mv : MeasurableSet V := (cube e δ).isOpen.measurableSet
    have ms : MeasurableSet (S k) := mv.inter ((measurablePhase θ).preimage
      (show Continuous (fun x : Domain n => k * ⟪ν,x⟫_ℝ) by fun_prop).measurable)
    have sub : V ⊆ (U : Set (Domain n)) := by
      intro x hx'
      change radius e x < 1/2 - δ at hx'
      change radius e x < 1/2 - 0
      linarith
    refine hq'.trans ((split_estimate (a := f A) (b := f B) (L := L)
      U.isOpen.measurableSet mv ms sub inter_subset_left (cubeFin e 0) hi ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hl hL) _))
    filter_upwards [hx] with x h
    refine ⟨(le_abs_self _).trans ((hg _).trans ?_), fun hv' =>
      ⟨fun h' => congrArg f ((h.2.2 hv').1 h'), fun h' => congrArg f ((h.2.2 hv').2 h')⟩⟩
    exact mul_le_mul (le_abs_self _) (add_le_add_right
      (Real.rpow_le_rpow (norm_nonneg _) (h.2.1.trans (le_abs_self D)) (by linarith)) _)
      (by positivity) (abs_nonneg _)
  let G := fun δ : ℝ => θ * (1 - 2*δ)^n * f A + (1 - θ) * (1 - 2*δ)^n * f B +
    2 * n * δ * L
  have lim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    (show Continuous G by unfold G; fun_prop).continuousWithinAt
  have bound : f Z ≤ G 0 := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
      ] with δ h h'
    exact aux δ h h')
  simpa [G,Z] using bound

theorem quasiconvex_segment (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hg : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) (hq : IsQuasiconvex f)
    (A B : Gradient m n) (a : State m) (ν : State n)
    (hab : B - A = rankOne a ν) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) :
    f (r • A + s • B) ≤ r • f A + s • f B := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp at hrs
    simp [hrs]
  rcases hs.eq_or_lt with h'|h'
  · subst s
    simp at hrs
    simp [hrs]
  by_cases hz : ν = 0
  · have he : rankOne a ν = 0 := by ext; simp [rankOne,hz]
    rw [he,sub_eq_zero] at hab
    rw [hab, ← add_smul, ← add_smul, hrs, one_smul, one_smul]
  rw [show s = 1 - r by linarith]
  apply unit_segment hp hf hg hq A B (‖ν‖ • a) (‖ν‖⁻¹ • ν)
    (norm_smul_inv_norm hz) _ r h (by linarith)
  rw [hab]
  ext ij
  simp [rankOne]
  field_simp [norm_ne_zero_iff.mpr hz]

theorem quasiconvex_rankOneConvex (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hg : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) (hq : IsQuasiconvex f) :
    IsRankOneConvex f := by
  refine ⟨hq.1, fun A a ν => ⟨convex_univ, ?_⟩⟩
  intro x _ y _ r s hr hs hrs
  have he : A + (r • x + s • y) • rankOne a ν =
      r • (A + x • rankOne a ν) + s • (A + y • rankOne a ν) := by
    rw [smul_add, smul_add s, add_add_add_comm, ← add_smul, hrs, one_smul,
      add_smul, smul_smul, smul_smul]
    rfl
  dsimp only
  rw [he]
  apply quasiconvex_segment hp hf hg hq _ _ ((y-x) • a) ν _ hr hs hrs
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  ext ij
  simp [rankOne, mul_assoc]

theorem scalar_quasiconvex_iff_convex (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hg : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) (hd : m = 1 ∨ n = 1) :
    IsQuasiconvex f ↔ ConvexOn ℝ univ f := by
  refine ⟨fun hq => ⟨convex_univ, ?_⟩, fun h =>
    polyconvex_isQuasiconvex f (convex_isPolyconvex f h)⟩
  intro A _ B _ r s hr hs hrs
  rcases hd with h|h
  · subst m
    apply quasiconvex_segment hp hf hg hq A B (WithLp.toLp 2 fun _ => 1)
      (WithLp.toLp 2 fun j => (B-A) (0,j)) _ hr hs hrs
    ext ⟨i,j⟩
    simp [rankOne, Subsingleton.elim i (0 : Fin 1)]
  · subst n
    apply quasiconvex_segment hp hf hg hq A B (WithLp.toLp 2 fun i => (B-A) (i,0))
      (WithLp.toLp 2 fun _ => 1) _ hr hs hrs
    ext ⟨i,j⟩
    simp [rankOne, Subsingleton.elim j (0 : Fin 1)]

theorem quasiconvex_hessian (hp : 1 < p.real) (hf : UpperSemicontinuous f)
    (hg : ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real)) (hq : IsQuasiconvex f)
    (hc : ContDiff ℝ 2 f) (A : Gradient m n) (a : State m) (ν : State n) :
    0 ≤ fderiv ℝ (fderiv ℝ f) A (rankOne a ν) (rankOne a ν) := by
  let R := rankOne a ν
  let line := fun t : ℝ => A + t • R
  have dl (t : ℝ) : HasDerivAt line R t := by
    simpa [line] using ((hasDerivAt_id' t).smul_const R).const_add A
  have df (t : ℝ) : HasDerivAt (f ∘ line) (fderiv ℝ f (line t) R) t :=
    ((hc.differentiable (by norm_num) (line t)).hasFDerivAt).comp_hasDerivAt t (dl t)
  have cv : ConvexOn ℝ univ (f ∘ line) := (quasiconvex_rankOneConvex hp hf hg hq).2 A a ν
  have mono : Monotone (deriv (f ∘ line)) :=
    monotoneOn_univ.mp (cv.monotoneOn_deriv fun t _ => (df t).differentiableAt)
  have h := mono.deriv_nonneg (x := 0)
  have d2 : Differentiable ℝ (fderiv ℝ f) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have d := ((d2 (line 0)).hasFDerivAt.comp_hasDerivAt 0 (dl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) R)
  rw [show deriv (f ∘ line) = fun t => (fderiv ℝ f ∘ line) t R from
    funext fun t => (df t).deriv, d.deriv] at h
  simpa [line,R] using h

end FourVolumeAnalysis.AN17
