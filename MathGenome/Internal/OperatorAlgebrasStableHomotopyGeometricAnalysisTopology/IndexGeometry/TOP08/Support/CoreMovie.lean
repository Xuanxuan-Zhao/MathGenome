import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.CompactSupportEuclidean
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CoreMovie
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieFormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieInsertion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieCompletion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieGeneric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open scoped ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.CoreMovie
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec
open JointTopology.Homotopy C1_2.Spec KernelGeneratorsSpec
open HRel.Spec hiding T
open P202.Topology.MappingCylinder
open MeasureTheory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem obstruction : CoreMovieSpec.obstruction := Mono.movieComparison

variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

theorem paired (hd : HMarkedDisk.Spec.good d) (A B : ListData P x d m)
    (i : Fin m) (he : cls (A.a i) = cls (B.a i)) :
    ∃ (G : C(Time × Disk (k+1),X)) (h : C(Time × S k,P.M)),
      (∀ z, G (0,z) = (A.c i).g z ∧ G (1,z) = (B.c i).g z) ∧
      (∀ s, G (s,d 0) = P.f x) ∧
      (∀ y, h (0,y) = (A.c i).e y ∧ h (1,y) = (B.c i).e y) ∧
      ∀ s y, G (s,rim y) = P.f (h (s,y)) ∧ (rim y = d 0 → h (s,y) = x) := by
  obtain ⟨H⟩ := ((HMarkedDisk.comparison k d hd _ _ _).2.2 (A.a i) (B.a i)).mp he
  let b := (bottom_closedEmbedding P.f).isEmbedding.toHomeomorph
  let u : C(Time × S k, Set.range (bottom P.f)) :=
    ⟨fun z => ⟨H (z.1,rim z.2), (H.prop z.1).2
      (show rim z.2 ∈ HMarkedDisk.Spec.rim k from z.2.property)⟩,
      (H.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _⟩
  let h : C(Time × S k,P.M) := ⟨fun z => b.symm (u z),b.symm.continuous.comp u.continuous⟩
  have hh (s y) : bottom P.f (h (s,y)) = H (s,rim y) :=
    congrArg Subtype.val (b.apply_symm_apply (u (s,y)))
  refine ⟨(retract P.f).comp H.toContinuousMap,h,?_,?_,?_,?_⟩
  · intro z
    simp only [ContinuousMap.comp_apply, ContinuousMap.HomotopyWith.coe_toContinuousMap]
    constructor
    · rw [H.apply_zero, (A.represents i).1]
    · rw [H.apply_one, (B.represents i).1]
  · intro s
    exact congrArg (retract P.f) (H.prop s).1
  · intro y
    constructor <;> apply (bottom_closedEmbedding P.f).injective
    · rw [hh, H.apply_zero, (A.represents i).2]
    · rw [hh, H.apply_one, (B.represents i).2]
  · intro s y
    refine ⟨congrArg (retract P.f) (hh s y).symm, fun hy => ?_⟩
    apply (bottom_closedEmbedding P.f).injective
    rw [hh,hy]
    exact (H.prop s).1

variable {v : Joint k → Col k} {χ : ℝ → ℝ}

lemma cancellation (p : Base k) (hv : Integrable (fun t : ℝ => v (p,t) - axis k))
    (hc : Integrable χ) (h : (∫ t, χ t) = 1) :
    (∫ t : ℝ, corrected v χ (p,t) - axis k) = 0 := by
  simp only [corrected, sub_right_comm (v (p,_)) (_ • _) (axis k)]
  rw [integral_sub hv (hc.smul_const (jump v p)), integral_smul_const, h, one_smul]
  exact sub_self _

lemma graph_injective (w : Col k) (hw : w ≠ 0) (g : CoreSpec.E (k-1) → Col k) :
    Function.Injective (fun p : CoreSpec.E (k-1) × ℝ => (p.1,g p.1 + p.2 • w)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  exact Prod.ext rfl (smul_left_injective ℝ hw (add_left_cancel h))

open SmoothManifolds.EuclideanCompactResults
variable {ρ σ ε : ℝ}

lemma sq_norm_le (z : Joint k) : ‖z‖^2 ≤ roundSq z := by
  simp only [Prod.norm_def, Real.norm_eq_abs, roundSq]
  rcases le_total ‖z.1.1‖ |z.1.2| with h|h <;>
    first | rw [max_eq_left h] | rw [max_eq_right h]
  all_goals
    rw [max_def]
    split <;> (try simp only [sq_abs]) <;> nlinarith [sq_nonneg ‖z.1.1‖, sq_nonneg z.1.2, sq_nonneg z.2]

lemma outside (hv : bubble v ρ σ) (z : Joint k) (h : ρ ≤ ‖z‖) (hr : 0 < ρ) :
    v z = axis k := hv.2.2.1 z ((pow_le_pow_left₀ hr.le h 2).trans (sq_norm_le z))

lemma unit_bound (hv : bubble v ρ σ) (z : Joint k) : ‖v z - axis k‖ ≤ 2 := by
  have h := hv.2.1 z
  have g := sq_norm_le (v z).2
  have a : ‖v z‖ ≤ 1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖(v z).2‖]
    · nlinarith [sq_nonneg (v z).1]
  exact (norm_sub_le _ _).trans (by simp [axis]; linarith)

def beta (v : Joint k → Col k) (z : ℝ × Base k) := v z.swap - axis k

lemma beta_smooth (hv : bubble v ρ σ) : ContDiff ℝ ∞ (beta v) :=
  (hv.1.comp (contDiff_snd.prodMk contDiff_fst)).sub contDiff_const

lemma beta_support (hv : bubble v ρ σ) (hr : 0 < ρ) : HasCompactSupport (beta v) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × Base k) ρ)
  intro p hp
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hp
  exact sub_eq_zero.mpr (outside hv _ (by simpa [Prod.norm_def,max_comm] using hp.le) hr)

lemma primitive (hv : bubble v ρ σ) (hr : 0 < ρ) (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) :
    ContDiff ℝ ∞ (height v χ) ∧
    ∀ z, fderiv ℝ (height v χ) z (0,1) = corrected v χ z := by
  have hb := beta_smooth hv
  have hk := beta_support hv hr
  let L := lowerPrimitive (fun p : ℝ × Base k => correctedCoefficient (beta v) χ p.1 p.2)
  have eq : height v χ = fun z => z.2 • axis k + L z.swap := by
    funext z
    simp only [CoreMovieSpec.height,CoreMovieSpec.shift,L,lowerPrimitive,correctedCoefficient,beta,corrected,jump,
      Prod.swap_prod_mk,Prod.fst_swap,Prod.snd_swap,sub_right_comm (v (_,_)) (_ • _) (axis k)]
  rw [eq]
  constructor
  · exact (contDiff_snd.smul contDiff_const).add
      ((corrected_lowerPrimitive_contDiff _ _ hb hc hk hs).comp
        (contDiff_snd.prodMk contDiff_fst))
  · intro z
    have hd := corrected_lowerPrimitive_hasFDerivAt _ _ hb hc hk hs z.swap
    have sw := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul_const (axis k)).add (hd.comp z sw)
    rw [show fderiv ℝ (fun z : Joint k => z.2 • axis k + L z.swap) z = _ from h.fderiv]
    simp [ContinuousLinearMap.comp_apply,correctedCoefficient,beta,corrected,jump]
    abel


def flipLast (k : ℕ) (σ : ℝ) : Joint k →L[ℝ] Joint k :=
  (ContinuousLinearMap.id ℝ (Base k)).prodMap (σ • ContinuousLinearMap.id ℝ ℝ)

lemma flip_sq (hs : σ = 1 ∨ σ = -1) (z : Joint k) :
    roundSq (flipLast k σ z) = roundSq z := by
  change ‖z.1.1‖^2 + z.1.2^2 + (σ * z.2)^2 = _
  rcases hs with rfl|rfl <;> simp [roundSq]

lemma scale_sq (a : ℝ) (z : Joint k) : roundSq (a • z) = a^2 * roundSq z := by
  simp [roundSq, norm_smul,mul_pow]
  ring

lemma sign_det (hs : σ = 1 ∨ σ = -1) (a : ℝ) (ha : 0 < a) :
    0 < σ * (a • flipLast k σ).det := by
  change 0 < σ * LinearMap.det (a • LinearMap.prodMap
    (LinearMap.id : Base k →ₗ[ℝ] Base k) (σ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))
  rw [LinearMap.det_smul,LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_ring]
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,mul_one,one_mul]
  rcases hs with rfl|rfl <;> simp only [neg_mul,one_mul,mul_neg,mul_one,neg_neg] <;> positivity

set_option synthInstance.maxHeartbeats 100000
lemma make_bubble (k : ℕ) (hr : 0 < ρ) (hs : σ = 1 ∨ σ = -1) :
    ∃ v : Joint k → Col k, bubble v ρ σ := by
  let q : Joint k → ℝ := roundSq
  have hq : ContDiff ℝ ∞ q := by
    unfold q roundSq
    exact (((contDiff_fst.comp contDiff_fst).norm_sq ℝ).add
      ((contDiff_snd.comp contDiff_fst).pow 2)).add (contDiff_snd.pow 2)
  have h0 : q 0 = 0 := by simp [q,roundSq]
  have hpos (z : Joint k) (hz : z ≠ 0) : 0 < q z :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hz) _) (sq_norm_le z)
  let b := fun z => Real.smoothTransition (ρ^2 - q z)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub hq)
  have hb0 : 0 < b 0 := Real.smoothTransition.pos_of_pos (by rw [h0,sub_zero]; exact pow_pos hr _)
  let D := fun z => q z + b z ^ 2
  have hd (z) : 0 < D z := by
    by_cases hz : z = 0
    · subst z; unfold D; rw [h0]; positivity
    · exact add_pos_of_pos_of_nonneg (hpos z hz) (sq_nonneg _)
  have hD := hq.add (hb.pow 2)
  let a := fun z => 2 * b z / D z
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_const.mul hb).div hD (fun z => (hd z).ne')
  let v : Joint k → Col k := fun z =>
    ((q z - b z ^ 2) / D z, a z • flipLast k σ z)
  refine ⟨v, ((hq.sub (hb.pow 2)).div hD (fun z => (hd z).ne')).prodMk
    (ha.smul (flipLast k σ).contDiff), ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [v,a]
    rw [scale_sq, flip_sq hs]
    change ((q z - b z ^ 2) / D z)^2 + (2 * b z / D z)^2 * q z = 1
    have hn := (hd z).ne'
    field_simp
    unfold D
    ring
  · intro z hz
    have e : b z = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz)
    have hn : q z ≠ 0 := (lt_of_lt_of_le (pow_pos hr 2) hz).ne'
    simp [v,a,D,e,axis,hn]
  · intro z
    constructor
    · intro h
      have e : (q z - b z ^ 2) / D z = -1 := congrArg Prod.fst h
      rw [div_eq_iff (hd z).ne'] at e
      unfold D at e
      by_contra hz
      linarith [hpos z hz]
    · rintro rfl
      simp [v,D,h0,axis,hb0.ne']
  · have H := ((ha.differentiable (by simp)) 0).hasFDerivAt.smul
      ((flipLast k σ).hasFDerivAt (x := 0))
    change 0 < σ * (fderiv ℝ (a • ⇑(flipLast k σ)) 0).det
    rw [H.fderiv]
    simp only [map_zero, ContinuousLinearMap.smulRight_zero, add_zero]
    exact sign_det hs _ (div_pos (mul_pos two_pos hb0) (hd 0))


lemma total_bound (hv : bubble v ρ σ) (hr : 0 < ρ) (p : Base k) :
    (∫ t : ℝ, ‖v (p,t) - axis k‖) ≤ 4 * ρ := by
  have h (t : ℝ) (ht : t ∉ Set.Icc (-ρ) ρ) : ‖v (p,t) - axis k‖ = 0 := by
    have h' : ρ ≤ |t| := le_of_not_ge (fun h => ht (abs_le.mp h))
    rw [outside hv _ (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_of_le_right h') hr,
      sub_self,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := 2) (fun t _ => by rw [norm_norm]; exact unit_bound hv _))
  rw [Real.volume_real_Icc_of_le (by linarith : -ρ ≤ ρ)]
  linarith

lemma jump_bound (hv : bubble v ρ σ) (hr : 0 < ρ) (p : Base k) :
    ‖jump v p‖ ≤ 4 * ρ :=
  (norm_integral_le_integral_norm _).trans (total_bound hv hr p)

lemma shift_bound (hv : bubble v ρ σ) (hr : 0 < ρ) (hi : Integrable χ)
    (hn : ∀ t, 0 ≤ χ t) (hu : (∫ t, χ t) = 1) (z : Joint k) :
    ‖CoreMovieSpec.shift v χ z‖ ≤ 8 * ρ := by
  have h : Integrable (fun t : ℝ => v (z.1,t) - axis k) :=
    compact_slice_integrable _ (beta_smooth hv).continuous (beta_support hv hr) z.1
  simp only [CoreMovieSpec.shift,corrected,sub_right_comm (v (_,_)) (_ • _) (axis k)]
  rw [integral_sub h.restrict (hi.restrict.smul_const _), integral_smul_const]
  apply (norm_sub_le _ _).trans
  have ha : ‖∫ t in Set.Iic z.2, v (z.1,t) - axis k‖ ≤ 4 * ρ :=
    (norm_integral_le_integral_norm _).trans
      ((setIntegral_le_integral h.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans
        (total_bound hv hr _))
  have hb : ‖∫ t in Set.Iic z.2, χ t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hn)]
    exact (setIntegral_le_integral hi (Filter.Eventually.of_forall hn)).trans_eq hu
  rw [norm_smul]
  have hj := mul_le_mul hb (jump_bound hv hr z.1) (norm_nonneg _) zero_le_one
  linarith

lemma cutoff (he : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧
      (∀ t, χ t ≠ 0 → ε/2 < t ∧ t < 3*ε/4) ∧ (∫ t, χ t) = 1 := by
  let f : ContDiffBump (5*ε/8) := ⟨ε/16, ε/8, by positivity, by linarith⟩
  refine ⟨f.normed volume,f.contDiff_normed,f.hasCompactSupport_normed,
    f.nonneg_normed,?_,f.integral_normed⟩
  intro t ht
  change t ∈ Function.support (f.normed volume) at ht
  rw [f.support_normed_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at ht
  change -(ε/8) < t - 5*ε/8 ∧ t - 5*ε/8 < ε/8 at ht
  constructor <;> linarith

lemma shift_vanish (hv : bubble v ρ σ) (hr : 0 < ρ) (hs : ρ < ε/4)
    (hc : ∀ t, χ t ≠ 0 → ε/2 < t ∧ t < 3*ε/4)
    (hz : ∀ p, (∫ t : ℝ, corrected v χ (p,t) - axis k) = 0)
    (z : Joint k) (h : 3*ε/4 ≤ ‖z‖) : CoreMovieSpec.shift v χ z = 0 := by
  have he : 0 < ε := by linarith
  rw [Prod.norm_def,Real.norm_eq_abs,le_max_iff] at h
  unfold CoreMovieSpec.shift
  rcases h with h|h
  · have e (t : ℝ) : v (z.1,t) = axis k :=
      outside hv _ (by rw [Prod.norm_def]; exact le_max_of_le_left (by dsimp; linarith)) hr
    simp [corrected,jump,e]
  have e (t : ℝ) (ht : 3*ε/4 ≤ |t|) : corrected v χ (z.1,t) - axis k = 0 := by
    have ec : χ t = 0 := by
      by_contra hn
      obtain ⟨a,b⟩ := hc t hn
      rw [abs_of_pos (by linarith : 0 < t)] at ht
      linarith
    have ev := outside hv (z.1,t) (by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact le_max_of_le_right (by dsimp; linarith)) hr
    simp [corrected,ev,ec]
  rcases le_abs.mp h with h|h
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_,hz]
    intro t ht
    exact e t (h.trans ((lt_of_not_ge ht).le.trans (le_abs_self t)))
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    exact e t (le_trans (by have : t ≤ z.2 := ht; linarith : 3*ε/4 ≤ -t) (neg_le_abs t))

lemma nonzero (hv : bubble v ρ σ) (hr : 0 < ρ) (hs : ρ < ε/4)
    (hc : ∀ t, χ t ≠ 0 → ε/2 < t ∧ t < 3*ε/4)
    (z : Joint k) (hb : ‖χ z.2 • jump v z.1‖ < 1/2) (r : Time) :
    v z - r.val • (χ z.2 • jump v z.1) ≠ 0 := by
  intro h
  by_cases ht : χ z.2 = 0
  · simp [ht] at h
    have e := hv.2.1 z
    simp [h,roundSq] at e
  have he := outside hv z (by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact le_max_of_le_right (le_trans (by linarith [(hc _ ht).1]) (le_abs_self _))) hr
  have a : ‖v z‖ = 1 := by simp [he,axis]
  rw [sub_eq_zero.mp h,norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property.1] at a
  nlinarith [r.property.2,norm_nonneg (χ z.2 • jump v z.1)]

/-- The product norm is the maximum of four block lengths. Controlling
each block by a quarter gives the half-unit bound in the round metric. -/
lemma round_bound (w : Col k) (hw : ‖w‖ < 1/4) :
    Real.sqrt (w.1 ^ 2 + roundSq w.2) < 1/2 := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hw
  have sq (x : ℝ) (h : |x| < 1/4) : x^2 < (1/4 : ℝ)^2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/4)])
  rw [Real.sqrt_lt' (by norm_num), roundSq]
  linarith [sq _ hw.1, sq ‖w.2.1.1‖ (by simpa using hw.2.1.1),
    sq _ hw.2.1.2, sq _ hw.2.2]

lemma small_bubble (k : ℕ) (he : 0 < ε) (hs : σ = 1 ∨ σ = -1)
    (hd : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ (ρ : ℝ) (v : Joint k → Col k), 0 < ρ ∧ ρ < ε/8 ∧ bubble v ρ σ ∧
      ∀ z : Joint k,
        let w := χ z.2 • jump v z.1
        ‖w‖ < 1/2 ∧ Real.sqrt (w.1 ^ 2 + roundSq w.2) < 1/2 := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hd.continuous
  have cp : 0 < C + 1 := by linarith [norm_nonneg (χ 0),hC 0]
  obtain ⟨ρ,hr,hl⟩ := exists_between (lt_min (by positivity : 0 < ε/8)
    (by positivity : 0 < (1/16)/(C+1)))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  obtain ⟨v,hv⟩ := make_bubble k hr hs
  refine ⟨ρ,v,hr,h1,hv,?_⟩
  intro z
  have hb : ‖χ z.2 • jump v z.1‖ < 1/4 := by
    rw [norm_smul]
    apply lt_of_le_of_lt (mul_le_mul (hC z.2) (jump_bound hv hr z.1) (norm_nonneg _)
      ((norm_nonneg _).trans (hC 0)))
    linarith [(lt_div_iff₀ cp).mp h2]
  exact ⟨hb.trans (by norm_num),round_bound _ hb⟩

theorem loop : CoreMovieSpec.loop := by
  intro k _ ε he σ hs
  obtain ⟨χ,hd,hk,hn,hc,hu⟩ := cutoff he
  obtain ⟨ρ,v,hr,h1,hv,bounds⟩ := small_bubble k he hs hd hk
  have h3 : ρ < ε/4 := by linarith
  have hi : Integrable χ := hd.continuous.integrable_of_hasCompactSupport hk
  have hz (p : Base k) := cancellation (v := v) p
    (compact_slice_integrable _ (beta_smooth hv).continuous (beta_support hv hr) p) hi hu
  obtain ⟨hf,hf'⟩ := primitive hv hr hd hk
  refine ⟨ρ,v,χ,hr,h3,hv,hd,hc,hu,hz,hf,?_⟩
  intro z
  have hb := (bounds z).1
  have hne := nonzero hv hr h3 hc z hb
  refine ⟨hb,hne,lt_of_le_of_lt (shift_bound hv hr hi hn hu z) (by linarith),
    shift_vanish hv hr h3 hc hz z,hf' z,?_⟩
  intro r
  have hw : corrected v χ z ≠ 0 := by simpa [corrected] using hne 1
  exact graph_injective _ hw (fun u => r.val • fderiv ℝ (CoreMovieSpec.height v χ) z ((u,0),0))

section
open P202Specs.Topology
open MovieSpherePatchSpec (Spatial sheetBase Patch)

/-- Read both signs in the same based homotopy group. Reversing the
movie parameter gives the inverse class, with the same spatial box.
The cubes are the actual spatial derivatives of the smooth patches. -/
theorem local_generators (n : ℕ) (hk : 2 ≤ n+1) (he : 0 < ε) :
    ∃ (B : MovieInsertion.BallParam (n+1) (Spatial (n+1))) (p : Patch (n+1))
      (u v : CubeMap (n+2) (sheetBase (n+1))),
      MovieInsertion.Realizes B ε u p ∧
      MovieInsertion.Realizes B ε v (fun s => p (1-s)) ∧
      cubeClass v = (cubeClass u)⁻¹ ∧
      ∀ z : HigherPi (n+2) _ (sheetBase (n+1)), ∃ m : ℤ, cubeClass u ^ m = z := by
  obtain ⟨B⟩ := MovieInsertion.spatialBox n
  obtain ⟨p,u,hu,cancel⟩ := MovieInsertion.realizeOne loop rfl hk B he
  refine ⟨B,p,u,_,hu,hu.reverse,MovieInsertion.reverse_class _ _,?_⟩
  intro z
  obtain ⟨b,hb⟩ := C1_1.representatives.1 (n+1) _ _ z⁻¹
  obtain ⟨l,w,hw,h⟩ := cancel b
  have eq := (C1_1.representatives.2 _ _ _ _ _).mpr h
  rw [MovieInsertion.prepend_class,hb] at eq
  change cubeClass w ^ l * z⁻¹ = 1 at eq
  have ew := mul_inv_eq_one.mp eq
  rcases hw with rfl|rfl
  · exact ⟨l,by simpa using ew⟩
  · rw [MovieInsertion.reverse_class, inv_pow] at ew
    exact ⟨-(l : ℤ),by simpa using ew⟩
end


def clamp : ℝ → Time := Set.projIcc 0 1 zero_le_one
lemma clamp_cont : Continuous clamp := continuous_projIcc
@[simp] lemma clamp_val (t : Time) : clamp t.val = t := Set.projIcc_val _ _
@[simp] lemma clamp_zero : clamp 0 = 0 := clamp_val 0
@[simp] lemma clamp_one : clamp 1 = 1 := clamp_val 1

/-- Retraction of the square to three edges, in coordinates running
from -1 through 0 and 1 to 2. -/
lemma fill {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (a b h : C(Time × Y,Z))
    (ha : ∀ y, a (0,y) = h (0,y)) (hb : ∀ y, b (0,y) = h (1,y)) :
    ∃ H : C(Time × Time × Y,Z),
      (∀ r y, H (0,r,y) = a (r,y) ∧ H (1,r,y) = b (r,y)) ∧
      ∀ s y, H (s,0,y) = h (s,y) := by
  let g : ℝ × Y → Z := fun z => if z.1 ≤ 1 then h (clamp z.1,z.2) else b (clamp (z.1-1),z.2)
  have hg : Continuous g := by
    unfold g
    apply Continuous.if_le _ _ continuous_fst continuous_const
    · intro z hz
      simp [hz,hb]
    · exact h.continuous.comp ((clamp_cont.comp continuous_fst).prodMk continuous_snd)
    · exact b.continuous.comp ((clamp_cont.comp (continuous_fst.sub continuous_const)).prodMk
        continuous_snd)
  let f : ℝ × Y → Z := fun z => if z.1 ≤ 0 then a (clamp (-z.1),z.2) else g z
  have hf : Continuous f := by
    unfold f
    apply Continuous.if_le _ hg continuous_fst continuous_const
    · intro z hz
      simp [g,hz,ha]
    · exact a.continuous.comp ((clamp_cont.comp continuous_fst.neg).prodMk continuous_snd)
  let u : Time × Time × Y → ℝ × Y :=
    fun z => ((1+2*z.2.1.val)*z.1.val-z.2.1.val,z.2.2)
  have hu : Continuous u := by unfold u; fun_prop
  refine ⟨⟨f ∘ u,hf.comp hu⟩,?_,?_⟩
  · intro r y
    change f ((1+2*r.val)*0-r.val,y) = _ ∧ f ((1+2*r.val)*1-r.val,y) = _
    rw [show (1+2*r.val)*1-r.val = 1+r.val by ring]
    constructor
    · simp [f,r.property.1]
    · have hp : ¬ 1+r.val ≤ 0 := by linarith [r.property.1]
      simp only [f,hp,ite_false,g]
      split
      · have he : r = 0 := Subtype.ext (by change r.val = 0; linarith [r.property.1])
        subst r
        simp [hb]
      · simp
  · intro s y
    change f ((1+2*0)*s.val-0,y) = _
    simp only [mul_zero,add_zero,one_mul,sub_zero,f]
    split
    · have he : s = 0 := Subtype.ext (by change s.val = 0; linarith [s.property.1])
      subst s
      simp [ha]
    · simp [g,s.property.2]

theorem initial (hd : HMarkedDisk.Spec.good d) (A B : ListData P x d m)
    (he : ∀ i, cls (A.a i) = cls (B.a i)) :
    ∃ F : Family P.M k m, cores A B F ∧
      (∀ i, Continuous (fun p : Time × S k => atCore (P := P) F p.1 (i,p.2))) ∧
      (∀ i y, atCore (P := P) F 0 (i,y) = foot A i y ∧
        atCore (P := P) F 1 (i,y) = foot B i y) := by
  classical
  choose G h hg hm hh hr using fun i => paired hd A B i (he i)
  let edge (C : ListData P x d m) (i : Fin m) : C(Time × S k,P.M) :=
    ⟨fun z => (C.ext i).H (z.1,z.2,center (k+1)),
      (C.ext i).H.continuous.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const))⟩
  choose H hend hstart using fun i => fill (edge A i) (edge B i) (h i)
    (fun y => ((A.ext i).start _).trans (hh i y).1.symm)
    (fun y => ((B.ext i).start _).trans (hh i y).2.symm)
  let F : Family P.M k m := fun i z =>
    if hy : z.2.1 ∈ Metric.sphere (0 : N k) 1 then H i (clamp z.1,1,⟨z.2.1,hy⟩) else x
  have eq (i) (s : Time) (y : S k) : atCore (P := P) F s (i,y) = H i (s,1,y) := by
    simp [atCore,F,pt]
  refine ⟨F,?_,?_,?_⟩
  · intro i
    refine ⟨G i,H i,hg i,hm i,hend i,?_⟩
    intro s y
    rw [hstart,eq]
    exact ⟨(hr i s y).1,rfl,(hr i s y).2⟩
  · intro i
    simp only [eq]
    exact (H i).continuous.comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))
  · intro i y
    rw [eq,eq,(hend i 1 y).1,(hend i 1 y).2]
    exact ⟨(A.ext i).finish _,(B.ext i).finish _⟩


/-- Scale from the middle of the bottom edge to fit a homotopy of
the top edge while retaining all other parametrizations. -/
lemma change_top {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (H K : C(Time × Time × Y,Z))
    (h0 : ∀ s y, K (0,s,y) = H (s,1,y))
    (hside : ∀ t s y, s = 0 ∨ s = 1 → K (t,s,y) = H (s,1,y)) :
    ∃ J : C(Time × Time × Y,Z),
      (∀ s r y, s = 0 ∨ s = 1 ∨ r = 0 → J (s,r,y) = H (s,r,y)) ∧
      ∀ s y, J (s,1,y) = K (1,s,y) := by
  let m : Time → ℝ := fun s => max (1/2) |2*s.val-1|
  have hm (s) : 1/2 ≤ m s := le_max_left _ _
  have hu (s) : m s ≤ 1 := by
    unfold m
    exact max_le (by norm_num) (abs_le.mpr (by constructor <;> linarith [s.property.1,s.property.2]))
  let d : Time × Time × Y → ℝ := fun z => max (m z.1) (1-z.2.1.val)
  have hd : Continuous d := by unfold d m; fun_prop
  have hp (z) : 0 < d z := lt_of_lt_of_le (by linarith [hm z.1] : 0 < m z.1) (le_max_left _ _)
  let u : Time × Time × Y → Time := fun z => clamp ((2*z.1.val-1)/d z/2+1/2)
  have hc : Continuous u := by
    apply clamp_cont.comp
    exact ((((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const).div hd (fun z => (hp z).ne')).div_const _).add continuous_const
  let a : Time × Time × Y → Z := fun z => H (u z,clamp (z.2.1.val/d z),z.2.2)
  let b : Time × Time × Y → Z := fun z =>
    K (clamp (2*z.2.1.val-1),clamp ((2*z.1.val-1)/max z.2.1.val (1/2)/2+1/2),z.2.2)
  have ca : Continuous a := by
    apply H.continuous.comp
    exact hc.prodMk ((clamp_cont.comp ((continuous_subtype_val.comp continuous_snd.fst).div
      hd fun z => (hp z).ne')).prodMk continuous_snd.snd)
  have cb : Continuous b := by
    unfold b
    have c := clamp_cont
    fun_prop (disch := intros; positivity)
  let J : Time × Time × Y → Z := fun z => if z.2.1.val ≤ d z then a z else b z
  have cj : Continuous J := by
    apply ca.if_le cb (continuous_subtype_val.comp continuous_snd.fst) hd
    rintro ⟨s,r,y⟩ he
    change r.val = d (s,r,y) at he
    have hle : 1/2 ≤ r.val := he.symm ▸ (hm s).trans (le_max_left _ _)
    change H (u (s,r,y),clamp (r.val/d (s,r,y)),y) =
      K (clamp (2*r.val-1),clamp ((2*s.val-1)/max r.val (1/2)/2+1/2),y)
    rw [he,div_self (hp _).ne',clamp_one,max_eq_left (he ▸ hle)]
    change _ = K (_,u (s,r,y),_)
    by_cases h : d (s,r,y) = 1/2
    · rw [show 2*d (s,r,y)-1 = 0 by rw [h]; norm_num,clamp_zero,h0]
    apply Eq.symm
    apply hside
    have e : d (s,r,y) = |2*s.val-1| := by
      change max (max (1/2) |2*s.val-1|) (1-r.val) = _
      unfold d m at he h
      dsimp only at he h
      rw [max_eq_left (by linarith [le_max_left (1/2 : ℝ) |2*s.val-1|] :
        1-r.val ≤ max (1/2) |2*s.val-1|)] at h ⊢
      exact max_eq_right (le_of_not_ge (fun h' => h (max_eq_left h')))
    unfold u
    dsimp only
    rcases le_total 0 (2*s.val-1) with hn|hn
    · right
      rw [abs_of_nonneg hn] at e
      rw [← e,div_self (hp _).ne',show (1:ℝ)/2+1/2 = 1 by norm_num,clamp_one]
    · left
      rw [abs_of_nonpos hn] at e
      rw [show 2*s.val-1 = -d (s,r,y) by linarith, neg_div,div_self (hp _).ne',
        show (-1:ℝ)/2+1/2 = 0 by norm_num,clamp_zero]
  refine ⟨⟨J,cj⟩,?_,?_⟩
  · intro s r y h
    have e : d (s,r,y) = 1 := by
      change max (m s) (1-r.val) = 1
      rcases h with h|h|h <;> subst_vars
      · norm_num [m,max_eq_left (by linarith [r.property.1] : 1-r.val ≤ 1)]
      · norm_num [m,max_eq_left (by linarith [r.property.1] : 1-r.val ≤ 1)]
      · simpa using max_eq_right (hu s)
    change J (s,r,y) = _
    simp [J,e,r.property.2,a,u,show (2*s.val-1)/2+2⁻¹ = s.val by ring]
  · intro s y
    have e : d (s,1,y) ≤ 1 := max_le (hu s) (by norm_num)
    by_cases hl : (1:ℝ) ≤ d (s,1,y)
    · have eq := le_antisymm e hl
      have me : m s = 1 := by simpa [d,max_eq_left (by linarith [hm s] : 0 ≤ m s)] using eq
      have se : s = 0 ∨ s = 1 := by
        unfold m at me
        rw [max_def] at me
        split at me
        · rcases le_total 0 (2*s.val-1) with h|h
          · rw [abs_of_nonneg h] at me; right; exact Subtype.ext (by change s.val = 1; linarith)
          · rw [abs_of_nonpos h] at me; left; exact Subtype.ext (by change s.val = 0; linarith)
        · norm_num at me
      change J (s,1,y) = _
      simp [J,eq,a,u,show (2*s.val-1)/2+2⁻¹ = s.val by ring,hside 1 s y se]
    · change J (s,1,y) = _
      norm_num [J,hl,b,show (2*s.val-1)/2+1/2 = s.val by ring,max_eq_left (by norm_num : (1:ℝ)/2 ≤ 1)]


theorem move_cores (A B : ListData P x d m) (F L : Family P.M k m)
    (h : cores A B F) (hmove : MovieImmersionSpec.Move P F L) :
    cores A B L := by
  intro i
  obtain ⟨G,H,hg,hm,he,hr⟩ := h i
  obtain ⟨K,h0,h1,hend⟩ := hmove i
  obtain ⟨J,j0,j1⟩ := change_top H K (fun s y => (h0 s y).trans (hr s y).2.1.symm)
    (fun t s y e => (hend t s y e).trans (hr s y).2.1.symm)
  refine ⟨G,J,hg,hm,?_,?_⟩
  · intro r y
    rw [j0 0 r y (Or.inl rfl),j0 1 r y (Or.inr (Or.inl rfl))]
    exact he r y
  · intro s y
    rw [j0 s 0 y (Or.inr (Or.inr rfl)),j1,h1]
    exact ⟨(hr s y).1,rfl,(hr s y).2.2⟩

/-- Completing the normal columns preserves the centers pointwise, so
the same disks and attaching homotopies still give the required cores. -/
lemma cores_of_eq {A B : ListData P x d m} {F L : Family P.M k m}
    (h : cores A B F)
    (he : ∀ s b, atCore (P := P) L s b = atCore (P := P) F s b) :
    cores A B L := by
  intro i
  obtain ⟨G,H,hg,hm,hext,hr⟩ := h i
  refine ⟨G,H,hg,hm,hext,?_⟩
  intro s y
  rw [he]
  exact hr s y

section
open scoped Manifold InnerProductSpace
open Bundle

/-- A continuous family of tangent bases has a single orientation sign.
In each bundle chart the comparison determinant stays nonzero. -/
lemma frame_sign {M : Manifold} (o : GEO12.Orientation M)
    (p : Time → M) (cp : Continuous p) (c : ∀ t, Frame M (p t))
    (hc : ∀ j, Continuous (fun t => (⟨p t,c t j⟩ : TangentBundle M.model M))) :
    o.sign (p 0) (c 0) = o.sign (p 1) (c 1) := by
  classical
  let f := fun t => o.sign (p t) (c t)
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let e := trivializationAt (V M.dim) (TangentSpace M.model) (p t)
    let a := Pi.basisFun ℝ (Fin M.dim)
    let b : ∀ x, Frame M x := fun x => if h : x ∈ e.baseSet then e.basisAt a h else a
    have hb : FrameOn M e.baseSet b := by
      intro i
      apply (e.contMDiffOn_localFrame_baseSet (I := M.model) ∞ a i).congr
      intro x hx
      simp [b,hx]
    let W := p ⁻¹' e.baseSet
    have ht : t ∈ W := FiberBundle.mem_baseSet_trivializationAt (V M.dim) (TangentSpace M.model) (p t)
    apply ContinuousOn.continuousAt _ ((e.open_baseSet.preimage cp).mem_nhds ht)
    rw [continuousOn_iff_continuous_domRestrict]
    let D (z : W) := (b (p z.val)).toMatrix (c z.val)
    have cd : Continuous D := by
      apply continuous_matrix
      intro i j
      have h := (e.continuousOn.comp_continuous
        ((hc j).comp (continuous_subtype_val (p := fun z => z ∈ W)))
        (fun z => e.mem_source.mpr z.property)).snd
      apply ((continuous_apply i).comp h).congr
      intro z
      have hz : p z.val ∈ e.baseSet := z.property
      simp [D,b,hz,Module.Basis.toMatrix_apply,Trivialization.basisAt,a]
    have cs : Continuous fun z : W => polarity (D z).det :=
      continuous_iff_continuousAt.mpr fun z =>
        (NormalBundles.pol_cont (show (D z).det ≠ 0 from NormalBundles.nz _ _)).comp
          (f := fun v => (D v).det) cd.matrix_det.continuousAt
    have co := (o.continuous _ e.open_baseSet b hb).comp_continuous
      (cp.comp (continuous_subtype_val (p := fun z => z ∈ W))) (fun w => w.property)
    exact (cs.mul co).congr fun z => (o.change _ (b (p z.val)) (c z.val)).symm
  have finite : (Set.range f).Finite := by
    apply (Set.toFinite ({1,-1} : Set ℝ)).subset
    rintro _ ⟨t,rfl⟩
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit _ _)
  exact (isPreconnected_range cf).isDiscrete_iff_subsingleton.mp finite.isDiscrete
    (Set.mem_range_self 0) (Set.mem_range_self 1)

private lemma sign_of_embedded {u v : P.M} (e : u = v)
    (a : Frame P.M u) (b : Frame P.M v)
    (h : ∀ j, derivative P.M P.b.emb u (a j) = derivative P.M P.b.emb v (b j)) :
    P.o.sign _ a = P.o.sign _ b := by
  subst v
  have eq : a = b := DFunLike.ext _ _ fun j => P.b.regular.2.2 _ (h j)
  rw [eq]

/-- The common orientation convention is necessary for the prescribed
actual frames. A reflection at just one end cannot be joined by a
regular movie, even when it fixes every center. -/
theorem orientation_of_regular {A B : ListData P x d m} {F : Family P.M k m}
    (h : regular (P := P) F)
    (left : collar (P := P) F A 0) (right : collar (P := P) F B 1) :
    sameOrientation A B := by
  intro i y w hw a b ha hb
  let U := Tangent P.M (foot A i y)
  let s : U →ₗ[ℝ] T k := a.constr ℝ w
  have sw (j) : s (a j) = w j := a.constr_basis ℝ w j
  have sec : (MovieFormal.tubeD A i y).comp s = LinearMap.id := by
    apply a.ext
    intro j
    rw [LinearMap.comp_apply,sw]
    exact (ha j).symm
  have tan (u : U) : inner ℝ y.val (s u).1 = 0 := by
    let l := (innerSL ℝ y.val).toLinearMap.comp (LinearMap.fst ℝ (N k) (N k))
    have e : l.comp s = 0 := by
      apply a.ext
      intro j
      rw [LinearMap.comp_apply,sw]
      exact hw j
    exact DFunLike.congr_fun e u
  let z (t : Time) := (t.val,pt y)
  have cz : Continuous z := continuous_subtype_val.prodMk continuous_const
  let p := F i ∘ z
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t =>
    (h i t y).1.continuousAt.comp (f := z) cz.continuousAt
  let D (t : Time) := mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F i) (z t)
  let L (t : Time) : U →ₗ[ℝ] Tangent P.M (p t) :=
    (D t).toLinearMap.comp ((LinearMap.inr ℝ ℝ (T k)).comp s)
  have inj (t : Time) : Function.Injective (L t) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have eq := (h i t y).2.2 _ _ (tan u) hu
    have he : s u = 0 := Prod.ext eq.1 eq.2
    have e := DFunLike.congr_fun sec u
    rw [LinearMap.comp_apply,he,map_zero] at e
    exact e.symm
  let E (t : Time) := LinearEquiv.ofBijective (L t)
    ⟨inj t,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (inj t)⟩
  let c (t : Time) := a.map (E t)
  have act (t : Time) (j) : c t j = D t (0,w j) := by
    change D t (0,s (a j)) = _
    rw [sw]
  have cc (j) : Continuous fun t => (⟨p t,c t j⟩ : TangentBundle P.M.model P.M) := by
    let g : Time → TangentBundle 𝓘(ℝ,ℝ × T k) (ℝ × T k) := fun t => ⟨z t,(0,w j)⟩
    have cg : Continuous g := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ × T k)).symm.continuous.comp
      (cz.prodMk (continuous_const (y := ((0:ℝ),w j))))
    simp_rw [act]
    exact continuous_iff_continuousAt.mpr fun t =>
      ((h i t y).1.continuousAt_tangentMap (x₀ := g t) (by simp)).comp cg.continuousAt
  have endpoint (t : Time) (C : ListData P x d m) (ht : collar (P := P) F C t)
      (f : Frame P.M (foot C i y)) (hf : ∀ j, f j = MovieFormal.tubeD C i y (w j)) :
      P.o.sign _ (c t) = P.o.sign _ f := by
    apply sign_of_embedded (P := P) (ht i y).1
    intro j
    have chain := mfderiv_comp (z t) (P.b.regular.1.mdifferentiable (by simp) _)
      ((h i t y).1.mdifferentiableAt (by simp))
    have tube := mfderiv_comp (pt y) (P.b.regular.1.mdifferentiable (by simp) _)
      (((C.t i).regular (y,center _)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at chain tube
    calc
      _ = derivative P.M P.b.emb (p t) (D t (0,w j)) :=
        congrArg (derivative P.M P.b.emb (p t)) (act t j)
      _ = fderiv ℝ (P.b.emb ∘ F i) (z t) (0,w j) :=
        (DFunLike.congr_fun chain (0,w j)).symm
      _ = fderiv ℝ (P.b.emb ∘ (C.t i).ext) (pt y) (w j) := (ht i y).2 _ _ (hw j)
      _ = derivative P.M P.b.emb (foot C i y) (MovieFormal.tubeD C i y (w j)) :=
        DFunLike.congr_fun tube (w j)
      _ = _ := congrArg (derivative P.M P.b.emb (foot C i y)) (hf j).symm
  exact (endpoint 0 A left a ha).symm.trans
    ((frame_sign P.o p cp c cc).trans (endpoint 1 B right b hb))
end

/-- Regular homotopy of the framed center lists, relative to the ends. -/
theorem movie : CoreMovieSpec.movie := by
  intro X ξ k m hk P x d hd A B he ho
  obtain ⟨F,hF,cont,ends⟩ := initial hd A B he
  obtain ⟨G,ig,fg⟩ := MovieImmersion.immersion hk A B F cont ends
  have hG := move_cores A B F G hF fg
  obtain ⟨W,hw⟩ := MovieFormal.formal hk A B G ig hG ho
  obtain ⟨L,il,gl,W',hw',actual⟩ :=
    MovieInsertion.insertion loop obstruction hk A B G W ig hw
  have hL := move_cores A B G L hG gl
  obtain ⟨R,δ,hδ,eq,reg,left,right⟩ :=
    MovieCompletion.completion hk A B L W' il hw' actual
  have hR := cores_of_eq hL eq
  obtain ⟨U,ε,hε,_,full,ha,hb,gen,ru⟩ :=
    MovieGeneric.perturb hk A B R δ hδ reg left right
  exact ⟨U,ε,hε,full,ha,hb,gen,move_cores A B R U hR ru⟩

end IndexGeometry.TOP08.CoreMovie
