import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RestrictedKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace JointExpansions.AN19.RestrictedKernel
open Measure
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma energy (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  simpa [integral_complex_ofReal, ← Complex.ofReal_pow] using h.symm

lemma sqInt (u : Lp ℂ 2 μ) : Integrable (fun x => ‖u x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

variable [SFinite μ]
local notation "H" => Lp ℂ 2 μ
local notation "P" => Lp ℂ 2 (μ.prod μ)

def act (u : P) (f : H) (x : X) := ∫ y, u (x,y) * f y ∂μ

lemma rows (u : P) : ∀ᵐ x ∂μ, MemLp (fun y => u (x,y)) 2 μ := by
  filter_upwards [(Lp.aestronglyMeasurable u).prodMk_left, (sqInt u).prod_right_ae]
    with x hx hy using (memLp_two_iff_integrable_sq_norm hx).mpr hy

lemma rowRep (u : P) : ∀ᵐ x ∂μ, ∃ v : H,
    ‖v‖ ^ 2 = (∫ y, ‖u (x,y)‖ ^ 2 ∂μ) ∧ ∀ f : H, act u f x = ⟪v,f⟫_ℂ := by
  filter_upwards [rows u] with x hx
  have hv : MemLp (fun y => conj (u (x,y))) 2 μ :=
    hx.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hx.aestronglyMeasurable)
      (Eventually.of_forall fun y => by simp)
  refine ⟨hv.toLp _, ?_, ?_⟩
  · rw [energy]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    simp [hy]
  · intro f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with y hy
    simp [hy, RCLike.inner_apply, mul_comm]

lemma actBound (u : P) (f : H) : ∀ᵐ x ∂μ,
    ‖act u f x‖ ^ 2 ≤ (∫ y, ‖u (x,y)‖ ^ 2 ∂μ) * ‖f‖ ^ 2 := by
  filter_upwards [rowRep u] with x hx
  obtain ⟨v,hv,h⟩ := hx
  rw [h, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma actMem (u : P) (f : H) : MemLp (act u f) 2 μ := by
  have hm : AEStronglyMeasurable (act u f) μ :=
    ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    (((sqInt u).integral_prod_left.mul_const _).mono_nonneg (hm.norm.pow 2)
      (Eventually.of_forall fun x => sq_nonneg _) (actBound u f))

def out (u : P) (f : H) : H := (actMem u f).toLp _
lemma outAE (u : P) (f : H) : ⇑(out u f) =ᵐ[μ] act u f := (actMem u f).coeFn_toLp

lemma outBound (u : P) (f : H) : ‖out u f‖ ≤ 1 * ‖u‖ * ‖f‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, energy, energy u, integral_prod _ (sqInt u), ← integral_mul_const]
  apply integral_mono_ae (sqInt _) ((sqInt u).integral_prod_left.mul_const _)
  filter_upwards [outAE u f, actBound u f] with x hx hy
  rw [hx]
  exact hy

def rowMap (u : P) : H →ₗ[ℂ] H where
  toFun := out u
  map_add' f g := by
    apply Lp.ext
    filter_upwards [outAE u (f+g), Lp.coeFn_add (out u f) (out u g),
      outAE u f, outAE u g, rowRep u] with x ha hb hc hd he
    obtain ⟨v,_,h⟩ := he
    simp only [ha,hb,Pi.add_apply,hc,hd,h,inner_add_right]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [outAE u (c • f), Lp.coeFn_smul c (out u f),
      outAE u f, rowRep u] with x ha hb hc he
    obtain ⟨v,_,h⟩ := he
    simp only [RingHom.id_apply,ha,hb,Pi.smul_apply,hc,h,inner_smul_right,smul_eq_mul]

def kernelMap (μ : Measure X) [SFinite μ] :
    Lp ℂ 2 (μ.prod μ) →ₗ[ℂ] Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := rowMap
  map_add' u v := by
    ext1 f
    apply Lp.ext
    change ⇑(out (u+v) f) =ᵐ[μ] ⇑(out u f + out v f)
    filter_upwards [outAE (u+v) f, Lp.coeFn_add (out u f) (out v f),
      outAE u f, outAE v f, ae_ae_of_ae_prod (Lp.coeFn_add u v), rows u, rows v]
      with x ha hb hc hd he hu hv
    simp only [ha,hb,Pi.add_apply,hc,hd,act]
    refine Eq.trans ?_ (integral_add (hu.integrable_mul (Lp.memLp f)) (hv.integrable_mul (Lp.memLp f)))
    apply integral_congr_ae
    filter_upwards [he] with y hy
    simp only [hy, Pi.add_apply, add_mul]
  map_smul' c u := by
    ext1 f
    apply Lp.ext
    change ⇑(out (c • u) f) =ᵐ[μ] ⇑(c • out u f)
    filter_upwards [outAE (c • u) f, Lp.coeFn_smul c (out u f),
      outAE u f, ae_ae_of_ae_prod (Lp.coeFn_smul c u)] with x ha hb hc he
    simp only [ha,hb,Pi.smul_apply,hc,act,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    simp [hy,mul_assoc]

def realize (μ : Measure X) [SFinite μ] :=
  (kernelMap μ).mkContinuous₂ 1 (fun u f => outBound u f)

lemma hs (u : P) (n : ℕ) (e : Fin n → H) (he : Orthonormal ℂ e) :
    ∑ i, ‖realize μ u (e i)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  change ∑ i, ‖out u (e i)‖ ^ 2 ≤ _
  simp_rw [energy]
  rw [integral_prod _ (sqInt u), ← integral_finsetSum _ (fun i _ => sqInt (out u (e i)))]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => sqInt _))
    (sqInt u).integral_prod_left
  filter_upwards [rowRep u, ae_all_iff.mpr (fun i => outAE u (e i))] with x hx hy
  obtain ⟨v,hv,h⟩ := hx
  simp_rw [hy,h,← hv]
  simpa only [norm_inner_symm (𝕜 := ℂ) (e _) v] using
    (he.sum_inner_products_le (s := Finset.univ) v)

lemma compactHS {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (T : Y →L[ℂ] Y) (C : ℝ)
    (bound : ∀ n : ℕ, ∀ e : Fin n → Y, Orthonormal ℂ e →
      ∑ i, ‖T (e i)‖ ^ 2 ≤ C) : IsCompactOperator T := by
  let S : Set ℝ := {r | ∃ n : ℕ, ∃ e : Fin n → Y, Orthonormal ℂ e ∧
    r = ∑ i, ‖T (e i)‖ ^ 2}
  have hb : BddAbove S := ⟨C, by
    rintro _ ⟨n,e,he,rfl⟩
    exact bound n e he⟩
  have hn : S.Nonempty := ⟨_,0,Fin.elim0,⟨fun i => i.elim0, fun i => i.elim0⟩,rfl⟩
  have hc : IsClosed {A : Y →L[ℂ] Y | IsCompactOperator A} :=
    isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨r,⟨n,e,he,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (pow_pos hd 2))
  let U := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ U := Module.Finite.span_of_finite ℂ (Set.finite_range e)
  have small : ∀ v : Y, v ∈ Uᗮ → ‖v‖ = 1 → ‖T v‖ ≤ δ := by
    intro v hv hv1
    have ho : Orthonormal ℂ (Matrix.vecCons v e) := by
      refine orthonormal_vecCons_iff.mpr ⟨hv1,fun i => ?_,he⟩
      exact inner_eq_zero_symm.mp ((U.mem_orthogonal v).mp hv (e i)
        (Submodule.subset_span (Set.mem_range_self i)))
    have h := le_csSup hb (show (∑ i, ‖T (Matrix.vecCons v e i)‖ ^ 2) ∈ S from
      ⟨n+1,_,ho,rfl⟩)
    rw [Fin.sum_univ_succ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at h
    nlinarith
  refine ⟨T.comp U.starProjection, ?_, ?_⟩
  · exact (isCompactOperator_of_locallyCompactSpace_dom U.orthogonalProjectionOnto).clm_comp
      (T.comp U.subtypeL)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2*δ by positivity) ?_)
    (by unfold δ; linarith)
  intro x
  let v := x - U.starProjection x
  change ‖T x - T (U.starProjection x)‖ ≤ _
  rw [← map_sub]
  change ‖T v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv,map_zero,norm_zero]; positivity
  have hp := norm_pos_iff.mpr hv
  have ha := small ((‖v‖ : ℂ)⁻¹ • v)
    (Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal x))
    (by simp [norm_smul,hv])
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,inv_mul_le_iff₀ hp] at ha
  have hle : ‖v‖ ≤ ‖x‖ + ‖x‖ := (norm_sub_le _ _).trans
    (add_le_add le_rfl (U.norm_starProjection_apply_le x))
  nlinarith

open scoped BoundedContinuousFunction
section Weight
variable [TopologicalSpace X] [OpensMeasurableSpace X] {w : X → ℂ}

omit [SFinite μ] in
lemma weightMem (hw : MemLp w 2 μ) (b : X →ᵇ ℂ) :
    MemLp (fun x => b x * w x) 2 μ := by
  apply hw.of_le_mul (c := ‖b‖) (b.continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _)

def weightLinear (hw : MemLp w 2 μ) : (X →ᵇ ℂ) →ₗ[ℂ] H where
  toFun b := (weightMem hw b).toLp _
  map_add' b d := by
    apply Lp.ext
    filter_upwards [(weightMem hw (b+d)).coeFn_toLp,
      Lp.coeFn_add ((weightMem hw b).toLp _) ((weightMem hw d).toLp _),
      (weightMem hw b).coeFn_toLp,(weightMem hw d).coeFn_toLp] with x ha hb hc hd
    rw [ha,hb,Pi.add_apply,hc,hd]
    exact add_mul _ _ _
  map_smul' c b := by
    apply Lp.ext
    filter_upwards [(weightMem hw (c • b)).coeFn_toLp,
      Lp.coeFn_smul c ((weightMem hw b).toLp _), (weightMem hw b).coeFn_toLp]
      with x ha hb hc
    rw [RingHom.id_apply,ha,hb,Pi.smul_apply,hc]
    exact mul_assoc _ _ _

def weight (hw : MemLp w 2 μ) : (X →ᵇ ℂ) →L[ℂ] H :=
  (weightLinear hw).mkContinuous ‖hw.toLp _‖ (by
    intro b
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(weightMem hw b).coeFn_toLp, hw.coeFn_toLp] with x hx hy
    change ‖(weightMem hw b).toLp _ x‖ ≤ _
    rw [hx,hy,norm_mul]
    exact mul_le_mul_of_nonneg_right (b.norm_coe_le_norm x) (norm_nonneg _))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma expEval (b : X →ᵇ ℂ) (x : X) :
    NormedSpace.exp b x = Complex.exp (b x) := by
  let ev : (X →ᵇ ℂ) →+* ℂ :=
    { toFun := fun h => h x
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp ev (BoundedContinuousFunction.evalCLM ℂ x).continuous b

end Weight

local notation "D" => E 3
local notation "Z" => (E 3 × E 3)

lemma singular {B : Set D} {R : ℝ} (hB : B ⊆ Metric.closedBall 0 R) :
    MemLp (fun p : Z => (‖p.1 - p.2‖ : ℂ)⁻¹) 2
      ((volume.restrict B).prod (volume.restrict B)) := by
  let a := fun z : D => ‖(‖z‖ : ℂ)⁻¹‖ ^ 2
  have ha : LocallyIntegrable a volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_ ?_ ?_
    · norm_num [E, finrank_euclideanSpace_fin]
    · norm_num [E, finrank_euclideanSpace_fin]
    · refine Eventually.of_forall fun z => ?_
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      simp [a, inv_pow]
    · exact ((Complex.continuous_ofReal.comp (continuous_norm (E := D))).measurable.inv.norm.pow_const
        2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm, Measure.prod_restrict]
  · let L := Metric.closedBall (0 : D) (R+R)
    let M := Metric.closedBall (0 : D) R
    have hi : Integrable (fun p : Z => a p.1) ((volume.prod volume).restrict (L ×ˢ M)) := by
      rw [← Measure.prod_restrict]
      have : IsFiniteMeasure (volume.restrict M) :=
        isFiniteMeasure_restrict.mpr ((isCompact_closedBall _ _).measure_lt_top).ne
      exact Integrable.comp_fst (ha.integrableOn_isCompact (isCompact_closedBall _ _)) _
    have ht := ((measurePreserving_sub_prod (volume : Measure D) volume).restrict_preimage
      (measurableSet_closedBall.prod measurableSet_closedBall)).integrable_comp_of_integrable hi
    refine IntegrableOn.mono_set ht ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨?_,hB hy⟩
    simpa [Metric.mem_closedBall] using (norm_sub_le x y).trans
      (add_le_add (show ‖x‖ ≤ R by simpa using hB hx) (show ‖y‖ ≤ R by simpa using hB hy))
  · exact (Complex.continuous_ofReal.comp
      (continuous_fst.sub continuous_snd).norm).measurable.inv.aestronglyMeasurable

lemma kernelFamily (B : Set D) (hm : MeasurableSet B) (hb : Bornology.IsBounded B) :
    let ν := (volume : Measure D).restrict B
    ∃ g : ℂ → Lp ℂ 2 (ν.prod ν), AnalyticOnNhd ℂ g Set.univ ∧
      ∀ k, ⇑(g k) =ᵐ[ν.prod ν] fun p => greenKernel k (p.1 - p.2) := by
  intro ν
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  let b : Z →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => (↑(min ‖p.1 - p.2‖ |R+R|) : ℂ)) (by fun_prop) |R+R| (by
      intro p
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact min_le_right _ _)
  let c := (4 * Real.pi : ℂ)⁻¹
  let F := fun k : ℂ => c • NormedSpace.exp ((Complex.I * k) • b)
  have hF (k : ℂ) : AnalyticAt ℂ F k := by
    have h₁ : AnalyticAt ℂ (fun z : ℂ => (Complex.I * z) • b) k :=
      (analyticAt_const.mul analyticAt_id).smul analyticAt_const
    exact (analyticAt_const (v := c)).smul ((NormedSpace.exp_analytic _).comp h₁)
  refine ⟨fun k => weight (singular hR) (F k), fun k _ =>
    ((weight (singular hR)).analyticAt _).comp (hF k), ?_⟩
  intro k
  have hmem : ∀ᵐ p ∂ν.prod ν, p ∈ B ×ˢ B := by
    unfold ν
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hm.prod hm)
  refine (weightMem (singular hR) (F k)).coeFn_toLp.trans ?_
  filter_upwards [hmem] with p hp
  have hle : ‖p.1 - p.2‖ ≤ |R+R| :=
    (norm_sub_le _ _).trans ((add_le_add
      (show ‖p.1‖ ≤ R by simpa using hR hp.1)
      (show ‖p.2‖ ≤ R by simpa using hR hp.2)).trans (le_abs_self _))
  have he : b p = (‖p.1 - p.2‖ : ℂ) := congrArg Complex.ofReal (min_eq_left hle)
  change c * NormedSpace.exp ((Complex.I * k) • b) p * _ = _
  rw [expEval, BoundedContinuousFunction.smul_apply,smul_eq_mul,he]
  unfold greenKernel c
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem restrictedKernel : Expected.restrictedKernel := by
  intro B hm hb μ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨g,hg,he⟩ := kernelFamily B hm hb
  refine ⟨g,realize μ,hg,he,hs,?_,fun k => compactHS _ _ (hs (g k)),
    fun k hk => ((realize μ).analyticAt _).comp (hg k hk)⟩
  intro k f
  filter_upwards [rows (g k), outAE (g k) f, ae_ae_of_ae_prod (he k)]
    with x hx ha hy
  have eq : (fun y => g k (x,y) * f y) =ᵐ[μ] fun y => greenKernel k (x-y) * f y := by
    filter_upwards [hy] with y h using congrArg (· * f y) h
  exact ⟨(hx.integrable_mul (Lp.memLp f)).congr eq,ha.trans (integral_congr_ae eq)⟩

end JointExpansions.AN19.RestrictedKernel
