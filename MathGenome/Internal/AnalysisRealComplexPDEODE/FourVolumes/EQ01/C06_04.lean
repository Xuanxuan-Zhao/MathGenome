import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ModeExistence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EnergyControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GalerkinPath
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumes.EQ01.C06_04
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open private primitiveAC primitiveDeriv from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MatrixTime
open private pair_increments primitive_inc from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {T : {t : ℝ // 0 < t}}
local notation "μ" => Time.timeMeasure T

private lemma weak {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {u x d : ℝ → X} (hu : AbsolutelyContinuousOnInterval u 0 T.val)
    (hx : x =ᵐ[μ] u) (hd : Integrable d μ)
    (h : ∀ᵐ t ∂μ, HasDerivAt u (d t) t) : Time.HasTimeDeriv T x d := by
  have hc := hu.continuousOn
  rw [uIcc_of_le T.property.le] at hc
  refine ⟨IntegrableOn.locallyIntegrableOn (((hc.integrableOn_Icc).mono_set
    Ioo_subset_Icc_self).congr hx.symm), IntegrableOn.locallyIntegrableOn hd, ?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le T.property.le).mpr
    (show IntegrableOn d (Ioo 0 T.val) volume from hd)
  let P := fun t => (0 : X) + ∫ r in (0 : ℝ)..t, d r
  have hz : ∀ᵐ t, t ∈ uIcc 0 T.val → HasDerivAt (u - P) 0 t := by
    rw [uIcc_of_le T.property.le, ← ae_restrict_iff' measurableSet_Icc]
    unfold Time.timeMeasure Time.timeInterval at h
    rw [restrict_Ioo_eq_restrict_Icc] at h
    filter_upwards [h, primitiveDeriv T.property.le hi (0 : X)] with t ht hp
    simpa only [sub_self] using ht.sub hp
  obtain ⟨c,hc'⟩ := (hu.sub (primitiveAC hi (0 : X))).const_of_ae_hasDerivAt_zero hz
  have inc (s) (hs : s ∈ Icc 0 T.val) (t) (ht : t ∈ Icc 0 T.val) (hst : s ≤ t) :
      u t - u s = ∫ r in Ioc s t, d r := by
    rw [← primitive_inc hi s hs t ht hst]
    have he := (hc' t (by rwa [uIcc_of_le T.property.le])).trans
      (hc' s (by rwa [uIcc_of_le T.property.le])).symm
    simp only [Pi.sub_apply, zero_add] at he
    rw [sub_eq_iff_eq_add.mp he]
    abel
  intro η hη
  have cd := (contDiff_infty_iff_deriv.mp hη.1).2.continuous
  have test (s) (_ : s ∈ Icc 0 T.val) (t) (_ : t ∈ Icc 0 T.val) (hst : s ≤ t) :
      η t - η s = ∫ r in Ioc s t, deriv η r := by
    rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_deriv_eq_sub
      (fun z _ => hη.1.differentiable (by simp) z) (cd.intervalIntegrable _ _)]
  have E := (pair_increments (ContinuousLinearMap.lsmul ℝ ℝ (E := X))
    T.property.le (cd.intervalIntegrable 0 T.val).1 hi.1 test inc).2.2
  have h0 : η 0 = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).1
  have ht : η T.val = 0 := by
    by_contra hn
    exact lt_irrefl _ (hη.2.2 (subset_tsupport η hn)).2
  simp only [ContinuousLinearMap.lsmul_apply, h0, ht, zero_smul, sub_zero] at E
  rw [integral_congr_ae ((EventuallyEq.rfl (f := deriv η)).smul hx)]
  unfold Time.timeMeasure Time.timeInterval
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact neg_eq_of_add_eq_zero_right E.symm

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) {m : ℕ} (e : Fin m → V)

private lemma contract {X : Type} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    {x y : X} (h : inner 𝕜 x x = inner 𝕜 x y) : ‖x‖ ≤ ‖y‖ := by
  have hh := re_inner_le_norm (𝕜 := 𝕜) x y
  rw [← h, inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg y]

private def proj (y : H) := ∑ j, inner 𝕜 (i.val (e j)) y • e j

private lemma projected (y : H) : proj i e y ∈ Submodule.span 𝕜 (range e) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable (ho : Orthonormal 𝕜 (fun j => i.val (e j)))
include ho in
private lemma pairing (y : H) (w : V) (hw : w ∈ Submodule.span 𝕜 (range e)) :
    inner 𝕜 (i.val w) (i.val (proj i e y)) = inner 𝕜 (i.val w) y := by
  induction hw using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j, rfl⟩ := h
    have h : ∀ k, inner 𝕜 (i.val (e j)) (i.val (e k)) = if j = k then 1 else 0 :=
      orthonormal_iff_ite.mp ho j
    simp [proj, map_sum, inner_sum, inner_smul_right, h, mul_ite]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
  | smul c x _ hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]

variable (ev : Fin m → ℝ) (he : ∀ j v, inner 𝕜 (e j) v =
  (ev j : 𝕜) * inner 𝕜 (i.val (e j)) (i.val v))
include ho he in
private lemma project_bound (v : V) : ‖proj i e (i.val v)‖ ≤ ‖v‖ := by
  apply contract (𝕜 := 𝕜)
  have h (j : Fin m) : inner 𝕜 (e j) (proj i e (i.val v)) = inner 𝕜 (e j) v := by
    rw [he, he, pairing i e ho _ _ (Submodule.subset_span ⟨j,rfl⟩)]
  conv_lhs => lhs; unfold proj
  conv_rhs => lhs; unfold proj
  simp only [sum_inner, inner_smul_left, h]

include ho he in
private lemma dual_bound {w : V} (hw : w ∈ Submodule.span 𝕜 (range e))
    {A : V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ x y, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    {u : V} {f : Antidual 𝕜 V}
    (eq : ∀ z ∈ Submodule.span 𝕜 (range e), inner 𝕜 (i.val z) (i.val w) + A u z = f z) :
    ‖J i w‖ ≤ ‖f‖ + M * ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let z := proj i e (i.val v)
  have hz : J i w v = f z - A u z := by
    change inner 𝕜 (i.val v) (i.val w) = _
    rw [← eq_sub_iff_add_eq.mpr (eq z (projected i e _)), ← inner_conj_symm,
      ← pairing i e ho (i.val v) w hw, inner_conj_symm]
  rw [hz]
  refine (norm_sub_le _ _).trans ((add_le_add (f.le_opNorm z) (ha u z)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left (project_bound i e ho ev he v) (by positivity)

theorem systems (b : ℕ → V) (lams : ℕ → ℝ)
    (hb : Orthonormal 𝕜 (fun j => i.val (b j)))
    (hlam : ∀ j v, inner 𝕜 (b j) v = (lams j : 𝕜) * inner 𝕜 (i.val (b j)) (i.val v)) :
    Systems i b := by
  let := NormedSpace.restrictScalars ℝ 𝕜 V
  let : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  intro T M α ω a ha hco
  have ha' : MeasurableFamily T a |M| := by
    refine ⟨ha.1, ?_⟩
    filter_upwards [ha.2] with t ht x y
    exact (ht x y).trans (by gcongr; exact le_abs_self M)
  obtain ⟨C,hC,est⟩ := EnergyControl.estimate.{0,0,0} |M| α ω T hco.1
  refine ⟨C,hC,?_⟩
  intro f g m
  let B := fun j : Fin m => b j.val
  have onB : Orthonormal 𝕜 (fun j => i.val (B j)) := hb.comp Fin.val Fin.val_injective
  obtain ⟨u,sol,ds,uniq⟩ := GalerkinPath.existsUnique i B onB T a M ha f (Lp.memLp f) g
  have cu := sol.2.1.continuousOn
  rw [uIcc_of_le T.property.le] at cu
  have hμ : Time.timeMeasure T = volume.restrict (Icc 0 T.val) := restrict_Ioo_eq_restrict_Icc
  have inside : ∀ᵐ t ∂Time.timeMeasure T, t ∈ Icc 0 T.val := by
    rw [hμ]
    exact ae_restrict_mem measurableSet_Icc
  have hu : MemLp u 2 (Time.timeMeasure T) := by
    rw [hμ]
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
    apply MemLp.of_bound (cu.aestronglyMeasurable measurableSet_Icc) K
    exact (ae_restrict_mem measurableSet_Icc).mono hK
  let D := J i ∘ deriv u
  have eq : ∀ᵐ t ∂Time.timeMeasure T, HasDerivAt u (deriv u t) t ∧
      ∀ z ∈ Submodule.span 𝕜 (range B),
        inner 𝕜 (i.val z) (i.val (deriv u t)) + a t (u t) z = f t z := by
    filter_upwards [sol.2.2.2] with t ht
    obtain ⟨w,hw,heq⟩ := ht
    rw [hw.deriv]
    exact ⟨hw,heq⟩
  have bound : ∀ᵐ t ∂Time.timeMeasure T, ‖D t‖ ≤ ‖f t‖ + |M| * ‖u t‖ := by
    filter_upwards [eq,ds,ha'.2] with t ht hs hat
    exact dual_bound i B onB (fun j => lams j.val) (fun j => hlam j.val)
      hs (abs_nonneg M) hat ht.2
  have hd : MemLp D 2 (Time.timeMeasure T) :=
    ((Lp.memLp f).norm.add (hu.norm.const_mul |M|)).mono'
      ((J i).continuous.comp_aestronglyMeasurable (aestronglyMeasurable_deriv u _)) bound
  let x := hu.toLp u
  let d := hd.toLp D
  have hx : x =ᵐ[Time.timeMeasure T] u := hu.coeFn_toLp
  have hd' : d =ᵐ[Time.timeMeasure T] D := hd.coeFn_toLp
  have graph : HasEnergyDeriv i T x d := by
    apply weak ((J i).lipschitzWith.comp_absolutelyContinuousOnInterval sol.2.1)
      (hx.fun_comp (J i)) ((Lp.memLp d).integrable (by norm_num))
    filter_upwards [eq, hd'] with t ht hdt
    rw [hdt]
    exact ((J i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ht.1
  let p : energySpace i T := ⟨WithLp.toLp 2 (x,d), graph⟩
  refine ⟨u,p,sol,uniq,hx.and hd',?_⟩
  apply est i a ha' hco f g p (i.val ∘ u)
  · exact ⟨i.val.continuous.comp_continuousOn cu, (hx.fun_comp i.val).symm⟩
  · change ‖i.val (u 0)‖ ≤ ‖g‖
    rw [sol.1]
    exact contract (pairing i B onB g _ (projected i B g))
  · change ∀ᵐ t ∂Time.timeMeasure T, d t (x t) + a t (x t) (x t) = f t (x t)
    filter_upwards [hx,hd',eq,inside] with t hxt hdt ht hi
    rw [hxt,hdt]
    exact ht.2 _ (sol.2.2.1 t hi)
  · change ∀ᵐ t ∂Time.timeMeasure T, ‖d t‖ ≤ ‖f t‖ + |M| * ‖x t‖
    filter_upwards [hx,hd',bound] with t hxt hdt ht
    rwa [hxt,hdt]

theorem galerkin : statement := by
  refine ⟨ModeExistence.exists_dirichlet_basis, ?_⟩
  intro d 𝕜 inst Ω _ hΩ
  obtain ⟨hc, _, k, i, E, _, hk, hE, _, tr⟩ := DirichletScale.scale
    (Nat.succ_pos d) 𝕜 Ω (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  have hi (u) : i.val (E u) = P201.hZeroUnderlying Ω u := by rw [tr.1, hk]
  refine ⟨hc,i,E,hE,hi,?_⟩
  intro e ev he
  apply systems i (E ∘ e) ev
  · simp only [Function.comp_apply, hi]
    exact he.2.2.1
  · intro j v
    obtain ⟨u,rfl⟩ := E.surjective v
    simp only [Function.comp_apply, hi]
    change inner 𝕜 (E (e j)).val (E u).val = _
    rw [hE,hE]
    exact he.2.2.2.2.2 j u

end FourVolumes.EQ01.C06_04
