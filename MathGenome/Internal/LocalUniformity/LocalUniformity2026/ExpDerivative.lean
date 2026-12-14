import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ExpDerivative
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Lie.Engel
import Mathlib.Topology.Separation.Connected
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Analysis.Normed.Operator.Banach

open scoped Manifold ContDiff Topology commutatorElement
open Bundle Function Set Filter

namespace LocalUniformity.ExpDerivative

universe u v

variable (N : NilpotentLieGroup.{u, v})

local notation "I" => 𝓘(ℝ, N.Model)
local notation "J" => 𝓘(ℝ, ℝ)

theorem lowerCentral : ExpDerivativeSpec.lowerCentralStatement.{u, v} := by
  intro N
  constructor
  · simp [NilpotentLieGroup.lowerCentral, LieModule.lowerCentralSeries_zero]
  · intro i hi
    have h : i + 1 - 1 = (i - 1) + 1 := by omega
    simp only [NilpotentLieGroup.lowerCentral, h, LieModule.lowerCentralSeries_succ]

theorem zeroDimension : ExpDerivativeSpec.zeroDimensionStatement.{u, v} := by
  intro N h
  have : DiscreteTopology N.G := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have hx := mem_chart_source N.Model x
    have he : (chartAt N.Model x).source = {x} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, fun y hy => ?_⟩
      exact (chartAt N.Model x).injOn hy hx (Subsingleton.elim _ _)
    rw [← he]
    exact (chartAt N.Model x).open_source
  exact ⟨PreconnectedSpace.trivial_of_discrete, h⟩

private theorem invariantField_C1 (X : N.Algebra) :
    ContMDiff I ((I).tangent) 1
      (fun x : N.G => (⟨x, mulInvariantVectorField X x⟩ : TangentBundle I N.G)) :=
  (contMDiff_mulInvariantVectorField X).of_le (by norm_num)

private theorem left_translate_velocity (X : N.Algebra) (g y : N.G) :
    mfderiv I I (fun z => g * z) y (mulInvariantVectorField X y) =
      mulInvariantVectorField X (g * y) := by
  have h₁ : MDifferentiableAt I I (fun z : N.G => g * z) (y * 1) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h₂ : MDifferentiableAt I I (fun z : N.G => y * z) (1 : N.G) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := mfderiv_comp (I' := I) (1 : N.G) h₁ h₂
  have hcomp : (fun z : N.G => g * z) ∘ (fun z => y * z) = (fun z => (g * y) * z) := by
    funext z
    exact (mul_assoc _ _ _).symm
  rw [hcomp] at h
  have hr : y * 1 = y := mul_one y
  change mfderiv I I (fun z : N.G => (g * y) * z) 1 =
    (mfderiv I I (fun z : N.G => g * z) (y * 1)).comp
      (mfderiv I I (fun z : N.G => y * z) 1) at h
  rw [hr] at h
  exact (congrArg (fun L => L X) h).symm

private theorem left_translate_hasMFDerivAt {γ : ℝ → N.G} (X : N.Algebra) (g : N.G)
    {t : ℝ} (hγ : HasMFDerivAt J I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t)))) :
    HasMFDerivAt J I (fun t => g * γ t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (g * γ t))) := by
  have hl : MDifferentiableAt I I (fun z : N.G => g * z) (γ t) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have heq : (mfderiv I I (fun z : N.G => g * z) (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (γ t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (g * γ t)) := by
    ext1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul, left_translate_velocity]
  exact heq ▸ hl.hasMFDerivAt.comp t hγ

private theorem exists_global_curve (X : N.Algebra) :
    ∃ γ : ℝ → N.G, γ 0 = 1 ∧ IsMIntegralCurve γ (mulInvariantVectorField X) := by
  let : CompleteSpace N.Model := FiniteDimensional.complete ℝ N.Model
  have hf := invariantField_C1 N X
  obtain ⟨γ, hγ0, hγ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
      (x₀ := (1 : N.G)) hf.contMDiffAt
  obtain ⟨ε, hε, hloc⟩ := isMIntegralCurveAt_iff'.mp hγ
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hloc
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn hf hε (fun x => ?_) 1
  refine ⟨fun t => x * γ t, by simp [hγ0], ?_⟩
  intro t ht
  exact (left_translate_hasMFDerivAt N X x
    ((hloc t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht))).hasMFDerivWithinAt

private noncomputable def curve (X : N.Algebra) : ℝ → N.G :=
  Classical.choose (exists_global_curve N X)

private theorem curve_zero (X : N.Algebra) : curve N X 0 = 1 :=
  (Classical.choose_spec (exists_global_curve N X)).1

private theorem curve_integral (X : N.Algebra) :
    IsMIntegralCurve (curve N X) (mulInvariantVectorField X) :=
  (Classical.choose_spec (exists_global_curve N X)).2

private theorem curve_unique (X : N.Algebra) {γ : ℝ → N.G}
    (h0 : γ 0 = 1) (hγ : IsMIntegralCurve γ (mulInvariantVectorField X)) :
    γ = curve N X :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (invariantField_C1 N X) hγ (curve_integral N X) (h0.trans (curve_zero N X).symm)

private theorem curve_add (X : N.Algebra) (t u : ℝ) :
    curve N X (t + u) = curve N X t * curve N X u := by
  have h₁ := (curve_integral N X).comp_add t
  have h₂ : IsMIntegralCurve (fun s => curve N X t * curve N X s)
      (mulInvariantVectorField X) :=
    fun s => left_translate_hasMFDerivAt N X (curve N X t) (curve_integral N X s)
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (invariantField_C1 N X) h₁ h₂ (by simp [curve_zero])
  simpa only [Function.comp_apply, add_comm u t] using congrFun heq u

private theorem curve_smul (X : N.Algebra) (a t : ℝ) :
    curve N (a • X) t = curve N X (t * a) := by
  have h : IsMIntegralCurve (curve N X ∘ (· * a)) (mulInvariantVectorField (a • X)) := by
    rw [mulInvariantVectorField_smul]
    exact (curve_integral N X).comp_mul a
  exact (congrFun (curve_unique N (a • X) (by simp [curve_zero]) h) t).symm

set_option backward.isDefEq.respectTransparency false in
private theorem invariantField_smooth (X : N.Algebra) :
    ContMDiff I ((I).tangent) ∞
      (fun x : N.G => (⟨x, mulInvariantVectorField X x⟩ : TangentBundle I N.G)) := by
  let zero : N.G → TangentBundle I N.G := fun g => ⟨g, 0⟩
  let fixed : N.G → TangentBundle I N.G := fun _ => ⟨1, X⟩
  let combine := (equivTangentBundleProd I N.G I N.G).symm
  let P : N.G × N.G → N.G := fun p => p.1 * p.2
  have hz : ContMDiff I ((I).tangent) ∞ zero := contMDiff_zeroSection _ _
  have hfixed : ContMDiff I ((I).tangent) ∞ fixed := contMDiff_const
  have hc : ContMDiff (((I).tangent).prod ((I).tangent)) (((I).prod I).tangent) ∞ combine :=
    contMDiff_equivTangentBundleProd_symm
  have hmul : ContMDiff ((I).prod I) I ∞ P := contMDiff_mul I ∞
  have ht : ContMDiff (((I).prod I).tangent) ((I).tangent) ∞ (tangentMap ((I).prod I) I P) :=
    hmul.contMDiff_tangentMap (by simp)
  convert! (ht.comp hc).comp (hz.prodMk hfixed) with g
  · simp [zero, fixed, P, combine, equivTangentBundleProd]
  · simp only [comp_apply, tangentMap, P, zero, fixed, combine]
    rw [mfderiv_prod_eq_add_apply (hmul.mdifferentiableAt (by simp))]
    simp [equivTangentBundleProd, P, mulInvariantVectorField]
    exact (mfderiv I I (fun z : N.G => z * 1) g).map_zero

set_option backward.isDefEq.respectTransparency false in
private theorem curve_smooth (X : N.Algebra) : ContMDiff J I ∞ (curve N X) := by
  rw [contMDiff_infty]
  intro n
  induction n with
  | zero =>
      exact (contMDiff_zero_iff).mpr (curve_integral N X).continuous
  | succ n ih =>
      intro t
      let γ := curve N X
      let e := extChartAt I (γ t)
      let F : ℝ → N.Model := e ∘ γ
      let w : ℝ → TangentBundle I N.G := fun s => ⟨γ s, mulInvariantVectorField X (γ s)⟩
      let p : TangentBundle I N.Model → N.Model := fun z => z.2
      let d : ℝ → N.Model := p ∘ tangentMap I (𝓘(ℝ, N.Model)) e ∘ w
      have hw : ContMDiffAt J ((I).tangent) n w t := ((invariantField_smooth N X).of_le
        (by simp)).contMDiffAt.comp t (ih t)
      have he : ContMDiffAt I (𝓘(ℝ, N.Model)) ∞ e (γ t) := contMDiffAt_extChartAt
      have ht : ContMDiffAt ((I).tangent) ((𝓘(ℝ, N.Model)).tangent) n
          (tangentMap I (𝓘(ℝ, N.Model)) e) (w t) :=
        he.contMDiffAt_tangentMap (by simp)
      have hp : ContMDiff ((𝓘(ℝ, N.Model)).tangent) (𝓘(ℝ, N.Model)) n p := by
        have hs : ContMDiff ((I).prod I) I n
            (fun z : ModelProd N.Model N.Model => z.2) := by
          rw [← modelWithCornersSelf_prod]
          exact (contDiff_snd (𝕜 := ℝ)).contMDiff
        exact hs.comp (tangentBundleModelSpaceDiffeomorph I n).contMDiff_toFun
      have hd : ContDiffAt ℝ n d t := (hp.contMDiffAt.comp t (ht.comp t hw)).contDiffAt
      have hloc := ((curve_integral N X).isMIntegralCurveAt t).eventually_hasDerivAt
      have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt N.Model (γ t)).source :=
        (curve_integral N X).continuous.continuousAt
          ((chartAt N.Model (γ t)).open_source.mem_nhds (mem_chart_source N.Model (γ t)))
      have hderiv : ∀ᶠ s in 𝓝 t, HasDerivAt F (d s) s := by
        filter_upwards [hloc, hsrc] with s hs hs'
        convert hs using 1
        change mfderiv I I e (γ s) (mulInvariantVectorField X (γ s)) =
          tangentCoordChange I (γ s) (γ t) (γ s) (mulInvariantVectorField X (γ s))
        exact congrArg (fun L => L (mulInvariantVectorField X (γ s)))
          (mfderiv_chartAt_eq_tangentCoordChange hs')
      have hF : ContDiffAt ℝ (n + 1 : ℕ) F t := by
        simp only [Nat.cast_add, Nat.cast_one]
        refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (d s),
          (hderiv.mono fun s hs => hs.hasFDerivAt).exists_mem, contDiffAt_const.smulRight hd⟩
      apply contMDiffAt_iff_target.2
      refine ⟨(curve_integral N X).continuous.continuousAt, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hF.contMDiffAt

private theorem candidate_exponential : N.IsExponential (fun X => curve N X 1) := by
  have hzero : IsMIntegralCurve (fun _ => (1 : N.G)) (mulInvariantVectorField (0 : N.Algebra)) :=
    isMIntegralCurve_const (by rw [mulInvariantVectorField, map_zero]; rfl)
  constructor
  · exact (congrFun (curve_unique N 0 rfl hzero) 1).symm
  · intro X
    have eq : (fun t : ℝ => curve N (t • X) 1) = curve N X := by
      funext t
      rw [curve_smul, one_mul]
    refine ⟨eq ▸ (curve_smooth N X).of_le (by simp), fun t => ?_⟩
    change mfderiv J I (fun s => curve N (s • X) 1) t
      ((NormedSpace.fromTangentSpace t).symm 1) = _
    rw [eq]
    have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace t).symm 1))
      (curve_integral N X t).mfderiv
    exact h.trans ((one_smul ℝ _).trans
      (congrArg (fun g : N.G => (show N.Model from mulInvariantVectorField X g))
        (congrFun eq t).symm))

private theorem radial_eq_curve {e : N.Algebra → N.G} (he : N.IsExponential e)
    (X : N.Algebra) : (fun t : ℝ => e (t • X)) = curve N X := by
  refine curve_unique N X (by simpa using he.1) (fun t => ?_)
  have h := ((he.2 X).1.mdifferentiableAt (by norm_num)).hasMFDerivAt (x := t)
  have hd : mfderiv J I (fun s : ℝ => e (s • X)) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (e (t • X))) := by
    ext1
    exact ((he.2 X).2 t).trans (one_smul ℝ _).symm
  exact hd ▸ h

theorem exponential : ExpDerivativeSpec.exponentialStatement.{u, v} := by
  intro N
  have he : N.IsExponential N.exp :=
    Classical.epsilon_spec ⟨_, candidate_exponential N⟩
  refine ⟨he, fun e h => ?_⟩
  funext X
  simpa using (congrFun (radial_eq_curve N h X) 1).trans
    (congrFun (radial_eq_curve N he X) 1).symm

theorem oneParameter : ExpDerivativeSpec.oneParameterStatement.{u, v} := by
  intro N X
  have eq := radial_eq_curve N (exponential N).1 X
  constructor
  · rw [eq]
    exact curve_smooth N X
  · intro t u
    exact (congrFun eq (t + u)).trans ((curve_add N X t u).trans
      (congrArg₂ (· * ·) (congrFun eq t).symm (congrFun eq u).symm))


/-- The adjoint action as a continuous endomorphism of the tangent space at the identity. -/
noncomputable def adjoint (g : N.G) : N.Algebra →L[ℝ] N.Algebra :=
  mfderiv I I (fun z : N.G => g * z * g⁻¹) 1

private theorem contMDiff_conjugation (g : N.G) :
    ContMDiff I I ∞ (fun z : N.G => g * z * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

@[simp] theorem adjoint_one : adjoint N 1 = 1 := by
  unfold adjoint
  have heq : (fun z : N.G => (1 : N.G) * z * (1 : N.G)⁻¹) = id := by
    funext z
    simp
  rw [heq, mfderiv_id]
  rfl

theorem adjoint_mul (g h : N.G) :
    adjoint N (g * h) = (adjoint N g).comp (adjoint N h) := by
  have heq : (fun z : N.G => (g * h) * z * (g * h)⁻¹) =
      (fun z : N.G => g * z * g⁻¹) ∘ (fun z : N.G => h * z * h⁻¹) := by
    funext z
    simp [mul_assoc]
  have hd := mfderiv_comp (I' := I) (1 : N.G)
    ((contMDiff_conjugation N g).mdifferentiableAt (x := h * 1 * h⁻¹) (by simp))
    ((contMDiff_conjugation N h).mdifferentiableAt (x := 1) (by simp))
  change mfderiv I I ((fun z : N.G => g * z * g⁻¹) ∘ (fun z : N.G => h * z * h⁻¹)) 1 =
    (mfderiv I I (fun z : N.G => g * z * g⁻¹) (h * 1 * h⁻¹)).comp (adjoint N h) at hd
  rw [show h * 1 * h⁻¹ = 1 by simp, ← heq] at hd
  exact hd

set_option backward.isDefEq.respectTransparency false in
theorem smooth_adjoint_apply (V : N.Algebra) :
    ContMDiff I I ∞ (fun g : N.G => (show N.Model from adjoint N g V)) := by
  let zero : N.G → TangentBundle I N.G := fun g => ⟨g, 0⟩
  let fixed : N.G → TangentBundle I N.G := fun _ => ⟨1, V⟩
  let combine := (equivTangentBundleProd I N.G I N.G).symm
  let C : N.G × N.G → N.G := fun p => p.1 * p.2 * p.1⁻¹
  have hz : ContMDiff I ((I).tangent) ∞ zero := contMDiff_zeroSection _ _
  have hf : ContMDiff I ((I).tangent) ∞ fixed := contMDiff_const
  have hc : ContMDiff (((I).tangent).prod ((I).tangent)) (((I).prod I).tangent) ∞ combine :=
    contMDiff_equivTangentBundleProd_symm
  have hC : ContMDiff ((I).prod I) I ∞ C :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have ht : ContMDiff (((I).prod I).tangent) ((I).tangent) ∞ (tangentMap ((I).prod I) I C) :=
    hC.contMDiff_tangentMap (by simp)
  let S := ((tangentMap ((I).prod I) I C).comp combine).comp (fun g => (zero g, fixed g))
  have hS : ContMDiff I ((I).tangent) ∞ S := (ht.comp hc).comp (hz.prodMk hf)
  have heq : S = fun g : N.G => (⟨1, adjoint N g V⟩ : TangentBundle I N.G) := by
    funext g
    apply Bundle.TotalSpace.ext
    · simp [S, C, zero, fixed, combine, equivTangentBundleProd]
    · apply heq_of_eq
      change (show N.Model from mfderiv ((I).prod I) I C (g, 1) (0, V)) = adjoint N g V
      rw [mfderiv_prod_eq_add_apply (hC.mdifferentiableAt (by simp))]
      change (show N.Model from mfderiv I I (fun z : N.G => z * 1 * z⁻¹) g 0) +
        (show N.Model from adjoint N g V) = (show N.Model from adjoint N g V)
      rw [(mfderiv I I (fun z : N.G => z * 1 * z⁻¹) g).map_zero, zero_add]
  rw [heq] at hS
  intro g
  have hd := (Bundle.contMDiffAt_totalSpace.mp (hS.contMDiffAt (x := g))).2
  convert hd using 1
  funext z
  change adjoint N z V = tangentCoordChange I (1 : N.G) 1 1 (adjoint N z V)
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have hm : (1 : N.G) ∈ (extChartAt I (1 : N.G)).source := mem_extChartAt_source _
  exact (tangentCoordChange_self (v := (show N.Model from adjoint N z V)) hm).symm



set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_mul_at_one
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {K : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → N.G} {x : M}
    (hf : MDifferentiableAt K I f x) (hg : MDifferentiableAt K I g x)
    (hf1 : f x = 1) (hg1 : g x = 1) (V : TangentSpace K x) :
    (show N.Model from mfderiv K I (fun z => f z * g z) x V) =
      (show N.Model from mfderiv K I f x V) + (show N.Model from mfderiv K I g x V) := by
  let P : N.G × N.G → N.G := fun p => p.1 * p.2
  have hp : MDifferentiable ((I).prod I) I P :=
    (contMDiff_mul I ∞).mdifferentiable (by simp)
  have hd := (hp (f x, g x)).hasMFDerivAt.comp x
    (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)
  have heq := congrArg (fun L => (show N.Model from L V)) hd.mfderiv
  change _ = (show N.Model from mfderiv ((I).prod I) I P (f x, g x)
    (mfderiv K I f x V, mfderiv K I g x V)) at heq
  rw [mfderiv_prod_eq_add_apply (hp (f x, g x))] at heq
  have hleft : (fun z : N.G => P (z, g x)) = id := by funext z; simp [P, hg1]
  have hright : (fun z : N.G => P (f x, z)) = id := by funext z; simp [P, hf1]
  rw [hleft, hright, mfderiv_id, mfderiv_id] at heq
  exact heq

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_inv_at_one (V : N.Algebra) :
    (show N.Model from mfderiv I I (fun z : N.G => z⁻¹) 1 V) = -(show N.Model from V) := by
  have h := mfderiv_mul_at_one N (K := 𝓘(ℝ, N.Model)) (x := 1) (f := id) (g := fun z => z⁻¹)
    mdifferentiableAt_id ((contMDiff_inv I ∞).mdifferentiableAt (by simp)) rfl (by simp) V
  have he : (fun z : N.G => id z * z⁻¹) = fun _ => 1 := by funext z; simp
  rw [he, mfderiv_const, mfderiv_id] at h
  change (0 : N.Model) = (show N.Model from V) + _ at h
  exact eq_neg_of_add_eq_zero_right h.symm

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_commutator_at_one (g : N.G) (V : N.Algebra) :
    (show N.Model from mfderiv I I (fun z : N.G => ⁅g, z⁆) 1 V) =
      (show N.Model from adjoint N g V) - (show N.Model from V) := by
  have h := mfderiv_mul_at_one N (K := 𝓘(ℝ, N.Model)) (x := 1) (f := fun z => g * z * g⁻¹) (g := fun z => z⁻¹)
    ((contMDiff_conjugation N g).mdifferentiableAt (by simp))
    ((contMDiff_inv I ∞).mdifferentiableAt (by simp)) (by simp) (by simp) V
  rw [mfderiv_inv_at_one N V] at h
  exact h.trans (sub_eq_add_neg _ _).symm


/-- Group nilpotence bounds the unipotence order of every adjoint action. -/
theorem adjoint_sub_one_pow_eq_zero (g : N.G) (s : ℕ)
    (hs : (⊤ : Subgroup N.G).lowerCentralSeries s = ⊥) :
    (adjoint N g - 1) ^ s = 0 := by
  let c : N.G → N.G := fun z => ⁅g, z⁆
  have hc : ContMDiff I I ∞ c :=
    (contMDiff_conjugation N g).mul (contMDiff_inv I ∞)
  have hc1 : c 1 = 1 := by simp [c, commutatorElement_def]
  have hmem (n : ℕ) (z : N.G) : c^[n] z ∈ (⊤ : Subgroup N.G).lowerCentralSeries n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) ih
  have hvalue (n : ℕ) : c^[n] (1 : N.G) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hc1]
  have hderiv (n : ℕ) (V : N.Algebra) :
      (show N.Model from mfderiv I I (c^[n]) 1 V) =
        (show N.Model from ((adjoint N g - 1) ^ n) V) := by
    induction n with
    | zero =>
      rw [Function.iterate_zero, mfderiv_id, pow_zero]
      rfl
    | succ n ih =>
      have hdiff : MDifferentiable I I (c^[n]) := (hc.iterate n).mdifferentiable (by simp)
      have hd := mfderiv_comp (I' := I) (1 : N.G)
        (hc.mdifferentiableAt (x := c^[n] 1) (by simp)) (hdiff 1)
      change mfderiv I I (c ∘ c^[n]) 1 =
        (mfderiv I I c (c^[n] 1)).comp (mfderiv I I (c^[n]) 1) at hd
      rw [hvalue] at hd
      rw [Function.iterate_succ', hd, pow_succ']
      change (show N.Model from mfderiv I I c 1 (mfderiv I I (c^[n]) 1 V)) =
        (show N.Model from (adjoint N g - 1) (((adjoint N g - 1) ^ n) V))
      have harg : (show N.Algebra from mfderiv I I (c^[n]) 1 V) =
          ((adjoint N g - 1) ^ n) V := ih
      exact (congrArg (fun W : N.Algebra => (show N.Model from mfderiv I I c 1 W)) harg).trans
        (mfderiv_commutator_at_one N g _)
  have heq : c^[s] = fun _ => (1 : N.G) := by
    funext z
    simpa [hs] using hmem s z
  ext V
  have hd := hderiv s V
  rw [heq, mfderiv_const] at hd
  exact hd.symm

/-- A vanishing lower-central term kills the corresponding power of each adjoint operator. -/
theorem ad_pow_eq_zero_of_lowerCentral (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : N.Algebra) : (LieAlgebra.ad ℝ N.Algebra X) ^ s = 0 := by
  have h : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ := by
    simpa [NilpotentLieGroup.lowerCentral] using hs
  ext V
  rw [Module.End.pow_apply, LinearMap.zero_apply]
  have hm := LieModule.iterate_toEnd_mem_lowerCentralSeries ℝ N.Algebra N.Algebra X V s
  rw [h] at hm
  exact (LieSubmodule.mem_bot _).mp hm



/-- The finite logarithmic derivative polynomial has invertible linear action. -/
theorem logarithmicDerivative_isUnit (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : N.Algebra) :
    IsUnit (∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
      (LieAlgebra.ad ℝ N.Algebra X) ^ j) := by
  let A : Module.End ℝ N.Algebra := LieAlgebra.ad ℝ N.Algebra X
  let a (j : ℕ) : ℝ := (-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)
  have hA : A ^ s = 0 := ad_pow_eq_zero_of_lowerCentral N s hs X
  change IsUnit (∑ j ∈ Finset.range s, a j • A ^ j)
  cases s with
  | zero =>
    rw [pow_zero] at hA
    simpa only [Finset.range_zero, Finset.sum_empty, ← hA] using (isUnit_one (M := Module.End ℝ N.Algebra))
  | succ s =>
    rw [Finset.sum_range_succ']
    have ha : a 0 = 1 := by simp [a]
    rw [ha, pow_zero, one_smul, add_comm]
    apply IsNilpotent.isUnit_one_add
    apply Commute.isNilpotent_sum
    · intro i _
      apply IsNilpotent.smul
      refine ⟨s + 1, ?_⟩
      rw [← pow_mul, pow_eq_zero_of_le _ hA]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
    · intro i j _ _
      show (a (i + 1) • A ^ (i + 1)) * (a (j + 1) • A ^ (j + 1)) =
        (a (j + 1) • A ^ (j + 1)) * (a (i + 1) • A ^ (i + 1))
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      rw [mul_comm (a (i + 1)), add_comm (i + 1)]



/-- The logarithmic derivative formula implies bijectivity of the manifold derivative. -/
theorem bijective_mfderiv_exp_of_formula (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : N.Algebra)
    (hformula : ∀ V : N.Algebra,
      mfderiv I I (fun g : N.G => (N.exp X)⁻¹ * g) (N.exp X)
        (mfderiv I I (fun Y : N.Model => N.exp Y) (X : N.Model) V) =
        ∑ j ∈ Finset.range s,
          ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) • ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) :
    Function.Bijective (mfderiv I I (fun Y : N.Model => N.exp Y) (X : N.Model)) := by
  let A : Module.End ℝ N.Algebra :=
    ∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
      (LieAlgebra.ad ℝ N.Algebra X) ^ j
  have hA : Function.Bijective A :=
    (Module.End.isUnit_iff A).mp (logarithmicDerivative_isUnit N s hs X)
  let L := mfderiv I I (fun g : N.G => (N.exp X)⁻¹ * g) (N.exp X)
  let D := mfderiv I I (fun Y : N.Model => N.exp Y) (X : N.Model)
  have heq : (fun V : N.Algebra => (show N.Model from L (D V))) =
      (fun V : N.Algebra => (show N.Model from A V)) := by
    funext V
    have h := hformula V
    change (show N.Model from L (D V)) = ∑ j ∈ Finset.range s,
      ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
        (show N.Model from ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) at h
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply]
    exact h
  have hcomp : Function.Bijective (fun V : N.Algebra => (show N.Model from L (D V))) :=
    heq.symm ▸ hA
  let e : N.G ≃ₘ⟮I, I⟯ N.G :=
    { toEquiv := Equiv.mulLeft (N.exp X)⁻¹
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  have hL : L.IsInvertible :=
    (e.isLocalDiffeomorph (N.exp X)).isInvertible_mfderiv (by simp)
  exact ⟨hcomp.1.of_comp, by
    intro y
    obtain ⟨w, hw⟩ := hcomp.2 (L y)
    exact ⟨w, hL.bijective.1 hw⟩⟩


private theorem hasDerivAt_factorial_term (j : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (j + 1) / ((j + 1).factorial : ℝ))
      (u ^ j / (j.factorial : ℝ)) u := by
  have hcoef : ((j + 1 : ℕ) : ℝ) * u ^ j * 1 / (((j + 1).factorial : ℕ) : ℝ) =
      u ^ j / (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have hfct : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hd := ((hasDerivAt_id u).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
  simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel] at hd
  rwa [hcoef] at hd

private theorem eq_sum_of_hasDerivAt_of_pow_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (n : ℕ) (f : ℝ → E)
    (hA : ∀ t, (A ^ n) (f t) = 0) (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = ∑ j ∈ Finset.range n, (t ^ j / (j.factorial : ℝ)) • (A ^ j) (f 0) := by
  induction n generalizing f t with
  | zero =>
    simpa using hA t
  | succ n ih =>
    have hg (u : ℝ) : HasDerivAt (fun t => A (f t)) (A (A (f u))) u :=
      A.hasFDerivAt.comp_hasDerivAt u (hf u)
    -- Apply induction to the image of the curve in the range of A.
    have hsmall (u : ℝ) :
        A (f u) = ∑ j ∈ Finset.range n, (u ^ j / (j.factorial : ℝ)) • (A ^ j) (A (f 0)) := by
      apply ih (fun t => A (f t)) _ hg u
      intro v
      simpa only [pow_succ, mul_apply_eq_comp, comp_apply] using hA v
    let P (u : ℝ) := ∑ j ∈ Finset.range (n + 1), (u ^ j / (j.factorial : ℝ)) • (A ^ j) (f 0)
    have hP (u : ℝ) : HasDerivAt P (A (f u)) u := by
      rw [hsmall]
      simp only [P, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_smul, one_apply_eq_self]
      apply HasDerivAt.add_const
      refine (HasDerivAt.fun_sum (u := Finset.range n) ?_)
      intro j _
      simpa only [pow_succ, mul_apply_eq_comp, comp_apply] using
        (hasDerivAt_factorial_term j u).smul_const ((A ^ (j + 1)) (f 0))
    have hconst := is_const_of_deriv_eq_zero
      (f := fun u => f u - P u)
      (fun u => ((hf u).sub (hP u)).differentiableAt)
      (fun u => by
        change deriv (f - P) u = 0
        rw [((hf u).sub (hP u)).deriv, sub_self]) t 0
    have hP0 : P 0 = f 0 := by
      simp [P, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero _)]
    change f t - P t = f 0 - P 0 at hconst
    rw [hP0, sub_self, sub_eq_zero] at hconst
    exact hconst



/-- The inhomogeneous nilpotent linear equation for the left variation of an exponential. -/
theorem eq_sum_of_hasDerivAt_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (n : ℕ) (hA : A ^ n = 0) (V : E) (b : ℝ → E) (hb0 : b 0 = 0)
    (hb : ∀ t, HasDerivAt b (V - A (b t)) t) (t : ℝ) :
    b t = ∑ j ∈ Finset.range n, (t ^ (j + 1) / ((j + 1).factorial : ℝ)) • ((-A) ^ j) V := by
  let w (u : ℝ) := V - A (b u)
  have hw (u : ℝ) : HasDerivAt w ((-A) (w u)) u :=
    (A.hasFDerivAt.comp_hasDerivAt u (hb u)).const_sub V
  have hw0 : w 0 = V := by simp [w, hb0]
  have hpow : (-A) ^ n = 0 := by rw [neg_pow, hA, mul_zero]
  have hwformula (u : ℝ) :
      w u = ∑ j ∈ Finset.range n, (u ^ j / (j.factorial : ℝ)) • ((-A) ^ j) V := by
    simpa only [hw0] using eq_sum_of_hasDerivAt_of_pow_apply_eq_zero
      (-A) n w (fun u => by rw [hpow]; rfl) hw u
  let P (u : ℝ) :=
    ∑ j ∈ Finset.range n, (u ^ (j + 1) / ((j + 1).factorial : ℝ)) • ((-A) ^ j) V
  have hP (u : ℝ) : HasDerivAt P (w u) u := by
    rw [hwformula]
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_factorial_term j u).smul_const (((-A) ^ j) V)
  have hconst := is_const_of_deriv_eq_zero
    (f := b - P)
    (fun u => ((hb u).sub (hP u)).differentiableAt)
    (fun u => by rw [((hb u).sub (hP u)).deriv, sub_self]) t 0
  have hP0 : P 0 = 0 := by simp [P, zero_pow (Nat.succ_ne_zero _)]
  change b t - P t = b 0 - P 0 at hconst
  rwa [hb0, hP0, sub_self, sub_eq_zero] at hconst

/-- Given the infinitesimal adjoint identity, the one-parameter group law and the
nilpotent linear ODE give the finite adjoint exponential formula. -/
theorem adjointExponential_of_hasDerivAt_zero
    (had : ∀ X V : N.Algebra,
      HasDerivAt (fun t : ℝ => (show N.Model from adjoint N (N.exp (t • X)) V))
        (show N.Model from LieAlgebra.ad ℝ N.Algebra X V) 0)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (X V : N.Algebra) :
    (show N.Model from adjoint N (N.exp X) V) =
      ∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) •
        (show N.Model from ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) := by
  let L : N.Model →ₗ[ℝ] N.Model := LieAlgebra.ad ℝ N.Algebra X
  let A : N.Model →L[ℝ] N.Model := LinearMap.toContinuousLinearMap L
  let f (t : ℝ) : N.Model := adjoint N (N.exp (t • X)) V
  have hpow (j : ℕ) (W : N.Algebra) :
      (A ^ j) (show N.Model from W) =
        (show N.Model from ((LieAlgebra.ad ℝ N.Algebra X) ^ j) W) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      exact congrArg A ih
  have hA (t : ℝ) : (A ^ s) (f t) = 0 := by
    rw [hpow, ad_pow_eq_zero_of_lowerCentral N s hs X]
    rfl
  have hderiv (t : ℝ) : HasDerivAt f (A (f t)) t := by
    have hd := (had X (f t)).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    change HasDerivAt _ ((1 : ℝ) • (A (f t))) t at hd
    have heq : (fun u : ℝ => (show N.Model from adjoint N (N.exp (u • X)) (f t))) ∘
        (fun u => u - t) = f := by
      funext u
      have hum := (oneParameter N X).2 (u - t) t
      rw [sub_add_cancel] at hum
      have hmul := (adjoint_mul N (N.exp ((u - t) • X)) (N.exp (t • X))).symm
      exact (congrArg (fun B : N.Algebra →L[ℝ] N.Algebra => (show N.Model from B V))
        (hmul.trans (congrArg (adjoint N) hum.symm)))
    have hd' := heq ▸ hd
    simpa only [one_smul] using hd'
  have h0 : f 0 = (show N.Model from V) := by
    simp only [f, zero_smul, (exponential N).1.1, adjoint_one, one_apply_eq_self]
    rfl
  have he := eq_sum_of_hasDerivAt_of_pow_apply_eq_zero A s f hA hderiv 1
  rw [h0] at he
  simpa only [f, hpow, one_pow, one_smul] using he

/-- The Lie algebra is nilpotent in dimension zero. -/
theorem nilpotentAlgebra_of_zeroDimension (h : Subsingleton N.Model) :
    LieRing.IsNilpotent N.Algebra := by
  let : Subsingleton N.Algebra := (zeroDimension N h).2
  apply LieModule.IsNilpotent.mk (R := ℝ) (L := N.Algebra) (M := N.Algebra) (k := 0)
  exact Subsingleton.elim _ _

/-- The exponential is a smooth diffeomorphism between singletons in dimension zero. -/
theorem localInverse_of_zeroDimension (h : Subsingleton N.Model) :
    IsLocalDiffeomorph I I ∞ (fun X : N.Model => N.exp X) := by
  let : Subsingleton N.G := (zeroDimension N h).1
  let e : N.Model ≃ N.G :=
    { toFun := fun X => N.exp X
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  let d : N.Model ≃ₘ⟮I, I⟯ N.G :=
    ⟨e, contMDiff_of_subsingleton, contMDiff_of_subsingleton⟩
  exact d.isLocalDiffeomorph

/-- In dimension zero both differential formulas are identities in the zero vector space. -/
theorem derivativeFormulas_of_zeroDimension (h : Subsingleton N.Model) (s : ℕ)
    (X V : N.Algebra) :
    (mfderiv I I (fun g : N.G => (N.exp X)⁻¹ * g) (N.exp X)
      (mfderiv I I (fun Y : N.Model => N.exp Y) (X : N.Model) V) =
      ∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j + 1).factorial : ℝ)) •
        ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) ∧
    (mfderiv I I (fun g : N.G => N.exp X * g * (N.exp X)⁻¹) (1 : N.G) V =
      ∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) •
        ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) :=
  ⟨h.elim _ _, h.elim _ _⟩


section AdjointDerivative

set_option backward.isDefEq.respectTransparency false

open VectorField

local notation "e₁" => extChartAt (𝓘(ℝ, N.Model)) (1 : N.G)
local notation "p₁" => e₁ (1 : N.G)

private noncomputable def chartProduct (p : N.Model × N.Model) : N.Model :=
  e₁ ((e₁).symm p.1 * (e₁).symm p.2)

private theorem chartInverse_smooth {x : N.Model} (hx : x ∈ (e₁).target) :
    ContMDiffAt I I ∞ (e₁).symm x :=
  (contMDiffWithinAt_extChartAt_symm_target (1 : N.G) hx).contMDiffAt
    ((isOpen_extChartAt_target (1 : N.G)).mem_nhds hx)

private theorem chartProduct_smooth {x y : N.Model} (hx : x ∈ (e₁).target)
    (hy : y ∈ (e₁).target) (hxy : (e₁).symm x * (e₁).symm y ∈ (e₁).source) :
    ContDiffAt ℝ ∞ (chartProduct N) (x, y) := by
  have hfst : ContMDiffAt ((I).prod I) I ∞ (Prod.fst : N.Model × N.Model → N.Model) (x,y) :=
    contMDiffAt_fst
  have hsnd : ContMDiffAt ((I).prod I) I ∞ (Prod.snd : N.Model × N.Model → N.Model) (x,y) :=
    contMDiffAt_snd
  have h1 := (chartInverse_smooth N hx).comp (x,y) hfst
  have h2 := (chartInverse_smooth N hy).comp (x,y) hsnd
  have h3 := (contMDiffAt_extChartAt' (x := (1 : N.G)) (n := ∞)
    (by simpa using hxy)).comp (x,y) (h1.mul h2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
  exact h3.contDiffAt

private theorem chartProduct_smooth_one :
    ContDiffAt ℝ ∞ (chartProduct N) (p₁, p₁) := by
  apply chartProduct_smooth N (mem_extChartAt_target _) (mem_extChartAt_target _)
  simp

private theorem mfderiv_chartInverse_one :
    mfderiv I I (e₁).symm p₁ = ContinuousLinearMap.id ℝ N.Model := by
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have h := mfderivWithin_range_extChartAt_symm («I» := 𝓘(ℝ, N.Model)) (x := (1 : N.G))
  rw [show Set.range I = Set.univ by simp, mfderivWithin_univ] at h
  exact h

private theorem chartProduct_partial (x : N.Model) (hx : x ∈ (e₁).target) (W : N.Model) :
    (fderiv ℝ (chartProduct N) (x, p₁) (0,W) =
      (show N.Model from mfderiv I I e₁ ((e₁).symm x)
        (mulInvariantVectorField W ((e₁).symm x)))) ∧
    (fderiv ℝ (chartProduct N) (p₁, x) (W,0) =
      (show N.Model from mfderiv I I e₁ ((e₁).symm x)
        (mfderiv I I (fun g : N.G => g * (e₁).symm x) 1 W))) := by
  let y := (e₁).symm x
  have hy : y ∈ (e₁).source := (e₁).map_target hx
  have h0 := chartInverse_smooth N (mem_extChartAt_target («I» := 𝓘(ℝ, N.Model)) (1 : N.G))
  have he : MDifferentiableAt I I e₁ y := mdifferentiableAt_extChartAt (by simpa using hy)
  have he0 : (e₁).symm p₁ = (1 : N.G) := extChartAt_to_inv _
  have hmL : MDifferentiableAt ((I).prod I) I (chartProduct N) (x,p₁) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (chartProduct_smooth N hx (mem_extChartAt_target _) (by simpa [y, he0] using hy)).differentiableAt
      (by simp) |>.mdifferentiableAt
  have hmR : MDifferentiableAt ((I).prod I) I (chartProduct N) (p₁,x) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (chartProduct_smooth N (mem_extChartAt_target _) hx (by simpa [y, he0] using hy)).differentiableAt
      (by simp) |>.mdifferentiableAt
  have hi := h0.mdifferentiableAt (by simp)
  have hl : MDifferentiableAt I I (fun g : N.G => y * g) 1 :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hr : MDifferentiableAt I I (fun g : N.G => g * y) 1 :=
    contMDiff_mul_right.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hleft : MDifferentiableAt I I ((fun g : N.G => y * g) ∘ (e₁).symm) p₁ :=
    hl.comp_of_eq p₁ hi he0
  have hright : MDifferentiableAt I I ((fun g : N.G => g * y) ∘ (e₁).symm) p₁ :=
    hr.comp_of_eq p₁ hi he0
  have helpL := mfderiv_comp_apply_of_eq (x := p₁) he hleft (by simp) W
  have helpR := mfderiv_comp_apply_of_eq (x := p₁) he hright (by simp) W
  have hdL := mfderiv_comp_apply_of_eq (x := p₁) hmL
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id : MDifferentiableAt I ((I).prod I)
      (fun z : N.Model => (x,z)) p₁) rfl W
  have hdR := mfderiv_comp_apply_of_eq (x := p₁) hmR
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const : MDifferentiableAt I ((I).prod I)
      (fun z : N.Model => (z,x)) p₁) rfl W
  rw [mfderiv_comp_of_eq hl hi he0, mfderiv_chartInverse_one N] at helpL
  rw [mfderiv_comp_of_eq hr hi he0, mfderiv_chartInverse_one N] at helpR
  rw [mfderiv_prod_right] at hdL
  simp only [id_eq] at hdR
  rw [mfderiv_prod_left] at hdR
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv (f := chartProduct N)] at hdL hdR
  rw [he0] at helpL helpR
  exact ⟨hdL.symm.trans helpL, hdR.symm.trans helpR⟩


private noncomputable def chartLeft (x V : N.Model) : N.Model :=
  fderiv ℝ (chartProduct N) (x, p₁) (0, V)

private noncomputable def chartRight (x : N.Model) : N.Model →L[ℝ] N.Model :=
  (fderiv ℝ (chartProduct N) (p₁, x)).comp (ContinuousLinearMap.inl ℝ N.Model N.Model)

private theorem chartLeft_one (V : N.Model) : chartLeft N p₁ V = V := by
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have h := (chartProduct_partial N p₁ (mem_extChartAt_target _) V).1
  rw [extChartAt_to_inv, mfderiv_extChartAt_self] at h
  have hmul : (fun g : N.G => (1 : N.G) * g) = id := by funext g; simp
  rw [mulInvariantVectorField, hmul, mfderiv_id] at h
  exact h

private theorem chartRight_one (V : N.Model) : chartRight N p₁ V = V := by
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have h := (chartProduct_partial N p₁ (mem_extChartAt_target _) V).2
  rw [extChartAt_to_inv, mfderiv_extChartAt_self] at h
  have hmul : (fun g : N.G => g * (1 : N.G)) = id := by funext g; simp
  rw [hmul, mfderiv_id] at h
  exact h

private theorem eventually_chartLeft_eq_pullback (V : N.Algebra) :
    (fun x => chartLeft N x V) =ᶠ[𝓝 p₁]
      mpullbackWithin I I (e₁).symm (mulInvariantVectorField V) (Set.range I) := by
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  filter_upwards [extChartAt_target_mem_nhds («I» := 𝓘(ℝ, N.Model)) (1 : N.G)] with x hx
  let g := (e₁).symm x
  have hg : g ∈ (e₁).source := (e₁).map_target hx
  have hR := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm («I» := 𝓘(ℝ, N.Model)) hx
  have hL := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt («I» := 𝓘(ℝ, N.Model)) hx
  rw [mpullbackWithin_apply, ContinuousLinearMap.inverse_eq hL hR]
  exact (chartProduct_partial N x hx V).1

private theorem bracket_eq_chartLeft (X V : N.Algebra) :
    (show N.Model from LieAlgebra.ad ℝ N.Algebra X V) =
      fderiv ℝ (fun x => chartLeft N x V) p₁ X -
        fderiv ℝ (fun x => chartLeft N x X) p₁ V := by
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  change (show N.Model from (⁅X, V⁆ : N.Algebra)) = _
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  change lieBracketWithin ℝ _ _ ((e₁).symm ⁻¹' univ ∩ Set.range I) p₁ = _
  rw [show (e₁).symm ⁻¹' (Set.univ : Set N.G) ∩ Set.range I = Set.univ by simp,
    lieBracketWithin_univ, lieBracket]
  have hx := eventually_chartLeft_eq_pullback N X
  have hv := eventually_chartLeft_eq_pullback N V
  rw [← hx.fderiv_eq, ← hv.fderiv_eq, ← hx.eq_of_nhds, ← hv.eq_of_nhds,
    chartLeft_one, chartLeft_one]


private theorem chartRight_adjoint (x : N.Model) (hx : x ∈ (e₁).target) (V : N.Algebra) :
    chartRight N x (adjoint N ((e₁).symm x) V) = chartLeft N x V := by
  let g := (e₁).symm x
  let C : N.G → N.G := fun z => g * z * g⁻¹
  let R : N.G → N.G := fun z => z * g
  let L : N.G → N.G := fun z => g * z
  have hR : MDifferentiableAt I I R 1 :=
    contMDiff_mul_right.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hC : MDifferentiableAt I I C 1 :=
    (contMDiff_conjugation N g).mdifferentiableAt (by simp)
  have heq : R ∘ C = L := by funext z; simp [R,C,L,mul_assoc]
  have hchain := mfderiv_comp_apply_of_eq (x := (1 : N.G)) hR hC (by simp [C]) V
  rw [heq] at hchain
  have h := congrArg (fun z : N.Model =>
    (show N.Model from mfderiv I I e₁ g z)) hchain
  exact ((chartProduct_partial N x hx (adjoint N g V)).2.trans h.symm).trans
    (chartProduct_partial N x hx V).1.symm

private theorem fderiv_chartAdjoint (X V : N.Algebra) :
    fderiv ℝ (fun x : N.Model => (show N.Model from adjoint N ((e₁).symm x) V)) p₁ X =
      (show N.Model from LieAlgebra.ad ℝ N.Algebra X V) := by
  let M := chartProduct N
  let A (x : N.Model) : N.Model := adjoint N ((e₁).symm x) V
  have hA : DifferentiableAt ℝ A p₁ :=
    ((smooth_adjoint_apply N V).contMDiffAt.comp p₁
      (chartInverse_smooth N (mem_extChartAt_target _))).contDiffAt.differentiableAt (by simp)
  have hAV : A p₁ = (show N.Model from V) := by
    simp only [A, extChartAt_to_inv, adjoint_one, one_apply_eq_self]
  have hm := chartProduct_smooth_one N
  have hDm : DifferentiableAt ℝ (fderiv ℝ M) (p₁,p₁) :=
    (hm.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hR := (hDm.hasFDerivAt.comp p₁ ((hasFDerivAt_const p₁ p₁).prodMk
    (hasFDerivAt_id p₁))).clm_apply (hA.hasFDerivAt.prodMk (hasFDerivAt_const (0 : N.Model) p₁))
  have hmkL : HasFDerivAt (fun x : N.Model => (x,p₁))
      (ContinuousLinearMap.inl ℝ N.Model N.Model) p₁ :=
    (hasFDerivAt_id p₁).prodMk (hasFDerivAt_const p₁ p₁)
  have hL (W : N.Model) :=
    (hDm.hasFDerivAt.comp (f := fun x : N.Model => (x,p₁)) p₁ hmkL).clm_apply (hasFDerivAt_const ((0 : N.Model), W) p₁)
  have hRL : (fun x => chartRight N x (A x)) =ᶠ[𝓝 p₁] fun x => chartLeft N x V := by
    filter_upwards [extChartAt_target_mem_nhds («I» := 𝓘(ℝ, N.Model)) (1 : N.G)] with x hx
    exact chartRight_adjoint N x hx V
  have hleft (Y W : N.Model) : fderiv ℝ (fun x => chartLeft N x W) p₁ Y =
      fderiv ℝ (fderiv ℝ M) (p₁,p₁) (Y,0) (0,W) := by
    have h := congrArg (fun L : N.Model →L[ℝ] N.Model => L Y) (hL W).fderiv
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  have hright : fderiv ℝ (fun x => chartRight N x (A x)) p₁ X =
      chartRight N p₁ (fderiv ℝ A p₁ X) +
        fderiv ℝ (fderiv ℝ M) (p₁,p₁) (0,X) (V,0) := by
    have h := congrArg (fun L : N.Model →L[ℝ] N.Model => L X) hR.fderiv
    rw [hAV] at h
    exact h
  have hsymm : fderiv ℝ (fderiv ℝ M) (p₁,p₁) (0,X) (V,0) =
      fderiv ℝ (fderiv ℝ M) (p₁,p₁) (V,0) (0,X) :=
    (hm.isSymmSndFDerivAt (by simp)).eq _ _
  rw [hRL.fderiv_eq, chartRight_one, hsymm, ← hleft] at hright
  rw [bracket_eq_chartLeft]
  exact eq_sub_of_add_eq hright.symm

theorem hasDerivAt_adjoint_exp_zero (X V : N.Algebra) :
    HasDerivAt (fun t : ℝ => (show N.Model from adjoint N (N.exp (t • X)) V))
      (show N.Model from LieAlgebra.ad ℝ N.Algebra X V) 0 := by
  let γ := curve N X
  have hγ0 : γ 0 = (1 : N.G) := curve_zero N X
  have hγ := curve_integral N X 0
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have he : MDifferentiableAt I I e₁ (γ 0) := by
    rw [hγ0]
    exact mdifferentiableAt_extChartAt (mem_chart_source N.Model 1)
  have hchart : HasDerivAt (e₁ ∘ γ) (show N.Model from X) 0 := by
    have hd := (he.hasMFDerivAt.comp 0 hγ).hasFDerivAt
    have hd' := hd.hasDerivAt
    change HasDerivAt (e₁ ∘ γ) (show N.Model from
      mfderiv I I e₁ (γ 0) ((1 : ℝ) • (show N.Model from mulInvariantVectorField X (γ 0)))) (0 : ℝ) at hd'
    rw [one_smul] at hd'
    rw [hγ0, mfderiv_extChartAt_self] at hd'
    have hone : (fun z : N.G => (1 : N.G) * z) = id := by funext z; simp
    rw [mulInvariantVectorField, hone, mfderiv_id] at hd'
    exact hd'
  let A (x : N.Model) : N.Model := adjoint N ((e₁).symm x) V
  have hA : DifferentiableAt ℝ A p₁ :=
    ((smooth_adjoint_apply N V).contMDiffAt.comp p₁
      (chartInverse_smooth N (mem_extChartAt_target _))).contDiffAt.differentiableAt (by simp)
  have hd := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hchart (by simp [hγ0])
  change HasDerivAt (A ∘ (e₁ ∘ γ)) (fderiv ℝ A p₁ X) 0 at hd
  rw [fderiv_chartAdjoint N X V] at hd
  refine hd.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (e₁).source := by
    apply (curve_integral N X).continuous.continuousAt
    change (e₁).source ∈ 𝓝 (γ 0)
    rw [hγ0]
    exact extChartAt_source_mem_nhds _
  filter_upwards [hsrc] with t ht
  change (show N.Model from adjoint N (N.exp (t • X)) V) =
    (show N.Model from adjoint N ((e₁).symm (e₁ (γ t))) V)
  exact congrArg (fun g => (show N.Model from adjoint N g V))
    ((congrFun (radial_eq_curve N (exponential N).1 X) t).trans ((e₁).left_inv ht).symm)

end AdjointDerivative

theorem adjointExponential : ExpDerivativeSpec.adjointExponentialStatement.{u, v} := by
  intro N s hs X V
  exact adjointExponential_of_hasDerivAt_zero N (hasDerivAt_adjoint_exp_zero N) s hs X V

private theorem tendsto_endomorphism_of_basis {E F₀ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F₀]
    [NormedSpace ℝ E] [NormedSpace ℝ F₀] [FiniteDimensional ℝ E] {α : Type*} {l : Filter α}
    (F : α → E →L[ℝ] F₀) (A : E →L[ℝ] F₀)
    (h : ∀ V : E, Tendsto (fun t => F t V) l (𝓝 (A V))) :
    Tendsto F l (𝓝 A) := by
  let b := Module.finBasis ℝ E
  let K (i : Fin (Module.finrank ℝ E)) :=
    ContinuousLinearMap.smulRightL ℝ E F₀ (LinearMap.toContinuousLinearMap (b.coord i))
  have heq (D : E →L[ℝ] F₀) : (∑ i, K i (D (b i))) = D := by
    ext V
    simp only [sum_apply]
    change ∑ i, (b.coord i V) • D (b i) = D V
    calc
      _ = D (∑ i, (b.coord i V) • b i) := by rw [map_sum]; simp only [map_smul]
      _ = D V := congrArg D (b.sum_repr V)
  have ht := tendsto_finsetSum Finset.univ fun i _ => (K i).continuous.continuousAt.tendsto.comp (h (b i))
  change Tendsto (fun t => ∑ i, K i (F t (b i))) l (𝓝 (∑ i, K i (A (b i)))) at ht
  simp only [heq] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
theorem nilpotentAlgebra : ExpDerivativeSpec.nilpotentAlgebraStatement.{u, v} := by
  intro N
  let : FiniteDimensional ℝ N.Algebra := N.finiteDimensional
  apply (LieAlgebra.isNilpotent_iff_forall (R := ℝ)).2
  intro X
  obtain ⟨s, hs⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent N.G)
  let A : N.Model →L[ℝ] N.Model := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ N.Algebra X)
  let B (t : ℝ) : N.Model →L[ℝ] N.Model :=
    t⁻¹ • (show N.Model →L[ℝ] N.Model from adjoint N (N.exp (t • X)) - (1 : N.Algebra →L[ℝ] N.Algebra))
  have hB : Tendsto B (𝓝[≠] (0 : ℝ)) (𝓝 A) := by
    apply tendsto_endomorphism_of_basis
    intro V
    have hd := (hasDerivAt_adjoint_exp_zero N X V).tendsto_slope_zero
    have h0 : adjoint N (N.exp ((0 : ℝ) • X)) V = (V : N.Algebra) := by
      simp only [zero_smul, (exponential N).1.1, adjoint_one, one_apply_eq_self]
    rw [h0] at hd
    simp only [zero_add] at hd
    exact hd
  have hpow : ∀ t, B t ^ s = 0 := by
    intro t
    have hh : (show N.Model →L[ℝ] N.Model from adjoint N (N.exp (t • X)) - (1 : N.Algebra →L[ℝ] N.Algebra)) ^ s = 0 :=
      adjoint_sub_one_pow_eq_zero N _ s hs
    simp only [B, smul_pow, hh, smul_zero]
  have hA : A ^ s = 0 := tendsto_nhds_unique (hB.pow s)
    (by simpa only [hpow] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : N.Model →L[ℝ] N.Model)) (𝓝[≠] (0 : ℝ)) (𝓝 0)))
  refine ⟨s, ?_⟩
  have hmap : ∀ j : ℕ, (A ^ j).toLinearMap = (LieAlgebra.ad ℝ N.Algebra X) ^ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', ← ih]
      rfl
  rw [← hmap, hA]
  rfl


private theorem radial_deriv_at_zero (X : N.Algebra) :
    (show N.Model from mfderiv J I (fun t : ℝ => N.exp (t • X)) 0 (1 : ℝ)) =
      (show N.Model from X) := by
  have h := ((exponential N).1.2 X).2 0
  change (show N.Model from mfderiv J I (fun t : ℝ => N.exp (t • X)) 0 (1 : ℝ)) =
    (show N.Model from mulInvariantVectorField X (N.exp ((0 : ℝ) • X))) at h
  rw [zero_smul, (exponential N).1.1, mulInvariantVectorField] at h
  have hid : (fun z : N.G => (1 : N.G) * z) = id := by funext z; simp
  rw [hid, mfderiv_id] at h
  exact h

/-- Compare the two radial curves with initial tangent vectors X+V and X. -/
private noncomputable def expComparison (X V : N.Algebra) (t : ℝ) : N.G :=
  N.exp (t • (X + V)) * N.exp (t • (-X))

set_option backward.isDefEq.respectTransparency false in
private theorem mfderiv_expComparison (X V : N.Algebra) (t : ℝ) :
    (show N.Model from mfderiv J I (expComparison N X V) t (1 : ℝ)) =
      (show N.Model from mulInvariantVectorField (adjoint N (N.exp (t • X)) V)
        (expComparison N X V t)) := by
  let ψ := expComparison N X V
  let g := N.exp (t • X)
  let a (r : ℝ) := N.exp (r • (X + V))
  let b (r : ℝ) := N.exp (r • (-X))
  let w (r : ℝ) := a r * b r
  let C (k : N.G) := g * k * g⁻¹
  let L (k : N.G) := ψ t * k
  have hexp0 : N.exp 0 = 1 := (exponential N).1.1
  have ha0 : a 0 = 1 := by simp [a, hexp0]
  have hb0 : b 0 = 1 := by simp [b, hexp0]
  have ha : ContMDiff J I ∞ a := (oneParameter N (X + V)).1
  have hb : ContMDiff J I ∞ b := (oneParameter N (-X)).1
  have hw : MDifferentiableAt J I w 0 := (ha.mul hb).mdifferentiableAt (by simp)
  have hw0 : w 0 = 1 := by simp [w, ha0, hb0]
  have hC : MDifferentiableAt I I C 1 :=
    (contMDiff_conjugation N g).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I I L 1 :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hL
      (hC.comp_of_eq 0 hw hw0) (show C (w 0) = 1 by simp [C,hw0]) (1 : ℝ)
  rw [mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hC hw hw0 (1 : ℝ)] at hd
  have hw' := mfderiv_mul_at_one N (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) ha0 hb0
    (1 : ℝ)
  have hdw : (show N.Model from mfderiv J I w 0 (1 : ℝ)) = (show N.Model from V) := by
    change (show N.Model from mfderiv J I w 0 (1 : ℝ)) = _ at hw'
    rw [hw', radial_deriv_at_zero N (X + V), radial_deriv_at_zero N (-X)]
    exact add_neg_cancel_comm (show N.Model from X) (show N.Model from V)
  have hform : L ∘ C ∘ w = fun r : ℝ => ψ (t + r) := by
    funext r
    have hg : g * b t = 1 := by
      change N.exp (t • X) * N.exp (t • (-X)) = _
      rw [smul_neg, ← neg_smul, ← (oneParameter N X).2, add_neg_cancel, zero_smul, hexp0]
    have hginv : b t = g⁻¹ := eq_inv_of_mul_eq_one_right hg
    change ψ t * (g * (a r * b r) * g⁻¹) = a (t+r) * b (t+r)
    have ha' : a (t+r) = a t * a r := (oneParameter N (X+V)).2 t r
    have hb' : b (t+r) = b r * b t :=
      (congrArg b (add_comm t r)).trans ((oneParameter N (-X)).2 r t)
    rw [ha', hb']
    change (a t * b t) * (g * (a r * b r) * g⁻¹) = _
    rw [hginv]
    group
  have htime : MDifferentiableAt J J (fun r : ℝ => t + r) (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).const_add t).differentiableAt.mdifferentiableAt
  have hdtime := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    ((ha.mul hb).mdifferentiableAt (x := t) (by simp)) htime (add_zero t) (1 : ℝ)
  have hin : (show ℝ from mfderiv J J (fun r : ℝ => t + r) (0 : ℝ) (1 : ℝ)) = 1 := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun r : ℝ => t + id r) 0) 1 = 1
    rw [((hasDerivAt_id (0 : ℝ)).const_add t).hasFDerivAt.fderiv]
    simp
  rw [hform] at hd
  have hleft := congrArg (fun z : N.Model => (show N.Model from
    mfderiv I I L 1 (adjoint N g z))) hdw
  have htime' := congrArg (fun r : ℝ => (show N.Model from mfderiv J I ψ t r)) hin
  exact htime'.symm.trans (hdtime.symm.trans (hd.trans hleft))


section TestFunctionComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a manifold map evaluated on the left translate of a tangent vector. -/
private noncomputable def leftDifferential (φ : N.G → E) (g : N.G) :
    N.Model →L[ℝ] E :=
  (mfderiv I (𝓘(ℝ, E)) φ g).comp (mfderiv I I (fun z : N.G => g * z) 1)

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_leftDifferential (φ : N.G → E) (hφ : ContMDiff I (𝓘(ℝ, E)) ∞ φ) :
    Continuous (leftDifferential N φ) := by
  rw [continuous_iff_continuousAt]
  intro g
  apply tendsto_endomorphism_of_basis
  intro V
  let S (g : N.G) : TangentBundle I N.G := ⟨g, mulInvariantVectorField V g⟩
  let P (z : TangentBundle (𝓘(ℝ, E)) E) : E := z.2
  have hS : ContMDiff I ((I).tangent) ∞ S := invariantField_smooth N V
  have hP : Continuous P := (tangentBundleModelSpaceDiffeomorph (𝓘(ℝ, E)) 0).continuous.snd
  have ht : Continuous (tangentMap I (𝓘(ℝ, E)) φ) := (hφ.contMDiff_tangentMap (m := 0) (by simp)).continuous
  exact (hP.comp (ht.comp hS.continuous)).continuousAt

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_expComparison_test (φ : N.G → E) (hφ : ContMDiff I (𝓘(ℝ, E)) ∞ φ)
    (X V : N.Algebra) (t : ℝ) :
    HasDerivAt (φ ∘ expComparison N X V)
      (leftDifferential N φ (expComparison N X V t) (adjoint N (N.exp (t • X)) V)) t := by
  have hc : ContMDiff J I ∞ (expComparison N X V) :=
    ((oneParameter N (X+V)).1).mul ((oneParameter N (-X)).1)
  have hd := ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ((hc.mdifferentiableAt (by simp)).hasMFDerivAt)).hasFDerivAt.hasDerivAt
  have heq := mfderiv_expComparison N X V t
  change HasDerivAt _ (show E from mfderiv I (𝓘(ℝ, E)) φ
    (expComparison N X V t) (mfderiv J I (expComparison N X V) t (1 : ℝ))) t at hd
  have h := congrArg (fun z : N.Model => (show E from mfderiv I (𝓘(ℝ, E)) φ
    (expComparison N X V t) z)) heq
  exact Eq.mp (congrArg (fun v : E => HasDerivAt (φ ∘ expComparison N X V) v t) h) hd

private theorem expComparison_zero (X V : N.Algebra) : expComparison N X V 0 = 1 := by
  simp only [expComparison, zero_smul, (exponential N).1.1, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_adjoint_exp (X : N.Algebra) :
    Continuous (fun t : ℝ => (show N.Model →L[ℝ] N.Model from adjoint N (N.exp (t • X)))) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_endomorphism_of_basis
  intro V
  exact (((smooth_adjoint_apply N V).continuous).comp (oneParameter N X).1.continuous).continuousAt

private theorem adjoint_exp_bound (X : N.Algebra) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(show N.Model →L[ℝ] N.Model from adjoint N (N.exp (t • X)))‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_adjoint_exp N X).continuousOn
  exact ⟨max C 1, by positivity, fun t ht => (hC t ht).trans (le_max_left _ _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem leftDifferential_bound (φ : N.G → E) (hφ : ContMDiff I (𝓘(ℝ, E)) ∞ φ)
    (hcompact : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, ‖leftDifferential N φ g‖ ≤ C := by
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn
    (continuous_leftDifferential N φ hφ).continuousOn
  refine ⟨max C 1, by positivity, fun g => ?_⟩
  by_cases hg : g ∈ tsupport φ
  · exact (hC g hg).trans (le_max_left _ _)
  · rw [notMem_tsupport_iff_eventuallyEq] at hg
    have heq := hg.mfderiv_eq («I» := 𝓘(ℝ, N.Model)) (I' := 𝓘(ℝ, E))
    have hzero : mfderiv I (𝓘(ℝ, E)) (0 : N.G → E) g = 0 :=
      mfderiv_const (c := (0 : E))
    rw [leftDifferential, heq, hzero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, norm_zero]
    positivity

set_option backward.isDefEq.respectTransparency false in
private theorem eventually_expComparison_mem (X : N.Algebra) {U : Set N.G}
    (hU : U ∈ 𝓝 (1 : N.G)) :
    ∀ᶠ V : N.Model in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, expComparison N X V t ∈ U := by
  obtain ⟨φ, hφ⟩ := (SmoothBumpFunction.nhds_basis_support («I» := 𝓘(ℝ, N.Model)) hU).mem_iff.mp hU
  obtain ⟨D,hD,hbound⟩ := adjoint_exp_bound N X
  obtain ⟨C,hC,hφbound⟩ := leftDifferential_bound N φ φ.contMDiff φ.hasCompactSupport
  have hCD : 0 < C * D := mul_pos hC hD
  have hsmall : ∀ᶠ V : N.Model in 𝓝 0, ‖V‖ < 1 / (C * D) := by
    apply (continuous_norm.continuousAt (x := (0 : N.Model))) (Iio_mem_nhds _)
    simpa using div_pos one_pos hCD
  filter_upwards [hsmall] with V hV t ht
  apply hφ.2
  have hest := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := 1) (C := C * D * ‖V‖)
    (fun r _ => (hasDerivAt_expComparison_test N φ φ.contMDiff X V r).hasDerivWithinAt)
    (fun r hr => (ContinuousLinearMap.le_opNorm _ _).trans
      (by
        refine (mul_le_mul (hφbound _) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound r (Ico_subset_Icc_self hr)) (norm_nonneg _)))
          (norm_nonneg _) hC.le).trans_eq ?_
        ring)) t ht
  change ‖φ (expComparison N X V t) - φ (expComparison N X V 0)‖ ≤ _ at hest
  rw [expComparison_zero, φ.eq_one] at hest
  have hlt : ‖φ (expComparison N X V t) - 1‖ < 1 := by
    refine hest.trans_lt ?_
    rw [sub_zero]
    exact (mul_le_of_le_one_right (by positivity) ht.2).trans_lt
      (by rwa [← lt_div_iff₀' hCD])
  intro hzero
  simp [hzero] at hlt

end TestFunctionComparison


private noncomputable def rightExpDerivative (s : ℕ) (X : N.Algebra) : N.Model →L[ℝ] N.Model :=
  ∑ j ∈ Finset.range s, (1 / ((j + 1).factorial : ℝ)) •
    LinearMap.toContinuousLinearMap
      (show N.Model →ₗ[ℝ] N.Model from (LieAlgebra.ad ℝ N.Algebra X) ^ j)

private noncomputable def adjointPrimitive (s : ℕ) (X : N.Algebra) (V : N.Model) (t : ℝ) :
    N.Model :=
  ∑ j ∈ Finset.range s, (t ^ (j+1) / ((j+1).factorial : ℝ)) •
    (show N.Model from ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V)

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_adjointPrimitive (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : N.Algebra) (V : N.Model) (t : ℝ) :
    HasDerivAt (adjointPrimitive N s X V)
      (show N.Model from adjoint N (N.exp (t • X)) V) t := by
  let A (j : ℕ) : N.Model →ₗ[ℝ] N.Model := (LieAlgebra.ad ℝ N.Algebra X) ^ j
  have hf := HasDerivAt.fun_sum (u := Finset.range s)
    (fun j _ => (hasDerivAt_factorial_term j t).smul_const (A j V))
  have he := adjointExponential N s hs (t • X) V
  have hsm : LieAlgebra.ad ℝ N.Algebra (t • X) = t • LieAlgebra.ad ℝ N.Algebra X :=
    map_smul (LieAlgebra.ad ℝ N.Algebra) _ _
  rw [hsm] at he
  change (show N.Model from adjoint N (N.exp (t • X)) V) =
    ∑ j ∈ Finset.range s, (1 / (j.factorial : ℝ)) •
      (show N.Model from ((t • LieAlgebra.ad ℝ N.Algebra X) ^ j) V) at he
  have he' : (show N.Model from (adjoint N (N.exp (t • X)) V)) =
      ∑ j ∈ Finset.range s, (t ^ j / (j.factorial : ℝ)) • A j V := by
    convert he using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_pow, LinearMap.smul_apply, smul_smul, one_div, A]
    congr 1
    ring
  exact Eq.mp (congrArg (fun w : N.Model => HasDerivAt (adjointPrimitive N s X V) w t) he'.symm) hf

set_option backward.isDefEq.respectTransparency false in
private theorem hasFDerivAt_expComparison_test {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : N.G → E) (hφ : ContMDiff I (𝓘(ℝ, E)) ∞ φ)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) (X : N.Algebra) :
    HasFDerivAt (fun V : N.Model => φ (expComparison N X V 1))
      ((leftDifferential N φ 1).comp (rightExpDerivative N s X)) 0 := by
  let D := leftDifferential N φ 1
  let H (t : ℝ) : N.Model →L[ℝ] N.Model := adjoint N (N.exp (t • X))
  let P := adjointPrimitive N s X
  have HP (V : N.Model) (t : ℝ) : HasDerivAt (P V) (H t V) t :=
    hasDerivAt_adjointPrimitive N s hs X V t
  have HP0 (V : N.Model) : P V 0 = 0 := by simp [P, adjointPrimitive, zero_pow (Nat.succ_ne_zero _)]
  have HP1 (V : N.Model) : P V 1 = rightExpDerivative N s X V := by
    simp only [P, adjointPrimitive, one_pow, rightExpDerivative, sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap']
    rfl
  have hC0 : expComparison N X 0 1 = 1 := by
    have he := (oneParameter N X).2 1 (-1)
    simp only [add_neg_cancel, zero_smul, (exponential N).1.1, one_smul, neg_one_smul] at he
    simpa only [expComparison, add_zero, one_smul] using he.symm
  obtain ⟨C,hC,hbound⟩ := adjoint_exp_bound N X
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.2
  intro ε hε
  have hU : {g : N.G | ‖leftDifferential N φ g - D‖ < ε / C} ∈ 𝓝 (1 : N.G) := by
    have hcont : ContinuousAt (fun g : N.G => ‖leftDifferential N φ g - D‖) 1 :=
      ((continuous_leftDifferential N φ hφ).continuousAt.sub continuousAt_const).norm
    exact hcont (Iio_mem_nhds (show ‖D - D‖ < ε / C by simpa using div_pos hε hC))
  filter_upwards [eventually_expComparison_mem N X hU] with V hV
  let F (t : ℝ) : E := φ (expComparison N X V t) - D (P V t)
  have hF (t : ℝ) : HasDerivAt F
      ((leftDifferential N φ (expComparison N X V t) - D) (H t V)) t := by
    exact (hasDerivAt_expComparison_test N φ hφ X V t).sub
      (D.hasFDerivAt.comp_hasDerivAt t (HP V t))
  have hest := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := ε * ‖V‖) (fun t _ => (hF t).hasDerivWithinAt) (fun t ht => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := (hV t (Ico_subset_Icc_self ht)).le
      have h2 := (ContinuousLinearMap.le_opNorm (H t) V).trans
        (mul_le_mul_of_nonneg_right (hbound t (Ico_subset_Icc_self ht)) (norm_nonneg _))
      calc
        _ ≤ (ε / C) * (C * ‖V‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ε * ‖V‖ := by field_simp)
  change ‖F 1 - F 0‖ ≤ _ at hest
  simpa only [F, HP0, HP1, expComparison_zero, map_zero, sub_zero, zero_add, hC0,
    ContinuousLinearMap.comp_apply, sub_right_comm] using hest


set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_expComparison_one (s : ℕ) (hs : N.lowerCentral (s+1) = ⊥)
    (X : N.Algebra) :
    HasMFDerivAt I I (fun V : N.Model => expComparison N X V 1) 0
      (rightExpDerivative N s X) := by
  let e := extChartAt I (1 : N.G)
  let H (V : N.Model) := expComparison N X V 1
  have hH0 : H 0 = 1 := by
    have he := (oneParameter N X).2 1 (-1)
    simp only [add_neg_cancel, zero_smul, (exponential N).1.1, one_smul, neg_one_smul] at he
    simpa only [H, expComparison, add_zero, one_smul] using he.symm
  have hH : Tendsto H (𝓝 0) (𝓝 1) := by
    intro U hU
    exact (eventually_expComparison_mem N X hU).mono fun V hV => hV 1 (by simp)
  let b : SmoothBumpFunction I (1 : N.G) := Classical.choice inferInstance
  let φ (g : N.G) := b g • e g
  have hφ : ContMDiff I I ∞ φ := b.contMDiff_smul contMDiffOn_extChartAt
  have hφe : φ =ᶠ[𝓝 (1 : N.G)] e :=
    b.eventuallyEq_one.mono fun g hg => by simp only [φ, hg, Pi.one_apply, one_smul]
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  have hD : leftDifferential N φ 1 = ContinuousLinearMap.id ℝ N.Model := by
    have h := hφe.mfderiv_eq («I» := 𝓘(ℝ, N.Model)) (I' := 𝓘(ℝ, N.Model))
    have hleft : (fun z : N.G => (1 : N.G) * z) = id := by funext z; simp
    rw [leftDifferential, h, mfderiv_extChartAt_self, hleft, mfderiv_id]
    rfl
  have h := hasFDerivAt_expComparison_test N φ hφ s hs X
  rw [hD, ContinuousLinearMap.id_comp] at h
  have he : HasFDerivAt (e ∘ H) (rightExpDerivative N s X) 0 :=
    h.congr_of_eventuallyEq (hH.eventually hφe.symm)
  have hinv : HasMFDerivAt I I e.symm (e 1) (ContinuousLinearMap.id ℝ N.Model) := by
    have hdiff := (chartInverse_smooth N (mem_extChartAt_target («I» := 𝓘(ℝ, N.Model)) (1 : N.G))).mdifferentiableAt (by simp)
    have hd := hdiff.hasMFDerivAt
    rw [mfderiv_chartInverse_one N] at hd
    exact hd
  have hinv' : HasMFDerivAt I I e.symm (e (H 0)) (ContinuousLinearMap.id ℝ N.Model) := by
    rw [hH0]
    exact hinv
  have hcomp := hinv'.comp 0 he.hasMFDerivAt
  have hc := hcomp.congr_mfderiv (show
    (ContinuousLinearMap.id ℝ N.Model).comp (rightExpDerivative N s X) =
      rightExpDerivative N s X from ContinuousLinearMap.id_comp _)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hH.eventually (extChartAt_source_mem_nhds («I» := 𝓘(ℝ, N.Model)) (1 : N.G))] with V hV
  exact (e.left_inv hV).symm

set_option backward.isDefEq.respectTransparency false in
private theorem hasMFDerivAt_exp (s : ℕ) (hs : N.lowerCentral (s+1) = ⊥) (X : N.Algebra) :
    HasMFDerivAt I I (fun Y : N.Model => N.exp Y) (X : N.Model)
      ((mfderiv I I (fun g : N.G => g * N.exp X) 1).comp (rightExpDerivative N s X)) := by
  let H (V : N.Model) := expComparison N X V 1
  have hH0 : H 0 = 1 := by
    have he := (oneParameter N X).2 1 (-1)
    simp only [add_neg_cancel, zero_smul, (exponential N).1.1, one_smul, neg_one_smul] at he
    simpa only [H, expComparison, add_zero, one_smul] using he.symm
  have hg : N.exp (-X) * N.exp X = 1 := by
    have he := (oneParameter N X).2 (-1) 1
    simpa only [neg_add_cancel, zero_smul, (exponential N).1.1, one_smul, neg_one_smul] using he.symm
  have hR : MDifferentiableAt I I (fun g : N.G => g * N.exp X) 1 :=
    contMDiff_mul_right.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hR' : HasMFDerivAt I I (fun g : N.G => g * N.exp X) (H 0)
      (mfderiv I I (fun g : N.G => g * N.exp X) 1) := by
    rw [hH0]
    exact hR.hasMFDerivAt
  have h := hR'.comp 0 (hasMFDerivAt_expComparison_one N s hs X)
  let x : N.Model := X
  have hshift : HasFDerivAt (fun Y : N.Model => Y - x) (ContinuousLinearMap.id ℝ N.Model) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
  have h' : HasMFDerivAt I I ((fun g : N.G => g * N.exp X) ∘ H) (x - x)
      ((mfderiv I I (fun g : N.G => g * N.exp X) 1).comp (rightExpDerivative N s X)) := by
    rw [sub_self]
    exact h
  have he := h'.comp (f := fun Y : N.Model => Y - x) x hshift.hasMFDerivAt
  have he' := he.congr_mfderiv (show
    ((mfderiv I I (fun g : N.G => g * N.exp X) 1).comp (rightExpDerivative N s X)).comp
        (ContinuousLinearMap.id ℝ N.Model) =
      (mfderiv I I (fun g : N.G => g * N.exp X) 1).comp (rightExpDerivative N s X)
    from ContinuousLinearMap.comp_id _)
  have heq : ((fun g : N.G => g * N.exp X) ∘ H) ∘ (fun Y : N.Model => Y - x) =
      fun Y : N.Model => N.exp Y := by
    funext Y
    simp only [Function.comp_apply, H, expComparison, one_smul]
    have harg : X + (show N.Algebra from Y - x) = (Y : N.Algebra) := by
      change x + (Y - x) = Y
      abel
    rw [harg, mul_assoc, hg, mul_one]
  exact heq ▸ he'


section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def rightDifferential (φ : N.G → E) (g : N.G) :
    N.Model →L[ℝ] E :=
  (mfderiv I (𝓘(ℝ, E)) φ g).comp (mfderiv I I (fun z : N.G => z * g) 1)

set_option backward.isDefEq.respectTransparency false in
private theorem rightInvariantField_smooth (X : N.Algebra) :
    ContMDiff I ((I).tangent) ∞
      (fun x : N.G => (⟨x, mfderiv I I (fun z : N.G => z * x) 1 X⟩ :
        TangentBundle I N.G)) := by
  let zero : N.G → TangentBundle I N.G := fun g => ⟨g, 0⟩
  let fixed : N.G → TangentBundle I N.G := fun _ => ⟨1, X⟩
  let combine := (equivTangentBundleProd I N.G I N.G).symm
  let P : N.G × N.G → N.G := fun p => p.1 * p.2
  have hz : ContMDiff I ((I).tangent) ∞ zero := contMDiff_zeroSection _ _
  have hf : ContMDiff I ((I).tangent) ∞ fixed := contMDiff_const
  have hc : ContMDiff (((I).tangent).prod ((I).tangent)) (((I).prod I).tangent) ∞ combine :=
    contMDiff_equivTangentBundleProd_symm
  have hp : ContMDiff ((I).prod I) I ∞ P := contMDiff_mul I ∞
  have ht : ContMDiff (((I).prod I).tangent) ((I).tangent) ∞ (tangentMap ((I).prod I) I P) :=
    hp.contMDiff_tangentMap (by simp)
  convert! (ht.comp hc).comp (hf.prodMk hz) with g
  · simp [zero, fixed, P, combine, equivTangentBundleProd]
  · simp only [comp_apply, tangentMap, P, zero, fixed, combine]
    rw [mfderiv_prod_eq_add_apply (hp.mdifferentiableAt (by simp))]
    simp [equivTangentBundleProd, P]
    exact (mfderiv I I (fun z : N.G => 1 * z) g).map_zero

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_rightDifferential (φ : N.G → E) (hφ : ContMDiff I (𝓘(ℝ, E)) ∞ φ) :
    ContMDiff I (𝓘(ℝ, N.Model →L[ℝ] E)) ∞ (rightDifferential N φ) := by
  let b := Module.finBasis ℝ N.Model
  let K (i : Fin (Module.finrank ℝ N.Model)) :=
    ContinuousLinearMap.smulRightL ℝ N.Model E (LinearMap.toContinuousLinearMap (b.coord i))
  have heq : rightDifferential N φ = fun g => ∑ i, K i (rightDifferential N φ g (b i)) := by
    funext g
    symm
    let D := rightDifferential N φ g
    change (∑ i, K i (D (b i))) = D
    ext V
    simp only [sum_apply]
    change ∑ i, (b.coord i V) • D (b i) = D V
    calc
      _ = D (∑ i, (b.coord i V) • b i) := by rw [map_sum]; simp only [map_smul]
      _ = D V := congrArg D (b.sum_repr V)
  rw [heq]
  apply contMDiff_finsetSum
  intro i _
  let S (g : N.G) : TangentBundle I N.G := ⟨g, mfderiv I I (fun z : N.G => z * g) 1 (b i)⟩
  let P (z : TangentBundle (𝓘(ℝ, E)) E) : E := z.2
  have hS : ContMDiff I ((I).tangent) ∞ S := rightInvariantField_smooth N (b i)
  have hsnd : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun p : ModelProd E E => p.2) := by
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_snd (𝕜 := ℝ)).contMDiff
  have hP : ContMDiff ((𝓘(ℝ, E)).tangent) (𝓘(ℝ, E)) ∞ P :=
    hsnd.comp (tangentBundleModelSpaceDiffeomorph (𝓘(ℝ, E)) ⊤).contMDiff_toFun
  have ht : ContMDiff ((I).tangent) ((𝓘(ℝ, E)).tangent) ∞ (tangentMap I (𝓘(ℝ, E)) φ) :=
    hφ.contMDiff_tangentMap (by simp)
  exact (K i).contDiff.contMDiff.comp (hP.comp (ht.comp hS))

private theorem smooth_rightExpDerivative (s : ℕ) :
    ContDiff ℝ ∞ (fun X : N.Model => rightExpDerivative N s X) := by
  let adL : N.Model →ₗ[ℝ] N.Model →L[ℝ] N.Model :=
    { toFun := fun X => LinearMap.toContinuousLinearMap
        (show N.Model →ₗ[ℝ] N.Model from LieAlgebra.ad ℝ N.Algebra X)
      map_add' := fun X Y => by
        have h := map_add (LieAlgebra.ad ℝ N.Algebra) (X : N.Algebra) (Y : N.Algebra)
        exact (congrArg (fun L : N.Model →ₗ[ℝ] N.Model => LinearMap.toContinuousLinearMap L) h).trans
          (map_add LinearMap.toContinuousLinearMap _ _)
      map_smul' := fun c X => by
        have h := map_smul (LieAlgebra.ad ℝ N.Algebra) c (X : N.Algebra)
        exact (congrArg (fun L : N.Model →ₗ[ℝ] N.Model => LinearMap.toContinuousLinearMap L) h).trans
          (map_smul LinearMap.toContinuousLinearMap _ _) }
  have had : ContDiff ℝ ∞ adL := (LinearMap.toContinuousLinearMap adL).contDiff
  have hterm (j : ℕ) : (fun X : N.Model => LinearMap.toContinuousLinearMap
      (show N.Model →ₗ[ℝ] N.Model from (LieAlgebra.ad ℝ N.Algebra X) ^ j)) =
      fun X => (adL X) ^ j := by
    funext X
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change (adL X) * LinearMap.toContinuousLinearMap
        (show N.Model →ₗ[ℝ] N.Model from (LieAlgebra.ad ℝ N.Algebra X) ^ j) =
          adL X * adL X ^ j
      rw [ih]
  apply ContDiff.sum
  intro j _
  have h := (had.pow j).const_smul (1 / ((j + 1).factorial : ℝ))
  change ContDiff ℝ ∞ (fun x : N.Model => (1 / ((j + 1).factorial : ℝ)) •
    LinearMap.toContinuousLinearMap
      (show N.Model →ₗ[ℝ] N.Model from (LieAlgebra.ad ℝ N.Algebra x) ^ j))
  rw [show (fun x : N.Model => (1 / ((j + 1).factorial : ℝ)) •
    LinearMap.toContinuousLinearMap
      (show N.Model →ₗ[ℝ] N.Model from (LieAlgebra.ad ℝ N.Algebra x) ^ j)) =
      (fun x : N.Model => (1 / ((j + 1).factorial : ℝ)) • (adL x) ^ j) from
        funext (fun x => congrArg (fun B : N.Model →L[ℝ] N.Model => (1 / ((j + 1).factorial : ℝ)) • B)
          (congrFun (hterm j) x))]
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem smoothExponential : ExpDerivativeSpec.smoothExponentialStatement.{u, v} := by
  intro N
  let I₀ := 𝓘(ℝ, N.Model)
  let f (X : N.Model) := N.exp X
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp (nilpotentAlgebra N)
  have hnil : N.lowerCentral (s + 1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hs
  have hf : MDifferentiable I₀ I₀ f := fun x => (hasMFDerivAt_exp N s hnil x).mdifferentiableAt
  rw [contMDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contMDiff_zero_iff.mpr hf.continuous
  | succ n ih =>
    intro x
    let g := f x
    let e := extChartAt I₀ g
    let b : SmoothBumpFunction I₀ g := Classical.choice inferInstance
    let φ (z : N.G) := b z • e z
    have hφ : ContMDiff I₀ I₀ ∞ φ := b.contMDiff_smul contMDiffOn_extChartAt
    have hφe : φ =ᶠ[𝓝 g] e :=
      b.eventuallyEq_one.mono fun z hz => by simp only [φ, hz, Pi.one_apply, one_smul]
    have hd (y : N.Model) : HasFDerivAt (φ ∘ f)
        ((rightDifferential N φ (f y)).comp (rightExpDerivative N s y)) y := by
      exact ((hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        (hasMFDerivAt_exp N s hnil y)).hasFDerivAt
    have hF : ContDiff ℝ (n + 1 : ℕ) (φ ∘ f) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun y => (hd y).differentiableAt, by simp, ?_⟩
      have hdf : fderiv ℝ (φ ∘ f) =
          fun y => (rightDifferential N φ (f y)).comp (rightExpDerivative N s y) :=
        funext fun y => (hd y).fderiv
      rw [hdf]
      exact (((smooth_rightDifferential N φ hφ).of_le (by simp)).comp ih).contDiff.clm_comp
        ((smooth_rightExpDerivative N s).of_le (by simp))
    apply contMDiffAt_iff_target.mpr
    refine ⟨hf.continuous.continuousAt, ?_⟩
    exact hF.contDiffAt.contMDiffAt.congr_of_eventuallyEq
      ((hf.continuous.continuousAt.tendsto.eventually hφe.symm) : e ∘ f =ᶠ[𝓝 x] φ ∘ f)

end Smoothness


set_option backward.isDefEq.respectTransparency false in
private theorem leftTranslate_rightExpDerivative (s : ℕ) (hs : N.lowerCentral (s+1) = ⊥)
    (X V : N.Algebra) :
    (show N.Model from adjoint N (N.exp (-X)) (rightExpDerivative N s X V)) =
      ∑ j ∈ Finset.range s, ((-1 : ℝ) ^ j / ((j+1).factorial : ℝ)) •
        (show N.Model from ((LieAlgebra.ad ℝ N.Algebra X) ^ j) V) := by
  let A : N.Model →L[ℝ] N.Model := adjoint N (N.exp (-X))
  let P := adjointPrimitive N s X V
  let F (t : ℝ) := A (P t) - P (t - 1)
  have hp (t : ℝ) := hasDerivAt_adjointPrimitive N s hs X V t
  have hF (t : ℝ) : HasDerivAt F 0 t := by
    have hshift := (hasDerivAt_id t).sub_const 1
    have h := (A.hasFDerivAt.comp_hasDerivAt t (hp t)).sub ((hp (t - 1)).scomp t hshift)
    have heq : A (adjoint N (N.exp (t • X)) V) =
        (show N.Model from adjoint N (N.exp ((t-1) • X)) V) := by
      have hmul := adjoint_mul N (N.exp (-X)) (N.exp (t • X))
      have harg : N.exp (-X) * N.exp (t • X) = N.exp ((t - 1) • X) := by
        have hl := (oneParameter N X).2 (-1) t
        rw [neg_add_eq_sub, neg_one_smul] at hl
        exact hl.symm
      rw [harg] at hmul
      exact congrArg (fun B : N.Algebra →L[ℝ] N.Algebra => (show N.Model from B V)) hmul.symm
    change HasDerivAt F (A (adjoint N (N.exp (t • X)) V) -
      (1 : ℝ) • (show N.Model from adjoint N (N.exp ((t-1) • X)) V)) t at h
    rwa [one_smul, heq, sub_self] at h
  have he := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) 1 0
  have hP0 : P 0 = 0 := by simp [P, adjointPrimitive, zero_pow (Nat.succ_ne_zero _)]
  have hP1 : P 1 = rightExpDerivative N s X V := by
    simp only [P, adjointPrimitive, one_pow, rightExpDerivative, sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap']
    rfl
  change A (P 1) - P (1-1) = A (P 0) - P (0-1) at he
  rw [sub_self, hP0, sub_zero, map_zero, zero_sub, hP1, zero_sub] at he
  change _ = _ at he
  refine he.trans ?_
  simp only [P, adjointPrimitive, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← neg_smul]
  congr 1
  rw [pow_succ]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem logarithmicDerivative : ExpDerivativeSpec.logarithmicDerivativeStatement.{u, v} := by
  intro N s hs X V
  let g := N.exp X
  let R (z : N.G) := z * g
  let L (z : N.G) := g⁻¹ * z
  let C (z : N.G) := g⁻¹ * z * g
  have hR : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) R 1 :=
    contMDiff_mul_right.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hL : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) L g :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hC : L ∘ R = C := by funext z; exact (mul_assoc _ _ _).symm
  have hd := mfderiv_comp_apply_of_eq (x := (1 : N.G)) hL hR
    (one_mul g) (rightExpDerivative N s X V)
  rw [hC] at hd
  have hg : g⁻¹ = N.exp (-X) := by
    have he := (oneParameter N X).2 1 (-1)
    simp only [add_neg_cancel, zero_smul, (exponential N).1.1, one_smul, neg_one_smul] at he
    exact (eq_inv_of_mul_eq_one_right he.symm).symm
  have hc : C = fun z => N.exp (-X) * z * (N.exp (-X))⁻¹ := by
    rw [← hg]
    simp [C]
  rw [hc] at hd
  have he := (hasMFDerivAt_exp N s hs X).mfderiv
  change mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (fun Y : N.Model => N.exp Y) (X : N.Model) =
    (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) R 1).comp (rightExpDerivative N s X) at he
  change (show N.Model from mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) L g
    (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (fun Y : N.Model => N.exp Y) (X : N.Model) V)) = _
  rw [he]
  exact hd.symm.trans (leftTranslate_rightExpDerivative N s hs X V)


set_option backward.isDefEq.respectTransparency false in
private theorem localDiffeomorph_of_bijective_mfderiv (f : N.Model → N.G)
    (hf : ContMDiff I I ∞ f)
    (hbij : ∀ x, Function.Bijective (mfderiv I I f x)) :
    IsLocalDiffeomorph I I ∞ f := by
  let : CompleteSpace N.Model := FiniteDimensional.complete ℝ N.Model
  let : IsManifold I 1 N.G := IsManifold.of_le (n := ∞) (by simp)
  intro x
  let e := chartAt N.Model (f x)
  let U := f ⁻¹' e.source
  let F := e ∘ f
  have hx : x ∈ U := mem_chart_source N.Model (f x)
  have hU : IsOpen U := e.open_source.preimage hf.continuous
  have hsmooth (y : N.Model) (hy : y ∈ U) : ContDiffAt ℝ ∞ F y :=
    ((contMDiffAt_extChartAt' (x := f x) (n := ∞) hy).comp y (hf.contMDiffAt)).contDiffAt
  have hder (y : N.Model) (hy : y ∈ U) :
      ∃ D : N.Model ≃L[ℝ] N.Model, HasFDerivAt F (D : N.Model →L[ℝ] N.Model) y := by
    let d : N.Model →L[ℝ] N.Model :=
      (mfderiv I I (extChartAt I (f x)) (f y)).comp (mfderiv I I f y)
    have hchart := isInvertible_mfderiv_extChartAt («I» := 𝓘(ℝ, N.Model)) (x := f x)
      (y := f y) (by simpa using (show f y ∈ e.source from hy))
    have hd : Function.Bijective d := hchart.bijective.comp (hbij y)
    let D := ContinuousLinearEquiv.ofBijective d
      (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
    have he : MDifferentiableAt I I (extChartAt I (f x)) (f y) :=
      mdifferentiableAt_extChartAt hy
    exact ⟨D, (he.hasMFDerivAt.comp y
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt⟩
  obtain ⟨D,hD⟩ := hder x hx
  let p := (hsmooth x hx).toOpenPartialHomeomorph F hD (by simp)
  let q := p.restrOpen U hU
  have hxq : x ∈ q.source := ⟨(hsmooth x hx).mem_toOpenPartialHomeomorph_source hD (by simp), hx⟩
  have hq_to : ContMDiffOn I I ∞ q q.source := by
    intro y hy
    exact (hsmooth y hy.2).contMDiffAt.contMDiffWithinAt
  have hq_inv : ContMDiffOn I I ∞ q.symm q.target := by
    intro z hz
    have hz' : q.symm z ∈ U := (q.map_target hz).2
    obtain ⟨B,hB⟩ := hder (q.symm z) hz'
    exact (q.contDiffAt_symm hz hB (hsmooth _ hz')).contMDiffAt.contMDiffWithinAt
  let q' : PartialDiffeomorph I I N.Model N.Model ∞ :=
    { q.toPartialEquiv with
      open_source := q.open_source
      open_target := q.open_target
      contMDiffOn_toFun := hq_to
      contMDiffOn_invFun := hq_inv }
  let e' : PartialDiffeomorph I I N.Model N.G ∞ :=
    { e.symm.toPartialEquiv with
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  refine ⟨q'.trans e', ⟨hxq, e.map_source hx⟩, fun y hy => ?_⟩
  exact (e.left_inv (show f y ∈ e.source from hy.1.2)).symm

theorem localInverse : ExpDerivativeSpec.localInverseStatement.{u, v} := by
  intro N
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ N.Algebra N.Algebra).mp (nilpotentAlgebra N)
  have hnil : N.lowerCentral (s+1) = ⊥ := by simpa [NilpotentLieGroup.lowerCentral] using hs
  exact localDiffeomorph_of_bijective_mfderiv N _ (smoothExponential N)
    (fun X => bijective_mfderiv_exp_of_formula N s hnil X (logarithmicDerivative N s hnil X))

end LocalUniformity.ExpDerivative
