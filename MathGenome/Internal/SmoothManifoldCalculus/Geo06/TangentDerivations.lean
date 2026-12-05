import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDerivations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.AmbientExtensionDerivatives
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FunProp

noncomputable section

namespace Geo06.TangentDerivations

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.PartitionData SmoothManifolds.TangentData
open Specs.Geo06.TangentDerivations
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

universe u v

namespace IntervalParameter
variable {X Y T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace T] [CompactSpace T]

/-- Evaluation of a continuous family of operators, in the supremum norm. -/
private def applyFamily (F : C(T, X →L[ℝ] Y)) : X →L[ℝ] C(T,Y) :=
  LinearMap.mkContinuous
    { toFun := fun v => (⟨fun t => F t v, by fun_prop⟩ : C(T,Y))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    ‖F‖ (by
      intro v
      change ‖(⟨fun t => F t v, by fun_prop⟩ : C(T,Y))‖ ≤ ‖F‖ * ‖v‖
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg v))).mpr
      intro t
      exact (F t).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm F t) (norm_nonneg v)))

/-- Reordering continuous and linear arguments is a bounded linear operation. -/
private def flip : C(T, X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] C(T,Y)) :=
  LinearMap.mkContinuous
    { toFun := fun (F : C(T, X →L[ℝ] Y)) => applyFamily F
      map_add' := by intros; ext; simp [applyFamily]
      map_smul' := by intros; ext; simp [applyFamily] }
    1 (by
      intro F
      simp only [one_mul]
      change ‖applyFamily F‖ ≤ ‖F‖
      apply (applyFamily F).opNorm_le_bound (norm_nonneg F)
      intro v
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro t
      exact (F t).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm F t) (norm_nonneg v)))

@[simp] private theorem flip_apply (F : C(T, X →L[ℝ] Y)) (v : X) (t : T) :
    flip F v t = F t v := rfl

/-- A continuous derivative on a compact parameter fiber gives a uniform
Fréchet remainder. No integral differentiation theorem is used. -/
private theorem hasFDerivAt_curry (U : Set X) (hU : IsOpen U)
    (f : X → T → Y) (f' : X → T → X →L[ℝ] Y)
    (hc : ContinuousOn (Function.uncurry f) (U ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry f') (U ×ˢ univ))
    (hd : ∀ x ∈ U, ∀ t, HasFDerivAt (fun y => f y t) (f' x t) x)
    (x : X) (hx : x ∈ U) :
    HasFDerivAt (fun y => ContinuousMap.mkD (f y) 0)
      (flip (ContinuousMap.mkD (f' x) 0)) x := by
  have ht (y : X) (hy : y ∈ U) : Continuous (f y) :=
    hc.comp_continuous (Continuous.prodMk_right y) (fun _ => ⟨hy, trivial⟩)
  have ht' (y : X) (hy : y ∈ U) : Continuous (f' y) :=
    hc'.comp_continuous (Continuous.prodMk_right y) (fun _ => ⟨hy, trivial⟩)
  have hC := (ContinuousMap.continuousOn_mkD_of_uncurry f' 0 hc').continuousAt
    (hU.mem_nhds hx)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hcpos
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) (hC (Metric.ball_mem_nhds (ContinuousMap.mkD (f' x) 0) hcpos)))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hyU := (hbound hy).1
  apply (ContinuousMap.norm_le _ (mul_nonneg hcpos.le (norm_nonneg _))).mpr
  intro t
  have hdiff (z : X) (hz : z ∈ Metric.ball x δ) : ‖f' z t - f' x t‖ ≤ c := by
    have hzU := (hbound hz).1
    have hn := (hbound hz).2
    change dist (ContinuousMap.mkD (f' z) 0) (ContinuousMap.mkD (f' x) 0) < c at hn
    rw [_root_.dist_eq_norm (ContinuousMap.mkD (f' z) 0) (ContinuousMap.mkD (f' x) 0)] at hn
    have he := ContinuousMap.norm_coe_le_norm
      (ContinuousMap.mkD (f' z) 0 - ContinuousMap.mkD (f' x) 0) t
    simpa only [ContinuousMap.sub_apply,
      ContinuousMap.mkD_apply_of_continuous (ht' z hzU),
      ContinuousMap.mkD_apply_of_continuous (ht' x hx)] using he.trans hn.le
  have he := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd z (hbound hz).1 t).hasFDerivWithinAt)
    hdiff (Metric.mem_ball_self hδ) hy
  simpa only [ContinuousMap.sub_apply, flip_apply,
    ContinuousMap.mkD_apply_of_continuous (ht y hyU),
    ContinuousMap.mkD_apply_of_continuous (ht x hx),
    ContinuousMap.mkD_apply_of_continuous (ht' x hx)] using he

/-- Repeated differentiation in the compact interval function space.  The
induction applies the uniform remainder lemma to each derivative field. -/
private theorem contDiffOn_curry (r : ℕ) (W : Set (X × ℝ)) (hW : IsOpen W)
    (F : X × ℝ → Y) (hF : ContDiffOn ℝ r F W)
    (U : Set X) (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x,t) ∈ W) :
    ContDiffOn ℝ r
      (fun x => ContinuousMap.mkD (fun t : Icc (0 : ℝ) 1 => F (x,t)) 0) U := by
  have restrict_cont {Z : Type} [TopologicalSpace Z] (G : X × ℝ → Z)
      (hG : ContinuousOn G W) :
      ContinuousOn (fun p : X × Icc (0 : ℝ) 1 => G (p.1,p.2)) (U ×ˢ univ) :=
    hG.comp (by fun_prop) (fun p hp => hUW p.1 hp.1 p.2 p.2.property)
  induction r generalizing Y with
  | zero =>
    exact contDiffOn_zero.mpr (ContinuousMap.continuousOn_mkD_of_uncurry _ 0
      (restrict_cont F hF.continuousOn))
  | succ r ih =>
    have hF' := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (r : ℕ∞ω)) (f := F) hW).mp (by simpa using hF)
    let D : X × ℝ → X →L[ℝ] Y := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hD : ContDiffOn ℝ r D W := hF'.2.2.clm_comp contDiffOn_const
    have hcD := ih D hD
    have hd (x : X) (hx : x ∈ U) (t : Icc (0 : ℝ) 1) :
        HasFDerivAt (fun y => F (y,t)) (D (x,t)) x := by
      have ha := (hF'.1 (x,t) (hUW x hx t t.property)).differentiableAt
        (hW.mem_nhds (hUW x hx t t.property))
      exact ha.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (t : ℝ) x))
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (r : ℕ∞ω)) hU.uniqueDiffOn).mpr
    refine ⟨by simp, fun x => flip (ContinuousMap.mkD (fun t : Icc (0 : ℝ) 1 => D (x,t)) 0),
      ?_, ?_⟩
    · have hflip : ContDiff ℝ (r : ℕ∞ω)
          (flip (X := X) (Y := Y) (T := Icc (0 : ℝ) 1)) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (r : ℕ∞ω)) (E := C(Icc (0 : ℝ) 1, X →L[ℝ] Y))
          (F := X →L[ℝ] C(Icc (0 : ℝ) 1,Y)) flip
      exact hflip.comp_contDiffOn hcD
    · intro x hx
      exact (hasFDerivAt_curry U hU (fun x (t : Icc (0 : ℝ) 1) => F (x,t))
        (fun x (t : Icc (0 : ℝ) 1) => D (x,t))
        (restrict_cont F hF.continuousOn) (restrict_cont D hD.continuousOn) hd x hx).hasFDerivWithinAt

end IntervalParameter

namespace Hadamard

/-- Integration of a continuous function on the compact unit interval is a
bounded linear functional for the supremum norm. -/
private def intervalIntegralCLM : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0 : ℝ)..1, IccExtend zero_le_one f t
      map_add' := by
        intro f g
        change (∫ t in (0 : ℝ)..1,
          (IccExtend zero_le_one f t + IccExtend zero_le_one g t)) = _
        exact intervalIntegral.integral_add
          (f.continuous.Icc_extend'.intervalIntegrable 0 1)
          (g.continuous.Icc_extend'.intervalIntegrable 0 1)
      map_smul' := by
        intro c f
        change (∫ t in (0 : ℝ)..1, c • IccExtend zero_le_one f t) = _
        exact intervalIntegral.integral_smul c _ }
    1 (by
      intro f
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (f := IccExtend zero_le_one f)
        (fun t _ => f.norm_coe_le_norm _))

private theorem intervalIntegralCLM_mkD (v : ℝ → ℝ)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1)) :
    intervalIntegralCLM (ContinuousMap.mkD (fun t : Icc (0 : ℝ) 1 => v t) 0) =
      ∫ t in (0 : ℝ)..1, v t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
  rw [IccExtend_of_mem zero_le_one _ ht']
  exact ContinuousMap.mkD_apply_of_continuous hv.domRestrict

/-- A jointly smooth integrand on an open neighborhood of V × [0,1] has a
smooth integral on V. The compact-family theorem is applied at every finite
order, so no analytic regularity is assumed. -/
private theorem contDiffOn_integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Set (X × ℝ)) (hW : IsOpen W) (f : X × ℝ → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) (V : Set X) (hV : IsOpen V)
    (hVW : ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, (x,t) ∈ W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, f (x,t)) V := by
  apply contDiffOn_infty.mpr
  intro r
  have h := intervalIntegralCLM.contDiff.comp_contDiffOn
    (IntervalParameter.contDiffOn_curry r W hW f
      (hf.of_le (by simp)) V hV hVW)
  apply h.congr
  intro x hx
  exact (intervalIntegralCLM_mkD _
    (hf.continuousOn.comp (by fun_prop) (fun t ht => hVW x hx t ht))).symm

end Hadamard

/-- Local smooth Hadamard factorization on an arbitrary open Euclidean domain.
The proof also covers `n = 0`, where the coordinate sum is empty. -/
theorem smooth_hadamard_local : smooth_hadamard_localType := by
  intro n U a F hU ha hF
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let V := Metric.ball a r
  have haV : a ∈ V := Metric.mem_ball_self hr
  let S : Euclidean n × ℝ → Euclidean n := fun p => a + p.2 • (p.1 - a)
  have hS : ContDiff ℝ (⊤ : ℕ∞) S := by dsimp [S]; fun_prop
  let W := S ⁻¹' U
  have hW : IsOpen W := hU.preimage hS.continuous
  have hVW (x : Euclidean n) (hx : x ∈ V) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (x,t) ∈ W := by
    apply hrU
    exact (convex_ball a r).add_smul_mem haV (by simpa [V] using hx) ht
  have hDF : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  let K : Fin n → Euclidean n × ℝ → ℝ :=
    fun i p => fderiv ℝ F (S p) (Pi.single i 1)
  have hK (i : Fin n) : ContDiffOn ℝ (⊤ : ℕ∞) (K i) W :=
    (hDF.clm_apply contDiffOn_const).comp hS.contDiffOn (fun _ hp => hp)
  let g : Fin n → Euclidean n → ℝ :=
    fun i x => ∫ t in (0 : ℝ)..1, K i (x,t)
  have hC (x : Euclidean n) (hx : x ∈ V) (i : Fin n) :
      ContinuousOn (fun t => K i (x,t)) (Icc (0 : ℝ) 1) :=
    (hK i).continuousOn.comp (by fun_prop) (fun t ht => hVW x hx t ht)
  refine ⟨V, Metric.isOpen_ball, haV, hrU, g, ?_, ?_, ?_⟩
  · intro i
    exact Hadamard.contDiffOn_integral W hW (K i) (hK i) V Metric.isOpen_ball hVW
  · intro x hx
    have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S (x,t) ∈ U := hVW x hx t ht
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t => F (S (x,t))) (fderiv ℝ F (S (x,t)) (x-a)) t := by
      have hf := ((hF.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt
        (by simp)).hasFDerivAt
      convert hf.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const (x-a)).const_add a) using 1 <;> simp [S, Function.comp_def]
    have hdc : ContinuousOn (fun t => fderiv ℝ F (S (x,t)) (x-a))
        (Icc (0 : ℝ) 1) :=
      (hDF.continuousOn.clm_apply continuousOn_const).comp
        (by dsimp [S]; fun_prop) hseg
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t ht => hd t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hdc.intervalIntegrable_of_Icc zero_le_one)
    have hsplit (t : ℝ) : fderiv ℝ F (S (x,t)) (x-a) =
        ∑ i, (x i - a i) * K i (x,t) := by
      conv_lhs => arg 2; rw [pi_eq_sum_univ' (x-a)]
      simp only [map_sum, map_smul, Pi.sub_apply, smul_eq_mul, K]
    calc
      F x - F a = ∫ t in (0 : ℝ)..1, fderiv ℝ F (S (x,t)) (x-a) := by
        simpa [S] using hFTC.symm
      _ = ∫ t in (0 : ℝ)..1, ∑ i, (x i - a i) * K i (x,t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact hsplit t
      _ = ∑ i, ∫ t in (0 : ℝ)..1, (x i - a i) * K i (x,t) := by
        apply intervalIntegral.integral_finsetSum
        intro i _
        exact ((hC x hx i).intervalIntegrable_of_Icc zero_le_one).const_mul _
      _ = ∑ i, (x i - a i) * g i x := by
        simp only [g, intervalIntegral.integral_const_mul]
  · intro i
    simp [g, K, S]

variable {n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]

/-- The scalar definition is exactly the canonical one-dimensional vector test,
with the coordinate embedding/evaluation made explicit. -/
private theorem scalarContDiffAt_iff (r : ℕ∞) (A : Set (ModelChart n a M)) (f : M → ℝ) (x : M) :
    ScalarContDiffAt r A f x ↔
      ContinuousAt f x ∧ ∀ e ∈ A, x ∈ e.source →
        ∃ U : Set (Euclidean n), IsOpen U ∧ (e x).val ∈ U ∧
          ∃ F : Euclidean n → ℝ, ContDiffOn ℝ r F U ∧
            (fun y => F (e y).val) =ᶠ[𝓝 x] f := by
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨(continuous_apply (0 : Fin 1)).continuousAt.comp hc, ?_⟩
    intro e heA hxe
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := he e heA hxe
    exact ⟨U, hU, hxU, fun z => F z 0, (contDiffOn_pi.mp hF) 0, heq.mono (fun _ h => congrFun h 0)⟩
  · rintro ⟨hc, he⟩
    refine ⟨continuousAt_pi.mpr (fun _ => hc), ?_⟩
    intro e heA hxe
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := he e heA hxe
    exact ⟨U, hU, hxU, fun z (_ : Fin 1) => F z,
      contDiffOn_pi.mpr (fun _ => hF), heq.mono (fun _ h => funext (fun _ => h))⟩

section ScalarContDiffAt
variable {r : ℕ∞} {A : Set (ModelChart n a M)} {f g : M → ℝ} {x : M}

private theorem scalar_const (r : ℕ∞) (A : Set (ModelChart n a M)) (c : ℝ) (x : M) :
    ScalarContDiffAt r A (fun _ => c) x := by
  apply (scalarContDiffAt_iff r A _ x).mpr
  exact ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => c, contDiffOn_const,
      Eventually.of_forall (fun _ => rfl)⟩⟩

private theorem scalar_congr (hf : ScalarContDiffAt r A f x) (heq : f =ᶠ[𝓝 x] g) :
    ScalarContDiffAt r A g x := by
  obtain ⟨hc, he⟩ := (scalarContDiffAt_iff r A f x).mp hf
  refine (scalarContDiffAt_iff r A g x).mpr ⟨hc.congr_of_eventuallyEq heq.symm, ?_⟩
  intro e heA hxe
  obtain ⟨U, hU, hxU, F, hF, hFf⟩ := he e heA hxe
  exact ⟨U, hU, hxU, F, hF, hFf.trans heq⟩

private theorem scalar_add (hf : ScalarContDiffAt r A f x) (hg : ScalarContDiffAt r A g x) :
    ScalarContDiffAt r A (fun y => f y + g y) x := by
  obtain ⟨hc, he⟩ := (scalarContDiffAt_iff r A f x).mp hf
  obtain ⟨hd, hd'⟩ := (scalarContDiffAt_iff r A g x).mp hg
  refine (scalarContDiffAt_iff r A _ x).mpr ⟨hc.add hd, ?_⟩
  intro e heA hxe
  obtain ⟨U, hU, hxU, F, hF, hFf⟩ := he e heA hxe
  obtain ⟨V, hV, hxV, G, hG, hGg⟩ := hd' e heA hxe
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => F z + G z,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right), hFf.add hGg⟩

private theorem scalar_mul (hf : ScalarContDiffAt r A f x) (hg : ScalarContDiffAt r A g x) :
    ScalarContDiffAt r A (fun y => f y * g y) x := by
  obtain ⟨hc, he⟩ := (scalarContDiffAt_iff r A f x).mp hf
  obtain ⟨hd, hd'⟩ := (scalarContDiffAt_iff r A g x).mp hg
  refine (scalarContDiffAt_iff r A _ x).mpr ⟨hc.mul hd, ?_⟩
  intro e heA hxe
  obtain ⟨U, hU, hxU, F, hF, hFf⟩ := he e heA hxe
  obtain ⟨V, hV, hxV, G, hG, hGg⟩ := hd' e heA hxe
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun z => F z * G z,
    (hF.mono inter_subset_left).mul (hG.mono inter_subset_right), hFf.mul hGg⟩

end ScalarContDiffAt

theorem mem_smoothGermAlgebra_iff : mem_smoothGermAlgebra_iffType.{u} := by
  intro n a M _ S p g
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem g hg => exact hg
    | algebraMap c => exact ⟨fun _ => c, scalar_const _ _ _ _, rfl⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨f, hf, rfl⟩ := ihx
      obtain ⟨g, hg, rfl⟩ := ihy
      exact ⟨fun z => f z + g z, scalar_add hf hg, rfl⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨f, hf, rfl⟩ := ihx
      obtain ⟨g, hg, rfl⟩ := ihy
      exact ⟨fun z => f z * g z, scalar_mul hf hg, rfl⟩
  · intro h
    exact Algebra.subset_adjoin h

section AugmentedAlgebra
variable {B : Type v} [CommRing B] [Algebra ℝ B]

theorem derivation_kills_constants : derivation_kills_constantsType.{v} := by
  intro B _ _ ε D c
  have h1 := D.property (1 : B) 1
  simp only [one_mul, map_one, one_mul] at h1
  have hzero : D.val 1 = 0 := by linarith
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hzero, smul_zero]

theorem derivation_kills_square : derivation_kills_squareType.{v} := by
  intro B _ _ ε D f hf
  rw [pow_two] at hf
  refine Submodule.mul_induction_on (R := B) (M := vanishingIdeal ε)
    (N := vanishingIdeal ε) (C := fun x => D.val x = 0) hf ?_ ?_
  · intro x hx y hy
    have hx0 : ε x = 0 := hx
    have hy0 : ε y = 0 := hy
    rw [D.property, hx0, hy0, zero_mul, zero_mul, zero_add]
  · intro x y ihx ihy
    rw [map_add, ihx, ihy, add_zero]

/-- Subtracting the value gives a linear map to the vanishing ideal. -/
private def centeredGerm (ε : B →ₐ[ℝ] ℝ) : B →ₗ[ℝ] vanishingIdeal ε where
  toFun f := ⟨f - algebraMap ℝ B (ε f), by
    simp [SmoothManifolds.TangentData.vanishingIdeal, RingHom.mem_ker]⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c f := by
    apply Subtype.ext
    simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]

/-- The class of f-f(p) in m/m². -/
private def cotangentDifferential (ε : B →ₐ[ℝ] ℝ) : B →ₗ[ℝ] CotangentQuotient ε :=
  (cotangentClass ε).comp (centeredGerm ε)

/-- Restriction of a derivation descends through m². -/
private def derivationToCotangent (ε : B →ₐ[ℝ] ℝ) :
    pointDerivations ε →ₗ[ℝ] Module.Dual ℝ (CotangentQuotient ε) where
  toFun D := (squareInIdeal ε).liftQ
    (D.val.comp ((vanishingIdeal ε).subtype.restrictScalars ℝ))
    (fun f hf => derivation_kills_square ε D f hf)
  map_add' D E := by
    apply Submodule.quot_hom_ext
    intro f
    rfl
  map_smul' c D := by
    apply Submodule.quot_hom_ext
    intro f
    rfl

private theorem cotangentDifferential_mul (ε : B →ₐ[ℝ] ℝ) (f g : B) :
    cotangentDifferential ε (f * g) =
      ε f • cotangentDifferential ε g + ε g • cotangentDifferential ε f := by
  change cotangentClass ε (centeredGerm ε (f * g)) =
    ε f • cotangentClass ε (centeredGerm ε g) +
      ε g • cotangentClass ε (centeredGerm ε f)
  rw [← (cotangentClass ε).map_smul (ε f) (centeredGerm ε g),
    ← (cotangentClass ε).map_smul (ε g) (centeredGerm ε f), ← map_add]
  apply (Submodule.Quotient.eq _).mpr
  change (f * g - algebraMap ℝ B (ε (f * g))) -
    (ε f • (g - algebraMap ℝ B (ε g)) +
      ε g • (f - algebraMap ℝ B (ε f))) ∈ vanishingIdeal ε ^ 2
  rw [pow_two]
  convert Ideal.mul_mem_mul (centeredGerm ε f).property (centeredGerm ε g).property using 1
  simp only [map_mul, Algebra.smul_def, centeredGerm, LinearMap.coe_mk,
    AddHom.coe_mk]
  ring

private def cotangentToDerivation (ε : B →ₐ[ℝ] ℝ) :
    Module.Dual ℝ (CotangentQuotient ε) →ₗ[ℝ] pointDerivations ε where
  toFun φ := ⟨φ.comp (cotangentDifferential ε), by
    intro f g
    simp only [LinearMap.comp_apply, cotangentDifferential_mul, map_add, map_smul,
      smul_eq_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical duality with m/m², with no finite-dimensionality assumption. -/
private def derivationCotangentEquiv (ε : B →ₐ[ℝ] ℝ) :
    pointDerivations ε ≃ₗ[ℝ] Module.Dual ℝ (CotangentQuotient ε) where
  toLinearMap := derivationToCotangent ε
  invFun := cotangentToDerivation ε
  left_inv D := by
    apply Subtype.ext
    ext f
    change D.val (f - algebraMap ℝ B (ε f)) = D.val f
    rw [map_sub, derivation_kills_constants, sub_zero]
  right_inv φ := by
    apply Submodule.quot_hom_ext
    intro f
    change φ (cotangentClass ε (centeredGerm ε f.val)) = φ (cotangentClass ε f)
    congr 2
    apply Subtype.ext
    have hf : ε f.val = 0 := f.property
    simp [centeredGerm, hf]

theorem exists_derivationCotangentEquiv : exists_derivationCotangentEquivType.{v} := by
  intro B _ _ ε
  exact ⟨derivationCotangentEquiv ε, (fun _ _ => rfl), (fun _ _ => rfl)⟩

end AugmentedAlgebra

theorem germ_eq_constant_zero_dimension : germ_eq_constant_zero_dimensionType.{u} := by
  intro a M _ S p g
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨f, hf, heq⟩ := (mem_smoothGermAlgebra_iff S p g.val).mp g.property
  apply Subtype.ext
  change g.val = Germ.ofFun (fun _ => g.val.value)
  rw [heq]
  apply Germ.coe_eq.mpr
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  have hyp : y = p := e.injOn hy hp (Subsingleton.elim _ _)
  subst y
  rfl

theorem tangent_zero : tangent_zeroType.{u} := by
  intro a M _ S p
  constructor
  intro D E
  apply Subtype.ext
  ext g
  rw [germ_eq_constant_zero_dimension S p g, derivation_kills_constants,
    derivation_kills_constants]

theorem exists_germChartExtension : exists_germChartExtensionType.{u} := by
  intro n a M _ S p e he hp g
  obtain ⟨f, hf, hfg⟩ := (mem_smoothGermAlgebra_iff S p g.val).mp g.property
  obtain ⟨U, hU, hpU, F, hF, hFf⟩ :=
    ((scalarContDiffAt_iff _ _ _ _).mp hf).2 e he hp
  exact ⟨F, ⟨U, hU, hpU, hF⟩, (Germ.coe_eq.mpr hFf).trans hfg.symm⟩

theorem exists_chartChangeExtension : exists_chartChangeExtensionType.{u} := by
  intro n a M _ S p e d he hd hp hpd
  let T := e.symm.trans d
  have hmem (q : M) (hq : q ∈ e.source) (hqd : q ∈ d.source) : e q ∈ T.source := by
    refine ⟨e.map_source hq, ?_⟩
    change e.symm (e q) ∈ d.source
    rwa [e.left_inv hq]
  obtain ⟨U, hU, hpU, F, hF, heq⟩ :=
    (S.smoothStructure.property.1.2 e he d hd).1 (e p) (hmem p hp hpd)
  refine ⟨F, ⟨U, hU, hpU, hF⟩, ?_⟩
  have hecont : ContinuousAt (fun q => (e q).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  filter_upwards [e.open_source.mem_nhds hp, d.open_source.mem_nhds hpd,
    hecont.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq hqd hqu
  simpa only [T, OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_symm,
    e.left_inv hq] using heq (e q) (hmem q hq hqd) hqu

/-- A smooth ambient scalar function near a chart center determines a smooth germ. -/
private def germOfAtlasChart (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (F : Euclidean n → ℝ)
    (hF : ∃ U, IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    SmoothGerm S p := by
  refine ⟨Germ.ofFun (fun q => F (e q).val), Algebra.subset_adjoin ⟨_, ?_, rfl⟩⟩
  apply (scalarContDiffAt_iff _ _ _ _).mpr
  obtain ⟨U, hU, hpU, hFU⟩ := hF
  have hecont : ContinuousAt (fun q => (e q).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have hFcont : ContinuousAt F (e p).val := hFU.continuousOn.continuousAt (hU.mem_nhds hpU)
  have hcomp : ContinuousAt (F ∘ fun q => (e q).val) p :=
    ContinuousAt.comp (f := fun q : M => (e q).val) (x := p) hFcont hecont
  refine ⟨hcomp, ?_⟩
  intro d hd hpd
  obtain ⟨G, ⟨V, hV, hpV, hGV⟩, heq⟩ :=
    exists_chartChangeExtension S p d e hd he hpd hp
  have hgU : G (d p).val ∈ U := heq.eq_of_nhds ▸ hpU
  refine ⟨V ∩ G ⁻¹' U, hGV.continuousOn.isOpen_inter_preimage hV hU,
    ⟨hpV, hgU⟩, F ∘ G, hFU.comp (hGV.mono inter_subset_left) inter_subset_right,
    heq.fun_comp F⟩

private theorem atlasChart_compatible
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n a M)
    (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source) :
    CompatibleChartAt S p e :=
  ⟨hp, e, he, hp,
    exists_chartChangeExtension S p e e he he hp hp,
    exists_chartChangeExtension S p e e he he hp hp⟩

private theorem compose_chartExtension
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : M} {e : ModelChart n a M} {d : ModelChart n b M}
    {F : Euclidean n → Z} {G : Euclidean n → Euclidean n}
    (hF : ∃ U, IsOpen U ∧ (d p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hG : ChartChangeExtension p e d G) :
    ∃ V, IsOpen V ∧ (e p).val ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F ∘ G) V := by
  obtain ⟨U, hU, hpU, hFU⟩ := hF
  obtain ⟨⟨W, hW, hpW, hGW⟩, heq⟩ := hG
  have hpGU : G (e p).val ∈ U := heq.eq_of_nhds ▸ hpU
  exact ⟨W ∩ G ⁻¹' U, hGW.continuousOn.isOpen_inter_preimage hW hU,
    ⟨hpW, hpGU⟩, hFU.comp (hGW.mono inter_subset_left) inter_subset_right⟩

theorem exists_chartGermExtension : exists_chartGermExtensionType.{u} := by
  intro n a b M _ S p e he g
  obtain ⟨hp, d, hd, hpd, ⟨G, hG⟩, _⟩ := he
  obtain ⟨F, hF⟩ := exists_germChartExtension S p d hd hpd g
  exact ⟨F ∘ G, compose_chartExtension hF.1 hG,
    (Germ.coe_eq.mpr (hG.2.fun_comp F)).trans hF.2⟩

private theorem compose_chartChangeExtension {c : ModelKind}
    {p : M} {e : ModelChart n a M} {d : ModelChart n b M} {k : ModelChart n c M}
    {F G : Euclidean n → Euclidean n}
    (hF : ChartChangeExtension p e d F) (hG : ChartChangeExtension p d k G) :
    ChartChangeExtension p e k (G ∘ F) :=
  ⟨compose_chartExtension hG.1 hF, (hF.2.fun_comp G).trans hG.2⟩

theorem exists_chartChangeExtension_of_compatible_charts :
    exists_chartChangeExtension_of_compatible_chartsType.{u} := by
  intro n a b c M _ S p e d he hd
  obtain ⟨hp, e', he', hpe', ⟨F, hF⟩, _⟩ := he
  obtain ⟨hpd, d', hd', hpd', _, ⟨G, hG⟩⟩ := hd
  obtain ⟨H, hH⟩ := exists_chartChangeExtension S p e' d' he' hd' hpe' hpd'
  exact ⟨_, compose_chartChangeExtension (compose_chartChangeExtension hF hH) hG⟩

private def germOfChart (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (F : Euclidean n → ℝ)
    (hF : ∃ U, IsOpen U ∧ (e p).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    SmoothGerm S p := by
  refine ⟨Germ.ofFun (fun q => F (e q).val), ?_⟩
  obtain ⟨hp, d, hd, hpd, _, ⟨G, hG⟩⟩ := he
  let g := germOfAtlasChart S p d hd hpd (F ∘ G) (compose_chartExtension hF hG)
  have heq : Germ.ofFun (fun q => F (e q).val) = g.val :=
    Germ.coe_eq.mpr (hG.2.fun_comp F).symm
  rw [heq]
  exact g.property

private def coordinateGerm (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (i : Fin n) : SmoothGerm S p :=
  germOfChart S p e he (fun x => x i)
    ⟨univ, isOpen_univ, mem_univ _, (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn⟩

/-- Equality of scalar pullbacks near the base point determines the whole
ambient first derivative, even in a boundary chart. -/
private theorem chartGermExtension_fderiv_eq
    (S : SmoothManifold n a M) (p : M) (e : ModelChart n b M) (hp : p ∈ e.source)
    (g : SmoothGerm S p) (F G : Euclidean n → ℝ)
    (hF : ChartGermExtension S p e g F) (hG : ChartGermExtension S p e g G) :
    fderiv ℝ F (e p).val = fderiv ℝ G (e p).val := by
  obtain ⟨⟨U, hU, hpU, hFU⟩, hFg⟩ := hF
  obtain ⟨⟨V, hV, hpV, hGV⟩, hGg⟩ := hG
  have heq := Germ.coe_eq.mp (hFg.trans hGg.symm)
  obtain ⟨W, hEqOn, hW, hpW⟩ := eventually_nhds_iff.mp heq
  let T := e.target ∩ e.symm ⁻¹' W
  have hT : IsOpen T :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target hW
  have hpT : e p ∈ T := ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp]⟩
  let R := Subtype.val '' T ∩ U ∩ V
  have hR : UniqueDiffOn ℝ R :=
    ((Geo06.AmbientExtensionDerivatives.uniqueDiffOn_modelDomain hT).inter hU).inter hV
  have hpR : (e p).val ∈ R := ⟨⟨mem_image_of_mem Subtype.val hpT, hpU⟩, hpV⟩
  have hFR : HasFDerivWithinAt F (fderiv ℝ F (e p).val) R (e p).val :=
    ((hFU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hGR : HasFDerivWithinAt G (fderiv ℝ G (e p).val) R (e p).val :=
    ((hGV.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have heqR : EqOn F G R := by
    rintro _ ⟨⟨⟨z, hz, rfl⟩, _⟩, _⟩
    simpa only [e.right_inv hz.1] using hEqOn (e.symm z) hz.2
  exact (hR _ hpR).eq hFR (hGR.congr heqR (heqR hpR))

theorem germChartExtension_fderiv_eq :
    germChartExtension_fderiv_eqType.{u} := by
  intro n a M _ S p e hp g F G hF hG
  exact chartGermExtension_fderiv_eq S p e hp g F G hF hG

/-- Hadamard factorization reduces every derivation to its coordinate values. -/
private theorem derivation_coordinate_formula (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (D : PointDerivation S p) (g : SmoothGerm S p) (F : Euclidean n → ℝ)
    (hF : ChartGermExtension S p e g F) :
    D.val g = ∑ i, D.val (coordinateGerm S p e he i) *
      fderiv ℝ F (e p).val (Pi.single i 1) := by
  classical
  obtain ⟨⟨U, hU, hpU, hFU⟩, hFg⟩ := hF
  obtain ⟨V, hV, hpV, hVU, k, hk, hfactor, hvalue⟩ :=
    smooth_hadamard_local n U (e p).val F hU hpU hFU
  let x := coordinateGerm S p e he
  let K (i : Fin n) : SmoothGerm S p :=
    germOfChart S p e he (k i) ⟨V, hV, hpV, hk i⟩
  have hfactorGerm : g - algebraMap ℝ (SmoothGerm S p) (F (e p).val) =
      ∑ i, (x i - algebraMap ℝ (SmoothGerm S p) ((e p).val i)) * K i := by
    apply Subtype.ext
    change g.val - Germ.ofFun (fun _ : M => F (e p).val) = _
    rw [← hFg]
    have hevent : (fun y => F (e y).val - F (e p).val) =ᶠ[𝓝 p]
        (fun y => ∑ i, ((e y).val i - (e p).val i) * k i (e y).val) := by
      have hcoord : ContinuousAt (fun y => (e y).val) p :=
        continuous_subtype_val.continuousAt.comp (e.continuousAt he.1)
      filter_upwards [hcoord.preimage_mem_nhds (hV.mem_nhds hpV)] with y hy
      exact hfactor _ hy
    convert Germ.coe_eq.mpr hevent using 1
    · rfl
    · change (smoothGermAlgebra S p).val (∑ i,
          (x i - algebraMap ℝ (SmoothGerm S p) ((e p).val i)) * K i) = _
      rw [map_sum]
      simp only [map_mul, map_sub]
      change (∑ i, (Germ.coeRingHom (𝓝 p))
        (fun y => ((e y).val i - (e p).val i) * k i (e y).val)) = _
      rw [← map_sum]
      change Germ.ofFun (∑ i, fun y => ((e y).val i - (e p).val i) * k i (e y).val) =
        Germ.ofFun (fun y => ∑ i, ((e y).val i - (e p).val i) * k i (e y).val)
      apply congrArg Germ.ofFun
      funext y
      simp only [Finset.sum_apply]
  have hKvalue (i : Fin n) : germEvaluation S p (K i) =
      fderiv ℝ F (e p).val (Pi.single i 1) := hvalue i
  have hxvalue (i : Fin n) : germEvaluation S p (x i) = (e p).val i := rfl
  have h := congrArg D.val hfactorGerm
  rw [map_sub, derivation_kills_constants, sub_zero, map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.property, map_sub, hxvalue, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_mul,
    zero_add, map_sub, derivation_kills_constants, sub_zero, hKvalue]
  exact mul_comm _ _


/-- The ambient derivative of a smooth germ in a fixed chart. -/
private def germFDeriv (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (g : SmoothGerm S p) : Euclidean n →L[ℝ] ℝ :=
  fderiv ℝ (exists_chartGermExtension S p e he g).choose (e p).val

private theorem germFDeriv_eq (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (g : SmoothGerm S p) (F : Euclidean n → ℝ) (hF : ChartGermExtension S p e g F) :
    germFDeriv S p e he g = fderiv ℝ F (e p).val :=
  chartGermExtension_fderiv_eq S p e he.1 g _ _
    (exists_chartGermExtension S p e he g).choose_spec hF

private theorem hasFDerivAt_of_germChartExtension {S : SmoothManifold n a M}
    {p : M} {e : ModelChart n b M} {g : SmoothGerm S p} {F : Euclidean n → ℝ}
    (hF : ChartGermExtension S p e g F) : HasFDerivAt F (fderiv ℝ F (e p).val) (e p).val := by
  obtain ⟨U, hU, hpU, hFU⟩ := hF.1
  exact ((hFU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt

private theorem germFDeriv_add (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (g h : SmoothGerm S p) :
    germFDeriv S p e he (g + h) = germFDeriv S p e he g + germFDeriv S p e he h := by
  obtain ⟨F, hF⟩ := exists_chartGermExtension S p e he g
  obtain ⟨G, hG⟩ := exists_chartGermExtension S p e he h
  have hsum : ChartGermExtension S p e (g + h) (fun x => F x + G x) := by
    obtain ⟨⟨U, hU, hpU, hFU⟩, hFg⟩ := hF
    obtain ⟨⟨V, hV, hpV, hGV⟩, hGh⟩ := hG
    refine ⟨⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩,
      (hFU.mono inter_subset_left).add (hGV.mono inter_subset_right)⟩, ?_⟩
    change Germ.ofFun (fun y => F (e y).val) + Germ.ofFun (fun y => G (e y).val) =
      g.val + h.val
    rw [hFg, hGh]
  rw [germFDeriv_eq S p e he _ _ hsum, germFDeriv_eq S p e he _ _ hF,
    germFDeriv_eq S p e he _ _ hG]
  exact ((hasFDerivAt_of_germChartExtension hF).add (hasFDerivAt_of_germChartExtension hG)).fderiv

private theorem germFDeriv_smul (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (c : ℝ) (g : SmoothGerm S p) :
    germFDeriv S p e he (c • g) = c • germFDeriv S p e he g := by
  obtain ⟨F, hF⟩ := exists_chartGermExtension S p e he g
  have hsmul : ChartGermExtension S p e (c • g) (fun x => c • F x) := by
    obtain ⟨⟨U, hU, hpU, hFU⟩, hFg⟩ := hF
    refine ⟨⟨U, hU, hpU, hFU.const_smul c⟩, ?_⟩
    change c • Germ.ofFun (fun y => F (e y).val) = c • g.val
    rw [hFg]
  rw [germFDeriv_eq S p e he _ _ hsmul, germFDeriv_eq S p e he _ _ hF]
  exact ((hasFDerivAt_of_germChartExtension hF).const_smul c).fderiv

private theorem germFDeriv_mul (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (g h : SmoothGerm S p) :
    germFDeriv S p e he (g * h) =
      germEvaluation S p g • germFDeriv S p e he h +
        germEvaluation S p h • germFDeriv S p e he g := by
  obtain ⟨F, hF⟩ := exists_chartGermExtension S p e he g
  obtain ⟨G, hG⟩ := exists_chartGermExtension S p e he h
  have hprod : ChartGermExtension S p e (g * h) (fun x => F x * G x) := by
    obtain ⟨⟨U, hU, hpU, hFU⟩, hFg⟩ := hF
    obtain ⟨⟨V, hV, hpV, hGV⟩, hGh⟩ := hG
    refine ⟨⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩,
      (hFU.mono inter_subset_left).mul (hGV.mono inter_subset_right)⟩, ?_⟩
    change Germ.ofFun (fun y => F (e y).val) * Germ.ofFun (fun y => G (e y).val) =
      g.val * h.val
    rw [hFg, hGh]
  have hFp : F (e p).val = germEvaluation S p g := congrArg Germ.value hF.2
  have hGp : G (e p).val = germEvaluation S p h := congrArg Germ.value hG.2
  rw [germFDeriv_eq S p e he _ _ hprod, germFDeriv_eq S p e he _ _ hF,
    germFDeriv_eq S p e he _ _ hG, ← hFp, ← hGp]
  exact ((hasFDerivAt_of_germChartExtension hF).mul (hasFDerivAt_of_germChartExtension hG)).fderiv

private def directionalDerivation (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e)
    (v : Euclidean n) : TangentSpace S p :=
  ⟨{ toFun := fun g => germFDeriv S p e he g v
     map_add' := by
       intro g h
       change germFDeriv S p e he (g + h) v = _
       rw [germFDeriv_add]
       rfl
     map_smul' := by
       intro c g
       change germFDeriv S p e he (c • g) v = _
       rw [germFDeriv_smul]
       rfl }, by
    intro g h
    change germFDeriv S p e he (g * h) v =
      germEvaluation S p g * germFDeriv S p e he h v +
        germEvaluation S p h * germFDeriv S p e he g v
    rw [germFDeriv_mul]
    rfl⟩

private def coordinateMap (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e) :
    TangentSpace S p →ₗ[ℝ] Euclidean n where
  toFun D i := D.val (coordinateGerm S p e he i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordinateEquiv (S : SmoothManifold n a M) (p : M)
    (e : ModelChart n b M) (he : CompatibleChartAt S p e) :
    TangentSpace S p ≃ₗ[ℝ] Euclidean n where
  toLinearMap := coordinateMap S p e he
  invFun := directionalDerivation S p e he
  left_inv D := by
    apply Subtype.ext
    ext g
    obtain ⟨F, hF⟩ := exists_chartGermExtension S p e he g
    change germFDeriv S p e he g (coordinateMap S p e he D) = D.val g
    rw [germFDeriv_eq S p e he g F hF,
      derivation_coordinate_formula S p e he D g F hF]
    conv_lhs => arg 2; rw [pi_eq_sum_univ' (coordinateMap S p e he D)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  right_inv v := by
    funext i
    change germFDeriv S p e he (coordinateGerm S p e he i) v = v i
    have hF : ChartGermExtension S p e (coordinateGerm S p e he i) (fun x => x i) :=
      ⟨⟨univ, isOpen_univ, mem_univ _, (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffOn⟩, rfl⟩
    rw [germFDeriv_eq S p e he _ _ hF, (hasFDerivAt_apply i (e p).val).fderiv]
    rfl

theorem coordinate_tangent_model_of_compatible_chart :
    coordinate_tangent_model_of_compatible_chartType.{u} := by
  intro n a b M _ S p e he
  classical
  let E := coordinateEquiv S p e he
  refine ⟨coordinateGerm S p e he, (Pi.basisFun ℝ (Fin n)).map E.symm,
    E, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro i
    simp only [Module.Basis.map_apply, E.apply_symm_apply, Pi.basisFun_apply]
  · intro v g F hF
    exact congrArg (fun L : Euclidean n →L[ℝ] ℝ => L v) (germFDeriv_eq S p e he g F hF)

theorem tangent_coordinates_change_of_compatible_charts :
    tangent_coordinates_change_of_compatible_chartsType.{u} := by
  intro n a b c M _ S p e d he hd coordsE coordsD E J hE hD hEeval hDeval F hF v
  obtain ⟨coords, b, E', hcoords, hE'eval, hb, hinv⟩ :=
    coordinate_tangent_model_of_compatible_chart S p e he
  have hEE' : E = E' := by
    ext w i
    rw [hEeval, hE'eval]
    exact congrArg w.val (Subtype.ext ((hE i).trans (hcoords i).symm))
  subst E'
  funext i
  rw [hDeval]
  have hFi : ChartGermExtension S p e (coordsD i) (fun x => F x i) := by
    obtain ⟨⟨U, hU, hpU, hFU⟩, heq⟩ := hF
    exact ⟨⟨U, hU, hpU, (contDiffOn_pi.mp hFU) i⟩,
      (Germ.coe_eq.mpr (heq.mono fun _ hx => congrFun hx i)).trans (hD i).symm⟩
  rw [hinv v (coordsD i) _ hFi]
  obtain ⟨⟨U, hU, hpU, hFU⟩, heq⟩ := hF
  have hdiff := (hFU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  exact congrArg (fun L : Euclidean n →L[ℝ] ℝ => L v) (fderiv_apply hdiff i)

theorem coordinate_tangent_model : coordinate_tangent_modelType.{u} := by
  intro n a M _ S p e he hp
  exact coordinate_tangent_model_of_compatible_chart S p e
    (atlasChart_compatible S p e he hp)

theorem tangent_coordinates_change : tangent_coordinates_changeType.{u} := by
  intro n a M _ S p e d he hd hp hpd
  exact tangent_coordinates_change_of_compatible_charts S p e d
    (atlasChart_compatible S p e he hp) (atlasChart_compatible S p d hd hpd)

theorem tangent_dimension : tangent_dimensionType.{u} := by
  intro n a M _ S p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let E := coordinateEquiv S p e (atlasChart_compatible S p e he hp)
  have hfin : FiniteDimensional ℝ (TangentSpace S p) :=
    FiniteDimensional.of_injective E.toLinearMap E.injective
  exact ⟨hfin, by simpa using E.finrank_eq⟩

theorem chartToHalfSpace_compatible : chartToHalfSpace_compatibleType.{u} := by
  intro n M _ S T hT hSmooth c hc p hp
  rcases c with ⟨kind, e⟩
  cases kind with
  | halfSpace =>
    exact atlasChart_compatible S p e hc hp
  | euclidean =>
    let d := e.trans T
    have hd : p ∈ d.source := ⟨hp, by simp [hT]⟩
    have heT (q : M) : e q ∈ T.source := by simp [hT]
    have hdT (q : M) : d q ∈ T.target := T.map_source (heT q)
    obtain ⟨U, hU, hpU, F, hF, hEqF⟩ := hSmooth.1 ⟨e p, heT p⟩
    obtain ⟨V, hV, hpV, G, hG, hEqG⟩ := hSmooth.2 ⟨d p, hdT p⟩
    refine ⟨hp, d, hc, hd, ⟨F, ⟨U, hU, hpU, hF⟩, ?_⟩,
      ⟨G, ⟨V, hV, hpV, hG⟩, ?_⟩⟩
    · have hecont : ContinuousAt (fun q => (e q).val) p :=
        continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
      filter_upwards [hecont.preimage_mem_nhds (hU.mem_nhds hpU)] with q hq
      exact hEqF ⟨e q, heT q⟩ hq
    · have hdcont : ContinuousAt (fun q => (d q).val) p :=
        continuous_subtype_val.continuousAt.comp (d.continuousAt hd)
      filter_upwards [hdcont.preimage_mem_nhds (hV.mem_nhds hpV)] with q hq
      simpa only [d, OpenPartialHomeomorph.trans_apply, T.left_inv (heT q)] using
        hEqG ⟨d q, hdT q⟩ hq

theorem mixed_atlas_germ_model : mixed_atlas_germ_modelType.{u} := by
  intro n M _ S T hT hSmooth A hA hS
  have hUniform := (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hT hSmooth A).mp hA
  have hCompatible (c : Specs.Geo06.ManifoldModels.MixedModelChartValue n M)
      (hc : c ∈ A) (p : M) (hp : p ∈ c.2.source) : CompatibleChartAt S p c.2 := by
    apply chartToHalfSpace_compatible S T hT hSmooth c _ p hp
    rw [hS]
    exact Geo06.SmoothAtlases.subset_maximalExtension hUniform (mem_image_of_mem _ hc)
  refine ⟨hCompatible, ?_⟩
  intro p f
  constructor
  · intro hf
    refine ⟨((scalarContDiffAt_iff _ _ _ _).mp hf).1, ?_⟩
    intro c hc hp
    let g : SmoothGerm S p := ⟨Germ.ofFun f, Algebra.subset_adjoin ⟨f, hf, rfl⟩⟩
    obtain ⟨F, ⟨U, hU, hpU, hFU⟩, heq⟩ :=
      exists_chartGermExtension S p c.2 (hCompatible c hc p hp) g
    exact ⟨U, hU, hpU, F, hFU, Germ.coe_eq.mp heq⟩
  · rintro ⟨_, hf⟩
    obtain ⟨c, hc, hp⟩ := hA.1 p
    obtain ⟨d, hd, hpd, _, ⟨G, hG⟩⟩ := (hCompatible c hc p hp).2
    obtain ⟨U, hU, hpU, F, hFU, heq⟩ := hf c hc hp
    let g := germOfAtlasChart S p d hd hpd (F ∘ G)
      (compose_chartExtension ⟨U, hU, hpU, hFU⟩ hG)
    obtain ⟨k, hk, hkg⟩ := (mem_smoothGermAlgebra_iff S p g.val).mp g.property
    exact scalar_congr hk ((Germ.coe_eq.mp hkg).symm.trans ((hG.2.fun_comp F).trans heq))

abbrev smoothGermAlgebra := @_root_.SmoothManifolds.TangentData.smoothGermAlgebra
abbrev SmoothGerm := @_root_.SmoothManifolds.TangentData.SmoothGerm
abbrev germEvaluation := @_root_.SmoothManifolds.TangentData.germEvaluation
abbrev pointDerivations := @_root_.SmoothManifolds.TangentData.pointDerivations
abbrev PointDerivation := @_root_.SmoothManifolds.TangentData.PointDerivation
abbrev TangentSpace := @_root_.SmoothManifolds.TangentData.TangentSpace
abbrev vanishingIdeal := @_root_.SmoothManifolds.TangentData.vanishingIdeal
abbrev squareInIdeal := @_root_.SmoothManifolds.TangentData.squareInIdeal
abbrev CotangentQuotient := @_root_.SmoothManifolds.TangentData.CotangentQuotient
abbrev cotangentClass := @_root_.SmoothManifolds.TangentData.cotangentClass
abbrev GermChartExtension := @_root_.SmoothManifolds.TangentData.GermChartExtension
abbrev ChartChangeExtension := @_root_.Specs.Geo06.TangentDerivations.ChartChangeExtension
abbrev ChartGermExtension := @_root_.Specs.Geo06.TangentDerivations.ChartGermExtension
abbrev CompatibleChartAt := @_root_.Specs.Geo06.TangentDerivations.CompatibleChartAt

end Geo06.TangentDerivations
