import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceParallel
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev ContinuousLinearMap
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator Convolution
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private def columns : (I → ℂ) →L[ℝ] X →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (((EuclideanSpace.basisFun I ℝ).toBasis.constr ℝ).toLinearMap)).toContinuousLinearMap

private lemma column_apply (v : I → ℂ) (k : I) :
    columns v (coordinateVector 4 k) = v k :=
  (EuclideanSpace.basisFun I ℝ).toBasis.constr_basis ℝ v k

private def WeakColumns (v : X → ℂ) (w : I → X → ℂ) : Prop :=
  ∀ k (φ : TestSpace ℂ Ω), (∫ t, w k t * φ t) =
    -(∫ t, v t * fderiv ℝ φ t (coordinateVector 4 k))

private lemma weakColumns_of_sobolev {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : P102.U4.Sobolev ℂ Ω 2 p) {v : X → ℂ} {w : I → X → ℂ}
    (hv : v =ᵐ[μ] sobolevUnderlying u)
    (hw : ∀ k, w k =ᵐ[μ] sobolevDerivative u (⟨{k}, by simp⟩ : SobolevIndex 4 2)) :
    WeakColumns v w := by
  intro k φ
  let α : SobolevIndex 4 2 := ⟨{k},by simp⟩
  have h := (mem_sobolevSubmodule_iff Ω 2 p u.val).mp u.property α φ
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral] at h
  simp only [α, Multiset.card_singleton, pow_one, neg_one_mul, Multiset.sort_singleton,
    testPartialWord_coe, partialWord] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X))
        (f := fun t => w k t * φ t) (by
          intro t ht
          rw [image_eq_zero_of_notMem_tsupport (show t ∉ tsupport φ from fun h => ht (φ.tsupport_subset h)),mul_zero]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set X))
        (f := fun t => v t * fderiv ℝ φ t (coordinateVector 4 k)) (by
          intro t ht
          rw [image_eq_zero_of_notMem_tsupport
            (show t ∉ tsupport (fderiv ℝ φ) from fun h => ht (φ.tsupport_subset (tsupport_fderiv_subset ℝ h)))]
          simp)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hw k] with t ht
    exact congrArg (· * φ t) ht
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    exact congrArg (· * fderiv ℝ φ t (coordinateVector 4 k)) ht.symm

private def moll (b : ContDiffBump (0 : X)) (v : X → ℂ) :=
  b.normed volume ⋆[lsmul ℝ ℝ, volume] v

private lemma reflected (b : X → ℝ) (hb : ContDiff ℝ ∞ b) (x t e : X) :
    fderiv ℝ (fun y => (↑(b (x - y)) : ℂ)) t e = -↑(fderiv ℝ b (x - t) e) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp t
    (((hb.differentiable (by simp)) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x))
  change fderiv ℝ (Complex.ofRealCLM ∘ b ∘ (fun y => x - y)) t e = _
  rw [h.fderiv]
  simp

private lemma moll_deriv {v : X → ℂ} {w : I → X → ℂ}
    (hi : LocallyIntegrable v volume) (hw : WeakColumns v w)
    (b : ContDiffBump (0 : X)) (x : X) (hx : ‖x‖ + b.rOut < 1) :
    HasFDerivAt (moll b v) (columns (fun k => moll b (w k) x)) x := by
  let a := b.normed volume
  have hb : ContDiff ℝ ∞ a := b.contDiff_normed
  have hc : HasCompactSupport a := b.hasCompactSupport_normed
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  have h := hc.hasFDerivAt_convolution_right L.flip hi (hb.of_le (by simp)) x
  rw [convolution_flip] at h
  have ht : tsupport (fun t => (↑(a (x-t)) : ℂ)) ⊆ (Ω : Set X) := by
    refine (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (a ∘ fun t => x-t)).trans
      ((tsupport_comp_subset_preimage a (f := fun t => x-t) (by fun_prop)).trans ?_)
    intro t ht
    change x-t ∈ tsupport (b.normed volume) at ht
    rw [b.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at ht
    change t ∈ Metric.ball (0 : X) 1
    rw [Metric.mem_ball, dist_zero_right]
    have hh := norm_sub_le x (x-t)
    rw [sub_sub_cancel] at hh
    exact hh.trans_lt ((add_le_add_right ht _).trans_lt hx)
  let φ : TestSpace ℂ Ω :=
    ⟨fun t => ↑(a (x-t)), Complex.ofRealCLM.contDiff.comp (hb.comp (contDiff_const.sub contDiff_id)),
      (hc.comp_homeomorph (Homeomorph.subLeft x)).comp_left (show Complex.ofReal 0 = 0 by simp),ht⟩
  let D := (v ⋆[L.flip.precompR X, volume] fderiv ℝ a) x
  have he : D = columns (fun k => moll b (w k) x) := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun I ℝ).toBasis.ext
    intro k
    change D (coordinateVector 4 k) = columns _ (coordinateVector 4 k)
    rw [column_apply]
    have hd (e : X) : D e = (v ⋆[L.flip, volume] (fun t => fderiv ℝ a t e)) x :=
      convolution_precompR_apply L.flip hi (hc.fderiv ℝ) (hb.continuous_fderiv (by simp)) x e
    rw [hd, moll, convolution_def, convolution_eq_swap]
    have hh := hw k φ
    change (∫ t, w k t * ↑(a (x-t))) =
      -(∫ t, v t * fderiv ℝ (fun y => (↑(a (x-y)) : ℂ)) t (coordinateVector 4 k)) at hh
    simp only [reflected a hb, mul_neg, integral_neg, neg_neg] at hh
    change (∫ t, fderiv ℝ a (x-t) (coordinateVector 4 k) • v t) = ∫ t, a (x-t) • w k t
    simpa only [Complex.real_smul, mul_comm] using hh.symm
  rw [← he]
  exact h

private lemma weak_classical {v : X → ℂ} {w : I → X → ℂ}
    (hi : Integrable v volume) (hj : ∀ k, Integrable (w k) volume)
    (hv : ContinuousOn v Ω) (hw : ∀ k, ContinuousOn (w k) Ω)
    (weak : WeakColumns v w) (x : X) (hx : x ∈ Ω) :
    HasFDerivAt v (columns (fun k => w k x)) x := by
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let b : ℕ → ContDiffBump (0 : X) :=
    fun n => ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := ht
  let D := fun (n : ℕ) (y : X) => columns (fun k => moll (b n) (w k) y)
  let d := fun y => columns (fun k => w k y)
  have hc : ContinuousAt d x :=
    columns.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun k => (hw k).continuousAt (Ω.isOpen.mem_nhds hx))
  have joint (k : I) : Tendsto (fun i : ℕ × X => moll (b i.1) (w k) i.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (w k x)) :=
    ContDiffBump.convolution_tendsto_right (φ := fun i : ℕ × X => b i.1)
      (g := fun _ => w k) (μ := volume) (hb.comp tendsto_fst)
      (Eventually.of_forall fun _ => (hj k).aestronglyMeasurable)
      (((hw k).continuousAt (Ω.isOpen.mem_nhds hx)).tendsto.comp tendsto_snd) tendsto_snd
  have hd : Tendsto (fun i : ℕ × X => D i.1 i.2) (atTop ×ˢ 𝓝 x) (𝓝 (d x)) :=
    (columns.continuous.tendsto _).comp (tendsto_pi_nhds.mpr joint)
  have hu : TendstoUniformlyOnFilter D d atTop (𝓝 x) := by
    intro u hu
    exact ((hc.tendsto.comp tendsto_snd).prodMk_nhds hd) (nhds_le_uniformity _ hu)
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun n => moll (b n) v)
    (g := v) hu ?_ ?_
  · have hlt : ‖x‖ + 0 < 1 := by
      simpa only [Ω, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right,add_zero] using hx
    have h : Tendsto (fun i : ℕ × X => ‖i.2‖ + (b i.1).rOut)
        (atTop ×ˢ 𝓝 x) (𝓝 (‖x‖ + 0)) :=
      (tendsto_snd.norm).add (hb.comp tendsto_fst)
    filter_upwards [h.eventually (gt_mem_nhds hlt)] with i hi'
    exact moll_deriv hi.locallyIntegrable weak _ _ hi'
  · filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact ContDiffBump.convolution_tendsto_right (φ := b) (g := fun _ => v)
      (μ := volume) hb (Eventually.of_forall fun _ => hi.aestronglyMeasurable)
      ((hv.continuousAt (Ω.isOpen.mem_nhds hy)).tendsto.comp tendsto_snd) tendsto_const_nhds

private abbrev K := closure (Ω : Set X)
private def cut (v : X → ℂ) := K.indicator v

private lemma cut_int {v : X → ℂ} (hv : ContinuousOn v K) : Integrable (cut v) volume := by
  apply (integrable_indicator_iff isClosed_closure.measurableSet).mpr
  have hk : IsCompact K := by
    change IsCompact (closure (Metric.ball (0 : X) 1))
    rw [closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  exact hv.integrableOn_compact hk

private lemma cut_eq (v : X → ℂ) : Set.EqOn (cut v) v Ω :=
  fun _ hx => Set.indicator_of_mem (subset_closure hx) _

private lemma scalar_deriv {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : P102.U4.Sobolev ℂ Ω 2 p) {v : X → ℂ} {w : I → X → ℂ}
    (hv : ContinuousOn v K) (hw : ∀ k, ContinuousOn (w k) K)
    (ev : v =ᵐ[μ] sobolevUnderlying u)
    (ew : ∀ k, w k =ᵐ[μ] sobolevDerivative u (⟨{k}, by simp⟩ : SobolevIndex 4 2))
    (x : X) (hx : x ∈ Ω) : HasFDerivAt v (columns (fun k => w k x)) x := by
  have eq (f : X → ℂ) : cut f =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact cut_eq f hy
  have h := weak_classical (cut_int hv) (w := fun k => cut (w k)) (fun k => cut_int (hw k))
    ((hv.mono subset_closure).congr (cut_eq v))
    (fun k => ((hw k).mono subset_closure).congr (cut_eq (w k)))
    (weakColumns_of_sobolev u ((eq v).trans ev) (fun k => (eq _).trans (ew k))) x hx
  rw [show (fun k => cut (w k) x) = fun k => w k x from funext fun k => cut_eq _ hx] at h
  exact h.congr_of_eventuallyEq ((cut_eq v).symm.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx))

variable {r : ℕ}

private def rhs (a : I → X → Mat r) (f : X → Mat r) (k : I) (x : X) :=
  f x * a k x - a k x * f x

private lemma rhs_regular {n : ℕ∞ω} {s : Set X} {a : I → X → Mat r} {f : X → Mat r}
    (ha : ∀ k j l, ContDiffOn ℝ n (fun x => a k x j l) s)
    (hf : ∀ j l, ContDiffOn ℝ n (fun x => f x j l) s) (k : I) (j l : Fin r) :
    ContDiffOn ℝ n (fun x => rhs a f k x j l) s := by
  simp only [rhs, Matrix.sub_apply, Matrix.mul_apply]
  exact (ContDiffOn.sum fun t _ => (hf j t).mul (ha k t l)).sub
    (ContDiffOn.sum fun t _ => (ha k j t).mul (hf t l))

private lemma assemble {a : I → X → Mat r} {f : X → Mat r}
    (ha : ∀ k j l, ContDiffOn ℝ ∞ (fun x => a k x j l) Ω)
    (hf : ∀ j l, ContinuousOn (fun x => f x j l) Ω)
    (hd : ∀ j l x, x ∈ Ω → HasFDerivAt (fun y => f y j l)
      (columns fun k => rhs a f k x j l) x) :
    ContDiffOn ℝ ∞ f Ω ∧ ∀ x ∈ Ω, ∀ k : I, fderiv ℝ f x (coordinateVector 4 k) +
      (a k x * f x - f x * a k x) = 0 := by
  have reg (n : ℕ) : ∀ j l, ContDiffOn ℝ n (fun x => f x j l) Ω := by
    induction n with
    | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hf
    | succ n ih =>
      intro j l
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
      refine ⟨fun x hx => (hd j l x hx).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have h : ContDiffOn ℝ n (fun x k => rhs a f k x j l) Ω :=
        contDiffOn_pi.mpr fun k => rhs_regular
          (fun i u v => contDiffOn_infty.mp (ha i u v) n) ih k j l
      exact (columns.contDiff.comp_contDiffOn h).congr fun x hx => (hd j l x hx).fderiv
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hs : ContDiffOn ℝ ∞ (fun x j l => f x j l) Ω :=
    contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun l =>
      contDiffOn_infty.mpr fun n => reg n j l
  refine ⟨L.contDiff.comp_contDiffOn hs, ?_⟩
  intro x hx k
  have h : HasFDerivAt (fun y j l => f y j l)
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun l =>
        columns fun i => rhs a f i x j l) x :=
    hasFDerivAt_pi.mpr fun j => hasFDerivAt_pi.mpr fun l => hd j l x hx
  have H := L.toContinuousLinearMap.hasFDerivAt.comp x h
  have e : fderiv ℝ f x (coordinateVector 4 k) = rhs a f k x := by
    change fderiv ℝ (L.toContinuousLinearMap ∘ (fun y j l => f y j l)) x _ = _
    rw [H.fderiv]
    exact Matrix.ext fun j l => column_apply (fun i => rhs a f i x j l) k
  rw [e, rhs]
  abel

open private smoothPart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

/-- A weakly parallel matrix field is smooth in every chart. The equation
supplies a continuous representative for each weak partial, and then
expresses every first derivative in terms of the field itself. -/
theorem parallelSmooth : parallelSmoothStatement := by
  intro M _ r G B g o dim A hA q _ hq h4 P a ha u hu i
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨_,_,hL⟩ := gaugeEmbedding e Ω h q hq h4
  choose v hc hv _ using fun j l => (hL (u i j l)).2
  let f : X → Mat r := fun x => Matrix.of fun j l => v j l x
  let c := localCoefficient A (P.patch i)
  have ef : f =ᵐ[μ] value (u i) := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hv j)] with x hx
    exact (Matrix.ext hx).symm
  have hK : K ⊆ (P.patch i).D := by
    change closure (Metric.ball (0 : X) 1) ⊆ _
    rw [closure_ball _ one_ne_zero]
    exact (P.patch i).large
  have sc (k j l) : ContDiffOn ℝ ∞ (fun x => c k x j l) K :=
    (smoothPart A (P.patch i) hA.1 k j l).mono hK
  have cr (k j l) : ContinuousOn (fun x => rhs c f k x j l) K := by
    exact (rhs_regular (n := 0) (fun t m n => (sc t m n).of_le (by simp))
      (fun m n => contDiffOn_zero.mpr (hc m n)) k j l).continuousOn
  have er (k j l) : (fun x => rhs c f k x j l) =ᵐ[μ]
      sobolevDerivative (u i j l) (⟨{k},by simp⟩ : SobolevIndex 4 2) := by
    filter_upwards [hu i k,ha.2 i k,ef] with x hx hax hfx
    change value (a i k) x = c k x at hax
    unfold cov at hx
    rw [hax, ← hfx, add_eq_zero_iff_eq_neg, neg_sub] at hx
    exact congrArg (fun z : Mat r => z j l) hx.symm
  have hd (j l : Fin r) (x : X) (hx : x ∈ Ω) : HasFDerivAt (fun y => f y j l)
      (columns fun k => rhs c f k x j l) x :=
    scalar_deriv (u i j l) (w := fun k y => rhs c f k y j l)
      (hc j l) (fun k => cr k j l) (hv j l).symm (fun k => er k j l) x hx
  obtain ⟨hs,he⟩ := assemble (a := c) (f := f)
    (fun k j l => (sc k j l).mono subset_closure)
    (fun j l => (hc j l).mono subset_closure) hd
  exact ⟨f,hs,ef,he⟩

end IndexGeometry.GEO12.ASDSlice
