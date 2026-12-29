import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Complex Real Metric MeasureTheory Filter Set
open scoped Topology
namespace FourVolumes.AN05
namespace ParamCircle

lemma continuousDerivativeCn {n : ℕ} {V : Set (Cn n)} {f : Cn n → ℂ}
    (ho : IsOpen V) (hf : DifferentiableOn ℂ f V) : ContinuousOn (fderiv ℂ f) V := by
  have hc (j : Fin n) : ContinuousOn (coordinateDeriv j f) V := by
    intro x hx
    obtain ⟨r, _, c, hs⟩ := (holomorphicIff ho).mpr hf x hx
    have hn : polydisc x r ∈ 𝓝 x := by
      change ∀ᶠ y in 𝓝 x, ∀ j, ‖y j - x j‖ < r.val j
      exact eventually_all.mpr fun j =>
        (continuousAt_apply j x |>.sub (continuousAt_const (y := x j))).norm.eventually
          (gt_mem_nhds (by simpa using r.property j))
    exact ((powerDifferentiable ((Power.base hs).step j).holo).continuousOn.continuousAt
      hn).continuousWithinAt
  apply continuousOn_clm_apply.mpr
  intro v
  have hv : (∑ j, v j • (Pi.single j 1 : Cn n)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine (continuousOn_finsetSum Finset.univ (fun j _ => (hc j).const_smul (v j))).congr ?_
  intro x hx
  simp only [Pi.smul_apply, Power.coord (hf.differentiableAt (ho.mem_nhds hx)).hasFDerivAt,
    ← map_smul, ← map_sum, hv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma continuousDerivative {V : Set E} {f : E → ℂ}
    (ho : IsOpen V) (hf : DifferentiableOn ℂ f V) : ContinuousOn (fderiv ℂ f) V := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  have hd := hf.comp e.symm.differentiable.differentiableOn
    (show MapsTo e.symm (e.symm ⁻¹' V) V from fun _ h => h)
  have h := (continuousDerivativeCn (ho.preimage e.symm.continuous) hd).comp
    e.continuous.continuousOn (show MapsTo e V (e.symm ⁻¹' V) by
      intro x hx
      simpa using hx)
  refine (h.clm_comp (continuousOn_const (c := e.toContinuousLinearMap))).congr ?_
  intro x hx
  have he : e x ∈ e.symm ⁻¹' V := by simpa
  have H := (hd.differentiableAt ((ho.preimage e.symm.continuous).mem_nhds he)).hasFDerivAt.comp
    x e.hasFDerivAt
  simpa [Function.comp_def] using H.fderiv

lemma circleDerivative {U : Set E} {W : Set (E × ℂ)} {F : E × ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hu : IsOpen U) (hw : IsOpen W) (hr : 0 < R) (hs : U ×ˢ sphere c R ⊆ W)
    (hf : DifferentiableOn ℂ F W) (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∮ z in C(c, R), F (y,z))
      (∮ z in C(c, R), fderiv ℂ (fun y => F (y,z)) x) x := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨r, hp, hb⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  let K := closedBall x r
  let T := Icc (0 : ℝ) (2 * π)
  let γ := circleMap c R
  let G := fun y : E => fun t : ℝ => deriv γ t • F (y, γ t)
  let D := fun y : E => fun t : ℝ => deriv γ t • fderiv ℂ (fun u => F (u, γ t)) y
  have hc : Continuous γ := continuous_circleMap _ _
  have hγ : Continuous (deriv γ) := by
    simp only [γ, funext (deriv_circleMap c R)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hm (y) (hy : y ∈ K) (t : ℝ) : (y, γ t) ∈ W :=
    hs ⟨hb hy, circleMap_mem_sphere c hr.le t⟩
  have hG (y) (hy : y ∈ K) : Continuous (G y) := by
    exact hγ.smul (hf.continuousOn.comp_continuous (continuous_const.prodMk hc) (hm y hy))
  have hd (y) (hy : y ∈ K) (t : ℝ) :=
    (hf.differentiableAt (hw.mem_nhds (hm y hy t))).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℂ) y).prodMk (hasFDerivAt_const (γ t) y))
  have hD : ContinuousOn (Function.uncurry D) (K ×ˢ T) := by
    have h := (continuousDerivative hw hf).comp
      (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (show MapsTo (fun p : E × ℝ => (p.1, γ p.2)) (K ×ˢ T) W from
        fun p h => hm p.1 h.1 p.2)
    refine ((hγ.comp continuous_snd).continuousOn.smul
      (h.clm_comp (continuousOn_const (c := (ContinuousLinearMap.id ℂ E).prod
        (0 : E →L[ℂ] ℂ))))).congr ?_
    rintro ⟨y,t⟩ hyt
    exact congrArg (fun L : E →L[ℂ] ℂ => deriv γ t • L) (hd y hyt.1 t).fderiv
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hxt : x ∈ K := mem_closedBall_self hp.le
  have hDx : ContinuousOn (D x) T := hD.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hxt,ht⟩)
  simp only [circleIntegral_def_Icc]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := G) (F' := D)
    (bound := fun _ => B) (closedBall_mem_nhds x hp) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [closedBall_mem_nhds x hp] with y hy
    exact (hG y hy).aestronglyMeasurable
  · exact (hG x hxt).continuousOn.integrableOn_compact isCompact_Icc
  · exact (hDx.integrableOn_compact (μ := volume) isCompact_Icc).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * π))] with t ht
    exact fun y hy => hB (y,t) ⟨hy,ht⟩
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  · exact Eventually.of_forall fun t y hy =>
      (hd y hy t).differentiableAt.hasFDerivAt.const_smul (deriv γ t)

end ParamCircle

theorem paramCircle :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} {W : Set (E × ℂ)} {F : E × ℂ → ℂ} {c : ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere c R ⊆ W → DifferentiableOn ℂ F W →
    DifferentiableOn ℂ (fun x => ∮ z in C(c, R), F (x,z)) U ∧
    ∀ x ∈ U, HasFDerivAt (fun y => ∮ z in C(c, R), F (y,z))
      (∮ z in C(c, R), fderiv ℂ (fun y => F (y,z)) x) x := by
  intro E _ _ _ U W F c R hu hw hr hs hf
  have hd := ParamCircle.circleDerivative hu hw hr hs hf
  exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, hd⟩

theorem laurentHolomorphic :
  ∀ {n : ℕ} {U : Set (Cn n)} {W : Set (Cn n × ℂ)} {F : Cn n × ℂ → ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere 0 R ⊆ W → DifferentiableOn ℂ F W →
    ∀ k : ℤ, HolomorphicOn (fun x => (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(0, R), F (x,z) * z ^ (-k-1))) U := by
  intro n U W F R hu hw hr hs hf k
  let V := W ∩ {p : Cn n × ℂ | p.2 ≠ 0}
  have hv : IsOpen V := hw.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hsub : U ×ˢ sphere 0 R ⊆ V := by
    intro p hp
    refine ⟨hs hp, ?_⟩
    exact dist_pos.mp (hr.trans_eq (mem_sphere.mp hp.2).symm)
  have hd : DifferentiableOn ℂ (fun p => F p * p.2 ^ (-k-1)) V := by
    intro p hp
    exact ((hf.differentiableAt (hw.mem_nhds hp.1)).mul
      (differentiableAt_snd.zpow (.inl hp.2))).differentiableWithinAt
  exact (holomorphicIff hu).mpr
    ((differentiableOn_const (2 * π * I : ℂ)⁻¹).mul (paramCircle hu hv hr hsub hd).1)

theorem cauchyTransformHolomorphic :
  ∀ {n : ℕ} {U : Set (Cn n)} {W : Set (Cn n × ℂ)} {F : Cn n × ℂ → ℂ} {c : ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere c R ⊆ W → DifferentiableOn ℂ F W →
    DifferentiableOn ℂ (fun p : Cn n × ℂ => (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(c, R), F (p.1,z) / (z - p.2))) (U ×ˢ ball c R) := by
  intro n U W F c R hu hw hr hs hf
  let q := fun p : (Cn n × ℂ) × ℂ => (p.1.1, p.2)
  let V := (q ⁻¹' W) ∩ {p | p.2 ≠ p.1.2}
  have hq : Differentiable ℂ q :=
    (differentiable_fst.fst).prodMk differentiable_snd
  have hv : IsOpen V := (hw.preimage hq.continuous).inter
    (isOpen_ne_fun continuous_snd continuous_fst.snd)
  have hsub : (U ×ˢ ball c R) ×ˢ sphere c R ⊆ V := by
    intro p hp
    refine ⟨hs ⟨hp.1.1,hp.2⟩, ?_⟩
    exact ne_of_mem_of_not_mem hp.2
      (fun h => (mem_ball.mp hp.1.2).ne (mem_sphere.mp h))
  have hd : DifferentiableOn ℂ (fun p => F (q p) / (p.2 - p.1.2)) V := by
    intro p hp
    have hden : DifferentiableAt ℂ (fun a : (Cn n × ℂ) × ℂ => a.2 - a.1.2) p :=
      differentiableAt_snd.sub differentiableAt_fst.snd
    have hnum : DifferentiableAt ℂ (F ∘ q) p :=
      (hf.differentiableAt (hw.mem_nhds hp.1)).comp p (hq p)
    have hn : p.2 - p.1.2 ≠ 0 := sub_ne_zero.mpr hp.2
    simp only [div_eq_mul_inv]
    exact (hnum.mul (hden.inv hn)).differentiableWithinAt
  exact (differentiableOn_const (2 * π * I : ℂ)⁻¹).mul (paramCircle (hu.prod isOpen_ball) hv hr hsub hd).1

end FourVolumes.AN05
