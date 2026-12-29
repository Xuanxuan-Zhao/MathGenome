import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_01
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.LinearVolterra

noncomputable section
open Set Filter D13Unified.Ch06.LinearVolterra
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.C03_01
open FirstVariation
universe u v
variable {P : Type u} {E : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

variable (M : P →L[ℝ] E →L[ℝ] E)

private lemma product_continuous :
    Continuous (fun q : C(Icc a b, P) × C(Icc a b, E) => product M q.1 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [product, ContinuousMap.coe_mk]
  fun_prop

variable [CompleteSpace E]

private lemma solve (A : C(Icc a b, P)) (B : C(Icc a b, E)) (s : Icc a b) (ξ : E) :
    ∃! Y, Solves M A B s ξ Y := by
  let p := projIcc a b (s.property.1.trans s.property.2)
  have hp (t : Icc a b) : p t = t := projIcc_of_mem _ t.property
  let C := fun t => M (A (p t))
  let F := fun t => B (p t)
  have hC : ContinuousOn C (Icc a b) :=
    (M.continuous.comp (A.continuous.comp continuous_projIcc)).continuousOn
  have hF : ContinuousOn F (Icc a b) := (B.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨y, hy, hu⟩ := existence a b s C F ξ s.property hC hF
  have dy := (differential_equivalence a b s C F ξ y s.property hC hF).mp hy
  let Y : C(Icc a b, E) := ⟨_, hy.1.domRestrict⟩
  refine ⟨Y, ⟨dy.2.1, y, fun _ => rfl, ?_⟩, ?_⟩
  · intro t
    simpa only [C, F, hp] using! dy.2.2 t t.property
  · rintro Z ⟨hz, z, ez, dz⟩
    have hd : IsDifferentialSolution a b s C F ξ z := by
      refine ⟨?_, (ez s).trans hz, ?_⟩
      · apply continuousOn_iff_continuous_domRestrict.mpr
        exact Z.continuous.congr (fun t => (ez t).symm)
      · intro t ht
        let x : Icc a b := ⟨t, ht⟩
        change HasDerivWithinAt z (M (A (p x)) (z x) + B (p x)) _ _
        rw [hp, ez]
        exact dz x
    have eq := hu z ((differential_equivalence a b s C F ξ z s.property hC hF).mpr hd)
    exact ContinuousMap.ext (fun t => (ez t).symm.trans (eq t.property))

private lemma growth (hM : ‖M‖ ≤ 1) (A : C(Icc a b, P)) (B : C(Icc a b, E))
    (s : Icc a b) (ξ : E) (Y : C(Icc a b, E)) (hY : Solves M A B s ξ Y) :
    ‖Y‖ ≤ Real.exp ((b-a) * ‖A‖) * (‖ξ‖ + (b-a) * ‖B‖) := by
  obtain ⟨hi, y, ey, dy⟩ := hY
  let p := projIcc a b (s.property.1.trans s.property.2)
  have hp (t : Icc a b) : p t = t := projIcc_of_mem _ t.property
  let C := fun t => M (A (p t))
  let F := fun t => B (p t)
  have hC : ContinuousOn C (Icc a b) :=
    (M.continuous.comp (A.continuous.comp continuous_projIcc)).continuousOn
  have hF : ContinuousOn F (Icc a b) := (B.continuous.comp continuous_projIcc).continuousOn
  have hd : IsDifferentialSolution a b s C F ξ y := by
    refine ⟨?_, (ey s).trans hi, ?_⟩
    · apply continuousOn_iff_continuous_domRestrict.mpr
      exact Y.continuous.congr (fun t => (ey t).symm)
    · intro t ht
      let x : Icc a b := ⟨t, ht⟩
      change HasDerivWithinAt y (M (A (p x)) (y x) + B (p x)) _ _
      rw [hp, ey]
      exact dy x
  have bc (t : ℝ) (_ : t ∈ Icc a b) : ‖C t‖ ≤ ‖A‖ :=
    (M.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM).trans
      (A.norm_coe_le_norm (p t)))
  have hab := sub_nonneg.mpr (s.property.1.trans s.property.2)
  apply (Y.norm_le (by positivity)).mpr
  intro t
  rw [← ey t]
  have h := growth_bound a b s C F ξ y ‖A‖ ‖B‖ s.property hC hF (norm_nonneg _)
    (norm_nonneg _) bc (fun r _ => B.norm_coe_le_norm (p r))
    ((differential_equivalence a b s C F ξ y s.property hC hF).mpr hd) t t.property
  have hl := time_length_le s.property t.property
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (norm_nonneg A))) (norm_nonneg ξ))
    (mul_le_mul_of_nonneg_left (E_le (norm_nonneg A) (abs_nonneg _) hl) (norm_nonneg B))).trans ?_)
  rw [mul_comm (b-a) ‖A‖]
  exact le_of_eq (by ring)

private theorem general (hM : ‖M‖ ≤ 1) : Result M := by
  intro a b A B s ξ
  refine ⟨solve M A B s ξ, ?_⟩
  intro Y hY
  have estimate (D : C(Icc a b, P)) (F : C(Icc a b, E)) (r : Icc a b) (η : E)
      (Z : C(Icc a b, E)) (hZ : Solves M D F r η Z) :
      ‖Z - Y‖ ≤ Real.exp ((b-a) * ‖D‖) *
        (‖η - Y r‖ + (b-a) * ‖product M (D-A) Y + (F-B)‖) := by
    apply growth M hM D (product M (D-A) Y + (F-B)) r
    obtain ⟨hi, z, ez, dz⟩ := hZ
    obtain ⟨_, y, ey, dy⟩ := hY
    refine ⟨by simp [hi], z - y, fun t => by simp [ez, ey], ?_⟩
    intro t
    have eq : (product M D (Z-Y) + (product M (D-A) Y + (F-B))) t =
        (product M D Z + F) t - (product M A Y + B) t := by
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, product,
        ContinuousMap.coe_mk, map_sub, sub_apply]
      abel
    rw [eq]
    exact (dz t).sub (dy t)
  refine ⟨estimate, ?_⟩
  intro D F Z r η hZ hD hF hr hη
  have hp := product_continuous (a := a) (b := b) M
  have hG : Tendsto (fun i => product M (D i - A) Y + (F i - B)) atTop (𝓝 0) := by
    have h := (hp.continuousAt.tendsto.comp
      ((hD.sub (tendsto_const_nhds (x := A))).prodMk_nhds
        (tendsto_const_nhds (x := Y)))).add (hF.sub (tendsto_const_nhds (x := B)))
    have zero : product M (0 : C(Icc a b, P)) Y = 0 := by
      ext t
      simp [product]
    simpa only [Function.comp_def, sub_self, zero, add_zero] using h
  have ht : Tendsto Z atTop (𝓝 Y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => estimate _ _ _ _ _ (hZ i)) ?_
    have h := ((tendsto_const_nhds (x := b-a)).mul hD.norm).rexp.mul
      ((hη.sub (Y.continuous.continuousAt.tendsto.comp hr)).norm.add
        ((tendsto_const_nhds (x := b-a)).mul hG.norm))
    simpa only [Function.comp_def, hY.1, sub_self, norm_zero, mul_zero, add_zero] using h
  exact ⟨ht, (hp.continuousAt.tendsto.comp (hD.prodMk_nhds ht)).add hF⟩

theorem matrices : FirstVariation.matrices := by
  intro n m
  apply general
  exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem operators : FirstVariation.operators.{u,v} := by
  intro U V _ _ _ _ _ _
  let _ : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact general _ (ContinuousLinearMap.norm_compL_le ℝ U V V)

end FourVolumes.EQ02.C03_01
