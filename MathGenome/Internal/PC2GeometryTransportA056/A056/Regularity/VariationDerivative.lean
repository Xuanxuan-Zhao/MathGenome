import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VariationDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FirstVariationData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal InnerProductSpace
namespace A056.VariationDerivative
variable {N m : ℕ} {U : Set (E N)}
private abbrev Op (N : ℕ) := E N →L[ℝ] E N
private theorem detTaylor {Y : Type} [TopologicalSpace Y]
    (r : Y → ℝ) (A : Y → Op N) (hr : Continuous r) (hA : Continuous A) :
    ∃ R : Y → ℝ, Continuous R ∧ ∀ y,
      LinearMap.det (1 + r y • (A y).toLinearMap) =
        1 + LinearMap.trace ℝ (E N) (A y).toLinearMap * r y + R y * r y ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let M := fun y => LinearMap.toMatrix b b (A y).toLinearMap
  have hc : Continuous M := by
    let L : Op N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
    exact L.continuous_of_finiteDimensional.comp hA
  let B : Matrix (Fin N) (Fin N) C(Y, ℝ) :=
    Matrix.of fun i j => ⟨fun y => M y i j, by fun_prop⟩
  obtain ⟨R,hR⟩ : ∃ R : C(Y, ℝ), (1 + (⟨r,hr⟩ : C(Y, ℝ)) • B).det =
      1 + B.trace * ⟨r,hr⟩ + R * (⟨r,hr⟩ : C(Y, ℝ)) ^ 2 :=
    ⟨_, Matrix.det_one_add_smul _ _⟩
  refine ⟨R, R.continuous, fun y => ?_⟩
  let e : C(Y, ℝ) →+* ℝ := { toFun := (· y), map_zero' := rfl, map_one' := rfl,
                              map_add' := by intros; rfl, map_mul' := by intros; rfl }
  have h := congrArg e hR
  rw [e.map_det, e.map_add, e.map_add, e.map_one, e.map_mul, e.map_mul, e.map_pow] at h
  have et : e B.trace = (M y).trace := by
    simp only [Matrix.trace, map_sum]; rfl
  have em : e.mapMatrix (1 + (⟨r,hr⟩ : C(Y, ℝ)) • B) = 1 + r y • M y := by
    rw [map_add, map_one]
    rfl
  rw [em, et] at h
  rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one,
    LinearMap.trace_eq_matrix_trace ℝ b]
  exact h

open LinearMap in
private theorem swap {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (i : D →ₗ[ℝ] E N) (j : E N →ₗ[ℝ] D) :
    LinearMap.det (1 + j.comp i) = LinearMap.det (1 + i.comp j) := by
  let b := Module.finBasis ℝ D
  let c := Module.finBasis ℝ (E N)
  rw [← det_toMatrix b, ← det_toMatrix c, map_add, map_add, toMatrix_one, toMatrix_one,
      toMatrix_comp _ c, toMatrix_comp _ b, Matrix.det_one_add_mul_comm]

open ContinuousLinearMap
private def gram (t : ℝ) (B : Op N) (S : G N m) : Op N :=
  S.val * (B + adjoint B + t • (adjoint B * B))

private theorem gram_eq (t : ℝ) (B : Op N) (S : G N m) :
    planeJacobian (1 + t • B) S =
      Real.sqrt (LinearMap.det (1 + t • (gram t B S).toLinearMap)) := by
  let i := (planeSubspace S).subtypeL
  let D := B + adjoint B + t • (adjoint B * B)
  let A : Op N := 1 + t • B
  have hA : adjoint A * A = 1 + t • D := by
    simp only [A, D, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial, adjoint_one,
      add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
    abel
  have hP : i.comp (adjoint i) = S.val := by
    unfold i
    rw [Submodule.adjoint_subtypeL]
    exact (plane_projection S).symm
  have hi : (adjoint i).comp i = 1 := by
    unfold i
    rw [Submodule.adjoint_subtypeL]
    ext x
    simp
  let j := (adjoint i).comp (t • D)
  have he : (adjoint (A.comp i)).comp (A.comp i) = 1 + j.comp i := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (adjoint A)]
    change (adjoint i).comp ((adjoint A * A).comp i) = _
    rw [hA, add_comp, show (1 : Op N).comp i = i from rfl, comp_add, hi, ← comp_assoc]
  have hg : i.comp j = t • gram t B S := by
    unfold j
    rw [← comp_assoc, hP, comp_smul]
    rfl
  unfold planeJacobian columnJacobian
  rw [adjoint_toLinearMap]
  change Real.sqrt (LinearMap.det ((adjoint (A.comp i)).comp (A.comp i)).toLinearMap) = _
  rw [he]
  exact congrArg Real.sqrt ((swap i.toLinearMap j.toLinearMap).trans
    (congrArg (fun a : Op N => LinearMap.det (1 + a.toLinearMap)) hg))

private def tr (A : Op N) := LinearMap.trace ℝ (E N) A.toLinearMap

private theorem tr_cont : Continuous (tr (N := N)) :=
  ((LinearMap.trace ℝ (E N)).comp (coeLM ℝ)).continuous_of_finiteDimensional

private theorem gram_trace (B : Op N) (S : G N m) :
    tr (gram 0 B S) = tr (S.val * B) + tr (S.val * B) := by
  have ha (A : Op N) : tr (adjoint A) = tr A := by
    let b := EuclideanSpace.basisFun (Fin N) ℝ
    unfold tr
    rw [← adjoint_toLinearMap, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
      LinearMap.toMatrix_adjoint, Matrix.trace_conjTranspose, star_trivial,
      ← LinearMap.trace_eq_matrix_trace]
  have hs : adjoint S.val = S.val := S.property.1.isSelfAdjoint
  have h := ha (B * S.val)
  rw [show adjoint (B * S.val) = adjoint S.val * adjoint B from adjoint_comp _ _, hs] at h
  have h' : tr (B * S.val) = tr (S.val * B) :=
    LinearMap.trace_mul_comm ℝ B.toLinearMap S.val.toLinearMap
  simp only [gram, zero_smul, add_zero, mul_add]
  exact (map_add (LinearMap.trace ℝ (E N)) (S.val * B).toLinearMap
    (S.val * adjoint B).toLinearMap).trans (congrArg (tr (S.val * B) + ·) (h.trans h'))

private theorem slope_est {a q t : ℝ} (ht : t ≠ 0) (h : 0 ≤ 1 + a * t + q * t ^ 2) :
    (Real.sqrt (1 + a * t + q * t ^ 2) - 1) / t =
    (a + q * t) / (Real.sqrt (1 + a * t + q * t ^ 2) + 1) := by
  rw [div_eq_div_iff ht (by positivity), mul_comm, ← sq_sub_sq, Real.sq_sqrt h]
  ring

private abbrev Z (N m : ℕ) := (ℝ × Op N) × E N × G N m

theorem expansion : VariationDerivativeSpec.expansion := by
  intro N m U X K hK F hF ε hε
  have := plane_compact N m
  let d := fderiv ℝ X.val
  have hd : Continuous d := X.property.1.continuous_fderiv one_ne_zero
  let A : Z N m → Op N := fun z => gram z.1.1 (d z.2.1 + z.1.2) z.2.2
  have hc : Continuous A := by
    have hb : Continuous (fun z : Z N m => d z.2.1 + z.1.2) :=
      (hd.comp continuous_snd.fst).add continuous_fst.snd
    have ha := adjoint.continuous.comp hb
    exact (continuous_subtype_val.comp continuous_snd.snd).mul
      ((hb.add ha).add (continuous_fst.fst.smul (ha.mul hb)))
  obtain ⟨R,hR,he⟩ := detTaylor (fun z => z.1.1) A continuous_fst.fst hc
  let p : Z N m → ℝ := fun z => 1 + tr (A z) * z.1.1 + R z * z.1.1 ^ 2
  have hp : Continuous p := by
    unfold p
    have := tr_cont.comp hc
    exact (continuous_const.add (this.mul continuous_fst.fst)).add
      (hR.mul (continuous_fst.fst.pow 2))
  let g : Z N m → ℝ := fun z =>
    (tr (A z) + R z * z.1.1) / (Real.sqrt (p z) + 1) - tr (z.2.2.val * d z.2.1)
  have hg : Continuous g :=
    (((tr_cont.comp hc).add (hR.mul continuous_fst.fst)).div
      (hp.sqrt.add continuous_const) (fun z => ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (p z)) zero_lt_one))).sub
      (tr_cont.comp ((continuous_subtype_val.comp continuous_snd.snd).mul
        (hd.comp continuous_snd.fst)))
  have hu : ∀ᶠ u : ℝ × Op N in 𝓝 0, ∀ y ∈ K ×ˢ (univ : Set (G N m)),
      0 < p (u,y) ∧ |g (u,y)| < ε := by
    apply (hK.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro y _
    have hp0 : p (0,y) = 1 := by simp [p]
    have hg0 : g (0,y) = 0 := by
      simp only [g, hp0, A, Prod.fst_zero, Prod.snd_zero, add_zero, gram_trace,
        mul_zero, Real.sqrt_one]
      ring
    exact (hp.continuousAt.eventually (lt_mem_nhds (by rw [hp0]; exact zero_lt_one))).and
      (hg.abs.continuousAt.eventually (gt_mem_nhds (by change |g (0,y)| < ε; rw [hg0, abs_zero]; exact hε)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [hF δ hδ, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht hn hsmall
  intro x hx S
  let B := t⁻¹ • (fderiv ℝ (F t).val.1 x - 1)
  let z : Z N m := ((t, B - d x), x, S)
  have hz : z.1 ∈ Metric.ball (0 : ℝ × Op N) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa [Metric.mem_ball] using hsmall, ht x hx⟩
  obtain ⟨hpos, hbound⟩ := hball hz (x,S) ⟨hx,trivial⟩
  have hb : d x + (B - d x) = B := by abel
  have ha : 1 + t • B = fderiv ℝ (F t).val.1 x := by
    unfold B
    rw [smul_inv_smul₀ (show t ≠ 0 from hn), add_sub_cancel]
  have hj : planeJacobian (fderiv ℝ (F t).val.1 x) S = Real.sqrt (p z) := by
    rw [← ha, gram_eq, ← show A z = gram t B S from congrArg (fun b => gram t b S) hb]
    exact congrArg Real.sqrt (he z)
  rw [hj, show (Real.sqrt (p z) - 1) / t =
      (tr (A z) + R z * t) / (Real.sqrt (p z) + 1) from
        slope_est (a := tr (A z)) (q := R z) hn hpos.le]
  exact hbound

private theorem mass_formula (V : Varifold U m) (F : C1Diffeomorphism U U)
    (K : Set (E N)) (W : Set U) (hW : MeasurableSet W) (hw : Subtype.val ⁻¹' K ⊆ W)
    (hf : EqOn F.val.1 id (U \ K)) :
    ((V.push F).map Prod.fst).real W =
      ∫ z in Prod.fst ⁻¹' W, planeJacobian (fderiv ℝ F.val.1 z.1.val) z.2 ∂V.val := by
  obtain ⟨hc,hj⟩ := GrassmannPush.bundle_continuous (m := m) F
  have hs : MeasurableSet ((Prod.fst : GrassmannBundle U m → U) ⁻¹' W) := measurable_fst hW
  have e : bundleMap (m := m) F ⁻¹' (Prod.fst ⁻¹' W) = Prod.fst ⁻¹' W := by
    ext z
    let y := (bundleMap F z).1
    change y ∈ W ↔ z.1 ∈ W
    by_cases h : z.1.val ∈ K
    · refine iff_of_true ?_ (hw h)
      by_contra hn
      have hy : F.val.1 y = y.val := hf ⟨y.property, fun h' => hn (hw h')⟩
      have hi : y = z.1 := Subtype.ext (F.property.2.2.2.2.1.1.injOn
        y.property z.1.property hy)
      exact hn (hi.symm ▸ hw h)
    · rw [show y = z.1 from Subtype.ext (hf ⟨z.1.property,h⟩)]
  rw [Measure.real, Measure.map_apply measurable_fst hW, Varifold.push,
    Measure.map_apply hc.measurable hs, e, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (f := fun z : GrassmannBundle U m => planeJacobian (fderiv ℝ F.val.1 z.1.val) z.2) (ae_of_all _ fun z => Real.sqrt_nonneg _)
      hj.aestronglyMeasurable).symm


theorem mass_derivative : VariationDerivativeSpec.mass_derivative := by
  intro N m U V X K hK _ hx W hW hw hk F h0 hfix hf
  have := plane_compact N m
  have := V.property.2.2.2.1
  let s : Set (GrassmannBundle U m) := Prod.fst ⁻¹' W
  have hs : MeasurableSet s := measurable_fst hW
  have hc := hw.prod (isCompact_univ (X := G N m))
  have hsub : s ⊆ closure W ×ˢ (univ : Set (G N m)) :=
    fun _ h => ⟨subset_closure h,trivial⟩
  let μ := V.val.restrict s
  have : IsFiniteMeasure μ := ⟨by
    rw [show μ = V.val.restrict s from rfl, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top⟩
  let J := fun (t : ℝ) (z : GrassmannBundle U m) =>
    planeJacobian (fderiv ℝ (F t).val.1 z.1.val) z.2
  let D := fun z : GrassmannBundle U m => tangentialDiv z.2 X.val z.1.val
  have hJ (t : ℝ) : Integrable (J t) μ :=
    ((GrassmannPush.bundle_continuous (m := m) (F t)).2.continuousOn.integrableOn_compact
      hc).mono_set hsub
  have hd : Continuous D := tr_cont.comp ((continuous_subtype_val.comp continuous_snd).mul
    ((X.property.1.continuous_fderiv one_ne_zero).comp
      (continuous_subtype_val.comp continuous_fst)))
  have hD : Integrable D μ := (hd.continuousOn.integrableOn_compact hc).mono_set hsub
  have dz (z : GrassmannBundle U m) (hz : z.1.val ∉ K) : D z = 0 := by
    unfold D tangentialDiv
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hx _) hz)]
    simp
  have dV : V.firstVariation X = ∫ z, D z ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (μ := V.val) (f := D)
      (fun z hz => dz z (fun h => hz (hk h)))).symm
  have hz : ((V.push (F 0)).map Prod.fst).real W = ∫ _z, (1 : ℝ) ∂μ := by
    rw [GrassmannPush.push_id V _ h0]
    change _ = ∫ _z in s, (1 : ℝ) ∂V.val
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.map_apply measurable_fst hW]
    rfl
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (μ.real univ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [expansion (m := m) X K hK F hf δ hδ, hfix.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have he (z : GrassmannBundle U m) : ‖(J t z - 1) / t - D z‖ ≤ δ := by
    by_cases h : z.1.val ∈ K
    · rw [Real.norm_eq_abs]; exact (ht _ h z.2).le
    have eq : (F t).val.1 =ᶠ[𝓝 z.1.val] id :=
      Filter.mem_of_superset ((V.property.1.sdiff hK.isClosed).mem_nhds ⟨z.1.property,h⟩) fun _ hy => ht' hy
    have j : J t z = 1 := by
      unfold J
      rw [eq.fderiv_eq, fderiv_id, planeJacobian, GramVolumes.column_eq]
      exact LinearMap.normDet_subtype _
    simpa [j, dz z h] using hδ.le
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ he)
  rw [integral_sub (f := fun z => (J t z - 1) / t) (((hJ t).sub (integrable_const 1)).div_const t) hD,
    integral_div, integral_sub (f := J t) (g := fun _ => 1) (hJ t) (integrable_const 1)] at hb
  rw [zero_add, hz, mass_formula V _ K W hW hk ht', dV, dist_eq_norm,
    smul_eq_mul, ← div_eq_inv_mul]
  exact hb.trans_lt (by
    have h := (div_mul_cancel₀ ε (by positivity : μ.real univ + 1 ≠ 0))
    change δ * (μ.real univ + 1) = ε at h
    linarith)


private theorem small_homeo (X : VariationTest U) (hx : ContDiff ℝ ∞ X.val) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ H : E N ≃ₜ E N,
      (H : E N → E N) = (fun x => x + t • X.val x) ∧ ContDiff ℝ ∞ H.symm := by
  have hd := X.property.1.continuous_fderiv one_ne_zero
  have hcs := X.property.2.1.fderiv ℝ
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ B ∈ range (fderiv ℝ X.val),
      (1 + t • B : Op N).det ≠ 0 := by
    apply (hcs.isCompact_range hd).eventually_forall_of_forall_eventually
    intro B _
    have hc : Continuous (fun p : ℝ × Op N => (1 + p.1 • p.2 : Op N).det) :=
      continuous_det.comp (continuous_const.add (continuous_fst.smul continuous_snd))
    apply hc.continuousAt.eventually_ne
    change (1 + (0 : ℝ) • B : Op N).det ≠ 0
    have eq : (1 + (0 : ℝ) • B : Op N) = 1 := by ext x; simp
    rw [eq]
    exact (show LinearMap.det (1 : Module.End ℝ (E N)) ≠ 0 by rw [map_one]; exact one_ne_zero)
  obtain ⟨C,hC⟩ := hcs.exists_bound_of_continuous hd
  let L : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  have hl : LipschitzWith L X.val :=
    lipschitzWith_of_nnnorm_fderiv_le (X.property.1.differentiable one_ne_zero) hC
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t‖₊ * L < 1 :=
    (show Continuous (fun t : ℝ => ‖t‖₊ * L) from continuous_nnnorm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by change ‖(0 : ℝ)‖₊ * L < 1; simp))
  filter_upwards [hdet,hs] with t ht hL
  let f := fun x => x + t • X.val x
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have ha : ApproximatesLinearOn f (I : Op N) univ (‖t‖₊ * L) := by
    intro x _ y _
    change ‖x + t • X.val x - (y + t • X.val y) - (x - y)‖ ≤ _
    rw [show x + t • X.val x - (y + t • X.val y) - (x - y) =
      t • (X.val x - X.val y) by rw [smul_sub]; abel, norm_smul, NNReal.coe_mul,
      coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.norm_sub_le x y) (norm_nonneg t)
  have hi : Subsingleton (E N) ∨ ‖t‖₊ * L < ‖(I.symm : Op N)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (E N) with h|h
    · exact Or.inl h
    right
    change _ < ‖ContinuousLinearMap.id ℝ (E N)‖₊⁻¹
    rwa [nnnorm_id, inv_one]
  let H := ha.toHomeomorph f hi
  refine ⟨H, rfl, H.contDiff_symm (f₀' := fun x =>
    (1 + t • fderiv ℝ X.val x : Op N).toContinuousLinearEquivOfDetNeZero
      (ht _ (mem_range_self x))) ?_ (contDiff_id.add (hx.const_smul t))⟩
  intro x
  rw [coe_toContinuousLinearEquivOfDetNeZero]
  exact (hasFDerivAt_id x).add (((X.property.1.differentiable one_ne_zero x).hasFDerivAt).const_smul t)


theorem perturbation : VariationDerivativeSpec.perturbation := by
  classical
  intro N U hu X hx
  let P := fun (t : ℝ) (F : C1Diffeomorphism U U) =>
    F.val.1 = (fun x => x + t • X.val x) ∧
    ContDiff ℝ ∞ F.val.1 ∧ ContDiff ℝ ∞ F.val.2 ∧
    (∀ x, fderiv ℝ F.val.1 x = 1 + t • fderiv ℝ X.val x) ∧
    EqOn F.val.1 id (tsupport X.val)ᶜ
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ F, P t F := by
    filter_upwards [small_homeo X hx] with t ht
    obtain ⟨H,he,hi⟩ := ht
    have hf : ContDiff ℝ ∞ H := he.symm ▸ (contDiff_id.add (hx.const_smul t))
    have hfix : EqOn H id (tsupport X.val)ᶜ := by
      intro x h
      rw [he]
      change x + t • X.val x = x
      rw [image_eq_zero_of_notMem_tsupport h, smul_zero, add_zero]
    have fix (x : E N) (h : x ∉ U) : H x = x := hfix (fun hx => h (X.property.2.2 hx))
    have hm : MapsTo H U U := by
      intro x h
      by_contra hn
      exact hn ((H.injective (fix (H x) hn)).symm ▸ h)
    have hn : MapsTo H.symm U U := by
      intro x h
      by_contra hh
      exact hh ((show x = H.symm x from (H.apply_symm_apply x).symm.trans
        (fix (H.symm x) hh)) ▸ h)
    refine ⟨⟨(H,H.symm), hu, hu, hm, hn, ⟨fun _ _ => H.symm_apply_apply _,
      fun _ _ => H.apply_symm_apply _⟩, (hf.of_le (by simp : 1 ≤ ∞)).contDiffOn,
      (hi.of_le (by simp : 1 ≤ ∞)).contDiffOn⟩, he, hf, hi, ?_, hfix⟩
    intro x
    change fderiv ℝ H x = _
    rw [he]
    exact ((hasFDerivAt_id x).add
      ((X.property.1.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
  obtain ⟨I,_⟩ := h.self_of_nhds
  refine ⟨fun t => if ht : ∃ F, P t F then ht.choose else I, ?_⟩
  filter_upwards [h] with t ht
  rw [dite_eq_left ht]
  exact ht.choose_spec

end A056.VariationDerivative

