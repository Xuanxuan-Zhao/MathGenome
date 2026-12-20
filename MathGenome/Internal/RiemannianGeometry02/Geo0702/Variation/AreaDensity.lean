import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaDensity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section
open scoped Classical Topology
open Filter

namespace Geo0702.Variation.AreaDensity

open Specs.Geo0702.Variation.AreaDensity
open P202.Geometry

private theorem hasDerivAt_matrix_mul {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} {D E : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : ∀ j k, HasDerivAt (fun t => A t j k) (D j k) s)
    (hB : ∀ j k, HasDerivAt (fun t => B t j k) (E j k) s) (j k : Fin n) :
    HasDerivAt (fun t => (A t * B t) j k) ((D * B s + A s * E) j k) s := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun l _ => (hA j l).mul (hB l k))

private theorem hasDerivAt_matrix_trace {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hA : ∀ j k, HasDerivAt (fun t => A t j k) (D j k) s) :
    HasDerivAt (fun t => (A t).trace) D.trace s := by
  exact HasDerivAt.fun_sum (fun j _ => hA j j)

private theorem inverse_derivative_at_identity {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (h0 : A 0 = 1)
    (hA : ∀ j k, HasDerivAt (fun t => A t j k) (matrixDerivative A 0 j k) 0)
    (hne : ∀ᶠ t in 𝓝 (0 : ℝ), (A t).det ≠ 0) (j k : Fin n) :
    HasDerivAt (fun t => (A t)⁻¹ j k) ((-matrixDerivative A 0) j k) 0 := by
  have hdet0 : (A 0).det ≠ 0 := by simp [h0]
  have hdet := VolumeFirstVariation.hasDerivAt_det A _ 0 hA
  have hinv (j k : Fin n) : DifferentiableAt ℝ (fun t => (A t)⁻¹ j k) 0 := by
    have hrow : ∀ l m, DifferentiableAt ℝ
        (fun t => ((A t).updateRow k (Pi.single j 1)) l m) 0 := by
      intro l m
      by_cases hl : l = k
      · simp [Matrix.updateRow_apply, hl]
      · simp only [Matrix.updateRow_apply, hl, ite_false]
        exact (hA l m).differentiableAt
    have hadj := VolumeFirstVariation.hasDerivAt_det
      (fun t => (A t).updateRow k (Pi.single j 1)) _ 0
      (fun l m => (hrow l m).hasDerivAt)
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul, Matrix.adjugate_apply]
    exact (hdet.differentiableAt.inv hdet0).mul hadj.differentiableAt
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (A t)⁻¹
  have hB0 : B 0 = 1 := by simp [B, h0]
  have hprod := hasDerivAt_matrix_mul (A := A) (B := B) (E := matrixDerivative B 0)
    hA (fun j k => (hinv j k).hasDerivAt) j k
  have hconst : HasDerivAt (fun t => (A t * B t) j k) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) j k)).congr_of_eventuallyEq
    filter_upwards [hne] with t ht
    rw [show A t * B t = 1 from Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
  have hz := hprod.unique hconst
  rw [h0, hB0, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply] at hz
  apply (hinv j k).hasDerivAt.congr_deriv
  change matrixDerivative B 0 j k = -matrixDerivative A 0 j k
  linarith

theorem empty_determinant : EmptyDeterminant :=
  fun _ => Matrix.det_isEmpty

theorem sqrt_det_second : SqrtDetSecond := by
  intro n A h0 hA
  let D := matrixDerivative A
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (A t)⁻¹
  let r : ℝ → ℝ := fun t => Real.sqrt (A t).det
  have hA_near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j k, HasDerivAt (fun s => A s j k) (D t j k) t := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    filter_upwards [(hA j k).eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have hA0 := hA_near.self_of_nhds
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (A t).det := by
    have h := VolumeFirstVariation.hasDerivAt_det A (D 0) 0 hA0
    exact continuousAt_const.eventually_lt h.continuousAt
      (by simp [h0])
  have hr : HasDerivAt r ((D 0).trace / 2) 0 := by
    convert VolumeFirstVariation.sqrt_det_derivative A (D 0) 0 hA0 hpos.self_of_nhds using 1
    simp [h0]
    ring
  have hr' : deriv r =ᶠ[𝓝 (0 : ℝ)] fun t => (1 / 2 : ℝ) * r t * (B t * D t).trace := by
    filter_upwards [hA_near, hpos] with t ht hp
    exact (VolumeFirstVariation.sqrt_det_derivative A (D t) t ht hp).deriv
  have hD (j k : Fin n) : HasDerivAt (fun t => D t j k) (matrixDerivative D 0 j k) 0 :=
    (((hA j k).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hB := inverse_derivative_at_identity A h0 hA0 (hpos.mono (fun _ => ne_of_gt))
  have ht := hasDerivAt_matrix_trace (hasDerivAt_matrix_mul (A := B) (B := D)
    (D := -D 0) (E := matrixDerivative D 0) hB hD)
  have htr := (hasDerivAt_matrix_trace hD).deriv
  have hB0 : B 0 = 1 := by simp [B, h0]
  have hr0 : r 0 = 1 := by simp [r, h0]
  apply HasDerivAt.congr_of_eventuallyEq _ hr'
  convert (hr.const_mul (1 / 2 : ℝ)).mul ht using 1
  rw [hB0, hr0, Matrix.one_mul, Matrix.one_mul, neg_mul, Matrix.trace_add,
    Matrix.trace_neg, htr]
  ring

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.MetricVolumeData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open P202.RicciData (IsOrthonormalBasis)
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
  Specs.Geo0702.Variation.AreaJet

universe u

theorem relativeAreaDensity_smooth : RelativeAreaDensitySmooth.{u} := by
  intro n a b M N _ _ S T F V g h s hs p
  obtain ⟨c, hc, O, hO, hpO, hOc, W, r, hW, hpW, hr, heq⟩ :=
    VolumeFirstVariation.variation_densityRatio_local_extension
      V.variation h (sliceMetric V h) (AreaData.sliceMetrics_induced V h) g s hs p
  exact ⟨c, hc, O, hO, hpO, hOc, W, r, hW, hpW, hr, heq⟩

private theorem density_eval_basis {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (g : RiemannianMetric S) (p : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) :
    _root_.SmoothManifolds.MetricVolumeResults.densityEvaluationEquiv e (P202.VolumeData.density g p) =
      Real.sqrt (Matrix.of (fun j k => pairing g p (e j) (e k))).det := by
  change determinantNorm (P202.VolumeData.libraryMetric g) p (exteriorPower.ιMulti ℝ n e) = _
  unfold determinantNorm determinantMetric
  simp only [LinearMap.BilinForm.exteriorPower, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  exact Matrix.det_transpose _

theorem relativeAreaDensity_eq_sqrt_det : RelativeAreaDensityGram.{u} := by
  intro n a b M N _ _ S T F V g h p e he s
  have hg : Matrix.of (fun j k => pairing g p (e j) (e k)) = 1 := by
    ext j k
    simpa only [Matrix.of_apply, Matrix.one_apply] using he j k
  have eq := congrArg (_root_.SmoothManifolds.MetricVolumeResults.densityEvaluationEquiv e)
    (VolumeFirstVariation.densityRatio_smul g (P202.VolumeData.density (sliceMetric V h s)) p)
  simpa only [map_smul, smul_eq_mul, density_eval_basis, hg, Matrix.det_one, Real.sqrt_one, mul_one,
    relativeAreaDensity, gramEntry] using eq

private theorem gram_derivative_entries {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S) (hv : HasNormalVelocity V ν f)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (j k : Fin n) :
    matrixDerivative (fun s => Matrix.of (fun j k => gramEntry V h p e j k s)) 0 j k =
      -2 * f.val.val p * pairing g p (shapeOperator ν p (e j)) (e k) :=
  (AreaJet.gram_first V ν f hv p e j k).deriv

theorem minimal_gram_trace : MinimalGramTrace.{u} := by
  intro n a b M N _ _ S T F i g h G V ν f hv hm p e he
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  have he' (j k : Fin n) : pairing g p (e j) (e k) =
      @ite ℝ (k = j) (Classical.propDecidable _) 1 0 := by
    by_cases hkj : k = j
    · subst k
      simpa using he j j
    · have hjk : j ≠ k := Ne.symm hkj
      simpa [hkj, hjk] using he j k
  have htrace : ∑ j, G.secondFundamental p (e j) (e j) = 0 :=
    (VolumeFirstVariation.vectorMetricTrace_eq_orthonormal_sum g p (G.secondFundamental p)
      e he').symm.trans (hm p)
  simp only [Matrix.trace, Matrix.diag, gram_derivative_entries V ν f hv, ← Finset.mul_sum]
  have ht : ∑ j, pairing g p (shapeOperator ν p (e j)) (e j) = 0 := by
    simp only [shapeOperator, G.shape_pairing, ← LinearMap.sum_apply, ← map_sum, htrace,
      map_zero, LinearMap.zero_apply]
  rw [ht, mul_zero]

private theorem gram_derivative_square {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S) (hv : HasNormalVelocity V ν f)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (he : IsOrthonormalBasis g p e) :
    let D := matrixDerivative (fun s => Matrix.of (fun j k => gramEntry V h p e j k s)) 0
    (D * D).trace = 4 * (f.val.val p)^2 * shapeNormSq ν p := by
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  let A := shapeOperator ν p
  have hsym (j k : Fin n) : pairing g p (A (e k)) (e j) = pairing g p (A (e j)) (e k) := by
    simp only [A, shapeOperator, G.shape_pairing, G.secondFundamental_symmetric p (e k) (e j)]
  have hn (j : Fin n) :
      pairing g p (A (e j)) (A (e j)) = ∑ k, pairing g p (A (e j)) (e k)^2 := by
    calc
      pairing g p (A (e j)) (A (e j)) =
          pairing g p (∑ k, e.repr (A (e j)) k • e k) (A (e j)) :=
        congrArg (fun v => pairing g p v (A (e j))) (e.sum_repr (A (e j))).symm
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [RicciScalarBianchi.orthonormal_repr g p e he, ← pow_two]
        exact congrArg (fun x : ℝ => x ^ 2) (g.symmetric p (e k) (A (e j)))
  dsimp only
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gram_derivative_entries V ν f hv]
  have hs : shapeNormSq ν p = ∑ j, pairing g p (A (e j)) (A (e j)) :=
    RicciScalarBianchi.metricTrace_orthonormal g p e he ((pairing g p).compl₁₂ A A)
  rw [hs]
  change (∑ j, ∑ k, (-2 * f.val.val p * pairing g p (A (e j)) (e k)) *
    (-2 * f.val.val p * pairing g p (A (e k)) (e j))) =
      4 * (f.val.val p)^2 * ∑ j, pairing g p (A (e j)) (A (e j))
  simp only [hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hsym j k]
  ring

theorem relativeAreaDensity_second : RelativeAreaDensitySecond.{u} := by
  intro n a b M N _ _ S T F i g h G V ν f hv hm C hC
  letI := (ambientBundle i).space.topology
  let W : Section (ambientBundle i).space.bundle :=
    ⟨acceleration G V, AreaJet.acceleration_smooth G V⟩
  obtain ⟨Y, hY, hdiv⟩ := AreaJet.derivativeTrace_split G C hC W
  refine ⟨Y, hY, ?_⟩
  intro p
  obtain ⟨e, he⟩ := RicciScalarBianchi.exists_orthonormal_basis g p
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    Matrix.of (fun j k => gramEntry V h p e j k s)
  have h0 : A 0 = 1 := by
    ext j k
    simpa only [A, Matrix.of_apply, Matrix.one_apply] using (AreaJet.gram_initial G V p e he j k)
  have hA (j k : Fin n) : ContDiffAt ℝ (2 : ℕ∞) (fun t => A t j k) 0 :=
    (AreaJet.gramEntry_contDiffAt V h p e j k).of_le (by simp)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j k, HasDerivAt (fun s => A s j k)
      (matrixDerivative A t j k) t := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    filter_upwards [(hA j k).eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have ht : (fun t => (matrixDerivative A t).trace / 2) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun s => (∑ j, gramEntry V h p e j j s) / 2) := by
    filter_upwards [hnear] with t ht
    exact ((hasDerivAt_matrix_trace ht).div_const 2).deriv.symm
  have hj := (AreaJet.gram_second_trace V ν f hv p e he).congr_of_eventuallyEq ht
  have hj' : HasDerivAt (fun t => (matrixDerivative A t).trace)
      (2 * (pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) +
          (f.val.val p)^2 * shapeNormSq ν p - (f.val.val p)^2 * normalRicci ν p +
          derivativeTrace G (acceleration G V) p e)) 0 := by
    convert hj.const_mul 2 using 1
    funext t
    ring
  have hW : derivativeTrace G (acceleration G V) p e = divergence C Y p := by
    simpa only [W, hm p, Submodule.coe_zero, map_zero, LinearMap.zero_apply, sub_zero]
      using hdiv p e he
  have hr := sqrt_det_second A h0 hA
  simp_rw [relativeAreaDensity_eq_sqrt_det V g h p e he]
  convert hr using 1
  rw [hj'.deriv, minimal_gram_trace V ν f hv hm p e he,
    gram_derivative_square V ν f hv p e he, hW]
  unfold indexIntegrand
  ring

end Geo0702.Variation.AreaDensity
