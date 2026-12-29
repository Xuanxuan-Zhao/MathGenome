import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.GroupProbability
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarVolume
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory Set JointExpansions.AN19 AN06.Groups.Haar Filter
open scoped Matrix Matrix.Norms.Frobenius ENNReal ContDiff Topology
namespace JointExpansions.AN16.RotationMeasure
set_option maxHeartbeats 800000
variable {k : ℕ}

private def symmPart : M k →L[ℝ] Sym k :=
  (((2 : ℝ)⁻¹ • (LinearMap.id + (starLinearEquiv ℝ (A := M k)).toLinearMap)).codRestrict
    (selfAdjoint.submodule ℝ (M k)) (by
      intro A
      change star ((2 : ℝ)⁻¹ • (A + star A)) = _
      simp [add_comm])).toContinuousLinearMap

private lemma gram_eq : @gram k = fun A => symmPart (star A * A) := by
  funext A
  apply Subtype.ext
  change star A * A = (2 : ℝ)⁻¹ • (star A * A + star (star A * A))
  rw [star_mul, star_star, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma smooth : ContDiff ℝ ∞ (@gram k) := by
  rw [gram_eq]
  exact symmPart.contDiff.comp ((starLinearEquiv ℝ (A := M k)).toLinearMap.toContinuousLinearMap.contDiff.mul contDiff_id)

private lemma level (A : M k) :
    A ∈ Matrix.orthogonalGroup (Fin k) ℝ ↔ gram A = gram (1 : M k) := by
  rw [Matrix.mem_unitaryGroup_iff', Subtype.ext_iff]
  simp [gram]

private lemma rightInv (Q : O k) (S : Sym k) :
    fderiv ℝ gram Q.val ((2:ℝ)⁻¹ • (Q.val * S.val)) = S := by
  let L := (starLinearEquiv ℝ (A := M k)).toLinearMap.toContinuousLinearMap
  have h := (symmPart (k := k)).hasFDerivAt.comp Q.val
    ((L.hasFDerivAt (x := Q.val)).mul' (hasFDerivAt_id _))
  erw [gram_eq, show (fun A : M k => symmPart (star A * A)) = symmPart ∘ ((⇑L) * (id : M k → M k)) from rfl,
    h.fderiv]
  let B := (2:ℝ)⁻¹ • (Q.val * S.val)
  change symmPart (star Q.val * B + star B * Q.val) = S
  have hQ : star Q.val * Q.val = 1 := Q.property.1
  have hS : star S.val = S.val := S.property
  have he : star Q.val * B + star B * Q.val = S.val := by
    simp only [B, star_smul, star_trivial, star_mul, hS, mul_smul_comm,
      smul_mul_assoc, ← mul_assoc, hQ, one_mul]
    rw [mul_assoc, hQ, mul_one, ← smul_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  apply Subtype.ext
  change (2:ℝ)⁻¹ • (S.val + star S.val) = S.val
  rw [hS, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private lemma onto (Q : O k) : (fderiv ℝ gram Q.val).range = ⊤ :=
  LinearMap.range_eq_top.mpr fun S => ⟨_, rightInv Q S⟩

theorem regular : Expected.regular := by
  intro k _
  refine ⟨smooth, level, fun Q => ⟨rightInv Q, ?_⟩⟩
  have h := smooth.hasStrictFDerivAt (x := Q.val) (by simp)
  exact ⟨h.implicitToOpenPartialHomeomorph _ _ (onto Q),
    h.mem_implicitToOpenPartialHomeomorph_source (onto Q), fun _ => rfl⟩

private lemma frob (A : M k) :
    ‖A‖ = (star A * A).trace ^ (1 / 2 : ℝ) := by
  rw [Matrix.frobenius_norm_def, Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, sq]

private lemma leftNorm (Q : O k) (A : M k) : ‖Q.val * A‖ = ‖A‖ := by
  rw [frob, frob, star_mul, mul_assoc, ← mul_assoc (star Q.val), Q.property.1, one_mul]

private lemma translations (Q : O k) :
    Isometry (fun P => Q * P) ∧ Isometry (fun P => P * Q) := by
  constructor
  · apply Isometry.of_dist_eq
    intro A B
    change dist (Q.val * A.val) (Q.val * B.val) = dist A.val B.val
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, leftNorm]
  · apply Isometry.of_dist_eq
    intro A B
    change dist (A.val * Q.val) (B.val * Q.val) = dist A.val B.val
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, ← norm_star, star_mul,
      show star Q.val = (Q⁻¹).val from rfl, leftNorm, norm_star]

instance compact (k : ℕ) : CompactSpace (O k) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : M k) ‖(1 : M k)‖).of_isClosed_subset isClosed_unitary
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_eq (by simpa using leftNorm (⟨A,hA⟩ : O k) 1)


theorem orbit : Expected.orbit := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ a ha hmul htrans μ hμ hinv x
  have hc (y : X) : Continuous (fun g => a g y) :=
    ha.comp (continuous_id.prodMk continuous_const)
  have hr := (groupProbability G).2.2.2.2.2.1
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (hc x).measurable]
  have he (y : X) : (∫⁻ g, f (a g y) ∂compactHaar G) =
      ∫⁻ g, f (a g x) ∂compactHaar G := by
    obtain ⟨b,rfl⟩ := htrans x y
    simp_rw [← hmul]
    exact (hr b).lintegral_comp (hf.comp (hc x).measurable)
  have hi (g : G) : (∫⁻ y, f (a g y) ∂μ) = ∫⁻ y, f y ∂μ :=
    (hinv g).lintegral_comp hf
  have hs := lintegral_lintegral_swap (μ := compactHaar G) (ν := μ)
    (f := fun g y => f (a g y)) (hf.comp ha.measurable).aemeasurable
  simp_rw [he,hi] at hs
  simpa using hs.symm

open Module

private theorem localMass {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [bV : BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {s : Set V} (x : s) {f : V → W} {D : V →L[ℝ] W}
    (h : HasStrictFDerivAt f D x.val) (hd : D.range = ⊤)
    (hs : ∀ y, y ∈ s ↔ f y = f x.val) :
    let μ : Measure s := Measure.hausdorffMeasure (↑(finrank ℝ V - finrank ℝ W : ℕ))
    μ.FiniteAtFilter (𝓝 x) ∧ 0 < μ univ := by
  let := FiniteDimensional.complete ℝ V
  let := FiniteDimensional.complete ℝ W
  have rank := D.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ D.range + finrank ℝ D.ker = finrank ℝ V at rank
  rw [hd, finrank_top] at rank
  dsimp only
  rw [← rank, Nat.add_sub_cancel_left]
  let d : ℝ := finrank ℝ D.ker
  have d0 : 0 ≤ d := by unfold d; positivity
  let e := h.implicitToOpenPartialHomeomorph f D hd
  let p := fun v => (e v).2
  let g := h.implicitFunction f D hd (f x.val)
  have hx : x.val ∈ e.source := h.mem_implicitToOpenPartialHomeomorph_source hd
  have h0 : e x.val = (f x.val,0) := h.implicitToOpenPartialHomeomorph_self hd
  have him (t : Set s) : Measure.hausdorffMeasure d (Subtype.val '' t) =
      Measure.hausdorffMeasure d t := isometry_subtype_coe.hausdorffMeasure_image (.inl d0) _
  constructor
  · obtain ⟨K,u,hu,hg⟩ := (h.to_implicitFunction hd).exists_lipschitzOnWith
    obtain ⟨r,hr,hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
    let B := Metric.closedBall (0 : D.ker) r
    have hp : ContinuousAt p x.val := (e.continuousAt hx).snd
    have hb : B ∈ 𝓝 (p x.val) := by
      change B ∈ 𝓝 (e x.val).2
      rw [h0]
      exact Metric.closedBall_mem_nhds _ hr
    refine ⟨Subtype.val ⁻¹' (e.source ∩ p ⁻¹' B),
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (inter_mem (e.open_source.mem_nhds hx) (hp.preimage_mem_nhds hb)), ?_⟩
    rw [← him]
    have hsub : Subtype.val '' (Subtype.val ⁻¹' (e.source ∩ p ⁻¹' B) : Set s) ⊆ g '' B := by
      rintro _ ⟨y,hy,rfl⟩
      refine ⟨p y.val,hy.2,?_⟩
      change e.symm (f x.val,(e y.val).2) = y.val
      rw [← (hs _).mp y.property]
      exact e.left_inv hy.1
    apply lt_of_le_of_lt (measure_mono hsub)
    apply lt_of_le_of_lt ((hg.mono hru).hausdorffMeasure_image_le d0)
    unfold d
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (isCompact_closedBall _ _).measure_lt_top
  · let L := Classical.choose D.ker_closedComplemented_of_finiteDimensional_range
    have htr : Isometry (fun v : V => v - x.val) := Isometry.of_dist_eq (by intros; simp [dist_eq_norm])
    have hp : LipschitzWith (‖L‖₊ * 1) p := L.lipschitzWith.comp htr.lipschitzWith
    have ht : (fun y : D.ker => (f x.val,y)) ⁻¹' e.target ∈ 𝓝 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (h.mem_implicitToOpenPartialHomeomorph_target hd))
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
    have hi : Metric.ball (0 : D.ker) r ⊆ p '' (Subtype.val '' (univ : Set s)) := by
      intro y hy
      have he : e (g y) = (f x.val,y) := e.right_inv (hsub hy)
      have hgy : g y ∈ s := (hs _).mpr (congrArg Prod.fst he)
      exact ⟨g y, ⟨⟨g y,hgy⟩,mem_univ _,rfl⟩,congrArg Prod.snd he⟩
    have hpos := lt_of_lt_of_le (Metric.measure_ball_pos (Measure.hausdorffMeasure d) _ hr)
      ((measure_mono hi).trans (hp.hausdorffMeasure_image_le d0 _))
    rw [him] at hpos
    by_contra! hzero
    rw [le_zero_iff.mp hzero, mul_zero] at hpos
    exact lt_irrefl _ hpos

private lemma mass (Q : O k) :
    (induced k).FiniteAtFilter (𝓝 Q) ∧ 0 < induced k univ := by
  refine localMass (bV := inferInstanceAs (BorelSpace (M k))) (s := (Matrix.orthogonalGroup (Fin k) ℝ : Set (M k))) Q
    (smooth.hasStrictFDerivAt (by simp)) (onto Q) ?_
  intro y
  rw [(level Q.val).mp Q.property]
  exact level y

private lemma preserve {X : Type} [MetricSpace X] [MeasurableSpace X] [bX : BorelSpace X]
    {a : X → X} (ha : Isometry a) (hs : Function.Surjective a) (d : ℝ) :
    MeasurePreserving a (Measure.hausdorffMeasure d) (Measure.hausdorffMeasure d) := by
  refine ⟨ha.continuous.measurable, ?_⟩
  ext s h
  rw [Measure.map_apply ha.continuous.measurable h, ha.hausdorffMeasure_preimage (.inr hs),
      hs.range_eq, inter_univ]

theorem haar : Expected.haar := by
  intro k _
  let : IsLocallyFiniteMeasure (induced k) := ⟨fun Q => (mass Q).1⟩
  have hpos := (mass (1 : O k)).2
  have : NeZero (induced k) := ⟨fun h => by simp [h] at hpos⟩
  have : IsProbabilityMeasure (normalized (induced k)) := isProbabilityMeasureSMul
  have hleft : (normalized (induced k)).IsMulLeftInvariant := by
    constructor
    intro Q
    have hp : MeasurePreserving (fun P => Q * P) (induced k) (induced k) :=
      preserve (bX := inferInstanceAs (BorelSpace (O k))) (translations Q).1 (fun P => ⟨Q⁻¹ * P, by simp⟩) (dim k)
    exact (hp.smul_measure _).map_eq
  obtain ⟨hprob,_,_,hu,hl,hr,hi⟩ := groupProbability (O k)
  have eq := hu (normalized (induced k)) (by infer_instance) hleft inferInstance
  refine ⟨inferInstance,hpos,measure_lt_top _ _,translations,eq,?_,?_,?_⟩
  · exact inferInstance
  · rw [eq]
    exact fun Q => ⟨hl Q,hr Q⟩
  · rw [eq]
    exact hi


lemma matmul (A B : M k) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ _ _

def rotation (Q : O k) : E k ≃ₗᵢ[ℝ] E k :=
  LinearIsometry.toLinearIsometryEquiv
    (⟨Q.val.toEuclideanLin, by
      intro x
      have h : (Q.val.toEuclideanLin.adjoint) (Q.val.toEuclideanLin x) = x := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
          ← matmul, show Q.valᴴ * Q.val = 1 from Q.property.1,
          Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
        rfl
      have he := LinearMap.adjoint_inner_right Q.val.toEuclideanLin x (Q.val.toEuclideanLin x)
      rw [h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm⟩ :
        E k →ₗᵢ[ℝ] E k) rfl

def act (Q : O k) (x : Direction k) : Direction k := ⟨rotation Q x.val, by simp⟩

lemma contAct : Continuous (Function.uncurry (@act k)) := by
  let L : M k ≃ₗ[ℝ] (E k →L[ℝ] E k) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hc := L.toLinearMap.continuous_of_finiteDimensional
  apply continuous_induced_rng.mpr
  exact (hc.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

lemma transitive (x y : Direction k) : ∃ Q : O k, act Q x = y := by
  let A := (Submodule.span ℝ {x.val - y.val}).orthogonal.reflection
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let Q : O k := ⟨_, A.toMatrix_mem_unitaryGroup b b⟩
  refine ⟨Q, Subtype.ext ?_⟩
  change Q.val.toEuclideanLin x.val = y.val
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change Matrix.toLin b.toBasis b.toBasis (LinearMap.toMatrix b.toBasis b.toBasis
    A.toLinearEquiv.toLinearMap) x.val = y.val
  rw [Matrix.toLin_toMatrix]
  exact Submodule.reflection_sub (by simp)

lemma act_mul (Q P : O k) (x : Direction k) : act (Q * P) x = act Q (act P x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (matmul Q.val P.val) x.val

lemma normalized_invariant [NeZero k] (A : E k ≃ₗᵢ[ℝ] E k) :
    MeasurePreserving (fun w : Direction k => (⟨A w.val, by simp⟩ : Direction k))
      (normalized (surfaceMeasure k)) (normalized (surfaceMeasure k)) :=
  (PolarVolume.invariant k A).smul_measure _

theorem sphere : Expected.sphere := by
  intro k _
  obtain ⟨hf,_,hp⟩ := PolarVolume.sphere k
  have : NeZero (surfaceMeasure k) := ⟨Measure.measure_univ_pos.mp hp⟩
  have hpr : IsProbabilityMeasure (normalized (surfaceMeasure k)) := isProbabilityMeasureSMul
  refine ⟨hpr, ?_⟩
  intro μ hμ hi
  have hu := orbit (O k) (Direction k) act contAct act_mul transitive
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  exact (hu μ hμ (fun Q => hi (rotation Q)) x).symm.trans
    (hu _ hpr (fun Q => normalized_invariant (rotation Q)) x)

/-- The orbit law of a fixed direction under Frobenius probability. -/
theorem sphereOrbit [NeZero k] (x : Direction k) :
    (normalized (induced k)).map (fun Q => act Q x) = normalized (surfaceMeasure k) := by
  obtain ⟨_, _, _, _, he, _⟩ := haar k
  rw [he]
  exact orbit (O k) (Direction k) act contAct act_mul transitive _
    (sphere k).1 (fun Q => normalized_invariant (rotation Q)) x

end JointExpansions.AN16.RotationMeasure
