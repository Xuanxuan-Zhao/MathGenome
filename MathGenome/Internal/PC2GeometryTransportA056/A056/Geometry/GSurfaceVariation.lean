import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSteiner
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ}
local notation "S" => Metric.sphere (0 : V) 1
open private supportCont mvCont from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMixedMeasure

theorem mixedAreaMeasure_test (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P : Fin m → ConvexBody V) (L : ConvexBody V) :
    (∫ x : S, bodySupport L x.val ∂(mixedAreaMeasure P : Measure S)) =
      ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons L P) :=
  ((mixedAreaMeasure_iff hd hm P _).mp rfl L).symm

theorem mixedAreaMeasure_symmetric : GSurfaceVariationSpec.mixedAreaMeasure_symmetric.{u} := by
  intro V _ _ _ _ _ m hd hm P e
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  let d : Equiv.Perm (Fin (m+1)) :=
    { toFun := Fin.cons 0 (Fin.succ ∘ e)
      invFun := Fin.cons 0 (Fin.succ ∘ e.symm)
      left_inv := by intro i; cases i using Fin.cases <;> simp
      right_inv := by intro i; cases i using Fin.cases <;> simp }
  have h : Fin.cons L (P ∘ e) = Fin.cons L P ∘ d := by
    funext i
    cases i using Fin.cases <;> simp [d]
  rw [mixedAreaMeasure_test hd hm, h, mixedVolume_symmetric hd]

theorem mixedAreaMeasure_add : GSurfaceVariationSpec.mixedAreaMeasure_add.{u} := by
  intro V _ _ _ _ _ m hd hm P i A B
  symm
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  rw [FiniteMeasure.toMeasure_add, integral_add_measure, mixedAreaMeasure_test hd hm,
    mixedAreaMeasure_test hd hm, Fin.cons_update, Fin.cons_update, Fin.cons_update, mixedVolume_add hd, mul_add]
  all_goals exact ((continuous_bodySupport L).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixedAreaMeasure_smul : GSurfaceVariationSpec.mixedAreaMeasure_smul.{u} := by
  intro V _ _ _ _ _ m hd hm P i c
  symm
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  have h := mixedVolume_smul hd (Fin.cons L P) i.succ (c : ℝ) c.property
  rw [Fin.cons_succ] at h
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, mixedAreaMeasure_test hd hm,
    Fin.cons_update, h, mul_left_comm]
  rfl

theorem mixedAreaMeasure_translate : GSurfaceVariationSpec.mixedAreaMeasure_translate.{u} := by
  intro V _ _ _ _ _ m hd hm P Q b h
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  rw [mixedAreaMeasure_test hd hm, mixedVolume_translate hd (Fin.cons L P) (Fin.cons L Q)
    (Fin.cons 0 b)]
  intro i
  cases i using Fin.cases <;> simp [h]

theorem mixedAreaMeasure_orthogonal (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P Q : Fin m → ConvexBody V) (e : V ≃ₗᵢ[ℝ] V)
    (h : ∀ i, (Q i : Set V) = e '' (P i : Set V)) :
    (mixedAreaMeasure Q : Measure S) =
      Measure.map (fun x : S => (⟨e x.val, by simp⟩ : S))
        (mixedAreaMeasure P : Measure S) := by
  let g (x : S) : S := ⟨e x.val, by simp⟩
  have cg : Continuous g := (e.continuous.comp continuous_subtype_val).subtype_mk _
  let μ : FiniteMeasure S := ⟨Measure.map g (mixedAreaMeasure P : Measure S), by infer_instance⟩
  suffices μ = mixedAreaMeasure Q from congrArg (fun ν : FiniteMeasure S => (ν : Measure S)) this.symm
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  let R : ConvexBody V := ⟨e.symm '' (L : Set V), L.convex.linear_image e.symm.toLinearEquiv.toLinearMap,
    L.isCompact.image e.symm.continuous, L.nonempty.image _⟩
  have he : (L : Set V) = e '' (R : Set V) := by
    change (L : Set V) = e '' (e.symm '' (L : Set V))
    simp [Set.image_image]
  have hv := mixedVolume_rigidMotion hd e 0 (Fin.cons R P) (Fin.cons L Q) (by
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, add_zero]
    · exact he
    · apply h)
  rw [hv, ← mixedAreaMeasure_test hd hm]
  unfold μ
  change _ = ∫ x : S, bodySupport L x.val ∂(Measure.map g (mixedAreaMeasure P : Measure S))
  rw [integral_map (f := fun x : S => bodySupport L x.val) cg.measurable.aemeasurable
    ((continuous_bodySupport L).comp continuous_subtype_val).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  change bodySupport R x.val = bodySupport L (e x.val)
  unfold bodySupport
  rw [he, Set.image_image]
  simp

theorem mixedAreaMeasure_centroid (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (P : Fin m → ConvexBody V) :
    (∫ x : S, x.val ∂(mixedAreaMeasure P : Measure S)) = 0 := by
  let μ := (mixedAreaMeasure P : Measure S)
  have h (a : V) : ⟪a, ∫ x : S, x.val ∂μ⟫ = 0 := by
    let A : ConvexBody V := ⟨{a}, convex_singleton _, isCompact_singleton, Set.singleton_nonempty _⟩
    have ha : (A : Set V) = {a} := rfl
    have hz : ((0 : ConvexBody V) : Set V) = {0} := rfl
    have he := mixedVolume_translate hd (Fin.cons (0 : ConvexBody V) P) (Fin.cons A P)
      (Fin.cons a (fun _ => 0)) (by
        intro i
        cases i using Fin.cases <;> simp [ha, hz, -ConvexBody.coe_zero])
    have eq := mixedAreaMeasure_test hd hm P A
    rw [he, ← mixedAreaMeasure_test hd hm] at eq
    have hi : Integrable (fun x : S => x.val) μ :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (innerSL ℝ a) (∫ x : S, x.val ∂μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    simpa [bodySupport, ha, hz, -ConvexBody.coe_zero, μ] using eq
  exact inner_self_eq_zero.mp (h _)

private lemma oneSlot (hd : Module.finrank ℝ V = m + 1) (K L : ConvexBody V)
    (i : Fin (m+1)) :
    mixedVolume (Function.update (fun _ : Fin (m+1) => K) i L) =
    mixedVolume (Fin.cons L (fun _ : Fin m => K)) := by
  rw [← mixedVolume_symmetric hd (Function.update (fun _ : Fin (m+1) => K) i L)
    (Equiv.swap 0 i)]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    have h : Equiv.swap 0 i j.succ ≠ i := by
      intro he
      exact Fin.succ_ne_zero j ((Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left _ _).symm))
    simp [h]

private lemma kappaOneReal : (κ 1).toReal = 2 := by
  let e := (stdOrthonormalBasis ℝ ℝ).repr
  have h := (volume_coordinates (V := ℝ)).measure_preimage
    (s := Metric.closedBall 0 1) Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have he : e ⁻¹' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext x
    simp [Metric.mem_closedBall]
  rw [he, Real.volume_closedBall] at h
  change ENNReal.ofReal (2 * 1) = κ (Module.finrank ℝ ℝ) at h
  rw [Module.finrank_self] at h
  rw [← h, ENNReal.toReal_ofReal (by norm_num), mul_one]

theorem surface_mass (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m) (K : ConvexBody V) :
    (mixedAreaMeasure (fun _ : Fin m => K) : Measure S).real Set.univ =
    2 * intrinsicVolume m K := by
  have ht := mixedAreaMeasure_test hd hm (fun _ => K) (unitBody V)
  have hu (x : S) : bodySupport (unitBody V) x.val = 1 := support_unitBody _ (by simp)
  simp_rw [hu] at ht
  rw [integral_const, smul_eq_mul, mul_one] at ht
  have hc := intrinsicVolume_coeff hd (Nat.le_succ m) K
  rw [Nat.add_sub_cancel_left, kappaOneReal, Nat.choose_succ_self_right] at hc
  rw [ht, hc, ← oneSlot hd K (unitBody V) (Fin.last m)]
  congr 2
  funext i
  by_cases h : i = Fin.last m
  · simp [h]
  · have hi : i.val < m := by have := Fin.val_last m; omega
    simp [h,hi]

-- Each newly varying argument contributes the same mixed volume at t = 0.
private lemma variationSlots (hd : Module.finrank ℝ V = m + 1) (K L : ConvexBody V)
    (s : Finset (Fin (m+1))) :
    Tendsto (fun t : ℝ =>
      (mixedVolume (fun j => if j ∈ s then K + t • L else K) -
        mixedVolume (fun _ : Fin (m+1) => K)) / t)
      (𝓝[>] 0) (𝓝 ((s.card : ℝ) * mixedVolume (Fin.cons L (fun _ : Fin m => K)))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Y (t : ℝ) (j : Fin (m+1)) := if j ∈ s then K + (t.toNNReal : ℝ) • L else K
    let Z (t : ℝ) := Function.update (Y t) i L
    have cz : Continuous Z := by
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · simp [Z, hj, continuous_const]
      by_cases hs : j ∈ s
      · simp only [Z, Function.update_of_ne hj, Y, ite_eq_left hs]
        exact continuous_body_add.comp (continuous_const.prodMk (continuous_body_smul.comp
          (continuous_real_toNNReal.prodMk continuous_const)))
      · simp [Z, hj, Y, hs, continuous_const]
    have hz : Z 0 = Function.update (fun _ : Fin (m+1) => K) i L := by
      have h0 : (0 : ℝ) • L = 0 := zero_smul ℝ≥0 L
      simp [Z, Y, h0]
    have ht := ((continuous_mixedVolume hd).comp cz).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
    rw [ContinuousWithinAt, Function.comp_apply, hz, oneSlot hd] at ht
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    apply (ih.add ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have eq : (fun j => if j ∈ insert i s then K + t • L else K) =
        Function.update (Y t) i (K + t • L) := by
      funext j
      by_cases h : j = i <;> simp [h, Y, max_eq_left ht.le]
    have eq' : (fun j => if j ∈ s then K + t • L else K) = Y t := by
      simp [Y, max_eq_left ht.le]
    have hs := mixedVolume_smul hd (Z t) i t ht.le
    unfold Z at hs
    rw [Function.update_self, Function.update_idem] at hs
    have hk : Function.update (Y t) i K = Y t := by
      exact Function.update_eq_self_iff.mpr (by simp [Y,hi])
    simp only [Function.comp_apply, eq, eq', mixedVolume_add hd, hk, hs, Z]
    field_simp
    ring

theorem surface_firstVariation (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K L : ConvexBody V) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((K + t • L : ConvexBody V) : Set V))
      (∫ x : S, bodySupport L x.val ∂(mixedAreaMeasure (fun _ : Fin m => K) : Measure S))
      (Set.Ici 0) 0 := by
  have h0 : (0 : ℝ) • L = 0 := zero_smul ℝ≥0 L
  rw [mixedAreaMeasure_test hd hm, hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  simp only [funext (slope_def_field _ (0 : ℝ)), h0, add_zero, sub_zero]
  simpa only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
    mixedVolume_diagonal hd] using variationSlots hd K L Finset.univ

theorem surface_poly (hd : Module.finrank ℝ V = m + 1) (hm : 1 ≤ m)
    (K : ConvexBody V) (hp : IsPolytope (K : Set V)) (hi : (interior (K : Set V)).Nonempty) :
    (mixedAreaMeasure (fun _ : Fin m => K) : Measure S) =
      ∑ᶠ w : facetNormals K, ENNReal.ofReal (volume.real (translatedFace K w w.property.1)) •
        Measure.dirac (⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩ : S) := by
  classical
  let P := fun _ : Fin m => K
  let W := facetNormals K
  let : Fintype W := (C04_04.minkowski K K hp hp hi).1.fintype
  let a (w : W) := volume.real (translatedFace K w w.property.1)
  let u (w : W) : S := ⟨w.val, by simpa [Metric.mem_sphere] using w.property.1⟩
  let D (w : W) := ENNReal.ofReal (a w) • Measure.dirac (u w)
  have (w : W) : IsFiniteMeasure (D w) := ⟨by simp [D, Measure.smul_apply]⟩
  let ν : FiniteMeasure S := ⟨∑ w : W, D w, by infer_instance⟩
  rw [finsum_eq_sum_of_fintype]
  suffices ν = mixedAreaMeasure P from congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) this.symm
  apply (mixedAreaMeasure_iff hd hm _ _).mpr
  intro L
  let F (Q : ConvexBody V) := ∑ w : W, bodySupport Q w * a w
  have hf : Continuous F := continuous_finsetSum _ fun w _ =>
    (supportCont w.val w.property.1).mul continuous_const
  have hpoly (Q : ConvexBody V) (hq : IsPolytope (Q : Set V)) :
      ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons Q P) = F Q := by
    have d := (C04_04.minkowski K Q hp hq hi).2
    rw [finsum_eq_sum_of_fintype] at d
    have e := surface_firstVariation hd hm K Q
    rw [mixedAreaMeasure_test hd hm] at e
    exact (e.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (d.derivWithin (uniqueDiffWithinAt_Ici 0))
  obtain ⟨Q,hq,tq⟩ := exists_inscribed_polytopes L
  have eq := tendsto_nhds_unique_of_eventuallyEq
    (((mvCont hd).tendsto (L,P)).comp (tq.prodMk_nhds (tendsto_const_nhds (x := P))))
    ((hf.tendsto L).comp tq) (Eventually.of_forall fun k => hpoly (Q k) (hq k).1)
  refine eq.trans ?_
  change F L = ∫ x : S, bodySupport L x.val ∂(∑ w : W, D w)
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have ha : 0 ≤ a w := measureReal_nonneg
    unfold D
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha, smul_eq_mul, mul_comm]
  · intro w _
    exact ((continuous_bodySupport L).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end A056.Geometry
