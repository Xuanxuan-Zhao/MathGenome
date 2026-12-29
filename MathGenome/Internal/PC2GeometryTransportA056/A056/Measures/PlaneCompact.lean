import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData

noncomputable section
open scoped InnerProductSpace
namespace A056
variable {n m : ℕ}

theorem plane_trace_iff (P : E n →L[ℝ] E n) :
    (IsStarProjection P ∧ Module.finrank ℝ P.range = m) ↔
    star P = P ∧ P * P = P ∧ LinearMap.trace ℝ (E n) P.toLinearMap = (m : ℝ) := by
  have tr (h : P * P = P) :
      LinearMap.trace ℝ (E n) P.toLinearMap = (Module.finrank ℝ P.range : ℝ) := by
    have hi : IsIdempotentElem P.toLinearMap := congrArg ContinuousLinearMap.toLinearMap h
    exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  constructor
  · rintro ⟨⟨hi, hs⟩, hd⟩
    exact ⟨hs, hi, (tr hi).trans (congrArg Nat.cast hd)⟩
  · rintro ⟨hs, hi, ht⟩
    exact ⟨⟨hi, hs⟩, Nat.cast_injective (R := ℝ) ((tr hi).symm.trans ht)⟩

theorem plane_closed_bounded (n m : ℕ) :
    let S := {P : E n →L[ℝ] E n | IsStarProjection P ∧ Module.finrank ℝ P.range = m}
    IsClosed S ∧ Bornology.IsBounded S := by
  constructor
  · simp only [plane_trace_iff, Set.ofPred_and]
    have ht : Continuous (fun P : E n →L[ℝ] E n => LinearMap.trace ℝ (E n) P.toLinearMap) :=
      ((LinearMap.trace ℝ (E n)).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact (isClosed_eq (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E n)).continuous continuous_id).inter
      ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_eq ht continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
    intro P hP
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp : P = (planeSubspace (⟨P,hP⟩ : G n m)).starProjection :=
      plane_projection ⟨P,hP⟩
    rw [hp]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _

theorem plane_compact (n m : ℕ) : CompactSpace (G n m) :=
  isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.mpr
    (plane_closed_bounded n m))

theorem plane_eval (n m : ℕ) :
    Continuous (fun p : G n m × E n => p.1.val p.2) :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem plane_complement (n m : ℕ) :
    ∃ c : G n m → G n (n - m), Continuous c ∧ ∀ V, (c V).val = perpProj V := by
  have h (V : G n m) : IsStarProjection (perpProj V) ∧
      Module.finrank ℝ (perpProj V).range = n - m := by
    rw [plane_perp_projection, Submodule.range_starProjection]
    refine ⟨isStarProjection_starProjection, ?_⟩
    have hd := (planeSubspace V).finrank_add_finrank_orthogonal
    have hv : Module.finrank ℝ (planeSubspace V) = m := V.property.2
    rw [hv, finrank_euclideanSpace_fin] at hd
    omega
  exact ⟨fun V => ⟨_, h V⟩, (continuous_const.sub continuous_subtype_val).subtype_mk h,
    fun _ => rfl⟩

theorem plane_frame (V : G n m) :
    Nonempty (OrthonormalBasis (Fin m) ℝ (planeSubspace V)) :=
  ⟨(stdOrthonormalBasis ℝ (planeSubspace V)).reindex (finCongr V.property.2)⟩
theorem plane_action (n m : ℕ) :
  ∃ a : (E n ≃ₗᵢ[ℝ] E n) → G n m → G n m,
    (∀ R V, planeSubspace (a R V) =
      (planeSubspace V).map R.toLinearEquiv.toLinearMap) ∧
    ∀ {T : Type} [TopologicalSpace T] (R : T → E n ≃ₗᵢ[ℝ] E n) (V : T → G n m),
      Continuous (fun t => (R t).toContinuousLinearEquiv.toContinuousLinearMap) →
      Continuous V → Continuous (fun t => a (R t) (V t)) := by

  have hex (R : E n ≃ₗᵢ[ℝ] E n) (V : G n m) :
      ∃ W : G n m, planeSubspace W =
        (planeSubspace V).map R.toLinearEquiv.toLinearMap :=
    plane_exists _ ((R.toLinearEquiv.finrank_map_eq _).trans V.property.2)
  choose a ha using hex
  refine ⟨a, ha, ?_⟩
  intro T inst R V hR hV
  apply continuous_induced_rng.mpr
  let F := fun t => (R t).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : Continuous F := hR
  have hA : Continuous (fun t => ContinuousLinearMap.adjoint (F t)) :=
    ContinuousLinearMap.adjoint.continuous.comp hF
  apply (hF.clm_comp ((continuous_subtype_val.comp hV).clm_comp hA)).congr
  intro t
  change (F t).comp ((V t).val.comp (ContinuousLinearMap.adjoint (F t))) =
    (a (R t) (V t)).val
  have had : ContinuousLinearMap.adjoint (F t) =
      ((R t).symm : E n →L[ℝ] E n) := (R t).adjoint_eq_symm
  rw [had, plane_projection (a _ _), ha, plane_projection (V t)]
  exact ContinuousLinearMap.ext fun x =>
    (Submodule.starProjection_map_apply (R t) (planeSubspace (V t)) x).symm

theorem plane_transitive (V W : G n m) :
    ∃ R : E n ≃ₗᵢ[ℝ] E n,
      (planeSubspace V).map R.toLinearEquiv.toLinearMap = planeSubspace W := by
  obtain ⟨v⟩ := plane_frame V
  obtain ⟨w⟩ := plane_frame W
  let e := v.repr.trans w.repr.symm
  let L := (planeSubspace W).subtypeₗᵢ.comp e.toLinearIsometry
  let R := L.extend.toLinearIsometryEquiv rfl
  have h (x : planeSubspace V) : R x = (e x : E n) := L.extend_apply x
  refine ⟨R, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change R x ∈ planeSubspace W
    exact (h ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x, x.property, (h x).trans (congrArg Subtype.val hx)⟩

end A056
