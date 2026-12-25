import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_01_Distance
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_02_Linear

namespace JointGeometry.GEO03

open Submodule

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private theorem affine_reflection_and_glide (o : P) (f : P → P) (U : Submodule ℝ V)
    (hf : ∀ x, f x = U.reflection (x -ᵥ o) +ᵥ f o) :
    ∃ (a : P) (b : V), b ∈ U ∧
      (∀ x, f x = b +ᵥ EuclideanGeometry.reflection (AffineSubspace.mk' a U) x) ∧
      (b ≠ 0 → ∀ x, f x ≠ x) := by
  let d : V := f o -ᵥ o
  let b : V := U.starProjection d
  let w : V := (1 / 2 : ℝ) • (d - b)
  let a : P := w +ᵥ o
  have hb : b ∈ U := U.starProjection_apply_mem d
  have hw : w ∈ Uᗮ := Uᗮ.smul_mem _ (U.sub_starProjection_mem_orthogonal d)
  have hd : b + (w + w) = d := by
    have h : w + w = d - b := by
      rw [← two_smul ℝ w]
      simp [w, smul_smul]
    rw [h]
    abel
  have href (x : P) : EuclideanGeometry.reflection (AffineSubspace.mk' a U) x =
      (U.reflection (x -ᵥ a)) +ᵥ a := by
    rw [EuclideanGeometry.reflection_apply_of_mem _ _ (AffineSubspace.self_mem_mk' a U),
      AffineSubspace.direction_mk']
  have hformula (x : P) :
      f x = b +ᵥ EuclideanGeometry.reflection (AffineSubspace.mk' a U) x := by
    rw [href, show x -ᵥ a = (x -ᵥ o : V) - w from by rw [vsub_vadd_eq_vsub_sub], map_sub,
      U.reflection_mem_subspace_orthogonalComplement_eq_neg hw, sub_neg_eq_add]
    change f x = b +ᵥ ((U.reflection (x -ᵥ o) + w) +ᵥ (w +ᵥ o))
    apply (Equiv.vaddConst o).symm.injective
    change f x -ᵥ o = (b +ᵥ ((U.reflection (x -ᵥ o) + w) +ᵥ (w +ᵥ o))) -ᵥ o
    rw [hf x, vadd_vsub_assoc, vadd_vsub_assoc, vadd_vsub_assoc, vadd_vsub]
    change U.reflection (x -ᵥ o) + d = b + (U.reflection (x -ᵥ o) + w + w)
    rw [← hd]
    abel
  refine ⟨a, b, hb, hformula, fun hne x hx => hne ?_⟩
  have h := congrArg (fun y : P => (y -ᵥ a : V)) ((hformula x).symm.trans hx)
  rw [href, vadd_vsub_assoc, vadd_vsub, U.reflection_apply, two_nsmul] at h
  have hp := congrArg (fun y : V => U.starProjection y) h
  rw [map_add, map_sub, map_add, U.starProjection_eq_self_iff.mpr hb,
    U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem (x -ᵥ a)),
    add_sub_cancel_right] at hp
  exact add_right_cancel (hp.trans (zero_add _).symm)

variable [Fact (Module.finrank ℝ V = 2)]

private theorem rotation_center (orientation : Orientation ℝ V (Fin 2)) (o : P)
    (f : P → P) (θ : Real.Angle) (hθ : θ ≠ 0)
    (hf : ∀ x, f x = orientation.rotation θ (x -ᵥ o) +ᵥ f o) :
    ∃ c : P, (∀ x, f x = orientation.rotation θ (x -ᵥ c) +ᵥ c) ∧
      (∀ x, f x = x ↔ x = c) := by
  let R := orientation.rotation θ
  let A : V →ₗ[ℝ] V := LinearMap.id - R.toLinearMap
  have hA (v : V) : A v = v - R v := rfl
  have hinj : Function.Injective A := by
    intro v w hvw
    have hzero : A (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    rw [hA, sub_eq_zero] at hzero
    exact sub_eq_zero.mp ((orientation.eq_rotation_self_iff (v - w) θ).mp hzero
      |>.resolve_right hθ)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (f o -ᵥ o)
  let c : P := v +ᵥ o
  have hfixed (x : P) : f x = x ↔ A (x -ᵥ o) = f o -ᵥ o := by
    rw [hA, sub_eq_iff_eq_add, add_comm (f o -ᵥ o : V)]
    rw [← vadd_vsub_assoc, ← hf x]
    exact ⟨fun h => congrArg (fun y : P => (y -ᵥ o : V)) h.symm,
      fun h => (Equiv.vaddConst o).symm.injective h.symm⟩
  have hc : f c = c := (hfixed c).mpr (by simpa [c] using hv)
  refine ⟨c, fun x => ?_, fun x => ?_⟩
  · calc
      f x = R (x -ᵥ o) +ᵥ f o := hf x
      _ = R (x -ᵥ c) +ᵥ f c := by
        rw [hf c, ← vsub_sub_vsub_cancel_right x c o, map_sub, ← add_vadd, sub_add_cancel]
      _ = R (x -ᵥ c) +ᵥ c := congrArg (fun y : P => R (x -ᵥ c) +ᵥ y) hc
  · rw [hfixed, ← hv, ← show c -ᵥ o = v from vadd_vsub v o]
    exact ⟨fun h => (Equiv.vaddConst o).symm.injective (hinj h),
      fun h => congrArg (fun y : P => A (y -ᵥ o)) h⟩

/-- Every Euclidean plane isometry is an identity, translation, rotation, reflection
or glide reflection, with its orientation determined by its linear part. -/
theorem planeIsometryClassification : Specs.GEO03.PlaneIsometryClassification := by
  intro V P _ _ _ _ _ _ orientation o f hf
  have hdim : Module.finrank ℝ V = 2 := Fact.out
  obtain ⟨R, hR⟩ := (distanceScaling_iff (by decide : 0 < 2) hdim hdim f 1 one_pos o).mp
    (fun x y => by simpa only [one_mul] using hf.dist_eq x y)
  simp only [one_smul] at hR
  refine ⟨R, hR, ?_⟩
  obtain ⟨normals, hn, hne, hprod⟩ := linearReflectionGeneration R
  rw [hdim] at hn
  have hdet := det_linearReflectionDecomposition R normals hne hprod
  have hcases : normals.length = 0 ∨ normals.length = 1 ∨ normals.length = 2 := by omega
  by_cases hlen : normals.length = 1
  · right
    refine ⟨by simpa [hlen] using hdet, ?_⟩
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hn0 : n ≠ 0 := hne n (by simp)
    let U := (ℝ ∙ n)ᗮ
    have hU : Module.finrank ℝ U = 1 := by
      have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hn0, hdim] at h
      change 1 + Module.finrank ℝ U = 2 at h
      omega
    have hRU : R = U.reflection := by simpa [U] using hprod
    obtain ⟨a, b, hb, hformula, hfree⟩ :=
      affine_reflection_and_glide o f U (by simpa only [hRU] using hR)
    refine ⟨a, U, hU, ?_⟩
    by_cases hb0 : b = 0
    · have href (x : P) : f x = EuclideanGeometry.reflection (AffineSubspace.mk' a U) x :=
        by simpa [hb0] using hformula x
      exact Or.inl ⟨href, fun x => by rw [href x, EuclideanGeometry.reflection_eq_self_iff]⟩
    · exact Or.inr ⟨b, hb, hb0, hformula, hfree hb0⟩
  · left
    have hd : LinearMap.det R.toLinearMap = 1 := by
      rcases hcases with h | h | h
      · simpa [h] using hdet
      · exact (hlen h).elim
      · norm_num [h] at hdet ⊢
        exact hdet
    refine ⟨hd, ?_⟩
    obtain ⟨θ, hθ⟩ := orientation.exists_linearIsometryEquiv_eq_of_det_pos
      (show 0 < LinearMap.det R.toLinearMap by rw [hd]; exact one_pos)
    rw [hθ] at hR
    by_cases hzero : θ = 0
    · let b : V := f o -ᵥ o
      have htranslation (x : P) : f x = b +ᵥ x := by
        apply (Equiv.vaddConst o).symm.injective
        change f x -ᵥ o = (b +ᵥ x) -ᵥ o
        rw [hR x, hzero, orientation.rotation_zero, vadd_vsub_assoc, vadd_vsub_assoc]
        change (x -ᵥ o : V) + b = b + (x -ᵥ o : V)
        exact add_comm _ _
      by_cases hb : b = 0
      · exact Or.inl (fun x => by simpa [hb] using htranslation x)
      · exact Or.inr (Or.inl ⟨b, hb, htranslation⟩)
    · obtain ⟨c, hc, hfixed⟩ := rotation_center orientation o f θ hzero hR
      exact Or.inr (Or.inr ⟨c, θ, hzero, hc, hfixed⟩)

end JointGeometry.GEO03
