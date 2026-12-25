import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_01_Distance
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_02_Linear

/-! Affine hyperplane reflection generation and determinant parity. -/

open AffineSubspace EuclideanGeometry Submodule

namespace JointGeometry.GEO03

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- A reflection in an affine hyperplane with a nonzero normal. -/
abbrev IsAffineHyperplaneReflection (r : P ≃ᵃⁱ[ℝ] P) : Prop :=
  Specs.GEO03.IsAffineHyperplaneReflection r

/-- The nonzero-normal representation covers precisely the affine hyperplanes. -/
theorem isAffineHyperplaneReflection_iff_codimOne :
    Specs.GEO03.IsAffineHyperplaneReflectionIffCodimOne := by
  intro V P _ _ _ _ _ r
  constructor
  · rintro ⟨s, hs, v, hv, hdir, hr⟩
    have horth : s.directionᗮ = ℝ ∙ v := by
      rw [hdir, Submodule.orthogonal_orthogonal]
    have hdim := s.direction.finrank_add_finrank_orthogonal
    rw [horth, finrank_span_singleton hv] at hdim
    exact ⟨s, hs, hdim, hr⟩
  · rintro ⟨s, hs, hdim, hr⟩
    have horth : Module.finrank ℝ s.directionᗮ = 1 :=
      Submodule.finrank_add_finrank_orthogonal' hdim
    obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp horth
    have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
    have hspan' : ℝ ∙ (v : V) = s.directionᗮ := by
      refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr v.property) ?_
      intro x hx
      obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    exact ⟨s, hs, v, hv', by rw [hspan', Submodule.orthogonal_orthogonal], hr⟩

/-- Move the origin of a linear isometry to the affine point `p`. -/
private noncomputable def affineAt (p : P) : (V ≃ₗᵢ[ℝ] V) →* (P ≃ᵃⁱ[ℝ] P) where
  toFun R := ((AffineIsometryEquiv.vaddConst ℝ p).symm.trans
    R.toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ p)
  map_one' := by
    ext x
    change ((x -ᵥ p : V) +ᵥ p) = x
    exact vsub_vadd x p
  map_mul' R S := by
    ext x
    change R (S (x -ᵥ p)) +ᵥ p = R ((S (x -ᵥ p) +ᵥ p) -ᵥ p) +ᵥ p
    rw [vadd_vsub]

private theorem affineAt_reflection (p : P) (v : V) (hv : v ≠ 0) :
    IsAffineHyperplaneReflection (affineAt p (ℝ ∙ v)ᗮ.reflection) := by
  let s : AffineSubspace ℝ P := AffineSubspace.mk' p (ℝ ∙ v)ᗮ
  have hp : p ∈ s := self_mem_mk' _ _
  have hs : s.direction = (ℝ ∙ v)ᗮ := direction_mk' _ _
  let : Nonempty s := ⟨⟨p, hp⟩⟩
  refine ⟨s, inferInstance, v, hv, hs, ?_⟩
  ext x
  rw [EuclideanGeometry.reflection_apply_of_mem s x hp]
  change (ℝ ∙ v)ᗮ.reflection (x -ᵥ p) +ᵥ p = s.direction.reflection (x -ᵥ p) +ᵥ p
  simp_rw [hs]

/-- At a fixed point the linear decomposition lifts with the same number of factors. -/
theorem affineReflectionGenerationOfFixedPoint :
    Specs.GEO03.AffineReflectionGenerationOfFixedPoint := by
  intro V P _ _ _ _ _ f hf
  obtain ⟨p, hp⟩ := hf
  obtain ⟨normals, hlen, hne, hprod⟩ := linearReflectionGeneration f.linearIsometryEquiv
  let factors := normals.map (fun v => affineAt p (ℝ ∙ v)ᗮ.reflection)
  refine ⟨factors, by simpa [factors] using hlen, ?_, ?_⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact affineAt_reflection p v (hne v hv)
  · calc
      f = affineAt p f.linearIsometryEquiv := by
        ext x
        change f x = f.linearIsometryEquiv (x -ᵥ p) +ᵥ p
        rw [AffineIsometryEquiv.map_vsub, hp, vsub_vadd]
      _ = factors.prod := by
        rw [hprod, map_list_prod, List.map_map]
        rfl

/-- One bisector reflection reduces the case without a fixed point to the fixed-point case. -/
theorem affineReflectionGeneration :
    Specs.GEO03.AffineReflectionGeneration := by
  intro V P _ _ _ _ _ f
  by_cases hf : ∃ p, f p = p
  · obtain ⟨rs, hlen, hrs, hprod⟩ := affineReflectionGenerationOfFixedPoint f hf
    exact ⟨rs, hlen.trans (Nat.le_succ _), hrs, hprod⟩
  · let p : P := Classical.arbitrary P
    have hp : f p ≠ p := fun h => hf ⟨p, h⟩
    let s := perpBisector p (f p)
    let r := EuclideanGeometry.reflection s
    have hr : IsAffineHyperplaneReflection r :=
      ⟨s, inferInstance, f p -ᵥ p, vsub_ne_zero.mpr hp, direction_perpBisector _ _, rfl⟩
    have hp' : (r * f) p = p := reflection_perpBisector_right (f p) p
    obtain ⟨rs, hlen, hrs, hprod⟩ := affineReflectionGenerationOfFixedPoint (r * f) ⟨p, hp'⟩
    refine ⟨r :: rs, Nat.succ_le_succ hlen, List.forall_mem_cons.mpr ⟨hr, hrs⟩, ?_⟩
    rw [List.prod_cons, ← hprod]
    ext x
    exact (reflection_reflection s (f x)).symm

/-- A distance-preserving self-map of a finite-dimensional Euclidean affine space
is an affine isometric equivalence. -/
theorem isometryHasAffineEquiv : Specs.GEO03.IsometryHasAffineEquiv := by
  intro V P _ _ _ _ _ f hf
  let p : P := Classical.arbitrary P
  by_cases hdim : 0 < Module.finrank ℝ V
  · have hd (x y : P) : dist (f x) (f y) = (1 : ℝ) * dist x y := by
      simpa only [one_mul] using hf.dist_eq x y
    obtain ⟨R, hR⟩ := (distanceScaling_iff hdim rfl rfl f 1 one_pos p).mp hd
    refine ⟨AffineIsometryEquiv.mk' f R p (fun x => ?_), fun _ => rfl⟩
    simpa only [one_smul] using hR x
  · have hzero : Module.finrank ℝ V = 0 := Nat.eq_zero_of_not_pos hdim
    let : Subsingleton V := (Module.finrank_zero_iff (R := ℝ)).mp hzero
    refine ⟨1, fun x => ?_⟩
    exact (Equiv.vaddConst p).symm.injective (Subsingleton.elim _ _)

private theorem det_affineHyperplaneReflection (r : P ≃ᵃⁱ[ℝ] P)
    (hr : IsAffineHyperplaneReflection r) : LinearMap.det r.linearIsometryEquiv.toLinearMap = -1 := by
  obtain ⟨s, hs, v, hv, hdir, hr⟩ := hr
  let : Nonempty s := hs
  have hlinear : r.linearIsometryEquiv = s.direction.reflection := by
    rw [hr]
    ext x
    rfl
  rw [hlinear]
  simp_rw [hdir]
  exact det_linearHyperplaneReflection v hv

/-- In every decomposition, the determinant is `(-1)` to the number of factors. -/
theorem det_affineReflectionDecomposition :
    Specs.GEO03.DetAffineReflectionDecomposition := by
  intro V P _ _ _ _ _ f rs hrs hprod
  subst f
  induction rs with
  | nil =>
    change LinearMap.det (1 : V →ₗ[ℝ] V) = (-1 : ℝ) ^ 0
    simp
  | cons r rs ih =>
    have hr := hrs r List.mem_cons_self
    have htail := ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs))
    rw [List.prod_cons, List.length_cons, pow_succ']
    change LinearMap.det (r.linearIsometryEquiv.toLinearMap *
      rs.prod.linearIsometryEquiv.toLinearMap) = -1 * (-1 : ℝ) ^ rs.length
    rw [map_mul, det_affineHyperplaneReflection r hr, htail]

end JointGeometry.GEO03
