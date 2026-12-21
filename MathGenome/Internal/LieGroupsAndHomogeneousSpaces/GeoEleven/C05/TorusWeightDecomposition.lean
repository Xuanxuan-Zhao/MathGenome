import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusWeightDecomposition
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CharacterDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.HomUniqueness

open scoped ContDiff Manifold InnerProductSpace ComplexStarModule
open Module.End

namespace GeoEleven.TorusWeightDecomposition

open Specs.GeoEleven.C05.TorusWeightDecomposition
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)

private theorem commonBasis {T V : Type*} [CommGroup T] [TopologicalSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : AN06.Groups.UnitaryRepresentation T V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ μ : T → Fin (Module.finrank ℂ V) → ℂ,
        ∀ t i, ρ t (b i) = μ t i • b i := by
  classical
  let A := unitaryToRepresentation ρ
  have hA (g h : T) : Commute (A g) (A h) := by
    change A g * A h = A h * A g
    rw [← map_mul, ← map_mul, mul_comm g h]
  have hStar (g : T) : star (A g) = A g⁻¹ := by
    rw [LinearMap.star_eq_adjoint, eq_comm, LinearMap.eq_adjoint_iff]
    -- The adjoint of a unitary map is its inverse.
    intro x y
    change ⟪ρ g⁻¹ x, y⟫_ℂ = ⟪x, ρ g y⟫_ℂ
    rw [← (ρ g).inner_map_map (ρ g⁻¹ x) y]
    congr 1
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul ρ.toMonoidHom]
    simp
  let P : T × Bool → Module.End ℂ V := fun p =>
    if p.2 then (ℑ (A p.1) : Module.End ℂ V) else (ℜ (A p.1) : Module.End ℂ V)
  have hs (p : T × Bool) : (P p).IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
    cases p with
    | mk g b => cases b <;> exact Subtype.property _
  have hc (p q : T × Bool) : Commute (P p) (P q) := by
    rcases p with ⟨g, a⟩
    rcases q with ⟨h, b⟩
    cases a <;> cases b <;>
      simp only [P, Bool.false_eq_true, ↓reduceIte, realPart_apply_coe,
        imaginaryPart_apply_coe, hStar] <;>
      first
      | exact (((hA g h).add_right (hA g h⁻¹)).add_left
          ((hA g⁻¹ h).add_right (hA g⁻¹ h⁻¹))).smul_left _ |>.smul_right _
      | exact ((((hA g h).sub_right (hA g h⁻¹)).add_left
          ((hA g⁻¹ h).sub_right (hA g⁻¹ h⁻¹))).smul_left _ |>.smul_right _).smul_right _
      | exact ((((hA g h).add_right (hA g h⁻¹)).sub_left
          ((hA g⁻¹ h).add_right (hA g⁻¹ h⁻¹))).smul_left _ |>.smul_left _).smul_right _
      | exact (((((hA g h).sub_right (hA g h⁻¹)).sub_left
          ((hA g⁻¹ h).sub_right (hA g⁻¹ h⁻¹))).smul_left _ |>.smul_left _).smul_right _).smul_right _
  let W (χ : T × Bool → ℂ) : Submodule ℂ V := ⨅ p, (P p).eigenspace (χ p)
  have hfull : DirectSum.IsInternal W :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs (fun i j _ => hc i j)
  let : Fintype {χ // W χ ≠ ⊥} :=
    hfull.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs).comp
    (f := fun χ : {χ // W χ ≠ ⊥} => χ.val) Subtype.val_injective
  have hi : DirectSum.IsInternal (fun χ : {χ // W χ ≠ ⊥} => W χ) :=
    DirectSum.isInternal_ne_bot_iff.mpr hfull
  let b := hi.subordinateOrthonormalBasis rfl ho
  let μ i := (hi.subordinateOrthonormalBasisIndex rfl i ho).val
  have hb i p : P p (b i) = μ i p • b i :=
    mem_eigenspace_iff.mp
      ((Submodule.mem_iInf _).mp (hi.subordinateOrthonormalBasis_subordinate rfl i ho) p)
  refine ⟨b, fun t i => μ i (t, false) + Complex.I * μ i (t, true), fun t i => ?_⟩
  change A t (b i) = _
  rw [← realPart_add_I_smul_imaginaryPart (A t)]
  change P (t, false) (b i) + Complex.I • P (t, true) (b i) = _
  rw [hb, hb, smul_smul, add_smul]

attribute [local instance] finrank_real_complex_fact'

theorem exists_weightBasis : exists_weightBasisType := by
  intro E T V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hs
  obtain ⟨b, μ, hb⟩ := commonBasis ρ
  have hnorm (t : T) (i : Fin (Module.finrank ℂ V)) : ‖μ t i‖ = 1 := by
    have h := congrArg norm (hb t i)
    simpa only [(ρ t).norm_map, norm_smul, b.orthonormal.norm_eq_one i, mul_one] using h.symm
  let χ (i : Fin (Module.finrank ℂ V)) : T →* Circle := {
    toFun t := ⟨μ t i, mem_sphere_zero_iff_norm.mpr (hnorm t i)⟩
    map_one' := by
      apply Subtype.ext
      change μ 1 i = 1
      have h := (hb 1 i).symm
      change μ 1 i • b i = ρ.toMonoidHom 1 (b i) at h
      rw [map_one] at h
      exact smul_left_injective ℂ (b.orthonormal.ne_zero i) (h.trans (one_smul ℂ _).symm)
    map_mul' g h := by
      apply Subtype.ext
      change μ (g * h) i = μ g i * μ h i
      apply smul_left_injective ℂ (b.orthonormal.ne_zero i)
      change μ (g * h) i • b i = (μ g i * μ h i) • b i
      rw [← hb, ← smul_smul]
      rw [map_mul]
      change ρ g (ρ h (b i)) = _
      rw [hb h, map_smul, hb g, smul_comm] }
  have hμ (i : Fin (Module.finrank ℂ V)) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun t => μ t i) := by
    have he (t : T) : innerSL ℂ (b i) (ρ t (b i)) = μ t i := by
      rw [hb, map_smul, innerSL_apply_apply, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one]
      simp
    rw [← funext he]
    exact ((innerSL ℂ (b i)).restrictScalars ℝ).contDiff.contMDiff.comp (hs (b i))
  refine ⟨b, fun i => Additive.ofMul ⟨χ i, ?_⟩, fun i t => hb t i⟩
  exact (hμ i).codRestrict_sphere (n := 1)
    (fun t => mem_sphere_zero_iff_norm.mpr (hnorm t i))


section
variable {E T V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup T] [TopologicalSpace T] [ChartedSpace E T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem characterHom_injective :
    Function.Injective (characterHom (E := E) (G := T)) := by
  intro χ ψ h
  exact Subtype.ext h

private theorem inner_weight_left (ρ : AN06.Groups.UnitaryRepresentation T V)
    (χ : SmoothCharacter E T) {u : V}
    (hu : u ∈ characterWeightSpace (unitaryToRepresentation ρ) χ) (t : T) (v : V) :
    ⟪u, ρ t v⟫_ℂ = (characterHom χ t : ℂ) * ⟪u, v⟫_ℂ := by
  have he : ρ t (ρ t⁻¹ u) = u := by
    change (ρ.toMonoidHom t * ρ.toMonoidHom t⁻¹) u = u
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    ⟪u, ρ t v⟫_ℂ = ⟪ρ t⁻¹ u, v⟫_ℂ := by
      rw [← (ρ t).inner_map_map (ρ t⁻¹ u) v, he]
    _ = _ := by
      have hu' : ρ t⁻¹ u = (characterHom χ t⁻¹ : ℂ) • u :=
        (mem_characterWeightSpace _ _ _).mp hu t⁻¹
      rw [hu', inner_smul_left, map_inv,
        Circle.coe_inv_eq_conj]
      simp

theorem weightDecomposition : weightDecompositionType := by
  classical
  intro E T V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hs
  let W := characterWeightSpace (E := E) (unitaryToRepresentation ρ)
  have ho : OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) := by
    intro χ ψ hχψ u v
    change ⟪(u : V), (v : V)⟫_ℂ = 0
    by_contra hne
    apply hχψ
    apply characterHom_injective
    ext t
    apply mul_right_cancel₀ hne
    have h := inner_weight_left ρ χ u.property t (v : V)
    change ⟪(u : V), ρ t (v : V)⟫_ℂ = _ at h
    have hv : ρ t (v : V) = (characterHom ψ t : ℂ) • (v : V) :=
      (mem_characterWeightSpace _ _ _).mp v.property t
    rw [hv, inner_smul_right] at h
    exact h.symm
  obtain ⟨b, χ, hb⟩ := exists_weightBasis ρ hs
  have htop : iSup W = ⊤ := by
    rw [eq_top_iff, ← b.toBasis.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i =>
      (le_iSup W (χ i)) (hb i))
  have hi : DirectSum.IsInternal W :=
    ho.isInternal_iff.mpr (by rw [htop, Submodule.top_orthogonal_eq_bot])
  have hfinite : Set.Finite {χ | W χ ≠ ⊥} :=
    @Finite.of_fintype {χ // W χ ≠ ⊥} hi.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  exact ⟨hfinite, ho, hi⟩

private theorem character_coe_smooth (χ : SmoothCharacter E T) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun t => (characterHom χ t : ℂ)) :=
  (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp (characterHom_smooth χ)

section
variable [FiniteDimensional ℝ E] [T2Space T] [SecondCountableTopology T]
  [LieGroup 𝓘(ℝ, E) ∞ T] [ConnectedSpace T]

private theorem differential_injective :
    Function.Injective (characterDifferential (E := E) (G := T)) := by
  intro χ ψ h
  apply characterHom_injective
  apply GeoEleven.hom_eq_of_differential_eq _ _ (characterHom_smooth χ) (characterHom_smooth ψ)
  ext X
  apply circleTangentInclusion_injective
  change circleTangentInclusion (groupHomDifferential (characterHom χ) X) =
    circleTangentInclusion (groupHomDifferential (characterHom ψ) X)
  rw [groupHomDifferential_apply, groupHomDifferential_apply]
  change circleTangentInclusion (mfderiv 𝓘(ℝ, E) (𝓡 1) (characterHom χ) 1 X) =
    circleTangentInclusion (mfderiv 𝓘(ℝ, E) (𝓡 1) (characterHom ψ) 1 X)
  rw [← characterDifferential_factor, ← characterDifferential_factor]
  exact DFunLike.congr_fun h X

end

private theorem mfderiv_linear_comp {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F')
    {f : T → F} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f 1)
    (X : TangentSpace 𝓘(ℝ, E) (1 : T)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') (fun t => L (f t)) 1 X =
      L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1 X) := by
  have hL : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F') L (f 1) :=
    L.hasFDerivAt.differentiableAt.mdifferentiableAt
  have h := mvfderiv_comp_apply 1 hL hf X
  rw [mvfderiv_eq_fderiv, L.fderiv] at h
  exact h

theorem mem_weightSpace_iff_derived : mem_weightSpace_iff_derivedType := by
  intro E T V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hs χ v
  constructor
  · intro hv X
    have he : (fun t => ρ t v) = fun t => (characterHom χ t : ℂ) • v :=
      funext ((mem_characterWeightSpace _ _ _).mp hv)
    rw [he]
    exact mfderiv_linear_comp ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ) ((character_coe_smooth χ 1).mdifferentiableAt (by simp)) X
  · intro hv
    obtain ⟨b, ψ, hb⟩ := exists_weightBasis ρ hs
    have hcoord (i : Fin (Module.finrank ℂ V)) (t : T) :
        ⟪b i, ρ t v⟫_ℂ = (characterHom (ψ i) t : ℂ) * ⟪b i, v⟫_ℂ :=
      inner_weight_left ρ (ψ i) (hb i) t v
    have hχ (i : Fin (Module.finrank ℂ V)) (hi : ⟪b i, v⟫_ℂ ≠ 0) : ψ i = χ := by
      apply differential_injective
      ext X
      apply mul_right_cancel₀ hi
      have h := mfderiv_linear_comp ((innerSL ℂ (b i)).restrictScalars ℝ)
        ((hs v 1).mdifferentiableAt (by simp)) X
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun t => ⟪b i, ρ t v⟫_ℂ) 1 X =
        ⟪b i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun t => ρ t v) 1 X⟫_ℂ at h
      rw [hv X, inner_smul_right] at h
      rw [funext (hcoord i)] at h
      exact (mfderiv_linear_comp ((ContinuousLinearMap.smulRight
        (ContinuousLinearMap.id ℂ ℂ) ⟪b i, v⟫_ℂ).restrictScalars ℝ)
        ((character_coe_smooth (ψ i) 1).mdifferentiableAt (by simp)) X).symm.trans h
    intro t
    change ρ t v = (characterHom χ t : ℂ) • v
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right, hcoord i]
    by_cases hi : ⟪b i, v⟫_ℂ = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [hχ i hi]

end

end GeoEleven.TorusWeightDecomposition
