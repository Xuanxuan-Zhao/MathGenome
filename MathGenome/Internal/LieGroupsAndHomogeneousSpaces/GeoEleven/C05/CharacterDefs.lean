import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CharacterDefs

open scoped ContDiff Manifold TensorProduct InnerProductSpace

namespace GeoEleven

open Specs.GeoEleven.CharacterDefs

noncomputable section

abbrev smoothHomSubgroup := @smoothHomSubgroupValue
abbrev SmoothCharacter := @SmoothCharacterValue
abbrev SmoothCocharacter := @SmoothCocharacterValue
abbrev characterHom := @characterHomValue
abbrev cocharacterHom := @cocharacterHomValue
abbrev IsCharacterPairing := @IsCharacterPairingValue
abbrev characterPairing := @characterPairingValue
abbrev imaginaryAxis := imaginaryAxisValue
abbrev circleTangentInclusion := circleTangentInclusionValue
abbrev characterDifferential := @characterDifferentialValue
abbrev complexCharacterDifferential := @complexCharacterDifferentialValue
abbrev characterWeightSpace := @characterWeightSpaceValue

theorem mem_smoothHomSubgroup : mem_smoothHomSubgroupType :=
  fun _ => Iff.rfl

theorem characterHom_smooth : characterHom_smoothType :=
  fun χ => χ.toMul.property

theorem characterHom_add : characterHom_addType :=
  fun _ _ _ => rfl

theorem cocharacterHom_smooth : cocharacterHom_smoothType :=
  fun c => c.toMul.property

theorem cocharacterHom_add : cocharacterHom_addType :=
  fun _ _ _ => rfl

theorem characterPairing_spec : characterPairing_specType := by
  classical
  intro E G _ _ _ _ _ _ χ c h
  change IsCharacterPairing χ c (characterPairing χ c)
  simpa only [characterPairing, characterPairingValue, dite_eq_left h]
    using h.exists.choose_spec

attribute [local instance] finrank_real_complex_fact'

private theorem circleInclusion_mdifferentiableAt (z : Circle) :
    MDifferentiableAt (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) z :=
  (contMDiff_coe_sphere (m := ∞) (n := 1) (E := ℂ) z).mdifferentiableAt (by simp)

theorem circleTangentInclusion_range : circleTangentInclusion_rangeType := by
  change circleTangentInclusion.toLinearMap.range = imaginaryAxis
  have hr := range_mvfderiv_subtypeVal (n := 1) (E := ℂ) (1 : Circle)
  change circleTangentInclusion.toLinearMap.range = (ℝ ∙ (1 : ℂ))ᗮ at hr
  rw [hr]
  ext z
  change z ∈ (ℝ ∙ (1 : ℂ))ᗮ ↔ z ∈ ℝ ∙ Complex.I
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner,
    Submodule.mem_span_singleton]
  simp only [map_one, mul_one]
  constructor
  · intro hz
    refine ⟨z.im, ?_⟩
    apply Complex.ext <;> simp [hz]
  · rintro ⟨r, rfl⟩
    simp

theorem circleTangentInclusion_injective :
    circleTangentInclusion_injectiveType :=
  injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) (1 : Circle)

theorem circleTangentInclusion_exp : circleTangentInclusion_expType := by
  change circleTangentInclusion (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = Complex.I
  have hExp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := ∞) 0).mdifferentiableAt (by simp)
  have hChain := mvfderiv_comp_apply_of_eq 0
    (circleInclusion_mdifferentiableAt 1) hExp Circle.exp_zero (1 : ℝ)
  have hDeriv : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (hReal.mul_const Complex.I).cexp
  calc
    _ = mvfderiv 𝓘(ℝ, ℝ) (fun t : ℝ => (Circle.exp t : ℂ)) 0 (1 : ℝ) :=
      hChain.symm
    _ = Complex.I := by
      rw [mvfderiv_eq_fderiv]
      change fderiv ℝ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) 0 1 = Complex.I
      rw [hDeriv.hasFDerivAt.fderiv]
      simp

theorem characterDifferential_factor : characterDifferential_factorType := by
  intro E G _ _ _ _ _ χ v
  change characterDifferential χ v =
    circleTangentInclusion (mfderiv 𝓘(ℝ, E) (𝓡 1) (characterHom χ) 1 v)
  have hχ : MDifferentiableAt 𝓘(ℝ, E) (𝓡 1) (characterHom χ) 1 :=
    (characterHom_smooth χ 1).mdifferentiableAt (by simp)
  exact mvfderiv_comp_apply_of_eq 1 (circleInclusion_mdifferentiableAt 1)
    hχ (map_one (characterHom χ)) v

theorem characterDifferential_mem : characterDifferential_memType := by
  intro E G _ _ _ _ _ χ v
  change characterDifferential χ v ∈ imaginaryAxis
  have hmem : characterDifferential χ v ∈ circleTangentInclusion.toLinearMap.range :=
    ⟨_, (characterDifferential_factor χ v).symm⟩
  have hr : circleTangentInclusion.toLinearMap.range = imaginaryAxis :=
    circleTangentInclusion_range
  exact hr ▸ hmem

theorem complexCharacterDifferential_tmul :
    complexCharacterDifferential_tmulType := by
  intro E G _ _ _ _ _ χ z v
  rfl

theorem mem_characterWeightSpace : mem_characterWeightSpaceType :=
  fun _ _ _ => Iff.rfl

end

end GeoEleven
