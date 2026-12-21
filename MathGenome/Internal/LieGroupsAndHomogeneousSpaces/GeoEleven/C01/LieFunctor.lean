import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieFunctor

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven

open Specs.GeoEleven.LieFunctor

section Differential

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "𝓘F" => 𝓘(ℝ, F)

omit [Group H] in
private theorem transport_tangentMap {x y : H} (h : x = y)
    (A : TangentSpace 𝓘E (1 : G) →L[ℝ] TangentSpace 𝓘F x) :
    (Eq.rec (motive := fun z _ => TangentSpace 𝓘E (1 : G) →L[ℝ] TangentSpace 𝓘F z) A h) =
      (tangentSpaceCast 𝓘F x y).toContinuousLinearMap.comp A := by
  subst y
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The fiber transport in the identity differential acts as the identity on the model. -/
theorem groupHomDifferential_apply (f : G →* H) (v : GroupLieAlgebra 𝓘E G) :
    groupHomDifferential (E := E) (F := F) f v =
      tangentSpaceCast 𝓘F (f 1) 1 (mfderiv 𝓘E 𝓘F f 1 v) := by
  unfold groupHomDifferential
  rw [transport_tangentMap]
  rfl

end Differential

theorem leftInvariantExtension_related : leftInvariantExtension_relatedType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf v x
  let 𝓘E := 𝓘(ℝ, E)
  let 𝓘F := 𝓘(ℝ, F)
  have hf' (y : G) : MDifferentiableAt 𝓘E 𝓘F f y := hf.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘E 𝓘E (x * ·) (1 : G) :=
    (contMDiff_mul_left (I := 𝓘E) (n := ∞)).mdifferentiableAt (by simp)
  have hH : MDifferentiableAt 𝓘F 𝓘F (f x * ·) (1 : H) :=
    (contMDiff_mul_left (I := 𝓘F) (n := ∞)).mdifferentiableAt (by simp)
  have hcomm : (f : G → H) ∘ (x * ·) = (f x * ·) ∘ (f : G → H) :=
    funext (map_mul f x)
  change mfderiv 𝓘E 𝓘F f x (mfderiv 𝓘E 𝓘E (x * ·) 1 v) =
    mfderiv 𝓘F 𝓘F (f x * ·) 1 (groupHomDifferential f v)
  rw [groupHomDifferential_apply]
  exact (mfderiv_comp_apply_of_eq 1 (hf' x) hG (mul_one x) v).symm.trans
    ((congrArg (fun u : G → H => mfderiv 𝓘E 𝓘F u 1 v) hcomm).trans
      (mfderiv_comp_apply_of_eq 1 hH (hf' 1) f.map_one v))

theorem groupHomDifferential_id : groupHomDifferential_idType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  change groupHomDifferential (E := E) (F := E) (MonoidHom.id G) = _
  apply ContinuousLinearMap.ext
  intro v
  rw [groupHomDifferential_apply]
  change tangentSpaceCast 𝓘(ℝ, E) (1 : G) 1
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id (1 : G) v) = v
  rw [mfderiv_id]
  rfl

theorem groupHomDifferential_comp : groupHomDifferential_compType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _
    P K _ _ _ _ _ _ _ _ _ _ f g hf hg
  let 𝓘E := 𝓘(ℝ, E)
  let 𝓘F := 𝓘(ℝ, F)
  let L := 𝓘(ℝ, P)
  change groupHomDifferential (E := E) (F := P) (g.comp f) =
    (groupHomDifferential (E := F) (F := P) g).comp (groupHomDifferential (E := E) (F := F) f)
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, groupHomDifferential_apply]
  exact mfderiv_comp_apply_of_eq (I := 𝓘E) (I' := 𝓘F) (I'' := L) 1
    (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) f.map_one v

section Bundled

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "𝓘F" => 𝓘(ℝ, F)

/-- The identity differential of a smooth group homomorphism as a Lie algebra morphism. -/
noncomputable def lieHomDifferential (f : G →* H) (hf : ContMDiff 𝓘E 𝓘F ∞ f) :
    GroupLieAlgebra 𝓘E G →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘F H where
  toLinearMap := (groupHomDifferential f).toLinearMap
  map_lie' := by
    intro v w
    let D := groupHomDifferential (E := E) (F := F) f
    change D ⁅v, w⁆ = ⁅D v, D w⁆
    have h := fieldsRelated_bracket hf
      (leftInvariantExtension (E := E) v).1 (leftInvariantExtension (E := E) w).1
      (leftInvariantExtension (E := F) (D v)).1 (leftInvariantExtension (E := F) (D w)).1
      (leftInvariantExtension_related f hf v) (leftInvariantExtension_related f hf w)
    have hOne := h (1 : G)
    have hBracket := congrArg
      (fun y : H => (show F from fieldBracket 𝓘F
        (mulInvariantVectorField (D v)) (mulInvariantVectorField (D w)) y)) f.map_one
    rw [GroupLieAlgebra.bracket_def, GroupLieAlgebra.bracket_def]
    change groupHomDifferential f _ = _
    rw [groupHomDifferential_apply]
    exact hOne.trans hBracket

theorem exists_lieHomDifferential : exists_lieHomDifferentialType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf
  exact ⟨lieHomDifferential f hf, fun _ => rfl⟩

theorem lieHomDifferential_id :
    lieHomDifferential (MonoidHom.id G) (contMDiff_id (I := 𝓘E)) =
      LieHom.id (R := ℝ) (L₁ := GroupLieAlgebra 𝓘E G) := by
  apply LieHom.ext
  intro v
  exact congrArg (fun A : GroupLieAlgebra 𝓘E G →L[ℝ] GroupLieAlgebra 𝓘E G => A v)
    (groupHomDifferential_id (E := E) (G := G))

theorem lieHomDifferential_comp {P K : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace P K] [IsManifold 𝓘(ℝ, P) ∞ K] [LieGroup 𝓘(ℝ, P) ∞ K]
    (f : G →* H) (g : H →* K) (hf : ContMDiff 𝓘E 𝓘F ∞ f)
    (hg : ContMDiff 𝓘F 𝓘(ℝ, P) ∞ g) :
    lieHomDifferential (g.comp f) (hg.comp hf) =
      (lieHomDifferential g hg).comp (lieHomDifferential f hf) := by
  apply LieHom.ext
  intro v
  exact congrArg (fun A : GroupLieAlgebra 𝓘E G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, P) K => A v)
    (groupHomDifferential_comp f g hf hg)

/-- A smooth group isomorphism induces a Lie equivalence, with inverse given by the
differential of the inverse isomorphism. -/
noncomputable def lieEquivDifferential (f : G ≃* H)
    (hf : ContMDiff 𝓘E 𝓘F ∞ f) (hf_inv : ContMDiff 𝓘F 𝓘E ∞ f.symm) :
    GroupLieAlgebra 𝓘E G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘F H where
  toLieHom := lieHomDifferential f.toMonoidHom hf
  invFun := lieHomDifferential f.symm.toMonoidHom hf_inv
  left_inv := by
    intro v
    have h := groupHomDifferential_comp f.toMonoidHom f.symm.toMonoidHom hf hf_inv
    have hId : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext f.symm_apply_apply
    rw [hId, groupHomDifferential_id (E := E) (G := G)] at h
    exact (congrArg (fun A : GroupLieAlgebra 𝓘E G →L[ℝ] GroupLieAlgebra 𝓘E G => A v) h).symm
  right_inv := by
    intro w
    have h := groupHomDifferential_comp f.symm.toMonoidHom f.toMonoidHom hf_inv hf
    have hId : f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id H :=
      MonoidHom.ext f.apply_symm_apply
    rw [hId, groupHomDifferential_id (E := F) (G := H)] at h
    exact (congrArg (fun A : GroupLieAlgebra 𝓘F H →L[ℝ] GroupLieAlgebra 𝓘F H => A w) h).symm

theorem exists_lieEquivDifferential : exists_lieEquivDifferentialType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ f hf hfi
  exact ⟨lieEquivDifferential f hf hfi, fun _ => rfl, fun _ => rfl⟩

end Bundled

theorem exists_lieEquivProd : exists_lieEquivProdType := by
  intro E G _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _
  let : ChartedSpace (E × F) (G × H) := prodChartedSpace E G F H
  let : LieGroup 𝓘(ℝ, E × F) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
  let : IsManifold 𝓘(ℝ, E × F) ∞ (G × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) G H
  have hf : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E) ∞ (MonoidHom.fst G H) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hg : ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, F) ∞ (MonoidHom.snd G H) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  let D₁ := lieHomDifferential (MonoidHom.fst G H) hf
  let D₂ := lieHomDifferential (MonoidHom.snd G H) hg
  let D := D₁.prod D₂
  have h₁ (v : GroupLieAlgebra 𝓘(ℝ, E × F) (G × H)) :
      D₁ v = (show E × F from v).1 := by
    change groupHomDifferential (MonoidHom.fst G H) v = _
    rw [groupHomDifferential_apply]
    change (show E from mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, E) (@Prod.fst G H) (1 : G × H) v) = _
    rw [modelWithCornersSelf_prod, mfderiv_fst]
    rfl
  have h₂ (v : GroupLieAlgebra 𝓘(ℝ, E × F) (G × H)) :
      D₂ v = (show E × F from v).2 := by
    change groupHomDifferential (MonoidHom.snd G H) v = _
    rw [groupHomDifferential_apply]
    change (show F from mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ, F) (@Prod.snd G H) (1 : G × H) v) = _
    rw [modelWithCornersSelf_prod, mfderiv_snd]
    rfl
  refine ⟨{ toLieHom := D
            invFun := fun p => (p.1, p.2)
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · intro v
    change ((D₁ v, D₂ v) : E × F) = v
    exact Prod.ext (h₁ v) (h₂ v)
  · intro p
    change (D₁ (p.1, p.2), D₂ (p.1, p.2)) = p
    exact Prod.ext (h₁ _) (h₂ _)

end GeoEleven
