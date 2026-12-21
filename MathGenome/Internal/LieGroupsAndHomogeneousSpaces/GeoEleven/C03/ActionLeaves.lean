import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.TangentFactorization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ActionLeaves

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open Specs.GeoEleven.ActionLeaves

namespace GeoEleven.ActionLeaves

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {E F G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "IG" => 𝓘(ℝ, E)
local notation "IM" => 𝓘(ℝ, F)
local notation "IP" => 𝓘(ℝ, E × F)
local notation "𝔤" => GroupLieAlgebra IG G

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M

local instance : IsManifold IP ∞ (G × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G M

private def leftTranslationDiffeomorph (g : G) : G ≃ₘ⟮IG, IG⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

private theorem invariant_eval_bijective (g : G) :
    Function.Bijective (fun X : 𝔤 => mulInvariantVectorField (I := IG) X g) := by
  exact ((leftTranslationDiffeomorph g).mfderivToContinuousLinearEquiv
    (by simp) (1 : G)).bijective

private theorem smooth_fst : ContMDiff IP IG ∞ (@Prod.fst G M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

private theorem smooth_snd : ContMDiff IP IM ∞ (@Prod.snd G M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

private theorem deriv_fst (p : G × M) (w : TangentSpace IP p) :
    mfderiv IP IG (@Prod.fst G M) p w = w.1 := by
  rw [modelWithCornersSelf_prod, mfderiv_fst]
  rfl

private theorem deriv_snd (p : G × M) (w : TangentSpace IP p) :
    mfderiv IP IM (@Prod.snd G M) p w = w.2 := by
  rw [modelWithCornersSelf_prod, mfderiv_snd]
  rfl

private theorem pairedField_smooth (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (X : 𝔤) (hX : Specs.GeoEleven.Fields.SmoothFieldValue IM (ρ X)) :
    Specs.GeoEleven.Fields.SmoothFieldValue IP (pairedField ρ X) := by
  have hG := (leftInvariantExtension (E := E) (G := G) X).1
  change ContMDiff IG (IG).tangent ∞ (fun g : G =>
    (⟨g, mulInvariantVectorField (I := IG) X g⟩ : TangentBundle IG G)) at hG
  change ContMDiff IM (IM).tangent ∞ (fun x : M => (⟨x, ρ X x⟩ : TangentBundle IM M)) at hX
  change ContMDiff IP (IP).tangent ∞
    (fun p : G × M => (⟨p, pairedField ρ X p⟩ : TangentBundle IP (G × M)))
  simp_rw +instances [modelWithCornersSelf_prod]
  exact contMDiff_equivTangentBundleProd_symm.comp
    ((hG.comp contMDiff_fst).prodMk (hX.comp contMDiff_snd))

/-- The paired frame realizes the Lie algebra bracket on the product. -/
private theorem frame_of_models : frameBody (E := E) (F := F) (G := G) (M := M) := by
  intro ρ hρ
  have hSmooth : ∀ X, Specs.GeoEleven.Fields.SmoothFieldValue IP (pairedField ρ X) :=
    fun X => pairedField_smooth ρ X (hρ.1 X)
  refine ⟨hSmooth, ?_, ?_⟩
  · intro X Y
    have hfst (Z : 𝔤) : Specs.GeoEleven.Fields.FieldsRelatedValue IP IG
        (@Prod.fst G M) (pairedField ρ Z) (mulInvariantVectorField (I := IG) Z) :=
      fun p => deriv_fst p (pairedField ρ Z p)
    have hsnd (Z : 𝔤) : Specs.GeoEleven.Fields.FieldsRelatedValue IP IM
        (@Prod.snd G M) (pairedField ρ Z) (ρ Z) :=
      fun p => deriv_snd p (pairedField ρ Z p)
    have hf := fieldsRelated_bracket smooth_fst (hSmooth X) (hSmooth Y)
      (leftInvariantExtension (E := E) X).1 (leftInvariantExtension (E := E) Y).1
      (hfst X) (hfst Y)
    have hs := fieldsRelated_bracket smooth_snd (hSmooth X) (hSmooth Y)
      (hρ.1 X) (hρ.1 Y) (hsnd X) (hsnd Y)
    funext p
    apply Prod.ext
    · have he := hf p
      change mfderiv IP IG Prod.fst p
        (VectorField.mlieBracket IP (pairedField ρ X) (pairedField ρ Y) p) =
        VectorField.mlieBracket IG (mulInvariantVectorField (I := IG) X)
          (mulInvariantVectorField (I := IG) Y) p.1 at he
      rw [deriv_fst] at he
      exact he.trans (congrFun (leftInvariantExtension_bracket (E := E) X Y) p.1).symm
    · have he := hs p
      change mfderiv IP IM Prod.snd p
        (VectorField.mlieBracket IP (pairedField ρ X) (pairedField ρ Y) p) =
        VectorField.mlieBracket IM (ρ X) (ρ Y) p.2 at he
      rw [deriv_snd] at he
      exact he.trans (congrFun (hρ.2 X Y) p.2).symm
  · intro k b p
    let A := pairedFieldAt ρ p
    have hinj : Function.Injective A := fun x y h =>
      (invariant_eval_bijective p.1).injective (congrArg Prod.fst h)
    refine ⟨b.linearIndependent.map' A (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
    change Submodule.span ℝ (range (A ∘ b)) = LinearMap.range A
    rw [range_comp, Submodule.span_image, b.span_eq, ← LinearMap.range_eq_map]


private theorem leafProjection_localDiffeomorph
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) {n k : ℕ}
    {A : Set (ModelChart n .euclidean (G × M))} {p : G × M}
    {P : (x : G × M) → Submodule ℝ (TangentSpace IP x)}
    (hP : ∀ x, P x = plane ρ x) (L : FrobeniusLeaves.Leaf P A k p) :
    letI := leafTopology A k p
    letI := L.charts
    IsLocalDiffeomorph 𝓘(ℝ, Euclidean k) IG ∞
      (fun x : leafSet A k p => x.val.1) := by
  letI := leafTopology A k p
  letI := L.charts
  letI := L.smooth
  letI := L.genome.topologicalManifold.hausdorff
  letI := L.genome.topologicalManifold.secondCountable
  let IL := 𝓘(ℝ, Euclidean k)
  let f : leafSet A k p → G × M := Subtype.val
  have hf : ContMDiff IL IP ∞ f := L.inclusion.1
  have hproj : ContMDiff IL IG ∞ (Prod.fst ∘ f) := smooth_fst.comp hf
  intro x
  refine (localInverse hproj ?_).choose
  let B := mfderiv IL IP f x
  have hB : Function.Injective B := (L.inclusion.2 x).1
  have hr : LinearMap.range B.toLinearMap = plane ρ (f x) :=
    (L.inclusion.2 x).2.trans (hP (f x))
  have hder (v : TangentSpace IL x) : mfderiv IL IG (Prod.fst ∘ f) x v = (B v).1 := by
    rw [mfderiv_comp x (smooth_fst.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, deriv_fst]
  have hmem (v : TangentSpace IL x) :
      ∃ X : 𝔤, pairedField ρ X (f x) = B v := by
    have hv : B v ∈ plane ρ (f x) := hr ▸ LinearMap.mem_range_self B.toLinearMap v
    exact LinearMap.mem_range.mp hv
  constructor
  · intro v w h
    obtain ⟨V, hV⟩ := hmem v
    obtain ⟨W, hW⟩ := hmem w
    rw [hder, hder, ← hV, ← hW] at h
    have he : V = W := (invariant_eval_bijective (f x).1).injective h
    exact hB (hV.symm.trans (he.symm ▸ hW))
  · intro y
    obtain ⟨X, hX⟩ := (invariant_eval_bijective (f x).1).surjective y
    have hz : pairedField ρ X (f x) ∈ LinearMap.range B.toLinearMap :=
      hr.symm ▸ LinearMap.mem_range_self (pairedFieldAt ρ (f x)) X
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hz
    exact ⟨v, (hder v).trans ((congrArg Prod.fst hv).trans hX)⟩

private def leftProductTranslation (g : G) : (G × M) ≃ₘ⟮IP, IP⟯ (G × M) where
  toEquiv := (Equiv.mulLeft g).prodCongr (Equiv.refl M)
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_mul_left (I := IG) (n := ∞) (a := g)).prodMap contMDiff_id
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹)).prodMap contMDiff_id

private theorem leftProductTranslation_apply (g : G) (p : G × M) :
    leftProductTranslation (E := E) (F := F) g p = (g * p.1, p.2) := rfl

private theorem leftTranslation_preserves
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)) (g : G) (p : G × M) :
    (plane ρ p).map (mfderiv IP IP (leftProductTranslation (E := E) (F := F) g) p).toLinearMap =
      plane ρ (leftProductTranslation g p) := by
  have hf : ⇑(leftProductTranslation (E := E) (F := F) (M := M) g) =
      Prod.map (g * ·) id := funext (leftProductTranslation_apply g)
  have hd (X : 𝔤) : mfderiv IP IP (leftProductTranslation (E := E) (F := F) g) p (pairedField ρ X p) =
      pairedField ρ X (leftProductTranslation g p) := by
    rw [leftProductTranslation_apply, hf]
    have hder : mfderiv IP IP (Prod.map (g * ·) (@id M)) p =
        (mfderiv IG IG (g * ·) p.1).prodMap (mfderiv IM IM (@id M) p.2) := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_prodMap
        ((contMDiff_mul_left (I := IG) (n := ∞)).mdifferentiableAt (by simp))
        mdifferentiableAt_id
    rw [hder]
    apply Prod.ext
    · exact (leftInvariantExtension (E := E) X).2 g p.1
    · change mfderiv IM IM (@id M) p.2 (ρ X p.2) = ρ X p.2
      rw [mfderiv_id]
      rfl
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hu
    exact LinearMap.mem_range.mpr ⟨X, (hd X).symm⟩
  · intro hv
    obtain ⟨X, rfl⟩ := LinearMap.mem_range.mp hv
    exact ⟨pairedField ρ X p, LinearMap.mem_range_self (pairedFieldAt ρ p) X, hd X⟩

/-- The maximal connected integral leaves project locally diffeomorphically to
the group. Left translation of the group coordinate identifies intrinsic leaves. -/
private theorem existsLeaves_of_models : existsLeavesBody (E := E) (F := F) (G := G) (M := M) := by
  classical
  intro ρ hρ k b
  obtain ⟨hsm, hbr, hframe⟩ := frame_of_models ρ hρ
  let X (i : Fin k) := pairedField ρ (b i)
  have hclosure i j p :
      VectorField.mlieBracket IP (X i) (X j) p ∈ Submodule.span ℝ (range fun l => X l p) := by
    change VectorField.mlieBracket IP (pairedField ρ (b i)) (pairedField ρ (b j)) p ∈ _
    rw [hbr, (hframe b p).2]
    exact LinearMap.mem_range_self (pairedFieldAt ρ p) ⁅b i, b j⁆
  obtain ⟨a⟩ := GenomeAtlas.coordinates (E × F)
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := G × M) a
  obtain ⟨C, B, D, K, hK, hD, hinvol, _⟩ :=
    DistributionBridge.existsDistribution X (fun i => hsm (b i))
      (fun p => (hframe b p).1) hclosure a S hS
  have hP p : (D.fiber p).comap (K p).toLinearMap = plane ρ p := by
    rw [hD p]
    change (Submodule.span ℝ (range ((K p).toLinearMap ∘ fun i => X i p))).comap
      (K p).toLinearMap = _
    rw [range_comp, Submodule.span_image, Submodule.comap_map_eq_of_injective (K p).injective,
      (hframe b p).2]
  obtain ⟨A, hA, hcover, hpartition, hL⟩ :=
    FrobeniusLeaves.existsLeaves hS B D hinvol K hK
  let L p := (hL p).some
  refine ⟨a, S, C, D, K, A, hS, hK, hP, hinvol, hA, hcover, hpartition, L, ?_, ?_⟩
  · intro p
    exact leafProjection_localDiffeomorph ρ hP (L p)
  · intro g p
    let f : (G × M) ≃ₘ⟮IP, IP⟯ (G × M) := leftProductTranslation g
    have hpres x : ((D.fiber x).comap (K x).toLinearMap).map
        (mfderiv IP IP f x).toLinearMap = (D.fiber (f x)).comap (K (f x)).toLinearMap := by
      rw [hP, hP]
      exact leftTranslation_preserves ρ g x
    have h := FrobeniusLeaves.leafDiffeomorph _ A hcover L f hpres p
    simp only [f, leftProductTranslation_apply] at h
    exact h

theorem frame : frameType := @frame_of_models

theorem existsLeaves : existsLeavesType := @existsLeaves_of_models

end GeoEleven.ActionLeaves
