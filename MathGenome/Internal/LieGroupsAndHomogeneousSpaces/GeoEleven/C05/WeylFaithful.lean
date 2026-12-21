import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylFaithful
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactAbelian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import Mathlib.Analysis.Normed.Module.ContinuousInverse

open Set Function Module
open scoped ContDiff Manifold

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace GeoEleven.C05

open Specs.GeoEleven.WeylFaithful

/-- Normalization is the intersection of the two closed conjugation conditions. -/
theorem normalizer_isClosed : normalizer_isClosedType := by
  intro G _ _ _ T hT
  have hforward (t : T) : IsClosed {g : G | g * (t : G) * g⁻¹ ∈ T} :=
    hT.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  have hbackward (t : T) : IsClosed {g : G | g⁻¹ * (t : G) * g ∈ T} :=
    hT.preimage ((continuous_inv.mul continuous_const).mul continuous_id)
  have hsets : (Subgroup.normalizer (T : Set G) : Set G) =
      (⋂ t : T, {g : G | g * (t : G) * g⁻¹ ∈ T}) ∩
      (⋂ t : T, {g : G | g⁻¹ * (t : G) * g ∈ T}) := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hg
      exact ⟨fun t => (Subgroup.mem_normalizer_iff.mp hg t).mp t.property,
        fun t => (Subgroup.mem_normalizer_iff''.mp hg t).mp t.property⟩
    · rintro ⟨h₁, h₂⟩
      refine Subgroup.mem_normalizer_iff.mpr fun t => ⟨fun ht => h₁ ⟨t, ht⟩, fun ht => ?_⟩
      have h := h₂ ⟨g * t * g⁻¹, ht⟩
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  rw [hsets]
  exact (isClosed_iInter hforward).inter (isClosed_iInter hbackward)

section

universe u v w

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {T : Subgroup G}

local notation "N" => Subgroup.normalizer (T : Set G)

/-- The centralizer equality makes the descended torus action faithful. -/
theorem weylTorusAction_injective : weylTorusAction_injectiveType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  change IsMaximalTorus T at hT
  change Injective (weylTorusAction hT.1)
  unfold weylTorusAction
  apply (QuotientGroup.injective_lift_iff _ _ (normalizer_conj_trivial T hT.1)).mpr
  refine le_antisymm (normalizer_conj_trivial T hT.1) ?_
  intro g hg
  change (g : G) ∈ T
  have hc : (g : G) ∈ Subgroup.centralizer (T : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    have hh : T.normalizerMonoidHom g = 1 := hg
    have he := congrArg (fun f : MulAut T => ((f ⟨t, ht⟩ : T) : G)) hh
    change (g : G) * t * (g : G)⁻¹ = t at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  exact (congrArg (fun H : Subgroup G => (g : G) ∈ H)
    (maximalTorus_centralizer_eq (E := E) T hT)).mp hc

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [d : ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T] [LieGroup 𝓘(ℝ, F) ∞ T]

omit [LieGroup 𝓘(ℝ, F) ∞ T] in
private theorem weylTorusAction_smooth_of_embedding
    (hEmb : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G)) (hT : IsTorus T)
    (w : WeylGroup T) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusAction hT w : T → T) := by
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf N) w
  change ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (weylTorusAction hT (weylGroupMk T g) : T → T)
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) := Specs.GeoEleven.TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
  obtain ⟨L, _, c, m, _, _, _, hFactor, hUnique⟩ :=
    closedSubgroup.{u, v, w, v, w} (E := E) T hT.isClosed
  let A : Submodule ℝ E := L.toSubmodule
  letI : ChartedSpace A T := c
  letI : IsManifold 𝓘(ℝ, A) ∞ T := m
  have hSame : SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, A) T d c :=
    hUnique (F := F) d ⟨inferInstance, hEmb⟩
  obtain ⟨e, he⟩ := hSame
  let f : T → G := fun t => (g : G) * (t : G) * (g : G)⁻¹
  have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f :=
    (contMDiff_const.mul hEmb.1.1).mul contMDiff_const
  have hm (t : T) : f t ∈ T := (Subgroup.mem_normalizer_iff.mp g.property t).mp t.property
  have hlift : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (fun t => (⟨f t, hm t⟩ : T)) :=
    hFactor f hm hf
  have he' (t : T) : e.symm t = t := by
    have h := (he (e.symm t)).symm
    rwa [e.apply_symm_apply] at h
  apply (e.symm.contMDiff.comp hlift).congr
  intro t
  rw [Function.comp_apply, he']
  exact Subtype.ext (weylTorusAction_mk hT g t)

private theorem weylLie_intertwines
    (hEmb : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G)) (hT : IsTorus T)
    (g : N) (x : F) :
    let D : F →L[ℝ] E := groupHomDifferential (E := F) (F := E) T.subtype
    D (weylLieDifferential (F := F) hT (weylGroupMk T g) x) =
      adjointLinear (E := E) (g : G) (D x) := by
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let a := (weylTorusAction hT (weylGroupMk T g)).toMonoidHom
  let c := (MulAut.conj (g : G)).toMonoidHom
  have ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ a :=
    weylTorusAction_smooth_of_embedding hEmb hT _
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hcomp : T.subtype.comp a = c.comp T.subtype :=
    MonoidHom.ext (weylTorusAction_mk hT g)
  have h₁ := groupHomDifferential_comp a T.subtype ha hEmb.1.1
  have h₂ := groupHomDifferential_comp T.subtype c hEmb.1.1 hc
  have heq := h₁.symm.trans ((congrArg (groupHomDifferential (E := F) (F := E)) hcomp).trans h₂)
  have hp := DFunLike.congr_fun heq x
  change _ = groupHomDifferential (E := E) (F := E) c
    (groupHomDifferential (E := F) (F := E) T.subtype x) at hp
  rw [groupHomDifferential_apply c] at hp
  exact hp

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ T] [LieGroup 𝓘(ℝ, F) ∞ T] in
private theorem inclusionDifferential_injective
    (hEmb : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G)) :
    Injective (show F →L[ℝ] E from groupHomDifferential (E := F) (F := E) T.subtype) := by
  intro x y h
  have hx := groupHomDifferential_apply (E := F) (F := E) T.subtype x
  have hy := groupHomDifferential_apply (E := F) (F := E) T.subtype y
  exact hEmb.1.2 1 ((tangentSpaceCast 𝓘(ℝ, E) (T.subtype 1) 1).injective
    (hx.symm.trans (h.trans hy)))

variable [CompactSpace G] [ConnectedSpace G]

private theorem weylLie_injective_of_exp_surjective (hT : IsMaximalTorus T)
    (hEmb : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G))
    (hsurj : Surjective (Exponential.exp (E := F) (G := T))) :
    Injective (weylLieDifferential (F := F) hT.1) := by
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  intro w z h
  have hFaithful : Injective (weylTorusAction hT.1) :=
    weylTorusAction_injective (E := E) (G := G) hT
  apply hFaithful
  apply MulEquiv.ext
  intro t
  obtain ⟨x, rfl⟩ := hsurj t
  let a (w : WeylGroup T) := (weylTorusAction hT.1 w).toMonoidHom
  have he (w : WeylGroup T) :
      a w (Exponential.exp (E := F) x) =
        Exponential.exp (E := F) (weylLieDifferential (F := F) hT.1 w x) :=
    Exponential.map_exp (a w) (weylTorusAction_smooth_of_embedding hEmb hT.1 w) x
  change a w (Exponential.exp (E := F) x) = a z (Exponential.exp (E := F) x)
  rw [he w, he z, h]

end

/-- The identity differential turns the smooth conjugation action into a linear action. -/
theorem weylLieDifferential_action_of_embedding : weylLieDifferential_action_of_embeddingType := by
  intro E G _ _ _ _ _ _ _ _ _ _ T F _ _ _ _ _ _ hEmb hT
  change IsTorus T at hT
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let a (w : WeylGroup T) := (weylTorusAction hT w).toMonoidHom
  change weylLieDifferential (F := F) hT 1 = ContinuousLinearMap.id ℝ _ ∧
    ∀ w z : WeylGroup T, weylLieDifferential (F := F) hT (w * z) =
      (weylLieDifferential (F := F) hT w).comp (weylLieDifferential (F := F) hT z)
  constructor
  · unfold weylLieDifferential
    rw [map_one]
    exact groupHomDifferential_id (E := F) (G := T)
  · intro w z
    have hcomp : a (w * z) = (a w).comp (a z) := by
      dsimp [a]
      rw [map_mul]
      rfl
    change groupHomDifferential (E := F) (F := F) (a (w * z)) = _
    rw [hcomp]
    exact groupHomDifferential_comp (a z) (a w)
      (weylTorusAction_smooth_of_embedding hEmb hT z)
      (weylTorusAction_smooth_of_embedding hEmb hT w)

/-- Naturality and surjectivity of the exponential give faithfulness on the Lie algebra. -/
theorem weylLieDifferential_injective : weylLieDifferential_injectiveType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T F _ _ _ _ _ _ hEmb hT
  change IsMaximalTorus T at hT
  change Injective (weylLieDifferential (F := F) hT.1)
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨f, hf, _, hsurj, _⟩ := compactAbelian (E := F) (T := T)
  exact weylLie_injective_of_exp_surjective (E := E) (F := F) hT hEmb
    (fun t => by obtain ⟨x, hx⟩ := hsurj t; exact ⟨x.toAdd, (hf x.toAdd).symm.trans hx⟩)

/-- The images of a period basis give a finite set of possible Weyl elements. -/
theorem weylGroup_finite : weylGroup_finiteType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  change IsMaximalTorus T at hT
  change Finite (WeylGroup T)
  let N := Subgroup.normalizer (T : Set G)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  letI : CompactSpace N := isCompact_iff_compactSpace.mp
    (normalizer_isClosed T hT.1.isClosed).isCompact
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) := Specs.GeoEleven.TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
  obtain ⟨L, _, c, m, l, hEmb, _, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T hT.1.isClosed
  let F : Submodule ℝ E := L.toSubmodule
  letI : ChartedSpace F T := c
  letI : IsManifold 𝓘(ℝ, F) ∞ T := m
  letI : LieGroup 𝓘(ℝ, F) ∞ T := l
  obtain ⟨f, hf, _, hsurj, hdisc, ⟨b, hb⟩, _, _⟩ := compactAbelian (E := F) (T := T)
  have hExp (x : F) : f (Multiplicative.ofAdd x) = Exponential.exp (E := F) x := hf x
  letI : DiscreteTopology f.ker := hdisc
  let ι := Fin (finrank ℝ F)
  let D : F →L[ℝ] E := groupHomDifferential (E := F) (F := E) T.subtype
  -- Use the inclusion differential to recover each evaluation from the ambient adjoint action.
  let P := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D) (inclusionDifferential_injective hEmb)
  let B (w : WeylGroup T) : F →L[ℝ] F := weylLieDifferential (F := F) hT.1 w
  have hB (g : N) (x : F) :
      B (weylGroupMk T g) x = P.leftInverse (adjointLinear (E := E) (g : G) (D x)) := by
    rw [← weylLie_intertwines (E := E) (F := F) hEmb hT.1 g x]
    exact (P.leftInverse_leftInverse _).symm
  have hbker (i : ι) : f (Multiplicative.ofAdd (b i)) = 1 := by
    have hi : b i ∈ Submodule.span ℤ (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rw [hb] at hi
    exact hi
  have hker (w : WeylGroup T) (i : ι) : Multiplicative.ofAdd (B w (b i)) ∈ f.ker := by
    change f (Multiplicative.ofAdd (B w (b i))) = 1
    have he := Exponential.map_exp (E := F) (F := F) (weylTorusAction hT.1 w).toMonoidHom
      (weylTorusAction_smooth_of_embedding (E := E) (F := F) hEmb hT.1 w) (b i)
    change weylTorusAction hT.1 w (Exponential.exp (E := F) (b i)) =
      Exponential.exp (E := F) (B w (b i)) at he
    rw [hExp, ← he, ← hExp, hbker, map_one]
  let eval (w : WeylGroup T) (i : ι) : f.ker :=
    ⟨Multiplicative.ofAdd (B w (b i)), hker w i⟩
  have hcont : Continuous (fun g : N => eval (weylGroupMk T g)) := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    change Continuous (fun g : N => (B (weylGroupMk T g) (b i) : F))
    simp only [hB]
    exact P.leftInverse.continuous.comp
      ((contMDiff_adjointLinear.continuous.comp continuous_subtype_val).clm_apply continuous_const)
  have hrange : Set.range eval = Set.range (fun g : N => eval (weylGroupMk T g)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf N) w
      exact ⟨g, rfl⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨weylGroupMk T g, rfl⟩
  have hfinite : (Set.range eval).Finite := by
    rw [hrange]
    exact (isCompact_range hcont).finite_of_discrete
  letI : Finite (Set.range eval) := hfinite
  have hBinj : Injective B := weylLie_injective_of_exp_surjective (E := E) (F := F) hT hEmb
    (fun t => by obtain ⟨x, hx⟩ := hsurj t; exact ⟨x.toAdd, (hf x.toAdd).symm.trans hx⟩)
  refine Finite.of_injective (fun w => (⟨eval w, ⟨w, rfl⟩⟩ : Set.range eval)) ?_
  intro w z hwz
  apply hBinj
  have hLinear : (B w).toLinearMap = (B z).toLinearMap := by
    apply b.ext
    intro i
    exact congrArg (fun p : Set.range eval => (p.1 i : Multiplicative F)) hwz
  exact ContinuousLinearMap.ext (fun x => congrArg (fun f : F →ₗ[ℝ] F => f x) hLinear)

end GeoEleven.C05
