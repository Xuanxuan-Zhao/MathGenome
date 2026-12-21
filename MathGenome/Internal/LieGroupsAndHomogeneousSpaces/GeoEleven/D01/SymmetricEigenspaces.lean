import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricEigenspaces
import Mathlib.Tactic.Module

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

set_option linter.overlappingInstances false

namespace GeoEleven.SymmetricEigenspaces

open Specs.GeoEleven.SymmetricEigenspaces
open GeoEleven.Exponential

abbrev fixedSubgroup : fixedSubgroupType := @fixedSubgroupValue
abbrev eigenspace : eigenspaceType := @eigenspaceValue

theorem fixedSubgroup_isClosed : fixedSubgroup_isClosedType := by
  intro G _ _ _ σ hσ
  exact isClosed_eq hσ continuous_id

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "Dₑ" => groupHomDifferential (E := E) (F := E)

private theorem mem_eigenspace_iff (σ : G ≃* G) (a : ℝ) (x : 𝔤) :
    x ∈ eigenspace (E := E) σ a ↔ Dₑ σ.toMonoidHom x = a • x :=
  Module.End.mem_eigenspace_iff

local notation "expG" => exp (E := E) (G := G)

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem intermediate_isClosed (σ : G ≃* G)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ)
    (H : Subgroup G) (hlo : ContainsFixedIdentityComponent σ H) (hhi : H ≤ fixedSubgroup σ) :
    IsClosed (H : Set G) := by
  let F := fixedSubgroup σ
  have hF : IsClosed (F : Set G) := fixedSubgroup_isClosed σ hσ.continuous
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, _, c, m, g, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) F hF
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A F := c
  let : IsManifold 𝓘(ℝ, A) ∞ F := m
  let : LieGroup 𝓘(ℝ, A) ∞ F := g
  let : IsTopologicalGroup F := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  let : SecondCountableTopology F := hF.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  -- Inside the fixed group, H contains an open identity neighborhood.
  have hopen : IsOpen (connectedComponent (1 : F)) := identityComponent_isOpen (E := A) (G := F)
  have hK : IsClosed (H.subgroupOf F : Set F) :=
    (H.subgroupOf F).isClosed_of_isOpen
      (Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hopen.mem_nhds mem_connectedComponent)
        (fun x hx => hlo ⟨x, hx, rfl⟩)))
  have himage : Subtype.val '' (H.subgroupOf F : Set F) = (H : Set G) := by
    ext x
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, hhi hx⟩, hx, rfl⟩⟩
  rw [← himage]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ hK

private theorem differential_fixed_of_direction (σ : G ≃* G)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ) (x : 𝔤)
    (hx : x ∈ Specs.GeoEleven.ClosedDirections.directionsValue (fixedSubgroup σ)) :
    Dₑ σ.toMonoidHom x = x := by
  let D := Dₑ σ.toMonoidHom
  obtain ⟨d, hzero, _, _, hlog, _, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  have near_zero (v : E) : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ d.source := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    exact hc.continuousAt (by simpa using d.open_source.mem_nhds hzero)
  have hnear : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      t • (show E from D x) ∈ d.source ∧ t • (show E from x) ∈ d.source :=
    ((near_zero (D x)).and (near_zero x)).filter_mono nhdsWithin_le_nhds
  -- A positive parameter places both vectors in the domain of the local logarithm.
  obtain ⟨t, ⟨htD, htx⟩, ht⟩ := (hnear.and self_mem_nhdsWithin).exists
  have heq : expG (t • x) = expG (t • D x) := by
    have hfix : σ (expG (t • x)) = expG (t • x) := hx t
    calc
      expG (t • x) = σ (expG (t • x)) := hfix.symm
      _ = expG (D (t • x)) := Exponential.map_exp σ.toMonoidHom hσ (t • x)
      _ = expG (t • D x) := by rw [map_smul]
  have hsmul := hlog.injOn htx htD heq
  exact ((smul_right_injective 𝔤 (ne_of_gt ht)) hsmul).symm

private theorem exp_mem_fixedIdentityComponent (σ : G ≃* G)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ) (x : 𝔤)
    (hx : Dₑ σ.toMonoidHom x = x) (t : ℝ) :
    expG (t • x) ∈ Subtype.val '' connectedComponent (1 : fixedSubgroup σ) := by
  have hfix (s : ℝ) : expG (s • x) ∈ fixedSubgroup σ := by
    change σ.toMonoidHom (expG (s • x)) = _
    rw [Exponential.map_exp σ.toMonoidHom hσ, map_smul]
    change expG (s • Dₑ σ.toMonoidHom x) = _
    rw [hx]
  let curve (s : ℝ) : fixedSubgroup σ := ⟨expG (s • x), hfix s⟩
  have hcurve : Continuous curve := by
    refine Continuous.subtype_mk ?_ hfix
    have hc : Continuous (fun s : ℝ => s • (show E from x)) :=
      continuous_id.smul continuous_const
    exact (contMDiff_exp (E := E) (G := G)).continuous.comp hc
  have hone : (1 : fixedSubgroup σ) ∈ range curve := by
    refine ⟨0, Subtype.ext ?_⟩
    change expG (0 • x) = 1
    rw [zero_smul, exp_zero]
  exact ⟨curve t, (isPreconnected_range hcurve).subset_connectedComponent hone
    (mem_range_self t), rfl⟩

theorem intermediate_closed_lieAlgebra : intermediate_closed_lieAlgebraType := by
  intro E G _ _ _ _ _ _ _ _ _ _ σ hσ H hlo hhi
  have hclosed := intermediate_isClosed σ hσ H hlo hhi
  refine ⟨hclosed, Submodule.ext fun x => ?_⟩
  change x ∈ (subgroupLieSubmodule (E := E) H : Set _) ↔ _
  rw [subgroupLieSubmodule_eq_directions (E := E) H hclosed, mem_eigenspace_iff, one_smul]
  exact ⟨fun hx => differential_fixed_of_direction σ hσ x (fun t => hhi (hx t)),
    fun hx t => hlo (exp_mem_fixedIdentityComponent σ hσ x hx t)⟩

theorem fixedSubgroup_lieAlgebra : fixedSubgroup_lieAlgebraType := by
  intro E G _ _ _ _ _ _ _ _ _ _ σ hσ
  exact (intermediate_closed_lieAlgebra σ hσ (fixedSubgroup σ)
    (fun _ ⟨y, _, hy⟩ => hy ▸ y.property) le_rfl).2

private theorem differential_involutive (σ : G ≃* G) (hinv : Function.Involutive σ)
    (hσ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ) : Function.Involutive (Dₑ σ.toMonoidHom) := by
  have hcomp : σ.toMonoidHom.comp σ.toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext hinv
  have h := groupHomDifferential_comp σ.toMonoidHom σ.toMonoidHom hσ hσ
  rw [hcomp, groupHomDifferential_id] at h
  intro x
  exact (DFunLike.congr_fun h x).symm

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem eigenspaces_isCompl (σ : G ≃* G)
    (hinv : Function.Involutive (Dₑ σ.toMonoidHom)) :
    IsCompl (eigenspace (E := E) σ 1) (eigenspace (E := E) σ (-1)) := by
  let D := Dₑ σ.toMonoidHom
  have hmem (a : ℝ) (x : 𝔤) : x ∈ eigenspace (E := E) σ a ↔ D x = a • x :=
    mem_eigenspace_iff σ a x
  refine ⟨Submodule.disjoint_def.mpr ?_, Submodule.codisjoint_iff_exists_add_eq.mpr ?_⟩
  · intro x hx hy
    have heq : x = -x := by
      simpa using ((hmem 1 x).mp hx).symm.trans ((hmem (-1) x).mp hy)
    have hzero : (2 : ℝ) • x = 0 := by
      calc
        (2 : ℝ) • x = x + x := two_smul ℝ x
        _ = x + -x := congrArg (fun y => x + y) heq
        _ = 0 := add_neg_cancel x
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  · intro x
    refine ⟨(2 : ℝ)⁻¹ • (x + D x), (2 : ℝ)⁻¹ • (x - D x),
      (hmem _ _).mpr ?_, (hmem _ _).mpr ?_, ?_⟩
    · rw [map_smul, map_add, hinv x, one_smul, add_comm (D x)]
    · rw [map_smul, map_sub, hinv x, neg_one_smul, ← smul_neg, neg_sub]
    · module

theorem exists_reductivePresentation : exists_reductivePresentationType := by
  intro E G _ _ _ _ _ _ _ _ _ _ σ hinv hσ H hlo hhi
  let tangentRing := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  obtain ⟨hclosed, hpositive⟩ := intermediate_closed_lieAlgebra σ hσ H hlo hhi
  let D : GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
    Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := E) σ.toMonoidHom
  let p := eigenspace (E := E) σ (-1)
  have hmem (a : ℝ) (x : GroupLieAlgebra 𝓘(ℝ, E) G) : x ∈ eigenspace (E := E) σ a ↔ D x = a • x :=
    mem_eigenspace_iff σ a x
  have hcompl : IsCompl (Specs.GeoEleven.ReductiveDefs.subgroupLieSubmoduleValue (E := E) H) p := by
    rw [hpositive]
    exact eigenspaces_isCompl σ (differential_involutive σ hinv hσ)
  have hadjoint (h : H) (x : GroupLieAlgebra 𝓘(ℝ, E) G) (hx : x ∈ p) :
      (show GroupLieAlgebra 𝓘(ℝ, E) G from
        Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (h : G) x) ∈ p := by
    let A : GroupLieAlgebra 𝓘(ℝ, E) G →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G :=
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (h : G)
    change A x ∈ p
    have hfix : σ (h : G) = (h : G) := hhi h.property
    have hnatural := DFunLike.congr_fun (adjoint_natural σ.toMonoidHom hσ (h : G)) x
    change D (A x) =
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (σ (h : G)) (D x) at hnatural
    apply (hmem (-1) _).mpr
    rw [hnatural, hfix, (hmem (-1) x).mp hx]
    exact A.map_smul (-1 : ℝ) x
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨d, hd⟩ := exists_lieHomDifferential σ.toMonoidHom hσ
  have hbracket (x y : GroupLieAlgebra 𝓘(ℝ, E) G) : D ⁅x, y⁆ = ⁅D x, D y⁆ := by
    simpa only [hd] using d.map_lie x y
  have hnegRight (x y : GroupLieAlgebra 𝓘(ℝ, E) G) : ⁅x, -y⁆ = -⁅x, y⁆ :=
    @lie_neg _ _ tangentRing tangentRing.toAddCommGroup (@lieRingSelfModule _ tangentRing) x y
  have hnegLeft (x y : GroupLieAlgebra 𝓘(ℝ, E) G) : ⁅-x, y⁆ = -⁅x, y⁆ :=
    @neg_lie _ _ tangentRing tangentRing.toAddCommGroup (@lieRingSelfModule _ tangentRing) x y
  refine ⟨⟨hclosed, p, hcompl, hadjoint⟩, rfl, ?_, ?_⟩
  · intro x y hx hy
    rw [hpositive] at hx
    apply (hmem (-1) _).mpr
    rw [hbracket, (hmem 1 x).mp hx, (hmem (-1) y).mp hy]
    simpa only [one_smul, neg_one_smul] using hnegRight x y
  · intro x y hx hy
    rw [hpositive]
    apply (hmem 1 _).mpr
    rw [hbracket, (hmem (-1) x).mp hx, (hmem (-1) y).mp hy]
    simp only [neg_one_smul, one_smul, hnegLeft, hnegRight, neg_neg]

end GeoEleven.SymmetricEigenspaces
