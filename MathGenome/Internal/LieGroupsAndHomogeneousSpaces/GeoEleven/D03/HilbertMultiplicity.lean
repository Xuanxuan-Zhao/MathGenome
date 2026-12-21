import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HilbertMultiplicity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace GeoEleven.D03

open AN06.Groups Representation
open scoped InnerProductSpace BigOperators

noncomputable section

variable {G U : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- Projection onto an invariant subspace intertwines the unitary actions. -/
private def projectionIntertwiner (ρ : UnitaryRepresentation G U) (K : Submodule ℂ U)
    (hK : ρ.IsInvariant K) [K.HasOrthogonalProjection] :
    Hom (unitaryToRepresentation ρ) (unitaryToRepresentation (subrepresentation ρ K hK)) :=
  K.orthogonalProjectionOnto.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro g x
    apply ext_inner_right ℂ
    intro z
    obtain ⟨y, rfl⟩ := ((subrepresentation ρ K hK) g).surjective z
    change ⟪K.orthogonalProjectionOnto (ρ g x), (subrepresentation ρ K hK) g y⟫_ℂ =
      ⟪(subrepresentation ρ K hK) g (K.orthogonalProjectionOnto x),
        (subrepresentation ρ K hK) g y⟫_ℂ
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_right,
      ((subrepresentation ρ K hK) g).inner_map_map,
      K.inner_orthogonalProjectionOnto_eq_of_mem_right, subrepresentation_apply,
      (ρ g).inner_map_map])

private def inclusionIntertwiner (ρ : UnitaryRepresentation G U) (K : Submodule ℂ U)
    (hK : ρ.IsInvariant K) :
    Hom (unitaryToRepresentation (subrepresentation ρ K hK)) (unitaryToRepresentation ρ) :=
  K.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)

theorem hilbertMultiplicity : Specs.GeoEleven.D03.HilbertMultiplicity.hilbertMultiplicityProp := by
  classical
  intro G U V _ _ _ _ _ _ _ _ _ ρ D π hπ _
  let R := unitaryToRepresentation π
  let A := unitaryToRepresentation ρ
  let H := Hom R A
  let I := HilbertDecomposition.copies D π
  let σ (i : D.summands) := subrepresentation ρ i.val (D.invariant i)
  let S (i : D.summands) := unitaryToRepresentation (σ i)
  let (i : D.summands) : FiniteDimensional ℂ i.val := D.finiteDimensional i
  let : R.IsIrreducible := (unitaryIrreducibleIff π).mp hπ
  let p (i : D.summands) : Hom A (S i) := projectionIntertwiner ρ i.val (D.invariant i)
  let j (i : D.summands) : Hom (S i) A := inclusionIntertwiner ρ i.val (D.invariant i)
  let E (i : I) : (S i.val).Equiv R :=
    let e := Classical.choose i.property
    Representation.Equiv.mk e.toLinearEquiv
      (fun g => LinearMap.ext (Classical.choose_spec i.property g))
  let b (i : I) : H := (j i.val).comp (E i).symm.toIntertwiningMap
  let q (i : D.summands) : H →ₗ[ℂ] Hom R (S i) :=
    IntertwiningMap.llcomp R A (S i) (p i)
  have diag (i : I) : q i.val (b i) = (E i).symm.toIntertwiningMap := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact i.val.val.orthogonalProjectionOnto_mem_subspace_eq_self ((E i).symm x)
  have off (i : D.summands) (k : I) (hik : i ≠ k.val) : q i (b k) = 0 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply i.val.orthogonalProjectionOnto_apply_of_mem_orthogonal
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact D.orthogonal hik ⟨y, hy⟩ ((E k).symm x)
  -- A vector orthogonal to every summand is orthogonal to their dense sum.
  have detect (T : H) (hT : ∀ i, q i T = 0) : T = 0 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx : T x ∈ (⨆ i : D.summands, i.val)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro i
      exact i.val.orthogonalProjectionOnto_eq_zero_iff.mp
        (congrArg (fun F : Hom R (S i) => F x) (hT i))
    rw [← Submodule.orthogonal_closure, D.dense, Submodule.top_orthogonal_eq_bot] at hx
    exact hx
  let L : (I →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ b
  have coordinate (c : I →₀ ℂ) (i : I) :
      q i.val (L c) = c i • (E i).symm.toIntertwiningMap := by
    change q i.val (Finsupp.linearCombination ℂ b c) = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul]
    rw [Finset.sum_eq_single i]
    · rw [diag]
    · intro k _ hki
      rw [off _ _ (fun h => hki (Subtype.ext h.symm)), smul_zero]
    · intro hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext i
    have h := coordinate c i
    rw [hc, map_zero, eq_comm, smul_eq_zero] at h
    refine h.resolve_right ?_
    intro he
    let : Nontrivial V := hπ.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    apply hx
    apply (E i).symm.injective
    have hh := congrArg (fun F : Hom R (S i.val) => F x) he
    change (E i).symm x = 0 at hh
    simpa using hh
  -- Recovering each coefficient proves linear independence before using finiteness.
  have hfinite : Finite I :=
    (linearIndependent_iff_injective_finsuppLinearCombination.mpr hinj).finite
  let : Finite I := hfinite
  have hsurj : Function.Surjective L := by
    intro T
    have scalars (i : I) : ∃ c : ℂ, q i.val T = c • (E i).symm.toIntertwiningMap := by
      obtain ⟨c, hc⟩ := intertwinerScalar R ((E i).toIntertwiningMap.comp (q i.val T))
      refine ⟨c, IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
      change q i.val T x = c • (E i).symm x
      apply (E i).injective
      calc
        (E i) (q i.val T x) = c • x := hc x
        _ = c • (E i) ((E i).symm x) := congrArg (c • ·) ((E i).apply_symm_apply x).symm
        _ = (E i) (c • (E i).symm x) := (map_smul (E i).toLinearEquiv _ _).symm
    choose c hc using scalars
    let d : I →₀ ℂ := Finsupp.equivFunOnFinite.symm c
    refine ⟨d, sub_eq_zero.mp (detect (L d - T) fun i => ?_)⟩
    by_cases hi : (σ i).Equivalent π
    · let k : I := ⟨i, hi⟩
      change q k.val (L d - T) = 0
      rw [map_sub, coordinate, hc k]
      exact sub_self _
    · by_contra hF
      let : (S i).IsIrreducible := (unitaryIrreducibleIff (σ i)).mp (D.irreducible i)
      let e := IntertwiningMap.ofBijective _ (intertwinerBijective R (S i) _ hF)
      exact hi ((unitaryEquivalentIff (σ i) π (D.irreducible i) hπ).mp
        ⟨⟨e.symm.toLinearEquiv, e.symm.toIntertwiningMap.isIntertwining⟩⟩)
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  exact ⟨hfinite, (Module.mk_finrank_eq_card_basis (Module.Basis.ofRepr e.symm)).symm⟩

end

end GeoEleven.D03
