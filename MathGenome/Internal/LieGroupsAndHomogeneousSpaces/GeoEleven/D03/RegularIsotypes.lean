import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RegularIsotypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.MatrixBlockAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur
import Batteries.Tactic.OpenPrivate

namespace GeoEleven.D03.RegularIsotypes

open AN06.Groups MeasureTheory InnerProductSpace
open Specs.GeoEleven.D03.RegularIsotypes
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation isotypicSubspace subrepresentation)
open Specs.GeoEleven.D03.MatrixBlockAction
open scoped InnerProductSpace ENNReal

set_option linter.style.haveILetI false

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]

section Intertwiners

variable {X Y H K : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem range_le_isotypic [CompleteSpace X] [CompleteSpace H]
    (σ : UnitaryRepresentation G X) (τ : UnitaryRepresentation G H)
    (hσ : σ.IsIrreducible) (T : X →ₗᵢ[ℂ] H)
    (hT : ∀ a v, T (σ a v) = τ a (T v)) :
    T.toLinearMap.range ≤ isotypicSubspace τ σ hσ := by
  let S := T.toLinearMap.range
  have hS : τ.IsInvariant S := by
    intro a _ hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨σ a v, hT a v⟩
  let T' : X →ₗᵢ[ℂ] S := ⟨T.toLinearMap.rangeRestrict, T.norm_map⟩
  let U : X ≃ₗᵢ[ℂ] S := LinearIsometryEquiv.ofSurjective T'
    (by intro ⟨_, v, hv⟩; exact ⟨v, Subtype.ext hv⟩)
  have hU (a : G) (v : X) : U (σ a v) = subrepresentation τ S hS a (U v) :=
    Subtype.ext (hT a v)
  have he : (subrepresentation τ S hS).Equivalent σ := by
    refine ⟨U.symm, fun a x => U.injective ?_⟩
    simp only [LinearIsometryEquiv.apply_symm_apply, hU]
  unfold isotypicSubspace
  exact le_trans (le_iSup (fun s : {S : Submodule ℂ H // ∃ hS : τ.IsInvariant S,
    (subrepresentation τ S hS).Equivalent σ} => s.val) ⟨S, hS, he⟩)
    (Submodule.le_topologicalClosure _)

/-- Any bounded equivariant map whose restriction to every copy lands in a
closed subspace sends the entire isotype into that subspace. -/
private theorem isotypic_le_comap [CompleteSpace X] [CompleteSpace H]
    (σ : UnitaryRepresentation G X) (τ : UnitaryRepresentation G H)
    (hσ : σ.IsIrreducible) (P : H →L[ℂ] K) (S : Submodule ℂ K)
    (hS : IsClosed (S : Set K))
    (h : ∀ (T : X →ₗᵢ[ℂ] H), (∀ a v, T (σ a v) = τ a (T v)) → ∀ v, P (T v) ∈ S) :
    isotypicSubspace τ σ hσ ≤ S.comap P.toLinearMap := by
  unfold isotypicSubspace
  apply Submodule.topologicalClosure_minimal _ _ (hS.preimage P.continuous)
  apply iSup_le
  rintro ⟨D, hD, U, hU⟩ x hx
  let T : X →ₗᵢ[ℂ] H := D.subtypeₗᵢ.comp U.symm.toLinearIsometry
  have hT (a : G) (v : X) : T (σ a v) = τ a (T v) := by
    have he : U.symm (σ a v) = subrepresentation τ D hD a (U.symm v) := by
      apply U.injective
      simp only [LinearIsometryEquiv.apply_symm_apply, hU]
    exact congrArg Subtype.val he
  simpa [T] using h T hT (U ⟨x, hx⟩)

private theorem inner_eq_zero_of_inequivalent [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [CompleteSpace Y] [CompleteSpace H]
    (σ : UnitaryRepresentation G X) (η : UnitaryRepresentation G Y)
    (τ : UnitaryRepresentation G H) (hσ : σ.IsIrreducible) (hη : η.IsIrreducible)
    (hne : ¬ σ.Equivalent η) (T : X →L[ℂ] H) (D : Y →ₗᵢ[ℂ] H)
    (hT : ∀ a v, T (σ a v) = τ a (T v)) (hD : ∀ a w, D (η a w) = τ a (D w))
    (v : X) (w : Y) :
    ⟪D w, T v⟫_ℂ = 0 := by
  let A := D.toContinuousLinearMap
  let B := A.adjoint.comp T
  have hB (a : G) (v : X) : B (σ a v) = η a (B v) := by
    apply ext_inner_left ℂ
    intro z
    obtain ⟨w, rfl⟩ := (η a).surjective z
    change ⟪η a w, A.adjoint (T (σ a v))⟫_ℂ = ⟪η a w, η a (B v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, (η a).inner_map_map]
    change ⟪D (η a w), T (σ a v)⟫_ℂ = ⟪w, A.adjoint (T v)⟫_ℂ
    rw [hD, hT, (τ a).inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    rfl
  let R := unitaryToRepresentation σ
  let S := unitaryToRepresentation η
  let J := B.toLinearMap.intertwiningMap_of_isIntertwiningMap R S hB
  letI : R.IsIrreducible := (GeoEleven.D03.unitaryIrreducibleIff σ).mp hσ
  letI : S.IsIrreducible := (GeoEleven.D03.unitaryIrreducibleIff η).mp hη
  have hz : J = 0 := by
    by_contra hn
    have hbij := GeoEleven.D03.intertwinerBijective R S J hn
    exact hne ((GeoEleven.D03.unitaryEquivalentIff σ η hσ hη).mp
      ⟨⟨LinearEquiv.ofBijective J.toLinearMap hbij, hB⟩⟩)
  have hv : B v = 0 := congrArg (fun J : Representation.IntertwiningMap R S => J v) hz
  change ⟪A w, T v⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪w, B v⟫_ℂ = 0
  rw [hv, inner_zero_right]

private theorem mem_of_basis_mem_or_orthogonal [CompleteSpace H] (S : Submodule ℂ H)
    [S.HasOrthogonalProjection] {ι : Type*} (B : HilbertBasis ι ℂ H) (x : H)
    (h : ∀ i, B i ∈ S ∨ (B i ∈ Sᗮ ∧ ⟪B i, x⟫_ℂ = 0)) : x ∈ S := by
  let p := S.orthogonalProjectionOnto x
  have hp : x - (p : H) ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
  have hz : x - (p : H) = 0 := by
    apply B.repr.injective
    ext i
    rw [map_zero, HilbertBasis.repr_apply_apply]
    change ⟪B i, x - (p : H)⟫_ℂ = 0
    rcases h i with hi | ⟨hi, hz⟩
    · exact S.inner_right_of_mem_orthogonal hi hp
    · rw [inner_sub_right, hz, S.inner_left_of_mem_orthogonal p.property hi, sub_zero]
  exact (sub_eq_zero.mp hz).symm ▸ p.property

end Intertwiners

section Scalar

open Specs.GeoEleven.D03.BochnerTranslations (HaarL2 continuousToL2)
open Specs.GeoEleven.D03.CompactHarmonics (continuousCoefficient)
open private equiv_trans equiv_symm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics
open private orthogonal_spans from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.MatrixBlockAction

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {d e : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V}

private theorem functional_coefficient_mem (ℓ : StrongDual ℂ V) (v : V) :
    continuousToL2 G ℂ
      (⟨fun g => ℓ (ρ g v), ℓ.continuous.comp (ρ.continuous_orbit v)⟩ : C(G, ℂ)) ∈
        matrixBlock ρ b := by
  have he : (⟨fun g => ℓ (ρ g v), ℓ.continuous.comp (ρ.continuous_orbit v)⟩ : C(G, ℂ)) =
      ∑ j, ∑ i, (b.repr v j * ℓ (b i)) • continuousCoefficient ρ b i j := by
    ext g
    change ℓ (ρ g v) = _
    calc
      ℓ (ρ g v) = ∑ j, b.repr v j * ℓ (ρ g (b j)) := by
        conv_lhs => rw [← b.sum_repr v]
        simp [map_sum, map_smul, smul_eq_mul]
      _ = _ := by
        simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg ℓ (b.sum_repr (ρ g (b j)))
        simp only [map_sum, map_smul, smul_eq_mul, b.repr_apply_apply] at h
        rw [← h, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change _ = (_ * _) * inner ℂ (b i) (ρ g (b j))
        ring
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

private theorem block_le_of_equivalent (η : UnitaryRepresentation G Z)
    (c : OrthonormalBasis (Fin e) ℂ Z) (h : ρ.Equivalent η) :
    matrixBlock η c ≤ matrixBlock ρ b := by
  obtain ⟨U, hU⟩ := h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let ℓ : StrongDual ℂ V := (innerSL ℂ (c i)).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  let v := U.symm (c j)
  have hh : continuousCoefficient η c i j =
      ⟨fun g => ℓ (ρ g v), ℓ.continuous.comp (ρ.continuous_orbit v)⟩ := by
    ext g
    change inner ℂ (c i) (η g (c j)) = inner ℂ (c i) (U (ρ g v))
    rw [hU, U.apply_symm_apply]
  change continuousToL2 G ℂ (continuousCoefficient η c i j) ∈ _
  rw [hh]
  exact functional_coefficient_mem ℓ v

private theorem block_le_orthogonal_of_inequivalent (hρ : ρ.IsIrreducible)
    (η : UnitaryRepresentation G Z) (c : OrthonormalBasis (Fin e) ℂ Z)
    (hη : η.IsIrreducible) (h : ¬ ρ.Equivalent η) :
    matrixBlock η c ≤ (matrixBlock ρ b)ᗮ := by
  apply orthogonal_spans
  rintro ⟨i, j⟩ ⟨k, l⟩
  change inner ℂ (ContinuousMap.toLp 2 (Haar.compactHaar G) ℂ
    (continuousCoefficient ρ b k l)) (ContinuousMap.toLp 2 (Haar.compactHaar G) ℂ
    (continuousCoefficient η c i j)) = 0
  rw [ContinuousMap.inner_toLp]
  exact CompactHarmonics.inequivalentOrthogonality G η ρ hη hρ
    (fun he => h (equiv_symm he)) c b i j k l

private def representativeBasis (p : UnitaryDual G) :
    OrthonormalBasis (Fin p.dim) ℂ (RepresentationSpace p.dim) :=
  EuclideanSpace.basisFun _ ℂ

private def classRepresentative (p : UnitaryDual G) :
    UnitaryRepresentation G (RepresentationSpace p.dim) :=
  p.representation.toUnitary (representativeBasis p)

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem classRepresentative_equivalent (p : UnitaryDual G) :
    UnitarilyEquivalent (fun a v => classRepresentative p a v) p.representation.act := by
  refine ⟨(representativeBasis p).repr, fun a v => ?_⟩
  exact unitaryCoordinates_symm_act (representativeBasis p) (p.representation a) v

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem classRepresentative_irreducible (p : UnitaryDual G) :
    (classRepresentative p).IsIrreducible :=
  (equiv_symm (classRepresentative_equivalent p)).isIrreducible p.representation_irreducible

private instance matrixBlock_finiteDimensional : FiniteDimensional ℂ (matrixBlock ρ b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

private theorem mem_matrixBlock_of_orthogonal_to_other_blocks (hρ : ρ.IsIrreducible) (x : HaarL2 G ℂ)
    (h : ∀ p : UnitaryDual G, ¬ ρ.Equivalent (classRepresentative p) →
      x ∈ (matrixBlock (classRepresentative p) (representativeBasis p))ᗮ) :
    x ∈ matrixBlock ρ b := by
  classical
  obtain ⟨B, hB⟩ := CompactHarmonics.hilbertBasis G (fun p => RepresentationSpace p.dim)
    (fun p => p.dim) classRepresentative representativeBasis classRepresentative_equivalent
  change HilbertBasis (Σ p : UnitaryDual G, Fin p.dim × Fin p.dim) ℂ (HaarL2 G ℂ) at B
  have hmem (p : UnitaryDual G) (i j : Fin p.dim) :
      B ⟨p, i, j⟩ ∈ matrixBlock (classRepresentative p) (representativeBasis p) := by
    have he : B ⟨p, i, j⟩ = continuousToL2 G ℂ
        ((Real.sqrt (p.dim : ℝ) : ℂ) • continuousCoefficient (classRepresentative p) (representativeBasis p) i j) :=
      hB ⟨p, i, j⟩
    rw [he]
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hcase (p : UnitaryDual G) :
      matrixBlock (classRepresentative p) (representativeBasis p) ≤ matrixBlock ρ b ∨
      (matrixBlock (classRepresentative p) (representativeBasis p) ≤ (matrixBlock ρ b)ᗮ ∧
        x ∈ (matrixBlock (classRepresentative p) (representativeBasis p))ᗮ) := by
    by_cases he : ρ.Equivalent (classRepresentative p)
    · exact Or.inl (block_le_of_equivalent _ _ he)
    · exact Or.inr ⟨block_le_orthogonal_of_inequivalent hρ _ _
        (classRepresentative_irreducible p) he, h p he⟩
  apply mem_of_basis_mem_or_orthogonal _ B x
  rintro ⟨p, i, j⟩
  exact (hcase p).imp (fun he => he (hmem p i j))
    (fun he => ⟨he.1 (hmem p i j), Submodule.inner_right_of_mem_orthogonal (hmem p i j) he.2⟩)

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem mem_orthogonal_iSup_of_copies {X Y H ι : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : UnitaryRepresentation G X) (η : UnitaryRepresentation G Y)
    (τ : UnitaryRepresentation G H) (hσ : σ.IsIrreducible) (hη : η.IsIrreducible)
    (hne : ¬ σ.Equivalent η) (T : X →L[ℂ] H)
    (hT : ∀ a v, T (σ a v) = τ a (T v))
    (S : ι → Submodule ℂ H)
    (hS : ∀ i, ∃ D : Y →ₗᵢ[ℂ] H, D.toLinearMap.range = S i ∧
      ∀ a w, D (η a w) = τ a (D w)) (v : X) :
    T v ∈ (⨆ i, S i)ᗮ := by
  rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro i
  obtain ⟨D, hr, hD⟩ := hS i
  rw [← hr]
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨w, rfl⟩
  exact inner_eq_zero_of_inequivalent σ η τ hσ hη hne T D hT hD v w

private theorem leftIntertwiner_mem [FiniteDimensional ℂ V] [CompleteSpace V]
    (hρ : ρ.IsIrreducible) (left : UnitaryRepresentation G (HaarL2 G ℂ))
    (hl : IsLeftRegular left) (T : HilbertDual V →L[ℂ] HaarL2 G ℂ)
    (hT : ∀ a v, T (contragredient ρ a v) = left a (T v)) (v : HilbertDual V) :
    T v ∈ matrixBlock ρ b := by
  letI : FiniteDimensional ℂ (HilbertDual V) := MatrixBlockAction.hilbertDual_finiteDimensional
  apply mem_matrixBlock_of_orthogonal_to_other_blocks hρ
  intro p hp
  let η := classRepresentative p
  let c := representativeBasis p
  have hη := classRepresentative_irreducible p
  letI : FiniteDimensional ℂ (HilbertDual (RepresentationSpace p.dim)) :=
    MatrixBlockAction.hilbertDual_finiteDimensional
  have hne : ¬ (contragredient ρ).Equivalent (contragredient η) := fun he => hp <|
    equiv_trans (MatrixBlockAction.contragredientInvolutive ρ) (equiv_trans
      (MatrixBlockAction.contragredientEquivalent _ _ he)
      (equiv_symm (MatrixBlockAction.contragredientInvolutive η)))
  rw [← (MatrixBlockAction.columnDecomposition (b := c) hη).1]
  refine mem_orthogonal_iSup_of_copies (contragredient ρ) (contragredient η) left
    (MatrixBlockAction.contragredientIrreducible ρ hρ)
    (MatrixBlockAction.contragredientIrreducible η hη) hne T hT _ ?_ v
  intro j
  obtain ⟨D, hr, _, he⟩ := MatrixBlockAction.columnCopy (b := c) hη left hl j
  exact ⟨D, hr, he⟩

private theorem rightIntertwiner_mem [FiniteDimensional ℂ V]
    (hρ : ρ.IsIrreducible) (right : UnitaryRepresentation G (HaarL2 G ℂ))
    (hr : Specs.GeoEleven.D03.RegularIsotypes.IsRightRegular right) (T : V →L[ℂ] HaarL2 G ℂ)
    (hT : ∀ a v, T (ρ a v) = right a (T v)) (v : V) :
    T v ∈ matrixBlock ρ b := by
  apply mem_matrixBlock_of_orthogonal_to_other_blocks hρ
  intro p hp
  let η := classRepresentative p
  let c := representativeBasis p
  have hη := classRepresentative_irreducible p
  rw [← (MatrixBlockAction.rowDecomposition (b := c) hη).1]
  refine mem_orthogonal_iSup_of_copies ρ η right hρ hη hp T hT _ ?_ v
  intro i
  obtain ⟨D, hD, _, he⟩ := MatrixBlockAction.rowCopy (b := c) hη right hr i
  exact ⟨D, hD, he⟩

theorem scalarIsotypes : Specs.GeoEleven.D03.RegularIsotypes.scalarIsotypes := by
  intro G V _ _ _ _ _ _ _ _ _ _ d ρ b
  dsimp only [scalarIsotypesFor]
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  intro h left right hl hr
  constructor
  · intro hdual
    apply le_antisymm
    · exact isotypic_le_comap _ _ hdual (ContinuousLinearMap.id ℂ _) _
        (matrixBlock ρ b).closed_of_finiteDimensional
        (fun T hT v => leftIntertwiner_mem h left hl T.toContinuousLinearMap hT v)
    · rw [← (MatrixBlockAction.columnDecomposition (b := b) h).1]
      apply iSup_le
      intro j
      obtain ⟨D, hD, _, he⟩ := MatrixBlockAction.columnCopy (b := b) h left hl j
      rw [← hD]
      exact range_le_isotypic _ _ hdual D he
  · apply le_antisymm
    · exact isotypic_le_comap _ _ h (ContinuousLinearMap.id ℂ _) _
        (matrixBlock ρ b).closed_of_finiteDimensional
        (fun T hT v => rightIntertwiner_mem h right hr T.toContinuousLinearMap hT v)
    · rw [← (MatrixBlockAction.rowDecomposition (b := b) h).1]
      apply iSup_le
      intro i
      obtain ⟨D, hD, _, he⟩ := MatrixBlockAction.rowCopy (b := b) h right hr i
      rw [← hD]
      exact range_le_isotypic _ _ h D he

end Scalar


section Vector

open Specs.GeoEleven.D03.BochnerTranslations (HaarL2 continuousToL2)
open Specs.GeoEleven.D03.CompactHarmonics (continuousCoefficient)

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {n : ℕ} (c : OrthonormalBasis (Fin n) ℂ W)

local notation "μ" => Haar.compactHaar G
local notation "L₂" => HaarL2 G ℂ

private def continuousCoordinate (k : Fin n) (f : C(G, W)) : C(G, ℂ) :=
  ⟨fun g => inner ℂ (c k) (f g), (innerSL ℂ (c k)).continuous.comp f.continuous⟩

private theorem coordinate_continuousToL2 (k : Fin n) (f : C(G, W)) :
    coordinate c k (continuousToL2 G W f) =
      continuousToL2 G ℂ (continuousCoordinate c k f) := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ (c k)).coeFn_compLpL (continuousToL2 G W f),
    f.coeFn_toLp (p := 2) (𝕜 := ℂ) μ, (continuousCoordinate c k f).coeFn_toLp (p := 2) (𝕜 := ℂ) μ] with g h₁ h₂ h₃
  change (coordinate c k (continuousToL2 G W f)) g =
    (ContinuousMap.toLp 2 μ ℂ (continuousCoordinate c k f)) g
  rw [h₃]
  change (coordinate c k (continuousToL2 G W f)) g = inner ℂ (c k) (f g)
  change (coordinate c k (continuousToL2 G W f)) g =
    inner ℂ (c k) ((continuousToL2 G W f) g) at h₁
  rw [h₁]
  exact congrArg (inner ℂ (c k)) h₂

private theorem coordinate_leftRegular (leftW : UnitaryRepresentation G (HaarL2 G W))
    (left : UnitaryRepresentation G L₂) (hw : IsLeftRegular leftW) (hl : IsLeftRegular left)
    (a : G) (F : HaarL2 G W) (k : Fin n) :
    coordinate c k (leftW a F) = left a (coordinate c k F) := by
  apply (BochnerTranslations.continuousToL2_denseRange G W).induction_on (p := fun z => coordinate c k (leftW a z) = left a (coordinate c k z)) F
  · exact isClosed_eq ((coordinate c k).continuous.comp (leftW a).continuous)
      ((left a).continuous.comp (coordinate c k).continuous)
  · intro f
    rw [hw, coordinate_continuousToL2, coordinate_continuousToL2, hl]
    rfl

private def coordinateInclusion (k : Fin n) :
    L₂ →L[ℂ] HaarL2 G W :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (c k)).compLpL 2 μ

omit [SecondCountableTopology G] in
private theorem coordinate_inclusion (i j : Fin n) (F : L₂) :
    coordinate c i (coordinateInclusion c j F) = if i = j then F else 0 := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ (c i)).coeFn_compLpL (coordinateInclusion c j F),
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (c j)).coeFn_compLpL F,
    (Lp.coeFn_zero ℂ 2 μ)] with g h₁ h₂ h₀
  change (coordinate c i (coordinateInclusion c j F)) g =
    inner ℂ (c i) ((coordinateInclusion c j F) g) at h₁
  change (coordinateInclusion c j F) g = F g • c j at h₂
  rw [h₁, h₂, inner_smul_right, c.inner_eq_ite]
  split <;> simp_all

private def coordinateLinear :
    HaarL2 G W →ₗ[ℂ] PiLp 2 (fun _ : Fin n => L₂) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun k => (coordinate c k).toLinearMap)

omit [SecondCountableTopology G] in
private theorem coordinateLinear_apply (F : HaarL2 G W) (k : Fin n) :
    coordinateLinear c F k = coordinate c k F := rfl

omit [SecondCountableTopology G] in
private theorem coordinateLinear_inner (F K : HaarL2 G W) :
    ⟪coordinateLinear c F, coordinateLinear c K⟫_ℂ = ⟪F, K⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [coordinateLinear_apply, MeasureTheory.L2.inner_def]
  rw [← integral_finsetSum Finset.univ
    (fun i _ => MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (coordinate c i F) (coordinate c i K))]
  apply integral_congr_ae
  have hF := Filter.eventually_all.2
    (fun k => (innerSL ℂ (c k)).coeFn_compLpL F)
  have hK := Filter.eventually_all.2
    (fun k => (innerSL ℂ (c k)).coeFn_compLpL K)
  filter_upwards [hF, hK] with g h₁ h₂
  change ∑ k, inner ℂ ((coordinate c k F) g) ((coordinate c k K) g) = _
  simp only [coordinate, h₁, h₂]
  have h := c.repr.inner_map_map (F g) (K g)
  rw [PiLp.inner_apply] at h
  simpa only [c.repr_apply_apply, innerSL_apply_apply] using h

omit [SecondCountableTopology G] in
private theorem coordinateLinear_surjective :
    Function.Surjective (coordinateLinear (G := G) c) := by
  intro F
  refine ⟨∑ k, coordinateInclusion c k (F k), ?_⟩
  apply PiLp.ext
  intro i
  simp [coordinateLinear_apply, coordinate_inclusion]

private def coordinateIso : HaarL2 G W ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n => L₂) :=
  LinearIsometryEquiv.ofSurjective ((coordinateLinear c).isometryOfInner (coordinateLinear_inner c))
    (coordinateLinear_surjective c)

private theorem coordinateIso_apply (F : HaarL2 G W) (k : Fin n) :
    coordinateIso c F k = coordinate c k F := rfl

theorem coordinateDecomposition : Specs.GeoEleven.D03.RegularIsotypes.coordinateDecomposition := by
  intro G W _ _ _ _ _ _ _ _ _ _ n c
  exact ⟨coordinateIso c, coordinateIso_apply c, fun leftW left hw hl a F k =>
    coordinate_leftRegular c leftW left hw hl a F k⟩

private def intoCoordinate (k : Fin n) :
    L₂ →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n => L₂) :=
  ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
      (LinearMap.single ℂ (fun _ : Fin n => L₂) k)).isometryOfInner fun x y => by
    change ⟪(PiLp.single 2 k x : PiLp 2 (fun _ : Fin n => L₂)), PiLp.single 2 k y⟫_ℂ = _
    simp [PiLp.inner_apply, PiLp.single_apply, apply_ite]

omit [SecondCountableTopology G] in
private theorem intoCoordinate_apply (k i : Fin n) (F : L₂) :
    intoCoordinate k F i = if i = k then F else 0 := by
  exact PiLp.single_apply 2 L₂ k F i

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {d : ℕ} {ρ : UnitaryRepresentation G V} {b : OrthonormalBasis (Fin d) ℂ V}

private theorem continuousRepresentative (F : HaarL2 G W)
    (hF : ∀ k, coordinate c k F ∈ matrixBlock ρ b) :
    ∃! f : C(G, W), continuousToL2 G W f = F ∧
      ∀ k : Fin n, continuousCoordinate c k f ∈
        Submodule.span ℂ (Set.range fun p : Fin d × Fin d =>
          continuousCoefficient ρ b p.1 p.2) := by
  let M := Submodule.span ℂ (Set.range fun p : Fin d × Fin d =>
    continuousCoefficient ρ b p.1 p.2)
  have hM : M.map (continuousToL2 G ℂ).toLinearMap = matrixBlock ρ b := by
    dsimp only [M]
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hex (k : Fin n) : ∃ f ∈ M, continuousToL2 G ℂ f = coordinate c k F := by
    have h := hF k
    rw [← hM] at h
    exact h
  choose f hf hlf using hex
  let fW : C(G, W) :=
    ⟨fun x => c.repr.symm (WithLp.toLp 2 fun k => f k x),
      c.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => (f k).continuous))⟩
  have hc (k : Fin n) : continuousCoordinate c k fW = f k := by
    ext g
    change inner ℂ (c k) (c.repr.symm _) = f k g
    rw [← c.repr_apply_apply, c.repr.apply_symm_apply]
  have hrep : continuousToL2 G W fW = F := by
    apply (coordinateIso c).injective
    apply PiLp.ext
    intro k
    rw [coordinateIso_apply, coordinateIso_apply, coordinate_continuousToL2, hc, hlf]
  refine ⟨fW, ⟨hrep, fun k => hc k ▸ hf k⟩, ?_⟩
  intro f' hf'
  exact BochnerTranslations.continuousToL2_injective G W (hf'.1.trans hrep.symm)

theorem vectorIsotype : Specs.GeoEleven.D03.RegularIsotypes.vectorIsotype := by
  classical
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ d n ρ b c
  dsimp only [vectorIsotypeFor]
  letI : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  letI : FiniteDimensional ℂ W := c.toBasis.finiteDimensional_of_finite
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  intro hρ hdual leftW hw
  let left : UnitaryRepresentation G (HaarL2 G ℂ) := BochnerTranslations.leftRegular
  have hl : IsLeftRegular left := BochnerTranslations.leftRegular_continuousToL2
  let S := isotypicSubspace leftW (contragredient ρ) hdual
  let U := coordinateIso (G := G) c
  let J (k : Fin n) : HaarL2 G ℂ →ₗᵢ[ℂ] HaarL2 G W :=
    U.symm.toLinearIsometry.comp (intoCoordinate k)
  have hJ (i k : Fin n) (f : HaarL2 G ℂ) :
      coordinate c i (J k f) = if i = k then f else 0 := by
    change U (U.symm (intoCoordinate k f)) i = _
    rw [U.apply_symm_apply, intoCoordinate_apply]
  have hJe (k : Fin n) (a : G) (f : HaarL2 G ℂ) :
      J k (left a f) = leftW a (J k f) := by
    apply U.injective
    apply PiLp.ext
    intro i
    change coordinate c i (J k (left a f)) = coordinate c i (leftW a (J k f))
    rw [coordinate_leftRegular c leftW left hw hl a, hJ, hJ]
    split <;> simp_all
  have hex (j : Fin d) := MatrixBlockAction.columnCopy (b := b) hρ left hl j
  choose D hD _ hDe using hex
  let T (p : Fin d × Fin n) := (J p.2).comp (D p.1)
  have hTe (p : Fin d × Fin n) (a : G) (v : HilbertDual V) :
      T p (contragredient ρ a v) = leftW a (T p v) := by
    change J p.2 (D p.1 (contragredient ρ a v)) = leftW a (J p.2 (D p.1 v))
    rw [hDe, hJe]
  let M := ⨆ p, (T p).toLinearMap.range
  have hMS : M ≤ S :=
    iSup_le fun p => range_le_isotypic (contragredient ρ) leftW hdual (T p) (hTe p)
  have hM (F : HaarL2 G W) (hF : ∀ k, coordinate c k F ∈ matrixBlock ρ b) : F ∈ M := by
    have hsum : (∑ k, J k (coordinate c k F)) = F := by
      apply U.injective
      apply PiLp.ext
      intro i
      change coordinate c i (∑ k, J k (coordinate c k F)) = coordinate c i F
      rw [map_sum]
      simp [hJ]
    rw [← hsum]
    apply Submodule.sum_mem
    intro k _
    have hmap : (matrixBlock ρ b).map (J k).toLinearMap ≤ M := by
      rw [← (MatrixBlockAction.columnDecomposition (b := b) hρ).1, Submodule.map_iSup]
      apply iSup_le
      intro j
      rw [← hD j, ← LinearMap.range_comp]
      exact le_iSup (fun p => (T p).toLinearMap.range) (j, k)
    exact hmap ⟨_, hF k, rfl⟩
  have hcoord (F : HaarL2 G W) (hF : F ∈ S) (k : Fin n) :
      coordinate c k F ∈ matrixBlock ρ b := by
    refine isotypic_le_comap _ _ hdual (coordinate c k) _
      (matrixBlock ρ b).closed_of_finiteDimensional ?_ hF
    intro E hE v
    let L := (coordinate c k).comp E.toContinuousLinearMap
    exact leftIntertwiner_mem hρ left hl L (fun a v => by
      change coordinate c k (E (contragredient ρ a v)) = left a (coordinate c k (E v))
      rw [hE, coordinate_leftRegular c leftW left hw hl]) v
  have hEq : M = S := le_antisymm hMS (fun F hF => hM F (hcoord F hF))
  refine ⟨fun F => ⟨hcoord F, fun hF => hMS (hM F hF)⟩, ⟨T, hTe, hEq, ?_⟩, ?_, ?_⟩
  · intro p q hpq
    rintro _ ⟨v, rfl⟩
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨w, rfl⟩
    rw [← U.inner_map_map]
    change ⟪U (J q.2 (D q.1 w)), U (J p.2 (D p.1 v))⟫_ℂ = 0
    change ⟪U (U.symm (intoCoordinate q.2 (D q.1 w))),
      U (U.symm (intoCoordinate p.2 (D p.1 v)))⟫_ℂ = 0
    rw [U.apply_symm_apply, U.apply_symm_apply]
    by_cases h : p.2 = q.2
    · have h' : p.1 ≠ q.1 := fun he => hpq (Prod.ext he h)
      have hz : ⟪D q.1 w, D p.1 v⟫_ℂ = 0 := by
        apply Submodule.inner_right_of_mem_orthogonal (K := columnBlock ρ b q.1)
        · exact hD q.1 ▸ (show D q.1 w ∈ (D q.1).toLinearMap.range from ⟨w, rfl⟩)
        · exact (MatrixBlockAction.columnDecomposition (b := b) hρ).2 h'
            (hD p.1 ▸ (show D p.1 v ∈ (D p.1).toLinearMap.range from ⟨v, rfl⟩))
      rw [h, (intoCoordinate q.2).inner_map_map]
      exact hz
    · rw [PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [intoCoordinate_apply, intoCoordinate_apply]
      by_cases hi : i = p.2
      · simp [hi, h]
      · simp [hi]
  · change FiniteDimensional ℂ S
    rw [← hEq]
    letI : FiniteDimensional ℂ (HilbertDual V) := MatrixBlockAction.hilbertDual_finiteDimensional
    dsimp only [M]
    infer_instance
  · intro F hF
    exact continuousRepresentative c F (hcoord F hF)

end Vector
end
end GeoEleven.D03.RegularIsotypes
