import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylRegularStabilizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusCentralizer
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.WeylRegularStabilizer

open Specs.GeoEleven.C05.WeylRegularStabilizer
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open LieAlgebrasAndRepresentations.RealForms (tensorRe)
open Exponential (exp gamma)

@[inherit_doc IsRootRegularValue]
def IsRootRegular : IsRootRegularType := @IsRootRegularValue

theorem adjointStabilizer_eq_centralizer : adjointStabilizer_eq_centralizerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ Y
  let I := 𝓘(ℝ, E)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ext g
  change adjointLinear (E := E) g Y = Y ↔
    g ∈ Subgroup.centralizer (closure (Set.range fun t : ℝ => exp (E := E) (t • Y)))
  let c : G →* G := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff I I ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hmap (t : ℝ) : c (exp (E := E) (t • Y)) =
      exp (E := E) (t • adjointLinear (E := E) g Y) := by
    have h := Exponential.map_exp (E := E) (F := E) c hc (t • Y)
    change c (exp (t • Y)) = exp (groupHomDifferential c (t • Y)) at h
    rw [groupHomDifferential_apply] at h
    change c (exp (t • Y)) = exp (E := E) (adjointLinear (E := E) g (t • Y)) at h
    erw [(adjointLinear (E := E) g).map_smul t (show E from Y)] at h
    exact h
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    have hcClosed : IsClosed (Subgroup.centralizer ({g} : Set G) : Set G) :=
      Set.isClosed_centralizer _
    have hSubset : closure (Set.range fun t : ℝ => exp (E := E) (t • Y)) ⊆
        (Subgroup.centralizer ({g} : Set G) : Set G) := by
      apply closure_minimal _ hcClosed
      rintro x ⟨t, rfl⟩
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      have he := hmap t
      erw [hg] at he
      change g * exp (E := E) (t • Y) * g⁻¹ = exp (E := E) (t • Y) at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mp (hSubset hx)
  · intro hg
    let Z : TangentSpace I (1 : G) := adjointLinear (E := E) g Y
    have he : gamma Z = gamma Y := by
      funext t
      calc
        gamma Z t = exp (t • Z) := Exponential.gamma_eq_exp_smul Z t
        _ = c (exp (E := E) (t • Y)) := (hmap t).symm
        _ = exp (E := E) (t • Y) :=
          mul_inv_eq_iff_eq_mul.mpr (hg _ (subset_closure (Set.mem_range_self t))).symm
        _ = gamma Y t := (Exponential.gamma_eq_exp_smul Y t).symm
    have h₁ := (Exponential.gamma_hasInitialVelocity Z).2.2.2
    rw [he] at h₁
    exact h₁.symm.trans (Exponential.gamma_hasInitialVelocity Y).2.2.2

private theorem ofReal_injective {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    Function.Injective (ofReal L) := by
  intro x y h
  change (1 : ℂ) ⊗ₜ[ℝ] x = (1 : ℂ) ⊗ₜ[ℝ] y at h
  simpa using congrArg (tensorRe L) h

private theorem bracket_coord {L ι : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis ι ℂ (space L)) (x : L) (weight : ι → ℂ)
    (h : ∀ i, ⁅ofReal L x, b i⁆ = weight i • b i) (i : ι) (v : space L) :
    b.repr ⁅ofReal L x, v⁆ i = weight i * b.repr v i := by
  classical
  have he : (b.coord i).comp (LieAlgebra.ad ℂ (space L) (ofReal L x)) =
      weight i • b.coord i := by
    apply b.ext
    intro j
    change b.coord i ⁅ofReal L x, b j⁆ = weight i • b.coord i (b j)
    rw [h j, map_smul]
    change weight j • b.repr (b j) i = weight i • b.repr (b j) i
    rw [b.repr_self_apply]
    split
    · rename_i hji
      rw [hji]
    · simp
  exact DFunLike.congr_fun he v

open private differential_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem regular_lieCentralizer
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G) (hT : IsMaximalTorus T) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ A : LieSubalgebra ℝ L, (A : Set L) = Specs.GeoEleven.ClosedDirections.directionsValue T →
    ∀ Y : A, IsRootRegular A Y →
    ∀ X : L, ⁅X, (Y : L)⁆ = 0 ↔ X ∈ A := by
  classical
  dsimp only
  intro A hA Y hY X
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨B, hB, hcentral, _⟩ := maximalTorus_lieCentralizer (E := E) T hT
  have hBA : B = A := SetLike.coe_injective (hB.trans hA.symm)
  subst B
  refine ⟨fun hX => (hcentral X).mp ?_, fun hX => (hcentral X).mpr hX Y Y.property⟩
  obtain ⟨B, hB, _, _, _, _, _, _, atlas, instG, hemb, e, _, _, _, _, core, _, ρ,
    _, hSmooth, hDerivative, _, _, _, _⟩ := AdjointWeights.adjointWeights (E := E) T hT
  have hBA : B = A := SetLike.coe_injective (hB.trans hA.symm)
  subst B
  let F : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F T := atlas
  letI : LieGroup 𝓘(ℝ, F) ∞ T := instG
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : SecondCountableTopology T := hemb.2.secondCountableTopology
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  let C := space L
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  letI : FiniteDimensional ℂ C := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  obtain ⟨basis, χ, hχ⟩ := TorusWeightDecomposition.exists_weightBasis (E := F) ρ hSmooth
  let b := basis.toBasis
  let W := characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)
  let α (ψ : SmoothCharacterValue F T) : A →ₗ[ℝ] ℂ :=
    (characterDifferentialValue ψ).toLinearMap.comp e.symm.toLinearMap
  have hWeight (ψ : SmoothCharacterValue F T) {v : C} (hv : v ∈ W ψ) (z : A) :
      ⁅ofReal L (z : L), v⁆ = α ψ z • v := by
    have hd := (TorusWeightDecomposition.mem_weightSpace_iff_derived
      (E := F) ρ hSmooth ψ v).mp hv (e.symm z)
    rw [hDerivative, e.apply_symm_apply] at hd
    exact hd
  have hEigen (z : A) (i : Fin (Module.finrank ℂ C)) :
      ⁅ofReal L (z : L), b i⁆ = α (χ i) z • b i :=
    hWeight (χ i) (hχ i) z
  have hZeroDiff : characterDifferentialValue (0 : SmoothCharacterValue F T) = 0 := by
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (fun _ : T => (1 : ℂ)) (1 : T) = 0
    rw [mfderiv_const]
  have hFormZero (ψ : SmoothCharacterValue F T) : α ψ = 0 ↔ ψ = 0 := by
    constructor
    · intro hp
      apply differential_injective (E := F)
      change characterDifferentialValue ψ = characterDifferentialValue 0
      rw [hZeroDiff]
      ext x
      have hx := DFunLike.congr_fun hp (e x)
      change characterDifferentialValue ψ (e.symm (e x)) = 0 at hx
      simpa only [LinearEquiv.symm_apply_apply, zero_apply] using hx
    · rintro rfl
      simp [α, hZeroDiff]
  -- A nonzero joint eigenvector has a nonzero coefficient in the character
  -- basis. Comparing that coefficient for every torus direction identifies
  -- its eigenvalue form with the differential of that character.
  have hRootForms (η : A →ₗ[ℝ] ℂ) :
      (η ≠ 0 ∧ ∃ v : C, v ≠ 0 ∧ ∀ z : A, ⁅ofReal L (z : L), v⁆ = η z • v) ↔
        ∃ ψ : SmoothCharacterValue F T, ψ ≠ 0 ∧ W ψ ≠ ⊥ ∧ η = α ψ := by
    constructor
    · rintro ⟨hη, v, hv, hEig⟩
      have hSupport : ∃ i, b.repr v i ≠ 0 := by
        by_contra! h
        apply hv
        apply b.repr.injective
        ext i
        simpa only [map_zero, Finsupp.zero_apply] using h i
      obtain ⟨i, hi⟩ := hSupport
      have heq : η = α (χ i) := by
        ext z
        apply mul_right_cancel₀ hi
        have hc := bracket_coord b (z : L) (fun j => α (χ j) z) (hEigen z) i v
        rw [hEig z] at hc
        simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using hc
      refine ⟨χ i, ?_, ?_, heq⟩
      · exact fun h => hη (heq.trans ((hFormZero _).mpr h))
      · exact (Submodule.ne_bot_iff (W (χ i))).mpr ⟨b i, hχ i, b.ne_zero i⟩
    · rintro ⟨ψ, hψ, hW, rfl⟩
      obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff (W ψ)).mp hW
      exact ⟨fun h => hψ ((hFormZero ψ).mp h), v, hv₀, fun z => hWeight ψ hv z⟩
  have hRegular : ∀ ψ, ψ ≠ 0 → W ψ ≠ ⊥ → α ψ Y ≠ 0 := by
    intro ψ hψ hW
    obtain ⟨hα, hVec⟩ := (hRootForms (α ψ)).mpr ⟨ψ, hψ, hW, rfl⟩
    exact hY (α ψ) hα hVec
  have hZero : ⁅ofReal L (Y : L), ofReal L X⁆ = 0 := by
    rw [← (ofReal L).map_lie, ← lie_skew (Y : L) X, hX, neg_zero, map_zero]
  intro z hz
  have hbracket : ⁅ofReal L z, ofReal L X⁆ = 0 := by
    apply b.repr.injective
    ext i
    rw [bracket_coord b z (fun j => α (χ j) ⟨z, hz⟩) (hEigen ⟨z, hz⟩), map_zero, Finsupp.zero_apply]
    by_cases ha : α (χ i) = 0
    · simp [ha]
    · have hψ : χ i ≠ 0 := fun h => ha ((hFormZero _).mpr h)
      have hW := (Submodule.ne_bot_iff (W (χ i))).mpr ⟨b i, hχ i, b.ne_zero i⟩
      have hα := hRegular _ hψ hW
      have hcoef := bracket_coord b (Y : L) (fun j => α (χ j) Y) (hEigen Y) i (ofReal L X)
      rw [hZero, map_zero, Finsupp.zero_apply] at hcoef
      rw [(mul_eq_zero.mp hcoef.symm).resolve_left hα, mul_zero]
  have hh : ⁅z, X⁆ = 0 := ofReal_injective (by rw [(ofReal L).map_lie, map_zero, hbracket])
  rw [← lie_skew, hh, neg_zero]

open private torus_and_element_le_torus torus_le_centralizer from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusCentralizer
open private adjoint_curve_hasDerivAt from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedDirections

set_option backward.isDefEq.respectTransparency false in
theorem regularStabilizer : regularStabilizerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT A hA Y hY
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hLie := regular_lieCentralizer (E := E) T hT A hA Y hY
  refine ⟨hLie, ?_⟩
  let γ := gamma (E := E) (G := G) (Y : L)
  have hγ := Exponential.gamma_hasInitialVelocity (E := E) (G := G) (Y : L)
  let f : Multiplicative ℝ →* G :=
    { toFun := fun t => γ t.toAdd
      map_one' := hγ.2.1
      map_mul' := fun s t => hγ.2.2.1 s.toAdd t.toAdd }
  let S := f.range.topologicalClosure
  have hRange : (f.range : Set G) = Set.range (fun t : ℝ => exp (E := E) (t • (Y : L))) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.toAdd, (Exponential.gamma_eq_exp_smul (Y : L) t.toAdd).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Multiplicative.ofAdd t, Exponential.gamma_eq_exp_smul (Y : L) t⟩
  have hS : IsTorus S := by
    apply isTorus_topologicalClosure
    · rw [hRange]
      exact isConnected_range ((Exponential.contMDiff_exp (E := E) (G := G)).continuous.comp
        (continuous_id.smul continuous_const))
    · rintro ⟨x, ⟨u, rfl⟩⟩ ⟨y, ⟨v, rfl⟩⟩
      exact Subtype.ext ((f.map_mul u v).symm.trans ((congrArg f (mul_comm u v)).trans (f.map_mul v u)))
  have hST : S ≤ T := by
    apply Subgroup.topologicalClosure_minimal f.range
    · intro x hx
      change x ∈ (f.range : Set G) at hx
      rw [hRange] at hx
      obtain ⟨t, rfl⟩ := hx
      have hYDir : (Y : L) ∈ Specs.GeoEleven.ClosedDirections.directionsValue T := by
        rw [← hA]
        exact Y.property
      exact hYDir t
    · exact hT.1.1.isClosed
  let H := Subgroup.centralizer (S : Set G)
  have hH : {g : G | adjointLinear (E := E) g (show E from (Y : L)) = (show E from (Y : L))} =
      (H : Set G) := by
    exact (adjointStabilizer_eq_centralizer (E := E) (Y : L)).trans
      (congrArg (fun s : Set G => (Subgroup.centralizer (closure s) : Set G)) hRange.symm)
  change {g : G | adjointLinear (E := E) g (show E from (Y : L)) = (show E from (Y : L))} = _
  rw [hH]
  -- Differentiating the fixed-vector condition along exponential curves in H
  -- puts all its exponential directions in the Lie centralizer.
  have hDir : Specs.GeoEleven.ClosedDirections.directionsValue H ⊆ (A : Set L) := by
    intro X hX
    apply (hLie X).mp
    have hconst : (fun t : ℝ => adjointLinear (E := E) (gamma X t) (Y : L)) =
        fun _ => (show E from (Y : L)) := by
      funext t
      have hm : gamma X t ∈ (H : Set G) := by
        erw [Exponential.gamma_eq_exp_smul X t]
        exact hX t
      exact (Set.ext_iff.mp hH _).mpr hm
    have hd := adjoint_curve_hasDerivAt X (Y : L)
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const 0 (show E from (Y : L)))
  apply Set.Subset.antisymm _ (torus_le_centralizer hT.1 hST)
  intro g hg
  -- Every centralizing element lies in a torus that contains S.
  obtain ⟨U, hU, hSU, hgU⟩ := torus_and_element_le_torus (E := E) S hS g hg
  have hUH : U ≤ H := torus_le_centralizer hU hSU
  obtain ⟨B, hB, _, hUExp⟩ := torus_eq_exp_lieSubalgebra (E := E) U hU
  change g ∈ (U : Set G) at hgU
  rw [hUExp] at hgU
  obtain ⟨X, hX, rfl⟩ := hgU
  have hXB : X ∈ Specs.GeoEleven.ClosedDirections.directionsValue U := by
    rw [← hB]
    exact hX
  have hXA : X ∈ (A : Set L) := hDir fun t => hUH (hXB t)
  have hXT : X ∈ Specs.GeoEleven.ClosedDirections.directionsValue T := by
    rwa [← hA]
  change exp (E := E) X ∈ T
  have hm := hXT (1 : ℝ)
  erw [one_smul] at hm
  exact hm

end GeoEleven.C05.WeylRegularStabilizer
