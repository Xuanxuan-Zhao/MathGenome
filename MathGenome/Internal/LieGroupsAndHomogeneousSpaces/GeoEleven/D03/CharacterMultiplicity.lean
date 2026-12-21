import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CharacterMultiplicity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur
import Batteries.Tactic.OpenPrivate
import Mathlib.RepresentationTheory.Character
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open scoped ComplexConjugate DirectSum

namespace GeoEleven.D03.CharacterMultiplicity

open MeasureTheory AN06.Groups
open Specs.GeoEleven.D03.CharacterMultiplicity

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

section Averaging

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

/-- The trace of the Haar average is the dimension of the fixed subspace. -/
private theorem averageCharacter (ρ : ContinuousRepresentation G X) :
    (∫ g, ρ.toRepresentation.character g ∂compactHaarMeasure G) =
      (Module.finrank ℂ ρ.toRepresentation.invariants : ℂ) := by
  let μ := compactHaarMeasure G
  let : CompleteSpace X := FiniteDimensional.complete ℂ X
  let : IsProbabilityMeasure μ := Haar.compactHaar_probability G
  let : μ.IsHaarMeasure := Haar.compactHaar_isHaarMeasure G
  let A (g : G) : X →L[ℂ] X := (ρ g).toContinuousLinearMap
  have hA : Continuous A := continuous_clm_apply.mpr ρ.continuous_orbit
  have hi : Integrable A μ := integrableOn_univ.mp (hA.continuousOn.integrableOn_compact isCompact_univ)
  let P : X →L[ℂ] X := ∫ g, A g ∂μ
  have hP (x : X) : P x = ∫ g, ρ g x ∂μ :=
    ((ContinuousLinearMap.apply ℂ X x).integral_comp_comm hi).symm
  have hp : LinearMap.IsProj ρ.toRepresentation.invariants P.toLinearMap := by
    constructor
    · intro x g
      change A g (P x) = P x
      rw [hP, ← (A g).integral_comp_comm (show Integrable (fun t => ρ t x) μ from
        (ContinuousLinearMap.apply ℂ X x).integrable_comp hi)]
      simpa only [map_mul, Module.End.mul_apply, A, LinearMap.coe_toContinuousLinearMap'] using
        (integral_mul_left_eq_self (μ := μ) (fun t => ρ.toRepresentation t x) g)
    · intro x hx
      change P x = x
      rw [hP]
      simp only [show ∀ g, ρ g x = x from hx, integral_const, probReal_univ, one_smul]
  let e : (X →ₗ[ℂ] X) ≃ₗ[ℂ] (X →L[ℂ] X) := LinearMap.toContinuousLinearMap
  let tr : (X →L[ℂ] X) →L[ℂ] ℂ :=
    (LinearMap.trace ℂ X ∘ₗ e.symm.toLinearMap).toContinuousLinearMap
  calc
    _ = tr P := tr.integral_comp_comm hi
    _ = _ := hp.trace

end Averaging

section Unitary

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem unitaryCharInv (ρ : UnitaryRepresentation G V) (g : G) :
    (unitaryToRepresentation ρ).character g⁻¹ =
      conj ((unitaryToRepresentation ρ).character g) := by
  let b := stdOrthonormalBasis ℂ V
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b.toBasis,
    Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (b i) (ρ g⁻¹ (b i)) = conj (inner ℂ (b i) (ρ g (b i)))
  have hinv : ρ g (ρ g⁻¹ (b i)) = b i := by
    change ((ρ g) * (ρ g⁻¹)) (b i) = b i
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← (ρ g).inner_map_map, hinv]
  exact (inner_conj_symm _ _).symm

private theorem unitaryHomFinrankIntegral (ρ : UnitaryRepresentation G V)
    (σ : UnitaryRepresentation G W) :
    (Module.finrank ℂ (Hom (unitaryToRepresentation ρ) (unitaryToRepresentation σ)) : ℂ) =
      ∫ g, (unitaryToRepresentation σ).character g *
        conj ((unitaryToRepresentation ρ).character g) ∂compactHaarMeasure G := by
  -- Use the operator norm on the space of maps to take the Haar average.
  let a := Representation.linHom (unitaryToRepresentation ρ) (unitaryToRepresentation σ)
  let e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →L[ℂ] W) := LinearMap.toContinuousLinearMap
  let c : Representation ℂ G (V →L[ℂ] W) := e.conjRingEquiv.toMonoidHom.comp a
  let f : a.Equiv c := Representation.Equiv.mk e (fun _ => by ext; rfl)
  have hc (T : V →L[ℂ] W) : Continuous fun g => c g T := by
    apply continuous_clm_apply.mpr
    intro v
    change Continuous fun g => σ g (T (ρ g⁻¹ v))
    have hs : Continuous fun g => (σ g).toContinuousLinearEquiv.toContinuousLinearMap :=
      continuous_clm_apply.mpr σ.continuous_orbit
    exact hs.clm_apply (T.continuous.comp ((ρ.continuous_orbit v).comp continuous_inv))
  let fixed : a.invariants ≃ₗ[ℂ] c.invariants :=
    e.submoduleMap a.invariants |>.trans (LinearEquiv.ofEq _ _ (by
      ext T
      change (∃ S ∈ a.invariants, e S = T) ↔ T ∈ c.invariants
      constructor
      · rintro ⟨S, hS, rfl⟩ g
        change e (a g S) = e S
        rw [hS g]
      · intro hT
        refine ⟨e.symm T, fun g => e.injective ?_, e.apply_symm_apply T⟩
        exact (hT g).trans (e.apply_symm_apply T).symm))
  have hdim := (Representation.invariantsEquivIntertwiningMap
    (unitaryToRepresentation ρ) (unitaryToRepresentation σ)).finrank_eq
  rw [← hdim, fixed.finrank_eq, ← averageCharacter (⟨c, hc⟩ : ContinuousRepresentation G _),
    show c.character = a.character from (Representation.char_iso f).symm]
  congr 1
  funext g
  rw [Representation.char_linHom, unitaryCharInv, mul_comm]

end Unitary

section Algebraic

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

variable {V W V' W' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {ρ' : Representation ℂ G V'} {σ' : Representation ℂ G W'}

private def asEquiv (e : Specs.GeoEleven.D03.ComplexActions.RepresentationEquiv ρ σ) : ρ.Equiv σ :=
  Representation.Equiv.mk e.val (fun g => LinearMap.ext (e.property g))

private def homCongr (e : ρ.Equiv ρ') (f : σ.Equiv σ') :
    Hom ρ σ ≃ₗ[ℂ] Hom ρ' σ' where
  toFun T := f.toIntertwiningMap.comp (T.comp e.symm.toIntertwiningMap)
  invFun T := f.symm.toIntertwiningMap.comp (T.comp e.toIntertwiningMap)
  left_inv T := by ext v; simp
  right_inv T := by ext v; simp
  map_add' S T := by ext v; simp
  map_smul' c T := by ext v; simp

private theorem irreducibleHomFinrank [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    Module.finrank ℂ (Hom ρ σ) =
      @ite ℕ (Nonempty (Specs.GeoEleven.D03.ComplexActions.RepresentationEquiv ρ σ))
        (Classical.propDecidable _) 1 0 := by
  classical
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [← (homCongr (Representation.Equiv.refl ρ) (asEquiv e)).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · have hzero (T : Hom ρ σ) : T = 0 := by
      by_contra hn
      let e := T.ofBijective (GeoEleven.D03.intertwinerBijective ρ σ T hn)
      exact h ⟨⟨e.toLinearEquiv, T.isIntertwining⟩⟩
    let : Subsingleton (Hom ρ σ) := ⟨fun S T => (hzero S).trans (hzero T).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Algebraic

open private nonempty_hermitianForm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization

omit [MeasurableSpace G] [BorelSpace G] in
private theorem unitaryRealization {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    [FiniteDimensional ℂ V] (ρ : ContinuousRepresentation G V) :
    ∃ σ : UnitaryRepresentation G (RepresentationSpace (Module.finrank ℂ V)),
      Nonempty (ρ.toRepresentation.Equiv (unitaryToRepresentation σ)) := by
  obtain ⟨b⟩ := nonempty_hermitianForm V
  obtain ⟨_, e, σ, _, _, he, _, _⟩ := Unitarization.averagedUnitarySplitting ρ b
  exact ⟨σ, ⟨Representation.Equiv.mk e.toLinearEquiv (fun g => LinearMap.ext (he g))⟩⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem characterContinuous {V : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (ρ : ContinuousRepresentation G V) : Continuous ρ.toRepresentation.character := by
  let b := Module.finBasis ℂ V
  change Continuous fun g => LinearMap.trace ℂ V (ρ g)
  simp only [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.diag, LinearMap.toMatrix_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional).comp (ρ.continuous_orbit (b i))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem characterDirectSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, FiniteDimensional ℂ (U i)] (ρ : ∀ i, Representation ℂ G (U i)) (g : G) :
    (Representation.directSum ρ).character g = ∑ i, (ρ i).character g := by
  classical
  let b := fun i => Module.finBasis ℂ (U i)
  let B : Module.Basis (Σ i, Fin (Module.finrank ℂ (U i))) ℂ (⨁ i, U i) :=
    DFinsupp.basis b
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace,
    Matrix.diag, LinearMap.toMatrix_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_eq_matrix_trace ℂ (b i)]
  apply Finset.sum_congr rfl
  intro j _
  have hb : B ⟨i, j⟩ = DFinsupp.single i (b i j) := by
    apply B.repr.injective
    apply (sigmaFinsuppLequivDFinsupp ℂ).injective
    simp [B, DFinsupp.basis, DFinsupp.mapRange.linearEquiv_apply,
      sigmaFinsuppEquivDFinsupp_single]
  rw [hb]
  change (b i).repr
    (DirectSum.lmap (fun k => ρ k g) (DFinsupp.single i (b i j)) i) j = _
  rw [DirectSum.lmap_apply, DFinsupp.single_eq_same, Matrix.diag, LinearMap.toMatrix_apply]

theorem homFinrank : homFinrankProp := by
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ
  obtain ⟨ρ', ⟨e⟩⟩ := unitaryRealization ρ
  obtain ⟨σ', ⟨f⟩⟩ := unitaryRealization σ
  change _ = ∫ g, σ.toRepresentation.character g * conj (ρ.toRepresentation.character g)
    ∂compactHaarMeasure G
  rw [(homCongr e f).finrank_eq, Representation.char_iso e, Representation.char_iso f]
  exact unitaryHomFinrankIntegral ρ' σ'

theorem irreducibleMultiplicity : irreducibleMultiplicityProp := by
  intro G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ _ ι _ _ U _ _ _ _ _ _ _ τ _ e
  classical
  let μ := compactHaarMeasure G
  let : IsProbabilityMeasure μ := Haar.compactHaar_probability G
  change _ = ∫ g, σ.toRepresentation.character g * conj (ρ.toRepresentation.character g) ∂μ
  rw [Representation.char_iso (asEquiv e)]
  simp_rw [characterDirectSum, Finset.sum_mul]
  rw [integral_finsetSum]
  · have h (i : ι) :
        (∫ g, (τ i).toRepresentation.character g * conj (ρ.toRepresentation.character g) ∂μ) =
        if Nonempty (Specs.GeoEleven.D03.ComplexActions.RepresentationEquiv ρ.toRepresentation (τ i).toRepresentation)
          then (1 : ℂ) else 0 := by
      calc
        _ = (Module.finrank ℂ (Hom ρ.toRepresentation (τ i).toRepresentation) : ℂ) :=
          (homFinrank ρ (τ i)).symm
        _ = _ := by
          rw [irreducibleHomFinrank]
          split <;> simp
    simp_rw [h]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro i _
    exact integrableOn_univ.mp (((characterContinuous (τ i)).mul
      (Complex.continuous_conj.comp (characterContinuous ρ))).continuousOn.integrableOn_compact
        isCompact_univ)


end

end GeoEleven.D03.CharacterMultiplicity
