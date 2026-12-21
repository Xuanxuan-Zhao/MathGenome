import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ClassFunctionBasis
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CharacterProjection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHarmonics

namespace GeoEleven.D03.ClassFunctionBasis

open AN06.Groups
open AN06.Groups.Haar (compactHaar)
open MeasureTheory
open Specs.GeoEleven.D03.ComplexActions
open Specs.GeoEleven.D03.BochnerTranslations (HaarL2 continuousToL2)
open Specs.GeoEleven.D03.FixedProjection (fixedSubmodule fixedProjection)
open Specs.GeoEleven.D03.CompactHarmonics (continuousCoefficient)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

private theorem toL2_ae (f : C(G, ℂ)) :
    (continuousToL2 G ℂ f : G → ℂ) =ᵐ[compactHaar G] f :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (compactHaar G) f

private theorem inner_toL2 (f h : C(G, ℂ)) :
    ⟪continuousToL2 G ℂ f, continuousToL2 G ℂ h⟫_ℂ =
      ∫ g, h g * conj (f g) ∂compactHaarMeasure G := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toL2_ae f, toL2_ae h] with g hf hh
  rw [hf, hh]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]

private def continuousCharacter (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V) : C(G, ℂ) :=
  ∑ i, continuousCoefficient ρ b i i

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
private theorem continuousCharacter_apply (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V) (g : G) :
    continuousCharacter ρ b g = character (unitaryToRepresentation ρ) g := by
  change (∑ i, continuousCoefficient ρ b i i) g =
    LinearMap.trace ℂ V ((Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentation ρ) g)
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  change ⟪b i, ρ g (b i)⟫_ℂ = b.repr (ρ g (b i)) i
  rw [b.repr_apply_apply]

private theorem project_coefficient (U : UnitaryRepresentation G (HaarL2 G ℂ))
    (hU : CharacterProjection.IsConjugationRepresentation U)
    (ρ : UnitaryRepresentation G V) (hρ : ρ.IsIrreducible)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    (i j : Fin (Module.finrank ℂ V)) :
    fixedProjection U (continuousToL2 G ℂ (continuousCoefficient ρ b i j)) =
      (if i = j then (Module.finrank ℂ V : ℂ)⁻¹ else 0) •
        continuousToL2 G ℂ (continuousCharacter ρ b) := by
  classical
  obtain ⟨F, hF, hproj⟩ :=
    CharacterProjection.conjugationProjection_coefficient U hU ρ hρ b i j
  change fixedProjection U (continuousToL2 G ℂ (continuousCoefficient ρ b i j)) =
    continuousToL2 G ℂ F at hproj
  rw [hproj, ← map_smul]
  congr 1
  ext g
  rw [hF, ContinuousMap.smul_apply, continuousCharacter_apply]
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 650000 in
theorem characterHilbertBasis :
    Specs.GeoEleven.D03.ClassFunctionBasis.characterHilbertBasis := by
  classical
  intro G _ _ _ _ _ _ _ _ U hU V _ _ _ ρ hρ
  let d (p : UnitaryDual G) := Module.finrank ℂ (V p)
  let b (p : UnitaryDual G) : OrthonormalBasis (Fin (d p)) ℂ (V p) :=
    stdOrthonormalBasis ℂ (V p)
  obtain ⟨B₀, hB₀⟩ := CompactHarmonics.hilbertBasis G V d ρ b hρ
  let B : HilbertBasis (Σ p : UnitaryDual G, Fin (d p) × Fin (d p)) ℂ (HaarL2 G ℂ) := B₀
  have hB (p : UnitaryDual G) (i j : Fin (d p)) :
      B ⟨p, i, j⟩ = continuousToL2 G ℂ
        ((Real.sqrt (d p : ℝ) : ℂ) • continuousCoefficient (ρ p) (b p) i j) :=
    hB₀ ⟨p, i, j⟩
  have hirr (p : UnitaryDual G) : (ρ p).IsIrreducible := by
    obtain ⟨e, he⟩ := hρ p
    exact (show UnitarilyEquivalent p.representation.act (fun g x => ρ p g x) from
      ⟨e.symm, fun g x => e.injective (by simp only [e.apply_symm_apply, he])⟩).isIrreducible
        p.representation_irreducible
  have hd (p : UnitaryDual G) : 0 < d p := by
    let : Nontrivial (V p) := (hirr p).1
    exact Module.finrank_pos
  let K := (fixedSubmodule U).toSubmodule
  let : CompleteSpace K := (fixedSubmodule U).isClosed.completeSpace_coe
  let P : HaarL2 G ℂ →L[ℂ] K := K.orthogonalProjectionOnto
  let χ (p : UnitaryDual G) := continuousToL2 G ℂ (continuousCharacter (ρ p) (b p))
  have hP (p : UnitaryDual G) (i j : Fin (d p)) :
      (P (continuousToL2 G ℂ (continuousCoefficient (ρ p) (b p) i j)) : HaarL2 G ℂ) =
        (if i = j then (d p : ℂ)⁻¹ else 0) • χ p :=
    project_coefficient U hU (ρ p) (hirr p) (b p) i j
  have hχ (p : UnitaryDual G) : χ p ∈ K := by
    let i : Fin (d p) := ⟨0, hd p⟩
    have hx := (P (continuousToL2 G ℂ (continuousCoefficient (ρ p) (b p) i i))).property
    rw [hP, ite_eq_left rfl] at hx
    have hdim : (d p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd p).ne'
    simpa only [smul_smul, mul_inv_cancel₀ hdim, one_smul] using K.smul_mem (d p : ℂ) hx
  let X (p : UnitaryDual G) : K := ⟨χ p, hχ p⟩
  have ho : Orthonormal ℂ X := by
    rw [orthonormal_iff_ite]
    intro p q
    change inner ℂ (χ p) (χ q) = _
    simp only [χ, continuousCharacter, map_sum, sum_inner, inner_sum, inner_toL2]
    by_cases hpq : p = q
    · subst q
      simp_rw [CompactHarmonics.selfOrthogonality G (ρ p) (hirr p) (b p), and_self]
      have hdim : (d p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd p).ne'
      simpa [d] using mul_inv_cancel₀ hdim
    · have hneq : ¬ (ρ q).Equivalent (ρ p) := by
        intro h
        obtain ⟨e, he⟩ := hρ q
        obtain ⟨f, hf⟩ := h
        obtain ⟨j, hj⟩ := hρ p
        apply representativesInequivalent G q p (Ne.symm hpq)
        refine ⟨(e.symm.trans f).trans j, fun g x => ?_⟩
        have he' : e.symm (q.representation.act g x) = ρ q g (e.symm x) :=
          e.injective (by simp only [e.apply_symm_apply, he])
        simp only [LinearIsometryEquiv.trans_apply, he', hf, hj]
      simp_rw [CompactHarmonics.inequivalentOrthogonality G (ρ q) (ρ p) (hirr q) (hirr p)
        hneq (b q) (b p)]
      simp [hpq]
  have hmap : (Submodule.span ℂ (Set.range B)).map P.toLinearMap ≤
      Submodule.span ℂ (Set.range X) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, i, j⟩, rfl⟩
    change P (B ⟨p, i, j⟩) ∈ Submodule.span ℂ (Set.range X)
    rw [hB]
    rw [map_smul, map_smul]
    apply Submodule.smul_mem
    rw [show P (continuousToL2 G ℂ (continuousCoefficient (ρ p) (b p) i j)) =
        (if i = j then (d p : ℂ)⁻¹ else 0) • X p from Subtype.ext (hP p i j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
  have hdense : DenseRange P :=
    Function.Surjective.denseRange fun x => ⟨x, K.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  have htop : ⊤ ≤ (Submodule.span ℂ (Set.range X)).topologicalClosure := by
    rw [← hdense.topologicalClosure_map_submodule B.dense_span]
    exact Submodule.topologicalClosure_mono hmap
  refine ⟨HilbertBasis.mk ho htop, fun p => ?_⟩
  change (((HilbertBasis.mk ho htop : HilbertBasis _ ℂ K) p : HaarL2 G ℂ) : G → ℂ)
    =ᵐ[compactHaar G] _
  rw [HilbertBasis.coe_mk]
  exact (toL2_ae _).trans (Filter.Eventually.of_forall (continuousCharacter_apply (ρ p) (b p)))

end
end GeoEleven.D03.ClassFunctionBasis
