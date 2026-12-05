import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactAbelianCharacters
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.PeterWeyl
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UrysohnsLemma

namespace AN06.Groups.CompactAbelianCharacters

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

universe u v

/-- A character, with its values included into the complex plane. -/
abbrev characterContinuous {G : Type u} [TopologicalSpace G] [Monoid G]
    (χ : CharacterGroup G) : C(G, ℂ) :=
  CompactAbelianCharacterSpecs.characterContinuous χ

variable {G : Type u} [TopologicalSpace G]

private theorem scalarMatrix_mul {d : ℕ} (a b : ℂ) :
    (a • (1 : Matrix (Fin d) (Fin d) ℂ)) * (b • 1) = (a * b) • 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

private theorem scalarMatrix_apply_diag {d : ℕ} (i : Fin d) (c : ℂ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℂ)) i i = c := by
  simp

private theorem act_of_scalar [Monoid G] {d : ℕ} {π : MatrixRepresentation G d}
    {x : G} {c : ℂ} (h : (π x).val = c • (1 : Matrix (Fin d) (Fin d) ℂ))
    (v : RepresentationSpace d) :
    π.act x v = c • v := by
  simp [MatrixRepresentation.act, h, Matrix.toEuclideanLin, Matrix.toLpLin_one]

open private matrixHom commuting_matrix_scalar from MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.SchurOrthogonality

private theorem irreducibleMatrix_scalar [CommGroup G] (π : IrreducibleMatrixModel G)
    (x : G) : ∃ c : ℂ, (π.representation x).val = c • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ) := by
  change ∃ c : ℂ, matrixHom π.representation x = c • 1
  apply commuting_matrix_scalar π
  intro y
  rw [← map_mul, ← map_mul, mul_comm y x]

/-- Every finite-dimensional irreducible unitary model of an abelian group has dimension one. -/
theorem irreducibleMatrixDimension : CompactAbelianCharacterSpecs.irreducibleMatrixDimension.{u} := by
  intro G _ _ π
  let := π.2.2.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : RepresentationSpace π.dim)
  let W := Submodule.span ℂ ({v} : Set (RepresentationSpace π.dim))
  have hW : W ≠ ⊥ :=
    fun h => hv (show v ∈ (⊥ : Submodule ℂ _) from h ▸ Submodule.mem_span_singleton_self v)
  have hWi : IsInvariant π.representation.act W := by
    intro x w hw
    obtain ⟨c, hc⟩ := irreducibleMatrix_scalar π x
    rw [act_of_scalar hc]
    exact W.smul_mem c hw
  have htop := (π.2.2.2.2 W W.closed_of_finiteDimensional hWi).resolve_left hW
  simpa only [finrank_euclideanSpace_fin] using (finrank_eq_one_iff_of_nonzero v hv).2 htop

/-- The common diagonal of a model is a continuous homomorphism into the circle. -/
theorem modelCharacter : CompactAbelianCharacterSpecs.modelCharacter.{u} := by
  intro G _ _ π
  let i : Fin π.dim := ⟨0, π.2.2.1⟩
  let c (x : G) := (π.representation x).val i i
  have hscalar (x : G) :
      (π.representation x).val = c x • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ) := by
    obtain ⟨a, ha⟩ := irreducibleMatrix_scalar π x
    have hac : c x = a := by simp [c, ha]
    rw [hac, ha]
  have hnorm (x : G) : ‖c x‖ = 1 := by
    have h := Unitary.coe_mul_star_self (π.representation x)
    change (π.representation x).val * star (π.representation x).val = 1 at h
    rw [hscalar, star_smul, star_one, scalarMatrix_mul] at h
    have he := congrArg (fun M : Matrix (Fin π.dim) (Fin π.dim) ℂ => M i i) h
    have hc : c x * conj (c x) = 1 := by simpa using he
    rw [Complex.mul_conj'] at hc
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, Complex.ofReal_one, one_pow] using hc
  let χ : G →ₜ* Circle :=
    { toFun := fun x => ⟨c x, mem_sphere_zero_iff_norm.mpr (hnorm x)⟩
      map_one' := Circle.coe_injective (by simp [c])
      map_mul' := fun x y => Circle.coe_injective (by
        change c (x * y) = c x * c y
        have h := congrArg Subtype.val (map_mul π.representation x y)
        change (π.representation (x * y)).val =
          (π.representation x).val * (π.representation y).val at h
        rw [hscalar x, hscalar y, scalarMatrix_mul] at h
        simpa [c] using congrArg (fun M : Matrix (Fin π.dim) (Fin π.dim) ℂ => M i i) h)
      continuous_toFun := (SchurOrthogonalitySpecs.modelCoefficient π i i).continuous.subtype_mk _ }
  exact ⟨χ, hscalar⟩

private theorem circle_mem_unitary (a : Circle) : (a : ℂ) ∈ unitary ℂ := by
  apply Unitary.mem_iff_self_mul_star.mpr
  change (a : ℂ) * conj (a : ℂ) = 1
  simp [Complex.mul_conj']

/-- A circle character acts on the one-dimensional Euclidean model by its scalar. -/
theorem characterModel : CompactAbelianCharacterSpecs.characterModel.{u} := by
  intro G _ _ χ
  let π : MatrixRepresentation G 1 :=
    { toFun := fun x => ⟨(χ x : ℂ) • 1,
        Unitary.smul_mem_of_mem (circle_mem_unitary (χ x)) (one_mem _)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change (χ (x * y) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          ((χ x : ℂ) • 1) * ((χ y : ℂ) • 1)
        rw [map_mul, Circle.coe_mul, scalarMatrix_mul])
      continuous_toFun := ((characterContinuous χ).continuous.smul continuous_const).subtype_mk _ }
  have hdim : Module.finrank ℂ (RepresentationSpace 1) = 1 := finrank_euclideanSpace_fin
  have : Nontrivial (RepresentationSpace 1) := Module.nontrivial_of_finrank_pos (by rw [hdim]; decide)
  have hAtom : IsAtom (⊤ : Submodule ℂ (RepresentationSpace 1)) := by
    apply Submodule.isAtom_iff_finrank_eq_one.mpr
    simpa only [finrank_top] using hdim
  have hπ : IsIrreducible π.act := by
    refine ⟨inferInstance, fun S _ _ => ?_⟩
    rcases lt_or_eq_of_le (le_top (a := S)) with hS | hS
    · exact Or.inl (hAtom.2 S hS)
    · exact Or.inr hS
  exact ⟨⟨1, π, by decide, hπ⟩, rfl, fun _ => rfl⟩

open private exists_finiteDimensional_invariant from MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactRepresentationDecomposition

/-- Strongly continuous irreducibles on complex Hilbert spaces are also one-dimensional. -/
theorem irreducibleDimension : CompactAbelianCharacterSpecs.irreducibleDimension.{u, v} := by
  intro G V _ _ _ _ _ _ _ _ ρ hρ
  let := hρ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨W, hW, hWi, hfin⟩ := exists_finiteDimensional_invariant ρ v hv
  have := hfin
  have htop := (hρ.2 W W.closed_of_finiteDimensional hWi).resolve_left hW
  have : FiniteDimensional ℂ V := by
    have ht : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := htop ▸ hfin
    exact FiniteDimensional.of_surjective (Submodule.topEquiv : (⊤ : Submodule ℂ V) ≃ₗ[ℂ] V).toLinearMap
      (Submodule.topEquiv : (⊤ : Submodule ℂ V) ≃ₗ[ℂ] V).surjective
  obtain ⟨π, U, _⟩ := representativesExhaust G V ρ hρ
  exact U.toLinearEquiv.finrank_eq.trans ((finrank_euclideanSpace_fin).trans
    (irreducibleMatrixDimension π.representative))

section Abelian

variable [CommGroup G]

private theorem scalar_models_equivalent {π σ : IrreducibleMatrixModel G} {χ : CharacterGroup G}
    (hπ : ∀ x, (π.representation x).val =
      (χ x : ℂ) • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ))
    (hσ : ∀ x, (σ.representation x).val =
      (χ x : ℂ) • (1 : Matrix (Fin σ.dim) (Fin σ.dim) ℂ)) :
    UnitarilyEquivalent π.representation.act σ.representation.act := by
  have hd := (irreducibleMatrixDimension π).trans (irreducibleMatrixDimension σ).symm
  have hU : Nonempty (RepresentationSpace π.dim ≃ₗᵢ[ℂ] RepresentationSpace σ.dim) := by
    rw [hd]
    exact ⟨LinearIsometryEquiv.refl ℂ _⟩
  obtain ⟨U⟩ := hU
  exact ⟨U, fun x v => by rw [act_of_scalar (hπ x), act_of_scalar (hσ x), map_smul]⟩

private theorem characters_eq_of_equivalent {π σ : IrreducibleMatrixModel G}
    {χ ψ : CharacterGroup G}
    (hπ : ∀ x, (π.representation x).val =
      (χ x : ℂ) • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ))
    (hσ : ∀ x, (σ.representation x).val =
      (ψ x : ℂ) • (1 : Matrix (Fin σ.dim) (Fin σ.dim) ℂ))
    (h : UnitarilyEquivalent π.representation.act σ.representation.act) :
    χ = ψ := by
  obtain ⟨U, hU⟩ := h
  let := π.2.2.2.1
  obtain ⟨v, hv⟩ := exists_ne (0 : RepresentationSpace π.dim)
  have hUv : U v ≠ 0 := fun h0 => hv (U.injective (h0.trans (map_zero U).symm))
  apply PontryaginDual.ext
  intro x
  apply Circle.coe_injective
  apply smul_left_injective ℂ hUv
  simpa only [act_of_scalar (hπ x), act_of_scalar (hσ x), map_smul] using hU x v

private theorem representative_fin_subsingleton (π : UnitaryDual G) : Subsingleton (Fin π.dim) := by
  change Subsingleton (Fin π.representative.dim)
  rw [irreducibleMatrixDimension π.representative]
  infer_instance

/-- Unitary equivalence of irreducibles identifies exactly the same circle character. -/
theorem unitaryDualEquivCharacters :
    CompactAbelianCharacterSpecs.unitaryDualEquivCharacters.{u} := by
  intro G _ _
  classical
  choose χ hχ using fun π : UnitaryDual G => modelCharacter π.representative
  have hχinj : Function.Injective χ := by
    intro π σ h
    have he := scalar_models_equivalent (π := π.representative) (σ := σ.representative)
      (hχ π) (by rw [h]; exact hχ σ)
    have heq := Quotient.sound (s := IrreducibleMatrixModel.setoid G) he
    exact (representativeClass G π).symm.trans (heq.trans (representativeClass G σ))
  have hχsurj : Function.Surjective χ := by
    intro ψ
    obtain ⟨model, _, hmodel⟩ := characterModel ψ
    let π : UnitaryDual G := Quotient.mk (IrreducibleMatrixModel.setoid G) model
    have he : UnitarilyEquivalent model.representation.act π.representation.act :=
      Quotient.exact (representativeClass G π).symm
    exact ⟨π, (characters_eq_of_equivalent hmodel (hχ π) he).symm⟩
  refine ⟨Equiv.ofBijective χ ⟨hχinj, hχsurj⟩, fun π i j => ?_⟩
  let := representative_fin_subsingleton π
  have hij : j = i := Subsingleton.elim j i
  subst j
  ext x
  change (π.representative.representation x).val i i = (χ π x : ℂ)
  have h := congrArg (fun M : Matrix (Fin π.representative.dim) (Fin π.representative.dim) ℂ =>
    M i i) (hχ π x)
  exact h.trans (scalarMatrix_apply_diag (d := π.representative.dim) i _)

/-- Each irreducible contributes a single row-column pair to the coefficient basis. -/
theorem coefficientIndexEquivCharacters :
    CompactAbelianCharacterSpecs.coefficientIndexEquivCharacters.{u} := by
  intro G _ _
  obtain ⟨e, he⟩ := unitaryDualEquivCharacters G
  let proj : CoefficientIndex G → UnitaryDual G := Sigma.fst
  have hproj : Function.Bijective proj := by
    constructor
    · rintro ⟨π, ij⟩ ⟨σ, kl⟩ (h : π = σ)
      subst σ
      let := representative_fin_subsingleton π
      rw [Subsingleton.elim ij kl]
    · intro π
      let i : Fin π.dim := ⟨0, representativeDimension G π⟩
      exact ⟨⟨π, i, i⟩, rfl⟩
  refine ⟨(Equiv.ofBijective proj hproj).trans e, ?_⟩
  rintro ⟨π, i, j⟩
  exact he π i j

end Abelian

/-- The dual of a compact abelian group is discrete in the compact-open topology. -/
theorem discreteDual : CompactAbelianCharacterSpecs.discreteDual.{u} := by
  intro G _ _ _
  exact ⟨inferInstance⟩

/-- The complex span of the characters is dense for the uniform norm. -/
theorem uniformDensity : CompactAbelianCharacterSpecs.uniformDensity.{u} := by
  intro G _ _ _ _ _
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨e, he⟩ := coefficientIndexEquivCharacters G
  have hrange : Set.range (compactMatrixCoefficient (G := G)) =
      Set.range (characterContinuous (G := G)) := by
    simp_rw [show compactMatrixCoefficient (G := G) = characterContinuous ∘ e from funext he]
    exact e.surjective.range_comp characterContinuous
  rw [← hrange]
  exact PeterWeyl.uniformDensity G

/-- The complex span of the characters is dense in Haar probability L². -/
theorem l2Density : CompactAbelianCharacterSpecs.l2Density.{u} := by
  intro G _ _ _ _ _ _ _
  obtain ⟨e, he⟩ := coefficientIndexEquivCharacters G
  let f (χ : CharacterGroup G) := compactContinuousToLp G 2 (characterContinuous χ)
  have hrange : Set.range (fun i => compactContinuousToLp G 2 (compactMatrixCoefficient i)) =
      Set.range f := by
    simp_rw [he]
    exact e.surjective.range_comp f
  rw [← hrange]
  exact PeterWeyl.l2Density G

/-- The characters form a Hilbert basis in normalized Haar L². -/
theorem hilbertBasis : CompactAbelianCharacterSpecs.hilbertBasis.{u} := by
  intro G _ _ _ _ _ _ _
  obtain ⟨e, he⟩ := coefficientIndexEquivCharacters G
  obtain ⟨b, hb⟩ := PeterWeyl.hilbertBasis G
  let f (χ : CharacterGroup G) := compactContinuousToLp G 2 (characterContinuous χ)
  have hbf (χ : CharacterGroup G) : b (e.symm χ) = f χ := by
    have hd : (e.symm χ).1.dim = 1 := irreducibleMatrixDimension (e.symm χ).1.representative
    rw [hb, hd]
    simp [he, f]
  have horth : Orthonormal ℂ f := by
    suffices f = b ∘ e.symm by rw [this]; exact b.orthonormal.comp e.symm e.symm.injective
    exact funext (fun χ => (hbf χ).symm)
  have hdense : ⊤ ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (l2Density G)).ge
  exact ⟨HilbertBasis.mk horth hdense, congrFun (HilbertBasis.coe_mk horth hdense)⟩

/-- Distinct characters are orthogonal, and each has norm one, for Haar probability. -/
theorem orthonormalCharacters : CompactAbelianCharacterSpecs.orthonormalCharacters.{u} := by
  intro G _ _ _ _ _ _ _
  obtain ⟨b, hb⟩ := hilbertBasis G
  rw [← funext hb]
  exact b.orthonormal

/-- A character distinguishes any two distinct points. -/
theorem charactersSeparatePoints : CompactAbelianCharacterSpecs.charactersSeparatePoints.{u} := by
  intro G _ _ _ _ _ x y hxy
  by_contra! h
  let E := ContinuousMap.evalCLM ℂ (M := ℂ) x - ContinuousMap.evalCLM ℂ (M := ℂ) y
  have hspan : Submodule.span ℂ (Set.range (characterContinuous (G := G))) ≤ E.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨χ, rfl⟩
    change (χ x : ℂ) - (χ y : ℂ) = 0
    rw [h χ, sub_self]
  have hker := closure_minimal hspan E.isClosed_ker
  have hall (f : C(G, ℂ)) : E f = 0 :=
    hker (uniformDensity G f)
  obtain ⟨g, hgx, hgy, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (Set.disjoint_singleton.mpr hxy)
  have hx : g x = 0 := hgx (Set.mem_singleton x)
  have hy : g y = 1 := hgy (Set.mem_singleton y)
  let f : C(G, ℂ) := ⟨fun a => (g a : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : (g x : ℂ) - (g y : ℂ) = 0 := hall f
  simp [hx, hy] at hf

end
end AN06.Groups.CompactAbelianCharacters
