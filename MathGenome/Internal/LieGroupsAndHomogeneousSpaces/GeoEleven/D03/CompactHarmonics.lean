import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHarmonics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarProbability
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.PeterWeyl

namespace GeoEleven.D03.CompactHarmonics

open AN06.Groups MeasureTheory
open scoped ComplexConjugate ContDiff Manifold

universe u v w

noncomputable abbrev continuousCoefficient :=
  @Specs.GeoEleven.D03.CompactHarmonics.continuousCoefficient

theorem haarProbability_eq : Specs.GeoEleven.D03.CompactHarmonics.haarProbability_eq := by
  intro E G _ _ _ _ _ _ _ _ _ hG
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro μ hμ hmass
  exact (GeoEleven.C06.HaarProbability.eq_compactHaar_iff μ).2 ⟨hμ, hmass⟩

private theorem equiv_symm {G : Type u} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : G → V → V} {σ : G → W → W}
    (h : UnitarilyEquivalent ρ σ) : UnitarilyEquivalent σ ρ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun g v => U.injective ?_⟩
  simp only [U.apply_symm_apply, hU]

private theorem equiv_trans {G : Type u} {V W X : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {ρ : G → V → V} {σ : G → W → W} {τ : G → X → X}
    (h : UnitarilyEquivalent ρ σ) (k : UnitarilyEquivalent σ τ) :
    UnitarilyEquivalent ρ τ := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨T, hT⟩ := k
  exact ⟨U.trans T, fun g v => by simp only [LinearIsometryEquiv.trans_apply, hU, hT]⟩

section Coordinates

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}

private theorem toMatrix_equiv (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) :
    UnitarilyEquivalent (fun g x => ρ g x) (ρ.toMatrix b).act :=
  ⟨b.repr, fun g x => (ρ.toMatrix_act b g x).symm⟩

private noncomputable def irreducibleModel (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) (hρ : ρ.IsIrreducible) : IrreducibleMatrixModel G :=
  ⟨d, ρ.toMatrix b, by
    let := hρ.1
    let : FiniteDimensional ℂ V := b.toBasis.finiteDimensional_of_finite
    have hd : Module.finrank ℂ V = d := by
      simpa using Module.finrank_eq_card_basis b.toBasis
    rw [← hd]
    exact Module.finrank_pos,
    (toMatrix_equiv ρ b).isIrreducible hρ⟩

private theorem coefficient_coordinates (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) (hρ : ρ.IsIrreducible) (i j : Fin d) :
    SchurOrthogonalitySpecs.modelCoefficient (irreducibleModel ρ b hρ) i j =
      continuousCoefficient ρ b i j := by
  ext g
  exact (GeoEleven.D03.matrixCoefficient_toMatrix ρ b i j g).symm

end Coordinates

theorem selfOrthogonality : Specs.GeoEleven.D03.CompactHarmonics.selfOrthogonality.{u,v} := by
  intro G _ _ _ _ _ _ _ V _ _ d ρ hρ b i j k l
  let : IsProbabilityMeasure (compactHaarMeasure G) := Haar.compactHaar_probability G
  let : (compactHaarMeasure G).IsHaarMeasure := Haar.compactHaar_isHaarMeasure G
  have h := SchurOrthogonality.selfOrthogonality G (compactHaarMeasure G)
    (irreducibleModel ρ b hρ) i j k l
  simp only [coefficient_coordinates] at h
  exact h

theorem inequivalentOrthogonality :
    Specs.GeoEleven.D03.CompactHarmonics.inequivalentOrthogonality.{u,v,w} := by
  intro G _ _ _ _ _ _ _ V W _ _ _ _ d f ρ σ hρ hσ hneq b c i j k l
  let : IsProbabilityMeasure (compactHaarMeasure G) := Haar.compactHaar_probability G
  let : (compactHaarMeasure G).IsHaarMeasure := Haar.compactHaar_isHaarMeasure G
  have h : ¬ UnitarilyEquivalent (irreducibleModel ρ b hρ).representation.act
      (irreducibleModel σ c hσ).representation.act := fun he =>
    hneq (equiv_trans (toMatrix_equiv ρ b) (equiv_trans he (equiv_symm (toMatrix_equiv σ c))))
  simpa only [coefficient_coordinates] using
    SchurOrthogonality.inequivalentOrthogonality G (compactHaarMeasure G)
      (irreducibleModel ρ b hρ) (irreducibleModel σ c hσ) h i j k l

section Representatives

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : UnitaryDual G → Type v} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  {d : UnitaryDual G → ℕ}
  (ρ : ∀ p, UnitaryRepresentation G (V p))
  (b : ∀ p, OrthonormalBasis (Fin (d p)) ℂ (V p))
  (hρ : ∀ p, UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act)

private noncomputable def matrixFamily (p : UnitaryDual G) : IrreducibleMatrixModel G :=
  irreducibleModel (ρ p) (b p) ((equiv_symm (hρ p)).isIrreducible p.representation_irreducible)

private theorem matrixFamily_equiv (p : UnitaryDual G) :
    UnitarilyEquivalent (matrixFamily ρ b hρ p).representation.act p.representation.act :=
  equiv_trans (equiv_symm (toMatrix_equiv (ρ p) (b p))) (hρ p)

private theorem matrixFamily_exhaustive : PeterWeylSpecs.Exhaustive (matrixFamily ρ b hρ) := by
  intro M
  let p : UnitaryDual G := Quotient.mk (IrreducibleMatrixModel.setoid G) M
  have h : (IrreducibleMatrixModel.setoid G).r M p.representative :=
    Quotient.exact (representativeClass G p).symm
  exact ⟨p, equiv_trans h (equiv_symm (matrixFamily_equiv ρ b hρ p))⟩

private theorem matrixFamily_inequivalent {p q : UnitaryDual G} (hpq : p ≠ q) :
    ¬ UnitarilyEquivalent (matrixFamily ρ b hρ p).representation.act
      (matrixFamily ρ b hρ q).representation.act := fun he =>
  representativesInequivalent G p q hpq <|
    equiv_trans (equiv_symm (matrixFamily_equiv ρ b hρ p))
      (equiv_trans he (matrixFamily_equiv ρ b hρ q))

end Representatives

theorem uniformDensity : Specs.GeoEleven.D03.CompactHarmonics.uniformDensity.{u,v} := by
  intro G _ _ _ _ _ _ _ V _ _ d ρ b hρ
  have hd := PeterWeyl.uniformDensityRepresentatives G (UnitaryDual G) (matrixFamily ρ b hρ)
    (matrixFamily_exhaustive ρ b hρ)
  have heq :
      (fun a : PeterWeylSpecs.RepresentativeCoefficientIndex (matrixFamily ρ b hρ) =>
        SchurOrthogonalitySpecs.modelCoefficient (matrixFamily ρ b hρ a.1) a.2.1 a.2.2) =
      (fun a => continuousCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2) := by
    funext a
    exact coefficient_coordinates _ _ _ _ _
  rw [heq] at hd
  exact hd

theorem hilbertBasis : Specs.GeoEleven.D03.CompactHarmonics.hilbertBasis.{u,v} := by
  intro G _ _ _ _ _ _ _ V _ _ d ρ b hρ
  obtain ⟨B, hB⟩ :=
    PeterWeyl.hilbertBasisRepresentatives G (UnitaryDual G) (matrixFamily ρ b hρ)
      (matrixFamily_exhaustive ρ b hρ) (fun {_ _} h => matrixFamily_inequivalent ρ b hρ h)
  refine ⟨B, fun a => (hB a).trans ?_⟩
  rw [show SchurOrthogonalitySpecs.modelCoefficient (matrixFamily ρ b hρ a.1) a.2.1 a.2.2 =
    continuousCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2 from coefficient_coordinates _ _ _ _ _]
  rfl

end GeoEleven.D03.CompactHarmonics
