import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Localization.Ideal

/-! Independent specification for the homogeneous quotient in GEO-01, Proposition 6.4. -/

noncomputable section

open AlgebraicGeometry CategoryTheory DirectSum HomogeneousLocalization SetLike
open scoped DirectSum

namespace Specs.SchemeFoundations.ProjHomogeneousQuotients

universe u

variable {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The degree-`n` piece of the quotient is the image of the original degree-`n` piece. -/
def quotientPiece (n : ℕ) : AddSubgroup (B ⧸ I.toIdeal) :=
  (AddSubgroup.ofClass (𝒜 n)).map (Ideal.Quotient.mk I.toIdeal).toAddMonoidHom

private def pieceMap (n : ℕ) : 𝒜 n →+ quotientPiece I n where
  toFun x := ⟨Ideal.Quotient.mk I.toIdeal x, ⟨x, x.2, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def quotientDecompose : (B ⧸ I.toIdeal) →+ ⨁ n, quotientPiece I n :=
  QuotientAddGroup.lift I.toIdeal.toAddSubgroup
    ((DirectSum.map (pieceMap I)).comp (decomposeAddEquiv 𝒜).toAddMonoidHom) (by
      intro x hx
      ext n
      change Ideal.Quotient.mk I.toIdeal (decompose 𝒜 x n : B) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.isHomogeneous n hx))

private theorem quotientDecompose_mk (x : B) :
    quotientDecompose I (Ideal.Quotient.mk I.toIdeal x) =
      DirectSum.map (pieceMap I) (decompose 𝒜 x) := rfl

private theorem recompose_map :
    (DirectSum.coeAddMonoidHom (quotientPiece I)).comp (DirectSum.map (pieceMap I)) =
      (Ideal.Quotient.mk I.toIdeal).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom 𝒜) := by
  ext n x : 2
  simp [pieceMap]

/-- The grading on the quotient is the decomposition induced by the original components. -/
instance quotientGrading : GradedRing (quotientPiece I) where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one (Ideal.Quotient.mk I.toIdeal)⟩
  mul_mem {i j x y} hx hy := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, mul_mem_graded ha hb, map_mul (Ideal.Quotient.mk I.toIdeal) _ _⟩
  toDecomposition := Decomposition.ofAddHom (ℳ := quotientPiece I) (quotientDecompose I) (by
    ext q : 1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change DirectSum.coeAddMonoidHom (quotientPiece I)
      (quotientDecompose I (Ideal.Quotient.mk I.toIdeal b)) = _
    rw [quotientDecompose_mk, ← AddMonoidHom.comp_apply, recompose_map]
    exact congrArg (Ideal.Quotient.mk I.toIdeal) (Decomposition.left_inv b)) (by
      ext n x : 2
      rcases x with ⟨_, a, ha, rfl⟩
      simp [quotientDecompose_mk, decompose_of_mem 𝒜 ha, pieceMap])

/-- The canonical quotient homomorphism, with its compatibility with the grading. -/
def quotientHom : 𝒜 →+*ᵍ quotientPiece I :=
  ⟨Ideal.Quotient.mk I.toIdeal, fun h => ⟨_, h, rfl⟩⟩

/-- Every positive-degree piece of the quotient is the image of the corresponding piece. -/
theorem irrelevant_le_map :
    HomogeneousIdeal.irrelevant (quotientPiece I) ≤
      (HomogeneousIdeal.irrelevant 𝒜).map (quotientHom I) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn x hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hn ha)

/-- The canonical map of projective schemes induced by the graded quotient. -/
def quotientMapValue : Proj (quotientPiece I) ⟶ Proj 𝒜 :=
  Proj.map (quotientHom I) (irrelevant_le_map I)

def QuotientMapType :=
  ∀ {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜), Proj (quotientPiece I) ⟶ Proj 𝒜

/-- The degree-zero part of the extended ideal in the ordinary localization. -/
def localizedIdeal (f : B) : Ideal (Away 𝒜 f) :=
  (I.toIdeal.map (algebraMap B (Localization.Away f))).comap (algebraMap (Away 𝒜 f) (Localization.Away f))

def Image : Prop :=
  ∀ {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜),
    Set.range (quotientMapValue I) =
      {p : ProjectiveSpectrum 𝒜 | I.toIdeal ≤ p.asHomogeneousIdeal.toIdeal}

def ChartRingQuotient : Prop :=
  ∀ {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)
    {d : ℕ} {f : B} (_ : f ∈ 𝒜 d),
    ∃ e : (Away 𝒜 f ⧸ localizedIdeal I f) ≃+*
        Away (quotientPiece I) (quotientHom I f),
      e.toRingHom.comp (Ideal.Quotient.mk (localizedIdeal I f)) = Away.map (quotientHom I) f

def ChartQuotient : Prop :=
  ∀ {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)
    {d : ℕ} {f : B} (hf : f ∈ 𝒜 d) (hd : 0 < d),
    ∃ e : (quotientMapValue I ⁻¹ᵁ Proj.basicOpen 𝒜 f).toScheme ≅
        Spec (CommRingCat.of (Away 𝒜 f ⧸ localizedIdeal I f)),
      quotientMapValue I ∣_ Proj.basicOpen 𝒜 f =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (localizedIdeal I f))) ≫
          (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv

def ClosedImmersion : Prop :=
  ∀ {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜), IsClosedImmersion (quotientMapValue I)

end Specs.SchemeFoundations.ProjHomogeneousQuotients
