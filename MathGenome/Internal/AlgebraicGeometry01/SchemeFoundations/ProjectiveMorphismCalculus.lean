import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteProper
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.SegreClosedImmersion (dimension pr₁ pr₂)

universe u

namespace SchemeFoundations.ProjectiveMorphismCalculus

private theorem projectiveSpace_pullback {T S : Scheme.{u}} (g : T ⟶ S) (n : ℕ) :
    ∃ k : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left,
      IsPullback k (projectiveSpace T n).hom (projectiveSpace S n).hom g := by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts T n
  obtain ⟨_, k, _, _, _, _, hk, _⟩ := RelativeProjectiveSpace.baseChange g n C D
  exact ⟨k, hk⟩

/-- The closed immersion and the projective-space projection are both proper. -/
theorem isProper_of_classicallyProjective {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : ClassicallyProjective f) : IsProper f := by
  obtain ⟨n, i, hi, h⟩ := hf
  rw [← h]
  exact ProperMorphismCalculus.isProper_comp i (projectiveSpace S n).hom
    (FiniteProper.isProper_of_isClosedImmersion i hi) (ProperProjectiveSpace.isProper S n)

/-- Pulling back a global projective presentation preserves its dimension. -/
theorem classicallyProjective_baseChange {X S T P : Scheme.{u}}
    {f : X ⟶ S} {g : T ⟶ S} {p : P ⟶ X} {q : P ⟶ T}
    (sq : IsPullback p q f g) (hf : ClassicallyProjective f) : ClassicallyProjective q := by
  obtain ⟨n, i, hi, h⟩ := hf
  change X ⟶ (projectiveSpace S n).left at i
  change i ≫ (projectiveSpace S n).hom = f at h
  obtain ⟨k, hk⟩ := projectiveSpace_pullback g n
  obtain ⟨j, hjk, hjq⟩ := hk.exists_lift (p ≫ i) q (by rw [Category.assoc, h, sq.w])
  have outer : IsPullback p (j ≫ (projectiveSpace T n).hom)
      (i ≫ (projectiveSpace S n).hom) g := by
    rw [hjq, h]
    exact sq
  have square : IsPullback p j i k := outer.of_bot hjk.symm hk
  exact ⟨n, j, MorphismProperty.of_isPullback (P := @IsClosedImmersion) square hi, hjq⟩

/-- The Segre immersion combines two global presentations into one. -/
theorem classicallyProjective_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (hf : ClassicallyProjective f) (hg : ClassicallyProjective g) :
    ClassicallyProjective (f ≫ g) := by
  obtain ⟨m, i, hi, hif⟩ := hf
  obtain ⟨n, e, he, heg⟩ := hg
  change X ⟶ (projectiveSpace Y m).left at i
  change Y ⟶ (projectiveSpace S n).left at e
  change i ≫ (projectiveSpace Y m).hom = f at hif
  change e ≫ (projectiveSpace S n).hom = g at heg
  obtain ⟨k, hk⟩ := projectiveSpace_pullback g m
  have prodSquare : IsPullback (pr₁ S n m) (pr₂ S n m)
      (projectiveSpace S n).hom (projectiveSpace S m).hom :=
    IsPullback.of_hasPullback _ _
  obtain ⟨j, hj₁, hj₂⟩ := prodSquare.exists_lift ((projectiveSpace Y m).hom ≫ e) k
    (by rw [Category.assoc, heg, hk.w])
  have outer : IsPullback (projectiveSpace Y m).hom (j ≫ pr₂ S n m)
      (e ≫ (projectiveSpace S n).hom) (projectiveSpace S m).hom := by
    rw [hj₂, heg]
    exact hk.flip
  have square : IsPullback (projectiveSpace Y m).hom j e (pr₁ S n m) :=
    outer.of_bot hj₁.symm prodSquare
  have hj : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) square he
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts S m
  obtain ⟨E⟩ := RelativeProjectiveSpace.standardCharts S (dimension n m)
  obtain ⟨_, _, _, segre, _, _, _, _, hsegre⟩ := SegreClosedImmersion.construction C D E
  have hs := SegreClosedImmersion.closedImmersion C D E segre hsegre
  have hclosed := @IsClosedImmersion.comp _ _ _ i (j ≫ segre.left) hi
    (@IsClosedImmersion.comp _ _ _ j segre.left hj hs)
  refine ⟨dimension n m, i ≫ j ≫ segre.left, hclosed, ?_⟩
  change (i ≫ j ≫ segre.left) ≫ (projectiveSpace S (dimension n m)).hom = f ≫ g
  simp only [Category.assoc, Over.w]
  change i ≫ j ≫ pr₁ S n m ≫ (projectiveSpace S n).hom = f ≫ g
  rw [← Category.assoc j, hj₁, Category.assoc, heg, ← Category.assoc, hif]

end SchemeFoundations.ProjectiveMorphismCalculus
