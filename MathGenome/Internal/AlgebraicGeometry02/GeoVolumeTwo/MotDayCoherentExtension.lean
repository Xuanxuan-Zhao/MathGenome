import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayCoherentExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionRelative

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u v

namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day

variable {F G E : SymmetricMonoidal.{v}}

/-- Transpose the entire boundary diagram, including the test on its 12 edge. -/
private lemma boundaryFamily (j : Vertex (strong F G)) {n : ℕ}
    (a : arities ⊗ (Δ[2] ⊗ (∂Δ[n] : SSet)) ⟶ Categories.{v}) (b : Δ[n] ⟶ strong F E)
    (h₂ : restrictFace a 2 = diagram (fixed j _))
    (h₁ : restrictFace a 1 = (arities ◁ (Δ[1] ◁ ∂Δ[n].ι)) ≫ diagram (b ≫ forgetEndpoints _ _))
    (h₀ : allowed.{u,v} (curry (curry (restrictFace a 0))) G E) :
    Family.{u,v} j (∂Δ[n].ι ≫ b) (curry (curry a)) := by
  refine (PrismData.family_iff.{u,v} j (∂Δ[n].ι ≫ b) a).mpr ⟨h₂, ?_, h₀⟩
  rw [Category.assoc, PrismData.diagram, uncurry_natural_left, uncurry_natural_left]
  exact h₁

/-- In positive dimensions match the prescribed boundary using the reference family.
In dimension zero the reference already agrees on the empty boundary. -/
private theorem assembleFamilies (j : Vertex (strong F G)) (E : SymmetricMonoidal.{v})
    (sections : ∀ (n : ℕ) (b : Δ[n] ⟶ strong F E), ∃ h, Family.{u,v} j b h)
    (relative : ∀ (n : ℕ), 0 < n → ∀ (b : Δ[n] ⟶ strong F E) h, Family.{u,v} j b h →
      ∀ a, Family.{u,v} j (∂Δ[n].ι ≫ b) a → ∃ h', Family.{u,v} j b h' ∧ ∂Δ[n].ι ≫ h' = a) :
    DiagramExtension.{u,v} j E := by
  intro n a b h₂ h₁ h₀
  obtain ⟨r, hr⟩ := sections n b
  have fill : ∃ h, Family.{u,v} j b h ∧ ∂Δ[n].ι ≫ h = curry (curry a) := by
    cases n with
    | zero => exact ⟨r, hr, SSet.boundary.hom_ext₀⟩
    | succ m =>
      exact relative _ (Nat.succ_pos m) b r hr _ (boundaryFamily j a b h₂ h₁ h₀)
  obtain ⟨h, hh, ha⟩ := fill
  obtain ⟨h01, h02, h12⟩ := (PrismData.family_iff.{u,v} j b (diagram h)).mp (by
    rw [diagram, curry_uncurry, curry_uncurry]
    exact hh)
  refine ⟨diagram h, ?_, h01, h02, fun _ => h12⟩
  rw [diagram, ← uncurry_natural_left, ← uncurry_natural_left, ha, uncurry_curry,
    uncurry_curry]

/-- Extend the full pointed-arity diagram relative to the parameter boundary
and both specified sides, using the same Yoneda comparison for both lifts. -/
theorem coherentExtension : Expected.coherentExtension.{u,v} := by
  intro X _ hs F e he y hr hf hd G q j f hq hj hy hc hg hfree hmulti E hp hE
  exact assembleFamilies j E
    (extensionSection.{u,v} X hs F e he y hr hf hd G q j f hq hj hy hc hg hfree hmulti E hp hE)
    (extensionRelative.{u,v} X hs F e he y hr hf hd G q j f hq hj hy hc hg hfree hmulti E hp hE)

end GeoVolumeTwo.MotDay.Restriction
