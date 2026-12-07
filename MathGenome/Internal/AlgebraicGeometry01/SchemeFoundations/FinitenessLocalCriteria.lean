import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCompactMorphisms

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v

namespace SchemeFoundations.FinitenessLocalCriteria

open SchemeFoundations.FiniteMorphisms
open SchemeFoundations.QuasiCompactMorphisms

/-- The affine criteria for the four finiteness properties of a scheme morphism. -/
theorem finiteness_criteria {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (LocallyOfFiniteType f ↔
      ∀ x : X, ∃ (V : Y.affineOpens) (U : X.affineOpens) (_ : x ∈ U.1)
        (e : U.1 ≤ f ⁻¹ᵁ V.1), (f.appLE V U e).hom.FiniteType) ∧
    (LocallyOfFiniteType f →
      ∀ (V : Y.Opens) (U : X.Opens), IsAffineOpen V → IsAffineOpen U →
        ∀ e : U ≤ f ⁻¹ᵁ V, (f.appLE V U e).hom.FiniteType) ∧
    (QuasiCompact f ↔ ∀ V : Y.Opens, IsAffineOpen V → IsCompact (f ⁻¹ᵁ V : Set X)) ∧
    (QuasiCompact f → ∀ V : Y.Opens, IsCompact (V : Set Y) → IsCompact (f ⁻¹ᵁ V : Set X)) ∧
    (IsOfFiniteType f ↔ LocallyOfFiniteType f ∧ QuasiCompact f) ∧
    (IsFinite f ↔ IsAffineHom f ∧ ∀ (V : Y.Opens), IsAffineOpen V →
      letI := (f.app V).hom.toAlgebra
      Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V)) :=
  ⟨locallyOfFiniteType_iff_affineNeighborhoods f, finiteType_appLE f,
    quasiCompact_iff_affineOpen_preimages f, fun hf V hV => isCompact_preimage f V hf hV,
    Iff.rfl, isFinite_iff_affine_and_moduleFinite f⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- All four properties can be checked on any affine open cover of the target. -/
theorem finiteness_iff_affineCover {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v}
    (V : ι → Y.affineOpens) (hCover : (⨆ i, (V i).1) = ⊤) :
    (LocallyOfFiniteType f ↔ ∀ i, LocallyOfFiniteType (f ∣_ (V i).1)) ∧
    (QuasiCompact f ↔ ∀ i, IsCompact (f ⁻¹ᵁ (V i).1 : Set X)) ∧
    (IsOfFiniteType f ↔ ∀ i, IsOfFiniteType (f ∣_ (V i).1)) ∧
    (IsFinite f ↔ ∀ i, IsAffineOpen (f ⁻¹ᵁ (V i).1) ∧
      letI := (f.app (V i).1).hom.toAlgebra
      Module.Finite Γ(Y, (V i).1) Γ(X, f ⁻¹ᵁ (V i).1)) := by
  have hLocal := locallyOfFiniteType_iff_affineCover f V hCover
  have hQuasi := IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := @QuasiCompact) (f := f) (fun i => (V i).1) hCover
  refine ⟨hLocal, quasiCompact_iff_affineCover_preimages f _ (fun i => (V i).2) hCover,
    ?_, isFinite_iff_affineCover f _ (fun i => (V i).2) hCover⟩
  simpa only [IsOfFiniteType, forall_and] using and_congr hLocal hQuasi

/-- Each of the four properties is preserved by composition. -/
theorem finiteness_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (LocallyOfFiniteType f → LocallyOfFiniteType g → LocallyOfFiniteType (f ≫ g)) ∧
    (QuasiCompact f → QuasiCompact g → QuasiCompact (f ≫ g)) ∧
    (IsOfFiniteType f → IsOfFiniteType g → IsOfFiniteType (f ≫ g)) ∧
    (IsFinite f → IsFinite g → IsFinite (f ≫ g)) :=
  ⟨SchemeFoundations.locallyOfFiniteType_comp f g, QuasiCompactMorphisms.quasiCompact_comp f g,
    fun hf hg => ⟨SchemeFoundations.locallyOfFiniteType_comp f g hf.1 hg.1,
      QuasiCompactMorphisms.quasiCompact_comp f g hf.2 hg.2⟩,
    isFinite_comp f g⟩

/-- Each of the four properties is preserved by pullback along any scheme morphism. -/
theorem finiteness_baseChange {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : P ⟶ X} {q : P ⟶ T} (sq : IsPullback p q f g) :
    (LocallyOfFiniteType f → LocallyOfFiniteType q) ∧
    (QuasiCompact f → QuasiCompact q) ∧
    (IsOfFiniteType f → IsOfFiniteType q) ∧
    (IsFinite f → IsFinite q) :=
  ⟨locallyOfFiniteType_baseChange sq, quasiCompact_baseChange f g p q sq,
    fun hf => ⟨locallyOfFiniteType_baseChange sq hf.1, quasiCompact_baseChange f g p q sq hf.2⟩,
    isFinite_baseChange sq⟩

end SchemeFoundations.FinitenessLocalCriteria
