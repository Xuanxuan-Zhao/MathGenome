import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonical

/-! Affine images under open restriction and the Cartier divisor of a pulled-back rational section. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical (onSections)

universe u

namespace Specs.SchemeFoundations.RationalCartierImage

noncomputable section

/-- The image equality on all affine opens, using the sections of the indicated ideal sheaf. -/
def HasAffineImage {Y : Scheme.{u}} {L N : Y.Modules} (q : L ⟶ N)
    (J : Y.IdealSheafData) (n : ℕ) : Prop :=
  ∀ V : Y.affineOpens, LinearMap.range (onSections q V.1) =
    J.ideal V ^ n • (⊤ : Submodule Γ(Y, V.1) Γ(N, V.1))

def RestrictAffineImage : Prop :=
  ∀ {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsOpenImmersion i]
    {L N : Y.Modules} (q : L ⟶ N) (J : Y.IdealSheafData) (n : ℕ)
    {P : Z.Modules} (e : P ≅ L.restrict i),
    HasAffineImage q J n →
    HasAffineImage (e.hom ≫ (Scheme.Modules.restrictFunctor i).map q) (imageIdeal J i) n

abbrev RationalSection {Y : Scheme.{u}} [IsIntegral Y] (N : Y.Modules) :=
  ModuleStalk N (genericPoint Y)

/-- The rational coefficient in each regular frame is an equation of the divisor. -/
def IsDivisorOf {Y : Scheme.{u}} [IsIntegral Y] {N : Y.Modules}
    (τ : RationalSection N) (D : CartierDiv Y) : Prop :=
  ∀ (V : Y.Opens) (hη : genericPoint Y ∈ V) (m : Γ(N, V)),
    IsIso (sectionMap m) → ∃ b : Y.functionFieldˣ,
      τ = (b : Y.functionField) • germ (genericPoint Y) hη m ∧ HasEquation D V b

/-- The effective divisor is characterized by the regular generators of the actual ideal. -/
def HasEffectiveEquations {Y : Scheme.{u}} [IsIntegral Y] (J : Y.IdealSheafData)
    (E : CartierDiv Y) : Prop :=
  ∀ (V : Y.affineOpens) [Nonempty V.1]
    (a : Γ(Y, V.1)) (ha : a ∈ nonZeroDivisors Γ(Y, V.1)),
    J.ideal V = Ideal.span {a} →
    HasEquation E V.1 (Units.mk0 (Y.germToFunctionField V.1 a)
      (fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp ha)
        (Y.germToFunctionField_injective V.1 (h.trans (map_zero _).symm))))

/-- The pullback is characterized by the images of the local Cartier equations. -/
def HasPullbackEquations {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (p : CartierDiv X →+ CartierDiv Y) : Prop :=
  ∀ (D : CartierDiv X) (U : X.Opens) (a : X.functionFieldˣ), HasEquation D U a →
    HasEquation (p D) (f ⁻¹ᵁ U) (Units.map (functionFieldPullback f).toMonoidHom a)

def DivisorOfPullback : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    {M : X.Modules} {N : Y.Modules},
    IsLineBundle M → IsLineBundle N →
    ∀ (q : (Scheme.Modules.pullback f).obj M ⟶ N) (J : Y.IdealSheafData) (n : ℕ),
    IsEffectiveCartier J → HasAffineImage q J n →
    ∀ (F : RationalSection M ⟶ RationalSection N),
    (∀ (a : X.functionField) (τ : RationalSection M),
      F (a • τ) = functionFieldPullback f a • F τ) →
    (∀ (U : X.Opens) (hη : genericPoint X ∈ U) (m : Γ(M, U)),
      let hη' : genericPoint Y ∈ f ⁻¹ᵁ U := by simpa [generic_image f] using hη
      F (germ (genericPoint X) hη m) =
        germ (genericPoint Y) hη' (q.app (f ⁻¹ᵁ U) (pullSection f M U m))) →
    ∀ (E : CartierDiv Y) (p : CartierDiv X →+ CartierDiv Y),
    HasEffectiveEquations J E → HasPullbackEquations f p →
    ∀ (τ : RationalSection M), τ ≠ 0 →
    F τ ≠ 0 ∧ ∀ (D : CartierDiv X) (D' : CartierDiv Y),
      IsDivisorOf τ D → IsDivisorOf (F τ) D' → D' = p D + n • E

end

end Specs.SchemeFoundations.RationalCartierImage
