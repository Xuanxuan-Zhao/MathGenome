import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.SchematicClosure

def immersion_quasiCompact : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [IsNoetherian Y] [IsImmersion j],
    QuasiCompact j

/-- The quasi-coherent ideal defining the image computes the sheaf kernel
on every open, in the affine-basis representation of ideal sheaves. -/
def kernel_on_opens : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j] (U : Y.Opens),
    RingHom.ker (j.app U).hom = ClosedSubschemes.idealSections j.ker U

def closure_factorization : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [IsNoetherian Y] [IsImmersion j],
    IsOpenImmersion j.toImage ∧ IsClosedImmersion j.imageι ∧
      j.toImage ≫ j.imageι = j

/-- Injectivity of the structure sheaf map into the pushforward from the
given subscheme, evaluated on all opens of the schematic image. -/
def schematically_dense : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j] (V : j.image.Opens),
    Function.Injective (j.toImage.app V)

def closure_range : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j],
    Set.range j.imageι = closure (Set.range j)

def closure_surjective_of_dense : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j],
    DenseRange j → Function.Surjective j.imageι

/-- Restricting the closure to an ambient open gives the closure of the
restricted morphism, with its embedding into that open. -/
def closure_restrict : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j] (U : Y.Opens),
    ∃ e : (j ∣_ U).image ≅ (j.imageι ⁻¹ᵁ U).toScheme,
      e.hom ≫ (j.imageι ∣_ U) = (j ∣_ U).imageι

/-- On an open where the original morphism is already a closed immersion,
taking the schematic closure preserves the given subscheme there. -/
def closure_restrict_of_closedImmersion : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j] (U : Y.Opens)
    [IsClosedImmersion (j ∣_ U)],
    ∃ e : (j ⁻¹ᵁ U).toScheme ≅ (j.imageι ⁻¹ᵁ U).toScheme,
      e.hom ≫ (j.imageι ∣_ U) = j ∣_ U

def closure_iso_over_openImmersion : Prop :=
  ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j] [IsOpenImmersion j],
    IsIso (j.imageι ∣_ j.opensRange)

def hom_ext : Prop :=
  ∀ {W Y T S : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j]
    (s : T ⟶ S) [IsSeparated s] (a b : j.image ⟶ T),
    a ≫ s = b ≫ s → j.toImage ≫ a = j.toImage ≫ b → a = b

/-- Agreement on the inverse image of an open in the schematic closure
determines maps from that open to a separated scheme over the base. -/
def hom_ext_on_open : Prop :=
  ∀ {W Y T S : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j]
    (V : j.image.Opens) (s : T ⟶ S) [IsSeparated s] (a b : V.toScheme ⟶ T),
    a ≫ s = b ≫ s →
      (j.toImage ∣_ V) ≫ a = (j.toImage ∣_ V) ≫ b → a = b

end Specs.SchemeFoundations.SchematicClosure
