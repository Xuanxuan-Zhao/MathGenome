import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FinitePullbackAmple
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open GeoVolumeTwo (IsRelativelyAmple IsVeryAmple ClassicallyProjective)

universe u
namespace Specs.GeoVolumeTwo.Ample

variable {X S : Scheme.{u}}

/-- The tuple records the generating sections and the identification with O(1). -/
def EmbedsEventually (p : X ⟶ S) (L : LineBundle X) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, d ≤ m →
    ∃ (n : ℕ) (C : StandardCharts S n) (q : Tuple (projectiveSpace S n).left n)
      (t : Tuple X n) (j : Over.mk p ⟶ projectiveSpace S n),
      t.line.val = tensorPower L.val m ∧ IsUniversal C q ∧ IsPulledBack j.left q t ∧
      HasChartCoordinates C t j ∧ IsImmersion j.left ∧ (IsProper p → IsClosedImmersion j.left)

def embedding : Prop :=
  ∀ {X S : Scheme.{u}} [IsAffine S] [IsLocallyNoetherian S] (p : X ⟶ S)
    [LocallyOfFiniteType p] [QuasiCompact p] (L : LineBundle X),
    letI := QuasiCompact.compactSpace_of_compactSpace p
    IsAmple L → EmbedsEventually p L ∧ (IsProper p → ClassicallyProjective p)

def converse : Prop :=
  ∀ {X S : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [CompactSpace X] (L : LineBundle X),
    IsVeryAmple p L → IsAmple L

def powers : Prop :=
  ∀ {X : Scheme.{u}} [CompactSpace X] (L M : LineBundle X) (n : ℕ), 0 < n →
    Nonempty (M.val ≅ tensorPower L.val n) → (IsAmple M ↔ IsAmple L)

def finite : Prop :=
  SchemeFoundations.FinitePullbackAmple.PullbackAmple.{u} ∧
  SchemeFoundations.FinitePullbackAmple.PrincipalOpens.{u} ∧
  ∀ {Y X S : Scheme.{u}} [IsAffine S] [IsLocallyNoetherian S] (p : X ⟶ S)
    (f : Y ⟶ X) [IsFinite f], ClassicallyProjective p → ClassicallyProjective (f ≫ p)

def relativePowers : Prop :=
  ∀ {X S : Scheme.{u}} (p : X ⟶ S) (L M : LineBundle X) (n : ℕ), 0 < n →
    Nonempty (M.val ≅ tensorPower L.val n) → (IsRelativelyAmple p M ↔ IsRelativelyAmple p L)

def relativeFinite : Prop :=
  ∀ {Y X S : Scheme.{u}} (p : X ⟶ S) (f : Y ⟶ X) [IsFinite f]
    (L : LineBundle X) (M : LineBundle Y),
    Nonempty (M.val ≅ (Scheme.Modules.pullback f).obj L.val) →
    IsRelativelyAmple p L → IsRelativelyAmple (f ≫ p) M

def relative : Prop :=
  ∀ {X S : Scheme.{u}} [IsLocallyNoetherian S] (p : X ⟶ S)
    [LocallyOfFiniteType p] [QuasiCompact p] (L : LineBundle X),
    IsRelativelyAmple p L ↔ ∀ U : S.affineOpens,
      ∃ (hc : CompactSpace (p ⁻¹ᵁ U.1).toScheme)
        (h : IsLineBundle (L.val.restrict (p ⁻¹ᵁ U.1).ι)),
        let K : LineBundle (p ⁻¹ᵁ U.1).toScheme := ⟨_, h⟩
        @IsAmple _ hc K ∧ EmbedsEventually (p ∣_ U.1) K ∧
          (IsProper p → ClassicallyProjective (p ∣_ U.1))

def relativeConverse : Prop :=
  ∀ {X S : Scheme.{u}} (p : X ⟶ S) [QuasiCompact p] (L : LineBundle X),
    (∀ s : S, ∃ U : S.affineOpens, s ∈ U.1 ∧
      ∃ h : IsLineBundle (L.val.restrict (p ⁻¹ᵁ U.1).ι),
        @IsVeryAmple _ _ U.2 (p ∣_ U.1) ⟨_, h⟩) → IsRelativelyAmple p L

end Specs.GeoVolumeTwo.Ample
