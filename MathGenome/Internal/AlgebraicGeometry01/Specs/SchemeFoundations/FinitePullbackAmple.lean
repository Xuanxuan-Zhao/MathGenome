import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmpleProjectiveImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.FinitePullbackAmple

open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints

/-- Positive powers of an ample line bundle give an affine cover whose inverse
images are the affine nonvanishing opens of the pulled-back sections. -/
def PullbackAmple : Prop :=
  ∀ {Y W : Scheme.{u}} (f : Y ⟶ W) [IsFinite f] [CompactSpace W]
    (L : LineBundle W), IsAmple L →
    letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
    ∃ K : LineBundle Y, K.val = (Scheme.Modules.pullback f).obj L.val ∧ IsAmple K ∧
    (∀ y : W, ∃ U ∈ ampleOpens L.val, y ∈ U) ∧
    ∀ (n : ℕ), 0 < n → ∀ (s : Section (tensorPower L.val n) ⊤),
      IsAffineOpen (nonvanishing s) →
      let U := f ⁻¹ᵁ nonvanishing s
      IsAffineOpen U ∧
      ∃ e : (Scheme.Modules.pullback f).obj (tensorPower L.val n) ≅ tensorPower K.val n,
        nonvanishing (e.hom.app ⊤ (pullSection f s)) = U

/-- Denominator clearing realizes the principal opens of each affine chart as
affine nonvanishing opens of positive powers. -/
def PrincipalOpens : Prop :=
  ∀ (Y : Scheme.{u}) [CompactSpace Y] [QuasiSeparatedSpace Y] (K : LineBundle Y)
    (r : ℕ), 0 < r → ∀ (s : Section (tensorPower K.val r) ⊤),
      IsAffineOpen (nonvanishing s) →
      ∀ a : Γ(Y, nonvanishing s), Y.basicOpen a ∈ ampleOpens K.val

/-- Over a field, a finite scheme over a proper scheme with an ample line bundle
admits a closed immersion into finite projective space over that field. -/
def ProjectiveOverProperAmple : Prop :=
  ∀ (k : Type u) [Field k] {Y W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of k)) [IsProper g]
    (f : Y ⟶ W) [IsFinite f] (L : LineBundle W),
    letI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace g
    IsAmple L →
    ∃ (m : ℕ) (j : Over.mk (f ≫ g) ⟶ projectiveSpace (Spec (CommRingCat.of k)) m),
      IsClosedImmersion j.left

/-- On finite schemes over projective space the pullback of the universal
twisting line is ample. Its coordinate sections give the inverse images of the
standard affine charts. This includes the finite model over the projective line. -/
def ProjectiveSpaceModel : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (Y : Scheme.{u})
    (f : Y ⟶ (projectiveSpace (Spec (CommRingCat.of k)) n).left) [IsFinite f],
    let P := projectiveSpace (Spec (CommRingCat.of k)) n
    ∃ (C : StandardCharts (Spec (CommRingCat.of k)) n) (q : Tuple P.left n)
      (K : LineBundle Y),
      IsUniversal C q ∧
      K.val = (Scheme.Modules.pullback f).obj q.line.val ∧
      (∀ i, nonvanishing (q.sectionAt i) = C.opens i ∧
        IsAffineOpen (f ⁻¹ᵁ C.opens i) ∧
        nonvanishing (pullSection f (q.sectionAt i)) = f ⁻¹ᵁ C.opens i) ∧
      (∃ hY : CompactSpace Y, @IsAmple Y hY K) ∧
      ∃ (m : ℕ) (j : Over.mk (f ≫ P.hom) ⟶ projectiveSpace (Spec (CommRingCat.of k)) m),
        IsClosedImmersion j.left

/-- In particular, a finite morphism to a projective scheme preserves
projectivity over the given field, as used for the finite Stein factor. -/
def ProjectiveOverProjective : Prop :=
  ∀ (k : Type u) [Field k] {Y W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of k))
    (f : Y ⟶ W) [IsFinite f] (n : ℕ)
    (i : Over.mk g ⟶ projectiveSpace (Spec (CommRingCat.of k)) n),
    IsClosedImmersion i.left →
    ∃ (m : ℕ) (j : Over.mk (f ≫ g) ⟶ projectiveSpace (Spec (CommRingCat.of k)) m),
      IsClosedImmersion j.left

end Specs.SchemeFoundations.FinitePullbackAmple
