import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.VeryAmpleDegreeOnCurves
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
universe u
noncomputable section

namespace GeoVolumeTwo
variable {k : Type u} [Field k] {X B : Scheme.{u}}

/-- Component dimensions use the subspace topology, allowing nilpotents. -/
def IsCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  LocallyOfFiniteType p ∧ QuasiCompact p ∧
    ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = 1

abbrev IsIntegralCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  SchemeFoundations.Specs.IntegralCurves.isCurve p

/-- ETA-A02 also applies to zero-dimensional schemes and mixed dimensions. -/
def HasDimensionAtMostOne (Y : Scheme.{u}) : Prop := schemeDimension Y ≤ 1

abbrev IsSmoothRelativeCurve (f : X ⟶ B) : Prop :=
  SmoothOfRelativeDimension 1 f

/-- No connectedness or properness is implicit. -/
def IsSmoothCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsCurve p ∧ IsSmoothRelativeCurve p

def IsProjectiveCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsCurve p ∧ ClassicallyProjective p

def IsSmoothProperCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsSmoothCurve p ∧ IsProper p

def IsSmoothProjectiveCurve (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsSmoothCurve p ∧ ClassicallyProjective p

/-- Used for smooth projective connected curves. As in Volume I the
numerical formula can be evaluated independently of the hypotheses. -/
abbrev genus (p : X ⟶ Spec (CommRingCat.of k)) : ℕ :=
  Specs.SchemeFoundations.CurveRiemannRoch.genus p

/-- Euler characteristic difference on projective curves. -/
abbrev lineBundleDegree (p : X ⟶ Spec (CommRingCat.of k)) (L : LineBundle X) : ℤ :=
  Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.lineBundleDegree p L

/-- Sum of local orders weighted by residue degrees on integral curves. -/
abbrev cartierDegree (p : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] (D : CartierDiv X) : ℤ :=
  Specs.SchemeFoundations.CurveRiemannRoch.cartierDegree p D

/-- Constant degree on all geometric fibres of a family of projective curves.
The line on each fibre is the actual module pullback. -/
def HasRelativeDegree (f : X ⟶ B) (L : LineBundle X) (d : ℤ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B),
    let M := (moduleBaseChange (Over.mk f) b).obj L.val
    ∃ h : IsLineBundle M, lineBundleDegree (structureMap (Over.mk f) b) ⟨M, h⟩ = d

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Curves
open _root_.GeoVolumeTwo

def curvePredicateType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (CommRingCat.of k)) → Prop
def HasDimensionAtMostOneType := Scheme.{u} → Prop
def IsSmoothRelativeCurveType := ∀ {X B : Scheme.{u}}, (X ⟶ B) → Prop
def genusType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (CommRingCat.of k)) → ℕ
def lineBundleDegreeType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (CommRingCat.of k)) → LineBundle X → ℤ
def cartierDegreeType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (CommRingCat.of k)) → [IsIntegral X] → [IsLocallyNoetherian X] →
    CartierDiv X → ℤ
def HasRelativeDegreeType := ∀ {X B : Scheme.{u}}, (X ⟶ B) → LineBundle X → ℤ → Prop

def integralCurve_iff : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)),
    IsIntegralCurve p ↔ IsIntegral X ∧ IsCurve p

def smoothRelativeCurve_baseChange : Prop :=
  ∀ {B T : Scheme.{u}} (Y : Over B) (g : T ⟶ B),
    IsSmoothRelativeCurve Y.hom → IsSmoothRelativeCurve (structureMap Y g)

def genus_eq : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)),
    genus p = cohomologyDimension p (unit X) 1

def lineBundleDegree_eq : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (L : LineBundle X) (hL : HasFiniteCohomology p L.val) (hO : HasFiniteCohomology p (unit X)),
    lineBundleDegree p L = eulerCharacteristic p L.val hL - eulerCharacteristic p (unit X) hO

end Specs.GeoVolumeTwo.Curves
