import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles
import Mathlib.Data.ZMod.QuotientGroup

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05.Moore
open SphereDegreeSpec Sequential TriangleSpec

abbrev EndSphere (i : ℕ) := BasedMap (X.{u} i) (X i)
abbrev Orientation (i : ℕ) := (H (k i + 2)).obj (X.{u} i).space ≃+ ℤ

def stem {i : ℕ} (f : EndSphere.{u} i) : stablePi sphereSpectrum.{u} 0 :=
  colimit.ι D.{u} i (Quotient.mk' (mapLoop f (q i)))

/-- Cellular differential in oriented coordinates for a stable cell attached to
a sphere. The lower skeleton modulo its basepoint is the sphere itself, so
the incidence map is just the attaching map on top integral homology. -/
def boundary {i : ℕ} (f : EndSphere.{u} i) (e : Orientation.{u} i) : ℤ →+ ℤ :=
  e.toAddMonoidHom.comp (((H (k i + 2)).map (TopCat.ofHom f.hom)).hom.toAddMonoidHom.comp
    e.symm.toAddMonoidHom)

/-- Reduced integral cellular homology of the two-cell presentation.
Desuspending by the sphere dimension puts the cells in degrees 0 and 1.
The only possibly nonzero differential goes from 1 to 0. -/
def cellularH {i : ℕ} (f : EndSphere.{u} i) (e : Orientation.{u} i) (j : ℤ) :
    AddCommGrpCat.{0} :=
  if j = 0 then AddCommGrpCat.of (ℤ ⧸ (boundary f e).range)
  else if j = 1 then AddCommGrpCat.of (boundary f e).ker
  else AddCommGrpCat.of PUnit

def down (E : stableCategory.{u} ≌ stableCategory.{u}) : ℕ → stableCategory.{u} ⥤ stableCategory.{u}
  | 0 => 𝟭 _
  | n+1 => down E n ⋙ E.inverse

def coneModel {i : ℕ} (E : stableCategory.{u} ≌ stableCategory.{u})
    (f : EndSphere.{u} i) (hc : IsCGWH (mappingCone f)) :=
  (down E (k i + 2)).obj (L.obj (suspensionSpectrumOf ⟨mappingCone f,hc⟩))

def result : Prop :=
  (∃ p : Preadditive (stableCategory.{u}), letI := p
    ∃ hx : IsCGWH (X.{u} 0),
      let A : Spaces.Objects := ⟨X 0,hx⟩
      ∀ (m : ℤ) (f : EndSphere.{u} 0), stem f = m • sphereUnit →
        L.map (freeMap (X := A) (Y := A) f) = m • 𝟙 _) ∧
  SphereDegreeSpec.calculation.{u} ∧
  (∀ (A : ConvenientSpectrum.{u}) (j : ℤ),
    Nonempty (stableGroup (suspensionFunctor.obj A) (j+1) ≅ stableGroup A j)) ∧
  ∃ E : stableCategory.{u} ≌ stableCategory.{u},
    Nonempty ((suspensionFunctor ⋙ L) ≅ L ⋙ E.functor) ∧
    ∀ i : ℕ, ∃ (hx : IsCGWH (X.{u} i)) (e : Orientation.{u} i),
      ∀ m : ℤ, m ≠ 0 →
      (∃ f : EndSphere.{u} i, stem f = m • sphereUnit) ∧
      ∀ f : EndSphere.{u} i, stem f = m • sphereUnit →
        (∃ hc : IsCGWH (mappingCone f),
          let A : Spaces.Objects := ⟨X i,hx⟩
          Nonempty (coneModel E f hc ≅ (down E (k i + 2)).obj
            (L.obj (convenientMappingCofiber (freeMap (X := A) (Y := A) f))))) ∧
        (∀ z, boundary f e z = m * z) ∧
        Nonempty (cellularH f e 0 ≃+ ZMod m.natAbs) ∧
        (∀ j : ℤ, j ≠ 0 → Subsingleton (cellularH f e j)) ∧
        (m.natAbs = 1 → Subsingleton (cellularH f e 0))

end IndexGeometry.TOP05.Moore
