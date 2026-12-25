import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum unitInterval Topology
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs

universe u

namespace JointGeometry.StableWedges.Specs

open private continuous_to_kification continuous_from_kification_id compactlyGenerated_kification
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- The based product with the compactly generated refinement of the product topology. -/
def productSpace {J : Type u} (X : J → BasedSpace.{u}) : BasedSpace.{u} :=
  @based (∀ i, X i) (compactlyGenerated.{u} (∀ i, X i)) (fun i => (X i).point)

theorem productSpace_isCGWH {J : Type u} (X : J → BasedSpace.{u})
    (h : ∀ i, IsCGWH (X i)) : IsCGWH (productSpace X) := by
  refine ⟨@compactlyGenerated_kification (∀ i, X i) inferInstance, ?_⟩
  intro K a b
  have hId : Continuous[(productSpace X).space.str, inferInstance]
      (fun x : productSpace X => (show ∀ i, X i from x)) :=
    @continuous_from_kification_id (∀ i, X i) inferInstance
  have ha := hId.comp a.continuous
  have hb := hId.comp b.continuous
  have he : {x | a x = b x} = ⋂ i, {x | a x i = b x i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h => congrFun h, fun h => funext h⟩
  rw [he]
  exact isClosed_iInter fun i => (h i).2 K
    ⟨fun x => a x i, (continuous_apply i).comp ha⟩
    ⟨fun x => b x i, (continuous_apply i).comp hb⟩

def productSpaceProjection {J : Type u} (X : J → BasedSpace.{u}) (i : J) :
    BasedMap (productSpace X) (X i) := by
  have hId : Continuous[(productSpace X).space.str, inferInstance]
      (fun x : productSpace X => (show ∀ i, X i from x)) :=
    @continuous_from_kification_id (∀ i, X i) inferInstance
  exact ⟨⟨fun x => x i, (continuous_apply i).comp hId⟩, rfl⟩

def productSpaceLift {J : Type u} {X : J → BasedSpace.{u}} {Y : BasedSpace.{u}}
    (h : UCompactlyGeneratedSpace.{u} Y) (f : ∀ i, BasedMap Y (X i)) :
    BasedMap Y (productSpace X) := by
  letI := h
  refine ⟨⟨fun y i => f i y, ?_⟩, funext fun i => (f i).point_eq⟩
  apply continuous_from_uCompactlyGeneratedSpace _
  intro K g
  exact continuous_to_kification
    ⟨fun x i => f i (g x), continuous_pi fun i => (f i).hom.continuous.comp g.continuous⟩

/-- The level product of convenient spectra, formed in compactly generated spaces. -/
def productSpectrum {J : Type u} (E : J → ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} := by
  let X n := fun i => (E i).obj.stage n
  have h n := productSpace_isCGWH (X n) (fun i => (E i).property n)
  exact ⟨{
    stage := fun n => productSpace (X n)
    structureMap := fun n =>
      productSpaceLift (suspension_isCGWH _ (h n)).1 fun i =>
        ((E i).obj.structureMap n).comp (suspMap (productSpaceProjection (X n) i))
  }, h⟩

def productProjection {J : Type u} (E : J → ConvenientSpectrum.{u}) (i : J) :
    productSpectrum E ⟶ E i :=
  ⟨{
    level := fun n => productSpaceProjection (fun k => (E k).obj.stage n) i
    commute := fun _ _ _ => rfl
  }⟩

/-- The canonical map out of the direct sum is induced by the wedge inclusions. -/
def wedgePiComparison {J : Type u} (E : J → ConvenientSpectrum.{u}) (j : ℤ) :
    (⨁ i, stablePi (E i).obj j) →+ stablePi (convenientWedge E).obj j := by
  classical
  exact DirectSum.toAddMonoid fun i => (stablePiMap (convenientWedgeSummand E i).hom j).hom

/-- The canonical map into the product is induced by the level projections. -/
def productPiComparison {J : Type u} (E : J → ConvenientSpectrum.{u}) (j : ℤ) :
    stablePi (productSpectrum E).obj j →+ (∀ i, stablePi (E i).obj j) :=
  AddMonoidHom.pi fun i => (stablePiMap (productProjection E i).hom j).hom

namespace Expected

/-- Stable homotopy of a wedge of CW spectra is the direct sum, also for finite
and empty families. There is no uniform bound on the family. -/
def wedgePi : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, HasCWStructure (E i).obj) → ∀ j : ℤ,
      Function.Bijective (wedgePiComparison E j)

def wedgeCoproduct : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, HasCWStructure (E i).obj) →
    Nonempty (IsColimit (Cofan.mk (stableLocalization.obj (convenientWedge E))
      (fun i => stableLocalization.map (convenientWedgeSummand E i))))

def productIsOmega : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, IsOmegaSpectrum (E i).obj) → IsOmegaSpectrum (productSpectrum E).obj

def omegaProduct : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, IsOmegaSpectrum (E i).obj) →
    Nonempty (IsLimit (Fan.mk (stableLocalization.obj (productSpectrum E))
      (fun i => stableLocalization.map (productProjection E i))))

def omegaProductPi : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, IsOmegaSpectrum (E i).obj) → ∀ j : ℤ,
      Function.Bijective (productPiComparison E j)

def wedgeCohomology : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, HasCWStructure (E i).obj) → ∀ (H : ConvenientSpectrum.{u}) (q : ℤ),
    Function.Bijective (fun f : representedCohomology (convenientWedge E) H q =>
      fun i => stableLocalization.map (convenientWedgeSummand E i) ≫ f :
        representedCohomology (convenientWedge E) H q → ∀ i, representedCohomology (E i) H q)

end Expected
end JointGeometry.StableWedges.Specs
