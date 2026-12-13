import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import Mathlib.RingTheory.Artinian.Ring

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaLineSections
open _root_.GeoVolumeTwo

abbrev line (A : CommRingCat.{u}) := projectiveSpace (Spec A) 1

def basis {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {G : X.Modules} {n : ℕ} (v : Fin n → Γ(G, ⊤)) : Prop :=
  Function.Bijective (fun a : Fin n → A =>
    ∑ i, ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom (a i) • v i)

def special {A : CommRingCat.{u}} [IsLocalRing A] (G : (line A).left.Modules) : Prop :=
  IsZero (Specs.SchemeFoundations.CoherentBaseChange.fiberCohomology (line A).hom G 1
    ⟨IsLocalRing.maximalIdeal A, inferInstance⟩)

def sections : Prop :=
  ∀ (A : CommRingCat.{u}) [IsArtinianRing A] [IsLocalRing A]
    (G : (line A).left.Modules), IsFiniteLocallyFree G → special G →
    (∃ (n : ℕ) (v : Fin n → Γ(G, ⊤)), basis (line A).hom v) ∧
    ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension (line A).hom φ),
      IsZero ((cohomology ⊤ 1).obj (T.coefficient G)) ∧
      ∀ {n : ℕ} (v : Fin n → Γ(G, ⊤)), basis (line A).hom v →
        basis T.structureMap (G := T.coefficient G) (fun i => pullSection T.projection (v i))

def lift : Prop :=
  ∀ {A B : CommRingCat.{u}} [IsArtinianRing A] [IsLocalRing A]
    [IsArtinianRing B] [IsLocalRing B] (φ : A ⟶ B),
    Function.Surjective φ.hom → IsNilpotent (RingHom.ker φ.hom) →
    ∀ (T : BaseExtension (line A).hom φ) (G : (line A).left.Modules),
      IsFiniteLocallyFree G → special G →
      ∀ {n : ℕ} (v : Fin n → Γ(T.coefficient G, ⊤)), basis T.structureMap v →
        ∃ w : Fin n → Γ(G, ⊤), basis (line A).hom w ∧
          ∀ i, pullSection T.projection (w i) = v i

end Specs.GeoVolumeTwo.EtaLineSections
