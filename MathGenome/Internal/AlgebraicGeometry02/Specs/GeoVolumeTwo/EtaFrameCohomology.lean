import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import Mathlib.RingTheory.Artinian.Ring

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (restrictSection tensorSection nonvanishing)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFrameCohomology
open _root_.GeoVolumeTwo Specs.GeoVolumeTwo.EtaLineSections

def frame : Prop :=
  ∀ {A B : CommRingCat.{u}} [IsArtinianRing A] [IsLocalRing A]
    [IsArtinianRing B] [IsLocalRing B] (φ : A ⟶ B),
    Function.Surjective φ.hom → IsNilpotent (RingHom.ker φ.hom) →
    ∀ (q : Tuple (line A).left 1), (∃ C : StandardCharts (Spec A) 1, IsUniversal C q ∧ HasChartCoordinates C q (𝟙 (line A))) →
    ∀ (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1),
    IsPulledBack T.projection q t →
    ∀ (G : (line A).left.Modules), IsFiniteLocallyFree G →
    ∀ (F : T.scheme.Modules) (e : T.coefficient G ≅ F)
      {r s : ℕ} (v : Fin r → Γ(F, ⊤)) (M : Fin r → Fin s → Fin 2 → B),
    (∀ i : Fin 2,
          let U := nonvanishing (t.sectionAt i)
          let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (t.sectionAt k)
          IsAffineOpen U ∧ Function.Bijective (fun a : Γ(T.scheme, U) => a • x i) ∧
          ∃ z : Fin 2 → Γ(T.scheme, U), (∀ k, z k • x i = x k) ∧
            let m := fun (b : Fin s → Γ(T.scheme, U)) (j : Fin r) =>
              ∑ l, (∑ k, ((Scheme.ΓSpecIso _).inv ≫ T.structureMap.appLE ⊤ U le_top).hom (M j l k) * z k) * b l
            let ev := fun a : Fin r → Γ(T.scheme, U) =>
              ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (v j)
            (∃ d : (Fin r → Γ(T.scheme, U)) →ₗ[Γ(T.scheme, U)] (Fin s → Γ(T.scheme, U)),
              ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
              ∀ a, ev a = 0 ↔ ∃ b, m b = a) →
    basis T.structureMap v ∧
      special G

end Specs.GeoVolumeTwo.EtaFrameCohomology
