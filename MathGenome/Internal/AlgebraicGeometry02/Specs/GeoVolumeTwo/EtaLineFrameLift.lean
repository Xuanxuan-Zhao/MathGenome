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
namespace Specs.GeoVolumeTwo.EtaLineFrameLift
open _root_.GeoVolumeTwo Specs.GeoVolumeTwo.EtaLineSections

/-- G is the lifted, already twisted bundle. The quotient identification is
fixed before lifting, and all columns reduce in their original order. -/
def liftPresentation : Prop :=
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
    ∃ (w : Fin r → Γ(G, ⊤)) (N : Fin r → Fin s → Fin 2 → A),
      (basis (line A).hom w ∧ ∀ {D : CommRingCat.{u}} {ψ : A ⟶ D}
        (S : BaseExtension (line A).hom ψ), basis S.structureMap (G := S.coefficient G)
          (fun i => pullSection S.projection (w i))) ∧ (∀ i : Fin 2,
          let U := nonvanishing (q.sectionAt i)
          let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (q.sectionAt k)
          IsAffineOpen U ∧ Function.Bijective (fun a : Γ((line A).left, U) => a • x i) ∧
          ∃ z : Fin 2 → Γ((line A).left, U), (∀ k, z k • x i = x k) ∧
            let m := fun (b : Fin s → Γ((line A).left, U)) (j : Fin r) =>
              ∑ l, (∑ k, ((Scheme.ΓSpecIso _).inv ≫ (line A).hom.appLE ⊤ U le_top).hom (N j l k) * z k) * b l
            let ev := fun a : Fin r → Γ((line A).left, U) =>
              ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (w j)
            (∃ d : (Fin r → Γ((line A).left, U)) →ₗ[Γ((line A).left, U)] (Fin s → Γ((line A).left, U)),
              ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
              ∀ a, ev a = 0 ↔ ∃ b, m b = a) ∧
      (∀ i, e.hom.app ⊤ (pullSection T.projection (w i)) = v i) ∧
      ∀ i j k, φ.hom (N i j k) = M i j k

end Specs.GeoVolumeTwo.EtaLineFrameLift
