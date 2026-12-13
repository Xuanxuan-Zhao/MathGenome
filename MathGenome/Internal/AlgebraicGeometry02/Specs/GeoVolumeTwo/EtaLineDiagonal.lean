import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.LineBundleSpecs (restrictSection tensorSection nonvanishing)
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaLineDiagonal
open _root_.GeoVolumeTwo EtaLineSections

def chartExact : Prop :=
  ∀ (A : CommRingCat.{u}) [IsArtinianRing A] [IsLocalRing A]
    (q : Tuple (line A).left 1),
    (∃ C : StandardCharts (Spec A) 1, IsUniversal C q ∧ HasChartCoordinates C q (𝟙 (line A))) →
    ∀ H G : (line A).left.Modules, IsFiniteLocallyFree H → IsFiniteLocallyFree G →
    special H → special G →
    ∀ (e : tensor H q.line.val ≅ G) {r s : ℕ}
      (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤)) (M : Fin r → Fin s → Fin 2 → A),
    let p := (line A).hom
    let scalar := fun (U : (line A).left.Opens) =>
      ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom
    (basis p v ∧ ∀ {D : CommRingCat.{u}} {φ : A ⟶ D} (T : BaseExtension p φ),
      basis T.structureMap (G := T.coefficient G) (fun i => pullSection T.projection (v i))) →
    (basis p w ∧ ∀ {D : CommRingCat.{u}} {φ : A ⟶ D} (T : BaseExtension p φ),
      basis T.structureMap (G := T.coefficient H) (fun i => pullSection T.projection (w i))) →
    (∀ j, (∑ i, scalar ⊤ (M i j 0) • v i) =
        e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 1)) ∧
      (∑ i, scalar ⊤ (M i j 1) • v i) =
        -e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 0))) →
  ∀ i : Fin 2,
    let U := nonvanishing (q.sectionAt i)
    let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (q.sectionAt k)
    IsAffineOpen U ∧ Function.Bijective (fun a : Γ((line A).left, U) => a • x i) ∧
    ∃ z : Fin 2 → Γ((line A).left, U), (∀ k, z k • x i = x k) ∧
      let m := fun (b : Fin s → Γ((line A).left, U)) (j : Fin r) =>
        ∑ l, (∑ k, scalar U (M j l k) * z k) * b l
      let ev := fun a : Fin r → Γ((line A).left, U) =>
        ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (v j)
      (∃ d : (Fin r → Γ((line A).left, U)) →ₗ[Γ((line A).left, U)] (Fin s → Γ((line A).left, U)),
        ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
        ∀ a, ev a = 0 ↔ ∃ b, m b = a

end Specs.GeoVolumeTwo.EtaLineDiagonal
