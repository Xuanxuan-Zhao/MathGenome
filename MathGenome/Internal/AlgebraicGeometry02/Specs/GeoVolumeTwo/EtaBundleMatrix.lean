import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Serre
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
namespace GeoVolumeTwo.EtaBundleMatrix

variable {A B : CommRingCat.{u}} {X : Scheme.{u}}

abbrev line (A : CommRingCat.{u}) := projectiveSpace (Spec A) 1

def Coordinates (A : CommRingCat.{u}) (q : Tuple (line A).left 1) : Prop :=
  ∃ C : StandardCharts (Spec A) 1, IsUniversal C q ∧ HasChartCoordinates C q (𝟙 (line A))

def scalar (p : X ⟶ Spec A) (U : X.Opens) : A →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom

variable {r s : ℕ}

def combine (p : X ⟶ Spec A) {G : X.Modules} (v : Fin r → Γ(G, ⊤))
    (a : Fin r → A) : Γ(G, ⊤) :=
  ∑ i, scalar p ⊤ (a i) • v i

def Frame (p : X ⟶ Spec A) {G : X.Modules} (v : Fin r → Γ(G, ⊤)) : Prop :=
  Function.Bijective (combine p v)

def UniversalFrame (p : X ⟶ Spec A) {G : X.Modules} (v : Fin r → Γ(G, ⊤)) : Prop :=
  Frame p v ∧ ∀ {D : CommRingCat.{u}} {φ : A ⟶ D} (T : BaseExtension p φ),
    Frame T.structureMap (G := T.coefficient G) (fun i => pullSection T.projection (v i))

/-- Coefficients of x₀ and x₁, in that order. -/
abbrev Pencil (A : CommRingCat.{u}) (r s : ℕ) := Fin r → Fin s → Fin 2 → A

/-- On each standard affine the matrix in the coordinate frame is split
injective and its image is exactly the relations among the quotient sections. -/
def Presents (p : X ⟶ Spec A) (q : Tuple X 1) {G : X.Modules}
    (v : Fin r → Γ(G, ⊤)) (M : Pencil A r s) : Prop :=
  ∀ i : Fin 2,
    let U := nonvanishing (q.sectionAt i)
    let x := fun k : Fin 2 => restrictSection (homOfLE (le_top : U ≤ ⊤)) (q.sectionAt k)
    IsAffineOpen U ∧ Function.Bijective (fun a : Γ(X, U) => a • x i) ∧
    ∃ z : Fin 2 → Γ(X, U), (∀ k, z k • x i = x k) ∧
      let m := fun (b : Fin s → Γ(X, U)) (j : Fin r) =>
        ∑ l, (∑ k, scalar p U (M j l k) * z k) * b l
      let ev := fun a : Fin r → Γ(X, U) =>
        ∑ j, a j • restrictSection (homOfLE (le_top : U ≤ ⊤)) (v j)
      (∃ d : (Fin r → Γ(X, U)) →ₗ[Γ(X, U)] (Fin s → Γ(X, U)),
        ∀ b, d (m b) = b) ∧ Function.Surjective ev ∧
        ∀ a, ev a = 0 ↔ ∃ b, m b = a

/-- The jth column is x₀ times the coordinates of x₁wⱼ minus
x₁ times the coordinates of x₀wⱼ. -/
def Diagonal (p : X ⟶ Spec A) (q : Tuple X 1) {H G : X.Modules}
    (e : tensor H q.line.val ≅ G) (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤))
    (M : Pencil A r s) : Prop :=
  ∀ j, combine p v (fun i => M i j 0) =
      e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 1)) ∧
    combine p v (fun i => M i j 1) =
      -e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 0))

def SpecialZero [IsLocalRing A] (p : X ⟶ Spec A) (G : X.Modules) : Prop :=
  IsZero (Specs.SchemeFoundations.CoherentBaseChange.fiberCohomology p G 1
    ⟨IsLocalRing.maximalIdeal A, inferInstance⟩)

def HasFrames (p : X ⟶ Spec A) (G : X.Modules) : Prop :=
  (∃ (n : ℕ) (v : Fin n → Γ(G, ⊤)), Frame p v) ∧
    ∀ {n : ℕ} (v : Fin n → Γ(G, ⊤)), Frame p v → UniversalFrame p v

def PresentationResult (p : X ⟶ Spec A) (q : Tuple X 1) (H G : X.Modules) : Prop :=
  HasFrames p G ∧ HasFrames p H ∧ Nonempty (tensor H q.line.val ≅ G) ∧
    ∀ (e : tensor H q.line.val ≅ G) {r s : ℕ} (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤)),
      Frame p v → Frame p w → ∃ M : Pencil A r s, Diagonal p q e v w M ∧ Presents p q v M

end GeoVolumeTwo.EtaBundleMatrix

namespace Specs.GeoVolumeTwo.EtaBundleMatrix
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.EtaBundleMatrix

def fieldPresentation : Prop :=
  ∀ (K : Type u) [Field K] (q : Tuple (line (CommRingCat.of K)).left 1),
    Coordinates (CommRingCat.of K) q → ∀ E : (line (CommRingCat.of K)).left.Modules,
    IsFiniteLocallyFree E → ∃ N : ℕ, ∀ n ≥ N,
      let H := tensor E (intPower q.line.val (.ofNat n))
      let G := tensor E (intPower q.line.val (.ofNat (n+1)))
      (∀ i : ℕ, 0 < i → IsZero ((cohomology ⊤ i).obj H) ∧ IsZero ((cohomology ⊤ i).obj G)) ∧
      PresentationResult (line (CommRingCat.of K)).hom q H G

/-- H and G denote the two consecutive twists, with arbitrary identification. -/
def artinPresentation : Prop :=
  ∀ (A : CommRingCat.{u}) [IsArtinianRing A] [IsLocalRing A]
    (q : Tuple (line A).left 1), Coordinates A q →
    ∀ H G : (line A).left.Modules, IsFiniteLocallyFree H → IsFiniteLocallyFree G →
    Nonempty (tensor H q.line.val ≅ G) →
    SpecialZero (line A).hom H → SpecialZero (line A).hom G →
    PresentationResult (line A).hom q H G

/-- G is the lifted, already twisted bundle. The quotient identification is
fixed before lifting, and all columns reduce in their original order. -/
def liftPresentation : Prop :=
  ∀ {A B : CommRingCat.{u}} [IsArtinianRing A] [IsLocalRing A]
    [IsArtinianRing B] [IsLocalRing B] (φ : A ⟶ B),
    Function.Surjective φ.hom → IsNilpotent (RingHom.ker φ.hom) →
    ∀ (q : Tuple (line A).left 1), Coordinates A q →
    ∀ (T : BaseExtension (line A).hom φ) (t : Tuple T.scheme 1),
    IsPulledBack T.projection q t →
    ∀ (G : (line A).left.Modules), IsFiniteLocallyFree G →
    ∀ (F : T.scheme.Modules) (e : T.coefficient G ≅ F)
      {r s : ℕ} (v : Fin r → Γ(F, ⊤)) (M : Pencil B r s),
    Presents T.structureMap t v M →
    Frame T.structureMap v ∧
    ∃ (w : Fin r → Γ(G, ⊤)) (N : Pencil A r s),
      UniversalFrame (line A).hom w ∧ Presents (line A).hom q w N ∧
      (∀ i, e.hom.app ⊤ (pullSection T.projection (w i)) = v i) ∧
      ∀ i j k, φ.hom (N i j k) = M i j k

end Specs.GeoVolumeTwo.EtaBundleMatrix
