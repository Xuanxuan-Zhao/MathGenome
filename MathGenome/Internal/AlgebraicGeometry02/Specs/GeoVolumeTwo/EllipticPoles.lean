import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticSpread
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivFamilies

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Elliptic
open Specs.GeoVolumeTwo.LineMaps
open SchemeFoundations.LineBundleSpecs (tensorPower tensorSection restrictSection sectionMap)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple pullSection HasChartCoordinates)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EllipticPoles
variable {B X : Scheme.{u}}

def cartier : Prop :=
  ∀ (B : Scheme.{u}) (_ : B ⟶ base) (F : Family B),
    IsClosedImmersion F.origin ∧ IsEffectiveCartier F.origin.ker ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ B),
      IsEffectiveCartier (F.origin.ker.comap (pullback.fst F.π g))

def geometric : Prop :=
  ∀ (B : Scheme.{u}) (_ : B ⟶ base) (F : Family B)
    (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ B),
    let p := structureMap (Over.mk F.π) g
    IsIntegral (pullback F.π g) ∧ topologicalKrullDim (pullback F.π g : Scheme.{u}) = 1 ∧
    ClassicallyProjective p

/-- Coefficients are functions on the base. -/
def BasisOver (p : X ⟶ B) {M : X.Modules} {m : ℕ} (v : Fin m → Γ(M, ⊤)) :=
  Function.Bijective (fun a : Fin m → Γ(B, ⊤) => ∑ i, p.appTop (a i) • v i)

/-- Local frames of the direct image with the same frames after every base
change, tested on affines. -/
def UniversalBasis (p : X ⟶ B) {M : X.Modules} {m : ℕ} (v : Fin m → Γ(M, ⊤)) :=
  BasisOver p v ∧ ∀ (T : Scheme.{u}) [IsAffine T] (g : T ⟶ B),
    BasisOver (pullback.snd p g) (fun i => pullSection (pullback.fst p g) (v i))

/-- Use the canonical higher direct image comparison on every cartesian square.
In degree zero this is the comparison for the direct image of the pole line. -/
def sections : Prop :=
  ∀ (B : Scheme.{u}) (_ : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E), D.val = F.origin.ker →
    ∀ s : RegularSection F.E, Defines s D → ∀ m : ℕ, 1 ≤ m →
    let M := tensorPower (dual s.M.val) m
    IsLocallyFreeOfRank ((Scheme.Modules.pushforward F.π).obj M) m ∧
    IsZero ((higherDirectImage F.π 1).obj M) ∧
    ∀ {Y T : Scheme.{u}} {a : Y ⟶ F.E} {q : Y ⟶ T} {g : T ⟶ B}
      (sq : IsPullback a q F.π g) (i : ℕ),
      IsIso (Specs.SchemeFoundations.HigherImageBaseChangeMap.comparisonValueOnSquare sq i M)

def powerSection {L : X.Modules} {V : X.Opens} (z : Γ(L,V)) :
    (m : ℕ) → Γ(tensorPower L m,V)
  | 0 => (1 : Γ(X,V))
  | n+1 => tensorSection _ L V (powerSection z n) z

def res {L : X.Modules} (V : X.Opens) (a : Γ(L,⊤)) : Γ(L,V) :=
  restrictSection (homOfLE le_top) a

/-- The two leading coefficients in a common frame along the origin.
The canonical section in this frame is a local parameter. -/
def Normalized (o : B ⟶ X) {L : X.Modules}
    (x : Γ(tensorPower L 2,⊤)) (y : Γ(tensorPower L 3,⊤)) :=
  ∃ (V : X.Opens) (e : Γ(L,V)), IsIso (sectionMap e) ∧
    ∃ a b : Γ(X,V), res V x = a • powerSection e 2 ∧ res V y = b • powerSection e 3 ∧
      ∃ h : ⊤ ≤ o ⁻¹ᵁ V, o.appLE V ⊤ h a = 1 ∧ o.appLE V ⊤ h b = 1

/-- Test monomials as functions away from the Cartier divisor, where z
trivializes the pole line. This open is schematically dense. -/
def Monomials {L : X.Modules} (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (v : Fin 3 → Γ(tensorPower L 3,⊤))
    (w : Fin 6 → Γ(tensorPower L 6,⊤)) :=
  ∀ (V : X.Opens), IsIso (sectionMap (res V z)) →
    ∃ a b : Γ(X,V), res V x = a • powerSection (res V z) 2 ∧
      res V y = b • powerSection (res V z) 3 ∧
      (∀ i, res V (v i) = ![1,a,b] i • powerSection (res V z) 3) ∧
      (∀ i, res V (w i) = ![1,a,b,a^2,a*b,a^3] i • powerSection (res V z) 6)

def Chart (p : X ⟶ B) (o : B ⟶ X) : Prop :=
  ∃ (D : EffectiveCartier X) (_ : D.val = o.ker) (s : RegularSection X) (_ : Defines s D),
    let L := dual s.M.val
    let z := asSection _ s.eval
    ∃ (x : Γ(tensorPower L 2,⊤)) (y : Γ(tensorPower L 3,⊤))
      (v : Fin 3 → Γ(tensorPower L 3,⊤)) (w : Fin 6 → Γ(tensorPower L 6,⊤)),
      Normalized o x y ∧ Monomials z x y v w ∧ UniversalBasis p v ∧ UniversalBasis p w ∧
      ∃ (C : StandardCharts B 2) (i : Over.mk p ⟶ projectiveSpace B 2)
        (h : SchemeFoundations.LineBundleSpecs.IsLineBundle (tensorPower L 3))
        (gen : SchemeFoundations.LineBundleSpecs.Generates (tensorPower L 3)
          (fun j : ULift.{u} (Fin 3) => v j.down)),
        IsClosedImmersion i.left ∧
        HasChartCoordinates C (T := Over.mk p) (⟨⟨_,h⟩,v,gen⟩ : Tuple X 2) i

def charts : Prop :=
  ∀ (B : Scheme.{u}) (_ : B ⟶ base) (F : Family B) (b : B),
    ∃ V : B.affineOpens, b ∈ V.1 ∧
      Chart (pullback.snd F.π V.1.ι)
        (pullback.lift (V.1.ι ≫ F.origin) (𝟙 _) (by simp [F.section_eq]))

end Specs.GeoVolumeTwo.EllipticPoles
