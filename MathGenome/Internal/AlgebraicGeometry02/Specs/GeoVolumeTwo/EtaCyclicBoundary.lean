import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTransfer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Transfer
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
namespace GeoVolumeTwo.Etale.Cyclic

abbrev Λ (X : Scheme.{u}) (l : ℕ) :=
  (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))

variable {X : Scheme.{u}} {l : ℕ}
abbrev GroupOf (X : Scheme.{u}) (l : ℕ) := Multiplicative (cyclicCoefficients X l)

def Realizes (P : Torsor (Λ X l)) (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)) : Prop :=
  EtaTorsor.SchemeTorsor Y r ∧
  ∃ e : ∀ U : X.Etale, (U ⟶ Y) ≃ Pts P U,
    (∀ U V (f : V ⟶ U) s, e V (f ≫ s) = res P f (e U s)) ∧
    ∀ U s m, e U (s ≫ r m) = P.act
      ((toSheafify X.smallEtaleTopology (cyclicPre X l)).app (op U) m.toAdd) (e U s)

def HasClass (P : Torsor (Λ X l)) (a : H1 (Λ X l)) : Prop :=
  ∀ {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
    ∀ s, CechImage V (difference P V s) a

variable {M A : AbSheaf X}
def power (t : M ⟶ M) : ℕ → (M ⟶ M)
  | 0 => 𝟙 M
  | j+1 => t ≫ power t j

def Filtration (l : ℕ) (t : M ⟶ M) (b : M ⟶ A) (D : ℕ → AbSheaf X)
    (i : ∀ j, D j ⟶ M) (q : ∀ j, M ⟶ D j) (g : ∀ j, D j ⟶ A) : Prop :=
  (∀ j, Mono (i j) ∧ Epi (q j) ∧ q j ≫ i j = power t j) ∧
  IsZero (D l) ∧
  ∀ j, j < l → q j ≫ g j = b ∧
    ∃ (u : D (j+1) ⟶ D j) (_ : u ≫ i j = i (j+1)) (w : u ≫ g j = 0),
      (ShortComplex.mk u (g j) w).ShortExact

def delta {B : AbSheaf X} {a : A ⟶ B} {b : B ⟶ A} {w : a ≫ b = 0}
    (h : (ShortComplex.mk a b w).ShortExact) :
    H1 A ⟶ (H AddCommGrpCat.{u} X 2).obj A :=
  (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ
    ((RGamma AddCommGrpCat.{u} X).mapTriangle.obj (triangle h)) 1 2 rfl

def Extension (b : M ⟶ A) {D₁ D₂ : AbSheaf X} (i₁ : D₁ ⟶ M) (i₂ : D₂ ⟶ M)
    (g : D₁ ⟶ A) : Prop :=
  ∃ (B : AbSheaf X) (π : M ⟶ B) (a : A ⟶ B) (z : B ⟶ A)
    (v : i₂ ≫ π = 0) (w : a ≫ z = 0) (h : (ShortComplex.mk a z w).ShortExact),
    (ShortComplex.mk i₂ π v).ShortExact ∧ i₁ ≫ π = g ≫ a ∧ π ≫ z = b ∧
    Function.Surjective (delta h)

def Conclusion (d : rootsDescent.{u}) (c : continuousChange.{u})
    (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)) : Prop :=
  let N := (F c Y.hom).obj (rootsSheaf d Y.left l)
  let A := rootsSheaf d X l
  ConnectedSpace Y.left ∧
  ∃ (σ : N ⟶ N) (b : N ⟶ A) (D : ℕ → AbSheaf X) (i : ∀ j, D j ⟶ N)
    (q : ∀ j, N ⟶ D j) (g : ∀ j, D j ⟶ A),
    (∀ (U : X.Etale) (x : Roots l (pullback U.hom Y.hom)),
      (show Roots l (pullback U.hom Y.hom) from σ.hom.app (op U) x) =
        resRoot l (pullback.map U.hom Y.hom U.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
          (𝟙 _) (by simp) (by simp)) x) ∧
    SheetSum d c Y.hom l b ∧ IsIso ((H AddCommGrpCat.{u} X 2).map b) ∧
    Filtration l (σ - 𝟙 N) b D i q g ∧
    IsZero ((H AddCommGrpCat.{u} X 3).obj (D 2)) ∧
    Extension b (i 1) (i 2) (g 1)
end GeoVolumeTwo.Etale.Cyclic

namespace Specs.GeoVolumeTwo.EtaCyclicBoundary
open _root_.GeoVolumeTwo.Etale.Cyclic
def result : Prop := ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X],
    topologicalKrullDim X = 1 → ∀ l : ℕ, l.Prime → IsUnit (l : k) →
    ∀ a : H1 (Λ X l), a ≠ 0 →
      (∃ P : Torsor (Λ X l), HasClass P a) ∧
      ∀ P : Torsor (Λ X l), HasClass P a →
        (∃ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Realizes P Y r) ∧
        ∀ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Realizes P Y r →
          Cyclic.Conclusion d c Y r
end Specs.GeoVolumeTwo.EtaCyclicBoundary
