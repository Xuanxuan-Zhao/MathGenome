import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory Opposite
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open GeoVolumeTwo

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.BundleQuotients
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {P R : Over S}

def triangle (E : S.Modules) (g : R ⟶ P) :
    (modulePullback R.hom).obj E ≅
      (modulePullback g.left).obj ((modulePullback P.hom).obj E) :=
  (Scheme.Modules.pullbackCongr (Over.w g).symm).app E ≪≫
    (Scheme.Modules.pullbackComp g.left P.hom).symm.app E

def Universal (E : S.Modules) (P : Over S) (L : LineBundle P.left)
    (q : (modulePullback P.hom).obj E ⟶ L.val) : Prop :=
  Epi q ∧ ∀ (R : Over S) (K : LineBundle R.left)
    (r : (modulePullback R.hom).obj E ⟶ K.val), Epi r →
    ∃! g : R ⟶ P, ∃ e : (modulePullback g.left).obj L.val ≅ K.val,
      (triangle E g).hom ≫ (modulePullback g.left).map q ≫ e.hom = r

def UniversalType := ∀ {S : Scheme.{u}} (E : S.Modules) (P : Over S) (L : LineBundle P.left),
    ((modulePullback P.hom).obj E ⟶ L.val) → Prop

abbrev Free (S : Scheme.{u}) (r : ℕ) : S.Modules :=
  SheafOfModules.free (R := S.ringCatSheaf) (ULift.{u} (Fin r))

def existence : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules) (r : ℕ) (_ : Free S r ≅ E),
    ∃ (P : Over S) (L : LineBundle P.left) (q : (modulePullback P.hom).obj E ⟶ L.val),
      Universal E P L q

def comparison : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules) (P : Over S) (L : LineBundle P.left)
    (q : (modulePullback P.hom).obj E ⟶ L.val), Universal E P L q →
    ∀ (n : ℕ) (b : Free S (n+1) ≅ E) (C : StandardCharts S n),
    ∃ (e : P ≅ projectiveSpace S n) (t : Tuple P.left n)
      (v : Tuple (projectiveSpace S n).left n) (a : t.line.val ≅ L.val),
      IsUniversal C v ∧ IsPulledBack e.hom.left v t ∧
      HasChartCoordinates C t e.hom ∧
      ∀ i : Fin (n+1), a.hom.app ⊤ (t.sectionAt i) =
        ((Scheme.Modules.pullbackPushforwardAdjunction P.hom).homEquiv _ _ q).app ⊤
          ((E.freeHomEquiv b.hom (ULift.up i)).val (op ⊤))

end Specs.GeoVolumeTwo.BundleQuotients
