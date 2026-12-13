import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveUnits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Picard
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
namespace GeoVolumeTwo.Etale.Trace
variable (d : rootsDescent.{u}) (X : Scheme.{u}) (l : ℕ)
abbrev Top := (H AddCommGrpCat.{u} X 2).obj (rootsSheaf d X l)
abbrev Eqv := Top d X l ≃+ ZMod l
abbrev Sequence (w : kummerIn d X l ≫ kummerPower d X l = 0) :=
  ShortComplex.mk _ _ w

def boundary {w : kummerIn d X l ≫ kummerPower d X l = 0}
    (h : (Sequence d X l w).ShortExact) : H1 (Gm d X) ⟶ Top d X l :=
  (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ
    ((RGamma AddCommGrpCat.{u} X).mapTriangle.obj (triangle h)) 1 2 rfl

variable (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
def Normalized {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) (t : Eqv d X l) : Prop :=
  ∃ (w : kummerIn d X l ≫ kummerPower d X l = 0) (h : (Sequence d X l w).ShortExact),
    (Function.Surjective (boundary d X l h)) ∧
    (∀ x, boundary d X l h x = 0 ↔ ∃ y : H1 (Gm d X), l • y = x) ∧
    ∀ L : LineBundle X, t (boundary d X l h (e X (picClass L))) = (lineBundleDegree p L : ZMod l)
end GeoVolumeTwo.Etale.Trace
namespace Specs.GeoVolumeTwo.EtaTrace
open _root_.GeoVolumeTwo.Etale.Trace

def result : Prop := ∀ d : rootsDescent.{u},
  ∃ (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (cl : ∀ X : Scheme.{u}, Torsor (Gm d X) → H1 (Gm d X)),
    (∀ X, Function.Surjective (cl X)) ∧
    (∀ X P L, Bases P L ↔ cl X P = e X (picClass L)) ∧
    (∀ X P {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage (M := Gm d X) V (difference P V s) h ↔ h = cl X P) ∧
    (∀ X (L K : LineBundle X) (h : IsLineBundle (tensor L.val K.val)),
      e X (picClass ⟨tensor L.val K.val, h⟩) = e X (picClass L) + e X (picClass K)) ∧
    ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X],
      topologicalKrullDim X = 1 → IsIntegral X ∧ ClassicallyProjective p ∧
      ∀ l : ℕ, l.Prime → IsUnit (l : k) →
      (∀ q : ℕ, 2 < q → IsZero ((H AddCommGrpCat.{u} X q).obj (rootsSheaf d X l)) ∧
        IsZero ((H AddCommGrpCat.{u} X q).obj
          ((constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))))) ∧
      ∃ t : Eqv d X l, Normalized d X l e p t ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K],
        let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
        let f := pullback.fst p g
        ∃ t' : Eqv d (pullback p g) l, Normalized d _ l e (k := K) (pullback.snd p g) t' ∧
          ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
            (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
            (x : Top d X l),
            t' (Slice.pullCohomology s f hf (rootsPull d (c := c) s.adj f l) 2 x) = t x
end Specs.GeoVolumeTwo.EtaTrace
