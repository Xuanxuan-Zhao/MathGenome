import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatCharts

open AlgebraicGeometry CategoryTheory Limits
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo GeoVolumeTwo.EtaFlatLift GeoVolumeTwo.EtaBundleMatrix
open Specs.SchemeFoundations.RepresentableProjectivePoints (IsPulledBack pullSection)
open SchemeFoundations.LineBundleSpecs (tensorSection restrictSection)
open Specs.GeoVolumeTwo.EtaFlatCharts
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaFlatReadBaseChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Chart.read expressed independently by the graph of division by the
coordinate frame on the whole chart, followed by evaluation on the probe. -/
def value {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) {D : Probe C} (t : D.overBase ⟶ test R A)
    (e : ℤ) (x : Γ(twisted G W e,⊤)) (y : sections W t) : Prop :=
  ∃ (a : Γ(pushed G W,chart G D.i))
    (l : ⊤ ≤ EtaFlatCharts.fst W t ⁻¹ᵁ (toLine G W ⁻¹ᵁ chart G D.i)),
    tensorSection (pushed G W) _ _ a (powerSection G D.i e) =
      restrictSection (homOfLE le_top) x ∧
    (EtaFlatCharts.fst W t).appLE _ ⊤ l a = y

def comparison : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (G : Geometry C A) (H : Geometry C B) (q : A →ₐ[R] B)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom]
    (V : (total Z (test R B)).Etale) [IsFinite V.hom]
    (g : V.left ⟶ W.left) (h : IsPullback g V.hom W.hom (changeTotal Z (along q))),
    ∃ p : (P (.of B)).left ⟶ (P (.of A)).left,
      IsPullback p (P (.of B)).hom (P (.of A)).hom (along q).left ∧
      p ≫ G.p = H.p ∧ IsPulledBack p G.q H.q ∧
      IsPullback g (toLine H V) (toLine G W) p ∧
      Nonempty ((Scheme.Modules.pullback p).obj (pushed G W) ≅ pushed H V) ∧
      ∀ e : ℤ, ∃ i : (Scheme.Modules.pullback p).obj (twisted G W e) ≅ twisted H V e,
        ∀ (D : Probe C) (t : D.overBase ⟶ test R B) x,
          ∃ y, value G W (t ≫ along q) e x y ∧
            value H V t e (i.hom.app ⊤ (pullSection p x)) ((localChange q g h t).appTop y)
end Specs.GeoVolumeTwo.EtaFlatReadBaseChange
