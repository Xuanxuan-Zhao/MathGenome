import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MODA04
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveRR

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles (dualIsLineBundle tensorLineBundle pullbackLineBundle dualLineBundle tensorMap)
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.GeoVolumeTwo.LineMaps
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.PicOpen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {T U : SchemeOverRing k}

/-- Test the rigidified class over every geometric point, using every
representative of the fibre class. -/
def Good (a : PicRigid e T) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : FieldPoint T K)
    (A : Pair e (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
    classOfPair A = pull f a →
    cohomologyDimension (k := K) (proj X _) A.line.val 0 = 1 ∧
    cohomologyDimension (k := K) (proj X _) A.line.val 1 = 0

def Degree (a : PicRigid e T) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (f : FieldPoint T K)
    (A : Pair e (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
    classOfPair A = pull f a →
    lineBundleDegree (k := K) (proj X _) A.line = genus X.hom

abbrev Div (X : SchemeOverRing k) (T : SchemeOverRing k) :=
  Divisor.Family X (some (genus X.hom)) T

def abel (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u}) (D : Div X T) :=
  lineClass e T (Divisor.twist X h dualIsLineBundle D)

/-- The ideal is the image of p* p_* L ⊗ L⁻¹ → O. -/
def Evaluation (A : Pair e T) (D : Div X T) : Prop :=
  let p := proj X T
  let N := (Scheme.Modules.pushforward p).obj A.line.val
  let v := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app A.line.val
  ∃ h : IsLineBundle N,
    let M := tensorLineBundle (pullbackLineBundle p ⟨N,h⟩) (dualLineBundle A.line)
    let w : M.val ⟶ _ := tensorMap v (𝟙 (dual A.line.val)) ≫ (evaluationIso A.line).hom
    ∃ hi : ∀ V, Function.Injective (w.app V),
      Defines ⟨M, w, hi⟩ (Divisor.effective X D)

def OpenAt (a : PicRigid e T) : Prop :=
  ∃ W : T.left.Opens, ∀ {U : SchemeOverRing k} (f : U ⟶ T),
    Good (pull f a) ↔ Set.range f.left ⊆ (W : Set T.left)

def Hyp (X : SchemeOverRing k) : Prop :=
  IsCurve X.hom ∧ Smooth X.hom ∧ ClassicallyProjective X.hom ∧ GeometricallyIntegral X.hom

def locus : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X) (T : SchemeOverRing k) (a : PicRigid e T),
      OpenAt a ∧ (Good a → Degree a)

def chart : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X) (h : cartier.{u}),
    (∀ {U T : SchemeOverRing k} (f : U ⟶ T) (D : Div X T),
      abel e h (Divisor.pull X f D) = pull f (abel e h D)) ∧
    (∀ (T : SchemeOverRing k) (A : Pair e T), Good (classOfPair A) →
      (∃! D : Div X T, abel e h D = classOfPair A) ∧
      ∀ D : Div X T, abel e h D = classOfPair A ↔ Evaluation A D) ∧
    ∃ (H : SchemeOverRing k) (r : (Divisor.presheaf X (some (genus X.hom))).RepresentableBy H)
      (V : SchemeOverRing k) (i : V ⟶ H), IsOpenImmersion i.left ∧
      (∀ (T : SchemeOverRing k) (g : T ⟶ H),
        Good (abel e h (r.homEquiv g)) ↔ ∃ f : T ⟶ V, f ≫ i = g) ∧
      ∃ c : ∀ T : SchemeOverRing k, (T ⟶ V) ≃ {a : PicRigid e T // Good a},
        (∀ T f, (c T f).val = abel e h (r.homEquiv (f ≫ i))) ∧
        ∀ {U T : SchemeOverRing k} (f : U ⟶ T) (g : T ⟶ V),
          (c U (f ≫ g)).val = pull f (c T g).val
end Specs.GeoVolumeTwo.PicOpen
