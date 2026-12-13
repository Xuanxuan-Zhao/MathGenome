import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProperConstants
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES02

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.Rigid SchemeFoundations.LineBundles
universe u t
noncomputable section
namespace Specs.GeoVolumeTwo.RigidPic
set_option backward.isDefEq.respectTransparency false

def rigidity : Prop :=
  ∀ {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (e : Over.mk (𝟙 _) ⟶ X) (T : Over (Spec (CommRingCat.of k)))
    (A : Pair e T) (i : A.line.val ≅ A.line.val),
    (Scheme.Modules.pullback (mark e T)).map i.hom ≫ A.frame.hom = A.frame.hom →
    i.hom = 𝟙 _

/-- The first isomorphism theorem presentation of the relative Picard group.
The quotient maps are natural on the entire slice. -/
def groups : Prop :=
  ∀ {S : Scheme.{u}} {X : Over S} (e : Over.mk (𝟙 S) ⟶ X),
  ∃ G : ∀ T : Over S, CommGroup (PicRigid e T),
    letI := G
    ∃ q : ∀ T : Over S, Pic (space X T) →* PicRigid e T,
      (∀ T (a b : PicRigid e T), a * b = product a b) ∧
      (∀ T L, q T (picClass L) = lineClass e T L) ∧
      (∀ T, Function.Surjective (q T)) ∧
      (∀ T a, q T a = 1 ↔ ∃ b, pullbackPicClass (proj X T) b = a) ∧
      (∀ {T U} (f : U ⟶ T) a, pull f (q T a) = q U (pullbackPicClass (testMap X f) a)) ∧
      (∀ {T U : Over S} (f : U ⟶ T), pull (e := e) f 1 = 1 ∧
        ∀ a b : PicRigid e T, pull f (a * b) = pull f a * pull f b) ∧
      (∀ {K : Type u} [Field K] (g : Spec (CommRingCat.of K) ⟶ S),
        Function.Bijective (q (Over.mk g)))

/-- Matching families for all fpqc coverings, including fppf coverings. -/
def descent : Prop :=
  ∀ {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (e : Over.mk (𝟙 _) ⟶ X) {ι : Type t} {T : Over (Spec (CommRingCat.of k))}
    {U : ι → Over (Spec (CommRingCat.of k))} (f : ∀ i, U i ⟶ T),
    Presieve.ofArrows (fun i => (U i).left) (fun i => (f i).left) ∈
      Scheme.fpqcPrecoverage T.left →
    ∀ a : ∀ i, PicRigid e (U i),
      (∀ (i j : ι) (V : Over (Spec (CommRingCat.of k))) (r : V ⟶ U i) (s : V ⟶ U j),
        r ≫ f i = s ≫ f j → pull r (a i) = pull s (a j)) →
      ∃! b : PicRigid e T, ∀ i, pull (f i) b = a i

end Specs.GeoVolumeTwo.RigidPic
