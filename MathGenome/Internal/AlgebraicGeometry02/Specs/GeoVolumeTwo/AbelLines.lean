import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicCurve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProjBundle

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicCurve
open Specs.GeoVolumeTwo.PicOpen (Hyp)
open Specs.GeoVolumeTwo.ProjBundle Specs.GeoVolumeTwo.LineMaps
open SchemeFoundations.LineBundles (dualIsLineBundle tensorLineBundle pullbackLineBundle
  dualLineBundle tensorMap)
open Scheme.Modules

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.AbelLines
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X : SchemeOverRing k}
  {e : Over.mk (𝟙 _) ⟶ X} {S T : SchemeOverRing k}

abbrev V (A : Pair e S) := (pushforward (proj X S)).obj A.line.val

/-- The pullback of the evaluation map, with the two composite pullbacks identified. -/
def evaluate (A : Pair e S) (f : T ⟶ S) :
    (modulePullback (proj X T)).obj ((modulePullback f.left).obj (V A)) ⟶
      (pullPair f A).line.val :=
  let w : testMap X f ≫ proj X S = proj X T ≫ f.left := CategoryTheory.Limits.pullback.lift_snd _ _ _
  (pullbackComp (proj X T) f.left).hom.app _ ≫
    (pullbackCongr w.symm).hom.app _ ≫ (pullbackComp (testMap X f) (proj X S)).inv.app _ ≫
    (modulePullback (testMap X f)).map ((pullbackPushforwardAdjunction (proj X S)).counit.app A.line.val)

def comparison (A : Pair e S) (f : T ⟶ S) :
    (modulePullback f.left).obj (V A) ⟶ V (pullPair f A) :=
  (pullbackPushforwardAdjunction (proj X T)).homEquiv _ _ (evaluate A f)

def Large (X : SchemeOverRing k) (d : ℕ) : Prop := 2 * genus X.hom ≤ d + 1

def sections : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ {e : Over.mk (𝟙 _) ⟶ X} {S : SchemeOverRing k} (A : Pair e S) (d : ℕ),
    Large X d → OfDegree (classOfPair A) d →
    IsLocallyFreeOfRank (V A) (d + 1 - genus X.hom) ∧
    ∀ {T : SchemeOverRing k} (f : T ⟶ S), IsIso (comparison A f)

abbrev base (R : Over S.left) : SchemeOverRing k := Over.mk (R.hom ≫ S.hom)
abbrev arrow (R : Over S.left) : base (S := S) R ⟶ S := Over.homMk R.hom rfl

def Cuts (A : Pair e S) (R : Over S.left)
    (B : SubLine ((modulePullback R.hom).obj (V A))) {d : ℕ}
    (D : Divisor.Family X (some d) (base (S := S) R)) : Prop :=
  let f := arrow (S := S) R
  let p := proj X (base (S := S) R)
  let L := (pullPair f A).line
  let M := tensorLineBundle (pullbackLineBundle p B.L) (dualLineBundle L)
  let v := (modulePullback p).map B.i ≫ evaluate A f
  let w : M.val ⟶ _ := tensorMap v (𝟙 (dual L.val)) ≫ (evaluationIso L).hom
  ∃ hi : ∀ W, Function.Injective (w.app W), Defines ⟨M,w,hi⟩ (Divisor.effective X D)

def Fibre (h : cartier.{u}) (A : Pair e S) (d : ℕ) (R : Over S.left) :=
  {D : Divisor.Family X (some d) (base (S := S) R) //
    lineClass e _ (Divisor.twist X h dualIsLineBundle D) =
      classOfPair (pullPair (arrow (S := S) R) A)}

/-- On every test the classifying map pulls the universal divisor back
to the given divisor exactly when it pulls the universal subline back
to its line of defining sections. -/
def Identifies (h : cartier.{u}) (A : Pair e S) (d : ℕ) (M : Model (dual (V A))) : Prop :=
  ∃ B : SubLine ((modulePullback M.space.hom).obj (V A)),
    Transpose M.quotient B ∧ ClassifiesSub B ∧
    ∃ c : ∀ R : Over S.left, (R ⟶ M.space) ≃ Fibre h A d R,
      (∀ (R : Over S.left) (g : R ⟶ M.space) (N : SubLine ((modulePullback R.hom).obj (V A))),
        Cuts A R N (c R g).val ↔ ∃ i : (modulePullback g.left).obj B.L.val ≅ N.L.val,
          (modulePullback g.left).map B.i = i.hom ≫ N.i ≫ (triangle (V A) g).hom) ∧
      ∀ {R Q : Over S.left} (f : Q ⟶ R) (g : R ⟶ M.space),
        (c Q (f ≫ g)).val = Divisor.pull X
          (Over.homMk f.left (by simp [base, ← Category.assoc])) (c R g).val

def bundle : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ {e : Over.mk (𝟙 _) ⟶ X} {P : SchemeOverRing k} (R : Representation e P)
      (h : cartier.{u}) (d : ℕ), Large X d →
    ∀ {S : SchemeOverRing k} (i : S ⟶ P), OfDegree (R.classify S i) d →
    let A := pullPair i R.universal
    Nonempty (Model (dual (V A))) ∧ (∀ M : Model (dual (V A)), Identifies h A d M) ∧
      (d = 0 → ∀ (Q : Over S.left) (D : Fibre h A d Q), D.val.val = ⊤)

end Specs.GeoVolumeTwo.AbelLines
