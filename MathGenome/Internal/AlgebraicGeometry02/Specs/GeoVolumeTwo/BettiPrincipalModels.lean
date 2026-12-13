import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCap

noncomputable section
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.PrincipalModels
open Fundamental ProperPush

structure Presentation {X Y Z : Variety} (f : Y ⟶ X) (s : Γ(X.left,⊤)) (i : Z ⟶ X)
    {I : Type} {W : I → Variety} (j : ∀ r, W r ⟶ Y) (p : ∀ r, W r ⟶ Z) where
  D : Cap.Data
  E : Cap.Data
  hd : Cap.Good D
  he : Cap.Good E
  M : Model X D.rightPair
  N : Model Y E.rightPair
  g : Cap.Map E D
  pres : Presents f N M g.f
  zero : ∀ x, M.incl x ∈ D.left ↔ value (X := X) s x = 0
  preimage : ∀ y, N.incl y ∈ E.left ↔ value (X := X) s (Analytification.push f y) = 0
  L : Model Z (Cap.out D)
  inc : ∀ z, (L.incl z).val = M.incl (Analytification.push i z)
  P : I → Pair.{0}
  R : ∀ r, Model (W r) (P r)
  u : ∀ r, P r ⟶ Cap.out E
  inj : ∀ r, InjOn (u r).map (P r).subspaceᶜ
  branch : ∀ r w, ((u r).map ((R r).incl w)).val = N.incl (Analytification.push (j r) w)
  F : ∀ r, P r ⟶ Cap.out D
  realizes : ∀ r, Presents (p r) (R r) L (F r)
  commutes : ∀ r, u r ≫ g.onSupport = F r
  extendClass : ∀ a : HC (localPair (Fundamental.E 1) 0) 2,
    let Q : Pair := ⟨TopCat.of (Points X), {x | M.incl x ∉ D.left}⟩
    ∃ (b : HC (Cap.co D) 2) (k : Q ⟶ Cap.co D) (t : Q ⟶ localPair (Fundamental.E 1) 0),
      (∀ x, k.map x = M.incl x) ∧ (∀ x, t.map x 0 = value (X := X) s x) ∧
      pull k 2 b = pull t 2 a

def existence : Prop :=
  ∀ (X Y Z : Variety) (f : Y ⟶ X) (s : Γ(X.left,⊤)) (i : Z ⟶ X),
    good X → good Y → good Z → IsAffine X.left → IsAffine Y.left →
    IsIntegral X.left → IsIntegral Y.left → IsFinite f.left → Function.Surjective f.left →
    IsClosedImmersion i.left → IsReduced Z.left →
    (∀ x : X.left, x ∈ range i.left.base ↔ ¬ IsUnit (X.left.presheaf.germ ⊤ x trivial s)) →
    ∀ (I : Type) [Finite I] (W : I → Variety) (j : ∀ r, W r ⟶ Y) (p : ∀ r, W r ⟶ Z),
      (∀ r, good (W r)) → (∀ r, IsIntegral (W r).left) →
      (∀ r, IsClosedImmersion (j r).left) →
      (∀ r, (j r).left ≫ f.left = (p r).left ≫ i.left) →
      (∀ y : Y.left, f.left y ∈ range i.left.base ↔ ∃ r, y ∈ range (j r).left.base) →
      Nonempty (Presentation f s i j p)

end GeoVolumeTwo.Betti.PrincipalModels
