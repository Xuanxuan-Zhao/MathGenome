import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCartier
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiLength

noncomputable section
open AlgebraicGeometry CategoryTheory Set
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification SchemeFoundations.ChowCycleSpecs
namespace GeoVolumeTwo.Betti
namespace Comparison.Spread
variable {P : Scheme.{0}} {W : P.Opens}
def BranchLength (s : Γ(P,W)) (y u : P) (a : ℕ) : Prop :=
  ∃ (z : reducedClosure y) (_ : u = reducedClosureι y z) (hz : reducedClosureι y z ∈ W),
    let i := reducedClosureι y
    let B := (reducedClosure y).presheaf.stalk z
    Module.length B (B ⧸ Ideal.span {((reducedClosure y).presheaf.germ
      (i ⁻¹ᵁ W) z hz (i.app W s))}) = (a : ℕ∞)

/-- A common neighbourhood for all branches of an ordered intersection.
The lengths are now taken on the reduced geometric parents. -/
def GeometricCuts (x : P) (d : ℕ) (S : Set P) : List Γ(P,W) → P → ℤ → Prop
  | [], y,m => y = x ∧ m = 1
  | s::l,y,m => y ⤳ x ∧ pointDim y = ↑(d+(l.length+1)) ∧ y ∈ P.basicOpen s ∧
    ∃ (I : Type) (_ : Fintype I) (u : I → P) (a : I → ℕ) (c : I → ℤ),
      Function.Injective u ∧
      (∀ z ∈ S, (z ∈ closure {y} ∧ z ∉ P.basicOpen s) ↔ ∃ i, z ∈ closure {u i}) ∧
      (∀ i, y ⤳ u i ∧ u i ⤳ x ∧ pointDim (u i) = ↑(d+l.length) ∧
        BranchLength s y (u i) (a i)) ∧
      (∀ i, GeometricCuts x d S l (u i) (c i)) ∧ m = ∑ i,(a i : ℤ) * c i
end Comparison.Spread
namespace AffineCuts
open Fundamental Comparison.Spread

abbrev part (P : Variety) (D : P.left.Opens) (y : P.left) : Variety :=
  Over.mk ((reducedClosureι y ⁻¹ᵁ D).ι ≫ reducedClosureι y ≫ P.hom)

abbrev into (P : Variety) (D : P.left.Opens) (y : P.left) : part P D y ⟶ P :=
  Over.homMk ((reducedClosureι y ⁻¹ᵁ D).ι ≫ reducedClosureι y) (by simp [part])

def sectionOn {P : Variety} {D W : P.left.Opens} (h : D ≤ W) (y : P.left)
    (s : Γ(P.left,W)) : Γ((part P D y).left,⊤) :=
  (into P D y).left.appLE W ⊤ (fun z _ => h z.property) s

def tuple : Prop :=
  ∀ (P : Variety), good P → ∀ (D W : P.left.Opens) (h : D ≤ W), IsAffineOpen D →
  ∀ (x y : P.left) (d n : ℕ) (s : Fin n → Γ(P.left,W)) (m : ℤ),
    x ∈ D → pointDim x = ↑d → GeometricCuts x d D (List.ofFn s) y m →
    (∀ z ∈ D, (z ∈ closure {y} ∧ ∀ r ∈ List.ofFn s, z ∉ P.left.basicOpen r) ↔
      z ∈ closure {x}) →
    let Y := part P D y
    let Z := part P D x
    let τ : Points Y → E n := fun t i => value (X := Y) (sectionOn (P := P) h y (s i)) t
    let Q : Pair := ⟨TopCat.of (Points Y),{t | τ t ≠ 0}⟩
    IntegralDim Y (d+n) ∧ IntegralDim Z d ∧
    ∃ (j : Z ⟶ Y) (_ : IsClosedImmersion j.left) (F : Cap.Data) (hf : Cap.Good F)
      (M : Model Y F.rightPair) (N : Model Z (Cap.out F))
      (v : H F.rightPair (2*(d+n) : ℕ)) (w : H (Cap.out F) (2*d : ℕ))
      (k : Q ⟶ Cap.co F) (t : Q ⟶ Thom.origin n),
      j ≫ into P D y = into P D x ∧
      (∀ z, (N.incl z).val = M.incl (Analytification.push j z)) ∧
      (∀ z, M.incl z ∈ F.left ↔ τ z = 0) ∧
      (∀ z, k.map z = M.incl z) ∧ (∀ z, t.map z = τ z) ∧
      Positive M (d+n) v ∧ Positive N d w ∧
      ∀ a, Thom.powers a → ∀ (L : Mixed.{0}) (c : Cap.Operation), Cap.formula L c →
        ∃ b : HC (Cap.co F) (2*n), pull k _ b = pull t _ (a n) ∧
          HEq (c F hf (2*n) (2*(d+n) : ℕ) b v) ((m : ℚ) • w)
end AffineCuts
end GeoVolumeTwo.Betti
