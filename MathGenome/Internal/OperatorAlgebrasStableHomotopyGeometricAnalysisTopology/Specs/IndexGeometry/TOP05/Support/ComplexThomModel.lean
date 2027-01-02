import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ComplexThomModelSpec
open OrthogonalSpec ConvolutionSpec ThomLevels ThomRingSpec
open IndexGeometry.TOP05.Sequential

abbrev U := SequentialSpectrum.{0}
abbrev L := localizeSpectrum.{0}

def laws (M : Sp.{0}) (q : Pairing M M M) (z : M.val.level 0) : Prop :=
  (∀ a x, q.pair a 0 x z = x) ∧
  (∀ a b (j : J (b+a) (a+b)),
    (∀ (u : V b) (v : V a), realizes j (joinV u v) (joinV v u)) →
    ∀ x y, M.val.act j (q.pair b a y x) = q.pair a b x y) ∧
  ∀ a b c (j : J (a+(b+c)) (a+b+c)),
    (∀ (u : V a) (v : V b) (w : V c),
      realizes j (joinV u (joinV v w)) (joinV (joinV u v) w)) →
    ∀ x y w, q.pair (a+b) c (q.pair a b x y) w =
      M.val.act j (q.pair a (b+c) x (q.pair b c y w))

def stageTest (E : U) (M : Sp.{0}) (e : L.obj (restrict M) ≅ L.obj E)
    (n : ℕ) (k : BasedMap (E.obj.stage n) (M.val.level n)) : Prop :=
  ∀ (P : U) (gen : BasedMap (E.obj.stage n) (P.obj.stage n)),
    (∀ (Z : U) (v : BasedMap (E.obj.stage n) (Z.obj.stage n)),
      ∃! g : P ⟶ Z, ∀ x, g.hom.level n (gen x) = v x) →
    ∀ (f : P ⟶ restrict M) (i : P ⟶ E),
      (∀ x, f.hom.level n (gen x) = k x) → (∀ x, i.hom.level n (gen x) = x) →
      L.map f ≫ e.hom = L.map i

def model {A : Utower} (R : ThomRingSpec.Ring A) (E : U)
    (h : ∀ r, E.obj.stage (2*r) = A.level r) : Prop :=
  ∃ (M : Sp.{0}) (q : Pairing M M M) (z : M.val.level 0)
    (e : L.obj (restrict M) ≅ L.obj E)
    (k : ∀ r, BasedMap (E.obj.stage (2*r)) (M.val.level (2*r))),
    laws M q z ∧ (∀ r, stageTest E M e (2*r) (k r)) ∧
    k 0 (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h 0).symm)
      (R.η 0 (OnePoint.some 0))) = z ∧
    ∀ r s, let X := smash (E.obj.stage (2*r)) (E.obj.stage (2*s))
      ∃ f g : BasedMap X (M.val.level (2*r+2*s)),
        f.hom.HomotopicRel g.hom {X.point} ∧
        ∀ x y, let p := pairClass (X := E.obj.stage (2*r)) (Y := E.obj.stage (2*s)) x y
          f p = q.pair _ _ (k r x) (k s y) ∧
          HEq (g p) (k (r+s) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h (r+s)).symm)
            (R.mul r s (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h r)) x)
              (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (h s)) y))))

def result : Prop :=
  ∃ (A : Utower) (R : ThomRingSpec.Ring A)
    (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (E : U), A.finiteReduction ∧ A.blocks ∧ comparison R ∧ swapHomotopy R ∧
    (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t, chart u⟩ x) ∧
    ∃ h : interleaves A.level d E, model R E (fun r => (h r).1)

end IndexGeometry.TOP05.ComplexThomModelSpec
