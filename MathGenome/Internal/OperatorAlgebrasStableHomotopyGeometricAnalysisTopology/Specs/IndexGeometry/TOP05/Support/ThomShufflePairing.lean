import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomShufflePairingSpec
open JointGeometry.Spectra.Specs ThomLevels ThomHomologySpec ThomComoduleSpec
open EMRepresentSpec ProductSpec SmashSpec ModOperationsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def gradedEval {p n d : ℕ} {X : BasedSpace.{0}} (a : H X (ZMod p) d)
    (x : HZ X.space n) : ZMod p :=
  if h : d = n then lineEval (Y := X) (regrade h a) x else 0

def pairing : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (A : Utower) (R : ThomRingSpec.Ring A) (r : ℕ), 0 < r →
  let U := A.level r
  let V := A.level 1
  let W := A.level (r+1)
  Nonempty (Spaces.basedCells U) → Nonempty (Spaces.basedCells V) →
  (∀ n, Module.Free ℤ (HZ U.space n)) → (∀ n, Module.Free ℤ (HZ V.space n)) →
  ∀ f : BasedMap (smash U V) W,
  (∀ a b, f (SpaceBridge.smashPoint U V a b) = R.mul r 1 a b) →
  ∀ (k l : ℕ) (x : B A r k) (y : B A 1 l) (z : B A (r+1) (k+l)),
  Product A R r 1 k l x y z →
  ∃ L : ∀ d, H (smash U V) (ZMod p) d →+ ZMod p,
    (∀ d (v : H W (ZMod p) d), L d (pullH f (ZMod p) d v) = gradedEval v z) ∧
    ∀ i j (a : H U (ZMod p) i) (b : H V (ZMod p) j)
      (c : H (smash U V) (ZMod p) (i+j)),
      Exterior (LinearMap.mul ℤ (ZMod p)) a b c →
      L (i+j) c = gradedEval a x * gradedEval b y
end IndexGeometry.TOP05.ThomShufflePairingSpec
