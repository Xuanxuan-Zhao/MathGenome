import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomWordAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomShufflePairing

noncomputable section
namespace IndexGeometry.TOP05.ThomBlockCartanSpec
open JointGeometry.Spectra.Specs ThomLevels ThomComoduleSpec ThomWordActionSpec
open OddPowerSpec UniversalHomologySpec SmashSpec ProductSpec EMRepresentSpec ModOperationsSpec
open MilnorConvolutionSpec P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {p : ℕ}

abbrev Inputs (p : ℕ) (A : Utower) (r l : ℕ) :=
  Coh p (pt (A.level r)) (ThomHomologySpec.deg r l)

abbrev td := ThomHomologySpec.deg

def Fits (p r k : ℕ) (u : Word) := ∃ b, degree p (td r b) u = td r k

def Paired (a : ∀ X : Pair.{0}, Letters p X) {A : Utower} {r k b : ℕ}
    (x : ThomHomologySpec.B A r k) (u : Word) (y : ThomHomologySpec.B A r b) : Prop :=
  ∀ (e : degree p (td r b) u = td r k) (v : Inputs p A r b),
    lineEval (regrade e (run (a (pt (A.level r))) v u)) x = lineEval v y

def Expansion (p : ℕ) (A : Utower) (r : ℕ) : Prop :=
  let U := A.level r
  let V := A.level 1
  ∀ Q : ∀ n, H (smash U V) (ZMod p) n → Prop,
    (∀ n, Q n 0) → (∀ n x y, Q n x → Q n y → Q n (x+y)) →
    (∀ i j (x : Inputs p A r i) (y : Inputs p A 1 j)
      (v : H (smash U V) (ZMod p) (td r i + td 1 j)),
      Exterior (LinearMap.mul ℤ (ZMod p)) x y v → Q _ v) →
    ∀ n v, Q n v

def CartanPairing (a : ∀ X : Pair.{0}, Letters p X) : Prop :=
  ∀ (A : Utower) (R : ThomRingSpec.Ring A) (c : RankOneSpec.Coordinate A R),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (t : ThomHomologySpec.Tables A), reducedTables p A R c t →
    ∀ r, 0 < r →
    let U := A.level r
    let V := A.level 1
    Nonempty (Spaces.basedCells U) → Nonempty (Spaces.basedCells V) →
    (∀ n, Module.Free ℤ (ThomHomologySpec.HZ U.space n)) →
    (∀ n, Module.Free ℤ (ThomHomologySpec.HZ V.space n)) →
    ∀ f : BasedMap (smash U V) (A.level (r+1)),
    (∀ a b, f (SpaceBridge.smashPoint U V a b) = R.mul r 1 a b) →
    Expansion p A r →
    ∀ k l (x : ThomHomologySpec.B A r k) (y : ThomHomologySpec.B A 1 l)
      (z : ThomHomologySpec.B A (r+1) (k+l)), ThomHomologySpec.Product A R r 1 k l x y z →
    ∀ j (w : Word), (p = 2 → 0 ∉ w) →
    ∀ h : degree p (td (r+1) j) w = td (r+1) (k+l),
    ∃ F : Word → Word → Inputs p A (r+1) j → ZMod p,
      (∀ v, lineEval (regrade h (run (a (pt (A.level (r+1)))) v w)) z =
        splitSum p w (fun u b => F u b v)) ∧
      ∀ u b, (p = 2 → 0 ∉ u) → (p = 2 → 0 ∉ b) →
        weight p u + weight p b = weight p w →
        ((¬ Fits p r k u ∨ ¬ Fits p 1 l b) → ∀ v, F u b v = 0) ∧
        ∀ i n (e : degree p (td r i) u = td r k) (g : degree p (td 1 n) b = td 1 l)
          (d : i+n = j) (X : ThomHomologySpec.B A r i) (Y : ThomHomologySpec.B A 1 n)
          (Z : ThomHomologySpec.B A (r+1) (i+n)),
          Paired a x u X → Paired a y b Y → ThomHomologySpec.Product A R r 1 i n X Y Z →
          ∀ v, F u b v = lineEval v (d ▸ Z)

def cartan : Prop :=
  (∀ S : SteenrodSpec.Squares, CartanPairing (squareLetters S)) ∧
  ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
    (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B → CartanPairing (powerLetters hp P B)
end IndexGeometry.TOP05.ThomBlockCartanSpec
