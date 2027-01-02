import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddCobarBound
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology
noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}
open CategoryTheory KTheoryFoundations
open TopologyModelSpec (BisimplicialSet)
open SimplicialHomologySpec
open HomologicalComplex CategoryTheory.Limits
abbrev totalChains (X : BisimplicialSet.{0}) :=
  ((totalNormalized ℤ).obj (ModuleCat.of ℤ ℤ)).obj X

abbrev Cocycles (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (d : ℕ) (A : Type) [AddCommGroup A] :=
  {z : C.X d ⟶ ModuleCat.of ℤ A // C.d (d+1) d ≫ z = 0}

abbrev bic (X : BisimplicialSet.{0}) := (doubleNormalized ℤ (ModuleCat.of ℤ ℤ)).obj X

def Filtered (X : BisimplicialSet.{0}) (p d i : ℕ) :=
  {z : Cocycles (totalChains X) d (ZMod p) //
    ∀ r s (e : r+s=d), r < i → HomologicalComplex₂.ιTotal (bic X) (.down ℕ) r s d e ≫ z.val = 0}

open JointGeometry.Spectra.Specs SmashSpec
open P202Specs.RelativeSingularChains (Pair)
def PrimitiveOn {X : Pair.{0}} (f g j : X ⟶ space p n) (a : Group p n d) : Prop :=
  hPull j (ZMod p) d a = hPull f (ZMod p) d a + hPull g (ZMod p) d a

variable {X : Pair.{0}} in
def multiply (c : Cups p X) (a : ∀ w, Coh p X (degree p n w)) :
    (l : List Word) → Coh p X (total p n l)
  | [] => 0
  | [w] => regrade (by simp [total]) (a w)
  | w :: v :: l => c _ _ (a w) (multiply c a (v :: l))

namespace ComparisonSpec
def primitive_universal : Prop :=
  ∀ {p n : ℕ} {P : Powers.{0} p} {B : Beta.{0} p}
    (ι : Family.{0}) (hr : Represents ι)
    (hp : p ≠ 2) (hP : Laws P)
    (hB : IsBeta B)
    {X : BasedSpace.{0}} (hc : Nonempty (Spaces.basedCells X))
    (f g j : BasedMap X (K (ZMod p) n))
    (hj : ∀ x, j x =
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from f x) +
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from g x))
    (w : Word),
    PrimitiveOn (pointed f) (pointed g) (pointed j)
      (act (powers P B n hp) (ι (ZMod p) n) w)

def monomial_coproduct : Prop :=
  ∀ {p n d : ℕ} {P : Powers.{0} p} {B : Beta.{0} p}
    (ι : Family.{0}) (hr : Represents ι)
    (hp : p ≠ 2) (hP : Laws P) (hB : IsBeta B)
    {Y : BasedSpace.{0}} (hc : Nonempty (Spaces.basedCells Y))
    (f g j : BasedMap Y (K (ZMod p) n))
    (hj : ∀ x, j x =
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from f x) +
      (show LinearizeSpec.SumAt (ZMod p) (LinearizeSpec.S n).point from g x))
    {c : Cups p (space p n)} (hc₀ : IsCup c) {b : Cups p (pt Y)} (hb : IsCup b)
    (m : Monomial p n d),
    let a := ι (ZMod p) n
    let A := powers P B n hp
    pullH j (ZMod p) d (monomialValue c A a m) =
      regrade m.property.2.2.2 (multiply (n := n) b (fun w =>
        pullH f (ZMod p) _ (act A a w) + pullH g (ZMod p) _ (act A a w)) m.val)

def compare_column : Prop :=
  ∀ (ι : Family.{0}), Represents ι →
  ∀ p : ℕ, Nat.Prime p → (hp : Odd p) →
  ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
  ∀ n : ℕ, 0 < n →
    let A := fun m => powers P B m (by rintro rfl; obtain ⟨k,hk⟩ := hp; omega)
    UniversalHomologySpec.Free (A n) (ι (ZMod p) n) →
    ∀ M : Bar.Model (ZMod p) n,
    let X := Bar.rows M.D
    ∀ k : ℕ, 2*n+1 < k+1 → ∀ i : ℕ, i < k+2 →
    ∃ f : Filtered X p (k+1) i → Cobar.Cycles p n i (k+1-i),
      ∀ x y, Cobar.Boundary ((f x).val - (f y).val) →
        ∃ z : Filtered X p (k+1) (i+1), ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p),
          x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val

end ComparisonSpec
end IndexGeometry.TOP05.UniversalOddUpperBound
