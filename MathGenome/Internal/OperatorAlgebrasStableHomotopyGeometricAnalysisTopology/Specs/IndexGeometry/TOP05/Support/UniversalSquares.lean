import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CupSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerLift

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs JointGeometry.Cartan.Specs
open JointGeometry.Homology.Specs (HC cohomologyCross Pair)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CupProduct (NaturalCohomologyRing hPullback)
open P202Specs.RealProjectiveRing (cupPower)

namespace IndexGeometry.TOP05.UniversalSquaresSpec
open PowerLiftSpec SmashSpec
open SpaceBridge (smashPoint)
open RealProjectiveSpec (E RP projection Detects)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
abbrev C₂ := Multiplicative (ZMod 2)
abbrev τ : C₂ := Multiplicative.ofAdd 1
abbrev K := EMRepresentSpec.K k
abbrev Abs (X : TopCat.{0}) (n : ℕ) := HC k X n
abbrev Class (X : BasedSpace.{0}) (n : ℕ) := H (pt X) n

structure Double (X : BasedSpace.{0}) where
  [haus : T2Space E]
  [contract : ContractibleSpace E]
  [ea : MulAction C₂ E]
  [ec : ContinuousConstSMul C₂ E]
  [free : IsCancelSMul C₂ E]
  [wa : MulAction C₂ (sq X)]
  [wc : ContinuousConstSMul C₂ (sq X)]
  fixed : ∀ g : C₂, g • (sq X).point = (sq X).point
  sheets : ∀ t s : E, projection s = projection t ↔ s = t ∨ s = τ • t
  swap : ∀ x y, τ • smashPoint X X x y = smashPoint X X y x

variable {X : BasedSpace.{0}}
def Double.data (D : Double X) : Data.{0} :=
  { G := C₂, E := E, haus := D.haus, contract := D.contract, ea := D.ea,
    ec := D.ec, free := D.free, W := sq X, wa := D.wa, wc := D.wc, fixed := D.fixed }

def models : Prop := ∀ X : BasedSpace.{0}, ∃ D : Double X,
  Nonempty (Retraction X) → Regular D.data

def forget (P : Pair.{0}) (n : ℕ) : H P n ⟶ Abs P.space n :=
  HomologicalComplex.homologyMap (P202Specs.CohomologyPairs.relativeToAbsolute k k P) n

def Diagonal (D : Double X) {Y : BasedSpace.{0}} (f : BasedMap Y X)
    (δ : productSpace Y.space RP ⟶ (borel D.data).space) : Prop :=
  ∀ y t, δ (y,projection t) = π D.data (t,smashPoint X X (f y) (f y))

def diagonals : Prop := ∀ (X : BasedSpace.{0}) (D : Double X) (Y : BasedSpace.{0}),
  Nonempty (Spaces.basedCells Y) → ∀ f : BasedMap Y X, ∃! δ, Diagonal D f δ

abbrev Family := EMRepresentSpec.Family.{0}
abbrev Change := ScalarSpec.Comparison.{0,0} k
abbrev fundamental (ι : Family) (M : Change) (n : ℕ) : Class (K n) n :=
  (M.rel (pt (K n))).coh n (ι k n)

def Lifts (D : Double X) (n : ℕ) (a : Class X n)
    (b : H (borel D.data) (n+n)) : Prop :=
  ∀ e : E, ProductClass X X n n a a (pull (fiber D.data e) (n+n) b)

def lifts : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (D : Double (K n)) (a : Class (K n) n),
    Bottom D.data (n+n) ∧ Regular D.data ∧ ∃! b, Lifts D n a b

def polynomial (μ : NaturalCohomologyRing.{0,0} k) (u : Abs RP 1)
    (A : AbsoluteFamily.{0}) (Y : TopCat.{0}) (n : ℕ) (x : Abs Y n) :
    Abs (productSpace Y RP) (n+n) :=
  ∑ i : Fin (n+1), regrade (fun j => HC k (productSpace Y RP) j)
    (show (n+i.val)+(n-i.val) = n+n by omega)
    (cohomologyCross k Y RP (n+i.val) (n-i.val) (A Y n i.val x)
      (cupPower (μ.ring RP) u (n-i.val)))

/-- Coherent gives the generator equations for the free resolution with
differential 1+τ. Laws.absolute_represents evaluates these very diagonals
on normalized cochains. The comparison below takes place in actual
cohomology of the product, for every representative. -/
def Comparison (ι : Family) (M : Change) (A : AbsoluteFamily.{0})
    (μ : NaturalCohomologyRing.{0,0} k) (u : Abs RP 1) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (D : Double (K n)) b, Lifts D n (fundamental ι M n) b →
    ∀ Y : BasedSpace.{0}, Nonempty (Spaces.basedCells Y) →
    ∀ (f : BasedMap Y (K n)) δ, Diagonal D f δ →
    hPullback k δ (n+n) (forget _ (n+n) b) =
      polynomial μ u A Y.space n
        (forget (pt Y) n (pull (pointed f) n (fundamental ι M n)))

def comparison : Prop :=
  ∃ (ι : Family) (D : ∀ i, Operation.{0} i) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}) (M : Change)
    (μ : NaturalCohomologyRing.{0,0} k) (u : Abs RP 1),
    EMRepresentSpec.Normalized ι ∧ EMRepresentSpec.Represents ι ∧
    Coherent D ∧ IsAlexanderWhitney (D 0) ∧ Laws D A R U ∧
    External A ∧ Internal A ∧ Suspension U ∧ Connecting A R ∧
    CupSquaresSpec.Consistent A R U ∧ ScalarSpec.Cups k M ∧ ScalarSpec.Crosses k M ∧
    CupSquaresSpec.ConeComparison M U ∧ Detects projection u ∧
    (∀ j, Function.Bijective (fun r : k => r • cupPower (μ.ring RP) u j)) ∧
    Comparison ι M A μ u

open P202Specs.GoodPairQuotient (quotientPairMap)
abbrev D₂ (D : Double X) (e : E) := orbitSpace D.data e

def BasedLift (D : Double X) (e : E) (n : ℕ) (a : Class X n)
    (z : Class (D₂ D e) (n+n)) : Prop :=
  ∃ (b : H (borel D.data) (n+n)) (q : KB D.data ⟶ pt (D₂ D e)),
    Lifts D n a b ∧ q.map = (quotientPairMap (KB D.data)).map ∧
    pull q (n+n) z = pull (forgetB D.data) (n+n) b

def based : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (D : Double (K n)) (e : E) (a : Class (K n) n),
    ∃! z, BasedLift D e n a z

/-- The two lifted classes are multiplied using the same parameter. -/
def products : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m →
  ∀ (D : Double (K n)) (B : Double (K m)) (T : Double (smash (K n) (K m))) (e : E),
  ∃ F : BasedMap (D₂ T e) (smash (D₂ D e) (D₂ B e)),
    (∀ t x y x' y', F (tag T.data t (smashPoint _ _
      (smashPoint (K n) (K m) x y) (smashPoint (K n) (K m) x' y'))) =
      smashPoint _ _ (tag D.data t (smashPoint _ _ x x')) (tag B.data t (smashPoint _ _ y y'))) ∧
    ∀ (a : Class (K n) n) (b : Class (K m) m) z w,
    BasedLift D e n a z → BasedLift B e m b w →
    ∃ c v, ProductClass (K n) (K m) n m a b c ∧ ProductClass _ _ (n+n) (m+m) z w v ∧
      ∃ r, BasedLift T e (n+m) c r ∧ (∀ s, BasedLift T e (n+m) c s → s = r) ∧
        r = regrade (fun j => JointGeometry.Homology.Specs.HCR k (pt (D₂ T e)) j)
          (show (n+n)+(m+m) = (n+m)+(n+m) by omega)
          (pull (pointed F) _ v)

def FourAction (D : Data.{0}) (n : ℕ) (h : sq (sq (K n)) ≃ₜ D.W) : Prop :=
  h (sq (sq (K n))).point = D.W.point ∧
    ∀ g : D.G, ∃ σ : Equiv.Perm (Fin 4), ∀ x,
      g • h (four (K n) x) = h (four (K n) (x ∘ σ))

def FourLift (D : Data.{0}) (n : ℕ) (h : sq (sq (K n)) ≃ₜ D.W)
    (a : Class (K n) n) (z : H (borel D) ((n+n)+(n+n))) : Prop :=
  ∃ (f : BasedMap (sq (sq (K n))) D.W), ∃ c,
    (∀ x, f x = h x) ∧ ProductClass _ _ n n a a c ∧
    ∀ e, ProductClass _ _ (n+n) (n+n) c c
      (pull (pointed f) _ (pull (fiber D e) _ z))

/-- Includes passage from the symmetric group to the wreath subgroup.
The iterated orbit identification and symmetry are separate applications. -/
def fourRestriction : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (a : Class (K n) n) (D : Data.{0}) h, FourAction D n h →
    Bottom D ((n+n)+(n+n)) ∧ (∃! z, FourLift D n h a z) ∧
    ∀ (B : Data.{0}) j, FourAction B n j →
    ∀ (φ : D.G →* B.G) (l : C(D.E,B.E)) (f : BasedMap D.W B.W),
      (∀ g t, l (g • t) = φ g • l t) → (∀ g x, f (g • x) = φ g • f x) →
      (∀ x, f (h x) = j x) →
      ∃ F : borel D ⟶ borel B,
        (∀ t x, F.map (π D (t,x)) = π B (l t,f x)) ∧
        ∀ z, FourLift B n j a z → FourLift D n h a (pull F _ z)

end IndexGeometry.TOP05.UniversalSquaresSpec
