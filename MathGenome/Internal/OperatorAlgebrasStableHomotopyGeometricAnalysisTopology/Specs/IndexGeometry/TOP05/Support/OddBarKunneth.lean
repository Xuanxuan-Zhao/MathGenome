import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarEvaluation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
open CategoryTheory Opposite
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev T (D : Bar.Simp) (i : ℕ) : SSet.{0} :=
  (Functor.curry.obj (Bar.rows D)).obj (op ⦋i⦌)

abbrev insertMap (D : Bar.Simp) {i : ℕ} (r : Fin (i+1)) : T D i ⟶ T D (i+1) :=
  (Functor.curry.obj (Bar.rows D)).map (SimplexCategory.σ r).op

abbrev RealRow {D : Bar.Simp} (v : ∀ i, (T D i).obj (op ⦋0⦌)) (i : ℕ) :=
  (JointGeometry.EMSpaces.basedRealization (X := T D i) (v i)).toBasedSpace

def InsertionKernel {p j : ℕ} {X : ℕ → BasedSpace.{0}}
    (s : ∀ i, Fin (i+1) → BasedMap (X i) (X (i+1))) :
    ∀ i : ℕ, H (X i) (ZMod p) j → Prop :=
  fun i => Nat.casesOn (motive := fun k => H (X k) (ZMod p) j → Prop) i
    (fun _ => True) (fun k y => ∀ r, pullH (s k r) (ZMod p) j y = 0)

def Expected.basis : Prop :=
  ∀ {p n : ℕ}, Nat.Prime p → Odd p → 0 < n →
  ∀ (c : Cups p (space p n)) (A : Action p n) (x : Group p n n), IsCup c →
  (∀ d, BasisAt (monomialValue (d := d) c A x)) →
  ∀ (M : Bar.Model (ZMod p) n)
    (v : ∀ i, (T M.D i).obj (op ⦋0⦌))
    (q : ∀ i, Fin i → (T M.D i ⟶ Bar.underlying M.D))
    (π : ∀ i, Fin i → BasedMap (RealRow v i) (K (ZMod p) n))
    (s : ∀ i, Fin (i+1) → BasedMap (RealRow v i) (RealRow v (i+1))),
  (∀ i r z, π i r z = M.h (SSet.toTop.map (q i r) z)) →
  (∀ i r z, s i r z = SSet.toTop.map (insertMap M.D r) z) →
  (∀ i l, Function.Bijective (fun z : (T M.D i).obj l =>
    fun r => (show M.D.obj l from (q i r).app l z))) →
  (∀ i (r : Fin (i+1)) l z,
    (show M.D.obj l from (q (i+1) r).app l ((insertMap M.D r).app l z)) = 0) →
  (∀ i (r : Fin (i+1)) l z (a : Fin i),
    (q (i+1) (r.succAbove a)).app l ((insertMap M.D r).app l z) = (q i a).app l z) →
  ∀ b : ∀ i, Cups p (pt (RealRow v i)), (∀ i, IsCup (b i)) →
  ∀ j : ℕ, 0 < j → ∀ i : ℕ,
    Function.Injective (eval (j := j) c A x (b i) (π i)) ∧
    ∀ y : H (RealRow v i) (ZMod p) j, InsertionKernel s i y ↔
      ∃ w, eval c A x (b i) (π i) w = y

end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
