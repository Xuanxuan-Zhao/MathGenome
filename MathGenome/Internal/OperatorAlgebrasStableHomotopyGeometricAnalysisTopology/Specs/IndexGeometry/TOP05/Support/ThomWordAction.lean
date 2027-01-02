import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomWordActionSpec
open OddPowerSpec UniversalHomologySpec ThomLevels SmashSpec ThomComoduleSpec
open MilnorConvolutionSpec ProductSpec EMRepresentSpec Cohomology JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped Classical in
def entry (p m : ℕ) : Fn p :=
  if h : ∃ j : ℕ, m = p^j then
    power p (delta p (MilnorSpec.tower p h.choose)) (if p = 2 then 2 else 1)
  else 0

/-- Coefficient of T^m in D^(k+1), using the Cartan product of word tests. -/
def coefficient (p : ℕ) : ℕ → ℕ → Fn p
  | 0, m => entry p m
  | k+1, m => ∑ t ∈ Finset.HasAntidiagonal.antidiagonal m,
      convolution p (coefficient p k t.1) (entry p t.2)

def run {p n : ℕ} {X : Pair.{0}} (a : Letters p X) (x : Coh p X n) :
    (w : List ℕ) → Coh p X (degree p n w)
  | [] => x
  | i :: w => regrade (by unfold degree; rw [weight]; omega) (a i _ (run a x w))

def natural {p : ℕ} (a : ∀ X : Pair.{0}, Letters p X) (L : ∀ n, Action p n) : Prop :=
  ∀ {Y : BasedSpace.{0}} {n : ℕ} (f : BasedMap Y (K (ZMod p) n)) (x : Group p n n),
    (∀ w, run (a (pt Y)) (pullH f (ZMod p) n x) w = pullH f (ZMod p) _ (act (L n) x w)) ∧
    ∀ j (v : StableWord p j),
      regrade (congrArg (n + ·) v.property.2) (run (a (pt Y)) (pullH f (ZMod p) n x) v.val) =
        pullH f (ZMod p) _ (stableValue (L n) x v)

abbrev dim (i : ℕ) := ThomHomologySpec.deg 1 i
abbrev Pairing (p : ℕ) (A : Utower) :=
  ∀ i, Coh p (pt (A.level 1)) (dim i) →ₗ[ℤ] BP p A 1 i →ₗ[ℤ] ZMod p

def computes {p : ℕ} {A : Utower} (b : ThomHomologySpec.Tables A)
    (u : Coh p (pt (A.level 1)) 2) (ev : Pairing p A)
    (a : Letters p (pt (A.level 1))) : Prop :=
  ∀ d : Cups p (pt (A.level 1)), IsCup d → ∀ k i (t : ThomHomologySpec.Mono 1 i) w, (p = 2 → 0 ∉ w) →
    (if e : degree p ((k+1)*2) w = dim i then
      ev i (regrade e (run a (iterateCup d u k) w)) (red p A 1 i (b 1 i (by decide) t))
    else 0) = coefficient p k (i+1) w

def matrix : Prop :=
  powerAction → linePairing → modThom →
  (∀ S : SteenrodSpec.Squares, natural (squareLetters S) (squares S)) ∧
  (∀ p : ℕ, p.Prime → ∀ (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p),
    Laws P → IsBeta B → natural (powerLetters h P B) (fun n => powers P B n h)) ∧
  modThom ∧
  ∀ (p : ℕ), p.Prime → ∀ (A : Utower) (R : ThomRingSpec.Ring A),
    A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
    ∀ (c : RankOneSpec.Coordinate A R) x (b : ThomHomologySpec.Tables A),
    ThomHomologySpec.generators A R c x b → reducedTables p A R c b →
    ∃ (u : Coh p (pt (A.level 1)) 2) (ev : Pairing p A),
      (∀ i v z, ev i v (red p A 1 i z) = lineEval v z) ∧
      (∃ d : Cups p (pt (A.level 1)), IsCup d) ∧
      (∀ d : Cups p (pt (A.level 1)), IsCup d → ∀ i,
        let v := regrade (show (i+1)*2 = dim i by unfold dim ThomHomologySpec.deg; omega)
          (iterateCup d u i)
        (∀ t, ev i v (red p A 1 i (b 1 i (by decide) t)) = 1) ∧
        Function.Injective (ev i v)) ∧
      (∀ h : p = 2, ∀ S : SteenrodSpec.Squares,
        computes b u ev (h.symm ▸ squareLetters S (pt (A.level 1)))) ∧
      ∀ (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p), Laws P →
        computes b u ev (powerLetters h P B (pt (A.level 1)))
end IndexGeometry.TOP05.ThomWordActionSpec
