import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUAdams

noncomputable section
namespace IndexGeometry.TOP05.MULiftingSpec
open MUAdamsSpec TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication Couples
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MilnorGradedModelSpec (b)
def lifting : Prop :=
  ∀ (p : Nat.Primes) {P : Presentation.{0}} {E X : Ho.{0}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F X} {V : Data D} {U : Symbols V}
    {J : Degrees P} {m : Quiver.Hom (smash P X X) X}
    (W : Pair V U J m) (c : Chart p.val V),
    StrongConvergence V.lim → RingLaws p W c → PolynomialPage W c →
    (∃ e : ∀ (s : ℕ) (n : ℤ), V.piece s n ≃+ (V.pages.page 1 s n).G,
      (∀ s n (x : filtration V.lim (-n) s) a,
        Leading V s n x a ↔ e s n (V.cls s n x) = a) ∧
      ∀ s t n k x y, e (s+t) (n+k) (W.graded s t n k x y) =
        (W.pages 1).mul s t n k (s+t : ℕ) (n+k) (by omega) rfl (e s n x) (e t k y)) →
    (∀ (s t : ℕ) (n k : ℤ) (i : Cell p.val s n) (j : Cell p.val t k)
      (x : group V.lim.target (-n)) (y : group V.lim.target (-k)),
      Leading V s n x (c s n (b p.val i)) → Leading V t k y (c t k (b p.val j)) →
      ∃ z : Cell p.val (s+t) (n+k), z.val = i.val + j.val ∧
        Leading V (s+t) (n+k) (W.mul n k x y) (c _ _ (b p.val z))) →
    (∀ (s : ℕ) (n : ℤ) (i : Cell p.val s n) (x : group V.lim.target (-n)),
      Leading V s n x (c s n (b p.val i)) → ∀ r : ℕ,
      Leading V (s+r) n (p.val^r • x)
        (c (s+r) n (b p.val ⟨i.val,i.property.1,by have := i.property.2; omega⟩))) →
    Extensions p W c

end IndexGeometry.TOP05.MULiftingSpec
