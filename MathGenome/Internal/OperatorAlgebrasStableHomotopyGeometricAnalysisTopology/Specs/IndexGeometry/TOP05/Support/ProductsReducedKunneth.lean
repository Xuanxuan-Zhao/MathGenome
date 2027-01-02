import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsSmashComparison

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.RelativeCupProduct (HR relativePullback)
open P202Specs.AlexanderWhitney (Diagonal)
open Top03Specs.RelativeHomologyKunneth Top03Specs.RelativeCohomologyKunneth
open scoped TensorProduct
universe u w
namespace IndexGeometry.TOP05.ReducedSpec
open SmashSpec ProductSpec ScalarSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

abbrev CW (X : BasedSpace.{w}) := Nonempty (Spaces.basedCells X)
abbrev target (X Y : BasedSpace.{w}) := pt (Spaces.smashProduct X Y)
variable (k : Type u) [Field k]

structure Family where
  hom (X Y : BasedSpace.{w}) : CW X → CW Y → ∀ n : ℕ,
    TensorSum k (pt X) (pt Y) n ≃ₗ[k] H k (target X Y) n
  coh (X Y : BasedSpace.{w}) : CW X → CW Y → ∀ n : ℕ,
    CohomologySum k (pt X) (pt Y) n →ₗ[k] HR k (target X Y) n

def Laws (e : Comparison.{u,w} k) (E : Family.{u,w} k) : Prop :=
  ∀ (X Y : BasedSpace.{w}) (a : CW X) (b : CW Y),
    (FiniteFactor k (pt X) (pt Y) → ∀ n, Function.Bijective (E.coh X Y a b n)) ∧
    ∀ p q : ℕ,
      (∃ μ : HomologyOp (pt X) (pt Y) k k k p q,
        RepresentsShuffle (pt X) (pt Y) (times k) p q μ ∧
        ∀ x y, ∃ z : H k (kFat X Y) (p+q),
          hMap k (forgetK X Y) (p+q) z =
            (e.rel (fat X Y)).hom ((p+q : ℕ) : ℤ) (μ x y) ∧
          hMap k (collapse X Y) (p+q) z = E.hom X Y a b (p+q)
            (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
              ((e.rel (pt X)).hom p x ⊗ₜ[k] (e.rel (pt Y)).hom q y))) ∧
      (∃ μ : CrossOp (pt X) (pt Y) k k k p q,
        RepresentsCross (pt X) (pt Y) (times k) p q μ ∧
        ∀ x y, relativePullback k (collapse X Y) (p+q) (E.coh X Y a b (p+q)
          (DirectSum.lof k _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))
            ((e.rel (pt X)).coh p x ⊗ₜ[k] (e.rel (pt Y)).coh q y))) =
          relativePullback k (forgetK X Y) (p+q)
            ((e.rel (fat X Y)).coh ((p+q : ℕ) : ℤ) (μ x y)))

def NaturalFamily (E : Family.{u,w} k) : Prop :=
  ∀ {X Y X' Y' : BasedSpace.{w}} (f : BasedMap X X') (g : BasedMap Y Y')
    (a : CW X) (b : CW Y) (c : CW X') (d : CW Y'),
    ∃ (r : kFat X Y ⟶ kFat X' Y') (s : BasedMap (Spaces.smashProduct X Y)
        (Spaces.smashProduct X' Y')),
      r ≫ forgetK X' Y' = forgetK X Y ≫ fatMap f g ∧
      r ≫ collapse X' Y' = collapse X Y ≫ pointed s ∧
      ∀ n : ℕ,
        (∀ z, hMap k (pointed s) n (E.hom X Y a b n z) =
          E.hom X' Y' c d n (tensorSumMap k (pointed f) (pointed g) n z)) ∧
        ∀ z, relativePullback k (pointed s) n (E.coh X' Y' c d n z) =
          E.coh X Y a b n (pullbackSum k (pointed f) (pointed g) n z)

def reduced : Prop :=
  fieldHomology.{u,w} → ringLaws.{u,w} → ProductSpec.comparison.{u,w} →
  openComparison.{u,w} → shuffleClasses.{u,u,w,u} → crossClasses.{u,u,w,u} →
  crossClassNatural.{u,u,w,u} →
  ∀ (K : Type u) [Field K], ∃ (e : Comparison.{u,w} K) (E : Family.{u,w} K),
    Shuffles K e ∧ Crosses K e ∧ Laws K e E ∧ NaturalFamily K E

end IndexGeometry.TOP05.ReducedSpec
