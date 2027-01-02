import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.LinearizeSpec
open OrthogonalSpec
universe u

variable (B : Type u) [AddCommGroup B]
abbrev SumAt {X : Type u} (x : X) := {y : X // y ≠ x} →₀ B

open Classical in
def symbol {X : Type u} (x y : X) : B →+ SumAt B x :=
  if h : y = x then 0 else Finsupp.singleAddHom ⟨y,h⟩

def push {X Y : Type u} (x : X) (y : Y) (f : X → Y) : SumAt B x →+ SumAt B y :=
  Finsupp.liftAddHom (fun z => symbol B y (f z.val))

abbrev Shape := Σ n : ℕ, Fin n → B
abbrev Words (X : Type u) := Σ s : Shape B, Fin s.1 → X

def evaluate {X : Type u} (x : X) (w : Words B X) : SumAt B x :=
  ∑ i, symbol B x (w.2 i) (w.1.2 i)

def linear (X : BasedSpace.{u}) : BasedSpace.{u} :=
  letI : TopologicalSpace (SumAt B X.point) :=
    TopologicalSpace.coinduced (evaluate B X.point)
      (TopologicalSpace.compactlyGenerated.{u} (Words B X))
  based (SumAt B X.point) 0

def HB : Diagram.{u} where
  level n := linear B (homSpace 0 n)
  act := fun {m n} j => push B (homSpace 0 m).point (homSpace 0 n).point
    (fun v => ULift.up (compose j v.down))

def spectrum : Prop := ∀ (B : Type u) [AddCommGroup B], IsSpectrum (HB B)

def levelZero : Prop := ∀ (B : Type u) [AddCommGroup B],
  DiscreteTopology ((HB B).level 0) ∧
  Function.Bijective (symbol B (homSpace 0 0).point (ULift.up (unit 0)))

abbrev pt := SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0)

def atSimplex (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :=
  TopCat.toSSetObjEquiv (SSet.toTop.obj X) n ((sSetTopAdj.unit.app X).app n x)

def realization (X : SSet.{u}) (p : pt ⟶ X) : BasedSpace.{u} :=
  based (SSet.toTop.obj X)
    (atSimplex X _ (SSet.yonedaEquiv p) (Classical.ofNonempty))

def star {X : SSet.{u}} (p : pt ⟶ X) (n : SimplexCategoryᵒᵖ) : X.obj n :=
  p.app n (Classical.ofNonempty)

open OrdinarySpec (normChains cov red coneSeq)
abbrev reducedNorm {X : SSet.{u}} (p : pt ⟶ X) :=
  (cov B).obj (Limits.cokernel (normChains.map p))

def PiComparison (Y : BasedSpace.{u}) (i : ℕ) (G : Type u) [AddCommGroup G]
    (e : Spaces.pi i Y ≃ G) : Prop :=
  ∀ (k : Fin i) (a b : CubicalLoop i Y),
    e ⟦GenLoop.transAt k a b⟧ = e ⟦a⟧ + e ⟦b⟧

def AdditiveOnLoops (X : BasedSpace.{u}) (i : ℕ) (G : Type u) [AddCommGroup G]
    (e : Spaces.pi i (linear B X) ≃ G) : Prop :=
  ∀ (a b c : CubicalLoop i (linear B X)),
    (∀ t, c t = (show SumAt B X.point from a t) + (show SumAt B X.point from b t)) →
    e ⟦c⟧ = e ⟦a⟧ + e ⟦b⟧

def simplicial : Prop := ∀ (B : Type u) [AddCommGroup B],
  ∀ (X : SSet.{u}) (p : pt ⟶ X),
  let Y := realization X p
  (∃ (L : SSet.{u}) (d : ∀ n, L.obj n ≃ SumAt B (star p n))
      (h : SSet.toTop.obj L ≃ₜ linear B Y),
    (∀ {m n} (f : m ⟶ n) (a : L.obj m),
      d n (L.map f a) = push B _ _ (X.map f) (d m a)) ∧
    ∀ n (a : L.obj n) t, h (atSimplex L n a t) =
      push B (star p n) Y.point (fun x => atSimplex X n x t) (d n a)) ∧
  ∀ i : ℕ, ∃ e : Spaces.pi i (linear B Y) ≃ ((reducedNorm B p).homology i : ModuleCat ℤ),
    PiComparison _ _ _ e ∧ AdditiveOnLoops B Y i _ e

abbrev S (n : ℕ) := homSpace.{u} 0 n

def levels : Prop := ∀ (B : Type u) [AddCommGroup B],
  ∀ h : IsSpectrum (HB B),
  let E := (restrict ⟨HB B,h⟩).obj
  (∀ n i : ℕ, i ≠ n → Subsingleton (Spaces.pi i (E.stage n))) ∧
  ∃ e : ∀ n, Spaces.pi n (E.stage n) ≃ B,
    (∀ n, PiComparison _ _ _ (e n)) ∧
    (∀ a : CubicalLoop 0 (E.stage 0), a default =
      symbol B (S 0).point (ULift.up (unit 0)) (e 0 ⟦a⟧)) ∧
    ∀ n (a : CubicalLoop n (E.stage n)),
      e (n+1) ⟦mapLoop (E.structureMap n) (suspendLoop a)⟧ = e n ⟦a⟧

def stable : Prop := ∀ (B : Type u) [AddCommGroup B],
  ∀ h : IsSpectrum (HB B),
    let E := restrict ⟨HB B,h⟩
    Sequential.isOmegaSpectrum E ∧
    Nonempty (Sequential.stableGroup E 0 ≃+ B) ∧
    ∀ j : ℤ, j ≠ 0 → Subsingleton (Sequential.stableGroup E j)

open P202Specs.ChainLES HomologicalComplex
abbrev H (n : ℕ) := ((cov B).obj (red (S.{u} n))).homology (n : ℤ)

/-- Compare assembly with inverse cone boundary followed by the oriented
identification Σ Sⁿ → Sⁿ⁺¹. -/
def assembly : Prop := ∀ (B : Type u) [AddCommGroup B],
  ∀ h : IsSpectrum (HB B),
  let E := (restrict ⟨HB B,h⟩).obj
  ∃ e : ∀ n, Spaces.pi n (E.stage n) ≃ H B n,
    (∀ n, PiComparison _ _ _ (e n) ∧ AdditiveOnLoops B (S n) n _ (e n)) ∧
    ∀ n : ℕ,
      let X := S.{u} n
      let C := coneSeq (BasedMap.id X)
      ∃ (p : BasedMap (mappingCone (BasedMap.id X)) (suspension X))
        (q : C.X₃ ⟶ red (suspension X))
        (s : BasedMap (suspension X) (S (n+1)))
        (k : DegreewiseShortExact (C.map (cov B))),
        CofiberSpec.Boundary (BasedMap.id X) p ∧ C.g ≫ q = OrdinarySpec.push p ∧
        (∀ t (x : ULift.{u} (J 0 n)), s (suspMk X t x) =
          ULift.up (compose (circle n t) x.down)) ∧
        let δ := connecting k ((n : ℤ)+1) n (by simp)
        IsIso δ ∧ ∀ (a : CubicalLoop n (E.stage n)) (z : ((cov B).obj C.X₃).homology (n.succ : ℤ)),
          (connecting k (n.succ : ℤ) n (by simp)) z = e n ⟦a⟧ →
          homologyMap ((cov B).map (q ≫ OrdinarySpec.push s)) (n.succ : ℤ) z =
            e (n+1) ⟦mapLoop (E.structureMap n) (suspendLoop a)⟧

def linearType := BundleSpec.signature (@linear.{u})
def HBType := BundleSpec.signature (@HB.{u})
end IndexGeometry.TOP05.LinearizeSpec
