import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

universe u

namespace Specs.SchemeFoundations.ChowProjectionForFlatProperMaps

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open ChowIntersectionRing
open FlatPullbackOfChowProducts
open ClassicalProjectiveMorphisms (ClassicallyProjective)

noncomputable section

/-- Chow multiplication with the first input in dimension grading and the
second input in codimension grading. -/
def dimensionProduct {X : Scheme.{u}} [IsNoetherian X] {n : ℕ}
    (R : DirectSum.GCommRing (GradedChow X n)) {r j : ℤ}
    (a : Chow X r) (b : GradedChow X n j) : Chow X (r - j) :=
  cast (congrArg (Chow X) (show (n : ℤ) - ((n : ℤ) - r + j) = r - j by omega))
    (R.mul (i := (n : ℤ) - r) (j := j)
      (cast (congrArg (Chow X) (show r = (n : ℤ) - ((n : ℤ) - r) by omega)) a) b)

/-- The projection formula on integral components, for the actual pushforward
and flat pullback induced by the prescribed cycle maps. -/
def projectionFormulaType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q],
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ (f : X ⟶ Y) [Flat f] [IsProper f], f ≫ q = p →
    ∀ (nx ny : ℕ) (hx : topologicalKrullDim X = (nx : WithBot ℕ∞))
      (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞))
      (RX : DirectSum.GCommRing (GradedChow X nx))
      (RY : DirectSum.GCommRing (GradedChow Y ny)),
    IsIntersectionRing nx hx RX → IsIntersectionRing ny hy RY →
    ∀ (e : ℕ) (hd : ny + e = nx) (he : PureRelativeDimension f e)
      (F : ∀ j, GradedChow Y ny j →+ GradedChow X nx j)
      (P : ∀ r, Chow X r →+ Chow Y r),
    IsGradedFlatPull f hd he F → (∀ r, LiftsProperPush f r (P r)) →
    ∀ (r j : ℤ) (a : Chow X r) (b : GradedChow Y ny j),
      P (r - j) (dimensionProduct RX a (F j b)) = dimensionProduct RY (P r a) b

/-- Pushforward in dimension degree `r` is summed over the source components
mapping into each fixed target component. -/
def componentwiseProjectionFormulaType : Prop := by
  classical
  exact ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] [IsProper f], f ≫ q = p →
    letI (i : ι) := EX.noetherian i
    letI (v : κ) := EY.noetherian v
    letI (i : ι) := EX.integral i
    letI (v : κ) := EY.integral v
    letI : Fintype ι := Fintype.ofFinite ι
    ∀ (RX : ∀ i, DirectSum.GCommRing (ComponentChow EX i))
      (RY : ∀ v, DirectSum.GCommRing (ComponentChow EY v)),
    (∀ i, IsIntersectionRing (EX.dim i) (EX.dimension i) (RX i)) →
    (∀ v, IsIntersectionRing (EY.dim v) (EY.dimension v) (RY v)) →
    ∀ (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i))
      (hg : ∀ i, Flat (g i)) (hp : ∀ i, IsProper (g i)),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ (e : ι → ℕ) (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
      (he : ∀ i, PureRelativeDimension (g i) (e i))
      (F : ∀ i j, ComponentChow EY (t i) j →+ ComponentChow EX i j)
      (P : ∀ i r, Chow (EX.scheme i) r →+ Chow (EY.scheme (t i)) r),
    (∀ i, letI := hg i; IsGradedFlatPull (g i) (hd i) (he i) (F i)) →
    (∀ i r, letI := hp i; LiftsProperPush (g i) r (P i r)) →
    ∀ (r j : ℤ) (a : ∀ i, Chow (EX.scheme i) r) (b : ∀ v, ComponentChow EY v j)
      (v : κ),
      (∑ i, if h : t i = v then
        cast (congrArg (fun w => Chow (EY.scheme w) (r - j)) h)
          (P i (r - j) (dimensionProduct (RX i) (a i) (F i j (b (t i)))))
        else 0) =
      dimensionProduct (RY v)
        (∑ i, if h : t i = v then
          cast (congrArg (fun w => Chow (EY.scheme w) r) h) (P i r (a i))
          else 0)
        (b v)

end
end Specs.SchemeFoundations.ChowProjectionForFlatProperMaps
