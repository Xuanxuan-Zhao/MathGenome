import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOnChow

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.FlatPullbackOfChowProducts

open _root_.SchemeFoundations.ChowCycleSpecs
open ChowIntersectionRing
open ChowFirstChernAction (cycleClass)
open ClassicalProjectiveMorphisms (ClassicallyProjective)

noncomputable section

/-- Flat pullback of cycles in codimension grading, using the dimension
shift of the source component over the target component. -/
def gradedCyclePull {X Y : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e) (j : ℤ) :
    Cycles Y ((ny : ℤ) - j) → Cycles X ((nx : ℤ) - j) := fun c =>
  cast (congrArg (Cycles X) (by omega)) (flatPull f ((ny : ℤ) - j) e he c)

/-- The graded homomorphisms on Chow groups must induce the actual
scheme-theoretic flat pullback on cycle classes. -/
def IsGradedFlatPull {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [Flat f] {nx ny e : ℕ} (hd : ny + e = nx)
    (he : PureRelativeDimension f e)
    (F : ∀ j : ℤ, GradedChow Y ny j →+ GradedChow X nx j) : Prop :=
  ∀ (j : ℤ) (c : Cycles Y ((ny : ℤ) - j)),
    F j (cycleClass _ c) = cycleClass _ (gradedCyclePull f hd he j c)

def pureRelativeDimensionType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q],
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ (f : X ⟶ Y) [Flat f], f ≫ q = p →
    ∀ nx ny : ℕ, topologicalKrullDim X = (nx : WithBot ℕ∞) →
      topologicalKrullDim Y = (ny : WithBot ℕ∞) →
      ∃ e : ℕ, ny + e = nx ∧ PureRelativeDimension f e

/-- On integral components the flat Chow pullback preserves the graded
multiplication and the fundamental class serving as the unit. -/
def gradedRingPullbackType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [Smooth p] [Smooth q],
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ (f : X ⟶ Y) [Flat f], f ≫ q = p →
    ∀ (nx ny : ℕ) (hx : topologicalKrullDim X = (nx : WithBot ℕ∞))
      (hy : topologicalKrullDim Y = (ny : WithBot ℕ∞)),
    ∀ [IsNoetherian X] [IsNoetherian Y]
      (RX : DirectSum.GCommRing (GradedChow X nx))
      (RY : DirectSum.GCommRing (GradedChow Y ny)),
    IsIntersectionRing nx hx RX → IsIntersectionRing ny hy RY →
    ∃ (e : ℕ) (hd : ny + e = nx) (he : PureRelativeDimension f e)
      (F : ∀ j, GradedChow Y ny j →+ GradedChow X nx j),
      IsGradedFlatPull f hd he F ∧
      (∀ (i j : ℤ) (a : GradedChow Y ny i) (b : GradedChow Y ny j),
        F (i + j) (RY.mul a b) = RX.mul (F i a) (F j b)) ∧
      F 0 RY.one = RX.one

/-- Every source component selects its target component. The resulting graded
map on the product of component groups preserves multiplication and the unit. -/
def componentwiseRingPullbackType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f], f ≫ q = p →
    letI (i : ι) := EX.noetherian i
    letI (a : κ) := EY.noetherian a
    letI (i : ι) := EX.integral i
    letI (a : κ) := EY.integral a
    ∀ (RX : ∀ i, DirectSum.GCommRing (ComponentChow EX i))
      (RY : ∀ a, DirectSum.GCommRing (ComponentChow EY a)),
      (∀ i, IsIntersectionRing (EX.dim i) (EX.dimension i) (RX i)) →
      (∀ a, IsIntersectionRing (EY.dim a) (EY.dimension a) (RY a)) →
      ∃ (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i))
        (hg : ∀ i, Flat (g i)) (e : ι → ℕ)
        (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
        (he : ∀ i, PureRelativeDimension (g i) (e i)),
        (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) ∧
        ∃ F : ∀ j : ℤ, (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j),
          (∀ (i : ι) (j : ℤ) (b : ∀ a, Cycles (EY.scheme a) ((EY.dim a : ℤ) - j)),
            letI := hg i
            F j (fun a => cycleClass _ (b a)) i =
              cycleClass _ (gradedCyclePull (g i) (hd i) (he i) j (b (t i)))) ∧
          (∀ (j l : ℤ) (a : ∀ s, ComponentChow EY s j) (b : ∀ s, ComponentChow EY s l)
            (i : ι), F (j + l) (fun s => (RY s).mul (a s) (b s)) i =
              (RX i).mul (F j a i) (F l b i)) ∧
          ∀ i, F 0 (fun a => (RY a).one) i = (RX i).one


open FlatPullbackOnChow (PreservesRelations quotientPull)

/-- The componentwise codimension map is the actual flat pullback on the
dimensional Chow quotients. Each source component uses its own shift. If the
whole map has pure relative dimension, the shifted maps are the coordinates of
the whole-map pullback. -/
def IsAmbientFlatPull {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {ι κ : Type u} (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] (t : ι → κ) (e : ι → ℕ)
    (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
    (F : ∀ j : ℤ, (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j)) : Prop :=
  letI (i : ι) := EX.noetherian i
  letI (a : κ) := EY.noetherian a
  letI (i : ι) := EX.isOpen i
  ∃ (DX : ∀ r : ℤ, Chow X r ≃+ (∀ i : ι, Chow (EX.scheme i) r))
    (DY : ∀ r : ℤ, Chow Y r ≃+ (∀ a : κ, Chow (EY.scheme a) r)),
    IsChowDecomposition EX DX ∧ IsChowDecomposition EY DY ∧
    ∃ (hc : ∀ i, PureRelativeDimension (EX.inclusion i ≫ f) (e i))
      (hr : ∀ i r, PreservesRelations (EX.inclusion i ≫ f) r (e i) (hc i)),
      (∀ (i : ι) (j : ℤ) (b : ∀ a, ComponentChow EY a j)
        (v : Chow Y ((EY.dim (t i) : ℤ) - j)),
        b (t i) = DY _ v (t i) →
        F j b i =
          cast (congrArg (Chow (EX.scheme i))
            (show (EY.dim (t i) : ℤ) - j + (e i : ℤ) = (EX.dim i : ℤ) - j by
              have := hd i
              omega))
            (quotientPull (EX.inclusion i ≫ f) _ (e i) (hc i) (hr i _) v)) ∧
      ∀ (d : ℕ) (hf : PureRelativeDimension f d)
        (hrel : ∀ r, PreservesRelations f r d hf),
        ∃ h : ∀ i, e i = d,
          ∀ (i : ι) (r : ℤ) (v : Chow Y r),
            cast (congrArg (Chow (EX.scheme i)) (congrArg (fun n : ℕ => r + (n : ℤ)) (h i)))
                (quotientPull (EX.inclusion i ≫ f) r (e i) (hc i) (hr i r) v) =
              DX (r + (d : ℤ)) (quotientPull f r d hf (hrel r) v) i

/-- Multiplication and the unit are preserved by the actual flat pullback,
with the Chow quotients graded in codimension on each component. -/
def ambientRingPullbackType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [Smooth p] [Smooth q],
    ClassicallyProjective p → ClassicallyProjective q →
    ∀ {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f], f ≫ q = p →
    letI (i : ι) := EX.noetherian i
    letI (a : κ) := EY.noetherian a
    letI (i : ι) := EX.integral i
    letI (a : κ) := EY.integral a
    ∀ (RX : ∀ i, DirectSum.GCommRing (ComponentChow EX i))
      (RY : ∀ a, DirectSum.GCommRing (ComponentChow EY a)),
      (∀ i, IsIntersectionRing (EX.dim i) (EX.dimension i) (RX i)) →
      (∀ a, IsIntersectionRing (EY.dim a) (EY.dimension a) (RY a)) →
      ∃ (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i))
        (hg : ∀ i, Flat (g i)) (e : ι → ℕ)
        (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
        (he : ∀ i, PureRelativeDimension (g i) (e i)),
        (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) ∧
        ∃ F : ∀ j : ℤ, (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j),
          (∀ (i : ι) (j : ℤ) (b : ∀ a, Cycles (EY.scheme a) ((EY.dim a : ℤ) - j)),
            letI := hg i
            F j (fun a => cycleClass _ (b a)) i =
              cycleClass _ (gradedCyclePull (g i) (hd i) (he i) j (b (t i)))) ∧
          (∀ (j l : ℤ) (a : ∀ s, ComponentChow EY s j) (b : ∀ s, ComponentChow EY s l)
            (i : ι), F (j + l) (fun s => (RY s).mul (a s) (b s)) i =
              (RX i).mul (F j a i) (F l b i)) ∧
          (∀ i, F 0 (fun a => (RY a).one) i = (RX i).one) ∧
          IsAmbientFlatPull EX EY f t e hd F


end
end Specs.SchemeFoundations.FlatPullbackOfChowProducts
