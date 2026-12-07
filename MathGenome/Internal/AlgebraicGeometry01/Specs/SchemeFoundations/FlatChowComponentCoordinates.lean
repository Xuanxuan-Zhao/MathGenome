import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatPullbackOfChowProducts

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.FlatChowComponentCoordinates

open _root_.SchemeFoundations.ChowCycleSpecs (PureRelativeDimension)
open ChowIntersectionRing (ComponentPresentation ComponentChow)
open FlatPullbackOfChowProducts (IsGradedFlatPull IsAmbientFlatPull)

/-- Flatness passes to every prescribed restriction between clopen components. -/
def componentFlatType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} {ι κ : Type u}
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ i, Flat (g i)

/-- The coordinatewise assembly of the prescribed graded lifts realizes
the flat Chow pullback of the ambient morphism. -/
def assembleFlatPullType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] [QuasiCompact q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] [IsProper f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)) (hg : ∀ i, Flat (g i))
    (e : ι → ℕ) (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
    (he : ∀ i, PureRelativeDimension (g i) (e i)),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ (F : ∀ (i : ι) (j : ℤ), ComponentChow EY (t i) j →+ ComponentChow EX i j),
      (∀ i, letI := hg i
            letI := EX.noetherian i
            letI := EY.noetherian (t i)
            IsGradedFlatPull (g i) (hd i) (he i) (F i)) →
      IsAmbientFlatPull EX EY f t e hd (fun j =>
        AddMonoidHom.pi fun i => (F i j).comp
          (Pi.evalAddMonoidHom (fun a => ComponentChow EY a j) (t i)))

/-- The ambient flat pullback has the prescribed component coordinates
for any choice of factorization and Chow splittings witnessing it. -/
def ambientFlatPull_applyType : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)} [LocallyOfFiniteType q] [QuasiCompact q]
    {ι κ : Type u} [Finite ι] [Finite κ]
    (EX : ComponentPresentation p ι) (EY : ComponentPresentation q κ)
    (f : X ⟶ Y) [Flat f] [IsProper f]
    (t : ι → κ) (g : ∀ i, EX.scheme i ⟶ EY.scheme (t i)) (hg : ∀ i, Flat (g i))
    (e : ι → ℕ) (hd : ∀ i, EY.dim (t i) + e i = EX.dim i)
    (he : ∀ i, PureRelativeDimension (g i) (e i)),
    (∀ i, g i ≫ EY.inclusion (t i) = EX.inclusion i ≫ f) →
    ∀ (F : ∀ (i : ι) (j : ℤ), ComponentChow EY (t i) j →+ ComponentChow EX i j),
      (∀ i, letI := hg i
            letI := EX.noetherian i
            letI := EY.noetherian (t i)
            IsGradedFlatPull (g i) (hd i) (he i) (F i)) →
    ∀ (t' : ι → κ) (g' : ∀ i, EX.scheme i ⟶ EY.scheme (t' i))
      (e' : ι → ℕ) (hd' : ∀ i, EY.dim (t' i) + e' i = EX.dim i)
      (G : ∀ j : ℤ, (∀ a, ComponentChow EY a j) →+ (∀ i, ComponentChow EX i j)),
      (∀ i, g' i ≫ EY.inclusion (t' i) = EX.inclusion i ≫ f) →
      IsAmbientFlatPull EX EY f t' e' hd' G →
      ∀ (j : ℤ) (b : ∀ a, ComponentChow EY a j) (i : ι),
        G j b i = F i j (b (t i))

end Specs.SchemeFoundations.FlatChowComponentCoordinates
