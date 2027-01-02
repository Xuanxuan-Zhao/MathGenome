import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectedLift
import Mathlib.Order.DirectedInverseSystem

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.FiniteMaps
open Spaces

abbrev S (X : BasedSpace.{u}) (r : ℕ) := (suspensionSpectrum X).stage r
abbrev Stage (X Y : BasedSpace.{u}) (r : ℕ) := Classes (S X r) (S Y r)

def bounds : Prop :=
  ∃ step : ∀ (X Y : BasedSpace.{u}), Classes X Y → Classes (suspension X) (suspension Y),
    (∀ X Y f, step X Y (Quotient.mk _ f) = Quotient.mk _ (suspMap f)) ∧
    ∀ (X Y : BasedSpace.{u}), IsCGWH X → IsCGWH Y →
    ∀ C : basedCells X, finiteCells X C → ∀ d, hasDimension X C d →
    Nonempty (basedCells Y) →
    (∀ c : ℕ, connected c Y.space → ∀ r : ℕ,
      (d+r ≤ 2*(c+r)+1 → Function.Surjective (step (S X r) (S Y r))) ∧
      (d+r < 2*(c+r)+1 → Function.Bijective (step (S X r) (S Y r)))) ∧
    ∃ N : ℕ, ∀ r ≥ N, Function.Bijective (step (S X r) (S Y r))

/-- Cofinal tail starting at the double suspension. -/
abbrev Level (X Y : Objects.{u}) (r : ℕ) := Stage X.val Y.val (r+2)

structure Arrow (A B : Type u) where
  fn : A → B

instance {A B : Type u} : FunLike (Arrow A B) A B where
  coe := Arrow.fn
  coe_injective := by rintro ⟨f⟩ ⟨g⟩ h; exact congrArg Arrow.mk h

structure Tower (X Y : Objects.{u}) where
  up : ∀ i j : ℕ, i ≤ j → Arrow (Level X Y i) (Level X Y j)
  directed : DirectedSystem (Level X Y) (up · · ·)
  step : ∀ i f, up i (i+1) (Nat.le_succ i) (Quotient.mk _ f) = Quotient.mk _ (suspMap f)

attribute [instance] Tower.directed
abbrev Hom {X Y : Objects.{u}} (T : Tower X Y) := DirectLimit (Level X Y) T.up

def incl {X Y : Objects.{u}} (T : Tower X Y) (i : ℕ) (x : Level X Y i) : Hom T :=
  ⟦⟨i,x⟩⟧

def algebra : Prop :=
  ∃ T : ∀ X Y : Objects.{u}, Tower X Y,
  ∃ G : ∀ X Y, CommGroup (Hom (T X Y)),
  ∃ comp : ∀ {X Y Z}, Hom (T Y Z) → Hom (T X Y) → Hom (T X Z),
  ∃ unit : ∀ X, Hom (T X X),
    (∀ (X Y : Objects.{u}) (i : ℕ) (f g : Maps (S X.val (i+2)) (S Y.val (i+2))),
      ∃ h : Maps (S X.val (i+2)) (S Y.val (i+2)),
        (G X Y).mul (incl (T X Y) i ⟦f⟧) (incl (T X Y) i ⟦g⟧) = incl (T X Y) i ⟦h⟧ ∧
        ∀ (t : I) (z : S X.val (i+1)), h (suspMk _ t z) =
          if (t : ℝ) ≤ 1 / 2 then
            f (suspMk _ (Set.projIcc 0 1 zero_le_one (2 * t)) z)
          else g (suspMk _ (Set.projIcc 0 1 zero_le_one (2 * t - 1)) z)) ∧
    (∀ (X Y Z : Objects.{u}) (i : ℕ) (g : Maps (S Y.val (i+2)) (S Z.val (i+2)))
        (f : Maps (S X.val (i+2)) (S Y.val (i+2))),
      comp (incl (T Y Z) i ⟦g⟧) (incl (T X Y) i ⟦f⟧) = incl (T X Z) i ⟦g.comp f⟧) ∧
    (∀ X i, unit X = incl (T X X) i ⟦BasedMap.id _⟧) ∧
    (∀ X Y Z W (h : Hom (T Z W)) (g : Hom (T Y Z)) (f : Hom (T X Y)),
      comp (comp h g) f = comp h (comp g f)) ∧
    (∀ X Y (f : Hom (T X Y)), comp (unit Y) f = f ∧ comp f (unit X) = f) ∧
    ∀ X Y Z (g g' : Hom (T Y Z)) (f f' : Hom (T X Y)),
      comp ((G Y Z).mul g g') f = (G X Z).mul (comp g f) (comp g' f) ∧
      comp g ((G X Y).mul f f') = (G X Z).mul (comp g f) (comp g f')

end IndexGeometry.TOP05.FiniteMaps
