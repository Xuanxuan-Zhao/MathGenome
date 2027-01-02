import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StableReduction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalBundles

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP08.Difference
open Ordered Stable
set_option backward.isDefEq.respectTransparency false

variable {X V G : Base} {j : V ⟶ G} {s t : X ⟶ G}
abbrev LClasses (j : V ⟶ G) (s : X ⟶ G) := Quot (Connects (j := j) (s := s))

def identityLift (j : V ⟶ G) (a : X ⟶ V) : Lift j (a ≫ j) :=
  ⟨a, fst _ _ ≫ a ≫ j, by simp, by simp⟩

/-- The second interval moves the reference. The first is the comparison. -/
def Along (P : X ⊗ Δ[1] ⟶ G) (a : Lift j s) (b : Lift j t) : Prop :=
  a.vector = b.vector ∧ ∃ H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ G,
    ι₀ ≫ H = a.path ∧ ι₁ ≫ H = b.path ∧
    (ι₀ : X ⟶ _) ▷ Δ[1] ≫ H = fst _ _ ≫ a.vector ≫ j ∧
    (ι₁ : X ⟶ _) ▷ Δ[1] ≫ H = P

def Change : Prop :=
  ∀ {X V G : Base} (j : V ⟶ G) [KanComplex G] {s t : X ⟶ G}
    (P : X ⊗ Δ[1] ⟶ G), ι₀ ≫ P = s → ι₁ ≫ P = t →
    ∃ e : LClasses j s ≃ LClasses j t,
      (∀ a : Lift j s, ∃ b : Lift j t, Along P a b) ∧
      (∀ b : Lift j t, ∃ a : Lift j s, Along P a b) ∧
      ∀ a b, Along P (a : Lift j s) (b : Lift j t) → e (Quot.mk _ a) = Quot.mk _ b

def Reference : Prop :=
  ∀ {X V G : Base} {j : V ⟶ G} [KanComplex G] {s : X ⟶ G} (r : Lift j s),
    ∃ e : LClasses j (r.vector ≫ j) ≃ LClasses j s,
      e (Quot.mk _ (identityLift j r.vector)) = Quot.mk _ r ∧
      ∀ b : Lift j s, ∃ a : Lift j (r.vector ≫ j),
        Along r.path a b ∧ e (Quot.mk _ a) = Quot.mk _ b

/-- In ambient coordinates, v and u lie in the same copy of the normal
subspace. The middle coordinate w belongs to the complement. -/
def Rotation : Prop :=
  ∀ {Y E F T : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] [TopologicalSpace T] (N : Y → Submodule ℝ E)
    (v u : Y → E) (w : Y → F) (c : Y → E → F → T),
    Continuous v → Continuous u → Continuous w →
    (∀ y, v y ∈ N y) → (∀ y, u y ∈ N y) →
    Continuous (fun z : Y × E × F => c z.1 z.2.1 z.2.2) →
    ∃ a b : I → ℝ, Continuous a ∧ Continuous b ∧
      (∀ t, a t ^ 2 + b t ^ 2 = 1) ∧
      let h := fun z : I × Y =>
        (c z.2 (a z.1 • v z.2 - b z.1 • u z.2) (w z.2),
          b z.1 • v z.2 + a z.1 • u z.2)
      Continuous h ∧ (∀ y, h (0,y) = (c y (v y) (w y), u y)) ∧
      (∀ y, h (1,y) = (c y (-u y) (w y), v y)) ∧
      ∀ t y, a t • v y - b t • u y ∈ N y ∧ b t • v y + a t • u y ∈ N y ∧
        (a t • v y - b t • u y = 0 ∧ b t • v y + a t • u y = 0 ↔ v y = 0 ∧ u y = 0)

open JointTopology.Bundles.Grass
abbrev stageMap (U : RealTower) (n : ℕ) :=
  colimit.ι (reindex ⋙ vectorStages U) (ULift.up n)

def spaceAt {U : RealTower} {n : ℕ} (a : X ⟶ (vectorStages U).obj n) (x : |X|) :=
  ((Suspension.adj (X := PlaneSpace n) a x).down).space

/-- Stable Whitney sum on maps, using interlaced orthogonal coordinate blocks. -/
def SumClass {U : RealTower} (a b d : X ⟶ BO U) : Prop :=
  ∃ (m n : ℕ) (f : X ⟶ (vectorStages U).obj m) (g : X ⟶ (vectorStages U).obj n)
    (h : X ⟶ (vectorStages U).obj (m+n+3)),
    Nonempty (SSet.Homotopy a (f ≫ stageMap U m)) ∧
    Nonempty (SSet.Homotopy b (g ≫ stageMap U n)) ∧
    Nonempty (SSet.Homotopy d (h ≫ stageMap U _)) ∧
    ∀ x z, z ∈ spaceAt (U := U) h x ↔
      (fun i => z (2*i)) ∈ spaceAt (U := U) f x ∧
      (fun i => z (2*i+1)) ∈ spaceAt (U := U) g x

/-- A constant vector class defines the point over which we take the
homotopy fibre. Its maps are pairs with a specified nullhomotopy. -/
def Parametrization : Prop :=
  ∀ {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
    {U : RealTower} {k : vectorStages U ⟶ compactStages t},
    TOP05.GrassSpec.ordinaryTower.{0} ℝ U → TransitionData t E π →
    UnitSphere.Classifies π t U k →
    ∀ {X : Base} [X.Finite] {s : X ⟶ Stable.BG t} (r : Lift (induced k) s)
      (p : Δ[0] ⟶ BO U),
      let z := stdSimplex.isTerminalObj₀.from X ≫ p
      ∃ η : X ⟶ BO U, SumClass r.vector η z ∧
      ∃ e : LClasses (induced k) s ≃ LClasses (induced k) (z ≫ induced k),
        e (Quot.mk _ r) = Quot.mk _ (identityLift (induced k) z) ∧
        ∀ a : Lift (induced k) s, ∃ b : Lift (induced k) (z ≫ induced k),
          e (Quot.mk _ a) = Quot.mk _ b ∧
          SumClass a.vector η b.vector ∧ SumClass b.vector r.vector a.vector

end IndexGeometry.TOP08.Difference
