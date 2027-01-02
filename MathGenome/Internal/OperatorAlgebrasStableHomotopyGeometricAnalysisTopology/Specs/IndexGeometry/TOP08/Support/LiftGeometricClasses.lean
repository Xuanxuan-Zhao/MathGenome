import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftTowerShift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftSphereModels

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.Difference.Geometry
open Ordered Stable Extension Whitney Comparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ} (D : Shift.Data π k) (v : X ⟶ Stage U m)

def Sample {y : X ⟶ Stage U n} (a : Pair U y) (l : Lift (D.f n) (y ≫ D.f n)) : Prop :=
  ∃ P : IsPullback (singularProj a.left)
      ((SphereSpec.ev (projection a.left) ≫ TopCat.toSSet.map
        (sphereMap (Suspension.adj (X := PlaneSpace n) a.source) a.left a.src)) ≫ D.i n)
      (a.source ≫ D.f n) (π n),
    ∃ d : Reduction (π n) (D.f n) (y ≫ D.f n), d.vector = a.source ∧
      HEq d.comparison (encode P ((SphereSpec.ev (projection a.right) ≫ TopCat.toSSet.map
        (sphereMap (Suspension.adj (X := PlaneSpace n) y) a.right a.dst)) ≫ D.i n)
        (realizeMap a.map)) ∧ Matches l d

def Concordance {y : X ⟶ Stage U n} (a b : Pair U y) : Prop :=
  Same a b ∨ ∃ c : Pair U (fst X Δ[1] ≫ y), Boundary c ι₀ a ∧ Boundary c ι₁ b

def Correspondence : Prop :=
  ∃ e : Classes U v ≃ Shift.Classes D v,
    (∀ q, IsIdentity q → e q = Shift.mk D v (le_refl m)
      (identityLift (D.f m) (Shift.refAt (U := U) v (le_refl m)))) ∧
    ∀ (n : ℕ) (h : m ≤ n),
      ∃ g : Quot (Concordance (U := U) (y := later U v h)) ≃
          LClasses (D.f n) (later U v h ≫ D.f n),
        ∀ a : Pair U (later U v h),
          (∃ l, Sample D a l) ∧
          (∀ l, Sample D a l → g (Quot.mk _ a) = Quot.mk _ l ∧
            e (Quot.mk _ ⟨n,h,a⟩) = Shift.mk D v h l) ∧
          (∃ b : Pair U (later U v (Nat.le.step h)), Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩) ∧
          ∀ b : Pair U (later U v (Nat.le.step h)), Suspends (v := v) ⟨n,h,a⟩ ⟨n+1,Nat.le.step h,b⟩ →
            ∀ l r s, Sample D a l → Shift.Step D v h l r → Sample D b s →
              (Quot.mk Connects r : LClasses _ _) = Quot.mk _ s

def ComparisonTheorem : Prop :=
  ∀ {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
    {U : RealTower} {k : vectorStages U ⟶ compactStages t},
    TOP05.GrassSpec.ordinaryTower.{0} ℝ U → TransitionData t E π →
    UnitSphere.Classifies π t U k →
    ∀ (D : Shift.Data π k) {X : Base} [X.Finite] {m : ℕ}
      (v : X ⟶ Stage U m), Correspondence D v

def Classification : Prop :=
  ∀ {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
    {U : RealTower} {k : vectorStages U ⟶ compactStages t},
    TOP05.GrassSpec.ordinaryTower.{0} ℝ U → TransitionData t E π →
    UnitSphere.Classifies π t U k →
    ∀ {X : Base} [X.Finite] {m : ℕ} (v : X ⟶ Stage U m),
    ∃ e : Classes U v ≃ LClasses (induced k) ((v ≫ stageMap U m) ≫ induced k),
      (∀ q, IsIdentity q → e q = Quot.mk _ (identityLift (induced k) (v ≫ stageMap U m))) ∧
      ∀ (a : Rep U v) (c : Lift (induced k) ((v ≫ stageMap U m) ≫ induced k)),
        e (Quot.mk _ a) = Quot.mk _ c → Nonempty (SSet.Homotopy a.vector c.vector)

end IndexGeometry.TOP08.Difference.Geometry
