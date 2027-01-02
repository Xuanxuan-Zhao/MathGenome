import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftDifference

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.Difference.Shift
open Ordered Stable Extension
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

variable {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
  {U : RealTower} {k : vectorStages U ⟶ compactStages t}
  {X : Base} {m n : ℕ}

/-- All the witnesses of UnitSphere.Classifies, with a chosen triangle at each stage. -/
structure Data (π : ∀ n, E n ⟶ sphereStage n) (k : vectorStages U ⟶ compactStages t) where
  f : ∀ n, (vectorStages U).obj n ⟶ sphereStage n
  i : ∀ n, TopCat.toSSet.obj (UnitSphere.Total n) ⟶ E n
  H : ∀ n, IsPullback (UnitSphere.sing n) (i n) (f n) (π n)
  P : ∀ n, Track (nextMap (vectorStages U) n ≫ f (n+1)) (f n ≫ t n)
  K : ∀ n, Track (f n ≫ t n) (k.app n)
  square : ∀ n, UnitSphere.Square π t U f i H n (P n)
  orientation : ∀ n {Y : Base} (v : Y ⟶ (vectorStages U).obj n),
    RecordsOrientation (π (n+1)) ((K n).restrict v)
  L : ∀ n, ((vectorStages U).obj n ⊗ Δ[1]) ⊗ Δ[1] ⟶ sphereStage (n+1+1)
  bottom : ∀ n, ι₀ ≫ L n = (P n).map ≫ t (n+1)
  right : ∀ n, (ι₁ : (vectorStages U).obj n ⟶ _ ⊗ Δ[1]) ▷ Δ[1] ≫ L n =
    (K n).map ≫ t (n+1)
  diagonal : ∀ n, diag _ ≫ L n = nextMap (vectorStages U) n ▷ Δ[1] ≫ (K (n+1)).map

def Box {G : Base} (a b p q : X ⊗ Δ[1] ⟶ G) : Prop :=
  ∃ H : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ G, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
    (ι₀ : X ⟶ _) ▷ Δ[1] ≫ H = p ∧ (ι₁ : X ⟶ _) ▷ Δ[1] ≫ H = q

variable (D : Data π k) (v : X ⟶ (vectorStages U).obj m)
def refAt (h : m ≤ n) := v ≫ (vectorStages U).map (homOfLE h)
abbrev AtStage (h : m ≤ n) := Lift (D.f n) (refAt (U := U) v h ≫ D.f n)
structure Node where
  n : ℕ
  hm : m ≤ n
  val : LClasses (D.f n) (refAt (U := U) v hm ≫ D.f n)

def Step (h : m ≤ n) (a : AtStage D v h) (b : AtStage D v (Nat.le.step h)) : Prop :=
  b.vector = a.vector ≫ nextMap (vectorStages U) n ∧
  Box b.path (a.path ≫ t n) (a.vector ▷ Δ[1] ≫ (D.P n).map)
    (refAt (U := U) v h ▷ Δ[1] ≫ (D.P n).map)

inductive Rel : Node D v → Node D v → Prop where
  | step {n : ℕ} (h : m ≤ n) (a : AtStage D v h) (b : AtStage D v (Nat.le.step h)) :
      Step D v h a b → Rel ⟨n,h,Quot.mk _ a⟩ ⟨n+1,Nat.le.step h,Quot.mk _ b⟩

abbrev Classes := Quot (Rel D v)
def mk (h : m ≤ n) (a : AtStage D v h) : Classes D v :=
  Quot.mk _ ⟨n,h,Quot.mk _ a⟩

abbrev Strict (h : m ≤ n) := Lift (k.app n) (refAt (U := U) v h ≫ k.app n)
def Matches (h : m ≤ n) (a : AtStage D v h) (b : Strict (k := k) v h) : Prop :=
  b.vector = a.vector ∧ Box (a.path ≫ t n) b.path
    (a.vector ▷ Δ[1] ≫ (D.K n).map) (refAt (U := U) v h ▷ Δ[1] ≫ (D.K n).map)

def Classification : Prop :=
  ∃ e : Classes D v ≃ LClasses (induced k) ((v ≫ stageMap U m) ≫ induced k),
    ∀ (n : ℕ) (h : m ≤ n),
      e (mk D v h (identityLift (D.f n) (refAt (U := U) v h))) =
        Quot.mk _ (identityLift (induced k) (v ≫ stageMap U m)) ∧
      ∀ a : AtStage D v h,
        (∃ b, Matches D v h a b) ∧ (∃ b, Step D v h a b) ∧
        (∀ b, Matches D v h a b → ∃ c : Lift (induced k) ((v ≫ stageMap U m) ≫ induced k),
          c.vector = a.vector ≫ stageMap U n ∧
          c.path = b.path ≫ colimit.ι (reindex ⋙ compactStages t) (ULift.up n) ∧
          e (mk D v h a) = Quot.mk _ c) ∧
        ∀ c : Lift (induced k) ((v ≫ stageMap U m) ≫ induced k),
          e (mk D v h a) = Quot.mk _ c →
          Nonempty (SSet.Homotopy (a.vector ≫ stageMap U n) c.vector)

def Theorem : Prop :=
  ∀ {E : ℕ → Base} {π : ∀ n, E n ⟶ sphereStage n} {t : Transitions}
    {U : RealTower} {k : vectorStages U ⟶ compactStages t},
    TOP05.GrassSpec.ordinaryTower.{0} ℝ U → TransitionData t E π →
    UnitSphere.Classifies π t U k →
    Nonempty (Data π k) ∧ ∀ (D : Data π k) {X : Base} [X.Finite] {m : ℕ}
      (v : X ⟶ (vectorStages U).obj m), Classification D v
end IndexGeometry.TOP08.Difference.Shift
