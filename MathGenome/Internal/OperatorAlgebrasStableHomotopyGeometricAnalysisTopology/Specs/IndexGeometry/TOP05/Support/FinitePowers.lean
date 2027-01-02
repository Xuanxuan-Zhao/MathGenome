import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Orientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_2

noncomputable section
namespace IndexGeometry.TOP05.FinitePowersSpec
open JointGeometry.Spectra.Specs JointTopology.Bundles Projective
open Cohomology OrientationSpec IncidenceSpec Multiplicative SpaceBridge Couples
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {r : ℕ}
abbrev Exp (r : ℕ) := Fin r → ℕ
abbrev Box (n : Exp r) := (i : Fin r) → Fin (n i + 1)
def powers {n : Exp r} (a : Box n) : Exp r := fun i => a i
def weight (a : Exp r) : ℤ := 2 * ∑ i, (a i : ℤ)
def variableExp (i : Fin r) : Exp r := Pi.single i 1

structure Stage (n : Exp r) where
  X : FinCW.{0}
  chart : X.X ≃ₜ ((i : Fin r) → Lines ℂ (n i))
  G : Geometry X

abbrev obj {n : Exp r} (Y : Stage n) := AHSS.whole Y.G
variable {M : ProjectiveModel} {E : Theory.{0}}
abbrev Term (M : ProjectiveModel) (E : Theory.{0}) {n : Exp r} (Y : Stage n) :=
  ∀ (a : Exp r) (q t : ℤ), q = t + weight a → E.H t (pointCW M) →+ E.H q (obj Y)

abbrev Coeff (M : ProjectiveModel) (E : Theory.{0}) (n : Exp r) (q : ℤ) :=
  (a : Box n) → E.H (q - weight (powers a)) (pointCW M)

variable {n : Exp r} {Y : Stage n}
def evaluate (T : Term M E Y) (q : ℤ) (c : Coeff M E n q) : E.H q (obj Y) :=
  ∑ a : Box n, T (powers a) q _ (sub_add_cancel _ _).symm (c a)

def CommutativeProducts (R : RingData E M.zeroCW) : Prop :=
  ∀ (W : CW.{0}) (f : Test W W W), (∀ z, f z = smashPoint _ _ z z) →
    ∀ (s t : ℤ) (x : E.H s W) (y : E.H t W),
      R.prod f rfl x y = PageProducts.sign (s*t) (R.prod f (add_comm s t) y x)

def Polynomial (R : RingData E M.zeroCW) (x : ComplexOrientation M E R.one)
    (T : Term M E Y) : Prop :=
  (∀ q (c : E.H q (pointCW M)), T 0 q q (by simp [weight]) c =
    E.pull q (X := obj Y) (Y := pointCW M)
      (TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of (PUnit : Type))
        (ContinuousMap.const _ PUnit.unit)) c) ∧
  (∀ i : Fin r, ∃ f : BasedMap (obj Y).val (infiniteCW M).val,
    (∀ z : Y.X.X, f (.inl z) = ComplexProjectiveSpec.stage (n i) (Y.chart z i)) ∧
    T (variableExp i) 2 0 (by simp [weight, variableExp, Pi.single_apply]) R.one =
      E.pull 2 (X := obj Y) (Y := infiniteCW M) f x.val) ∧
  (∀ a, ¬ a ≤ n → ∀ q t h, T a q t h = 0) ∧
  (∃ (f : Test (obj Y) (obj Y) (obj Y)) (b : Test (pointCW M) (pointCW M) (pointCW M)),
    (∀ z, f z = smashPoint _ _ z z) ∧ (∀ z, b z = smashPoint _ _ z z) ∧
    ∀ a d q t u v h k c e,
      R.prod f rfl (T a q t h c) (T d u v k e) =
        T (a+d) (q+u) (t+v) (by
          simp only [weight, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] at *
          omega) (R.prod b rfl c e)) ∧
  ∀ q, Function.Bijective (evaluate T q)

abbrev Layer (n : Exp r) (p : ℤ) := {a : Box n // weight (powers a) = p}

/-- Every homogeneous block lifts to the relative group and its leading
classes form a basis of the corresponding cellular column. -/
def Leading (T : Term M E Y) (A : CoPage (pointCW M) E Y.G) : Prop :=
  ∀ p q : ℤ, ∃ L : ((a : Layer n p) → E.H (q-p) (pointCW M)) →+ A.C.D p q,
    Function.Bijective ((j A.C p q).comp L) ∧
    ∀ c, forgetRel A p q (L c) =
      ∑ a : Layer n p, T (powers a.val) q (q-p) (by rw [a.property, sub_add_cancel]) (c a)

def Collapse (T : Term M E Y) : Prop :=
  ∃ A : CoPage (pointCW M) E Y.G, AHSS.CoSecond A ∧ AHSS.CoLimit A ∧
    Leading T A ∧ Nonempty (Sequence A.C) ∧
    ∀ (S : Sequence A.C) t p b q h, S.d t p b q h = 0

def Truncation {m : Exp r} {W : Stage m} (h : n ≤ m)
    (T : Term M E Y) (U : Term M E W) : Prop :=
  ∃ f : C(Y.X.X,W.X.X),
    (∀ z i, W.chart (f z) i = inclusion (h i) (Y.chart z i)) ∧
    ∀ a q t d c, E.pull q (X := obj Y) (Y := obj W)
      (TheoriesSpec.plusMap (A := TopCat.of Y.X.X) (X := TopCat.of W.X.X) f)
      (U a q t d c) = T a q t d c

def calculation : Prop :=
  ∀ (M : ProjectiveModel) (E : Theory.{0}) (R : RingData E M.zeroCW),
    CommutativeProducts (M := M) R → ∀ (_x : ComplexOrientation M E R.one)
    (r : ℕ), 1 ≤ r → r ≤ 3 →
    ∃ (Y : ∀ n : Exp r, Stage n) (T : ∀ n, Term M E (Y n)),
      (∀ n, Polynomial R _x (T n) ∧ Collapse (T n)) ∧
      ∀ n m (h : n ≤ m), Truncation h (T n) (T m)

end IndexGeometry.TOP05.FinitePowersSpec
