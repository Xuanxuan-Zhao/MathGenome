import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Pi

noncomputable section
namespace JointTopology.HLimitCone
universe u v

structure Cochains where
  V : ℤ → Type u
  [group : ∀ i, AddCommGroup (V i)]
  [space : ∀ i, Module ℚ (V i)]
  d : ∀ i, V i →ₗ[ℚ] V (i+1)
  dd : ∀ i x, d (i+1) (d i x) = 0

attribute [instance] Cochains.group Cochains.space

structure Map (A : Cochains.{u}) (B : Cochains.{v}) where
  f : ∀ i, A.V i →ₗ[ℚ] B.V i
  comm : ∀ i x, f (i+1) (A.d i x) = B.d i (f i x)

def Acyclic (A : Cochains) : Prop :=
  ∀ i (x : A.V (i+1)), A.d (i+1) x = 0 → ∃ a, A.d i a = x

/-- Zero kernel and surjectivity on cycles modulo boundaries. -/
def Quasi {A B : Cochains} (F : Map A B) : Prop :=
  (∀ i (x : A.V (i+1)), A.d (i+1) x = 0 →
    (∃ y, B.d i y = F.f (i+1) x) → ∃ a, A.d i a = x) ∧
  (∀ i (y : B.V (i+1)), B.d (i+1) y = 0 →
    ∃ x b, A.d (i+1) x = 0 ∧ F.f (i+1) x - B.d i b = y)

/-- The cone differential on (x,y) is (dx, fx - dy), a sign convention
isomorphic to the usual cone by alternating signs. -/
def ConeAcyclic {A B : Cochains} (F : Map A B) : Prop :=
  ∀ i (x : A.V (i+1+1)) (y : B.V (i+1)),
    A.d (i+1+1) x = 0 → F.f (i+1+1) x = B.d (i+1) y →
    ∃ a b, A.d (i+1) a = x ∧ F.f (i+1) a - B.d i b = y

structure Tower where
  C : ℕ → Cochains.{u}
  r : ∀ n, Map (C (n+1)) (C n)

def Tower.Onto (T : Tower) : Prop := ∀ n i, Function.Surjective ((T.r n).f i)

def Tower.kernel (T : Tower) (n : ℕ) : Cochains where
  V i := ↥(LinearMap.ker ((T.r n).f i))
  d i := {
    toFun := fun x => ⟨(T.C (n+1)).d i x.val, by
      rw [LinearMap.mem_ker, (T.r n).comm, LinearMap.mem_ker.mp x.property, map_zero]⟩
    map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
  dd i x := Subtype.ext ((T.C (n+1)).dd i x.val)

def Tower.sections (T : Tower) (i : ℤ) : Submodule ℚ (∀ n, (T.C n).V i) where
  carrier := {x | ∀ n, (T.r n).f i (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' := by
    intro x y hx hy n
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' := by
    intro c x hx n
    exact (map_smul _ _ _).trans (congrArg (c • ·) (hx n))

def Tower.limit (T : Tower) : Cochains where
  V i := ↥(T.sections i)
  d i := {
    toFun := fun x => ⟨fun n => (T.C n).d i (x.val n), fun n =>
      ((T.r n).comm i _).trans (congrArg _ (x.property n))⟩
    map_add' := fun x y => Subtype.ext (funext fun n => map_add _ (x.val n) (y.val n))
    map_smul' := fun c x => Subtype.ext (funext fun n => map_smul _ c (x.val n)) }
  dd i x := Subtype.ext (funext fun n => (T.C n).dd i (x.val n))

structure TowerMap (T : Tower.{u}) (U : Tower.{v}) where
  atLevel : ∀ n, Map (T.C n) (U.C n)
  square : ∀ n i x, (U.r n).f i ((atLevel (n+1)).f i x) =
    (atLevel n).f i ((T.r n).f i x)

variable {T U : Tower}

def TowerMap.onKernel (F : TowerMap T U) (n : ℕ) : Map (T.kernel n) (U.kernel n) where
  f i := {
    toFun := fun x => ⟨(F.atLevel (n+1)).f i x.val, by
      rw [LinearMap.mem_ker, F.square, LinearMap.mem_ker.mp x.property, map_zero]⟩
    map_add' := fun x y => Subtype.ext (map_add _ x.val y.val)
    map_smul' := fun c x => Subtype.ext (map_smul _ c x.val) }
  comm i x := Subtype.ext ((F.atLevel (n+1)).comm i x.val)

def TowerMap.onLimit (F : TowerMap T U) : Map T.limit U.limit where
  f i := {
    toFun := fun x => ⟨fun n => (F.atLevel n).f i (x.val n), fun n =>
      (F.square n i _).trans (congrArg _ (x.property n))⟩
    map_add' := fun x y => Subtype.ext (funext fun n => map_add _ (x.val n) (y.val n))
    map_smul' := fun c x => Subtype.ext (funext fun n => map_smul _ c (x.val n)) }
  comm i x := Subtype.ext (funext fun n => (F.atLevel n).comm i (x.val n))

def LimitStatement : Prop :=
  ∀ T : Tower.{u}, T.Onto → Acyclic (T.C 0) → (∀ n, Acyclic (T.kernel n)) → Acyclic T.limit

def ComparisonStatement : Prop :=
  ∀ (T : Tower.{u}) (U : Tower.{v}) (F : TowerMap T U), T.Onto → U.Onto →
    Quasi (F.atLevel 0) → (∀ n, Quasi (F.onKernel n)) →
    ConeAcyclic F.onLimit ∧ Quasi F.onLimit

end JointTopology.HLimitCone
