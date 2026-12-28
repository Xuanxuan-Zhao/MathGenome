import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeAlgebra
import Mathlib.AlgebraicTopology.SingularSet

noncomputable section
open CategoryTheory Opposite
namespace JointTopology.Homotopy.PL
universe u v

abbrev Vert (m : SimplexCategory) := Fin (m.len+1)

/-- Quotient presentation by the universal property in rational CDGAs.
The odd variables are the differentials of the barycentric coordinates. -/
structure SimplexForms (m : SimplexCategory) where
  A : CDGA.{0}
  t : Vert m → A
  deg : ∀ i, t i ∈ A.grade 0
  total : ∑ i, t i = 1
  dtotal : ∑ i, A.d (t i) = 0
  universal : ∀ (B : CDGA.{0}) (x : Vert m → B), (∀ i, x i ∈ B.grade 0) →
    ∑ i, x i = 1 → ∃! F : CDGA.Hom A B, ∀ i, F.toAlgHom (t i) = x i

structure SimplexSystem where
  form : ∀ m, SimplexForms m
  pull : ∀ {m n : SimplexCategory}, (m ⟶ n) → CDGA.Hom (form n).A (form m).A
  coord : ∀ {m n} (f : m ⟶ n) (i : Vert n),
    (pull f).toAlgHom ((form n).t i) =
      ∑ j : Vert m, if f.toOrderHom j = i then (form m).t j else 0
  identity : ∀ m a, (pull (𝟙 m)).toAlgHom a = a
  composition : ∀ {m n p} (f : m ⟶ n) (g : n ⟶ p) a,
    (pull (f ≫ g)).toAlgHom a = (pull f).toAlgHom ((pull g).toAlgHom a)

abbrev Family (S : SimplexSystem) (K : SSet.{u}) :=
  ∀ m, K.obj (op m) → (S.form m).A

def Compatible (S : SimplexSystem) (K : SSet.{u}) (a : Family S K) : Prop :=
  ∀ {m n : SimplexCategory} (f : m ⟶ n) (x : K.obj (op n)),
    (S.pull f).toAlgHom (a n x) = a m (K.map f.op x)

structure Assignments (S : SimplexSystem) (K : SSet.{u}) where
  A : CDGA.{u}
  ev : ∀ m, K.obj (op m) → CDGA.Hom A (S.form m).A
  compatible : ∀ a, Compatible S K (fun m x => (ev m x).toAlgHom a)
  separate : ∀ a b, (∀ m x, (ev m x).toAlgHom a = (ev m x).toAlgHom b) → a = b
  realize : ∀ i (a : Family S K), Compatible S K a →
    (∀ m x, a m x ∈ (S.form m).A.grade i) →
    ∃ b ∈ A.grade i, ∀ m x, (ev m x).toAlgHom b = a m x

structure PolynomialForms (S : SimplexSystem) where
  obj : ∀ K : SSet.{u}, Assignments S K
  pull : ∀ {K L : SSet.{u}}, (K ⟶ L) → CDGA.Hom (obj L).A (obj K).A
  eval_pull : ∀ {K L} (f : K ⟶ L) a m x,
    ((obj K).ev m x).toAlgHom ((pull f).toAlgHom a) =
    ((obj L).ev m (f.app (op m) x)).toAlgHom a
  identity : ∀ K a, (pull (𝟙 K)).toAlgHom a = a
  composition : ∀ {K L M} (f : K ⟶ L) (g : L ⟶ M) a,
    (pull (f ≫ g)).toAlgHom a = (pull f).toAlgHom ((pull g).toAlgHom a)

def construction : Prop := Nonempty SimplexSystem ∧
  ∀ S : SimplexSystem, Nonempty (PolynomialForms.{u} S)

variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
abbrev space (X : TopCat.{u}) := (P.obj (TopCat.toSSet.obj X)).A
abbrev spacePull {X Y : TopCat.{u}} (f : X ⟶ Y) : CDGA.Hom (space P Y) (space P X) :=
  P.pull (TopCat.toSSet.map f)
def spaceLaws : Prop := ∀ {T : SimplexSystem} (Q : PolynomialForms.{u} T),
  (∀ X a, (spacePull Q (𝟙 X)).toAlgHom a = a) ∧
  ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) a,
    (spacePull Q (f ≫ g)).toAlgHom a =
      (spacePull Q f).toAlgHom ((spacePull Q g).toAlgHom a)

structure Minimal (A : CDGA.{u}) where
  V : ℕ → Type u
  [group : ∀ i, AddCommGroup (V i)]
  [modQ : ∀ i, Module ℚ (V i)]
  low : ∀ i, i < 2 → Subsingleton (V i)
  e : Lambda V ≃ₐ[ℚ] A
  graded : ∀ i a, e a ∈ A.grade i ↔ a ∈ lambdaGrade V i
  decomposable : ∀ n x, A.d (e (generator V n x)) ∈ Submodule.span ℚ
    {z | ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i+j = n+1 ∧
      ∃ a ∈ A.grade i, ∃ b ∈ A.grade j, z = a*b}

attribute [instance] Minimal.group Minimal.modQ

def lower : Prop := ∀ {A : CDGA.{u}} (M : Minimal A) n x,
  A.d (M.e (generator M.V n x)) ∈ Algebra.adjoin ℚ
    {a : A | ∃ i < n, ∃ y, a = M.e (generator M.V i y)}

structure Model (A : CDGA.{v}) where
  source : CDGA.{u}
  minimal : Minimal source
  map : CDGA.Hom source A
  quasi : map.IsQuasiIso

def MinimalType := CDGA.{u} → Type (u+1)
def ModelType := CDGA.{v} → Type (max (u+1) v)
def MinimalValue : MinimalType.{u} := Minimal.{u}
def ModelValue : ModelType.{u,v} := Model.{u,v}
end JointTopology.Homotopy.PL
