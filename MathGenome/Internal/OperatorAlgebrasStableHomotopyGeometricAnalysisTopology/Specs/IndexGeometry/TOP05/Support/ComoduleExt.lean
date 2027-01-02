import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace IndexGeometry.TOP05.ComoduleSpec
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] (T : C ⥤ C)
  (η : 𝟭 C ⟶ T)

/-- Successive reduced coefficients in the spliced normalized resolution. -/
def reduced (M : C) : ℕ → C
  | 0 => M
  | n+1 => cokernel (η.app (reduced M n))

def term (M : C) (n : ℕ) := T.obj (reduced T η M n)

def differential (M : C) (n : ℕ) : term T η M n ⟶ term T η M (n+1) :=
  cokernel.π (η.app (reduced T η M n)) ≫ η.app (reduced T η M (n+1))

def boundaries (P M : C) (n : ℕ) : AddSubgroup (P ⟶ reduced T η M (n+1)) :=
  AddMonoidHom.range
    (show (P ⟶ term T η M n) →+ (P ⟶ reduced T η M (n+1)) from
      { toFun := fun f => f ≫ cokernel.π (η.app (reduced T η M n))
        map_zero' := zero_comp
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ })

/-- Cycles are expressed in the reduced object via the unit.
The comparison includes the assertion identifying these with the actual kernel. -/
def cohomology (P M : C) : ℕ → AddCommGrpCat.{v}
  | 0 => AddCommGrpCat.of (P ⟶ M)
  | n+1 => AddCommGrpCat.of ((P ⟶ reduced T η M (n+1)) ⧸ boundaries T η P M n)

def cycles (P M : C) : Prop :=
  ∀ n (f : P ⟶ term T η M n), f ≫ differential T η M n = 0 ↔
    ∃! g : P ⟶ reduced T η M n, g ≫ η.app (reduced T η M n) = f

/-- Comonadic formulation. C is the base category (graded modules),
G is Γ tensor over A. The test object in degree t is the shifted unit
A[t]. Allow arbitrary families whose underlying objects are projective. -/
def comparison : Prop :=
  ∀ (D : Type u) [Category.{v} D] [Abelian D] [EnoughInjectives D]
    (G : Comonad D) [(G : D ⥤ D).Additive]
    [PreservesFiniteLimits (G : D ⥤ D)] [PreservesFiniteColimits (G : D ⥤ D)],
    ∃ _ : Abelian G.Coalgebra,
      G.forget.Additive ∧ PreservesFiniteLimits G.forget ∧
      PreservesFiniteColimits G.forget ∧ PreservesFiniteLimits G.cofree ∧
      PreservesFiniteColimits G.cofree ∧
      ∃ _ : EnoughInjectives G.Coalgebra, ∃ _ : HasExt.{v} G.Coalgebra,
      ∀ (A : ℤ → G.Coalgebra) [∀ t, Projective (G.forget.obj (A t))] (t : ℤ),
        (∀ (N : D) (n : ℕ), Subsingleton (Ext.{v} (A t) (G.cofree.obj N) (n+1))) ∧
        ∀ M : G.Coalgebra,
          cycles _ G.adj.unit (A t) M ∧
          ∀ s, Nonempty (cohomology _ G.adj.unit (A t) M s ≃+ Ext.{v} (A t) M s)

/-- The ringoid presentation of graded modules. For graded A take objects
indexed by integers and Hom(i,j) = A_(j-i), with composition b*a for
a followed by b. The covariant representable at t is A with generator
in degree t. We allow any preadditive ringoid with these object indices. -/
abbrev GrMod (I : Type) [Category.{v} I] [Preadditive I] :=
  I ⥤+ AddCommGrpCat.{v}

def shifted {I : Type} [Category.{v} I] [Preadditive I] (i : I) : GrMod I :=
  AdditiveFunctor.of (preadditiveCoyoneda.obj (Opposite.op i))

/-- A flat graded coring is used through the additive exact comonad
Γ ⊗_A - with its coproduct and counit. No multiplication, antipode or
basis is required for the comparison. The lifts specify the coactions
on the shifted copies of A. -/
def gradedComparison : Prop :=
  ∀ (I : Type) [Category.{v} I] [Preadditive I] (degree : ℤ ≃ I),
  ∃ _ : Abelian (GrMod I), EnoughInjectives (GrMod I) ∧
    ∀ (G : Comonad (GrMod I)) [(G : GrMod I ⥤ GrMod I).Additive]
      [PreservesFiniteLimits (G : GrMod I ⥤ GrMod I)]
      [PreservesFiniteColimits (G : GrMod I ⥤ GrMod I)],
    ∃ _ : Abelian G.Coalgebra,
      G.forget.Additive ∧ PreservesFiniteLimits G.forget ∧
      PreservesFiniteColimits G.forget ∧ PreservesFiniteLimits G.cofree ∧
      PreservesFiniteColimits G.cofree ∧
      ∃ _ : EnoughInjectives G.Coalgebra, ∃ _ : HasExt.{v} G.Coalgebra,
      ∀ (A : ℤ → G.Coalgebra) (_ : ∀ t, G.forget.obj (A t) ≅ shifted (degree t)) (t : ℤ),
        (∀ (N : GrMod I) (n : ℕ), Subsingleton (Ext.{v} (A t) (G.cofree.obj N) (n+1))) ∧
        ∀ M : G.Coalgebra,
          cycles _ G.adj.unit (A t) M ∧
          ∀ s, Nonempty (cohomology _ G.adj.unit (A t) M s ≃+ Ext.{v} (A t) M s) ∧
            Nonempty (((A t) ⟶ term _ G.adj.unit M s) ≃+
              (G.forget.obj (reduced _ G.adj.unit M s)).obj.obj (degree t))

section
variable {D : Type u} [Category.{v} D] [Abelian D] (G : Comonad D)
  (P M : G.Coalgebra)

def words : ℕ → D
  | 0 => M.A
  | n+1 => G.obj (words n)

/-- Alternating sum starting with the first coproduct and ending with the
coefficient coaction. -/
def tail : (n : ℕ) → words G M n ⟶ G.obj (words G M n)
  | 0 => M.a
  | n+1 => (show G.obj (words G M n) ⟶ G.obj (G.obj (words G M n)) from G.δ.app _) - G.map (tail n)

def erase : (n : ℕ) → Fin (n+1) → (G.obj (words G M n) ⟶ words G M n)
  | 0, _ => G.ε.app _
  | n+1, i => Fin.cases (G.ε.app _) (fun j => G.map (erase n j)) i

/-- On the shifted free generator these are degree-t words. In degree
zero the differential is the difference of the source and target coactions. -/
def alternating (n : ℕ) (x : P.A ⟶ words G M n) : P.A ⟶ words G M (n+1) :=
  P.a ≫ G.map x - x ≫ tail G M n

def normal : (n : ℕ) → (P.A ⟶ words G M n) → Prop
  | 0, _ => True
  | n+1, x => ∀ i, x ≫ erase G M n i = 0

def wordComparison [Abelian G.Coalgebra] : Prop :=
  ∃ j : ∀ n, (P ⟶ term _ G.adj.unit M n) →+ (P.A ⟶ words G M n),
    ∀ n, Function.Injective (j n) ∧
      (∀ x, normal G P M n x ↔ ∃ f, j n f = x) ∧
      ∀ f, j (n+1) (f ≫ differential _ G.adj.unit M n) =
        alternating G P M n (j n f)
end

def normalizedComparison : Prop :=
  ∀ (I : Type) [Category.{v} I] [Preadditive I] (degree : ℤ ≃ I),
  ∃ _ : Abelian (GrMod I), EnoughInjectives (GrMod I) ∧
    ∀ (G : Comonad (GrMod I)) [(G : GrMod I ⥤ GrMod I).Additive]
      [PreservesFiniteLimits (G : GrMod I ⥤ GrMod I)]
      [PreservesFiniteColimits (G : GrMod I ⥤ GrMod I)],
    ∃ _ : Abelian G.Coalgebra,
      G.forget.Additive ∧ PreservesFiniteLimits G.forget ∧
      PreservesFiniteColimits G.forget ∧ PreservesFiniteLimits G.cofree ∧
      PreservesFiniteColimits G.cofree ∧
      ∃ _ : EnoughInjectives G.Coalgebra, ∃ _ : HasExt.{v} G.Coalgebra,
      ∀ (A : ℤ → G.Coalgebra) (_ : ∀ t, G.forget.obj (A t) ≅ shifted (degree t)) (t : ℤ),
        (∀ (N : GrMod I) (n : ℕ), Subsingleton (Ext.{v} (A t) (G.cofree.obj N) (n+1))) ∧
        ∀ M : G.Coalgebra,
          wordComparison G (A t) M ∧ cycles _ G.adj.unit (A t) M ∧
          ∀ s, Nonempty (cohomology _ G.adj.unit (A t) M s ≃+ Ext.{v} (A t) M s) ∧
            Nonempty (((A t).A ⟶ words G M s) ≃+ (words G M s).obj.obj (degree t))

end IndexGeometry.TOP05.ComoduleSpec
