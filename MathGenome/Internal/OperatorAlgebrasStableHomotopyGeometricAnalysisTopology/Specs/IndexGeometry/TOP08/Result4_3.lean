import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CapProducts
import Mathlib.Algebra.Module.Torsion.Basic

noncomputable section
namespace IndexGeometry.TOP08.Splitting
open CategoryTheory PDSpec P202Specs.SingularChains P202Specs.CupProduct P202Specs.CapProducts
universe u v
variable {M X : TopCat.{u}} {n j : ℕ}

abbrev Z (X : TopCat.{u}) (j : ℕ) := cycles (X := X) ∅ j
abbrev FreeH (X : TopCat.{u}) (j : ℕ) := Absolute X j ⧸ Submodule.torsion ℤ (Absolute X j)
abbrev reduce {X : TopCat.{u}} {j : ℕ} := (Submodule.torsion ℤ (Absolute X j)).mkQ

/-- The transfer is specified on every representative of each inverse dual.
Above the formal dimension both groups vanish. -/
def Maps (f : M ⟶ X) (m : Absolute M n) (x : Absolute X n)
    (F : Absolute M j →ₗ[ℤ] Absolute X j) (T : Absolute X j →ₗ[ℤ] Absolute M j) : Prop :=
  (∀ c : Z M j, ∃ b : Z X j, b.val = ((chainMap ℤ ℤ f).f j).hom c.val ∧ F (cls c) = cls b) ∧
  (n < j → ∀ (a : Absolute M j) (b : Absolute X j), a = 0 ∧ b = 0) ∧
  ∀ p (e : p+j=n) (c : Z M n) (d : Z X n), cls c = m → cls d = x →
    (∀ y : Absolute X j, ∃ (a : Cochain ℤ X p) (b : Z X j),
      delta ℤ X p a = 0 ∧ capAt ℤ X p n j e a d.val = b.val ∧ cls b = y) ∧
    ∀ (a : Cochain ℤ X p) (b : Z X j), delta ℤ X p a = 0 →
      capAt ℤ X p n j e a d.val = b.val →
      ∃ t : Z M j, capAt ℤ M p n j e (pullback ℤ f p a) c.val = t.val ∧ cls t = T (cls b)

def Split {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (F : A →ₗ[ℤ] B) (T : B →ₗ[ℤ] A) : Prop :=
  F.comp T = LinearMap.id ∧ IsCompl (LinearMap.range T) (LinearMap.ker F)

def Form (m : Absolute M (j+j)) (hm : orientedSpace.{u,v} M (j+j) m)
    (B : FreeH M j →ₗ[ℤ] FreeH M j →ₗ[ℤ] ℤ) : Prop :=
  ∀ a b : Absolute M j, B (reduce a) (reduce b) = middleIntersection m hm a b ∧
    ∀ r, middleValue m a b r ↔ B (reduce a) (reduce b) = r

def Statement : Prop :=
  (∀ {M X : TopCat.{u}} {n : ℕ} (f : M ⟶ X) (m : Absolute M n) (x : Absolute X n),
    orientedSpace.{u,v} M n m → orientedSpace.{u,v} X n x → degreeOne f m x →
    ∀ j, ∃ (F : Absolute M j →ₗ[ℤ] Absolute X j) (T : Absolute X j →ₗ[ℤ] Absolute M j),
      Maps f m x F T ∧ Split F T) ∧
  ∀ {M X : TopCat.{u}} {j : ℕ} (f : M ⟶ X) (m : Absolute M (j+j)) (x : Absolute X (j+j))
    (hm : orientedSpace.{u,v} M (j+j) m) (hx : orientedSpace.{u,v} X (j+j) x),
    degreeOne f m x →
    ∃ (F : Absolute M j →ₗ[ℤ] Absolute X j) (T : Absolute X j →ₗ[ℤ] Absolute M j)
      (G : FreeH M j →ₗ[ℤ] FreeH X j) (U : FreeH X j →ₗ[ℤ] FreeH M j)
      (B : FreeH M j →ₗ[ℤ] FreeH M j →ₗ[ℤ] ℤ) (C : FreeH X j →ₗ[ℤ] FreeH X j →ₗ[ℤ] ℤ),
      Maps f m x F T ∧ Split F T ∧ Split G U ∧
      (∀ a, G (reduce a) = reduce (F a)) ∧ (∀ b, U (reduce b) = reduce (T b)) ∧
      Form m hm B ∧ Form x hx C ∧
      (∀ a b, G b = 0 → B (U a) b = 0 ∧ B b (U a) = 0) ∧
      (∀ a b, B (U a) (U b) = C a b)
end IndexGeometry.TOP08.Splitting
