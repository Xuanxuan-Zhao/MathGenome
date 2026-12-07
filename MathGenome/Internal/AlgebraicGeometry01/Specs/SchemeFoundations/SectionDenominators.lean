import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

namespace Specs.SchemeFoundations.SectionDenominators

open _root_.SchemeFoundations.LineBundleSpecs

noncomputable section

variable {X : Scheme.{u}}

/-- The twists (F\otimes L^n), with successive factors associated to the left
and with (F) itself in degree zero. -/
def twist (F L : X.Modules) : ℕ → X.Modules
  | 0 => F
  | n + 1 => tensor (twist F L n) L

/-- Multiplication by a section of the right tensor factor. -/
def multiply {M L : X.Modules} {U : X.Opens} (t : Section L U) :
    Section M U →ₗ[Γ(X, U)] Section (tensor M L) U :=
  ((tensorToSheaf M L).app (op U)).hom.comp ((TensorProduct.mk Γ(X, U) (Section M U) (Section L U)).flip t)

@[simp]
theorem multiply_apply {M L : X.Modules} {U : X.Opens} (t : Section L U) (z : Section M U) :
    multiply t z = tensorSection M L U z t := rfl

/-- The transition from degree (m) to (n) is multiplication by (t^{n-m}). -/
def advance {F L : X.Modules} {U : X.Opens} (t : Section L U) (m n : ℕ) (h : m ≤ n) :
    Section (twist F L m) U →ₗ[Γ(X, U)] Section (twist F L n) U :=
  Nat.leRecOn h (fun {k} f ↦ (multiply (M := twist F L k) t).comp f) LinearMap.id

@[simp]
theorem advance_self {F L : X.Modules} {U : X.Opens} (t : Section L U)
    (m : ℕ) (v : Section (twist F L m) U) : advance t m m le_rfl v = v := by
  exact congrArg (fun f : Section (twist F L m) U →ₗ[Γ(X, U)] _ ↦ f v)
    (Nat.leRecOn_self (next := fun {k} f ↦ (multiply (M := twist F L k) t).comp f)
      LinearMap.id)

theorem advance_succ {F L : X.Modules} {U : X.Opens} (t : Section L U)
    {m n : ℕ} (h : m ≤ n) (v : Section (twist F L m) U) :
    advance t m (n + 1) (Nat.le.step h) v = multiply t (advance t m n h v) := by
  exact congrArg (fun f : Section (twist F L m) U →ₗ[Γ(X, U)] _ ↦ f v)
    (Nat.leRecOn_succ h (next := fun {k} f ↦ (multiply (M := twist F L k) t).comp f)
      LinearMap.id)

instance advance_directedSystem {F L : X.Modules} {U : X.Opens} (t : Section L U) :
    DirectedSystem (fun n ↦ Section (twist F L n) U)
      (fun m n h ↦ advance t m n h) where
  map_self n z := advance_self t n z
  map_map k j i hij hjk z := by
    induction hjk with
    | refl => rw [advance_self]
    | step h ih => rw [advance_succ t h, advance_succ t (hij.trans h), ih]

/-- Sections as modules over the global ring, using its actual restriction map. -/
abbrev sectionsOverGlobal (F : X.Modules) (U : X.Opens) : ModuleCat Γ(X, ⊤) :=
  (ModuleCat.restrictScalars (X.presheaf.map U.leTop.op).hom).obj (F.val.obj (op U))

/-- The direct limit of the global twists along multiplication by (s). -/
abbrev globalTwistLimit (F : X.Modules) {L : X.Modules} (s : Section L ⊤) :=
  DirectLimit (fun n ↦ Section (twist F L n) ⊤) (advance (F := F) s)

/-- The class of a numerator in the direct limit. -/
abbrev numerator (F : X.Modules) {L : X.Modules} (s : Section L ⊤) (n : ℕ) :=
  DirectLimit.Module.of Γ(X, ⊤) ℕ (fun n ↦ Section (twist F L n) ⊤)
    (advance (F := F) s) n

/-- On a quasi-compact quasi-separated scheme the sections on (X_s) are the
direct limit of the global twists. The displayed identity specifies the comparison
by multiplying a section on (X_s) by (s^n) in the local trivialization. -/
def Denominators : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (L : LineBundle X) (s : Section L.val ⊤) (F : X.Modules), F.IsQuasicoherent →
    let U := nonvanishing s
    let t := restrictSection U.leTop s
    (∃ e : globalTwistLimit F s ≃ₗ[Γ(X, ⊤)] sectionsOverGlobal F U,
      ∀ (n : ℕ) (v : Section (twist F L.val n) ⊤),
        advance (F := F) t 0 n (Nat.zero_le n) (e (numerator F s n v)) =
          restrictSection U.leTop v) ∧
    (∀ v : Section F U, ∃ (n : ℕ) (w : Section (twist F L.val n) ⊤),
      restrictSection U.leTop w = advance (F := F) t 0 n (Nat.zero_le n) v) ∧
    (∀ (m n : ℕ) (v : Section (twist F L.val m) ⊤) (w : Section (twist F L.val n) ⊤),
      (∃ (a b : Section F U), a = b ∧
        advance (F := F) t 0 m (Nat.zero_le m) a = restrictSection U.leTop v ∧
        advance (F := F) t 0 n (Nat.zero_le n) b = restrictSection U.leTop w) ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k), advance s m k hm v = advance s n k hn w)

/-- Affine nonvanishing opens of positive powers form a basis whenever they cover
a quasi-compact scheme. -/
def AmpleBasis : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] (L : LineBundle X),
    (∀ x : X, ∃ U ∈ ampleOpens L.val, x ∈ U) → IsAmple L

end

end Specs.SchemeFoundations.SectionDenominators
