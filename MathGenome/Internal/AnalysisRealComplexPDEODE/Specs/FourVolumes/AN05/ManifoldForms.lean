import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite ContinuousAlternatingMap
open scoped ComplexConjugate ContDiff Topology
universe u
namespace FourVolumes.AN05.ManifoldForms

abbrev Alt (n k : ℕ) := Cn n [⋀^Fin k]→L[ℝ] ℂ
variable {n m k p q : ℕ}

/-- The (p,q) weight space for simultaneous complex scaling of all arguments. -/
def Pure (p q : ℕ) (a : Alt n (p+q)) : Prop :=
  ∀ (c : ℂ) v, a (c • v) = (c^p * conj c^q) * a v

def pull (f : Cn n → Cn m) (a : Cn m → Alt m k) (x : Cn n) : Alt n k :=
  (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

def project {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (J : E →L[ℝ] E) : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℝ (E →L[ℝ] F) + Complex.I •
    (ContinuousLinearMap.compL ℝ E E F).flip J)

abbrev anti (n k : ℕ) : (Cn n →L[ℝ] Alt n k) →L[ℝ] (Cn n →L[ℝ] Alt n k) :=
  project (Complex.I • ContinuousLinearMap.id ℝ (Cn n))

def dbar (a : Cn n → Alt n k) (x : Cn n) : Alt n (k+1) :=
  alternatizeUncurryFin (anti n k (fderiv ℝ a x))

variable {X : TopCat.{u}} (A : ComplexAtlas X)
abbrev Fiber (k : ℕ) (x : X) :=
  ∀ n, {e : OpenPartialHomeomorph X (Cn n) // e ∈ A.charts n ∧ x ∈ e.source} → Alt n k

instance fiberGroup (k : ℕ) (x : X) : AddCommGroup (Fiber A k x) := by
  unfold Fiber
  infer_instance

variable {U : Opens X}
def rep (s : ∀ x : U, Fiber A k x.val) (e : OpenPartialHomeomorph X (Cn n))
    (he : e ∈ A.charts n) (z : Cn n) : Alt n k := by
  classical
  exact if h : e.symm z ∈ U ∧ e.symm z ∈ e.source then
    s ⟨_, h.1⟩ n ⟨e,he,h.2⟩ else 0

def Valid (p q : ℕ) (hol : Bool) (s : ∀ x : U, Fiber A (p+q) x.val) : Prop :=
  ∀ x : U, ∀ n, ∀ e, ∀ he : e ∈ A.charts n, ∀ hx : x.val ∈ e.source,
    Pure p q (s x n ⟨e,he,hx⟩) ∧
    ContDiffAt ℝ ∞ (rep A s e he) (e x.val) ∧
    (hol = true → DifferentiableAt ℂ (rep A s e he) (e x.val)) ∧
    ∀ m, ∀ d, ∀ hd : d ∈ A.charts m, ∀ hy : x.val ∈ d.source,
      s x n ⟨e,he,hx⟩ = (s x m ⟨d,hd,hy⟩).compContinuousLinearMap
        (fderiv ℝ (d ∘ e.symm) (e x.val))

structure Presentation (p q : ℕ) (hol : Bool) where
  sheaf : AbSheaf X
  ev : ∀ U : Opens X, sheaf.obj.obj (op U) →+ (∀ x : U, Fiber A (p+q) x.val)
  inj : ∀ U, Function.Injective (ev U)
  image : ∀ U s, (∃ t, ev U t = s) ↔ Valid A p q hol s
  res : ∀ {U V : Opens X} (i : V ⟶ U) (s : sheaf.obj.obj (op U)) (x : V),
    ev V (sheaf.obj.map i.op s) x = ev U s (i x)

structure Dolbeault (p : ℕ) where
  omega : Presentation A p 0 true
  smooth : ∀ q, Presentation A p q false
  inc : omega.sheaf ⟶ (smooth 0).sheaf
  inc_ev : ∀ U s, (smooth 0).ev U (inc.hom.app (op U) s) = omega.ev U s
  D : ∀ q, (smooth q).sheaf ⟶ (smooth (q+1)).sheaf
  formula : ∀ q (U : Opens X) s (x : U) n e he hx,
    (smooth (q+1)).ev U ((D q).hom.app (op U) s) x n ⟨e,he,hx⟩ =
      dbar (rep A ((smooth q).ev U s) e he) (e x.val)
  closed : inc ≫ D 0 = 0
  square : ∀ q, D q ≫ D (q+1) = 0

namespace Expected
def existsComplex : Prop := ∀ {X : TopCat.{u}} (A : ComplexAtlas X) (p : ℕ),
  Nonempty (Dolbeault A p)
def natural : Prop :=
  ∀ {n m p q : ℕ} {f : Cn n → Cn m} {V : Set (Cn n)} {x : Cn n},
    HolomorphicMapOn f V → x ∈ V → ∀ a : Cn m → Alt m (p+q),
    ContDiffAt ℝ ∞ a (f x) → (∀ᶠ y in 𝓝 (f x), Pure p q (a y)) →
    dbar (pull f a) x = pull f (dbar a) x
end Expected
end FourVolumes.AN05.ManifoldForms
