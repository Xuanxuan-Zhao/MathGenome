import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Quadratic

noncomputable section
namespace IndexGeometry.TOP08.Preferred
open SimpleMaps KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D E : Chains G}

/-- Evaluation in mutually dual bases, using the left row convention. -/
def evalAt {a b : ℕ} (σ : Fin a ≃ Fin b) (x : Fin a → ℤ[G]) (y : Fin b → ℤ[G]) :=
  ∑ t, x t * Quadratic.bar (y (σ t))

/-- Reverse the grading and take conjugate transpose, with unsigned coboundary. -/
structure Dual (d : ℤ) (D E : Chains G) where
  index : ∀ i j : ℤ, i+j = d → Fin (D.r i) ≃ Fin (E.r j)
  adj : ∀ i j (h : i+j+1 = d) x y,
    evalAt (index i (j+1) (by omega)) (D.d i x) y =
    evalAt (index (i+1) j (by omega)) x (E.d j y)

def ExactAt (C : Chains G) (i : ℤ) : Prop :=
  ∀ x, C.d i x = 0 → ∃ y, C.d (i+1) y = x

def Below (C : Chains G) (k : ℤ) := ∀ i, i+1 < k → ExactAt C i

def Stable (G : Type u) [Group G] (M : Type u) [AddCommGroup M] [Module ℤ[G] M] :=
  ∃ a b : ℕ, Nonempty ((M × (Fin a → ℤ[G])) ≃ₗ[ℤ[G]] (Fin b → ℤ[G]))

/-- The middle homology is exhibited by a split system of cycle representatives. -/
def Concentrated (C : Chains G) (k : ℤ) : Prop :=
  (∀ i, i+1 ≠ k → ExactAt C i) ∧
  (∀ i, Stable G (LinearMap.range (C.d i)) ∧
    ∃ s : C.V i →ₗ[ℤ[G]] C.V (i+1), ∀ x, C.d i (s (C.d i x)) = C.d i x) ∧
  ∀ i, i+1 = k → ∃ H : Submodule ℤ[G] (C.V (i+1)), Stable G H ∧
    H ⊔ LinearMap.range (C.d (i+1)) = LinearMap.ker (C.d i) ∧
    Disjoint H (LinearMap.range (C.d (i+1)))

def Stalk (F : Chains G) (k : ℤ) := ∀ i, i ≠ k → F.r i = 0

/-- A free summand of even rank has the ordered meridian and longitude
coordinates of Quadratic.hyperbolic. The section is a chain map. -/
def HasBasis (C : Chains G) (k : ℤ) : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (A T F : Chains G) (S : KernelSpec.Seq C T A) (f : Map T F),
    N ≤ n ∧ Stalk A k ∧ A.r k = n+n ∧
    (∀ i y, T.d i (S.e (i+1) (0,y)) = S.e i (0,A.d i y)) ∧
    Stalk F k ∧ Equivalence f ∧ torsion f 0

def Reduction : Prop := ∀ {G : Type u} [Group G] {C D E : Chains G} (k l : ℤ),
  Dual (k+l) D E → ∀ f : Map E C, torsion f 0 → Below C k → Below D l →
  Concentrated C k ∧ Concentrated D l ∧ HasBasis C k ∧ HasBasis D l

/-- Simple change of rows between two free models. -/
def SimpleRows {a b : ℕ} (f : (Fin a → ℤ[G]) →ₗ[ℤ[G]] (Fin b → ℤ[G])) :=
  ∃ (σ : Fin b ≃ Fin a) (U : FiniteGL ℤ[G] a), Quadratic.Simple U ∧
    ∀ i j, f (Pi.single i 1) j = U.val i (σ j)

def Unique : Prop := ∀ {G : Type u} [Group G] {T F H : Chains G} (k : ℤ),
  Stalk F k → Stalk H k → ∀ (f : Map T F) (g : Map T H) (r : Map F T),
  torsion f 0 → torsion g 0 → Homotopic (comp r f) (identity T) →
  Homotopic (comp f r) (identity F) → SimpleRows ((comp g r).app k)

/-- In the cellular sequence A → C → B, the connecting map goes from
P in degree k+1 to M in degree k. Combine it with any lift of Q. -/
def Compatible : Prop := ∀ {G : Type u} [Group G] {A C B M Q P : Chains G}
    (S : KernelSpec.Seq A C B) (k : ℤ), Stalk M k → Stalk Q k → Stalk P (k+1) →
    ∀ (a : Map A M) (c : Map C Q) (b : Map P B) (r : Map M A),
    torsion a 0 → torsion c 0 → torsion b 0 → Homotopic (comp r a) (identity A) →
    Homotopic (comp a r) (identity M) →
    let j := fun x => a.app k ((S.e k).symm (C.d k (S.e (k+1) (0,b.app (k+1) x)))).1
    let q := fun x => c.app k (S.e k (r.app k x,0))
    (∃ s : Q.V k →ₗ[ℤ[G]] M.V k, ∀ y, q (s y) = y) ∧
    ∀ s : Q.V k →ₗ[ℤ[G]] M.V k, (∀ y, q (s y) = y) →
      ∃ e : (P.V (k+1) × Q.V k) ≃ₗ[ℤ[G]] M.V k,
        (∀ x y, e (x,y) = j x + s y) ∧
        ∃ t : (P.V (k+1) × Q.V k) ≃ₗ[ℤ[G]] M.V k, KernelSpec.Standard t ∧
          SimpleRows (t.symm.trans e).toLinearMap

end IndexGeometry.TOP08.Preferred
