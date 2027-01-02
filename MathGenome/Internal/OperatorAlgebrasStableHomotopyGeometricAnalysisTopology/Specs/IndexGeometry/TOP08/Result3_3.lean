import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Whitehead
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

noncomputable section
namespace IndexGeometry.TOP08
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

/-- Coordinates in each given basis. The two enumerations record the order
of the concatenated bases, with true denoting odd. -/
structure BasedComplex (G : Type u) [Group G] where
  r : ℤ → ℕ
  bounded : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0
  d : ∀ i : ℤ, (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G])
  exactAt : ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1))
  size : Bool → ℕ
  order : ∀ p : Bool, Fin (size p) ≃ (Σ i : {i : ℤ // i % 2 = (if p then 1 else 0)}, Fin (r i))

namespace BasedComplex
variable {G : Type u} [Group G] (C : BasedComplex G)
abbrev V (i : ℤ) := Fin (C.r i) → ℤ[G]
abbrev B (i : ℤ) := LinearMap.range (C.d i)
abbrev Total := ∀ i, C.V i
abbrev Coord (p : Bool) := Fin (C.size p) → ℤ[G]

structure Split where
  lift : ∀ i, C.B i →ₗ[ℤ[G]] C.V (i+1)
  right : ∀ i x, C.d i (lift i x) = x.val

def D : C.Total →ₗ[ℤ[G]] C.Total :=
  LinearMap.pi fun i => C.d i ∘ₗ LinearMap.proj (i+1)

def bd (i : ℤ) : C.V (i+1) →ₗ[ℤ[G]] C.B i := (C.d i).rangeRestrict

variable {C} (L : C.Split)
def Split.projectNext (i : ℤ) : C.V (i+1) →ₗ[ℤ[G]] C.B (i+1) :=
  (LinearMap.id - L.lift i ∘ₗ C.bd i).codRestrict _ fun x => by
    unfold B
    rw [← C.exactAt i, LinearMap.mem_ker]
    change C.d i (x - L.lift i (C.bd i x)) = 0
    rw [map_sub, L.right]
    exact sub_self _

def Split.project (i : ℤ) : C.V i →ₗ[ℤ[G]] C.B i :=
  (fun (j : ℤ) (h : j+1 = i) => h ▸ L.projectNext j) (i-1) (by omega)

def Split.raise (i j : ℤ) (h : i+1 = j) : C.V i →ₗ[ℤ[G]] C.V j :=
  h ▸ (L.lift i ∘ₗ L.project i)

def Split.S : C.Total →ₗ[ℤ[G]] C.Total :=
  LinearMap.pi fun i => L.raise (i-1) i (by omega) ∘ₗ LinearMap.proj (i-1)

variable (C)
def read (p : Bool) : C.Total →ₗ[ℤ[G]] C.Coord p :=
  LinearMap.pi fun k => LinearMap.proj (C.order p k).2 ∘ₗ LinearMap.proj (C.order p k).1.val

def put (p : Bool) : C.Coord p →ₗ[ℤ[G]] C.Total :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    if h : i % 2 = (if p then 1 else 0) then
      LinearMap.proj ((C.order p).symm ⟨⟨i,h⟩,j⟩)
    else 0

def blockMap (f : C.Total →ₗ[ℤ[G]] C.Total) (p : Bool) :
    C.Coord p →ₗ[ℤ[G]] C.Coord (!p) := C.read (!p) ∘ₗ f ∘ₗ C.put p

variable {C}
def Split.mat (p : Bool) := (C.blockMap (C.D + L.S) p).toMatrixRight'

/-- Transport just the target index along the equality of ranks. -/
def square {n m : ℕ} (e : n = m) (A : Matrix (Fin n) (Fin m) ℤ[G]) :
    Matrix (Fin n) (Fin n) ℤ[G] := by subst m; exact A

def classOf {n : ℕ} (A : FiniteGL ℤ[G] n) : Wh G :=
  Wh.ofStable (StableGL.ofFinite n A)

structure Presentation (L : C.Split) where
  ranks : C.size true = C.size false
  unit : FiniteGL ℤ[G] (C.size true)
  forward : unit.val = square ranks (L.mat true)

def value (P : Presentation L) := classOf P.unit

variable (C)
def Two (q : ℤ) := ∀ i, i ≠ q → i ≠ q+1 → C.r i = 0

def ProjectiveSpec : Prop := ∀ {G : Type u} [Group G] (C : BasedComplex G) i,
  Module.Projective ℤ[G] (C.B i)
def SplitSpec : Prop := ∀ {G : Type u} [Group G] (C : BasedComplex G), Nonempty C.Split
def ContractSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split) x,
  C.D (L.S x) + L.S (C.D x) = x ∧ L.S (L.S x) = 0
def InverseSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split)
    (p : Bool) (x : C.Coord p),
  (C.D + L.S) ((C.D + L.S) (C.put p x)) = C.put p x ∧
  C.put (!p) (C.blockMap (C.D + L.S) p x) = (C.D + L.S) (C.put p x)
def Mutual {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ[G]) (B : Matrix (Fin m) (Fin n) ℤ[G]) :=
  A * B = 1 ∧ B * A = 1
def MatrixSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split),
  Mutual (L.mat true) (L.mat false) ∧ C.size true = C.size false
def PresentSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split),
  Nonempty (Presentation L)
abbrev ValueType := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split),
  Presentation L → Wh G
def SignSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G} (L : C.Split)
    (P : Presentation L) (q : ℤ), C.Two q →
  if q % 2 = 0 then
    ∃ A : FiniteGL ℤ[G] (C.size true),
      A.val = square P.ranks (C.blockMap C.D true).toMatrixRight' ∧ value L P = classOf A
  else
    ∃ A : FiniteGL ℤ[G] (C.size false),
      A.val = square P.ranks.symm (C.blockMap C.D false).toMatrixRight' ∧ value L P = -classOf A

end BasedComplex
end IndexGeometry.TOP08
