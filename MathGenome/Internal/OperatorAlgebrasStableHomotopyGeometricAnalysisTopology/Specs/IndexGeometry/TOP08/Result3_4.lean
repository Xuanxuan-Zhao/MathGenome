import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_3
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace IndexGeometry.TOP08.BasedComplex
open KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {A C B : BasedComplex G}

abbrev Graded (A C : BasedComplex G) := ∀ i, A.V i →ₗ[ℤ[G]] C.V i

def totalMap (f : Graded A C) : A.Total →ₗ[ℤ[G]] C.Total :=
  LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i

def parityMat (f : Graded A C) (p : Bool) :=
  (C.read p ∘ₗ totalMap f ∘ₗ A.put p).toMatrixRight'

def Chain (f : Graded A C) := ∀ i x, C.d i (f (i+1) x) = f i (A.d i x)

/-- Degreewise split exact data. The retraction and section need not be chain maps. -/
structure Extension (A C B : BasedComplex G) where
  incl : Graded A C
  quot : Graded C B
  ret : Graded C A
  sec : Graded B C
  ci : Chain incl
  cq : Chain quot
  ri : ∀ i x, ret i (incl i x) = x
  qi : ∀ i x, quot i (incl i x) = 0
  qs : ∀ i x, quot i (sec i x) = x
  rs : ∀ i x, ret i (sec i x) = 0
  decomp : ∀ i x, incl i (ret i x) + sec i (quot i x) = x

/-- Allow all finite elementary changes as well as signed lifts and permutations. -/
def Allowed {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ[G]) :=
  ∃ (e : n = m) (U : FiniteGL ℤ[G] n), U.val = square e X ∧ U ∈ MatrixCriterion.operations G n

def Extension.Based (E : Extension A C B) := ∀ p,
  Allowed ((Matrix.fromRows (parityMat E.incl p) (parityMat E.sec p)).submatrix
    finSumFinEquiv.symm id)

def Respects (f : Graded A C) (L : A.Split) (M : C.Split) :=
  ∀ x, M.S (totalMap f x) = totalMap f (L.S x)

/-- A projection onto one summand in row coordinates. No freeness of either
summand is required. -/
def ShearSpec : Prop := ∀ {G : Type u} [Group G] {n : ℕ}
    (P N : Matrix (Fin n) (Fin n) ℤ[G]), P * P = P → P * N = N → N * P = 0 →
    ∃ U : FiniteGL ℤ[G] n, U.val = 1 + N ∧ StableGL.ofFinite n U ∈ ElementarySubgroup ℤ[G]

def IndependenceSpec : Prop := ∀ {G : Type u} [Group G] {C : BasedComplex G}
    (L M : C.Split) (P : Presentation L) (Q : Presentation M), value L P = value M Q

def ChangeSpec : Prop := ∀ {G : Type u} [Group G] {A C : BasedComplex G}
    (f : Graded A C), Chain f → (∀ p, Allowed (parityMat f p)) →
    ∀ (L : A.Split) (M : C.Split) (P : Presentation L) (Q : Presentation M),
      value L P = value M Q

def CompatibleSpec : Prop := ∀ {G : Type u} [Group G] {A C B : BasedComplex G}
    (E : Extension A C B) (L : A.Split) (R : B.Split),
    ∃ M : C.Split, Respects E.incl L M ∧ Respects E.quot M R

def AdditionSpec : Prop := ∀ {G : Type u} [Group G] {A C B : BasedComplex G}
    (E : Extension A C B), E.Based →
    ∀ (L : A.Split) (M : C.Split) (R : B.Split)
      (P : Presentation L) (Q : Presentation M) (T : Presentation R),
      value M Q = value L P + value R T
end IndexGeometry.TOP08.BasedComplex
