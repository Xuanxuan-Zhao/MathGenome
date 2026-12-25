import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.RelClasses

namespace Specs.JointGeometry.GEO02.ModuleDefs

noncomputable section

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

abbrev Polynomial (k : Type*) (n : ℕ) [Field k] := MvPolynomial (Fin n) k

/-- Coordinates in the finite direct sum of copies of the polynomial ring. -/
abbrev FreeModule (k : Type*) (n r : ℕ) [Field k] := Fin r → Polynomial k n

/-- A coefficient-free term consists of an exponent and a basis position. -/
abbrev Term (n r : ℕ) := Exponent n × Fin r

variable {k : Type*} [Field k] {n r s : ℕ}

def multiplyTerm (a : Exponent n) (t : Term n r) : Term n r :=
  (a + t.1, t.2)

def divides (u v : Term n r) : Prop :=
  u.2 = v.2 ∧ ∀ i, u.1 i ≤ v.1 i

/-- The arbitrary total well-order on module terms. The last field says that
the constant monomial is least in each position's restricted order. -/
structure TermOrder (n r : ℕ) where
  order : LinearOrder (Term n r)
  wellFounded : WellFounded order.lt
  multiply_lt : ∀ (a : Exponent n) (u v : Term n r),
    order.lt u v → order.lt (multiplyTerm a u) (multiplyTerm a v)
  zero_le : ∀ (a : Exponent n) (i : Fin r), order.le (0, i) (a, i)

def termVector (t : Term n r) : FreeModule k n r :=
  fun j => if j = t.2 then MvPolynomial.monomial t.1 1 else 0

def coefficient (f : FreeModule k n r) (t : Term n r) : k :=
  (f t.2).coeff t.1

def support (f : FreeModule k n r) : Finset (Term n r) :=
  Finset.univ.biUnion fun i : Fin r =>
    (f i).support.map ⟨fun a => (a, i), fun _ _ h => congrArg Prod.fst h⟩

theorem mem_support (f : FreeModule k n r) (t : Term n r) :
    t ∈ support f ↔ coefficient f t ≠ 0 := by
  obtain ⟨a, i⟩ := t
  simp only [support, coefficient, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨j, b, hb, h⟩
    change (b, j) = (a, i) at h
    cases h
    exact hb
  · intro h
    exact ⟨i, a, h, rfl⟩

theorem support_nonempty (f : FreeModule k n r) (hf : f ≠ 0) :
    (support f).Nonempty := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hi
  exact ⟨(a, i), (mem_support f (a, i)).mpr (MvPolynomial.mem_support_iff.mp ha)⟩

/-- The leading term of a nonzero vector, without its coefficient. -/
def leadingTerm (o : TermOrder n r) (f : FreeModule k n r) (hf : f ≠ 0) : Term n r :=
  letI := o.order
  (support f).max' (support_nonempty f hf)

def leadingCoefficient (o : TermOrder n r) (f : FreeModule k n r) (hf : f ≠ 0) : k :=
  coefficient f (leadingTerm o f hf)

def isMonic (o : TermOrder n r) (f : FreeModule k n r) : Prop :=
  ∃ hf : f ≠ 0, leadingCoefficient o f hf = 1

def initialSubmodule (o : TermOrder n r) (N : Submodule (Polynomial k n) (FreeModule k n r)) :
    Submodule (Polynomial k n) (FreeModule k n r) :=
  Submodule.span (Polynomial k n)
    {v | ∃ (f : FreeModule k n r) (_ : f ∈ N) (hf : f ≠ 0),
      v = termVector (leadingTerm o f hf)}

/-- The indexed family is finite and ordered and may contain repeated generators. -/
def isGroebnerBasis (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) : Prop :=
  ∃ hG : ∀ i, G i ≠ 0,
    Submodule.span (Polynomial k n) (Set.range G) = N ∧
      Submodule.span (Polynomial k n) (Set.range fun i => termVector (leadingTerm o (G i) (hG i))) =
        initialSubmodule o N

/-- The same-position formula for the S-vector of monic inputs. -/
def sVector (o : TermOrder n r) (f g : FreeModule k n r)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (_ : (leadingTerm o f hf).2 = (leadingTerm o g hg).2) : FreeModule k n r :=
  let a := (leadingTerm o f hf).1
  let b := (leadingTerm o g hg).1
  let c := a ⊔ b
  MvPolynomial.monomial (c - a) (1 : k) • f -
    MvPolynomial.monomial (c - b) (1 : k) • g

def weightedTerm (heads : Fin s → Term n r) (t : Term n s) : Term n r :=
  multiplyTerm t.1 (heads t.2)

private theorem weightWithPosition_injective (heads : Fin s → Term n r) :
    Function.Injective (fun t : Term n s => (weightedTerm heads t, t.2)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hij : i = j := congrArg Prod.snd h
  subst j
  have hab : a + (heads i).1 = b + (heads i).1 := congrArg (fun p => p.1.1) h
  exact Prod.ext (add_right_cancel hab) rfl

/-- Lexicographic order on weighted terms paired with their generator indices. -/
def schreyerOrder (o : TermOrder n r) (heads : Fin s → Term n r) : TermOrder n s := by
  letI := o.order
  let key : Term n s → Term n r × Fin s := fun t => (weightedTerm heads t, t.2)
  let ord := LinearOrder.lift' (fun t => toLex (key t))
    (fun _ _ h => weightWithPosition_injective heads (congrArg ofLex h))
  refine ⟨ord, ?_, ?_, ?_⟩
  · exact InvImage.wf key (o.wellFounded.prod_lex (wellFounded_lt (α := Fin s)))
  · intro a u v h
    change Prod.Lex o.order.lt (· < ·) (key u) (key v) at h
    change Prod.Lex o.order.lt (· < ·) (key (multiplyTerm a u)) (key (multiplyTerm a v))
    have shift (t : Term n s) :
        weightedTerm heads (multiplyTerm a t) = multiplyTerm a (weightedTerm heads t) := by
      simp [weightedTerm, multiplyTerm, add_assoc]
    rw [Prod.lex_def] at h ⊢
    change o.order.lt (weightedTerm heads u) (weightedTerm heads v) ∨
      weightedTerm heads u = weightedTerm heads v ∧ u.2 < v.2 at h
    change o.order.lt (weightedTerm heads (multiplyTerm a u))
      (weightedTerm heads (multiplyTerm a v)) ∨
        weightedTerm heads (multiplyTerm a u) = weightedTerm heads (multiplyTerm a v) ∧
          u.2 < v.2
    rw [shift, shift]
    rcases h with h | ⟨h, hidx⟩
    · exact Or.inl (o.multiply_lt a _ _ h)
    · exact Or.inr ⟨congrArg (multiplyTerm a) h, hidx⟩
  · intro a i
    change Prod.Lex o.order.lt (· ≤ ·) (key (0, i)) (key (a, i))
    rw [Prod.lex_def]
    by_cases ha : a = 0
    · subst a
      exact Or.inr ⟨rfl, le_rfl⟩
    have hlt : o.order.lt ((0 : Exponent n), (heads i).2) (a, (heads i).2) :=
      @lt_of_le_of_ne _ o.order.toPartialOrder _ _
        (o.zero_le a (heads i).2) (fun h => ha (congrArg Prod.fst h).symm)
    apply Or.inl
    simpa [key, weightedTerm, multiplyTerm, add_comm] using
      o.multiply_lt (heads i).1 _ _ hlt

/-- Specialization to the actual heads of an ordered nonzero family. -/
def schreyerOrderOf (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) : TermOrder n s :=
  schreyerOrder o (fun i => leadingTerm o (G i) (hG i))

def termDegree (shifts : Fin r → ℤ) (t : Term n r) : ℤ :=
  (∑ i, t.1 i : ℕ) + shifts t.2

def isHomogeneous (shifts : Fin r → ℤ) (d : ℤ) (f : FreeModule k n r) : Prop :=
  ∀ t ∈ support f, termDegree shifts t = d

/-- Retain precisely the terms of total shifted degree d. -/
noncomputable def degreeProjection (shifts : Fin r → ℤ) (d : ℤ)
    (f : FreeModule k n r) : FreeModule k n r :=
  fun i => ∑ a ∈ (f i).support.filter (fun a => termDegree shifts (a, i) = d),
    MvPolynomial.monomial a ((f i).coeff a)

def isHomogeneousSubmodule (shifts : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) : Prop :=
  ∀ (d : ℤ) (f : FreeModule k n r), f ∈ N → degreeProjection shifts d f ∈ N


def leadingTerm_specType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} (o : TermOrder n r)
    (f : FreeModule k n r) (hf : f ≠ 0),
    leadingTerm o f hf ∈ support f ∧ ∀ t ∈ support f, o.order.le t (leadingTerm o f hf)

def schreyerOrder_lt_iffType : Prop :=
  ∀ {n r s : ℕ} (o : TermOrder n r) (heads : Fin s → Term n r) (u v : Term n s),
    (schreyerOrder o heads).order.lt u v ↔
      o.order.lt (weightedTerm heads u) (weightedTerm heads v) ∨
        weightedTerm heads u = weightedTerm heads v ∧ u.2 < v.2

def coefficient_degreeProjectionType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} (shifts : Fin r → ℤ) (d : ℤ)
    (f : FreeModule k n r) (t : Term n r),
    coefficient (degreeProjection shifts d f) t =
      if termDegree shifts t = d then coefficient f t else 0

private def typeOf {α : Sort u} (_ : α) : Sort u := α

def ExponentType := typeOf (@Exponent)
def PolynomialType := typeOf (@Polynomial)
def FreeModuleType := typeOf (@FreeModule)
def TermType := typeOf (@Term)
def multiplyTermType := typeOf (@multiplyTerm)
def dividesType := typeOf (@divides)
def TermOrderType := typeOf (@TermOrder)
abbrev TermOrderValue : TermOrderType := TermOrder
def termVectorType := typeOf (@termVector)
def coefficientType := typeOf (@coefficient)
def supportType := typeOf (@support)
def leadingTermType := typeOf (@leadingTerm)
def leadingCoefficientType := typeOf (@leadingCoefficient)
def isMonicType := typeOf (@isMonic)
def initialSubmoduleType := typeOf (@initialSubmodule)
def isGroebnerBasisType := typeOf (@isGroebnerBasis)
def sVectorType := typeOf (@sVector)
def weightedTermType := typeOf (@weightedTerm)
def schreyerOrderType := typeOf (@schreyerOrder)
def schreyerOrderOfType := typeOf (@schreyerOrderOf)
def termDegreeType := typeOf (@termDegree)
def isHomogeneousType := typeOf (@isHomogeneous)
def degreeProjectionType := typeOf (@degreeProjection)
def isHomogeneousSubmoduleType := typeOf (@isHomogeneousSubmodule)

end

end Specs.JointGeometry.GEO02.ModuleDefs
