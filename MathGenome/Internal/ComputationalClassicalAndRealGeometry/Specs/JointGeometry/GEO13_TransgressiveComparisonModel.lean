import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComparisonPages
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight

/-! The combined-exponent indices and additive page interface for the
mod-two Koszul model. Page index `r` represents the page of length `r+2`. -/

noncomputable section

open scoped BigOperators TensorProduct

universe u v

namespace JointGeometry.TransgressiveComparisonModel.Koszul

open JointGeometry.ComparisonPages (Pages Comparison length)

local notation "F₂" => ZMod 2

variable {ι : Type u} (d : ι → ℕ)

abbrev weight (m : ι →₀ ℕ) : ℤ :=
  m.sum (fun i e => ((d i : ℤ) + 1) * e)

abbrev sumDegree (s : Finset ι) : ℤ := ∑ i ∈ s, (d i : ℤ)

def survives (r : ℕ) (m : ι →₀ ℕ) : Prop :=
  ∀ i ∈ m.support, length r ≤ (d i : ℤ) + 1

def active (r : ℕ) (m : ι →₀ ℕ) : Finset ι :=
  m.support.filter (fun i => (d i : ℤ) + 1 = length r)

theorem mem_active (r : ℕ) (m : ι →₀ ℕ) (i : ι) :
    i ∈ active d r m ↔ i ∈ m.support ∧ (d i : ℤ) + 1 = length r := Finset.mem_filter

theorem survives_succ (r : ℕ) (m : ι →₀ ℕ) :
    survives d (r+1) m ↔ survives d r m ∧ active d r m = ∅ := by
  have hlen : length (r+1) = length r + 1 := by unfold length; omega
  constructor
  · intro h
    refine ⟨fun i hi => by have := h i hi; omega, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro i hi
    have ⟨hs, he⟩ := (mem_active d r m i).mp hi
    have := h i hs
    omega
  · rintro ⟨h, hempty⟩ i hi
    have hne : (d i : ℤ) + 1 ≠ length r := by
      intro he
      have := (mem_active d r m i).mpr ⟨hi, he⟩
      simp [hempty] at this
    have := h i hi
    omega

def allowed (r : ℕ) (p q : ℤ) (m : ι →₀ ℕ) : Set (Finset ι) :=
  {s | survives d r m ∧ s ⊆ m.support ∧ sumDegree d s = q ∧ weight d m = p+q+s.card}
theorem card_le_sumDegree (hpos : ∀ i, 0 < d i) (s : Finset ι) :
    (s.card : ℤ) ≤ sumDegree d s := by
  have h : (∑ _i ∈ s, (1 : ℤ)) ≤ sumDegree d s :=
    Finset.sum_le_sum (fun i _ => by exact_mod_cast hpos i)
  simpa using h

theorem weight_ge_length (r : ℕ) {m : ι →₀ ℕ}
    (hm : m ≠ 0) (hs : survives d r m) :
    length r ≤ weight d m := by
  classical
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show m.support ≠ ∅ by simpa using hm)
  have hm₁ : 1 ≤ (m i : ℤ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  calc
    length r ≤ (d i : ℤ)+1 := hs i hi
    _ ≤ ((d i : ℤ)+1) * (m i : ℤ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm₁
        (by positivity : 0 ≤ (d i : ℤ)+1)
    _ ≤ weight d m := by
      unfold weight Finsupp.sum
      exact Finset.single_le_sum
        (f := fun j => ((d j : ℤ)+1) * (m j : ℤ)) (fun _ _ => by positivity) hi

theorem empty_allowed (r : ℕ) : ∅ ∈ allowed d r 0 0 0 := by
  simp [allowed, survives, sumDegree, weight]

/-- A monomial index identifies its combined exponent and its fiber factors. -/
abbrev ModelIndex (r : ℕ) (p q : ℤ) :=
  Σ m : ι →₀ ℕ, ↥(allowed d r p q m)


variable [DecidableEq ι]

theorem erase_allowed {r : ℕ} {p q : ℤ} {m : ι →₀ ℕ} {s : Finset ι}
    (hS : s ∈ allowed d r p q m) {i : ι} (hi : i ∈ active d r m) (hin : i ∈ s) :
    s.erase i ∈ allowed d r (p+length r) (q+1-length r) m := by
  have he := ((mem_active d r m i).mp hi).2
  obtain ⟨hr, hsub, hq, hp⟩ := hS
  have hsum := Finset.sum_erase_add s (fun i => (d i : ℤ)) hin
  have hcard := Finset.card_erase_add_one hin
  refine ⟨hr, (Finset.erase_subset _ _).trans hsub, ?_, ?_⟩
  · change sumDegree d (s.erase i) + (d i : ℤ) = sumDegree d s at hsum
    omega
  · omega

def fiberIndicator (s : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

theorem fiberIndicator_apply (s : Finset ι) (i : ι) :
    fiberIndicator s i = if i ∈ s then 1 else 0 := by
  classical
  simp [fiberIndicator, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem fiberIndicator_le (s : Finset ι) (m : ι →₀ ℕ) :
    fiberIndicator s ≤ m ↔ s ⊆ m.support := by
  constructor
  · intro h i hi
    have := h i
    rw [fiberIndicator_apply, ite_eq_left hi] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro h i
    rw [fiberIndicator_apply]
    split_ifs with hi
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (h hi))
    · exact Nat.zero_le _

omit [DecidableEq ι] in
theorem weight_eq (m : ι →₀ ℕ) :
    weight d m = Finsupp.weight (fun i => (d i : ℤ)+1) m := by
  simp only [Finsupp.weight_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [DecidableEq ι] in
theorem weight_add (m n : ι →₀ ℕ) :
    weight d (m+n) = weight d m + weight d n := by
  simp only [weight_eq, map_add]

omit [DecidableEq ι] in
theorem weight_indicator (s : Finset ι) :
    weight d (fiberIndicator s) = sumDegree d s + s.card := by
  simp [weight_eq, fiberIndicator, map_sum, Finsupp.weight_single, sumDegree, Finset.sum_add_distrib]

/-- On page two a model basis monomial consists of an ordinary polynomial
monomial of degree `p` and a squarefree fiber product of degree `q`. -/
def initialIndices (hpos : ∀ i, 0 < d i) (p q : ℤ) :
    ModelIndex d 0 p q ≃ ({e : ι →₀ ℕ // weight d e = p} ×
      {s : Finset ι // sumDegree d s = q}) where
  toFun i := ((⟨i.1 - fiberIndicator i.2.val, by
    obtain ⟨_, hs, hq, hp⟩ := i.2.property
    have hle := (fiberIndicator_le i.2.val i.1).mpr hs
    have he := weight_add d (i.1 - fiberIndicator i.2.val) (fiberIndicator i.2.val)
    rw [tsub_add_cancel_of_le hle, weight_indicator] at he
    exact by omega⟩),
    ⟨i.2.val, i.2.property.2.2.1⟩)
  invFun z := ⟨z.1.val + fiberIndicator z.2.val, ⟨z.2.val, by
    have hle : fiberIndicator z.2.val ≤ z.1.val + fiberIndicator z.2.val :=
      le_add_of_nonneg_left zero_le
    refine ⟨fun i _ => by unfold length; have := hpos i; omega,
      (fiberIndicator_le _ _).mp hle, z.2.property, ?_⟩
    rw [weight_add, z.1.property, weight_indicator, z.2.property, add_assoc]⟩⟩
  left_inv i := by
    have he : i.1 - fiberIndicator i.2.val + fiberIndicator i.2.val = i.1 :=
      tsub_add_cancel_of_le ((fiberIndicator_le _ _).mpr i.2.property.2.1)
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq (fun s => ?_)).mpr
    · rfl
    · change s ∈ allowed d 0 p q (i.1 - fiberIndicator i.2.val + fiberIndicator i.2.val) ↔
        s ∈ allowed d 0 p q i.1
      rw [he]
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      exact add_tsub_cancel_right _ _
    · rfl

theorem baseWeight_zero (e : ι →₀ ℕ) (h : weight d e = 0) : e = 0 := by
  by_contra he
  have hsurv : survives d 0 e := by
    intro i hi
    unfold length
    -- The only possible issue at page two is a degree-zero generator.
    have hw : ((d i : ℤ)+1) * (e i : ℤ) ≤ weight d e := by
      unfold weight Finsupp.sum
      exact Finset.single_le_sum (f := fun j => ((d j : ℤ)+1) * (e j : ℤ))
        (fun _ _ => by positivity) hi
    have hn : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hw₀ : 0 < ((d i : ℤ)+1) * (e i : ℤ) := by positivity
    omega
  have hw := weight_ge_length d 0 he hsurv
  have hl : length 0 = 2 := rfl
  omega

@[instance_reducible] private def fiberZeroUnique (hpos : ∀ i, 0 < d i) :
    Unique {s : Finset ι // sumDegree d s = 0} where
  default := ⟨∅, by simp [sumDegree]⟩
  uniq s := by
    apply Subtype.ext
    have hc := card_le_sumDegree d hpos s.val
    rw [s.property] at hc
    exact Finset.card_eq_zero.mp (by omega)

@[instance_reducible] private def baseZeroUnique : Unique {e : ι →₀ ℕ // weight d e = 0} where
  default := ⟨0, by simp [weight, Finsupp.sum]⟩
  uniq e := Subtype.ext (baseWeight_zero d e.val e.property)

/-- Basis index for the bottom row, identified with its polynomial exponents. -/
def initialBaseIndices (hpos : ∀ i, 0 < d i) (p : ℤ) :
    ModelIndex d 0 p 0 ≃ {e : ι →₀ ℕ // weight d e = p} :=
  letI := fiberZeroUnique d hpos
  (initialIndices d hpos p 0).trans (Equiv.prodUnique _ _)

/-- Basis index for the left column, identified with its squarefree subsets. -/
def initialFiberIndices (hpos : ∀ i, 0 < d i) (q : ℤ) :
    ModelIndex d 0 0 q ≃ {s : Finset ι // sumDegree d s = q} :=
  letI := baseZeroUnique d
  (initialIndices d hpos 0 q).trans (Equiv.uniqueProd _ _)
/-- The inclusion of a surviving index leaves both exponents and fiber
factors intact. -/
def previousIndex {r : ℕ} {p q : ℤ} (a : ModelIndex d (r+1) p q) :
    ModelIndex d r p q :=
  ⟨a.1, ⟨a.2.val, (survives_succ d r a.1).mp a.2.property.1 |>.1,
    a.2.property.2⟩⟩

/-- A differential term replaces precisely the active fiber factor at
the chosen index by its corresponding base factor. -/
def replaceFactor {r : ℕ} {p q : ℤ} (a : ModelIndex d r p q)
    (i : ↥(active d r a.1 ∩ a.2.val)) :
    ModelIndex d r (p+length r) (q+1-length r) :=
  ⟨a.1, ⟨a.2.val.erase i, erase_allowed d a.2.property
    (Finset.mem_inter.mp i.property).1 (Finset.mem_inter.mp i.property).2⟩⟩


/-- The empty monomial at the origin on every page. -/
def emptyIndex (r : ℕ) : ModelIndex d r 0 0 :=
  ⟨0, ⟨∅, empty_allowed d r⟩⟩

def baseFactors (m : ι →₀ ℕ) (s : Finset ι) : Multiset ι :=
  (m - fiberIndicator s).toMultiset

section Fold

variable {I A : Type*} [DecidableEq I]
variable (op : A → A → A) [Std.Commutative op] [Std.Associative op]

/-- Multiply the polynomial factors with their multiplicities, then the
distinct fiber factors. The seed is the value of the empty product. -/
def foldMonomial (base fiber : I → A) (seed : A) (m : I →₀ ℕ) (s : Finset I) : A :=
  (s.val.map fiber).fold op (((baseFactors m s).map base).fold op seed)

end Fold

/-- The model with its canonical basis on each page and the maps needed
for comparisons. -/
structure ModelData where
  pages : Pages.{0,u} F₂
  basis : ∀ r p q, Module.Basis (ModelIndex d r p q) F₂ (pages.term r p q)
  outgoing_basis : ∀ r p q (a : ModelIndex d r p q),
    pages.outgoing r p q (basis r p q a) =
      ∑ i ∈ (active d r a.1 ∩ a.2.val).attach,
        basis r (p + length r) (q + 1 - length r) (replaceFactor d a i)
  cycleSection : ∀ r p q, pages.term (r+1) p q →ₗ[F₂] pages.Cycles r p q
  cycleSection_next : ∀ r p q x, pages.next r p q (cycleSection r p q x) = x
  cycleSection_basis : ∀ r p q (a : ModelIndex d (r+1) p q),
    (cycleSection r p q (basis (r+1) p q a)).val = basis r p q (previousIndex d a)
  initialTensor : (∀ i, 0 < d i) → ∀ p q : ℤ,
    (pages.term 0 p 0 ⊗[F₂] pages.term 0 0 q) ≃ₗ[F₂] pages.term 0 p q
  initialTensor_basis : ∀ (hpos : ∀ i, 0 < d i) p q
      (a : ModelIndex d 0 p 0) (b : ModelIndex d 0 0 q),
    initialTensor hpos p q (basis 0 p 0 a ⊗ₜ[F₂] basis 0 0 q b) =
      basis 0 p q ((initialIndices d hpos p q).symm
        (initialBaseIndices d hpos p a, initialFiberIndices d hpos q b))
  stableUnit : (∀ i, 0 < d i) → ∀ r, F₂ ≃ₗ[F₂] pages.term r 0 0
  unit_basis : ∀ hpos r, stableUnit hpos r 1 = basis r 0 0 (emptyIndex d r)
  stableZero : (∀ i, 0 < d i) → ∀ r p q,
    p + 2 * q < length r → (p ≠ 0 ∨ q ≠ 0) → Subsingleton (pages.term r p q)

/-- The degrees and survivor bounds of the factors in a monomial. -/
def FactorDegrees : Prop :=
  (∀ r p q (a : ModelIndex d r p q),
    ((baseFactors a.1 a.2.val).map (fun i => (d i : ℤ) + 1)).sum = p ∧
    (a.2.val.val.map (fun i => (d i : ℤ))).sum = q) ∧
  (∀ r p q (a : ModelIndex d (r+1) p q),
    (∀ i ∈ baseFactors a.1 a.2.val, length r < (d i : ℤ) + 1) ∧
    (∀ i ∈ a.2.val, length r < (d i : ℤ) + 1))

/-- An additive comparison is determined by basis maps that commute with the
differential and send the survivor section to the required successor. -/
def BasisComparison (M : ModelData d) : Prop :=
  ∀ (E : Pages.{0,u} F₂) (f : ∀ r p q, M.pages.term r p q →ₗ[F₂] E.term r p q),
  (∀ r p q a b (i : ModelIndex d r p q),
    E.d r p q a b (f r p q (M.basis r p q i)) =
      f r a b (M.pages.d r p q a b (M.basis r p q i))) →
  (∀ r p q (i : ModelIndex d (r+1) p q) (y : E.Cycles r p q),
    y.val = f r p q (M.cycleSection r p q (M.basis (r+1) p q i)).val →
    E.next r p q y = f (r+1) p q (M.basis (r+1) p q i)) →
  ∃ c : Comparison M.pages E, c.app = f

namespace Expected

def model_type := ∀ {ι : Type u} [DecidableEq ι] (d : ι → ℕ), ModelData d

def factorDegrees : Prop := ∀ {ι : Type u} [DecidableEq ι] (d : ι → ℕ), FactorDegrees d

def basisComparison : Prop :=
  ∀ {ι : Type u} [DecidableEq ι] (d : ι → ℕ) (M : ModelData d), BasisComparison d M

def foldMonomialDerivative : Prop :=
  ∀ {I : Type u} {A : Type v} [DecidableEq I] [AddCommMonoid A]
    (op : A → A → A) [Std.Commutative op] [Std.Associative op] (D : A →+ A),
    (∀ a b, D (op a b) = op (D a) b + op a (D b)) →
    (∀ a, op 0 a = 0) →
    (∀ a b c, op a (b+c) = op a b + op a c) →
    ∀ (base fiber : I → A) (seed : A), D seed = 0 →
    ∀ (m : I →₀ ℕ) (s active : Finset I), s ⊆ m.support →
    (∀ i, D (base i) = 0) →
    (∀ i ∈ s, D (fiber i) = if i ∈ active then base i else 0) →
    D (foldMonomial op base fiber seed m s) =
      ∑ i ∈ active ∩ s, foldMonomial op base fiber seed m (s.erase i)

end Expected
end JointGeometry.TransgressiveComparisonModel.Koszul
