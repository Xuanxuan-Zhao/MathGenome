import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.RegularKoszul
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FiltrationData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_01
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
universe u
namespace JointExpansions.AN19.Filtered
open CategoryTheory TopologicalSpace FourVolumes.AN05 OperatorSpec
set_option maxHeartbeats 800000

structure Order (D : Type u) [Ring D] where
  F : ℤ → AddSubgroup D
  mono : Monotone F
  low : ∀ k, k < 0 → ∀ a ∈ F k, a = 0
  exh : ∀ a, ∃ k, a ∈ F k
  unit : 1 ∈ F 0
  mul : ∀ {i j a b}, a ∈ F i → b ∈ F j → a*b ∈ F (i+j)
  drop : ∀ (i j : ℕ) (a b : D), a ∈ F i → b ∈ F j → a*b-b*a ∈ F (i+j-1)

variable {D : Type u} [Ring D] (B : Order D)

def rees : Subring (Polynomial D) where
  carrier := {p | ∀ n : ℕ, p.coeff n ∈ B.F n}
  zero_mem' n := by simp
  add_mem' h g n := by rw [Polynomial.coeff_add]; exact (B.F _).add_mem (h n) (g n)
  neg_mem' h n := by rw [Polynomial.coeff_neg]; exact (B.F _).neg_mem (h n)
  one_mem' n := by
    cases n
    · simpa using B.unit
    · simp [Polynomial.coeff_one]
  mul_mem' h g n := by
    rw [Polynomial.coeff_mul]
    apply AddSubgroup.sum_mem
    rintro ⟨i,j⟩ hij
    have t : i+j = n := Finset.mem_antidiagonal.mp hij
    rw [← t, Nat.cast_add]
    exact B.mul (h i) (g j)

def lower : Ideal ↥(rees B) where
  carrier := {p | ∀ n : ℕ, p.val.coeff n ∈ B.F (n-1)}
  zero_mem' n := by change (0 : Polynomial D).coeff n ∈ _; simp
  add_mem' {a b} h g n := by
    change (a.val+b.val).coeff n ∈ _
    rw [Polynomial.coeff_add]
    exact (B.F _).add_mem (h n) (g n)
  smul_mem' a b h n := by
    change (a.val*b.val).coeff n ∈ _
    rw [Polynomial.coeff_mul]
    apply AddSubgroup.sum_mem
    rintro ⟨i,j⟩ hij
    have t : i+j = n := Finset.mem_antidiagonal.mp hij
    rw [show (n:ℤ)-1 = i+((j:ℤ)-1) by omega]
    exact B.mul (a.property i) (h j)

instance : (lower B).IsTwoSided where
  mul_mem_of_left {a} b h n := by
    change (a.val*b.val).coeff n ∈ _
    rw [Polynomial.coeff_mul]
    apply AddSubgroup.sum_mem
    rintro ⟨i,j⟩ hij
    have t : i+j = n := Finset.mem_antidiagonal.mp hij
    rw [show (n:ℤ)-1 = (i:ℤ)-1+j by omega]
    exact B.mul (h i) (b.property j)

abbrev Gr := ↥(rees B) ⧸ lower B

instance grComm : CommRing (Gr B) where
  __ := (inferInstance : Ring (Gr B))
  mul_comm a b := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    intro n
    change (x.val*y.val-y.val*x.val).coeff n ∈ _
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun ij => y.val.coeff ij.1 * x.val.coeff ij.2), ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    rintro ⟨i,j⟩ hij
    have t : i+j = n := Finset.mem_antidiagonal.mp hij
    rw [← t, Nat.cast_add]
    exact B.drop i j _ _ (x.property i) (y.property j)

open Classical in
def top (k : ℤ) (a : D) : Gr B :=
  if h : 0 ≤ k ∧ a ∈ B.F k then
    Ideal.Quotient.mk _ ⟨Polynomial.monomial k.toNat a, by
      intro n
      rw [Polynomial.coeff_monomial]
      split
      · rw [show (n:ℤ) = k by omega]; exact h.2
      · exact (B.F _).zero_mem⟩
  else 0

def proj (k : ℤ) (y : Gr B) : Gr B :=
  top B k ((Ideal.Quotient.mk_surjective y).choose.val.coeff k.toNat)

structure Term where
  M : Type u
  [addM : AddCommGroup M]
  [modM : Module D M]
  N : Type u
  [addN : AddCommGroup N]
  [modN : Module (Gr B) N]
  right : D → M →ₗ[D] M
  F : ℤ → AddSubgroup M
  sym : ℤ → M → N
  part : ℤ → N → N

attribute [instance] Term.addM Term.addN Term.modM Term.modN
def base : Term B where
  M := D
  N := Gr B
  right := LinearMap.mulRight D
  F := B.F
  sym := top B
  part := proj B

def voidTerm : Term B where
  M := Fin 0 → D
  N := Fin 0 → Gr B
  right _ := 0
  F _ := ⊥
  sym _ _ := 0
  part _ _ := 0

variable {B}
def join (A C : Term B) (d : ℤ) : Term B where
  M := A.M × C.M
  N := A.N × C.N
  right a := (A.right a).prodMap (C.right a)
  F k := (A.F k).prod (C.F (k-d))
  sym k x := (A.sym k x.1, C.sym (k-d) x.2)
  part k y := (A.part k y.1, C.part (k-d) y.2)

structure Arrow (A C : Term B) where
  f : A.M →ₗ[D] C.M
  g : A.N →ₗ[Gr B] C.N

variable (B)
structure Chain where
  pos : ℕ → Term B
  first : Arrow (pos 0) (base B)
  higher : ∀ n, Arrow (pos (n+1)) (pos n)

def start : Chain B where
  pos _ := voidTerm B
  first := ⟨0,0⟩
  higher _ := ⟨0,0⟩

abbrev Op := ℕ × D
variable {B}
def extend (C : Chain B) (p : Op (D := D)) : Chain B where
  pos
    | 0 => join (C.pos 0) (base B) p.1
    | n+1 => join (C.pos (n+1)) (C.pos n) p.1
  first := ⟨C.first.f.coprod ((base B).right p.2),
    C.first.g.coprod (top B p.1 p.2 • LinearMap.id)⟩
  higher
    | 0 => ⟨((C.higher 0).f.coprod ((C.pos 0).right p.2)).prod
        (LinearMap.coprod 0 (-C.first.f)),
      ((C.higher 0).g.coprod (top B p.1 p.2 • LinearMap.id)).prod
        (LinearMap.coprod 0 (-C.first.g))⟩
    | n+1 => ⟨((C.higher (n+1)).f.coprod ((C.pos (n+1)).right p.2)).prod
        (LinearMap.coprod 0 (-(C.higher n).f)),
      ((C.higher (n+1)).g.coprod (top B p.1 p.2 • LinearMap.id)).prod
        (LinearMap.coprod 0 (-(C.higher n).g))⟩

def graded (C : Chain B) : Koszul.Data (Gr B) where
  pos n := (C.pos n).N
  first := C.first.g
  higher n := (C.higher n).g

variable (B)
abbrev Ops (D : Type u) := List (ℕ × D)
def chain (s : Ops D) := s.foldl extend (start B)
def syms (s : Ops D) := s.map fun p => top B p.1 p.2
def leftIdeal (s : Ops D) := Submodule.span D (Set.range (fun p : {p // p ∈ s} => p.val.2))

variable {B}
def compatible {A C : Term B} (f : Arrow A C) : Prop :=
  ∀ k, ∀ x ∈ A.F k, f.f x ∈ C.F k ∧ C.sym k (f.f x) = f.g (A.sym k x)

def resolution (B : Order D) (s : Ops D) : Prop :=
  let C := chain B s
  graded C = Koszul.complex (syms B s) ∧
  (∀ n, Module.Free D (C.pos n).M) ∧
  compatible C.first ∧ (∀ n, compatible (C.higher n)) ∧
  LinearMap.range C.first.f = leftIdeal s ∧
  (∀ y, C.first.f ((C.higher 0).f y) = 0) ∧
  (∀ n y, (C.higher n).f ((C.higher (n+1)).f y) = 0) ∧
  (∀ x, C.first.f x = 0 → ∃ y, (C.higher 0).f y = x) ∧
  (∀ n x, (C.higher n).f x = 0 → ∃ y, (C.higher (n+1)).f y = x) ∧
  (∀ k, ∀ a ∈ B.F k, a ∈ leftIdeal s → ∃ x ∈ (C.pos 0).F k, C.first.f x = a) ∧
  -- Kernel of gr D → gr(D/I) in each degree, with the induced quotient filtration.
  (∀ k, ∀ a ∈ B.F k, top B k a ∈ Koszul.symbols (syms B s) ↔
    ∃ b ∈ leftIdeal s, a-b ∈ B.F (k-1))

def statement (B : Order D) : Prop :=
  ∀ s : Ops D, (∀ p ∈ s, p.2 ∈ B.F p.1) →
    (∀ p ∈ s, ∀ q ∈ s, Commute p.2 q.2) →
    Koszul.regular (syms B s) → resolution B s

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A) (x : X)
abbrev St := ↥((operatorPresheaf O).stalk x)

def localOrder (k : ℤ) (a : St O x) : Prop :=
  ∃ (U : Opens X) (h : x ∈ U) (P : operators O U), P ∈ filtration O U k ∧
    (operatorPresheaf O).germ U x h P = a

/-- Use the Rees presentation of the symbol ring, degreewise identified
with holomorphic polynomials by D05-01. Exactness is stalkwise. -/
def expected : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A) (x : X),
    ∃ B : Order (St O x), (∀ k a, a ∈ B.F k ↔ localOrder O x k a) ∧ statement B

end JointExpansions.AN19.Filtered
