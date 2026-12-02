import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks

/-! Common prime-linear, affine, and solution-lifting data. -/

namespace TopicsUA.CSP.Affine

open UniversalAlgebra
open scoped BigOperators

universe u v

namespace PrimeSpace

def ValidArity (P : PrimeSpace) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1

/-- Sum the input vectors separately in each prime block. -/
def sumInputs (P : PrimeSpace) {m : ℕ} (a : Fin m → P.Point) : P.Point :=
  fun p i => ∑ j, a j p i

/-- The unit vector supported on one scalar coordinate. -/
def unit (P : PrimeSpace) (c : P.Coordinate) : P.Point :=
  Pi.single c.1 (Pi.single c.2 1)

@[simp]
theorem unit_apply (P : PrimeSpace) (c : P.Coordinate) : P.unit c c.1 c.2 = 1 := by
  simp [unit]

theorem unit_eq_zero_of_ne_prime (P : PrimeSpace) (c : P.Coordinate)
    (p : P.primes) (h : p ≠ c.1) : P.unit c p = 0 := by
  exact Pi.single_eq_of_ne h _

theorem unit_eq_zero_of_ne_coordinate (P : PrimeSpace) (c : P.Coordinate)
    (i : Fin (P.dimension c.1)) (h : i ≠ c.2) : P.unit c c.1 i = 0 := by
  simp [unit, Pi.single_eq_of_ne h]

theorem subsingleton_point_iff (P : PrimeSpace) :
    Subsingleton P.Point ↔ ∀ p : P.primes, P.dimension p = 0 := by
  constructor
  · intro h p
    by_contra hdim
    let i : Fin (P.dimension p) := ⟨0, Nat.pos_of_ne_zero hdim⟩
    let c : P.Coordinate := ⟨p, i⟩
    have heq := congrArg (fun a : P.Point => a p i) (h.elim (P.unit c) 0)
    exact one_ne_zero ((P.unit_apply c).symm.trans heq)
  · intro h
    refine ⟨fun a b => ?_⟩
    funext p i
    have hlt : i.val < 0 := calc
      i.val < P.dimension p := i.isLt
      _ = 0 := h p
    exact (Nat.not_lt_zero _ hlt).elim

end PrimeSpace

namespace PrimeLinearSpace

variable {m : ℕ} (P : PrimeLinearSpace m)

/-- Interpret the designated operation by the sum on the prime-space product. -/
def algebra : Algebra (OperationIdentitiesSpec.signature m) P.Point where
  op _ := P.toPrimeSpace.sumInputs

private theorem cast_arity_sub_one (p : P.primes) (i : Fin (P.dimension p)) :
    ((m - 1 : ℕ) : P.Scalar p) = 0 :=
  (ZMod.natCast_eq_zero_iff (m - 1) p.val).mpr
    (P.validArity.2 p (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)))

private theorem sum_oneException (i : Fin m) (x y : P.Point) :
    P.toPrimeSpace.sumInputs (oneException i x y) = y := by
  funext p j
  change (∑ k : Fin m, oneException i x y k p j) = y p j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∀ k ∈ (Finset.univ : Finset (Fin m)).erase i,
      oneException i x y k p j = x p j := by
    intro k hk
    simp [oneException, Finset.ne_of_mem_erase hk]
  have he : oneException i x y i p j = y p j := by simp [oneException]
  rw [Finset.sum_congr rfl h, he]
  simp only [Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, P.cast_arity_sub_one p j, zero_mul, add_zero]

/-- The designated sum has the special WNU identities used by the ambient algebras. -/
theorem isSpecialWNU : IsSpecialWNU (P.toPrimeSpace.sumInputs (m := m)) := by
  have hm := P.validArity.1
  refine ⟨⟨by omega, ⟨by omega, ?_⟩, ?_⟩, ?_⟩
  · intro x
    let i : Fin m := ⟨0, by omega⟩
    have h : oneException i x x = fun _ => x := by
      funext k
      simp [oneException]
    simpa only [h] using P.sum_oneException i x x
  · intro x y i j
    exact (P.sum_oneException i x y).trans (P.sum_oneException j x y).symm
  · intro i x y
    exact P.sum_oneException i x _

end PrimeLinearSpace

def IsPrimeLinear {m : ℕ} {D : Type u}
    (A : Algebra (OperationIdentitiesSpec.signature m) D) : Prop :=
  ∃ P : PrimeLinearSpace m, Nonempty (AlgIso A P.algebra)

namespace AffineSubset

def points {P : PrimeSpace} (E : AffineSubset P) : Set P.Point :=
  {a | ∀ p : P.primes, a p - E.base p ∈ E.direction p}

noncomputable def codimension {P : PrimeSpace} (E : AffineSubset P) : ℕ :=
  ∑ p : P.primes, (P.dimension p - Module.finrank (P.Scalar p) (E.direction p))

end AffineSubset

def IsAffine {P : PrimeSpace} (R : Set P.Point) : Prop :=
  ∃ E : AffineSubset P, E.points = R

def IsAffineOfCodimension {P : PrimeSpace} (R : Set P.Point) (d : ℕ) : Prop :=
  ∃ E : AffineSubset P, E.points = R ∧ E.codimension = d

def Equation.points {P : PrimeSpace} (e : Equation P) : Set P.Point :=
  match e with
  | .linear p f _ b => {a | f (a p) = b}
  | .identity => Set.univ
  | .contradiction => ∅

namespace LinearQuotient

variable {m : ℕ} {D : Type u} {A : Algebra (OperationIdentitiesSpec.signature m) D}

/-- The original class map, expressed in the chosen prime-space coordinates. -/
def map (Q : LinearQuotient A) : Hom A Q.space.algebra :=
  show Hom A Q.space.algebraSpec from
    Q.coordinateIso.toHom.comp Q.congruence.quotientMap

theorem map_surjective (Q : LinearQuotient A) : Function.Surjective Q.map :=
  Q.coordinateIso.toEquiv.surjective.comp Q.congruence.quotientMap_surjective

@[simp]
theorem map_eq_iff (Q : LinearQuotient A) (a b : D) :
    Q.map a = Q.map b ↔ Q.congruence a b :=
  Q.coordinateIso.toEquiv.injective.eq_iff.trans (Q.congruence.quotientMap_eq_iff a b)

end LinearQuotient

namespace ParameterFamily

variable {m : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

/-- Parameters whose prescribed quotient values are attained by an original solution. -/
def liftingSet (F : ParameterFamily A) (I : TableInstance D) : Set F.space.Point :=
  {b | ∃ a ∈ I.solutions, ∀ x, (F.quotients x).map (a x) = F.parametrization b x}

/-- Parameters attained by a solution when the selected occurrence is replaced by
an enlarged table and the additional coordinate is fixed to `value`. -/
def liftingSetAt (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    {p : ℕ} (R : Set (ScopeTuple D (I.table k).scope × ZMod p)) (value : ZMod p) :
    Set F.space.Point :=
  {b | ∃ a : I.Assignment,
    (∀ j : I.Index, j ≠ k → (I.table j).holds a) ∧
    ((fun i : (I.table k).scope => a i.val), value) ∈ R ∧
    ∀ x, (F.quotients x).map (a x) = F.parametrization b x}

/-- Parameters paired with each extra-coordinate value attained by a lift. -/
def liftingRelation (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    {p : ℕ} (R : Set (ScopeTuple D (I.table k).scope × ZMod p)) :
    Set (F.space.Point × ZMod p) :=
  {bc | bc.1 ∈ F.liftingSetAt I k R bc.2}

/-- The original lifting set is proper, and each simultaneous replacement of an
occurrence by all its strict compatible weakenings has full lifting set. -/
def MinimallyDeficient [∀ x, Finite (D x)] (F : ParameterFamily A) (I : TableInstance D) : Prop :=
  F.liftingSet I ≠ Set.univ ∧
    ∀ k : I.Index, F.liftingSet (I.replaceByWeakenings A k) = Set.univ

theorem mem_liftingSet_iff_fiber_solvable
    (F : ParameterFamily A) (I : TableInstance D) (b : F.space.Point) :
    b ∈ F.liftingSet I ↔
      (I.cap fun x => {a | (F.quotients x).map a = F.parametrization b x}).Solvable := by
  rw [I.cap_solvable_iff]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, ha, hb⟩, fun ⟨a, ha, hb⟩ => ⟨a, ha, hb⟩⟩

end ParameterFamily

end TopicsUA.CSP.Affine
