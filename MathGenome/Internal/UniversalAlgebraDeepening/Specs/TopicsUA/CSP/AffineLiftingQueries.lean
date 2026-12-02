import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.DomainChoiceCompatibility
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Domains.StructuralAlternatives
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.LinkedComponents
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.PreservedTables
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.MembershipQueries
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.List.NodupEquivFin
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization

namespace TopicsUA.CSP.Affine.LiftingQueriesSpec

open UniversalAlgebra
open scoped BigOperators

universe u v

section Domains

variable {m : ℕ} {D : Type u} [Finite D] (w : (Fin m → D) → D)

/-- All nonlinear reductions relevant to the affine stage have been exhausted. -/
def NonlinearFree : Prop :=
  let A := OperationIdentitiesSpec.algebra w
  CentersSpec.noProperBinaryAbsorber A ∧ CentersSpec.noProperCenter A () ∧
    ∀ (θ : Congruence A) (C : Set D),
      ¬ Strong.StepsSpec.isStep () (.PC θ) C Set.univ

def leastQuotient : Prop :=
  ∀ {m : ℕ} {D : Type u} [Finite D] [Nonempty D] (w : (Fin m → D) → D),
    3 ≤ m → OperationIdentitiesSpec.specialWNU w → NonlinearFree w →
    ∃ Q : LinearQuotient (OperationIdentitiesSpec.algebra w),
      Q.congruence = LeastLinearQuotientSpec.leastLinearCongruence w ∧
      (Nontrivial D → Nontrivial Q.space.Point)

end Domains

/-- Data stored for one domain of the fixed template. The list stores the
coordinates of each element and allows a finite search for a representative. -/
structure QuotientData (m : ℕ) (D : Type u) where
  space : PrimeLinearSpace m
  defaultElement : D
  entries : List (D × space.Point)

namespace QuotientData

variable {m : ℕ} {D : Type u} [DecidableEq D]

def value (data : QuotientData m D) (a : D) : data.space.Point :=
  ((data.entries.find? fun e => e.1 == a).map Prod.snd).getD 0

def representative (data : QuotientData m D) (b : data.space.Point) : D :=
  ((data.entries.find? fun e => decide (data.value e.1 = b)).map Prod.fst).getD data.defaultElement

/-- The stored map realizes the least kernel and is onto its displayed
coordinate space. In particular, a singleton domain has a trivial space. -/
structure Valid (w : (Fin m → D) → D) (data : QuotientData m D) : Prop where
  preserves : ∀ a, data.value (w a) = BasicSpec.sumInputs data.space.toPrimeSpace
    (fun i => data.value (a i))
  covers : ∀ b, ∃ e ∈ data.entries, data.value e.1 = b
  kernel : ∀ a b, data.value a = data.value b ↔ LeastLinearQuotientSpec.leastLinearCongruence w a b
  nontrivial : Nontrivial D ↔ Nontrivial data.space.Point

private theorem representative_value (data : QuotientData m D) (w : (Fin m → D) → D)
    (valid : data.Valid w) (b : data.space.Point) : data.value (data.representative b) = b := by
  unfold representative
  cases h : data.entries.find? (fun e => decide (data.value e.1 = b)) with
  | some e =>
    change data.value e.1 = b
    have h' := List.find?_some h
    exact decide_eq_true_eq.mp h'
  | none =>
    obtain ⟨e, he, hv⟩ := valid.covers b
    have hn := List.find?_eq_none.mp h e he
    simp [hv] at hn

/-- Turn the stored data into the shared quotient interface. The inverse uses
the representative search in the same table. -/
def toLinearQuotient (data : QuotientData m D) (w : (Fin m → D) → D)
    (valid : data.Valid w) : LinearQuotient (OperationIdentitiesSpec.algebra w) :=
  let f : Hom (OperationIdentitiesSpec.algebra w) data.space.algebraSpec :=
    ⟨data.value, fun _ a => valid.preserves a⟩
  let θ := f.ker
  let g := θ.quotientLift f (fun _ _ h => h)
  ⟨θ, data.space, {
    toEquiv := {
      toFun := g
      invFun := fun b => θ.quotientMap (data.representative b)
      left_inv := by
        intro q
        refine Quotient.inductionOn q fun a => ?_
        apply Quotient.sound
        exact representative_value data w valid (data.value a)
      right_inv := representative_value data w valid }
    map_op' := g.map_op' }⟩

end QuotientData

/-- The domain of a fixed operation restricted to a subuniverse. -/
def domainOp {m : ℕ} {D : Type u} (w : (Fin m → D) → D) (U : Finset D)
    (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set D)) : (Fin m → ↥U) → ↥U :=
  fun a => ⟨w (fun i => (a i).val), hU () _ (fun i => (a i).property)⟩

abbrev QuotientDictionary (m : ℕ) (D : Type u) :=
  List (Σ U : Finset D, QuotientData m ↥U)

def lookupQuotient {m : ℕ} {D : Type u} [DecidableEq D] (data : QuotientDictionary m D)
    (U : Finset D) : Option (QuotientData m ↥U) :=
  data.findSome? fun e => if h : e.1 = U then some (h ▸ e.2) else none

/-- All eligible domains of a fixed template have a checked lookup entry.
The runtime lookup operates on the stored list, independently of how the
fixed finite dictionary was filled. -/
def quotientDictionaryCorrect : Prop :=
  ∀ {m : ℕ} {D : Type u} [Fintype D] [DecidableEq D] (w : (Fin m → D) → D),
    3 ≤ m → ∃ data : QuotientDictionary m D, ∀ (U : Finset D)
      (hU : IsSubuniverse (OperationIdentitiesSpec.algebra w) (U : Set D)),
    U.Nonempty → OperationIdentitiesSpec.specialWNU (domainOp w U hU) →
    NonlinearFree (domainOp w U hU) →
    ∃ entry, lookupQuotient data U = some entry ∧ entry.Valid (domainOp w U hU)

def storedQuotientCorrect : Prop :=
  ∀ {m : ℕ} {D : Type u} [DecidableEq D] (w : (Fin m → D) → D)
    (entry : QuotientData m D) (valid : entry.Valid w),
    let Q := entry.toLinearQuotient w valid
    Q.congruence = LeastLinearQuotientSpec.leastLinearCongruence w ∧
    (∀ a : D, BasicSpec.quotientMap Q a = entry.value a) ∧
    (Nontrivial D ↔ Nontrivial Q.space.Point)

section Affine

/-- The original coordinates retained in a specified prime block. -/
def blockCoordinates (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes) :
    Finset (Fin (P.dimension p)) :=
  Finset.univ.filter fun i => (⟨p, i⟩ : P.Coordinate) ∈ s

/-- The selected coordinates, ordered as in the original space within each prime. -/
abbrev projectionSpace (P : PrimeSpace) (s : Finset P.Coordinate) : PrimeSpace :=
  ⟨P.primes, P.isPrime, fun p => (blockCoordinates P s p).card⟩

def project {P : PrimeSpace} (s : Finset P.Coordinate) (x : P.Point) :
    (projectionSpace P s).Point :=
  fun p i => x p ((blockCoordinates P s p).orderEmbOfFin rfl i)

abbrev selectIndex (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes) :=
  (blockCoordinates P s p).orderIsoOfFin rfl

def blockProject (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes) :
    P.Block p →ₗ[P.Scalar p] (projectionSpace P s).Block p where
  toFun x i := x (selectIndex P s p i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def blockExtend (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes) :
    (projectionSpace P s).Block p →ₗ[P.Scalar p] P.Block p where
  toFun x i := if h : i ∈ blockCoordinates P s p then x ((selectIndex P s p).symm ⟨i, h⟩) else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ blockCoordinates P s p <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ blockCoordinates P s p <;> simp [h]

def projectedImage {P : PrimeSpace} (E : Set P.Point) (s : Finset P.Coordinate) :
    Set (projectionSpace P s).Point :=
  project s '' E

/-- A finite system of primewise affine equations. -/
def systemPoints {P : PrimeSpace} (rows : List (Equation P)) : Set P.Point :=
  {x | ∀ e ∈ rows, x ∈ BasicSpec.equationPoints e}

/-- A Gaussian elimination chart records free coordinates and the affine expressions
in those coordinates for every ambient scalar. Its prime blocks are those of the
ambient space, including blocks with zero remaining free coordinates. -/
structure Chart (P : PrimeSpace) where
  free : Finset P.Coordinate
  base : P.Point
  linear (p : P.primes) :
    (projectionSpace P free).Block p →ₗ[P.Scalar p] P.Block p

def Chart.point {P : PrimeSpace} (C : Chart P) (t : (projectionSpace P C.free).Point) :
    P.Point :=
  fun p => C.base p + C.linear p (t p)

/-- Selecting coordinates preserves the valid common arity. -/
abbrev selectLinear {m : ℕ} (P : PrimeLinearSpace m) (s : Finset P.Coordinate) :
    PrimeLinearSpace m :=
  ⟨projectionSpace P.toPrimeSpace s, P.validArity.1, fun p hp =>
    P.validArity.2 p (by
      have h : (blockCoordinates P.toPrimeSpace s p).card ≤ P.dimension p := by
        simpa using Finset.card_le_univ (blockCoordinates P.toPrimeSpace s p)
      change (blockCoordinates P.toPrimeSpace s p).card ≠ 0 at hp
      omega)⟩

private theorem sum_block {m : ℕ} (P : PrimeLinearSpace m)
    (s : (OperationIdentitiesSpec.signature m).Symbol)
    (a : Fin ((OperationIdentitiesSpec.signature m).arity s) → P.Point) (p : P.primes) :
    P.algebraSpec.op s a p = ∑ j : Fin m, a j p := by
  funext i
  exact (Finset.sum_apply i Finset.univ (fun j : Fin m => a j p)).symm

private theorem sum_base_block {m : ℕ} (P : PrimeLinearSpace m) (p : P.primes) (b : P.Block p) :
    (∑ _ : Fin m, b) = b := by
  funext i
  have h := P.validArity.1
  have hd := P.validArity.2 p (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hz := (ZMod.natCast_eq_zero_iff (m - 1) p.val).mpr hd
  have hm : (m : P.Scalar p) = 1 := calc
    (m : P.Scalar p) = ((m - 1 + 1 : ℕ) : P.Scalar p) :=
      congrArg (fun n : ℕ => (n : P.Scalar p)) (by omega)
    _ = 1 := by rw [Nat.cast_add, hz, Nat.cast_one, zero_add]
  simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hm, one_mul]

/-- The affine chart, as a homomorphism for the designated sum. -/
def chartHom {m : ℕ} (P : PrimeLinearSpace m) (C : Chart P.toPrimeSpace) :
    Hom (selectLinear P C.free).algebraSpec P.algebraSpec where
  toFun := C.point
  map_op' op a := by
    funext p
    change C.base p + C.linear p (((selectLinear P C.free).algebraSpec.op op a) p) =
      P.algebraSpec.op op (fun j => C.point (a j)) p
    rw [sum_block (selectLinear P C.free), sum_block P, map_sum]
    change _ = ∑ j : Fin m, (C.base p + C.linear p (a j p))
    rw [Finset.sum_add_distrib, sum_base_block P]

/-- The identity parametrization before any equation has been processed. -/
def initialChart (P : PrimeSpace) : Chart P :=
  ⟨Finset.univ, 0, blockExtend P Finset.univ⟩

/-- A pivot is chosen in the free block of the equation's prime. Coefficients
are evaluated on its scalar unit vectors in the ambient coordinates. -/
def findPivot (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) : Option (Fin (P.dimension p)) :=
  (blockCoordinates P s p).sort.find? fun i => g (Pi.single i 1) != 0

/-- Insert the pivot as an affine function of the remaining coordinates.
The map below is its linear part, following zero extension. -/
def pivotLinear {P : PrimeSpace} (s : Finset P.Coordinate) {p : P.primes}
    (i : Fin (P.dimension p)) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (q : P.primes) :
    (projectionSpace P (s.erase ⟨p, i⟩)).Block q →ₗ[P.Scalar q] P.Block q :=
  let J := blockExtend P (s.erase ⟨p, i⟩)
  let u : P.Block p := Pi.single i 1
  Function.update J p (J p - (g.comp (J p)).smulRight ((g u)⁻¹ • u)) q

/-- Compose the current chart with the pivot substitution. -/
def pivotChart {P : PrimeSpace} (C : Chart P) {p : P.primes} (i : Fin (P.dimension p))
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p) : Chart P :=
  let u : P.Block p := Pi.single i 1
  let offset : P.Point := Pi.single p ((rhs / g u) • u)
  ⟨C.free.erase ⟨p, i⟩,
    fun q => C.base q + C.linear q (blockProject P C.free q (offset q)),
    fun q => (C.linear q).comp ((blockProject P C.free q).comp (pivotLinear C.free i g q))⟩

/-- Store the scalar values before returning an indexing function. -/
@[noinline] def tabulateVector {K : Type} {n : ℕ} (v : Fin n → K) : Fin n → K :=
  let entries := Array.ofFn v
  fun i => entries[i.val]'(by simp [entries])

/-- Read the entries of a linear map on the scalar unit vectors into a dense
matrix. All later evaluations use these entries. -/
def tabulateLinear {K : Type} [Field K] {n d : ℕ} (f : (Fin n → K) →ₗ[K] (Fin d → K)) :
    (Fin n → K) →ₗ[K] (Fin d → K) :=
  let columns := tabulateVector fun i : Fin n => tabulateVector (f (Pi.single i 1))
  ∑ i : Fin n, ((LinearMap.proj i) : (Fin n → K) →ₗ[K] K).smulRight (columns i)

/-- Replace an affine expression by its current coefficients before running
the next elimination step. This avoids chains of composed map evaluations. -/
def Chart.tabulateBlock {P : PrimeSpace} (C : Chart P) (p : P.primes) : Chart P :=
  ⟨C.free, Function.update C.base p (tabulateVector (C.base p)),
    Function.update C.linear p (tabulateLinear (C.linear p))⟩

def Chart.tabulate {P : PrimeSpace} (C : Chart P) : Chart P :=
  (Finset.univ : Finset P.primes).sort.foldl Chart.tabulateBlock C

/-- Incorporate one equation into the current chart, eliminating one free
coordinate when the substituted row is nonconstant. -/
def eliminateRow {P : PrimeSpace} (state : Option (Chart P)) (e : Equation P) :
    Option (Chart P) :=
  match state, e with
  | none, _ => none
  | some C, .identity => some C
  | some _, .contradiction => none
  | some C, .linear p f _ rhs =>
    let g := (f.comp (C.linear p)).comp (blockProject P C.free p)
    let r := rhs - f (C.base p)
    match findPivot P C.free p g with
    | none => if r = 0 then some C else none
    | some i => some (pivotChart C i g r).tabulate

/-- Gaussian elimination processes each row using the free coordinates
remaining after the preceding rows. -/
def eliminate (P : PrimeSpace) (rows : List (Equation P)) : Option (Chart P) :=
  rows.foldl eliminateRow (some (initialChart P))

/-- A row-by-row elimination certificate. The initial chart is the identity,
and adding a row either leaves its chart unchanged or substitutes one pivot
by its affine expression in the remaining free coordinates. A constant
inconsistent row returns no chart. -/
inductive Elimination {P : PrimeSpace} : List (Equation P) → Option (Chart P) → Prop
  | start (C : Chart P) (full : C.free = Finset.univ)
      (identity : ∀ x, C.point (project C.free x) = x) : Elimination [] (some C)
  | empty {rows : List (Equation P)} (previous : Elimination rows none) (e : Equation P) :
      Elimination (rows ++ [e]) none
  | inconsistent {rows : List (Equation P)} {C : Chart P} (previous : Elimination rows (some C))
      (e : Equation P) (bad : ∀ t, C.point t ∉ BasicSpec.equationPoints e) :
      Elimination (rows ++ [e]) none
  | redundant {rows : List (Equation P)} {C : Chart P} (previous : Elimination rows (some C))
      (e : Equation P) (valid : ∀ t, C.point t ∈ BasicSpec.equationPoints e) :
      Elimination (rows ++ [e]) (some C)
  | pivot {rows : List (Equation P)} {C C' : Chart P} (previous : Elimination rows (some C))
      (e : Equation P) (c : P.Coordinate) (hc : c ∈ C.free)
      (free : C'.free = C.free.erase c)
      (sound : ∀ t, C'.point t ∈ BasicSpec.equationPoints e)
      (agree : ∀ t, ∃ a, C.point a = C'.point t)
      (unique : ∀ a, C.point a ∈ BasicSpec.equationPoints e →
        C'.point (project C'.free (C.point a)) = C.point a)
      (inverse : ∀ t, project C'.free (C'.point t) = t) :
      Elimination (rows ++ [e]) (some C')

def eliminationCorrect : Prop :=
  ∀ (P : PrimeSpace) (rows : List (Equation P)),
    let out := eliminate P rows
    Elimination rows out ∧
      match out with
      | none => systemPoints rows = ∅
      | some C => Set.range C.point = systemPoints rows ∧
          ∀ t, project C.free (C.point t) = t

def affineEquations : Prop :=
  ∀ (P : PrimeSpace) (E : Set P.Point), (E = ∅ ∨ BasicSpec.isAffine E) →
    ∃ rows : List (Equation P), systemPoints rows = E ∧
      rows.length ≤ 1 + Fintype.card P.Coordinate

/-- A learned equation uses only the scalar coordinates of its query. -/
structure ProjectedEquation (P : PrimeSpace) where
  selected : Finset P.Coordinate
  equation : MembershipQuerySpec.RecoveredEquation (projectionSpace P selected)

def ProjectedEquation.points {P : PrimeSpace} (e : ProjectedEquation P) : Set P.Point :=
  project e.selected ⁻¹' e.equation.points

/-- Linear evaluation of a row supplied by the membership-query procedure. -/
def rowFunctional {P : PrimeSpace} (p : P.primes) (coeff : P.Block p) :
    P.Block p →ₗ[P.Scalar p] P.Scalar p where
  toFun x := ∑ i, coeff i * x i
  map_add' x y := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- Express a projected row in the ambient scalar system used by elimination. -/
def embedLearnedEquation {P : PrimeSpace} (row : ProjectedEquation P) : Equation P :=
  let p := row.equation.prime
  let f := rowFunctional p row.equation.coefficient
  let g := f.comp (blockProject P row.selected p)
  let b := 1 + f row.equation.anchor
  match h : findPivot P Finset.univ p g with
  | none => if b = 0 then .identity else .contradiction
  | some i =>
    .linear p g (by
      have hn := List.find?_some h
      intro hg
      have hz : g (Pi.single i 1) = 0 := DFunLike.congr_fun hg _
      simp [hz] at hn) b

def embedLearnedEquationCorrect : Prop :=
  ∀ {P : PrimeSpace} (row : ProjectedEquation P),
    BasicSpec.equationPoints (embedLearnedEquation row) = row.points

def projectedSystemPoints {P : PrimeSpace} (rows : List (ProjectedEquation P)) : Set P.Point :=
  {x | ∀ e ∈ rows, x ∈ e.points}

abbrev ProjectionOracle (P : PrimeSpace) :=
  ∀ s : Finset P.Coordinate, (projectionSpace P s).Point → Bool

/-- Maintain a set of free scalar coordinates. When the augmented projection is
deficient, learn its equation and keep the previous free set. -/
def reconstructFrom {P : PrimeSpace} (oracle : ProjectionOracle P) :
    List P.Coordinate → Finset P.Coordinate → List (ProjectedEquation P)
      → Option (List (ProjectedEquation P))
  | [], _, rows => some rows
  | c :: cs, free, rows =>
    let s := insert c free
    let query := oracle s
    if (MembershipQuerySpec.seeds (projectionSpace P s)).all query then
      reconstructFrom oracle cs s rows
    else
      match ((MembershipQuerySpec.recoveryProgram (projectionSpace P s)).run query).1 with
      | none => none
      | some e => reconstructFrom oracle cs free (⟨s, e⟩ :: rows)

/-- The first query decides whether there is any point at all, including in
dimension zero. Later queries specify only a selected scalar projection. -/
def reconstruct {P : PrimeSpace} (oracle : ProjectionOracle P) :
    Option (List (ProjectedEquation P)) :=
  if oracle ∅ 0 then reconstructFrom oracle (MembershipQuerySpec.coordinates P) ∅ [] else none

def reconstructCorrect : Prop :=
  ∀ (P : PrimeSpace) (E : Set P.Point), (E = ∅ ∨ BasicSpec.isAffine E) →
    ∀ oracle : ProjectionOracle P,
      (∀ s y, oracle s y = true ↔ y ∈ projectedImage E s) →
      match reconstruct oracle with
      | none => E = ∅
      | some rows => E.Nonempty ∧ projectedSystemPoints rows = E ∧
          rows.length ≤ Fintype.card P.Coordinate

end Affine

section Product

variable {V : Type v} [Fintype V] [LinearOrder V] {m : ℕ} (G : V → PrimeLinearSpace m)

private theorem scalarOrder_nodup (P : PrimeSpace) : (MembershipQuerySpec.coordinates P).Nodup := by
  unfold MembershipQuerySpec.coordinates
  apply List.nodup_flatMap.mpr
  refine ⟨fun p _ => (List.nodup_finRange _).map (fun i j h => by simpa using h), ?_⟩
  apply (Finset.sort_nodup _ (· ≤ ·)).imp
  intro p q hpq
  apply List.disjoint_left.mpr
  rintro _ h₁ h₂
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h₂
  exact hpq (congrArg Sigma.fst hj).symm

private def productCoordinateList : List (Σ x : V, (G x).Coordinate) :=
  (Finset.univ : Finset V).sort.flatMap fun x =>
    (MembershipQuerySpec.coordinates (G x).toPrimeSpace).map (Sigma.mk x)

private theorem productCoordinates_nodup : (productCoordinateList G).Nodup := by
  unfold productCoordinateList
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (scalarOrder_nodup _).map (fun i j h => by simpa using h), ?_⟩
  apply (Finset.sort_nodup _ (· ≤ ·)).imp
  intro x y hxy
  apply List.disjoint_left.mpr
  rintro _ h₁ h₂
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
  obtain ⟨j, _, hj⟩ := List.mem_map.mp h₂
  exact hxy (congrArg Sigma.fst hj).symm

private theorem mem_productCoordinateList (c : Σ x : V, (G x).Coordinate) :
    c ∈ productCoordinateList G := by
  obtain ⟨x, p, i⟩ := c
  refine List.mem_flatMap.mpr ⟨x, by simp, List.mem_map_of_mem ?_⟩
  exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map_of_mem (by simp)⟩

/-- Group the supplied domains' quotient coordinates by prime. The ordered
coordinate lists make both directions of the isomorphism executable. -/
def groupQuotients (hm : 3 ≤ m) : ProductPresentation G :=
  let C := Σ x : V, (G x).Coordinate
  let cs : List C := productCoordinateList G
  let prime : C → ℕ := fun c => c.2.1.val
  let primes := (cs.map prime).toFinset
  let key : C → primes := fun c =>
    ⟨prime c, List.mem_toFinset.mpr (List.mem_map_of_mem (mem_productCoordinateList G c))⟩
  let block (p : primes) := cs.filter (fun c => decide (key c = p))
  let Q : PrimeLinearSpace m :=
    { primes := primes
      isPrime := fun p hp => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact (G c.1).isPrime c.2.1.val c.2.1.property
      dimension := fun p => (block p).length
      validArity := ⟨hm, fun p hp => by
        have hlt : 0 < (block p).length := Nat.pos_of_ne_zero hp
        let c := (block p)[0]
        have hc : key c = p := by
          have h := (List.mem_filter.mp (List.getElem_mem hlt)).2
          exact of_decide_eq_true h
        have hdiv := (G c.1).validArity.2 c.2.1
          (Nat.ne_of_gt (Nat.zero_lt_of_lt c.2.2.isLt))
        exact (congrArg Subtype.val hc) ▸ hdiv⟩ }
  let indexInBlock (p : Q.primes) : Fin (Q.dimension p) ≃ {c : C // key c = p} :=
    ((productCoordinates_nodup G).filter _).getEquiv (block p) |>.trans <|
      Equiv.subtypeEquivRight fun c => by
        simp [block, cs, show c ∈ productCoordinateList G from mem_productCoordinateList G c]
  let e : Q.Coordinate ≃ C :=
    (Equiv.sigmaCongrRight indexInBlock).trans (Equiv.sigmaFiberEquiv key)
  let hprime (c : Q.Coordinate) : (e c).2.1.val = c.1.val :=
    congrArg Subtype.val (indexInBlock c.1 c.2).property
  let flatten : (∀ x, (G x).Point) ≃ (∀ c : C, (G c.1).Scalar c.2.1) :=
    (Equiv.piCongrRight fun i =>
      (Equiv.piCurry fun (p : (G i).primes) (_ : Fin ((G i).dimension p)) => (G i).Scalar p).symm).trans
        (Equiv.piCurry fun i (c : (G i).Coordinate) => (G i).Scalar c.1).symm
  let coordinateIso := flatten.trans
    ((e.piCongr fun c => (ZMod.ringEquivCongr (hprime c)).symm.toEquiv).symm.trans
      (Equiv.piCurry fun (p : Q.primes) (_ : Fin (Q.dimension p)) => Q.Scalar p))
  have applyCoord (x : ∀ i, (G i).Point) (c : Q.Coordinate) :
      coordinateIso x c.1 c.2 =
        ZMod.ringEquivCongr (hprime c) (x (e c).1 (e c).2.1 (e c).2.2) := rfl
  ⟨Q, e, hprime, ⟨coordinateIso, fun op a => by
    funext p i
    let c : Q.Coordinate := ⟨p, i⟩
    change coordinateIso ((Algebra.pi fun i => (G i).algebraSpec).op op a) c.1 c.2 =
      ∑ j : Fin m, coordinateIso (a j) c.1 c.2
    simp only [applyCoord]
    exact map_sum (ZMod.ringEquivCongr (hprime c))
      (fun j => a j (e c).1 (e c).2.1 (e c).2.2) Finset.univ⟩, applyCoord⟩

end Product

section Lifting

variable {m : ℕ} {V : Type v} {D : V → Type u}
  {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

def quotientImage (Q : ∀ x, LinearQuotient (A x)) (I : TableInstance D) :
    Set (∀ x, (Q x).space.Point) :=
  (fun a : I.Assignment => fun x => BasicSpec.quotientMap (Q x) (a x)) '' I.solutionsSpec

def quotientRows (Q : ∀ x, LinearQuotient (A x)) (T : Table D) :
    Set (∀ i : T.scope, (Q i.val).space.Point) :=
  (fun r : ScopeTuple D T.scope => fun i => BasicSpec.quotientMap (Q i.val) (r i)) '' T.rows

def quotientCandidates (Q : ∀ x, LinearQuotient (A x)) (I : TableInstance D) :
    Set (∀ x, (Q x).space.Point) :=
  {b | ∀ k : I.Index, (fun i : (I.table k).scope => b i.val) ∈ quotientRows Q (I.table k)}

/-- Only the scalar coordinates belonging to the table's variables are used. -/
def scopeCoordinates {m : ℕ} {V : Type v} [DecidableEq V] {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (scope : Finset V) : Finset P.space.Coordinate :=
  Finset.univ.filter fun c => (P.coordinates c).1 ∈ scope

/-- Extend quotient data on a scope by zero, for use with the ambient indexing. -/
def extendScope {m : ℕ} {V : Type v} [DecidableEq V] {G : V → PrimeLinearSpace m}
    (scope : Finset V) (r : ∀ i : scope, (G i.val).Point) : ∀ x, (G x).Point :=
  fun x => if hx : x ∈ scope then r ⟨x, hx⟩ else 0

/-- Replace each table row by its quotient coordinates on this scope. -/
def scopeQuotientRows [DecidableEq V] (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) (T : ExplicitTable D) :
    Finset (projectionSpace P.space.toPrimeSpace (scopeCoordinates P T.scope)).Point :=
  T.rows.image fun r => project (scopeCoordinates P T.scope) (P.coordinateIso
    (extendScope T.scope fun i => BasicSpec.quotientMap (Q i.val) (r i)))

/-- Recover equations from finite rows by restricting those rows to the query
coordinates. The search ranges over the table rows, including for the empty
projection, so an empty table yields an inconsistent row. -/
def finiteRowEquations {P : PrimeSpace} (R : Finset P.Point) : List (Equation P) :=
  let query : ProjectionOracle P := fun s y => decide (∃ x ∈ R, project s x = y)
  match reconstruct query with
  | none => [.contradiction]
  | some out => out.map embedLearnedEquation

private theorem project_extend (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes)
    (z : (projectionSpace P s).Block p) : blockProject P s p (blockExtend P s p z) = z := by
  funext i
  change blockExtend P s p z (selectIndex P s p i).val = z i
  have hm := (selectIndex P s p i).property
  simp only [blockExtend, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hm]
  exact congrArg z ((selectIndex P s p).symm_apply_apply i)

/-- Regard an equation on selected scalars as an ambient equation. -/
def extendEquation {P : PrimeSpace} (s : Finset P.Coordinate) :
    Equation (projectionSpace P s) → Equation P
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p f hn b => .linear p (f.comp (blockProject P s p)) (by
      intro h
      apply hn
      apply LinearMap.ext
      intro z
      have hz := DFunLike.congr_fun h (blockExtend P s p z)
      change f (blockProject P s p (blockExtend P s p z)) = 0 at hz
      rw [project_extend] at hz
      exact hz) b

/-- Assemble the initial ambient equation list from the explicit occurrence
tables. Each local affine recovery uses only the scalars in its table scope. -/
def initialRows [DecidableEq V] (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) (tables : List (ExplicitTable D)) :
    List (Equation P.space.toPrimeSpace) :=
  tables.flatMap fun T => (finiteRowEquations (scopeQuotientRows Q P T)).map
    (extendEquation (scopeCoordinates P T.scope))

def initialRowsCorrect : Prop :=
  ∀ {m : ℕ} {V : Type v} [DecidableEq V] {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (tables : List (ExplicitTable D)),
    let I := explicitTableInstance tables
    I.CompatibleSpec A →
    systemPoints (initialRows Q P tables) = P.coordinateIso '' quotientCandidates Q I

def quotientTables : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (I : TableInstance D), I.CompatibleSpec A →
    quotientImage Q I ⊆ quotientCandidates Q I ∧
      ∀ (k : I.Index) (P : ProductPresentation fun i : (I.table k).scope => (Q i.val).space),
        ∃ rows : List (Equation P.space.toPrimeSpace),
          systemPoints rows = P.coordinateIso '' quotientRows Q (I.table k) ∧
          rows.length ≤ 1 + Fintype.card P.space.Coordinate

def chartPreservesOperation : Prop :=
  ∀ {m : ℕ} (P : PrimeLinearSpace m) (C : Chart P.toPrimeSpace),
    ∃ S : PrimeLinearSpace m, ∃ h : S.toPrimeSpace = projectionSpace P.toPrimeSpace C.free,
      ∃ f : Hom S.algebraSpec P.algebraSpec,
        ∀ t, f t = C.point (cast (congrArg PrimeSpace.Point h) t)

/-- Use a chart directly as the parameter product for lifting queries. -/
def chartFamily (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) (C : Chart P.space.toPrimeSpace) :
    ParameterFamily A :=
  ⟨selectLinear P.space C.free, Q, P.coordinateIso.symm.toHom.comp (chartHom P.space C)⟩

def fibers [∀ x, Fintype (D x)] (F : ParameterFamily A) (b : F.space.Point) :
    ∀ x, Finset (D x) :=
  fun x => Finset.univ.filter fun a => BasicSpec.quotientMap (F.quotients x) a = F.parametrization b x

def queryCaps [Fintype V] {D : V → Type u} (oracle : (∀ x, Finset (D x)) → Bool)
    (U : ∀ x, Finset (D x)) : Bool :=
  if ∀ x, (U x).Nonempty then oracle U else false

def liftQuery [Fintype V] [∀ x, Fintype (D x)] (F : ParameterFamily A)
    (oracle : (∀ x, Finset (D x)) → Bool) (b : F.space.Point) : Bool :=
  queryCaps oracle (fibers F b)

def maxDomain [Fintype V] (U : ∀ x, Finset (D x)) : ℕ :=
  Finset.univ.sup fun x => (U x).card

def liftingCorrect : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} [Fintype V] [∀ x, Fintype (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D) (oracle : (∀ x, Finset (D x)) → Bool),
    (∀ U, (∀ x, (U x).Nonempty) →
      (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec)) →
    ∀ b, liftQuery F oracle b = true ↔ b ∈ BasicSpec.liftingSet F I

def fibersSmaller : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} [Fintype V] [∀ x, Fintype (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A), (∃ x, Nontrivial (D x)) →
    (∀ x, Nontrivial (D x) → Nontrivial (F.quotients x).space.Point) →
    ∀ b, maxDomain (fibers F b) < maxDomain (D := D) (fun _ => Finset.univ)

def liftingAffine : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D), I.CompatibleSpec A →
    (BasicSpec.liftingSet F I = ∅ ∨ BasicSpec.isAffine (BasicSpec.liftingSet F I)) ∧
    (BasicSpec.liftingSet F I = Set.univ ↔ 0 ∈ BasicSpec.liftingSet F I ∧
      ∀ c : F.space.Coordinate, BasicSpec.unit F.space.toPrimeSpace c ∈ BasicSpec.liftingSet F I)

end Lifting

section Components

variable {V : Type v} {D : V → Type u}

/-- Intersect a prospective query with the domain of one value component. -/
def componentCaps [DecidableEq V] [∀ x, DecidableEq (D x)] [Fintype V]
    [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)) (U : ∀ x, Finset (D x))
    (root : Σ x, D x) : ∀ x, Finset (D x) :=
  fun x => (U x).filter fun a => (⟨x, a⟩ : Σ x, D x) ∈ LinkedComponentsSpec.componentBlocks tables root

/-- Enumerate value components by their roots. A repeated root component only
duplicates an identical capped query. -/
def componentQuery [DecidableEq V] [∀ x, DecidableEq (D x)] [Fintype V]
    [∀ x, Fintype (D x)] (tables : List (ExplicitTable D))
    (oracle : (∀ x, Finset (D x)) → Bool) (U : ∀ x, Finset (D x)) : Bool :=
  decide (∃ root : Σ x, D x, queryCaps oracle (componentCaps tables U root) = true)

def componentQueryCorrect : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)] [Fintype V]
    [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)),
    let I := explicitTableInstance tables
    I.ScopeConnectedSpec →
    ∀ oracle : (∀ x, Finset (D x)) → Bool,
      (∀ U, (∀ x, (U x).Nonempty) →
        (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec)) →
      ∀ U, componentQuery tables oracle U = true ↔
        (I.capSpec fun x => (U x : Set (D x))).SolvableSpec

def componentCapsSmaller : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)] [Fintype V]
    [∀ x, Fintype (D x)] (tables : List (ExplicitTable D)),
    let I := explicitTableInstance tables
    I.CycleConsistentSpec → I.ScopeConnectedSpec → ¬ I.LinkedSpec →
    ∀ U (root : Σ x, D x),
      maxDomain (componentCaps tables U root) < maxDomain (D := D) (fun _ => Finset.univ)

def unusedExtension : Prop :=
  ∀ {V : Type v} {D : V → Type u} [DecidableEq V] (I : TableInstance D),
    ¬ LinkedComponentsSpec.Rejected I →
    ∀ U : ∀ x, Set (D x),
      (I.capSpec U).SolvableSpec ↔
        ((LinkedComponentsSpec.normalized I).capSpec
          fun x => U x.val).SolvableSpec ∧
        ∀ x ∉ LinkedComponentsSpec.retained I, (U x).Nonempty

variable {m : ℕ} {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}

/-- Turn a scalar projection request into a separate cap on each variable.
Unmentioned scalar coordinates impose no conditions. -/
def scalarCaps [DecidableEq V] [∀ x, Fintype (D x)] (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun i => (Q i).space) (s : Finset P.space.Coordinate)
    (b : (projectionSpace P.space.toPrimeSpace s).Point) : ∀ x, Finset (D x) :=
  fun x => Finset.univ.filter fun a => ∀ p (j : Fin ((projectionSpace P.space.toPrimeSpace s).dimension p)),
    let c : P.space.Coordinate :=
      ⟨p, (blockCoordinates P.space.toPrimeSpace s p).orderEmbOfFin rfl j⟩
    if h : (P.coordinates c).1 = x then
      ZMod.ringEquivCongr (P.prime_eq c)
        (BasicSpec.quotientMap (Q (P.coordinates c).1) (h.symm ▸ a)
          (P.coordinates c).2.1 (P.coordinates c).2.2) = b p j
    else True

def projectionQueryCorrect : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun i => (Q i).space)
    (tables : List (ExplicitTable D)),
    let I := explicitTableInstance tables
    I.ScopeConnectedSpec →
    ∀ oracle : (∀ x, Finset (D x)) → Bool,
      (∀ U, (∀ x, (U x).Nonempty) →
        (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec)) →
      ∀ s b, componentQuery tables oracle (scalarCaps Q P s b) = true ↔
        b ∈ projectedImage (P.coordinateIso '' quotientImage Q I) s

end Components

/-- Recover the exact quotient image of the used component from the smaller
value-component queries. A negative result represents an empty image. -/
def componentReconstruction : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} [DecidableEq V] [∀ x, DecidableEq (D x)]
    [Fintype V] [∀ x, Fintype (D x)] {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun i => (Q i).space)
    (tables : List (ExplicitTable D)),
    let I := explicitTableInstance tables
    I.CompatibleSpec A → I.ScopeConnectedSpec →
    ∀ oracle : (∀ x, Finset (D x)) → Bool,
      (∀ U, (∀ x, (U x).Nonempty) →
        (oracle U = true ↔ (I.capSpec fun x => (U x : Set (D x))).SolvableSpec)) →
    let E := P.coordinateIso '' quotientImage Q I
    match reconstruct (fun s b => componentQuery tables oracle (scalarCaps Q P s b)) with
    | none => E = ∅
    | some rows => E.Nonempty ∧ projectedSystemPoints rows = E ∧
        rows.length ≤ Fintype.card P.space.Coordinate

def initialCandidateEquations : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} {A : ∀ x,
      Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun i => (Q i).space)
    (I : TableInstance D), I.CompatibleSpec A →
    ∃ rows : List (Equation P.space.toPrimeSpace),
      systemPoints rows = P.coordinateIso '' quotientCandidates Q I ∧
      P.coordinateIso '' quotientImage Q I ⊆ systemPoints rows

def pullbackPreservesLifts : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} {A : ∀ x,
      Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D)
    (P : ProductPresentation fun x => (F.quotients x).space) (E : Set P.space.Point)
    (rows : List (ProjectedEquation P.space.toPrimeSpace)),
    (P.coordinateIso '' quotientImage F.quotients I) ⊆ E → projectedSystemPoints rows = E →
    (∃ b, P.coordinateIso (F.parametrization b) ∉ E) →
      let B := {b | P.coordinateIso (F.parametrization b) ∈ projectedSystemPoints rows}
      BasicSpec.liftingSet F I ⊆ B ∧ B ≠ Set.univ ∧
        (B = ∅ ∨ ∃ C : AffineSubset F.space.toPrimeSpace, BasicSpec.affinePoints C = B ∧
          0 < BasicSpec.codimension C)

/-- A nonempty chart can be fed back into the solver as its next compatible
parameter map. The inverse is the selection of its free coordinates. -/
def parameterFamilyFromChart : Prop :=
  ∀ {m : ℕ} {V : Type v} {D : V → Type u} {A : ∀ x,
      Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (C : Chart P.space.toPrimeSpace) (rows : List (Equation P.space.toPrimeSpace)),
    Set.range C.point = systemPoints rows →
    (∀ t, project C.free (C.point t) = t) →
    ∃ F : ParameterFamily A, ∃ h : F.quotients = Q,
      Function.Injective (fun t => F.parametrization t) ∧
      Set.range (fun t => cast (congrArg (fun R => ∀ x, (R x).space.Point) h) (F.parametrization t)) =
        P.coordinateIso ⁻¹' systemPoints rows

set_option linter.checkUnivs false

def chartFamilyType := type_of% (@chartFamily.{u,v})
def chartFamilyValue : chartFamilyType.{u,v} := @chartFamily.{u,v}
def groupQuotientsType := type_of% (@groupQuotients.{v})
def groupQuotientsValue : groupQuotientsType.{v} := @groupQuotients.{v}
def initialRowsType := type_of% (@initialRows.{u,v})
def initialRowsValue : initialRowsType.{u,v} := @initialRows.{u,v}
def lookupQuotientType := type_of% (@lookupQuotient.{u})
def storedQuotientType := type_of% (@QuotientData.toLinearQuotient.{u})
def lookupQuotientValue : lookupQuotientType.{u} := @lookupQuotient.{u}
def storedQuotientValue : storedQuotientType.{u} := @QuotientData.toLinearQuotient.{u}
def embedLearnedEquationType := type_of% (@embedLearnedEquation)
def eliminateType := type_of% eliminate
def projectType := type_of% (@project)
def projectionSpaceType := type_of% projectionSpace
def fibersType := type_of% (@fibers.{u,v})
def queryCapsType := type_of% (@queryCaps.{u,v})
def liftQueryType := type_of% (@liftQuery.{u,v})
def componentCapsType := type_of% (@componentCaps.{u,v})
def componentQueryType := type_of% (@componentQuery.{u,v})
def scalarCapsType := type_of% (@scalarCaps.{u,v})
def reconstructType := type_of% (@reconstruct)

def fibersValue : fibersType.{u,v} := @fibers.{u,v}
def queryCapsValue : queryCapsType.{u,v} := @queryCaps.{u,v}
def liftQueryValue : liftQueryType.{u,v} := @liftQuery.{u,v}
def componentCapsValue : componentCapsType.{u,v} := @componentCaps.{u,v}
def componentQueryValue : componentQueryType.{u,v} := @componentQuery.{u,v}
def scalarCapsValue : scalarCapsType.{u,v} := @scalarCaps.{u,v}

end TopicsUA.CSP.Affine.LiftingQueriesSpec
