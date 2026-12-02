import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.DenseMatrixWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.EliminationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
import Mathlib.Data.Set.Finite.List

namespace TopicsUA.CSP.Runtime.FieldArithmetic

open FieldArithmeticSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open UniversalAlgebra
open scoped BigOperators

private theorem eval_ofLinear {K : Type} [Field K] {a b : Nat}
    (offset : Fin b → K) (f : (Fin a → K) →ₗ[K] (Fin b → K))
    (x : Fin a → K) : (Matrix.ofLinear offset f).eval x = offset + f x := by
  funext i
  change offset i + ∑ j, f (Pi.single j 1) i * x j = offset i + f x i
  congr 1
  have hx : (∑ j : Fin a, x j • Pi.single j (1 : K)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [Finset.sum_apply, mul_comm]

theorem chartEvaluation : ChartEvaluation := by
  intro P C x p
  exact eval_ofLinear (C.base p) (C.linear p) (x p)

private theorem eval_compose {K : Type} [CommSemiring K] {a b c : Nat}
    (M : Matrix K b c) (N : Matrix K a b) (x : Fin a → K) :
    (M.compose N).eval x = M.eval (N.eval x) := by
  funext i
  have hs :
      (∑ j : Fin a, (∑ k : Fin b, M.coeff i k * N.coeff k j) * x j) =
        ∑ k : Fin b, M.coeff i k * (∑ j : Fin a, N.coeff k j * x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [Matrix.eval, Matrix.compose, hs, mul_add, Finset.sum_add_distrib, add_assoc]

theorem composition : Composition := by
  intro P a b c M N x p
  exact eval_compose (M p) (N p) (x p)

theorem pullAgreement : PullAgreement := by
  intro m P a ha M φ hφ row
  cases row with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    let S : PrimeSpace := ⟨P.primes, P.isPrime, a⟩
    have hz : φ 0 p = (M p).offset := by
      rw [hφ]
      funext i
      simp [Matrix.eval]
    have hu (j : Fin (a p)) :
        φ (unit S ⟨p, j⟩) p = (M p).offset + fun i => (M p).coeff i j := by
      rw [hφ]
      funext i
      simp [Matrix.eval, unit, Pi.single_apply]
    have hcoeff :
        (fun j : Fin (a p) => f (φ (unit S ⟨p, j⟩) p) - f (φ 0 p)) =
          fun j => f (fun i => (M p).coeff i j) := by
      funext j
      rw [hu, hz, map_add, add_sub_cancel_left]
    simp only [pulledRow, FiniteDecisionSpec.pullRow, dite_eq_left p.property]
    rw [show φ 0 p = (M p).offset from hz]
    congr 3
    simpa only [hz] using hcoeff.symm

theorem initialAgreement : InitialAgreement.{u,v} := by
  intro m V _ _ D _ _ A Q P tables
  simp [initialEquations, initialRows, List.flatMap_map]

theorem chartFamilyMatrix {m : Nat} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (C : Chart P.space.toPrimeSpace) (x : (projectionSpace P.space.toPrimeSpace C.free).Point)
    (p : P.space.primes) :
    (chartMatrix C p).eval (x p) = P.coordinateIso ((chartFamily Q P C).parametrization x) p := by
  refine (chartEvaluation P.space.toPrimeSpace C x p).trans ?_
  change C.point x p = P.coordinateIso.toEquiv (P.coordinateIso.toEquiv.symm (C.point x)) p
  exact congrFun (P.coordinateIso.toEquiv.apply_symm_apply (C.point x)).symm p

/-- The exact initial equation request uses the quotient tables of the explicit instance. -/
theorem initialEquationsWord {m k : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (tables : List (ExplicitTable D))
    (hscope : ∀ T ∈ tables, (scopeCoordinates P T.scope).card ≤ k)
    (run : Word → Word) (hgood : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let scopedTables : List (ScopeRows P.space.toPrimeSpace) := tables.map fun (T : ExplicitTable D) =>
      @ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
        (Finset.toList (scopeQuotientRows (D := D) (A := A) Q P T))
    let r : Request := .scopeRows P.space.toPrimeSpace scopedTables
    run r.encode = true :: encodeList encodeEquation (initialRows Q P tables) := by
  intro scopedTables r
  have hv : r.valid m k := by
    refine ⟨P.space.validArity, ?_⟩
    change ∀ T ∈ scopedTables, T.selected.card ≤ k
    simpa only [scopedTables, List.forall_mem_map] using hscope
  rw [hgood r hv]
  change true :: encodeList encodeEquation (initialEquations scopedTables) = _
  rw [initialAgreement Q P tables]

/-- A chart can be used for all seed tests with the same stored matrix and ordering. -/
theorem chartFamilyWords {m k : Nat} {V : Type v} {D : V → Type u}
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x)) (P : ProductPresentation fun x => (Q x).space)
    (hp : ∀ p ∈ P.space.primes, p ∣ m - 1) (C : Chart P.space.toPrimeSpace)
    (run : Word → Word) (hgood : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let F := chartFamily Q P C
    run (Request.seeds F.space.toPrimeSpace).encode =
      true :: encodeList (fun x => encodeVector x) (MembershipQuerySpec.seeds F.space.toPrimeSpace) ∧
    ∀ x : (projectionSpace P.space.toPrimeSpace C.free).Point,
      run (Request.eval P.space.toPrimeSpace (projectionSpace P.space.toPrimeSpace C.free).dimension
        (chartMatrix C) x).encode = true :: encodeVector (P.coordinateIso (F.parametrization x)) := by
  intro F
  refine ⟨hgood (Request.seeds F.space.toPrimeSpace) ⟨F.space.validArity, trivial⟩, ?_⟩
  intro x
  let q := Request.eval P.space.toPrimeSpace (projectionSpace P.space.toPrimeSpace C.free).dimension
    (chartMatrix C) x
  have hq : q.valid m k := ⟨hp, trivial⟩
  change run q.encode = _
  rw [hgood q hq]
  change true :: encodeVector (fun p => (chartMatrix C p).eval (x p)) = _
  exact congrArg (fun y : P.space.Point => true :: encodeVector y)
    (funext (chartFamilyMatrix Q P C x))

private theorem updated_quotient {m : Nat} {V : Type v} [DecidableEq V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (B x)) (y z : V) (a : D y) (h : z = y) :
    Function.update (0 : ∀ t, (Q t).space.Point) y (quotientMap (Q y) a) z =
      quotientMap (Q z) (h.symm ▸ a) := by
  subst z
  exact Function.update_self _ _ _

theorem masksAgreement : MasksAgreement.{u,v} := by
  intro m V _ _ D _ _ B Q P s x n order values
  dsimp only
  intro i
  simp only [masks, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Bool.decide_congr
  simp only [scalarCaps, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro j
  let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace s p j).val⟩
  change (order.symm (P.coordinates c).1 = i →
      P.coordinateIso (Function.update (0 : ∀ y, (Q y).space.Point) (order i)
          (quotientMap (Q (order i)) a)) c.1 c.2 = x p j) ↔
    (if h : (P.coordinates c).1 = order i then
      ZMod.ringEquivCongr (P.prime_eq c)
        (quotientMap (Q (P.coordinates c).1) (h.symm ▸ a)
          (P.coordinates c).2.1 (P.coordinates c).2.2) = x p j
    else True)
  rw [Equiv.symm_apply_eq]
  by_cases h : (P.coordinates c).1 = order i
  · simp only [h, true_implies, dite_eq_left, P.apply_coordinate,
      updated_quotient Q _ _ a h]
  · simp [h]

theorem fullMasksAgreement : FullMasksAgreement.{u,v} := by
  intro m V _ _ D _ _ B F P x n order values
  dsimp only
  intro i
  simp only [masks, List.map_map]
  apply List.map_congr_left
  intro a _
  apply Bool.decide_congr
  simp only [fibers, Finset.mem_filter, Finset.mem_univ, true_and]
  let z := F.parametrization x
  let u : ∀ v, (F.quotients v).space.Point :=
    Function.update (0 : ∀ v, (F.quotients v).space.Point) (order i)
      (quotientMap (F.quotients (order i)) a)
  change (∀ p (j : Fin ((projectionSpace P.space.toPrimeSpace Finset.univ).dimension p)),
    let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace Finset.univ p j).val⟩
    order.symm (P.coordinates c).1 = i →
      P.coordinateIso u c.1 c.2 = P.coordinateIso z c.1 c.2) ↔
    quotientMap (F.quotients (order i)) a = z (order i)
  have hpoint (c : P.space.Coordinate) :
      P.coordinateIso u c.1 c.2 = P.coordinateIso z c.1 c.2 ↔
        u (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 =
          z (P.coordinates c).1 (P.coordinates c).2.1 (P.coordinates c).2.2 := by
    rw [P.apply_coordinate u c, P.apply_coordinate z c]
    exact (ZMod.ringEquivCongr (P.prime_eq c)).injective.eq_iff
  constructor
  · intro h
    funext q k
    let c := P.coordinates.symm ⟨order i, q, k⟩
    have hmem : c.2 ∈ blockCoordinates P.space.toPrimeSpace Finset.univ c.1 := by
      simp [blockCoordinates]
    let j := (selectIndex P.space.toPrimeSpace Finset.univ c.1).symm ⟨c.2, hmem⟩
    have hj : (selectIndex P.space.toPrimeSpace Finset.univ c.1 j).val = c.2 :=
      congrArg Subtype.val ((selectIndex P.space.toPrimeSpace Finset.univ c.1).apply_symm_apply _)
    have h' := h c.1 j
    dsimp only at h'
    simp only [hj] at h'
    have howner : order.symm (P.coordinates c).1 = i := by simp [c]
    have hx := (hpoint c).mp (h' howner)
    have he := congrArg
      (fun d : Σ y : V, (F.quotients y).space.Coordinate =>
        u d.1 d.2.1 d.2.2 = z d.1 d.2.1 d.2.2)
      (P.coordinates.apply_symm_apply ⟨order i, q, k⟩)
    simpa [u, Function.update_self] using Eq.mp he hx
  · intro h p j
    let c : P.space.Coordinate := ⟨p, (selectIndex P.space.toPrimeSpace Finset.univ p j).val⟩
    change order.symm (P.coordinates c).1 = i → _
    intro howner
    apply (hpoint c).mpr
    rw [Equiv.symm_apply_eq] at howner
    have hu : u (P.coordinates c).1 = z (P.coordinates c).1 := by
      rw [howner]
      simpa [u] using h
    exact congrFun (congrFun hu _) _

theorem refinementAgreement : RefinementAgreement.{u,v} := by
  intro m V _ _ D B F P h dims M hM rows C hc x p
  constructor
  · rw [eval_compose, chartEvaluation F.space.toPrimeSpace C x]
    exact (hM (chartHom F.space C x) p).symm
  · simp [FiniteDecisionSpec.refineFamily, hc]

section Grouping

/-- Match component coordinates with the ambient grouped coordinates by
the variable and its local scalar coordinate. This works even if the
presentations used different enumerations. -/
def restrictedIndex {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val) (c : R.space.Coordinate) :
    P.space.Coordinate :=
  P.coordinates.symm ⟨(R.coordinates c).1.val, (R.coordinates c).2⟩

theorem restrictedIndex_prime {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val) (c : R.space.Coordinate) :
    (restrictedIndex P s R c).1.val = c.1.val := by
  have h := (P.prime_eq (restrictedIndex P s R c)).symm
  have hs := congrArg (fun d : Σ x : V, (G x).Coordinate => d.2.1.val)
    (P.coordinates.apply_symm_apply ⟨(R.coordinates c).1.val, (R.coordinates c).2⟩)
  exact h.trans (hs.trans (R.prime_eq c))

theorem restrictedIndex_value {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val) (c : R.space.Coordinate)
    (x : ∀ v, (G v).Point) :
    let d := restrictedIndex P s R c
    (P.coordinateIso x d.1 d.2).val =
      (R.coordinateIso (fun v : s => x v.val) c.1 c.2).val := by
  dsimp only
  rw [P.apply_coordinate, R.apply_coordinate, ZMod.ringEquivCongr_val, ZMod.ringEquivCongr_val]
  exact congrArg (fun d : Σ v : V, (G v).Coordinate => (x d.1 d.2.1 d.2.2).val)
    (P.coordinates.apply_symm_apply ⟨(R.coordinates c).1.val, (R.coordinates c).2⟩)

theorem groupedPrime_dvd {m : Nat} {V : Type v} [LinearOrder V] [Fintype V]
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (p : (groupQuotients G hm).space.primes) :
    p.val ∣ m - 1 := by
  have hp := p.property
  simp only [groupQuotients] at hp
  obtain ⟨c, _, hc⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  rw [← hc]
  exact (G c.1).validArity.2 c.2.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt c.2.2.isLt))

theorem scopeCoordinates_card_le {m : Nat} {V : Type v} [DecidableEq V]
    {G : V → PrimeLinearSpace m} (P : ProductPresentation G) (s : Finset V)
    (b : Nat) (hb : ∀ x ∈ s, Fintype.card (G x).Coordinate ≤ b) :
    (scopeCoordinates P s).card ≤ s.card * b := by
  let e₀ : ↥(scopeCoordinates P s) ≃ {d : (Σ x : V, (G x).Coordinate) // d.1 ∈ s} :=
    Equiv.subtypeEquiv P.coordinates (fun c => by simp [scopeCoordinates])
  let e := e₀.trans (Equiv.subtypeSigmaEquiv (fun x : V => (G x).Coordinate) (· ∈ s))
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : s, b := Finset.sum_le_sum (fun x _ => hb x.val x.property)
    _ = s.card * b := by simp

/-- A quotient has at most as many scalar coordinates as the domain has
elements, since distinct coordinates give distinct unit vectors. -/
theorem quotientCoordinate_card_le {m : Nat} {D : Type u} [Fintype D]
    {A : Algebra (OperationIdentitiesSpec.signature m) D} (Q : LinearQuotient A) :
    Fintype.card Q.space.Coordinate ≤ Fintype.card D := by
  let P := Q.space.toPrimeSpace
  have hinj : Function.Injective (BasicSpec.unit P) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ eq
    by_cases hp : p = q
    · subst q
      by_cases hi : i = j
      · subst j
        rfl
      · have h := congrArg (fun x : P.Point => x p i) eq
        simp [BasicSpec.unit, Pi.single_eq_of_ne hi] at h
    · have h := congrArg (fun x : P.Point => x p i) eq
      simp [BasicSpec.unit, Pi.single_eq_of_ne hp] at h
  have hsurj : Function.Surjective (BasicSpec.quotientMap Q) :=
    Q.coordinateIso.toEquiv.surjective.comp Q.congruence.quotientMap_surjective
  exact (Fintype.card_le_of_injective (BasicSpec.unit P) hinj).trans
    (Fintype.card_le_of_surjective (BasicSpec.quotientMap Q) hsurj)

/-- Grouping the quotient coordinates of an invocation gives at most the
sum of the current domain sizes. -/
theorem groupedQuotientCoordinate_card_le {m : Nat} {V : Type v} [Fintype V]
    {D : V → Type u} [∀ x, Fintype (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) :
    Fintype.card P.space.Coordinate ≤ ∑ x, Fintype.card (D x) := by
  rw [Fintype.card_congr P.coordinates, Fintype.card_sigma]
  exact Finset.sum_le_sum fun x _ => quotientCoordinate_card_le (Q x)

/-- A scope of at most `k` variables from domains of size at most `d`
uses at most `k * d` scalar coordinates. -/
theorem scopedQuotientCoordinate_card_le {m : Nat} {V : Type v} [DecidableEq V]
    {D : V → Type u} [∀ x, Fintype (D x)]
    {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (A x))
    (P : ProductPresentation fun x => (Q x).space) (s : Finset V) (k d : Nat)
    (hs : s.card ≤ k) (hd : ∀ x ∈ s, Fintype.card (D x) ≤ d) :
    (scopeCoordinates P s).card ≤ k * d :=
  (scopeCoordinates_card_le P s d fun x hx => (quotientCoordinate_card_le (Q x)).trans
    (hd x hx)).trans (Nat.mul_le_mul_right d hs)

end Grouping

/-- The input width for a prime label that may be absent from a presentation. -/
def parameterWidth (S : PrimeSpace) (p : Nat) : Nat :=
  if h : p ∈ S.primes then S.dimension ⟨p, h⟩ else 0

private theorem parameterWidth_eq (S : PrimeSpace) {p : Nat} (h : p ∈ S.primes) :
    parameterWidth S p = S.dimension ⟨p, h⟩ :=
  dite_eq_left h

/-- Read an input block by its label, giving the empty vector for an absent label. -/
def parametersAt (S : PrimeSpace) (p : Nat) (x : S.Point) :
    Fin (parameterWidth S p) → ZMod p :=
  if h : p ∈ S.primes then fun i => x ⟨p, h⟩ (Fin.cast (parameterWidth_eq S h) i) else 0

private theorem parametersAt_zero (S : PrimeSpace) (p : Nat) :
    parametersAt S p 0 = 0 := by
  unfold parametersAt
  split <;> rfl

private theorem parametersAt_unit (S : PrimeSpace) {p : Nat} (h : p ∈ S.primes)
    (j : Fin (S.dimension ⟨p, h⟩)) :
    parametersAt S p (unit S ⟨⟨p, h⟩, j⟩) =
      Pi.single (Fin.cast (parameterWidth_eq S h).symm j) 1 := by
  funext i
  rw [parametersAt, dite_eq_left h]
  simp only [unit, Pi.single_eq_same, Pi.single_apply]
  have heq : Fin.cast (parameterWidth_eq S h) i = j ↔
      i = Fin.cast (parameterWidth_eq S h).symm j := by
    rw [Fin.ext_iff, Fin.ext_iff]
    rfl
  simp only [heq]

/-- Move a component coordinate to the corresponding row in the ambient
prime block. The cast changes the row number's bound only. -/
def restrictedRowIndex {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val)
    (p : R.space.primes) (hp : p.val ∈ P.space.primes) (i : Fin (R.space.dimension p)) :
    Fin (P.space.dimension ⟨p.val, hp⟩) :=
  let d := restrictedIndex P s R ⟨p, i⟩
  Fin.cast (congrArg P.space.dimension (Subtype.ext (restrictedIndex_prime P s R ⟨p, i⟩))) d.2

/-- Keep the offset and coefficients of each corresponding ambient output row,
in the order of the component presentation. -/
def restrictDense {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val)
    (inAmbient : ∀ p : R.space.primes, p.val ∈ P.space.primes)
    (width : Nat → Nat)
    (M : Dense P.space.toPrimeSpace (fun p => width p.val) P.space.dimension) :
    Dense R.space.toPrimeSpace (fun p => width p.val) R.space.dimension :=
  fun p =>
    let q : P.space.primes := ⟨p.val, inAmbient p⟩
    let row := restrictedRowIndex P s R p (inAmbient p)
    ⟨fun i => (M q).offset (row i), fun i j => (M q).coeff (row i) j⟩

private theorem restrictedRowIndex_value {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val)
    (p : R.space.primes) (hp : p.val ∈ P.space.primes) (i : Fin (R.space.dimension p))
    (x : ∀ v, (G v).Point) :
    P.coordinateIso x ⟨p.val, hp⟩ (restrictedRowIndex P s R p hp i) =
      R.coordinateIso (fun v : s => x v.val) p i := by
  apply ZMod.val_injective
  unfold restrictedRowIndex
  let d := restrictedIndex P s R ⟨p, i⟩
  have h (q : P.space.primes) (hq : d.1 = q) :
      (P.coordinateIso x q (Fin.cast (congrArg P.space.dimension hq) d.2)).val =
        (R.coordinateIso (fun v : s => x v.val) p i).val := by
    subst q
    exact restrictedIndex_value P s R ⟨p, i⟩ x
  exact h _ (Subtype.ext (restrictedIndex_prime P s R ⟨p, i⟩))

/-- The tabulated row restriction computes the actual grouped component map. -/
theorem restrictDense_eval {m : Nat} {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (s : Finset V)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (R : ProductPresentation fun x : s => (F.quotients x.val).space)
    (inAmbient : ∀ p : R.space.primes, p.val ∈ P.space.primes)
    (M : Dense P.space.toPrimeSpace
      (fun p => parameterWidth F.space.toPrimeSpace p.val) P.space.dimension)
    (hM : ∀ x p, P.coordinateIso (F.parametrization x) p =
      (M p).eval (parametersAt F.space.toPrimeSpace p.val x))
    (x : F.space.Point) (p : R.space.primes) :
    R.coordinateIso ((LearningSpec.restrictFamily F (fun i : s => i.val)).parametrization x) p =
      (restrictDense P s R inAmbient (parameterWidth F.space.toPrimeSpace) M p).eval
        (parametersAt F.space.toPrimeSpace p.val x) := by
  funext i
  change R.coordinateIso (fun v : s => F.parametrization x v.val) p i = _
  rw [← restrictedRowIndex_value P s R p (inAmbient p) i (F.parametrization x), hM]
  rfl

/-- Pull back a component equation from its dense matrix. If the parameters
have no block for the equation's prime, the residual is a constant row. -/
def pullComponentRow {S R : PrimeSpace}
    (M : Dense R (fun p => parameterWidth S p.val) R.dimension)
    (row : Equation R) : Equation S :=
  match row with
  | .identity => .identity
  | .contradiction => .contradiction
  | .linear p f _ b =>
    let rhs := b - f ((M p).offset)
    if h : p.val ∈ S.primes then
      let q : S.primes := ⟨p.val, h⟩
      let coeff : S.Block q := fun j =>
        f (fun i => (M p).coeff i (Fin.cast (parameterWidth_eq S h).symm j))
      FiniteDecisionSpec.makeEquation S q (rowFunctional q coeff) rhs
    else if rhs = 0 then .identity else .contradiction

theorem pullComponentRow_eq {m : Nat} {S R : PrimeLinearSpace m}
    (M : Dense R.toPrimeSpace (fun p => parameterWidth S.toPrimeSpace p.val) R.dimension)
    (φ : Hom S.algebraSpec R.algebraSpec)
    (hφ : ∀ x p, φ x p = (M p).eval (parametersAt S.toPrimeSpace p.val x))
    (row : Equation R.toPrimeSpace) :
    pullComponentRow M row = FiniteDecisionSpec.pullRow φ row := by
  cases row with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    have hz : φ 0 p = (M p).offset := by
      rw [hφ, parametersAt_zero]
      funext i
      simp [Matrix.eval]
    simp only [pullComponentRow, FiniteDecisionSpec.pullRow, hz]
    split
    · rename_i hp
      have hu (j : Fin (S.dimension ⟨p.val, hp⟩)) :
          φ (unit S.toPrimeSpace ⟨⟨p.val, hp⟩, j⟩) p =
            (M p).offset + fun i => (M p).coeff i
              (Fin.cast (parameterWidth_eq S.toPrimeSpace hp).symm j) := by
        rw [hφ, parametersAt_unit _ hp]
        funext i
        simp [Matrix.eval, Pi.single_apply]
      congr 3
      funext j
      rw [hu, map_add, add_sub_cancel_left]
    · rfl

private theorem groupedComponentPrime_mem {m : Nat} {V : Type v} [LinearOrder V] {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V) (hm : 3 ≤ m)
    (p : (groupQuotients (fun v : s => G v.val) hm).space.primes) :
    p.val ∈ P.space.primes := by
  have hp := p.property
  simp only [groupQuotients] at hp
  obtain ⟨c, _, hc⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  let d := P.coordinates.symm ⟨c.1.val, c.2⟩
  have h₁ : (P.coordinates d).2.1.val = c.2.1.val := by
    exact congrArg (fun t : Σ v : V, (G v).Coordinate => t.2.1.val)
      (P.coordinates.apply_symm_apply ⟨c.1.val, c.2⟩)
  have h₂ : d.1.val = p.val := (P.prime_eq d).symm.trans (h₁.trans hc)
  rw [← h₂]
  exact d.1.property

/-- Nonlinked learning can pull its component rows through the stored
ambient matrix before running the same elimination as the solver. -/
theorem nonlinkedRefinement_eq {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (M : Dense P.space.toPrimeSpace
      (fun p => parameterWidth F.space.toPrimeSpace p.val) P.space.dimension)
    (hM : ∀ x p, P.coordinateIso (F.parametrization x) p =
      (M p).eval (parametersAt F.space.toPrimeSpace p.val x))
    (s : Finset V)
    (rows : List (ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace)) :
    let R := LearningSpec.componentProduct F s
    let C := restrictDense P s R (groupedComponentPrime_mem P s F.space.validArity.1)
      (parameterWidth F.space.toPrimeSpace) M
    FiniteDecisionSpec.affineRefinement F (.nonlinked s rows) =
      FiniteDecisionSpec.refineFamily F
        (rows.map fun e => pullComponentRow C (embedLearnedEquation e)) := by
  dsimp only
  rw [FiniteDecisionSpec.affineRefinement.eq_2]
  congr 1
  apply List.map_congr_left
  intro e _
  apply (pullComponentRow_eq _ _ ?_ _).symm
  exact restrictDense_eval F s P _ _ M hM

private theorem encodeCoefficientRow (S : PrimeSpace) (p : S.primes)
    (c : S.Block p) (rhs : S.Scalar p) :
    encodeEquation (FiniteDecisionSpec.makeEquation S p (rowFunctional p c) rhs) =
      if (∃ i, c i ≠ 0) then
        true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary rhs.val ++
          ((List.finRange (S.dimension p)).flatMap fun i => TimeModelSpec.unary (c i).val))
      else if rhs = 0 then [false, false] else [false, true] := by
  have hone (i : Fin (S.dimension p)) : rowFunctional p c (Pi.single i 1) = c i := by
    simp [rowFunctional, Pi.single_apply]
  unfold FiniteDecisionSpec.makeEquation
  split
  · rename_i h
    have hall (i : Fin (S.dimension p)) : c i = 0 := by
      have hnot := List.find?_eq_none.mp h i (by simp [blockCoordinates])
      simpa [hone] using hnot
    have hnone : ¬∃ i, c i ≠ 0 := fun ⟨i, hi⟩ => hi (hall i)
    simp only [hnone, ↓reduceIte]
    split <;> rfl
  · rename_i i h
    have hi : c i ≠ 0 := by simpa [hone] using List.find?_some h
    have hsome : ∃ j, c j ≠ 0 := ⟨i, hi⟩
    simp only [ite_eq_left hsome, encodeEquation, hone]

private theorem coefficientBits_cast {p : Nat} {a b : Nat} (h : a = b) (c : Fin b → ZMod p) :
    (List.finRange a).flatMap (fun i => TimeModelSpec.unary (c (Fin.cast h i)).val) =
      (List.finRange b).flatMap (fun i => TimeModelSpec.unary (c i).val) := by
  subst b
  rfl

private theorem coefficientNonzero_cast {p : Nat} {a b : Nat} (h : a = b) (c : Fin b → ZMod p) :
    (∃ i, c (Fin.cast h i) ≠ 0) ↔ (∃ j, c j ≠ 0) := by
  subst b
  rfl

/-- A component pull has exactly the request result format of the timed pull
kernel. The remaining prime labels and the change of index type have no effect
on an encoded single-prime row. -/
theorem pullComponentRow_encode {S R : PrimeSpace}
    (M : Dense R (fun p => parameterWidth S p.val) R.dimension)
    (row : Equation R) :
    encodeEquation (pullComponentRow M row) = encodeEquation (pulledRow M row) := by
  cases row with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf rhs =>
    simp only [pullComponentRow, pulledRow]
    split
    · rename_i hp
      rw [encodeCoefficientRow, encodeCoefficientRow]
      let c := fun j => f (fun i => (M p).coeff i j)
      have hnonzero := coefficientNonzero_cast (parameterWidth_eq S hp).symm c
      have hbits := coefficientBits_cast (parameterWidth_eq S hp).symm c
      change (if (∃ j, c (Fin.cast (parameterWidth_eq S hp).symm j) ≠ 0) then
          true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary (rhs - f (M p).offset).val ++
            (List.finRange (S.dimension ⟨p.val, hp⟩)).flatMap
              (fun j => TimeModelSpec.unary (c (Fin.cast (parameterWidth_eq S hp).symm j)).val))
        else _) = _
      rw [hbits]
      by_cases he : ∃ j, c j ≠ 0
      · simp only [ite_eq_left (hnonzero.mpr he), ite_eq_left he, c]
      · simp only [ite_eq_right (he ∘ hnonzero.mp), ite_eq_right he, c]
    · rename_i hp
      rw [encodeCoefficientRow]
      have hnone : ¬ ∃ j : Fin (parameterWidth S p.val), f (fun i => (M p).coeff i j) ≠ 0 :=
        fun ⟨j, _⟩ => Fin.elim0 (Fin.cast (dite_eq_right hp) j)
      simp only [ite_eq_right hnone]
      split <;> rfl

/-- The dense pull request returns the row encoding used by elimination in
the ambient parameter space, preceded by the success bit. -/
theorem componentPullRequest_result {m : Nat} {S R : PrimeLinearSpace m}
    (M : Dense R.toPrimeSpace (fun p => parameterWidth S.toPrimeSpace p.val) R.dimension)
    (φ : Hom S.algebraSpec R.algebraSpec)
    (hφ : ∀ x p, φ x p = (M p).eval (parametersAt S.toPrimeSpace p.val x))
    (row : Equation R.toPrimeSpace) :
    (Request.pull R.toPrimeSpace (fun p => parameterWidth S.toPrimeSpace p.val) M row).result =
      true :: encodeEquation (FiniteDecisionSpec.pullRow φ row) := by
  change true :: encodeEquation (pulledRow M row) = _
  rw [← pullComponentRow_encode, pullComponentRow_eq M φ hφ]

/-- Build the dense pull request for a learned component equation. -/
def componentPullRequest {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (M : Dense P.space.toPrimeSpace
      (fun p => parameterWidth F.space.toPrimeSpace p.val) P.space.dimension)
    (s : Finset V) (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace) :
    Request :=
  let R := LearningSpec.componentProduct F s
  let C := restrictDense P s R (groupedComponentPrime_mem P s F.space.validArity.1)
    (parameterWidth F.space.toPrimeSpace) M
  Request.pull R.space.toPrimeSpace _ C (embedLearnedEquation e)

theorem nonlinkedPullRequest_exact {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (M : Dense P.space.toPrimeSpace
      (fun p => parameterWidth F.space.toPrimeSpace p.val) P.space.dimension)
    (hM : ∀ x p, P.coordinateIso (F.parametrization x) p =
      (M p).eval (parametersAt F.space.toPrimeSpace p.val x))
    (s : Finset V) (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace)
    (k : Nat) :
    let R := LearningSpec.componentProduct F s
    let φ := R.coordinateIso.toHom.comp (LearningSpec.restrictFamily F fun i : s => i.val).parametrization
    let request := componentPullRequest F P M s e
    request.valid m k ∧
      request.result = true :: encodeEquation (FiniteDecisionSpec.pullRow φ (embedLearnedEquation e)) := by
  dsimp only [componentPullRequest]
  refine ⟨⟨fun p hp => ?_, trivial⟩, ?_⟩
  · exact groupedPrime_dvd _ F.space.validArity.1 ⟨p, hp⟩
  · exact componentPullRequest_result _ _ (restrictDense_eval F s P _ _ M hM) _

/-- A correct word runner applied to a component request emits the equation
of the nonlinked refinement in the ambient parameter coordinates. -/
theorem nonlinkedPullWord {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B)
    (P : ProductPresentation fun x => (F.quotients x).space)
    (M : Dense P.space.toPrimeSpace
      (fun p => parameterWidth F.space.toPrimeSpace p.val) P.space.dimension)
    (hM : ∀ x p, P.coordinateIso (F.parametrization x) p =
      (M p).eval (parametersAt F.space.toPrimeSpace p.val x))
    (s : Finset V) (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace)
    (k : Nat) (run : Word → Word)
    (hgood : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let R := LearningSpec.componentProduct F s
    let φ := R.coordinateIso.toHom.comp (LearningSpec.restrictFamily F fun i : s => i.val).parametrization
    run (componentPullRequest F P M s e).encode =
      true :: encodeEquation (FiniteDecisionSpec.pullRow φ (embedLearnedEquation e)) := by
  have h := nonlinkedPullRequest_exact F P M hM s e k
  exact (hgood _ h.1).trans h.2

section FiniteLookup

/-- The first matching key is returned. Keys and outputs are fixed when the
machine is built. The input cursor is still scanned on every word. -/
def lookupWord (table : List (Word × Word)) (w : Word) : Word :=
  (table.find? fun r => r.1 == w).elim [] Prod.snd

private abbrev Label (B : Nat) (q : Nat) :=
  {xs : Word // xs.length ≤ B} ⊕ Option (Fin q)

private instance (B : Nat) : Finite {xs : Word // xs.length ≤ B} :=
  (List.finite_length_le Bool B).to_subtype

private abbrev Stack := Bool
private abbrev Statement (B q : Nat) := Turing.TM2.Stmt (fun _ : Stack => Bool)
  (Label B q) (Option Bool)
private abbrev Config (B q : Nat) := Turing.TM2.Cfg (fun _ : Stack => Bool)
  (Label B q) (Option Bool)

open Turing.TM2.Stmt

private def finish {B q : Nat} : Statement B q := load (fun _ => none) halt

private def emit {B q : Nat} : Word → Statement B q → Statement B q
  | [], next => next
  | b :: bs, next => emit bs (push true (fun _ => b) next)

private def selectKey {q : Nat} (table : Fin q → Word × Word) (w : Word) : Option (Fin q) :=
  (List.finRange q).find? fun k => (table k).1 == w

private def lookupIndexed {q : Nat} (table : Fin q → Word × Word) (w : Word) : Word :=
  (selectKey table w).elim [] (fun k => (table k).2)

private def instruction {B q : Nat} (table : Fin q → Word × Word) :
    Label B q → Statement B q
  | .inl pref => pop false (fun _ b => b) (goto fun
      | none => .inr (selectKey table pref.val)
      | some b =>
        if h : (pref.val ++ [b]).length ≤ B then .inl ⟨pref.val ++ [b], h⟩ else .inr none)
  | .inr none => pop false (fun _ b => b) (branch Option.isSome (goto fun _ => .inr none) finish)
  | .inr (some i) => emit (table i).2 finish

private noncomputable def lookupMachine (B : Nat) {q : Nat} (table : Fin q → Word × Word) :
    Turing.FinTM2 :=
  letI : Fintype {xs : Word // xs.length ≤ B} := Fintype.ofFinite _
  { K := Stack
    k₀ := false
    k₁ := true
    Γ := fun _ => Bool
    Λ := Label B q
    main := .inl ⟨[], Nat.zero_le B⟩
    σ := Option Bool
    initialState := none
    m := instruction table }

private def contents (w y : Word) : Stack → Word
  | false => w
  | true => y

private def config {B q : Nat} (p : Option (Label B q)) (v : Option Bool) (w y : Word) :
    Config B q :=
  ⟨p, v, contents w y⟩

@[simp] private theorem contents_false (w y : Word) : contents w y false = w := rfl
@[simp] private theorem contents_true (w y : Word) : contents w y true = y := rfl

@[simp] private theorem update_false (w y rest : Word) :
    Function.update (contents w y) false rest = contents rest y := by
  funext b
  cases b <;> rfl

@[simp] private theorem update_true (w y rest : Word) :
    Function.update (contents w y) true rest = contents w rest := by
  funext b
  cases b <;> rfl

private theorem stepAux_emit {B q : Nat} (out : Word) (next : Statement B q)
    (v : Option Bool) (w y : Word) :
    Turing.TM2.stepAux (emit out next) v (contents w y) =
      Turing.TM2.stepAux next v (contents w (out ++ y)) := by
  induction out generalizing next y with
  | nil => rfl
  | cons b bs ih =>
    rw [emit, ih]
    simp

private abbrev Step {B q : Nat} (table : Fin q → Word × Word) :
    Config B q → Option (Config B q) := Turing.TM2.step (instruction table)

private abbrev Runs {B q : Nat} (table : Fin q → Word × Word)
    (s t : Config B q) (time : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Step table) s (some t) time)

private theorem one_step {B q : Nat} {table : Fin q → Word × Word} {s t : Config B q}
    (h : Step table s = some t) : Runs table s t 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem time_weaken {B q : Nat} {table : Fin q → Word × Word} {s t : Config B q}
    {r n : Nat} (h : Runs table s t r) (hle : r ≤ n) : Runs table s t n :=
  h.elim fun proof => ⟨⟨proof.toEvalsTo, proof.steps_le_m.trans hle⟩⟩

private theorem next_step {B q : Nat} {table : Fin q → Word × Word} {s t u : Config B q}
    {r n : Nat} (h : Step table s = some t) (ht : Runs table t u r) (hle : r + 1 ≤ n) :
    Runs table s u n := by
  obtain ⟨ht⟩ := ht
  obtain ⟨hs⟩ := one_step h
  exact time_weaken ⟨StateTransition.EvalsToInTime.trans (Step table) 1 r s t u hs ht⟩ hle

private theorem lookup_discard {B q : Nat} (table : Fin q → Word × Word)
    (rest : Word) (v : Option Bool) :
    Runs table (config (B := B) (some (.inr none)) v rest []) (config none none [] [])
      (rest.length + 1) := by
  induction rest generalizing v with
  | nil => exact one_step (by simp [Step, config, instruction, finish])
  | cons b bs ih =>
    refine next_step (t := config (some (.inr none)) (some b) bs []) ?_ (ih _) ?_
    · simp [Step, config, instruction]
    · simp

private theorem lookup_finish {B q : Nat} (table : Fin q → Word × Word)
    (v : Option Bool) (i : Option (Fin q)) :
    Runs table (config (B := B) (some (.inr i)) v [] [])
      (config none none [] (i.elim [] (fun k => (table k).2))) 1 := by
  cases i with
  | none => exact lookup_discard table [] v
  | some k =>
    apply one_step
    simp [Step, config, instruction, stepAux_emit, finish]

private theorem lookup_overflow {q : Nat} (table : Fin q → Word × Word) {B : Nat}
    (bound : ∀ k, (table k).1.length ≤ B) (w : Word) (h : B < w.length) :
    lookupIndexed table w = [] := by
  unfold lookupIndexed
  cases he : selectKey table w with
  | none => rfl
  | some k =>
    have hm := List.find?_some he
    have hw : (table k).1 = w := by simpa using hm
    have hk := bound k
    rw [hw] at hk
    omega

private theorem lookup_run {B q : Nat} (table : Fin q → Word × Word)
    (bound : ∀ k, (table k).1.length ≤ B)
    (pref : {xs : Word // xs.length ≤ B}) (rest : Word) (v : Option Bool) :
    Runs table (config (some (.inl pref)) v rest [])
      (config none none [] (lookupIndexed table (pref.val ++ rest))) (rest.length + 2) := by
  induction rest generalizing pref v with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.zero_add]
    refine next_step (t := config (some (.inr (selectKey table pref.val))) none [] []) ?_
      (lookup_finish table none _) (by decide)
    simp [Step, config, instruction]
  | cons b bs ih =>
    by_cases hb : pref.val.length < B
    · have h : (pref.val ++ [b]).length ≤ B := by simpa using hb
      let more : {xs : Word // xs.length ≤ B} := ⟨pref.val ++ [b], h⟩
      have hnext := ih more (some b)
      simp only [more, List.append_assoc, List.singleton_append] at hnext
      refine next_step (t := config (some (.inl more)) (some b) bs []) ?_ hnext ?_
      · simp [Step, config, instruction, hb, more]
      · simp only [List.length_cons]; omega
    · have hlen : B < (pref.val ++ b :: bs).length := by
        simp only [List.length_append, List.length_cons]
        omega
      rw [lookup_overflow table bound _ hlen]
      refine next_step (t := config (some (.inr none)) (some b) bs []) ?_
        (lookup_discard table bs (some b)) ?_
      · simp [Step, config, instruction, hb]
      · simp only [List.length_cons]; omega

private theorem lookupIndexed_polyTime {B q : Nat} (table : Fin q → Word × Word)
    (bound : ∀ k, (table k).1.length ≤ B) :
    TimeModelSpec.polyTime id id (lookupIndexed table) := by
  let tm := lookupMachine B table
  let machine : Turing.TM2ComputableInPolyTime id id (lookupIndexed table) :=
    { tm := tm
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + 2
      outputsFun := fun w => by
        have h := lookup_run table bound ⟨[], Nat.zero_le B⟩ w none
        have hinit : Turing.initList tm w =
            config (some (.inl ⟨[], Nat.zero_le B⟩)) none w [] := by
          change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
          congr 1
          funext k
          cases k <;> rfl
        have hhalt : Turing.haltList tm (lookupIndexed table w) =
            config none none [] (lookupIndexed table w) := by
          change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
          congr 1
          funext k
          cases k <;> rfl
        change StateTransition.EvalsToInTime (Step table)
          (Turing.initList tm (w.map id))
          (some (Turing.haltList tm ((lookupIndexed table w).map id))) _
        simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        change StateTransition.EvalsToInTime (Step table)
          (Turing.initList tm w) (some (Turing.haltList tm (lookupIndexed table w))) (w.length + 2)
        rw [hinit, hhalt]
        exact Classical.choice h }
  have finiteStacks : Nonempty (∀ k, Fintype (tm.Γ k)) := by
    change Nonempty (Stack → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨machine, finiteStacks⟩

private theorem lookupWord_indexed (table : List (Word × Word)) (w : Word) :
    lookupWord table w = lookupIndexed (fun k : Fin table.length => table[k]) w := by
  rw [lookupWord, lookupIndexed, selectKey]
  have h := List.find?_map (f := fun k : Fin table.length => table[k])
    (p := fun r : Word × Word => r.1 == w) (l := List.finRange table.length)
  have hlist : (List.finRange table.length).map (fun k : Fin table.length => table[k]) = table := by
    apply List.ext_getElem
    · simp
    · simp
  rw [hlist] at h
  rw [h]
  simp only [Function.comp_def]
  cases (List.finRange table.length).find? (fun k => table[k].1 == w) <;> rfl

theorem lookupWord_polyTime (table : List (Word × Word)) :
    TimeModelSpec.polyTime id id (lookupWord table) := by
  simp only [funext (lookupWord_indexed table)]
  let B := (table.map fun r => r.1.length).sum
  refine lookupIndexed_polyTime (B := B) _ ?_
  intro i
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.getElem_mem i.isLt))

end FiniteLookup

section Scalars

private def allFieldOps : List FieldOp :=
  [.add, .sub, .mul, .div, .inv]

private theorem mem_allFieldOps (op : FieldOp) : op ∈ allFieldOps := by
  cases op <;> simp [allFieldOps]

private theorem fieldCode_injective : Function.Injective FieldOp.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [FieldOp.code]

private def allowedPrimes (m : Nat) : List Nat :=
  (List.range m).filter fun p => decide (p.Prime ∧ p ∣ m - 1)

private theorem allowedPrime_spec {m p : Nat} : p ∈ allowedPrimes m ↔
    p < m ∧ p.Prime ∧ p ∣ m - 1 := by
  simp [allowedPrimes]

private def scalarRequests (m : Nat) : List Request :=
  (allowedPrimes m).attach.flatMap fun p =>
    let hp := (allowedPrime_spec.mp p.property).2.1
    allFieldOps.flatMap fun op =>
      (List.finRange p.val).flatMap fun a =>
        (List.finRange p.val).map fun b => Request.field p.val hp op a.val b.val

private def scalarTable (m : Nat) : List (Word × Word) :=
  (scalarRequests m).map fun r => (r.encode, r.result)

/-- Lookup in the fixed scalar operation dictionary. A malformed record gives
the empty word even if it begins with a valid field operation. -/
def scalarWord (m : Nat) (w : Word) : Word :=
  lookupWord (scalarTable m) w

private theorem mem_scalarRequests {m : Nat} (hm : 3 ≤ m) (r : Request) :
    r ∈ scalarRequests m ↔
      ∃ (p : Nat) (hp : p.Prime) (op : FieldOp) (a b : ZMod p),
        p ∣ m - 1 ∧ Request.field p hp op a b = r := by
  constructor
  · intro hr
    simp only [scalarRequests, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, _, op, _, a, _, b, _, rfl⟩ := hr
    exact ⟨p.val, _, op, a.val, b.val, (allowedPrime_spec.mp p.property).2.2, rfl⟩
  · rintro ⟨p, hp, op, a, b, hd, rfl⟩
    have hlt : p < m := by
      have := Nat.le_of_dvd (n := m - 1) (by omega) hd
      omega
    let P : {x : Nat // x ∈ allowedPrimes m} := ⟨p, allowedPrime_spec.mpr ⟨hlt, hp, hd⟩⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let A : Fin p := ⟨a.val, ZMod.val_lt a⟩
    let B : Fin p := ⟨b.val, ZMod.val_lt b⟩
    simp only [scalarRequests, List.mem_flatMap, List.mem_map]
    refine ⟨P, List.mem_attach _ _, op, mem_allFieldOps op, A, List.mem_finRange A,
      B, List.mem_finRange B, ?_⟩
    change Request.field p hp op (a.val : ZMod p) (b.val : ZMod p) = _
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem readUnary_prefix (n : Nat) (r : Word) :
    TimeModelSpec.readUnary (TimeModelSpec.unary n ++ r) = some (n, r) := by
  induction n with
  | zero => simp [TimeModelSpec.unary, TimeModelSpec.readUnary]
  | succ n ih =>
    have hcons : TimeModelSpec.unary (n + 1) ++ r = true :: (TimeModelSpec.unary n ++ r) := by
      simp [TimeModelSpec.unary, List.replicate_succ]
    rw [hcons]
    simp [TimeModelSpec.readUnary, ih]

private theorem unaryFields_injective :
    Function.Injective (List.flatMap TimeModelSpec.unary) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hr := congrArg TimeModelSpec.readUnary h
      simp [TimeModelSpec.readUnary, readUnary_prefix] at hr
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have hr := congrArg TimeModelSpec.readUnary h
      simp [TimeModelSpec.readUnary, readUnary_prefix] at hr
    | cons y ys =>
      have hr := congrArg TimeModelSpec.readUnary h
      simp only [List.flatMap_cons, readUnary_prefix, Option.some.injEq, Prod.mk.injEq] at hr
      exact congrArg₂ List.cons hr.1 (ih hr.2)

private theorem field_encode_inj {p q : Nat} {hp : p.Prime} {hq : q.Prime}
    {op op' : FieldOp} {a b : ZMod p} {a' b' : ZMod q}
    (h : (Request.field p hp op a b).encode = (Request.field q hq op' a' b').encode) :
    Request.field p hp op a b = Request.field q hq op' a' b' := by
  have hfields : [0, p, op.code, a.val, b.val] = [0, q, op'.code, a'.val, b'.val] := by
    apply unaryFields_injective
    simpa only [Request.encode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using h
  simp only [List.cons.injEq, true_and, and_true] at hfields
  obtain ⟨rfl, ho, ha, hb⟩ := hfields
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [fieldCode_injective ho, ZMod.val_injective p ha, ZMod.val_injective p hb]

theorem scalarWordSubroutine : ScalarWordSubroutine := by
  intro m hm
  refine ⟨scalarWord m, lookupWord_polyTime _, ?_, ?_⟩
  · intro p hp op a b hd
    let r := Request.field p hp op a b
    have hmem : (r.encode, r.result) ∈ scalarTable m :=
      List.mem_map_of_mem ((mem_scalarRequests hm _).mpr ⟨p, hp, op, a, b, hd, rfl⟩)
    change lookupWord (scalarTable m) r.encode = r.result
    unfold lookupWord
    cases he : (scalarTable m).find? (fun row => row.1 == r.encode) with
    | none =>
      exact False.elim (List.find?_eq_none.mp he _ hmem (beq_self_eq_true _))
    | some row =>
      have hfind : (row.1 == r.encode) = true := List.find?_some (p := fun (r₀ : Word × Word) => r₀.1 == r.encode) he
      have hkey : row.1 = r.encode := beq_iff_eq.mp hfind
      have hrow := List.mem_of_find?_eq_some he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨q, hq, op', a', b', _, rfl⟩ := (mem_scalarRequests hm _).mp hs
      change (Request.field q hq op' a' b').result = r.result
      exact congrArg Request.result (field_encode_inj hkey)
  · intro w h
    change lookupWord (scalarTable m) w = []
    unfold lookupWord
    have hn : (scalarTable m).find? (fun row => row.1 == w) = none := by
      apply List.find?_eq_none.mpr
      intro row hrow hkey
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨p, hp, op, a, b, hd, rfl⟩ := (mem_scalarRequests hm _).mp hr
      exact h ⟨p, hp, op, a, b, hd, beq_iff_eq.mp hkey⟩
    rw [hn]
    rfl

end Scalars

section Dispatch

/-- The first field identifies the routine and is independent of all dimensions. -/
def opcode : Request → Fin 10
  | .field .. => 0
  | .entry .. => 1
  | .eval .. => 2
  | .compose .. => 3
  | .eliminate .. => 4
  | .pull .. => 5
  | .scopeRows .. => 6
  | .select .. => 7
  | .masks .. => 8
  | .seeds .. => 9

theorem readOpcode (r : Request) :
    ∃ rest, TimeModelSpec.readUnary r.encode = some ((opcode r).val, rest) := by
  cases r <;>
    simp only [Request.encode, List.append_assoc, readUnary_prefix, Option.some.injEq,
      Prod.mk.injEq, opcode] <;>
    exact ⟨_, rfl, rfl⟩

private def BranchAgreement (m k : Nat) (tags : List Nat) (run : Word → Word) : Prop :=
  (∀ r : Request, r.valid m k → (opcode r).val ∈ tags → run r.encode = r.result) ∧
  (∀ w, (¬ ∃ r : Request, r.valid m k ∧ r.encode = w) → run w = [])

private theorem scalarBranch (m k : Nat) (hm : 3 ≤ m) :
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      BranchAgreement m k [0] run := by
  obtain ⟨run, htime, hgood, hbad⟩ := scalarWordSubroutine m hm
  refine ⟨run, htime, ?_, ?_⟩
  · intro r hr htag
    cases r <;> simp [opcode] at htag
    case field p hp op a b =>
      exact hgood p hp op a b (hr.1 p (Finset.mem_singleton_self p))
  · intro w hw
    apply hbad
    rintro ⟨p, hp, op, a, b, hd, he⟩
    exact hw ⟨.field p hp op a b, ⟨fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hd,
      trivial⟩, he⟩

/-- Translate a dense-kernel request by preserving the same prime spaces,
rows, and matrix entries. -/
private def fromDense : DenseMatrixWordsSpec.Request → Request
  | .entry P a M p i j => .entry P a (fun q => ⟨(M q).offset, (M q).coeff⟩) p i j
  | .eval P a M x => .eval P a (fun q => ⟨(M q).offset, (M q).coeff⟩) x
  | .compose P a b M N =>
    .compose P a b (fun q => ⟨(M q).offset, (M q).coeff⟩)
      (fun q => ⟨(N q).offset, (N q).coeff⟩)
  | .pull P a M e => .pull P a (fun q => ⟨(M q).offset, (M q).coeff⟩) e

private theorem fromDense_valid (m k : Nat) (r : DenseMatrixWordsSpec.Request)
    (h : ∀ p ∈ r.space, p ∣ m - 1) : (fromDense r).valid m k := by
  cases r <;> exact ⟨h, trivial⟩

private theorem fromDense_encode (r : DenseMatrixWordsSpec.Request) :
    (fromDense r).encode = r.encode := by
  cases r <;> rfl

private theorem fromDense_result (r : DenseMatrixWordsSpec.Request) :
    (fromDense r).result = r.result := by
  cases r with
  | entry | eval | compose => rfl
  | pull P a M e => cases e <;> rfl

private theorem denseBranch (m k : Nat) (hm : 3 ≤ m) :
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      BranchAgreement m k [1, 2, 3, 5] run := by
  obtain ⟨run, htime, hgood, hbad⟩ := DenseMatrixWords.wordSubroutine m hm
  refine ⟨run, htime, ?_, ?_⟩
  · have hmatch (r : DenseMatrixWordsSpec.Request) (hr : ∀ p ∈ r.space, p ∣ m - 1) :
        run (fromDense r).encode = (fromDense r).result := by
      simpa only [fromDense_encode, fromDense_result] using hgood r hr
    intro r hr htag
    cases r with
    | entry P a M p i j =>
      exact hmatch (.entry P a (fun q => ⟨(M q).offset, (M q).coeff⟩) p i j) hr.1
    | eval P a M x =>
      exact hmatch (.eval P a (fun q => ⟨(M q).offset, (M q).coeff⟩) x) hr.1
    | compose P a b M N =>
      exact hmatch
        (.compose P a b (fun q => ⟨(M q).offset, (M q).coeff⟩)
          (fun q => ⟨(N q).offset, (N q).coeff⟩)) hr.1
    | pull P a M e =>
      exact hmatch (.pull P a (fun q => ⟨(M q).offset, (M q).coeff⟩) e) hr.1
    | field | eliminate | scopeRows | select | masks | seeds =>
      simp [opcode] at htag
  · intro w hw
    apply hbad
    rintro ⟨r, hr, hword⟩
    exact hw ⟨fromDense r, fromDense_valid m k r hr, (fromDense_encode r).trans hword⟩

/-- The encoded result stores the composed coefficients in the same dense
format, with a uniform polynomial bound in the encoded request length. -/
theorem composeResult_length {m : Nat} (hm : 3 ≤ m)
    {P : PrimeSpace} {a b : Dimensions P} (M : Dense P b P.dimension) (N : Dense P a b)
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) :
    let r := Request.compose P a b M N
    r.result.length ≤ 1 + P.primes.card * (r.encode.length * ((r.encode.length + 1) * m)) :=
  DenseMatrixWords.composeResult_length hm
    (fun p => ⟨(M p).offset, (M p).coeff⟩)
    (fun p => ⟨(N p).offset, (N p).coeff⟩) hp

private theorem elimination_input (P : PrimeSpace) (rows : List (Equation P)) :
    (Request.eliminate P rows).encode = EliminationWordsSpec.encodeInput P rows := by
  simp only [Request.encode, EliminationWordsSpec.encodeInput, FieldArithmeticSpec.encodeList,
    List.append_assoc]
  rfl

private theorem elimination_result (P : PrimeSpace) (rows : List (Equation P)) :
    (Request.eliminate P rows).result = EliminationWordsSpec.encodeResult P rows := by
  rfl

private theorem eliminationBranch (m k : Nat) (hm : 3 ≤ m) :
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      BranchAgreement m k [4] run := by
  obtain ⟨run, htime, hgood, hbad⟩ := EliminationWords.wordSubroutine m hm
  refine ⟨run, htime, ?_, ?_⟩
  · intro r hv htag
    cases r <;> simp [opcode] at htag
    case eliminate P rows =>
      rw [elimination_input, elimination_result]
      exact hgood P rows hv.1
  · intro w hw
    apply hbad
    intro ⟨P, rows, hp, hencode⟩
    exact hw ⟨.eliminate P rows, ⟨hp, trivial⟩,
      (elimination_input P rows).trans hencode⟩

private def fromScoped (r : ScopedFieldWordsSpec.Request) : Request :=
  match r with
  | .scopeRows P tables => .scopeRows P (tables.map fun T => ⟨T.selected, T.rows⟩)
  | .select P s x => .select P s x
  | .masks P n owner values s x => .masks P n owner values s x
  | .seeds P => .seeds P

private theorem fromScoped_valid {m k : Nat} (r : ScopedFieldWordsSpec.Request) :
    (fromScoped r).valid m k ↔ r.valid m k := by
  cases r with
  | scopeRows P ts =>
    change (validArity P m ∧
      ∀ T ∈ ts.map (fun T => (⟨T.selected, T.rows⟩ : ScopeRows P)), T.selected.card ≤ k) ↔
      (validArity P m ∧ ∀ T ∈ ts, T.selected.card ≤ k)
    simp only [List.forall_mem_map]
  | select | masks | seeds => rfl

private theorem fromScoped_encode (r : ScopedFieldWordsSpec.Request) :
    (fromScoped r).encode = r.encode := by
  cases r with
  | scopeRows =>
    simp only [fromScoped, Request.encode, ScopedFieldWordsSpec.Request.encode, encodeList,
      ScopedFieldWordsSpec.encodeList, List.length_map, List.flatMap_map]
    rfl
  | select | masks | seeds => rfl

private theorem fromScoped_result (r : ScopedFieldWordsSpec.Request) :
    (fromScoped r).result = r.result := by
  cases r with
  | scopeRows =>
    simp only [fromScoped, Request.result, ScopedFieldWordsSpec.Request.result, initialEquations,
      ScopedFieldWordsSpec.initialEquations, List.flatMap_map]
    rfl
  | select | masks | seeds => rfl

private theorem exists_fromScoped (r : Request) (htag : (opcode r).val ∈ [6, 7, 8, 9]) :
    ∃ s : ScopedFieldWordsSpec.Request, fromScoped s = r := by
  cases r with
  | scopeRows P ts =>
    refine ⟨.scopeRows P (ts.map fun T => ⟨T.selected, T.rows⟩), ?_⟩
    simp [fromScoped, List.map_map, Function.comp_def]
  | select P s x => exact ⟨.select P s x, rfl⟩
  | masks P n owner values s x => exact ⟨.masks P n owner values s x, rfl⟩
  | seeds P => exact ⟨.seeds P, rfl⟩
  | field | entry | eval | compose | eliminate | pull => simp [opcode] at htag

private theorem scopedBranch (m k : Nat) (hm : 3 ≤ m) :
    ∃ run : Word → Word, TimeModelSpec.polyTime id id run ∧
      BranchAgreement m k [6, 7, 8, 9] run := by
  obtain ⟨run, htime, hgood, hbad⟩ := ScopedFieldWords.wordSubroutine m k hm
  refine ⟨run, htime, ?_, ?_⟩
  · intro r hr htag
    obtain ⟨s, rfl⟩ := exists_fromScoped r htag
    rw [fromScoped_encode, fromScoped_result]
    exact hgood s ((fromScoped_valid s).mp hr)
  · intro w hw
    apply hbad w
    rintro ⟨s, hs, he⟩
    exact hw ⟨fromScoped s, (fromScoped_valid s).mpr hs, (fromScoped_encode s).trans he⟩

private def branches (scalar dense elimination scopeRun : Word → Word) (i : Fin 10) :
    Word → Word :=
  if i.val = 0 then scalar
  else if i.val = 4 then elimination
  else if i.val < 6 then dense
  else scopeRun

/-- The fixed-template word machine uses the same request and result bits
as the arithmetic kernels, and rejects every word outside the request format. -/
theorem wordSubroutine : WordSubroutine := by
  intro m k hm
  obtain ⟨scalar, hScalarTime, hScalar⟩ := scalarBranch m k hm
  obtain ⟨dense, hDenseTime, hDense⟩ := denseBranch m k hm
  obtain ⟨elimination, hElimTime, hElim⟩ := eliminationBranch m k hm
  obtain ⟨scopeRun, hScopedTime, hScoped⟩ := scopedBranch m k hm
  let tags := List.range 10
  let branch (i : Fin tags.length) := branches scalar dense elimination scopeRun
    ⟨i.val, by simpa [tags] using i.isLt⟩
  have hd : tags.Nodup := List.nodup_range
  refine ⟨UnaryWordDispatcherSpec.dispatch tags branch,
    unaryWordDispatch_polyTime tags hd branch ?_, ?_, ?_⟩
  · intro i
    change TimeModelSpec.polyTime id id (branches scalar dense elimination scopeRun _)
    unfold branches
    split
    · exact hScalarTime
    split
    · exact hElimTime
    split
    · exact hDenseTime
    · exact hScopedTime
  · intro r hr
    obtain ⟨rest, hread⟩ := readOpcode r
    let i : Fin tags.length := ⟨(opcode r).val, by simp [tags]⟩
    have htag : TimeModelSpec.readUnary r.encode = some (tags.get i, rest) := by
      simpa [tags, i, List.get_eq_getElem] using hread
    rw [unaryWordDispatch_of_tag hd branch r.encode rest i htag]
    change branches scalar dense elimination scopeRun (opcode r) r.encode = r.result
    cases r <;> simp [branches, opcode] <;>
      first
      | exact hScalar.1 _ hr (by simp [opcode])
      | exact hDense.1 _ hr (by simp [opcode])
      | exact hElim.1 _ hr (by simp [opcode])
      | exact hScoped.1 _ hr (by simp [opcode])
  · intro w hw
    unfold UnaryWordDispatcherSpec.dispatch
    split
    · rfl
    · split
      · rfl
      · change branches scalar dense elimination scopeRun _ w = []
        unfold branches
        split
        · exact hScalar.2 w hw
        split
        · exact hElim.2 w hw
        split
        · exact hDense.2 w hw
        · exact hScoped.2 w hw

end Dispatch

section Storage

private theorem flatMap_length_le {α : Type*} (xs : List α) (f : α → Word) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  rw [List.length_flatMap]
  simpa [Nat.mul_comm] using
    (List.sum_le_length_nsmul (xs.map fun x => (f x).length) n (by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact h x hx))

/-- Bound the storage of an affine map between rounds by counting the encoded
offset and coefficients. A zero-width input still has one offset per output. -/
theorem encodeDense_length : DenseStorage := by
  intro P a b M n bound hp ha hb
  have scalarLen (p : P.primes) (x : P.Scalar p) : (TimeModelSpec.unary x.val).length ≤ bound := by
    simp only [TimeModelSpec.unary, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add]
    exact (ZMod.val_lt x).trans_le (hp p)
  unfold encodeDense
  have hlen : ((Finset.univ : Finset P.primes).sort (· ≤ ·)).length = P.primes.card := by simp
  rw [← hlen]
  apply flatMap_length_le
  intro p _
  have h := flatMap_length_le (List.finRange (b p)) (fun i =>
    TimeModelSpec.unary ((M p).offset i).val ++
      (List.finRange (a p)).flatMap fun j => TimeModelSpec.unary ((M p).coeff i j).val)
    ((n + 1) * bound) (by
      intro i _
      rw [List.length_append]
      have hcoeff := flatMap_length_le (List.finRange (a p))
        (fun j => TimeModelSpec.unary ((M p).coeff i j).val) bound
        (by intro j _; exact scalarLen p _)
      rw [List.length_finRange] at hcoeff
      calc
        _ ≤ bound + a p * bound := Nat.add_le_add (scalarLen p _) hcoeff
        _ ≤ (n + 1) * bound := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm bound]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (ha p)) _)
  rw [List.length_finRange] at h
  exact h.trans (Nat.mul_le_mul_right _ (hb p))

theorem encodeDense_length_fixed {m : Nat} (hm : 3 ≤ m)
    {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b) (n : Nat)
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) (ha : ∀ p, a p ≤ n) (hb : ∀ p, b p ≤ n) :
    (encodeDense M).length ≤ m * (n * ((n + 1) * m)) := by
  have hlt (p : Nat) (h : p ∈ P.primes) : p < m := by
    have := Nat.le_of_dvd (n := m - 1) (by omega) (hp p h)
    omega
  have hcount : P.primes.card ≤ m := by
    rw [← Finset.card_range m]
    exact Finset.card_le_card fun p h => Finset.mem_range.mpr (hlt p h)
  exact (encodeDense_length M n m (fun p => (hlt p.val p.property).le) ha hb).trans
    (Nat.mul_le_mul_right _ hcount)

/-- Successful learning rounds keep the prime labels and only remove free
coordinates. Hence the initial dimension bounds apply to every retabulation. -/
theorem refinementDimensions : RefinementDimensions.{u,v} := by
  intro m V _ _ D A F G round h
  have hrefine (rows : List (Equation F.space.toPrimeSpace))
      (hr : FiniteDecisionSpec.refineFamily F rows = some G) :
      ∃ hp : G.space.primes = F.space.primes, ∀ p : F.space.primes,
        G.space.dimension ⟨p.val, Eq.mpr (congrArg (fun s : Finset Nat => p.val ∈ s) hp)
          p.property⟩ ≤ F.space.dimension p := by
    cases he : eliminate F.space.toPrimeSpace rows with
    | none => simp [FiniteDecisionSpec.refineFamily, he] at hr
    | some C =>
      simp only [FiniteDecisionSpec.refineFamily, he, Option.map_some, Option.some.injEq] at hr
      subst G
      refine ⟨rfl, fun p => ?_⟩
      change (blockCoordinates F.space.toPrimeSpace C.free p).card ≤ F.space.dimension p
      simpa using Finset.card_le_univ (blockCoordinates F.space.toPrimeSpace C.free p)
  cases round with
  | accept | reject | noComponent => simp [FiniteDecisionSpec.affineRefinement] at h
  | linked eq => exact hrefine _ h
  | nonlinked s rows => exact hrefine _ h

end Storage

end TopicsUA.CSP.Runtime.FieldArithmetic
