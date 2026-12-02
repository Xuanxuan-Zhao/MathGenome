import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.PreservedTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CongruenceCorrespondence

/-! Affine relation tables over prime fields (ZA04). -/

namespace TopicsUA.CSP.Affine

open UniversalAlgebra
open scoped BigOperators

universe u v w

private theorem sum_op {m : ℕ} (P : PrimeLinearSpace m)
    (s : (OperationIdentitiesSpec.signature m).Symbol)
    (a : Fin ((OperationIdentitiesSpec.signature m).arity s) → P.Point) :
    P.algebra.op s a = ∑ j : Fin m, a j := by
  change (Fin m → P.Point) at a
  funext p i
  simp only [PrimeLinearSpace.algebra, PrimeSpace.sumInputs, Finset.sum_apply]
  rfl

private theorem sum_const_point {m : ℕ} (P : PrimeLinearSpace m) (x : P.Point) :
    (∑ _j : Fin m, x) = x := by
  have hm := P.validArity.1
  funext p i
  have h : ((m - 1 : ℕ) : P.Scalar p) = 0 :=
    (ZMod.natCast_eq_zero_iff (m - 1) p.val).mpr
      (P.validArity.2 p (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)))
  have hm' : (m : P.Scalar p) = 1 := by
    calc
      (m : P.Scalar p) = ((m - 1 + 1 : ℕ) : P.Scalar p) :=
        congrArg (fun n : ℕ => (n : P.Scalar p)) (by omega)
      _ = 1 := by rw [Nat.cast_add, h, Nat.cast_one, zero_add]
  simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hm', one_mul]

/-- Translation commutes with the designated sum. -/
private def translation {m : ℕ} (P : PrimeLinearSpace m) (b : P.Point) :
    Hom P.algebra P.algebra where
  toFun x := x - b
  map_op' s a := by
    change P.algebra.op s a - b = P.algebra.op s (fun j : Fin m => a j - b)
    calc
      _ = (∑ j : Fin m, a j) - b := congrArg (· - b) (sum_op P s a)
      _ = ∑ j : Fin m, (a j - b) := by
        change (Fin m → P.Point) at a
        rw [Finset.sum_sub_distrib, sum_const_point]
      _ = _ := (sum_op P s (fun j => a j - b)).symm

/-- At positive arity with at least two slots, padding with zero gives addition.
Finite additive order then gives the inverses in the additive closure. -/
private theorem subgroup_of_sum_closed {G : Type*} [AddCommGroup G] [Finite G]
    {m : ℕ} (hm : 2 ≤ m) (U : Set G) (hzero : 0 ∈ U)
    (hsum : ∀ a : Fin m → G, (∀ j, a j ∈ U) → (∑ j, a j) ∈ U) :
    (AddSubgroup.closure U : Set G) = U := by
  let i : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  have hik : i ≠ k := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let M : AddSubmonoid G :=
    { carrier := U
      zero_mem' := hzero
      add_mem' := fun {x y} hx hy => by
        let a : Fin m → G := fun j =>
          Pi.single (M := fun _ => G) i x j + Pi.single (M := fun _ => G) k y j
        have ha : ∀ j, a j ∈ U := by
          intro j
          by_cases hji : j = i
          · subst j
            simpa [a, Pi.single_eq_of_ne hik] using hx
          by_cases hjk : j = k
          · subst j
            simpa [a, Pi.single_eq_of_ne hik.symm] using hy
          · simpa [a, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjk] using hzero
        simpa only [a, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] using hsum a ha }
  have hM : (AddSubgroup.closure U).toAddSubmonoid ≤ M := by
    rw [AddSubgroup.closure_toAddSubmonoid_of_finite]
    exact AddSubmonoid.closure_le.mpr (fun _ h => h)
  exact Set.Subset.antisymm hM AddSubgroup.subset_closure

/-- Using the product of the other primes and its inverse at the selected
prime, obtain multiplication by a natural number which projects to one block. -/
private theorem exists_block_projection (P : PrimeSpace) (p : P.primes) :
    ∃ n : ℕ, ∀ x : P.Point, n • x = Pi.single p (x p) := by
  let T : Finset P.primes := Finset.univ.erase p
  let d : ℕ := ∏ q ∈ T, q.val
  have hd : (d : P.Scalar p) ≠ 0 := by
    simp only [d, Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq hcast
    have hdiv := (ZMod.natCast_eq_zero_iff q.val p.val).mp hcast
    have hpq := ((P.isPrime q.val q.property).dvd_iff_eq
      (P.isPrime p.val p.property).ne_one).mp hdiv
    exact (Finset.ne_of_mem_erase hq) (Subtype.ext hpq)
  let n : ℕ := ((d : P.Scalar p)⁻¹).val * d
  refine ⟨n, fun x => ?_⟩
  funext q i
  change n • x q i = Pi.single p (x p) q i
  by_cases h : q = p
  · subst q
    have hn : (n : P.Scalar p) = 1 := by
      rw [show n = ((d : P.Scalar p)⁻¹).val * d from rfl,
        Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd]
    simp [nsmul_eq_mul, hn]
  · have hq : q ∈ T := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
    have hcast : (d : P.Scalar q) = 0 := by
      simp only [d, Nat.cast_prod]
      exact Finset.prod_eq_zero hq (ZMod.natCast_self q.val)
    have hn : (n : P.Scalar q) = 0 := by
      simp only [n, Nat.cast_mul, hcast, mul_zero]
    simp [nsmul_eq_mul, hn, Pi.single_eq_of_ne h]

private def blockSubmodule (P : PrimeSpace) (H : AddSubgroup P.Point) (p : P.primes) :
    Submodule (P.Scalar p) (P.Block p) where
  carrier := {x | Pi.single p x ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change AddMonoidHom.single (fun q : P.primes => P.Block q) p (x + y) ∈ H
    rw [map_add]
    exact H.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change Pi.single p (c • x) ∈ H
    have h : c.val • Pi.single p x ∈ H := H.nsmul_mem hx _
    have heq : c.val • Pi.single p x = Pi.single p (c • x) := by
      funext q i
      by_cases hqp : q = p
      · subst q
        simp [nsmul_eq_mul, smul_eq_mul]
      · simp [Pi.single_eq_of_ne hqp]
    rwa [heq] at h

private theorem mem_iff_mem_blocks (P : PrimeSpace) (H : AddSubgroup P.Point)
    (x : P.Point) : x ∈ H ↔ ∀ p : P.primes, x p ∈ blockSubmodule P H p := by
  constructor
  · intro hx p
    obtain ⟨n, hn⟩ := exists_block_projection P p
    change Pi.single p (x p) ∈ H
    rw [← hn]
    exact H.nsmul_mem hx n
  · intro hx
    have hsum : ∑ p : P.primes, Pi.single p (x p) = x := by
      funext p
      rw [Finset.sum_apply, Finset.sum_pi_single]
      simp
    rw [← hsum]
    exact H.sum_mem fun p _ => hx p

private theorem exists_direction {m : ℕ} (P : PrimeLinearSpace m)
    {R : Set P.Point} (hR : IsSubuniverse P.algebra R) {b : P.Point} (hb : b ∈ R) :
    ∃ W : ∀ p : P.primes, Submodule (P.Scalar p) (P.Block p),
      ∀ x, x ∈ R ↔ ∀ p : P.primes, x p - b p ∈ W p := by
  let U : Set P.Point := translation P b '' R
  have hU : IsSubuniverse P.algebra U := (translation P b).isSubuniverse_image hR
  have hzero : 0 ∈ U := ⟨b, hb, sub_self b⟩
  have hclosed : (AddSubgroup.closure U : Set P.Point) = U :=
    subgroup_of_sum_closed (le_trans (by decide : 2 ≤ 3) P.validArity.1) U hzero
      (fun a ha => sum_op P () a ▸ hU () a ha)
  refine ⟨blockSubmodule P.toPrimeSpace (AddSubgroup.closure U), fun x => ?_⟩
  have hx : x ∈ R ↔ x - b ∈ U := by
    refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    change y - b = x - b at hyx
    exact (sub_left_inj.mp hyx) ▸ hy
  exact hx.trans <| (Set.ext_iff.mp hclosed (x - b)).symm.trans
    (mem_iff_mem_blocks P.toPrimeSpace (AddSubgroup.closure U) (x - b))

theorem preserved_isAffine {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point)
    (hR : IsSubuniverse P.algebra R) (hne : R.Nonempty) : IsAffine R := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨W, hW⟩ := exists_direction P hR hb
  exact ⟨⟨b, W⟩, Set.ext (fun x => (hW x).symm)⟩

theorem full_iff_zero_and_units {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point)
    (hR : IsSubuniverse P.algebra R) :
    R = Set.univ ↔ 0 ∈ R ∧ ∀ c : P.Coordinate, P.toPrimeSpace.unit c ∈ R := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hz, hu⟩
    obtain ⟨W, hW⟩ := exists_direction P hR hz
    refine Set.eq_univ_of_forall fun x => (hW x).mpr fun p => ?_
    have hunit (i : Fin (P.dimension p)) : Pi.single i (1 : P.Scalar p) ∈ W p := by
      simpa [PrimeSpace.unit] using (hW (P.toPrimeSpace.unit ⟨p, i⟩)).mp (hu ⟨p, i⟩) p
    have hx : ∑ i : Fin (P.dimension p), (x p i) • Pi.single i (1 : P.Scalar p) = x p := by
      funext j
      simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply,
        Finset.sum_pi_single, Finset.mem_univ, ite_true]
    rw [Pi.zero_apply, sub_zero, ← hx]
    exact (W p).sum_mem fun i _ => (W p).smul_mem _ (hunit i)


/-- A proper preserved table omits the origin or a unit vector.
For the empty table, the origin already witnesses properness. -/
theorem ne_univ_iff_zero_or_unit_missing {m : ℕ} (P : PrimeLinearSpace m) (R : Set P.Point)
    (hR : IsSubuniverse P.algebra R) :
    R ≠ Set.univ ↔ 0 ∉ R ∨ ∃ c : P.Coordinate, P.toPrimeSpace.unit c ∉ R := by
  rw [ne_eq, full_iff_zero_and_units P R hR, not_and_or, not_forall]

/-- Collect the scalar positions of a finite family into blocks with equal prime. -/
theorem product_presentation {m : ℕ} {I : Type u} [Fintype I] (P : I → PrimeLinearSpace m)
    (hm : 3 ≤ m) : Nonempty (ProductPresentation P) := by
  let T : Finset ℕ := Finset.univ.biUnion fun i => (P i).primes
  let C := Σ i : I, (P i).Coordinate
  let primeOf : C → T := fun c =>
    ⟨c.2.1.val, Finset.mem_biUnion.mpr ⟨c.1, Finset.mem_univ _, c.2.1.property⟩⟩
  let Q : PrimeLinearSpace m :=
    { primes := T
      isPrime := fun p hp => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
        exact (P i).isPrime p hi
      dimension := fun p => Fintype.card {c : C // primeOf c = p}
      validArity := ⟨hm, fun p hp => by
        have hne : Nonempty {c : C // primeOf c = p} :=
          Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
        obtain ⟨⟨⟨i, q, j⟩, hq⟩⟩ := hne
        have hdiv := (P i).validArity.2 q (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
        exact (congrArg Subtype.val hq) ▸ hdiv⟩ }
  let e : Q.Coordinate ≃ C :=
    (Equiv.sigmaCongrRight fun p : T => (Fintype.equivFin {c : C // primeOf c = p}).symm).trans
      (Equiv.sigmaFiberEquiv primeOf)
  have he (c : Q.Coordinate) : (e c).2.1.val = c.1.val :=
    congrArg Subtype.val ((Fintype.equivFin {x : C // primeOf x = c.1}).symm c.2).property
  let flatten : (∀ i, (P i).Point) ≃ (∀ c : C, (P c.1).Scalar c.2.1) :=
    (Equiv.piCongrRight fun i =>
      (Equiv.piCurry fun (p : (P i).primes) (_ : Fin ((P i).dimension p)) => (P i).Scalar p).symm).trans
        (Equiv.piCurry fun i (c : (P i).Coordinate) => (P i).Scalar c.1).symm
  let reindex : (∀ c : C, (P c.1).Scalar c.2.1) ≃ (∀ c : Q.Coordinate, Q.Scalar c.1) :=
    (e.piCongr fun c => (ZMod.ringEquivCongr (he c)).symm.toEquiv).symm
  let group : (∀ i, (P i).Point) ≃ Q.Point :=
    flatten.trans <| reindex.trans
      (Equiv.piCurry fun (p : Q.primes) (_ : Fin (Q.dimension p)) => Q.Scalar p)
  have hgroup (a : ∀ i, (P i).Point) (c : Q.Coordinate) :
      group a c.1 c.2 = ZMod.ringEquivCongr (he c) (a (e c).1 (e c).2.1 (e c).2.2) := rfl
  let iso : AlgIso (Algebra.pi fun i => (P i).algebra) Q.algebra :=
    { toEquiv := group
      map_op' := fun s a => by
        funext p j
        let c : Q.Coordinate := ⟨p, j⟩
        change group ((Algebra.pi fun i => (P i).algebra).op s a) c.1 c.2 =
          ∑ k : Fin m, group (a k) c.1 c.2
        simp only [hgroup]
        exact map_sum (ZMod.ringEquivCongr (he c))
          (fun k => a k (e c).1 (e c).2.1 (e c).2.2) Finset.univ }
  exact ⟨⟨Q, e, he, iso, hgroup⟩⟩

theorem preserved_product_isAffine {m : ℕ} {I : Type u} (P : I → PrimeLinearSpace m)
    (Q : ProductPresentation P) (R : Set (∀ i, (P i).Point))
    (hR : IsSubuniverse (Algebra.pi fun i => (P i).algebra) R) (hne : R.Nonempty) :
    IsAffine (Q.coordinateIso '' R) :=
  preserved_isAffine Q.space _ (Q.coordinateIso.toHom.isSubuniverse_image hR)
    (hne.image Q.coordinateIso)

private theorem sum_op_block {m : ℕ} (P : PrimeLinearSpace m)
    (s : (OperationIdentitiesSpec.signature m).Symbol)
    (a : Fin ((OperationIdentitiesSpec.signature m).arity s) → P.Point) (p : P.primes) :
    (P.algebra.op s a) p = ∑ j : Fin m, a j p := by
  change (Fin m → P.Point) at a
  calc
    _ = (∑ j : Fin m, a j) p := congrFun (sum_op P s a) p
    _ = _ := Finset.sum_apply p Finset.univ a

/-- Reducing the dimensions of the blocks preserves validity of the common arity. -/
private abbrev resize {m : ℕ} (P : PrimeLinearSpace m) (d : P.primes → ℕ)
    (hd : ∀ p, d p ≤ P.dimension p) : PrimeLinearSpace m where
  primes := P.primes
  isPrime := P.isPrime
  dimension := d
  validArity := ⟨P.validArity.1, fun p hp =>
    P.validArity.2 p (Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hp) (hd p)))⟩

theorem primeLinear_subalgebra {m : ℕ} {A : Type u}
    {M : Algebra (OperationIdentitiesSpec.signature m) A}
    {R : Set A} (hR : IsSubuniverse M R)
    (hM : IsPrimeLinear M) (hne : R.Nonempty) : IsPrimeLinear hR.algebra := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  obtain ⟨a₀, ha₀⟩ := hne
  let b := e a₀
  have hb : b ∈ e '' R := ⟨a₀, ha₀, rfl⟩
  obtain ⟨W, hW⟩ := exists_direction P (e.toHom.isSubuniverse_image hR) hb
  let Q := resize P (fun p => Module.finrank (P.Scalar p) (W p)) fun p => by
    simpa only [PrimeSpace.Block, Module.finrank_fin_fun] using (W p).finrank_le
  let coord (p : P.primes) : W p ≃ₗ[P.Scalar p] Q.Block p :=
    (Module.finBasis (P.Scalar p) (W p)).equivFun
  let shift : Hom hR.algebra P.algebra :=
    (translation P b).comp (e.toHom.comp hR.inclusion)
  have hshift (a : R) (p : P.primes) : shift a p ∈ W p :=
    (hW (e a.val)).mp ⟨a.val, a.property, rfl⟩ p
  let point (a : R) (p : P.primes) : W p := ⟨shift a p, hshift a p⟩
  let f : Hom hR.algebra Q.algebra :=
    { toFun := fun a p => coord p (point a p)
      map_op' := fun s a => by
        funext p
        have hsum : point (hR.algebra.op s a) p = ∑ j : Fin m, point (a j) p := by
          apply Subtype.ext
          change shift (hR.algebra.op s a) p = _
          rw [shift.map_op, sum_op_block, Submodule.coe_sum]
        change coord p (point (hR.algebra.op s a) p) = _
        rw [sum_op_block, hsum, map_sum] }
  refine ⟨Q, ⟨f.toAlgIso ⟨?_, ?_⟩⟩⟩
  · intro a a' haa'
    apply Subtype.ext
    apply e.toEquiv.injective
    suffices e a.val - b = e a'.val - b by exact sub_left_inj.mp this
    funext p
    exact congrArg Subtype.val ((coord p).injective (congrFun haa' p))
  · intro y
    let d (p : P.primes) : W p := (coord p).symm (y p)
    let x : P.Point := (fun p => (d p).val) + b
    have hxd (p : P.primes) : x p - b p = (d p).val := add_sub_cancel_right _ _
    have hx : x ∈ e '' R := (hW x).mpr fun p => hxd p ▸ (d p).property
    obtain ⟨a, ha, hea⟩ := hx
    refine ⟨⟨a, ha⟩, funext fun p => ?_⟩
    change coord p (point ⟨a, ha⟩ p) = y p
    rw [← (coord p).apply_symm_apply (y p)]
    congr 1
    apply Subtype.ext
    change e a p - b p = (d p).val
    exact (congrArg (fun x : P.Point => x p - b p) hea).trans (hxd p)

theorem congruence_by_differences {m : ℕ} (P : PrimeLinearSpace m)
    (θ : Congruence P.algebra) :
    ∃ W : ∀ p : P.primes, Submodule (P.Scalar p) (P.Block p),
      ∀ a b : P.Point, θ a b ↔ ∀ p : P.primes, a p - b p ∈ W p := by
  let graph : Set (P.Point × P.Point) := {x | θ x.1 x.2}
  let H := AddSubgroup.closure graph
  have hg : (H : Set (P.Point × P.Point)) = graph := by
    apply subgroup_of_sum_closed (le_trans (by decide : 2 ≤ 3) P.validArity.1) graph
      (θ.refl 0)
    intro a ha
    change θ (∑ j, a j).1 (∑ j, a j).2
    let l (j : Fin m) := (a j).1
    let r (j : Fin m) := (a j).2
    have h : θ (∑ j, l j) (∑ j, r j) :=
      (congrArg₂ (fun x y => θ x y) (sum_op P () l) (sum_op P () r)).mp
        (θ.compatible () l r ha)
    have hl : (∑ j, a j).1 = ∑ j, l j :=
      map_sum (AddMonoidHom.fst P.Point P.Point) a Finset.univ
    have hr : (∑ j, a j).2 = ∑ j, r j :=
      map_sum (AddMonoidHom.snd P.Point P.Point) a Finset.univ
    rwa [hl, hr]
  have hrel (a b : P.Point) : θ a b ↔ (a, b) ∈ H :=
    (Set.ext_iff.mp hg (a, b)).symm
  let zeroClass : Set P.Point := {a | θ a 0}
  have hz : IsSubuniverse P.algebra zeroClass := by
    intro s a ha
    have h := θ.compatible s a (fun _ => 0) ha
    rw [sum_op P s (fun _ => 0), Finset.sum_const_zero] at h
    exact h
  obtain ⟨W, hW⟩ := exists_direction P hz (b := 0) (θ.refl 0)
  refine ⟨W, fun a b => ?_⟩
  have hdiff : θ a b ↔ θ (a - b) 0 := by
    rw [hrel a b, hrel (a - b) 0]
    have hdiag := (hrel b b).mp (θ.refl b)
    constructor
    · intro hab
      have h : (a, b) - (b, b) ∈ H := H.sub_mem hab hdiag
      simpa using h
    · intro hab
      have h : (a - b, 0) + (b, b) ∈ H := H.add_mem hab hdiag
      simpa using h
  exact hdiff.trans (by
    simpa only [zeroClass, Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero]
      using hW (a - b))

theorem primeLinear_quotient {m : ℕ} {A : Type u}
    {M : Algebra (OperationIdentitiesSpec.signature m) A}
    (hM : IsPrimeLinear M) (θ : Congruence M) : IsPrimeLinear θ.quotientAlgebra := by
  obtain ⟨P, ⟨e⟩⟩ := hM
  let φ : Congruence P.algebra := θ.comap e.symm.toHom
  obtain ⟨W, hW⟩ := congruence_by_differences P φ
  let Q := resize P (fun p => Module.finrank (P.Scalar p) (P.Block p ⧸ W p)) fun p => by
    calc
      _ ≤ Module.finrank (P.Scalar p) (P.Block p) :=
        (Nat.le_add_right _ _).trans (Module.finrank_quotient_add_finrank_le (W p))
      _ = P.dimension p := Module.finrank_fin_fun _
  let coord (p : P.primes) : (P.Block p ⧸ W p) ≃ₗ[P.Scalar p] Q.Block p :=
    (Module.finBasis (P.Scalar p) (P.Block p ⧸ W p)).equivFun
  let q (p : P.primes) : P.Block p →ₗ[P.Scalar p] Q.Block p :=
    (coord p).toLinearMap.comp (W p).mkQ
  let proj : Hom P.algebra Q.algebra :=
    { toFun := fun a p => q p (a p)
      map_op' := fun s a => by
        funext p
        simp only [sum_op_block, map_sum] }
  let f := proj.comp e.toHom
  have hproj : Function.Surjective proj := by
    intro b
    choose a ha using fun p : P.primes => ((coord p).surjective.comp (W p).mkQ_surjective) (b p)
    exact ⟨a, funext ha⟩
  have hf : Function.Surjective f := hproj.comp e.toEquiv.surjective
  have hk : f.ker = θ := by
    apply Congruence.ext
    intro a b
    have hφ : φ (e a) (e b) ↔ θ a b := by
      change θ (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b)) ↔ θ a b
      simp
    rw [← hφ, hW]
    change ((fun p => q p (e a p)) = (fun p => q p (e b p))) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro p
    change (coord p) ((W p).mkQ (e a p)) = (coord p) ((W p).mkQ (e b p)) ↔ _
    rw [(coord p).injective.eq_iff]
    exact Submodule.Quotient.eq (W p)
  rw [← hk]
  exact ⟨Q, ⟨f.quotientKerIsoOfSurjective hf⟩⟩

theorem primeLinear_quotient_inf_kernels {m : ℕ} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra (OperationIdentitiesSpec.signature m) A}
    {N : Algebra (OperationIdentitiesSpec.signature m) B}
    {L : Algebra (OperationIdentitiesSpec.signature m) C}
    (f : Hom M N) (g : Hom M L) (hf : Function.Surjective f) (_hg : Function.Surjective g)
    (hN : IsPrimeLinear N) (hL : IsPrimeLinear L) :
    IsPrimeLinear (f.ker ⊓ g.ker).quotientAlgebra := by
  obtain ⟨P, ⟨e⟩⟩ := hN
  obtain ⟨Q, ⟨d⟩⟩ := hL
  let F : Bool → PrimeLinearSpace m := fun i => bif i then Q else P
  obtain ⟨G⟩ := product_presentation F P.validArity.1
  let maps (i : Bool) : Hom M (F i).algebra := match i with
    | false => e.toHom.comp f
    | true => d.toHom.comp g
  let paired : Hom M G.space.algebra := G.coordinateIso.toHom.comp (Hom.piLift maps)
  have hpaired : paired.ker = f.ker ⊓ g.ker := by
    apply Congruence.ext
    intro a b
    rw [paired.ker_iff, Congruence.inf_rel_iff, f.ker_iff, g.ker_iff]
    change G.coordinateIso.toEquiv (fun i => maps i a) =
      G.coordinateIso.toEquiv (fun i => maps i b) ↔ _
    rw [G.coordinateIso.toEquiv.injective.eq_iff]
    constructor
    · intro h
      exact ⟨e.toEquiv.injective (congrFun h false), d.toEquiv.injective (congrFun h true)⟩
    · rintro ⟨h₁, h₂⟩
      funext i
      cases i
      · exact congrArg e h₁
      · exact congrArg d h₂
  obtain ⟨a, _⟩ := hf (e.toEquiv.symm 0)
  have hrange : (Set.range paired).Nonempty := ⟨paired a, a, rfl⟩
  have hlinear : IsPrimeLinear G.space.algebra :=
    ⟨G.space, ⟨(Hom.id _).toAlgIso Function.bijective_id⟩⟩
  obtain ⟨T, ⟨t⟩⟩ := primeLinear_subalgebra paired.isSubuniverse_range hlinear hrange
  rw [← hpaired]
  let eRange := paired.quotientKerIsoRange
  exact ⟨T, ⟨(t.toHom.comp eRange.toHom).toAlgIso
    (t.toEquiv.bijective.comp eRange.toEquiv.bijective)⟩⟩

/-- The meet of two congruences with prime-linear quotients again has a prime-linear quotient. -/
theorem primeLinear_quotient_inf {m : ℕ} {A : Type u}
    {M : Algebra (OperationIdentitiesSpec.signature m) A} (θ φ : Congruence M)
    (hθ : IsPrimeLinear θ.quotientAlgebra) (hφ : IsPrimeLinear φ.quotientAlgebra) :
    IsPrimeLinear (θ ⊓ φ).quotientAlgebra := by
  have h : θ.quotientMap.ker ⊓ φ.quotientMap.ker = θ ⊓ φ :=
    congrArg₂ (· ⊓ ·) θ.ker_quotientMap φ.ker_quotientMap
  rw [← h]
  exact primeLinear_quotient_inf_kernels θ.quotientMap φ.quotientMap
    θ.quotientMap_surjective φ.quotientMap_surjective hθ hφ

end TopicsUA.CSP.Affine
