import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FitSystem
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AlgebraEquations
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FitEquations
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Projection

open scoped BigOperators

namespace ArithmeticShiftLaws

open AlgebraEquationsSpec (Coordinate)
open FitEquationsSpec (FitVariable FitEquationIndex)
open GermsSpec (IntrinsicData RowDual rowEvalOne)
open PrimeSpacesSpec (PrimeSpace primeSpaceUnit)
open private apply_eq_sum_basis product_coordinates from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AlgebraEquations

noncomputable section

abbrev fitProduct := @FitEquationsSpec.fitProduct
abbrev fitEquation := @FitEquationsSpec.fitEquation

private abbrev leading {d s : ℕ} (h : s ≤ d) : Coordinate s → Coordinate d :=
  Fin.castLE (Nat.succ_le_succ h)

private theorem adapted_basis {A : Type} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (S : Subalgebra ℂ A) {d s : ℕ} (h : s ≤ d)
    (hd : Module.finrank ℂ A = d + 1) (hs : Module.finrank ℂ S = s + 1) :
    ∃ (a : Module.Basis (Coordinate d) ℂ A) (u : Module.Basis (Coordinate s) ℂ S),
      a 0 = 1 ∧ ∀ i, (u i : A) = a (leading h i) := by
  obtain ⟨u, hu⟩ := exists_unitBasis s hs
  obtain ⟨W, hW⟩ := S.toSubmodule.exists_isCompl
  let v := Module.finBasis ℂ W
  let f := S.toSubmodule.prodEquivOfIsCompl W hW
  let u' := u.map S.toSubmoduleEquiv.symm
  let b := (u'.prod v).map f
  have hn : (s + 1) + Module.finrank ℂ W = d + 1 := by
    rw [← hd, ← f.finrank_eq, Module.finrank_prod]
    exact congrArg (· + Module.finrank ℂ W) hs.symm
  let e : Coordinate s ⊕ Fin (Module.finrank ℂ W) ≃ Coordinate d :=
    finSumFinEquiv.trans (finCongr hn)
  let a := b.reindex e
  have ha (i : Coordinate s) : (u i : A) = a (leading h i) := by
    have hi : e (.inl i) = leading h i := by
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_left]
    rw [← hi, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [b, f, u']
    rfl
  refine ⟨a, u, ?_, ha⟩
  simpa [hu] using (ha 0).symm

private theorem adapt_repr {A : Type} [CommRing A] [Algebra ℂ A]
    {S : Subalgebra ℂ A} {d s : ℕ} {h : s ≤ d}
    {a : Module.Basis (Coordinate d) ℂ A} {u : Module.Basis (Coordinate s) ℂ S}
    (hu : ∀ i, (u i : A) = a (leading h i)) (x : S) (k : Coordinate d) :
    a.repr (x : A) k = ∑ i, u.repr x i * (if leading h i = k then 1 else 0) := by
  have hx := apply_eq_sum_basis u S.val.toLinearMap x
  have he := congrArg (fun y : A => a.repr y k) hx
  simpa only [AlgHom.toLinearMap_apply, Subalgebra.val_apply, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hu, a.repr_self_apply] using he

private theorem adapt_repr_leading {A : Type} [CommRing A] [Algebra ℂ A]
    {S : Subalgebra ℂ A} {d s : ℕ} {h : s ≤ d}
    {a : Module.Basis (Coordinate d) ℂ A} {u : Module.Basis (Coordinate s) ℂ S}
    (hu : ∀ i, (u i : A) = a (leading h i)) (x : S) (i : Coordinate s) :
    a.repr (x : A) (leading h i) = u.repr x i := by
  classical
  rw [adapt_repr hu]
  simp [Fin.castLE_inj, mul_ite]

private theorem basis_repr_mem_span {A : Type} [CommRing A] [Algebra ℂ A]
    {d s : ℕ} (h : s ≤ d) (a : Module.Basis (Coordinate d) ℂ A)
    {x : A} (hx : ∀ k : Coordinate d, s + 1 ≤ k.val → a.repr x k = 0) :
    x ∈ Submodule.span ℂ (Set.range fun i => a (leading h i)) := by
  rw [← a.sum_repr x]
  apply Submodule.sum_mem
  intro k _
  by_cases hk : k.val < s + 1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.val, hk⟩, rfl⟩)
  · rw [hx k (Nat.le_of_not_lt hk), zero_smul]
    exact Submodule.zero_mem _

private theorem basis_subalgebra {A : Type} [CommRing A] [Algebra ℂ A]
    {d s : ℕ} (h : s ≤ d) (a : Module.Basis (Coordinate d) ℂ A) (ha : a 0 = 1)
    (hc : ∀ (i j : Coordinate s) (k : Coordinate d), s + 1 ≤ k.val →
      a.repr (a (leading h i) * a (leading h j)) k = 0) :
    ∃ (S : Subalgebra ℂ A) (u : Module.Basis (Coordinate s) ℂ S),
      ∀ i, (u i : A) = a (leading h i) := by
  let v (i : Coordinate s) := a (leading h i)
  let W := Submodule.span ℂ (Set.range v)
  have hv : LinearIndependent ℂ v :=
    a.linearIndependent.comp _ (Fin.castLE_injective _)
  have h1 : (1 : A) ∈ W := Submodule.subset_span ⟨0, ha⟩
  have hm (x y : A) (hx : x ∈ W) (hy : y ∈ W) : x * y ∈ W := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact basis_repr_mem_span h a (hc i j)
    · intros; simp
    · intros; simp
    · intro x y z _ _ _ hx hy
      rw [add_mul]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hx hy
      rw [mul_add]
      exact W.add_mem hx hy
    · intro r x y _ _ hx
      rw [Algebra.smul_mul_assoc]
      exact W.smul_mem r hx
    · intro r x y _ _ hx
      rw [Algebra.mul_smul_comm]
      exact W.smul_mem r hx
  let S := W.toSubalgebra h1 hm
  exact ⟨S, Module.Basis.span hv, Module.Basis.coe_span_apply hv⟩


private def fitAssignment {F : ℕ → ℂ} {Q : Finset ℕ} {d s b : ℕ} {e : Q → ℕ}
    {A : Type} [CommRing A] [Algebra ℂ A] {S : Subalgebra ℂ A}
    (a : Module.Basis (Coordinate d) ℂ A) (u : Module.Basis (Coordinate s) ℂ S)
    (β : Module.Basis (Fin b) ℂ (RowDual F))
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val))
    (J : ∀ p : Q, PrimeSpace F p.val →ₗ[ℂ] A) (L : A →ₗ[ℂ] ℂ)
    (P : S →ₗ[ℂ] RowDual F) (R : RowDual F →ₗ[ℂ] S) :
    FitVariable d s b Q e → ℂ
  | .inl t => basisMultiplication a t
  | .inr (.inl (⟨p, i⟩, k)) => a.repr (J p (ε p i)) k
  | .inr (.inr (.inl k)) => L (a k)
  | .inr (.inr (.inr (.inl (i, k)))) => β.repr (P (u i)) k
  | .inr (.inr (.inr (.inr (k, i)))) => u.repr (R (β k)) i

private theorem eval_algebra {F : ℕ → ℂ} {Q : Finset ℕ} {d s b : ℕ} {e : Q → ℕ}
    (B : IntrinsicData F) (T : FitTable F Q) (h : s ≤ d)
    (β : Module.Basis (Fin b) ℂ (RowDual F))
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val))
    (z : FitVariable d s b Q e → ℂ) (r : AlgebraEquationsSpec.AlgebraEquationIndex d) :
    MvPolynomial.aeval z (fitEquation B T h β ε (.inl r)) =
      MvPolynomial.aeval (z ∘ Sum.inl) (algebraEquation d r) := by
  change MvPolynomial.aeval z
    (MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap ℚ ℂ) (algebraEquation d r))) = _
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.eval₂ (algebraMap ℂ ℂ) _ _ = MvPolynomial.eval₂ (algebraMap ℚ ℂ) _ _
  rw [MvPolynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]

private theorem fin_product_coordinates {D : Type} [CommRing D] [Algebra ℂ D]
    {b : ℕ} (β : Module.Basis (Fin b) ℂ D) (x y : D) (k : Fin b) :
    β.repr (x * y) k = ∑ i, ∑ j, β.repr x i * β.repr y j * β.repr (β i * β j) k := by
  cases b with
  | zero => exact k.elim0
  | succ b => exact product_coordinates (d := b) β x y k

section Evaluation

variable {F : ℕ → ℂ} {Q : Finset ℕ} {d s b : ℕ} {e : Q → ℕ}
    {A : Type} [CommRing A] [Algebra ℂ A] {S : Subalgebra ℂ A}
    (a : Module.Basis (Coordinate d) ℂ A) (u : Module.Basis (Coordinate s) ℂ S)
    (β : Module.Basis (Fin b) ℂ (RowDual F))
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val))
    (J : ∀ p : Q, PrimeSpace F p.val →ₗ[ℂ] A) (L : A →ₗ[ℂ] ℂ)
    (P : S →ₗ[ℂ] RowDual F) (R : RowDual F →ₗ[ℂ] S)

local notation "assign" => fitAssignment a u β ε J L P R

private theorem eval_fitProduct (h : s ≤ d) (i : Coordinate s)
    (ν : ∀ p : Q, Fin (e p)) (ps : List Q) (k : Coordinate d) :
    MvPolynomial.aeval assign (fitProduct (b := b) h i ν ps k) =
      a.repr ((ps.map (fun p => J p (ε p (ν p)))).prod * a (leading h i)) k := by
  induction ps generalizing k with
  | nil =>
    simp only [FitEquationsSpec.fitProduct, List.foldr_nil, List.map_nil, List.prod_nil,
      one_mul, a.repr_self_apply]
    split <;> simp
  | cons p ps ih =>
    simp only [FitEquationsSpec.fitProduct, List.foldr_cons, List.map_cons, List.prod_cons]
    rw [mul_assoc, product_coordinates]
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, fitAssignment]
    simp only [FitEquationsSpec.fitProduct] at ih
    simp_rw [ih]

set_option maxHeartbeats 1000000 in
private theorem eval_nonAlgebra (B : IntrinsicData F) (T : FitTable F Q)
    (h : s ≤ d) (ha : a 0 = 1) (hu : ∀ i, (u i : A) = a (leading h i)) :
    letI := B.toGermAlgebra.toCommRing
    letI := B.toGermAlgebra.toAlgebra
    (∀ r, MvPolynomial.aeval assign (fitEquation B T h β ε (.inr r)) = 0) ↔
    (∀ p, J p (primeSpaceUnit F p.val) = 1) ∧ P 1 = 1 ∧
    (∀ i j, P (u i * u j) = P (u i) * P (u j)) ∧
    (∀ k, P (R (β k)) = β k) ∧
    (∀ i (ν : ∀ p : Q, Fin (e p)),
      L ((u i : A) * ∏ p, J p (ε p (ν p))) = T (fun p => ε p (ν p)) (P (u i))) := by
  classical
  let := B.toGermAlgebra.toCommRing
  let := B.toGermAlgebra.toAlgebra
  change _ ↔ _
  have hu0 : u 0 = 1 := Subtype.ext ((hu 0).trans ha)
  have hδ (p : Prop) [Decidable p] :
      MvPolynomial.aeval assign (if p then (1 : MvPolynomial (FitVariable d s b Q e) ℂ) else 0) = (if p then (1 : ℂ) else 0) := by
    split <;> simp
  have hclosure (r : Coordinate s × Coordinate s × {k : Coordinate d // s + 1 ≤ k.val}) :
      MvPolynomial.aeval assign (fitEquation B T h β ε (.inr (.inl r))) = 0 := by
    obtain ⟨i, j, k⟩ := r
    simp only [FitEquationsSpec.fitEquation.eq_def, MvPolynomial.aeval_X, fitAssignment]
    change a.repr (a (leading h i) * a (leading h j)) k.val = 0
    rw [← hu, ← hu]
    exact (adapt_repr hu (u i * u j) k.val).trans (Finset.sum_eq_zero fun l _ => by
      have hn : leading h l ≠ k.val := fun e => (Nat.not_lt_of_ge k.property)
        (e ▸ l.isLt)
      simp [hn])
  simp only [Sum.forall, hclosure, implies_true, true_and]
  refine and_congr ?_ ?_
  · rw [Prod.forall]
    apply forall_congr'
    intro p
    rw [← a.repr.injective.eq_iff, Finsupp.ext_iff]
    apply forall_congr'
    intro k
    simp only [FitEquationsSpec.fitEquation.eq_def, map_sub, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, MvPolynomial.aeval_X, fitAssignment, hδ, sub_eq_zero]
    have hj := congrArg (fun y : A => a.repr y k)
      (apply_eq_sum_basis (ε p) (J p) (primeSpaceUnit F p.val))
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul] at hj
    rw [hj, ← ha, a.repr_self_apply]
  · refine and_congr ?_ ?_
    · rw [← β.repr.injective.eq_iff, Finsupp.ext_iff]
      apply forall_congr'
      intro k
      simp only [FitEquationsSpec.fitEquation.eq_def, map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
        MvPolynomial.aeval_X, fitAssignment, hu0, sub_eq_zero]
      rfl
    · refine and_congr ?_ ?_
      · simp only [Prod.forall]
        apply forall_congr'
        intro i
        apply forall_congr'
        intro j
        rw [← β.repr.injective.eq_iff, Finsupp.ext_iff]
        apply forall_congr'
        intro k
        simp only [FitEquationsSpec.fitEquation.eq_def, map_sub, map_sum, map_mul,
          MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, MvPolynomial.aeval_X, fitAssignment, sub_eq_zero]
        have hl := congrArg (fun y : RowDual F => β.repr y k)
          (apply_eq_sum_basis u P (u i * u j))
        simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          smul_eq_mul] at hl
        have hc (l : Coordinate s) :
            basisMultiplication a (leading h i, leading h j, leading h l) =
              u.repr (u i * u j) l := by
          rw [← adapt_repr_leading hu]
          change _ = a.repr ((u i : A) * (u j : A)) (leading h l)
          rw [hu, hu]
          rfl
        simp only [hl, hc]
        rw [fin_product_coordinates β (P (u i)) (P (u j)) k]
        rfl
      · refine and_congr ?_ ?_
        · rw [Prod.forall]
          apply forall_congr'
          intro k
          rw [← β.repr.injective.eq_iff, Finsupp.ext_iff]
          apply forall_congr'
          intro l
          simp only [FitEquationsSpec.fitEquation.eq_def, map_sub, map_sum, map_mul,
            MvPolynomial.aeval_X, fitAssignment, hδ, sub_eq_zero, β.repr_self_apply]
          have hr := congrArg (fun y : RowDual F => β.repr y l)
            (apply_eq_sum_basis u P (R (β k)))
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            smul_eq_mul, hr]
        · rw [Prod.forall]
          apply forall_congr'
          intro i
          apply forall_congr'
          intro ν
          simp only [FitEquationsSpec.fitEquation.eq_def, map_sub, map_sum, map_mul,
            MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, fitAssignment, sub_eq_zero,
            eval_fitProduct]
          have hp : ((Q.attach.sort (·.val ≤ ·.val)).map
              (fun p => J p (ε p (ν p)))).prod = ∏ p, J p (ε p (ν p)) := by
            rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
            simp
          rw [hp, ← hu, mul_comm (∏ p, J p (ε p (ν p)))]
          rw [apply_eq_sum_basis a L ((u i : A) * ∏ p, J p (ε p (ν p))),
            apply_eq_sum_basis β (T (fun p => ε p (ν p))) (P (u i))]
          simp only [smul_eq_mul, mul_comm]

end Evaluation


private theorem mul_of_basis {A D : Type} [CommRing A] [Algebra ℂ A]
    [CommRing D] [Algebra ℂ D] {ι : Type} (u : Module.Basis ι ℂ A)
    (P : A →ₗ[ℂ] D) (hm : ∀ i j, P (u i * u j) = P (u i) * P (u j)) :
    ∀ x y, P (x * y) = P x * P y := by
  have he := LinearMap.ext_basis u u
    (B := (LinearMap.mul ℂ A).compr₂ P)
    (B' := (LinearMap.mul ℂ D).compl₁₂ P P) hm
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y

private theorem fit_of_basis {F : ℕ → ℂ} {Q : Finset ℕ} {e : Q → ℕ}
    {A : Type} [CommRing A] [Algebra ℂ A] {S : Subalgebra ℂ A}
    {ι : Type} (u : Module.Basis ι ℂ S)
    (ε : ∀ p : Q, Module.Basis (Fin (e p)) ℂ (PrimeSpace F p.val))
    (T : FitTable F Q) (J : ∀ p : Q, PrimeSpace F p.val →ₗ[ℂ] A)
    (L : A →ₗ[ℂ] ℂ) (P : S →ₗ[ℂ] RowDual F)
    (hf : ∀ i (ν : ∀ p : Q, Fin (e p)),
      L ((u i : A) * ∏ p, J p (ε p (ν p))) = T (fun p => ε p (ν p)) (P (u i))) :
    ∀ (x : S) (ξ : ∀ p : Q, PrimeSpace F p.val),
      L ((x : A) * ∏ p, J p (ξ p)) = T ξ (P x) := by
  have hb (i : ι) :
      ((L.comp (LinearMap.mul ℂ A (u i : A))).compMultilinearMap
        ((MultilinearMap.mkPiAlgebra ℂ Q A).compLinearMap J)) =
      (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (P (u i))).compMultilinearMap T :=
    Module.Basis.ext_multilinear ε (hf i)
  intro x ξ
  let lhs := (L.comp ((LinearMap.mul ℂ A).flip (∏ p, J p (ξ p)))).comp S.val.toLinearMap
  have he : lhs = (T ξ).comp P := u.ext fun i => DFunLike.congr_fun (hb i) ξ
  exact DFunLike.congr_fun he x

/-- In each fixed pair of positive dimensions, the fit conditions are equivalent
to a solution of the finite polynomial system in adapted coordinates. -/
theorem fitSystem_iff_fitEquations : FitEquationsSpec.fitSystem_iff_fitEquationsStatement := by
  classical
  intro F B Q T d s b e h β ε
  let := B.toGermAlgebra.toCommRing
  let := B.toGermAlgebra.toAlgebra
  constructor
  · rintro ⟨A, _, _, _, S, hd, hs⟩
    obtain ⟨a, u, ha, hu⟩ := adapted_basis S.subalgebra h hd hs
    let P := S.π.toLinearMap
    obtain ⟨R, hR⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr S.surjective_π)
    let z := fitAssignment a u β ε S.j S.L P R
    refine ⟨z, ?_⟩
    rintro (r | r)
    · rw [eval_algebra]
      exact basisMultiplication_satisfies a ha r
    · apply (eval_nonAlgebra a u β ε S.j S.L P R B T h ha hu).mpr
        ⟨S.j_unit, S.π.map_one, fun i j => S.π.map_mul (u i) (u j),
          fun k => DFunLike.congr_fun hR (β k), fun i ν => S.fit (u i) _⟩ r
  · rintro ⟨z, hz⟩
    obtain ⟨A, _, _, a, ha, hc⟩ :=
      realize_algebraEquations (z ∘ Sum.inl) (fun r => (eval_algebra B T h β ε z r).symm.trans
        (hz (.inl r)))
    have hclosure (i j : Coordinate s) (k : Coordinate d) (hk : s + 1 ≤ k.val) :
        a.repr (a (leading h i) * a (leading h j)) k = 0 := by
      change basisMultiplication a (leading h i, leading h j, k) = 0
      rw [hc]
      simpa only [FitEquationsSpec.fitEquation.eq_def, MvPolynomial.aeval_X, Function.comp_apply]
        using hz (.inr (.inl (i, j, ⟨k, hk⟩)))
    obtain ⟨S, u, hu⟩ := basis_subalgebra h a ha hclosure
    let J (p : Q) := (ε p).constr ℂ (fun i => a.equivFun.symm fun k =>
      z (.inr (.inl (⟨p, i⟩, k))))
    let L := a.constr ℂ (fun k => z (.inr (.inr (.inl k))))
    let P := u.constr ℂ (fun i => β.equivFun.symm fun k =>
      z (.inr (.inr (.inr (.inl (i, k))))))
    let R := β.constr ℂ (fun k => u.equivFun.symm fun i =>
      z (.inr (.inr (.inr (.inr (k, i))))))
    have hz' : fitAssignment a u β ε J L P R = z := by
      funext v
      rcases v with v | ⟨⟨p, i⟩, k⟩ | k | ⟨i, k⟩ | ⟨k, i⟩
      · exact congrFun hc v
      · simp only [fitAssignment, J, Module.Basis.constr_basis]
        exact congrFun (a.equivFun.apply_symm_apply _) k
      · simp [fitAssignment, L]
      · simp only [fitAssignment, P, Module.Basis.constr_basis]
        exact congrFun (β.equivFun.apply_symm_apply _) k
      · simp only [fitAssignment, R, Module.Basis.constr_basis]
        exact congrFun (u.equivFun.apply_symm_apply _) i
    obtain ⟨hj, hp, hm, hr, hf⟩ := (eval_nonAlgebra a u β ε J L P R B T h ha hu).mp
      (by rw [hz']; exact fun r => hz (.inr r))
    let π := AlgHom.ofLinearMap P hp (mul_of_basis u P hm)
    have hright : P.comp R = LinearMap.id := β.ext hr
    let := Module.Finite.of_basis a
    refine ⟨A, inferInstance, inferInstance, inferInstance,
      ⟨S, π, ?_, J, hj, L, fit_of_basis u ε T J L P hf⟩, ?_, ?_⟩
    · exact (show Function.RightInverse R P from fun x => DFunLike.congr_fun hright x).surjective
    · simpa using Module.finrank_eq_card_basis a
    · simpa using Module.finrank_eq_card_basis u

end
end ArithmeticShiftLaws
