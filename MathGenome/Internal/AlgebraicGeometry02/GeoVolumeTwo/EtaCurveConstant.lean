import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveConstant
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPrimeInvertible
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaArtinSchreierCompare
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaQCoh
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.CharP.Algebra
open Polynomial Module TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaCurveConstant
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime]

omit [IsAlgClosed k] in
private lemma sparseCoeff (s : Finset ℕ) (a : ℕ → k) (d : ℕ → ℕ)
    (hd : Set.InjOn d s) {i : ℕ} (hi : i ∈ s) :
    (∑ j ∈ s, C (a j) * X ^ d j).coeff (d i) = a i := by
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j hj hji
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hji (hd hj hi h.symm))]

variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A dependence of the iterates of x yields a nonconstant additive polynomial
whose values times x all belong to the image of F - 1. -/
lemma differenceSurjective (F : V →+ V) (h : ∀ (a : k) x, F (a • x) = a ^ p • F x) :
    Function.Surjective (fun x => F x - x) := by
  intro x
  obtain ⟨s,a,ha,i,hi,hai⟩ := not_linearIndependent_iff.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := k) (fun n : ℕ => F^[n] x))
  let N := s.sup id
  have bound (j) (hj : j ∈ s) : j ≤ N := Finset.le_sup (f := id) hj
  choose b hb using fun j : ℕ => IsAlgClosed.exists_pow_nat_eq (a j) (pow_pos hp.out.pos j)
  let d := fun j => p ^ (N - j)
  have hd : Set.InjOn d s := by
    intro j hj r hr h'
    have := (pow_right_strictMono₀ hp.out.one_lt).injective h'
    have := bound j hj
    have := bound r hr
    omega
  let P := (∑ j ∈ s, C (b j) * X ^ d j) - 1
  have hdi : 0 < d i := pow_pos hp.out.pos _
  have hcoeff : P.coeff (d i) ≠ 0 := by
    rw [show P = _ - (1 : k[X]) from rfl, coeff_sub, sparseCoeff s b d hd hi,
      coeff_one, ite_eq_right (by omega), sub_zero]
    intro he
    apply hai
    rw [← hb, he, zero_pow (pow_pos hp.out.pos i).ne']
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P
    (natDegree_pos_iff_degree_pos.mp (hdi.trans_le (le_natDegree_of_ne_zero hcoeff))).ne'
  change eval t P = 0 at ht
  simp only [P,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_one,
    sub_eq_zero] at ht
  let D := (F - AddMonoidHom.id V).range
  have step (j : ℕ) (z : k) : z • x - z ^ (p ^ j) • F^[j] x ∈ D := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ, pow_mul, ← h]
      have hz (y : V) : F y - y ∈ D := ⟨y,rfl⟩
      simpa only [sub_sub_sub_cancel_right] using D.sub_mem ih (hz (z ^ (p ^ j) • F^[j] x))
  have total := D.sum_mem (t := s) (fun j _ => step j (b j * t ^ d j))
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ht, one_smul] at total
  have eq : ∑ j ∈ s, (b j * t ^ d j) ^ (p ^ j) • F^[j] x = 0 := by
    rw [← show (∑ j ∈ s, t ^ (p ^ N) • (a j • F^[j] x)) = 0 by
      rw [← Finset.smul_sum, ha, smul_zero]]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow,hb,← pow_mul,show d j * p ^ j = p ^ N by
      rw [show d j = _ from rfl, ← pow_add, Nat.sub_add_cancel (bound j hj)],
      smul_smul,mul_comm]
  rw [eq, sub_zero] at total
  exact total

variable [CharP k p] {K : Type u} [Field K] [Algebra k K]

/-- A finite-dimensional space of scalars spanned by combinations of p-th powers
of its elements consists of base field scalars. -/
lemma descendScalars (U : Submodule k K) [FiniteDimensional k U]
    (h : U ≤ Submodule.span k (Set.range fun z : U => (z.val : K) ^ p)) :
    ∀ x ∈ U, x ∈ (algebraMap k K).range := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let b := Module.finBasis k U
  let T := Submodule.span k (Set.range fun i => (b i).val ^ p)
  have : FiniteDimensional k T := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have powMem (z : U) : z.val ^ p ∈ T := by
    have he := congrArg U.subtype (b.sum_repr z)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at he
    rw [← he]
    change frobenius K p _ ∈ T
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    change (_ • _) ^ p ∈ T
    rw [smul_pow]
    exact T.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have eq : U = T := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine h.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨z,rfl⟩
      exact powMem z
    · simpa [T,Set.finrank] using finrank_range_le_card (R := k) (fun i => (b i).val ^ p)
  intro x hx
  have mem (j : ℕ) : x ^ (p ^ j) ∈ U := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ,pow_mul,eq]
      exact powMem ⟨_,ih⟩
  obtain ⟨s,a,ha,i,hi,hai⟩ := not_linearIndependent_iff.mp
    (Module.Finite.not_linearIndependent_of_infinite (R := k)
      (fun j : ℕ => (⟨_,mem j⟩ : U)))
  let P := ∑ j ∈ s, C (a j) * X ^ (p ^ j)
  have hn : P ≠ 0 := by
    have he : P.coeff (p ^ i) = a i :=
      sparseCoeff s a _ (pow_right_strictMono₀ hp.out.one_lt).injective.injOn hi
    intro h0
    simp [h0,hai.symm] at he
  apply (IsAlgClosed.splits P).mem_range_of_isRoot hn
  rw [IsRoot.def, eval_map_algebraMap]
  simpa [P,Algebra.smul_def] using congrArg U.subtype ha

lemma fixedDescent (F : V →+ V)
    {W : Type u} [AddCommGroup W] [Module K W]
    (e : (K ⊗[k] V) ≃ₗ[K] W) (G : W →+ W)
    (hG : ∀ (a : K) x, G (a • x) = a ^ p • G x)
    (h : ∀ x, G (e (1 ⊗ₜ[k] x)) = e (1 ⊗ₜ[k] F x)) :
    Set.BijOn (fun x => e (1 ⊗ₜ[k] x)) {x | F x = x} {y | G y = y} := by
  let b := Module.finBasis k V
  let B := (b.baseChange K).map e
  have coord (x : V) (i) :
      B.coord i (e (1 ⊗ₜ[k] x)) = algebraMap k K (b.repr x i) := by
    simp [B,Basis.coord_apply,Basis.map_repr,Basis.baseChange_repr_tmul,Algebra.smul_def]
  have inj : Function.Injective (fun x : V => e (1 ⊗ₜ[k] x)) := by
    intro x y he
    dsimp at he
    apply b.ext_elem_iff.mpr
    intro i
    apply (algebraMap k K).injective
    rw [← coord,← coord,he]
  refine ⟨fun x hx => (h x).trans (congrArg (fun z => e (1 ⊗ₜ[k] z)) hx),inj.injOn,?_⟩
  intro y hy
  change G y = y at hy
  let U := Submodule.span k (Set.range (B.repr y))
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have le : U ≤ Submodule.span k (Set.range fun z : U => z.val ^ p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := congrArg (B.coord i) ((congrArg G (B.sum_repr y)).trans hy)
    rw [map_sum,map_sum] at he
    rw [← Basis.coord_apply, ← he]
    apply Submodule.sum_mem
    intro j _
    rw [hG,map_smul,show B j = e (1 ⊗ₜ[k] b j) by simp [B], h, coord,
      smul_eq_mul,mul_comm,← Algebra.smul_def]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨B.repr y j,Submodule.subset_span (Set.mem_range_self j)⟩,rfl⟩
  choose a ha using fun i => show ∃ a, algebraMap k K a = B.repr y i from
    descendScalars U le _ (Submodule.subset_span (Set.mem_range_self i))
  let x := ∑ i, a i • b i
  have ex : e (1 ⊗ₜ[k] x) = y := by
    apply B.ext_elem_iff.mpr
    intro i
    rw [← Basis.coord_apply,coord,← ha]
    simp [x,map_sum,Finsupp.finsetSum_apply,Finsupp.single_apply]
  exact ⟨x,inj ((h x).symm.trans (by dsimp; rw [ex,hy])),ex⟩

theorem frobeniusComparison : Specs.GeoVolumeTwo.EtaCurveConstant.frobeniusComparison.{u} := by
  intro k _ _ p _ _ V _ _ _ F hF
  refine ⟨differenceSurjective F hF, ?_⟩
  intro K _ _ _ W _ _ e G hG h
  exact fixedDescent F e G hG h

open CategoryTheory AlgebraicGeometry Limits GeoVolumeTwo.Etale GeoVolumeTwo.Etale.QC
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {A B : AddCommGrpCat.{u}} {W : Type u} [AddCommGroup W] [Module K W]

private lemma transferSurj (i : A ≅ AddCommGrpCat.of V) (t : A ⟶ A)
    (hs : Function.Surjective (fun x : V => (i.inv ≫ t ≫ i.hom) x - x)) :
    Function.Surjective (fun x : A => t x - x) := by
  intro y
  obtain ⟨x,hx⟩ := hs (i.hom y)
  refine ⟨i.inv x,?_⟩
  apply (ConcreteCategory.bijective_of_isIso i.hom).1
  rw [map_sub]
  simpa using hx

private lemma transferFixed (i : A ≅ AddCommGrpCat.of V) (j : B ≅ AddCommGrpCat.of W)
    (t : A ⟶ A) (r : B ⟶ B) (a : A ⟶ B) (ha : t ≫ a = a ≫ r)
    (d : (K ⊗[k] V) ≃ₗ[K] W)
    (hd : ∀ x : V, (i.inv ≫ a ≫ j.hom) x = d (1 ⊗ₜ[k] x))
    (hr : ∀ (c : K) (x : W), (j.inv ≫ r ≫ j.hom) (c • x) =
      c ^ p • (show W from (j.inv ≫ r ≫ j.hom) x)) :
    Set.BijOn a {x | t x = x} {x | r x = x} := by
  let F : V →+ V := (i.inv ≫ t ≫ i.hom).hom
  let G : W →+ W := (j.inv ≫ r ≫ j.hom).hom
  have H : ∀ x : V, G (d (1 ⊗ₜ[k] x)) = d (1 ⊗ₜ[k] F x) := by
    intro x
    rw [← hd, ← hd]
    change ((i.inv ≫ a ≫ j.hom) ≫ j.inv ≫ r ≫ j.hom) x =
      ((i.inv ≫ t ≫ i.hom) ≫ i.inv ≫ a ≫ j.hom) x
    simp [Category.assoc, reassoc_of% ha]
  have hb := fixedDescent F d G hr H
  have eq (x : A) : d (1 ⊗ₜ[k] i.hom x) = j.hom (a x) := by
    rw [← hd]
    simp
  have mem (x : A) (hx : t x = x) : F (i.hom x) = i.hom x := by
    change i.hom (t (i.inv (i.hom x))) = _
    simp [hx]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change t x = x at hx
    change r (a x) = a x
    exact (ConcreteCategory.congr_hom ha x).symm.trans (congrArg a hx)
  · intro x hx y hy hxy
    apply (ConcreteCategory.bijective_of_isIso i.hom).1
    exact hb.2.1 (mem x hx) (mem y hy) ((eq x).trans ((congrArg j.hom hxy).trans (eq y).symm))
  · intro y hy
    change r y = y at hy
    have hgy : G (j.hom y) = j.hom y := by
      change j.hom (r (j.inv (j.hom y))) = _
      simp [hy]
    obtain ⟨x,hx,he⟩ := hb.2.2 hgy
    refine ⟨i.inv x,?_,?_⟩
    · change i.hom (t (i.inv x)) = x at hx
      change t (i.inv x) = i.inv x
      simpa using congrArg i.inv hx
    · apply (ConcreteCategory.bijective_of_isIso j.hom).1
      exact (hd x).trans he
end

section
variable {X : Scheme.{u}} {π : X ⟶ Spec (CommRingCat.of k)} {n : ℕ}

omit [CharP k p] in
lemma etaleSurjective (M : Model π n) {t : sheaf X M.h ⟶ sheaf X M.h}
    (ht : Frob M p t) :
    Function.Surjective (fun x => (et X n).map t x - x) := by
  have := M.finite
  apply transferSurj (V := coh π n) (M.e ≪≫ M.z)
  exact differenceSurjective (V := coh π n) (k := k) (p := p)
    (M.z.inv ≫ M.e.inv ≫ (et X n).map t ≫ M.e.hom ≫ M.z.hom).hom ht.2.2

/-- The map supplied by the coherent comparison induces a bijection of
Frobenius fixed parts and both Artin-Schreier differences are surjective. -/
lemma etaleFixed [IsAlgClosed K] (M : Model π n)
    (N : Model (pullback.snd π (specMap (k := k) K)) n)
    (he : extendsTo M K N) (l : ℕ) [hl : Fact l.Prime] [CharP k l] :
    let f := pullback.fst π (specMap (k := k) K)
    ∃ (a : (et X n).obj (sheaf X M.h) ⟶ (et _ n).obj (sheaf _ N.h))
      (t : sheaf X M.h ⟶ sheaf X M.h) (r : sheaf _ N.h ⟶ sheaf _ N.h),
      etPull f M.h N.h n a ∧ Frob M l t ∧ Frob N l r ∧
      Function.Surjective (fun x => (et X n).map t x - x) ∧
      Function.Surjective (fun x => (et _ n).map r x - x) ∧
      Set.BijOn a {x | (et X n).map t x = x} {y | (et _ n).map r y = y} := by
  intro f
  have := M.finite
  have : CharP K l := charP_of_injective_algebraMap (algebraMap k K).injective l
  obtain ⟨a,b,d,ha,_,comm,hd,hf⟩ := he
  obtain ⟨t,r,ht,hr,eq⟩ := hf l hl.out inferInstance
  refine ⟨a,t,r,ha,ht,hr,etaleSurjective M ht,etaleSurjective N hr,?_⟩
  refine transferFixed (k := k) (K := K) (p := l) (V := coh π n)
    (W := coh (pullback.snd π (specMap (k := k) K)) n)
    (M.e ≪≫ M.z) (N.e ≪≫ N.z) _ _ a eq d ?_ hr.2.2
  intro x
  rw [Iso.trans_inv, Iso.trans_hom, Category.assoc, ← Category.assoc a,
    comm, Category.assoc, Iso.inv_hom_id_assoc]
  exact hd x
end

attribute [local instance] HasDerivedCategory.standard

/-- Field extension preserves the étale cohomology of a prime constant sheaf
on a smooth projective connected curve, including in the residue characteristic. -/
theorem restriction : Specs.GeoVolumeTwo.EtaCurveConstant.restriction.{u} := by
  intro k _ _ X π _ hπ K _ _ _ l hl
  by_cases hz : (l : k) = 0
  · have hc : CharP k l := (CharP.charP_iff_prime_eq_zero hl).mpr hz
    have : Fact l.Prime := ⟨hl⟩
    apply EtaArtinSchreierCompare.comparison π hπ K l hl hc
    intro n
    obtain ⟨M,_,hm⟩ := EtaQCoh.curves π hπ n
    obtain ⟨N,hn⟩ := hm K
    exact ⟨M,N,etaleFixed M N hn l⟩
  · exact EtaPrimeInvertible.result π hπ K l hl (isUnit_iff_ne_zero.mpr hz)

end GeoVolumeTwo.EtaCurveConstant
