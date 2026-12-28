import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIntegrate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimpCochain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open CategoryTheory Opposite Polynomial
open scoped Simplicial
namespace JointTopology.Homotopy.PL.Integration
open JointTopology.SimpCochain
universe u
set_option backward.isDefEq.respectTransparency false

private lemma factNe (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

lemma betaStep (a b : ℕ) : beta a (b+1) = beta a b - beta (a+1) b := by
  unfold beta
  rw [← Nat.add_assoc a b 1, show a+1+b = a+b+1 by omega,
    Nat.factorial_succ (a+b+1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  have h := factNe (a+b+1)
  field_simp
  ring

theorem primitive : primitiveSpec := by
  intro a b R
  induction b generalizing a with
  | zero =>
    have h : (a : ℚ) + 1 ≠ 0 := by positivity
    refine ⟨Polynomial.C ((a : ℚ)+1)⁻¹ * X^(a+1), ?_, by simp, ?_⟩
    · rw [derivative_mul, derivative_C, derivative_pow_succ, derivative_X,
        zero_mul, zero_add, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h]
      simp
    · simp [beta, Nat.factorial_succ]
      have ha := factNe a
      field_simp
      simp
  | succ b ih =>
    obtain ⟨p,hp,zp,rp⟩ := ih a
    obtain ⟨q,hq,zq,rq⟩ := ih (a+1)
    refine ⟨Polynomial.C R * p - q, ?_, by simp [zp,zq], ?_⟩
    · rw [map_sub, derivative_mul, derivative_C, hp, hq, pow_succ X, pow_succ _ b]
      ring
    · rw [eval_sub, eval_mul, eval_C, rp, rq, betaStep,
        show a+1+b = a+b+1 by omega, ← Nat.add_assoc a b 1, pow_succ R (a+b+1)]
      ring

private lemma iterateEval {m : ℕ} (e : Fin m → ℕ) (l : List (Fin m)) (b : ℕ) :
    iterate e l b = (b.factorial : ℚ) * (l.map (fun i => ((e i).factorial : ℚ))).prod /
      ((b + (l.map e).sum + l.length).factorial : ℚ) := by
  induction l generalizing b with
  | nil => simp [iterate, div_self (factNe b)]
  | cons i l ih =>
    change beta (e i) b * iterate e l (e i+b+1) = _
    rw [ih, List.map_cons, List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
      show e i+b+1+(l.map e).sum+l.length = b+(e i+(l.map e).sum)+(l.length+1) by omega]
    unfold beta
    have h := factNe (e i+b+1)
    field_simp

theorem orders : ordersSpec := by
  intro m b e l hl
  rw [iterateEval, (hl.map _).prod_eq, (hl.map e).sum_eq, hl.length_eq,
    List.length_finRange, Fin.prod_univ_def, Fin.sum_univ_def]

theorem cochain : cochainSpec.{u} := by
  intro S P I h
  let F (K : SSet.{u}) (n : ℕ) : G P K n →ₗ[ℚ] Cochains K n :=
    { toFun := fun a => ⟨fun x => I n (((P.obj K).ev ⦋n⦌ x).toAlgHom a.val),
        by intro x hx; cases hx⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        simp
      map_smul' := by
        intro r a
        apply Subtype.ext
        funext x
        simp }
  refine ⟨F, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro K n a x hx
    obtain ⟨m,hm,f,_,y,rfl⟩ := (K.mem_degenerate_iff x).mp hx
    change I n (((P.obj K).ev ⦋n⦌ (K.map f.op y)).toAlgHom a.val) = 0
    have hc := (P.obj K).compatible a.val f y
    exact (congrArg (I n) hc.symm).trans
      (h.2.2 m n hm f _ (((P.obj K).ev ⦋m⦌ y).graded a.property))
  · intro K n a
    apply Subtype.ext
    funext x
    rw [faces (X := K) ⊥ n (F K n a) x]
    change I (n+1) (((P.obj K).ev ⦋n+1⦌ x).toAlgHom ((P.obj K).A.d a.val)) = _
    rw [CDGA.Hom.chain, h.2.1 n _ (((P.obj K).ev ⦋n+1⦌ x).graded a.property)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z => (-1 : ℤ)^i.val • I n z)
      ((P.obj K).compatible a.val (SimplexCategory.δ i) x)
  · intro K L f n a x
    exact congrArg (I n) (P.eval_pull f a.val ⦋n⦌ x)

open C5_11 HFreeAlgebra
abbrev Index (m i : ℕ) := Fin (if i < 2 then m else 0)

def oddIndex (m : ℕ) : O (Index m) ≃ Fin m where
  toFun a := ⟨a.2.val, by
    have h := a.2.isLt
    split at h <;> omega⟩
  invFun i := ⟨⟨1,by decide⟩,i⟩
  left_inv := by
    rintro ⟨⟨k,hk⟩,i⟩
    have h := i.isLt
    have he : k = 1 := by
      obtain ⟨j,hj⟩ := hk
      change i.val < (if k < 2 then m else 0) at h
      split at h <;> omega
    subst k
    rfl
  right_inv _ := rfl

theorem retract (S : SimplexSystem) (m : ℕ) :
    ∃ (F : CDGA.Hom (A S m) (affine m)) (G : CDGA.Hom (affine m) (A S m)),
      (∀ i, F.toAlgHom ((S.form ⦋m⦌).t i) = bary m i) ∧
      (∀ i, G.toAlgHom (bary m i) = (S.form ⦋m⦌).t i) ∧
      ∀ a, G.toAlgHom (F.toAlgHom a) = a := by
  let T := S.form ⦋m⦌
  let U := simplex ⦋m⦌
  obtain ⟨F,hF,_⟩ := T.universal U.A U.t U.deg U.total
  obtain ⟨G,hG,_⟩ := U.universal T.A T.t T.deg T.total
  let H : CDGA.Hom T.A T.A :=
    ⟨G.toAlgHom.comp F.toAlgHom, fun h => G.graded (F.graded h),
      fun a => (congrArg G.toAlgHom (F.chain a)).trans (G.chain _)⟩
  let J : CDGA.Hom T.A T.A := ⟨AlgHom.id _ _,fun h => h,fun _ => rfl⟩
  have he : H = J := (T.universal T.A T.t T.deg T.total).unique
    (fun i => (congrArg G.toAlgHom (hF i)).trans (hG i)) (fun _ => rfl)
  exact ⟨F,G,hF,hG,fun a => congrArg (fun k : CDGA.Hom T.A T.A => k.toAlgHom a) he⟩

theorem affine_high (m n : ℕ) (hlt : m < n) (a : affine m)
    (ha : a ∈ (affine m).grade n) : a = 0 := by
  classical
  let : LinearOrder (O (Index m)) := LinearOrder.lift' (oddIndex m) (oddIndex m).injective
  obtain ⟨B,hB⟩ := gradedBasis (W m) (Index m) (fun _ => Finsupp.basisSingleOne)
  have evenZero (i : E (Index m)) : i.1.val = 0 := by
    obtain ⟨j,hj⟩ := i.1.property
    have h := i.2.isLt
    split at h <;> omega
  have oddOne (i : O (Index m)) : i.1.val = 1 := by
    obtain ⟨j,hj⟩ := i.1.property
    have h := i.2.isLt
    split at h <;> omega
  have hp : GradedAlgebra.proj (lambdaGrade (W m)) n = 0 := by
    apply B.ext
    rintro ⟨p,s⟩
    have h := (hB p s).1
    simp [evenZero, oddOne, Finsupp.sum] at h
    have hc : s.card ≤ m := by
      have h' := Finset.card_le_univ (s.map (oddIndex m).toEmbedding)
      simpa using h'
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem _ h,
      DirectSum.of_eq_of_ne _ _ _ (by omega)]
    rfl
  have hz := LinearMap.congr_fun hp a
  change a ∈ lambdaGrade (W m) n at ha
  simpa only [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem _ ha,
    DirectSum.of_eq_same, LinearMap.zero_apply] using hz

theorem high (S : SimplexSystem) (m n : ℕ) (hlt : m < n) (a : A S m)
    (ha : a ∈ (A S m).grade n) : a = 0 := by
  obtain ⟨F,G,_,_,h⟩ := retract S m
  rw [← h a, affine_high m n hlt _ (F.graded ha), map_zero]

def evenIndex (m : ℕ) : E (Index m) ≃ Fin m where
  toFun a := ⟨a.2.val, by
    have h := a.2.isLt
    split at h <;> omega⟩
  invFun i := ⟨⟨0,by decide⟩,i⟩
  left_inv := by
    rintro ⟨⟨k,hk⟩,i⟩
    have h := i.isLt
    have he : k = 0 := by
      obtain ⟨j,hj⟩ := hk
      change i.val < (if k < 2 then m else 0) at h
      split at h <;> omega
    subst k
    rfl
  right_inv _ := rfl

variable (m : ℕ)
abbrev stdBasis (i : ℕ) : Module.Basis (Index m i) ℚ (W m i) := Finsupp.basisSingleOne
def powers (e : Fin m → ℕ) : affine m :=
  ((List.finRange m).map fun i => varAt m i ^ e i).prod

theorem even_eq (p : E (Index m) →₀ ℕ) :
    (p.toMultiset.toList.map (evenGen (W m) (Index m) (stdBasis m))).prod =
      powers m (fun i => p ((evenIndex m).symm i)) := by
  classical
  let T := Subalgebra.center ℚ (Lambda (W m))
  let z : E (Index m) → T := fun a => ⟨_, central (W m) (Index m) (stdBasis m) a⟩
  let f : P (Index m) →ₐ[ℚ] Lambda (W m) := T.val.comp (MvPolynomial.aeval z)
  have hf : f ∘ MvPolynomial.X = evenGen (W m) (Index m) (stdBasis m) := by
    ext1 a
    simp only [Function.comp_apply, f, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  rw [← hf, ← List.map_map, ← map_list_prod, ← even_poly]
  let : Fintype (E (Index m)) := Fintype.ofEquiv _ (evenIndex m).symm
  have he : MvPolynomial.basisMonomials (E (Index m)) ℚ p =
      ∏ i : Fin m, (MvPolynomial.X ((evenIndex m).symm i) : P (Index m)) ^
        p ((evenIndex m).symm i) := by
    rw [← Equiv.prod_comp (evenIndex m) (fun i => (MvPolynomial.X ((evenIndex m).symm i) :
      P (Index m)) ^ p ((evenIndex m).symm i))]
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
  rw [he, Fin.prod_univ_def, map_list_prod, List.map_map]
  unfold powers
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,map_pow]
  rw [show f (MvPolynomial.X ((evenIndex m).symm i)) = varAt m i from
    congrFun hf ((evenIndex m).symm i)]

local instance ord (k : ℕ) : LinearOrder (O (Index k)) :=
  LinearOrder.lift' (oddIndex k) (oddIndex k).injective

def wedge (l : List (Fin m)) : affine m :=
  (l.map fun i => (affine m).d (varAt m i)).prod

theorem odd_eq (s : Finset (O (Index m))) :
    (s.sort.map (oddGen (W m) (Index m) (stdBasis m))).prod =
    wedge m (s.map (oddIndex m).toEmbedding).sort := by
  have h : oddGen (W m) (Index m) (stdBasis m) =
      (fun i => (affine m).d (varAt m i)) ∘ (oddIndex m).toEmbedding := by
    funext a
    obtain ⟨i,rfl⟩ := (oddIndex m).symm.surjective a
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    exact (dg m 0 (Finsupp.single i 1)).symm
  rw [h, ← List.map_map, Finset.map_sort (oddIndex m).toEmbedding s (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)]
  rfl

theorem affineIntegral : ∃ L : affine m →ₗ[ℚ] ℚ, ∀ e,
    L (powers m e * wedge m (List.finRange m)) = iterate e (List.finRange m) 0 := by
  classical
  obtain ⟨B,hB⟩ := gradedBasis (W m) (Index m) (stdBasis m)
  let v : ((E (Index m) →₀ ℕ) × Finset (O (Index m))) → ℚ :=
    fun x => iterate (fun i => x.1 ((evenIndex m).symm i)) (List.finRange m) 0
  refine ⟨B.constr ℚ v, fun e => ?_⟩
  let _ : Fintype (E (Index m)) := Fintype.ofEquiv _ (evenIndex m).symm
  let p : E (Index m) →₀ ℕ := Finsupp.equivFunOnFinite.symm (e ∘ evenIndex m)
  let s := Finset.univ.map (oddIndex m).symm.toEmbedding
  have ep : (fun i => p ((evenIndex m).symm i)) = e := by ext; simp [p]
  have es : s.map (oddIndex m).toEmbedding = Finset.univ := by
    ext i
    simp [s]
  have he := (hB p s).2
  erw [even_eq m p, odd_eq m s, ep, es, Fin.sort_univ] at he
  rw [← he, Module.Basis.constr_basis]
  exact congrArg (fun f => iterate f (List.finRange m) 0) ep

variable (S : SimplexSystem)

theorem basicIntegral : ∃ I : Integral S, ∀ k e,
    I k (term S k 0 e) = iterate e (List.finRange k) 0 := by
  choose F G hF hG hGF using retract S
  choose L hL using affineIntegral
  refine ⟨fun k => (L k).comp (F k).toAlgHom.toLinearMap, ?_⟩
  intro k e
  change L k ((F k).toAlgHom _) = _
  simp only [term, pow_zero, one_mul, volume, map_mul, map_list_prod, List.map_map,
    Function.comp_def, map_pow, (F k).chain, hF]
  exact hL k e

def raiseExp (e : Fin m → ℕ) (i j : Fin m) := e j + if j = i then 1 else 0

lemma raisedSum (e : Fin m → ℕ) (i : Fin m) :
    ∑ j, raiseExp m e i j = (∑ j, e j) + 1 := by
  simp [raiseExp, Finset.sum_add_distrib]

lemma raisedProd (e : Fin m → ℕ) (i : Fin m) :
    (∏ j, ((raiseExp m e i j).factorial : ℚ)) =
      (e i + 1 : ℚ) * ∏ j, ((e j).factorial : ℚ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ((e j).factorial : ℚ)) (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i, ((raiseExp m e i j).factorial : ℚ) =
      ((e j).factorial : ℚ) := by
    intro j hj
    simp [raiseExp,(Finset.mem_erase.mp hj).1]
  rw [Finset.prod_congr rfl h]
  simp [raiseExp,Nat.factorial_succ,mul_assoc]

lemma iterateRec (b : ℕ) (e : Fin m → ℕ) :
    iterate e (List.finRange m) (b+1) = iterate e (List.finRange m) b -
      ∑ i, iterate (raiseExp m e i) (List.finRange m) b := by
  simp_rw [orders m _ _ _ (List.Perm.refl _), raisedSum, raisedProd]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Nat.cast_sum,
    show b+1+(∑ i, e i)+m = b+(∑ i, e i)+m+1 by omega,
    show b+((∑ i, e i)+1)+m = b+(∑ i, e i)+m+1 by omega,
    Nat.factorial_succ (b+(∑ i, e i)+m), Nat.factorial_succ b]
  have h := factNe (b+(∑ i, e i)+m)
  have hp : (b : ℚ) + (∑ i, (e i : ℚ)) + m + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (b + (∑ i, e i) + m)
  push_cast
  field_simp
  ring

def coord (i : Fin (m+1)) : A S m := (S.form ⦋m⦌).t i
lemma coordCentral (i : Fin (m+1)) : coord m S i ∈ Subalgebra.center ℚ (A S m) := by
  apply Subalgebra.mem_center_iff.mpr
  intro y
  induction y using DirectSum.Decomposition.inductionOn (A S m).grade with
  | zero => simp
  | add x y h k => rw [add_mul,mul_add,h,k]
  | homogeneous x =>
    rw [(A S m).comm x.property (show coord m S i ∈ (A S m).grade 0 from (S.form ⦋m⦌).deg i)]
    simp

def poly (e : Fin m → ℕ) : A S m :=
  ((List.finRange m).map fun i => coord m S i.succ ^ e i).prod
lemma polyRaise (e : Fin m → ℕ) (i : Fin m) :
    poly m S (raiseExp m e i) = coord m S i.succ * poly m S e := by
  let T := Subalgebra.center ℚ (A S m)
  let z (j : Fin m) : T := ⟨_,coordCentral m S j.succ⟩
  have he (f : Fin m → ℕ) : poly m S f = T.val (∏ j, z j ^ f j) := by
    rw [Fin.prod_univ_def,map_list_prod,List.map_map]
    simp only [Function.comp_def,map_pow]
    rfl
  rw [he,he]
  have h : (∏ j, z j ^ raiseExp m e i j) = z i * ∏ j, z j ^ e j := by
    simp only [raiseExp,pow_add,Finset.prod_mul_distrib]
    simp [apply_ite,mul_comm]
  rw [h,map_mul]
  rfl

lemma termRec (b : ℕ) (e : Fin m → ℕ) :
    term S m (b+1) e = term S m b e - ∑ i, term S m b (raiseExp m e i) := by
  have h : coord m S 0 = 1 - ∑ i : Fin m, coord m S i.succ := by
    apply eq_sub_of_add_eq
    exact (Fin.sum_univ_succ (fun i => coord m S i)).symm.trans (S.form ⦋m⦌).total
  change coord m S 0 ^ (b+1) * poly m S e * volume S m =
    coord m S 0 ^ b * poly m S e * volume S m -
      ∑ i, coord m S 0 ^ b * poly m S (raiseExp m e i) * volume S m
  simp_rw [polyRaise]
  rw [pow_succ, mul_assoc _ (coord m S 0), ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sub_mul, ← mul_sub, ← one_sub_mul, ← h]

theorem moments : ∃ I : Integral S, ∀ k b e,
    I k (term S k b e) = iterate e (List.finRange k) b := by
  obtain ⟨I,h⟩ := basicIntegral S
  refine ⟨I,?_⟩
  intro k b
  induction b with
  | zero => exact h k
  | succ b ih =>
    intro e
    rw [termRec,map_sub,map_sum,iterateRec]
    simp_rw [ih]

theorem vanishes (I : Integral S) (k n : ℕ) (hk : k < n)
    (f : ⦋n⦌ ⟶ ⦋k⦌) (a : A S k) (ha : a ∈ (A S k).grade n) :
    I n ((S.pull f).toAlgHom a) = 0 := by
  rw [high S k n hk a ha,map_zero,map_zero]

section Products
variable {R : Type} [Ring R] {n : ℕ}
def seq (x : Fin n → R) := ((List.finRange n).map x).prod
def skip (x : Fin (n+1) → R) (j : Fin (n+1)) := seq (fun i => x (j.succAbove i))
lemma seqSucc (x : Fin (n+1) → R) :
    seq x = x 0 * seq (fun i : Fin n => x i.succ) := by
  simp [seq,List.finRange_succ,Function.comp_def]
lemma skipSucc (x : Fin (n+2) → R) (j : Fin (n+1)) :
    skip x j.succ = x 0 * skip (fun i : Fin (n+1) => x i.succ) j := by
  unfold skip
  rw [seqSucc]
  simp

lemma insertSign (x : Fin (n+1) → R) (hx : ∀ i j, x i * x j = -(x j * x i))
    (j : Fin (n+1)) :
    x j * skip x j = (-1 : ℤ)^j.val • seq x := by
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rw [seqSucc]
    simp [skip]
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [seqSucc]
      simp [skip]
    · rw [skipSucc, ← mul_assoc, hx, neg_mul, mul_assoc,
        ih (fun k => x k.succ) (fun _ _ => hx _ _), mul_smul_comm, seqSucc x,
        Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

lemma repeated (x : Fin n → R) (hx : ∀ i j, x i * x j = -(x j * x i))
    (hz : ∀ i, x i * x i = 0) (i : Fin n) : x i * seq x = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [seqSucc, ← mul_assoc]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hz,zero_mul]
    · rw [hx,neg_mul,mul_assoc,ih (fun k => x k.succ) (fun _ _ => hx _ _)
        (fun _ => hz _),mul_zero,neg_zero]

lemma omitSign (x : Fin (n+1) → R) (hx : ∀ i j, x i * x j = -(x j * x i))
    (hz : ∀ i, x i * x i = 0) (hs : ∑ i, x i = 0) (j : Fin (n+1)) :
    skip x j = (-1 : ℤ)^j.val • skip x 0 := by
  cases n with
  | zero =>
    have he : j = 0 := by omega
    simp [he]
  | succ n =>
    refine Fin.cases (by simp) (fun i => ?_) j
    let y (k : Fin (n+1)) := x k.succ
    have h : x 0 = - ∑ k, y k := eq_neg_of_add_eq_zero_left ((Fin.sum_univ_succ x).symm.trans hs)
    rw [skipSucc,h,neg_mul,Finset.sum_mul, Finset.sum_eq_single i]
    · change -(y i * skip y i) = (-1 : ℤ)^i.succ.val • seq y
      rw [insertSign y (fun _ _ => hx _ _), Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    · intro k _ hk
      obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hk
      exact repeated (fun a => y (i.succAbove a)) (fun _ _ => hx _ _) (fun _ => hz _) r
    · simp
end Products

variable {m} {S}

lemma swap1 {B : CDGA.{0}} {a b : B} (ha : a ∈ B.grade 1) (hb : b ∈ B.grade 1) :
    a*b = -(b*a) := by simpa using B.comm ha hb

lemma sq1 {B : CDGA.{0}} {a : B} (ha : a ∈ B.grade 1) : a*a = 0 := by
  have h : (2 : ℚ) • (a*a) = 0 := by
    rw [two_smul,← sub_neg_eq_add,← swap1 ha ha,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (by decide)

variable (S) (n : ℕ)
abbrev t (j : Fin n) := coord n S j.succ
abbrev dt (j : Fin n) := (A S n).d (t S n j)
lemma dtGrade (j : Fin n) : dt S n j ∈ (A S n).grade 1 :=
  (A S n).degree ((S.form ⦋n⦌).deg _)
def strip (j : Fin (n+1)) := skip (dt S (n+1)) j
def face (i : Fin (n+2)) := (S.pull (SimplexCategory.δ i)).toAlgHom

lemma faceT (i : Fin (n+2)) (k : Fin (n+1)) :
    face S n i (coord (n+1) S (i.succAbove k)) = coord n S k := by
  unfold face coord
  rw [S.coord]
  change (∑ a : Fin (n+1), if i.succAbove a = i.succAbove k then _ else _) = _
  simp
lemma faceSelf (i : Fin (n+2)) :
    face S n i (coord (n+1) S i) = 0 := by
  unfold face coord
  rw [S.coord]
  change (∑ a : Fin (n+1), if i.succAbove a = i then _ else _) = _
  simp [Fin.succAbove_ne]

lemma faceD (i : Fin (n+2)) (a : A S (n+1)) :
    face S n i ((A S (n+1)).d a) = (A S n).d (face S n i a) :=
  (S.pull (SimplexCategory.δ i)).chain _
lemma faceSkip (i : Fin (n+1)) (j : Fin n) :
    face S n i.succ (t S (n+1) (i.succAbove j)) = t S n j := by
  simpa only [Fin.succ_succAbove_succ] using faceT S n i.succ j.succ
lemma faceZero (j : Fin (n+1)) :
    face S n 0 (t S (n+1) j) = coord n S j := faceT S n 0 j

lemma stripZero (j : Fin (n+1)) :
    face S n 0 (strip S n j) = (-1 : ℤ)^j.val • volume S n := by
  let x (i : Fin (n+1)) := (A S n).d (coord n S i)
  have hx (i) : x i ∈ (A S n).grade 1 := (A S n).degree ((S.form ⦋n⦌).deg _)
  simp only [strip,skip,seq,dt,map_list_prod,List.map_map,Function.comp_def,faceD,faceZero]
  exact omitSign x (fun i k => swap1 (hx i) (hx k)) (fun i => sq1 (hx i))
    (S.form ⦋n⦌).dtotal j

lemma stripSelf (j : Fin (n+1)) :
    face S n j.succ (strip S n j) = volume S n := by
  simp only [strip,skip,seq,dt,map_list_prod,List.map_map,Function.comp_def,faceD,faceSkip]
  rfl

lemma stripOther (i j : Fin (n+1)) (h : i ≠ j) :
    face S n i.succ (strip S n j) = 0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  unfold strip skip seq
  rw [map_list_prod,List.map_map]
  apply List.prod_eq_zero
  apply List.mem_map.mpr
  refine ⟨k,by simp,?_⟩
  simp only [Function.comp_apply,dt,t,faceD,faceSelf,map_zero]

def rest (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :=
  skip (fun i => t S (n+1) i ^ e i) j

lemma splitPoly (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    poly (n+1) S e = t S (n+1) j ^ e j * rest S n e j := by
  let T := Subalgebra.center ℚ (A S (n+1))
  let z (i : Fin (n+1)) : T := ⟨_,coordCentral (n+1) S i.succ⟩
  have he := congrArg T.val (Fin.prod_univ_succAbove (fun i => z i ^ e i) j)
  simp only [Fin.prod_univ_def,map_mul,map_list_prod,List.map_map,Function.comp_def,map_pow] at he
  exact he

lemma diffSeq {B : CDGA.{0}} {ι : Type} (l : List ι) (x : ι → B)
    (h : ∀ i, B.d (x i) = 0) : B.d (l.map x).prod = 0 := by
  induction l with
  | nil => exact B.d_one
  | cons i l ih => simp [B.leibniz,h,ih]

lemma diffProdKill {B : CDGA.{0}} {ι : Type} (l : List ι) (x : ι → B)
    (a : B) (hc : ∀ i, x i ∈ Subalgebra.center ℚ B)
    (h : ∀ i, B.d (x i) * a = 0) : B.d (l.map x).prod * a = 0 := by
  induction l with
  | nil => simp [B.d_one]
  | cons i l ih =>
    have he : (l.map x).prod ∈ Subalgebra.center ℚ B :=
      Subalgebra.list_prod_mem _ (by intro y hy; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy; exact hc j)
    rw [List.map_cons,List.prod_cons,B.leibniz,add_mul,mul_assoc,mul_assoc,
      ih,mul_zero,add_zero,← Subalgebra.mem_center_iff.mp he a,← mul_assoc,h,zero_mul]

lemma diffPower {B : CDGA.{0}} (x : B) (hx : x ∈ B.grade 0)
    (hc : x ∈ Subalgebra.center ℚ B) (k : ℕ) :
    B.d (x^(k+1)) = (k+1) • (x^k * B.d x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' x (k+1),B.leibniz,B.parity_mem hx,pow_zero,one_smul,
      Subalgebra.mem_center_iff.mp (Subalgebra.pow_mem _ hc (k+1)) (B.d x),
      ih,mul_smul_comm,← mul_assoc x,pow_succ' x k |>.symm, succ_nsmul _ (k+1),add_comm]

lemma diffRest (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    (A S (n+1)).d (rest S n e j * strip S n j) = 0 := by
  have hs : (A S (n+1)).d (strip S n j) = 0 :=
    diffSeq (List.finRange n) (fun i => dt S (n+1) (j.succAbove i)) (fun _ => (A S (n+1)).square _)
  rw [CDGA.leibniz,hs,mul_zero,add_zero]
  unfold rest skip seq
  apply diffProdKill _ _ _ (fun i => Subalgebra.pow_mem _ (coordCentral _ S _) _)
  intro i
  have hz : dt S (n+1) (j.succAbove i) * strip S n j = 0 :=
    repeated (fun k => dt S (n+1) (j.succAbove k))
      (fun _ _ => swap1 (dtGrade _ _ _) (dtGrade _ _ _)) (fun _ => sq1 (dtGrade _ _ _)) i
  cases e (j.succAbove i) with
  | zero => rw [pow_zero,CDGA.d_one,zero_mul]
  | succ k =>
    change (A S (n+1)).d (t S (n+1) (j.succAbove i) ^ (k+1)) * _ = _
    rw [diffPower (B := A S (n+1)) (t S (n+1) (j.succAbove i)) ((S.form ⦋n+1⦌).deg _) (coordCentral _ _ _),smul_mul_assoc, mul_assoc]
    change (k+1) • (_ * (dt S (n+1) (j.succAbove i) * strip S n j)) = _
    rw [hz,mul_zero,smul_zero]

def lowerExp (e : Fin (n+1) → ℕ) (j : Fin (n+1)) := Function.update e j (e j - 1)

lemma diffMono (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    (A S (n+1)).d (poly (n+1) S e * strip S n j) =
    e j • ((-1 : ℤ)^j.val • term S (n+1) 0 (lowerExp n e j)) := by
  have he : rest S n (lowerExp n e j) j = rest S n e j := by
    simp [rest,skip,lowerExp,Fin.succAbove_ne]
  have hc : rest S n e j ∈ Subalgebra.center ℚ (A S (n+1)) := by
    unfold rest skip seq
    apply Subalgebra.list_prod_mem
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact Subalgebra.pow_mem _ (coordCentral _ S _) _
  have ht : term S (n+1) 0 (lowerExp n e j) =
      (t S (n+1) j ^ (e j - 1) * rest S n e j) * volume S (n+1) := by
    change (_ ^ 0 * poly (n+1) S (lowerExp n e j)) * _ = _
    rw [pow_zero,one_mul,splitPoly _ _ _ j,he]
    simp [lowerExp]
  rw [ht,splitPoly S n e j,mul_assoc,CDGA.leibniz,diffRest,mul_zero,add_zero]
  cases e j with
  | zero => simp [CDGA.d_one]
  | succ k =>
    have hi : (A S (n+1)).d (t S (n+1) j) * strip S n j =
        (-1 : ℤ)^j.val • volume S (n+1) :=
      insertSign (dt S (n+1)) (fun _ _ => swap1 (dtGrade _ _ _) (dtGrade _ _ _)) j
    rw [diffPower (B := A S (n+1)) (t S (n+1) j) ((S.form ⦋n+1⦌).deg _) (coordCentral _ _ _),
      smul_mul_assoc,mul_assoc,← mul_assoc ((A S (n+1)).d _),
      Subalgebra.mem_center_iff.mp hc, mul_assoc (rest S n e j),hi,
      mul_smul_comm,mul_smul_comm,← mul_assoc,Nat.add_sub_cancel]

lemma upper (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    face S n 0 (poly (n+1) S e * strip S n j) =
      (-1 : ℤ)^j.val • term S n (e 0) (fun i => e i.succ) := by
  change face S n 0 (seq (fun i => t S (n+1) i ^ e i) * strip S n j) = _
  rw [map_mul,stripZero,mul_smul_comm,seqSucc,map_mul,map_pow,faceZero]
  simp only [seq,map_list_prod,List.map_map,Function.comp_def,map_pow,faceZero]
  rfl

lemma bottom (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    face S n j.succ (poly (n+1) S e * strip S n j) =
      if e j = 0 then term S n 0 (fun i => e (j.succAbove i)) else 0 := by
  have hr : face S n j.succ (rest S n e j) = poly n S (fun i => e (j.succAbove i)) := by
    simp only [rest,skip,seq,map_list_prod,List.map_map,Function.comp_def,map_pow,faceSkip]
    rfl
  rw [map_mul,stripSelf,splitPoly S n e j,map_mul,hr,map_pow,
    show face S n j.succ (t S (n+1) j) = 0 from faceSelf S n j.succ]
  split
  · rename_i h
    rw [h,pow_zero,one_mul,term,pow_zero,one_mul]
    rfl
  · rename_i h
    rw [zero_pow h,zero_mul,zero_mul]

def boundaryMoment (e : Fin (n+1) → ℕ) : ℚ :=
  (∏ i, ((e i).factorial : ℚ)) / (((∑ i, e i) + n).factorial : ℚ)

lemma momentFace (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    iterate (fun i => e (j.succAbove i)) (List.finRange n) (e j) = boundaryMoment n e := by
  rw [orders _ _ _ _ (List.Perm.refl _),boundaryMoment,
    Fin.prod_univ_succAbove _ j,Fin.sum_univ_succAbove e j]

lemma momentDiff (e : Fin (n+1) → ℕ) (j : Fin (n+1)) (hj : e j ≠ 0) :
    e j • iterate (lowerExp n e j) (List.finRange (n+1)) 0 = boundaryMoment n e := by
  rw [orders _ _ _ _ (List.Perm.refl _),boundaryMoment,
    Fin.prod_univ_succAbove (fun i => ((e i).factorial : ℚ)) j,
    Fin.prod_univ_succAbove (fun i => ((lowerExp n e j i).factorial : ℚ)) j,
    Fin.sum_univ_succAbove e j,Fin.sum_univ_succAbove (lowerExp n e j) j]
  simp only [lowerExp,Function.update_self,Function.update_of_ne (Fin.succAbove_ne _ _),
    zero_add,Nat.factorial_zero,Nat.cast_one,one_mul,nsmul_eq_mul]
  rw [show e j - 1 + (∑ i, e (j.succAbove i)) + (n+1) =
      e j + (∑ i, e (j.succAbove i)) + n by omega,
    show (e j).factorial = e j * (e j-1).factorial by
      cases heq : e j with
      | zero => contradiction
      | succ k => exact Nat.factorial_succ k]
  push_cast
  ring

def Stokes (I : Integral S) (a : A S (n+1)) : Prop :=
  I (n+1) ((A S (n+1)).d a) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • I n (face S n i a)

theorem stokesMono (I : Integral S)
    (h : ∀ k b e, I k (term S k b e) = iterate e (List.finRange k) b)
    (e : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    Stokes S n I (poly (n+1) S e * strip S n j) := by
  unfold Stokes
  rw [diffMono,map_nsmul,map_zsmul,h,Fin.sum_univ_succ,upper,map_zsmul,h,
    Finset.sum_eq_single j]
  · have hu : iterate (fun i => e i.succ) (List.finRange n) (e 0) = boundaryMoment n e :=
      momentFace n e 0
    rw [hu,bottom,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    split
    · rename_i hz
      rw [h,← hz,momentFace,hz,zero_smul,add_neg_cancel]
    · rename_i hz
      rw [map_zero,smul_zero,neg_zero,add_zero,smul_comm,momentDiff n e j hz]
  · intro i _ hij
    rw [map_mul,stripOther S n i j hij,mul_zero,map_zero,smul_zero]
  · simp

lemma missingIndex (s : Finset (Fin (n+1))) (hs : s.card = n) :
    ∃ j : Fin (n+1), s.sort = (List.finRange n).map j.succAbove := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp
    (show sᶜ.card = 1 by simp [Finset.card_compl, hs])
  have he : s = {j}ᶜ := by rw [← hj,compl_compl]
  subst s
  refine ⟨j,?_⟩
  rw [← Finset.listMap_orderEmbOfFin_finRange _ hs]
  apply List.map_congr_left
  intro i _
  rw [Finset.orderEmbOfFin_compl_singleton_apply]
  rfl

lemma affineInduction (Q : affine (n+1) → Prop)
    (hz : Q 0) (ha : ∀ x y, Q x → Q y → Q (x+y))
    (hr : ∀ (r : ℚ) x, Q x → Q (r • x))
    (hb : ∀ e (j : Fin (n+1)), Q (powers (n+1) e *
      wedge (n+1) ((List.finRange n).map j.succAbove)))
    (x : affine (n+1)) (hx : x ∈ (affine (n+1)).grade n) : Q x := by
  classical
  let k := n+1
  obtain ⟨B,hB⟩ := gradedBasis (W k) (Index k) (stdBasis k)
  have evenZero (i : E (Index k)) : i.1.val = 0 := by
    obtain ⟨j,hj⟩ := i.1.property
    have h := i.2.isLt
    split at h <;> omega
  have oddOne (i : O (Index k)) : i.1.val = 1 := by
    obtain ⟨j,hj⟩ := i.1.property
    have h := i.2.isLt
    split at h <;> omega
  change x ∈ lambdaGrade (W k) n at hx
  suffices ∀ y, Q (GradedAlgebra.proj (lambdaGrade (W k)) n y) by
    have h := this x
    rw [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hx,DirectSum.of_eq_same] at h
    exact h
  intro y
  have hy : y ∈ Submodule.span ℚ (Set.range B) := by rw [B.span_eq]; trivial
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact hz
  | add a b _ _ ia ib => rw [map_add]; exact ha _ _ ia ib
  | smul r a _ ia => rw [map_smul]; exact hr r _ ia
  | mem z h =>
    obtain ⟨⟨p,s⟩,rfl⟩ := h
    obtain ⟨hg,he⟩ := hB p s
    simp [evenZero,oddOne,Finsupp.sum] at hg
    rw [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hg]
    by_cases h : n = s.card
    · have hg' : B (p,s) ∈ lambdaGrade (W k) n := h.symm ▸ hg
      obtain ⟨j,hj⟩ := missingIndex n (s.map (oddIndex k).toEmbedding) (by rw [Finset.card_map,h])
      erw [even_eq k p,odd_eq k s,hj] at he
      have hp : GradedAlgebra.proj (lambdaGrade (W k)) n (B (p,s)) = B (p,s) := by
        rw [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hg',DirectSum.of_eq_same]
      rw [← DirectSum.decompose_of_mem _ hg, ← GradedAlgebra.proj_apply, hp,he]
      exact hb _ j
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact hz

theorem stokes (I : Integral S)
    (h : ∀ k b e, I k (term S k b e) = iterate e (List.finRange k) b)
    (a : A S (n+1)) (ha : a ∈ (A S (n+1)).grade n) : Stokes S n I a := by
  obtain ⟨F,G,_,hG,hGF⟩ := retract S (n+1)
  have hg (i : Fin (n+1)) : G.toAlgHom (varAt (n+1) i) = t S (n+1) i := hG i.succ
  rw [← hGF a]
  apply affineInduction n (fun x => Stokes S n I (G.toAlgHom x)) _ _ _ _ _ (F.graded ha)
  · simp [Stokes]
  · intro x y hx hy
    unfold Stokes at *
    simp only [map_add,hx,hy,smul_add,Finset.sum_add_distrib]
  · intro r x hx
    unfold Stokes at *
    simp only [map_smul,hx,Finset.smul_sum,smul_comm r]
  · intro e j
    simp only [powers,wedge,map_mul,map_list_prod,List.map_map,Function.comp_def,
      map_pow,G.chain,hg]
    exact stokesMono S n I h e j

theorem existence : existenceSpec := by
  intro T
  obtain ⟨I,h⟩ := moments T
  exact ⟨I,h,fun k => stokes T k I h,vanishes T I⟩

/-- Each monomial may use its own order of elimination. Linearity makes
the result independent of the chosen polynomial presentation as well. -/
theorem integrateSum {T : SimplexSystem} {I : Integral T} (h : Laws T I)
    {ι : Type*} (s : Finset ι) (c : ι → ℚ) (b : ι → ℕ) (e : ι → Fin n → ℕ)
    (l : ι → List (Fin n)) (hl : ∀ i ∈ s, (l i).Perm (List.finRange n)) :
    I n (∑ i ∈ s, c i • term T n (b i) (e i)) =
      ∑ i ∈ s, c i * iterate (e i) (l i) (b i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul, h.1, orders _ _ _ _ (hl i hi),
    orders _ _ _ _ (List.Perm.refl _)]

end JointTopology.Homotopy.PL.Integration
