import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopParts
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP01
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.DOP01
open GeoVolumeTwo.Differential DopParts Specs.GeoVolumeTwo.DopParts
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U V : X.left.Opens} {P Q : Op X U} {m n : ℕ}
abbrev F (k : ℕ) (P : Op X U) := SheafEnd P ∧ commTest k P

lemma seRes (h : V ≤ U) (p : SheafEnd P) : SheafEnd (res h P) :=
  fun _ k => p _ (k.trans h)

lemma seMult (f : Γ(X.left,U)) : SheafEnd (mult f) := by
  intro V h a
  constructor
  · intro c
    exact mul_left_comm _ _ _
  · intro W k
    change X.left.presheaf.map (homOfLE k).op (_ * a) = _ * _
    rw [map_mul]
    rw [← CommRingCat.comp_apply, ← X.left.presheaf.map_comp]
    rfl

lemma seBin (p : SheafEnd P) (q : SheafEnd Q) :
    SheafEnd (P-Q) ∧ SheafEnd (P+Q) ∧ SheafEnd (P*Q) := by
  refine ⟨?_,?_,?_⟩ <;> intro V h a <;> constructor
  · intro c
    change P _ _ - Q _ _ = _ * (P _ _ - Q _ _)
    rw [(p V h a).1, (q V h a).1, mul_sub]
  · intro W k
    change X.left.presheaf.map (homOfLE k).op (P ⟨V,h⟩ a - Q ⟨V,h⟩ a) = _
    rw [map_sub, (p V h a).2 W k, (q V h a).2 W k]
    rfl
  · intro c
    change P _ _ + Q _ _ = _ * (P _ _ + Q _ _)
    rw [(p V h a).1, (q V h a).1, mul_add]
  · intro W k
    change X.left.presheaf.map (homOfLE k).op (P ⟨V,h⟩ a + Q ⟨V,h⟩ a) = _
    rw [map_add, (p V h a).2 W k, (q V h a).2 W k]
    rfl
  · intro c
    change P _ (Q _ _) = _ * P _ (Q _ _)
    rw [(q V h a).1, (p V h _).1]
  · intro W k
    change X.left.presheaf.map (homOfLE k).op (P ⟨V,h⟩ (Q ⟨V,h⟩ a)) = _
    rw [(p V h _).2 W k, (q V h a).2 W k]
    rfl

lemma fZero (k : ℕ) : F k (0 : Op X U) := by
  induction k generalizing U with
  | zero => exact ⟨by simp [SheafEnd], by rw [commTest]⟩
  | succ k ih =>
    refine ⟨(ih (U := U)).1, ?_⟩
    rw [commTest]
    intro V h f
    rw [show res h (0 : Op X U) = 0 from rfl, zero_mul, mul_zero, sub_self]
    exact (ih (U := V)).2

lemma fRes (h : V ≤ U) (p : F m P) : F m (res h P) := by
  refine ⟨seRes h p.1, ?_⟩
  have e := p.2
  cases m with
  | zero => rw [commTest] at *; rw [e]; rfl
  | succ m =>
    rw [commTest] at e ⊢
    exact fun W k => e W (k.trans h)

def comm {R : Type} [Ring R] (a b : R) := a*b-b*a

lemma fComm (p : F (m+1) P) (h : V ≤ U) (f : Γ(X.left,V)) :
    F m (comm (res h P) (mult f)) := by
  have a := seRes h p.1
  have b := seMult f
  exact ⟨(seBin (seBin a b).2.2 (seBin b a).2.2).1, (commTest.eq_2 .. ▸ p.2) V h f⟩

lemma fBin (p : F m P) (q : F m Q) : F m (P-Q) ∧ F m (P+Q) := by
  induction m generalizing U with
  | zero =>
    have a := p.2
    have b := q.2
    rw [commTest] at a b
    rw [a,b,sub_self,add_zero]
    exact ⟨fZero _, fZero _⟩
  | succ m ih =>
    refine ⟨⟨(seBin p.1 q.1).1,?_⟩,⟨(seBin p.1 q.1).2.1,?_⟩⟩ <;>
      rw [commTest] <;> intro V h f
    · rw [show res h (P-Q) = res h P - res h Q from rfl]
      convert (ih (fComm p h f) (fComm q h f)).1.2 using 1
      unfold comm
      simp only [sub_mul, mul_sub]; abel
    · rw [show res h (P+Q) = res h P + res h Q from rfl]
      convert (ih (fComm p h f) (fComm q h f)).2.2 using 1
      unfold comm
      simp only [add_mul, mul_add]; abel


lemma f0 (p : F 0 P) : P = 0 := by simpa [commTest] using p.2

lemma fMono (p : F m P) (h : m ≤ n) : F n P := by
  induction m generalizing U n with
  | zero => rw [f0 p]; exact fZero _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨p.1, ?_⟩
      rw [commTest]
      exact fun _ k f => (ih (fComm p k f) (Nat.le_of_succ_le_succ h)).2

lemma fMult (f : Γ(X.left,U)) : F 1 (mult f) := by
  refine ⟨seMult f, ?_⟩
  rw [commTest]
  intro V h g
  rw [commTest, sub_eq_zero]
  funext W
  apply AddMonoidHom.ext
  intro a
  exact mul_left_comm _ _ _

lemma fDer (p : tangent P) : F 2 P := by
  refine ⟨p.1, ?_⟩
  rw [commTest]
  intro V h f
  suffices res h P * mult f - mult f * res h P = mult (P ⟨V,h⟩ f) by
    rw [this]; exact (fMult _).2
  funext W
  apply AddMonoidHom.ext
  intro a
  let r := X.left.presheaf.map (homOfLE (show W.val ≤ V from W.property)).op
  change P ⟨W.val,W.property.trans h⟩ (r f * a) - r f * P ⟨W.val,W.property.trans h⟩ a = r (P ⟨V,h⟩ f) * a
  rw [p.2, add_sub_cancel_left, mul_comm a, (p.1 V h f).2 W.val W.property]

lemma asMult (p : F 1 P) : P = mult (P ⟨U,show U ≤ U from le_rfl⟩ 1) := by
  funext V
  apply AddMonoidHom.ext
  intro a
  have e := sub_eq_zero.mp (f0 (fComm p (show V.val ≤ U from V.property) a))
  have t := congrArg (fun T : Op X V.val => T ⟨V.val,show V.val ≤ V.val from le_rfl⟩ 1) e
  let r := X.left.presheaf.map (homOfLE (show V.val ≤ U from V.property)).op
  change P V a = r (P ⟨U,show U ≤ U from le_rfl⟩ 1) * a
  rw [(p.1 U le_rfl 1).2 _ V.property, map_one, mul_comm]
  change P V (X.left.presheaf.map (homOfLE (le_refl V.val)).op a * 1) =
    X.left.presheaf.map (homOfLE (le_refl V.val)).op a * P V 1 at t
  simpa using t


lemma fProd (p : F (m+1) P) (q : F (n+1) Q) :
    F (m+n+1) (P*Q) := by
  induction t : m+n using Nat.strong_induction_on generalizing U m n with
  | h t ih =>
    subst t
    refine ⟨(seBin p.1 q.1).2.2,?_⟩
    rw [commTest]
    intro V k f
    let a := comm (res k P) (mult f)
    let b := comm (res k Q) (mult f)
    have ha : F m a := fComm p k f
    have hb : F n b := fComm q k f
    have l : F (m+n) (a * res k Q) := by
      cases m with
      | zero =>
        simp only [f0 ha, zero_mul]
        exact fZero _
      | succ r => exact fMono (ih (r+n) (by omega) ha (fRes k q) rfl) (by omega)
    have r : F (m+n) (res k P * b) := by
      cases n with
      | zero =>
        simp only [f0 hb, mul_zero]
        exact fZero _
      | succ s => exact fMono (ih (m+s) (by omega) (fRes k p) hb rfl) (by omega)
    rw [show res k (P*Q) = res k P * res k Q from rfl]
    convert (fBin l r).2.2 using 1
    simp only [a,b,comm,sub_mul,mul_sub,mul_assoc]
    abel

lemma fLie (p : F (m+1) P) (q : F (n+1) Q) :
    F (m+n) (comm P Q) := by
  induction t : m+n using Nat.strong_induction_on generalizing U m n with
  | h t ih =>
    subst t
    by_cases ht : m+n = 0
    · have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst m n
      rw [asMult q]
      exact fComm p (le_refl U) _
    refine ⟨(seBin (seBin p.1 q.1).2.2 (seBin q.1 p.1).2.2).1, ?_⟩
    rw [← Nat.sub_add_cancel (show 1 ≤ m+n by omega), commTest]
    intro V k f
    let a := comm (res k P) (mult f)
    let b := comm (res k Q) (mult f)
    have ha : F m a := fComm p k f
    have hb : F n b := fComm q k f
    have l : F (m+n-1) (comm a (res k Q)) := by
      cases m with
      | zero =>
        simp only [comm, f0 ha, zero_mul, mul_zero, sub_self]
        exact fZero _
      | succ r => exact fMono (ih (r+n) (by omega) ha (fRes k q) rfl) (by omega)
    have r : F (m+n-1) (comm (res k P) b) := by
      cases n with
      | zero =>
        simp only [comm, f0 hb, mul_zero, zero_mul, sub_self]
        exact fZero _
      | succ s => exact fMono (ih (m+s) (by omega) (fRes k p) hb rfl) (by omega)
    rw [show res k (comm P Q) = comm (res k P) (res k Q) from rfl]
    convert (fBin l r).2.2 using 1
    simp only [a,b,comm,sub_mul,mul_sub,mul_assoc]
    abel

lemma fNat : orderLE m P ↔ F (m+1) P := by simp [orderLE,F]

lemma tanRes (h : V ≤ U) (p : tangent P) : tangent (res h P) :=
  ⟨seRes h p.1, fun W k => p.2 W (k.trans h)⟩

theorem filtration : Specs.GeoVolumeTwo.DOP01.filtration := by
  intro Y _ W
  refine ⟨fun T => ⟨fun h => f0 h, fun h => h.symm ▸ fZero 0⟩, fMult, fun _ => fDer, ?_⟩
  intro i j T S ht hs
  rw [fNat] at ht hs
  refine ⟨fun h => fNat.mpr (fMono ht (by omega)), fun h => ?_, ?_, ?_,
    fun V k => ⟨fNat.mpr (fRes k ht), rfl, tanRes k⟩⟩
  · subst j; exact fNat.mpr (fBin ht hs).1
  · rw [← Nat.cast_add,fNat]; exact fProd ht hs
  · unfold orderLE
    rw [sub_add_cancel, ← Nat.cast_add, Int.toNat_natCast]
    exact fLie ht hs


section Algebra
variable {A : Type} [CommRing A] [Algebra ℂ A] {d : Fin n → Derivation ℂ A A}
  {x : Fin n → A}
open TensorProduct
def test (x : Fin n → A) (a : Fin n → ℕ) : Module.End ℂ A →ₗ[A] A where
  toFun P := P.liftBaseChange A (raw x a)
  map_add' P Q := LinearMap.congr_fun (map_add (LinearMap.liftBaseChangeEquiv A) P Q) _
  map_smul' c P := by
    suffices (c • P).liftBaseChange A = c • P.liftBaseChange A by
      rw [this]; rfl
    ext z
    simp

lemma facUnit (A : Type) [CommRing A] [Algebra ℂ A] (a : Fin n → ℕ) :
    IsUnit (fac a : A) := by
  have hn : (fac a : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i) :
      fac a ≠ 0)
  simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)

lemma liOrdered (hc : ∀ i j, Commute (d i).toLinearMap (d j).toLinearMap)
    (hd : partials x d) : LinearIndependent A (ordered d) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have e := congrArg (test x i) hg
  have he : ∀ a, test x i (ordered d a) = if a = i then (fac a : A) else 0 :=
    fun a => pair_raw hc hd a i
  simp [map_sum,he,mul_ite,hi] at e
  exact (facUnit A i).mul_left_eq_zero.mp (by simpa using e)



instance finiteIndex (n m : ℕ) : Finite (Index n m) :=
  Finite.of_injective (fun a i => (⟨a.val i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      a.property)⟩ : Fin (m+1)) : Index n m → Fin n → Fin (m+1))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

lemma expansion [Algebra (Poly n) A] [IsScalarTower ℂ (Poly n) A]
    [Algebra.FormallyEtale (Poly n) A] (hd : partials (variableAt A n) d)
    {T : Module.End ℂ A} (ht : below (m+1) T) :
    T ∈ Submodule.span A (Set.range fun a : Index n m => ordered d a.val) := by
  classical
  let := Fintype.ofFinite (Index n m)
  obtain ⟨b,hb,hj⟩ := coordinates A n m
  obtain ⟨L,hL,_⟩ := (duality A m T).mp ht
  let c := fun a : Index n m => L (b a) * algebraMap ℂ A (fac a.val : ℂ)⁻¹
  have e : T = ∑ a : Index n m, c a • ordered d a.val := by
    refine LinearMap.ext fun z => ?_
    rw [← hL, ← b.sum_repr (jet m z), map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hj d hd, Algebra.smul_def (R := ℂ), LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold c fac
    ring
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,rfl⟩)

end Algebra

section WeylProof
lemma powerZero {R : Type} [Monoid R] (v : Fin n → R) : powerWord v 0 = 1 := by
  induction n with
  | zero => simp [powerWord]
  | succ n ih =>
    unfold powerWord
    rw [List.ofFn_succ,List.prod_cons,Pi.zero_apply,pow_zero,one_mul]
    exact ih (fun i => v i.succ)

lemma powerInc {R : Type} [Monoid R] {v : Fin n → R} (hc : ∀ i j, Commute (v i) (v j))
    (a : Fin n → ℕ) (j : Fin n) : powerWord v (inc a j) = v j * powerWord v a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    unfold powerWord
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => v i ^ a i), List.prod_cons, List.prod_cons]
    cases j using Fin.cases with
    | zero => simp [inc,pow_succ',mul_assoc, show ∀ i : Fin n, (0 : Fin (n+1)) ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm]
    | succ j =>
      have h := ih (v := fun i => v i.succ) (fun i k => hc _ _) (fun i => a i.succ) j
      simp only [powerWord,inc] at h
      simp only [inc, Fin.succ_ne_zero, ↓reduceIte, add_zero, Fin.succ_inj, h]
      rw [← mul_assoc, ((hc 0 j.succ).pow_left _).eq, mul_assoc]

lemma xx (i j : Fin n) : Commute (coord i) (coord j) := by
  have e := RingQuot.mkAlgHom_rel ℂ (WeylRel.xx i j)
  rw [map_mul,map_mul] at e
  exact e

lemma dd (i j : Fin n) : Commute (deriv i) (deriv j) := by
  have e := RingQuot.mkAlgHom_rel ℂ (WeylRel.dd i j)
  rw [map_mul,map_mul] at e
  exact e

lemma dx (i j : Fin n) : deriv i * coord j =
    coord j * deriv i + if i = j then 1 else 0 := by
  have e := RingQuot.mkAlgHom_rel ℂ (WeylRel.dx i j)
  rw [map_sub,map_mul,map_mul,apply_ite (RingQuot.mkAlgHom ℂ (WeylRel n)),map_one,map_zero] at e
  exact sub_eq_iff_eq_add'.mp e



abbrev S (n : ℕ) := Submodule.span ℂ (Set.range (pbw (n := n)))
lemma inS (a b : Fin n → ℕ) : pbw (a,b) ∈ S n := Submodule.subset_span ⟨_,rfl⟩

lemma leftX (i : Fin n) {T : Weyl n} (h : T ∈ S n) : coord i * T ∈ S n := by
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨a,b⟩,rfl⟩ := ht
    simpa only [pbw,powerInc xx,mul_assoc] using inS (inc a i) b
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact (S n).add_mem ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact (S n).smul_mem c ha

lemma leftD (i : Fin n) {T : Weyl n} (h : T ∈ S n) : deriv i * T ∈ S n := by
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨a,b⟩,rfl⟩ := ht
    induction a using exp_ind with
    | hz => simpa only [pbw,powerZero,one_mul,powerInc dd] using inS 0 (inc b i)
    | hs a j ih =>
      have e : pbw (inc a j,b) = coord j * pbw (a,b) := by rw [pbw,pbw,powerInc xx,mul_assoc]
      rw [e,← mul_assoc,dx,add_mul,mul_assoc]
      apply (S n).add_mem (leftX j ih)
      split
      · rw [one_mul]; exact inS _ _
      · simp
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact (S n).add_mem ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact (S n).smul_mem c ha

lemma spansW (n : ℕ) : ⊤ ≤ S n := by
  intro T htop; clear htop
  have one : (1 : Weyl n) ∈ S n := by simpa [pbw,powerZero] using inS (n := n) 0 0
  suffices ∀ U ∈ S n, T * U ∈ S n by simpa using this _ one
  obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel n) T
  induction w using FreeAlgebra.induction with
  | grade0 c =>
    intro U h
    rw [AlgHom.commutes,← Algebra.smul_def]
    exact (S n).smul_mem c h
  | grade1 x =>
    intro U h
    cases x with
    | inl i => exact leftX i h
    | inr i => exact leftD i h
  | mul a b ha hb =>
    intro U h; rw [map_mul,mul_assoc]; exact ha _ (hb _ h)
  | add a b ha hb =>
    intro U h; rw [map_add,add_mul]; exact (S n).add_mem (ha _ h) (hb _ h)



open MvPolynomial
abbrev pd (i : Fin n) : Derivation ℂ (Poly n) (Poly n) := pderiv i
abbrev Xp (i : Fin n) : Poly n := MvPolynomial.X i

lemma pdSpec (n : ℕ) : partials Xp (pd (n := n)) := by
  intro i j
  simp [pd,Xp,pderiv_X,Pi.single_apply,eq_comm]

lemma pdComm (i j : Fin n) : Commute (pd i).toLinearMap (pd j).toLinearMap :=
  LinearMap.ext ((derivations (Poly n) n).2 pd (pdSpec n) i j)

def freeAct (n : ℕ) : Words n →ₐ[ℂ] Module.End ℂ (Poly n) :=
  FreeAlgebra.lift ℂ (Sum.elim (fun i => LinearMap.mul ℂ _ (Xp i)) (fun i => (pd i).toLinearMap))

lemma relations {a b : Words n} (h : WeylRel n a b) : freeAct n a = freeAct n b := by
  cases h with
  | xx i j =>
    simp only [map_mul,Xgen,freeAct,FreeAlgebra.lift_ι_apply,Sum.elim_inl]
    exact LinearMap.ext fun z => mul_left_comm _ _ _
  | dd i j =>
    simp only [map_mul,Dgen,freeAct,FreeAlgebra.lift_ι_apply,Sum.elim_inr]
    exact (pdComm i j).eq
  | dx i j =>
    rw [map_sub,map_mul,map_mul,apply_ite (freeAct n),map_one,map_zero]
    simp only [Dgen,Xgen,freeAct,FreeAlgebra.lift_ι_apply,Sum.elim_inr,Sum.elim_inl]
    refine LinearMap.ext fun z => ?_
    change pd i (Xp j * z) - Xp j * pd i z = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,pdSpec n i j]
    split <;> simp

def rho (n : ℕ) : Weyl n →ₐ[ℂ] Module.End ℂ (Poly n) :=
  RingQuot.liftAlgHom ℂ ⟨freeAct n,fun _ _ => relations⟩

lemma rhoX (i : Fin n) : rho n (coord i) = LinearMap.mul ℂ _ (Xp i) := by
  rw [rho,coord,letter,RingQuot.liftAlgHom_mkAlgHom_apply,freeAct,FreeAlgebra.lift_ι_apply]
  rfl
lemma rhoD (i : Fin n) : rho n (deriv i) = (pd i).toLinearMap := by
  rw [rho,deriv,letter,RingQuot.liftAlgHom_mkAlgHom_apply,freeAct,FreeAlgebra.lift_ι_apply]
  rfl

def polyBasis (n : ℕ) : Module.Basis (Fin n → ℕ) ℂ (Poly n) :=
  (basisMonomials (Fin n) ℂ).reindex Finsupp.equivFunOnFinite

lemma polyFormula (a : Fin n → ℕ) : polyBasis n a = ∏ i, Xp i ^ a i := by
  rw [polyBasis,Module.Basis.reindex_apply,coe_basisMonomials]
  simp only [monomial_eq,map_one,one_mul]
  rw [Finsupp.prod_fintype _ (fun i e => (MvPolynomial.X i : Poly n) ^ e) (fun i => pow_zero _)]
  rfl

lemma rhoPBW (a b : Fin n → ℕ) :
    rho n (pbw (a,b)) = polyBasis n a • ordered pd b := by
  have e : rho n (powerWord coord a) = LinearMap.mul ℂ _ (polyBasis n a) := by
    rw [polyFormula]
    induction a using exp_ind with
    | hz => ext z; simp [powerZero]
    | hs a i ih =>
      rw [powerInc xx,map_mul,rhoX,ih]
      simp only [inc,pow_add, Finset.prod_mul_distrib,pow_ite,pow_one,pow_zero,
        Finset.prod_ite_eq, Finset.mem_univ,↓reduceIte]
      ext z
      simp [mul_left_comm,mul_comm]
  rw [pbw,map_mul,e]
  have f : rho n (powerWord deriv b) = ordered pd b := by
    induction b using exp_ind with
    | hz => rw [powerZero,map_one,ordered_zero]
    | hs b i ih => rw [powerInc dd,map_mul,rhoD,ih,ordered_inc pdComm]
  rw [f]
  rfl


lemma spanBelow {T : Module.End ℂ (Poly n)} :
    T ∈ Submodule.span (Poly n) (Set.range (ordered (pd (n := n)))) ↔
      ∃ m : ℕ, below (m+1) T := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a,rfl⟩ := ht
      exact ⟨_,below_ordered pdComm a _ le_rfl⟩
    | zero => exact ⟨0, (mem_range_evaluate _ _).mp (Submodule.zero_mem _)⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hb
      refine ⟨i+j,below_add ?_ ?_⟩
      · exact (kills _ _).mpr fun t ht => (kills _ _).mp hi t (Ideal.pow_le_pow_right (by omega) ht)
      · exact (kills _ _).mpr fun t ht => (kills _ _).mp hj t (Ideal.pow_le_pow_right (by omega) ht)
    | smul c _ _ ha =>
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,below_mul hi c⟩
  · rintro ⟨m,h⟩
    have sub : Set.range (fun a : Index n m => ordered pd a.val) ⊆ Set.range (ordered (pd (n := n))) := by
      rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩
    exact Submodule.span_mono sub (expansion (d := pd) (m := m) (pdSpec n) h)

lemma basisTransfer {I W M N : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (v : I → W) (hv : ⊤ ≤ Submodule.span ℂ (Set.range v)) (B : Module.Basis I ℂ M)
    (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (g : W →ₗ[ℂ] N)
    (eq : g ∘ v = f ∘ B) :
    (∃ b : Module.Basis I ℂ W, ∀ i, b i = v i) ∧ Function.Injective g ∧
      Set.range g = Set.range f := by
  have li : LinearIndependent ℂ v := LinearIndependent.of_comp g (by
    rw [eq]; exact B.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  let b := Module.Basis.mk li hv
  have eb : ∀ i, b i = v i := Module.Basis.mk_apply _ _
  let e := b.equiv B (Equiv.refl _)
  have he : g = f.comp e.toLinearMap := by
    apply b.ext
    intro a
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.equiv_apply,eb]
    exact congrFun eq a
  rw [he]
  refine ⟨⟨b,eb⟩,hf.comp e.injective,?_⟩
  change Set.range (f ∘ e) = Set.range f
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective,Set.image_univ]


theorem weyl : Specs.GeoVolumeTwo.DOP01.weyl := by
  intro r
  let M := Submodule.span (Poly r) (Set.range (ordered (pd (n := r))))
  let B := (polyBasis r).smulTower (Module.Basis.span (liOrdered pdComm (pdSpec r)))
  let f : M →ₗ[ℂ] Module.End ℂ (Poly r) := M.subtype.restrictScalars ℂ
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have eq : (rho r).toLinearMap ∘ pbw = f ∘ B := by
    funext a
    rw [Function.comp_apply, Function.comp_apply, Module.Basis.smulTower_apply,
      Module.Basis.span_apply]
    exact rhoPBW a.1 a.2
  obtain ⟨hb,inj,ran⟩ := basisTransfer (M := ↥M) (W := Weyl r) (N := Module.End ℂ (Poly r)) pbw (spansW r) B f hf (rho r).toLinearMap eq
  refine ⟨hb,rho r,inj,rhoX,rhoD,fun T => ?_⟩
  rw [← spanBelow]
  change T ∈ Set.range (rho r).toLinearMap ↔ T ∈ M
  rw [ran]
  exact ⟨by rintro ⟨a,rfl⟩; exact a.property, fun h => ⟨⟨T,h⟩,rfl⟩⟩

end WeylProof
 


abbrev R (X : Space) (U : X.left.Opens) := ↥Γ(X.left,U)
variable {W : X.left.Opens}
def rs (h : V ≤ U) : R X U →+* R X V :=
  (X.left.presheaf.map (homOfLE h).op).hom
lemma transRs (k : W ≤ V) (h : V ≤ U) (a : R X U) :
    rs k (rs h a) = rs (k.trans h) a := by
  unfold rs
  change X.left.presheaf.map _ (X.left.presheaf.map _ a) = _
  rw [← CommRingCat.comp_apply, ← X.left.presheaf.map_comp]
  rfl
@[simp] lemma rsId (a : R X U) : rs (le_refl U) a = a := by
  change X.left.presheaf.map (homOfLE (le_refl U)).op a = a
  simp

def scalar (X : Space) (U : X.left.Opens) : ℂ →+* R X U :=
  (rs (X := X) (show U ≤ ⊤ from le_top)).comp (X.hom.appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)

local instance alg (X : Space) (U : X.left.Opens) : Algebra ℂ (R X U) :=
  (scalar X U).toAlgebra

lemma rsC (h : V ≤ U) (c : ℂ) : rs h (constant X U c) = constant X V c :=
  transRs h le_top _

abbrev Aff (X : Space) (U : X.left.Opens) := {V : X.left.Opens // V ≤ U ∧ IsAffineOpen V}

lemma cover (X : Space) (U : X.left.Opens) : U ≤ ⨆ V : Aff X U, V.val := by
  intro x hx
  obtain ⟨V,hv,hxv,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,h,hv⟩,hxv⟩

lemma affEq {a b : R X U} (e : ∀ V (h : V ≤ U), IsAffineOpen V → rs h a = rs h b) :
    a = b :=
  X.left.sheaf.eq_of_locally_eq' (fun V : Aff X U => V.val) U
    (fun V => homOfLE V.property.1) (cover X U) a b (fun V => e _ _ V.property.2)

lemma glue (s : ∀ V, V ≤ U → IsAffineOpen V → R X V)
    (e : ∀ V (h : V ≤ U) hv W (k : W ≤ V) hw, rs k (s V h hv) = s W (k.trans h) hw) :
    ∃ a : R X U, ∀ V (h : V ≤ U) hv, rs h a = s V h hv := by
  have t := X.left.sheaf.existsUnique_gluing' (fun V : Aff X U => V.val) U
    (fun V => homOfLE V.property.1) (cover X U) (fun V => s _ V.property.1 V.property.2)
  have h : TopCat.Presheaf.IsCompatible X.left.presheaf (fun V : Aff X U => V.val)
      (fun V => s _ V.property.1 V.property.2) := by
    intro V W
    apply affEq
    intro Z k hz
    change rs k (rs (inf_le_left (a := V.val) (b := W.val)) (s _ _ _)) =
      rs k (rs inf_le_right (s _ _ _))
    rw [transRs,transRs,e _ _ _ _ _ hz,e _ _ _ _ _ hz]
  obtain ⟨a,ha,_⟩ := t h
  exact ⟨a,fun V k hv => ha ⟨V,k,hv⟩⟩

variable {g : Poly n →+* R X U}
lemma subChart (hg : chart X U n g) (h : V ≤ U) (hv : IsAffineOpen V) :
    chart X V n ((rs h).comp g) := by
  refine ⟨hv,RingHom.Etale.stableUnderComposition g _ hg.2.1 ?_, fun c => ?_⟩
  · have t := Scheme.Hom.etale_appLE (𝟙 X.left) hg.1 hv h
    simpa [Scheme.Hom.appLE,rs] using t
  · rw [RingHom.comp_apply,hg.2.2,rsC]

lemma chartTower (hg : chart X U n g) :
    let := g.toAlgebra
    IsScalarTower ℂ (Poly n) (R X U) ∧ Algebra.Etale (Poly n) (R X U) := by
  let := g.toAlgebra
  exact ⟨IsScalarTower.of_algebraMap_eq (fun c => (hg.2.2 c).symm),
    RingHom.etale_algebraMap.mp hg.2.1⟩


def xs (g : Poly n →+* R X U) (j : Fin n) := g (MvPolynomial.X j)

lemma affPart (hg : chart X U n g) :
    ∃! d : Fin n → Derivation ℂ (R X U) (R X U), partials (xs g) d := by
  let := g.toAlgebra
  obtain ⟨ht,he⟩ := chartTower hg
  exact (derivations (R X U) n).1

def ad (hg : chart X U n g) := (affPart hg).choose

lemma adSpec (hg : chart X U n g) : partials (xs g) (ad hg) :=
  (affPart hg).choose_spec.1

lemma adNat (hg : chart X U n g) (h : V ≤ U) (hv : IsAffineOpen V) (i : Fin n) (a : R X U) :
    rs h (ad hg i a) = ad (subChart hg h hv) i (rs h a) := by
  let := g.toAlgebra
  obtain ⟨ht,he⟩ := chartTower hg
  let := (rs h).toAlgebra
  have : IsScalarTower ℂ (R X U) (R X V) :=
    IsScalarTower.of_algebraMap_eq fun c => (rsC h c).symm
  let d := (Algebra.linearMap (R X U) (R X V)).compDer (ad hg i)
  let e := (ad (subChart hg h hv) i).compAlgebraMap (R X U)
  have l : d.liftKaehlerDifferential = e.liftKaehlerDifferential := by
    apply (dxBasis (R X U) n).ext
    intro j
    rw [dxBasis_apply,Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    change rs h (ad hg i (xs g j)) = ad (subChart hg h hv) i (xs ((rs h).comp g) j)
    rw [adSpec hg i j,adSpec (subChart hg h hv) i j]
    split <;> simp
  have de : d = e := by rw [← d.liftKaehlerDifferential_comp,l,e.liftKaehlerDifferential_comp]
  exact DFunLike.congr_fun de a

def localChart (g : Poly n →+* R X U) : Prop :=
  ∀ V (h : V ≤ U), IsAffineOpen V → chart X V n ((rs h).comp g)

lemma locSub (hg : localChart g) (h : V ≤ U) : localChart ((rs h).comp g) := by
  intro W k hw
  have eq : (rs k).comp ((rs h).comp g) = (rs (k.trans h)).comp g :=
    RingHom.ext fun _ => transRs k h _
  rw [eq]
  exact hg _ _ hw

lemma glueD (hg : localChart g) (i : Fin n) (h : V ≤ U) (a : R X V) :
    ∃ b : R X V, ∀ W (k : W ≤ V) hw,
      rs k b = ad (hg _ (k.trans h) hw) i (rs k a) := by
  apply glue (fun W k hw => ad (hg _ (k.trans h) hw) i (rs k a))
  intro W k hw Z l hz
  rw [adNat _ l hz,transRs]
  have eq : (rs l).comp ((rs (k.trans h)).comp g) = (rs ((l.trans k).trans h)).comp g :=
    RingHom.ext fun _ => transRs l (k.trans h) _
  congr 2


def fieldD (hg : localChart g) (i : Fin n) : Op X U := fun V =>
  { toFun := fun a => (glueD hg i (show V.val ≤ U from V.property) a).choose
    map_zero' := by
      apply affEq
      intro W k hw
      rw [(glueD hg i (show V.val ≤ U from V.property) _).choose_spec W k hw,map_zero,map_zero]
    map_add' := by
      intro a b
      apply affEq
      intro W k hw
      rw [(glueD hg i (show V.val ≤ U from V.property) (a+b)).choose_spec W k hw,map_add (rs k),map_add (ad _ i),map_add (rs k),(glueD hg i (show V.val ≤ U from V.property) a).choose_spec W k hw,(glueD hg i (show V.val ≤ U from V.property) b).choose_spec W k hw] }

lemma fdEq (hg : localChart g) (i : Fin n) (h : V ≤ U) (a : R X V)
    (k : W ≤ V) (hw : IsAffineOpen W) :
    rs k (fieldD hg i ⟨V,h⟩ a) = ad (hg _ (k.trans h) hw) i (rs k a) :=
  (glueD hg i h a).choose_spec W k hw

lemma fdFrame (hg : localChart g) : partialFrame g (fieldD hg) := by
  constructor
  · intro i
    refine ⟨fun V h a => ⟨fun c => ?_,fun W k => ?_⟩,fun V h a b => ?_⟩
    · apply affEq
      intro W k hw
      rw [fdEq hg i h _ k hw,map_mul (rs k),rsC,map_mul (rs k),rsC,fdEq hg i h _ k hw]
      exact map_smul (ad (hg _ (k.trans h) hw) i).toLinearMap c (rs k a)
    · change rs k (fieldD hg i ⟨V,h⟩ a) = fieldD hg i ⟨W,k.trans h⟩ (rs k a)
      apply affEq
      intro Z l hz
      rw [transRs,fdEq hg i h _ _ hz,fdEq hg i _ _ _ hz,transRs]
    · apply affEq
      intro W k hw
      rw [fdEq hg i h _ k hw,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,
        fdEq hg i h _ k hw,fdEq hg i h _ k hw]
      rfl
  · intro i j
    apply affEq
    intro V k hv
    rw [fdEq hg i _ _ k hv]
    change ad (hg _ k hv) i (xs ((rs k).comp g) j) = _
    rw [adSpec _ i j]
    split <;> simp

def topEv (U : X.left.Opens) : Op X U →+* AddMonoid.End (R X U) :=
  { toFun := fun T => T ⟨U,show U ≤ U from le_rfl⟩, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }

lemma natural (p : SheafEnd P) (h : V ≤ U) (a : R X U) :
    rs h (topEv U P a) = topEv V (res h P) (rs h a) := (p U le_rfl a).2 _ h

def topLin (p : SheafEnd P) : Module.End ℂ (R X U) where
  toFun := topEv U P
  map_add' := map_add _
  map_smul' c a := (p U le_rfl a).1 c

def topDer (p : tangent P) : Derivation ℂ (R X U) (R X U) :=
  Derivation.mk' (topLin p.1) (p.2 U le_rfl)

lemma opEq (p : SheafEnd P) (q : SheafEnd Q)
    (eq : ∀ V (h : V ≤ U), IsAffineOpen V → topEv V (res h P) = topEv V (res h Q)) :
    P = Q := by
  funext V
  apply AddMonoidHom.ext
  intro a
  apply affEq
  intro W k hw
  rw [(show rs k (P V a) = _ from (p V.val V.property a).2 W k),
      (show rs k (Q V a) = _ from (q V.val V.property a).2 W k)]
  exact DFunLike.congr_fun (eq W (k.trans V.property) hw) _

lemma topMult (f a : R X U) : topEv U (mult f) a = f*a := by
  change rs (le_refl U) f * a = f*a
  rw [rsId]

lemma topBelow (p : F m P) : below m (topLin p.1) := by
  induction m generalizing P with
  | zero =>
    rw [below]
    ext a
    change topEv U P a = 0
    rw [f0 p,map_zero]; rfl
  | succ m ih =>
    rw [below]
    intro a
    have e : bracket (topLin p.1) a = topLin (fComm p (le_refl U) a).1 := by
      ext z
      change topEv U P (a*z) - a * topEv U P z =
        topEv U P (topEv U (mult a) z) - topEv U (mult a) (topEv U P z)
      rw [topMult,topMult]
    rw [e]
    exact ih (fComm p (le_refl U) a)

variable {D : Fin n → Op X U}
lemma subPartial (hd : partialFrame g D) (h : V ≤ U) :
    partialFrame ((rs h).comp g) (fun i => res h (D i)) := by
  refine ⟨fun i => tanRes h (hd.1 i),fun i j => ?_⟩
  change topEv V (res h (D i)) (rs h (xs g j)) = _
  rw [← natural (hd.1 i).1]
  change rs h (D i ⟨U,show U ≤ U from le_rfl⟩ (g (MvPolynomial.X j))) = _
  rw [hd.2]
  split <;> simp

lemma uniqueD (hg : localChart g) (hd : partialFrame g D) :
    D = fieldD hg := by
  funext i
  apply opEq (hd.1 i).1 ((fdFrame hg).1 i).1
  intro V h hv
  have e := (affPart (hg _ h hv)).unique
    (y₁ := fun j => topDer ((subPartial hd h).1 j))
    (y₂ := fun j => topDer ((subPartial (fdFrame hg) h).1 j))
    (subPartial hd h).2 (subPartial (fdFrame hg) h).2
  exact congrArg (fun d : Derivation ℂ (R X V) (R X V) => d.toLinearMap.toAddMonoidHom) (congrFun e i)



lemma commuteD (hg : localChart g) (hd : partialFrame g D) (i j : Fin n) : Commute (D i) (D j) := by
  have p := fun i => (hd.1 i).1
  apply opEq (seBin (p i) (p j)).2.2 (seBin (p j) (p i)).2.2
  intro V h hv
  let := ((rs h).comp g).toAlgebra
  obtain ⟨ht,he⟩ := chartTower (hg V h hv)
  exact AddMonoidHom.ext ((derivations (R X V) n).2
    (fun l => topDer ((subPartial hd h).1 l)) (subPartial hd h).2 i j)

lemma fSum {I : Type} (s : Finset I) (v : I → Op X U)
    (h : ∀ i ∈ s, F m (v i)) : F m (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fZero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (fBin (h i (by simp)) (ih fun j hj => h j (by simp [hj]))).2

def ev (h : V ≤ U) : Op X U →+* AddMonoid.End (R X V) :=
  { toFun := fun T => T ⟨V,h⟩, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
    map_mul' := fun _ _ => rfl }

lemma sumEval {I : Type} (s : Finset I) (v : I → AddMonoid.End (R X U)) (a : R X U) :
    (∑ i ∈ s, v i) a = ∑ i ∈ s, v i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact congrArg (v i a + ·) ih

lemma frameEval (hd : partialFrame g D) (c : Fin n → R X U) (j : Fin n) :
    topEv U (∑ i, mult (c i) * D i) (xs g j) = c j := by
  rw [map_sum,sumEval]
  have e : ∀ i, topEv U (mult (c i) * D i) (xs g j) = if i = j then c i else 0 := by
    intro i
    change topEv U (mult (c i)) (topEv U (D i) (xs g j)) = _
    rw [topMult,show topEv U (D i) (xs g j) = _ from hd.2 i j]
    split <;> simp
  simp only [e]; simp

lemma derSum {I : Type} (s : Finset I) (v : I → Derivation ℂ (R X U) (R X U)) (a : R X U) :
    (∑ i ∈ s, v i) a = ∑ i ∈ s, v i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact congrArg (v i a + ·) ih

lemma frameThm (hg : localChart g) (hd : partialFrame g D) : frame D := by
  refine ⟨hd.1,commuteD hg hd,fun T ht => ?_⟩
  let c := fun i => topEv U T (xs g i)
  refine ⟨c,?_,fun b hb => ?_⟩
  · have hs : F 2 (∑ i, mult (c i) * D i) :=
      fSum _ _ fun i _ => fProd (m := 0) (n := 1) (fMult _) (fDer (hd.1 i))
    apply opEq ht.1 hs.1
    intro V h hv
    let := ((rs h).comp g).toAlgebra
    obtain ⟨tt,te⟩ := chartTower (hg V h hv)
    let d := fun i => topDer ((subPartial hd h).1 i)
    have e : topDer (tanRes h ht) = ∑ i, rs h (c i) • d i := by
      apply extDer (R X V) n
      intro j
      change topEv V (res h T) (rs h (xs g j)) = (∑ i, rs h (c i) • d i) (xs ((rs h).comp g) j)
      rw [← natural ht.1]
      have ed : partials (xs ((rs h).comp g)) d := (subPartial hd h).2
      simp [Derivation.smul_apply,ed _ j,mul_ite,c]
    apply AddMonoidHom.ext
    intro a
    change topDer (tanRes h ht) a = ev h (∑ i, mult (c i) * D i) a
    rw [e,map_sum,sumEval,derSum]
    exact Finset.sum_congr rfl fun i _ => rfl
  · funext j
    unfold c
    rw [hb,frameEval hd]


open TensorProduct

def probe (g : Poly n →+* R X U) (p : SheafEnd P) (a : Fin n → ℕ) :=
  test (xs g) a (topLin p)

lemma probeLow (g : Poly n →+* R X U) (p : F m P) (a : Fin n → ℕ) (h : m ≤ total a) :
    probe g p.1 a = 0 :=
  (kills _ _).mp (topBelow p) _ (Ideal.pow_le_pow_right h (raw_mem _ _))

lemma probeNat (g : Poly n →+* R X U) (p : SheafEnd P) (h : V ≤ U) (a : Fin n → ℕ) :
    rs h (probe g p a) = probe ((rs h).comp g) (seRes h p) a := by
  suffices aux : ∀ (T : Module.End ℂ (R X U)) (S : Module.End ℂ (R X V)),
      (∀ z, rs h (T z) = S (rs h z)) →
      rs h (test (xs g) a T) = test (xs ((rs h).comp g)) a S from
    aux _ _ (natural p h)
  induction a using exp_ind with
  | hz =>
    intro T S e
    have e0 {A : Type} [CommRing A] [Algebra ℂ A] (x : Fin n → A) (L : Module.End ℂ A) :
        test x 0 L = L 1 := by
      change L.liftBaseChange A (raw x 0) = _
      rw [show raw x 0 = 1 ⊗ₜ[ℂ] (1:A) by simp [raw, Algebra.TensorProduct.one_def],
        LinearMap.liftBaseChange_one_tmul]
    rw [e0,e0,e,map_one]
  | hs a i ih =>
    intro T S e
    have t := ih (bracket T (xs g i)) (bracket S (rs h (xs g i))) (by
      intro z
      simp only [bracket,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.mul_apply',
        map_sub,e,map_mul])
    change rs h (T.liftBaseChange _ (raw _ _)) = S.liftBaseChange _ (raw _ _)
    rw [raw_inc, raw_inc, ← lift_bracket, ← lift_bracket]
    exact t

lemma detect (hg : localChart g) (p : F (m+1) P) (q : F (m+1) Q)
    (e : ∀ a, probe g p.1 a = probe g q.1 a) : P = Q := by
  apply opEq p.1 q.1
  intro V h hv
  let := ((rs h).comp g).toAlgebra
  obtain ⟨ht,he⟩ := chartTower (hg V h hv)
  obtain ⟨L,hl,_⟩ := (duality _ m _).mp (topBelow (fRes h p))
  obtain ⟨M,hm,_⟩ := (duality _ m _).mp (topBelow (fRes h q))
  obtain ⟨b,hb,_⟩ := coordinates (R X V) n m
  have eq : L = M := by
    apply b.ext
    intro a
    rw [hb]
    let x := xs ((rs h).comp g)
    have em : mon m x a.val = Ideal.Quotient.mk (diag (R X V) ^ (m+1)) (raw x a.val) := by
      rw [raw,map_prod]; simp only [mon,map_pow]
    change L (mon m x a.val) = M (mon m x a.val)
    rw [em,eval_lift _ L hl,eval_lift _ M hm]
    have ee := congrArg (rs h) (e a.val)
    rw [probeNat,probeNat] at ee
    exact ee
  apply AddMonoidHom.ext
  intro z
  exact (hl z).symm.trans ((DFunLike.congr_fun eq _).trans (hm z))


lemma fPow (hd : frame D) (a : Fin n → ℕ) : F (total a + 1) (powerWord D a) := by
  induction a using exp_ind with
  | hz =>
    rw [powerZero,show total (0 : Fin n → ℕ) = 0 by simp [total]]
    have e : mult (X := X) (U := U) 1 = 1 := by
      funext V
      apply AddMonoidHom.ext
      intro z
      change rs (show V.val ≤ U from V.property) 1 * z = z
      rw [map_one,one_mul]
    rw [← e]
    exact fMult _
  | hs a j ih =>
    rw [powerInc hd.2.1,show total (inc a j) = 1 + total a by rw [total,inc_sum,Nat.add_comm]; rfl]
    exact fProd (m := 1) (fDer (hd.1 j)) ih

abbrev Coefs (X : Space) (U : X.left.Opens) (n : ℕ) := (Fin n → ℕ) →₀ R X U

lemma fAct (hd : frame D) (c : Coefs X U n) (h : ∀ a ∈ c.support, total a < m) :
    F m (act D c) := by
  unfold act Finsupp.sum
  apply fSum
  intro a ha
  exact fMono (fProd (m := 0) (fMult _) (fPow hd a)) (by rw [zero_add]; exact h _ ha)

def ds (hd : frame D) (i : Fin n) := topDer (hd.1 i)

lemma dsComm (hd : frame D) (i j : Fin n) :
    Commute (ds hd i).toLinearMap (ds hd j).toLinearMap := by
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (congrArg (topEv U) (hd.2.1 i j).eq) z

lemma evPower (hd : frame D) (a : Fin n → ℕ) (z : R X U) :
    topEv U (powerWord D a) z = ordered (ds hd) a z := by
  induction a using exp_ind with
  | hz => rw [powerZero,map_one,ordered_zero]; rfl
  | hs a i ih =>
    rw [powerInc hd.2.1,map_mul,ordered_inc (dsComm hd)]
    change topEv U (D i) (topEv U (powerWord D a) z) = _
    rw [ih]
    rfl

lemma probeAct (hd : frame D) (hp : partialFrame g D) (c : Coefs X U n)
    (p : SheafEnd (act D c)) (a : Fin n → ℕ) :
    probe g p a = c a * (fac a : R X U) := by
  have e : topLin p = ∑ b ∈ c.support, c b • ordered (ds hd) b := by
    ext z
    change topEv U (∑ b ∈ c.support, mult (c b) * powerWord D b) z = _
    rw [map_sum,sumEval,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    change topEv U (mult (c b)) (topEv U (powerWord D b) z) = _
    rw [topMult,evPower hd]
    rfl
  have t : ∀ b, test (xs g) a (ordered (ds hd) b) = if b = a then (fac b : R X U) else 0 :=
    fun b => pair_raw (dsComm hd) (show partials (xs g) (ds hd) from hp.2) b a
  unfold probe
  rw [e,map_sum]
  by_cases h : a ∈ c.support
  · simp only [map_smul,t,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_left h]
  · have h0 := Finsupp.notMem_support_iff.mp h
    simp only [map_smul,t,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_right h,h0,zero_mul]

lemma probeEq (g : Poly n →+* R X U) (p : SheafEnd P) (q : SheafEnd Q) (h : P = Q)
    (a : Fin n → ℕ) : probe g p a = probe g q a := by subst Q; rfl

lemma coeffExist (g : Poly n →+* R X U) (p : F (m+1) P) :
    ∃ c : Coefs X U n, (∀ a ∈ c.support, total a ≤ m) ∧
      ∀ a, probe g p.1 a = c a * (fac a : R X U) := by
  classical
  let f := fun a => probe g p.1 a * ↑(facUnit (R X U) a).unit⁻¹
  have b : ∀ a, f a ≠ 0 → total a ≤ m := by
    intro a h
    by_contra! e
    exact h (by unfold f; rw [probeLow g p a e,zero_mul])
  let s := (Set.finite_range (fun i : Index n m => i.val)).toFinset
  have hs : ∀ a, f a ≠ 0 → a ∈ s := fun a h =>
    by simp only [s,Set.Finite.mem_toFinset]; exact ⟨⟨a,b a h⟩,rfl⟩
  refine ⟨Finsupp.onFinset s f hs, fun a h => b a (Finsupp.mem_support_iff.mp h), fun a => ?_⟩
  rw [Finsupp.onFinset_apply]
  unfold f
  rw [mul_assoc,show ↑(facUnit (R X U) a).unit⁻¹ * (fac a : R X U) = 1 from Units.inv_mul _,mul_one]

lemma normalThm (hg : localChart g) (hp : partialFrame g D) : normal D := by
  have hd := frameThm hg hp
  intro k T
  rw [fNat]
  constructor
  · intro p
    obtain ⟨c,hc,e⟩ := coeffExist g p
    have q := fAct (m := k+1) hd c (fun a ha => Nat.lt_succ_of_le (hc a ha))
    refine ⟨c,⟨hc,detect hg p q (fun a => (e a).trans (probeAct hd hp c q.1 a).symm)⟩,?_⟩
    rintro b ⟨hb,hb'⟩
    have r := fAct (m := k+1) hd b (fun a ha => Nat.lt_succ_of_le (hb a ha))
    ext a
    apply (facUnit (R X U) a).mul_left_inj.mp
    rw [← probeAct hd hp b r.1,← e,probeEq g p.1 r.1 hb']
  · rintro ⟨c,⟨hc,rfl⟩,_⟩
    exact fAct hd c fun a ha => Nat.lt_succ_of_le (hc a ha)


lemma probeSub (g : Poly n →+* R X U) (p : SheafEnd P) (q : SheafEnd Q)
    (r : SheafEnd (P-Q)) (a : Fin n → ℕ) :
    probe g r a = probe g p a - probe g q a := by
  unfold probe
  rw [show topLin r = topLin p - topLin q from rfl,map_sub]

lemma fPrev : orderLE ((m : ℤ)-1) P ↔ F m P := by
  rw [orderLE,sub_add_cancel,Int.toNat_natCast]

lemma powerAdd (hd : frame D) (a b : Fin n → ℕ) :
    powerWord D (a+b) = powerWord D a * powerWord D b := by
  induction a using exp_ind with
  | hz => rw [zero_add,powerZero,one_mul]
  | hs a i ih =>
    have eq : inc a i + b = inc (a+b) i := by
      funext j
      simp only [Pi.add_apply,inc]
      omega
    rw [eq,powerInc hd.2.1,powerInc hd.2.1,ih,mul_assoc]

lemma fMiddle (p : F m P) (q : F (n+1) Q) (f : R X U) :
    F (m+n) (mult f * P * Q) := by
  cases m with
  | zero => rw [f0 p,mul_zero,zero_mul]; exact fZero _
  | succ m =>
    exact fMono (fProd (fProd (m := 0) (fMult f) p) q) (by omega)

lemma rulesThm (hd : frame D) : symbolRules D := by
  constructor
  · intro a b f g
    rw [fPrev,powerAdd hd]
    have e : mult (f*g) = mult f * mult g := by
      funext V
      apply AddMonoidHom.ext
      intro z
      let r := rs (show V.val ≤ U from V.property)
      change r (f*g) * z = r f * (r g * z)
      rw [map_mul,mul_assoc]
    rw [e]
    have l : F (total a) (comm (powerWord D a) (mult g)) :=
      fLie (n := 0) (fPow hd a) (fMult _)
    convert fMiddle l (fPow hd b) f using 1
    simp only [comm,mul_sub,sub_mul,mul_assoc]
  · intro V h a f
    have e : res h (mult f) = mult (rs h f) := by
      funext W
      apply AddMonoidHom.ext
      intro z
      change rs (W.property.trans h) f * z =
        rs (show W.val ≤ V from W.property) (rs h f) * z
      rw [transRs]
    have t : res h (powerWord D a) = powerWord (fun i => res h (D i)) a := by
      let r : Op X U →* Op X V := { toFun := res h, map_one' := rfl, map_mul' := fun _ _ => rfl }
      change r (powerWord D a) = powerWord (fun i => r (D i)) a
      simp only [powerWord,map_list_prod,List.map_ofFn,Function.comp_def,map_pow]
    exact congrArg₂ (· * ·) e t

lemma gradedThm (hg : localChart g) (hp : partialFrame g D) : gradedFrame D := by
  have hd := frameThm hg hp
  refine ⟨hd,rulesThm hd,?_⟩
  intro k T p
  rw [fNat] at p
  obtain ⟨c,hc,e⟩ := coeffExist g p
  let high := c.filter fun a => total a = k
  let low := c.filter fun a => total a ≠ k
  have hh : ∀ a ∈ high.support, total a = k := fun _ ha => (Finset.mem_filter.mp ha).2
  have hl : ∀ a ∈ low.support, total a < k := by
    intro a ha
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ha
    exact lt_of_le_of_ne (hc _ hm) hn
  have q := fAct (m := k+1) hd high (fun a ha => Nat.lt_succ_of_le (hh a ha).le)
  have l := fAct hd low hl
  refine ⟨high,⟨hh,fPrev.mpr ?_⟩,?_⟩
  · have r := (fBin p q).1
    have eq : T - act D high = act D low := by
      apply detect hg r (fMono l (Nat.le_succ k))
      intro a
      rw [probeSub g p.1 q.1 r.1,e,probeAct hd hp high q.1,probeAct hd hp low l.1]
      by_cases ha : total a = k <;> simp [high,low,ha]
    rw [eq]
    exact l
  · rintro b ⟨hb,hr⟩
    rw [fPrev] at hr
    have s := fAct (m := k+1) hd b (fun a ha => Nat.lt_succ_of_le (hb a ha).le)
    ext a
    by_cases ha : total a = k
    · have z := probeLow g hr a ha.ge
      rw [probeSub g p.1 s.1 hr.1,e,probeAct hd hp b s.1,sub_eq_zero] at z
      rw [show high a = c a from Finsupp.filter_apply_pos _ _ ha]
      exact (facUnit (R X U) a).mul_left_inj.mp z.symm
    · have h0 : b a = 0 := Finsupp.notMem_support_iff.mp fun h => ha (hb a h)
      simp [high,ha,h0]

/-- The chart itself need not be affine. The coordinate functions must
give étale maps on its affine subopens. -/
theorem chartSymbols (hf : localChart g) :
    ∃! D, partialFrame g D ∧ ∀ V (h : V ≤ U),
      normal (fun i => res h (D i)) ∧ gradedFrame (fun i => res h (D i)) := by
  refine ⟨fieldD hf,⟨fdFrame hf,fun W k => ?_⟩,fun d h => uniqueD hf h.1⟩
  have hg := locSub hf k
  have hd := subPartial (fdFrame hf) k
  exact ⟨normalThm hg hd,gradedThm hg hd⟩

theorem symbols : Specs.GeoVolumeTwo.DOP01.symbols := by
  intro Y hY
  constructor
  · intro y
    obtain ⟨V,hv,hy,r,f,hf,he⟩ := complexCharts Y hY y
    exact ⟨V,hy,r,f,hv,hf,he⟩
  · intro V r f hf
    apply chartSymbols
    exact hf.elim (fun e _ k hw => subChart e k hw) (fun e => e)

lemma realize (hg : chart X U n g) (T : Module.End ℂ (R X U)) (ht : below (m+1) T) :
    ∃ P : Op X U, F (m+1) P ∧ ∀ a, topEv U P a = T a := by
  have hl : localChart g := fun _ k hw => subChart hg k hw
  have hd := frameThm hl (fdFrame hl)
  let := g.toAlgebra
  obtain ⟨htower,het⟩ := chartTower hg
  have hp : partials (variableAt (R X U) n) (ds hd) := (fdFrame hl).2
  have h := expansion hp ht
  clear ht
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,rfl⟩ := ht
    exact ⟨_, fMono (fPow hd a.val) (Nat.succ_le_succ a.property),evPower hd a.val⟩
  | zero => exact ⟨0,fZero _,fun _ => rfl⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨P,p,e⟩ := h₁
    obtain ⟨Q,q,d⟩ := h₂
    refine ⟨_,(fBin p q).2,fun z => ?_⟩
    exact congrArg₂ (· + ·) (e z) (d z)
  | smul f t _ h =>
    obtain ⟨P,p,e⟩ := h
    refine ⟨mult f * P,fMono (fProd (m := 0) (fMult f) p) (by omega),fun z => ?_⟩
    change topEv U (mult f) (topEv U P z) = _
    rw [topMult,e]
    rfl

theorem affineComparison : Specs.GeoVolumeTwo.DOP01.affineComparison := by
  intro Y V r f hf
  dsimp only
  intro k T
  constructor
  · intro ht
    obtain ⟨A,p,e⟩ := realize hf T ht
    refine ⟨A,⟨fNat.mpr p,e⟩,?_⟩
    rintro B ⟨q,d⟩
    rw [fNat] at q
    have l : topLin q.1 = topLin p.1 := LinearMap.ext fun a => (d a).trans (e a).symm
    apply detect (g := f) (fun _ h hv => subChart hf h hv) q p
    intro a
    unfold probe
    rw [l]
  · rintro ⟨A,⟨p,e⟩,_⟩
    rw [fNat] at p
    have l : topLin p.1 = T := LinearMap.ext e
    exact l ▸ topBelow p

end GeoVolumeTwo.DOP01
