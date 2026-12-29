import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HolomorphicJets
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
open FourVolumes.AN05.GermSeries TopCat.Presheaf
universe u
namespace JointExpansions.AN19.Symbols
open JetSpec AnalyticSpec OperatorSpec SymbolSpec Jets
set_option maxHeartbeats 1200000
section
variable {R : Type u} [Ring R]
lemma scalarAction (P : AddMonoid.End R) (h : P ∈ OperatorSpec.below 1) (a : R) :
    P a = a * P 1 := by
  have e : P * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * P = 0 := h a
  have b := DFunLike.congr_fun (sub_eq_zero.mp e) 1
  change P (a * 1) = a * P 1 at b
  simpa using b

lemma dropAux (comm : ∀ a b : R, a*b = b*a) (k l : ℕ) (P Q : AddMonoid.End R)
    (hp : P ∈ OperatorSpec.below k) (hq : Q ∈ OperatorSpec.below l) :
    P*Q-Q*P ∈ OperatorSpec.below (k+l-2) := by
  match k,l with
  | 0,l =>
    rw [show P = 0 from hp]
    simp
  | k+1,0 =>
    rw [show Q = 0 from hq]
    simp
  | k+1,l+1 =>
    rw [show k+1+(l+1)-2 = k+l by omega]
    by_cases H : k+l = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp H
      change P*Q-Q*P = 0
      apply sub_eq_zero.mpr
      apply AddMonoidHom.ext
      intro a
      change P (Q a) = Q (P a)
      rw [scalarAction P hp, scalarAction Q hq a, scalarAction Q hq (P a),
        scalarAction P hp a, mul_assoc,mul_assoc,comm (Q 1)]
    rw [show k+l = (k+l-1)+1 by omega,OperatorSpec.below]
    intro a
    let M := AddMonoid.End.mulLeft a
    have A := dropAux comm k (l+1) (P*M-M*P) Q (hp a) hq
    have B := dropAux comm (k+1) l P (Q*M-M*Q) hp (hq a)
    rw [show k+(l+1)-2 = k+l-1 by omega] at A
    rw [show k+1+l-2 = k+l-1 by omega] at B
    change (P*Q-Q*P)*M-M*(P*Q-Q*P) ∈ _
    rw [show (P*Q-Q*P)*M-M*(P*Q-Q*P) =
      ((P*M-M*P)*Q-Q*(P*M-M*P)) + (P*(Q*M-M*Q)-(Q*M-M*Q)*P) by simp only [mul_sub, sub_mul, mul_assoc]; abel]
    exact (OperatorSpec.below _).add_mem A B
termination_by k+l
end

theorem orderDrop : SymbolSpec.orderDrop.{u} := by
  intro X A O U p q P Q
  have b : P.val * Q.val - Q.val * P.val ∈ OperatorSpec.filtration O U ((p : ℤ)+q-1) := by
    intro x
    obtain ⟨n,e,he,hx⟩ := A.cover x.val
    have C (a b : St O x.val) : a*b = b*a := by
      apply (E O ⟨e,he⟩ x.val hx).injective
      rw [map_mul,map_mul,mul_comm]
    rw [show ((p : ℤ)+q-1+1).toNat = ((p : ℤ)+1).toNat + ((q : ℤ)+1).toNat - 2 by omega]
    exact dropAux C _ _ _ _ (P.property x) (Q.property x)
  refine ⟨b,fun h => ?_⟩
  rw [filtration_negative O _ (by omega)] at b
  exact b

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n p q : ℕ} (e : coordinateChart A n) {U : Opens X} (h : U ≤ chartDomain e)

include h in
lemma symNormal (P : OperatorSpec.filtration O U p) (a : Coefficients O n p U)
    (ha : Normal O e P.val.val a) : symbol O e p P.val = topValue O a := by
  unfold symbol
  rw [dite_eq_left (show ∃ b : Coefficients O n p U, Normal O e P.val.val b from ⟨a,ha⟩)]
  congr 1
  exact (Jets.normalForm O e U h p P).unique (Jets.normalForm O e U h p P).exists.choose_spec ha

include h in
lemma symRange (p : ℕ) :
    Set.range (fun P : OperatorSpec.filtration O U p => symbol O e p P.val) =
      Set.range (fun a : Coefficients O n p U => topValue O a) := by
  ext f
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨a,ha,-⟩ := Jets.normalForm O e U h p P
    exact ⟨a,(symNormal O e h P a ha).symm⟩
  rintro ⟨a,rfl⟩
  obtain ⟨P,hP,-⟩ := Jets.realization O e U h p a
  exact ⟨P,symNormal O e h P a hP⟩

lemma topZero (a : Coefficients O n p U) (H : topValue O a = 0) (x : U)
    (α : Indices n p) (ha : ∑ j, α.val j = p) : O.eval U (a α) x = 0 := by
  let d : Indices n p → Fin n →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm β.val
  let c := fun β : Indices n p => if ∑ j, β.val j = p then O.eval U (a β) x else 0
  have z : (∑ β, MvPolynomial.monomial (d β) (c β)) = 0 := by
    apply MvPolynomial.funext
    intro ζ
    rw [map_zero,map_sum]
    change _ = (0 : U → Cn n → ℂ) x ζ
    rw [← H,topValue]
    apply Finset.sum_congr rfl
    intro β _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [c,d,multiPow,ite_mul]
  have eq := congrArg (fun f : fiberPolynomial n => f.coeff (d α)) z
  rw [MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero,Finset.sum_eq_single α] at eq
  · simpa [MvPolynomial.coeff_monomial,c,ha] using eq
  · intro β _ ne
    have neq : d β ≠ d α := fun h' => ne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h'))
    simp [MvPolynomial.coeff_monomial,neq]
  · simp

include h in
lemma symKernel (P : OperatorSpec.filtration O U p) :
    symbol O e p P.val = 0 ↔ P.val ∈ OperatorSpec.filtration O U (p-1 : ℤ) := by
  obtain ⟨a,ha,-⟩ := Jets.normalForm O e U h p P
  rw [symNormal O e h P a ha]
  have N := (normal_iff O e h P.val a).mp ha
  have shift : ((p : ℤ)-1+1).toNat = p := by omega
  constructor
  · intro H
    suffices B : ∀ x : U, P.val.val x ∈ OperatorSpec.below p by
      intro x
      rw [shift]
      exact B x
    apply order_of_vanish O e h p _ (operator_regular O P.val)
    intro x b hb
    have F := N x (E O e x.val (h x.property) b)
    rw [RingEquiv.symm_apply_apply] at F
    rw [F]
    apply Finset.sum_eq_zero
    intro α _
    by_cases hc : ∑ j, α.val j = p
    · rw [topZero O a H x α hc,zero_mul]
    have hl : ∑ j, α.val j < p+1 := (Finset.mem_filter.mp α.property).2
    rw [vanish_pow p _ hb _ (by omega),mul_zero,mul_zero]
  intro H
  funext x ζ
  apply Finset.sum_eq_zero
  intro α _
  split
  · rename_i D
    have b := H x
    rw [shift] at b
    have m : monoG α.val ∈ coordIdeal n ^ p := by
      apply mem_pow
      intro β hb
      rw [monoCoeff,ite_eq_right (by rintro rfl; omega)]
    have B := kills O e x.val (h x.property) p _ b _ m
    rw [N,Finset.sum_eq_single α] at B
    · rw [monoCoeff,ite_eq_left rfl,mul_one] at B
      rw [(mul_eq_zero.mp B).resolve_right (factorialNe _),zero_mul]
    · intro β _ ne
      rw [monoCoeff,ite_eq_right (fun eq => ne (Subtype.ext eq)),mul_zero,mul_zero]
    · simp
  · rfl

include h in
lemma test (P : OperatorSpec.filtration O U p) (x : U) (ζ : Cn n) :
    ev O e x.val (h x.property) (P.val.val x
      (((E O e x.val (h x.property)).symm (linearPart ζ)) ^ p)) =
      (p.factorial : ℂ) * symbol O e p P.val x ζ := by
  obtain ⟨a,ha,-⟩ := Jets.normalForm O e U h p P
  have z : germValue 0 (linearPart ζ) = 0 := by
    unfold linearPart
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul,show germValue 0 (coordinateGerm j) = 0 by rfl,mul_zero]
  have m : linearPart ζ ∈ coordIdeal n := by
    suffices B : linearPart ζ ∈ coordIdeal n ^ 1 by simpa using B
    apply mem_pow
    intro β hb
    rw [degreeZero β (by omega),coeff_zero,z]
  rw [← map_pow, (normal_iff O e h P.val a).mp ha, symNormal O e h P a ha,topValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  split
  · rename_i l
    rw [powJet _ ζ z (linearCoeff ζ) p α.val l]
    exact mul_left_comm _ _ _
  rename_i ne
  have b : ∑ j, α.val j < p+1 := (Finset.mem_filter.mp α.property).2
  rw [vanish_pow p _ (Ideal.pow_mem_pow m p) _ (by omega),mul_zero,mul_zero,mul_zero]

lemma facNZ (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k

include h in
lemma symAdd (P Q : OperatorSpec.filtration O U p) :
    symbol O e p (P.val + Q.val) = symbol O e p P.val + symbol O e p Q.val := by
  funext x ζ
  apply mul_left_cancel₀ (facNZ p)
  rw [Pi.add_apply,Pi.add_apply,mul_add,← test O e h P,← test O e h Q]
  change _ * symbol O e p (P+Q).val x ζ = _
  rw [← test O e h (P+Q)]
  exact map_add _ _ _

include h in
lemma symRes (V : Opens X) (i : V ⟶ U) (P : OperatorSpec.filtration O U p) (x : V) :
    symbol O e p (OperatorSpec.restrictOp O i P.val) x = symbol O e p P.val (i x) := by
  let R : OperatorSpec.filtration O V p := ⟨OperatorSpec.restrictOp O i P.val,fun y => P.property (i y)⟩
  funext ζ
  apply mul_left_cancel₀ (facNZ p)
  exact (test O e (i.le.trans h) R x ζ).symm.trans (test O e h P (i x) ζ)

section
variable {R : Type u} [Ring R] (v : R →+* ℂ) (u : R) (z : v u = 0)
def delta (u : R) (P : AddMonoid.End R) := P * AddMonoid.End.mulLeft u - AddMonoid.End.mulLeft u * P

include z in
lemma deltaVal (P : AddMonoid.End R) (a : R) : v (delta u P a) = v (P (u*a)) := by
  change v (P (u*a) - u * P a) = _
  rw [map_sub,map_mul v u,z,zero_mul,sub_zero]

include z in
lemma leibnizTop (p q : ℕ) (P Q : AddMonoid.End R)
    (hp : P ∈ OperatorSpec.below (p+1)) (hq : Q ∈ OperatorSpec.below (q+1)) :
    v (P (Q (u^(p+q)))) = ((p+q).choose q : ℂ) * v (P (u^p)) * v (Q (u^q)) := by
  match p,q with
  | 0,q =>
    rw [zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,scalarAction P hp,map_mul,mul_comm]
  | p+1,0 =>
    have B := leibnizTop p 0 (delta u P) Q (hp u) hq
    rw [deltaVal v u z,deltaVal v u z,← pow_succ'] at B
    simp only [add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero] at B ⊢
    rw [scalarAction Q hq, pow_succ',mul_assoc]
    rw [scalarAction Q hq (u^p)] at B
    simpa only [pow_succ'] using B
  | p+1,q+1 =>
    have B := leibnizTop p (q+1) (delta u P) Q (hp u) hq
    have C := leibnizTop (p+1) q P (delta u Q) hp (hq u)
    rw [deltaVal v u z,deltaVal v u z,← pow_succ'] at B
    rw [deltaVal v u z,← pow_succ',show p+1+q = p+(q+1) by omega] at C
    change v (P (Q (u * u^(p+(q+1))) - u * Q (u^(p+(q+1))))) = _ at C
    rw [map_sub,map_sub,B,← pow_succ'] at C
    rw [show p+1+(q+1) = p+(q+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
      add_mul,add_mul]
    exact sub_eq_iff_eq_add.mp C
termination_by p+q
end

lemma actualOrder (P : OperatorSpec.filtration O U p) (x : U) :
    P.val.val x ∈ OperatorSpec.below (p+1) := by
  have b := P.property x
  rwa [show ((p : ℤ)+1).toNat = p+1 by omega] at b

include h in
lemma symMul (P : OperatorSpec.filtration O U p) (Q : OperatorSpec.filtration O U q) :
    symbol O e (p+q) (P.val * Q.val) = symbol O e p P.val * symbol O e q Q.val := by
  let T : OperatorSpec.filtration O U (↑(p+q : ℕ)) :=
    ⟨P.val * Q.val,by rw [Nat.cast_add]; exact filtration_mul O P.property Q.property⟩
  funext x ζ
  apply mul_left_cancel₀ (facNZ (p+q))
  refine (test O e h T x ζ).symm.trans ?_
  let v := ev O e x.val (h x.property)
  let u := (E O e x.val (h x.property)).symm (linearPart ζ)
  have z : v u = 0 := by
    change germValue 0 ((E O e x.val (h x.property)) ((E O e x.val (h x.property)).symm _)) = _
    rw [RingEquiv.apply_symm_apply,linearPart,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul,show germValue 0 (coordinateGerm j) = 0 by rfl,mul_zero]
  refine (leibnizTop v u z p q _ _ (actualOrder O P x) (actualOrder O Q x)).trans ?_
  dsimp only [v,u,Pi.mul_apply]
  rw [test O e h P,test O e h Q]
  have F : ((p+q).choose q : ℂ) * p.factorial * q.factorial = (p+q).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  rw [← F]
  ring

include h in
lemma coordSym (j : Fin n) : ∃ P : OperatorSpec.filtration O U 1, ∃ a : Coefficients O n 1 U,
    Normal O e P.val.val a ∧ (∀ α, a α = if α.val = Pi.single j 1 then 1 else 0) ∧
    ∀ x ζ, symbol O e 1 P.val x ζ = ζ j := by
  let a : Coefficients O n 1 U := fun α => if α.val = Pi.single j 1 then 1 else 0
  obtain ⟨P,H,-⟩ := Jets.realization O e U h 1 a
  refine ⟨P,a,H,fun _ => rfl,fun x ζ => ?_⟩
  let i : Indices n 1 := ⟨Pi.single j 1, by
    simp [GermSpec.below,Pi.single_apply]
    intro k
    split <;> decide⟩
  rw [show symbol O e 1 P.val = topValue O a from symNormal O e h P a H,topValue,
    Finset.sum_eq_single i]
  · simp [a,i,Pi.single_apply,multiPow]
  · intro β _ ne
    have neq : β.val ≠ Pi.single j 1 := fun eq => ne (Subtype.ext eq)
    simp [a,neq]
  · simp

include h in
lemma scalarSym (s : Scalars O.ring U) : ∃ P : OperatorSpec.filtration O U 0,
    (∀ x : U, P.val.val x = AddMonoid.End.mulLeft
      (germ O.ring.obj U x.val x.property s)) ∧
    ∀ x ζ, symbol O e 0 P.val x ζ = O.eval U s x := by
  let M : OperatorSpec.Fields O U := fun x => AddMonoid.End.mulLeft
    (germ O.ring.obj U x.val x.property s)
  have b (x : U) : M x ∈ OperatorSpec.below 1 := by
    intro a
    change M x * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * M x = 0
    apply sub_eq_zero.mpr
    apply AddMonoidHom.ext
    intro r
    change germ O.ring.obj U x.val x.property s * (a*r) =
      a * (germ O.ring.obj U x.val x.property s * r)
    apply (E O e x.val (h x.property)).injective
    simp only [map_mul,mul_left_comm]
  let P : OperatorSpec.filtration O U (↑(0 : ℕ)) :=
    ⟨⟨M,TopCat.PrelocalPredicate.sheafifyOf (P := OperatorSpec.bounded O)
      ⟨mulActs O s,1,b⟩⟩,b⟩
  refine ⟨P,fun _ => rfl,fun x ζ => ?_⟩
  have t := test O e h P x ζ
  rw [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] at t
  rw [← t]
  change ev O e x.val (h x.property) (germ O.ring.obj U x.val x.property s * 1) = _
  rw [mul_one]
  exact evalG O e s x.val x.property (h x.property)

theorem gradedSymbols : SymbolSpec.gradedSymbols.{u} := by
  refine ⟨Jets.transformation,?_⟩
  intro X A O n e U h
  exact ⟨fun p => ⟨symRange O e h p,symKernel O e h,symAdd O e h,symRes O e h,
    fun _ => symMul O e h⟩,coordSym O e h,scalarSym O e h⟩

section
variable {R : Type u} [Ring R] (v : R →+* ℂ) (u : R)
abbrev Act (R : Type u) [Ring R] := AddMonoid.End R

def iter (u : R) : ℕ → Act R → Act R
  | 0,P => P
  | k+1,P => iter u k (delta u P)

lemma deltaComm (C : ∀ a b : R, a*b=b*a) (b : R) (P : Act R) :
    delta b (delta u P) = delta u (delta b P) := by
  apply AddMonoidHom.ext
  intro r
  change P (u*(b*r)) - u*P (b*r) - b*(P (u*r)-u*P r) =
    P (b*(u*r)) - b*P (u*r) - u*(P (b*r)-b*P r)
  simp only [mul_sub,← mul_assoc,C u b]
  abel

lemma commuteIter (C : ∀ a b : R, a*b=b*a) (b : R) (p : ℕ) (P : Act R) :
    delta b (iter u p P) = iter u p (delta b P) := by
  induction p generalizing P with
  | zero => rfl
  | succ k ih => rw [iter,iter,ih,deltaComm u C]

lemma iterVal (z : v u = 0) (p : ℕ) (P : Act R) (r : R) :
    v (iter u p P r) = v (P (u^p*r)) := by
  induction p generalizing P with
  | zero => rw [iter,pow_zero,one_mul]
  | succ p ih => rw [iter,ih,deltaVal v u z,← mul_assoc,← pow_succ']

lemma iterBound (p k : ℕ) (P : Act R) (hp : P ∈ OperatorSpec.below (p+k)) :
    iter u p P ∈ OperatorSpec.below k := by
  induction p generalizing P with
  | zero => simpa [iter] using hp
  | succ p ih =>
    rw [Nat.succ_add] at hp
    exact ih _ (hp u)

def crossTerm (p : ℕ) (P : Act R) (b : R) :=
  (p : ℂ) * v (delta b (iter u (p-1) P) 1)

lemma crossStep (p : ℕ) (P : Act R) (b : R) :
    ((p : ℂ)+1) * crossTerm v u p (delta u P) b =
      (p : ℂ) * crossTerm v u (p+1) P b := by
  cases p with
  | zero => simp [crossTerm]
  | succ p =>
    simp only [crossTerm,Nat.add_sub_cancel, Nat.cast_succ,iter]
    ring

lemma scalarBracket (C : ∀ a b : R, a*b=b*a) (z : v u = 0) (p : ℕ)
    (P Q : Act R) (hq : Q ∈ OperatorSpec.below 1) :
    v ((P*Q-Q*P) (u^p)) = v (delta (Q 1) (iter u p P) 1) := by
  rw [commuteIter u C,iterVal v u z,mul_one]
  change v (P (Q (u^p)) - Q (P (u^p))) = v (P (Q 1 * u^p) - Q 1 * P (u^p))
  rw [scalarAction Q hq (u^p),scalarAction Q hq (P _),C _ (Q 1),C (P _) (Q 1)]

lemma nextOrder (C : ∀ a b : R, a*b=b*a) (z : v u = 0) (p q : ℕ)
    (P Q : Act R) (hp : P ∈ OperatorSpec.below (p+1)) (hq : Q ∈ OperatorSpec.below (q+1))
    (pos : 0 < p+q) :
    (p.factorial : ℂ) * q.factorial * v ((P*Q-Q*P) (u^(p+q-1))) =
    ((p+q-1).factorial : ℂ) * (crossTerm v u p P (iter u q Q 1) -
      crossTerm v u q Q (iter u p P 1)) := by
  match p,q with
  | 0,0 => omega
  | p+1,0 =>
    rw [add_zero,Nat.add_sub_cancel,scalarBracket v u C z p P Q hq]
    simp only [crossTerm,iter,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ,
      Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.add_sub_cancel]
    ring
  | 0,q+1 =>
    rw [zero_add,Nat.add_sub_cancel,← neg_sub (Q*P),show (-(Q*P-P*Q)) (u^q) =
      -((Q*P-P*Q) (u^q)) from rfl,map_neg,scalarBracket v u C z q Q P hp]
    simp only [crossTerm,iter,Nat.cast_zero,zero_mul,zero_sub,Nat.cast_succ,
      Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.add_sub_cancel]
    ring
  | p+1,q+1 =>
    have L := nextOrder C z p (q+1) (delta u P) Q (hp u) hq (by omega)
    have D := nextOrder C z (p+1) q P (delta u Q) hp (hq u) (by omega)
    rw [show p+(q+1)-1=p+q by omega] at L
    rw [show p+1+q-1=p+q by omega] at D
    have B : v ((P*Q-Q*P) (u^(p+q+1))) =
        v ((delta u P*Q-Q*delta u P) (u^(p+q))) +
        v ((P*delta u Q-delta u Q*P) (u^(p+q))) := by
      rw [pow_succ',← deltaVal v u z]
      have eq : delta u (P*Q-Q*P) = (delta u P*Q-Q*delta u P)+(P*delta u Q-delta u Q*P) := by
        simp only [delta,mul_sub,sub_mul,mul_assoc]
        abel
      rw [eq,← map_add]
      rfl
    rw [show p+1+(q+1)-1=p+q+1 by omega,B]
    have S := crossStep v u p P (iter u (q+1) Q 1)
    have T := crossStep v u q Q (iter u (p+1) P 1)
    simp only [iter,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add] at L D S T ⊢
    linear_combination ((p : ℂ)+1) * L + ((q : ℂ)+1) * D +
      ((p+q).factorial : ℂ) * S - ((p+q).factorial : ℂ) * T
termination_by p+q
end

lemma linVal (ζ : Cn n) :
    (linearPart ζ).val = (fun z => cotangentPairing ζ z : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := by
  let R := Filter.Germ.coeRingHom (R := ℂ) (𝓝 (0 : Cn n))
  have H : (fun z => cotangentPairing ζ z) = ∑ j, (fun z : Cn n => ζ j * z j) := by
    funext z
    simp [Finset.sum_apply,cotangentPairing]
  rw [H]
  change (germRing _).subtype (∑ j, K n (ζ j) * coordinateGerm j) = R _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

lemma linZero (ζ : Cn n) : germValue 0 (linearPart ζ) = 0 := by
  unfold linearPart
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul,show germValue 0 (coordinateGerm j) = 0 by rfl,mul_zero]

lemma linUpdate (ζ : Cn n) (j : Fin n) (w : ℂ) :
    linearPart (Function.update ζ j w) = linearPart ζ + K n (w-ζ j) * coordinateGerm j := by
  have B (i : Fin n) : K n (Function.update ζ j w i) * coordinateGerm i =
      K n (ζ i) * coordinateGerm i + if i = j then K n (w-ζ j) * coordinateGerm j else 0 := by
    by_cases h : i = j
    · subst i
      simp only [Function.update_self,ite_true,← add_mul]
      congr 1
      apply Subtype.ext
      change (fun _ : Cn n => w : Filter.Germ (𝓝 (0 : Cn n)) ℂ) =
        (fun _ : Cn n => ζ j + (w-ζ j) : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      simp
    · simp [h]
  simp only [linearPart,B,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma powerDerivative (L : Rn n →+ ℂ) (lin : ∀ c a, L (K n c * a) = c * L a)
    (u b : Rn n) (c : ℂ) (p : ℕ) (a : Rn n) :
    HasDerivAt (fun w => L ((u + K n (w-c) * b)^p * a))
      ((p : ℂ) * L (u^(p-1) * (b*a))) c := by
  induction p generalizing a with
  | zero => simpa using (hasDerivAt_const c (L a))
  | succ p ih =>
    have B := (ih (u*a)).add (((hasDerivAt_id' c).sub_const c).mul (ih (b*a)))
    have Z : K n 0 = 0 := rfl
    have F (w : ℂ) : L ((u + K n (w-c)*b)^(p+1)*a) =
        L ((u + K n (w-c)*b)^p*(u*a)) + (w-c)*L ((u + K n (w-c)*b)^p*(b*a)) := by
      rw [← lin,← map_add]; congr 1; ring
    simp only [F]
    convert B using 1
    simp only [Z,zero_mul,add_zero,sub_self,one_mul,Nat.cast_succ,Nat.add_sub_cancel]
    cases p <;> simp only [Nat.cast_zero,zero_mul,Nat.succ_sub_one,pow_succ] <;> ring_nf

variable (x : U)
def functional (P : OperatorSpec.operators O U) (hx : U ≤ chartDomain e) : Rn n →+ ℂ :=
  ((ev O e x.val (hx x.property)).toAddMonoidHom.comp (P.val x)).comp
    (E O e x.val (hx x.property)).symm.toAddMonoidHom

lemma fLinear (P : OperatorSpec.operators O U) (c : ℂ) (a : Rn n) :
    functional O e x P h (K n c * a) = c * functional O e x P h a :=
  evalScale O e (h x.property) _ ((operator_regular O P).1 x) c a

lemma fTest (P : OperatorSpec.filtration O U p) (ζ : Cn n) :
    functional O e x P.val h (linearPart ζ ^ p) =
      (p.factorial : ℂ) * symbol O e p P.val x ζ := by
  change ev O e x.val (h x.property) (P.val.val x ((E O e x.val (h x.property)).symm (linearPart ζ ^ p))) = _
  rw [map_pow,test O e h P]

include h in
lemma fiberDeriv (P : OperatorSpec.filtration O U p) (ζ : Cn n) (j : Fin n) :
    (p.factorial : ℂ) * coordinateDeriv j (symbol O e p P.val x) ζ =
    (p : ℂ) * functional O e x P.val h (linearPart ζ ^ (p-1) * coordinateGerm j) := by
  let L := functional O e x P.val h
  have D := powerDerivative L (fLinear O e h x P.val) (linearPart ζ)
    (coordinateGerm j) (ζ j) p 1
  simp only [mul_one,← linUpdate,L,fTest] at D
  unfold coordinateDeriv
  rw [← D.deriv, deriv_const_mul_field]

lemma noConstant (c : ℂ) (j : Fin n) : coeff n (K n c) (step j) = 0 := by
  have B := scale (monoG (0 : MultiIndex n)) c (step j)
  rw [monoCoeff,ite_eq_right (show step j ≠ 0 by
    intro eq
    have a := congrFun eq j
    simp [step] at a),mul_zero,show monoG (0 : MultiIndex n) = 1 by simp [monoG],mul_one] at B
  exact B

lemma remainder (b : Rn n) :
    b - K n (germValue 0 b) - linearPart (fun j => coeff n b (step j)) ∈ coordIdeal n ^ 2 := by
  apply mem_pow
  intro β hb
  rw [map_sub,Pi.sub_apply,sub_eq_zero]
  rcases low β hb with rfl | ⟨j,rfl⟩
  · rw [coeff_zero,coeff_zero,linZero,map_sub]
    exact sub_self _
  rw [map_sub,Pi.sub_apply,noConstant,sub_zero,linearCoeff]

lemma expandFirst (P : OperatorSpec.filtration O U (↑(p+1 : ℕ))) (ζ : Cn n) (b : Rn n) :
    functional O e x P.val h (linearPart ζ ^ p * b) -
      germValue 0 b * functional O e x P.val h (linearPart ζ ^ p) =
    ∑ j, functional O e x P.val h (linearPart ζ ^ p * coordinateGerm j) *
      coeff n b (step j) := by
  have m : linearPart ζ ∈ coordIdeal n := by
    suffices B : linearPart ζ ∈ coordIdeal n ^ 1 by simpa using B
    apply mem_pow
    intro β hb
    rw [degreeZero β (by omega),coeff_zero,linZero]
  have eq : functional O e x P.val h (linearPart ζ ^ p *
      (b - K n (germValue 0 b) - linearPart (fun j => coeff n b (step j)))) = 0 :=
    kills O e x.val (h x.property) (p+2) _ (actualOrder O P x) _
      (by rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow m p) (remainder b))
  rw [mul_sub,mul_sub,map_sub,map_sub,sub_eq_zero,mul_comm _ (K _ _),fLinear] at eq
  rw [eq]
  rw [show linearPart (fun j => coeff n b (step j)) = ∑ j, K n (coeff n b (step j)) * coordinateGerm j from rfl]
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm,fLinear,mul_comm]

def center (ζ : Cn n) (hx : U ≤ chartDomain e) : St O x.val :=
  (E O e x.val (hx x.property)).symm (linearPart ζ)

lemma centerZero (ζ : Cn n) : ev O e x.val (h x.property) (center O e x ζ h) = 0 := by
  change germValue 0 ((E O e x.val (h x.property)) ((E O e x.val (h x.property)).symm _)) = _
  rw [RingEquiv.apply_symm_apply,linZero]

include h in
lemma commSt (a b : St O x.val) : a*b=b*a := by
  apply (E O e x.val (h x.property)).injective
  rw [map_mul,map_mul,mul_comm]

include h in
lemma iterSection (ζ : Cn n) (p : ℕ) (P : OperatorSpec.operators O U) :
    ∃ T : OperatorSpec.operators O U, ∀ y : U,
      T.val y = iter (center O e y ζ h) p (P.val y) := by
  induction p generalizing P with
  | zero => exact ⟨P,fun _ => rfl⟩
  | succ p ih =>
    have F : (fun y : U => pairMap ζ (e.val y.val)) ∈ holo O U := by
      apply holoLocal O e h
      intro y
      exact ⟨pairMap ζ,Set.univ,isOpen_univ,trivial,(holomorphicIff isOpen_univ).mpr
        (pairMap ζ).differentiable.differentiableOn,Eventually.of_forall fun _ _ => rfl⟩
    obtain ⟨s,hs⟩ := F
    obtain ⟨M,hM,-⟩ := scalarSym O e h s
    obtain ⟨T,hT⟩ := ih (P*M.val-M.val*P)
    refine ⟨T,fun y => ?_⟩
    rw [hT,iter]
    congr 1
    change P.val y * M.val.val y - M.val.val y * P.val y = _
    rw [hM]
    let c := pairMap ζ (e.val y.val)
    have eq : germ O.ring.obj U y.val y.property s =
        center O e y ζ h + OperatorSpec.germScalar O y.val c := by
      apply (E O e y.val (h y.property)).injective
      rw [map_add,center,RingEquiv.apply_symm_apply,Econstant O e y.val (h y.property) c]
      apply Subtype.ext
      have D := (chartGerms O e y.val (h y.property)).2.2.choose_spec U y.property s
        (pairMap ζ) (Eventually.of_forall fun z hz => congrFun hs ⟨z,hz⟩)
      refine D.trans ?_
      change _ = (linearPart ζ).val + (K n c).val
      rw [linVal]
      change _ = (fun z : Cn n => cotangentPairing ζ z + c : Filter.Germ (𝓝 (0 : Cn n)) ℂ)
      simp only [map_add,pairApply,c]
    rw [eq]
    apply AddMonoidHom.ext
    intro a
    let b := center O e y ζ h
    let d := OperatorSpec.germScalar O y.val c
    change P.val y ((b+d)*a) - (b+d)*P.val y a = P.val y (b*a) - b*P.val y a
    rw [add_mul,add_mul,map_add,(operator_regular O P).1 y c a,add_sub_add_right_eq_sub]

include h in
lemma baseDeriv (Q : OperatorSpec.filtration O U q) (ζ : Cn n) (j : Fin n) :
    (q.factorial : ℂ) * baseDiff e (symbol O e q Q.val) x ζ j =
    coeff n (E O e x.val (h x.property)
      (iter (center O e x ζ h) q (Q.val.val x) 1)) (step j) := by
  classical
  obtain ⟨T,hT⟩ := iterSection O e h ζ q Q.val
  obtain ⟨s,hs⟩ := (operator_regular O T).2 (𝟙 U) 1
  have S (y : U) : iter (center O e y ζ h) q (Q.val.val y) 1 =
      germ O.ring.obj U y.val y.property s := by
    have B := hs y
    rw [map_one (germ O.ring.obj U y.val y.property).hom] at B
    rw [← hT]
    exact B
  let f := fun z => if hz : e.val.symm z ∈ U then
    symbol O e q Q.val ⟨e.val.symm z,hz⟩ ζ else 0
  have G : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U,
      O.eval U s ⟨y,hy⟩ = (q.factorial : ℂ) * f (e.val y) := by
    apply Eventually.of_forall
    intro y hy
    let t : U := ⟨y,hy⟩
    rw [← evalG O e s y hy (h hy),← S t,iterVal _ _ (centerZero O e h t ζ),mul_one]
    refine (test O e h Q t ζ).trans ?_
    simp [f,e.val.left_inv (show y ∈ e.val.source from h hy),hy,t]
  have D := mixed O e s x.val x.property (h x.property) (fun z => (q.factorial : ℂ) * f z)
    G (step j)
  have fac : multiFactorial (step j) = 1 := by simp [multiFactorial,step]; intro i; split <;> decide
  rw [fac,Nat.cast_one,one_mul,oneStep,coordinateDeriv,deriv_const_mul_field] at D
  rw [S]
  exact D

lemma crossValue (P : OperatorSpec.filtration O U p) (ζ : Cn n) (b : St O x.val) :
    crossTerm (ev O e x.val (h x.property)) (center O e x ζ h) p (P.val.val x) b =
      ∑ j, ((p.factorial : ℂ) * coordinateDeriv j (symbol O e p P.val x) ζ) *
        coeff n (E O e x.val (h x.property) b) (step j) := by
  simp_rw [fiberDeriv O e h x P ζ]
  cases p with
  | zero => simp [crossTerm]
  | succ p =>
    let v := ev O e x.val (h x.property)
    let u := center O e x ζ h
    let T := iter u p (P.val.val x)
    let D := E O e x.val (h x.property)
    simp only [crossTerm,Nat.add_sub_cancel,mul_assoc,← Finset.mul_sum]
    apply congrArg (_ * ·)
    change v (T (b*1) - b * T 1) = _
    rw [mul_one,map_sub,map_mul v b]
    unfold T
    rw [iterVal v u (centerZero O e h x ζ),iterVal v u (centerZero O e h x ζ),mul_one]
    refine Eq.trans ?_ (expandFirst O e h x P ζ (D b))
    change _ = v (P.val.val x (D.symm (linearPart ζ ^ p * D b))) -
      v b * v (P.val.val x (D.symm (linearPart ζ ^ p)))
    rw [map_mul D.symm,map_pow D.symm,RingEquiv.symm_apply_apply]
    rfl

lemma poissonScaled (P : OperatorSpec.filtration O U p) (Q : OperatorSpec.filtration O U q)
    (ζ : Cn n) :
    (p.factorial : ℂ) * q.factorial *
      poisson e (symbol O e p P.val) (symbol O e q Q.val) x ζ =
    crossTerm (ev O e x.val (h x.property)) (center O e x ζ h) p (P.val.val x)
      (iter (center O e x ζ h) q (Q.val.val x) 1) -
    crossTerm (ev O e x.val (h x.property)) (center O e x ζ h) q (Q.val.val x)
      (iter (center O e x ζ h) p (P.val.val x) 1) := by
  rw [crossValue O e h x P,crossValue O e h x Q,poisson,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← baseDeriv O e h x Q,← baseDeriv O e h x P]
  ring

theorem bracket : SymbolSpec.bracket.{u} := by
  intro X A O n e U h p q P Q
  funext x ζ
  let v := ev O e x.val (h x.property)
  let u := center O e x ζ h
  have B := orderDrop O U p q P Q
  apply mul_left_cancel₀ (mul_ne_zero (facNZ p) (facNZ q))
  rw [poissonScaled O e h x P Q]
  by_cases H : p+q = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp H
    rw [B.2 rfl]
    have Z := (symKernel O e h (p := 0) 0).mpr ((OperatorSpec.filtration O U _).zero_mem)
    change symbol O e 0 0 = 0 at Z
    simp [Z,crossTerm]
  let T : OperatorSpec.filtration O U (↑(p+q-1 : ℕ)) :=
    ⟨P.val*Q.val-Q.val*P.val,by rw [show (↑(p+q-1 : ℕ) : ℤ) = (p : ℤ)+q-1 by omega]; exact B.1⟩
  have D := nextOrder v u (commSt O e h x) (centerZero O e h x ζ) p q
    (P.val.val x) (Q.val.val x) (actualOrder O P x) (actualOrder O Q x) (by omega)
  apply mul_left_cancel₀ (facNZ (p+q-1))
  rw [← D,mul_left_comm]
  exact congrArg (((p.factorial : ℂ) * q.factorial) * ·) (test O e h T x ζ).symm

/-- Compatibility on double charts for the symbol map itself. -/
lemma changeSymbol {m : ℕ} (d : coordinateChart A m)
    (H : U ≤ chartDomain e ⊓ chartDomain d) (P : OperatorSpec.filtration O U p)
    (ζ : Cn m) :
    symbol O e p P.val x (cotangentChange e d ⟨x.val,H x.property⟩ ζ) =
      symbol O d p P.val x ζ := by
  have he := H.trans inf_le_left
  have hd := H.trans inf_le_right
  obtain ⟨a,ha,-⟩ := Jets.normalForm O e U he p P
  obtain ⟨b,hb,-⟩ := Jets.normalForm O d U hd p P
  rw [symNormal O e he P a ha,symNormal O d hd P b hb]
  exact Jets.transformation O e d U H p P a b ha hb x ζ

/- The symbol identifies precisely the equal homogeneous classes in the
Rees quotient used by the associated graded presheaf. -/
include h in
lemma classEq (P Q : OperatorSpec.filtration O U p) :
    OperatorSpec.principalClass O p P = OperatorSpec.principalClass O p Q ↔
      symbol O e p P.val = symbol O e p Q.val := by
  have B : symbol O e p (P-Q).val + symbol O e p Q.val = symbol O e p P.val := by
    rw [← symAdd O e h (P-Q) Q]
    exact congrArg (fun R : OperatorSpec.filtration O U p => symbol O e p R.val)
      (sub_add_cancel P Q)
  rw [← B,add_eq_right,symKernel O e h (P-Q)]
  unfold OperatorSpec.principalClass
  rw [dite_eq_right (by omega),dite_eq_right (by omega),Ideal.Quotient.eq]
  change (∀ k : ℕ, (Polynomial.monomial (p : ℤ).toNat P.val -
    Polynomial.monomial (p : ℤ).toNat Q.val).coeff k ∈ OperatorSpec.filtration O U (k + (-1 : ℤ))) ↔
      P.val - Q.val ∈ OperatorSpec.filtration O U ((p : ℤ)-1)
  simp only [Int.toNat_natCast,Polynomial.coeff_sub,Polynomial.coeff_monomial]
  constructor
  · intro g
    simpa only [ite_true,sub_eq_add_neg] using g p
  intro g k
  by_cases H : p = k
  · subst k
    simpa only [ite_true,sub_eq_add_neg] using g
  · rw [ite_eq_right H,ite_eq_right H,sub_zero]
    exact (OperatorSpec.filtration _ _ _).zero_mem

end JointExpansions.AN19.Symbols
