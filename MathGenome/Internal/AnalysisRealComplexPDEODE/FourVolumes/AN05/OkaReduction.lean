import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.OkaReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NewtonCluster
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION

noncomputable section
open Polynomial Filter Topology
namespace FourVolumes.AN05
namespace Oka
variable {n r d : ℕ}
open scoped Classical

private def Rep (p : (Rn n)[X]) (f : Cn n → ℂ[X]) : Prop :=
  ∀ j, (p.coeff j).val = Germ.coeRingHom (𝓝 (0 : Cn n)) (fun x => (f x).coeff j)

private lemma Rep.mul {p q : (Rn n)[X]} {f g : Cn n → ℂ[X]}
    (hp : Rep p f) (hq : Rep q g) : Rep (p*q) (fun x => f x * g x) := by
  intro j
  change (germRing (0 : Cn n)).subtype _ = _
  rw [coeff_mul, map_sum]
  simp_rw [map_mul, Subring.subtype_apply, hp _, hq _, ← map_mul, ← map_sum]
  congr 1
  ext x
  simp [Finset.sum_apply, coeff_mul]

private lemma Rep.prod {ι : Type} (s : Finset ι) (p : ι → (Rn n)[X])
    (f : ι → Cn n → ℂ[X]) (h : ∀ i ∈ s, Rep (p i) (f i)) :
    Rep (∏ i ∈ s, p i) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro j
    by_cases hj : j = 0 <;> simp [coeff_one,hj] <;> rfl
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun k hk => h k (by simp [hk]))

private lemma Rep.atZero {p : (Rn n)[X]} {f : Cn n → ℂ[X]} (h : Rep p f) :
    p.map (germValue 0) = f 0 := by
  ext j
  rw [coeff_map]
  exact congrArg Germ.value (h j)

private def trunc {A : Type} [CommRing A] (d : ℕ) (c : ℕ → A) : A[X] :=
  ∑ j ∈ Finset.range (d+1), C (c j) * X ^ j

private lemma trunc_coeff {A : Type} [CommRing A] (c : ℕ → A) (j : ℕ) :
    (trunc d c).coeff j = if j < d+1 then c j else 0 := by
  simp [trunc, finsetSum_coeff]

private lemma liftFamily {U : Set (Cn n)} (o : IsOpen U) (z : 0 ∈ U)
    (f : Cn n → ℂ[X]) (hf : ∀ j, HolomorphicOn (fun x => (f x).coeff j) U)
    (hm : ∀ x ∈ U, (f x).Monic ∧ (f x).natDegree = d) :
    ∃ p : (Rn n)[X], Rep p f ∧ p.Monic ∧ p.natDegree = d := by
  let c : ℕ → Rn n := fun j => ⟨_, fun x => (f x).coeff j, ⟨U,o,z,hf j⟩,rfl⟩
  have h : Rep (trunc d c) f := by
    intro j
    rw [trunc_coeff]
    split
    · rfl
    · rename_i hj
      symm
      apply Germ.coe_eq.mpr
      filter_upwards [o.mem_nhds z] with x hx
      exact coeff_eq_zero_of_natDegree_lt (by rw [(hm x hx).2]; omega)
  have e : (trunc d c).coeff d = 1 := by
    rw [trunc_coeff, ite_eq_left (by omega)]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [o.mem_nhds z] with x hx
    exact (hm x hx).2 ▸ (hm x hx).1.coeff_natDegree
  have m := monic_of_natDegree_le_of_coeff_eq_one d
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [trunc_coeff, ite_eq_right (by omega)]) e
  exact ⟨_,h,m,(m.natDegree_map (germValue 0)).symm.trans (by rw [h.atZero, (hm 0 z).2])⟩

private lemma family {p : (Rn n)[X]} (hp : p.Monic) :
    ∃ (U : Set (Cn n)) (f : Cn n → ℂ[X]), IsOpen U ∧ 0 ∈ U ∧ Rep p f ∧
    (∀ x ∈ U, (f x).Monic ∧ (f x).natDegree = p.natDegree) ∧
    ∀ j, HolomorphicOn (fun x => (f x).coeff j) U := by
  choose c hc he using fun j => (p.coeff j).property
  choose V o z h using hc
  let f (x : Cn n) := trunc p.natDegree (fun j => c j x)
  have e : ∀ᶠ x in 𝓝 (0 : Cn n), c p.natDegree x = 1 :=
    Germ.coe_eq.mp (show (c p.natDegree : Germ (𝓝 (0 : Cn n)) ℂ) = (fun _ : Cn n => (1 : ℂ))
      by rw [he, hp.coeff_natDegree]; rfl)
  have ev : ∀ᶠ x in 𝓝 (0 : Cn n), ∀ j ∈ Finset.range (p.natDegree+1), x ∈ V j :=
    (eventually_all_finset _).mpr fun j _ => (o j).mem_nhds (z j)
  obtain ⟨U,sub,op,hz⟩ := _root_.mem_nhds_iff.mp (e.and ev)
  refine ⟨U,f,op,hz,?_,?_,?_⟩
  · intro j
    simp only [f,trunc_coeff]
    by_cases hj : j < p.natDegree+1
    · simp only [hj, ↓reduceIte]; exact (he j).symm
    · simp only [hj, ↓reduceIte, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]
      rfl
  · intro x hx
    have k : (f x).coeff p.natDegree = 1 := by simp [f,trunc_coeff,(sub hx).1]
    have l : (f x).natDegree ≤ p.natDegree := natDegree_le_iff_coeff_eq_zero.mpr
      fun j hj => by rw [show f x = _ from rfl,trunc_coeff,ite_eq_right (by omega)]
    exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ l k,
      le_antisymm l (le_natDegree_of_ne_zero (by rw [k]; exact one_ne_zero))⟩
  · intro j
    apply (holomorphicIff op).2
    simp only [f,trunc_coeff]
    by_cases hj : j < p.natDegree+1
    · simp only [hj, ↓reduceIte]
      exact (powerDifferentiable (h j)).mono fun x hx =>
        (sub hx).2 j (Finset.mem_range.mpr hj)
    · simp only [hj, ↓reduceIte]
      exact differentiableOn_const _

private lemma value (p : (Rn n)[X]) :
    germValue 0 (evalLast n p) = (p.map (germValue 0)).eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k,Polynomial.map_add,eval_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    simp only [evalLast,coe_eval₂RingHom,eval₂_C,eval₂_X,Polynomial.map_mul,
      Polynomial.map_pow,map_X,map_C,eval_mul,eval_pow,eval_X,eval_C]
    rcases c with ⟨_,f,_,rfl⟩
    rfl

private lemma factor {H : (Rn n)[X]} (hm : H.Monic) (hu : ¬IsUnit (evalLast n H)) :
    ∃ P Q : (Rn n)[X], H = P * Q ∧ Distinguished P P.natDegree ∧
      1 ≤ P.natDegree ∧ Q.Monic ∧ IsUnit (evalLast n Q) := by
  obtain ⟨U,f,o,z,hf,m,c⟩ := family hm
  obtain ⟨V,v,b,_,_,_,_,A,hA,eq⟩ := NewtonCluster.clusterFactors 0 f z o
    (fun x hx => ⟨(m x hx).1,(m x hx).2.trans (m 0 z).2.symm⟩) c
  let S := (f 0).roots.toFinset
  have hz : (0 : ℂ) ∈ S := by
    rw [germUnit,value,hf.atZero,not_ne_iff] at hu
    exact Multiset.mem_toFinset.mpr ((mem_roots (m 0 z).1.ne_zero).mpr hu)
  choose! p hp using fun a (ha : a ∈ S) =>
    liftFamily v b (A a) (hA a ha).1 (d := (f 0).rootMultiplicity a)
      (fun x hx => ⟨((hA a ha).2.2 x hx).1, ((hA a ha).2.2 x hx).2.1⟩)
  have spec (a) (ha : a ∈ S) : (p a).map (germValue 0) =
      (X - C a) ^ (f 0).rootMultiplicity a :=
    (hp a ha).1.atZero.trans (hA a ha).2.1
  refine ⟨p 0, ∏ a ∈ S.erase 0, p a, ?_, ⟨(hp 0 hz).2.1,rfl,?_⟩, ?_,
    monic_prod_of_monic _ _ (fun a ha => (hp a (Finset.mem_of_mem_erase ha)).2.1), ?_⟩
  · rw [Finset.mul_prod_erase S p hz]
    have K := Rep.prod S p A (fun a ha => (hp a ha).1)
    ext j
    rw [hf j,K j]
    apply Germ.coe_eq.mpr
    filter_upwards [v.mem_nhds b] with x hx
    exact congrArg (fun q : ℂ[X] => q.coeff j) (eq x hx)
  · intro j hj
    rw [(hp 0 hz).2.2] at hj
    rw [← coeff_map,spec 0 hz,map_zero,sub_zero,coeff_X_pow,ite_eq_right hj.ne]
  · rw [(hp 0 hz).2.2]
    exact (rootMultiplicity_pos (m 0 z).1.ne_zero).mpr ((mem_roots (m 0 z).1.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  · rw [germUnit,value,Polynomial.map_prod,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    rw [spec a (Finset.mem_of_mem_erase ha),eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm)

private lemma polynomialQuotient {P : (Rn n)[X]} (hp : Distinguished P d)
    (hd : 1 ≤ d) (S : (Rn n)[X]) (y : Rn (n+1))
    (e : evalLast n S = evalLast n P * y) :
    ∃ D : (Rn n)[X], S = P * D ∧ evalLast n D = y := by
  obtain ⟨_,_,uniq⟩ := weierstrassDivision P (evalLast n S) hd hp
  have a := uniq (y,0) ⟨by simp, by simp [e]⟩
  have b := uniq (evalLast n (S /ₘ P),S %ₘ P)
    ⟨by simpa only [degree_eq_natDegree hp.1.ne_zero,hp.2.1] using
          degree_modByMonic_lt S hp.1,
      by
        dsimp
        rw [← map_mul,add_comm ((evalLast n) _),← map_add,modByMonic_add_div]⟩
  have k := b.trans a.symm
  refine ⟨S /ₘ P, ?_, congrArg Prod.fst k⟩
  have z : S %ₘ P = 0 := congrArg Prod.snd k
  simpa only [z,zero_add] using (modByMonic_add_div S P).symm

private def Reduced (F : Fin r → (Rn n)[X]) (H : (Rn n)[X])
    (g : Fin r → Rn (n+1)) (h : Rn (n+1)) : Prop :=
  ∃ (c : Fin r → Rn (n+1)) (u : Rn (n+1))
    (B : Fin r → (Rn n)[X]) (D : (Rn n)[X]),
    IsUnit u ∧ (∀ i, (B i).degree < (H.natDegree : WithBot ℕ)) ∧
    D.degree < (H.natDegree : WithBot ℕ) ∧
    (∑ i, F i * B i) + H * D = 0 ∧
    (∀ i, g i = evalLast n H * c i + u * evalLast n (B i)) ∧
    h = -(∑ i, evalLast n (F i) * c i) + u * evalLast n D

private lemma centered (F : Fin r → (Rn n)[X]) (H : (Rn n)[X])
    (hm : H.Monic) (hf : ∀ i, (F i).Monic ∧ (F i).natDegree ≤ H.natDegree)
    (g : Fin r → Rn (n+1)) (h : Rn (n+1))
    (rel : (∑ i, evalLast n (F i) * g i) + evalLast n H * h = 0) :
    Reduced F H g h := by
  by_cases hu : IsUnit (evalLast n H)
  · obtain ⟨u,eu⟩ := hu.exists_right_inv
    refine ⟨fun i => g i * u,1,fun _ => 0,0,isUnit_one,by simp,by simp,by simp,?_,?_⟩
    · intro i
      simp [mul_left_comm (evalLast n H),eu]
    · simp only [← mul_assoc,← Finset.sum_mul,map_zero,mul_zero,add_zero]
      rw [← neg_mul,neg_eq_of_add_eq_zero_right rel, mul_right_comm,eu,one_mul]
  obtain ⟨P,Q,e,hp,hd,hq,unit⟩ := factor hm hu
  choose qr hqr using fun i => (weierstrassDivision P (g i) hd hp).exists
  let R := fun i => (qr i).2
  let q := fun i => (qr i).1
  let S := -(∑ i, F i * R i)
  let T := ∑ i, evalLast n (F i) * q i
  have eq : evalLast n S = evalLast n P * (evalLast n Q * h + T) := by
    have aux : (∑ i, evalLast n (F i) * g i) =
        evalLast n P * T + ∑ i, evalLast n (F i * R i) := by
      unfold T
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hqr i).2,map_mul,mul_add,mul_left_comm]
    rw [aux,e,map_mul] at rel
    unfold S
    rw [map_neg,map_sum,neg_eq_iff_add_eq_zero]
    linear_combination rel
  obtain ⟨D,hD,vD⟩ := polynomialQuotient hp hd S _ eq
  have bound : S.degree < (H.natDegree : WithBot ℕ) + P.natDegree := by
    unfold S
    rw [degree_neg]
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (by rw [← Nat.cast_add]; exact WithBot.bot_lt_coe _)).2
    intro i _
    rw [degree_mul,degree_eq_natDegree (hf i).1.ne_zero]
    exact lt_of_lt_of_le (WithBot.add_lt_add_left WithBot.coe_ne_bot (hqr i).1)
      (add_le_add_left (WithBot.coe_le_coe.mpr (hf i).2) _)
  have low : D.degree < (H.natDegree : WithBot ℕ) := by
    rw [hD,degree_mul,degree_eq_natDegree hp.1.ne_zero,add_comm] at bound
    exact lt_of_not_ge fun hge => bound.not_ge (add_le_add_left hge _)
  obtain ⟨u,eu⟩ := unit.exists_right_inv
  have ue : u * evalLast n Q = 1 := (mul_comm ..).trans eu
  refine ⟨fun i => u * q i,u,fun i => Q * R i,D,isUnit_iff_exists_inv.mpr ⟨_,ue⟩,?_,low,?_,?_,?_⟩
  · intro i
    rw [degree_mul,e,natDegree_mul hp.1.ne_zero hq.ne_zero,Nat.add_comm,
      Nat.cast_add,degree_eq_natDegree hq.ne_zero]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot (hqr i).1
  · simp_rw [mul_left_comm _ Q,← Finset.mul_sum]
    rw [e,mul_comm P Q,mul_assoc,← hD,← mul_add]
    simp [S]
  · intro i
    rw [(hqr i).2,e,map_mul,map_mul,mul_assoc,mul_left_comm u,← mul_assoc (evalLast n Q) u,eu,one_mul]
    simp [R,q,← mul_assoc,eu]
  · simp_rw [mul_left_comm _ u,← Finset.mul_sum]
    rw [vD,mul_add,← mul_assoc u,ue,one_mul]
    unfold T
    ring

end Oka

theorem okaReduction : Expected.okaReduction := by
  intro n r a F H hm hf E g h rel
  have mon {p : (Rn n)[X]} (m : p.Monic) : (taylor a p).Monic := by
    rw [Monic,leadingCoeff_taylor]
    exact m
  obtain ⟨c,u,B,D,hu,hB,hD,k,l,s⟩ := Oka.centered (fun i => taylor a (F i))
    (taylor a H) (mon hm) (fun i => ⟨mon (hf i).1, by
      simpa only [natDegree_taylor] using (hf i).2⟩) g h rel
  refine ⟨c,u,fun i => taylor (-a) (B i),taylor (-a) D,hu,?_,?_,?_,?_,?_⟩
  · simpa only [degree_taylor,natDegree_taylor] using hB
  · simpa only [degree_taylor,natDegree_taylor] using hD
  · apply taylor_injective a
    simp only [map_add,map_sum,taylor_mul,taylor_taylor,add_neg_cancel,
      taylor_zero,map_zero]
    exact k
  · simpa only [E,taylor_taylor,add_neg_cancel,taylor_zero] using l
  · simpa only [E,taylor_taylor,add_neg_cancel,taylor_zero] using s

end FourVolumes.AN05
