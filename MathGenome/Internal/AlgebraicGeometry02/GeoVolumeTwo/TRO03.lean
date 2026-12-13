import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TRO02
import Mathlib.Tactic.FinCases

noncomputable section
namespace GeoVolumeTwo.TRO03
open Toric Trop Newton LineExample
open scoped Classical
universe u
variable {K : Type u} [Field K] (v : RealVal K)

private lemma ab : A ≠ B := by decide
private lemma az : A ≠ 0 := by decide
private lemma bz : B ≠ 0 := by decide
private lemma cf (m : M) : (poly K).coeff m = if m = A ∨ m = B ∨ m = 0 then 1 else 0 := by
  by_cases a : m = A
  · subst m; simp [poly,chi,ab,az]
  by_cases b : m = B
  · subst m; simp [poly,chi,bz,Ne.symm ab]
  simp [poly,chi,Finsupp.single_apply,a,b,eq_comm]

private lemma ev (x : Fin 2 → Kˣ) : Toric.eval K x (poly K) = (x 0 : K) + x 1 + 1 := by
  simp [poly,chi,Toric.eval,evalOver,monomialValue,Fin.prod_univ_two,A,B]

private lemma supp (m : M) : m ∈ (poly K).coeff.support ↔ m = A ∨ m = B ∨ m = 0 := by
  rw [Finsupp.mem_support_iff,cf]; split <;> simp_all

private lemma wt (w : P) (m : M) (h : m ∈ (poly K).coeff.support) :
    weight v (poly K) w m = ↑(valAt w m) := by
  simp [weight, cf, (supp m).mp h, nu, Trop.pairing, Fin.sum_univ_two,valAt,dot,pt]

private lemma act (w : P) (m : M) : m ∈ active v (poly K) w ↔
    (m = A ∨ m = B ∨ m = 0) ∧ valAt w m ≤ w 0 ∧ valAt w m ≤ w 1 ∧ valAt w m ≤ 0 := by
  change (_ ∧ ∀ j ∈ _, _) ↔ _
  by_cases h : m ∈ (poly K).coeff.support
  · have aux (j : M) (hj : j ∈ (poly K).coeff.support) :
        weight v (poly K) w m ≤ weight v (poly K) w j ↔ valAt w m ≤ valAt w j := by
      rw [wt v w m h,wt v w j hj,WithTop.coe_le_coe]
    simp only [h, (supp m).mp h, true_and]
    rw [show (∀ j ∈ (poly K).coeff.support, weight v (poly K) w m ≤ weight v (poly K) w j) ↔ (∀ j ∈ (poly K).coeff.support, valAt w m ≤ valAt w j) from forall_congr' fun j => forall_congr' (aux j)]
    simp only [supp,or_imp,forall_and]
    simp [valAt,dot,pt,A,B]
  · simp [h,mt (supp m).mpr h]

private lemma ties (w : P) : w ∈ tieLocus v (poly K) ↔
    (0 ≤ w 0 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ 0 ≤ w 1) ∨ (w 0 = w 1 ∧ w 0 ≤ 0) := by
  have ha : A ∈ active v (poly K) w ↔ w 0 ≤ w 1 ∧ w 0 ≤ 0 := by
    simp [act,valAt,dot,pt,A]
  have hb : B ∈ active v (poly K) w ↔ w 1 ≤ w 0 ∧ w 1 ≤ 0 := by
    simp [act,valAt,dot,pt,B]
  have hz : 0 ∈ active v (poly K) w ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 := by
    simp [act,valAt,dot,pt]
  constructor
  · rintro ⟨a,ha',b,hb',hne⟩
    have := (act v w a |>.mp ha').1
    have := (act v w b |>.mp hb').1
    grind
  · rintro (h|h|h)
    · exact ⟨B,hb.mpr (by grind),0,hz.mpr (by grind),bz⟩
    · exact ⟨A,ha.mpr (by grind),0,hz.mpr (by grind),az⟩
    · exact ⟨A,ha.mpr (by grind),B,hb.mpr (by grind),ab⟩

theorem tropical : LineExample.tropical.{u} := by
  intro K _ _ v hv
  have ne : poly K ≠ 0 := by
    intro e
    have h := (supp (K := K) A).mpr (Or.inl rfl)
    simp [e] at h
  obtain ⟨cl,_,_,ed⟩ := TRO02.edges v hv (poly K) ne
  simp_rw [ev] at cl
  refine ⟨cl,ties v,?_⟩
  intro w hw wn
  have fl : flat (active v (poly K) w) := by
    refine ⟨w,wn,Set.ext fun m => ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩⟩
    intro j hj
    have le := h.2 j hj.1
    rwa [wt v w m h.1, wt v w j hj.1, WithTop.coe_le_coe] at le
  obtain ⟨⟨a,b,h⟩,e⟩ := ed w hw fl
  obtain ⟨r,d,_,_,_,eq,mul,_⟩ := e a b h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2.2.1
  have bit (m : M) (hm : m ∈ active v (poly K) w) : m i = 0 ∨ m i = 1 := by
    rcases (supp m).mp hm.1 with rfl|rfl|rfl <;> fin_cases i <;> decide
  have ha := bit a h.1
  have hb := bit b h.2.1
  have dvd : (r : ℤ) ∣ b i - a i := ⟨d i, by simpa using congrFun eq i⟩
  have one : (r : ℤ) = 1 := by
    apply Int.eq_one_of_dvd_one (by omega)
    rcases show b i - a i = 1 ∨ b i - a i = -1 by omega with z|z <;> simpa [z] using dvd
  have : r = 1 := by omega
  subst r
  rw [one_smul] at eq
  exact ⟨a,b,h,eq.symm ▸ mul⟩

open scoped LaurentSeries NNReal
open WithZeroMulInt MonoidWithZeroHom.ValueGroup₀
@[instance_reducible] private def rank (k : Type u) [Field k] :
    Valuation.RankOne (Valued.v (R := k⸨X⸩)) where
  hom' := (toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp embedding
  strictMono' := (toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2)).comp embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨x,hx⟩ := LaurentSeries.valuation_surjective k (WithZero.exp 1)
    exact ⟨x, by simp [hx], by simp [hx]⟩

private def realV (F : Type u) [NormedField F] (h : IsNonarchimedean ((‖·‖) : F → ℝ)) :
    RealVal F where
  toFun x := if x = 0 then 0 else WithZero.exp (Real.log ‖x‖)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp [hx,hy,Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),WithZero.exp_add]
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : x+y = 0
    · simp [hz]
    simp only [ite_eq_right hx,ite_eq_right hy,ite_eq_right hz,le_max_iff,WithZero.exp_le_exp]
    exact (le_max_iff.mp (h x y)).imp (Real.log_le_log (norm_pos_iff.mpr hz))
      (Real.log_le_log (norm_pos_iff.mpr hz))

theorem extension : LineExample.extension.{u} := by
  intro k _ _
  let := rank k
  let := Valued.toNontriviallyNormedField k⸨X⸩ (WithZero (Multiplicative ℤ))
  let L := AlgebraicClosure k⸨X⸩
  let := spectralNorm.nontriviallyNormedField k⸨X⸩ L
  let i := (HahnSeries.ofPowerSeries ℤ k).comp PowerSeries.C
  have le (x : k) : Valued.v (i x) ≤ 1 :=
    (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨PowerSeries.C x,rfl⟩
  have h : IsNonarchimedean ((‖·‖) : L → ℝ) := isNonarchimedean_spectralNorm (K := k⸨X⸩) (L := L)
  refine ⟨L, inferInstance, inferInstance, (algebraMap k⸨X⸩ L).comp i,realV L h,?_,?_⟩
  · intro x
    have eq : Valued.v (i x.val) = 1 := by
      refine le_antisymm (le _) ?_
      have s := le (x⁻¹).val
      rw [Units.val_inv_eq_inv_val,map_inv₀,map_inv₀,inv_le_one₀ (show 0 < Valued.v (i x.val) from pos_of_ne_zero (by simp))] at s
      exact s
    have n : ‖algebraMap k⸨X⸩ L (i x.val)‖ = 1 :=
      (spectralNorm_extends (L := L) (i x.val)).trans (Valued.toNormedField.norm_eq_one_iff.mpr eq)
    simp [realV,RingHom.comp_apply,n]
  · obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := L)
    have hn : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
    refine ⟨Units.mk0 x hn,?_⟩
    simp [unitValue,realV,hn,(Real.log_pos hx).ne']

open AlgebraicGeometry MvPolynomial CategoryTheory
variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private def inc : L k →ₐ[k] H k := aeval ![X 0,X 1]

private lemma kernel (p : H k) :
    restrictLine k p = 0 ↔ p ∈ Ideal.span {linearForm k} := by
  let I := Ideal.span {linearForm k}
  let q := Ideal.Quotient.mkₐ k I
  have h : q (linearForm k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp only [linearForm,map_add] at h
  have eq : (q.comp (inc k)).comp (restrictLine k) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [inc,restrictLine]
    linear_combination -h
  constructor
  · intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← eq,AlgHom.comp_apply,hp,map_zero]
  · intro hp
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [linearForm,restrictLine]

theorem compactification : LineExample.compactification.{u} := by
  intro k _ _
  refine ⟨?_,?_,?_,kernel k,?_,?_⟩
  · intro x y
    simp [linearForm]
    ring
  · intro n p hp
    rw [restrictLine,aeval_def]
    have hg (i : Fin 3) : (![X 0,X 1,-(X 0 + X 1)] i : L k).IsHomogeneous 1 := by
      fin_cases i
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_X _ _
      · exact (grading k 1).neg_mem ((isHomogeneous_X k (0 : Fin 2)).add (isHomogeneous_X k 1))
    simpa only [one_mul] using hp.eval₂ (algebraMap k (L k)) _ (fun r => isHomogeneous_C _ r) hg
  · have eq : (restrictLine k).comp (inc k) = AlgHom.id k (L k) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [restrictLine,inc]
    exact fun p => ⟨inc k p, DFunLike.congr_fun eq p⟩
  · intro p n
    have ne : (X 0 + X 1 : L k) ≠ 0 := by
      intro e
      have h := congrArg (MvPolynomial.eval ![(1:k),0]) e
      simp at h
    have prod : restrictLine k (coordProduct k) ≠ 0 := by
      simp [restrictLine,coordProduct]
      simpa only [neg_add_rev,ne_eq,neg_eq_zero] using (neg_ne_zero.mpr ne)
    rw [← kernel, ← kernel, map_mul,map_pow,mul_eq_zero]
    simp [pow_ne_zero n prod]
  have bij : Function.Bijective (algebraMap k (grading k 0)) := by
    constructor
    · intro x y e
      exact C_injective (Fin 2) k (congrArg Subtype.val e)
    · intro z
      have h := z.property
      change z.val ∈ homogeneousSubmodule (Fin 2) k 0 at h
      rw [homogeneousSubmodule_zero,Submodule.mem_one] at h
      obtain ⟨x,hx⟩ := h
      exact ⟨x,Subtype.ext hx⟩
  refine ⟨bij,?_⟩
  · have : IsIso (CommRingCat.ofHom (algebraMap k (grading k 0))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr bij
    let : IsScalarTower k (grading k 0) (L k) :=
      IsScalarTower.of_algebraMap_eq (R := k) (S := ↥(grading k 0)) (A := L k) fun _ => rfl
    let : Algebra.FiniteType (grading k 0) (L k) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k _ _
    infer_instance

private lemma solve {S : Type u} [CommRing S] {x y a : S} (hy : IsUnit y)
    (h : IsUnit (a*(a+x))) : ∃! p, acts x y a p := by
  obtain ⟨ha,hax⟩ := IsUnit.mul_iff.mp h
  obtain ⟨c,hc⟩ := ha.exists_right_inv
  let t := c*x
  have ht : a*t = x := by rw [show t = c*x from rfl,← mul_assoc,hc,one_mul]
  have hu : IsUnit (-1-t) := by
    refine (IsUnit.mul_iff.mp (show IsUnit (a * (-1-t)) from ?_)).2
    rw [mul_sub,ht,mul_neg_one,sub_eq_add_neg,← neg_add]
    exact hax.neg
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  have hb : (y*d)*(-1-t) = y := by rw [mul_assoc,mul_comm d,hd,mul_one]
  refine ⟨(t,y*d),⟨ha,hy.mul (IsUnit.mul_iff.mp (hd.symm ▸ isUnit_one : IsUnit ((-1-t)*d))).2,
    hu,ht,hb⟩,?_⟩
  rintro ⟨s,b⟩ ⟨_,_,_,hs,he⟩
  have e : s = t := ha.mul_left_cancel (hs.trans ht.symm)
  subst s
  exact Prod.ext rfl (hu.mul_right_cancel (he.trans hb.symm))

theorem smoothAction : LineExample.smoothAction.{u} := by
  intro R _ x y hy
  constructor
  · let : Algebra.Smooth R (Polynomial R) := {}
    let : Algebra.Smooth (Polynomial R) (chart x) := Algebra.Smooth.of_isLocalization_Away (denom x)
    exact Algebra.Smooth.comp R (Polynomial R) (chart x)
  intro S _ _ a
  dsimp only
  refine ⟨?_,?_,?_,solve (hy.map (algebraMap R S))⟩
  · intro f hf
    have u := (IsLocalization.Away.algebraMap_isUnit (S := chart x) (denom x)).map f
    let g := f.comp (Algebra.algHom R (Polynomial R) (chart x))
    have eg : g = Polynomial.aeval a := Polynomial.algHom_ext (by rw [Polynomial.aeval_X]; exact hf)
    change IsUnit (g (denom x)) at u
    simpa [eg,denom] using u
  · intro h
    have hu : IsUnit (Polynomial.aeval a (denom x)) := by simpa [denom] using h
    let g : chart x →ₐ[R] S := IsLocalization.Away.liftAlgHom (denom x) hu
    have hg : g (param x) = a := by
      unfold g param
      rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
      exact Polynomial.aeval_X a
    refine ⟨g,hg,fun f hf => ?_⟩
    apply IsLocalization.algHom_ext (Submonoid.powers (denom x))
    exact Polynomial.algHom_ext (hf.trans hg.symm)
  · rintro ⟨t,b⟩ ⟨ha,_,hu,ht,_⟩
    refine ha.mul ?_
    have h := (ha.mul hu).neg
    change a*t = _ at ht
    change IsUnit (-(a*(-1-t))) at h
    rwa [mul_sub,ht,mul_neg_one,neg_sub,sub_neg_eq_add,add_comm] at h

theorem orbits : LineExample.orbits.{u} := by
  intro K _ _
  refine ⟨?_,?_,fun dx => ⟨-dx,add_neg_cancel _⟩,?_,?_⟩
  · intro x y h
    by_cases e : x = 0
    · right; intro f; simp [e,f] at h
    exact Or.inl e
  · intro y
    simp [add_comm (1 : K),add_eq_zero_iff_eq_neg]
  · intro x y hy
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,-x} : Finset K)
    simp at ha
    exact ⟨a,(solve (isUnit_iff_ne_zero.mpr hy)
      (isUnit_iff_ne_zero.mpr (mul_ne_zero ha.1 (mt add_eq_zero_iff_eq_neg.mp ha.2)))).exists⟩
  · intro a t b ha _ ht dx dy
    refine ⟨0,(dy+b*(dx/a))/(-1-t),dx/a,?_,?_⟩
    · rw [zero_mul,zero_add,mul_div_cancel₀ _ ha.ne_zero]
    · rw [div_mul_cancel₀ _ ht.ne_zero,add_sub_cancel_right]

private lemma place (i j : Fin 3) (h : i ≠ j) :
    ∃ σ : Perm, σ 0 = i ∧ σ 2 = j := by
  let e := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have ne : 0 ≠ e.symm j := by rw [Ne, Equiv.eq_symm_apply,he]; exact h
  exact ⟨(Equiv.swap 2 (e.symm j)).trans e, by
    simp [Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 2 by decide) ne,he], by simp⟩

private lemma splitRatios {S : Type u} [CommRing S] (σ : Perm) (a b : Sˣ) :
    ∃! g : Fin 3 → Sˣ, g 0 = 1 ∧ g (σ 1) / g (σ 0) = a ∧ g (σ 2) / g (σ 0) = b := by
  let z := ![(1:Sˣ),a,b] ∘ σ.symm
  refine ⟨fun i => z i / z 0,⟨by simp,?_,?_⟩,?_⟩
  · rw [div_div_div_cancel_right]; simp [z]
  · rw [div_div_div_cancel_right]; simp [z]
  rintro g ⟨hg,h1,h2⟩
  have h (i : Fin 3) : g i / g (σ 0) = z i := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j <;> simp [z,h1,h2]
  funext i
  rw [← h, ← h 0,div_div_div_cancel_right,hg,div_one]

theorem charts : LineExample.charts.{u} := by
  constructor
  · intro S _ _ p hp hs
    obtain ⟨i,hi⟩ := hp
    let σ := Equiv.swap (0 : Fin 3) i
    have hu : IsUnit (p (σ 0)) := by simpa [σ]
    rw [← Equiv.sum_comp σ p,Fin.sum_univ_succ,Fin.sum_univ_two] at hs
    change p (σ 0) + (p (σ 1) + p (σ 2)) = 0 at hs
    have h : IsUnit (p (σ 1) + p (σ 2)) := by
      rw [eq_neg_of_add_eq_zero_right hs]
      exact hu.neg
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h|h
    · exact ⟨_,_,σ.injective.ne (by decide : (0:Fin 3) ≠ 1),hu,h⟩
    · exact ⟨_,_,σ.injective.ne (by decide : (0:Fin 3) ≠ 2),hu,h⟩
  intro S _ p
  constructor
  · constructor
    · rintro ⟨i,j,h,hi,hj⟩
      obtain ⟨σ,ei,ej⟩ := place i j h
      refine ⟨σ,hi.unit,↑hi.unit⁻¹*p (σ 1),↑hi.unit⁻¹*p j,?_,hi.unit⁻¹.isUnit.mul hj⟩
      unfold ordered
      funext m
      fin_cases m <;> simp [ei,ej,← mul_assoc]
    · rintro ⟨σ,c,x,y,e,hy⟩
      refine ⟨σ 0,σ 2,σ.injective.ne (by decide),?_,?_⟩
      · exact (show p (σ 0) = c from congrFun e 0).symm ▸ c.isUnit
      · rw [show p (σ 2) = c*y from congrFun e 2]
        exact c.isUnit.mul hy
  intro σ c x y e
  refine ⟨?_,splitRatios σ,?_⟩
  · rw [← Equiv.sum_comp σ p, Fin.sum_univ_succ,Fin.sum_univ_two]
    change p (σ 0) + (p (σ 1) + p (σ 2)) = 0 ↔ _
    rw [show p (σ 0) = c from congrFun e 0,show p (σ 1) = c*x from congrFun e 1,
      show p (σ 2) = c*y from congrFun e 2]
    rw [← c.isUnit.mul_right_inj (b := y) (c := -1-x)]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · intro g
    unfold ordered
    funext i
    change (g (σ i) : S) * (p ∘ σ) i = _
    rw [e]
    fin_cases i <;> simp [div_eq_mul_inv] <;> ring_nf <;> simp [mul_assoc]
end GeoVolumeTwo.TRO03
