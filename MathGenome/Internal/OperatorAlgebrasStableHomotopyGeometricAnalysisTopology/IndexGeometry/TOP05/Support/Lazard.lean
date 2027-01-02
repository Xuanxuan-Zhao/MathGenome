import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Lazard
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cocycle
import Mathlib.Tactic.FinCases

noncomputable section
namespace IndexGeometry.TOP05.Lazard
open MvPowerSeries
universe u
variable {A : Type u} [CommRing A]

@[simp] theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]
@[simp] theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

theorem exponent_eta (e : Fin 2 →₀ ℕ) : exponent (e 0) (e 1) = e := by
  ext k
  fin_cases k <;> simp

theorem mixed (i j : ℕ) : rawCoeff (i+1) (j+1) = MvPolynomial.X (i,j) := by
  cases i <;> cases j <;> rfl

theorem axis (i : ℕ) : rawCoeff i 0 = if i = 1 then 1 else 0 := by
  match i with
  | 0 | 1 | _+2 => rfl

theorem other_axis (j : ℕ) : rawCoeff 0 j = rawCoeff j 0 := by
  match j with
  | 0 | 1 | _+2 => rfl

theorem coeff_series (f : Free →+* A) (i j : ℕ) :
    coeff (exponent i j) (map f series) = f (rawCoeff i j) := by
  change f (rawCoeff _ _) = _
  simp

private theorem map_pair {σ : Type} (f : Free →+* A) (x y : MvPowerSeries σ Free) :
    (fun i => map f (![x,y] i)) = ![map f x, map f y] := by
  funext i
  fin_cases i <;> rfl

theorem map_associator (f : Free →+* A) :
    map f associator = (map f series).subst (S := A)
      ![(map f series).subst (S := A) ![X (0 : Fin 3), X 1], X 2] -
      (map f series).subst (S := A)
      ![X (0 : Fin 3), (map f series).subst (S := A) ![X 1, X 2]] := by
  unfold associator
  rw [map_sub, substAlgHom_apply, substAlgHom_apply,
    map_subst (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 series_zero),
    map_subst (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 series_zero)]
  simp only [map_pair, map_subst HasSubst.X_X, map_X]

theorem law_iff (f : Free →+* A) :
    IsLaw (map f series) ↔ relations ≤ RingHom.ker f := by
  unfold IsLaw
  simp only [coeff_series, ← sub_eq_zero (a := subst _ _), ← map_associator]
  constructor
  · rintro ⟨_,hs,ha⟩
    apply Ideal.span_le.mpr
    rintro _ (⟨⟨i,j⟩,rfl⟩ | ⟨e,rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
      simpa only [mixed, Prod.swap_prod_mk] using hs (i+1) (j+1)
    · rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, ha, map_zero]
  · intro h
    refine ⟨fun i => by simp [axis, apply_ite f], ?_, ?_⟩
    · intro i j
      cases i with
      | zero => rw [other_axis]
      | succ i =>
        cases j with
        | zero => rw [other_axis]
        | succ j =>
          rw [mixed, mixed, ← sub_eq_zero, ← map_sub]
          exact h (Ideal.subset_span (Set.mem_union_left _ ⟨(i,j),rfl⟩))
    · ext e
      rw [coeff_map, map_zero]
      exact h (Ideal.subset_span (Set.mem_union_right _ ⟨e,rfl⟩))

def evaluateLaw (F : Binary A) : Free →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A)
    (fun k => coeff (exponent (k.1+1) (k.2+1)) F)

theorem evaluateLaw_series {F : Binary A} (h : IsLaw F) :
    map (evaluateLaw F) series = F := by
  ext e
  rw [← exponent_eta e, coeff_series]
  generalize e 0 = i
  generalize e 1 = j
  cases i with
  | zero => rw [other_axis, h.2.1 0 j, h.1, axis]; split <;> simp_all
  | succ i =>
    cases j with
    | zero => rw [h.1, axis]; simp
    | succ j => rw [mixed, evaluateLaw, MvPolynomial.eval₂Hom_X']

theorem universal_ext {f g : Ring →+* A}
    (h : map f universalSeries = map g universalSeries) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [show (MvPolynomial.C z : Free) = (z : Free) from map_intCast _ _, map_intCast,
      map_intCast]
  · rintro ⟨i,j⟩
    unfold universalSeries at h
    rw [map_map, map_map] at h
    simpa only [coeff_series, mixed] using congrArg (coeff (exponent (i+1) (j+1))) h

theorem universal : universalType.{u} := by
  intro A inst F
  constructor
  · intro h
    have he := evaluateLaw_series h
    have hk := (law_iff (evaluateLaw F)).mp (he.symm ▸ h)
    let f := Ideal.Quotient.lift relations (evaluateLaw F) (fun _ ha => hk ha)
    have hf : map f universalSeries = F := by
      rw [universalSeries, map_map]
      exact he
    exact ⟨f,hf,fun g hg => universal_ext (hg.trans hf.symm)⟩
  · rintro ⟨f,rfl,_⟩
    rw [universalSeries, map_map, law_iff]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem variable_mem (k : Index) :
    Ideal.Quotient.mk relations (MvPolynomial.X k) ∈ weightPiece (weight k) :=
  ⟨_, MvPolynomial.isWeightedHomogeneous_X ℤ weight k, rfl⟩

theorem positive_weight {s : Index →₀ ℕ} (hs : s ≠ 0) :
    0 < Finsupp.weight weight s := by
  obtain ⟨k,hk⟩ := s.support_nonempty_iff.mpr hs
  exact lt_of_lt_of_le (Nat.succ_pos _ : 0 < weight k)
    (Finsupp.le_weight_of_ne_zero' weight (Finsupp.mem_support_iff.mp hk))

/-- Decomposables and single variables suffice in each positive weight. -/
theorem weightPiece_le {i : ℕ} (hi : 0 < i) {T : Submodule ℤ Ring}
    (hp : products i ≤ T)
    (hv : ∀ k, weight k = i → Ideal.Quotient.mk relations (MvPolynomial.X k) ∈ T) :
    weightPiece i ≤ T := by
  rintro _ ⟨p,hp',rfl⟩
  change Ideal.Quotient.mk relations p ∈ T
  change p.IsWeightedHomogeneous weight i at hp'
  induction hp' using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact T.zero_mem
  | add p q _ _ h₁ h₂ => rw [map_add]; exact T.add_mem h₁ h₂
  | monomial s z hs =>
    have hn : s ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hs
      omega
    obtain ⟨k,hk⟩ := s.support_nonempty_iff.mpr hn
    have hle : Finsupp.single k 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    obtain ⟨t,ht⟩ := exists_add_of_le hle
    rw [add_comm] at ht
    rw [ht, map_add, Finsupp.weight_single, one_smul] at hs
    rw [ht, MvPolynomial.monomial_add_single, pow_one, map_mul]
    by_cases h : t = 0
    · subst t
      rw [map_zero, zero_add] at hs
      rw [MvPolynomial.monomial_zero', show (MvPolynomial.C z : Free) = (z : Free) from
        map_intCast _ _, map_intCast, ← zsmul_eq_mul]
      exact T.smul_mem z (hv k hs)
    · apply hp
      apply Submodule.subset_span
      exact ⟨_,_,positive_weight h, Nat.succ_pos _,hs, _,
        ⟨_, MvPolynomial.isWeightedHomogeneous_monomial weight t z rfl,rfl⟩,
        _,variable_mem k,rfl⟩

def layer (i k : ℕ) := coefficient k (i+1-k)

theorem layer_mem {i k : ℕ} (hk : 0 < k) (hki : k < i+1) :
    layer i k ∈ weightPiece i := by
  obtain ⟨j,hj⟩ : ∃ j, i+1-k = j+1 := ⟨i-k, by omega⟩
  cases k with
  | zero => omega
  | succ k =>
    unfold layer coefficient
    rw [hj, mixed]
    have he : weight (k,j) = i := by simp [weight]; omega
    exact he ▸ variable_mem (k,j)

/-- A cocycle generator belongs to any subgroup containing the coefficients,
by uniqueness applied in the quotient. -/
theorem generator_mem {B : Type*} [AddCommGroup B] {i : ℕ} (hi : 0 < i)
    (S : Submodule ℤ B) (x : B)
    (hx : ∀ k, 0 < k → k < i+1 → ((i+1).choose k / d i) • x ∈ S) : x ∈ S := by
  have h : IsCocycle (i+1) (fun _ => (0 : B ⧸ S)) := by
    constructor <;> intros <;> simp
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply ((cocycle i hi _).mp h).unique
  · intro k hk hki
    rw [← Submodule.Quotient.mk_smul]
    exact ((Submodule.Quotient.mk_eq_zero S).mpr (hx k hk hki)).symm
  · intros; simp

theorem cyclic_of_cocycle {i : ℕ} (hi : 0 < i)
    (hc : IsCocycle (i+1) (fun k => (products i).mkQ (layer i k))) :
    ∃ g ∈ weightPiece i,
      (∀ k, 0 < k → k < i+1 →
        layer i k - ((i+1).choose k / d i) • g ∈ products i) ∧
      ∀ x ∈ weightPiece i, ∃ n : ℤ, x - n • g ∈ products i := by
  obtain ⟨u,hu,_⟩ := (cocycle i hi _).mp hc
  have hm : u ∈ (weightPiece i).map (products i).mkQ := by
    apply generator_mem hi
    intro k hk hki
    exact ⟨_,layer_mem hk hki,hu k hk hki⟩
  obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hm
  refine ⟨g,hg,?_,?_⟩
  · intro k hk hki
    apply (Submodule.Quotient.eq _).mp
    rw [Submodule.Quotient.mk_smul]
    exact hu k hk hki
  · let S := Submodule.span ℤ {(products i).mkQ g}
    have hle : weightPiece i ≤ S.comap (products i).mkQ := by
      apply weightPiece_le hi
      · intro x hx
        change Submodule.Quotient.mk x ∈ S
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hx]
        exact S.zero_mem
      · rintro ⟨a,b⟩ he
        simp only [weight] at he
        have heq : Ideal.Quotient.mk relations (MvPolynomial.X (a,b)) = layer i (a+1) := by
          unfold layer coefficient
          rw [show i+1-(a+1) = b+1 by omega, mixed]
        rw [heq, Submodule.mem_comap, hu _ (by omega) (by omega)]
        exact S.toAddSubmonoid.nsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
    intro x hx
    obtain ⟨n,hn⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp (hle hx))
    refine ⟨n,(Submodule.Quotient.eq _).mp ?_⟩
    rw [Submodule.Quotient.mk_smul]
    exact hn.symm

open Finsupp (single degree)

theorem weight_mul {a b : ℕ} {x y : Ring} (hx : x ∈ weightPiece a)
    (hy : y ∈ weightPiece b) : x*y ∈ weightPiece (a+b) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  refine ⟨p*q,MvPolynomial.IsWeightedHomogeneous.mul hp hq,?_⟩
  exact map_mul (Ideal.Quotient.mk relations) p q

theorem degree_two (e : Fin 2 →₀ ℕ) : degree e = e 0 + e 1 := by
  conv => lhs; rw [← exponent_eta e, exponent, map_add, Finsupp.degree_single,
    Finsupp.degree_single]

theorem universal_coeff (e : Fin 2 →₀ ℕ) :
    coeff e universalSeries = coefficient (e 0) (e 1) := rfl

theorem weight_one : (1 : Ring) ∈ weightPiece 0 :=
  ⟨1,MvPolynomial.isWeightedHomogeneous_one _ _,map_one (Ideal.Quotient.mk relations)⟩

theorem coeff_weight (e : Fin 2 →₀ ℕ) (h : coeff e universalSeries ≠ 0) :
    1 ≤ degree e ∧ coeff e universalSeries ∈ weightPiece (degree e - 1) ∧
    (degree e = 1 → coeff e universalSeries = coeff e (X 0 + X 1 : Binary Ring)) := by
  rw [degree_two, universal_coeff] at *
  have he := exponent_eta e
  generalize e 0 = a, e 1 = b at *
  subst e
  cases a with
  | zero =>
    rw [coefficient, other_axis, axis] at *
    split at h
    · subst b
      simp [weight_one, exponent, coeff_index_single_X]
    · simp_all
  | succ a =>
    cases b with
    | zero =>
      rw [coefficient, axis] at *
      split at h
      · have : a = 0 := by omega
        subst a
        simp [weight_one, exponent, coeff_index_single_X]
      · simp_all
    | succ b =>
      rw [coefficient,mixed]
      refine ⟨by omega,?_,by omega⟩
      rw [show a+1+(b+1)-1 = weight (a,b) by simp [weight]; omega]
      exact variable_mem _

theorem pow_weight (r : ℕ) (e : Fin 2 →₀ ℕ)
    (h : coeff e (universalSeries ^ r) ≠ 0) :
    r ≤ degree e ∧ coeff e (universalSeries ^ r) ∈ weightPiece (degree e - r) := by
  induction r generalizing e with
  | zero =>
    by_cases he : e = 0
    · subst e; simp [weight_one]
    · simp [coeff_one,he] at h
  | succ r ih =>
    rw [pow_succ, coeff_mul] at h ⊢
    have step (p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (hp : p ∈ Finset.antidiagonal e)
        (hne : coeff p.1 (universalSeries ^ r) * coeff p.2 universalSeries ≠ 0) :
        r+1 ≤ degree e ∧ coeff p.1 (universalSeries ^ r) * coeff p.2 universalSeries ∈
          weightPiece (degree e - (r+1)) := by
      obtain ⟨ha,hx⟩ := ih p.1 (left_ne_zero_of_mul hne)
      obtain ⟨hb,hy,_⟩ := coeff_weight p.2 (right_ne_zero_of_mul hne)
      rw [← Finset.mem_antidiagonal.mp hp, map_add]
      refine ⟨by omega,?_⟩
      rw [show degree p.1 + degree p.2 - (r+1) = degree p.1-r+(degree p.2-1) by omega]
      exact weight_mul hx hy
    constructor
    · obtain ⟨p,hp,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact (step p hp hn).1
    · apply Submodule.sum_mem
      intro p hp
      by_cases hn : coeff p.1 (universalSeries ^ r) * coeff p.2 universalSeries = 0
      · rw [hn]; exact Submodule.zero_mem _
      exact (step p hp hn).2

theorem additive_power (r : ℕ) (e : Fin 2 →₀ ℕ) :
    coeff e ((X 0 + X 1 : Binary Ring) ^ r) =
      if degree e = r then (r.choose (e 0) : Ring) else 0 := by
  rw [add_pow, map_sum, Finset.sum_eq_single (e 0)]
  · rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← nsmul_eq_mul',
      map_nsmul, coeff_monomial]
    split
    · next he =>
        have h := congrArg degree he
        rw [map_add,Finsupp.degree_single,Finsupp.degree_single] at h
        have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) he
        simp at h1
        by_cases hr : e 0 ≤ r
        · rw [ite_eq_left (by omega)]; simp
        · simp [Nat.choose_eq_zero_of_lt (by omega : r < e 0)]
    · next he =>
        rw [ite_eq_right (by
          intro hr
          apply he
          rw [← hr, degree_two, Nat.add_sub_cancel_left]
          exact (exponent_eta e).symm)]
        simp
  · intro j _ hj
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← nsmul_eq_mul',
      map_nsmul, coeff_monomial, ite_eq_right, smul_zero]
    intro he
    exact hj (by simpa using (congrArg (fun s : Fin 2 →₀ ℕ => s 0) he).symm)
  · intro h
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← nsmul_eq_mul',
      map_nsmul, Nat.choose_eq_zero_of_lt (by simp at h; omega : r < e 0),zero_smul]

theorem leading_power (r : ℕ) (e : Fin 2 →₀ ℕ) (he : degree e = r) :
    coeff e (universalSeries ^ r) = (r.choose (e 0) : Ring) := by
  suffices coeff e (universalSeries ^ r) = coeff e ((X 0 + X 1 : Binary Ring)^r) by
    rw [this, additive_power, ite_eq_left he]
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mem_antidiagonal.mp hp,map_add] at he
    by_cases h : degree p.1 = r
    · rw [ih _ h]
      have h2 : degree p.2 = 1 := by omega
      have ha : coeff p.2 universalSeries = coeff p.2 (X 0 + X 1 : Binary Ring) := by
        rw [universal_coeff, coefficient]
        have ht := exponent_eta p.2
        rw [degree_two] at h2
        rcases (show p.2 0 = 0 ∧ p.2 1 = 1 ∨ p.2 0 = 1 ∧ p.2 1 = 0 by omega) with
          ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] at ht ⊢ <;> rw [← ht] <;>
          simp [exponent, rawCoeff, coeff_index_single_X]
      rw [ha]
    · rw [additive_power,ite_eq_right h,zero_mul]
      by_contra hn
      have := (pow_weight r p.1 (left_ne_zero_of_mul hn)).1
      have := (coeff_weight p.2 (right_ne_zero_of_mul hn)).1
      omega

abbrev Ternary := MvPowerSeries (Fin 3) Ring

def triple (x y z : Fin 3) (a b c : ℕ) := single x a + single y b + single z c

theorem coeff_pair {σ : Type} [DecidableEq σ] (x y : σ) (hxy : x ≠ y) (F : Binary A) (e : σ →₀ ℕ) :
    coeff e (F.subst (S := A) ![X x,X y]) =
      if e = single x (e x) + single y (e y) then coeff (exponent (e x) (e y)) F else 0 := by
  rw [coeff_subst HasSubst.X_X, finsum_eq_single _ (exponent (e x) (e y))]
  · rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, exponent_zero, exponent_one,
      X_pow_eq, monomial_mul_monomial, coeff_monomial, smul_eq_mul]
    split <;> simp
  intro s hs
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, X_pow_eq, monomial_mul_monomial,
    coeff_monomial]
  rw [ite_eq_right, smul_zero]
  intro he
  apply hs
  rw [he]
  simp [hxy,Ne.symm hxy,exponent_eta]

def embedded (x y : Fin 3) : Ternary := universalSeries.subst ![X x,X y]

theorem coeff_embedded (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a b c r s : ℕ) :
    coeff (triple x y z a b c) (embedded x y ^ r * X z ^ s) =
      if s = c then coeff (exponent a b) (universalSeries ^ r) else 0 := by
  unfold embedded triple
  rw [← subst_pow HasSubst.X_X, X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases h : s = c
  · subst s
    rw [ite_eq_left le_add_self,add_tsub_cancel_right,coeff_pair x y hxy]
    simp [hxy,Ne.symm hxy]
  rw [ite_eq_right h]
  split
  · next hs =>
      rw [coeff_pair x y hxy,ite_eq_right]
      intro he
      have hz := congrArg (fun t : Fin 3 →₀ ℕ => t z) he
      rw [Finsupp.single_le_iff] at hs
      simp [Finsupp.single_apply,hxz,hyz] at hz hs
      omega
  · rfl

theorem universal_law : IsLaw universalSeries := by
  apply (universal _).mpr
  refine ⟨RingHom.id _, by rfl, ?_⟩
  intro f hf
  apply universal_ext
  rw [hf,map_id]
  rfl

theorem universal_swap :
    universalSeries.subst (S := Ring) ![X (1 : Fin 2),X 0] = universalSeries := by
  ext e
  rw [coeff_pair _ _ (by decide),add_comm (single 1 _)]
  change (if e = exponent (e 0) (e 1) then _ else _) = _
  rw [ite_eq_left (exponent_eta e).symm, universal_law.2.1, exponent_eta]

theorem swap_subst (A B : Ternary) (h : HasSubst ![A,B]) :
    universalSeries.subst ![A,B] = universalSeries.subst ![B,A] := by
  conv => lhs; arg 2; rw [← universal_swap]
  rw [subst_comp_subst_apply HasSubst.X_X h]
  congr 1
  funext i
  fin_cases i <;> simp [subst_X h]

theorem universal_constant : constantCoeff universalSeries = 0 := by
  rw [universalSeries,constantCoeff_map,series_zero,map_zero]

theorem outer_term {a b c i : ℕ} (hab : 0 < a+b) (hc : 0 < c) (hi : a+b+c = i+1)
    (r : ℕ) (hr : r ≠ a+b) :
    coefficient r c * coeff (exponent a b) (universalSeries ^ r) ∈ products i := by
  by_cases h : coeff (exponent a b) (universalSeries ^ r) = 0
  · rw [h,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨hle,hm⟩ := pow_weight r _ h
  rw [degree_two,exponent_zero,exponent_one] at hle hm
  have hr0 : 0 < r := by
    by_contra! hn
    have hn' : exponent a b ≠ 0 := by
      intro he
      have := congrArg degree he
      rw [degree_two,exponent_zero,exponent_one,map_zero] at this
      omega
    simp [Nat.eq_zero_of_le_zero hn,coeff_one,hn'] at h
  have hrc : coefficient r c ∈ weightPiece (r+c-1) := by
    have ht := layer_mem (i := r+c-1) hr0 (by omega)
    unfold layer at ht
    rwa [show r+c-1+1-r = c by omega] at ht
  exact Submodule.subset_span ⟨r+c-1,a+b-r,by omega,by omega,by omega,_,hrc,_,hm,rfl⟩

theorem outer_coeff (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a b c i : ℕ} (hab : 0 < a+b) (hc : 0 < c) (hi : a+b+c = i+1) :
    (products i).mkQ (coeff (triple x y z a b c)
      (universalSeries.subst ![embedded x y, X z])) =
      (a+b).choose a • (products i).mkQ (coefficient (a+b) c) := by
  have h : HasSubst ![embedded x y, X z] :=
    HasSubst.cons_subst_zero_left x y z universal_constant
  rw [coeff_subst h]
  change (products i).mkQ.toAddMonoidHom _ = _
  rw [AddMonoidHom.map_finsum _ (coeff_subst_finite h _ _),
    finsum_eq_single _ (exponent (a+b) c)]
  · rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, universal_coeff, exponent_zero,
      exponent_one, coeff_embedded x y z hxy hxz hyz, ↓reduceIte, smul_eq_mul]
    rw [leading_power _ _ (by rw [degree_two,exponent_zero,exponent_one]),exponent_zero,
      ← nsmul_eq_mul', map_nsmul]
    rfl
  intro e he
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, universal_coeff,
    coeff_embedded x y z hxy hxz hyz, smul_eq_mul]
  split
  · next hs =>
      rw [hs]
      apply (Submodule.Quotient.mk_eq_zero (products i)).mpr
      apply outer_term hab hc hi
      intro hr
      apply he
      rw [← hr,← hs,exponent_eta]
  · rw [mul_zero,map_zero]

theorem coefficient_symm (a b : ℕ) : coefficient a b = coefficient b a := by
  simpa only [universal_coeff,exponent_zero,exponent_one] using universal_law.2.1 a b

theorem layer_cocycle (i : ℕ) :
    IsCocycle (i+1) (fun k => (products i).mkQ (layer i k)) := by
  constructor
  · intro k hk hki
    simp only [layer]
    rw [show i+1-(i+1-k) = k by omega,coefficient_symm]
  intro a b ha hab hb
  have hl := outer_coeff 0 1 2 (by decide) (by decide) (by decide)
    (a := a) (b := b-a) (c := i+1-b) (i := i) (by omega) (by omega) (by omega)
  have hr := outer_coeff 1 2 0 (by decide) (by decide) (by decide)
    (a := b-a) (b := i+1-b) (c := a) (i := i) (by omega) ha (by omega)
  have hass : universalSeries.subst ![embedded 0 1,X 2] =
      universalSeries.subst ![embedded 1 2,X 0] :=
    universal_law.2.2.trans (swap_subst _ _
      (HasSubst.cons_subst_zero_right 0 1 2 universal_constant))
  rw [hass,show a+(b-a) = b by omega] at hl
  rw [show b-a+(i+1-b) = i+1-a by omega,coefficient_symm] at hr
  unfold layer
  rw [← hl, ← hr]
  simp only [triple, add_assoc, add_comm]

theorem cyclic (i : ℕ) (hi : 0 < i) :
    ∃ g ∈ weightPiece i,
      (∀ k, 0 < k → k < i+1 →
        layer i k - ((i+1).choose k / d i) • g ∈ products i) ∧
      ∀ x ∈ weightPiece i, ∃ n : ℤ, x - n • g ∈ products i :=
  cyclic_of_cocycle hi (layer_cocycle i)

abbrev QPoly := Coordinates ℚ
theorem log_zero : PowerSeries.constantCoeff logarithm = 0 := by
  rw [logarithm,PowerSeries.constantCoeff_mk]
theorem log_unit : IsUnit (PowerSeries.coeff 1 logarithm) := by
  simp [logarithm]
def exponential := logarithm.substInvOfIsUnit log_unit
theorem exp_zero : PowerSeries.constantCoeff exponential = 0 :=
  PowerSeries.constantCoeff_substInvOfIsUnit _ _

variable {σ : Type}
def logAdd (x y : MvPowerSeries σ QPoly) :=
  exponential.subst (logarithm.subst x + logarithm.subst y)

theorem log_sum_zero {x y : MvPowerSeries σ QPoly}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    constantCoeff (logarithm.subst x + logarithm.subst y) = 0 := by
  rw [map_add,PowerSeries.constantCoeff_subst_eq_zero hx _ log_zero,
    PowerSeries.constantCoeff_subst_eq_zero hy _ log_zero,zero_add]

theorem logAdd_zero {x y : MvPowerSeries σ QPoly}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    constantCoeff (logAdd x y) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (log_sum_zero hx hy) _ exp_zero

theorem logAdd_log {x y : MvPowerSeries σ QPoly}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    logarithm.subst (logAdd x y) = logarithm.subst x + logarithm.subst y := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (log_sum_zero hx hy)
  unfold logAdd exponential
  rw [← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit logarithm log_unit) hs,
    PowerSeries.subst_substInvOfIsUnit_right _ log_zero,PowerSeries.subst_X hs]

def rationalLaw : Binary QPoly := logAdd (X 0) (X 1)

theorem subst_ps {τ : Type} (P : PowerSeries QPoly) {x : MvPowerSeries σ QPoly}
    (hx : constantCoeff x = 0) {v : σ → MvPowerSeries τ QPoly} (hv : HasSubst v) :
    subst v (P.subst x) = P.subst (subst v x) := by
  unfold PowerSeries.subst
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hx).const hv]

theorem rationalLaw_subst {x y : MvPowerSeries σ QPoly} (h : HasSubst ![x,y]) :
    rationalLaw.subst ![x,y] = logAdd x y := by
  unfold rationalLaw logAdd
  rw [subst_ps _ (log_sum_zero (constantCoeff_X _) (constantCoeff_X _)) h,
    subst_add h, subst_ps _ (constantCoeff_X _) h, subst_ps _ (constantCoeff_X _) h,
    subst_X h, subst_X h]
  rfl

theorem axis_subst (F : Binary A) (i : ℕ) :
    coeff (exponent i 0) (F.subst (S := A) ![X (0 : Fin 2),0]) =
      coeff (exponent i 0) F := by
  rw [coeff_subst HasSubst.X_zero, finsum_eq_single _ (exponent i 0)]
  · rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp [coeff_X_pow,exponent]
  intro e he
  rw [Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  by_cases h : e 1 = 0
  · have hn : i ≠ e 0 := by
      intro hi
      exact he (by rw [hi,← h,exponent_eta])
    simp [h, coeff_X_pow,exponent,(Finsupp.single_injective _).eq_iff, hn]
  · simp [zero_pow h]

theorem rationalLaw_isLaw : IsLaw rationalLaw := by
  have h0 : constantCoeff rationalLaw = 0 := logAdd_zero (constantCoeff_X _) (constantCoeff_X _)
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [← axis_subst, rationalLaw_subst HasSubst.X_zero, logAdd,
      PowerSeries.subst_zero_of_constantCoeff_zero log_zero,add_zero,
      ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero log_zero)
        (PowerSeries.HasSubst.X _), exponential,
      PowerSeries.subst_substInvOfIsUnit_left _ log_zero,PowerSeries.subst_X (.X _)]
    simp [exponent,X,coeff_monomial,(Finsupp.single_injective _).eq_iff]
  · intro i j
    have h := rationalLaw_subst (HasSubst.X_X (i := (1 : Fin 2)) (j := 0))
    rw [logAdd,add_comm] at h
    change _ = rationalLaw at h
    have he := congrArg (coeff (exponent i j)) h
    rw [coeff_pair _ _ (by decide),exponent_one,exponent_zero,add_comm (single 1 _),
      exponent,ite_eq_left rfl] at he
    exact he.symm
  · rw [rationalLaw_subst (HasSubst.cons_subst_zero_left _ _ _ h0),
      rationalLaw_subst (HasSubst.cons_subst_zero_right _ _ _ h0),
      rationalLaw_subst HasSubst.X_X,rationalLaw_subst HasSubst.X_X]
    have h (x y : Fin 3) := logAdd_log (constantCoeff_X (R := QPoly) x) (constantCoeff_X y)
    unfold logAdd at h ⊢
    rw [h,h,add_assoc]

def chart : Ring →+* QPoly := ((universal rationalLaw).mp rationalLaw_isLaw).choose

theorem chart_series : map chart universalSeries = rationalLaw :=
  ((universal rationalLaw).mp rationalLaw_isLaw).choose_spec.1

theorem chart_log : logarithm.subst (map chart universalSeries) =
    logarithm.subst (X (0 : Fin 2)) + logarithm.subst (X (1 : Fin 2)) := by
  rw [chart_series]
  exact logAdd_log (constantCoeff_X _) (constantCoeff_X _)

def correction (k r : ℕ) : QPoly :=
  MvPolynomial.X r * chart (coeff (exponent 1 (k+1)) (universalSeries ^ (r+2)))

theorem log_relation (k : ℕ) :
    chart (layer (k+1) 1) + (∑ r ∈ Finset.range k, correction k r) +
      MvPolynomial.X k * (↑(k+2) : QPoly) = 0 := by
  have he : degree (exponent 1 (k+1)) = k+2 := by
    rw [degree_two,exponent_zero,exponent_one]; omega
  have h := congrArg (coeff (exponent 1 (k+1))) chart_log
  have hz : constantCoeff (map chart universalSeries) = 0 := by
    rw [constantCoeff_map,universal_constant,map_zero]
  rw [map_add,PowerSeries.coeff_subst_single,PowerSeries.coeff_subst_single,
    ite_eq_right (by intro hh; simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 1) hh),
    ite_eq_right (by intro hh; simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) hh),
    zero_add,PowerSeries.coeff_subst (.of_constantCoeff_zero hz)] at h
  simp only [← map_pow,coeff_map,smul_eq_mul] at h
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k+3)) ?_] at h
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ'] at h
    simp only [logarithm,PowerSeries.coeff_mk,zero_mul,one_mul,zero_add,pow_one,
      universal_coeff,exponent_zero,exponent_one,add_zero,leading_power _ _ he,
      Nat.choose_one_right,map_natCast] at h
    unfold correction layer
    simp only [Nat.add_sub_cancel]
    simpa only [add_comm (chart _),Nat.reduceAdd,Nat.cast_add,Nat.cast_ofNat] using h
  · intro r hr
    rw [Finset.mem_coe,Finset.mem_range]
    by_contra! hnr
    have h0 : coeff (exponent 1 (k+1)) (universalSeries ^ r) = 0 := by
      by_contra hn
      have := (pow_weight r _ hn).1
      omega
    exact hr (by simp [h0])

def gen (k : ℕ) : Ring := -(cyclic (k+1) k.succ_pos).choose

theorem gen_mem (k : ℕ) : gen k ∈ weightPiece (k+1) :=
  (weightPiece _).neg_mem (cyclic _ k.succ_pos).choose_spec.1

theorem decompose (k : ℕ) {x : Ring} (hx : x ∈ weightPiece (k+1)) :
    ∃ n : ℤ, x - n • gen k ∈ products (k+1) := by
  obtain ⟨n,hn⟩ := (cyclic _ k.succ_pos).choose_spec.2.2 x hx
  exact ⟨-n,by simpa [gen] using hn⟩

theorem products_le {i : ℕ} {T : Submodule ℤ Ring}
    (h : ∀ a b : ℕ, 0 < a → 0 < b → a+b = i →
      ∀ x ∈ weightPiece a, ∀ y ∈ weightPiece b, x*y ∈ T) :
    products i ≤ T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,ha,hb,hi,x,hx,y,hy,rfl⟩
  exact h a b ha hb hi x hx y hy

theorem piece_le {k : ℕ} {T : Submodule ℤ Ring}
    (hp : products (k+1) ≤ T) (hg : gen k ∈ T) : weightPiece (k+1) ≤ T := by
  intro x hx
  obtain ⟨n,hn⟩ := decompose k hx
  exact (sub_add_cancel x (n • gen k)) ▸ T.add_mem (hp hn) (T.smul_mem n hg)

theorem correction_mem {k r : ℕ} (hr : r < k) :
    coeff (exponent 1 (k+1)) (universalSeries ^ (r+2)) ∈ weightPiece (k-r) := by
  by_cases h : coeff (exponent 1 (k+1)) (universalSeries ^ (r+2)) = 0
  · rw [h]; exact Submodule.zero_mem _
  have hm := (pow_weight _ _ h).2
  rwa [degree_two,exponent_zero,exponent_one,show 1+(k+1)-(r+2) = k-r by omega] at hm

def delta (k : ℕ) : QPoly := chart (gen k) - d (k+1) • MvPolynomial.X k

theorem delta_mem (k : ℕ) (S : Submodule ℚ QPoly)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → a+b = k+1 →
      ∀ x ∈ weightPiece a, ∀ y ∈ weightPiece b, chart x * chart y ∈ S)
    (hc : ∀ r, r < k → ∀ y ∈ weightPiece (k-r), MvPolynomial.X r * chart y ∈ S) :
    delta k ∈ S := by
  let n := (k+2) / d (k+1)
  have hd : d (k+1) * n = k+2 := by
    apply Nat.mul_div_cancel'
    have hdv : d (k+1) ∣ (k+2).choose 1 := by
      rw [← gcdChoose _ k.succ_pos]
      exact Finset.gcd_dvd (s := Finset.Icc 1 (k+1)) (f := Nat.choose (k+2)) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
    simpa using hdv
  have hn : n ≠ 0 := by intro h; rw [h,mul_zero] at hd; omega
  have ht : products (k+1) ≤ ((S.restrictScalars ℤ).comap chart.toIntLinearMap) := by
    apply products_le
    intro a b ha hb hi x hx y hy
    change chart (x*y) ∈ S
    rw [map_mul]
    exact hp a b ha hb hi x hx y hy
  have hu := (cyclic _ k.succ_pos).choose_spec.2.1 1 (by omega) (by omega)
  rw [Nat.choose_one_right] at hu
  have hv : chart (layer (k+1) 1 + n • gen k) ∈ S := by
    apply ht
    simpa only [gen,n,smul_neg,sub_eq_add_neg] using hu
  have hw : (∑ r ∈ Finset.range k, correction k r) ∈ S :=
    S.sum_mem fun r hr => hc r (Finset.mem_range.mp hr) _ (correction_mem (Finset.mem_range.mp hr))
  apply (S.smul_mem_iff (show (n : ℚ) ≠ 0 by exact_mod_cast hn)).mp
  rw [Nat.cast_smul_eq_nsmul,delta,smul_sub,← mul_smul,mul_comm n,hd]
  rw [map_add,map_nsmul] at hv
  have he := log_relation k
  rw [← nsmul_eq_mul'] at he
  have eq : n • chart (gen k) - (k+2) • (MvPolynomial.X k : QPoly) =
      chart (layer (k+1) 1) + n • chart (gen k) + ∑ r ∈ Finset.range k, correction k r := by
    rw [sub_eq_add_neg,← eq_neg_of_add_eq_zero_left he]; abel
  rw [eq]
  exact S.add_mem hv hw

theorem chart_mem (S : ℕ → Submodule ℚ QPoly) (m : ℕ)
    (hx : ∀ r < m, MvPolynomial.X r ∈ S (r+1))
    (hm : ∀ a b, 0 < a → 0 < b → ∀ x ∈ S a, ∀ y ∈ S b, x*y ∈ S (a+b))
    (i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    ∀ x ∈ weightPiece i, chart x ∈ S i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => omega
    | succ k =>
      have hp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (he : a+b = k+1)
          (x : Ring) (hx' : x ∈ weightPiece a) (y : Ring) (hy : y ∈ weightPiece b) :
          chart x * chart y ∈ S (k+1) := by
        rw [← he]
        exact hm _ _ ha hb _ (ih a (by omega) ha (by omega) x hx') _
          (ih b (by omega) hb (by omega) y hy)
      have hd : delta k ∈ S (k+1) := by
        apply delta_mem _ _ hp
        intro r hr y hy
        have ht := hm _ _ (Nat.succ_pos r) (show 0 < k-r by omega)
          _ (hx r (by omega)) _ (ih (k-r) (by omega) (by omega) (by omega) y hy)
        rwa [show r+1+(k-r) = k+1 by omega] at ht
      change weightPiece (k+1) ≤ ((S (k+1)).restrictScalars ℤ).comap chart.toIntLinearMap
      apply piece_le
      · apply products_le
        intro a b ha hb he x hx' y hy
        change chart (x*y) ∈ S (k+1)
        rw [map_mul]
        exact hp a b ha hb he x hx' y hy
      · change chart (gen k) ∈ S (k+1)
        unfold delta at hd
        simpa using (S (k+1)).add_mem hd
          ((S (k+1)).toAddSubmonoid.nsmul_mem (hx k (by omega)) (d (k+1)))

def aug : Ideal QPoly := Ideal.span (Set.range MvPolynomial.X)

theorem augX (k : ℕ) : MvPolynomial.X k ∈ aug := Ideal.subset_span ⟨k,rfl⟩

theorem chart_aug (i : ℕ) (hi : 0 < i) :
    ∀ x ∈ weightPiece i, chart x ∈ aug :=
  chart_mem (fun _ => aug.restrictScalars ℚ) i (fun r _ => augX r)
    (fun _ _ _ _ _ _ _ hy => aug.mul_mem_left _ hy) i hi le_rfl

theorem delta_products (k : ℕ) : delta k ∈ rationalProducts := by
  change delta k ∈ ((aug^2 : Ideal QPoly).restrictScalars ℚ)
  rw [sq]
  exact delta_mem _ _
    (fun a b ha hb _ x hx y hy =>
      Ideal.mul_mem_mul (chart_aug a ha x hx) (chart_aug b hb y hy))
    (fun r hr y hy => Ideal.mul_mem_mul (augX r) (chart_aug _ (by omega) y hy))

theorem triangular (k : ℕ) (f g : QPoly →ₐ[ℚ] QPoly)
    (h : ∀ r < k, f (MvPolynomial.X r) = g (MvPolynomial.X r)) :
    f (delta k) = g (delta k) := by
  let S := LinearMap.ker (f.toLinearMap - g.toLinearMap)
  have mem (p : QPoly) : p ∈ S ↔ f p = g p := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have hh (i : ℕ) (hi : 0 < i) (hik : i ≤ k) :
      ∀ x ∈ weightPiece i, chart x ∈ S := by
    apply chart_mem (fun _ => S) k (fun r hr => (mem _).mpr (h r hr)) _ i hi hik
    intro a b _ _ x hx y hy
    rw [mem,map_mul,map_mul,(mem _).mp hx,(mem _).mp hy]
  apply (mem _).mp
  apply delta_mem
  · intro a b ha hb he x hx y hy
    rw [mem,map_mul,map_mul,(mem _).mp (hh a ha (by omega) x hx),
      (mem _).mp (hh b hb (by omega) y hy)]
  · intro r hr y hy
    rw [mem,map_mul,map_mul,h r hr,(mem _).mp (hh _ (by omega) (by omega) y hy)]

theorem d_ne (i : ℕ) : (d i : ℚ) ≠ 0 := by
  have hd : 0 < d i := by unfold d; split; exact Nat.minFac_pos _; exact Nat.one_pos
  exact_mod_cast hd.ne'

def forward : QPoly →ₐ[ℚ] QPoly := MvPolynomial.aeval (fun k => chart (gen k))

def undo (k : ℕ) : QPoly :=
  (d (k+1) : ℚ)⁻¹ • (MvPolynomial.X k -
    MvPolynomial.aeval (fun r => if _h : r < k then undo r else 0) (delta k))
termination_by k

def backward : QPoly →ₐ[ℚ] QPoly := MvPolynomial.aeval undo

theorem forward_X (k : ℕ) : forward (MvPolynomial.X k) =
    delta k + (d (k+1) : ℚ) • MvPolynomial.X k := by
  rw [forward,MvPolynomial.aeval_X,delta,Nat.cast_smul_eq_nsmul,sub_add_cancel]

theorem backward_X (k : ℕ) : backward (MvPolynomial.X k) =
    (d (k+1) : ℚ)⁻¹ • (MvPolynomial.X k - backward (delta k)) := by
  rw [backward,MvPolynomial.aeval_X,undo]
  congr 2
  apply triangular
  intro r hr
  simp [hr]

theorem backward_forward : backward.comp forward = AlgHom.id ℚ QPoly := by
  ext k
  rw [AlgHom.comp_apply,forward_X,map_add,map_smul,backward_X,smul_inv_smul₀ (d_ne _)]
  simp

theorem forward_backward : forward.comp backward = AlgHom.id ℚ QPoly := by
  ext1 k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ht := triangular k (forward.comp backward) (AlgHom.id ℚ QPoly) ih
    rw [AlgHom.comp_apply,AlgHom.id_apply] at ht
    rw [AlgHom.comp_apply,backward_X,map_smul,map_sub,ht,forward_X,add_sub_cancel_left,
      inv_smul_smul₀ (d_ne _),AlgHom.id_apply]

abbrev ZPoly := Coordinates ℤ
def integral : ZPoly →+* Ring := MvPolynomial.eval₂Hom (Int.castRingHom Ring) gen
def includeZ : ZPoly →+* QPoly := MvPolynomial.map (Int.castRingHom ℚ)

theorem integral_X (k : ℕ) : integral (MvPolynomial.X k) = gen k :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem comparison : chart.comp integral = forward.toRingHom.comp includeZ := by
  apply MvPolynomial.ringHom_ext
  · intro n
    rw [show (MvPolynomial.C n : ZPoly) = n from map_intCast _ _,map_intCast,map_intCast]
  · intro k
    simp [integral_X,includeZ,forward]

theorem comparison_apply (p : ZPoly) : chart (integral p) = forward (includeZ p) :=
  DFunLike.congr_fun comparison p

theorem composite_injective : Function.Injective (fun p => chart (integral p)) := by
  intro p q hp
  have he := congrArg backward hp
  change backward (chart (integral p)) = backward (chart (integral q)) at he
  rw [comparison_apply,comparison_apply,← AlgHom.comp_apply,← AlgHom.comp_apply,
    backward_forward] at he
  exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective he

theorem integral_injective : Function.Injective integral :=
  fun _ _ h => composite_injective (congrArg chart h)

def lifts (i : ℕ) : Submodule ℤ Ring :=
  (MvPolynomial.weightedHomogeneousSubmodule ℤ Nat.succ i).map integral.toIntLinearMap

theorem piece_lifts (i : ℕ) (hi : 0 < i) : weightPiece i ≤ lifts i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => omega
    | succ k =>
      apply piece_le
      · apply products_le
        intro a b ha hb he x hx y hy
        obtain ⟨p,hp,rfl⟩ := ih a (by omega) ha hx
        obtain ⟨q,hq,rfl⟩ := ih b (by omega) hb hy
        rw [← he]
        exact ⟨p*q, MvPolynomial.IsWeightedHomogeneous.mul hp hq,map_mul integral _ _⟩
      · exact ⟨_, MvPolynomial.isWeightedHomogeneous_X ℤ Nat.succ k,integral_X k⟩

theorem integral_surjective : Function.Surjective integral := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C n =>
    exact ⟨n,by rw [show (MvPolynomial.C n : Free) = n from map_intCast _ _,
      map_intCast,map_intCast]⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    exact ⟨s+t,by rw [map_add,hs,ht,map_add]⟩
  | mul_X p k hp =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,_,ht⟩ := piece_lifts _ (Nat.succ_pos _) (variable_mem k)
    change integral t = _ at ht
    exact ⟨s*t,by rw [map_mul,hs,ht,map_mul]⟩

theorem weight_zero {x : Ring} (hx : x ∈ weightPiece 0) : ∃ n : ℤ, x = n := by
  obtain ⟨p,hp,rfl⟩ := hx
  change p.IsWeightedHomogeneous weight 0 at hp
  change ∃ n : ℤ, Ideal.Quotient.mk relations p = n
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨n+m,by rw [map_add,hn,hm,Int.cast_add]⟩
  | monomial s z hs =>
    have h : s = 0 := by
      by_contra hn
      exact (positive_weight hn).ne' hs
    exact ⟨z,by rw [h,MvPolynomial.monomial_zero',
      show (MvPolynomial.C z : Free) = z from map_intCast _ _, map_intCast]⟩

theorem monomial_mem (s : ℕ →₀ ℕ) (z : ℤ) :
    integral (MvPolynomial.monomial s z) ∈ weightPiece (Finsupp.weight Nat.succ s) := by
  induction s using Finsupp.induction₂ with
  | zero =>
    rw [MvPolynomial.monomial_zero', show (MvPolynomial.C z : ZPoly) = z from
      map_intCast _ _,map_intCast,map_zero]
    simpa using (weightPiece 0).smul_mem z weight_one
  | add_single k n s _ _ ih =>
    rw [MvPolynomial.monomial_add_single,map_mul,map_pow,integral_X,map_add,Finsupp.weight_single]
    apply weight_mul ih
    clear ‹n ≠ 0›
    induction n with
    | zero => simpa using weight_one
    | succ n ihn =>
      rw [pow_succ,succ_nsmul]
      exact weight_mul ihn (gen_mem _)

theorem integral_mem {i : ℕ} {p : ZPoly} (hp : p.IsWeightedHomogeneous Nat.succ i) :
    integral p ∈ weightPiece i := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial s z hs => rw [← hs]; exact monomial_mem _ _

def presentationEquiv : ZPoly ≃+* Ring :=
  RingEquiv.ofBijective integral ⟨integral_injective,integral_surjective⟩

theorem graded (i : ℕ) (x : Ring) :
    x ∈ weightPiece i ↔ (presentationEquiv.symm x).IsWeightedHomogeneous Nat.succ i := by
  constructor
  · intro hx
    by_cases hi : 0 < i
    · obtain ⟨p,hp,he⟩ := piece_lifts i hi hx
      change presentationEquiv p = x at he
      rw [← he,RingEquiv.symm_apply_apply]
      exact hp
    · have hi' : i = 0 := by omega
      subst i
      obtain ⟨z,rfl⟩ := weight_zero hx
      rw [map_intCast,← show (MvPolynomial.C z : ZPoly) = z from map_intCast _ _]
      exact MvPolynomial.isWeightedHomogeneous_C _ _
  · intro h
    have ht := integral_mem h
    change presentationEquiv (presentationEquiv.symm x) ∈ _ at ht
    rwa [RingEquiv.apply_symm_apply] at ht

theorem clear_den (p : QPoly) : ∃ n : ℕ, 0 < n ∧ ∃ q, includeZ q = n • p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,a.den_pos,MvPolynomial.C a.num,?_⟩
    rw [includeZ,MvPolynomial.map_C,Int.coe_castRingHom]
    dsimp only
    rw [← a.den_mul_eq_num,
      map_mul,map_natCast,nsmul_eq_mul]
  | add p q hp hq =>
    obtain ⟨n,hn,s,hs⟩ := hp
    obtain ⟨m,hm,t,ht⟩ := hq
    refine ⟨n*m,Nat.mul_pos hn hm,m • s + n • t,?_⟩
    rw [map_add,map_nsmul,map_nsmul,hs,ht,← mul_smul,← mul_smul,mul_comm m n,smul_add]
  | mul_X p k hp =>
    obtain ⟨n,hn,s,hs⟩ := hp
    refine ⟨n,hn,s * MvPolynomial.X k,?_⟩
    rw [map_mul,hs,show includeZ (MvPolynomial.X k) = MvPolynomial.X k from
      MvPolynomial.map_X _ _,smul_mul_assoc]

theorem chart_spec : IsLogChart chart := by
  refine ⟨?_,?_,?_,chart_log⟩
  · intro x y h
    obtain ⟨p,rfl⟩ := integral_surjective x
    obtain ⟨q,rfl⟩ := integral_surjective y
    exact congrArg integral (composite_injective h)
  · intro p
    obtain ⟨n,hn,q,hq⟩ := clear_den (backward p)
    refine ⟨n,hn,integral q,?_⟩
    rw [comparison_apply,hq,map_nsmul,← AlgHom.comp_apply,forward_backward,AlgHom.id_apply]
  · intro i x hx
    by_cases hi : 0 < i
    · exact chart_mem (MvPolynomial.weightedHomogeneousSubmodule ℚ Nat.succ) i
        (fun r _ => MvPolynomial.isWeightedHomogeneous_X ℚ Nat.succ r)
        (fun _ _ _ _ _ hp _ hq => MvPolynomial.IsWeightedHomogeneous.mul hp hq)
        i hi le_rfl x hx
    · have : i = 0 := by omega
      subst i
      obtain ⟨z,rfl⟩ := weight_zero hx
      rw [map_intCast,← show (MvPolynomial.C (z : ℚ) : QPoly) = z from map_intCast _ _]
      exact MvPolynomial.isWeightedHomogeneous_C _ _

theorem polynomial : polynomialType :=
  ⟨chart,chart_spec,presentationEquiv,graded,fun k => by
    rw [show presentationEquiv (MvPolynomial.X k) = gen k from integral_X k]
    exact delta_products k⟩

def linearCoeff (k : ℕ) : Ring →ₗ[ℤ] ℤ :=
  (MvPolynomial.lcoeff ℤ (single k 1)).comp presentationEquiv.symm.toAddEquiv.toAddMonoidHom.toIntLinearMap

theorem linearCoeff_gen (k : ℕ) : linearCoeff k (gen k) = 1 := by
  change (presentationEquiv.symm (gen k)).coeff (single k 1) = 1
  rw [← show presentationEquiv (MvPolynomial.X k) = gen k from integral_X k,
    RingEquiv.symm_apply_apply, MvPolynomial.coeff_X_same]

theorem products_ker (k : ℕ) : products (k+1) ≤ LinearMap.ker (linearCoeff k) := by
  apply products_le
  intro a b ha hb _ x hx y hy
  change (presentationEquiv.symm (x*y)).coeff (single k 1) = 0
  rw [map_mul,MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have h := congrArg degree (Finset.mem_antidiagonal.mp hp)
  rw [map_add,Finsupp.degree_single] at h
  rcases (show degree p.1 = 0 ∨ degree p.2 = 0 by omega) with he|he
  · rw [(Finsupp.degree_eq_zero_iff _).mp he]
    apply mul_eq_zero_of_left
    by_contra hn
    have ht := (graded _ _).mp hx hn
    rw [map_zero] at ht
    omega
  · rw [(Finsupp.degree_eq_zero_iff _).mp he]
    apply mul_eq_zero_of_right
    by_contra hn
    have ht := (graded _ _).mp hy hn
    rw [map_zero] at ht
    omega

theorem indecomposable : indecomposableType := by
  intro i hi
  cases i with
  | zero => omega
  | succ k =>
    refine ⟨gen k, gen_mem k, ?_⟩
    intro x hx
    obtain ⟨n,hn⟩ := decompose k hx
    have unique (m : ℤ) (hm : x - m • gen k ∈ products (k+1)) :
        linearCoeff k x = m := by
      have ht := LinearMap.mem_ker.mp (products_ker k hm)
      rw [map_sub,map_smul,linearCoeff_gen,smul_eq_mul,mul_one,sub_eq_zero] at ht
      exact ht
    exact ⟨n,hn,fun m hm => (unique m hm).symm.trans (unique n hn)⟩

end IndexGeometry.TOP05.Lazard
