import Mathlib.RingTheory.Nullstellensatz
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ComparePolynomialLocalCompletions
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.PolynomialOverCompleteGRing
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.FinitePowerSeriesNormalization
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.DerivationHypersurface
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.FlatLocalRegularity
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Flat.Localization
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleCharts
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import Mathlib.RingTheory.AdicCompletion.LocalRing

open IsLocalRing GeoVolumeTwo.DoubleEquation
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.DoubleCharts
variable {k : Type u} [Field k]

open MvPolynomial in
theorem coordinates : Specs.GeoVolumeTwo.DoubleCharts.coordinates.{u} := by
  intro k _ Q h
  change Q ∈ homogeneousSubmodule _ _ 2 at h
  rw [← homogeneousSubmodule_one_pow, pow_two, homogeneousSubmodule_one_eq_span_X,
    Submodule.span_mul_span] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    fin_cases i <;> fin_cases j
    · use ⟨1,0,0,0,0,0⟩
      simp [Quad.series, Quad.val, pow_two]
    · use ⟨0,1,0,0,0,0⟩
      simp [Quad.series, Quad.val]
    · use ⟨0,0,1,0,0,0⟩
      simp [Quad.series, Quad.val]
    · use ⟨0,1,0,0,0,0⟩
      simp [Quad.series, Quad.val, mul_comm]
      ring
    · use ⟨0,0,0,1,0,0⟩
      simp [Quad.series, Quad.val, pow_two]
    · use ⟨0,0,0,0,1,0⟩
      simp [Quad.series, Quad.val]
    · use ⟨0,0,1,0,0,0⟩
      simp [Quad.series, Quad.val, mul_comm]
    · use ⟨0,0,0,0,1,0⟩
      simp [Quad.series, Quad.val, mul_comm]
    · use ⟨0,0,0,0,0,1⟩
      simp [Quad.series, Quad.val, pow_two]
  | zero => exact ⟨⟨0,0,0,0,0,0⟩, by simp [Quad.series, Quad.val]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    refine ⟨⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.l+q.l⟩,?_⟩
    rw [coe_add, hp,hq]
    simp only [Quad.series, Quad.val, map_add]
    ring
  | smul a x _ hx =>
    obtain ⟨p,hp⟩ := hx
    refine ⟨⟨a*p.a,a*p.b,a*p.c,a*p.d,a*p.e,a*p.l⟩,?_⟩
    rw [smul_eq_C_mul, coe_mul, coe_C, hp]
    simp only [Quad.series, Quad.val, map_mul]
    ring

open AdicCompletion in
theorem completion : Specs.GeoVolumeTwo.DoubleCharts.completion.{u} := by
  intro A _ _ B _ _ P h n
  let D := B ⧸ P ^ n
  let T := D ⊗[A] Hat A
  let j := algebraMap D T
  let i : Hat A →ₐ[A] T := Algebra.TensorProduct.includeRight
  have hz (a : A) (ha : a ∈ maximalIdeal A ^ n) : algebraMap A D a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hh := Ideal.mem_map_of_mem (algebraMap A B) ha
    rw [Ideal.map_pow] at hh
    exact Ideal.pow_right_mono h n hh
  let e := (Ideal.Quotient.liftₐ (maximalIdeal A ^ n) (Algebra.ofId A D) hz).comp
    (evalₐ (maximalIdeal A) n)
  let f := AlgHom.liftEquiv A D (Hat A) D e
  refine ⟨Function.LeftInverse.injective (g := f) (fun x => by simpa using f.commutes x), ?_⟩
  have hi : (maximalIdeal A ^ n).map (algebraMap A (Hat A)) ≤ RingHom.ker i := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change i (algebraMap A (Hat A) a) = 0
    rw [i.commutes, IsScalarTower.algebraMap_apply A D T, hz a ha, _root_.map_zero]
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add j a b⟩
  | tmul x y =>
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (y.1 n)
    have hy : y - algebraMap A (Hat A) a ∈ (maximalIdeal A ^ n).map (algebraMap A (Hat A)) := by
      rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
        pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
        LinearMap.mem_ker, AdicCompletion.algebraMap_apply]
      simpa [AdicCompletion.eval, sub_eq_zero] using ha.symm
    have he := RingHom.mem_ker.mp (hi hy)
    rw [map_sub, sub_eq_zero, i.commutes, IsScalarTower.algebraMap_apply A D T] at he
    refine ⟨x * algebraMap A D a, ?_⟩
    change j _ = _
    rw [map_mul, ← show i y = j _ from he]
    change (x ⊗ₜ[A] (1 : Hat A)) * ((1 : D) ⊗ₜ[A] y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

open MvPowerSeries

/-! ### Substitution and cancellation of the exceptional parameter -/
private def cut (f : S k) : S k := fun d => if d 0 = 0 then coeff d f else 0

private theorem cut_zero (f : S k) : cut f = 0 ↔ X 0 ∣ f := by
  rw [X_dvd_iff]
  constructor
  · intro h m hm
    have he := congrArg (coeff m) h
    change (if m 0 = 0 then coeff m f else 0) = coeff m (0 : S k) at he
    simpa [hm] using he
  · intro h
    ext m
    change (if m 0 = 0 then coeff m f else 0) = coeff m (0 : S k)
    split <;> simp_all

private theorem cut_mul (f g : S k) : cut (f*g) = cut f * cut g := by
  ext m
  change (if m 0 = 0 then coeff m (f*g) else 0) = _
  rw [coeff_mul,coeff_mul]
  split
  · next h =>
    apply Finset.sum_congr rfl
    intro p hp
    have hh := congrArg (fun n : Fin 3 →₀ ℕ => n 0) (Finset.mem_antidiagonal.mp hp)
    simp only [Finsupp.add_apply,h,Nat.add_eq_zero_iff] at hh
    change _ = (if p.1 0 = 0 then coeff p.1 f else 0) *
      (if p.2 0 = 0 then coeff p.2 g else 0)
    rw [ite_eq_left hh.1, ite_eq_left hh.2]
  · next h =>
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hh := congrArg (fun n : Fin 3 →₀ ℕ => n 0) (Finset.mem_antidiagonal.mp hp)
    simp only [Finsupp.add_apply] at hh
    change (if p.1 0 = 0 then coeff p.1 f else 0) *
      (if p.2 0 = 0 then coeff p.2 g else 0) = 0
    split <;> split <;> simp
    omega

theorem saturate {g : S k} (hg : ¬ X 0 ∣ g) (y : S k) (n : ℕ)
    (hy : g ∣ X 0 ^ n * y) : g ∣ y := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hy
    obtain ⟨w,hw⟩ := hy
    have h : cut (g*w) = 0 := (cut_zero _).mpr ⟨_, hw.symm⟩
    rw [cut_mul, mul_eq_zero, cut_zero, cut_zero] at h
    obtain ⟨v,rfl⟩ := h.resolve_left hg
    apply ih
    refine ⟨v, mul_left_cancel₀ (a := X 0) ?_ ?_⟩
    · exact (show (X 0 : S k) ≠ 0 by
        intro e
        have := congrArg (coeff (Finsupp.single 0 1)) e
        simp at this)
    · rw [hw, mul_left_comm]

theorem change_ok (a b : k) : HasSubst (change a b) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [change]

theorem vars : maximalIdeal (S k) = Ideal.span (Set.range X) :=
  (CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 3).2.2.2.1

theorem expansion (q : Quad k) (f : S k) (hf : Leading q f) (a b : k) :
    ∃ w : S k, subst (change a b) f =
      X 0 ^ 2 * (q.val C 1 (C a + X 1) (C b + X 2) + X 0*w) := by
  let F : S k →ₐ[k] S k := substAlgHom (change_ok a b)
  have hv : (maximalIdeal (S k)).map F ≤ Ideal.span {X 0} := by
    rw [vars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    dsimp [F]
    rw [substAlgHom_X]
    fin_cases i <;> simp [change]
  have hm := Ideal.mem_map_of_mem F (show f - q.series ∈ maximalIdeal (S k)^3 from hf)
  rw [Ideal.map_pow] at hm
  have ht := Ideal.pow_right_mono hv 3 hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_sub] at ht
  obtain ⟨w,hw⟩ := ht
  have hc (c : k) : F (C c) = C c := F.commutes c
  have hx (i) : F (X i) = change a b i := substAlgHom_X _ _
  refine ⟨w, ?_⟩
  rw [← substAlgHom_apply (R := k) (change_ok a b)]
  change F f = _
  rw [sub_eq_iff_eq_add.mp hw]
  simp only [Quad.series, Quad.val, map_add, map_mul, map_pow, hc, hx,
    show change a b 0 = X 0 from rfl, show change a b 1 = X 0*(C a + X 1) from rfl,
    show change a b 2 = X 0*(C b + X 2) from rfl]
  ring

def dx (q : Quad k) (a b : k) := q.b + 2*q.d*a + q.e*b
def dz (q : Quad k) (a b : k) := q.c + q.e*a + 2*q.l*b

def plane (q : Quad k) (a b : k) : S k :=
  C (q.atPt 1 a b) + C (dx q a b)*X 1 + C (dz q a b)*X 2 +
    C q.d*(X 1)^2 + C q.e*(X 1*X 2) + C q.l*(X 2)^2

theorem plane_eq (q : Quad k) (a b : k) :
    q.val C 1 (C a + X 1) (C b + X 2) = plane q a b := by
  simp [plane, dx,dz,Quad.atPt,Quad.val,map_ofNat]
  ring

private abbrev E (i : Fin 3) := Finsupp.single i (1 : ℕ)

set_option maxHeartbeats 800000 in
theorem plane_coeff (q : Quad k) (a b : k) :
    coeff (E 1) (plane q a b) = dx q a b ∧
    coeff (E 2) (plane q a b) = dz q a b ∧
    coeff (E 1 + E 1) (plane q a b) = q.d ∧
    coeff (E 1 + E 2) (plane q a b) = q.e ∧
    coeff (E 2 + E 2) (plane q a b) = q.l := by
  simp only [plane, map_add, coeff_C_mul, pow_two, X_def, monomial_mul_monomial,
    coeff_monomial,coeff_C,E]
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.single_apply]

theorem plane_nonzero (q : Quad k) (a b : k) (hq : q.series ≠ 0) :
    ¬ X 0 ∣ plane q a b := by
  intro h
  have H := X_dvd_iff.mp h
  obtain ⟨h1,h2,h3,h4,h5⟩ := plane_coeff q a b
  have h0 : q.atPt 1 a b = 0 := by
    have := H 0 rfl
    rw [coeff_zero_eq_constantCoeff_apply] at this
    simpa [plane] using this
  have hd := h3.symm.trans (H _ (by simp [E]))
  have he := h4.symm.trans (H _ (by simp [E]))
  have hl := h5.symm.trans (H _ (by simp [E]))
  have hb := h1.symm.trans (H _ (by simp [E]))
  have hc := h2.symm.trans (H _ (by simp [E]))
  simp [dx,dz,hd,he,hl] at hb hc
  simp [Quad.atPt,Quad.val,hd,he,hl,hb,hc] at h0
  exact hq (by simp [Quad.series,Quad.val,h0,hb,hc,hd,he,hl])

theorem division : Specs.GeoVolumeTwo.DoubleCharts.division.{u} := by
  intro k _ q f hq hf a b
  obtain ⟨w,hw⟩ := expansion q f hf a b
  rw [plane_eq] at hw
  have hn : ¬ X 0 ∣ plane q a b + X 0*w := fun h =>
    plane_nonzero q a b hq ((dvd_add_left (dvd_mul_right _ _)).mp h)
  exact ⟨_, ⟨hw,hn,saturate hn⟩, by rw [plane_eq,add_sub_cancel_left]; exact dvd_mul_right _ _⟩

theorem mem_var (i : Fin 3) : X i ∈ maximalIdeal (S k) := by
  rw [vars]
  exact Ideal.subset_span (Set.mem_range_self _)

theorem const_zero (w : S k) : w ∈ maximalIdeal (S k) ↔ constantCoeff w = 0 := by
  change ¬ IsUnit w ↔ _
  simp [MvPowerSeries.isUnit_iff_constantCoeff]

theorem linear_zero (g : S k) (h : g ∈ maximalIdeal (S k)^2) (i : Fin 3) :
    coeff (E i) g = 0 := by
  have ho : 2 ≤ g.order := by
    rw [pow_two] at h
    refine Submodule.mul_induction_on (C := fun f : S k => 2 ≤ f.order) h ?_ ?_
    · intro x hx y hy
      have hx' := one_le_order_iff_constCoeff_eq_zero.mpr ((const_zero _).mp hx)
      have hy' := one_le_order_iff_constCoeff_eq_zero.mpr ((const_zero _).mp hy)
      rw [← one_add_one_eq_two]
      exact (add_le_add hx' hy').trans le_order_mul
    · intro x y hx hy
      exact (le_min hx hy).trans min_order_le_add
  apply coeff_of_lt_order
  apply lt_of_lt_of_le _ ho
  simp [E]

/-! ### The conic at a singular point, in arbitrary characteristic -/
theorem centered (q : Quad k) (a b : k) (h : q.singular 1 a b) (t x z : k) :
    q.atPt t x z =
      q.d*(x-a*t)^2 + q.e*(x-a*t)*(z-b*t) + q.l*(z-b*t)^2 := by
  obtain ⟨h0,_,h1,h2⟩ := h
  simp only [Quad.atPt, Quad.val, RingHom.id_apply] at h0 ⊢
  linear_combination t^2*h0 + t*(x-a*t)*h1 + t*(z-b*t)*h2

theorem factors [IsAlgClosed k] (q : Quad k) (a b : k) (h : q.singular 1 a b)
    (hn : ¬ q.square) : Split q a b ∧ q.e^2 - 4*q.d*q.l ≠ 0 := by
  by_cases hd : q.d = 0
  · have he : q.e ≠ 0 := by
      intro he
      apply hn
      exact ⟨q.l,-b,0,1,fun t x z => by rw [centered q a b h,hd,he]; ring⟩
    refine ⟨⟨0,1,q.e,q.l,by simpa using he,fun t x z => ?_⟩,by simp [hd,he]⟩
    rw [centered q a b h,hd]
    ring
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root
    (Polynomial.C q.d * Polynomial.X^2 + Polynomial.C q.e * Polynomial.X + Polynomial.C q.l)
    (by rw [Polynomial.degree_quadratic hd]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have ne : q.e + 2*q.d*r ≠ 0 := by
    intro he
    apply hn
    refine ⟨q.d,r*b-a,1,-r,fun t x z => ?_⟩
    rw [centered q a b h]
    linear_combination (z-b*t)^2*hr + ((x-a*t)*(z-b*t)-r*(z-b*t)^2)*he
  constructor
  · refine ⟨1,-r,q.d,q.e+q.d*r,?_,fun t x z => ?_⟩
    · convert ne using 1
      ring
    · rw [centered q a b h]
      linear_combination (z-b*t)^2*hr
  · rw [show q.e^2 - 4*q.d*q.l = (q.e+2*q.d*r)^2 by linear_combination -4*q.d*hr]
    exact pow_ne_zero _ ne

theorem square_discr (q : Quad k) (h : q.square) : q.e^2 - 4*q.d*q.l = 0 := by
  obtain ⟨s,a,b,c,h⟩ := h
  have h1 := h 0 1 0
  have h2 := h 0 0 1
  have h3 := h 0 1 1
  simp [Quad.atPt,Quad.val] at h1 h2 h3
  have he : q.e = 2*s*b*c := by linear_combination h3 - h1 - h2
  rw [he,h1,h2]
  ring

theorem unique_radical (d e l x z : k) (h : e^2 - 4*d*l ≠ 0)
    (hx : 2*d*x+e*z = 0) (hz : e*x+2*l*z = 0) : x = 0 ∧ z = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (e^2-4*d*l)*x = 0 by linear_combination e*hz - 2*l*hx)).resolve_left h
  · apply (mul_eq_zero.mp (show (e^2-4*d*l)*z = 0 by linear_combination e*hx - 2*d*hz)).resolve_left h

theorem persistence [IsAlgClosed k] (q q' : Quad k) (a b : k) (g : S k)
    (h : q.singular 1 a b) (h' : Leading q' g)
    (hd : q'.d = q.d) (he : q'.e = q.e) (hl : q'.l = q.l) :
    Transition q a b g := by
  refine ⟨h,q',h',hd,he,hl,fun hn => ?_⟩
  obtain ⟨hs,hn'⟩ := factors q a b h hn
  have hn'' : q'.e^2-4*q'.d*q'.l ≠ 0 := by rwa [hd,he,hl]
  refine ⟨hs, fun hh => hn'' (square_discr q' hh),?_,?_⟩
  · rintro t x z ⟨_,_,hx,hz⟩
    rw [← sub_eq_zero, ← sub_eq_zero (a := z)]
    apply unique_radical _ _ _ _ _ hn'
    · linear_combination hx - t*h.2.2.1
    · linear_combination hz - t*h.2.2.2
  · rintro x z ⟨_,_,hx,hz⟩
    exact unique_radical _ _ _ _ _ hn'' (by simpa using hx) (by simpa using hz)

theorem linear_part (w : S k) (hw : w ∈ maximalIdeal (S k)) :
    ∃ a b c : k, w - (C a*X 0 + C b*X 1 + C c*X 2) ∈ maximalIdeal (S k)^2 := by
  have h : ∃ u v r : S k, w = u*X 0 + v*X 1 + r*X 2 := by
    rw [vars] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      fin_cases i
      · exact ⟨1,0,0, by simp⟩
      · exact ⟨0,1,0, by simp⟩
      · exact ⟨0,0,1, by simp⟩
    | zero => exact ⟨0,0,0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,v,r,rfl⟩ := hx
      obtain ⟨u',v',r',rfl⟩ := hy
      exact ⟨u+u',v+v',r+r',by ring⟩
    | smul a x _ hx =>
      obtain ⟨u,v,r,rfl⟩ := hx
      exact ⟨a*u,a*v,a*r,by rw [smul_eq_mul]; ring⟩
  obtain ⟨u,v,r,rfl⟩ := h
  have hm (x : S k) (i : Fin 3) :
      x*X i - C (constantCoeff x)*X i ∈ maximalIdeal (S k)^2 := by
    rw [← sub_mul, pow_two]
    exact Ideal.mul_mem_mul ((const_zero _).mpr (by simp)) (mem_var i)
  refine ⟨constantCoeff u,constantCoeff v,constantCoeff r,?_⟩
  rw [add_sub_add_comm, add_sub_add_comm]
  exact add_mem (add_mem (hm _ _) (hm _ _)) (hm _ _)

theorem t_ne : (X 0 : S k) ≠ 0 := by
  intro h
  have := congrArg (coeff (E 0)) h
  simp [E] at this

theorem successor : Specs.GeoVolumeTwo.DoubleCharts.successor.{u} := by
  intro k _ _ q f g a b hf hs hg
  obtain ⟨w,hw⟩ := expansion q f hf a b
  rw [hs.1, plane_eq] at hw
  have eq := mul_left_cancel₀ (pow_ne_zero 2 t_ne) hw
  have h0 : q.atPt 1 a b = 0 := by
    have hc := (const_zero g).mp (Ideal.pow_le_self (by decide : 2 ≠ 0) hg)
    simpa [eq,plane] using hc
  obtain ⟨h1,h2,_⟩ := plane_coeff q a b
  have hp (i : Fin 3) (hi : i ≠ 0) : coeff (E i) (plane q a b) = 0 := by
    have he := linear_zero g hg i
    have hz := X_dvd_iff.mp (dvd_mul_right (X 0 : S k) w) (E i)
      (by simp [E,hi])
    rwa [eq, map_add,hz,add_zero] at he
  have hx := h1.symm.trans (hp 1 (by decide))
  have hz := h2.symm.trans (hp 2 (by decide))
  have sing : q.singular 1 a b := by
    refine ⟨h0,?_,by simpa [dx] using hx, by simpa [dz] using hz⟩
    simp only [Quad.atPt, Quad.val, RingHom.id_apply] at h0
    unfold dx at hx
    unfold dz at hz
    linear_combination 2*h0 - a*hx - b*hz
  have hg' : g = C q.d*(X 1)^2 + C q.e*(X 1*X 2) + C q.l*(X 2)^2 + X 0*w := by
    simpa [plane,h0,hx,hz] using eq
  have hw' : w ∈ maximalIdeal (S k) := by
    have he := linear_zero g hg 0
    rw [eq, map_add, X_def (R := k) (0 : Fin 3), coeff_monomial_mul] at he
    have hz' : coeff (E 0) (plane q a b) = 0 := by
      simp [plane, E, pow_two, X_def,monomial_mul_monomial,coeff_monomial,coeff_C,
        Finsupp.ext_iff,Fin.forall_fin_succ,Finsupp.single_apply]
    rw [const_zero]
    rw [hz'] at he
    simpa [E,coeff_zero_eq_constantCoeff_apply] using he
  obtain ⟨r,s,u,hu⟩ := linear_part w hw'
  apply persistence q ⟨r,s,u,q.d,q.e,q.l⟩ a b g sing _ rfl rfl rfl
  unfold Leading
  rw [hg', pow_succ' _ 2]
  convert Ideal.mul_mem_mul (mem_var 0) hu using 1
  simp only [Quad.series, Quad.val]
  ring

/-! ### The ordinary affine blowup algebra and its mapping property -/
section chart
open Specs.SchemeFoundations.BlowupOfIdeal
open scoped nonZeroDivisors
variable {A : CommRingCat.{u}} [IsLocalRing A] {x : Fin 3 → A}
variable (h : Ideal.span (Set.range x) = maximalIdeal A)

include h in
theorem ratio_spec (i : Fin 3) :
    ratio A x h i * algebraMap A (Chart A x) (x 0) = algebraMap A (Chart A x) (x i) := by
  apply Subtype.ext
  exact IsLocalization.mk'_spec (Localization.Away (x 0)) (x i)
    (⟨x 0,Submonoid.mem_powers _⟩ : Submonoid.powers (x 0))

theorem chart_induction (P : Chart A x → Prop)
    (base : ∀ y : A, P (algebraMap A (Chart A x) y))
    (r1 : P (ratio A x h 1)) (r2 : P (ratio A x h 2))
    (add : ∀ y z, P y → P z → P (y+z)) (mul : ∀ y z, P y → P z → P (y*z))
    (w : Chart A x) : P w := by
  let B := Chart A x
  let j := algebraMap A B
  have cancel (v w : B) (he : v * j (x 0) = w * j (x 0)) : v = w := by
    apply Subtype.ext
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (x 0)) (x 0)).mul_left_inj.mp
      (congrArg Subtype.val he)
  have h0 : P (1 : B) := by simpa using base 1
  have aux (a : A) (ha : a ∈ maximalIdeal A) : ∀ v : B, v*j (x 0) = j a → P v := by
    rw [← h] at ha
    have hex : ∃ v : B, v*j (x 0) = j a ∧ P v := by
      induction ha using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        fin_cases i
        · exact ⟨1,one_mul _,h0⟩
        · exact ⟨_,ratio_spec h 1,r1⟩
        · exact ⟨_,ratio_spec h 2,r2⟩
      | zero => exact ⟨0,by simp,by simpa using base 0⟩
      | add a b _ _ ha hb =>
        obtain ⟨v,hv,pv⟩ := ha
        obtain ⟨w,hw,pw⟩ := hb
        exact ⟨v+w,by rw [add_mul,hv,hw,map_add],add v w pv pw⟩
      | smul a b _ hb =>
        obtain ⟨v,hv,pv⟩ := hb
        exact ⟨j a*v,by rw [mul_assoc,hv,smul_eq_mul,map_mul],mul _ _ (base _) pv⟩
    obtain ⟨v,hv,pv⟩ := hex
    intro w hw
    exact cancel v w (hv.trans hw.symm) ▸ pv
  obtain ⟨w,hw⟩ := w
  unfold Chart chartAlgebra at hw
  induction hw using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    apply aux a.val a.property
    apply Subtype.ext
    exact IsLocalization.mk'_spec (Localization.Away (x 0)) a.val
      (⟨x 0,Submonoid.mem_powers _⟩ : Submonoid.powers (x 0))
  | algebraMap a => exact base a
  | add a b _ _ ha hb => exact add _ _ ha hb
  | mul a b _ _ ha hb => exact mul _ _ ha hb

theorem chart_lift {R : Type u} [CommRing R] (f : A →+* R) (u v : R)
    (ht : f (x 0) ∈ R⁰) (hu : f (x 1) = u * f (x 0)) (hv : f (x 2) = v * f (x 0)) :
    ∃ F : Chart A x →+* R, F.comp (algebraMap A _) = f ∧
      F (ratio A x h 1) = u ∧ F (ratio A x h 2) = v := by
  let L := Localization.Away (f (x 0))
  let i := algebraMap R L
  have inj : Function.Injective i := IsLocalization.injective L (Submonoid.powers_le.mpr ht)
  have hi : IsUnit ((i.comp f) (x 0)) := IsLocalization.Away.algebraMap_isUnit (S := L) (f (x 0))
  let G : Chart A x →+* L := (IsLocalization.Away.lift (S := Localization.Away (x 0))
    (x 0) hi).comp (Chart A x).val.toRingHom
  have base (a : A) : G (algebraMap A _ a) = i (f a) :=
    IsLocalization.Away.lift_eq (S := Localization.Away (x 0)) (x 0) hi a
  have ratio_eq (n : Fin 3) (z : R) (hz : f (x n) = z * f (x 0)) :
      G (ratio A x h n) = i z := by
    apply hi.mul_left_inj.mp
    change G _ * i (f (x 0)) = i z * i (f (x 0))
    rw [← base,← map_mul,ratio_spec,base,hz,map_mul,base]
  have mem (w : Chart A x) : G w ∈ i.range := by
    induction w using chart_induction h with
    | base a => exact ⟨_,(base a).symm⟩
    | r1 => exact ⟨_,(ratio_eq 1 u hu).symm⟩
    | r2 => exact ⟨_,(ratio_eq 2 v hv).symm⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  choose F hF using show ∀ w, ∃ z, i z = G w from mem
  let H : Chart A x →+* R :=
    { toFun := F
      map_one' := inj (by rw [hF,map_one,map_one])
      map_zero' := inj (by rw [hF,map_zero,map_zero])
      map_add' := fun a b => inj (by rw [hF,map_add,map_add,hF,hF])
      map_mul' := fun a b => inj (by rw [hF,map_mul,map_mul,hF,hF]) }
  exact ⟨H,RingHom.ext fun a => inj ((hF _).trans (base a)),
    inj ((hF _).trans (ratio_eq 1 u hu)),inj ((hF _).trans (ratio_eq 2 v hv))⟩
end chart
end GeoVolumeTwo.DoubleCharts

namespace GeoVolumeTwo.DoubleCharts
open MvPowerSeries
open scoped nonZeroDivisors
variable {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]
  {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
  {F : Series A →+* Hat A} {f : Series A} {q : Quad (ResidueField A)}

abbrev DivRing {k : Type u} [Field k] (g : S k) := S k ⧸ Ideal.span {g}

omit [IsNoetherianRing A] in
theorem strict_map {a b : ResidueField A} {g : Series A}
    (hp : Presentation A x F f) (hs : Strict f g a b) :
    let j := Ideal.Quotient.mk (Ideal.span {g})
    ∃ (φ : Hat A →+* DivRing g) (ψ : Chart A x →+* DivRing g),
      (∀ w, φ (F w) = j (subst (change a b) w)) ∧
      ψ.comp (algebraMap A _) = φ.comp (algebraMap A _) ∧
      ψ (ratio A x h 1) = j (C a + X 1) ∧ ψ (ratio A x h 2) = j (C b + X 2) := by
  intro j
  let σ : Series A →ₐ[ResidueField A] Series A := substAlgHom (change_ok a b)
  let τ := j.comp σ.toRingHom
  have hk : RingHom.ker F ≤ RingHom.ker τ := by
    rw [hp.2.2.2,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change j (σ f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    dsimp [σ]
    rw [substAlgHom_apply,hs.1]
    exact dvd_mul_left _ _
  let φ := RingHom.liftOfSurjective F hp.1 ⟨τ,hk⟩
  have hφ (w : Series A) : φ (F w) = j (σ w) :=
    RingHom.liftOfSurjective_comp_apply F hp.1 ⟨τ,hk⟩ w
  let i := φ.comp (algebraMap A (Hat A))
  have hi (n) : i (x n) = j (change a b n) := by
    rw [show i (x n) = φ (algebraMap A _ (x n)) from rfl,← hp.2.2.1,hφ]
    exact congrArg j (substAlgHom_X _ n)
  have ht : i (x 0) ∈ (DivRing g)⁰ := by
    rw [hi,mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    change j z * j (X 0) = 0 at hy
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,mul_comm] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact hs.2.2 z 1 (by simpa using hy)
  obtain ⟨ψ,hψ,h1,h2⟩ := chart_lift h i (j (C a + X 1)) (j (C b + X 2)) ht
    (by rw [hi,hi,← map_mul,mul_comm]; rfl) (by rw [hi,hi,← map_mul,mul_comm]; rfl)
  refine ⟨φ,ψ,fun w => ?_,hψ,h1,h2⟩
  rw [hφ]
  exact congrArg j (substAlgHom_apply _ _)

theorem point_lift (hp : Presentation A x F f) (hq : q.series ≠ 0) (hf : Leading q f)
    (a b : ResidueField A) (hab : q.atPt 1 a b = 0) :
    ∃ p : Chart A x →+* ResidueField A, p.comp (algebraMap A _) = residue A ∧
      p (ratio A x h 1) = a ∧ p (ratio A x h 2) = b := by
  obtain ⟨g,hs,hg⟩ := division _ q f hq hf a b
  obtain ⟨φ,ψ,hφ,hψ,h1,h2⟩ := strict_map h hp hs
  let j := Ideal.Quotient.mk (Ideal.span {g})
  have hz : Ideal.span {g} ≤ RingHom.ker constantCoeff := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    obtain ⟨v,hv⟩ := hg
    rw [plane_eq,sub_eq_iff_eq_add] at hv
    simp [hv,plane,hab]
  let r := Ideal.Quotient.lift (Ideal.span {g}) constantCoeff (fun _ h => RingHom.mem_ker.mp (hz h))
  have hr (w : Series A) : r (j w) = constantCoeff w := rfl
  have hc (c : ResidueField A) : r (φ (F (C c))) = c := by
    rw [hφ]
    change r (j _) = _
    rw [hr,subst_C]
    simp
  have hl : IsLocalHom (r.comp φ) := IsLocalHom.of_surjective _ (fun c => ⟨_,hc c⟩)
  refine ⟨r.comp ψ,?_,?_,?_⟩
  · rw [RingHom.comp_assoc,hψ]
    ext y
    have hm := hp.2.1 y
    rw [← AdicCompletion.maximalIdeal_eq_map,← maximalIdeal_comap (r.comp φ),
      Ideal.mem_comap, map_sub, RingHom.comp_apply, hc, maximalIdeal_eq_bot, Ideal.mem_bot,
      sub_eq_zero] at hm
    exact hm.symm
  · rw [RingHom.comp_apply,h1]
    change r (j _) = _
    rw [hr]
    simp
  · rw [RingHom.comp_apply,h2]
    change r (j _) = _
    rw [hr]
    simp
end GeoVolumeTwo.DoubleCharts
namespace GeoVolumeTwo.DoubleCharts
open MvPowerSeries
open scoped nonZeroDivisors
variable {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]
  {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
  {F : Series A →+* Hat A} {f : Series A} {q : Quad (ResidueField A)}

/-! ### Scheme-theoretic exceptional fibre -/
abbrev exceptional (A : CommRingCat.{u}) [IsLocalRing A] (x : Fin 3 → A) :=
  (maximalIdeal A).map (algebraMap A (Chart A x))

omit [IsNoetherianRing A] in
include h in
theorem chart_ideal :
    exceptional A x = Ideal.span {algebraMap A (Chart A x) (x 0)} ∧
    algebraMap A (Chart A x) (x 0) ∈ (Chart A x)⁰ :=
  SchemeFoundations.BlowupOfIdeal.chart_imageIdeal (maximalIdeal A)
    ⟨x 0,h ▸ Ideal.subset_span (Set.mem_range_self 0)⟩

omit [IsNoetherianRing A] in
theorem coeffField {R : Type u} [CommRing R] (i : A →+* R)
    (hi : maximalIdeal A ≤ RingHom.ker i) :
    ∃ s : ResidueField A →+* R, ∀ y, s (residue A y) = i y :=
  ⟨Ideal.Quotient.lift _ i (fun _ h => RingHom.mem_ker.mp (hi h)),fun _ => rfl⟩

omit [IsNoetherianRing A] in
private theorem mod_cube {k D R : Type u} [Field k] [CommRing D] [CommRing R]
    (G : S k →+* D) (r : D →+* R) (s : k →+* R) (q : Quad k) (f : S k)
    (hf : Leading q f) (hF : G f = 0) (t u v : D)
    (hx : G (X 0) = t) (hy : G (X 1) = u*t) (hz : G (X 2) = v*t)
    (ht : t^3 = 0) (hc : ∀ c, r (G (C c)) = s c) :
    ∃ y : D, t^2*y = 0 ∧ r y = q.val s 1 (r u) (r v) := by
  have hm : (maximalIdeal (S k)).map G ≤ Ideal.span {t} := by
    rw [vars,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    fin_cases n <;> simp [hx,hy,hz]
  have hm' := Ideal.mem_map_of_mem G (show f - q.series ∈ maximalIdeal (S k)^3 from hf)
  rw [Ideal.map_pow] at hm'
  have hh := Ideal.pow_right_mono hm 3 hm'
  rw [Ideal.span_singleton_pow,ht,Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot,
    map_sub, hF,sub_eq_zero] at hh
  refine ⟨q.val (G.comp C) 1 u v,?_,?_⟩
  · rw [hh]
    simp only [Quad.series,Quad.val,map_pow,map_mul,map_add,hx,hy,hz,RingHom.comp_apply]
    ring
  · simp only [Quad.val,RingHom.comp_apply,map_add,map_mul,map_pow,map_one,hc]

omit [IsNoetherianRing A] in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2000000 in
theorem chart_relation (hp : Presentation A x F f) (hf : Leading q f)
    {R : Type u} [CommRing R] (p : Chart A x →+* R) (s : ResidueField A →+* R)
    (hs : ∀ y, s (residue A y) = p (algebraMap A _ y)) :
    q.val s 1 (p (ratio A x h 1)) (p (ratio A x h 2)) = 0 := by
  let B : Type u := Chart A x
  let i := algebraMap A B
  let t := i (x 0)
  let I := exceptional A x
  let j := Ideal.Quotient.mk (I^3)
  have hj : I ≤ RingHom.ker p := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change p (i y) = 0
    rw [← show s (residue A y) = p (i y) from hs y, (residue_eq_zero_iff y).mpr hy,map_zero]
  let r := Ideal.Quotient.lift (I^3) p (fun _ hy =>
    RingHom.mem_ker.mp (hj (Ideal.pow_le_self (by decide : 3 ≠ 0) hy)))
  have hr (w : B) : r (j w) = p w := rfl
  let l := Ideal.Quotient.lift (maximalIdeal A ^ 3) (j.comp i) (by
    intro y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have := Ideal.mem_map_of_mem i hy
    rwa [Ideal.map_pow] at this)
  let e := l.comp (AdicCompletion.evalₐ (maximalIdeal A) 3).toRingHom
  have he (y : A) : e (algebraMap A (Hat A) y) = j (i y) := by
    change l (AdicCompletion.evalₐ _ 3 (algebraMap A (Hat A) y)) = _
    rw [AdicCompletion.algebraMap_apply,AdicCompletion.evalₐ_of]
    rfl
  let G := e.comp F
  have hx (n) : G (X n) = j (i (x n)) := by
    rw [show G (X n) = e (F (X n)) from rfl,hp.2.2.1,he]
  have hs' (c) : r (G (C c)) = s c := by
    obtain ⟨y,rfl⟩ := residue_surjective c
    have hm := hp.2.1 y
    have hk : (maximalIdeal A).map (algebraMap A (Hat A)) ≤ RingHom.ker (r.comp e) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      change r (e (algebraMap A _ z)) = 0
      rw [he,hr]
      exact RingHom.mem_ker.mp (hj (Ideal.mem_map_of_mem i hz))
    have hh := RingHom.mem_ker.mp (hk hm)
    rw [map_sub,sub_eq_zero,RingHom.comp_apply r e,RingHom.comp_apply r e,he,hr,← hs] at hh
    exact hh
  have ht0 : j t ^ 3 = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (by rw [show I = Ideal.span {t} from (chart_ideal h).1];exact Ideal.subset_span rfl) 3
  obtain ⟨y,ht,hy'⟩ := mod_cube G r s q f hf
    (by
      have hF : F f = 0 := RingHom.mem_ker.mp (by rw [hp.2.2.2]; exact Ideal.subset_span rfl)
      rw [show G f = e (F f) from rfl,hF,map_zero])
    (j t) (j (ratio A x h 1)) (j (ratio A x h 2)) (hx 0)
    (by rw [hx,← map_mul];exact congrArg j (ratio_spec h 1).symm)
    (by rw [hx,← map_mul];exact congrArg j (ratio_spec h 2).symm) ht0 hs'
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  have hm : t^2*z ∈ I^3 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,hz,map_pow]
    exact ht
  have hI : I = Ideal.span {t} := (chart_ideal h).1
  rw [pow_succ, hI,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    Ideal.mem_span_singleton] at hm
  obtain ⟨w,hw⟩ := hm
  have hz' : z = t*w := by
    apply IsRegular.left (isRegular_iff_mem_nonZeroDivisors.mpr (show t^2 ∈ B⁰ from pow_mem (chart_ideal h).2 2))
    change t^2*z = t^2*(t*w)
    rwa [← mul_assoc]
  have hy : r y = 0 := by
    rw [← hz,hr]
    exact RingHom.mem_ker.mp (hj (by rw [hI,Ideal.mem_span_singleton,hz']; exact dvd_mul_right _ _))
  rw [hr,hr] at hy'
  exact hy'.symm.trans hy

section generic
variable {k : Type u} [Field k]
abbrev PlanePoly (k : Type u) [Field k] := MvPolynomial (Fin 2) k
def dehom (q : Quad k) : PlanePoly k :=
  q.val MvPolynomial.C 1 (MvPolynomial.X 0) (MvPolynomial.X 1)

omit [IsNoetherianRing A] in
theorem dehom_ne (q : Quad k) (hq : q.series ≠ 0) : dehom q ≠ 0 := by
  intro h
  let e := MvPolynomial.eval₂Hom (C : k →+* S k) ![X 1,X 2]
  have hz := congrArg e h
  have hh : q.val C (1 : S k) (C 0 + X 1) (C 0 + X 2) = 0 := by
    simpa [e,dehom,Quad.val] using hz
  rw [plane_eq] at hh
  exact plane_nonzero q 0 0 hq (hh ▸ dvd_zero _)

open scoped PowerSeries in
omit [IsNoetherianRing A] in
theorem generic_expansion (q : Quad k) (f : S k) (hf : Leading q f) :
    let R := PlanePoly k
    let T : PowerSeries R := PowerSeries.X
    let c : R →+* PowerSeries R := PowerSeries.C
    ∃ (G : S k →+* PowerSeries R) (g : PowerSeries R),
      (∀ a, G (C a) = c (MvPolynomial.C a)) ∧ G (X 0) = T ∧
      G (X 1) = c (MvPolynomial.X 0)*T ∧ G (X 2) = c (MvPolynomial.X 1)*T ∧
      G f = T^2*g ∧ PowerSeries.constantCoeff g = dehom q := by
  intro R T c
  let U := c (MvPolynomial.X 0)
  let V := c (MvPolynomial.X 1)
  let w : Fin 3 → PowerSeries R := ![T,U*T,V*T]
  have hw : HasSubst w := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i <;> simp [w,T,PowerSeries.X]
  let G : S k →+* PowerSeries R := (substAlgHom (R := R) hw).toRingHom.comp
    (MvPowerSeries.map MvPolynomial.C)
  have hc (a : k) : G (C a) = c (MvPolynomial.C a) := by
    rw [show G (C a) = substAlgHom (R := R) hw (MvPowerSeries.map MvPolynomial.C (C a)) from rfl,
      map_C]
    exact (substAlgHom (R := R) hw).commutes _
  have hx (i) : G (X i) = w i := by
    rw [show G (X i) = substAlgHom (R := R) hw (MvPowerSeries.map MvPolynomial.C (X i)) from rfl,
      map_X,substAlgHom_X]
  have hm : (maximalIdeal (S k)).map G ≤ Ideal.span {T} := by
    rw [vars,Ideal.map_span,Ideal.span_le]
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    rw [hx]
    fin_cases n <;> simp [w]
  have hm' := Ideal.mem_map_of_mem G (show f - q.series ∈ maximalIdeal (S k)^3 from hf)
  rw [Ideal.map_pow] at hm'
  have hh := Ideal.pow_right_mono hm 3 hm'
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,map_sub] at hh
  obtain ⟨g,hg⟩ := hh
  refine ⟨G,c (dehom q)+T*g,hc,hx 0,hx 1,hx 2,?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp hg]
    simp only [Quad.series,Quad.val,dehom,map_mul,map_pow,map_add,map_one,hc,hx,
      show w 0 = T from rfl,show w 1 = c (MvPolynomial.X 0)*T from rfl,
      show w 2 = c (MvPolynomial.X 1)*T from rfl]
    ring
  · simp [T,c]
end generic

omit [IsNoetherianRing A] in
theorem regular_mod {R : Type u} [CommRing R] [IsDomain R] {t g : R}
    (ht : Prime t) (hg : ¬ t ∣ g) :
    Ideal.Quotient.mk (Ideal.span {g}) t ∈ (R ⧸ Ideal.span {g})⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hz
  obtain ⟨v,hv⟩ := hz
  obtain ⟨u,rfl⟩ := (ht.dvd_or_dvd (show t ∣ g*v by rw [← hv]; exact dvd_mul_left _ _)).resolve_left hg
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact ⟨u,mul_right_cancel₀ ht.ne_zero (by rw [hv]; ring)⟩

omit [IsNoetherianRing A] in
theorem chart_specialize (hp : Presentation A x F f)
    {R D : Type u} [CommRing R] [CommRing D]
    (G : Series A →+* R) (r : R →+* D) (s : ResidueField A →+* D)
    (t u v : R) (ht : t ∈ R⁰) (hrt : r t = 0)
    (hG : G f = 0) (hc : ∀ a, r (G (C a)) = s a)
    (hx : G (X 0) = t) (hy : G (X 1) = u*t) (hz : G (X 2) = v*t) :
    ∃ p : Chart A x →+* D, (∀ a, p (algebraMap A _ a) = s (residue A a)) ∧
      p (ratio A x h 1) = r u ∧ p (ratio A x h 2) = r v := by
  have hk : RingHom.ker F ≤ RingHom.ker G := by
    rw [hp.2.2.2,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact hG
  let φ := RingHom.liftOfSurjective F hp.1 ⟨G,hk⟩
  have hφ (w) : φ (F w) = G w := RingHom.liftOfSurjective_comp_apply F hp.1 ⟨G,hk⟩ w
  let i := φ.comp (algebraMap A (Hat A))
  have hi (n) : i (x n) = G (X n) := by
    rw [show i (x n) = φ (algebraMap A _ (x n)) from rfl,← hp.2.2.1,hφ]
  obtain ⟨ψ,hψ,h1,h2⟩ := chart_lift h i u v (by rwa [hi,hx])
    (by rw [hi,hi,hy,hx]) (by rw [hi,hi,hz,hx])
  have hm : (maximalIdeal A).map (algebraMap A (Hat A)) ≤ RingHom.ker (r.comp φ) := by
    rw [Ideal.map_le_iff_le_comap]
    refine h.ge.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨n,rfl⟩
    change r (i (x n)) = 0
    rw [hi]
    fin_cases n <;> simp [hx,hy,hz,hrt]
  refine ⟨r.comp ψ,fun a => ?_,by rw [RingHom.comp_apply,h1],by rw [RingHom.comp_apply,h2]⟩
  have hh := RingHom.mem_ker.mp (hm (hp.2.1 a))
  rw [map_sub,sub_eq_zero] at hh
  change r (φ (F _)) = r (i a) at hh
  rw [hφ,hc] at hh
  rw [RingHom.comp_apply,show ψ (algebraMap A _ a) = i a from RingHom.congr_fun hψ a,← hh]

abbrev ConicRing {k : Type u} [Field k] (q : Quad k) :=
  PlanePoly k ⧸ Ideal.span {dehom q}

set_option maxHeartbeats 800000 in
omit [IsNoetherianRing A] in
theorem universal_point (hp : Presentation A x F f) (hf : Leading q f) (hq : q.series ≠ 0) :
    let j := Ideal.Quotient.mk (Ideal.span {dehom q})
    ∃ p : Chart A x →+* ConicRing q,
      (∀ a, p (algebraMap A _ a) = j (MvPolynomial.C (residue A a))) ∧
      p (ratio A x h 1) = j (MvPolynomial.X 0) ∧ p (ratio A x h 2) = j (MvPolynomial.X 1) := by
  intro j
  obtain ⟨G,g,hc,hx,hy,hz,hf',hg⟩ := generic_expansion q f hf
  let P := PlanePoly (ResidueField A)
  let m := Ideal.Quotient.mk (Ideal.span {g})
  let T : PowerSeries P := PowerSeries.X
  let c : P →+* PowerSeries P := PowerSeries.C
  have hk : Ideal.span {g} ≤ RingHom.ker (j.comp PowerSeries.constantCoeff) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.comp_apply,hg]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let r := Ideal.Quotient.lift _ (j.comp PowerSeries.constantCoeff) (fun _ h => RingHom.mem_ker.mp (hk h))
  have hr (w) : r (m w) = j (PowerSeries.constantCoeff w) := rfl
  have hc' (w : P) : r (m (c w)) = j w := by rw [hr]; simp [c]
  have ht : m T ∈ (PowerSeries P ⧸ Ideal.span {g})⁰ :=
    regular_mod PowerSeries.X_prime (by rw [PowerSeries.X_dvd_iff,hg];exact dehom_ne _ hq)
  obtain ⟨p,hp',h1,h2⟩ := chart_specialize h hp (m.comp G) r (j.comp MvPolynomial.C)
    (m T) (m (c (MvPolynomial.X 0))) (m (c (MvPolynomial.X 1))) ht
    (by rw [hr]; simp [T])
    (by rw [RingHom.comp_apply,hf'];exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))
    (fun a => by rw [RingHom.comp_apply,hc]; exact hc' _)
    (by rw [RingHom.comp_apply,hx])
    (by rw [RingHom.comp_apply,hy,map_mul])
    (by rw [RingHom.comp_apply,hz,map_mul])
  exact ⟨p,hp',h1.trans (hc' _),h2.trans (hc' _)⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
omit [IsNoetherianRing A] in
theorem fibre (hp : Presentation A x F f) (hf : Leading q f) (hq : q.series ≠ 0) :
    let j := Ideal.Quotient.mk (exceptional A x)
    ∃ e : PlanePoly (ResidueField A) →+* (Chart A x ⧸ exceptional A x), Function.Surjective e ∧
      (∀ y : A, e (MvPolynomial.C (residue A y)) = j (algebraMap A _ y)) ∧
      e (MvPolynomial.X 0) = j (ratio A x h 1) ∧ e (MvPolynomial.X 1) = j (ratio A x h 2) ∧
      RingHom.ker e = Ideal.span {dehom q} := by
  intro j
  let i := algebraMap A (Chart A x)
  let s : ResidueField A →+* (Chart A x ⧸ exceptional A x) :=
    Ideal.Quotient.lift (maximalIdeal A) (j.comp i) (by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem i ha))
  have hs (a : A) : s (residue A a) = j (i a) := rfl
  let u := ratio A x h 1
  let v := ratio A x h 2
  let e := MvPolynomial.eval₂Hom s ![j u,j v]
  have hc (a : A) : e (MvPolynomial.C (residue A a)) = j (i a) := by
    rw [MvPolynomial.eval₂Hom_C]
    exact hs a
  have h1 : e (MvPolynomial.X 0) = j u := MvPolynomial.eval₂Hom_X' _ _ _
  have h2 : e (MvPolynomial.X 1) = j v := MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨e,?_,hc,h1,h2,le_antisymm ?_ ?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    change j w ∈ e.range
    induction w using chart_induction h with
    | base a => exact ⟨_,hc a⟩
    | r1 => exact ⟨_,h1⟩
    | r2 => exact ⟨_,h2⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  · obtain ⟨p,hp',hu,hv⟩ := universal_point h hp hf hq
    have hk : exceptional A x ≤ RingHom.ker p := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change p (i a) = 0
      rw [hp',(residue_eq_zero_iff _).mpr ha,map_zero,map_zero]
    let r := Ideal.Quotient.lift _ p (fun _ h => RingHom.mem_ker.mp (hk h))
    have hr (w) : r (j w) = p w := rfl
    have he : r.comp e = Ideal.Quotient.mk (Ideal.span {dehom q}) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        obtain ⟨y,rfl⟩ := residue_surjective a
        rw [RingHom.comp_apply,hc,hr,hp']
      · intro n
        fin_cases n
        · exact (congrArg r h1).trans hu
        · exact (congrArg r h2).trans hv
    intro z hz
    rw [← Ideal.Quotient.eq_zero_iff_mem,← he,RingHom.comp_apply, RingHom.mem_ker.mp hz,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    have hh := chart_relation (R := Chart A x ⧸ exceptional A x) h hp hf j s hs
    simp only [dehom,Quad.val,map_add,map_mul,map_pow,map_one,h1,h2,
      show ∀ a, e (MvPolynomial.C a) = s a from MvPolynomial.eval₂Hom_C _ _]
    exact hh

end GeoVolumeTwo.DoubleCharts

open CommutativeAlgebraNotes
/-! ### Completion, power-series maps and descent of regularity -/
namespace GeoVolumeTwo.DoubleCharts
open MvPowerSeries
open private factorPow_evalₐ ker_evalₐ from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ComparePolynomialLocalCompletions
open private regularLocalRing_quotient_span_singleton from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.DerivationHypersurface
open private isAdicComplete_of_surjective_local from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.PolynomialOverCompleteGRing

section
variable {R D : Type u} [CommRing R] [CommRing D]
open AdicCompletion in
theorem extend (I : Ideal R) (J : Ideal D) [IsAdicComplete J D]
    (f : R →+* D) (hf : I ≤ J.comap f) :
    ∃ F : AdicCompletion I R →+* D, ∀ x, F (algebraMap R _ x) = f x := by
  let l (n : ℕ) := Ideal.Quotient.lift (I^n) ((Ideal.Quotient.mk (J^n)).comp f) (by
    intro x hx
    have h := Ideal.mem_map_of_mem f hx
    rw [Ideal.map_pow] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_right_mono
      (Ideal.map_le_iff_le_comap.mpr hf) n h))
  let g (n : ℕ) := (l n).comp (evalₐ I n).toRingHom
  have hg {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (g n) = g m := by
    ext x
    change Ideal.Quotient.factorPow J h (l n (evalₐ I n x)) = l m (evalₐ I m x)
    rw [← factorPow_evalₐ I h x]
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    rw [← hy]
    rfl
  let F := IsAdicComplete.liftRingHom J g hg
  refine ⟨F,?_⟩
  apply congrFun (f := F ∘ algebraMap R _) (g := f)
  apply IsHausdorff.funext' J
  intro n x
  change Ideal.Quotient.mk _ (IsAdicComplete.liftRingHom J g hg _) = _
  rw [IsAdicComplete.mk_liftRingHom]
  change l n (evalₐ I n (algebraMap R _ x)) = _
  rw [AdicCompletion.algebraMap_apply,evalₐ_of]
  rfl

theorem unique_extension (I : Ideal R) [IsNoetherianRing R]
    (J : Ideal D) [IsHausdorff J D] (F G : AdicCompletion I R →+* D)
    (h : ∀ x, F (algebraMap R _ x) = G (algebraMap R _ x))
    (hf : ∀ x ∈ I, F (algebraMap R _ x) ∈ J) : F = G := by
  let i := algebraMap R (AdicCompletion I R)
  have hm (f : AdicCompletion I R →+* D) (hf' : ∀ x ∈ I, f (i x) ∈ J) (n : ℕ)
      (x : AdicCompletion I R) (a : R) (ha : Ideal.Quotient.mk (I^n) a = AdicCompletion.evalₐ I n x) :
      Ideal.Quotient.mk (J^n) (f x) = Ideal.Quotient.mk (J^n) (f (i a)) := by
    have he : x-i a ∈ RingHom.ker (AdicCompletion.evalₐ I n).toRingHom := by
      change AdicCompletion.evalₐ I n _ = 0
      rw [map_sub,sub_eq_zero,← ha]
      exact (AdicCompletion.evalₐ_of I n a).symm
    rw [ker_evalₐ R I n] at he
    rw [Ideal.Quotient.eq, ← map_sub]
    have hh := Ideal.mem_map_of_mem f he
    rw [Ideal.map_map,Ideal.map_pow] at hh
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (show I ≤ J.comap (f.comp i) from hf')) n hh
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n x
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [hm F hf n x a ha,hm G (by intro y hy;rw [show G (i y) = F (i y) from (h _).symm];exact hf y hy) n x a ha,h]
end

section
variable {k D : Type u} [Field k] [CommRing D]
theorem series_ext (J : Ideal D) [IsHausdorff J D] (F G : S k →+* D)
    (hc : ∀ a, F (C a) = G (C a)) (hx : ∀ i, F (X i) = G (X i))
    (hm : ∀ i, F (X i) ∈ J) : F = G := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n w
  rw [Ideal.Quotient.eq]
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have aux (z : S k) (hz : z ∈ maximalIdeal (S k)) :
        ∀ y : S k, F (y*z) - G (y*z) ∈ J^(n+1) := by
      rw [vars] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        intro y
        rw [map_mul,map_mul,← hx,← sub_mul,pow_succ]
        exact Ideal.mul_mem_mul (ih y) (hm i)
      | zero => simp
      | add a b _ _ ha hb =>
        intro y
        rw [mul_add,map_add,map_add,add_sub_add_comm]
        exact add_mem (ha y) (hb y)
      | smul a b _ hb =>
        intro y
        rw [smul_eq_mul,← mul_assoc]
        exact hb _
    have he := aux (w - C (constantCoeff w)) ((const_zero _).mpr (by simp)) 1
    rwa [one_mul,map_sub,map_sub,hc,sub_sub_sub_cancel_right] at he
end

section
variable {B : Type u} [CommRing B] [IsNoetherianRing B] (P : Ideal B) [P.IsMaximal]
include P

theorem completed_local :
    IsLocalRing (AdicCompletion P B) := by
  let := AdicCompletion.isAdicComplete_self P P.fg_of_isNoetherianRing
  let := AdicCompletion.isMaximal_map_of_le P P le_rfl P.fg_of_isNoetherianRing
  exact isLocalRing_of_isAdicComplete_maximal (P.map (algebraMap B (AdicCompletion P B)))

theorem completed_max [IsLocalRing (AdicCompletion P B)] :
    P.map (algebraMap B (AdicCompletion P B)) = maximalIdeal (AdicCompletion P B) :=
  eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le P P le_rfl P.fg_of_isNoetherianRing)

theorem descend [IsRegularLocalRing (AdicCompletion P B)] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let D := AdicCompletion P B
  let i := algebraMap B D
  have hi : (maximalIdeal D).comap i = P := by
    symm
    apply Ideal.IsMaximal.eq_of_le (inferInstance : P.IsMaximal)
    · exact Ideal.IsPrime.ne_top inferInstance
    exact Ideal.map_le_iff_le_comap.mp (completed_max P).le
  have hu (s : P.primeCompl) : IsUnit (i s) := by
    by_contra hs
    exact s.property (hi.le (show s.val ∈ (maximalIdeal D).comap i from hs))
  let L := Localization.AtPrime P
  let l : L →+* D := IsLocalization.lift hu
  let := l.toAlgebra
  have ht : IsScalarTower B L D := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsLocalization.lift_eq hu x).symm)
  have hl : IsLocalHom (algebraMap L D) := by
    constructor
    intro x hx
    obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    have he : IsUnit (i a) := by
      rw [IsScalarTower.algebraMap_apply B L D,← IsLocalization.mk'_spec L a b,map_mul]
      exact hx.mul ((IsLocalization.map_units L b).map _)
    refine isUnit_of_mul_isUnit_left (show IsUnit (IsLocalization.mk' L a b * algebraMap B L b) from ?_)
    rw [IsLocalization.mk'_spec]
    exact IsLocalization.map_units L (⟨a,fun h => (show i a ∈ maximalIdeal D from hi.ge h) he⟩ : P.primeCompl)
  have hflat : Module.Flat L D :=
    (Module.flat_iff_of_isLocalization L P.primeCompl D).mpr inferInstance
  exact isRegularLocalRing_of_flatLocal_target L D inferInstance
end

section
variable {B k : Type u} [CommRing B] [IsNoetherianRing B] [Field k]
    {P : Ideal B} [P.IsMaximal]
open AdicCompletion in
theorem residue_completion [IsLocalRing (AdicCompletion P B)]
    (p : B →+* k) 
    (σ : k →+* AdicCompletion P B)
    (hs : ∀ x, σ (p x) - algebraMap B _ x ∈ P.map (algebraMap B _)) :
    Function.Bijective (ResidueField.map σ) := by
  let D := AdicCompletion P B
  refine ⟨(ResidueField.map σ).injective,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ P 1 x)
  refine ⟨residue k (p b),?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero,← map_sub,residue_eq_zero_iff,← completed_max]
  have h : algebraMap B D b - x ∈ RingHom.ker (evalₐ P 1).toRingHom := by
    change evalₐ P 1 _ = 0
    rw [map_sub,sub_eq_zero, AdicCompletion.algebraMap_apply,evalₐ_of]
    exact hb
  rw [ker_evalₐ,pow_one] at h
  simpa only [D,sub_add_sub_cancel] using add_mem (hs b) h

theorem onto [IsLocalRing (AdicCompletion P B)]
    (G : S k →+* AdicCompletion P B) [IsLocalHom G]
    (hm : Function.Surjective (ResidueField.map G))
    (hg : ∀ b, algebraMap B _ b ∈ G.range) :
    Function.Surjective G := by
  let D := AdicCompletion P B
  let : IsNoetherianRing D := P103.Ch07.CompletedNoetherian.completed_noetherian B P
  let : IsAdicComplete (maximalIdeal D) D := by
    rw [← completed_max]
    exact AdicCompletion.isAdicComplete_self P P.fg_of_isNoetherianRing
  obtain ⟨_, hreg, hcomplete, _⟩ := CompleteRegularPowerSeries.overField k 3
  let : IsRegularLocalRing (S k) := hreg
  let : IsAdicComplete (maximalIdeal (S k)) (S k) := hcomplete
  let : Algebra (S k) D := G.toAlgebra
  apply CoefficientRings.surjectiveOfMaximalIdealAndResidue (A := S k) (B := D) _ hm
  refine le_antisymm (map_maximalIdeal_le G) ?_
  rw [← completed_max,Ideal.map_le_iff_le_comap]
  intro b hb
  obtain ⟨v,hv⟩ := hg b
  have hv' : v ∈ maximalIdeal (S k) := by
    rw [← maximalIdeal_comap G,Ideal.mem_comap,hv,← completed_max]
    exact Ideal.mem_map_of_mem _ hb
  change algebraMap B _ b ∈ (maximalIdeal (S k)).map G
  rw [← hv]
  exact Ideal.mem_map_of_mem G hv'
end

theorem chart_noeth {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]
    {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A) :
    IsNoetherianRing (Chart A x) := by
  classical
  let r := ratio A x h
  have : Algebra.FiniteType A (Chart A x) := by
    constructor
    refine ⟨{r 1,r 2},eq_top_iff.mpr ?_⟩
    intro z hz
    clear hz
    induction z using chart_induction h with
    | base a => exact Subalgebra.algebraMap_mem _ _
    | r1 => exact Algebra.subset_adjoin (by simp [r])
    | r2 => exact Algebra.subset_adjoin (by simp [r])
    | add a b ha hb => exact add_mem ha hb
    | mul a b ha hb => exact mul_mem ha hb
  exact Algebra.FiniteType.isNoetherianRing A _

section
variable {k B : Type u} [Field k] [CommRing B] [IsNoetherianRing B]
    (P : Ideal B) [P.IsMaximal]
theorem nonsmooth (g : S k) (G : S k →+* AdicCompletion P B)
    (hg : Function.Surjective G) (he : RingHom.ker G = Ideal.span {g})
    (hn : ¬ IsRegularLocalRing (Localization.AtPrime P)) :
    g ∈ maximalIdeal (S k)^2 := by
  have := completed_local P
  have := IsLocalHom.of_surjective G hg
  have hmem : g ∈ maximalIdeal (S k) := by
    rw [← maximalIdeal_comap G,Ideal.mem_comap, show G g = 0 from
      RingHom.mem_ker.mp (by rw [he];exact Ideal.subset_span rfl)]
    exact zero_mem _
  by_contra h
  have : IsRegularLocalRing (S k) := (CompleteRegularPowerSeries.overField k 3).2.1
  have := regularLocalRing_quotient_span_singleton hmem h
  have : IsRegularLocalRing (AdicCompletion P B) :=
    IsRegularLocalRing.of_ringEquiv ((Ideal.quotEquivOfEq he.symm).trans
      (RingHom.quotientKerEquivOfSurjective hg))
  exact hn (descend P)
end
section
variable {k : Type u} [Field k] (g : S k)
theorem factor_local (hg : g ∈ maximalIdeal (S k)) :
    IsLocalRing (S k ⧸ Ideal.span {g}) := by
  have : Nontrivial (S k ⧸ Ideal.span {g}) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (by rwa [Ideal.span_singleton_le_iff_mem]))
  exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

theorem complete_factor [IsLocalRing (S k ⧸ Ideal.span {g})] :
    IsAdicComplete (maximalIdeal (S k ⧸ Ideal.span {g})) (S k ⧸ Ideal.span {g}) := by
  obtain ⟨_, hreg, hcomplete, _⟩ := CompleteRegularPowerSeries.overField k 3
  have : IsRegularLocalRing (S k) := hreg
  have : IsAdicComplete (maximalIdeal (S k)) (S k) := hcomplete
  exact isAdicComplete_of_surjective_local (A := S k) Ideal.Quotient.mk_surjective
end
end GeoVolumeTwo.DoubleCharts

/-! ### The completed local presentation -/
namespace GeoVolumeTwo.DoubleCharts
open MvPowerSeries

section
variable {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]
  {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
  {F : Series A →+* Hat A} {f g : Series A} {a b : ResidueField A}
  (p : Chart A x →+* ResidueField A)
  (hp : p.comp (algebraMap A _) = residue A)
  (h1 : p (ratio A x h 1) = a) (h2 : p (ratio A x h 2) = b)

include hp in
omit [IsNoetherianRing A] in
theorem point_maximal : (RingHom.ker p).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro z
  obtain ⟨y,rfl⟩ := residue_surjective z
  exact ⟨_,RingHom.congr_fun hp y⟩

include hp h1 h2 in
omit [IsNoetherianRing A] in
theorem residue_compat {R : Type u} [CommRing R] (J : Ideal R)
    (l : Chart A x →+* R) (σ : ResidueField A →+* R)
    (hl : ∀ y, σ (residue A y) - l (algebraMap A _ y) ∈ J)
    (hu : σ a - l (ratio A x h 1) ∈ J)
    (hv : σ b - l (ratio A x h 2) ∈ J) (w : Chart A x) :
    σ (p w) - l w ∈ J := by
  rw [← Ideal.Quotient.eq]
  induction w using chart_induction h with
  | base y =>
    rw [show p (algebraMap A _ y) = residue A y from RingHom.congr_fun hp y]
    exact Ideal.Quotient.eq.mpr (hl _)
  | r1 => rw [h1];exact Ideal.Quotient.eq.mpr hu
  | r2 => rw [h2];exact Ideal.Quotient.eq.mpr hv
  | add y z hy hz => simp only [map_add,hy,hz]
  | mul y z hy hz => simp only [map_mul,hy,hz]

omit [IsNoetherianRing A] in
theorem coeff_compare {R : Type u} [CommRing R] (J : Ideal R)
    (e : Hat A →+* R) (l : A →+* R) (he : ∀ y, e (algebraMap A _ y) = l y)
    (hl : ∀ y ∈ maximalIdeal A, l y ∈ J)
    (H : Presentation A x F f) (y : A) : e (F (C (residue A y))) - l y ∈ J := by
  have hm : (maximalIdeal A).map (algebraMap A (Hat A)) ≤ J.comap e := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change e (algebraMap A _ z) ∈ J
    rw [he]
    exact hl _ hz
  have hh := hm (H.2.1 y)
  rwa [Ideal.mem_comap,map_sub,he] at hh

include hp h1 h2 in
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem forward (H : Presentation A x F f) :
    let P := RingHom.ker p
    let D := AdicCompletion P (Chart A x)
    let j := algebraMap (Chart A x) D
    let i := algebraMap A (Chart A x)
    ∃ (e : Hat A →+* D) (G : Series A →+* D),
      (∀ y, e (algebraMap A _ y) = j (i y)) ∧
      (∀ c, G (C c) = e (F (C c))) ∧
      (∀ w, G (subst (change a b) w) = e (F w)) ∧
      Function.Surjective G ∧
      G (X 0) = j (i (x 0)) ∧ G (C a + X 1) = j (ratio A x h 1) ∧
      G (C b + X 2) = j (ratio A x h 2) ∧
      ∀ y, G (C (residue A y)) - j (i y) ∈ P.map j := by
  intro P D j i
  let B : Type u := Chart A x
  have hb : IsNoetherianRing B := chart_noeth h
  have hm : P.IsMaximal := point_maximal p hp
  have hd : IsLocalRing D := completed_local P
  have hn : IsNoetherianRing D := P103.Ch07.CompletedNoetherian.completed_noetherian B P
  have hj : P.map j = maximalIdeal D := completed_max P
  have hc : IsAdicComplete (maximalIdeal D) D := by
    rw [← hj]
    exact AdicCompletion.isAdicComplete_self P P.fg_of_isNoetherianRing
  have hi (y : A) (hy : y ∈ maximalIdeal A) : j (i y) ∈ maximalIdeal D := by
    rw [← hj]
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker, show p (i y) = residue A y from RingHom.congr_fun hp y,residue_eq_zero_iff]
    exact hy
  obtain ⟨e,he⟩ := extend (maximalIdeal A) (maximalIdeal D) (j.comp i) hi
  let σ := (e.comp F).comp C
  have hσ (y : A) : σ (residue A y) - j (i y) ∈ maximalIdeal D :=
    coeff_compare _ e (j.comp i) he hi H y
  have hs (w : B) : σ (p w) - j w ∈ P.map j := by
    obtain ⟨y,hy⟩ := residue_surjective (p w)
    have hy' : i y - w ∈ P := by
      rw [RingHom.mem_ker,map_sub,show p (i y) = residue A y from RingHom.congr_fun hp y,hy,sub_self]
    have hmem := Ideal.mem_map_of_mem j hy'
    rw [map_sub] at hmem
    rw [← hy]
    have hh := hσ y
    rw [← hj] at hh
    simpa only [sub_add_sub_cancel] using add_mem hh hmem
  have hbij := residue_completion p σ hs
  let u := ratio A x h 1
  let v := ratio A x h 2
  let Y : Fin 3 → D := ![j (i (x 0)),j u-σ a,j v-σ b]
  have hY (n : Fin 3) : Y n ∈ maximalIdeal D := by
    fin_cases n
    · exact hi _ (h ▸ Ideal.subset_span (Set.mem_range_self 0))
    · change j u - σ a ∈ _
      rw [← hj,← h1,← neg_sub]
      exact neg_mem (hs u)
    · change j v - σ b ∈ _
      rw [← hj,← h2,← neg_sub]
      exact neg_mem (hs v)
  obtain ⟨G,hG,_,hC,hX,hb',_⟩ :=
    PowerSeriesEvaluation.evaluation (ResidueField A) D σ hbij 3 Y hY
  have ht : G (X 0) = j (i (x 0)) := hX 0
  have hu : G (C a + X 1) = j u := by
    rw [map_add,hC,hX]
    exact add_sub_cancel _ _
  have hv : G (C b + X 2) = j v := by
    rw [map_add,hC,hX]
    exact add_sub_cancel _ _
  let L : Series A →ₐ[ResidueField A] Series A := substAlgHom (change_ok a b)
  have eq : G.comp L.toRingHom = e.comp F := by
    apply series_ext (maximalIdeal D)
    · intro c
      change G (L (C c)) = _
      rw [show L (C c) = C c from L.commutes c,hC]
      rfl
    · intro n
      change G (L (X n)) = e (F (X n))
      rw [show L (X n) = change a b n from substAlgHom_X _ _,H.2.2.1,he]
      fin_cases n
      · exact ht
      · change G (X 0 * (C a+X 1)) = j (i (x 1))
        rw [map_mul,ht,hu,← map_mul,mul_comm]
        exact congrArg j (ratio_spec h 1)
      · change G (X 0 * (C b+X 2)) = j (i (x 2))
        rw [map_mul,ht,hv,← map_mul,mul_comm]
        exact congrArg j (ratio_spec h 2)
    · intro n
      change G (L (X n)) ∈ _
      rw [show L (X n) = change a b n from substAlgHom_X _ _]
      apply map_nonunit G
      rw [const_zero]
      fin_cases n <;> simp [change]
  refine ⟨e,G,he,hC,?_,?_,ht,hu,hv,?_⟩
  · intro w
    rw [← substAlgHom_apply (R := ResidueField A) (change_ok a b)]
    exact RingHom.congr_fun eq w
  · apply onto G hb'.2
    intro w
    induction w using chart_induction h with
    | base y =>
      obtain ⟨r,hr⟩ := H.1 (algebraMap A (Hat A) y)
      exact ⟨L r, (RingHom.congr_fun eq r).trans (by rw [RingHom.comp_apply,hr,he];rfl)⟩
    | r1 => exact ⟨_,hu⟩
    | r2 => exact ⟨_,hv⟩
    | add a b ha hb => rw [map_add];exact add_mem ha hb
    | mul a b ha hb => rw [map_mul];exact mul_mem ha hb
  · intro y
    rw [hC,hj]
    exact hσ y
end
end GeoVolumeTwo.DoubleCharts
namespace GeoVolumeTwo.DoubleCharts
open MvPowerSeries

section
variable {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]
  {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
  {F : Series A →+* Hat A} {f g : Series A} {a b : ResidueField A}
  (p : Chart A x →+* ResidueField A)
  (hp : p.comp (algebraMap A _) = residue A)
  (h1 : p (ratio A x h 1) = a) (h2 : p (ratio A x h 2) = b)

include hp h1 h2 in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem backward (H : Presentation A x F f) (hs : Strict f g a b)
    (hg : g ∈ maximalIdeal (Series A)) :
    let D := AdicCompletion (RingHom.ker p) (Chart A x)
    let j := algebraMap (Chart A x) D
    let i := algebraMap A (Chart A x)
    ∀ (e : Hat A →+* D) (G : Series A →+* D),
      (∀ y, e (algebraMap A _ y) = j (i y)) →
      (∀ c, G (C c) = e (F (C c))) →
      G (X 0) = j (i (x 0)) → G (C a + X 1) = j (ratio A x h 1) →
      G (C b + X 2) = j (ratio A x h 2) →
      RingHom.ker G ≤ Ideal.span {g} := by
  intro D j i e G he hc ht hu hv
  let R := DivRing g
  let m := Ideal.Quotient.mk (Ideal.span {g})
  have hr : IsLocalRing R := factor_local g hg
  let J := maximalIdeal R
  have hr' : IsAdicComplete J R := complete_factor g
  have hl : IsLocalHom m := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨φ,ψ,hφ,hψ,hu',hv'⟩ := strict_map h H hs
  have hbase (y) : φ (algebraMap A (Hat A) y) = ψ (i y) := (RingHom.congr_fun hψ y).symm
  have hlocal : maximalIdeal A ≤ J.comap (ψ.comp i) := by
    rw [← h,Ideal.span_le]
    rintro _ ⟨n,rfl⟩
    change ψ (i (x n)) ∈ J
    rw [← hbase,← H.2.2.1,hφ,subst_X (change_ok a b)]
    apply map_nonunit m
    rw [const_zero]
    fin_cases n <;> simp [change]
  let σ := m.comp (C : ResidueField A →+* Series A)
  have hσ (y) : σ (residue A y) - ψ (i y) ∈ J := by
    have hh := coeff_compare J φ (ψ.comp i) hbase hlocal H y
    rw [hφ,subst_C] at hh
    exact hh
  have hmem (n : Fin 3) (c : ResidueField A) :
      σ c - m (C c + X n) ∈ J := by
    change m (C c) - m (C c + X n) ∈ J
    rw [map_add,sub_add_cancel_left]
    exact neg_mem (map_nonunit m _ (mem_var _))
  have hP : RingHom.ker p ≤ J.comap ψ := by
    intro w hw
    have hres := residue_compat h p hp h1 h2 J ψ σ hσ
      (by rw [hu'];exact hmem 1 a) (by rw [hv'];exact hmem 2 b) w
    rw [RingHom.mem_ker.mp hw,map_zero,zero_sub,neg_mem_iff] at hres
    exact hres
  obtain ⟨r,hj⟩ := extend (RingHom.ker p) J ψ hP
  have heq : φ = r.comp e := by
    apply unique_extension (maximalIdeal A) J
    · intro y
      rw [RingHom.comp_apply,he,hj,hbase]
    · intro y hy
      rw [hbase]
      exact hlocal hy
  have hC (c) : r (G (C c)) = m (C c) := by
    rw [hc,← RingHom.comp_apply,← heq,hφ,subst_C]
  have hX (n : Fin 3) : r (G (X n)) = m (X n) := by
    fin_cases n
    · change r (G (X 0)) = m (X 0)
      rw [ht,hj,← hbase,← H.2.2.1,hφ,subst_X (change_ok a b)]
      rfl
    · have hh := congrArg r hu
      rw [hj,hu',map_add,map_add,hC,map_add] at hh
      exact add_left_cancel hh
    · have hh := congrArg r hv
      rw [hj,hv',map_add,map_add,hC,map_add] at hh
      exact add_left_cancel hh
  have hg' : m = r.comp G := series_ext J _ _ (fun c => (hC c).symm)
    (fun n => (hX n).symm) (fun n => map_nonunit m _ (mem_var n))
  intro w hw
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change m w = 0
  rw [hg',RingHom.comp_apply,RingHom.mem_ker.mp hw,map_zero]

include h in
theorem killed_by_division (H : Presentation A x F f) (hs : Strict f g a b)
    (e : Hat A →+* AdicCompletion (RingHom.ker p) (Chart A x))
    (G : Series A →+* AdicCompletion (RingHom.ker p) (Chart A x))
    (he : ∀ w, G (subst (change a b) w) = e (F w))
    (ht : G (X 0) = algebraMap (Chart A x) _ (algebraMap A _ (x 0))) :
    Ideal.span {g} ≤ RingHom.ker G := by
  let D := AdicCompletion (RingHom.ker p) (Chart A x)
  have : IsNoetherianRing (Chart A x) := chart_noeth h
  have hF : F f = 0 := RingHom.mem_ker.mp (by rw [H.2.2.2]; exact Ideal.subset_span rfl)
  have hh := he f
  rw [hs.1,hF,map_zero,map_mul,map_pow,ht,← map_pow] at hh
  rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
  have hr : IsSMulRegular D ((algebraMap A (Chart A x) (x 0))^2) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem (chart_ideal h).2 _)
  apply hr
  dsimp only
  rw [smul_zero]
  rw [← Algebra.smul_def] at hh
  exact hh
end

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem charts : Specs.GeoVolumeTwo.DoubleCharts.charts.{u} := by
  intro A _ _ HA x h F f q H hq hf
  have : IsAlgClosed (ResidueField A) := HA.2.2.1
  unfold LocalChart
  intro B i r K
  refine ⟨fibre h H hf hq,?_,?_⟩
  · intro p hp
    exact chart_relation h H hf p (RingHom.id K) (fun y => (RingHom.congr_fun hp y).symm)
  intro a b hab
  refine ⟨point_lift h H hq hf a b hab,?_⟩
  intro p hp h1 h2 P D j
  obtain ⟨g,hs,hg⟩ := division K q f hq hf a b
  have hg' : g ∈ maximalIdeal (Series A) := by
    obtain ⟨w,hw⟩ := hg
    rw [plane_eq,sub_eq_iff_eq_add] at hw
    rw [const_zero,hw]
    simp [plane,hab]
  obtain ⟨e,G,he,hc,heq,hG,ht,hu,hv,hm⟩ := forward h p hp h1 h2 H
  have hk : RingHom.ker G = Ideal.span {g} :=
    le_antisymm (backward h p hp h1 h2 H hs hg' e G he hc ht hu hv)
      (killed_by_division h p H hs e G heq ht)
  refine ⟨g,G,hs,hG,hk,ht,hu,hv,hm,fun hn => ?_⟩
  have hb : IsNoetherianRing B := chart_noeth h
  have hp' : P.IsMaximal := point_maximal p hp
  have hsing := nonsmooth P g G hG hk hn
  exact ⟨hsing,successor K q f g a b hf hs hsing⟩

end GeoVolumeTwo.DoubleCharts

namespace GeoVolumeTwo.DoubleCharts
section
variable {k : Type u} [Field k] {q : Quad k} {t x z : k}

theorem rotate_at (q : Quad k) (t x z : k) :
    (rotate q).atPt x z t = q.atPt t x z := by
  simp [Quad.atPt,Quad.val,rotate]
  ring

theorem rotate_nonsquare (h : ¬ q.square) : ¬ (rotate q).square := by
  rintro ⟨s,a,b,c,hs⟩
  apply h
  refine ⟨s,c,a,b,fun t x z => ?_⟩
  rw [← rotate_at,hs]
  ring

theorem rotate_singular (h : q.singular t x z) : (rotate q).singular x z t := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  refine ⟨by rw [rotate_at,h0],?_,?_,?_⟩ <;> simp only [rotate]
  · linear_combination h2
  · linear_combination h3
  · linear_combination h1

theorem crossing [IsAlgClosed k] (hn : ¬ q.square) (h : q.singular t x z)
    (ht : t ≠ 0) : Crossing q := by
  have hs : q.singular 1 (x/t) (z/t) := by
    obtain ⟨h0,h1,h2,h3⟩ := h
    refine ⟨?_,?_,?_,?_⟩
    · simp only [Quad.atPt,Quad.val,RingHom.id_apply] at h0 ⊢
      field_simp
      linear_combination h0
    · field_simp
      linear_combination h1
    · field_simp
      linear_combination h2
    · field_simp
      linear_combination h3
  obtain ⟨hsp,hd⟩ := factors _ _ _ hs hn
  refine ⟨_,_,hs,hsp,?_⟩
  rintro y u v ⟨_,_,hu,hv⟩
  rw [← sub_eq_zero,← sub_eq_zero (a := v)]
  apply unique_radical _ _ _ _ _ hd
  · linear_combination hu - y*hs.2.2.1
  · linear_combination hv - y*hs.2.2.2

theorem classification : Specs.GeoVolumeTwo.DoubleCharts.classification.{u} := by
  intro k _ _ q hn
  by_cases hs : Smooth q
  · exact Or.inl hs
  unfold Smooth at hs
  push Not at hs
  obtain ⟨t,x,z,h,ht⟩ := hs
  right
  by_cases ht' : t = 0
  · right
    by_cases hx : x = 0
    · exact Or.inr (crossing (rotate_nonsquare (rotate_nonsquare hn))
        (rotate_singular (rotate_singular h)) (ht ht' hx))
    exact Or.inl (crossing (rotate_nonsquare hn) (rotate_singular h) hx)
  exact Or.inl (crossing hn h ht')
end
end GeoVolumeTwo.DoubleCharts

namespace GeoVolumeTwo.DoubleCharts
open private inverseLimitEquiv from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.ComparePolynomialLocalCompletions

/-- The canonical comparison with the completed chart after base change.
The algebra B can in particular be any affine blowup chart. -/
theorem completedBaseChange (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A]
    (B : Type u) [CommRing B] [Algebra A B] (P : Ideal B)
    (h : (maximalIdeal A).map (algebraMap A B) ≤ P) :
    let T := B ⊗[A] Hat A
    let i := algebraMap B T
    ∃ E : AdicCompletion P B ≃+* AdicCompletion (P.map i) T,
      ∀ b, E (algebraMap B _ b) = algebraMap T _ (i b) := by
  intro T i
  have aux (n : ℕ) : ∃ e : (B ⧸ P^n) ≃+* (T ⧸ P.map i ^ n),
      ∀ b, e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (i b) := by
    rw [← Ideal.map_pow]
    let f := RingEquiv.ofBijective _ (completion A B P h n)
    let g := Algebra.TensorProduct.quotientTensorEquiv (R := A) A (Hat A) B (P^n)
    exact ⟨f.trans g.toRingEquiv,fun _ => rfl⟩
  choose e he using aux
  exact inverseLimitEquiv P (P.map i) e i he
end GeoVolumeTwo.DoubleCharts

namespace GeoVolumeTwo.DoubleCharts

private theorem to_field {A : CommRingCat.{u}} [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
    {L : Type u} [Field L] (j : Chart A x →+* L) (hj : Function.Surjective j)
    (s : ResidueField A →+* L) (hs : ∀ a, s (residue A a) = j (algebraMap A _ a)) :
    ∃ p : Chart A x →+* ResidueField A,
      p.comp (algebraMap A _) = residue A ∧ RingHom.ker p = RingHom.ker j := by
  let K := ResidueField A
  let : Algebra K L := s.toAlgebra
  let e := MvPolynomial.aeval (R := K) ![j (ratio A x h 1),j (ratio A x h 2)]
  have he : Function.Surjective e := by
    intro z
    obtain ⟨w,rfl⟩ := hj z
    change j w ∈ e.range
    induction w using chart_induction h with
    | base y => exact ⟨MvPolynomial.C (residue A y), (e.commutes _).trans (hs y)⟩
    | r1 => exact ⟨MvPolynomial.X 0, MvPolynomial.aeval_X _ _⟩
    | r2 => exact ⟨MvPolynomial.X 1, MvPolynomial.aeval_X _ _⟩
    | add a b ha hb => rw [map_add];exact add_mem ha hb
    | mul a b ha hb => rw [map_mul];exact mul_mem ha hb
  have : Algebra.IsAlgebraic K L := by
    rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
    have h' := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing e.toRingHom he
    rwa [show e.toRingHom.comp MvPolynomial.C = algebraMap K L from RingHom.ext e.commutes] at h'
  let φ : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp j, RingHom.ext (fun y => (congrArg φ (hs y).symm).trans (φ.commutes (residue A y))),?_⟩
  ext y
  change φ (j y) = 0 ↔ j y = 0
  rw [map_eq_zero_iff φ φ.injective]

/-- Every closed point in the exceptional fibre admits the residue map used
in LocalChart, including for a nonreduced conic. -/
theorem closed_point {A : CommRingCat.{u}} [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    {x : Fin 3 → A} (h : Ideal.span (Set.range x) = maximalIdeal A)
    (P : Ideal (Chart A x)) [P.IsMaximal]
    (hp : (maximalIdeal A).map (algebraMap A (Chart A x)) ≤ P) :
    ∃ p : Chart A x →+* ResidueField A,
      p.comp (algebraMap A _) = residue A ∧ RingHom.ker p = P := by
  let K := ResidueField A
  let L := Chart A x ⧸ P
  let : Field L := Ideal.Quotient.field P
  let j := Ideal.Quotient.mk P
  let i := algebraMap A (Chart A x)
  let s : K →+* L := Ideal.Quotient.lift (maximalIdeal A) (j.comp i)
    (fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mpr (hp (Ideal.mem_map_of_mem i hy)))
  obtain ⟨p,hp',he⟩ := to_field (L := L) h j Ideal.Quotient.mk_surjective s (fun _ => rfl)
  exact ⟨p,hp',he.trans Ideal.mk_ker⟩
end GeoVolumeTwo.DoubleCharts
