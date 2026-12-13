import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubicOrders
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubicImage
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortCubicUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticPoles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticSpread
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMatrixAction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneGenusFromTwistSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneHypersurfaceTwistSequence
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortCubic
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace

namespace GeoVolumeTwo.ShortCubic
universe u
noncomputable section
open MvPolynomial
section Reduction
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

abbrev Terms (R : Type u) [CommRing R] := (Fin 3 × ℕ) →₀ R

def expand (f : R →+* T) (x t : T) (p : Terms R) : T :=
  p.sum fun i c => f c * x ^ i.1.val * t ^ i.2

def timesX (z : Bool) (a b : R) (i : Fin 3 × ℕ) (r : R) : Terms R :=
  if h : i.1.val + 1 < 3 then Finsupp.single (⟨i.1.val+1,h⟩,i.2) r
  else Finsupp.single (0,i.2 + if z then 2 else 1) r +
       Finsupp.single (1,i.2 + if z then 0 else 2) (-(a*r)) +
       Finsupp.single (0,i.2 + if z then 0 else 3) (-(b*r))

def reduced (z : Bool) (a b x t : T) : Prop :=
  x^3 = t^(if z then 2 else 1 : ℕ) - a*x*t^(if z then 0 else 2 : ℕ) -
    b*t^(if z then 0 else 3 : ℕ)

lemma expand_add (f : R →+* T) (x t : T) (p q : Terms R) :
    expand f x t (p+q) = expand f x t p + expand f x t q :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

lemma expand_term (f : R →+* T) (x t : T) (i : Fin 3 × ℕ) (r : R) :
    expand f x t (Finsupp.single i r) = f r * x^i.1.val * t^i.2 :=
  Finsupp.sum_single_index (by simp)

lemma expand_timesX (z : Bool) (a b : R) (f : R →+* T) (x t : T)
    (h : reduced z (f a) (f b) x t) (i : Fin 3 × ℕ) (r : R) :
    expand f x t (timesX z a b i r) = f r * x^i.1.val * t^i.2 * x := by
  unfold timesX
  split
  · rw [expand_term,pow_succ]; ring
  · have hi : i.1.val = 2 := by omega
    rw [expand_add,expand_add,expand_term,expand_term,expand_term,hi]
    simp only [Fin.val_zero, Fin.val_one, pow_add, map_neg, map_mul]
    unfold reduced at h
    conv_rhs => rw [show f r * x^2 * t^i.2 * x = f r * x^3 * t^i.2 by ring,h]
    ring

lemma expand_sum (f : R →+* T) (x t : T) (p : Terms R) (g : Fin 3 × ℕ → R → Terms R) :
    expand f x t (p.sum g) = p.sum fun i r => expand f x t (g i r) :=
  Finsupp.sum_sum_index (by simp) (by simp [add_mul])

def timesT (i : Fin 3 × ℕ) (r : R) : Terms R := Finsupp.single (i.1,i.2+1) r

lemma normal_form {N : Type u} (z : Bool) (a b : R) (k : N → Bool)
    (P : MvPolynomial N R) :
    ∃ p : Terms R, ∀ (T : Type u) [CommRing T] (f : R →+* T) (x t : T), reduced z (f a) (f b) x t →
      eval₂Hom f (fun j => if k j then x else t) P = expand f x t p := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    exact ⟨Finsupp.single (0,0) r, by intros; simp [expand_term]⟩
  | add P Q ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p+q, fun T _ f x t h => by rw [map_add,hp T f x t h,hq T f x t h,expand_add]⟩
  | mul_X P j ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.sum (if k j then timesX z a b else timesT),fun T _ f x t h => ?_⟩
    rw [map_mul,hp T f x t h,eval₂Hom_X',expand_sum]
    unfold expand at *
    rw [Finsupp.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact (expand_timesX z a b f x t h i _).symm
    · simp [timesT,Finsupp.sum_single_index,pow_succ,mul_assoc]

def weight (z : Bool) (i : Fin 3 × ℕ) : ℕ :=
  (if z then 2 else 1)*i.1.val + 3*i.2

lemma weight_inj (z : Bool) : Function.Injective (weight z) := by
  intro i j h
  unfold weight at h
  apply Prod.ext
  · apply Fin.ext; cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  · cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> omega

lemma extreme (z : Bool) {p : Terms R} (hp : p ≠ 0) :
    ∃ i ∈ p.support, ∀ j ∈ p.support, if z then weight z j ≤ weight z i
      else weight z i ≤ weight z j := by
  cases z
  · exact p.support.exists_min_image _ (Finsupp.support_nonempty_iff.mpr hp)
  · exact p.support.exists_max_image _ (Finsupp.support_nonempty_iff.mpr hp)

/-- Read a single coefficient along the section after clearing powers
of the local parameter on the punctured neighbourhood. -/
lemma leading_term (z : Bool) (p : Terms R) (f : R →+* S) (o : S →+* R)
    (of' : ∀ r, o (f r) = r) (d a b : S) (hd : o d = 0) (ha : o a = 1) (hb : o b = 1)
    (g : S →+* T) (hg : Function.Injective g) (hu : IsUnit (g d))
    (x t : T)
    (hx : if z then x * (g d)^2 = g a else x = g a * g d)
    (ht : if z then t * (g d)^3 = g b else t = g b * (g d)^3)
    (h : expand (g.comp f) x t p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨i,hi,hmin⟩ := extreme z hn
  let n := weight z i
  let k := fun j => if z then n - weight z j else weight z j - n
  let c := fun j : Fin 3 × ℕ => f (p j) * a^j.1.val * b^j.2 * d^(k j)
  have hc : ∑ j ∈ p.support, c j = 0 := by
    apply hg
    rw [map_sum,map_zero]
    unfold expand Finsupp.sum at h
    cases z
    · apply (hu.pow n).mul_left_cancel
      rw [Finset.mul_sum,mul_zero,← h]
      apply Finset.sum_congr rfl
      intro j hj
      have hn : n ≤ j.1.val + 3*j.2 := by simpa [n,weight] using hmin j hj
      simp only [Bool.false_eq_true,ite_false] at hx ht
      simp only [c,k,weight,Bool.false_eq_true,ite_false,one_mul,map_mul,map_pow,
        RingHom.comp_apply,hx,ht,mul_pow,← pow_mul]
      have e := pow_add (g d) n (j.1.val + 3*j.2 - n)
      rw [Nat.add_sub_of_le hn,pow_add] at e
      linear_combination -g (f (p j)) * (g a)^j.1.val * (g b)^j.2 * e
    · rw [← zero_mul ((g d)^n),← h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hn : 2*j.1.val + 3*j.2 ≤ n := hmin j hj
      simp only [ite_true] at hx ht
      simp only [c,k,weight,ite_true,map_mul,map_pow,RingHom.comp_apply,← hx,← ht,
        mul_pow,← pow_mul]
      have e := pow_add (g d) (2*j.1.val + 3*j.2) (n - (2*j.1.val + 3*j.2))
      rw [Nat.add_sub_of_le hn,pow_add] at e
      linear_combination -g (f (p j)) * x^j.1.val * t^j.2 * e
  have hh := congrArg o hc
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at hh
  · exact (Finsupp.mem_support_iff.mp hi) (by simpa [c,k,n,of',ha,hb] using hh)
  · intro j hj hji
    have hne : weight z j ≠ weight z i := fun h => hji (weight_inj z h)
    have hpos : k j ≠ 0 := by
      specialize hmin j hj
      unfold k n
      cases z <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hmin ⊢ <;> omega
    simp [c,hd,hpos]

end Reduction
end
end GeoVolumeTwo.ShortCubic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u
noncomputable section
namespace GeoVolumeTwo.ShortCubic

lemma delta {R : Type u} [CommRing R] (a b : R) :
    (WeierstrassCurve.mk 0 0 0 a b).Δ = -16 * (4*a^3 + 27*b^2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem discriminant : Specs.GeoVolumeTwo.ShortCubic.discriminant.{u} := by
  intro K _ a b h6
  have h2 : (2 : K) ≠ 0 := fun h => h6 (by linear_combination 3 * h)
  have h3 : (3 : K) ≠ 0 := fun h => h6 (by linear_combination 2 * h)
  refine ⟨delta a b, ?_, ?_⟩
  · intro hd x y z hp he
    unfold equation at he
    by_cases hz : z = 0
    · subst z
      have hx : x = 0 := by simpa using he.symm
      subst x
      simpa using hp
    by_cases hy : y = 0
    · subst y
      by_cases hx : 3*x^2 + a*z^2 = 0
      · have ha : a*z^2 = -3*x^2 := by linear_combination hx
        have hb : b*z^3 = 2*x^3 := by linear_combination -he - x * hx
        exfalso
        apply mul_ne_zero hd (pow_ne_zero 6 hz)
        calc
          _ = 4*(a*z^2)^3 + 27*(b*z^3)^2 := by ring
          _ = 0 := by rw [ha,hb]; ring
      exact Or.inl hx
    exact Or.inr (Or.inl (mul_ne_zero (mul_ne_zero h2 hy) hz))
  · intro h hd
    by_cases ha : a = 0
    · subst a
      have hb : b = 0 := by
        apply (pow_eq_zero_iff (n := 2) (by decide)).mp
        apply (mul_eq_zero.mp (show (3:K)^3*b^2 = 0 by linear_combination hd)).resolve_left
        exact pow_ne_zero _ h3
      subst b
      simpa using h 0 0 1 (by simp) (by simp [equation])
    have hs := h (-3*b) 0 (2*a) (Or.inr (Or.inr (mul_ne_zero h2 ha)))
      (by unfold equation; linear_combination b * hd)
    rcases hs with hs | hs | hs
    · apply hs; linear_combination hd
    · simp at hs
    · apply hs; ring

variable {T : Over base.{u}} {p : T ⟶ U} {C : StandardCharts T.left 2}

lemma proper (D : PointedCubic p C) : IsProper D.curve.hom := by
  have := D.closed
  have : IsProper (projectiveSpace T.left 2).hom :=
    SchemeFoundations.ProperProjectiveSpace.isProper _ _
  rw [← Over.w D.inclusion]
  infer_instance

section Plane
attribute [local instance] MvPolynomial.gradedAlgebra
open Specs.SchemeFoundations.SurfaceAdjunction
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (immersion Equation)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientMapValue)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model)
open SchemeFoundations
variable {K : Type u} [Field K]

open MvPolynomial in
def cubic (a b : K) : Equation K 3 :=
  ⟨X 1 ^ 2 * X 2 - (X 0 ^ 3 + MvPolynomial.C a * X 0 * X 2 ^ 2 + MvPolynomial.C b * X 2 ^ 3),
    Submodule.sub_mem _
      ((isHomogeneous_X_pow 1 2).mul (isHomogeneous_X K 2))
      (((isHomogeneous_X_pow 0 3).add
        ((isHomogeneous_C_mul_X a 0).mul (isHomogeneous_X_pow 2 2))).add
          (isHomogeneous_C_mul_X_pow b 2 3))⟩

lemma cubic_ne_zero (a b : K) : (cubic a b).val ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(1:K),0,0]) h
  simp [cubic] at this

lemma cubic_genus (a b : K) : genus (planeCurveMap (cubic a b)) = 1 := by
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison (.of K) 2
  let I := planeIdeal (cubic a b)
  have : IsClosedImmersion (quotientMapValue I) := ProjHomogeneousQuotients.closedImmersion I
  have : IsClosedImmersion (immersion I M) := by unfold immersion; infer_instance
  obtain ⟨f,w,h,_⟩ := PlaneHypersurfaceTwistSequence.twistSequence
    (cubic a b) (cubic_ne_zero a b) I rfl M
  have e : immersion I M ≫ (Model M.p).hom = planeCurveMap (cubic a b) :=
    PlaneHypersurfaceTwistSequence.immersion_over_base I M
  exact (congrArg (fun p => genus p) e.symm).trans
    (PlaneGenusFromTwistSequence.planeGenus K 3 M (immersion I M) f w h)
end Plane

section Algebra
variable {R : Type u} [CommRing R]

lemma six_unit (f : BaseRing.{u} →+* R) : IsUnit (6 : R) := by
  simpa only [map_ofNat] using
    ((IsLocalization.Away.algebraMap_isUnit (6 : ULift.{u} ℤ)).map f)

lemma base_six (T : Over base.{u}) : IsUnit (6 : Γ(T.left,⊤)) :=
  six_unit (functions T.left (CommRingCat.of BaseRing) T.hom).hom

lemma parameter_unit (p : T ⟶ U) :
    IsUnit (4 * params p (coeff false)^3 + 27 * params p (coeff true)^2) := by
  simpa [disc,coeff,map_ofNat] using
    ((IsLocalization.Away.algebraMap_isUnit disc).map (params p))

lemma parameters (T : Over base.{u}) (a b : Γ(T.left,⊤))
    (h : IsUnit (4*a^3 + 27*b^2)) :
    ∃ p : T ⟶ U, params p (coeff false) = a ∧ params p (coeff true) = b := by
  let f := (functions T.left (CommRingCat.of BaseRing) T.hom).hom
  let g : Poly →+* Γ(T.left,⊤) := MvPolynomial.eval₂Hom f (fun i => if i then b else a)
  have hg : IsUnit (g disc) := by simpa [g,disc,map_ofNat] using h
  let l : Coord →+* Γ(T.left,⊤) := IsLocalization.Away.lift disc hg
  let p : T ⟶ U := Over.homMk ((functions T.left (CommRingCat.of Coord)).symm
    (CommRingCat.ofHom l)) (base_unique _ _)
  have hp : params p = l :=
    congrArg CommRingCat.Hom.hom ((functions T.left (CommRingCat.of Coord)).apply_symm_apply _)
  refine ⟨p, ?_⟩
  rw [hp]
  unfold l coeff
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  simp [g]

/-- The coefficient order on the right is 1, x, y, x², xy, followed by the
monic x³. The coordinate substitution also works on the infinity chart. -/
lemma shorten (h : IsUnit (6 : R)) (c₀ c₁ c₂ c₃ c₄ : R) :
    ∃ s t r a b : R, ∀ (A : Type u) [CommRing A] (f : R →+* A) (x y z : A),
      (y^2*z = x^3 + f c₄*x*y*z + f c₃*x^2*z + f c₂*y*z^2 +
        f c₁*x*z^2 + f c₀*z^3) ↔
      equation (f a) (f b) (x + f r*z) (y - f s*x - f t*z) z := by
  rw [show (6 : R) = 2*3 by ring, IsUnit.mul_iff] at h
  obtain ⟨s,hs⟩ := (show (2 : R) ∣ c₄ from h.1.dvd)
  obtain ⟨t,ht⟩ := (show (2 : R) ∣ c₂ from h.1.dvd)
  obtain ⟨r,hr⟩ := (show (3 : R) ∣ (c₃+s^2) from h.2.dvd)
  have hc : c₃ = 3*r-s^2 := by linear_combination hr
  subst c₄ c₂ c₃
  let a := c₁ + 2*s*t - 3*r^2
  refine ⟨s,t,r,a,c₀+t^2-r^3-a*r,?_⟩
  intro A _ f x y z
  simp only [equation,a,map_mul,map_add,map_sub,map_pow,map_ofNat]
  rw [← sub_eq_zero, ← sub_eq_zero (a := (_ - _ - _) ^ 2 * z)]
  ring

end Algebra

lemma fibre_test {R : Type u} [CommRing R] (h : IsUnit (6 : R)) (a b : R) :
    IsUnit (4*a^3+27*b^2) ↔
    ∀ (K : Type u) [Field K] (f : R →+* K) (x y z : K),
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → equation (f a) (f b) x y z →
      3*x^2 + f a*z^2 ≠ 0 ∨ 2*y*z ≠ 0 ∨ y^2 - 2*f a*x*z - 3*f b*z^2 ≠ 0 := by
  have six (K : Type u) [Field K] (f : R →+* K) : (6 : K) ≠ 0 := by
    simpa only [map_ofNat] using (h.map f).ne_zero
  constructor
  · intro hu K _ f
    apply (discriminant K (f a) (f b) (six K f)).2.mp
    simpa only [map_ofNat,map_mul,map_add,map_pow] using (hu.map f).ne_zero
  · intro hf
    by_contra hn
    obtain ⟨I,hI,hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
    let := Ideal.Quotient.field I
    let f := Ideal.Quotient.mk I
    apply (discriminant _ (f a) (f b) (six _ f)).2.mpr (hf _ f)
    simpa only [map_ofNat,map_mul,map_add,map_pow,f] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

def toFamily (D : PointedCubic p C) (hs : IsSmoothRelativeCurve D.curve.hom)
    (hg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ T.left),
      IsIntegral ((baseChange g).obj D.curve).left ∧ genus (structureMap D.curve g) = 1) :
    Family T.left where
  E := D.curve.left
  π := D.curve.hom
  smooth := hs
  proper := proper D
  geometric K _ _ g := by
    obtain ⟨hi,he⟩ := hg K g
    exact ⟨show ConnectedSpace ((baseChange g).obj D.curve).left from inferInstance,he⟩
  origin := D.origin.left
  section_eq := Over.w D.origin

section Vanishing
variable {X Y : Scheme.{u}}

def cutIdeal {V : X.Opens} (e : Γ(X,V)) : V.toScheme.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {V.topIso.inv e})

def cutMap {V : X.Opens} (e : Γ(X,V)) : (cutIdeal e).subscheme ⟶ X :=
  (cutIdeal e).subschemeι ≫ V.ι

open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false in
lemma global_vanish (f : Y ⟶ X) (e : Γ(X,⊤)) :
    ofIdealTop (Ideal.span {e}) ≤ f.ker ↔ f.appTop e = 0 := by
  rw [Scheme.Hom.ker, le_ofIdeals_iff]
  simp only [Pi.le_def,ofIdealTop_ideal, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker, ← CommRingCat.hom_comp, f.naturality,
    Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  constructor
  · intro h
    apply Y.IsSheaf.section_ext
    intro y _
    obtain ⟨V,hV,hy⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show f y ∈ (⊤ : X.Opens) by simp)
    simp only [homOfLE_leOfHom,map_zero,exists_and_left]
    refine ⟨f ⁻¹ᵁ V,hy.1,le_top,?_⟩
    exact h ⟨V,hV⟩
  · intro h U
    change Y.presheaf.map _ (f.appTop e) = 0
    rw [h,map_zero]

set_option backward.isDefEq.respectTransparency false in
lemma cut_vanish {V : X.Opens} (e : Γ(X,V)) :
    (cutMap e).app V e = 0 := by
  have h : (cutIdeal e).subschemeι.appTop (V.topIso.inv e) = 0 :=
    (global_vanish _ _).mp (ker_subschemeι (cutIdeal e)).ge
  have ht : ⊤ ≤ (cutMap e) ⁻¹ᵁ V := by simp [cutMap]
  have h' : (cutMap e).appLE V ⊤ ht e = 0 := by
    have eq : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
      rw [Scheme.Opens.ι_appLE]; rfl
    rw [← eq, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE] at h
    exact h
  have hzero := congrArg ((cutIdeal e).subscheme.presheaf.map (homOfLE (le_top : (cutMap e) ⁻¹ᵁ V ≤ ⊤)).op) h'
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE_eq_app, map_zero] at hzero
  exact hzero

set_option backward.isDefEq.respectTransparency false in
lemma cut_factor (q : Y ⟶ X) {V : X.Opens} (e : Γ(X,V)) (he : q.app V e = 0) :
    ∃ g : (q ⁻¹ᵁ V).toScheme ⟶ (cutIdeal e).subscheme,
      g ≫ cutMap e = (q ⁻¹ᵁ V).ι ≫ q := by
  let r := q.resLE V (q ⁻¹ᵁ V) le_rfl
  have h : (cutIdeal e).subschemeι.ker ≤ r.ker := by
    rw [ker_subschemeι]
    apply (global_vanish r (V.topIso.inv e)).mpr
    unfold r Scheme.Hom.appTop
    rw [Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply,
      CommRingCat.comp_apply, ← CommRingCat.comp_apply V.topIso.inv V.topIso.hom,
      Iso.inv_hom_id, CommRingCat.id_apply, he, map_zero]
  exact ⟨IsClosedImmersion.lift _ _ h, by
    rw [cutMap, ← Category.assoc, IsClosedImmersion.lift_fac, Scheme.Hom.resLE_comp_ι]⟩

variable {ι : Type} (O : ι → X.Opens) (E : ∀ i, Γ(X,O i))

def gluedIdeal : X.IdealSheafData := ⨅ i, (cutMap (E i)).ker

set_option backward.isDefEq.respectTransparency false in
lemma le_ker_of_vanish (cov : iSup O = ⊤) (q : Y ⟶ X)
    (h : ∀ i, q.app (O i) (E i) = 0) : gluedIdeal O E ≤ q.ker := by
  refine le_ofIdeals_iff.mpr fun U a ha => ?_
  change q.app U.1 a = 0
  apply Y.IsSheaf.section_ext
  intro y hy
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show q y ∈ (⊤ : X.Opens) by simp))
  obtain ⟨g,hg⟩ := cut_factor q (E i) (h i)
  have le : gluedIdeal O E ≤ ((q ⁻¹ᵁ O i).ι ≫ q).ker := by
    rw [← hg]
    exact (iInf_le _ i).trans (g.le_ker_comp _)
  have hv := ((q ⁻¹ᵁ O i).ι ≫ q).ideal_ker_le U (le U ha)
  simp only [homOfLE_leOfHom,map_zero,exists_and_left]
  refine ⟨(q ⁻¹ᵁ O i).ι ''ᵁ (q ⁻¹ᵁ O i).ι ⁻¹ᵁ q ⁻¹ᵁ U.1,
    ⟨⟨y,hi⟩,hy,rfl⟩,Set.image_preimage_subset (q ⁻¹ᵁ O i).ι (q ⁻¹ᵁ U.1),?_⟩
  exact hv

set_option backward.isDefEq.respectTransparency false in
lemma vanish_of_le_ker [Finite ι] (qc : ∀ i, QuasiCompact (O i).ι)
    (compat : ∀ j i, (cutMap (E j)).app (O i) (E i) = 0)
    (q : Y ⟶ X) (h : gluedIdeal O E ≤ q.ker) (i : ι) :
    q.app (O i) (E i) = 0 := by
  apply Y.IsSheaf.section_ext
  intro y hy
  obtain ⟨V,hV,hyV,hVO⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show q y ∈ O i from hy)
  have hv : X.presheaf.map (homOfLE hVO).op (E i) ∈ (gluedIdeal O E).ideal ⟨V,hV⟩ := by
    rw [gluedIdeal,ideal_iInf,iInf_apply]
    refine Ideal.mem_iInf.mpr fun j => ?_
    have : QuasiCompact (cutMap (E j)) := by unfold cutMap; infer_instance
    rw [Scheme.Hom.ker_apply,RingHom.mem_ker]
    change (cutMap (E j)).app V _ = 0
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply,
      compat, map_zero]
  have hv' := q.ideal_ker_le ⟨V,hV⟩ (h _ hv)
  change q.app V (X.presheaf.map (homOfLE hVO).op (E i)) = 0 at hv'
  rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply] at hv'
  simp only [homOfLE_leOfHom,map_zero,exists_and_left]
  refine ⟨q ⁻¹ᵁ V,hyV,(TopologicalSpace.Opens.map q.base).map (homOfLE hVO) |>.le,?_⟩
  exact hv'
end Vanishing

section Construction
abbrev plane (T : Over base.{u}) := projectiveSpace T.left 2

def chartEq (p : T ⟶ U) (C : StandardCharts T.left 2) (i : Fin 3) :
    Γ((plane T).left,C.opens i) :=
  let d := fun j => (plane T).hom.appLE ⊤ (C.opens i) (by simp) (params p (coeff j))
  let c := C.coord i
  c 1 ^ 2 * c 2 - (c 0 ^ 3 + d false * c 0 * c 2 ^ 2 + d true * c 2 ^ 3)

set_option backward.isDefEq.respectTransparency false in
lemma chart_overlap (p : T ⟶ U) (C : StandardCharts T.left 2) (i j : Fin 3) :
    (plane T).left.presheaf.map (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ _)).op
        (chartEq p C i) =
      (plane T).left.presheaf.map (homOfLE inf_le_right).op (chartEq p C j) *
        ((plane T).left.presheaf.map (homOfLE inf_le_left).op (C.coord i j))^3 := by
  simp only [chartEq,map_sub,map_add,map_mul,map_pow, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_map]
  rw [← C.overlap i j 0, ← C.overlap i j 1, ← C.overlap i j 2]
  ring

set_option backward.isDefEq.respectTransparency false in
lemma propagate {Y : Scheme.{u}} (q : Y ⟶ (plane T).left) (j : Fin 3)
    (ht : ⊤ ≤ q ⁻¹ᵁ C.opens j) (he : q.app (C.opens j) (chartEq p C j) = 0)
    (i : Fin 3) : q.app (C.opens i) (chartEq p C i) = 0 := by
  have h : q ⁻¹ᵁ C.opens i ≤ q ⁻¹ᵁ (C.opens i ⊓ C.opens j) :=
    le_inf le_rfl (le_top.trans ht)
  have hh := congrArg (q.appLE _ _ h) (chart_overlap p C i j)
  rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app] at hh
  rw [hh, Scheme.Hom.appLE, CommRingCat.comp_apply, he, map_zero, zero_mul]

lemma chart_qc (C : StandardCharts T.left 2) (i : Fin 3) : QuasiCompact (C.opens i).ι := by
  have : IsProper (plane T).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  obtain ⟨e,h,_⟩ := C.affineCoordinates i
  have : QuasiCompact ((C.opens i).ι ≫ (plane T).hom) := by
    rw [← C.over i, ← h]
    infer_instance
  exact QuasiCompact.of_comp _ (plane T).hom

set_option backward.isDefEq.respectTransparency false in
lemma on_iff {W : Over T.left} (q : W ⟶ plane T) :
    OnCubic p C q ↔ ∀ i, q.left.app (C.opens i) (chartEq p C i) = 0 := by
  have h (i : Fin 3) : (plane T).hom.appLE ⊤ (C.opens i) (by simp) ≫ q.left.app (C.opens i) =
      W.hom.appLE ⊤ _ (by simp) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Over.w]
  simp only [OnCubic,equation,chartEq,map_add,map_mul,map_pow,map_sub,sub_eq_zero,
    ← CommRingCat.comp_apply,h]

open Specs.SchemeFoundations.RelativeProjectiveSpace (CoordinateIndices)
set_option backward.isDefEq.respectTransparency false in
lemma infinity (C : StandardCharts T.left 2) :
    ∃ q : Over.mk (𝟙 T.left) ⟶ plane T, IsInfinity C q := by
  let j : Fin 3 := 1
  let N := ULift.{u} (CoordinateIndices j)
  obtain ⟨e,he,hc⟩ := C.affineCoordinates j
  let E := C.affineIso j ≪≫ e
  let v : T.left ⟶ AffineSpace N T.left := AffineSpace.homOfVector (𝟙 _) (fun _ => 0)
  let r := v ≫ E.inv
  have hr : r ≫ E.hom = v := by simp [r]
  have ho : (r ≫ (C.opens j).ι) ≫ (plane T).hom = 𝟙 T.left := by
    rw [Category.assoc, ← C.over j, ← he, ← Category.assoc (C.affineIso j).hom,
      ← Category.assoc]
    change (r ≫ E.hom) ≫ _ = _
    rw [hr]
    exact AffineSpace.homOfVector_over _ _
  have hz (k : CoordinateIndices j) :
      (r ≫ (C.opens j).ι).app (C.opens j) (C.coord j k) = 0 := by
    let V := C.opens j
    have ht : ⊤ ≤ (r ≫ V.ι) ⁻¹ᵁ V := by simp
    have hh : (r ≫ V.ι).appLE V ⊤ ht (C.coord j k) = 0 := by
      have eq : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
        rw [Scheme.Opens.ι_appLE]; rfl
      have hcomp : V.topIso.inv ≫ r.appTop = (r ≫ V.ι).appLE V ⊤ ht := by
        rw [← eq, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        rfl
      rw [← hc k, ← hcomp, ← CommRingCat.comp_apply, Iso.hom_inv_id_assoc]
      change (E.hom.appTop ≫ r.appTop) (AffineSpace.coord T.left (ULift.up k)) = 0
      rw [← Scheme.Hom.comp_appTop, hr]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hzero := congrArg (T.left.presheaf.map (homOfLE
      (le_top : (r ≫ V.ι) ⁻¹ᵁ V ≤ ⊤)).op) hh
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE_eq_app, map_zero] at hzero
    exact hzero
  refine ⟨Over.homMk _ ho,?_,hz ⟨0,by decide⟩,hz ⟨2,by decide⟩⟩
  change (r ≫ (C.opens j).ι) ⁻¹ᵁ C.opens j = ⊤
  simp

set_option backward.isDefEq.respectTransparency false in
theorem existence : Specs.GeoVolumeTwo.ShortCubic.existence.{u} := by
  intro T p C
  let I := gluedIdeal C.opens (chartEq p C)
  let D := Over.mk (I.subschemeι ≫ (plane T).hom)
  let m : D ⟶ plane T := Over.homMk I.subschemeι rfl
  have hc : IsClosedImmersion m.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have rep {W : Over T.left} (q : W ⟶ plane T) :
      OnCubic p C q ↔ ∃! f : W ⟶ D, f ≫ m = q := by
    rw [on_iff]
    constructor
    · intro h
      have hi : m.left.ker ≤ q.left.ker := by
        change I.subschemeι.ker ≤ _
        rw [Scheme.IdealSheafData.ker_subschemeι]
        exact le_ker_of_vanish _ _ C.cover _ h
      let g := IsClosedImmersion.lift _ _ hi
      have hg : g ≫ m.left = q.left := IsClosedImmersion.lift_fac _ _ hi
      have hgo : g ≫ D.hom = W.hom := by
        rw [← Over.w m, ← Category.assoc, hg, Over.w]
      refine ⟨Over.homMk g hgo,Over.OverMorphism.ext hg,?_⟩
      intro f hf
      apply Over.OverMorphism.ext
      apply (cancel_mono m.left).mp
      exact (congrArg (fun k => Over.Hom.left k) hf).trans hg.symm
    · rintro ⟨f,hf,_⟩
      apply vanish_of_le_ker _ _ (chart_qc C)
      · intro j
        exact propagate _ j (by simp [cutMap]) (cut_vanish _)
      · subst q
        exact (Scheme.IdealSheafData.ker_subschemeι I).ge.trans (f.left.le_ker_comp m.left)
  obtain ⟨q,hq⟩ := infinity (T := T) C
  have h : OnCubic p C q := by
    rw [on_iff]
    apply propagate q.left 1 hq.1.ge
    simp only [chartEq,map_sub,map_add,map_mul,map_pow,hq.2.1,hq.2.2]
    ring
  obtain ⟨o,ho,_⟩ := (rep q).mp h
  exact ⟨⟨D,m,hc,rep,o,ho.symm ▸ hq⟩⟩
end Construction

section LocalModel
open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
variable {Y : Scheme.{u}}

lemma ideal_test (D : PointedCubic p C) (q : Y ⟶ (plane T).left) :
    D.inclusion.left.ker ≤ q.ker ↔ ∀ i, q.app (C.opens i) (chartEq p C i) = 0 := by
  have := D.closed
  let r : Over.mk (q ≫ (plane T).hom) ⟶ plane T := Over.homMk q rfl
  change _ ↔ ∀ i, r.left.app (C.opens i) (chartEq p C i) = 0
  rw [← on_iff, D.represents]
  constructor
  · intro h
    let g := IsClosedImmersion.lift _ _ h
    have hg : g ≫ D.inclusion.left = q := IsClosedImmersion.lift_fac _ _ h
    have he : g ≫ D.curve.hom = q ≫ (plane T).hom := by
      rw [← Over.w D.inclusion, ← Category.assoc,hg]
    refine ⟨Over.homMk g he, Over.OverMorphism.ext hg, fun f hf => ?_⟩
    apply Over.OverMorphism.ext
    apply (cancel_mono D.inclusion.left).mp
    exact (congrArg (fun k => Over.Hom.left k) hf).trans hg.symm
  · rintro ⟨g,hg,_⟩
    have h : g.left ≫ D.inclusion.left = q := congrArg (fun k => Over.Hom.left k) hg
    rw [← h]
    exact g.left.le_ker_comp _

lemma chart_ideal (D : PointedCubic p C) (i : Fin 3) :
    D.inclusion.left.ker.comap (C.opens i).ι = cutIdeal (chartEq p C i) := by
  have := D.closed
  apply le_antisymm
  · apply le_map_iff_comap_le.mp
    apply (ideal_test D (cutMap (chartEq p C i))).mpr
    exact propagate _ i (by simp [cutMap]) (cut_vanish _)
  · rw [← ker_fst_of_isClosedImmersion]
    let V := C.opens i
    let f := pullback.fst V.ι D.inclusion.left
    have h : D.inclusion.left.ker ≤ (f ≫ V.ι).ker := by
      unfold f
      rw [pullback.condition]
      exact Scheme.Hom.le_ker_comp _ _
    have he := (ideal_test D _).mp h i
    apply (global_vanish f _).mpr
    have eq : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
      rw [Scheme.Opens.ι_appLE]; rfl
    rw [← eq, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply, he, map_zero]

lemma chart_pullback (D : PointedCubic p C) (i : Fin 3) :
    ∃ j : (cutIdeal (chartEq p C i)).subscheme ⟶ D.curve.left,
      IsPullback (cutIdeal (chartEq p C i)).subschemeι j (C.opens i).ι D.inclusion.left := by
  have := D.closed
  have h := le_map_iff_comap_le.mpr (chart_ideal D i).le
  exact ⟨IsClosedImmersion.lift _ _ h, isPullback_of_isClosedImmersion _ _ _ _
    (IsClosedImmersion.lift_fac _ _ h).symm (by rw [ker_subschemeι,chart_ideal])⟩

/-- The local models work for any realization, with the actual base map. -/
lemma local_property (D : PointedCubic p C) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] :
    P D.curve.hom ↔ ∀ i, P (cutMap (chartEq p C i) ≫ (plane T).hom) := by
  have cov : ⨆ i, D.inclusion.left ⁻¹ᵁ C.opens i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup,C.cover,Scheme.Hom.preimage_top]
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := P) (f := D.curve.hom) _ cov]
  apply forall_congr'
  intro i
  obtain ⟨j,h⟩ := chart_pullback D i
  have h' := isPullback_morphismRestrict D.inclusion.left (C.opens i)
  rw [← h'.isoIsPullback_hom_snd _ _ h, Category.assoc, P.cancel_left_of_respectsIso,
    cutMap, h.w, Category.assoc, Over.w]

lemma smooth_iff (D : PointedCubic p C) :
    IsSmoothRelativeCurve D.curve.hom ↔
      ∀ i, IsSmoothRelativeCurve (cutMap (chartEq p C i) ≫ (plane T).hom) :=
  local_property D (@SmoothOfRelativeDimension 1)

end LocalModel
end GeoVolumeTwo.ShortCubic

namespace GeoVolumeTwo.ShortCubic
open MvPolynomial
open Specs.SchemeFoundations.RelativeProjectiveSpace (CoordinateIndices)

section SmoothAlgebra
variable {R : Type u} [CommRing R] {N : Type u}

abbrev relationIdeal (F : MvPolynomial N R) :=
  Ideal.span (Set.range (fun _ : Unit => F))

abbrev H (F : MvPolynomial N R) := MvPolynomial N R ⧸ relationIdeal F

def pre (F : MvPolynomial N R) (j : N) :
    Algebra.PreSubmersivePresentation R (H F) N Unit where
  toPresentation := Algebra.Presentation.naive (v := fun _ => F)
  map _ := j
  map_inj := Function.injective_of_subsingleton _

lemma pre_jac (F : MvPolynomial N R) (j : N) :
    (pre F j).jacobian = Ideal.Quotient.mk (relationIdeal F) (pderiv j F) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Matrix.det_unique, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  rfl

lemma smooth_affine [Finite N] (hn : Nat.card N = 2) (F : MvPolynomial N R)
    (h : Ideal.span (Set.range fun j => Ideal.Quotient.mk (relationIdeal F) (pderiv j F)) = ⊤) :
    IsSmoothRelativeCurve (Spec.map (CommRingCat.ofHom (algebraMap R (H F)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  have h' : Ideal.span (Set.range fun j => (pre F j).jacobian) = ⊤ := by simpa only [pre_jac] using h
  refine ⟨_,h',?_⟩
  rintro _ ⟨j,rfl⟩
  dsimp only
  let P := pre F j
  let L := Localization.Away P.jacobian
  let Q := Algebra.PreSubmersivePresentation.localizationAway L P.jacobian
  have hu : IsUnit (Q.comp P).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def, IsUnit.mul_iff]
    have hunit : IsUnit (algebraMap (H F) L P.jacobian) := IsLocalization.Away.algebraMap_isUnit P.jacobian
    exact ⟨hunit, by unfold Q; rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]; exact hunit⟩
  let S : Algebra.SubmersivePresentation R L (Unit ⊕ N) (Unit ⊕ Unit) := ⟨Q.comp P,hu⟩
  change RingHom.IsStandardSmoothOfRelativeDimension 1
    ((algebraMap (H F) L).comp (algebraMap R (H F)))
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  apply S.isStandardSmoothOfRelativeDimension
  change (Q.comp P).dimension = 1
  rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [Algebra.Presentation.dimension,hn]


abbrev Vars (i : Fin 3) := ULift.{u} (CoordinateIndices i)

def variableAt (R : Type u) [CommRing R] (i k : Fin 3) : MvPolynomial (Vars.{u} i) R :=
  if h : k = i then 1 else X (ULift.up ⟨k,h⟩)

def polynomial (a b : R) (i : Fin 3) : MvPolynomial (Vars.{u} i) R :=
  let v := variableAt R i
  v 1 ^ 2 * v 2 - (v 0 ^ 3 + C a * v 0 * v 2 ^ 2 + C b * v 2 ^ 3)

lemma diff_var (i k : Fin 3) (j : CoordinateIndices i) :
    pderiv (ULift.up j) (variableAt R i k) =
      if k = j.val then 1 else 0 := by
  by_cases e : k = i
  · subst k
    simp [variableAt,Ne.symm j.property]
  by_cases h : k = j.val
  · subst k
    simp [variableAt,e]
  · rw [variableAt,dite_eq_right e, pderiv_X_of_ne,ite_eq_right h]
    exact fun he => h (congrArg (fun x : Vars.{u} i => x.down.val) he)

lemma chart_gradient (a b : R) (i k : Fin 3) (hk : k ≠ i) :
    let x := variableAt R i 0
    let y := variableAt R i 1
    let z := variableAt R i 2
    pderiv (ULift.up (⟨k,hk⟩ : CoordinateIndices i)) (polynomial a b i) =
      ![-(3*x^2 + C a*z^2),2*y*z,y^2-2*C a*x*z-3*C b*z^2] k := by
  fin_cases k <;>
    simp [polynomial,diff_var] <;> ring

lemma grad_nonzero {K : Type u} [Field K] {a b : K} (h6 : (6 : K) ≠ 0)
    (hd : 4*a^3+27*b^2 ≠ 0) (i : Fin 3) (v : Fin 3 → K) (hv : v i = 1)
    (he : equation a b (v 0) (v 1) (v 2)) :
    ∃ k : Fin 3, k ≠ i ∧
      ![-(3*v 0^2 + a*v 2^2),2*v 1*v 2,v 1^2-2*a*v 0*v 2-3*b*v 2^2] k ≠ 0 := by
  let x := v 0
  let y := v 1
  let z := v 2
  let d : Fin 3 → K := ![-(3*x^2 + a*z^2),2*y*z,y^2-2*a*x*z-3*b*z^2]
  have hE : x*d 0 + y*d 1 + z*d 2 = 0 := by
    unfold equation at he
    simp [d,x,y,z]
    linear_combination 3 * he
  have hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    fin_cases i <;> simp_all [x,y,z]
  have hn := (discriminant K a b h6).2.mp hd x y z hp he
  change ∃ k, k ≠ i ∧ d k ≠ 0
  by_contra! h
  have hi : d i = 0 := by
    fin_cases i
    · change x = 1 at hv
      simpa [hv,h 1 (by decide),h 2 (by decide)] using hE
    · change y = 1 at hv
      simpa [hv,h 0 (by decide),h 2 (by decide)] using hE
    · change z = 1 at hv
      simpa [hv,h 0 (by decide),h 1 (by decide)] using hE
  have hall (k) : d k = 0 := by
    by_cases hk : k = i
    · exact hk.symm ▸ hi
    · exact h k hk
  rcases hn with h0 | h1 | h2
  · exact h0 (neg_eq_zero.mp (hall 0))
  · exact h1 (hall 1)
  · exact h2 (hall 2)

lemma gradient_span (a b : R) (h6 : IsUnit (6 : R)) (hd : IsUnit (4*a^3+27*b^2))
    (i : Fin 3) :
    let F := polynomial a b i
    Ideal.span (Set.range fun j => Ideal.Quotient.mk (relationIdeal F) (pderiv j F)) = ⊤ := by
  intro F
  by_contra hn
  obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _ hn
  let K := H F ⧸ I
  let : Field K := Ideal.Quotient.field I
  let f : MvPolynomial (Vars i) R →+* K :=
    (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk (relationIdeal F))
  have hF : f F = 0 := by
    have he : Ideal.Quotient.mk (relationIdeal F) F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(),rfl⟩)
    exact (congrArg (Ideal.Quotient.mk I) he).trans (map_zero _)
  let v := fun k => f (variableAt R i k)
  have he : equation (f (C a)) (f (C b)) (v 0) (v 1) (v 2) := by
    simpa only [equation,v,F,polynomial,map_sub,map_add,map_mul,map_pow,sub_eq_zero] using hF
  obtain ⟨k,hk,hne⟩ := grad_nonzero (a := f (C a)) (b := f (C b))
    (by simpa only [map_ofNat] using ((h6.map C).map f).ne_zero)
    (by simpa only [map_ofNat,map_add,map_mul,map_pow] using ((hd.map C).map f).ne_zero)
    i v (by simp [v,variableAt]) he
  have hzero : f (pderiv (ULift.up (⟨k,hk⟩ : CoordinateIndices i)) F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span ⟨_,rfl⟩))
  have hh := chart_gradient a b i k hk
  dsimp only at hh
  rw [hh] at hzero
  apply hne
  fin_cases k <;> simpa [v,map_ofNat] using hzero

lemma smooth_poly (a b : R) (h6 : IsUnit (6 : R)) (hd : IsUnit (4*a^3+27*b^2))
    (i : Fin 3) :
    IsSmoothRelativeCurve (Spec.map (CommRingCat.ofHom (algebraMap R (H (polynomial a b i))))) := by
  apply smooth_affine _ _ (gradient_span a b h6 hd i)
  rw [Nat.card_eq_fintype_card,Fintype.card_ulift]
  fin_cases i <;> decide

end SmoothAlgebra

section Evaluation
variable {Y Z B : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

def ringPoints (Y : Scheme.{u}) (R : Type u) [CommRing R] :
    (Y ⟶ Spec (.of R)) ≃ (R →+* Γ(Y,⊤)) :=
  (functions Y (.of R)).trans (ConcreteCategory.homEquiv.trans (Equiv.refl _))

lemma rp_pre (k : Z ⟶ Y) (q : Y ⟶ Spec (.of R)) :
    ringPoints Z R (k ≫ q) = k.appTop.hom.comp (ringPoints Y R q) := rfl

lemma rp_post (q : Y ⟶ Spec (.of R)) (f : S →+* R) :
    ringPoints Y S (q ≫ Spec.map (CommRingCat.ofHom f)) = (ringPoints Y R q).comp f := by
  change ((Scheme.ΓSpecIso _).inv ≫ (q ≫ Spec.map (CommRingCat.ofHom f)).appTop).hom = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

lemma rp_id (B : Scheme.{u}) : ringPoints B Γ(B,⊤) B.toSpecΓ = RingHom.id _ := by
  change ((Scheme.ΓSpecIso _).inv ≫ B.toSpecΓ.appTop).hom = _
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  rfl

variable {A : Scheme.{u}} {N : Type u}
open Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false

lemma chart_basechange (π : A ⟶ B) (c : N → Γ(A,⊤))
    (hext : ∀ {W : Scheme.{u}} (f g : W ⟶ A), f ≫ π = g ≫ π →
      (∀ k, f.appTop (c k) = g.appTop (c k)) → f = g)
    (hlift : ∀ {W : Scheme.{u}} (b : W ⟶ B) (v : N → Γ(W,⊤)),
      ∃ f : W ⟶ A, f ≫ π = b ∧ ∀ k, f.appTop (c k) = v k)
    (F : MvPolynomial N Γ(B,⊤)) (I : A.IdealSheafData)
    (hI : I = ofIdealTop (Ideal.span {eval₂Hom π.appTop.hom c F})) :
    ∃ m : I.subscheme ⟶ Spec (.of (H F)), IsPullback m (I.subschemeι ≫ π)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(B,⊤) (H F)))) B.toSpecΓ := by
  let e := eval₂Hom π.appTop.hom c
  let i := I.subschemeι
  let q := Ideal.Quotient.mk (relationIdeal F)
  have he : i.appTop (e F) = 0 := (global_vanish _ _).mp
    (show ofIdealTop (Ideal.span {e F}) ≤ I.subschemeι.ker by rw [ker_subschemeι]; exact hI.ge)
  let t : H F →+* Γ(I.subscheme,⊤) := Ideal.Quotient.lift _ (i.appTop.hom.comp e)
    (by
      change relationIdeal F ≤ RingHom.ker _
      rw [relationIdeal,Ideal.span_le]
      rintro _ ⟨_,rfl⟩
      exact he)
  have ht (a) : t (q a) = i.appTop (e a) := rfl
  have htC (a) : t (algebraMap Γ(B,⊤) (H F) a) = i.appTop (π.appTop a) := by
    change t (q (C a)) = _
    rw [ht]
    simp [e]
  have htX (k) : t (q (X k)) = i.appTop (c k) := by rw [ht]; simp [e]
  let m := (ringPoints _ _).symm t
  have hm : ringPoints _ _ m = t := Equiv.apply_symm_apply _ _
  refine ⟨m,IsPullback.mk' ?_ ?_ ?_⟩
  · apply (ringPoints _ _).injective
    rw [rp_post,hm,rp_pre,rp_id]
    exact RingHom.ext htC
  · intro W f g hf hg
    apply (cancel_mono i).mp
    apply hext
    · simpa [i,Category.assoc] using hg
    · intro k
      have hh := congrArg (ringPoints _ _) hf
      rw [rp_pre,rp_pre,hm] at hh
      simpa only [RingHom.comp_apply,htX] using! DFunLike.congr_fun hh (q (X k))
  · intro W a b hab
    have ha := congrArg (ringPoints _ _) hab
    rw [rp_post,rp_pre,rp_id] at ha
    let u := ringPoints _ _ a
    obtain ⟨g,hg,hv⟩ := hlift b (fun k => u (q (X k)))
    have hu : g.appTop.hom.comp e = u.comp q := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply,e,eval₂Hom_C]
        have h : g.appTop (π.appTop r) = b.appTop r := by
          change (g ≫ π).appTop r = _
          rw [hg]
        exact h.trans (DFunLike.congr_fun ha r).symm
      · intro k
        simp only [RingHom.comp_apply,e,eval₂Hom_X']
        exact hv k
    have hker : i.ker ≤ g.ker := by
      unfold i
      rw [ker_subschemeι,hI,global_vanish]
      change (g.appTop.hom.comp e) F = 0
      rw [hu,RingHom.comp_apply,show q F = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(),rfl⟩),map_zero]
    let l := IsClosedImmersion.lift i g hker
    have hl : l ≫ i = g := IsClosedImmersion.lift_fac _ _ _
    refine ⟨l,?_,by rw [← Category.assoc,hl,hg]⟩
    apply (ringPoints _ _).injective
    rw [rp_pre,hm]
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x => ?_
    change l.appTop (t (q x)) = u (q x)
    rw [ht]
    change (l ≫ i).appTop (e x) = _
    rw [hl]
    exact DFunLike.congr_fun hu x
end Evaluation

section ChartSmooth
open scoped CategoryTheory.Obj
variable {T : Over base.{u}} {p : T ⟶ U} {C : StandardCharts T.left 2}
set_option backward.isDefEq.respectTransparency false

def coords (C : StandardCharts T.left 2) (i : Fin 3) (k : Vars.{u} i) :=
  (C.opens i).topIso.inv (C.coord i k.down.val)

set_option backward.isDefEq.respectTransparency true in
lemma polynomial_map {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (i : Fin 3) (e : MvPolynomial (Vars i) R →+* A) (l : S →+* A)
    (v : Fin 3 → S) (f : R → S)
    (hv : ∀ k, e (variableAt R i k) = l (v k))
    (hc : ∀ r, e (MvPolynomial.C r) = l (f r)) (a b : R) :
    e (polynomial a b i) = l (v 1 ^ 2 * v 2 -
      (v 0 ^ 3 + f a * v 0 * v 2 ^ 2 + f b * v 2 ^ 3)) := by
  unfold polynomial
  simp only [map_sub e,map_add e,map_mul e,map_pow e,map_sub l,map_add l,map_mul l,map_pow l,hv,hc]

set_option maxHeartbeats 800000 in
lemma cut_polynomial (p : T ⟶ U) (C : StandardCharts T.left 2) (i : Fin 3) :
    cutIdeal (chartEq p C i) = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {(eval₂Hom ((C.opens i).ι ≫ (plane T).hom).appTop.hom (coords (T := T) C i)
        (polynomial (params p (coeff false)) (params p (coeff true)) i))}) := by
  let V := C.opens i
  let π := V.ι ≫ (plane T).hom
  let e := eval₂Hom π.appTop.hom (coords (T := T) C i)
  have hv (k : Fin 3) : e (variableAt Γ(T.left,⊤) i k) = V.topIso.inv (C.coord i k) := by
    by_cases h : k = i
    · subst k
      simp [variableAt,C.self]
    · simp [variableAt,h,e,coords,V]
  have hc (r : Γ(T.left,⊤)) : e (MvPolynomial.C r) =
      V.topIso.inv ((plane T).hom.appLE ⊤ V (by simp) r) := by
    have eq : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
      rw [Scheme.Opens.ι_appLE]; rfl
    unfold e
    rw [eval₂Hom_C, ← eq, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    exact (congrArg (fun g : Γ(T.left,⊤) ⟶ Γ(V.toScheme,⊤) => g r) (Scheme.Hom.appLE_eq_app π (U := ⊤))).symm
  have hf : e (polynomial (params p (coeff false)) (params p (coeff true)) i) =
      V.topIso.inv (chartEq p C i) := by
    exact polynomial_map i e V.topIso.inv.hom (C.coord i)
      (fun r => (plane T).hom.appLE ⊤ V (by simp) r) hv hc _ _
  exact congrArg (fun x => Scheme.IdealSheafData.ofIdealTop (Ideal.span {x})) hf.symm

set_option maxHeartbeats 800000 in
lemma smooth_chart (p : T ⟶ U) (C : StandardCharts T.left 2) (i : Fin 3) :
    IsSmoothRelativeCurve (cutMap (chartEq p C i) ≫ (plane T).hom) := by
  let V := C.opens i
  let π := V.ι ≫ (plane T).hom
  let c := coords (T := T) C i
  obtain ⟨e,he,hc⟩ := C.affineCoordinates i
  let E := C.affineIso i ≪≫ e
  have ho : E.hom ≫ AffineSpace (Vars i) T.left ↘ T.left = π := by
    change ((C.affineIso i).hom ≫ e.hom) ≫ _ = _
    rw [Category.assoc,he,C.over]
  have hv (k : Vars i) : E.hom.appTop (AffineSpace.coord T.left k) = c k := by
    change _ = V.topIso.inv (C.coord i k.down)
    rw [← hc k.down, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    rfl
  have ext {W : Scheme.{u}} (f g : W ⟶ V.toScheme) (h : f ≫ π = g ≫ π)
      (h' : ∀ k, f.appTop (c k) = g.appTop (c k)) : f = g := by
    apply (cancel_mono E.hom).mp
    apply AffineSpace.hom_ext
    · rw [Category.assoc,Category.assoc,ho,h]
    · intro k
      rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
        CommRingCat.comp_apply,hv,h']
  have lift {W : Scheme.{u}} (b : W ⟶ T.left) (v : Vars i → Γ(W,⊤)) :
      ∃ f : W ⟶ V.toScheme, f ≫ π = b ∧ ∀ k, f.appTop (c k) = v k := by
    let f := AffineSpace.homOfVector b v ≫ E.inv
    have h : f ≫ E.hom = AffineSpace.homOfVector b v := by simp [f]
    refine ⟨f,?_,?_⟩
    · rw [← ho, ← Category.assoc,h,AffineSpace.homOfVector_over]
    · intro k
      rw [← hv, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨_,hs⟩ := chart_basechange π c ext lift _ _ (cut_polynomial p C i)
  rw [cutMap,Category.assoc]
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hs
    (smooth_poly _ _ (base_six T) (parameter_unit p) i)

lemma smooth (D : PointedCubic p C) : IsSmoothRelativeCurve D.curve.hom :=
  (smooth_iff D).mpr (smooth_chart p C)
end ChartSmooth

section Fibre
open Specs.SchemeFoundations.RelativeProjectiveSpace (affineProj grading)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart chartEquation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (ratios dehomogenize coordinate)
open Specs.SchemeFoundations.SurfaceAdjunction (planeCurveMap planeIdeal planeCurve)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientMapValue)
open SchemeFoundations.ProjectiveMatrixAction
open private toCanonical toCanonical_preimage toCanonical_over toCanonical_ratio
  polynomialProjection_scalar scalarFraction variableRatio polynomialProjection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMatrixAction
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

abbrev fieldPlane (K : Type u) [Field K] := Proj (grading K 2)

def onPlane (i : Fin 3) :
    MvPolynomial (Fin 3) K →+* Γ(fieldPlane K,fixedChart K i) :=
  (Proj.awayToSection (grading K 2) (X i)).hom.comp
    ((ratios K i).toRingHom.comp (dehomogenize K i).toRingHom)

lemma onPlane_C (i : Fin 3) (r : K) : onPlane i (C r) =
    (affineProj (.of K) 2).hom.appLE ⊤ (fixedChart K i) le_top
      ((Scheme.ΓSpecIso (.of K)).inv r) := by
  refine Eq.trans ?_ (polynomialProjection_scalar i r).symm
  have he : ratios K i (dehomogenize K i (C r)) = scalarFraction i r := by
    change ratios K i (dehomogenize K i (algebraMap K _ r)) = _
    rw [AlgHom.commutes,AlgHom.commutes]
    rfl
  exact congrArg (Proj.awayToSection (grading K 2) (X i)) he

lemma onPlane_X (D : StandardCharts (Spec (.of K)) 2) (i k : Fin 3) :
    onPlane (K := K) i (X k) =
      (toCanonical D).hom.appLE (D.opens i) (fixedChart K i)
        (toCanonical_preimage D i).ge (D.coord i k) := by
  change Proj.awayToSection (grading K 2) (X i)
    (ratios K i (dehomogenize K i (X k))) = _
  rw [dehomogenize,aeval_X]
  by_cases h : k = i
  · subst k
    simp [coordinate,D.self]
  rw [coordinate,dite_eq_right h,ratios,aeval_X,toCanonical_ratio]
  rfl

variable {T : Over base.{u}} {C₀ : StandardCharts T.left 2}

def scalar (s : Spec (.of K) ⟶ T.left) (r : Γ(T.left,⊤)) : K :=
  (Scheme.ΓSpecIso (.of K)).hom (s.appTop r)

set_option backward.isDefEq.respectTransparency true in
lemma mapped_cubic {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    (l : R →+* A) (m : S →+* A) (v : Fin 3 → R) (w : Fin 3 → S)
    {a b : R} {c d : S} (hv : ∀ k, l (v k) = m (w k))
    (ha : l a = m c) (hb : l b = m d) :
    l (v 1 ^ 2 * v 2 - (v 0 ^ 3 + a * v 0 * v 2 ^ 2 + b * v 2 ^ 3)) =
    m (w 1 ^ 2 * w 2 - (w 0 ^ 3 + c * w 0 * w 2 ^ 2 + d * w 2 ^ 3)) := by
  simp only [map_sub,map_add,map_mul,map_pow,hv,ha,hb]

set_option maxHeartbeats 650000 in
lemma fibre_plane (s : Spec (.of K) ⟶ T.left) (p : T ⟶ U)
    (C₀ : StandardCharts T.left 2) :
    ∃ g : fieldPlane K ⟶ (plane T).left,
      IsPullback g (affineProj (.of K) 2).hom (plane T).hom s ∧
      ∀ i, ∃ h : g ⁻¹ᵁ C₀.opens i = fixedChart K i,
        g.appLE _ _ h.ge (chartEq p C₀ i) =
          chartEquation (cubic (scalar (T := T) s (params p (coeff false)))
            (scalar (T := T) s (params p (coeff true)))) i := by
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of K)) 2
  obtain ⟨_,f,_,_,_,_,hf,hd⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange s 2 C₀ D
  let g := (toCanonical D).hom ≫ f
  have sq : IsPullback g (affineProj (.of K) 2).hom (plane T).hom s := by
    exact hf.of_iso (toCanonical D).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [g]) (by simp only [Iso.refl_hom, Category.comp_id,Iso.symm_hom, Iso.eq_inv_comp]; exact toCanonical_over D) (by simp) (by simp)
  refine ⟨g,sq,fun i => ?_⟩
  obtain ⟨hi,hc⟩ := hd i
  have h : g ⁻¹ᵁ C₀.opens i = fixedChart K i := by
    unfold g
    rw [Scheme.Hom.comp_preimage,← hi]
    exact toCanonical_preimage D i
  have hX (k) : g.appLE _ _ h.ge (C₀.coord i k) = onPlane (K := K) i (X k) := by
    rw [onPlane_X D, ← hc k, ← CommRingCat.comp_apply,Scheme.Hom.appLE_comp_appLE]
  have hC (r : Γ(T.left,⊤)) :
      g.appLE _ _ h.ge ((plane T).hom.appLE ⊤ (C₀.opens i) (by simp) r) =
        onPlane i (C (scalar (T := T) s r)) := by
    rw [onPlane_C,scalar, ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).hom,
      Iso.hom_inv_id, CommRingCat.id_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE,sq.w,Scheme.Hom.comp_appLE]
    rfl
  refine ⟨h,?_⟩
  change _ = onPlane i (cubic (scalar (T := T) s (params p (coeff false))) (scalar (T := T) s (params p (coeff true)))).val
  exact mapped_cubic (g.appLE _ _ h.ge).hom (onPlane i) (C₀.coord i) X hX
    (hC (params p (coeff false))) (hC (params p (coeff true)))

open Scheme.IdealSheafData
lemma vanish_pull {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {V : Z.Opens} {U : Y.Opens} (h : g ⁻¹ᵁ V = U) (z : Γ(Z,V)) :
    (f ≫ g).app V z = 0 ↔ f.app U (g.appLE V U h.ge z) = 0 := by
  subst U
  rw [Scheme.Hom.appLE_eq_app,Scheme.Hom.comp_app,CommRingCat.comp_apply]
  rfl

set_option maxHeartbeats 550000 in
lemma cubic_fibre {p : T ⟶ U} (D : PointedCubic p C₀) (s : Spec (.of K) ⟶ T.left) :
    ∃ (a b : K) (f : planeCurve (cubic a b) ⟶ D.curve.left),
      IsPullback f (planeCurveMap (cubic a b)) D.curve.hom s := by
  obtain ⟨g,hg,hc⟩ := fibre_plane s p C₀
  let a := scalar (T := T) s (params p (coeff false))
  let b := scalar (T := T) s (params p (coeff true))
  let F := cubic a b
  let j := quotientMapValue (planeIdeal F)
  have : IsClosedImmersion j := SchemeFoundations.ProjHomogeneousQuotients.closedImmersion _
  have := D.closed
  let V : Fin 3 → (fieldPlane K).affineOpens := fun i =>
    ⟨fixedChart K i, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X K i) one_pos⟩
  have cov : ⨆ i, (V i).1 = ⊤ := by
    calc
      _ = ⨆ i, g ⁻¹ᵁ C₀.opens i := iSup_congr fun i => (hc i).choose.symm
      _ = ⊤ := by rw [← Scheme.Hom.preimage_iSup,C₀.cover,Scheme.Hom.preimage_top]
  have test {Z : Scheme.{u}} (q : Z ⟶ fieldPlane K) [QuasiCompact q] :
      D.inclusion.left.ker.comap g ≤ q.ker ↔ j.ker ≤ q.ker := by
    rw [← le_map_iff_comap_le,map_ker,ideal_test]
    have iff (i : Fin 3) :
        (q ≫ g).app (C₀.opens i) (chartEq p C₀ i) = 0 ↔ j.ker.ideal (V i) ≤ q.ker.ideal (V i) := by
      obtain ⟨h,e⟩ := hc i
      rw [vanish_pull q g h, e,Scheme.Hom.ker_apply,Scheme.Hom.ker_apply]
      change _ ↔ RingHom.ker (j.app (fixedChart K i)).hom ≤ RingHom.ker (q.app (fixedChart K i)).hom
      rw [SchemeFoundations.PlaneHypersurfaceTwistSequence.planeChartKernel_eq_span F _ rfl,
        Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact ⟨fun h => le_of_iSup_eq_top V cov fun i => (iff i).mp (h i),
      fun h i => (iff i).mpr (h _)⟩
  have eq : D.inclusion.left.ker.comap g = j.ker := by
    refine le_antisymm ((test j).mpr le_rfl) ?_
    rw [← ker_fst_of_isClosedImmersion]
    exact (test _).mp (ker_fst_of_isClosedImmersion D.inclusion.left g).ge
  have h : D.inclusion.left.ker ≤ (j ≫ g).ker := by
    rw [← map_ker,le_map_iff_comap_le,eq]
  let f := IsClosedImmersion.lift _ _ h
  have sq : IsPullback j f g D.inclusion.left :=
    isPullback_of_isClosedImmersion _ _ _ _ (IsClosedImmersion.lift_fac _ _ h).symm eq
  refine ⟨a,b,f,?_⟩
  have sq' := sq.flip.paste_vert hg
  rw [Over.w] at sq'
  exact sq'

open SchemeFoundations.LineBundleSpecs (unit)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (Lower)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (immersion restrictionMap)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open SchemeFoundations
open private pushforwardCohomology from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private unitPushforwardIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

lemma lower_three_empty : IsEmpty (Lower 2 (-3)) := by
  refine ⟨fun a => ?_⟩
  have hn := a.property.resolve_left (by decide)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)
  rw [a.val.property] at h
  exact (by decide : ¬ (0 : ℤ) ≤ -3) h

lemma lower_zero_unique : Nonempty (Unique (Lower 2 0)) := by
  refine ⟨⟨⟨⟨⟨fun _ => 0,by simp⟩,Or.inr fun _ => le_rfl⟩⟩,fun a => ?_⟩⟩
  have hn := a.property.resolve_left (by decide)
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp a.val.property i
    (Finset.mem_univ _)

abbrev dimO {Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) (n : ℕ) :=
  Module.finrank K ((baseCohomologyValue q ⊤ n).obj (unit Y))

open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (modelTwist)

lemma h0_restriction {Y Z : Scheme.{u}} (q : Y ⟶ Spec (.of K))
    (j : Z ⟶ Y) [IsClosedImmersion j] {L : Y.Modules} (f : L ⟶ unit Y)
    (g : unit Y ⟶ (Scheme.Modules.pushforward j).obj (unit Z))
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact)
    (h₀ : IsZero ((baseCohomologyValue q ⊤ 0).obj L))
    (h₁ : IsZero ((baseCohomologyValue q ⊤ 1).obj L)) :
    dimO (j ≫ q) 0 = dimO q 0 := by
  let G := baseCohomologyValue q ⊤ 0
  obtain ⟨_, hT⟩ := DerivedSchemeSections.cohomologyLongExact.2.2 q ⊤
  have hm : Mono (G.map g) := (hT.exact₂ h 0).exact.mono_g (h₀.eq_of_src _ _)
  have he : Epi (G.map g) := (hT.exact₃ h 0).exact.epi_f (h₁.eq_of_tgt _ _)
  have : IsIso (G.map g) := isIso_of_mono_of_epi _
  let _ := unit_isQuasicoherent Z
  let u := (pushforwardCohomology j q (unit Z) 0).symm ≪≫ (asIso (G.map g)).symm
  exact u.toLinearEquiv.finrank_eq

lemma zero_rank (K : Type u) [Field K] :
    Module.finrank K (Lower 2 0 →₀ K) = 1 := by
  obtain ⟨hu⟩ := lower_zero_unique
  rw [Module.finrank_finsupp_self,Fintype.card_unique]

lemma plane_h0 (M : ProjectiveComparison (.of K) 2) : dimO (Model M.p).hom 0 = 1 :=
  (M.lower 0).finrank_eq.trans (zero_rank K)

lemma minus_three_vanish (M : ProjectiveComparison (.of K) 2) :
    IsZero ((baseCohomologyValue (Model M.p).hom ⊤ 0).obj (modelTwist M.p (-3))) := by
  let := lower_three_empty
  exact ModuleCat.isZero_iff_subsingleton.mpr ((M.lower (-3)).injective.subsingleton)

lemma h0_aux (M : ProjectiveComparison (.of K) 2)
    {Z : Scheme.{u}} (j : Z ⟶ (Model M.p).left) [IsClosedImmersion j]
    (f : modelTwist M.p (-3) ⟶ unit (Model M.p).left)
    (g : unit (Model M.p).left ⟶ (Scheme.Modules.pushforward j).obj (unit Z))
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact) :
    dimO (j ≫ (Model M.p).hom) 0 = 1 := by
  exact (h0_restriction (Model M.p).hom j f g w h (minus_three_vanish M)
    (M.vanishes 1 (-3) (by decide) (by decide))).trans (plane_h0 M)

lemma cubic_h0 (a b : K) : dimO (planeCurveMap (cubic a b)) 0 = 1 := by
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison (.of K) 2
  let I := planeIdeal (cubic a b)
  have : IsClosedImmersion (quotientMapValue I) := ProjHomogeneousQuotients.closedImmersion I
  have : IsClosedImmersion (immersion I M) := by unfold immersion; infer_instance
  obtain ⟨f,w,h,_⟩ := PlaneHypersurfaceTwistSequence.twistSequence
    (cubic a b) (cubic_ne_zero a b) I rfl M
  let q := (Model M.p).hom
  have e : immersion I M ≫ q = planeCurveMap (cubic a b) :=
    PlaneHypersurfaceTwistSequence.immersion_over_base I M
  exact (congrArg (fun p => dimO p 0) e.symm).trans
    (h0_aux M (immersion I M) f (restrictionMap I M) w h)

lemma dim_iso {Y Z : Scheme.{u}} (q : Y ⟶ Spec (.of K)) (e : Z ≅ Y) (n : ℕ) :
    dimO (e.hom ≫ q) n = dimO q n := by
  let _ := unit_isQuasicoherent Z
  let v := pushforwardCohomology e.hom q (unit Z) n
  let u := unitPushforwardIso e.hom
  exact (((baseCohomologyValue q ⊤ n).mapIso u ≪≫ v).toLinearEquiv.finrank_eq).symm

theorem families : Specs.GeoVolumeTwo.ShortCubic.families.{u} := by
  intro T p C D
  refine ⟨smooth D,proper D,?_⟩
  intro K _ _ s
  obtain ⟨a,b,f,sq⟩ := cubic_fibre D s
  let q := pullback.snd D.curve.hom s
  let e := sq.isoPullback
  have he : e.hom ≫ q = planeCurveMap (cubic a b) := sq.isoPullback_hom_snd
  have hdim (n : ℕ) : dimO q n = dimO (planeCurveMap (cubic a b)) n := by
    rw [← he,dim_iso]
  have := proper D
  have hs : SmoothOfRelativeDimension 1 D.curve.hom := smooth D
  have hne : Nonempty (pullback D.curve.hom s : Scheme.{u}) := by
    let z : Spec (.of K) ⟶ pullback D.curve.hom s := pullback.lift (s ≫ D.origin.left) (𝟙 _) (by rw [Category.assoc,Over.w];simp)
    exact ⟨z (⊥ : PrimeSpectrum K)⟩
  have hc := EllipticSpread.connectedOfOne q ((hdim 0).trans (cubic_h0 a b))
  exact ⟨(EllipticSpread.integralDim q).1,(hdim 1).trans (cubic_genus a b)⟩

end Fibre
end GeoVolumeTwo.ShortCubic

namespace GeoVolumeTwo.ShortCubic
open SchemeFoundations.LineBundleSpecs
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines asSection)
open Specs.GeoVolumeTwo.EllipticPoles (powerSection res Normalized)
open Specs.GeoVolumeTwo.PoleFiltrationBases (step)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open GeoVolumeTwo.EllipticPoles
open private GeoVolumeTwo.PoleFiltrationBases.normalizedPull from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleFiltrationBases
open private pullSection_restrict pullSection_restrict_smul pullSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp restrictModule_refl restrictModule_add restrictModule_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private frame_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false
section Expansion
variable {B X : Scheme.{u}} {V : X.Opens} {L M : X.Modules}

lemma leading_value (o : B ⟶ X) (h : ⊤ ≤ o ⁻¹ᵁ V) (s : Γ(M,⊤)) (e : Γ(M,V))
    (a : Γ(X,V)) (hs : res V s = a • e) (ha : o.appLE V ⊤ h a = 1) :
    pullSection o s = restrictModule h (pullSection o e) := by
  change restrictModule le_top s = a • e at hs
  have ht := pullSection_restrict_smul o h a e
  rw [ha,one_smul,← hs,pullSection_restrict,restrictModule_comp] at ht
  exact (restrictModule_refl _).symm.trans ht

lemma reduce_order (o : B ⟶ X) {n : ℕ} (z : Γ(L,⊤))
    (ex : ∀ t, (∃ r, step z n r = t) ↔ pullSection o t = 0)
    (s t : Γ(tensorPower L (n+1),⊤))
    (h : pullSection o s = pullSection o t) :
    ∃ r, s = t + step z n r := by
  obtain ⟨r,hr⟩ := (ex (s-t)).mpr (by
    exact (map_sub (((Scheme.Modules.pullbackPushforwardAdjunction o).unit.app
      (tensorPower L (n+1))).app ⊤).hom s t).trans (sub_eq_zero.mpr h))
  exact ⟨r,by rw [hr,add_sub_cancel]⟩

lemma subtract_leading (p : X ⟶ B) (o : B ⟶ X) (hop : o ≫ p = 𝟙 B)
    {n : ℕ} (z : Γ(L,⊤)) (ex : ∀ t, (∃ r, step z n r = t) ↔ pullSection o t = 0)
    (s t : Γ(tensorPower L (n+1),⊤)) (e : Γ(L,V)) (he : IsIso (sectionMap e))
    (a : Γ(X,V)) (ht : res V t = a • powerSection e (n+1))
    (h : ⊤ ≤ o ⁻¹ᵁ V) (ha : o.appLE V ⊤ h a = 1) :
    ∃ (c : Γ(B,⊤)), ∃ r, s = p.appTop c • t + step z n r := by
  obtain ⟨c,hc⟩ := (GeoVolumeTwo.PoleFiltrationBases.normalizedPull o h t _
    (powerFrame e he _) a ht ha).2 (pullSection o s)
  refine ⟨c,reduce_order o z ex _ _ ?_⟩
  have id : o.app ⊤ (p.appTop c) = c := by
    change (o ≫ p).appTop c = c
    rw [hop, Scheme.Hom.id_appTop]
    rfl
  rw [pullSection_smul,id]
  exact hc.symm

lemma step_coeff {n : ℕ} (z : Γ(L,⊤)) (t : Γ(tensorPower L n,⊤))
    (e : Γ(L,V)) {d a : Γ(X,V)} (hz : res V z = d • e)
    (ht : res V t = a • powerSection e n) :
    res V (step z n t) = (a*d) • powerSection e (n+1) := by
  refine (SchemeFoundations.LineBundles.restrictSection_tensorSection
    (homOfLE (show V ≤ ⊤ from le_top)) t z).trans ?_
  change tensorSection _ L V (res V t) (res V z) = _
  rw [ht,hz]
  exact tensorSection_smul V a d (powerSection e n) e

lemma scalar_coeff (p : X ⟶ B) (c : Γ(B,⊤)) (t : Γ(M,⊤))
    {e : Γ(M,V)} {a : Γ(X,V)} (ht : res V t = a • e) :
    res V (p.appTop c • t) = (p.appLE ⊤ V le_top c * a) • e := by
  refine (restrictModule_smul le_top (p.appTop c) t).trans ?_
  change p.appLE ⊤ V le_top c • res V t = _
  rw [ht,mul_smul]

lemma sum_coeff (s t : Γ(M,⊤)) {e : Γ(M,V)} {a b : Γ(X,V)}
    (hs : res V s = a • e) (ht : res V t = b • e) :
    res V (s+t) = (a+b) • e := by
  exact (restrictModule_add le_top s t).trans (by rw [add_smul,← hs,← ht]; rfl)

/-- Coefficients in a common frame for the pole line. At the origin the
coefficient d of the canonical section vanishes. -/
def LongEquation (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (c₀ c₁ c₂ c₃ c₄ : Γ(B,⊤)) : Prop :=
  ∀ (W : X.Opens) (e : Γ(L,W)), IsIso (sectionMap e) →
    ∀ d a b : Γ(X,W), res W z = d • e →
    res W x = a • powerSection e 2 → res W y = b • powerSection e 3 →
    let f := p.appLE ⊤ W le_top
    b^2 = a^3 + f c₄*a*b*d + f c₃*a^2*d^2 + f c₂*b*d^3 + f c₁*a*d^4 + f c₀*d^6

set_option maxHeartbeats 650000 in
lemma long_of_expansion (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (c₀ c₁ c₂ c₃ c₄ : Γ(B,⊤))
    (s₂ : Γ(tensorPower L 2,⊤)) (s₃ : Γ(tensorPower L 3,⊤))
    (s₄ : Γ(tensorPower L 4,⊤)) (s₅ : Γ(tensorPower L 5,⊤))
    (h₆ : mulSec 3 3 y y = mulSec 4 2 (mulSec 2 2 x x) x + step z 5 s₅)
    (h₅ : s₅ = p.appTop c₄ • mulSec 2 3 x y + step z 4 s₄)
    (h₄ : s₄ = p.appTop c₃ • mulSec 2 2 x x + step z 3 s₃)
    (h₃ : s₃ = p.appTop c₂ • y + step z 2 s₂)
    (h₂ : s₂ = p.appTop c₁ • x + step z 1 (p.appTop c₀ • powerSection z 1)) :
    LongEquation p z x y c₀ c₁ c₂ c₃ c₄ := by
  intro W e he d a b hz hx hy f
  have hxx := resMul 2 2 x x e a a hx hx
  have hxy := resMul 2 3 x y e a b hx hy
  have hx3 := resMul 4 2 (mulSec 2 2 x x) x e _ _ hxx hx
  have hy2 := resMul 3 3 y y e b b hy hy
  have hunit : res W (powerSection z 0) = (1 : Γ(X,W)) • powerSection e 0 := by
    rw [resPower,one_smul]; rfl
  have hd : res W (powerSection z 1) = (1*d) • powerSection e 1 :=
    step_coeff z _ e hz hunit
  have v₂ := sum_coeff _ _ (scalar_coeff p c₁ _ hx)
    (step_coeff z _ e hz (scalar_coeff p c₀ _ hd))
  rw [← h₂] at v₂
  have v₃ := sum_coeff _ _ (scalar_coeff p c₂ _ hy) (step_coeff z _ e hz v₂)
  rw [← h₃] at v₃
  have v₄ := sum_coeff _ _ (scalar_coeff p c₃ _ hxx) (step_coeff z _ e hz v₃)
  rw [← h₄] at v₄
  have v₅ := sum_coeff _ _ (scalar_coeff p c₄ _ hxy) (step_coeff z _ e hz v₄)
  rw [← h₅] at v₅
  have v₆ := sum_coeff _ _ hx3 (step_coeff z _ e hz v₅)
  rw [← h₆] at v₆
  have eq := (frame_bijective (powerSection e 6) (powerFrame e he 6)).1 (hy2.symm.trans v₆)
  dsimp only at eq
  unfold f
  linear_combination eq

set_option maxHeartbeats 750000 in
lemma long_equation (u : B ⟶ base) (F : Family B) (D : EffectiveCartier F.E)
    (hD : D.val = F.origin.ker) (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) :
    ∃ c₀ c₁ c₂ c₃ c₄, LongEquation F.π (asSection _ s.eval) x y c₀ c₁ c₂ c₃ c₄ := by
  have := (EllipticPoles.cartier B u F).1
  let z := asSection _ s.eval
  have ex := poleStepExact F.origin s D hD hs
  obtain ⟨V,e,he,a,b,hx,hy,h,ha,hb⟩ := hn
  have hxx := resMul 2 2 x x e a a hx hx
  have hxy := resMul 2 3 x y e a b hx hy
  have hx3 := resMul 4 2 (mulSec 2 2 x x) x e _ _ hxx hx
  have hy2 := resMul 3 3 y y e b b hy hy
  have hlead : pullSection F.origin (mulSec 3 3 y y) =
      pullSection F.origin (mulSec 4 2 (mulSec 2 2 x x) x) :=
    (leading_value F.origin h _ _ _ hy2 (by rw [map_mul,hb,one_mul])).trans
      (leading_value F.origin h _ _ _ hx3 (by simp [ha])).symm
  obtain ⟨s₅,h₆⟩ := reduce_order F.origin z (ex 5).2 _ _ hlead
  obtain ⟨c₄,s₄,h₅⟩ := subtract_leading F.π F.origin F.section_eq z (ex 4).2 s₅ _
    e he _ hxy h (by simp [ha,hb])
  obtain ⟨c₃,s₃,h₄⟩ := subtract_leading F.π F.origin F.section_eq z (ex 3).2 s₄ _
    e he _ hxx h (by simp [ha])
  obtain ⟨c₂,s₂,h₃⟩ := subtract_leading F.π F.origin F.section_eq z (ex 2).2 s₃ _
    e he _ hy h hb
  obtain ⟨c₁,s₁,h₂⟩ := subtract_leading F.π F.origin F.section_eq z (ex 1).2 s₂ _
    e he _ hx h ha
  obtain ⟨c₀,h₁⟩ := (firstBasis u F D hD s hs).2 s₁
  subst s₁
  exact ⟨_,_,_,_,_,long_of_expansion F.π z x y c₀ c₁ c₂ c₃ c₄ s₂ s₃ s₄ s₅ h₆ h₅ h₄ h₃ h₂⟩
set_option backward.isDefEq.respectTransparency false

def ShortEquation (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (A B' : Γ(B,⊤)) : Prop :=
  ∀ (W : X.Opens) (e : Γ(L,W)), IsIso (sectionMap e) →
    ∀ d a b : Γ(X,W), res W z = d • e →
    res W x = a • powerSection e 2 → res W y = b • powerSection e 3 →
    let f := p.appLE ⊤ W le_top
    equation (f A) (f B') (a*d) b (d^3)

open private frame_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
lemma power_coeff {V : X.Opens} (z : Γ(L,⊤)) (e : Γ(L,V)) {d : Γ(X,V)}
    (hz : res V z = d • e) (n : ℕ) :
    res V (powerSection z n) = d^n • powerSection e n := by
  induction n with
  | zero => rw [pow_zero,one_smul,resPower]; rfl
  | succ n ih =>
    rw [pow_succ]
    exact step_coeff z _ e hz ih

lemma coeff_unique {V : X.Opens} (e : Γ(L,V)) (he : IsIso (sectionMap e))
    {n : ℕ} {s : Γ(tensorPower L n,⊤)} {a b : Γ(X,V)}
    (ha : res V s = a • powerSection e n) (hb : res V s = b • powerSection e n) :
    a = b := (frame_bijective _
      (powerFrame e he n)).1 (ha.symm.trans hb)

def moveX (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (r : Γ(B,⊤)) := x + p.appTop r • powerSection z 2

def moveY (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (s t : Γ(B,⊤)) :=
  y + p.appTop (-s) • step z 2 x + p.appTop (-t) • powerSection z 3

lemma moved_coeffs (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (s t r : Γ(B,⊤)) {W : X.Opens} (e : Γ(L,W))
    {d a b : Γ(X,W)} (hz : res W z = d • e) (hx : res W x = a • powerSection e 2)
    (hy : res W y = b • powerSection e 3) :
    let f := p.appLE ⊤ W le_top
    res W (moveX p z x r) = (a + f r * d^2) • powerSection e 2 ∧
    res W (moveY p z x y s t) = (b + f (-s) * (a*d) + f (-t) * d^3) • powerSection e 3 :=
  ⟨sum_coeff _ _ hx (scalar_coeff p r _ (power_coeff z e hz 2)),
    sum_coeff _ _ (sum_coeff _ _ hy (scalar_coeff p (-s) _ (step_coeff z _ e hz hx)))
      (scalar_coeff p (-t) _ (power_coeff z e hz 3))⟩

lemma shorten_sections (p : X ⟶ B) (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤))
    (y : Γ(tensorPower L 3,⊤)) (h : IsUnit (6 : Γ(B,⊤))) {c₀ c₁ c₂ c₃ c₄}
    (hl : LongEquation p z x y c₀ c₁ c₂ c₃ c₄) :
    ∃ s t r A B', ShortEquation p z (moveX p z x r) (moveY p z x y s t) A B' := by
  obtain ⟨s,t,r,A,B',heq⟩ := shorten h c₀ c₁ c₂ c₃ c₄
  refine ⟨s,t,r,A,B',?_⟩
  intro W e he d a' b' hz hx' hy' f
  obtain ⟨a,hx⟩ := powerCoeff e he 2 (res W x)
  obtain ⟨b,hy⟩ := powerCoeff e he 3 (res W y)
  have hm := moved_coeffs p z x y s t r e hz hx hy
  have ea : a' = a + f r*d^2 := coeff_unique e he hx' hm.1
  have eb : b' = b + f (-s)*(a*d) + f (-t)*d^3 := coeff_unique e he hy' hm.2
  have hl' := hl W e he d a b hz hx hy
  rw [ea,eb,map_neg,map_neg,show (a + f r*d^2)*d = a*d + f r*d^3 by ring,
    show b + -f s*(a*d) + -f t*d^3 = b - f s*(a*d) - f t*d^3 by ring]
  apply (heq _ f.hom (a*d) b (d^3)).mp
  dsimp only at hl'
  unfold f
  linear_combination d^3 * hl'

open private pullSection_restrict pullSection_restrict_smul pullSection_frame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

lemma marked_zero (o : B ⟶ X) [IsClosedImmersion o] (D : EffectiveCartier X)
    (hD : D.val = o.ker) (s : RegularSection X) (hs : Defines s D)
    {V : X.Opens} (e : Γ(dual s.M.val,V)) (he : IsIso (sectionMap e))
    (d : Γ(X,V)) (hz : res V (asSection _ s.eval) = d • e)
    (h : ⊤ ≤ o ⁻¹ᵁ V) : o.appLE V ⊤ h d = 0 := by
  let z := asSection _ s.eval
  have hp : pullSection o (powerSection z 1) = 0 :=
    ((poleStepExact o s D hD hs 0).2 _).mp ⟨powerSection z 0,rfl⟩
  have hd := power_coeff z e hz 1
  rw [pow_one] at hd
  change restrictModule le_top (powerSection z 1) = _ at hd
  have hres := pullSection_restrict_smul o h d (powerSection e 1)
  rw [← hd,pullSection_restrict,restrictModule_comp] at hres
  have hzero : o.appLE V ⊤ h d • restrictModule h (pullSection o (powerSection e 1)) = 0 :=
    hres.symm.trans ((restrictModule_refl _).trans hp)
  have hi := pullSection_frame o _
    (powerFrame e he 1)
  exact ((isIso_sectionMap_iff _).mp hi ⊤ h).1
    (hzero.trans (zero_smul _ _).symm)

lemma normalized_move (u : B ⟶ base) (F : Family B) (D : EffectiveCartier F.E)
    (hD : D.val = F.origin.ker) (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) (l t r : Γ(B,⊤)) :
    let z := asSection _ s.eval
    Normalized F.origin (moveX F.π z x r) (moveY F.π z x y l t) := by
  intro z
  have := (EllipticPoles.cartier B u F).1
  obtain ⟨V,e,he,a,b,hx,hy,h,ha,hb⟩ := hn
  obtain ⟨d,hd⟩ := (frame_bijective e he).2
    (res V z)
  have hz := marked_zero F.origin D hD s hs e he d hd.symm h
  have hm := moved_coeffs F.π z x y l t r e hd.symm hx hy
  exact ⟨V,e,he,_,_,hm.1,hm.2,h,by simp [ha,hz],by simp [hb,hz]⟩

lemma normalized_short (u : B ⟶ base) (F : Family B) (D : EffectiveCartier F.E)
    (hD : D.val = F.origin.ker) (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) :
    ∃ (x' : Γ(tensorPower (dual s.M.val) 2,⊤)) (y' : Γ(tensorPower (dual s.M.val) 3,⊤))
      (A B' : Γ(B,⊤)), Normalized F.origin x' y' ∧
        ShortEquation F.π (asSection _ s.eval) x' y' A B' := by
  obtain ⟨_,_,_,_,_,hl⟩ := long_equation u F D hD s hs x y hn
  obtain ⟨l,t,r,A,B',h⟩ := shorten_sections _ _ _ _ (base_six (Over.mk u)) hl
  exact ⟨_,_,A,B',normalized_move u F D hD s hs x y hn l t r,h⟩
end Expansion
end GeoVolumeTwo.ShortCubic

namespace GeoVolumeTwo.ShortCubic
open SchemeFoundations.LineBundleSpecs
open Specs.GeoVolumeTwo.EllipticPoles (BasisOver Normalized powerSection)
open Specs.GeoVolumeTwo.LineMaps (asSection RegularSection Defines)
open Specs.GeoVolumeTwo.PoleFiltrationBases (step)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open GeoVolumeTwo.EllipticPoles
open private first nextBasis normalizedPull from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PoleFiltrationBases
set_option backward.isDefEq.respectTransparency false

section Transfer
open ShortCubicImage (coord index Transfer ChartConclusion)
variable {B : Scheme.{u}} {W : Over B} {C : StandardCharts B 2}
  {i : W ⟶ projectiveSpace B 2} {A B' : Γ(B,⊤)}

lemma map_expand {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (ρ : S →+* T) (x t : S) (p : Terms R) :
    ρ (expand f x t p) = expand (ρ.comp f) (ρ x) (ρ t) p := by
  simp only [expand,Finsupp.sum,map_sum,map_mul,map_pow,RingHom.comp_apply]

lemma reduced_of_equation {R : Type u} [CommRing R] (z : Bool) {a b x t : R}
    (h : if z then equation a b x t 1 else equation a b x 1 t) :
    reduced z a b x t := by
  cases z <;> simp [reduced,equation] at h ⊢ <;> linear_combination -h

lemma chart_equation (h : ShortCubicImage.OnEquation C A B' i) (z : Bool) :
    let f := ShortCubicImage.scalar C i z
    let x := coord C i z 0
    let t := coord C i z (index (!z))
    if z then equation (f A) (f B') x t 1 else equation (f A) (f B') x 1 t := by
  cases z
  · have he := h 1
    simp only [C.self,map_one] at he
    exact he
  · have he := h 2
    simp only [C.self,map_one] at he
    exact he

/-- A polynomial vanishing on the embedded family vanishes on all test
solutions once the reduced monomials are independent on each chart. -/
lemma transfer_of_independent (he : ShortCubicImage.OnEquation C A B' i)
    (indep : ∀ (z : Bool) (p : Terms Γ(B,⊤)),
      expand (ShortCubicImage.scalar C i z) (coord C i z 0) (coord C i z (index (!z))) p = 0 → p = 0) :
    Transfer C A B' i := by
  intro z P hp T _ f x t ht
  obtain ⟨p,hp'⟩ := normal_form z A B' (fun j : ULift.{u} Bool => j.down) P
  have hi := hp' _ (ShortCubicImage.scalar C i z) (coord C i z 0) (coord C i z (index (!z)))
    (reduced_of_equation z (chart_equation he z))
  have hz := indep z p (hi.symm.trans hp)
  rw [hp' T f x t (reduced_of_equation z ht),hz]
  simp [expand]

lemma unit_of_chart (six : IsUnit (6 : Γ(B,⊤)))
    (he : ShortCubicImage.OnEquation C A B' i) (hc : ChartConclusion C A B' i) :
    IsUnit (4*A^3+27*B'^2) := by
  apply ShortCubicUnit.discriminant_isUnit A B' six (ShortCubicImage.scalar C i true) hc.1
    (coord C i true 0) (coord C i true 1)
  · have h : equation (ShortCubicImage.scalar C i true A) (ShortCubicImage.scalar C i true B')
        (coord C i true 0) (coord C i true 1) 1 := chart_equation he true
    simpa only [equation,one_pow,mul_one] using h
  · intro T _ f X Y h
    exact hc.2 T f X Y (by simpa only [equation,one_pow,mul_one] using h)

/-- Independence on a chart follows by reading the extremal coefficient at
the origin, after restricting to a punctured neighbourhood. -/
lemma chart_independent {R M : Type u} [CommRing R] [CommRing M] (z : Bool)
    (l : R →+* M) (x t : M)
    (h : ∃ (S T : Type u) (_ : CommRing S) (_ : CommRing T)
      (f : R →+* S) (o : S →+* R) (g : S →+* T) (ρ : M →+* T),
      (∀ r, o (f r) = r) ∧ Function.Injective g ∧ ρ.comp l = g.comp f ∧
      ∃ d a b : S, o d = 0 ∧ o a = 1 ∧ o b = 1 ∧ IsUnit (g d) ∧
        (index z = 1 → ρ x = g a * g d ∧ ρ t = g b * (g d)^3) ∧
        (index z = 2 → ρ x * (g d)^2 = g a ∧ ρ t * (g d)^3 = g b)) :
    ∀ p : Terms R, expand l x t p = 0 → p = 0 := by
  obtain ⟨S,T,_,_,f,o,g,ρ,hof,hg,hρ,d,a,b,hd,ha,hb,hu,h₁,h₂⟩ := h
  intro p hp
  have hz := congrArg ρ hp
  rw [map_expand,hρ,map_zero] at hz
  apply leading_term z p f o hof d a b hd ha hb g hg hu (ρ x) (ρ t) _ _ hz
  · cases z
    · exact (h₁ rfl).1
    · exact (h₂ rfl).1
  · cases z
    · exact (h₁ rfl).2
    · exact (h₂ rfl).2
end Transfer

section Embedding
variable {B X : Scheme.{u}} {L : X.Modules}

lemma permute_basis (p : X ⟶ B) {v : Fin 3 → Γ(L,⊤)} (hv : BasisOver p v)
    (σ : Equiv.Perm (Fin 3)) : BasisOver p (v ∘ σ) := by
  let e : (Fin 3 → Γ(B,⊤)) ≃ (Fin 3 → Γ(B,⊤)) :=
    ⟨fun f => f ∘ σ.symm,fun f => f ∘ σ,by intro f;ext i;simp,by intro f;ext i;simp⟩
  unfold BasisOver at *
  convert hv.comp e.bijective using 1
  funext c
  simp only [Function.comp_apply]
  exact Fintype.sum_equiv σ _ _ (by intro i; simp [e])

def poleCoords (z : Γ(L,⊤)) (x : Γ(tensorPower L 2,⊤)) (y : Γ(tensorPower L 3,⊤)) :
    Fin 3 → Γ(tensorPower L 3,⊤) := ![step z 2 x,y,powerSection z 3]

lemma poleCoords_basis (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) :
    let v := poleCoords (asSection _ s.eval) x y
    BasisOver F.π v ∧ Generates (tensorPower (dual s.M.val) 3)
      (fun j : ULift.{u} (Fin 3) => v j.down) := by
  have := (EllipticPoles.cartier B b F).1
  let z := asSection _ s.eval
  let w := ![powerSection z 3,step z 2 x,y]
  have hw := tripleGenerates F.origin s D hD hs x y hn w rfl rfl
  have hL := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat 3)
  have eq : poleCoords z x y = w ∘ finRotate 3 := by funext i; fin_cases i <;> rfl
  change BasisOver F.π (poleCoords z x y) ∧ Generates _ (fun j : ULift.{u} (Fin 3) => poleCoords z x y j.down)
  rw [eq]
  constructor
  · obtain ⟨V,e,he,a,c,hx,hy,h,ha,hc⟩ := hn
    have ex := poleStepExact F.origin s D hD hs
    have v₁ := first F.π (powerSection z 1) (firstBasis b F D hD s hs)
    have v₂ := nextBasis F.π F.origin F.section_eq z v₁ x (ex 1)
      (normalizedPull F.origin h x _ (powerFrame e he 2) a hx ha)
    have v₃ := nextBasis F.π F.origin F.section_eq z v₂ y (ex 2)
      (normalizedPull F.origin h y _ (powerFrame e he 3) c hy hc)
    apply permute_basis
    exact v₃
  · apply (SchemeFoundations.LineBundles.generationCover F.E ⟨_,hL⟩ _ _).mpr
    have htop := (SchemeFoundations.LineBundles.generationCover F.E ⟨_,hL⟩ _ _).mp hw
    apply top_unique
    refine htop.ge.trans (iSup_le fun j => ?_)
    refine le_iSup_of_le (ULift.up ((finRotate 3).symm j.down)) ?_
    simp

/-- The normalized short coordinates give a closed immersion in the
specified standard charts over an affine neighbourhood. -/
def ShortEmbedding (F : Family B) : Prop :=
  ∃ (D : EffectiveCartier F.E), D.val = F.origin.ker ∧
    ∃ (s : RegularSection F.E), Defines s D ∧
    ∃ (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
      (A B' : Γ(B,⊤)), Normalized F.origin x y ∧
      ShortEquation F.π (asSection _ s.eval) x y A B' ∧
      ∃ (C : StandardCharts B 2) (i : Over.mk F.π ⟶ projectiveSpace B 2)
        (h : IsLineBundle (tensorPower (dual s.M.val) 3))
        (gen : Generates (tensorPower (dual s.M.val) 3)
          (fun j : ULift.{u} (Fin 3) => poleCoords (asSection _ s.eval) x y j.down)),
        IsClosedImmersion i.left ∧ HasChartCoordinates C (T := Over.mk F.π)
          (⟨⟨_,h⟩,poleCoords (asSection _ s.eval) x y,gen⟩ : Tuple F.E 2) i

lemma local_embedding (b : B ⟶ base) (F : Family B) (q : B) :
    ∃ V : B.affineOpens, q ∈ V.1 ∧ ShortEmbedding (change F V.1.ι) := by
  obtain ⟨V,hq,D,hD,s,hs,x₀,y₀,hn₀⟩ := localPair b F q
  have : IsAffine V.1.toScheme := V.2
  let G := change F V.1.ι
  let u := V.1.ι ≫ b
  obtain ⟨x,y,A,B',hn,he⟩ := normalized_short u G D hD s hs x₀ y₀ hn₀
  let v := poleCoords (asSection _ s.eval) x y
  obtain ⟨hv,gen⟩ := poleCoords_basis u G D hD s hs x y hn
  have uv := universalPoleBasis u G D hD s hs 3 (by decide) v hv
  have h := LineMaps.operations.2.2.2.1 _ _ (LineMaps.operations.2.2.1 _ _ s.M.property) (.ofNat 3)
  let t : Tuple G.E 2 := ⟨⟨_,h⟩,v,gen⟩
  obtain ⟨C⟩ := LineMaps.projective.1 V.1.toScheme 2
  obtain ⟨i,hi,_⟩ := LineMaps.projective.2.2.2.1 C (Over.mk G.π) t
  exact ⟨V,hq,D,hD,s,hs,x,y,A,B',hn,he,C,i,h,gen,
    closedPoleMap u G D hD s hs v uv C i h gen hi,hi⟩

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private pullSection_restrict pullSection_restrict_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

lemma pull_coeff (o : B ⟶ X) {V : X.Opens} (h : ⊤ ≤ o ⁻¹ᵁ V)
    (s t : Γ(L,⊤)) (a : Γ(X,V))
    (ha : restrictModule (show V ≤ ⊤ from le_top) s = a • restrictModule (show V ≤ ⊤ from le_top) t) :
    pullSection o s = o.appLE V ⊤ h a • (show Γ((Scheme.Modules.pullback o).obj L,⊤) from pullSection o t) := by
  have e := pullSection_restrict_smul o h a (restrictModule (show V ≤ ⊤ from le_top) t)
  rw [← ha,pullSection_restrict,pullSection_restrict,restrictModule_comp,
      restrictModule_comp,restrictModule_refl,restrictModule_refl] at e
  exact e

set_option maxHeartbeats 450000 in
lemma pole_infinity (b : B ⟶ base) (F : Family B)
    (D : EffectiveCartier F.E) (hD : D.val = F.origin.ker)
    (s : RegularSection F.E) (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (hn : Normalized F.origin x y) (C : StandardCharts B 2)
    (i : Over.mk F.π ⟶ projectiveSpace B 2)
    (hL : IsLineBundle (tensorPower (dual s.M.val) 3))
    (gen : Generates (tensorPower (dual s.M.val) 3)
          (fun j : ULift.{u} (Fin 3) => poleCoords (asSection _ s.eval) x y j.down))
    (hi : HasChartCoordinates C (T := Over.mk F.π)
          (⟨⟨_,hL⟩,poleCoords (asSection _ s.eval) x y,gen⟩ : Tuple F.E 2) i) :
    IsInfinity C ((Over.homMk F.origin F.section_eq : Over.mk (𝟙 B) ⟶ Over.mk F.π) ≫ i) := by
  have := (EllipticPoles.cartier B b F).1
  let o := F.origin
  let z := asSection _ s.eval
  let v := poleCoords z x y
  obtain ⟨V,e,he,a,c,hx,hy,h,ha,hc⟩ := hn
  have inj := (normalizedPull o h y _ (powerFrame e he 3) c hy hc).1
  obtain ⟨eq,hh⟩ := hi 1
  change nonvanishing y = i.left ⁻¹ᵁ C.opens 1 at eq
  have ht : ⊤ ≤ o ⁻¹ᵁ nonvanishing y := by
    have hw := Scheme.basicOpen_appLE o ⊤ V h c
    rw [hc,Scheme.basicOpen_one,top_inf_eq] at hw
    exact hw.le.trans (o.preimage_mono (coeffOpen y _ (powerFrame e he 3) c hy))
  have hp : ⊤ ≤ (o ≫ i.left) ⁻¹ᵁ C.opens 1 := by
    change ⊤ ≤ o ⁻¹ᵁ (i.left ⁻¹ᵁ C.opens 1)
    rwa [← eq]
  have hz (k : Fin 3) (hk : ∃ r, step z 2 r = v k) :
      (o ≫ i.left).app (C.opens 1) (C.coord 1 k) = 0 := by
    have hzero := ((poleStepExact o s D hD hs 2).2 _).mp hk
    have hc' := pull_coeff o ht (v k) y (i.left.appLE _ _ eq.le (C.coord 1 k)) (hh k)
    rw [hzero] at hc'
    have hr' : (o ≫ i.left).appLE (C.opens 1) ⊤ hp (C.coord 1 k) = o.appLE _ _ ht (i.left.appLE _ _ eq.le (C.coord 1 k)) := by
      exact congrArg (fun g : Γ((projectiveSpace B 2).left,C.opens 1) ⟶ Γ(B,⊤) => g (C.coord 1 k)) (Scheme.Hom.appLE_comp_appLE o i.left (C.opens 1) (nonvanishing y) ⊤ eq.le ht).symm
    have hz' : (o ≫ i.left).appLE (C.opens 1) ⊤ hp (C.coord 1 k) = 0 :=
      hr'.trans (inj (hc'.symm.trans (by dsimp only; rw [zero_smul])))
    have hr := congrArg (B.presheaf.map (homOfLE
      (le_top : (o ≫ i.left) ⁻¹ᵁ C.opens 1 ≤ ⊤)).op) hz'
    rw [← CommRingCat.comp_apply,Scheme.Hom.appLE_map,Scheme.Hom.appLE_eq_app,map_zero] at hr
    exact hr
  exact ⟨top_unique hp,hz 0 ⟨x,rfl⟩,hz 2 ⟨powerSection z 2,rfl⟩⟩

open Specs.GeoVolumeTwo.EllipticPoles (res)
open private nonvanishing_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

lemma chart_coeff {U W : X.Opens} (le : W ≤ U) (t t' : Γ(L,⊤))
    (e : Γ(L,W)) (f : Γ(X,U)) (r a : Γ(X,W))
    (inj : Function.Injective (fun c : Γ(X,W) => c • res W t))
    (hr : r • res W t = e) (ha : res W t' = a • e)
    (hf : res U t' = f • res U t) :
    X.presheaf.map (homOfLE le).op f = a*r := by
  apply inj
  dsimp only
  rw [mul_smul,hr,← ha]
  change restrictModule le_top t' = f • restrictModule (show U ≤ ⊤ from le_top) t at hf
  have eq := restrictModule_smul le f (restrictModule (show U ≤ ⊤ from le_top) t)
  rw [← hf,restrictModule_comp,restrictModule_comp] at eq
  exact eq.symm

lemma chart_short (p : X ⟶ B) (D : EffectiveCartier X) (s : RegularSection X)
    (hs : Defines s D)
    (x : Γ(tensorPower (dual s.M.val) 2,⊤)) (y : Γ(tensorPower (dual s.M.val) 3,⊤))
    (A B' : Γ(B,⊤)) (heq : ShortEquation p (asSection _ s.eval) x y A B')
    (t : Γ(tensorPower (dual s.M.val) 3,⊤))
    (c : Fin 3 → Γ(X,nonvanishing t))
    (hc : ∀ j, res (nonvanishing t) (poleCoords (asSection _ s.eval) x y j) =
      c j • res (nonvanishing t) t) :
    equation (p.appLE ⊤ _ le_top A) (p.appLE ⊤ _ le_top B') (c 0) (c 1) (c 2) := by
  unfold equation
  apply X.IsSheaf.section_ext
  intro q hq
  obtain ⟨W,le,hq',e,he,d,hd,_⟩ := poleFrame s D hs _ q hq
  obtain ⟨a,ha⟩ := powerCoeff e he 2 (res W.1 x)
  obtain ⟨b,hb⟩ := powerCoeff e he 3 (res W.1 y)
  have ht := (isIso_sectionMap_iff _).mp (nonvanishing_frame t) W.1 le
  change Function.Bijective (fun r : Γ(X,W.1) => r • restrictModule le
    (restrictModule (show nonvanishing t ≤ ⊤ from le_top) t)) at ht
  rw [restrictModule_comp] at ht
  obtain ⟨r,hr⟩ := ht.2 (powerSection e 3)
  have cf := chart_coeff le t
  have h₀ := cf _ _ _ _ _ ht.1 hr (step_coeff _ x e hd ha) (hc 0)
  have h₁ := cf _ _ _ _ _ ht.1 hr hb (hc 1)
  have h₂ := cf _ _ _ _ _ ht.1 hr (power_coeff _ e hd 3) (hc 2)
  have h := heq W.1 e he d a b hd ha hb
  dsimp only [equation] at h
  refine ⟨W.1,le,hq',?_⟩
  rw [map_mul,map_pow,map_add,map_add,map_pow,map_mul,map_mul,map_pow,map_mul,map_pow,
      h₀,h₁,h₂,← CommRingCat.comp_apply,Scheme.Hom.appLE_map,
      ← CommRingCat.comp_apply,Scheme.Hom.appLE_map]
  linear_combination r^3 * h

lemma chart_transport {Y : Scheme.{u}} (i : X ⟶ Y) (p : X ⟶ B)
    (A B' : Γ(B,⊤)) (V : Y.Opens) (c : Fin 3 → Γ(Y,V))
    (W : X.Opens) (eq : W = i ⁻¹ᵁ V)
    (h : equation (p.appLE ⊤ W le_top A) (p.appLE ⊤ W le_top B')
      (i.appLE V W eq.le (c 0)) (i.appLE V W eq.le (c 1)) (i.appLE V W eq.le (c 2))) :
    equation (p.appLE ⊤ (i ⁻¹ᵁ V) le_top A) (p.appLE ⊤ (i ⁻¹ᵁ V) le_top B')
      (i.app V (c 0)) (i.app V (c 1)) (i.app V (c 2)) := by
  subst W
  simpa only [Scheme.Hom.appLE_eq_app] using h

open private frame_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences

set_option maxHeartbeats 650000 in
/-- On the two charts covering the cubic the pole orders distinguish all
monomials left by reduction modulo the monic equation in X. -/
lemma pointed_equation [IsAffine B] (b : B ⟶ base) (F : Family B) (emb : ShortEmbedding F) :
    ∃ (A B' : Γ(B,⊤)) (C : StandardCharts B 2) (i : Over.mk F.π ⟶ projectiveSpace B 2),
      IsClosedImmersion i.left ∧
      IsInfinity C ((Over.homMk F.origin F.section_eq : Over.mk (𝟙 B) ⟶ Over.mk F.π) ≫ i) ∧
      ShortCubicImage.OnEquation C A B' i ∧ ShortCubicImage.Transfer C A B' i := by
  obtain ⟨D,hD,s,hs,x,y,A,B',hn,he,C,i,hL,gen,hi,hc⟩ := emb
  have hEq : ShortCubicImage.OnEquation C A B' i := by
    intro j
    obtain ⟨eq,h⟩ := hc j
    let t := poleCoords (asSection _ s.eval) x y j
    exact chart_transport i.left F.π A B' (C.opens j) (C.coord j) _ eq
      (chart_short F.π D s hs x y A B' he t (fun k => i.left.appLE _ _ eq.le (C.coord j k)) h)
  refine ⟨A,B',C,i,hi,pole_infinity b F D hD s hs x y hn C i hL gen hc,hEq,?_⟩
  apply transfer_of_independent hEq
  have := (EllipticPoles.cartier B b F).1
  obtain ⟨V,e,he',a,c,hx,hy,h,ha,hc'⟩ := hn
  let w := asSection _ s.eval
  obtain ⟨d,hd⟩ := (frame_bijective e he').2 (res V w)
  have hz := marked_zero F.origin D hD s hs e he' d hd.symm h
  have cmp := ShortCubicOrders.comparison B b F D hD s hs x y C i hL gen hc
    V e he' h d a c hz ha hc' (step_coeff w x e hd.symm hx) hy (power_coeff w e hd.symm 3)
  intro z
  have hj : (ShortCubicImage.index z = 1 ∧ ShortCubicImage.index (!z) = 2) ∨
      (ShortCubicImage.index z = 2 ∧ ShortCubicImage.index (!z) = 1) := by
    cases z <;> decide
  exact chart_independent z _ _ _ (cmp _ _ hj)

theorem presentations : Specs.GeoVolumeTwo.ShortCubic.presentations.{u} := by
  intro B b F q
  obtain ⟨V,hq,emb⟩ := local_embedding b F q
  have : IsAffine V.1.toScheme := V.2
  let G := change F V.1.ι
  let T := Over.mk (V.1.ι ≫ b)
  obtain ⟨A,B',C,i,hi,ho,he,tr⟩ := pointed_equation (V.1.ι ≫ b) G emb
  obtain ⟨rep,hchart⟩ := ShortCubicImage.image G C i A B' he tr
  obtain ⟨p,ha,hb⟩ := parameters T A B' (unit_of_chart (base_six T) he hchart)
  have represents {W : Over T.left} (r : W ⟶ projectiveSpace T.left 2) :
      OnCubic p C r ↔ ∃! l : W ⟶ Over.mk G.π, l ≫ i = r := by
    rw [← rep r]
    simp only [OnCubic,ShortCubicImage.OnEquation,ha,hb]
    exact Iff.rfl
  let D : PointedCubic p C := ⟨Over.mk G.π,i,hi,represents,Over.homMk G.origin G.section_eq,ho⟩
  refine ⟨V,hq,p,C,D,Iso.refl _,?_⟩
  exact Category.comp_id G.origin

end Embedding
end GeoVolumeTwo.ShortCubic
