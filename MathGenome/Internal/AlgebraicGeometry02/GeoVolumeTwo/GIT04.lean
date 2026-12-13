import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitProj
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Funext
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitInterior
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace GeoVolumeTwo.GIT04
open Toric GitInterior GitWeights MvPolynomial Axis
variable {k : Type u} [Field k]
theorem weightCriteria : tests.{u} := by
  intro k M V _ _ _ _ _ _ hl ρ
  obtain ⟨I,inst,b,w,hw⟩ := weightBasis ρ
  refine ⟨I,inst,b,w,hw,fun v hv => ⟨weightTest hl w _ _ ?_, (stability hl w _ _ ?_ ?_).1⟩⟩
  · intro p hp
    change p = 0 at hp
    rw [hp,map_zero]
  · intro h
    exact hv (b.repr.injective (by rw [map_zero]; exact Finsupp.ext (congrFun h)))
  · intro z _ p hp
    change p = 0 at hp
    rw [hp,map_zero]


private lemma univ : (Finset.univ : Finset Axis.{u}) = {minus,mid,plus} := rfl

private lemma balanced (d : Axis.{u} →₀ ℕ) (h : Finsupp.weight w d = 0) :
    d minus = d plus := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), univ] at h
  have e := congrArg ULift.down h
  simp [w, nsmul_eq_mul] at e
  omega

private lemma degree (d : Axis.{u} →₀ ℕ) :
    d.degree = d minus + (d mid + d plus) := by
  change d.sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (by simp), univ]
  simp

private lemma mono (d : Axis.{u} →₀ ℕ) (c : k) :
    monomial d c = C c * (X minus ^ d minus * (X mid ^ d mid * X plus ^ d plus)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), univ]
  simp

private lemma ev (r : ℕ) (f : Binary k) (x : Plane k) :
    eval x (sub r f) = eval (pair (x mid ^ r) (x minus * x plus)) f := by
  change ((eval x).comp (sub r).toRingHom) f = _
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a; simp [sub]
  · intro i; cases i <;> simp [sub,pair]

private lemma inj [IsAlgClosed k] {r : ℕ} (hr : 0 < r) :
    Function.Injective (sub (k := k) r) := by
  intro f g h
  apply MvPolynomial.funext
  intro y
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y false) hr
  have a := congrArg (eval (triple 1 b (y true))) h
  rw [ev,ev] at a
  have e : pair (y false) (y true) = y := by funext i; cases i <;> rfl
  simpa only [triple,hb,one_mul,e] using a

private lemma subFixed (r : ℕ) (f : Binary k) :
    fixed w (AlgHom.id k _) (sub r f) := by
  unfold fixed translate
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [sub,aeval_C,AlgHom.id_apply]
    rw [AlgHom.commutes]
    rfl
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,MonoidAlgebra.single_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    cases i <;> simp [sub,pair,w,MonoidAlgebra.single_pow,
      MonoidAlgebra.single_mul_single]

private def descend (p : Forms k) (r : ℕ) (d : Axis.{u} →₀ ℕ) : Binary k :=
  C (p.coeff d) * (X false ^ (d mid / r) * X true ^ d minus)

private lemma liftSum {p : Forms k} (hf : fixed w (AlgHom.id k _) p)
    (r : ℕ) (hr : ∀ d ∈ p.support, r * (d mid / r) = d mid) :
    sub r (∑ d ∈ p.support, descend p r d) = p := by
  rw [map_sum]
  conv => rhs; rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have e := balanced d ((invariantForms w p).mp hf d hd)
  rw [mono]
  simp only [sub,descend,map_mul,map_pow,AlgHom.commutes,aeval_X,pair,← pow_mul,hr d hd,
    mul_pow,← e,C_eq_algebraMap]
  ring

private lemma half {p : Forms k} {n : ℕ} (hp : p.IsHomogeneous (2*n))
    (hf : fixed w (AlgHom.id k _) p) (d) (hd : d ∈ p.support) :
    2 * (d mid / 2) = d mid ∧ d mid / 2 + d minus = n := by
  have e := balanced d ((invariantForms w p).mp hf d hd)
  have h : d.degree = 2*n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  rw [degree] at h
  omega

theorem invariantRings : rings.{u} := by
  intro k _ _
  refine ⟨inj (by decide),inj (by decide),?_,?_,ev 2⟩
  · intro p
    constructor
    · intro h
      exact ⟨_,liftSum h 1 (by simp)⟩
    · rintro ⟨f,rfl⟩
      exact subFixed _ _
  · intro n p
    constructor
    · rintro ⟨hp,hf⟩
      refine ⟨_,?_,liftSum hf 2 (fun d hd => (half hp hf d hd).1)⟩
      apply IsHomogeneous.sum
      intro d hd
      rw [← (half hp hf d hd).2]
      exact ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).C_mul _
    · rintro ⟨f,hf,rfl⟩
      refine ⟨hf.aeval _ ?_,subFixed _ _⟩
      intro i
      cases i
      · exact isHomogeneous_X_pow _ _
      · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

open private infiniteStab sameSupport limit from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitInterior

private lemma lat : IsLattice L.{u} := ⟨inferInstance,inferInstance⟩

private lemma ss [IsAlgClosed k] (x : Plane k) :
    semistable w (AlgHom.id k _) x ↔ domain x := by
  constructor
  · rintro ⟨n,hn,p,hp,hf,hv⟩
    rw [p.as_sum,map_sum] at hv
    obtain ⟨d,hd,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have e := balanced d ((invariantForms w p).mp hf d hd)
    have h : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    rw [degree] at h
    rw [mono] at he
    simp only [map_mul,map_pow,eval_X] at he
    by_contra hh
    simp only [domain,not_or,not_not,mul_eq_zero] at hh
    by_cases hm : d mid = 0
    · have ha : d minus ≠ 0 := by omega
      have hb : d plus ≠ 0 := by omega
      rcases hh.2 with h1|h1 <;> simp [h1,ha,hb] at he
    · simp [hh.1,hm] at he
  · intro hx
    obtain ⟨i,hi⟩ : ∃ i, Q x i ≠ 0 := by
      rcases hx with h|h
      · exact ⟨false,pow_ne_zero 2 h⟩
      · exact ⟨true,h⟩
    have hh := (invariantRings (k := k)).2.2.2.1
    have a := (hh 1 (sub 2 (X i))).mpr ⟨X i,isHomogeneous_X _ _,rfl⟩
    refine ⟨2,by decide,_,a.1,a.2,?_⟩
    rw [(invariantRings (k := k)).2.2.2.2,eval_X]
    exact hi

private lemma st [IsAlgClosed k] (x : Plane k) (hx : x ≠ 0) :
    stable w (AlgHom.id k _) x ↔ x minus * x plus ≠ 0 := by
  have h := stability lat w (AlgHom.id k _) x hx (by
    intro z _ p hp
    change p = 0 at hp
    rw [hp,map_zero])
  rw [h.1]
  constructor
  · intro hi
    obtain ⟨hs,d,_,hz,hd,_⟩ := h.2.1 hi
    have e := balanced d hz
    have he : x minus ≠ 0 ↔ x plus ≠ 0 := by
      rw [← hd,← hd,Finsupp.mem_support_iff,Finsupp.mem_support_iff,e]
    have hm : x minus ≠ 0 := by
      intro hm
      apply infiniteStab w x ULift.moduleEquiv.toLinearMap _ _ hs
      · intro hh
        have hh' := LinearMap.congr_fun hh 1
        exact one_ne_zero (show (1 : ℤ) = 0 from hh')
      · intro i hi
        cases i
        · exact (hi hm).elim
        · exact map_zero _
        · exact (he.mpr hi hm).elim
    exact mul_ne_zero hm (he.mp hm)
  · intro hp
    by_contra hn
    obtain ⟨l,hl,hlw,_⟩ := h.2.2 ((ss x).mpr (.inr hp)) hn
    have hm := hlw minus (left_ne_zero_of_mul hp)
    have hq := hlw plus (right_ne_zero_of_mul hp)
    simp [w] at hm hq
    have he : l 1 = 0 := by omega
    apply hl
    ext a
    have ha : a = a.down • (1 : L.{u}) := by ext; simp [zsmul_eq_mul]
    rw [ha,map_zsmul,he,smul_zero,LinearMap.zero_apply]

private lemma move {x y : Plane k} (c t : k) (hc : c ≠ 0) (ht : t ≠ 0)
    (ha : y minus = c * t⁻¹ * x minus) (hb : y mid = c * x mid)
    (hd : y plus = c * t * x plus) : inOrbit w x y := by
  let u := Units.mk0 t ht
  let l : Character L.{u} := ULift.moduleEquiv.toLinearMap
  let g : Point L.{u} k := (LinearMap.toSpanSingleton ℤ (Additive kˣ)
    (Additive.ofMul u)).comp l
  have h : (g 1).toMul = u := by
    change u ^ (1 : ℤ) = u
    simp
  refine ⟨g,Units.mk0 c hc,fun i => ?_⟩
  cases i <;> simp [w,h,u,ha,hb,hd]

private lemma scale {x y : Plane k} (h : inOrbit w x y) :
    ∃ c : k, c ≠ 0 ∧ y mid = c * x mid ∧ y minus * y plus = c^2 * (x minus * x plus) := by
  obtain ⟨g,c,hc⟩ := h
  refine ⟨c,c.ne_zero,by simp [hc,w],?_⟩
  simp only [hc,w,map_neg,toMul_neg,Units.val_mul,Units.val_inv_eq_inv_val]
  have hn := (g 1).toMul.ne_zero
  field_simp

private lemma fiber [IsAlgClosed k] {x y : Plane k} (hx : x minus * x plus ≠ 0)
    (hy : domain y) (h : same x y) : inOrbit w x y := by
  change x mid ^ 2 * (y minus * y plus) = y mid ^ 2 * (x minus * x plus) at h
  have hp : y minus * y plus ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero 2 (hy.resolve_right (not_not.mpr he))) hx) h.symm
  obtain ⟨c,hc,hb⟩ : ∃ c : k, c^2 * (x minus * x plus) = y minus * y plus ∧
      y mid = c * x mid := by
    by_cases hm : x mid = 0
    · rw [hm,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
      have hn := (mul_eq_zero.mp h.symm).resolve_right hx
      obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((y minus * y plus) /
        (x minus * x plus)) (by decide : 0 < 2)
      exact ⟨c,by rw [hc,div_mul_cancel₀ _ hx],by rw [hm,mul_zero]; simpa using hn⟩
    · refine ⟨y mid / x mid,?_,(div_mul_cancel₀ _ hm).symm⟩
      rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hm),← h,mul_comm]
  have hcn : c ≠ 0 := by intro he; simp [he,hp.symm] at hc
  have hx' := right_ne_zero_of_mul hx
  have hy' := right_ne_zero_of_mul hp
  apply move c (y plus / (c * x plus)) hcn (by simp [hy',hcn,hx']) _ hb
  · field_simp
  · field_simp
    linear_combination -hc

open private scaleMono from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitInterior

private lemma center [IsAlgClosed k] (x : Plane k) (hm : x mid ≠ 0)
    (he : x minus * x plus = 0) : specializes w x (triple 0 1 0) := by
  let l : Character L.{u} := ULift.moduleEquiv.toLinearMap
  have ht : specializes w x (triple 0 (x mid) 0) := by
    rcases mul_eq_zero.mp he with h|h
    · have h1 := limit w x l (by intro i hi; cases i <;> simp_all [w,l])
      convert h1 using 1
      funext i; cases i <;> simp [triple,facePoint,w,l]
    · have h1 := limit w x (-l) (by intro i hi; cases i <;> simp_all [w,l])
      convert h1 using 1
      funext i; cases i <;> simp [triple,facePoint,w,l]
  intro n p hph hp
  have hv := ht n p hph hp
  let c := Units.mk0 (x mid) hm
  have hh : eval (triple 0 (x mid) 0) p = (x mid)^n * eval (triple 0 1 0) p := by
    rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hph (mem_support_iff.mp hd)
    rw [scaleMono (w := w) (x := triple 0 1 0) 0 c (by intro i; cases i <;> simp [triple,c]) d]
    simp [hd',c]
  rw [hh] at hv
  exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hm)

private lemma inv {x y : Plane k} (h : inOrbit w x y) : same x y := by
  obtain ⟨c,_,hb,he⟩ := scale h
  simp only [same,Q,pair,hb,he]
  ring

private lemma orbitDomain {x y : Plane k} (hx : domain x) (h : inOrbit w x y) : domain y := by
  simp only [domain,ne_eq,mul_eq_zero,sameSupport h]
  simpa [domain,mul_eq_zero] using hx

private lemma centerClosed (y : Plane k) (hy : domain y)
    (h : specializes w (triple 0 1 0) y) : inOrbit w (triple 0 1 0) y := by
  have hz (i) (hi : triple (0 : k) 1 0 i = 0) : y i = 0 := by
    simpa using h 1 (X i) (isHomogeneous_X _ _) (fun z hz => by
      rw [eval_X]; exact (sameSupport hz i).mpr hi)
  have ha := hz minus rfl
  have hc := hz plus rfl
  have hb : y mid ≠ 0 := by simpa [domain,ha] using hy
  exact move (y mid) 1 hb one_ne_zero (by simp [ha,triple]) (by simp [triple])
    (by simp [hc,triple])

theorem orbitFibers : fibers.{u} := by
  intro k _ _
  refine ⟨fun _ _ hx hy => ⟨fiber hx hy,inv⟩,?_,centerClosed⟩
  intro x hx
  refine ⟨by simp [same,Q,pair,triple,eq_comm],fun he => ?_⟩
  have hm : x mid ≠ 0 := hx.resolve_right (not_not.mpr he)
  refine ⟨center x hm he,?_,?_⟩
  · intro h
    exact ⟨(sameSupport h minus).mp rfl,(sameSupport h plus).mp rfl⟩
  · rintro ⟨ha,hc⟩
    exact move (x mid)⁻¹ 1 (inv_ne_zero hm) one_ne_zero (by simp [triple,ha])
      (by simp [triple,hm]) (by simp [triple,hc])

private lemma charts [IsAlgClosed k] (d : ℕ) (f : Binary k) (hd : 0 < d)
    (hn : f ≠ 0) (hf : f.IsHomogeneous d) : chart f d := by
  have hr := invariantRings (k := k)
  have h := (hr.2.2.2.1 d (sub 2 f)).mpr ⟨f,hf,rfl⟩
  have hne : sub 2 f ≠ 0 := by rw [← map_zero (sub (k := k) 2)]; exact hr.2.1.ne hn
  refine ⟨hne,h.1,h.2,?_,?_,?_⟩
  · intro x
    rw [← hr.2.2.2.2]
    exact ⟨fun he => ⟨(ss x).mp ⟨_,by omega,_,h.1,h.2,he⟩,he⟩,And.right⟩
  · intro r p hp
    rw [← hr.2.2.2.1, and_iff_right hp]
    have he := h.2
    unfold fixed at he ⊢
    rw [he,MonoidAlgebra.single_pow,one_pow,AlgHom.id_apply,AlgHom.id_apply]
    constructor
    · intro eq
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro m
      apply mul_right_cancel₀ (pow_ne_zero r hne)
      simpa only [MonoidAlgebra.coeff_mul_single_one] using
        congrArg (fun z => MonoidAlgebra.coeff z m) eq
    · intro e; rw [e]
  · intro r s g l
    rw [← map_pow,← map_pow,← map_mul,← map_mul]
    exact hr.2.1.eq_iff

private lemma curve {W : Set (Plane k)} (hw : ClosedFamily W)
    (z : k → Plane k) (f : Axis.{u} → Polynomial k)
    (he : ∀ t i, Polynomial.eval t (f i) = z t i) (hz : ∀ t, domain (z t)) :
    {t | z t ∈ W}.Finite ∨ ∀ t, z t ∈ W := by
  by_cases h : {t | z t ∈ W}.Finite
  · exact .inl h
  right
  intro t
  apply hw.2.2 _ (hz t)
  intro n p _ hp
  let r := eval₂Hom Polynomial.C f p
  have e (a : k) : Polynomial.eval a r = eval (z a) p := by
    change ((Polynomial.evalRingHom a).comp (eval₂Hom Polynomial.C f)) p = _
    congr 1
    ext <;> simp [he]
  have hr : r = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (show {a | z a ∈ W}.Infinite from h)
    intro a ha
    change Polynomial.eval a r = 0
    rw [e]
    exact hp _ ha
  rw [← e,hr,Polynomial.eval_zero]

private lemma closedImages [IsAlgClosed k] (W : Set (Plane k)) (hw : ClosedFamily W) :
    ({t | imageAt W 1 t}.Finite ∨ ∀ t, imageAt W 1 t) ∧
    ({t | imageAt W t 1}.Finite ∨ ∀ t, imageAt W t 1) := by
  constructor
  · let z := fun t : k => triple 1 1 t
    have hz (t) : domain (z t) := .inl one_ne_zero
    rcases curve hw z (fun i => match i with
        | minus => 1 | mid => 1 | plus => Polynomial.X)
        (by intro t i; cases i <;> simp [z,triple]) hz with h|h
    · left
      apply (h.insert 0).subset
      rintro t ⟨x,hx,he⟩
      by_cases ht : t = 0
      · exact .inl ht
      right
      simp only [Q,pair,one_mul] at he
      have hp : x minus * x plus ≠ 0 := by
        intro hh
        have hm := (hw.1 x hx).resolve_right (not_not.mpr hh)
        exact mul_ne_zero (pow_ne_zero 2 hm) ht (he.trans hh)
      exact hw.2.1 _ hx _ (fiber hp (hz t) (by simpa [same,Q,pair,z,triple] using he))
    · exact .inr fun t => ⟨_,h t,by simp [z,triple,Q,pair]⟩
  · let z := fun t : k => triple 1 t 1
    have hz (t) : domain (z t) := .inr (mul_ne_zero one_ne_zero one_ne_zero)
    rcases curve hw z (fun i => match i with
        | minus => 1 | mid => Polynomial.X | plus => 1)
        (by intro t i; cases i <;> simp [z,triple]) hz with h|h
    · left
      apply (h.image (fun s => s^2)).subset
      rintro t ⟨x,hx,he⟩
      obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
      refine ⟨s,?_,rfl⟩
      have ho := fiber (x := z s) (y := x) (mul_ne_zero one_ne_zero one_ne_zero)
        (hw.1 x hx) (by simpa [same,Q,pair,z,triple] using he.symm)
      have hp : x minus * x plus ≠ 0 := by
        simp only [ne_eq,mul_eq_zero,sameSupport ho]
        simp [z,triple]
      exact hw.2.1 _ hx _ (fiber hp (hz s) (by simpa [same,Q,pair,z,triple] using he))
    · right
      intro t
      obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
      exact ⟨_,h s,by simp [z,triple,Q,pair]⟩

private lemma hasCenter [IsAlgClosed k] {W : Set (Plane k)} (hw : ClosedFamily W)
    {a : k} (ha : a ≠ 0) (h : imageAt W a 0) : triple 0 1 0 ∈ W := by
  obtain ⟨x,hx,e⟩ := h
  rw [mul_zero] at e
  have he : x minus * x plus = 0 := (mul_eq_zero.mp e.symm).resolve_left ha
  have hm := (hw.1 x hx).resolve_right (not_not.mpr he)
  apply hw.2.2 _ (.inl one_ne_zero)
  intro n p hp hv
  exact center x hm he n p hp (fun z hz => hv z (hw.2.1 _ hx z hz))

private lemma separate [IsAlgClosed k] (W Z : Set (Plane k)) (hw : ClosedFamily W)
    (hz : ClosedFamily Z) (hd : Disjoint W Z) (a b : k) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : imageAt W a b) (g : imageAt Z a b) : False := by
  by_cases hb : b = 0
  · subst b
    have ha := hab.resolve_right (by simp)
    exact Set.disjoint_left.mp hd (hasCenter hw ha h) (hasCenter hz ha g)
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨y,hy,hf⟩ := g
  have hp : x minus * x plus ≠ 0 := by
    intro hh
    have hm := (hw.1 x hx).resolve_right (not_not.mpr hh)
    exact mul_ne_zero (pow_ne_zero 2 hm) hb (he.trans (by simp [Q,pair,hh]))
  have hs : same x y := by
    unfold same
    apply mul_right_cancel₀ hb
    rw [mul_right_comm _ _ b,he,mul_right_comm (Q y false) _ b,hf,mul_right_comm]
  exact Set.disjoint_left.mp hd (hw.2.1 _ hx y (fiber hp (hz.1 y hy) hs)) hy

theorem goodQuotient : quotient.{u} := by
  intro k _ _
  refine ⟨fun x => ⟨ss x,?_,st x⟩,?_,fun x y hx h => ⟨orbitDomain hx h,inv h⟩,
    charts,closedImages,separate⟩
  · constructor
    · intro hx he
      rcases hx with h|h
      · exact pow_ne_zero 2 h (congrFun he false)
      · exact h (congrFun he true)
    · intro h
      by_contra hn
      simp only [domain,not_or,not_not] at hn
      apply h
      funext i
      cases i <;> simp [Q,pair,hn.1,hn.2]
  · intro a b hab
    obtain ⟨s,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    exact ⟨triple 1 s b,by simpa [domain,triple] using hab,by simp [Q,triple]⟩

theorem exceptionalOrbits : exceptional.{u} := by
  intro k _ _ x y hx hy e _
  refine ⟨sameSupport,fun h => ?_⟩
  let c := y mid / x mid
  have hc := div_ne_zero hy hx
  have hb : y mid = c * x mid := (div_mul_cancel₀ _ hx).symm
  by_cases ha : x minus = 0
  · have ha' := (h minus).mpr ha
    by_cases hd : x plus = 0
    · exact move c 1 hc one_ne_zero (by simp [ha,ha']) hb (by simp [hd,(h plus).mpr hd])
    have hd' := mt (h plus).mp hd
    exact move c (y plus / (c * x plus)) hc (div_ne_zero hd' (mul_ne_zero hc hd))
      (by simp [ha,ha']) hb (by have : c ≠ 0 := hc; field_simp)
  · have hd := (mul_eq_zero.mp e).resolve_left ha
    have ha' := mt (h minus).mp ha
    exact move c (c * x minus / y minus) hc (div_ne_zero (mul_ne_zero hc ha) ha')
      (by have : c ≠ 0 := hc; field_simp) hb (by simp [hd,(h plus).mpr hd])

section Schemes
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

lemma invariantOpen_le {n : ℕ} (hn : 0 < n) {p : Forms k} (hp : p.IsHomogeneous n)
    (hf : fixed w (AlgHom.id k _) p) :
    Proj.basicOpen (planeGrading k) p ≤ ssOpen k :=
  le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le p
    (le_iSup_of_le hp (le_iSup_of_le hf le_rfl))))

theorem semistableOpen (k : Type u) [Field k] :
    ssOpen k = Proj.basicOpen (planeGrading k) (X mid ^ 2) ⊔
      Proj.basicOpen (planeGrading k) (X minus * X plus) := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun hn => iSup_le fun p => iSup_le fun hp =>
      iSup_le fun hf => ?_
    intro x hx
    rw [Proj.mem_basicOpen,p.as_sum] at hx
    obtain ⟨d,hd,hm⟩ : ∃ d ∈ p.support, monomial d (p.coeff d) ∉ x.asHomogeneousIdeal := by
      by_contra! h
      exact hx (x.asHomogeneousIdeal.toIdeal.sum_mem h)
    have e := balanced d ((invariantForms w p).mp hf d hd)
    have h : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    rw [degree] at h
    rw [mono] at hm
    change x ∈ Proj.basicOpen (planeGrading k) (_ * (_ * (_ * _))) at hm
    simp only [Proj.basicOpen_mul, TopologicalSpace.Opens.mem_inf] at hm
    rw [Proj.basicOpen_pow _ _ _ (by decide : 0 < 2), Proj.basicOpen_mul]
    by_cases h0 : d mid = 0
    · have ha : 0 < d minus := by omega
      have hb : 0 < d plus := by omega
      rw [Proj.basicOpen_pow _ _ _ ha, Proj.basicOpen_pow _ _ _ hb] at hm
      exact Or.inr ⟨hm.2.1,hm.2.2.2⟩
    · rw [Proj.basicOpen_pow _ _ _ (Nat.pos_of_ne_zero h0)] at hm
      exact Or.inl hm.2.2.1
  · apply sup_le
    · exact invariantOpen_le (by decide : 0 < 2) (isHomogeneous_X_pow _ _)
        (by simpa [sub,pair] using subFixed 2 (X false : Binary k))
    · exact invariantOpen_le (by decide : 0 < 1+1)
        ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
        (by simpa [sub,pair] using subFixed 2 (X true : Binary k))

namespace Quadratic
variable {d e : ℕ} {f g : Binary k}

lemma homogeneous (hf : f ∈ lineGrading k d) : sub 2 f ∈ planeGrading k (2*d) := by
  change f.IsHomogeneous d at hf
  refine hf.aeval _ ?_
  intro i
  cases i
  · exact isHomogeneous_X_pow _ _
  · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

lemma numerator {m : ℕ} (hg : g ∈ lineGrading k (m • d)) :
    sub 2 g ∈ planeGrading k (m • (2*d)) := by
  simpa only [smul_eq_mul, mul_left_comm 2 m] using homogeneous hg

def loc (f : Binary k) : Localization.Away f →+* Localization.Away (sub 2 f) :=
  IsLocalization.map (M := Submonoid.powers f) (T := Submonoid.powers (sub 2 f)) _ (sub 2).toRingHom
    (by rintro _ ⟨m,rfl⟩; exact ⟨m, by change _ = sub 2 _; rw [map_pow]⟩)

lemma loc_mk (hf : f ∈ lineGrading k d) (m : ℕ) (hg : g ∈ lineGrading k (m • d)) :
    loc f (Away.mk _ hf m g hg).val =
      (Away.mk _ (homogeneous hf) m (sub 2 g) (numerator hg)).val := by
  simp only [loc, Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  exact Subtype.ext (by change sub 2 (f^m) = _; rw [map_pow])

lemma pull_exists (hf : f ∈ lineGrading k d) :
    ∃ a : Away (lineGrading k) f →+* Away (planeGrading k) (sub 2 f), ∀ z, (a z).val = loc f z.val := by
  have h : ∀ z : Away (lineGrading k) f, ∃ y : Away (planeGrading k) (sub 2 f),
      y.val = loc f z.val := by
    intro z
    obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf z
    exact ⟨_,(loc_mk hf m ha).symm⟩
  choose a ha using h
  exact ⟨{
    toFun := a
    map_one' := by apply val_injective; simp [ha]
    map_zero' := by apply val_injective; simp [ha]
    map_add' := by intros; apply val_injective; simp [ha]
    map_mul' := by intros; apply val_injective; simp [ha] },ha⟩

def pull (hf : f ∈ lineGrading k d) := (pull_exists hf).choose

lemma pull_mk (hf : f ∈ lineGrading k d) (m : ℕ) (hg : g ∈ lineGrading k (m • d)) :
    pull hf (Away.mk _ hf m g hg) =
      Away.mk _ (homogeneous hf) m (sub 2 g) (numerator hg) := by
  apply val_injective
  exact ((pull_exists hf).choose_spec _).trans (loc_mk hf m hg)


lemma square (hf : f ∈ lineGrading k d) (hg : g ∈ lineGrading k e) :
    Away.isLocalizationElem (homogeneous hf) (homogeneous hg) =
    (pull hf (Away.isLocalizationElem hf hg)) ^ 2 := by
  unfold Away.isLocalizationElem
  rw [pull_mk]
  apply val_injective
  simp only [val_pow, Away.val_mk, Localization.mk_pow, map_pow, ← pow_mul, mul_comm 2]
  congr 1
  exact Subtype.ext (by simp [← pow_mul])

open CategoryTheory.Limits
abbrev Index (k : Type u) [Field k] := Σ d : PNat, lineGrading k d
abbrev form (i : Index k) : Binary k := i.2.val
abbrev F (i : Index k) := sub 2 (form i)
abbrev pos (i : Index k) := Nat.mul_pos (by decide : 0 < 2) i.1.property
abbrev src (i : Index k) := Proj.awayι (planeGrading k) (F i) (homogeneous i.2.property) (pos i)
abbrev dst (i : Index k) := Proj.awayι (lineGrading k) (form i) i.2.property i.1.property
abbrev localMap (i : Index k) := Spec.map (CommRingCat.ofHom (pull i.2.property)) ≫ dst i

lemma saturated (i j : Index k) :
    localMap i ⁻¹ᵁ Proj.basicOpen (lineGrading k) (form j) =
    src i ⁻¹ᵁ Proj.basicOpen (planeGrading k) (F j) := by
  rw [localMap,Scheme.Hom.comp_preimage,dst,src,
    Proj.awayι_preimage_basicOpen _ i.2.property i.1.property j.2.property j.1.property,
    Proj.awayι_preimage_basicOpen _ (homogeneous i.2.property) (pos i)
      (homogeneous j.2.property) (pos j), SpecMap_preimage_basicOpen,
    square, PrimeSpectrum.basicOpen_pow _ _ (by decide : 0 < 2)]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma restrictMap {a : Binary k} {n : ℕ} (ha : a ∈ lineGrading k n)
    (hf : f ∈ lineGrading k d) (hg : g ∈ lineGrading k e)
    (h : a = f*g) (H : sub 2 a = sub 2 f * sub 2 g) :
    Spec.map (CommRingCat.ofHom (awayMap (planeGrading k) (homogeneous hg) H)) ≫
        Spec.map (CommRingCat.ofHom (pull hf)) =
    Spec.map (CommRingCat.ofHom (pull ha)) ≫
        Spec.map (CommRingCat.ofHom (awayMap (lineGrading k) hg h)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨m,b,hb,rfl⟩ := Away.mk_surjective _ hf z
  change awayMap _ (homogeneous hg) H (pull hf _) = pull ha (awayMap _ hg h _)
  rw [pull_mk,awayMap_mk,awayMap_mk]
  apply val_injective
  rw [show ∀ z, (pull ha z).val = loc a z.val from (pull_exists ha).choose_spec,loc_mk]
  simp only [Away.val_mk, map_mul, map_pow]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
lemma overlap (i j : Index k) :
    pullback.fst (src i) (src j) ≫ localMap i =
    pullback.snd (src i) (src j) ≫ localMap j := by
  have H : sub 2 (form i * form j) = F i * F j := map_mul _ _ _
  have ha : form i * form j ∈ lineGrading k (i.1.val+j.1.val) :=
    SetLike.mul_mem_graded i.2.property j.2.property
  apply (cancel_epi (Proj.pullbackAwayιIso _ (homogeneous i.2.property) (pos i)
    (homogeneous j.2.property) (pos j) H).inv).mp
  dsimp only [src,localMap,dst]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    ← Category.assoc, restrictMap ha i.2.property j.2.property rfl H,
    ← Category.assoc (Spec.map _) (Spec.map (CommRingCat.ofHom (pull j.2.property))),
    restrictMap ha j.2.property i.2.property (mul_comm _ _) (H.trans (mul_comm _ _)),
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]
  rfl


lemma contained (i : Index k) : Proj.basicOpen (planeGrading k) (F i) ≤ ssOpen k :=
  invariantOpen_le (pos i) (homogeneous i.2.property) (subFixed _ _)

local instance srcOpen (i : Index k) : IsOpenImmersion (src i) := by
  have aux (f : Forms k) (n : ℕ) (hf : f ∈ planeGrading k n) (hn : 0 < n) :
      IsOpenImmersion (Proj.awayι (planeGrading k) f hf hn) := inferInstance
  exact aux _ _ (homogeneous i.2.property) (pos i)

def inclusion (i : Index k) := IsOpenImmersion.lift (ssOpen k).ι (src i) (by
  rw [Scheme.Opens.range_ι]
  change (src i).opensRange ≤ ssOpen k
  exact (Proj.opensRange_awayι _ _ (homogeneous i.2.property) (pos i)).le.trans (contained i))

@[reassoc] lemma inclusion_fac (i : Index k) :
    inclusion i ≫ (ssOpen k).ι = src i := IsOpenImmersion.lift_fac ..

lemma range_inclusion (i : Index k) :
    Set.range (inclusion i) =
      ((ssOpen k).ι ⁻¹ᵁ Proj.basicOpen (planeGrading k) (F i) : Set (ssOpen k).toScheme) := by
  ext x
  change _ ↔ (ssOpen k).ι x ∈ Proj.basicOpen (planeGrading k) (F i)
  rw [← Proj.opensRange_awayι _ _ (homogeneous i.2.property) (pos i)]
  change _ ↔ (ssOpen k).ι x ∈ Set.range (src i)
  rw [← inclusion_fac]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩; exact ⟨y,(ssOpen k).ι.isOpenEmbedding.injective hy⟩

lemma covers (x : (ssOpen k).toScheme) : ∃ i : Index k, x ∈ Set.range (inclusion i) := by
  have hx : (ssOpen k).ι x ∈ ssOpen k := x.property
  replace hx := (semistableOpen k).le hx
  rcases hx with hx|hx
  · refine ⟨⟨⟨1,one_pos⟩,X false,isHomogeneous_X k false⟩,?_⟩
    rw [range_inclusion]
    simp only [F,form,sub,aeval_X,pair]; exact hx
  · refine ⟨⟨⟨1,one_pos⟩,X true,isHomogeneous_X k true⟩,?_⟩
    rw [range_inclusion]
    simp only [F,form,sub,aeval_X,pair]; exact hx

def atlas (k : Type u) [Field k] : (ssOpen k).toScheme.AffineOpenCover where
  I₀ := Index k
  X i := CommRingCat.of (Away (planeGrading k) (F i))
  f := inclusion
  idx x := (covers x).choose
  covers x := (covers x).choose_spec
  map_prop i := by
    refine @IsOpenImmersion.of_comp _ _ _ _ (ssOpen k).ι _ ?_
    rw [inclusion_fac]
    infer_instance

lemma scalars (hf : f ∈ lineGrading k d) (a : k) :
    pull hf (fromZeroRingHom _ _ (algebraMap k (lineGrading k 0) a)) =
      fromZeroRingHom _ _ (algebraMap k (planeGrading k 0) a) := by
  apply val_injective
  rw [show ∀ z, (pull hf z).val = loc f z.val from (pull_exists hf).choose_spec]
  change loc f (Localization.mk (algebraMap k (Binary k) a) 1) =
    Localization.mk (algebraMap k (Forms k) a) 1
  simp only [loc,Localization.mk_eq_mk',IsLocalization.map_mk']
  congr 1
  · exact AlgHom.commutes (sub 2) a
  · exact Subtype.ext (map_one (sub 2))

set_option backward.isDefEq.respectTransparency false in
lemma construct (k : Type u) [Field k] : ∃ p : ssPlane k ⟶ binaryProj k,
    ∀ i : Index k, inclusion i ≫ p.left = localMap i := by
  let L : ∀ i : (atlas k).openCover.I₀, (atlas k).openCover.X i ⟶ Proj (lineGrading k) :=
    fun i => localMap i
  have compat : ∀ i j : Index k, pullback.fst (inclusion i) (inclusion j) ≫ L i =
      pullback.snd (inclusion i) (inclusion j) ≫ L j := by
    intro i j
    have h : pullback.fst (inclusion i) (inclusion j) ≫ src i =
        pullback.snd (inclusion i) (inclusion j) ≫ src j := by
      rw [← inclusion_fac, ← inclusion_fac j,pullback.condition_assoc]
    have a := congrArg (fun q => pullback.lift _ _ h ≫ q) (overlap i j)
    change pullback.lift _ _ h ≫ (pullback.fst (src i) (src j) ≫ localMap i) =
      pullback.lift _ _ h ≫ (pullback.snd (src i) (src j) ≫ localMap j) at a
    rw [pullback.lift_fst_assoc,pullback.lift_snd_assoc] at a
    exact a
  let p := (atlas k).openCover.glueMorphisms L compat
  have hp : ∀ i : Index k, inclusion i ≫ p = localMap i :=
    (atlas k).openCover.ι_glueMorphisms L compat
  refine ⟨Over.homMk p ?_, hp⟩
  apply (atlas k).openCover.hom_ext
  intro i
  change inclusion i ≫ p ≫ Proj.toSpecZero (lineGrading k) ≫ _ =
    inclusion i ≫ (ssOpen k).ι ≫ Proj.toSpecZero (planeGrading k) ≫ _
  rw [← Category.assoc, hp, inclusion_fac_assoc]
  dsimp only [localMap,src,dst]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact scalars (k := k) (show form (k := k) i ∈ lineGrading k (i : Index k).1.val from (i : Index k).2.property) a

lemma preimage {p : ssPlane k ⟶ binaryProj k}
    (hp : ∀ i : Index k, inclusion i ≫ p.left = localMap i) (j : Index k) :
    (ssOpen k).ι ⁻¹ᵁ Proj.basicOpen (planeGrading k) (F j) =
      p.left ⁻¹ᵁ Proj.basicOpen (lineGrading k) (form j) := by
  ext x
  obtain ⟨i,y,rfl⟩ := covers x
  have he := saturated i j
  rw [← hp,← inclusion_fac] at he
  exact SetLike.ext_iff.mp he.symm y

lemma normalize {R σ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    {A : ℕ → σ} [GradedRing A] {x : R} (hx : x ∈ A d) (hd : 0 < d)
    (h : ⊤ ≤ Proj.awayι A x hx hd ⁻¹ᵁ Proj.basicOpen A x) :
    Proj.awayToSection A x ≫ (Proj.awayι A x hx hd).appLE _ ⊤ h =
      (Scheme.ΓSpecIso (CommRingCat.of (Away A x))).inv := by
  let U := Proj.basicOpen A x
  let b := Proj.basicOpenIsoSpec A x hx hd
  have hi : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  change Proj.awayToSection A x ≫ (b.inv ≫ U.ι).appLE U ⊤ _ = _
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Away A x))).hom).mp
  rw [Iso.hom_inv_id,← Scheme.Hom.appLE_comp_appLE b.inv U.ι U ⊤ ⊤ U.ι_preimage_self.ge
    (by simp),hi, show b.inv.appLE ⊤ ⊤ (by simp) = b.inv.appTop from (b.inv.app_eq_appLE (U := ⊤)).symm, ← Category.assoc _ U.topIso.inv,
    ← Category.assoc, ← Proj.basicOpenToSpec_app_top]
  change b.hom.appTop ≫ b.inv.appTop = _
  rw [← Scheme.Hom.comp_appTop,b.inv_hom_id]
  exact Scheme.Hom.id_app _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma sectionMap {p : ssPlane k ⟶ binaryProj k}
    (hp : ∀ i : Index k, inclusion i ≫ p.left = localMap i) (i : Index k) :
    Proj.awayToSection (lineGrading k) (form i) ≫ p.left.appLE _ _ (preimage hp i).le =
    CommRingCat.ofHom (pull i.2.property) ≫ Proj.awayToSection (planeGrading k) (F i) ≫
      (ssOpen k).ι.app _ := by
  let U := Proj.basicOpen (planeGrading k) (F i)
  let V := Proj.basicOpen (lineGrading k) (form i)
  let W := (ssOpen k).ι ⁻¹ᵁ U
  have hi : ⊤ ≤ inclusion i ⁻¹ᵁ W := by
    intro x _
    change inclusion i x ∈ W
    exact (Set.ext_iff.mp (range_inclusion i) _).mp ⟨x,rfl⟩
  have hs : ⊤ ≤ src i ⁻¹ᵁ U := by rw [← inclusion_fac]; exact hi
  have ht : ⊤ ≤ dst i ⁻¹ᵁ V := by
    intro x _
    change dst i x ∈ V
    have hr : Set.range (dst i) = (V : Set (Proj (lineGrading k))) :=
      congrArg (fun u : (Proj (lineGrading k)).Opens => (u : Set (Proj (lineGrading k))))
        (Proj.opensRange_awayι _ _ i.2.property i.1.property)
    exact (Set.ext_iff.mp hr _).mp ⟨x,rfl⟩
  have : IsOpenImmersion (inclusion i) := (atlas k).map_prop i
  have : IsIso ((inclusion i).app W) := (inclusion i).isIso_app W (by
    change (W : Set _) ⊆ Set.range (inclusion i)
    rw [range_inclusion])
  have : IsIso (homOfLE hi) := ⟨⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  let t := (inclusion i).appLE W ⊤ hi
  have : IsIso t := by unfold t Scheme.Hom.appLE; infer_instance
  apply (cancel_mono t).mp
  let r := CommRingCat.ofHom (pull i.2.property)
  have h₁ : p.left.appLE V W (preimage hp i).le ≫ t =
      (dst i).appLE V ⊤ ht ≫ (Spec.map r).appTop := by
    unfold t
    erw [show (Spec.map r).appTop = (Spec.map r).appLE ⊤ ⊤ (by simp) from
      Scheme.Hom.app_eq_appLE _, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact hp i
  have h₂ : (ssOpen k).ι.app U ≫ t = (src i).appLE U ⊤ hs := by
    unfold t
    rw [Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact inclusion_fac i
  erw [Category.assoc,h₁,← Category.assoc, normalize i.2.property i.1.property ht,
    Category.assoc,Category.assoc,h₂,normalize (homogeneous i.2.property) (pos i) hs]
  exact (Scheme.ΓSpecIso_inv_naturality r).symm

lemma pullback_formula {p : ssPlane k ⟶ binaryProj k}
    (hp : ∀ i : Index k, inclusion i ≫ p.left = localMap i) : quadraticPullback p := by
  intro d hd f _ hf
  let i : Index k := ⟨⟨d,hd⟩,f,hf⟩
  refine ⟨preimage hp i,homogeneous hf,?_⟩
  intro r g hg
  refine ⟨numerator hg,?_⟩
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (sectionMap hp i))
    (Away.mk _ hf r g hg)
  refine h.trans ?_
  exact congrArg (fun z => (ssOpen k).ι.app _ (Proj.awayToSection (planeGrading k) (sub 2 f) z))
    (pull_mk hf r hg)

lemma lineCover (y : Proj (lineGrading k)) :
    ∃ i : Index k, y ∈ Proj.basicOpen (lineGrading k) (form i) := by
  let c := Proj.affineOpenCover (lineGrading k)
  let i : Index k := c.idx y
  have h : y ∈ Set.range (dst i) := c.covers y
  have hr : Set.range (dst i) =
      (Proj.basicOpen (lineGrading k) (form i) : Set (Proj (lineGrading k))) :=
    congrArg (fun u : (Proj (lineGrading k)).Opens => (u : Set (Proj (lineGrading k))))
      (Proj.opensRange_awayι _ _ i.2.property i.1.property)
  exact ⟨i, (Set.ext_iff.mp hr _).mp h⟩

lemma affine {p : ssPlane k ⟶ binaryProj k}
    (hp : ∀ i : Index k, inclusion i ≫ p.left = localMap i) : IsAffineHom p.left := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨i,hi⟩ := lineCover (k := k) y
  refine ⟨Proj.basicOpen (lineGrading k) (form i),hi,
    Proj.isAffineOpen_basicOpen _ _ i.2.property i.1.property,?_⟩
  rw [← preimage hp]
  have : IsOpenImmersion (inclusion i) := (atlas k).map_prop i
  have he : (inclusion i).opensRange = (ssOpen k).ι ⁻¹ᵁ Proj.basicOpen (planeGrading k) (F i) :=
    TopologicalSpace.Opens.ext (range_inclusion i)
  rw [← he]; exact isAffineOpen_opensRange (inclusion i)

lemma primeLift (P : Ideal (Binary k)) [P.IsPrime] :
    ∃ J : Ideal (Forms k), J.IsPrime ∧ ∀ g : Binary k, sub 2 g ∈ J ↔ g ∈ P := by
  let K := AlgebraicClosure (FractionRing (Binary k ⧸ P))
  let φ : Binary k →+* K := (algebraMap (Binary k ⧸ P) K).comp (Ideal.Quotient.mk P)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (φ (X false)) (by decide : 0 < 2)
  let ψ : Forms k →+* K := eval₂Hom (φ.comp C) (triple 1 a (φ (X true)))
  have eq : ψ.comp (sub 2).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ,sub]
    · intro i
      cases i <;> simp [ψ,sub,pair,triple,ha]
  refine ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ, fun g => ?_⟩
  change ψ.comp (sub 2).toRingHom g = 0 ↔ _
  rw [eq]
  have inj : Function.Injective (algebraMap (Binary k ⧸ P) K) := by
    rw [IsScalarTower.algebraMap_eq _ (FractionRing (Binary k ⧸ P)) K]
    exact (algebraMap (FractionRing (Binary k ⧸ P)) K).injective.comp
      (IsFractionRing.injective _ _)
  exact (map_eq_zero_iff _ inj).trans Ideal.Quotient.eq_zero_iff_mem

lemma onto {p : ssPlane k ⟶ binaryProj k}
    (hp : ∀ i : Index k, inclusion i ≫ p.left = localMap i) : Surjective p.left := by
  constructor
  intro y
  change ProjectiveSpectrum (lineGrading k) at y
  obtain ⟨i,hi⟩ := lineCover (k := k) y
  have hy : form i ∉ y.asHomogeneousIdeal.toIdeal := hi
  have := y.isPrime
  obtain ⟨J,hJ,hmem⟩ := primeLift y.asHomogeneousIdeal.toIdeal
  have test (j : Index k) : F j ∈ J.homogeneousCore (planeGrading k) ↔
      form j ∈ y.asHomogeneousIdeal.toIdeal := by
    rw [← hmem]
    exact ⟨fun h => Ideal.toIdeal_homogeneousCore_le _ _ h,
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem
        (show SetLike.IsHomogeneousElem (planeGrading k) (F j) from ⟨_,homogeneous j.2.property⟩)⟩
  have hn := mt (test i).mp hy
  let x : ProjectiveSpectrum (planeGrading k) :=
    ⟨_, hJ.homogeneousCore, fun h => hn (h (HomogeneousIdeal.mem_irrelevant_of_mem
      _ (pos i) (homogeneous i.2.property)))⟩
  let z : (ssOpen k).toScheme := ⟨x,contained i (show (show Proj (planeGrading k) from x) ∈
    Proj.basicOpen (planeGrading k) (F i) from hn)⟩
  let t : ProjectiveSpectrum (lineGrading k) := p.left z
  have eq (j : Index k) : form j ∈ t.asHomogeneousIdeal.toIdeal ↔
      form j ∈ y.asHomogeneousIdeal.toIdeal := by
    have h := SetLike.ext_iff.mp (preimage hp j) z
    change F j ∉ J.homogeneousCore (planeGrading k) ↔ form j ∉ t.asHomogeneousIdeal.toIdeal at h
    exact (not_iff_not.mp h.symm).trans (test j)
  refine ⟨z,?_⟩
  change t = y
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  ext a
  rw [Ideal.IsHomogeneous.mem_iff _ t.asHomogeneousIdeal.isHomogeneous,
    Ideal.IsHomogeneous.mem_iff _ y.asHomogeneousIdeal.isHomogeneous]
  apply forall_congr'
  intro n
  let b := DirectSum.decompose (lineGrading k) a n
  have h := eq ⟨⟨i.1.val+n,Nat.add_pos_left i.1.property _⟩,form i * b.val,
    SetLike.mul_mem_graded i.2.property b.property⟩
  have ht := mt (eq i).mp hy
  change form i * b.val ∈ t.asHomogeneousIdeal.toIdeal ↔ form i * b.val ∈ y.asHomogeneousIdeal.toIdeal at h
  simpa only [t.isPrime.mul_mem_iff_mem_or_mem,y.isPrime.mul_mem_iff_mem_or_mem,hy,ht,false_or] using h

end Quadratic

theorem quadraticMorphism (k : Type u) [Field k] :
    ∃ p : ssPlane k ⟶ binaryProj k, quadraticPullback p ∧ IsAffineHom p.left ∧ Surjective p.left := by
  obtain ⟨p,hp⟩ := Quadratic.construct k
  exact ⟨p,Quadratic.pullback_formula hp,Quadratic.affine hp,Quadratic.onto hp⟩



lemma lineReduced (k : Type u) [Field k] : AlgebraicGeometry.IsReduced (Proj (lineGrading k)) := by
  have stalk (x : Proj (lineGrading k)) : _root_.IsReduced ((Proj (lineGrading k)).presheaf.stalk x) := by
    let P := x.asHomogeneousIdeal.toIdeal
    have : P.IsPrime := x.isPrime
    have aux : _root_.IsReduced (AtPrime (lineGrading k) P) :=
      isReduced_of_injective (algebraMap (AtPrime (lineGrading k) P) (Localization P.primeCompl))
        (val_injective _)
    exact isReduced_of_injective _ (Proj.stalkIso (lineGrading k) x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

lemma sectionsInjective (p : ssPlane k ⟶ binaryProj k) [IsAffineHom p.left] [Surjective p.left]
    (U : (binaryProj k).left.Opens) : Function.Injective (p.left.app U) := by
  have : AlgebraicGeometry.IsReduced (binaryProj k).left := lineReduced k
  have := IsSchemeTheoreticallyDominant.of_isDominant p.left
  exact p.left.app_injective U

lemma quadraticEpi (p : ssPlane k ⟶ binaryProj k) [IsAffineHom p.left] [Surjective p.left] :
    Epi p.left := by
  constructor
  intro Z f g h
  have he : f.base = g.base := by
    ext y
    obtain ⟨x,rfl⟩ := p.left.surjective y
    exact congrArg (fun a => (a : (ssPlane k).left ⟶ Z) x) h
  apply Scheme.Hom.ext he
  intro U
  have mono : Mono (p.left.app (g ⁻¹ᵁ U)) :=
    ConcreteCategory.mono_of_injective _ (sectionsInjective p _)
  apply (cancel_mono (p.left.app (g ⁻¹ᵁ U))).mp
  have hh := Scheme.Hom.congr_app h.symm U
  rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at hh
  erw [hh,Category.assoc,Category.assoc,Scheme.Hom.naturality]
  congr 2

lemma factorUnique (p : ssPlane k ⟶ binaryProj k) [IsAffineHom p.left] [Surjective p.left]
    {Z : SchemeOverRing k} (a b : binaryProj k ⟶ Z) (h : p ≫ a = p ≫ b) : a = b := by
  have := quadraticEpi p
  apply Over.OverMorphism.ext
  exact (cancel_epi p.left).mp (congrArg Over.Hom.left h)

end Schemes


/- The coaction uses inverse translation, as in GitWeights. The left action
in GitProj is obtained by evaluating this right action at the inverse. -/
namespace Linearization
open LinearAlgebraicGroups LinearAlgebraicGroups.Specs.DiagonalizableGroups
open RepTheorySurvey.Invariants.Specs
open scoped TensorProduct
lemma torusReductive (k M : Type u) [Field k] [AddCommGroup M] :
    rationalLinearlyReductive (groupAlgebra k (Multiplicative M)) := by
  classical
  intro V _ _ _ ρ
  obtain ⟨I,inst,b,w,hw⟩ := GitWeights.weightBasis (M := M) ρ
  let e := Fintype.equivFin I
  let B := b.reindex e
  refine ⟨Fintype.card I,fun i => Submodule.span k {B i},?_,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      B.linearIndependent.iSupIndep_span_singleton ?_⟩
  · intro i
    refine ⟨?_,by simp [B.ne_zero i],?_⟩
    · intro x
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp x.property
      let z : Submodule.span k {B i} := ⟨B i,Submodule.mem_span_singleton_self _⟩
      refine ⟨a • (z ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w (e.symm i)))),?_⟩
      rw [← ha,map_smul,map_smul]
      change a • (B i ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (w (e.symm i)))) = _
      rw [show B i = b (e.symm i) by simp [B],hw]
    · intro T h _
      by_cases ht : T = ⊥
      · exact .inl ht
      obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (h hx)
      have ha : a ≠ 0 := fun he => h0 (by rw [he,zero_smul])
      right
      refine le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      simpa [smul_smul,ha] using T.smul_mem a⁻¹ hx
  · rw [← Submodule.span_range_eq_iSup]
    exact B.span_eq

open MvPolynomial
abbrev H (k : Type u) [Field k] := groupAlgebra k (Multiplicative L.{u})
def weightMap (k : Type u) [Field k] : Forms k →ₐ[k] Forms k ⊗[k] H k :=
  aeval fun i => X i ⊗ₜ[k] MonoidAlgebra.of k _ (Multiplicative.ofAdd (-w i))

def planeCoaction (k : Type u) [Field k] : RationalAlgebraAction (H k) (Forms k) where
  coaction := weightMap k
  coassoc x := by
    let l := (Algebra.TensorProduct.assoc k k k (Forms k) (H k) (H k)).toAlgHom.comp
      ((Algebra.TensorProduct.map (weightMap k) (AlgHom.id k (H k))).comp (weightMap k))
    let r := (Algebra.TensorProduct.map (AlgHom.id k (Forms k))
      (Bialgebra.comulAlgHom k (H k))).comp (weightMap k)
    suffices l = r from DFunLike.congr_fun this x
    ext i
    simp [l,r,weightMap,H,MonoidAlgebra.of_apply]
  counit x := by
    let l := (Algebra.TensorProduct.rid k k (Forms k)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k (Forms k))
        (Bialgebra.counitAlgHom k (H k))).comp (weightMap k))
    suffices l = AlgHom.id k _ from DFunLike.congr_fun this x
    ext i
    simp [l,weightMap,H,MonoidAlgebra.of_apply]

open GitWeights
variable {k : Type u} [Field k]
lemma weightMap_eq (p : Forms k) :
    weightMap k p = (MonoidAlgebra.scalarTensorEquiv k (Forms k)).symm
      (translate w (AlgHom.id k _) p) := by
  let e := (MonoidAlgebra.scalarTensorEquiv k (Forms k) (M := Multiplicative L.{u})).symm
  suffices weightMap k = (e.toAlgHom.restrictScalars k).comp
      (aeval (fun i => MonoidAlgebra.single (Multiplicative.ofAdd (-w i)) (X i : Forms k))) from
    DFunLike.congr_fun this p
  ext i
  simp [e,weightMap,MonoidAlgebra.of_apply]

lemma coaction_fixed (p : Forms k) :
    (planeCoaction k).coaction p = p ⊗ₜ[k] (1 : H k) ↔ fixed w (AlgHom.id k _) p := by
  change weightMap k p = _ ↔ _
  rw [weightMap_eq]
  have he := (MonoidAlgebra.scalarTensorEquiv k (Forms k) (M := Multiplicative L.{u})).symm.injective.eq_iff
    (a := translate w (AlgHom.id k _) p) (b := MonoidAlgebra.single 1 p)
  rw [MonoidAlgebra.scalarTensorEquiv_symm_single] at he
  exact he

open private translateMono from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitWeights
lemma coaction_degree (n : ℕ) (p : Forms k) :
    weightMap k (homogeneousComponent n p) =
      (homogeneousComponent n).rTensor (H k) (weightMap k p) := by
  rw [p.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl),
    weightMap_eq (monomial _ _),translateMono, MonoidAlgebra.scalarTensorEquiv_symm_single,
    LinearMap.rTensor_tmul, AlgHom.id_apply,
    homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl)]
  split
  · rw [weightMap_eq,translateMono,MonoidAlgebra.scalarTensorEquiv_symm_single]; rfl
  · simp

attribute [local instance] MvPolynomial.gradedAlgebra
def A (k : Type u) [Field k] (d : ℕ) := (planeGrading k d).toAddSubgroup
instance grade (k : Type u) [Field k] : GradedRing (A k) where
  one_mem := SetLike.one_mem_graded (planeGrading k)
  mul_mem := fun {i j a b} ha hb =>
    show a * b ∈ planeGrading k (i+j) from SetLike.mul_mem_graded (show a ∈ planeGrading k i from ha) (show b ∈ planeGrading k j from hb)
  decompose' := DirectSum.decompose (planeGrading k)
  left_inv := fun _ => (DirectSum.decompose (planeGrading k)).left_inv _
  right_inv := fun _ => (DirectSum.decompose (planeGrading k)).right_inv _

lemma linearized (k : Type u) [Field k] : GitProj.Linearized (planeCoaction k) (A k) where
  scalars a := isHomogeneous_C _ a
  constants x hx := by
    change x ∈ homogeneousSubmodule Axis k 0 at hx
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at hx
    exact hx
  graded n := ⟨homogeneousComponent n,fun x => (decomposition.decompose'_apply x n).symm,
    coaction_degree n⟩

end Linearization
end GeoVolumeTwo.GIT04

namespace GeoVolumeTwo.GIT04
open AlgebraicGeometry CategoryTheory HomogeneousIdeal
section Comparison

variable {R S σ τ : Type u} [CommRing R] [CommRing S]
  [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
  {A : ℕ → σ} {B : ℕ → τ} [GradedRing A] [GradedRing B]
  (f : A →+*ᵍ B) (g : B →+*ᵍ A)

lemma gradedCover (h : ∀ y, f (g y) = y) : irrelevant B ≤ (irrelevant A).map f := by
  apply (irrelevant_le B).mpr
  intro i hi x hx
  change x ∈ Ideal.map f (irrelevant A).toIdeal
  exact Ideal.mem_map_of_mem f (mem_irrelevant_of_mem A hi (g.map_mem hx)) |> fun t => h x ▸ t

lemma gradedProjIso (h : ∀ y, f (g y) = y) (h' : ∀ x, g (f x) = x) :
    IsIso (Proj.map f (gradedCover f g h)) := by
  refine ⟨Proj.map g (gradedCover g f h'), ?_, ?_⟩
  · rw [← Proj.map_comp]
    have e : f.comp g = GradedRingHom.id B := by ext x; exact h x
    rw [← Proj.map_id (𝒜 := B)]
    congr 1
  · rw [← Proj.map_comp]
    have e : g.comp f = GradedRingHom.id A := by ext x; exact h' x
    rw [← Proj.map_id (𝒜 := A)]
    congr 1

end Comparison

section
variable {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) (V : Y.Opens) (h : e.hom ⁻¹ᵁ V = U)
def restrictIso (h : e.hom ⁻¹ᵁ V = U) : U.toScheme ≅ V.toScheme where
  hom := e.hom.resLE V U h.ge
  inv := e.inv.resLE U V (by rw [← h,← Scheme.Hom.comp_preimage,e.inv_hom_id]; exact le_rfl)
  hom_inv_id := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,Scheme.Hom.resLE_comp_ι,Scheme.Hom.resLE_comp_ι_assoc,e.hom_inv_id,
      Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,Scheme.Hom.resLE_comp_ι,Scheme.Hom.resLE_comp_ι_assoc,e.inv_hom_id,
      Category.comp_id,Category.id_comp]
end
end GeoVolumeTwo.GIT04

namespace GeoVolumeTwo.GIT04.Linearization
open LinearAlgebraicGroups LinearAlgebraicGroups.Specs.DiagonalizableGroups
open AlgebraicGeometry CategoryTheory Opposite WithConv

/-- Identify the group algebra with the Laurent ring, smooth in every characteristic. -/
lemma smooth (k : Type u) [Field k] : Algebra.Smooth k (H k) := by
  have : Algebra.Smooth (Polynomial k) (LaurentPolynomial k) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  have : IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
    IsScalarTower.of_algebraMap_eq fun a => (Polynomial.toLaurent_C a).symm
  have : Algebra.Smooth k (Polynomial k) := {}
  have := Algebra.Smooth.comp k (Polynomial k) (LaurentPolynomial k)
  exact Algebra.Smooth.of_equiv ((AddMonoidAlgebra.domCongr k k
    (AddEquiv.ulift : L.{u} ≃+ ℤ).symm).trans (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k L.{u}))

variable {k : Type u} [Field k]

abbrev generator : Multiplicative L.{u} := Multiplicative.ofAdd 1

def unitChar (D : TestAlgebra k) : (Multiplicative L.{u} →* Dˣ) ≃* Dˣ where
  toFun f := f generator
  invFun t := {
    toFun := fun m => t ^ m.toAdd.down
    map_one' := by change t ^ (0 : ℤ) = 1; simp
    map_mul' := fun a b => zpow_add t a.toAdd.down b.toAdd.down }
  left_inv f := by
    apply MonoidHom.ext; intro m
    change f generator ^ m.toAdd.down = f m
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    change m.toAdd.down • (1 : L.{u}) = m.toAdd
    apply ULift.ext
    simp [zsmul_eq_mul]
  right_inv t := by change t ^ (1 : ℤ) = t; simp
  map_mul' _ _ := rfl

abbrev test (D : TestAlgebra k) := (testSpec k).obj (op D)

def affineUnits (D : TestAlgebra k) :
    ((groupPointsFunctor k).obj (torus k)).obj D ≃* Dˣ :=
  ((gmIso (Spec (.of k))).app (op (test D))).groupIsoToMulEquiv.trans
    (Units.mapEquiv (Scheme.ΓSpecIso (.of D)).commRingCatIsoToRingEquiv.toMulEquiv)

lemma affineUnits_apply (D : TestAlgebra k) (g : Points (torus k).X D) :
    (affineUnits D g).val = (Scheme.ΓSpecIso (.of D)).hom (gmEquiv (test D) g).val := rfl

/-- On affine tests, the character of the generator gives the unit of the multiplicative group. -/
def pointsIso (k : Type u) [Field k] :
    convolutionPoints (H k) ≅ (groupPointsFunctor k).obj (torus k) := by
  refine DiagonalizableGroups.convolutionCharacterIso _ ≪≫
    (NatIso.ofComponents (fun D => ((affineUnits D).trans (unitChar D).symm).toGrpIso) ?_).symm
  intro D E f
  apply GrpCat.ext
  intro g
  apply (unitChar E).injective
  apply Units.ext
  change (((unitChar E).symm (affineUnits E (mapPoints f g))) generator).val =
    f.hom ((((unitChar D).symm (affineUnits D g)) generator).val)
  change (unitChar E ((unitChar E).symm _)).val = f.hom (unitChar D ((unitChar D).symm _)).val
  erw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,affineUnits_apply,affineUnits_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.hom.toRingHom))) (gmEquiv (test D) g).val

lemma pointsIso_apply (D : TestAlgebra k) (g : H k →ₐ[k] D) (m : L.{u}) :
    g (MonoidAlgebra.of k _ (Multiplicative.ofAdd m)) =
      ((affineUnits D ((pointsIso k).hom.app D (toConv g))) ^ m.down).val := by
  let χ := (MonoidHom.toHomUnitsMulEquiv
    ((MonoidAlgebra.liftMulEquiv k D (Multiplicative L.{u})).symm (toConv g)))
  change (χ (Multiplicative.ofAdd m)).val =
    ((affineUnits D ((affineUnits D).symm (unitChar D χ))) ^ m.down).val
  rw [MulEquiv.apply_symm_apply]
  exact congrArg (fun f : Multiplicative L.{u} →* Dˣ => (f (Multiplicative.ofAdd m)).val)
    ((unitChar D).symm_apply_apply χ).symm

open GitClosed HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev invGr (k : Type u) [Field k] := GitProj.gr (planeCoaction k) (A k)
local instance invGrade (k : Type u) [Field k] : GradedRing (invGr k) :=
  (GitProj.grading _ _ (linearized k)).some

abbrev domainScheme (k : Type u) [Field k] :=
  GitProj.source (planeCoaction k) (A k) (linearized k)
abbrev targetScheme (k : Type u) [Field k] :=
  GitProj.target (planeCoaction k) (A k) (linearized k)

lemma rawQuotient (k : Type u) [Field k] [IsAlgClosed k] :
    ∃ (p : domainScheme k ⟶ targetScheme k),
      GitProj.glued _ _ (linearized k) p ∧
      ∃ _ : ModObj (torus k).X (domainScheme k),
        GitProj.induced _ _ (linearized k) (torus k) (pointsIso k) ∧
        GitProj.universal (torus k) p := by
  have := smooth k
  obtain ⟨p,hp⟩ := GitProj.glue _ _ (linearized k)
  exact ⟨p,hp,GitProj.quotient _ _ (linearized k) (torusReductive k L.{u})
    (torus k) (pointsIso k) p hp⟩

def changeGrade (k : Type u) [Field k] : A k →+*ᵍ planeGrading k where
  __ := RingHom.id _
  map_mem := fun h => h

def forgetGrade (k : Type u) [Field k] : planeGrading k →+*ᵍ A k where
  __ := RingHom.id _
  map_mem := fun h => h

def planeIso (k : Type u) [Field k] : Proj (planeGrading k) ≅ Proj (A k) :=
  have _h := gradedProjIso (changeGrade k) (forgetGrade k) (fun _ => rfl) (fun _ => rfl)
  asIso (Proj.map (changeGrade k) (gradedCover _ (forgetGrade k) (fun _ => rfl)))

abbrev U (k : Type u) [Field k] := GitProj.ss (planeCoaction k) (A k)
lemma planePreimage (k : Type u) [Field k] :
    (planeIso k).hom ⁻¹ᵁ U k = ssOpen k := by
  ext x
  change (planeIso k).hom x ∈ U k ↔ x ∈ ssOpen k
  simp only [U,GitProj.ss,ssOpen,TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨d,hd,f,hf,hx⟩
    exact ⟨d,hd,f.val,hf,(coaction_fixed _).mp (sub_eq_zero.mp f.property),hx⟩
  · rintro ⟨d,hd,f,hf,hw,hx⟩
    exact ⟨d,hd,⟨f,sub_eq_zero.mpr ((coaction_fixed _).mpr hw)⟩,hf,hx⟩

set_option backward.isDefEq.respectTransparency false in
lemma planeBase (k : Type u) [Field k] :
    (planeIso k).hom ≫ Proj.toSpecZero (A k) ≫
      Spec.map (CommRingCat.ofHom (GitProj.scalar _ _ (linearized k))) =
    Proj.toSpecZero (planeGrading k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (planeGrading k 0))) := by
  apply (Proj.affineOpenCover (planeGrading k)).openCover.hom_ext
  intro i
  let f : Forms k := i.2.val
  have hf : f ∈ A k i.1.val := i.2.property
  have H := gradedCover (changeGrade k) (forgetGrade k) (fun _ => rfl)
  change Proj.awayι _ (changeGrade k f) ((changeGrade k).map_mem hf) i.1.property ≫
      Proj.map (changeGrade k) H ≫ _ = Proj.awayι _ _ _ _ ≫ _
  rw [Proj.awayι_comp_map_assoc (changeGrade k) H i.1.property f hf, Proj.awayι_toSpecZero_assoc,Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

def domainIso (k : Type u) [Field k] : ssPlane k ≅ domainScheme k := by
  refine Over.isoMk (restrictIso (planeIso k) _ _ (planePreimage k)) ?_
  change (planeIso k).hom.resLE _ _ _ ≫ (U k).ι ≫ _ = (ssOpen k).ι ≫ _
  rw [Scheme.Hom.resLE_comp_ι_assoc,planeBase]

lemma domainIso_fac (k : Type u) [Field k] :
    (domainIso k).hom.left ≫ (U k).ι = (ssOpen k).ι ≫ (planeIso k).hom :=
  Scheme.Hom.resLE_comp_ι _ _

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory GitClosed HomogeneousLocalization
open Specs.GeoVolumeTwo.Veronese
attribute [local instance] MvPolynomial.gradedAlgebra invGrade
variable {k : Type u} [Field k] [IsAlgClosed k]
abbrev Model₂ (k : Type u) [Field k] := Model (invGr k) 2
def binaryInclusion (k : Type u) [Field k] [IsAlgClosed k] : Binary k →+* B (planeCoaction k) :=
  (sub 2).toRingHom.codRestrict (B (planeCoaction k)).toSubring (fun f =>
    sub_eq_zero.mpr ((coaction_fixed _).mpr (subFixed 2 f)))

variable (V : Model₂ k)
lemma binary_mem (f : Binary k) : binaryInclusion k f ∈ V.ring := by
  induction f using DirectSum.Decomposition.inductionOn (lineGrading k) with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact V.ring.add_mem hx hy
  | homogeneous x =>
    exact V.contains _ _ (Quadratic.homogeneous x.property)

def binaryMap : lineGrading k →+*ᵍ V.gr where
  __ := (binaryInclusion k).codRestrict V.ring (binary_mem V)
  map_mem := fun h => Quadratic.homogeneous h

lemma degreeSurj {d : ℕ} {x : V.ring} (hx : x ∈ V.gr d) :
    ∃ f ∈ lineGrading k d, binaryMap V f = x := by
  obtain ⟨f,hf,he⟩ := ((invariantRings (k := k)).2.2.2.1 d x.val.val).mp
    ⟨hx,(coaction_fixed _).mp (sub_eq_zero.mp x.val.property)⟩
  exact ⟨f,hf,Subtype.ext (Subtype.ext he)⟩

lemma binaryBijective : Function.Bijective (binaryMap V) := by
  constructor
  · intro x y h
    exact (invariantRings (k := k)).2.1 (congrArg (fun z : V.ring => z.val.val) h)
  intro y
  induction y using DirectSum.Decomposition.inductionOn V.gr with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | homogeneous y =>
    obtain ⟨a,_,ha⟩ := degreeSurj V y.property
    exact ⟨a,ha⟩

def binaryEquiv : Binary k ≃+* V.ring :=
  RingEquiv.ofBijective (binaryMap V).toRingHom (binaryBijective V)

def binaryInv : V.gr →+*ᵍ lineGrading k where
  __ := (binaryEquiv V).symm.toRingHom
  map_mem := by
    intro d x hx
    obtain ⟨f,hf,rfl⟩ := degreeSurj V hx
    change (binaryEquiv V).symm (binaryEquiv V f) ∈ _
    rwa [RingEquiv.symm_apply_apply]

lemma binaryCover :
    HomogeneousIdeal.irrelevant V.gr ≤
      (HomogeneousIdeal.irrelevant (lineGrading k)).map (binaryMap V) :=
  gradedCover _ (binaryInv V) (binaryEquiv V).apply_symm_apply

def binaryIso : Proj V.gr ≅ Proj (lineGrading k) :=
  have _h := gradedProjIso (binaryMap V) (binaryInv V)
    (binaryEquiv V).apply_symm_apply (binaryEquiv V).symm_apply_apply
  asIso (Proj.map (binaryMap V) (binaryCover V))

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory GitClosed HomogeneousLocalization
open Specs.GeoVolumeTwo.Veronese Quadratic
attribute [local instance] MvPolynomial.gradedAlgebra invGrade
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {p : domainScheme k ⟶ targetScheme k} (hp : GitProj.glued _ _ (linearized k) p)
  (V : Model₂ k) {e : Proj (invGr k) ≅ Proj V.gr} (he : Compatible (by decide : 0 < 2) V e)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
include hp he in
/-- The Veronese comparison and the invariant inclusion compose on each chart
to the previously constructed quadratic substitution. -/
lemma compareLocal (i : Index k) :
    inclusion i ≫ (domainIso k).hom.left ≫ p.left ≫ e.hom ≫ (binaryIso V).hom = localMap i := by
  let f := form i
  let a := binaryMap V f
  have ha : a ∈ V.gr i.1.val := (binaryMap V).map_mem i.2.property
  have hF := V.includeMem ha
  obtain ⟨j,hj,hq⟩ := (hp _ (pos i) _ hF).2
  obtain ⟨b,hb,hw⟩ := he.2 _ i.1.property a ha
  have ha' : F i ∈ A k (2*i.1.val) := hF
  let r := CommRingCat.ofHom (Away.map (changeGrade k) (F i))
  have hsrc : inclusion i ≫ (domainIso k).hom.left = Spec.map r ≫ j := by
    apply (cancel_mono (U k).ι).mp
    rw [Category.assoc,domainIso_fac,inclusion_fac_assoc,Category.assoc,hj]
    exact Proj.awayι_comp_map (changeGrade k) (gradedCover _ (forgetGrade k) (fun _ => rfl))
      (pos i) (F i) ha'
  rw [← Category.assoc,hsrc,Category.assoc,← Category.assoc j,hq,
    Category.assoc _ (Proj.awayι _ _ _ _),← Category.assoc (Proj.awayι _ _ _ _),hw,
    Category.assoc _ (Proj.awayι _ _ _ _)]
  erw [Proj.awayι_comp_map (binaryMap V) (binaryCover V) i.1.property f i.2.property]
  unfold localMap
  rw [← Category.assoc (Spec.map r),← Spec.map_comp,← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨m,g,hg,rfl⟩ := Away.mk_surjective _ i.2.property z
  change Away.map (changeGrade k) (F i) (Away.map (GitProj.inc (planeCoaction k) (A k)) a.val
    (b (Away.map (binaryMap V) f _))) = pull i.2.property _
  rw [Away.map_mk,hb,Away.map_mk,Away.map_mk,pull_mk]
  rfl

include hp he in
lemma compareGlobal :
    ∃ (b : targetScheme k ≅ binaryProj k) (q : ssPlane k ⟶ binaryProj k),
      (domainIso k).hom ≫ p ≫ b.hom = q ∧ quadraticPullback q ∧
        IsAffineHom q.left ∧ Surjective q.left := by
  obtain ⟨q,hq⟩ := Quadratic.construct k
  let t : (targetScheme k).left ≅ (binaryProj k).left := e ≪≫ binaryIso V
  have eq : (domainIso k).hom.left ≫ p.left ≫ t.hom = q.left := by
    apply (atlas k).openCover.hom_ext
    intro i
    exact (compareLocal hp V he i).trans (hq i).symm
  have ep := GitProj.epic (torusReductive k L.{u}) hp
  have ht : t.hom ≫ (binaryProj k).hom = (targetScheme k).hom := by
    apply (cancel_epi p.left).mp
    apply (cancel_epi (domainIso k).hom.left).mp
    rw [← Category.assoc p.left,← Category.assoc,← Category.assoc,Category.assoc _ p.left t.hom,
      eq,Over.w,Over.w,Over.w]
  exact ⟨Over.isoMk t ht,q,Over.OverMorphism.ext eq,pullback_formula hq,affine hq,onto hq⟩

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Transport
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LinearAlgebraicGroups

section Sections
variable {X Y Z W : Scheme.{u}}
def read (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(Y,U)) : Γ(X,V) := f.appLE U V h s

lemma twice (f : X ⟶ Y) (g : Y ⟶ Z) {U : Z.Opens} {V : Y.Opens} {L : X.Opens}
    (h : V ≤ g ⁻¹ᵁ U) (j : L ≤ f ⁻¹ᵁ V) (s : Γ(Z,U)) :
    read f j (read g h s) = read (f ≫ g) (j.trans ((TopologicalSpace.Opens.map f.base).monotone h)) s := by
  unfold read
  rw [← CommRingCat.comp_apply,Scheme.Hom.appLE_comp_appLE]

lemma sameRead (f g : X ⟶ Y) (e : f = g) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (j : V ≤ g ⁻¹ᵁ U) (s : Γ(Y,U)) :
    read f h s = read g j s := by subst g; rfl

lemma readId (f : X ⟶ X) (e : f = 𝟙 X) {U : X.Opens}
    (h : U ≤ f ⁻¹ᵁ U) (s : Γ(X,U)) : read f h s = s := by
  subst f
  unfold read
  erw [← Scheme.Hom.app_eq_appLE, Scheme.Hom.id_app]
  rfl

lemma readFull (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y,U)) :
    f.app U s = read f le_rfl s := by unfold read; rw [← Scheme.Hom.app_eq_appLE]

lemma changeSection {X' W' : Scheme.{u}} (a b : W ⟶ X) (a' b' : W' ⟶ X')
    (i : X' ⟶ X) (j : W' ⟶ W) (ha : a' ≫ i = j ≫ a) (hb : b' ≫ i = j ≫ b)
    {U : X.Opens} {V : X'.Opens} (l : a ⁻¹ᵁ U ≤ b ⁻¹ᵁ U)
    (l' : a' ⁻¹ᵁ V ≤ b' ⁻¹ᵁ V) (h : V ≤ i ⁻¹ᵁ U)
    (s : Γ(X,U)) (hs : a.app U s = b.appLE U _ l s) :
    a'.app V (read i h s) = b'.appLE V _ l' (read i h s) := by
  have hj : a' ⁻¹ᵁ V ≤ j ⁻¹ᵁ (a ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage,← ha,Scheme.Hom.comp_preimage]
    exact (TopologicalSpace.Opens.map a'.base).monotone h
  rw [readFull] at hs ⊢
  change read a' _ _ = read b' l' _
  change read a _ _ = read b l _ at hs
  have eq := congrArg (read j hj) hs
  rw [twice,twice] at eq ⊢
  exact (sameRead _ _ ha _ _ s).trans (eq.trans (sameRead _ _ hb.symm _ _ s))
end Sections

variable {k : Type u} [Field k] (G : Grp (SchemeOver k))
  {X X' Y Y' : SchemeOver k} [ModObj G.X X'] (e : X ≅ X') (b : Y' ≅ Y)
  (p : X' ⟶ Y') (q : X ⟶ Y)

abbrev moved : ModObj G.X X :=
  have : IsMonHom (Iso.refl G.X).hom := inferInstanceAs (IsMonHom (𝟙 G.X))
  ModObj.ofIso (Iso.refl G.X) e.symm

section
variable [ModObj G.X X]
  (ha : leftMap G.X X ≫ e.hom = G.X ◁ e.hom ≫ leftMap G.X X')
  (hp : e.hom ≫ p ≫ b.hom = q)

include ha in
lemma backwards : leftMap G.X X' ≫ e.inv = G.X ◁ e.inv ≫ leftMap G.X X := by
  apply (cancel_mono e.hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,ha,
    ← Category.assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp]

include ha hp in
lemma invariant (h : GIT.invariantMap G.X p) : GIT.invariantMap G.X q := by
  unfold GIT.invariantMap at *
  rw [← hp,← Category.assoc,ha,Category.assoc,← Category.assoc (leftMap _ _),
    h,Category.assoc,whiskerLeft_snd_assoc]

include ha hp in
lemma descend (h : GIT.goodQuotient G.X p)
    (inj : ∀ U, Function.Injective (q.left.app U)) :
    GIT.invariantSheaf G.X q (invariant G e b p q ha hp h.1.choose) := by
  intro U
  refine ⟨inj U,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩
    exact GitProj.Sections.autoInv q.left _ _
      (congrArg Over.Hom.left (invariant G e b p q ha hp h.1.choose)) U _ t
  intro hs
  let V := b.hom.left ⁻¹ᵁ U
  have hE : e.inv.left ≫ q.left = p.left ≫ b.hom.left :=
    congrArg Over.Hom.left (show e.inv ≫ q = p ≫ b.hom by rw [← hp,Iso.inv_hom_id_assoc])
  have he : p.left ⁻¹ᵁ V ≤ e.inv.left ⁻¹ᵁ (q.left ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage e.inv.left q.left,hE]; exact le_rfl
  let s' := read e.inv.left he s
  obtain ⟨t,ht⟩ := ((h.1.choose_spec V).2 s').mpr
    (changeSection _ _ _ _ e.inv.left (G.X ◁ e.inv).left
      (congrArg Over.Hom.left (backwards G e ha))
      (congrArg Over.Hom.left (whiskerLeft_snd G.X e.inv).symm) _ _ he s hs)
  have hu : U ≤ b.inv.left ⁻¹ᵁ V := by
    unfold V
    rw [← Scheme.Hom.comp_preimage,← Over.comp_left,Iso.inv_hom_id]
    exact le_rfl
  have hv : q.left ⁻¹ᵁ U ≤ e.hom.left ⁻¹ᵁ (p.left ⁻¹ᵁ V) := by
    unfold V
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,← Over.comp_left,
      ← Over.comp_left,Category.assoc,hp]
  refine ⟨read b.inv.left hu t,?_⟩
  have eq := congrArg (read e.hom.left hv) ht
  unfold s' at eq
  rw [readFull,twice,twice] at eq
  rw [readFull,twice]
  have comm : q.left ≫ b.inv.left = e.hom.left ≫ p.left :=
    congrArg Over.Hom.left (show q ≫ b.inv = e.hom ≫ p by rw [← hp]; simp)
  exact (sameRead _ _ comm _ _ t).trans (eq.trans
    (readId _ (congrArg Over.Hom.left e.hom_inv_id) _ s))

include ha in
lemma stable {Z : Set X.left} (hz : GIT.invariantSet G.X Z) :
    GIT.invariantSet G.X (e.inv.left ⁻¹' Z) := by
  unfold GIT.invariantSet at *
  have h := congrArg (fun S => (G.X ◁ e.inv).left ⁻¹' S) hz
  change (leftMap G.X X' ≫ e.inv).left ⁻¹' Z = (snd G.X X' ≫ e.inv).left ⁻¹' Z
  rw [backwards G e ha,← whiskerLeft_snd]
  exact h

include hp in
lemma image (Z : Set X.left) :
    q.left '' Z = b.hom.left '' (p.left '' (e.inv.left ⁻¹' Z)) := by
  have hi : Function.Surjective e.inv.left := e.inv.left.homeomorph.surjective
  have eq : e.inv ≫ q = p ≫ b.hom := by rw [← hp,Iso.inv_hom_id_assoc]
  rw [Set.image_image]
  change _ = (p ≫ b.hom).left '' _
  rw [← eq]
  change _ = (q.left ∘ e.inv.left) '' (e.inv.left ⁻¹' Z)
  exact (congrArg (Set.image q.left) (Set.image_preimage_eq Z hi).symm).trans (Set.image_image _ _ _)

include ha hp in
lemma good (h : GIT.goodQuotient G.X p)
    (inj : ∀ U, Function.Injective (q.left.app U)) (af : IsAffineHom q.left)
    (sur : Surjective q.left) : GIT.goodQuotient G.X q := by
  refine ⟨⟨_,descend G e b p q ha hp h inj⟩,af,sur,?_,?_⟩
  · intro Z hz hs
    rw [image e b p q hp]
    exact b.hom.left.homeomorph.isClosedMap _ (h.2.2.2.1 _
      (hz.preimage e.inv.left.continuous) (stable G e ha hs))
  · intro Z W hz hs hw ht hd
    rw [image e b p q hp,image e b p q hp]
    exact Set.disjoint_image_of_injective b.hom.left.homeomorph.injective
      (h.2.2.2.2 _ _ (hz.preimage e.inv.left.continuous) (stable G e ha hs)
        (hw.preimage e.inv.left.continuous) (stable G e ha ht) (hd.preimage _))

include ha in
lemma orbit {T : SchemeOver k} (x : T ⟶ X) :
    (T ◁ e.hom).left '' GIT.orbit G.X x = GIT.orbit G.X (x ≫ e.hom) := by
  let a := lift (snd T G.X) (fst T G.X ≫ x)
  have h : lift (fst T G.X) (a ≫ leftMap G.X X) ≫ T ◁ e.hom =
      lift (fst T G.X) (lift (snd T G.X) (fst T G.X ≫ x ≫ e.hom) ≫ leftMap G.X X') := by
    rw [lift_whiskerLeft,Category.assoc,ha]
    unfold a
    rw [lift_whiskerLeft_assoc,Category.assoc]
  unfold GIT.orbit
  rw [← Set.range_comp]
  exact congrArg (fun m : T ⊗ G.X ⟶ T ⊗ X' => Set.range m.left) h

include ha hp in
lemma universal (h : GitProj.universal G p)
    (inj : ∀ U, Function.Injective (q.left.app U)) (af : IsAffineHom q.left)
    (sur : Surjective q.left) (ep : Epi q.left) : GitProj.universal G q := by
  refine ⟨good G e b p q ha hp h.1 inj af sur,?_,?_⟩
  · intro Z _ _ f hf
    have hi : GIT.invariantMap G.X (e.inv ≫ f) := by
      unfold GIT.invariantMap at *
      rw [← Category.assoc,backwards G e ha,Category.assoc,hf,whiskerLeft_snd_assoc]
    obtain ⟨g,hg,_⟩ := h.2.1 Z _ hi
    have he : q ≫ b.inv ≫ g = f := by rw [← hp]; simp [hg]
    refine ⟨_,he,fun t ht => ?_⟩
    apply Over.OverMorphism.ext
    exact (cancel_epi q.left).mp (congrArg Over.Hom.left (ht.trans he.symm))
  intro K _ _ _ y T
  let j := (T ◁ e.hom).left
  have : IsIso (T ◁ e.hom) := ⟨T ◁ e.inv, by rw [← whiskerLeft_comp,e.hom_inv_id,whiskerLeft_id],
    by rw [← whiskerLeft_comp,e.inv_hom_id,whiskerLeft_id]⟩
  have hj : Function.Bijective j := (T ◁ e.hom).left.homeomorph.bijective
  obtain ⟨O,⟨ho,x,hx,hxo⟩,hu⟩ := h.2.2 K (y ≫ b.inv)
  refine ⟨j ⁻¹' O,⟨ho.preimage j.continuous,x ≫ e.inv,?_,?_⟩,?_⟩
  · rw [← hp]; simp [reassoc_of% hx]
  · have he := orbit G e ha (x ≫ e.inv)
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,hxo] at he
    exact (Set.preimage_image_eq _ hj.1).symm.trans (congrArg (Set.preimage j) he)
  · rintro W ⟨hw,z,hz,rfl⟩
    have he : j '' GIT.orbit G.X z = O := by
      apply hu
      refine ⟨(T ◁ e.hom).left.homeomorph.isClosedMap _ hw,z ≫ e.hom,?_,(orbit G e ha z).symm⟩
      rw [← hz,← hp]; simp
    exact (Set.preimage_image_eq _ hj.1).symm.trans (congrArg (Set.preimage j) he)
end

lemma moved_action :
    letI := moved G e
    leftMap G.X X ≫ e.hom = G.X ◁ e.hom ≫ leftMap G.X X' := by
  change ((𝟙 G.X ⊗ₘ e.hom) ≫ leftMap G.X X' ≫ e.inv) ≫ e.hom = _
  simp
end GeoVolumeTwo.GIT04.Transport

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory LinearAlgebraicGroups MvPolynomial HomogeneousLocalization
open GitProj.Tests
attribute [local instance] MvPolynomial.gradedAlgebra invGrade
variable {k : Type u} [Field k] {D : TestAlgebra k}
abbrev varDeg (k : Type u) [Field k] (i : Axis.{u}) :
    X i ∈ A k 1 := isHomogeneous_X _ _
abbrev ratio (k : Type u) [Field k] (i j : Axis.{u}) :=
  Away.mk (A k) (varDeg k i) 1 (X j) (by simpa using varDeg k j)
local instance chartAlg (k : Type u) [Field k] (i : Axis.{u}) :
    Algebra k (Away (A k) (X i)) := GitProj.chartAlgebra (linearized k) (X i)

/-- Normalize a cone representative by setting the i-th coordinate equal to one. -/
def normMap (k : Type u) [Field k] (i : Axis.{u}) :
    Forms k →ₐ[k] Away (A k) (X i) := aeval (ratio k i)

lemma ratio_mul (k : Type u) [Field k] (i j : Axis.{u}) :
    (ratio k i j).val * algebraMap (Forms k) (Localization.Away (X i)) (X i) =
      algebraMap (Forms k) _ (X j) := by
  rw [ratio,Away.val_mk,Localization.mk_eq_mk']
  simp

open Axis
lemma normMap_mk (i : Axis.{u}) (m : ℕ) (p : Forms k) (hp : p ∈ A k (m • 1)) :
    normMap k i p = Away.mk (A k) (varDeg k i) m p hp := by
  apply val_injective
  let v := GitProj.inclusion (linearized k) (X i)
  let l := algebraMap (Forms k) (Localization.Away (X i : Forms k))
  rw [Away.val_mk,Localization.mk_eq_mk',IsLocalization.eq_mk'_iff_mul_eq]
  change v (normMap k i p) * l ((X i)^m) = l p
  rw [p.as_sum,map_sum,map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have e : d.degree = m := by
    change p.IsHomogeneous (m • 1) at hp
    rw [Finsupp.degree_eq_weight_one]
    simp only [smul_eq_mul,mul_one] at hp
    exact hp (mem_support_iff.mp hd)
  rw [← e,degree,mono,map_pow,pow_add,pow_add]
  simp only [map_mul,map_pow,normMap,aeval_X,AlgHom.commutes,C_eq_algebraMap]
  have hv (j) : v (ratio k i j) * l (X i) = l (X j) := ratio_mul k i j
  have hc (a : k) : algebraMap k (Localization.Away (X i : Forms k)) a =
      l (algebraMap k (Forms k) a) := rfl
  rw [hc,← hv minus,← hv mid,← hv plus,mul_pow,mul_pow,mul_pow]
  ring

lemma norm_self (k : Type u) [Field k] (i : Axis.{u}) : normMap k i (X i) = 1 := by
  rw [normMap,aeval_X]
  apply val_injective
  rw [ratio,Away.val_mk,Localization.mk_eq_mk',val_one,IsLocalization.mk'_eq_iff_eq_mul]
  simp


abbrev evalRing (x : Forms k →ₐ[k] D) {f : Forms k} (hx : IsUnit (x f)) :=
  (Localization.awayLift x.toRingHom f hx).comp
    (algebraMap (Away (A k) f) (Localization.Away f))

lemma eval_mk (x : Forms k →ₐ[k] D) {f : Forms k} {d : ℕ} (hf : f ∈ A k d)
    (hx : IsUnit (x f)) (m : ℕ) (g : Forms k) (hg : g ∈ A k (m • d)) :
    evalRing x hx (Away.mk _ hf m g hg) = x g * ((hx.unit⁻¹).val)^m := by
  change Localization.awayLift x.toRingHom f hx (Away.mk _ hf m g hg).val = _
  rw [Away.val_mk]
  exact Localization.awayLift_mk x.toRingHom f g _ hx.mul_val_inv m

lemma unit_top {R : Type u} [CommRing R] (x : R) (h : ⊤ ≤ PrimeSpectrum.basicOpen x) :
    IsUnit x := by
  by_contra hn
  obtain ⟨I,hm,hi⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hn)
  exact h (show (⟨I,hm.isPrime⟩ : PrimeSpectrum R) ∈ (⊤ : TopologicalSpace.Opens _) from trivial)
    (hi (Ideal.subset_span rfl))

lemma evRes (x : Forms k →ₐ[k] D) {f g : Forms k} {d e : ℕ} (hf : f ∈ A k d)
    (hg : g ∈ A k e) (hx : IsUnit (x f)) (hy : IsUnit (x g)) :
    (evalRing x (f := f*g) (by rw [map_mul]; exact hx.mul hy)).comp
      (awayMap (A k) hg (show f*g = f*g from rfl)) = evalRing x hx := by
  ext z
  obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf z
  rw [RingHom.comp_apply,awayMap_mk,eval_mk,eval_mk,map_mul,map_pow,mul_assoc,← mul_pow]
  congr 2
  apply hx.mul_left_cancel
  rw [hx.mul_val_inv,← mul_assoc]
  conv_lhs => lhs; rw [← map_mul]
  exact IsUnit.mul_val_inv _

lemma cone_mul (x : Forms k →ₐ[k] D) {f g : Forms k} {d e : ℕ} (hf : f ∈ A k d)
    (hg : g ∈ A k e) (hd : 0 < d) (hx : IsUnit (x f)) (hy : IsUnit (x g)) :
    GitProj.conePoint (A k) x hf hd hx =
    GitProj.conePoint (A k) x (SetLike.mul_mem_graded hf hg) (Nat.add_pos_left hd _)
      (by rw [map_mul]; exact hx.mul hy) := by
  change Spec.map (CommRingCat.ofHom (evalRing x hx)) ≫ _ = _
  rw [← evRes x hf hg hx hy, CommRingCat.ofHom_comp,Spec.map_comp,
    Category.assoc,Proj.SpecMap_awayMap_awayι]
  rfl

lemma cone_eq (x : Forms k →ₐ[k] D) {f g : Forms k} {d e : ℕ} (hf : f ∈ A k d)
    (hg : g ∈ A k e) (hd : 0 < d) (he : 0 < e) (hx : IsUnit (x f)) (hy : IsUnit (x g)) :
    GitProj.conePoint (A k) x hf hd hx = GitProj.conePoint (A k) x hg he hy := by
  rw [cone_mul x hf hg hd hx hy,cone_mul x hg hf he hy hx]
  generalize_proofs
  congr 1 <;> first | exact mul_comm _ _ | exact add_comm _ _

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory LinearAlgebraicGroups MvPolynomial HomogeneousLocalization
open GitProj.Tests
attribute [local instance] MvPolynomial.gradedAlgebra invGrade chartAlg
variable {k : Type u} [Field k] {D : TestAlgebra k}

abbrev coordinate (k : Type u) [Field k] (i : Axis.{u}) :=
  Proj.basicOpen (A k) (X i)
abbrev varChart (k : Type u) [Field k] (i : Axis.{u}) :=
  Proj.awayι (A k) (X i) (varDeg k i) one_pos

lemma coord_range (k : Type u) [Field k] (i : Axis.{u}) :
    Set.range (varChart k i) = (coordinate k i : Set (Proj (A k))) :=
  congrArg (fun u : (Proj (A k)).Opens => (u : Set (Proj (A k))))
    (Proj.opensRange_awayι _ _ (varDeg k i) one_pos)

set_option backward.isDefEq.respectTransparency false in
lemma liftCone (z : Points (domainScheme k) D) (i : Axis.{u})
    (h : ⊤ ≤ (z.left ≫ (U k).ι) ⁻¹ᵁ coordinate k i) :
    ∃ (x : Forms k →ₐ[k] D) (hx : IsUnit (x (X i))),
      z.left ≫ (U k).ι = GitProj.conePoint (A k) x (varDeg k i) one_pos hx := by
  let a := z.left ≫ (U k).ι
  have hr : Set.range a ⊆ Set.range (varChart k i) := by
    rw [coord_range]
    rintro _ ⟨t,rfl⟩
    exact h (Set.mem_univ t)
  have : IsOpenImmersion (varChart k i) := by
    have aux (f : Forms k) (d : ℕ) (hf : f ∈ A k d) (hd : 0 < d) :
        IsOpenImmersion (Proj.awayι (A k) f hf hd) := inferInstance
    exact aux _ _ (varDeg k i) one_pos
  let l := IsOpenImmersion.lift (varChart k i) a hr
  have hl : l ≫ varChart k i = a := IsOpenImmersion.lift_fac ..
  let R := CommAlgCat.of k (Away (A k) (X i))
  have hw : l ≫ (S R).hom = (S D).hom := by
    have ht : varChart k i ≫ Proj.toSpecZero (A k) ≫
        Spec.map (CommRingCat.ofHom (GitProj.scalar _ _ (linearized k))) = (S R).hom := by
      rw [varChart,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
      rfl
    rw [← ht,← Category.assoc,hl]
    exact (Category.assoc _ _ _).trans (Over.w z)
  obtain ⟨φ,hφ⟩ := full (Over.homMk l hw : S D ⟶ S R)
  let x := φ.comp (normMap k i)
  have hx : x (X i) = 1 := (congrArg φ (norm_self k i)).trans (map_one φ)
  have hu : IsUnit (x (X i)) := hx.symm ▸ isUnit_one
  have eq : evalRing x hu = φ.toRingHom := by
    apply RingHom.ext
    intro v
    obtain ⟨m,p,hp,rfl⟩ := Away.mk_surjective _ (varDeg k i) v
    have hv : hu.unit = 1 := Units.ext hx
    rw [eval_mk,hv]
    simp [x]
    exact congrArg φ (normMap_mk i m p hp)
  refine ⟨x,hu,?_⟩
  change a = Spec.map (CommRingCat.ofHom (evalRing x hu)) ≫ varChart k i
  rw [eq,← hl]
  exact congrArg (fun u : S D ⟶ S R => u.left ≫ varChart k i) hφ.symm

lemma cone_unit (x : Forms k →ₐ[k] D) (i : Axis.{u}) (hx : IsUnit (x (X i)))
    {d : ℕ} {f : Forms k} (hf : f ∈ A k d) (hd : 0 < d)
    (h : ⊤ ≤ GitProj.conePoint (A k) x (varDeg k i) one_pos hx ⁻¹ᵁ Proj.basicOpen (A k) f) :
    IsUnit (x f) := by
  unfold GitProj.conePoint at h
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ _ one_pos hf hd,
    SpecMap_preimage_basicOpen] at h
  have hu : IsUnit (evalRing x hx (Away.isLocalizationElem (varDeg k i) hf)) := unit_top _ h
  unfold Away.isLocalizationElem at hu
  rw [eval_mk,pow_one] at hu
  exact isUnit_of_mul_isUnit_left hu

def ratSection (k : Type u) [Field k] (i j : Axis.{u}) : Γ(Proj (A k),coordinate k i) :=
  Proj.awayToSection _ _ (ratio k i j)

lemma cone_top (x : Forms k →ₐ[k] D) (i : Axis.{u}) (hx : IsUnit (x (X i))) :
    ⊤ ≤ GitProj.conePoint (A k) x (varDeg k i) one_pos hx ⁻¹ᵁ coordinate k i := by
  intro z _
  change varChart k i _ ∈ coordinate k i
  exact (Set.ext_iff.mp (coord_range k i) _).mp ⟨_,rfl⟩

open GitProj.Sections in
lemma cone_ratio (x : Forms k →ₐ[k] D) (i j : Axis.{u}) (hx : IsUnit (x (X i))) :
    (Scheme.ΓSpecIso (.of D)).hom
      ((GitProj.conePoint (A k) x (varDeg k i) one_pos hx).appLE _ ⊤ (cone_top x i hx)
        (ratSection k i j)) = x (X j) * (hx.unit⁻¹).val := by
  have ht : ⊤ ≤ varChart k i ⁻¹ᵁ coordinate k i := by
    intro z _
    exact (Set.ext_iff.mp (coord_range k i) _).mp ⟨z,rfl⟩
  let r := CommRingCat.ofHom (evalRing x hx)
  have h : Proj.awayToSection (A k) (X i) ≫ value (Spec.map r ≫ varChart k i)
      (coordinate k i) (cone_top x i hx) = r := by
    erw [eval_spec r _ _ ht,← Category.assoc]
    unfold value
    erw [← Category.assoc, Quadratic.normalize (varDeg k i) one_pos ht,Iso.inv_hom_id,Category.id_comp]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (ratio k i j)).trans
    (by change evalRing x hx (ratio k i j) = _; rw [ratio,eval_mk,pow_one])

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory LinearAlgebraicGroups MvPolynomial CartesianMonoidalCategory
open GitProj.Tests WithConv GitClosed
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.gradedAlgebra invGrade
variable {k : Type u} [Field k] {D : TestAlgebra k}

def shifted (x : Forms k →ₐ[k] D) (g : Points (torus k).X D) : Forms k →ₐ[k] D :=
  (GIT.pair (H := H k) x (ofConv ((pointsIso k).inv.app D (g⁻¹)))).comp (planeCoaction k).coaction

lemma shifted_X (x : Forms k →ₐ[k] D) (g : Points (torus k).X D) (j : Axis.{u}) :
    shifted x g (X j) = x (X j) * ((affineUnits D g) ^ (w j).down).val := by
  let u : H k →ₐ[k] D := ofConv ((pointsIso k).inv.app D (g⁻¹))
  have hu : (pointsIso k).hom.app D (toConv u) = g⁻¹ :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((pointsIso k).inv_hom_id_app D)) _
  change GIT.pair (H := H k) x u (weightMap k (X j)) = _
  rw [weightMap,aeval_X]
  change x (X j) * u (MonoidAlgebra.of k _ (Multiplicative.ofAdd (-w j))) = _
  rw [pointsIso_apply,hu]
  change _ * ((affineUnits D (g⁻¹)) ^ (-(w j).down)).val = _
  rw [show affineUnits D (g⁻¹) = (affineUnits D g)⁻¹ from map_inv (affineUnits D) g,inv_zpow,zpow_neg,inv_inv]

lemma shifted_unit (x : Forms k →ₐ[k] D) (g : Points (torus k).X D) (i : Axis.{u})
    (h : IsUnit (x (X i))) : IsUnit (shifted x g (X i)) := by
  rw [shifted_X]
  exact h.mul (Units.isUnit _)

lemma shifted_ratio (x : Forms k →ₐ[k] D) (g : Points (torus k).X D) (i j : Axis.{u})
    (h : IsUnit (x (X i))) :
    shifted x g (X j) * ((shifted_unit x g i h).unit⁻¹).val =
      (affineUnits D g ^ ((w j).down - (w i).down)).val * (x (X j) * (h.unit⁻¹).val) := by
  have eq : (shifted_unit x g i h).unit = h.unit * (affineUnits D g ^ (w i).down) :=
    Units.ext (shifted_X x g i)
  rw [eq,shifted_X,zpow_sub,mul_inv_rev,Units.val_mul,Units.val_mul]
  ring

variable [ModObj (torus k).X (domainScheme k)]
    (ha : GitProj.induced _ _ (linearized k) (torus k) (pointsIso k))
include ha in
lemma actionCone (z : Points (domainScheme k) D) (g : Points (torus k).X D)
    (i : Axis.{u}) (x : Forms k →ₐ[k] D) (hx : IsUnit (x (X i)))
    (hz : z.left ≫ (U k).ι = GitProj.conePoint (A k) x (varDeg k i) one_pos hx)
    {d : ℕ} {f : B (planeCoaction k)} (hf : f ∈ invGr k d) (hd : 0 < d)
    (h : ⊤ ≤ (z.left ≫ (U k).ι) ⁻¹ᵁ Proj.basicOpen (A k) f.val) :
    (lift g z ≫ leftMap (torus k).X (domainScheme k)).left ≫ (U k).ι =
      GitProj.conePoint (A k) (shifted x g) (varDeg k i) one_pos (shifted_unit x g i hx) := by
  have hf' : f.val ∈ A k d := hf
  rw [hz] at h
  have hu := cone_unit x i hx hf' hd h
  let u : H k →ₐ[k] D := ofConv ((pointsIso k).inv.app D (g⁻¹))
  have eg : (pointsIso k).hom.app D (toConv u) = g⁻¹ :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom ((pointsIso k).inv_hom_id_app D)) _
  obtain ⟨z',hv,hz',he⟩ := ha D x u d hd f hf hu
  have e : z' = z := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (U k).ι).mp
    exact hz'.trans ((cone_eq x hf' (varDeg k i) hd one_pos hu hx).trans hz.symm)
  rw [e,eg,rightMap,comp_lift_assoc,lift_snd_assoc,lift_fst] at he
  change (lift ((g⁻¹)⁻¹) z ≫ _).left ≫ _ = _ at he
  rw [inv_inv] at he
  exact he.trans (cone_eq (shifted x g) hf' (varDeg k i) hd one_pos hv (shifted_unit x g i hx))

omit [ModObj (torus k).X (domainScheme k)] in
lemma gamma_unit (g : Points (torus k).X D) (n : ℤ) :
    (Scheme.ΓSpecIso (.of D)).hom ((gmEquiv (S D) g ^ n).val) =
      (affineUnits D g ^ n).val := by
  let φ := Units.map (Scheme.ΓSpecIso (.of D)).hom.hom.toMonoidHom
  change (φ (gmEquiv (S D) g ^ n)).val = _
  exact congrArg Units.val (map_zpow φ (gmEquiv (S D) g) n)

def actsOn {T : SchemeOver k} (g : T ⟶ (torus k).X) (a b : T.left ⟶ Proj (A k))
    (i : Axis.{u}) : Prop :=
  ∀ h : ⊤ ≤ a ⁻¹ᵁ coordinate k i, ∃ h' : ⊤ ≤ b ⁻¹ᵁ coordinate k i, ∀ j,
    b.appLE _ ⊤ h' (ratSection k i j) =
      (gmEquiv T g ^ ((w j).down - (w i).down)).val * a.appLE _ ⊤ h (ratSection k i j)

include ha in
lemma actsAffine (z : Points (domainScheme k) D) (g : Points (torus k).X D)
    (i : Axis.{u}) {d : ℕ} {f : B (planeCoaction k)} (hf : f ∈ invGr k d) (hd : 0 < d)
    (h : ⊤ ≤ (z.left ≫ (U k).ι) ⁻¹ᵁ Proj.basicOpen (A k) f.val) :
    actsOn g (z.left ≫ (U k).ι)
      ((lift g z ≫ leftMap (torus k).X (domainScheme k)).left ≫ (U k).ι) i := by
  intro hi
  obtain ⟨x,hx,hz⟩ := liftCone z i hi
  have hb := actionCone ha z g i x hx hz hf hd h
  refine ⟨by rw [hb]; exact cone_top _ _ _,fun j => ?_⟩
  have ax := Transport.sameRead _ _ hz hi (cone_top x i hx) (ratSection k i j)
  have ay := Transport.sameRead _ _ hb (by rw [hb]; exact cone_top _ _ _)
    (cone_top (shifted x g) i (shifted_unit x g i hx)) (ratSection k i j)
  unfold Transport.read at ax ay
  erw [ax,ay]
  apply (Scheme.ΓSpecIso (.of D)).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso (.of D)).hom _ = (Scheme.ΓSpecIso (.of D)).hom _
  erw [map_mul,gamma_unit,cone_ratio,cone_ratio]
  exact shifted_ratio x g i j hx

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04.Linearization
open AlgebraicGeometry CategoryTheory LinearAlgebraicGroups MvPolynomial CartesianMonoidalCategory
open GitProj.Tests GitClosed
attribute [local instance] MvPolynomial.gradedAlgebra invGrade
variable {k : Type u} [Field k] {T : SchemeOver k}

lemma unit_pre {R : SchemeOver k} (u : R ⟶ T) (g : T ⟶ (torus k).X) (n : ℤ) :
    u.left.appTop (gmEquiv T g ^ n).val = (gmEquiv R (u ≫ g) ^ n).val :=
  congrArg Units.val (map_zpow (Units.map u.left.appTop.hom.toMonoidHom) (gmEquiv T g) n)

lemma preSec {R X : Scheme.{u}} (u : R ⟶ T.left) (a : T.left ⟶ X)
    (V : X.Opens) (ha : ⊤ ≤ a ⁻¹ᵁ V) (s : Γ(X,V)) :
    u.appTop (a.appLE V ⊤ ha s) =
      (u ≫ a).appLE V ⊤ (fun x _ => ha (Set.mem_univ (u x))) s := by
  have eq : u.appTop = u.appLE ⊤ ⊤ (by simp) := u.app_eq_appLE
  erw [eq,← CommRingCat.comp_apply,Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to test the formula on affine schemes over the members of a cover. -/
lemma actsCover (g : T ⟶ (torus k).X) (a b : T.left ⟶ Proj (A k)) (i : Axis.{u})
    (W : T.left.OpenCover)
    (h : ∀ (j : W.I₀) (D : TestAlgebra k) (z : S D ⟶ dom T (W.f j)),
      let u := z ≫ leg T (W.f j)
      actsOn (u ≫ g) (u.left ≫ a) (u.left ≫ b) i) :
    actsOn g a b i := by
  let V := W.affineRefinement.openCover
  have localTest (j : V.I₀) :
      ∃ (R : SchemeOver k) (e : R ≅ dom T (V.f j)),
        let u := e.hom ≫ leg T (V.f j)
        actsOn (u ≫ g) (u.left ≫ a) (u.left ≫ b) i := by
    obtain ⟨D,⟨e⟩⟩ := essImage_algSpec (G := dom T (V.f j)) |>.mpr (by
      change IsAffine (V.X j)
      infer_instance)
    let c : dom T (V.f j) ⟶ dom T (W.f j.1) :=
      Over.homMk ((W.X j.1).affineCover.f j.2) (Category.assoc ..).symm
    refine ⟨S D.unop,e,?_⟩
    have t := h j.1 D.unop (e.hom ≫ c)
    dsimp only at t
    rw [Category.assoc e.hom c] at t
    exact t
  intro ha
  have hb : ⊤ ≤ b ⁻¹ᵁ coordinate k i := by
    intro x _
    obtain ⟨j,y,rfl⟩ := V.exists_eq x
    obtain ⟨R,e,he⟩ := localTest j
    obtain ⟨z,rfl⟩ := e.hom.left.homeomorph.surjective y
    let u := e.hom ≫ leg T (V.f j)
    obtain ⟨ht,_⟩ := he (fun t _ => ha (Set.mem_univ (u.left t)))
    exact ht (Set.mem_univ z)
  refine ⟨hb,fun l => ?_⟩
  apply V.ext_elem
  intro j
  obtain ⟨R,e,he⟩ := localTest j
  let u := e.hom ≫ leg T (V.f j)
  obtain ⟨ht,hh⟩ := he (fun t _ => ha (Set.mem_univ (u.left t)))
  have eq : u.left.appTop (b.appLE _ ⊤ hb (ratSection k i l)) =
      u.left.appTop ((gmEquiv T g ^ ((w l).down - (w i).down)).val *
        a.appLE _ ⊤ ha (ratSection k i l)) := by
    rw [map_mul,unit_pre,preSec (T := T),preSec (T := T)]
    exact hh l
  apply (asIso e.hom.left.appTop).commRingCatIsoToRingEquiv.injective
  exact eq

open private cover chart_fac incl_range from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitProj

set_option backward.isDefEq.respectTransparency false in
lemma actsAll [ModObj (torus k).X (domainScheme k)]
    (ha : GitProj.induced _ _ (linearized k) (torus k) (pointsIso k))
    (x : T ⟶ domainScheme k) (g : T ⟶ (torus k).X) (i : Axis.{u}) :
    actsOn g (x.left ≫ (U k).ι)
      ((lift g x ≫ leftMap (torus k).X (domainScheme k)).left ≫ (U k).ι) i := by
  let V := (cover (planeCoaction k) (A k)).openCover
  apply actsCover _ _ _ _ (V.pullback₁ x.left)
  intro j D z u
  have h : ⊤ ≤ ((u ≫ x).left ≫ (U k).ι) ⁻¹ᵁ Proj.basicOpen (A k) j.2.val.val := by
    change ⊤ ≤ ((z.left ≫ (V.pullback₁ x.left).f j) ≫ x.left ≫ (U k).ι) ⁻¹ᵁ _
    rw [Category.assoc, ← Scheme.Cover.pullbackHom_map_assoc]
    have he : Set.range (V.f j ≫ (U k).ι) =
        (Proj.basicOpen (A k) j.2.val.val : Set (Proj (A k))) := by
      exact (congrArg (fun f : V.X j ⟶ Proj (A k) => Set.range (⇑f))
        (chart_fac (planeCoaction k) (A k) j)).trans (incl_range _ _ j)
    intro y _
    exact (Set.ext_iff.mp he _).mp ⟨_,rfl⟩
  have ht := actsAffine ha (u ≫ x) (u ≫ g) i j.2.property j.1.property h
  have e : u ≫ lift g x ≫ leftMap (torus k).X (domainScheme k) =
      lift (u ≫ g) (u ≫ x) ≫ leftMap (torus k).X (domainScheme k) := by
    rw [comp_lift_assoc]
  rw [← e] at ht
  simpa only [Over.comp_left,Category.assoc] using ht

lemma ratio_change (k : Type u) [Field k] (i j : Axis.{u}) :
    (planeIso k).hom.appLE (coordinate k i) (Proj.basicOpen (planeGrading k) (X i))
      le_rfl (ratSection k i j) = coordRatio k i j := by
  have e := Proj.awayToSection_comp_appLE (changeGrade k)
    (gradedCover _ (forgetGrade k) (fun _ => rfl)) (varDeg k i)
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (ratio k i j)).trans ?_
  change Proj.awayToSection (planeGrading k) (X i)
    (HomogeneousLocalization.Away.map (changeGrade k) (X i) (ratio k i j)) = _
  rw [ratio,HomogeneousLocalization.Away.map_mk]
  rfl

lemma ratio_pull {Y : Scheme.{u}} (a : Y ⟶ Proj (planeGrading k)) (i j : Axis.{u})
    (h : ⊤ ≤ a ⁻¹ᵁ Proj.basicOpen (planeGrading k) (X i)) :
    a.appLE _ ⊤ h (coordRatio k i j) =
      (a ≫ (planeIso k).hom).appLE (coordinate k i) ⊤ h (ratSection k i j) := by
  erw [← ratio_change,← CommRingCat.comp_apply,Scheme.Hom.appLE_comp_appLE]

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
lemma movedWeights [ModObj (torus k).X (domainScheme k)]
    (ha : GitProj.induced _ _ (linearized k) (torus k) (pointsIso k)) :
    letI := Transport.moved (torus k) (domainIso k)
    weightAction (k := k) := by
  let := Transport.moved (torus k) (domainIso k)
  intro T g x i a b V h
  let y := lift g x ≫ leftMap (torus k).X (ssPlane k)
  have compat : y ≫ (domainIso k).hom =
      lift g (x ≫ (domainIso k).hom) ≫ leftMap (torus k).X (domainScheme k) := by
    unfold y
    rw [Category.assoc,Transport.moved_action (torus k) (domainIso k),lift_whiskerLeft_assoc]
  have ht := actsAll ha (x ≫ (domainIso k).hom) g i
  rw [← compat,Over.comp_left,Over.comp_left,Category.assoc,Category.assoc,domainIso_fac] at ht
  have eq : actsOn g (a ≫ (planeIso k).hom) (b ≫ (planeIso k).hom) i := by
    unfold a b
    rw [Category.assoc,Category.assoc]
    exact ht
  obtain ⟨hb,hr⟩ := eq h
  refine ⟨hb,fun j => ?_⟩
  exact (ratio_pull b i j hb).trans ((hr j).trans
    (congrArg (_ * ·) (ratio_pull a i j h).symm))

end GeoVolumeTwo.GIT04.Linearization

namespace GeoVolumeTwo.GIT04
open AlgebraicGeometry CategoryTheory Linearization
attribute [local instance] MvPolynomial.gradedAlgebra invGrade

theorem schemeGoodQuotient : schemeQuotient.{u} := by
  intro k _ _
  refine ⟨semistableOpen k,?_⟩
  obtain ⟨p,hp,m,ha,hu⟩ := rawQuotient k
  obtain ⟨V⟩ := Veronese.existence (invGr k) 2 (by decide)
  obtain ⟨e,he⟩ := Veronese.comparison (invGr k) 2 (by decide) V
  obtain ⟨b,q,hq,hf,af,su⟩ := compareGlobal hp V he
  let := Transport.moved (torus k) (domainIso k)
  exact ⟨this,q,movedWeights ha,hf,Transport.universal (torus k) (domainIso k) b p q
    (Transport.moved_action _ _) hq hu (sectionsInjective q) af su (quadraticEpi q)⟩

end GeoVolumeTwo.GIT04
