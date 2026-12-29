import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_PARAM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IntegralWeak
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Denominator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Denominator
noncomputable section
open CategoryTheory TopologicalSpace TopCat.Presheaf nonZeroDivisors
universe u
namespace FourVolumes.AN05.IntegralWeak
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} (A : ComplexSpace X) (x : X)

lemma stalkNoetherian : IsNoetherianRing (LocalAnalyticRing A x) := by
  obtain ⟨n,e,h⟩ := A.cover x
  let y : e.domain := ⟨x,h⟩
  let _ := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  exact isNoetherianRing_of_surjective (Rn n) (LocalAnalyticRing A x) ((e.proj y).comp (translateGerm 0 (e.coord y))) ((e.onto y).comp (SpaceCharts.translate_onto 0 (e.coord y)) :
    Function.Surjective ((e.proj y).comp (translateGerm 0 (e.coord y)) : Rn n →+* LocalAnalyticRing A x))

section Algebra
variable {R W : Type*} [CommRing R] [Ring W] [IsNoetherianRing R]

/-- The same denominator clears all powers, even in the presence of zero divisors. -/
lemma embed (i : R →+* W) (hi : Function.Injective i) (d : R⁰)
    (hd : IsLeftRegular (i d)) (clear : ∀ w : W, ∃ a, i a = i d * w) :
    ∃ j : W →+* FractionRing R, Function.Injective j ∧
      j.comp i = algebraMap R (FractionRing R) ∧
      ∀ z ∈ Set.range j, IsIntegral R z := by
  choose a ha using clear
  let K := FractionRing R
  let m := algebraMap R K
  let f (w : W) := IsLocalization.mk' K (a w) d
  have spec (w) : m d * f w = m (a w) := IsLocalization.mk'_spec' K _ _
  have reg : IsLeftRegular (m d) := (IsLocalization.map_units K d).isRegular.left
  have ext (r) : f (i r) = m r := by
    apply reg
    dsimp only
    rw [spec, ← map_mul, show a (i r) = d.val * r from hi (by rw [ha,map_mul])]
  let j : W →+* K := {
    toFun := f
    map_one' := by simpa using ext 1
    map_zero' := by simpa using ext 0
    map_add' := by
      intro b c
      apply reg
      dsimp only
      rw [mul_add, spec, spec, spec, ← map_add]
      exact congrArg m (hi (by rw [ha,map_add,ha,ha,mul_add]))
    map_mul' := by
      intro b c
      apply reg
      dsimp only
      rw [spec, ← mul_assoc, spec]
      apply reg
      dsimp only
      rw [mul_left_comm (m d) (m (a b)), spec, ← map_mul, ← map_mul]
      apply congrArg m
      apply hi
      rw [map_mul, map_mul, ha, ha, ha, ← mul_assoc (i d.val * b),
        show i d.val * b * i d.val = i d.val * (i d.val * b) by
          rw [← ha, ← map_mul, mul_comm, map_mul]]
      simp only [mul_assoc] }
  refine ⟨j, ?_, RingHom.ext ext, ?_⟩
  · intro b c e
    apply hd
    dsimp only
    rw [← ha, ← ha]
    apply congrArg i
    apply IsFractionRing.injective R K
    change m (a b) = m (a c)
    rw [← spec, ← spec, show f b = f c from e]
  · rintro _ ⟨w,rfl⟩
    have h : IsAlmostIntegral R (j w) := by
      refine ⟨d.val,d.property,fun n => ⟨a (w ^ n),?_⟩⟩
      rw [Algebra.smul_def, ← map_pow]
      exact (spec _).symm
    exact h.isIntegral_of_nonZeroDivisors_le_comap
      (fun r hr => (IsLocalization.map_units K (⟨r,hr⟩ : R⁰)).mem_nonZeroDivisors)
end Algebra

section Components
variable {R : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private lemma orthogonal {a b t : R} (hab : a*b = 0) (ht : (a+b)*t = 0) :
    a*t = 0 := by
  apply IsReduced.eq_zero
  refine ⟨2, ?_⟩
  rw [sq, show a*t * (a*t) = (a*t) * ((a+b)*t) by
    rw [add_mul, mul_add, mul_mul_mul_comm a t b t, hab, zero_mul, add_zero], ht, mul_zero]

private def supportIdeal (b : R) : Ideal R where
  carrier := {x | ∀ t, b*t = 0 → x*t = 0}
  zero_mem' := fun _ _ => zero_mul _
  add_mem' := by
    intro x y hx hy t ht
    rw [add_mul,hx t ht,hy t ht,zero_add]
  smul_mem' := by
    intro r x hx t ht
    rw [smul_eq_mul,mul_assoc,hx t ht,mul_zero]

private lemma complement (a : R) :
    ∃ b : R, a*b = 0 ∧ a+b ∈ R⁰ := by
  let S : Set (Ideal R) := {I | ∃ b, a*b = 0 ∧ I = supportIdeal b}
  obtain ⟨I,⟨b,hab,rfl⟩,maximal⟩ := (wellFounded_gt : WellFounded ((· > ·) :
    Ideal R → Ideal R → Prop)).has_min S ⟨_,0,mul_zero _,rfl⟩
  have inj (c : R) (hc : (a+b)*c = 0) : c = 0 := by
    have ac := orthogonal hab hc
    have bc := orthogonal (mul_comm a b ▸ hab : b*a = 0) (by rwa [add_comm] : (b+a)*c = 0)
    have le : supportIdeal b ≤ supportIdeal (b+c) :=
      fun _ h t ht => h t (orthogonal bc ht)
    have eq := le.eq_or_lt.resolve_right (maximal (supportIdeal (b+c))
      ⟨b+c,by rw [mul_add,hab,ac,zero_add],rfl⟩)
    have h : c ∈ supportIdeal b := by
      rw [eq]
      intro t ht
      exact orthogonal (by rwa [mul_comm] : c*b = 0) (by rwa [add_comm])
    exact IsReduced.eq_zero _ ⟨2,by rw [sq,h c bc]⟩
  exact ⟨b,hab,mem_nonZeroDivisors_iff.mpr ⟨inj,fun c h => inj c ((mul_comm _ _).trans h)⟩⟩

/-- A component projector in the total quotient ring descends if the ring
is integrally closed there. Locality then forces triviality. -/
lemma domainOfClosed [IsLocalRing R] (cl : IsIntegrallyClosed R) : _root_.IsDomain R := by
  suffices NoZeroDivisors R from NoZeroDivisors.to_isDomain R
  constructor
  intro a c ac
  obtain ⟨b,ab,h⟩ := complement a
  let K := FractionRing R
  let m := algebraMap R K
  let d : R⁰ := ⟨a+b,h⟩
  let p := IsLocalization.mk' K a d
  have hp : p * m (a+b) = m a := IsLocalization.mk'_spec K a d
  have cancel {s t : K} (e : s * m (a+b) = t * m (a+b)) : s = t :=
    (IsLocalization.map_units K d).isRegular.right e
  have pa : p * m a = m a := by
    apply cancel
    rw [mul_right_comm,hp,← map_mul,← map_mul,mul_add,ab,add_zero]
  have pp : p^2 = p := by
    apply cancel
    rw [sq,mul_assoc,hp,pa]
  have int : IsIntegral R p := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
    · rw [Polynomial.degree_X]
      exact_mod_cast (show (1 : ℕ) < 2 by decide)
    · simp [pp]
  obtain ⟨e,he⟩ := (isIntegrallyClosedIn_iff.mp cl).2 int
  change m e = p at he
  have ea : e*a = a := IsFractionRing.injective R K (show m (e*a) = m a by rw [map_mul,he,pa])
  have ec : e*c = 0 := by
    apply IsFractionRing.injective R K
    apply cancel
    change m (e*c) * _ = m 0 * _
    rw [map_mul,he,mul_right_comm,hp,← map_mul,ac,map_zero,zero_mul]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with u|u
  · exact Or.inr (u.isRegular.left (ec.trans (mul_zero e).symm))
  · exact Or.inl (u.isRegular.left (show (1-e)*a = (1-e)*0 by
      rw [sub_mul,one_mul,ea,sub_self,mul_zero]))

lemma normalCriterion [IsLocalRing R] {W : Type*} [Ring W] (i : R →+* W)
    (j : W →+* FractionRing R) (hj : Function.Injective j)
    (comp : j.comp i = algebraMap R (FractionRing R))
    (range : ∀ z, z ∈ Set.range j ↔ IsIntegral R z) :
    Function.Surjective i ↔ _root_.IsDomain R ∧ IsIntegrallyClosed R := by
  constructor
  · intro surj
    have cl : IsIntegrallyClosed R := by
      refine isIntegrallyClosedIn_iff.mpr ⟨IsFractionRing.injective R _, fun {z} hz => ?_⟩
      obtain ⟨w,rfl⟩ := (range z).mpr hz
      obtain ⟨a,rfl⟩ := surj w
      exact ⟨a, DFunLike.congr_fun comp.symm a⟩
    exact ⟨domainOfClosed cl,cl⟩
  · intro h w
    obtain ⟨a,ha⟩ := (isIntegrallyClosedIn_iff.mp h.2).2 ((range (j w)).mp ⟨w,rfl⟩)
    exact ⟨a,hj ((DFunLike.congr_fun comp a).trans ha)⟩
end Components

open Filter Topology Opposite
lemma boundedSection (U : Opens X) (s : Scalars A.ring U) :
    WeakBound A U (A.ring.obj.map (homOfLE (show regPart A U ≤ U from inf_le_left)).op s) := by
  intro z hz _
  obtain ⟨n,e,h⟩ := A.cover z
  let a : e.domain := ⟨z,h⟩
  obtain ⟨V,f,hf,W,l,i,hw,H⟩ := SpaceCharts.sectionExtension e a U hz s
  have hc := ((powerDifferentiable hf).continuousOn.continuousAt
    (V.isOpen.mem_nhds (H ⟨z,hw⟩).choose)).comp
      (e.embedding.continuous.continuousAt (x := a))
  let M := ‖f (e.coord a)‖ + 1
  have ev : ∀ᶠ y in 𝓝 a, ‖f (e.coord y)‖ < M :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨T,ht,ot,at'⟩ := mem_nhds_iff.mp ev
  let B : Opens X := ⟨Subtype.val '' T, e.domain.isOpen.isOpenMap_subtype_val _ ot⟩
  refine ⟨W ⊓ B,M,⟨hw,a,at',rfl⟩,fun y hy hr => ?_⟩
  obtain ⟨b,hb,rfl⟩ := hy.2
  obtain ⟨hv,he⟩ := H ⟨b.val,hy.1⟩
  let c := f (e.coord b)
  refine ⟨c,?_,le_of_lt (ht hb)⟩
  rw [residue_res]
  change sectionResidue A U b.val _ s = sectionResidue A ⊤ b.val trivial (A.scalar ⊤ c)
  rw [← residue_res A (homOfLE (show e.domain ≤ ⊤ from le_top)) b.val b.property, A.natural]
  obtain ⟨v,_,vp,vc,vz,_⟩ := (SpaceCharts.chartAlgebra e b).2
  let r := IsLocalRing.residue (LocalAnalyticRing A b.val)
  change r (germ A.ring.obj U b.val _ s) =
    r (germ A.ring.obj e.domain b.val b.property (A.scalar e.domain c))
  rw [sub_eq_zero.symm, ← map_sub]
  apply of_not_not
  intro hn
  apply (vz _).mp _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  erw [map_sub,vc,sub_eq_zero,he]
  exact vp _

def restrictSections (U : Opens X) : Scalars A.ring U →+* weakSections A U :=
  (A.ring.obj.map (homOfLE (show regPart A U ≤ U from inf_le_left)).op).hom.codRestrict
    (weakSections A U) (boundedSection A U)

def restrictPresheaf : A.ring.obj ⟶ (weakSheaf A).obj where
  app U := RingCat.ofHom (restrictSections A U.unop)
  naturality := by
    intro U V f
    apply RingCat.hom_ext
    apply RingHom.ext
    intro s
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (A.ring.obj.map_comp f
      (homOfLE (show regPart A V.unop ≤ V.unop from inf_le_left)).op) s).symm.trans
        (ConcreteCategory.congr_hom (A.ring.obj.map_comp
          (homOfLE (show regPart A U.unop ≤ U.unop from inf_le_left)).op
          (regIncl A f.unop).op) s)

def restrictStalk : LocalAnalyticRing A x →+* weakStalk A x :=
  ((stalkFunctor RingCat x).map (restrictPresheaf A)).hom

lemma restrictGerm : IsWeakRestriction A x (restrictStalk A x) :=
  fun U hx s => ⟨restrictSections A U s,rfl,
    stalkFunctor_map_germ_apply U x hx (restrictPresheaf A) s⟩

lemma germRestriction (U : Opens X) (hx : x ∈ U) (s : Scalars A.ring U) :
    restrictStalk A x (germ A.ring.obj U x hx s) =
      germ (weakSheaf A).obj U x hx (restrictSections A U s) :=
  stalkFunctor_map_germ_apply U x hx (restrictPresheaf A) s

lemma zeroWeakGerm (U : Opens X) (hx : x ∈ U) (s : weakSections A U) :
    germ (weakSheaf A).obj U x hx s = 0 ↔
    ∃ (W : Opens X) (_ : x ∈ W) (i : W ≤ U), ∀ y : X, ∀ hy : y ∈ regPart A W,
      germ A.ring.obj (regPart A U) y ((regIncl A (homOfLE i)).le hy) s.val = 0 := by
  let F := (weakSheaf A).obj
  have z : germ F U x hx (0 : weakSections A U) = 0 :=
    map_zero (germ F U x hx).hom
  constructor
  · intro he
    obtain ⟨W,hw,i,j,h⟩ := germ_eq F x hx hx s 0 (he.trans z.symm)
    rw [show F.map j.op 0 = 0 from map_zero (F.map j.op).hom] at h
    refine ⟨W,hw,i.le,fun y hy => ?_⟩
    have eq : A.ring.obj.map (regIncl A i).op s.val = 0 :=
      congrArg (fun t : weakSections A W => t.val) h
    exact (germ_res_apply A.ring.obj (regIncl A i) y hy s.val).symm.trans
      (eq.symm ▸ (map_zero (germ A.ring.obj (regPart A W) y hy).hom))
  · rintro ⟨W,hw,i,h⟩
    refine Eq.trans (germ_ext F W hw (homOfLE i) (homOfLE i) (sV := 0) ?_) z
    erw [show F.map (homOfLE i).op 0 = 0 from map_zero (F.map _).hom]
    apply Subtype.ext
    change A.ring.obj.map (regIncl A (homOfLE i)).op s.val = 0
    apply TopCat.Presheaf.section_ext A.ring
    intro y hy
    exact (germ_res_apply A.ring.obj (regIncl A (homOfLE i)) y hy s.val).trans
      ((h y hy).trans (map_zero (germ A.ring.obj (regPart A W) y hy).hom).symm)

lemma regularRestriction (U : Opens X) (hx : x ∈ U) (h : Scalars A.ring U)
    (H : ∀ y : X, ∀ hy : y ∈ U, IsRegular (germ A.ring.obj U y hy h)) :
    IsLeftRegular (restrictStalk A x (germ A.ring.obj U x hx h)) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro w
  obtain ⟨V,i,hv,s,rfl⟩ := exists_le_germ_eq (weakSheaf A).obj w hx
  let t := A.ring.obj.map (homOfLE i).op h
  have gh : germ A.ring.obj U x hx h = germ A.ring.obj V x hv t :=
    (germ_res_apply A.ring.obj (homOfLE i) x hv h).symm
  change weakSections A V at s
  let g := restrictSections A V t
  have mul : germ (weakSheaf A).obj V x hv (g * s) =
      germ (weakSheaf A).obj V x hv g * germ (weakSheaf A).obj V x hv s :=
    map_mul (germ (weakSheaf A).obj V x hv).hom _ _
  erw [gh,germRestriction,← mul]
  intro he
  obtain ⟨W,hw,j,hj⟩ := (zeroWeakGerm A x V hv _).mp he
  refine (zeroWeakGerm A x V hv _).mpr ⟨W,hw,j,fun y hy => ?_⟩
  have hr := (regIncl A (homOfLE j)).le hy
  let p := (germ A.ring.obj (regPart A V) y hr).hom
  have pg : p g.val = germ A.ring.obj U y (i hr.1) h :=
    (germ_res_apply A.ring.obj (homOfLE (show regPart A V ≤ V from inf_le_left)) y hr t).trans
      (germ_res_apply A.ring.obj (homOfLE i) y hr.1 h)
  have e : p (g.val * s.val) = 0 := hj y hy
  rw [map_mul,pg] at e
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp (H y (i hr.1)).left _ e

lemma clearStalk (den : Expected.denominator.{u}) (red : SpaceReduced A) :
    ∃ d : (LocalAnalyticRing A x)⁰, IsLeftRegular (restrictStalk A x d) ∧ ∀ w : weakStalk A x,
      ∃ a, restrictStalk A x a = restrictStalk A x d * w := by
  obtain ⟨U,hx,h,H⟩ := den A red x
  obtain ⟨hd,Hd⟩ := H x hx
  refine ⟨⟨_,hd.mem_nonZeroDivisors⟩,regularRestriction A x U hx h (fun y hy => (H y hy).1),fun w => ?_⟩
  obtain ⟨V,hv,f,rfl⟩ := exists_germ_eq (weakSheaf A).obj w
  obtain ⟨W,hw,i,j,g,eq⟩ := Hd V hv f
  refine ⟨germ A.ring.obj W x hw g, ?_⟩
  let t := A.ring.obj.map (homOfLE i).op h
  have e : restrictSections A W g =
      restrictSections A W t * weakRestriction A (homOfLE j) f := by
    apply Subtype.ext
    have et : (restrictSections A W t).val =
        A.ring.obj.map (homOfLE (show regPart A W ≤ U from inf_le_left.trans i)).op h :=
      (ConcreteCategory.congr_hom (A.ring.obj.map_comp (homOfLE i).op
        (homOfLE (show regPart A W ≤ W from inf_le_left)).op) h).symm
    exact eq.trans (congrArg (· * (weakRestriction A (homOfLE j) f).val) et.symm)
  have gh : germ A.ring.obj U x hx h = germ A.ring.obj W x hw t :=
    (germ_res_apply A.ring.obj (homOfLE i) x hw h).symm
  have gf : germ (weakSheaf A).obj V x hv f =
      germ (weakSheaf A).obj W x hw (weakRestriction A (homOfLE j) f) :=
    (germ_res_apply (weakSheaf A).obj (homOfLE j) x hw f).symm
  dsimp only
  erw [gh,gf,germRestriction,germRestriction,e]
  exact map_mul (germ (weakSheaf A).obj W x hw).hom _ _

/-- Remaining analytic divisibility problem, with equality in the weak stalk.
No choice of embedding into the total quotient ring is involved here. -/
def ExtendsIntegralQuotients : Prop :=
  ∀ (a : LocalAnalyticRing A x) (b : (LocalAnalyticRing A x)⁰),
    IsIntegral (LocalAnalyticRing A x) (IsLocalization.mk' (meromorphicStalk A x) a b) →
    ∃ f : weakStalk A x, restrictStalk A x b * f = restrictStalk A x a

lemma integralImage (den : Expected.denominator.{u}) (red : SpaceReduced A)
    (faithful : Function.Injective (restrictStalk A x)) :
    ∃ j : weakStalk A x →+* meromorphicStalk A x, Function.Injective j ∧
      j.comp (restrictStalk A x) = algebraMap (LocalAnalyticRing A x) (meromorphicStalk A x) ∧
      ∀ z ∈ Set.range j, IsIntegral (LocalAnalyticRing A x) z := by
  let _ := stalkNoetherian A x
  obtain ⟨d,hd,clear⟩ := clearStalk A x den red
  exact embed _ faithful d hd clear

lemma assemble (den : Expected.denominator.{u})
    (faithful : ∀ {Y : TopCat.{u}} (B : ComplexSpace Y), SpaceReduced B → ∀ y,
      Function.Injective (restrictStalk B y))
    (extension : ∀ {Y : TopCat.{u}} (B : ComplexSpace Y), SpaceReduced B → ∀ y,
      ExtendsIntegralQuotients B y) : Expected.integralWeak.{u} := by
  intro Y B red y
  let _ := stalkNoetherian B y
  let _ : IsReduced (LocalAnalyticRing B y) := red y
  let R := LocalAnalyticRing B y
  let K := meromorphicStalk B y
  obtain ⟨j,hj,comp,inc⟩ := integralImage B y den red (faithful B red y)
  have ran (z : K) : z ∈ Set.range j ↔ IsIntegral R z := by
    refine ⟨inc z,fun hz => ?_⟩
    obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq R⁰ z
    obtain ⟨f,hf⟩ := extension B red y a b hz
    refine ⟨f,(IsLocalization.map_units K b).isRegular.left ?_⟩
    dsimp only
    have he (r : R) : j (restrictStalk B y r) = algebraMap R K r :=
      DFunLike.congr_fun comp r
    erw [IsLocalization.mk'_spec', ← he, ← map_mul, hf, he]
  exact ⟨_,j,restrictGerm B y,faithful B red y,hj,comp,ran,normalCriterion _ j hj comp ran⟩

end FourVolumes.AN05.IntegralWeak
namespace FourVolumes.AN05.IntegralWeak
open Filter Topology
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} (A : ComplexSpace X)

lemma chartDetect
    (red : SpaceReduced A) {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n)
    (a : e.domain) (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
    (hv : e.coord a ∈ V) (van : ∀ᶠ b in 𝓝 a, f (e.coord b) = 0) :
    e.proj a (ambientGerm f V.isOpen hf (e.coord a) hv) = 0 := by
  let z := e.coord a
  let G := fun i => translateGerm z 0
    (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) z (e.inside a))
  let g := fun i (w : Cn n) => e.eqn i (w - 0 + z)
  let I := Ideal.span (Set.range G)
  have near : ∀ᶠ w in 𝓝 z, w ∈ Set.range e.coord → f w = 0 := by
    apply eventually_nhdsWithin_iff.mp
    change ∀ᶠ w in 𝓝[Set.range e.coord] (e.coord a), f w = 0
    rw [← e.embedding.isInducing.map_nhds_eq]
    exact van
  have tend : Tendsto (fun w : Cn n => w - 0 + z) (𝓝 0) (𝓝 z) := by
    have hc : ContinuousAt (fun w : Cn n => w - 0 + z) 0 := by fun_prop
    simpa only [ContinuousAt, sub_zero, zero_add] using hc
  let t := ambientGerm f V.isOpen hf z hv
  have mem : translateGerm z 0 t ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    obtain ⟨le,pr⟩ := hP
    obtain ⟨d,b,⟨data⟩⟩ := finiteProjectionAlgebra P
    obtain ⟨S,_,hS,_⟩ := Sheets.finiteLocalParametrization data
    obtain ⟨_,Z,_,_,rep⟩ := S.property
    have inc : ∀ᶠ w in 𝓝 (0 : Cn n), ∀ i, w ∈ Z → g i w = 0 := by
      refine eventually_all.mpr fun i => ?_
      have hi : G i ∈ germVanishingIdeal S := hS.symm ▸ le (Ideal.subset_span (Set.mem_range_self i))
      change Germ.LiftRel (fun p c => p → c = 0) S.val (G i).val at hi
      rw [← rep] at hi
      exact hi
    rw [← hS]
    change Germ.LiftRel (fun p c => p → c = 0) S.val
      ((fun w => f (w - 0 + z)) : Germ (𝓝 (0 : Cn n)) ℂ)
    rw [← rep]
    exact (inc.and (tend.eventually (near.and (e.ambient.isOpen.eventually_mem (e.inside a))))).mono
      fun w h hw => h.2.1 (by rw [e.image]; exact ⟨h.2.2,fun i => h.1 i hw⟩)
  obtain ⟨m,hm⟩ := mem
  obtain ⟨E,hE⟩ := (SpaceCharts.chartAlgebra e a).1
  let _ := red a.val
  apply IsReduced.eq_zero
  refine ⟨m,?_⟩
  have h := hE ((translateGerm z 0 t)^m)
  have eq : Ideal.Quotient.mk I ((translateGerm z 0 t)^m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  change E (Ideal.Quotient.mk I _) = e.proj a (translateGerm 0 z ((translateGerm z 0 t)^m)) at h
  rw [eq,map_zero,map_pow,SpaceCharts.translate_cancel,map_pow] at h
  exact h.symm

lemma faithfulRestriction
    (red : SpaceReduced A) (dense : interior {x | ¬RegularPoint A x} = ∅) (x : X) :
    Function.Injective (restrictStalk A x) := by
  apply stalkFunctor_map_injective_of_app_injective (f := restrictPresheaf A)
  intro U
  change Function.Injective (restrictSections A U)
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have eq : A.ring.obj.map (homOfLE (show regPart A U ≤ U from inf_le_left)).op s = 0 :=
    congrArg (fun t : weakSections A U => t.val) hs
  apply TopCat.Presheaf.section_ext A.ring
  intro z hz
  obtain ⟨n,e,h⟩ := A.cover z
  let a : e.domain := ⟨z,h⟩
  obtain ⟨V,f,hf,W,l,i,hw,H⟩ := SpaceCharts.sectionExtension e a U hz s
  obtain ⟨hv,he⟩ := H ⟨z,hw⟩
  refine he.trans (Eq.trans (chartDetect A red e a V f hf hv ?_)
    (map_zero (germ A.ring.obj U z hz).hom).symm)
  have ev : ∀ᶠ b in 𝓝 a, b.val ∈ W :=
    (continuous_subtype_val.continuousAt (x := a)).eventually (W.isOpen.eventually_mem hw)
  filter_upwards [ev] with b hb
  by_contra hn
  have hc := ((powerDifferentiable hf).continuousOn.continuousAt
    (V.isOpen.mem_nhds (H ⟨b.val,hb⟩).choose)).comp
      (e.embedding.continuous.continuousAt (x := b))
  have near : ∀ᶠ c in 𝓝 b, c.val ∈ W ∧ f (e.coord c) ≠ 0 :=
    ((continuous_subtype_val.continuousAt (x := b)).eventually
      (W.isOpen.eventually_mem hb)).and (hc.eventually_ne hn)
  obtain ⟨T,ht,ot,bt⟩ := mem_nhds_iff.mp near
  suffices b.val ∈ interior {x | ¬RegularPoint A x} by rw [dense] at this; exact this
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((e.domain.isOpen.isOpenMap_subtype_val T ot).mem_nhds ⟨b,bt,rfl⟩) ?_)
  rintro _ ⟨c,hc',rfl⟩ hr
  obtain ⟨hw',hn'⟩ := ht hc'
  obtain ⟨hv',he'⟩ := H ⟨c.val,hw'⟩
  have hy : c.val ∈ regPart A U := ⟨i hw',hr⟩
  have h0 := germ_res_apply A.ring.obj (homOfLE (show regPart A U ≤ U from inf_le_left))
    c.val hy s
  rw [eq,show germ A.ring.obj (regPart A U) c.val hy 0 = 0 from
    map_zero (germ A.ring.obj _ _ _).hom] at h0
  obtain ⟨v,_,vp,_⟩ := (SpaceCharts.chartAlgebra e c).2
  apply hn'
  exact (vp (ambientGerm f _ hf _ hv')).symm.trans
    ((congrArg v (h0.trans he').symm).trans (map_zero v))

end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05.IntegralWeak
open Finset

/-- A relation in the original local ring, ready to spread to sections. -/
lemma clearIntegral {R : Type*} [CommRing R] (a : R) (b : R⁰)
    (h : IsIntegral R (IsLocalization.mk' (FractionRing R) a b)) :
    ∃ (n : ℕ) (c : ℕ → R),
      (∑ i ∈ range n, c i * a^i * (b.val)^(n-i)) + a^n = 0 := by
  let K := FractionRing R
  let z := IsLocalization.mk' K a b
  let m := algebraMap R K
  have e : z * m b = m a := IsLocalization.mk'_spec K a b
  obtain ⟨p,hp,he⟩ := h
  change Polynomial.aeval z p = 0 at he
  rw [Polynomial.aeval_eq_sum_range, sum_range_succ,
    Polynomial.coeff_natDegree, hp, one_smul] at he
  refine ⟨p.natDegree,p.coeff,?_⟩
  apply IsFractionRing.injective R K
  change m _ = m 0
  rw [map_zero,map_add,map_sum,map_pow,← e,mul_pow]
  refine Eq.trans ?_ ((congrArg (· * (m b)^p.natDegree) he).trans (zero_mul _))
  rw [add_mul,sum_mul]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  rw [map_mul,map_mul,map_pow,map_pow,← e,mul_pow, Algebra.smul_def]
  change m _ * (z ^ i * m b ^ i) * m b ^ (p.natDegree-i) = m _ * z^i * m b ^ p.natDegree
  rw [mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le,mul_assoc]

lemma boundQuotient {n : ℕ} {c : ℕ → ℂ} {a b : ℂ} (hb : b ≠ 0)
    (eq : (∑ i ∈ range n, c i * a^i * b^(n-i)) + a^n = 0) :
    ‖a/b‖ ≤ max 1 (∑ i ∈ range n, ‖c i‖) := by
  let z := a/b
  have root : (∑ i ∈ range n, c i * z^i) + z^n = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero n hb)
    rw [add_mul,sum_mul,zero_mul,← mul_pow,show z*b=a from div_mul_cancel₀ _ hb]
    refine Eq.trans ?_ eq
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    have e : a ^ i = z ^ i * b ^ i := by
      rw [← mul_pow,show z*b=a from div_mul_cancel₀ _ hb]
    rw [e,mul_assoc,mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · exact hz.trans (le_max_left _ _)
  have bound : ‖z‖^n * ‖z‖ ≤ ‖z‖^n * ∑ i ∈ range n, ‖c i‖ := by
    have hn : ‖z‖^n = ‖∑ i ∈ range n, c i * z^i‖ := by
      rw [← norm_pow,eq_neg_of_add_eq_zero_right root,norm_neg]
    calc
      _ = ‖∑ i ∈ range n, c i * z^i‖ * ‖z‖ := by rw [hn]
      _ ≤ (∑ i ∈ range n, ‖c i * z^i‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [sum_mul,mul_sum]
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul,norm_pow,mul_assoc,← pow_succ,mul_comm _ ‖c i‖]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz.le (mem_range.mp hi)) (norm_nonneg _)
  exact (le_of_mul_le_mul_left bound (pow_pos (zero_lt_one.trans hz) n)).trans (le_max_right _ _)

end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05.IntegralWeak
open Filter Topology Set
open private BoundedExtension.dense BoundedExtension.openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION

/-- Uniformly bounded divisibility on a regular coordinate domain. -/
lemma divideOnChart {d : ℕ} {U : Set (Cn d)} {a b : Cn d → ℂ}
    (ho : IsOpen U) (ha : HolomorphicOn a U) (hb : HolomorphicOn b U)
    (proper : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, b y ≠ 0)
    (M : ℝ) (bound : ∀ y ∈ U, b y ≠ 0 → ‖a y / b y‖ ≤ M) :
    ∃ f : Cn d → ℂ, HolomorphicOn f U ∧ ∀ y ∈ U, b y * f y = a y ∧ ‖f y‖ ≤ M := by
  let Z := {y | y ∈ U ∧ b y = 0}
  have hZ : IsAnalyticSubset U Z := by
    refine ⟨ho,fun _ h => h.1,fun y hy =>
      ⟨U,ho,hy,Subset.rfl,1,fun _ => b,fun _ => hb,fun z hz => ?_⟩⟩
    exact ⟨fun h _ => h.2,fun h => ⟨hz,h 0⟩⟩
  have hc : ∀ x ∈ U, ¬ connectedComponentIn U x ⊆ Z := by
    intro x hx h
    obtain ⟨y,hy,hn⟩ := proper x hx
    exact hn (h hy).2
  have hn : ∀ y ∈ U \ Z, b y ≠ 0 := fun _ h e => h.2 ⟨h.1,e⟩
  have div : HolomorphicOn (fun y => a y / b y) (U \ Z) :=
    (holomorphicIff (BoundedExtension.openDiff hZ)).mpr
      (by simp only [div_eq_mul_inv]; exact (((powerDifferentiable ha).mono (sdiff_subset (s := U) (t := Z))).mul
        (((powerDifferentiable hb).mono sdiff_subset).inv hn)))
  obtain ⟨f,hf,eq,_⟩ := boundedExtension hZ hc div (fun _ _ =>
    ⟨M, eventually_mem_nhdsWithin.mono fun y hy => bound y hy.1 (hn y hy)⟩)
  refine ⟨f,hf,fun y hy => ?_⟩
  have freq := mem_closure_iff_frequently.mp (BoundedExtension.dense hZ hc hy)
  have cf := (powerDifferentiable hf).continuousOn.continuousAt (ho.mem_nhds hy)
  have ca := (powerDifferentiable ha).continuousOn.continuousAt (ho.mem_nhds hy)
  have cb := (powerDifferentiable hb).continuousOn.continuousAt (ho.mem_nhds hy)
  constructor
  · by_contra ne
    have ev : ∀ᶠ z in 𝓝 y, b z * f z - a z ≠ 0 :=
      ((cb.mul cf).sub ca).eventually_ne (sub_ne_zero.mpr ne)
    obtain ⟨z,hz,hne⟩ := (freq.and_eventually ev).exists
    exact hne (sub_eq_zero.mpr ((congrArg (b z * ·) (eq hz)).trans
      (mul_div_cancel₀ _ (hn z hz))))
  · by_contra! lt
    obtain ⟨z,hz,hgt⟩ := (freq.and_eventually (cf.norm.eventually (lt_mem_nhds lt))).exists
    change M < ‖f z‖ at hgt
    rw [eq hz] at hgt
    exact (not_lt.mpr (bound z hz.1 (hn z hz))) hgt

end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05.IntegralWeak
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} (A : ComplexSpace X)

/-- Local bounded quotients on the regular locus glue uniquely by cancellation.
The bound is common across the cover, so it holds even at singular points. -/
lemma glueDivision (U : Opens X) (a b : Scalars A.ring U) (M : ℝ)
    (reg : ∀ y : X, ∀ hy : y ∈ regPart A U, IsLeftRegular (germ A.ring.obj U y hy.1 b))
    (loc : ∀ z : regPart A U, ∃ (W : Opens X) (i : W ≤ regPart A U)
      (f : Scalars A.ring W), z.val ∈ W ∧ ∀ y : X, ∀ hy : y ∈ W,
        (germ A.ring.obj U y (i hy).1 b * germ A.ring.obj W y hy f =
          germ A.ring.obj U y (i hy).1 a) ∧
        ∃ c : ℂ, sectionResidue A W y hy f = constantResidue A y c ∧ ‖c‖ ≤ M) :
    ∃ f : weakSections A U, restrictSections A U b * f = restrictSections A U a := by
  choose W i f mem sol using loc
  have compat : IsCompatible A.ring.obj W f := by
    intro l r
    apply TopCat.Presheaf.section_ext A.ring
    intro y hy
    rw [germ_res_apply,germ_res_apply]
    exact reg y (i l hy.1) (((sol l y hy.1).1).trans (sol r y hy.2).1.symm)
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring W (regPart A U)
    (fun z => homOfLE (i z))
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,mem ⟨y,hy⟩⟩) f compat
  have bound : WeakBound A U s := by
    intro x hx _
    refine ⟨U,M,hx,fun y _ hy => ?_⟩
    let z : regPart A U := ⟨y,hy⟩
    obtain ⟨c,e,hc⟩ := (sol z y (mem z)).2
    have er := residue_res A (homOfLE (i z)) y (mem z) s
    rw [hs z] at er
    exact ⟨c,er.symm.trans e,hc⟩
  refine ⟨⟨s,bound⟩,Subtype.ext ?_⟩
  let j := homOfLE (show regPart A U ≤ U from inf_le_left)
  change A.ring.obj.map j.op b * s = A.ring.obj.map j.op a
  apply TopCat.Presheaf.section_ext A.ring
  intro y hy
  let z : regPart A U := ⟨y,hy⟩
  have er := germ_res_apply A.ring.obj (homOfLE (i z)) y (mem z) s
  rw [hs z] at er
  refine (map_mul (germ A.ring.obj _ y hy).hom _ _).trans ?_
  erw [germ_res_apply,germ_res_apply,← er]
  exact (sol z y (mem z)).1

lemma divisionGerm (x : X) (U : Opens X) (hx : x ∈ U) (a b : Scalars A.ring U)
    (h : ∃ f : weakSections A U, restrictSections A U b * f = restrictSections A U a) :
    ∃ f : weakStalk A x, restrictStalk A x (germ A.ring.obj U x hx b) * f =
      restrictStalk A x (germ A.ring.obj U x hx a) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨germ (weakSheaf A).obj U x hx f,?_⟩
  rw [germRestriction,germRestriction,← hf]
  exact (map_mul (germ (weakSheaf A).obj U x hx).hom _ _).symm

end FourVolumes.AN05.IntegralWeak


namespace FourVolumes.AN05.IntegralWeak
open Oka Operations Topology Filter
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {X : TopCat.{u}} (A : ComplexSpace X) {U : Opens X} {x : X}

/-- Coherence for the single relation generator b makes injectivity open. -/
lemma spreadRegular (hx : x ∈ U) (b : Scalars A.ring U)
    (hb : st A.ring U x hx b ∈ (analyticStalk A.ring x)⁰) :
    ∃ V : Opens X, ∃ i : V ≤ U, x ∈ V ∧ ∀ y : X, ∀ hy : y ∈ V,
      IsLeftRegular (st A.ring U y (i hy) b) := by
  let R := A.ring
  let s : Vec R U 1 := fun _ => b
  obtain ⟨V,i,hv,m,r,gen⟩ := (okaSpace A).2 U 1 s x hx
  have hz (j : Fin m) : st R V x hv ((r j).val 0) = 0 := by
    apply (mem_nonZeroDivisors_iff.mp hb).2
    have h := stComb s i (r j).val hv
    erw [show familyMap (reg R) s i (r j).val = 0 from (r j).property,map_zero,
      Fin.sum_univ_one] at h
    exact h.symm
  obtain ⟨L,k,hl,hL⟩ := stEq (R := R) (fun j => (r j).val 0) (fun _ => 0) hv
    (fun j => (hz j).trans (map_zero _).symm)
  refine ⟨L,k.trans i,hl,fun y hy => isLeftRegular_iff_right_eq_zero_of_mul.mpr ?_⟩
  intro t ht
  obtain ⟨W,l,hw,u,rfl⟩ := exists_le_germ_eq R.obj t hy
  let v : Vec R W 1 := fun _ => u
  have he : st R W y hw (familyMap (reg R) s (l.trans (k.trans i)) v) = 0 := by
    rw [stComb,Fin.sum_univ_one]
    exact (@mul_comm (LocalAnalyticRing A y) _ (st R W y hw u) (st R U y (i (k hy)) b)).trans ht
  obtain ⟨N,p,hn,hN⟩ := stEq (R := R) (r := 1)
    (fun _ => familyMap (reg R) s (l.trans (k.trans i)) v) (fun _ => 0) hw
    (fun _ => he.trans (map_zero _).symm)
  have rel : restrictTuple R p v ∈ relations (reg R) s ((p.trans (l.trans k)).trans i) := by
    change familyMap (reg R) s _ _ = 0
    exact (familyMap_restrict (reg R) s (l.trans (k.trans i)) p v).symm.trans
      ((congrFun hN 0).trans (rz (reg R) p))
  obtain ⟨T,q,ht',c,ec⟩ := gen N (p.trans (l.trans k)) ⟨_,rel⟩ y hn
  have ej (j : Fin m) : st R V y (k hy) ((r j).val 0) = 0 := by
    rw [← stRes R k hy]
    exact (congrArg (st R L y hy) (congrFun hL j)).trans
      ((stRes R k hy 0).trans (map_zero _))
  have E := congrArg (st R T y ht') (congrFun ec 0)
  rw [Finset.sum_apply] at E
  change st R T y ht' (∑ j, c j * rs R (q.trans (p.trans (l.trans k))) ((r j).val 0)) =
    st R T y ht' (rs R q (rs R p u)) at E
  simp only [map_sum,map_mul,stRes,ej,mul_zero,Finset.sum_const_zero] at E
  exact E.symm

lemma ambientResidue {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (g : germRing (e.coord y)) :
    IsLocalRing.residue (LocalAnalyticRing A y.val) (e.proj y g) =
      constantResidue A y.val (germValue (e.coord y) g) := by
  let c := germValue (e.coord y) g
  change _ = sectionResidue A ⊤ y.val trivial (A.scalar ⊤ c)
  rw [← residue_res A (homOfLE (show e.domain ≤ ⊤ from le_top)) y.val y.property, A.natural]
  obtain ⟨v,_,vp,vc,vz,_⟩ := (SpaceCharts.chartAlgebra e y).2
  let r := IsLocalRing.residue (LocalAnalyticRing A y.val)
  change r (e.proj y g) = r (st A.ring e.domain y.val y.property (A.scalar e.domain c))
  rw [sub_eq_zero.symm, ← map_sub]
  by_contra hn
  apply (vz _).mp _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  erw [map_sub,vc,sub_eq_zero,vp]

lemma hasValue (x : X) (a : analyticStalk A.ring x) :
    ∃ c, constantResidue A x c = IsLocalRing.residue (LocalAnalyticRing A x) a := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨g,rfl⟩ := e.onto ⟨x,h⟩ a
  exact ⟨_,(ambientResidue A e ⟨x,h⟩ g).symm⟩

def value (x : X) : analyticStalk A.ring x →+* ℂ where
  toFun a := (hasValue A x a).choose
  map_one' := (constantResidue A x).injective (by erw [(hasValue A x _).choose_spec,map_one,map_one])
  map_zero' := (constantResidue A x).injective (by erw [(hasValue A x _).choose_spec,map_zero,map_zero])
  map_add' a b := (constantResidue A x).injective (by
    erw [(hasValue A x _).choose_spec,map_add,map_add,
      (hasValue A x a).choose_spec,(hasValue A x b).choose_spec])
  map_mul' a b := (constantResidue A x).injective (by
    erw [(hasValue A x _).choose_spec,map_mul,map_mul,
      (hasValue A x a).choose_spec,(hasValue A x b).choose_spec])

lemma value_proj {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (g : germRing (e.coord y)) :
    value A y.val (e.proj y g) = germValue (e.coord y) g :=
  (constantResidue A y.val).injective (((hasValue A y.val _).choose_spec).trans
    (ambientResidue A e y g))

def evalSection (U : Opens X) (x : X) (h : x ∈ U) : Scalars A.ring U →+* ℂ :=
  (value A x).comp (st A.ring U x h)

lemma eval_res {V : Opens X} (i : V ≤ U) (h : x ∈ V) (s : Scalars A.ring U) :
    evalSection A V x h (rs A.ring i s) = evalSection A U x (i h) s :=
  congrArg (value A x) (stRes A.ring i h s)

lemma eval_bound (hx : x ∈ U) (s : Scalars A.ring U) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, ‖evalSection A U y hy s‖ ≤ M := by
  obtain ⟨n,e,h⟩ := A.cover x
  let a : e.domain := ⟨x,h⟩
  obtain ⟨V,f,hf,W,l,i,hw,H⟩ := SpaceCharts.sectionExtension e a U hx s
  have hc := ((powerDifferentiable hf).continuousOn.continuousAt
    (V.isOpen.mem_nhds (H ⟨x,hw⟩).choose)).comp
      (e.embedding.continuous.continuousAt (x := a))
  let M := ‖f (e.coord a)‖ + 1
  have ev : ∀ᶠ y in 𝓝 a, ‖f (e.coord y)‖ < M :=
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨T,ht,ot,at'⟩ := mem_nhds_iff.mp ev
  refine ⟨M,?_⟩
  filter_upwards [W.isOpen.mem_nhds hw,
    (e.domain.isOpen.isOpenMap_subtype_val T ot).mem_nhds ⟨a,at',rfl⟩] with y hy hT
  obtain ⟨b,hb,rfl⟩ := hT
  obtain ⟨hv,he⟩ := H ⟨b.val,hy⟩
  intro _
  change ‖value A b.val (germ A.ring.obj U b.val _ s)‖ ≤ M
  erw [he,value_proj A e b]
  exact le_of_lt (ht hb)

open Finset
lemma quotientBound (hx : x ∈ U) (a b : Scalars A.ring U)
    (n : ℕ) (c : ℕ → analyticStalk A.ring x)
    (he : (∑ i ∈ range n, c i * (st A.ring U x hx a)^i * (st A.ring U x hx b)^(n-i)) +
      (st A.ring U x hx a)^n = 0) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, evalSection A U y hy b ≠ 0 →
      ‖evalSection A U y hy a / evalSection A U y hy b‖ ≤ M := by
  let R := A.ring
  obtain ⟨V,k,hv,d,hd⟩ := common (n := n) hx (fun L => Scalars R L)
    (fun j L _ z => ∀ m : x ∈ L, st R L x m z = c j)
    (fun j L _ z hz N p => ⟨rs R p z,fun hn => (stRes R p hn z).trans (hz _)⟩)
    (fun j => by
      obtain ⟨N,i,hn,z,hz⟩ := exists_le_germ_eq R.obj (c j) hx
      exact ⟨N,i,hn,z,fun _ => hz⟩)
  let C (i : ℕ) : Scalars R V := if h : i < n then d ⟨i,h⟩ else 0
  let p := (∑ i ∈ range n, C i * (rs R k a)^i * (rs R k b)^(n-i)) + (rs R k a)^n
  have hp : st R V x hv p = 0 := by
    simp only [p,map_add,map_sum,map_mul,map_pow,stRes]
    refine Eq.trans ?_ he
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [show st R V x hv (C i) = c i by
      unfold C
      rw [dite_eq_left (mem_range.mp hi)]
      exact hd _ _]
  obtain ⟨W,hw,j,l,eq⟩ := germ_eq R.obj x hv hv p 0 (hp.trans (map_zero (st R V x hv)).symm)
  choose M hM using fun i => eval_bound A hv (C i)
  refine ⟨max 1 (∑ i ∈ range n, M i),?_⟩
  have bounds : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ∀ hy : y ∈ V, ‖evalSection A V y hy (C i)‖ ≤ M i :=
    eventually_all.mpr fun i => hM i
  filter_upwards [W.isOpen.mem_nhds hw,bounds] with y hy hB
  intro hu hn
  have ep : evalSection A V y (j.le hy) p = 0 := by
    rw [← eval_res A j.le hy]
    exact (congrArg (evalSection A W y hy) eq).trans
      ((eval_res A l.le hy 0).trans (map_zero _))
  simp only [p,map_add,map_sum,map_mul,map_pow,R,eval_res] at ep
  refine (boundQuotient (c := fun i => evalSection A V y (j.le hy) (C i)) (n := n) hn ep).trans
    (max_le_max le_rfl (sum_le_sum fun i hi => ?_))
  exact hB ⟨i,mem_range.mp hi⟩ _
end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05.IntegralWeak
open Oka Operations Topology Filter Set
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {X : TopCat.{u}} (A : ComplexSpace X) {U : Opens X} {x : X}

lemma localDivision (a b : Scalars A.ring U) (M : ℝ)
    (reg : ∀ y : X, ∀ hy : y ∈ U, IsLeftRegular (germ A.ring.obj U y hy b))
    (bound : ∀ y : X, ∀ hy : y ∈ U, evalSection A U y hy b ≠ 0 →
      ‖evalSection A U y hy a / evalSection A U y hy b‖ ≤ M) :
    ∃ f : weakSections A U, restrictSections A U b * f = restrictSections A U a := by
  apply glueDivision A U a b M (fun y hy => reg y hy.1)
  intro z
  obtain ⟨d,e,hz,h0⟩ := (show RegularPoint A z.val from z.property.2)
  let p : e.domain := ⟨z.val,hz⟩
  have oe : IsOpenEmbedding e.coord := by
    refine ⟨e.embedding,?_⟩
    rw [e.image]
    have _ : IsEmpty (Fin e.count) := by rw [h0]; infer_instance
    simpa using e.ambient.isOpen
  obtain ⟨V,F,hF,W,l,i,hw,H⟩ := SpaceCharts.sectionExtension e p U z.property.1 a
  obtain ⟨V',G,hG,W',l',i',hw',H'⟩ := SpaceCharts.sectionExtension e p U z.property.1 b
  let T : Set e.domain := {q | q.val ∈ W ∧ q.val ∈ W'}
  let D := e.coord '' T
  have od : IsOpen D := oe.isOpenMap _ ((W.isOpen.inter W'.isOpen).preimage continuous_subtype_val)
  have hD : e.coord p ∈ D := ⟨p,⟨hw,hw'⟩,rfl⟩
  have dV : D ⊆ V := by
    rintro _ ⟨q,hq,rfl⟩
    exact (H ⟨q.val,hq.1⟩).choose
  have dV' : D ⊆ V' := by
    rintro _ ⟨q,hq,rfl⟩
    exact (H' ⟨q.val,hq.2⟩).choose
  have proper : ∀ w ∈ D, ∃ y ∈ connectedComponentIn D w, G y ≠ 0 := by
    rintro _ ⟨q,hq,rfl⟩
    by_contra! h
    obtain ⟨hv,he⟩ := H' ⟨q.val,hq.2⟩
    have zero : ambientGerm G V'.isOpen hG (e.coord q) hv = 0 := by
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      exact (eventually_mem_set.mpr (connectedComponentIn_mem_nhds
        (od.mem_nhds (show e.coord q ∈ D from ⟨q,hq,rfl⟩)))).mono h
    have eq : germ A.ring.obj U q.val (i' hq.2) b = 0 :=
      he.trans ((congrArg (e.proj q) zero).trans (map_zero _))
    let _ := A.localRing q.val
    apply one_ne_zero (α := analyticStalk A.ring q.val)
    exact reg _ _ (by dsimp only; rw [mul_one,mul_zero]; exact eq)
  have bd : ∀ w ∈ D, G w ≠ 0 → ‖F w / G w‖ ≤ M := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hv,he⟩ := H ⟨q.val,hq.1⟩
    obtain ⟨hv',he'⟩ := H' ⟨q.val,hq.2⟩
    have ea : evalSection A U q.val (i hq.1) a = F (e.coord q) :=
      (congrArg (value A q.val) he).trans (value_proj A e q _)
    have eb : evalSection A U q.val (i hq.1) b = G (e.coord q) :=
      (congrArg (value A q.val) he').trans (value_proj A e q _)
    rw [← ea,← eb]
    exact bound _ _
  obtain ⟨f,hf,sol⟩ := divideOnChart od
    ((holomorphicIff od).mpr ((powerDifferentiable hF).mono dV))
    ((holomorphicIff od).mpr ((powerDifferentiable hG).mono dV')) proper M bd
  obtain ⟨B,k,s,hs,S⟩ := e.sections ⟨D,od⟩ f hf p hD
  let N := B ⊓ (W ⊓ W')
  have j : N ≤ regPart A U := fun _ h => ⟨i h.2.1,d,e,k h.1,h0⟩
  refine ⟨N,j,rs A.ring inf_le_left s,⟨hs,hw,hw'⟩,fun y hy => ?_⟩
  let q : e.domain := ⟨y,k hy.1⟩
  obtain ⟨hv,he⟩ := H ⟨y,hy.2.1⟩
  obtain ⟨hv',he'⟩ := H' ⟨y,hy.2.2⟩
  obtain ⟨hd,es⟩ := S ⟨y,hy.1⟩
  have ef := (stRes A.ring (show N ≤ B from inf_le_left) hy s).trans es
  constructor
  · refine Eq.trans (congrArg₂ (· * ·) he' ef) (Eq.trans (map_mul (e.proj q) _ _).symm
      (Eq.trans (congrArg (e.proj q) ?_) he.symm))
    apply Subtype.ext
    exact Germ.coe_eq.mpr ((od.eventually_mem hd).mono fun w hw => (sol w hw).1 :
      (fun w => G w * f w) =ᶠ[𝓝 (e.coord q)] F)
  · exact ⟨f (e.coord q),(congrArg (IsLocalRing.residue (LocalAnalyticRing A y)) ef).trans
      (ambientResidue A e q _),(sol _ hd).2⟩

lemma extendIntegral (x : X) : ExtendsIntegralQuotients A x := by
  intro a b hb
  obtain ⟨n,c,eq⟩ := clearIntegral a b hb
  obtain ⟨U,hx,t,ht⟩ := exists_germ_eq A.ring.obj (x := x) b.val
  obtain ⟨V,k,hv,s,hs⟩ := exists_le_germ_eq A.ring.obj (x := x) a hx
  let r := rs A.ring k t
  have hr : st A.ring V x hv r = b.val := (stRes A.ring k hv t).trans ht
  have ha : st A.ring V x hv s = a := hs
  obtain ⟨L,l,hl,reg⟩ := spreadRegular A hv r (hr.symm ▸ b.property)
  obtain ⟨M,bound⟩ := quotientBound A hv s r n c (by rw [hr,ha]; exact eq)
  obtain ⟨T,hT,ot,xt⟩ := mem_nhds_iff.mp bound
  let W := L ⊓ (⟨T,ot⟩ : Opens X)
  have hw : x ∈ W := ⟨hl,xt⟩
  have j : W ≤ V := inf_le_left.trans l
  have sol := localDivision A (rs A.ring j s) (rs A.ring j r) M
    (fun y hy => by
      change IsLeftRegular (st A.ring W y hy _)
      rw [stRes]
      exact reg y hy.1)
    (fun y hy => by rw [eval_res A j hy r,eval_res A j hy s]; exact hT hy.2 (j hy))
  have g := divisionGerm A x W hw _ _ sol
  have er : germ A.ring.obj W x hw (rs A.ring j r) = b.val := (stRes A.ring j hw r).trans hr
  have es : germ A.ring.obj W x hw (rs A.ring j s) = a := (stRes A.ring j hw s).trans hs
  erw [er,es] at g
  exact g

end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05.IntegralWeak
open Topology Filter Set
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
variable {X : TopCat.{u}} {A : ComplexSpace X} {n d : ℕ}

lemma vanishing {e : AnalyticChart A.toLocalComplexSheaf n} (a : e.domain)
    (t : germRing (e.coord a)) (f : Cn n → ℂ)
    (ht : t.val = (f : Germ (𝓝 (e.coord a)) ℂ)) (h : e.proj a t = 0) :
    ∀ᶠ w in 𝓝 (e.coord a), w ∈ Set.range e.coord → f w = 0 := by
  have le : Ideal.span (Set.range fun i =>
      ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) (e.coord a) (e.inside a)) ≤
      germVanishingIdeal (ChartSetGerm e a) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Eventually.of_forall fun w hw =>
      (show w ∈ {z | z ∈ e.ambient ∧ ∀ j, e.eqn j z = 0} from e.image ▸ hw).2 i :
      ∀ᶠ w in 𝓝 (e.coord a), w ∈ Set.range e.coord → e.eqn i w = 0)
  have H : Germ.LiftRel (fun p c => p → c = 0) (ChartSetGerm e a).val t.val :=
    le ((e.kernel a t).mp h)
  rw [ht] at H
  exact H

lemma detect (red : SpaceReduced A) {e : AnalyticChart A.toLocalComplexSheaf n} (a : e.domain)
    (t : germRing (e.coord a)) (f : Cn n → ℂ)
    (ht : t.val = (f : Germ (𝓝 (e.coord a)) ℂ))
    (h : ∀ᶠ w in 𝓝 (e.coord a), w ∈ Set.range e.coord → f w = 0) : e.proj a t = 0 := by
  obtain ⟨F,⟨V,o,hv,hF⟩,eq⟩ := t.property
  have hh := Germ.coe_eq.mp (eq.trans ht)
  have H := e.embedding.continuous.continuousAt (x := a)
  have hvn : ∀ᶠ b in 𝓝 a, F (e.coord b) = 0 :=
    (H.eventually (hh.and h)).mono fun b hb => hb.1.trans (hb.2 (mem_range_self b))
  rw [show t = ambientGerm F o hF _ hv from Subtype.ext eq.symm]
  exact chartDetect A red e a ⟨V,o⟩ F hF hv hvn

def composeGerm {f : Cn n → Cn d} {U : Set (Cn n)} (hf : HolomorphicMapOn f U)
    {z : Cn n} (hz : z ∈ U) : germRing (f z) →+* germRing z := by
  let D := (holomorphicMapIff hf.1).mp hf
  let T := (D.continuousOn.continuousAt (hf.1.mem_nhds hz)).tendsto
  exact {
    toFun := fun u => ⟨u.val.compTendsto f T, by
      obtain ⟨g,⟨V,o,k,G⟩,hu⟩ := u.property
      rw [← hu]
      obtain ⟨B,hB,ob,zb⟩ := _root_.mem_nhds_iff.mp
        (inter_mem (hf.1.mem_nhds hz) (T (o.mem_nhds k)))
      exact ⟨g ∘ f,⟨B,ob,zb,(holomorphicIff ob).2
        ((powerDifferentiable G).comp (D.mono fun _ h => (hB h).1) fun _ h => (hB h).2)⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,g,_,rfl⟩ ⟨_,h,_,rfl⟩
      exact Subtype.ext rfl }

lemma regularChart (red : SpaceReduced A) (e : AnalyticChart A.toLocalComplexSheaf n)
    (a : e.domain) (r : ReducedRegularAt (Set.range e.coord) (e.coord a) d) :
    RegularPoint A a.val := by
  obtain ⟨_,U,V,f,g,ha,hf,hg,mf,mg,lf,lg⟩ := r
  have df := (holomorphicMapIff hf.1).mp hf
  have dg := (holomorphicMapIff hg.1).mp hg
  let D : Opens X := ⟨Subtype.val '' (e.coord ⁻¹' U),
    e.domain.isOpen.isOpenMap_subtype_val _ (hf.1.preimage e.embedding.continuous)⟩
  have i : D ≤ e.domain := by rintro _ ⟨b,_,rfl⟩; exact b.property
  let j : D → e.domain := fun y => ⟨y.val,i y.property⟩
  have hj (y : D) : e.coord (j y) ∈ U ∩ Set.range e.coord := by
    refine ⟨?_,mem_range_self _⟩
    obtain ⟨b,hb,eq⟩ := y.property
    rwa [show j y = b from Subtype.ext eq.symm]
  let c (y : D) := f (e.coord (j y))
  have inside (y) : c y ∈ V := mf (hj y)
  have emb : IsEmbedding c := by
    have ej : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
    let k : D → V := fun y => ⟨c y,inside y⟩
    have ck : Continuous k := (df.continuousOn.comp_continuous
      (e.embedding.comp ej).continuous (fun y => (hj y).1)).subtype_mk _
    have eq : V.domRestrict g ∘ k = e.coord ∘ j := funext fun y => lf (hj y)
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp ck dg.continuousOn.domRestrict
      (eq.symm ▸ e.embedding.comp ej))
  let p (y : D) := (e.proj (j y)).comp (composeGerm hf (hj y).1)
  have inj (y : D) (t : germRing (c y)) (h : p y t = 0) : t = 0 := by
    rcases t with ⟨_,H,T,rfl⟩
    have hv := vanishing (A := A) (j y) _ (H ∘ f) rfl h
    have tend : Tendsto g (𝓝 (c y)) (𝓝 (e.coord (j y))) := by
      have tt := (dg.continuousOn.continuousAt (hg.1.mem_nhds (inside y))).tendsto
      rwa [show g (c y) = _ from lf (hj y)] at tt
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact ((hg.1.eventually_mem (inside y)).and (tend.eventually hv)).mono fun w hw =>
      (congrArg H (lg hw.1)).symm.trans (hw.2 (mg hw.1).2)
  have onto (y : D) : Function.Surjective (p y) := by
    intro t
    obtain ⟨⟨_,H,⟨W,o,hw,hH⟩,rfl⟩,rfl⟩ := e.onto (j y) t
    have tend := (dg.continuousOn.continuousAt (hg.1.mem_nhds (inside y))).tendsto
    rw [show g (c y) = _ from lf (hj y)] at tend
    obtain ⟨B,hB,ob,b⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hg.1.mem_nhds (inside y)) (tend (o.mem_nhds hw)))
    have hol : HolomorphicOn (H ∘ g) B := (holomorphicIff ob).2
      ((powerDifferentiable hH).comp (dg.mono fun _ h => (hB h).1) fun _ h => (hB h).2)
    refine ⟨ambientGerm (H ∘ g) ob hol (c y) b,?_⟩
    apply sub_eq_zero.mp
    change e.proj (j y) _ - e.proj (j y) _ = 0
    rw [← map_sub]
    apply detect red (j y) _ (fun w => H (g (f w)) - H w) rfl
    exact (hf.1.eventually_mem (hj y).1).mono fun w hw hr =>
      sub_eq_zero.mpr (congrArg H (lf ⟨hw,hr⟩))
  refine ⟨d,⟨D,c,emb,⟨V,hg.1⟩,0,Fin.elim0,fun j => Fin.elim0 j,?_,inside,p,onto,?_,?_,?_⟩,
    ⟨a,ha,rfl⟩,rfl⟩
  · ext w
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨inside y,fun i => Fin.elim0 i⟩
    intro h
    obtain ⟨y,hy⟩ := (mg h.1).2
    let q : D := ⟨y.val,y,show e.coord y ∈ U from hy.symm ▸ (mg h.1).1,rfl⟩
    exact ⟨q,(congrArg f hy).trans (lg h.1)⟩
  · intro y t
    simp only [Set.range_eq_empty,Ideal.span_empty,Submodule.mem_bot]
    exact ⟨inj y t,fun h => by rw [h,map_zero]⟩
  · intro y v t ht
    have he : (composeGerm hf (hj y).1 t).val =
        ((fun _ : Cn n => v) : Germ (𝓝 (e.coord (j y))) ℂ) := by
      change t.val.compTendsto f (df.continuousOn.continuousAt (hf.1.mem_nhds (hj y).1)).tendsto = _
      rw [ht]
      rfl
    refine (e.constants (j y) v _ he).trans ?_
    have E := germ_res_apply A.ring.obj (homOfLE i) y.val y.property (A.scalar e.domain v)
    rw [A.natural] at E
    exact E.symm
  · intro B H hH y hy
    have tend := (df.continuousOn.continuousAt (hf.1.mem_nhds (hj y).1)).tendsto
    obtain ⟨L,hL,ol,hz⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hf.1.mem_nhds (hj y).1) (tend (B.isOpen.mem_nhds hy)))
    have hol : HolomorphicOn (H ∘ f) L := (holomorphicIff ol).2
      ((powerDifferentiable hH).comp (df.mono fun _ h => (hL h).1) fun _ h => (hL h).2)
    obtain ⟨W,k,s,hw,hS⟩ := e.sections ⟨L,ol⟩ _ hol (j y) hz
    refine ⟨W ⊓ D,inf_le_right,Operations.rs A.ring inf_le_left s,⟨hw,y.property⟩,?_⟩
    intro w
    obtain ⟨hh,he⟩ := hS ⟨w.val,w.property.1⟩
    exact ⟨(hL hh).2,(Oka.stRes A.ring inf_le_left w.property s).trans he⟩

lemma translateRegular {Z Y : Set (Cn n)} {z w : Cn n}
    (hr : ReducedRegularAt Z w d)
    (eq : ∀ᶠ t in 𝓝 w, t ∈ Z ↔ t + z ∈ Y) : ReducedRegularAt Y (w+z) d := by
  obtain ⟨hw,U,V,f,g,hu,hf,hg,mf,mg,lf,lg⟩ := hr
  obtain ⟨B,hB,ob,b⟩ := _root_.mem_nhds_iff.mp eq
  let T := U ∩ B
  have ot : IsOpen T := hf.1.inter ob
  let L := {v | v ∈ V ∧ g v ∈ T}
  have df := (holomorphicMapIff hf.1).mp hf
  have dg := (holomorphicMapIff hg.1).mp hg
  have ol : IsOpen L := isOpen_iff_mem_nhds.mpr fun v hv => inter_mem (hg.1.mem_nhds hv.1) ((dg.continuousOn.continuousAt (hg.1.mem_nhds hv.1)) (ot.mem_nhds hv.2))
  let D := (fun t => t - z) ⁻¹' T
  have od : IsOpen D := ot.preimage (by fun_prop)
  have sub : Differentiable ℂ (fun t : Cn n => t - z) := by fun_prop
  have add : Differentiable ℂ (fun t : Cn n => t + z) := by fun_prop
  have mem (t) (h : t ∈ D ∩ Y) : t - z ∈ U ∩ Z :=
    ⟨(show t - z ∈ T from h.1).1,(hB (show t - z ∈ T from h.1).2).mpr (by simpa using h.2)⟩
  refine ⟨eq.self_of_nhds.mp hw,D,L,fun t => f (t-z),fun v => g v+z,
    show w+z-z ∈ T by simpa using (show w ∈ T from ⟨hu,b⟩),
    (holomorphicMapIff od).mpr (df.comp sub.differentiableOn fun _ h => (show _ ∈ T from h).1),
    (holomorphicMapIff ol).mpr (add.differentiableOn.comp (dg.mono (fun _ h => h.1))
      (fun _ _ => Set.mem_univ _)),?_,?_,?_,?_⟩
  · intro t ht
    exact ⟨mf (mem t ht),by rw [lf (mem t ht)];exact ht.1⟩
  · intro v hv
    exact ⟨show g v + z - z ∈ T by simpa using hv.2,(hB hv.2.2).mp (mg hv.1).2⟩
  · intro t ht
    dsimp only
    rw [lf (mem t ht),sub_add_cancel]
  · intro v hv
    dsimp only
    rw [add_sub_cancel_right,lg hv.1]

/-- Pick an annihilator maximal among the nonzero elements of a reduced quotient. -/
lemma primeSupport {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] [IsReduced S]
    [IsNoetherianRing R] (p : R →+* S) :
    ∃ (P : Ideal R) (t : R), P.IsPrime ∧ t ∉ P ∧ ∀ u, u ∈ P ↔ p u * p t = 0 := by
  let J (t : R) : Ideal R := {
    carrier := {u | p u * p t = 0}
    zero_mem' := by simp
    add_mem' := by
      intro u v hu hv
      change p (u+v) * p t = 0
      rw [map_add,add_mul,show p u * p t = 0 from hu,show p v * p t = 0 from hv,zero_add]
    smul_mem' := by
      intro r u hu
      change p (r*u) * p t = 0
      rw [map_mul,mul_assoc,show p u * p t = 0 from hu,mul_zero] }
  let T : Set (Ideal R) := {I | ∃ t, p t ≠ 0 ∧ I = J t}
  obtain ⟨_,⟨t,h,rfl⟩,maxi⟩ := (wellFounded_gt : WellFounded ((· > ·) :
    Ideal R → Ideal R → Prop)).has_min T ⟨_,1,by simp,rfl⟩
  have ht : t ∉ J t := fun he => h (IsReduced.eq_zero _ ⟨2,by rw [sq];exact he⟩)
  refine ⟨J t,t,⟨fun H => ht (H.symm ▸ Submodule.mem_top),?_⟩,ht,fun _ => Iff.rfl⟩
  intro a b hab
  by_cases hb : b ∈ J t
  · exact Or.inr hb
  have hn : p (b*t) ≠ 0 := by rw [map_mul]; exact hb
  have le : J t ≤ J (b*t) := by
    intro u hu
    change p u * p (b*t) = 0
    rw [map_mul,mul_left_comm,show p u * p t = 0 from hu,mul_zero]
  have eq := le.eq_or_lt.resolve_right (maxi _ ⟨_,hn,rfl⟩)
  left
  rw [eq]
  change p a * p (b*t) = 0
  rw [map_mul,← mul_assoc,← map_mul]
  exact hab

open Sheets
open private Sheets.openProduct from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_PARAM

lemma denseRegular (A : ComplexSpace X) (red : SpaceReduced A) :
    interior {x | ¬RegularPoint A x} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨n,e,hx'⟩ := A.cover x
  let a : e.domain := ⟨x,hx'⟩
  let z := e.coord a
  let p : Rn n →+* LocalAnalyticRing A x := (e.proj a).comp (translateGerm 0 z)
  let _ : IsReduced (LocalAnalyticRing A x) := red x
  let _ := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  obtain ⟨P,t,hP,ht,ann⟩ := primeSupport p
  obtain ⟨d,b,⟨data⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨S,_,hS,c,_,_,_,k,G,g,span,repG,repS,ε,hε,H⟩ := finiteLocalParametrization data
  let r : Trans n d → ℝ := fun _ => ε/2
  obtain ⟨η,hη,H'⟩ := H r (fun _ => ⟨half_pos hε,half_lt_self hε⟩)
  let s : Polyradius d := ⟨fun _ => η/2,fun _ => half_pos hη⟩
  obtain ⟨adapt,_,_,dense,_⟩ := H' s (fun _ => half_lt_self hη)
  let U := base b ⁻¹' polydisc 0 s ∩ tube b r
  let Z := U ∩ locus g
  have ou : IsOpen U := Sheets.openProduct b r s
  have origin : (0 : Cn n) ∈ U := by
    constructor
    · intro j
      simpa [base] using s.property j
    · intro j
      simpa [r] using half_pos hε
  obtain ⟨F,⟨L,ol,mL,hF⟩,repF⟩ := t.property
  have sh : Tendsto (fun w : Cn n => w + z) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun w : Cn n => w + z) by fun_prop).tendsto 0
  have inc : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ locus g → w+z ∈ Set.range e.coord := by
    have ev (i : Fin e.count) : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ locus g → e.eqn i (w+z) = 0 := by
      let u := ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) z (e.inside a)
      have hu : e.proj a u = 0 := (e.kernel a u).mpr
        (Ideal.subset_span (Set.mem_range_self i))
      have h : translateGerm z 0 u ∈ P := by
        apply (ann _).mpr
        have eq : p (translateGerm z 0 u) = 0 := by
          change e.proj a (translateGerm 0 z (translateGerm z 0 u)) = 0
          rw [SpaceCharts.translate_cancel,hu]
        rw [eq,zero_mul]
      rw [← hS] at h
      change Germ.LiftRel (fun q v => q → v = 0) S.val
        ((fun w => e.eqn i (w - 0 + z)) : Germ (𝓝 (0 : Cn n)) ℂ) at h
      rw [← show ((fun w => w ∈ locus g) : Germ (𝓝 (0 : Cn n)) Prop) = S.val from repS] at h
      simpa only [sub_zero] using (show ∀ᶠ w in 𝓝 (0 : Cn n),
        w ∈ locus g → e.eqn i (w - 0 + z) = 0 from h)
    filter_upwards [eventually_all.mpr ev,sh.eventually
      (e.ambient.isOpen.eventually_mem (e.inside a))] with w he ha hw
    rw [e.image]
    exact ⟨ha,fun i => he i hw⟩
  have rev (i : Fin k) : ∀ᶠ w in 𝓝 (0 : Cn n),
      w+z ∈ Set.range e.coord → F w ≠ 0 → g i w = 0 := by
    have hz : p (G i * t) = 0 := by
      rw [map_mul]
      exact (ann _).mp (span ▸ Ideal.subset_span (Set.mem_range_self i))
    have rep : (translateGerm 0 z (G i * t)).val =
        ((fun w => g i (w-z+0) * F (w-z+0)) : Germ (𝓝 z) ℂ) := by
      change ((G i).val * t.val).compTendsto (fun w => w-z+0)
        (by simpa using (show Continuous (fun w : Cn n => w-z+0) by fun_prop).tendsto z) = _
      rw [repG,← repF]
      rfl
    have vv := vanishing (A := A) a _ _ rep hz
    filter_upwards [sh.eventually vv] with w hw hy hn
    have v := hw hy
    simp only [add_sub_cancel_right,add_zero] at v
    exact (mul_eq_zero.mp v).resolve_right hn
  have near : ∀ᶠ w in 𝓝 z, w ∈ Set.range e.coord →
      ∃ y : e.domain, e.coord y = w ∧ ¬RegularPoint A y.val := by
    apply eventually_nhdsWithin_iff.mp
    change ∀ᶠ w in 𝓝[Set.range e.coord] (e.coord a), _
    rw [← e.embedding.isInducing.map_nhds_eq, eventually_map]
    have ev : ∀ᶠ y in 𝓝 a, ¬ RegularPoint A y.val :=
      (continuous_subtype_val.continuousAt (x := a)) (mem_interior_iff_mem_nhds.mp hx)
    exact ev.mono fun y h => ⟨y,rfl,h⟩
  have patch : ∀ᶠ w in 𝓝 (0 : Cn n), w ∈ U ∧ w ∈ L ∧
      (w ∈ locus g → w + z ∈ Set.range e.coord) ∧
      (∀ i, w + z ∈ Set.range e.coord → F w ≠ 0 → g i w = 0) ∧
      (w + z ∈ Set.range e.coord → ∃ y : e.domain, e.coord y = w+z ∧ ¬ RegularPoint A y.val) :=
    (ou.eventually_mem origin).and ((ol.eventually_mem mL).and
      (inc.and ((eventually_all.mpr rev).and (sh.eventually near))))
  obtain ⟨B,hB,ob,hb⟩ := _root_.mem_nhds_iff.mp patch
  have exists_ne : ∃ w ∈ B, w ∈ locus g ∧ F w ≠ 0 := by
    by_contra! hn
    apply ht
    rw [← hS]
    change Germ.LiftRel (fun q v => q → v = 0) S.val t.val
    rw [← show ((fun w => w ∈ locus g) : Germ (𝓝 (0 : Cn n)) Prop) = S.val from repS,← repF]
    exact (ob.eventually_mem hb).mono hn
  obtain ⟨w,hw,hg,ne⟩ := exists_ne
  have cont := (powerDifferentiable hF).continuousOn.continuousAt
    (ol.mem_nhds (hB hw).2.1)
  have fr := mem_closure_iff_frequently.mp (dense (show w ∈ Z from ⟨(hB hw).1,hg⟩))
  obtain ⟨v,hv,hvB,hvF⟩ := (fr.and_eventually
    ((ob.eventually_mem hw).and (cont.eventually_ne ne))).exists
  have hr : ReducedRegularAt Z v d :=
    adapt.regular ⟨(hB hvB).1,hv.2⟩ hv.1.1.2
  have cv := (powerDifferentiable hF).continuousOn.continuousAt
    (ol.mem_nhds (hB hvB).2.1)
  have eq : ∀ᶠ u in 𝓝 v, u ∈ Z ↔ u + z ∈ Set.range e.coord := by
    filter_upwards [ob.mem_nhds hvB,cv.eventually_ne hvF] with u hu hne
    obtain ⟨hU,_,left,right,_⟩ := hB hu
    exact ⟨fun h => left h.2,fun h => ⟨hU,fun i => right i h hne⟩⟩
  obtain ⟨y,hy,hn⟩ := (hB hvB).2.2.2.2 (eq.self_of_nhds.mp hr.1)
  exact hn (regularChart red e y (hy.symm ▸ translateRegular hr eq))

end FourVolumes.AN05.IntegralWeak

namespace FourVolumes.AN05
theorem integralWeak_conditional (den : Expected.denominator.{u}) : Expected.integralWeak.{u} :=
  IntegralWeak.assemble den
    (fun A red => IntegralWeak.faithfulRestriction A red (IntegralWeak.denseRegular A red))
    (fun A _ => IntegralWeak.extendIntegral A)
end FourVolumes.AN05

universe v8_closure_bc7aa4ea85efeb45_u0
theorem _root_.«FourVolumes».«AN05».«integralWeak» : _root_.«FourVolumes».«AN05».«Expected».«integralWeak».{v8_closure_bc7aa4ea85efeb45_u0} :=
  @_root_.«FourVolumes».«AN05».«integralWeak_conditional».{v8_closure_bc7aa4ea85efeb45_u0} (@_root_.«FourVolumes».«AN05».«denominator».{v8_closure_bc7aa4ea85efeb45_u0})
