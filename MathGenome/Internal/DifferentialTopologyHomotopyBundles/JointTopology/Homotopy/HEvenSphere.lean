import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEvenSphere
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMInduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_15
noncomputable section
namespace JointTopology.Homotopy.HEvenSphere
open HUniversalPrimitive.Spec HEMInduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {A : CDGA.{u}} {m n : ℕ} {ω : Unit → ↥(A.grade (m+1))}
  (D : Extension A m ω)

abbrev cl (A : CDGA) := Ideal.Quotient.mkₐ ℚ A.boundaries

lemma kernel (hm : Odd m) (c : A.cycles) (hc : c.val = w ω)
    (x : A.Cohomology) (hx : D.l.onCohomology x = 0) :
    ∃ y : A.Cohomology, x = cl A c * y := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk D.T.boundaries (D.l.onCycles z) = 0 at hx
  obtain ⟨s,hs⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hx
  change D.T.d s = l D z.val at hs
  obtain ⟨a,b,rfl⟩ := two D hm s
  rw [dtwo] at hs
  have eq := two_eq D z.val 0 (A.d a + parity A.grade b * w ω) (A.d b)
    (by simpa using hs.symm)
  let y : A.cycles := ⟨parity A.grade b, by
    change A.d (parity A.grade b) = 0
    rw [A.d_parity,← eq.2,map_zero,neg_zero]⟩
  refine ⟨cl A y,?_⟩
  rw [← map_mul]
  apply Ideal.Quotient.eq.mpr
  refine ⟨a,?_⟩
  change A.d a = z.val - c.val * parity A.grade b
  rw [hc,eq.1,commute (B := A) (ω ()).property hm.add_one,add_sub_cancel_right]

lemma onto (hm : Odd m) (c : A.cycles) (hc : c.val = w ω)
    (reg : Function.Injective (fun x : A.Cohomology => cl A c * x)) :
    Function.Surjective D.l.onCohomology := by
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a,b,hz⟩ := two D hm z.val
  have hd : D.T.d z.val = 0 := z.property
  rw [hz,dtwo] at hd
  have eq := two_eq D 0 0 (A.d a + parity A.grade b * w ω) (A.d b)
    (by simpa using hd.symm)
  let y : A.cycles := ⟨parity A.grade b, by
    change A.d (parity A.grade b) = 0
    rw [A.d_parity,← eq.2,map_zero,neg_zero]⟩
  have ey : cl A y = 0 := by
    apply reg
    change cl A c * cl A y = cl A c * 0
    rw [mul_zero,← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine ⟨-a,?_⟩
    change A.d (-a) = c.val * parity A.grade b
    rw [map_neg,hc,commute (B := A) (ω ()).property hm.add_one]
    exact neg_eq_of_add_eq_zero_right eq.1.symm
  obtain ⟨s,hs⟩ := Ideal.Quotient.eq_zero_iff_mem.mp ey
  change A.d s = parity A.grade b at hs
  let t := -parity A.grade s
  have ht : A.d t = b := by unfold t; rw [map_neg,A.d_parity,hs,A.parity_sq,neg_neg]
  let v := a - parity A.grade t * w ω
  let r := l D 0 + l D t * U D
  have hr : l D v = z.val - D.T.d r := by
    unfold r v
    rw [dtwo,ht,map_zero,zero_add,hz,map_sub]
    abel
  have hv : A.d v = 0 := by
    apply base_inj D
    unfold l
    rw [D.l.chain,show D.l.toAlgHom v = _ from hr,map_sub,
      show D.T.d z.val = 0 from z.property,D.T.square,sub_zero,map_zero]
  refine ⟨cl A ⟨v,hv⟩,?_⟩
  change Ideal.Quotient.mk D.T.boundaries (D.l.onCycles ⟨v,hv⟩) = _
  apply Ideal.Quotient.eq.mpr
  refine ⟨-r,?_⟩
  change D.T.d (-r) = l D v - z.val
  rw [map_neg,hr]
  abel

lemma quotientPresentation {R T : Type*} [Ring R] [Ring T] [Algebra ℚ R] [Algebra ℚ T]
    (v : R) (f : R →ₐ[ℚ] T)
    (hc : ∀ q : ℚ, ∀ x : R, q • (1 : R) = v*x → q = 0)
    (span : ∀ x : R, ∃ (q : ℚ) (y : R), x = q • (1 : R) + v*y)
    (reg : Function.Injective (fun x : R => v*x))
    (surj : Function.Surjective f) (sq : f v * f v = 0)
    (ker : ∀ x, f x = 0 → ∃ y, x = v*v*y) :
    Function.Bijective (fun q : ℚ × ℚ => q.1 • (1 : T) + q.2 • f v) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change a • (1:T) + b • f v = c • (1:T) + d • f v at e
    obtain ⟨y,hy⟩ := ker ((a-c) • (1:R) + v*((b-d) • (1:R))) (by
      rw [mul_smul_comm,mul_one,map_add,map_smul,map_one,map_smul,sub_smul,sub_smul]
      rw [sub_add_sub_comm]
      exact sub_eq_zero.mpr e)
    have h := hc (a-c) (v*y - (b-d) • (1:R)) (by
      rw [mul_sub,← mul_assoc,← hy,add_sub_cancel_right])
    rw [h,zero_smul,zero_add,mul_assoc] at hy
    exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp (hc _ y (reg hy)))
  · intro t
    obtain ⟨x,rfl⟩ := surj t
    obtain ⟨a,y,rfl⟩ := span x
    obtain ⟨b,z,rfl⟩ := span y
    refine ⟨(a,b),?_⟩
    rw [map_add,map_smul,map_one,map_mul,map_add,map_smul,map_one,map_mul,
      mul_add,← mul_assoc,sq,zero_mul,add_zero,mul_smul_comm,mul_one]
section

lemma truncatedModel (hm : Odd m) (hn : Even n) (a : A.cycles)
    (ha : a.val ∈ A.grade n) (hw : w ω = a.val * a.val)
    (hc : HEMInduct.Spec.Calculation A n (cl A a)) :
    Spec.Truncated D.T n (D.l.onCohomology (cl A a)) := by
  obtain ⟨span,reg⟩ := hc.2.1 hn
  have hs : D.l.onCohomology (cl A a) * D.l.onCohomology (cl A a) = 0 := by
    rw [← map_mul,← map_mul]
    change Ideal.Quotient.mk D.T.boundaries (D.l.onCycles (a*a)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine ⟨U D,?_⟩
    change D.T.d (D.j (letterAt m ())) = D.l.toAlgHom (a.val * a.val)
    rw [D.twist,← hw]
  refine ⟨⟨D.l.onCycles a,D.l.graded ha,rfl⟩,hs,
    quotientPresentation _ _ hc.1 span reg ?_ hs ?_⟩
  · apply onto D hm (a*a) hw.symm
    rw [map_mul]
    intro x y h
    simp only [mul_assoc] at h
    exact reg (reg h)
  · intro x hx
    rw [← map_mul]
    exact kernel D hm (a*a) hw.symm x hx

lemma transferTruncated {T : CDGA.{u}} (f : CDGA.Hom A T) (hf : f.IsQuasiIso)
    {v : A.Cohomology} (hv : Spec.Truncated A n v) :
    Spec.Truncated T n (f.onCohomology v) := by
  obtain ⟨⟨a,ha,rfl⟩,hs,hb⟩ := hv
  refine ⟨⟨f.onCycles a,f.graded ha,rfl⟩,by rw [← map_mul,hs,map_zero],?_⟩
  simpa only [Function.comp_def,map_add,map_smul,map_one] using
    (show Function.Bijective f.onCohomology from hf).comp hb

open P202Specs.Topology HPi.Spec HCG.Spec C1_8.Spec C1_2.Spec HRel.Spec
lemma groupsOfSequence (les : C1_8.Spec.sequence.{0}) {E B : Type}
    [TopologicalSpace E] [TopologicalSpace B] [Generated E] [Generated B]
    [PathConnectedSpace B] (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (e : E) (r : ℕ)
    (bc : positivePi (r+1) B (p e) ≃* Multiplicative ℚ)
    (bv : ∀ j, j ≠ r+1 → Subsingleton (positivePi j B (p e)))
    (fc : Subsingleton (PathComponents (F p e)))
    (fl : positivePi (r+r+2) _ (pt p e) ≃* Multiplicative ℚ)
    (fv : ∀ j, j ≠ r+r+2 → Subsingleton (positivePi j _ (pt p e))) :
    Spec.Groups (r+2) e := by
  obtain ⟨L,_,_,_,_,hm,hi,hp',hd,_,_,hc⟩ := les p hp e
  have inj (j : ℕ) (hj : j ≠ r+r+2) :
      Function.Injective (higherInduced j (proj p e)) := by
    apply (injective_iff_map_eq_one _).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := (hp' j a).mpr ha
    rw [(fv j hj).elim b 1,map_one]
  refine ⟨?_,?_,?_,?_⟩
  · have all (x : E) : ZerothHomotopy.mk x = ZerothHomotopy.mk e := by
      obtain ⟨a,ha⟩ := (hc (ZerothHomotopy.mk x)).mpr
        (ZerothHomotopy.sound (PathConnectedSpace.somePath (p x) (p e)))
      rw [← ha,fc.elim a (ZerothHomotopy.mk (pt p e))]
      rfl
    exact ⟨⟨e⟩,fun x y => Quotient.exact ((all x).trans (all y).symm)⟩
  · have sur : Function.Surjective (higherInduced (r+1) (proj p e)) :=
      fun a => (hd r a).mpr ((fv r (by omega)).elim _ _)
    exact ⟨(MulEquiv.ofBijective _ ⟨inj (r+1) (by omega),sur⟩).trans bc⟩
  · apply Eq.mpr (congrArg (fun j => Nonempty (positivePi j E e ≃* Multiplicative ℚ)) (show 2*(r+2)-2 = r+r+2 by omega))
    let i := higherInduced (r+r+2) (C1_4.Spec.incl (pt p e))
    have bij : Function.Bijective i := by
      constructor
      · apply (injective_iff_map_eq_one _).mpr
        intro a ha
        obtain ⟨b,rfl⟩ := (hi _ a).mpr ha
        let δ := MonoidHom.mk' (delta p e L (r+r+2)) (hm _)
        change δ b = 1
        rw [(bv (r+r+2+1) (by omega)).elim b 1,map_one]
      · exact fun a => (hp' _ a).mpr ((bv _ (by omega)).elim _ _)
    exact ⟨(MulEquiv.ofBijective i bij).symm.trans fl⟩
  · intro j hj hk
    let := bv j (by omega)
    exact (inj j (by omega)).subsingleton

open P202.Cellular P202.Topology
open HCG (forgetK)
lemma groupsOfFiber (les : C1_8.Spec.sequence.{0}) (weak : HCGMaps.Spec.weakType.{0})
    {E B Z : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Z]
    [Generated E] [Generated B] [CWStructure B] [CWStructure Z]
    [PathConnectedSpace B] [PathConnectedSpace Z] {r : ℕ}
    (M : HUniversal.Spec.Model ℚ (r+1) B)
    (N : HUniversal.Spec.Model ℚ (r+r+2) Z)
    (p : C(E,B)) (hp : C1_5.Spec.IsSerreFibration p)
    (e : E) (f : C(Z,HUniversalPrimitive.Spec.Fiber p (p e))) (hf : weakEquivalence f) :
    Spec.Groups (r+2) e := by
  obtain ⟨h,hw⟩ := weak (F p e)
  let g : C(Z,F p e) := (ContinuousMap.mk forgetK h).comp f
  have hg : weakEquivalence g := weakHomotopyEquivalence_comp _ _ hf hw
  have fc : Subsingleton (PathComponents (F p e)) := by
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := hg.1.2 a
    obtain ⟨y,rfl⟩ := hg.1.2 b
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective y
    exact congrArg _ (ZerothHomotopy.sound (PathConnectedSpace.somePath x y))
  have hj : Joined (g N.point) (pt p e) :=
    Quotient.exact (fc.elim (componentPoint (g N.point)) (componentPoint (pt p e)))
  let t (j : ℕ) : positivePi j _ (pt p e) ≃* positivePi j Z N.point :=
    let k : PointedMap Z (F p e) N.point (g N.point) := ⟨g,rfl⟩
    ((MulEquiv.ofBijective (higherInduced j k) (hg.2 j N.point)).trans
      (CubeCollar.equiv hj.somePath)).symm
  let b (j : ℕ) : positivePi j B (p e) ≃* positivePi j B M.point :=
    CubeCollar.equiv (PathConnectedSpace.somePath (p e) M.point)
  refine groupsOfSequence les p hp e r ((b _).trans M.label) ?_ fc ((t _).trans N.label) ?_
  · intro j hj'
    let := M.vanishes j hj'
    exact (b j).injective.subsingleton
  · intro j hj'
    let := N.vanishes j hj'
    exact (t j).injective.subsingleton

open HUniversal.Spec PL PL.Integration HUniversalPrimitive
variable {S : SimplexSystem} (P : PolynomialForms.{0} S) (J : Integral S)
    (b : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ))

lemma freeChange {h k : Hure.{0}} (hb : b () = LinearMap.id) (r : ℕ)
    (scale : ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
      ∃ m : ℤ, ∀ a, h r X x a = m • k r X x a)
    (free : ∀ b' : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ), C5_14.Spec.FreeEM P J k b' r) :
    C5_14.Spec.FreeEM P J h b r := by
  intro X _ _ _ M a ha j hj
  obtain ⟨m,hm⟩ := scale X M.point
  have nz : (m : ℚ) ≠ 0 := by
    intro e
    have ez : m = 0 := by exact_mod_cast e
    let t := M.label.symm (Multiplicative.ofAdd 1)
    have hz : representsCycle M.point 0 (h r X M.point t) := by
      rw [hm,ez,zero_smul]
      exact ⟨map_zero _,show redClass M.point r 0 = 0 from map_zero _⟩
    have hv := (ha ()).2 t 0 hz
    rw [map_zero,hb,LinearMap.id_apply,show M.label t = _ from M.label.apply_symm_apply _] at hv
    exact zero_ne_one hv
  let b' := b.map (LinearEquiv.smulOfNeZero ℚ _ (m : ℚ)⁻¹ (inv_ne_zero nz))
  apply free b' X M a _ j hj
  intro i
  refine ⟨(ha i).1,?_⟩
  intro t c hc
  obtain ⟨hc,ec⟩ := hc
  let z : cyclesAt X r := ⟨c,hc⟩
  have hz : representsCycle M.point (m • c) (h r X M.point t) := by
    refine ⟨(m • z).property,?_⟩
    change redClass M.point r (m • z) = _
    rw [map_zsmul,show redClass M.point r z = _ from ec,hm]
  have he := (ha i).2 t _ hz
  rw [map_zsmul, zsmul_eq_mul] at he
  change _ = (m : ℚ)⁻¹ * b i (M.label t).toAdd
  rw [← he,inv_mul_cancel_left₀ nz]
end
open HUniversal.Spec PL PL.Integration

open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.Topology
open P202Specs.UniversalCoefficientsCohomology

lemma extendAlong {V W : Type} [AddCommGroup V] [AddCommGroup W] [iv : Module ℤ V] [iw : Module ℤ W]
    (f : V →ₗ[ℤ] W) (g : V →ₗ[ℤ] ℚ) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ k : W →ₗ[ℤ] ℚ, ∀ v, k (f v) = g v := by
  cases Subsingleton.elim (AddCommGroup.toIntModule V) iv
  cases Subsingleton.elim (AddCommGroup.toIntModule W) iw
  let l := ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨k,hk⟩ := (Module.Baer.of_divisible ℚ).extension_property
    (LinearMap.range f).subtype (Submodule.subtype_injective _) l
  refine ⟨k,fun v => ?_⟩
  have e := LinearMap.congr_fun hk (f.rangeRestrict v)
  change k (f v) = (LinearMap.ker f).liftQ g h
    (f.quotKerEquivRange.symm ⟨f v,_⟩) at e
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

abbrev Sn := C1_1.Spec.Sphere
abbrev RH {X : Type} [TopologicalSpace X] (x : X) (r : ℕ) :=
  (red x).homology ((r+1 : ℕ) : ℤ)

lemma sphereHom (n r : ℕ) (x : Sn n) :
    (r+1 = n → Nonempty (RH x r ≃ₗ[ℤ] ℤ)) ∧
    (r+1 ≠ n → Subsingleton (RH x r)) := by
  let e := (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ (TopCat.of (Sn n))
    (r+1) (by omega)).toLinearEquiv.trans
      (LinearEquiv.ofBijective (project r x).hom (HUniversal.projectBij r x))
  obtain ⟨h,h'⟩ := P202.SpheresDisks.sphereHomology ℤ ℤ n (r+1)
  refine ⟨fun hn => ⟨e.symm.trans (h hn).some⟩,fun hn => ?_⟩
  let := ModuleCat.subsingleton_of_isZero (h' hn)
  exact e.surjective.subsingleton

lemma realizeFunctional {X : Type} [TopologicalSpace X] (x : X) (r : ℕ)
    (l : RH x r →ₗ[ℤ] ℚ) : ∃ a : cohom ℚ r x, evaluation ℤ ℚ (red x) _ a = l := by
  obtain ⟨_,s⟩ := (P202.UniversalCoefficientsCohomology.singular_uct ℤ ℚ).2
    (P202Specs.RelativeFundamentalClass.boundaryPair X {x})
  obtain ⟨_,_,_,_,hs,_⟩ := s r
  exact hs l

open HUniversalPrimitive P202.Cellular
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ}
    {S : SimplexSystem} (P : PolynomialForms.{0} S) (J : Integral S)

lemma redSurj (x : X) (j : ℕ) : Function.Surjective (redClass x j) := by
  intro v
  obtain ⟨z,rfl⟩ := (HUniversal.projectBij j x).2 v
  let K := complex ℤ ℤ (TopCat.of X)
  let L := K.sc' (j+2) (j+1) j
  let e := K.extendHomologyIso (degreeEmbedding 0) (j := j+1)
    (j' := ((j+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
    ShortComplex.homologyMapIso (K.isoSc' (j+2) (j+1) j (by simp) (by simp))
  obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).surjective z
  obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso L.moduleCatHomologyIso.inv).surjective v
  obtain ⟨c,rfl⟩ := (LinearMap.range L.moduleCatToCycles).mkQ_surjective w
  exact ⟨c,rfl⟩

lemma redPush {x : X} {y : Y} (k : PointedMap X Y x y) (a : cyclesAt X r)
    (z : cyclesAt Y r) (he : push k.map (r+1) a.val = z.val) :
    redClass y r z = homologyMap (chain k) ((r+1 : ℕ) : ℤ) (redClass x r a) := by
  obtain ⟨v,hv,ev⟩ := cycle_bridge x a
  obtain ⟨w,hw,ew⟩ := cycle_bridge y z
  rw [← ev,← ew,← HUniversal.projectNat]
  apply congrArg (project r y)
  symm
  apply map_cycle ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom k.map))
  erw [hv,hw,raw_push (n := r+1) k.map a.val,he]

lemma functional (hJ : Laws S J) (x : X) (a : Form P X (r+1))
    (ha : (Alg P X).d a.val = 0) :
    ∃ l : RH x r →ₗ[ℤ] ℚ, ∀ c : cyclesAt X r,
      l (redClass x r c) = integrate P J a c.val := by
  apply extendAlong (redClass x r) ((integrate P J a).comp (cyclesAt X r).subtype)
  intro c hc
  obtain ⟨D,hD⟩ := (redClass_zero x c).mp hc
  change integrate P J a c.val = 0
  rw [← hD,← stokes_chain P J hJ a 0 ha,integrate_zero]

lemma primitive (hJ : Laws S J) (a : Form P X (r+1))
    (ha : (Alg P X).d a.val = 0)
    (hz : ∀ c : cyclesAt X r, integrate P J a c.val = 0) :
    ∃ z : Form P X r, (Alg P X).d z.val = a.val := by
  obtain ⟨l,hl⟩ := extendAlong (boundary ℤ ℤ (TopCat.of X) r) (integrate P J a)
    (fun c hc => hz ⟨c,hc⟩)
  exact exact_cochain P J hJ a ha l (fun c => (hl c).symm)

lemma realizePeriods (rep : C3_6.Spec.representability.{0})
    (compare : ∀ (h k : Hure.{0}), HUniversal.Spec.normalized h → HUniversal.Spec.normalized k →
      ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X),
        ∃ m : ℤ, ∀ t, h r X x t = m • k r X x t)
    (hJ : Laws S J) [CWStructure X] [CWStructure Y] [PathConnectedSpace Y]
    (x : X) (hx : x ∈ skeleton X 0) (M : Model ℚ r Y)
    (h : Hure.{0}) (hn : HUniversal.Spec.normalized h)
    (b : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ)) (hb : b () = LinearMap.id)
    (a : Unit → Form P Y (r+1)) (ha : dual P J b h M a) (l : RH x r →ₗ[ℤ] ℚ) :
    ∃ k : PointedMap X Y x M.point, ∀ c : cyclesAt X r,
      integrate P J (res P k.map _ (a ())) c.val = l (redClass x r c) := by
  obtain ⟨h₀,h₀n,R⟩ := rep
  obtain ⟨_,⟨u,hu,_,hr⟩,_⟩ := R ℚ r Y M
  obtain ⟨m,hm⟩ := compare h h₀ hn h₀n Y M.point
  obtain ⟨L,hL⟩ := functional P J hJ M.point (a ()) (ha ()).1
  have eval (t : HPi.Spec.positivePi r Y M.point) :
      L (h r Y M.point t) = (M.label t).toAdd := by
    obtain ⟨c,hc,he⟩ := hure_cycle h hn M.point t
    have eq := (ha ()).2 t c ⟨hc,he⟩
    rw [hb,LinearMap.id_apply] at eq
    exact (congrArg L (show redClass M.point r ⟨c,hc⟩ = _ from he)).symm.trans
      ((hL _).trans eq)
  have nz : (m : ℚ) ≠ 0 := by
    intro e
    have ez : m = 0 := by exact_mod_cast e
    have hv := eval (M.label.symm (Multiplicative.ofAdd 1))
    rw [hm,ez,zero_smul,map_zero,M.label.apply_symm_apply] at hv
    exact zero_ne_one hv
  have pair (z : RH M.point r) :
      (m : ℚ) * L z = evaluation ℤ ℚ (red M.point) _ u z := by
    obtain ⟨k,kn,hk⟩ := HUniversal.comparison.{0,0}
    obtain ⟨s,hs⟩ := compare k h₀ kn h₀n Y M.point
    obtain ⟨t,rfl⟩ := (hk ℚ r Y M).2.1.2 z
    rw [hs,map_zsmul,map_zsmul,hu]
    have eq := eval t
    rw [hm,map_zsmul,zsmul_eq_mul] at eq
    rw [zsmul_eq_mul,zsmul_eq_mul,mul_left_comm,eq]
  obtain ⟨d,hd⟩ := realizeFunctional x r ((m : ℚ) • l)
  obtain ⟨k,hk⟩ := (hr.1 X x hx).1.1 d
  refine ⟨k,fun c => ?_⟩
  let z : cyclesAt Y r := ⟨push k.map _ c.val,by
    rw [LinearMap.mem_ker,push_boundary,show boundary ℤ ℤ _ _ c.val = 0 from c.property,map_zero]⟩
  rw [integrate_pull]
  change integrate P J (a ()) z.val = _
  rw [← hL z,redPush k c z rfl]
  apply mul_left_cancel₀ nz
  rw [pair]
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℚ ℚ
    (chain k) LinearMap.id ((r+1 : ℕ) : ℤ) u (redClass x r c)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id,LinearMap.id_apply] at he
  change evaluation ℤ ℚ _ _ (C3_6.Spec.pull k u) _ = _ at he
  change C3_6.Spec.pull k u = d at hk
  rw [hk,hd] at he
  exact he.symm

open DeRham Layers Compare HEMInduct
open scoped Simplicial
lemma scalarConnected [PathConnectedSpace X] (x : X) (a : Form P X 0)
    (ha : (Alg P X).d a.val = 0) : ∃ q : ℚ, a.val = q • (1 : Alg P X) := by
  let f := ContinuousMap.const X x
  let z := res P f 0 a - a
  have hz : (Alg P X).d z.val = 0 := by
    change (Alg P X).d ((pull P f).toAlgHom a.val - a.val) = 0
    rw [map_sub,← (pull P f).chain,ha,map_zero,sub_self]
  obtain ⟨J,hJ⟩ := (DeRham.comparisonTheorem P).1
  obtain ⟨F,_,hF,_,_,_,_,_,_,h⟩ := (DeRham.comparisonTheorem P).2 J hJ
  have h0 : values P F 0 z = 0 := by
    rw [← co_int P J z F (hF _ _ z)]
    funext s
    let y : X := simplexEquiv (TopCat.of X) 0 s default
    let g := ContinuousMap.const X y
    let p := PathConnectedSpace.somePath y x
    let H : ContinuousMap.Homotopy g f :=
      ⟨⟨fun t => p t.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
    obtain ⟨v,hv⟩ := HHirschDisk.homotopy_diff P H a ha
    have e : res P f 0 a = res P g 0 a := by
      apply Subtype.ext
      apply sub_eq_zero.mp
      have en := HHirschDisk.zero_proj_d (Alg P X) v
      rw [hv,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _
        (sub_mem ((pull P f).graded a.property) ((pull P g).graded a.property))] at en
      exact en
    have eg : (TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋0⦌) s = s := by
      apply (simplexEquiv (TopCat.of X) 0).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      exact ContinuousMap.ext fun t => congrArg (simplexEquiv (TopCat.of X) 0 s)
        (Subsingleton.elim default t)
    change integrate P J z (Finsupp.single s 1) = 0
    unfold z
    rw [HHirschDisk.integrate_sub,e,integrate_pull]
    change integrate P J a (Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op ⦋0⦌)) (Finsupp.single s 1)) - _ = 0
    rw [Finsupp.mapDomain_single,eg,sub_self]
  have he := (h _ (absSub (sing X))).1.1 z (restrictEmpty P _ z) (Subtype.ext hz) h0
  obtain ⟨q,hq⟩ := constant_scalar P x a ha
  exact ⟨q,(congrArg Subtype.val (sub_eq_zero.mp he)).symm.trans hq⟩

lemma int_smul (q : ℚ) (a : Form P X r) (c : Cn X r) :
    integrate P J (q • a) c = q * integrate P J a c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,h,k,map_add,mul_add]
  | single s m =>
    rw [integrate_single,integrate_single]
    simp [map_smul,mul_left_comm]

lemma sphereBasis (hJ : Laws S J) [PathConnectedSpace (Sn (r+1))]
    (x : Sn (r+1)) (a : Form P (Sn (r+1)) (r+1))
    (ha : (Alg P _).d a.val = 0) (hf : Spec.Fundamental P J x a) :
    let A := Alg P (Sn (r+1))
    let v := Ideal.Quotient.mk A.boundaries ⟨a.val,ha⟩
    Function.Bijective (fun q : ℚ × ℚ => q.1 • (1 : A.Cohomology) + q.2 • v) := by
  intro A v
  obtain ⟨e,c,hc,h1⟩ := hf
  let π := Ideal.Quotient.mkₐ ℚ A.boundaries
  let u : A.cycles := ⟨a.val,ha⟩
  have nv : v ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp h : ∃ z, A.d z = a.val)
    let t : Form P _ r := DirectSum.decompose A.grade z r
    have ht : A.d t.val = a.val := by
      change A.d (GradedAlgebra.proj A.grade r z) = _
      rw [HHirschDisk.graded_d,hz,GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same _ a.property]
    rw [stokes_chain P J hJ t a ht,hc.choose,map_zero] at h1
    exact zero_ne_one h1
  constructor
  · rintro ⟨s,t⟩ ⟨i,j⟩ he
    change s • (1:A.Cohomology) + t • π u = i • (1:A.Cohomology) + j • π u at he
    have hs : s = i := by
      rw [← map_one π,← map_smul,← map_smul,← map_smul,← map_smul,← map_add,← map_add] at he
      obtain ⟨z,hz⟩ := Ideal.Quotient.eq.mp he
      change A.d z = (s • (1:A) + t • a.val) - (i • (1:A) + j • a.val) at hz
      obtain ⟨ε,ed,ew⟩ := aug P C5_12.contraction x
      have h := ed z
      rw [hz,map_sub,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
        map_one,ew r _ a.property] at h
      simpa [sub_eq_zero] using h
    subst i
    have h : (t-j) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel he)
    refine Prod.ext rfl (sub_eq_zero.mp ?_)
    by_contra hn
    apply nv
    exact (inv_smul_smul₀ hn v).symm.trans (by rw [h,smul_zero])
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  suffices ∃ (s t : ℚ) (b : A), z.val = (s • (1:A) + t • a.val) + A.d b by
    obtain ⟨s,t,b,hb⟩ := this
    refine ⟨(s,t),?_⟩
    symm
    change π z = s • (1:A.Cohomology) + t • π u
    rw [← map_one π,← map_smul,← map_smul,← map_add]
    apply Ideal.Quotient.eq.mpr
    refine ⟨b,?_⟩
    change A.d b = z.val - (s • (1:A) + t • a.val)
    rw [hb,add_sub_cancel_left]
  refine HHirschDisk.cycle_induction A
    (fun w => ∃ (s t : ℚ) (b : A), w = (s • (1:A) + t • a.val) + A.d b)
    ⟨0,0,0,by simp⟩ ?_ ?_ z.val z.property
  · rintro _ _ ⟨s,t,b,rfl⟩ ⟨i,j,d,rfl⟩
    exact ⟨s+i,t+j,b+d,by rw [add_smul,add_smul,map_add]; abel⟩
  intro i w dw
  cases i with
  | zero =>
    obtain ⟨s,hs⟩ := scalarConnected P x w dw
    exact ⟨s,0,0,by simpa using hs⟩
  | succ i =>
    obtain ⟨l,hl⟩ := functional P J hJ x w dw
    by_cases hi : i = r
    · subst i
      let t := l (e.symm 1)
      obtain ⟨L,hL⟩ := functional P J hJ x a ha
      have one : L (e.symm 1) = 1 := by
        obtain ⟨hc,ec⟩ := hc
        exact (congrArg L (show redClass x r ⟨c,hc⟩ = _ from ec)).symm.trans
          ((hL _).trans h1)
      have diff : A.d (w - t • a).val = 0 := by
        change A.d (w.val - t • a.val) = 0
        rw [map_sub,map_smul,dw,ha,smul_zero,sub_self]
      obtain ⟨b,hb⟩ := primitive P J hJ (w - t • a) diff (by
        intro d
        rw [HHirschDisk.integrate_sub,int_smul,← hl,← hL]
        have eq : redClass x r d = e (redClass x r d) • e.symm 1 := by
          apply e.injective
          rw [map_zsmul,e.apply_symm_apply,smul_eq_mul,mul_one]
        rw [eq,map_zsmul,map_zsmul,one,zsmul_eq_mul,zsmul_eq_mul,mul_one]
        exact sub_eq_zero.mpr (mul_comm _ _))
      refine ⟨0,t,b.val,?_⟩
      change A.d b.val = w.val - t • a.val at hb
      rw [hb,zero_smul,zero_add,add_sub_cancel]
    · let := (sphereHom (r+1) i x).2 (by omega)
      obtain ⟨b,hb⟩ := primitive P J hJ w dw (fun d => by
        rw [← hl,Subsingleton.elim (redClass x i d) 0,map_zero])
      exact ⟨0,0,b.val,by simpa using hb.symm⟩
end

open HReplacements.Spec HCG.Spec HPi.Spec P202.Topology
open HCG (forgetK)
section
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {r : ℕ} {S : SimplexSystem} (P : PolynomialForms.{0} S) (J : Integral S)
    (hJ : Laws S J) (h : Hure.{0}) (hn : HUniversal.Spec.normalized h)
    (b : Module.Basis Unit ℚ (ℚ →ₗ[ℚ] ℚ)) (hb : b () = LinearMap.id)

lemma sphereLift [CWStructure Y] [PathConnectedSpace Y] [Generated (Sn (r+2))]
    (N : Model ℚ (r+r+3) Y) (k : C(B,Y)) (g : C(Sn (r+2),B)) :
    ∃ f : C(Sn (r+2),hofib k N.point), (baseMap k N.point).comp f = g := by
  let s := k.comp g
  obtain ⟨x,_,_,_,_,hc⟩ := C1_1.spheres (r+1)
  obtain ⟨L,_,hl⟩ := hc Y (s x)
  let t : PointedMap _ Y x (s x) := ⟨s,rfl⟩
  let u : PointedMap _ Y x (s x) := ⟨ContinuousMap.const _ (s x),rfl⟩
  let e : positivePi (r+1) Y (s x) ≃* positivePi (r+1) Y N.point :=
    CubeCollar.equiv (PathConnectedSpace.somePath _ _)
  obtain ⟨H⟩ := (hl.2 t u).mp (e.injective ((N.vanishes (r+1) (by omega)).elim _ _))
  let p := PathConnectedSpace.somePath (s x) N.point
  let D : ContinuousMap.Homotopy u.map (ContinuousMap.const _ N.point) :=
    ⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
  let A := H.toHomotopy.trans D
  let q : C(Sn (r+2),Paths N.point) :=
    ⟨fun z => forgetK.symm ⟨forgetK.symm ⟨fun i => A (i,z),
      A.continuous.comp (continuous_id.prodMk continuous_const)⟩,A.apply_one z⟩,by
      apply (HCGMaps.liftMap _).mpr
      apply Continuous.subtype_mk
      apply (HCGMaps.paths _).mpr
      exact A.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  exact ⟨C5_14.liftPath k N.point g q (fun z => A.apply_zero z),rfl⟩

include hJ hn hb in
lemma periods [CWStructure X] [CWStructure Y] [PathConnectedSpace Y]
    (x : X) (hx : x ∈ skeleton X 0) (M : Model ℚ r Y)
    (a : Unit → Form P Y (r+1)) (ha : dual P J b h M a) (l : RH x r →ₗ[ℤ] ℚ) :
    ∃ k : PointedMap X Y x M.point, ∀ c : cyclesAt X r,
      integrate P J (res P k.map _ (a ())) c.val = l (redClass x r c) :=
  realizePeriods P J C3_6.representability
    (fun _ _ hh hk _ _ _ y => C3_6.scale hh hk r y) hJ x hx M h hn b hb a ha l

include hJ hn hb in
lemma squareClass [CWStructure X] [CWStructure Y] [PathConnectedSpace Y]
    (x : X) (hx : x ∈ skeleton X 0) (M : Model ℚ r Y)
    (a : Unit → Form P Y (r+1)) (ha : dual P J b h M a)
    (w : Form P X (r+1)) (hw : (Alg P X).d w.val = 0) :
    ∃ (k : PointedMap X Y x M.point) (β : Form P X r),
      w.val = (pull P k.map).toAlgHom (a ()).val + (Alg P X).d β.val := by
  obtain ⟨l,hl⟩ := functional P J hJ x w hw
  obtain ⟨k,hk⟩ := periods P J hJ h hn b hb x hx M a ha l
  have hd : (Alg P X).d (w - res P k.map _ (a ())).val = 0 := by
    change (Alg P X).d (w.val - (pull P k.map).toAlgHom (a ()).val) = 0
    rw [map_sub,hw,← (pull P k.map).chain,(ha ()).1,map_zero,sub_self]
  obtain ⟨β,hβ⟩ := primitive P J hJ _ hd (fun c => by
    rw [HHirschDisk.integrate_sub,hk,hl,sub_self])
  refine ⟨k,β,?_⟩
  rw [hβ]
  exact (add_sub_cancel _ _).symm

include hJ hn hb in
lemma fundamentalMap [CWStructure B] [PathConnectedSpace B] (M : Model ℚ r B)
    (a : Unit → Form P B (r+1)) (ha : dual P J b h M a) :
    ∃ (x : Sn (r+1)) (g : C(Sn (r+1),B)), g x = M.point ∧
      Spec.Fundamental P J x (res P g _ (a ())) ∧ PathConnectedSpace (Sn (r+1)) := by
  obtain ⟨x,⟨cw,_,_,_,_,_,_,_,sk⟩,_,pc,_⟩ := HSphereConn.sphere (r+1) (by omega)
  have hx : x ∈ skeleton (Sn (r+1)) 0 := by erw [sk 0 (by omega)]; rfl
  obtain ⟨e⟩ := (sphereHom _ r x).1 rfl
  let l := (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp e.toLinearMap
  obtain ⟨g,hg⟩ := periods P J hJ h hn b hb x hx M a ha l
  obtain ⟨c,hc⟩ := redSurj x r (e.symm 1)
  refine ⟨x,g.map,g.point,⟨e,c.val,⟨c.property,hc⟩,?_⟩,pc (by omega)⟩
  rw [hg,hc]
  change (e (e.symm 1) : ℤ) = (1:ℚ)
  rw [e.apply_symm_apply,Int.cast_one]
end

lemma quasiOfBasis {T : CDGA.{u}} (f : CDGA.Hom A T) {v : A.Cohomology}
    (hv : Spec.Truncated A n v)
    (hb : Function.Bijective (fun q : ℚ × ℚ =>
      q.1 • (1 : T.Cohomology) + q.2 • f.onCohomology v)) : f.IsQuasiIso := by
  let g := fun q : ℚ × ℚ => q.1 • (1 : A.Cohomology) + q.2 • v
  have hfg : Function.Bijective (f.onCohomology ∘ g) := by
    simpa only [Function.comp_def,g,map_add,map_smul,map_one] using hb
  constructor
  · intro x y he
    obtain ⟨i,rfl⟩ := hv.2.2.2 x
    obtain ⟨j,rfl⟩ := hv.2.2.2 y
    exact congrArg g (hfg.1 he)
  · intro t
    obtain ⟨q,hq⟩ := hfg.2 t
    exact ⟨g q,hq⟩

theorem evenSphere_conditional (em : C5_15.Spec.rationalEM.{0}) : Spec.evenSphere := by
  intro S P J hJ
  obtain ⟨h,hn,st⟩ := C5_14.principalStages P J hJ
  obtain ⟨h₀,h₀n,free⟩ := em P J hJ
  refine ⟨h,hn,?_⟩
  intro b hb r hr n m B Z _ _ _ _ M N
  have fr (j : ℕ) : C5_14.Spec.FreeEM P J h b j :=
    freeChange P J b hb j (fun _ _ _ x => C3_6.scale hn h₀n j x)
      (fun b' => (free ℚ b' j).1)
  obtain ⟨pc,⟨a,ha⟩,pb⟩ := st ℚ Unit b r B M
  obtain ⟨pz,⟨c,hc⟩,ps⟩ := st ℚ Unit b (r+r+2) Z N
  let := C1_6.cwGenerated B
  have cw : ∃ (C : Type) (_ : TopologicalSpace C) (_ : CWStructure C),
      Nonempty (ContinuousMap.HomotopyEquiv C B) :=
    ⟨B,inferInstance,inferInstance,⟨ContinuousMap.HomotopyEquiv.refl B⟩⟩
  let v : (Alg P B).cycles := ⟨(a ()).val,(ha ()).1⟩
  have calcB : HEMInduct.Spec.Calculation (Alg P B) n (cl (Alg P B) v) := by
    obtain ⟨_,_,_,E,G,_,_,_,_,hg,_⟩ := pb (fr r) B cw (ContinuousMap.id B) a ha a
      (fun i => ⟨0,by
        change _ = _ + (Alg P B).d 0
        rw [map_zero,add_zero]
        exact ((C5_11.spaceLaws P).1 _ _).symm⟩)
    obtain ⟨ε,ed,ew⟩ := aug P C5_12.contraction M.point
    exact calculation E (transfer G hg (contract_simple P _ (path_contract M.point)))
      (ha ()).1 ε ed (ew (r+1) _ (a ()).property)
      (nonexact P G (forgetK.symm ⟨constantPath _ M.point,rfl⟩))
  let ω : Unit → Form P B (m+1) := fun _ => ⟨v.val * v.val,by
    rw [show m+1 = (r+2)+(r+2) by unfold m; omega]
    exact SetLike.mul_mem_graded (a ()).property (a ()).property⟩
  obtain ⟨k,β,eq⟩ := squareClass P J hJ h hn b hb M.point M.vertex N c hc (ω ())
    (show (Alg P B).d (v.val * v.val) = 0 from (v*v).property)
  obtain ⟨p,q,s,D,F,z,hp,_,_,hf,extF,_,lab⟩ :=
    ps (fr _) B cw k.map c hc ω (fun | () => ⟨β,eq⟩)
  have ep : p = baseMap k.map N.point := ContinuousMap.ext hp
  have tr := transferTruncated F hf (truncatedModel D
    (show Odd (r+r+3) from ⟨r+1,by omega⟩) hr v (a ()).property rfl calcB)
  have ee : F.onCohomology (D.l.onCohomology (cl (Alg P B) v)) =
      (pull P p).onCohomology (cl (Alg P B) v) :=
    congrArg (cl (Alg P (hofib k.map N.point))) (show F.onCycles (D.l.onCycles v) = (pull P p).onCycles v from
      Subtype.ext (extF _))
  rw [ee] at tr
  refine ⟨pc,pz,a,c,ha,hc,k,β,ω,rfl,eq,p,D,F,hp,hf,extF,tr,?_⟩
  obtain ⟨x,g,gx,fund,pcS⟩ := fundamentalMap P J hJ h hn b hb M a ha
  obtain ⟨f,ef⟩ := sphereLift N k.map g
  rw [← ep] at ef
  refine ⟨x,g,f,gx,ef,fund,?_,?_⟩
  · obtain ⟨T,_,_,_,R,i,_,hi,_⟩ := (lab (p (f x))).1
    have sp : C1_5.Spec.IsSerreFibration p := by
      rw [ep]
      exact fun j => C5_14.baseFib k.map N.point _
    exact groupsOfFiber C1_8.sequence HCGMaps.weak M R p sp (f x) i hi
  · apply quasiOfBasis (pull P f) tr
    have hd : (Alg P (Sn (r+2))).d (res P g _ (a ())).val = 0 := by
      change (Alg P (Sn (r+2))).d ((pull P g).toAlgHom (a ()).val) = 0
      rw [← (pull P g).chain,(ha ()).1,map_zero]
    have ec : (pull P f).onCohomology ((pull P p).onCohomology (cl (Alg P B) v)) =
        cl (Alg P (Sn (r+2))) ⟨(res P g _ (a ())).val,hd⟩ := by
      apply congrArg (cl (Alg P (Sn (r+2))))
      apply Subtype.ext
      exact (pull_comp P f p v.val).trans (by rw [ef]; rfl)
    rw [ec]
    exact sphereBasis P J hJ x _ hd fund

end JointTopology.Homotopy.HEvenSphere

theorem _root_.«JointTopology».«Homotopy».«HEvenSphere».«evenSphere» : _root_.«JointTopology».«Homotopy».«HEvenSphere».«Spec».«evenSphere» :=
  @_root_.«JointTopology».«Homotopy».«HEvenSphere».«evenSphere_conditional» (@_root_.«JointTopology».«Homotopy».«C5_15».«rationalEM».{0})
