import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPolynomialInterval

noncomputable section
namespace JointTopology.Homotopy.MinimalCompare
open PL JointTopology.Homotopy.Interval Finsupp HFreeAlgebra
universe u v w
variable {A : CDGA.{w}}

@[simp] theorem mono (i j : ℕ) (x y : A) :
    conv A (single i x) (single j y) = single (i+j) (x*y) := by simp [conv]

theorem assoc (x y z : Poly A) : conv A (conv A x y) z = conv A x (conv A y z) := by
  induction x using Finsupp.induction_linear <;> try simp_all
  induction y using Finsupp.induction_linear <;> try simp_all
  induction z using Finsupp.induction_linear <;> simp_all [mul_assoc,add_assoc]

theorem unitL (x : Poly A) : conv A (single 0 1) x = x := by
  induction x using Finsupp.induction_linear <;> simp_all

theorem unitR (x : Poly A) : conv A x (single 0 1) = x := by
  induction x using Finsupp.induction_linear <;> simp_all

theorem ends (x y : Poly A) :
    (conv A x y) 0 = x 0 * y 0 ∧ atOne A (conv A x y) = atOne A x * atOne A y := by
  induction x using Finsupp.induction_linear <;> simp_all [add_mul]
  induction y using Finsupp.induction_linear <;> simp_all [mul_add]
  case single.single i a j b => cases i <;> cases j <;> simp

theorem deriv_mul (x y : Poly A) :
    deriv A (conv A x y) = conv A (deriv A x) y + conv A x (deriv A y) := by
  induction x using Finsupp.induction_linear <;> simp_all [add_add_add_comm]
  induction y using Finsupp.induction_linear <;> simp_all [add_add_add_comm]
  case single.single i a j b =>
    cases i <;> cases j <;> simp [Nat.succ_add, add_smul]; abel

variable {i j : ℕ} {x y : Poly A}
theorem mulG (hx : Homogeneous A i x) (hy : Homogeneous A j y) :
    Homogeneous A (i+j) (conv A x y) := by
  induction hx with
  | zero => simp; exact .zero
  | add _ _ h k => simp; exact .add h k
  | mono n a ha =>
    induction hy with
    | zero => simp; exact .zero
    | add _ _ h k => simp; exact .add h k
    | mono m b hb => rw [mono]; exact .mono _ _ (SetLike.mul_mem_graded ha hb)

theorem swapG (hx : Homogeneous A i x) (hy : Homogeneous A j y) :
    conv A x y = ((-1 : ℚ)^(i*j)) • conv A y x := by
  induction hx with
  | zero => simp
  | add _ _ h k => rw [map_add, LinearMap.add_apply, map_add, smul_add,h,k]
  | mono n a ha =>
    induction hy with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,LinearMap.add_apply,smul_add,h,k]
    | mono m b hb => simp [A.comm ha hb, Nat.add_comm n m]

theorem dmul (hx : Homogeneous A i x) (y : Poly A) :
    coeffD A (conv A x y) = conv A (coeffD A x) y + ((-1 : ℚ)^i) • conv A x (coeffD A y) := by
  induction hx with
  | zero => simp
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k,smul_add]; abel
  | mono n a ha =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k,smul_add]; abel
    | single m b => simp [A.leibniz,A.parity_mem ha,single_add]

variable {a b : Form A}

theorem prodG (ha : Grade A i a) (hb : Grade A j b) :
    Grade A (i+j) (prod A i a b) := by
  refine ⟨mulG ha.1 hb.1, ?_⟩
  cases i with
  | zero =>
    simp only [prod, show a.2 = 0 from ha.2,map_zero,LinearMap.zero_apply,zero_add,pow_zero,one_smul]
    cases j with
    | zero => rw [show b.2 = 0 from hb.2,map_zero]
    | succ j => simpa using mulG ha.1 (show Homogeneous A j b.2 from hb.2)
  | succ i =>
    rw [Nat.succ_add]
    have h := mulG (show Homogeneous A i a.2 from ha.2) hb.1
    apply Homogeneous.add h
    apply Homogeneous.scale
    cases j with
    | zero => rw [show b.2 = 0 from hb.2,map_zero]; exact .zero
    | succ j => simpa only [show i.succ+j = i+j.succ by omega] using mulG ha.1 (show Homogeneous A j b.2 from hb.2)

theorem crossSign (ha : Grade A i a) (hb : Grade A j b) :
    conv A a.2 b.1 = ((-1:ℚ)^(i*j)) • ((-1:ℚ)^j) • conv A b.1 a.2 := by
  cases i with
  | zero => simp [show a.2 = 0 from ha.2]
  | succ i =>
    rw [swapG (show Homogeneous A i a.2 from ha.2) hb.1, Nat.succ_mul,
      pow_add,smul_smul,mul_assoc,← mul_pow]
    simp

theorem signTwice (i : ℕ) (x : Poly A) :
    ((-1:ℚ)^i) • ((-1:ℚ)^i) • x = x := by rw [smul_smul,← mul_pow]; simp

theorem prodComm (ha : Grade A i a) (hb : Grade A j b) :
    prod A i a b = ((-1:ℚ)^(i*j)) • prod A j b a := by
  apply Prod.ext (swapG ha.1 hb.1)
  simp only [prod, Prod.smul_snd,smul_add]
  rw [crossSign ha hb, crossSign hb ha,Nat.mul_comm j i,signTwice,add_comm]

theorem dsecond (ha : Grade A i a) (y : Poly A) :
    coeffD A (conv A a.2 y) = conv A (coeffD A a.2) y - ((-1:ℚ)^i) • conv A a.2 (coeffD A y) := by
  cases i with
  | zero => simp [show a.2 = 0 from ha.2]
  | succ i => simp [dmul (show Homogeneous A i a.2 from ha.2),pow_succ,sub_eq_add_neg]

theorem prodD (ha : Grade A i a) (b : Form A) :
    D A (prod A i a b) = prod A (i+1) (D A a) b + ((-1:ℚ)^i) • prod A i a (D A b) := by
  apply Prod.ext (dmul ha.1 b.1)
  have ds (z : Form A) : D A z = (coeffD A z.1, deriv A z.1 - coeffD A z.2) := by rw [sub_eq_add_neg]; rfl
  rw [ds, ds, ds]
  change deriv A (prod A i a b).1 - coeffD A (prod A i a b).2 = conv A (deriv A a.1 - coeffD A a.2) b.1 +
    ((-1:ℚ)^(i+1)) • conv A (coeffD A a.1) b.2 +
    ((-1:ℚ)^i) • (conv A a.2 (coeffD A b.1) + ((-1:ℚ)^i) • conv A a.1 (deriv A b.1 - coeffD A b.2))
  simp only [prod,deriv_mul,map_add,map_smul,dsecond ha,dmul ha.1,map_sub,LinearMap.sub_apply,
    pow_succ,mul_neg_one,neg_smul,smul_add,signTwice]
  abel

def op (A : CDGA) (i : ℕ) : Form A →ₗ[ℚ] Module.End ℚ (Form A) where
  toFun a :=
    { toFun := prod A i a
      map_add' := by intros; simp [prod,smul_add,add_add_add_comm]
      map_smul' := by intros; simp [prod,smul_add]; try rw [smul_comm] }
  map_add' := by
    intros
    apply LinearMap.ext
    intro z
    simp [prod,smul_add,add_add_add_comm]
  map_smul' := by
    intros
    apply LinearMap.ext
    intro z
    simp [prod,smul_add]
    try rw [smul_comm]

theorem opMul (i j : ℕ) (a b : Form A) :
    op A i a * op A j b = op A (i+j) (prod A i a b) := by
  apply LinearMap.ext
  intro z
  change prod A i a (prod A j b z) = prod A (i+j) (prod A i a b) z
  simp [prod,assoc,smul_add,smul_smul,pow_add,add_assoc]

theorem opOne : op A 0 (constForm A 1) = 1 := by
  apply LinearMap.ext
  intro z
  change prod A 0 (constForm A 1) z = z
  simp [prod,constForm,unitL]

theorem opEval (i : ℕ) (a : Form A) : op A i a (constForm A 1) = a := by
  change prod A i a (constForm A 1) = a
  simp [prod,constForm,unitR]

theorem gradeZero (i : ℕ) : Grade A i 0 := by
  refine ⟨.zero,?_⟩
  cases i
  · rfl
  · exact Homogeneous.zero

theorem gradeAdd (ha : Grade A i a) (hb : Grade A i b) : Grade A i (a+b) := by
  refine ⟨.add ha.1 hb.1,?_⟩
  cases i
  · simp [show a.2 = 0 from ha.2, show b.2 = 0 from hb.2]
  · exact Homogeneous.add ha.2 hb.2

theorem gradeSmul (ha : Grade A i a) (q : ℚ) : Grade A i (q • a) := by
  refine ⟨ha.1.scale q,?_⟩
  cases i
  · simp [show a.2 = 0 from ha.2]
  · exact Homogeneous.scale ha.2 q


theorem constG {x : A} (hx : x ∈ A.grade i) : Grade A i (constForm A x) := by
  refine ⟨.mono 0 x hx,?_⟩
  cases i
  · rfl
  · exact Homogeneous.zero

variable {B : CDGA.{u}}
def gen (m : Minimal B) (i : ℕ) := m.e.toLinearMap.comp (generator m.V i)

theorem genG (m : Minimal B) (i x) : gen m i x ∈ B.grade i :=
  (m.graded i _).mpr (gen_mem m.V i x)

theorem byGen (m : Minimal B) (P : ℕ → B → Prop)
    (zero : ∀ n, P n 0) (one : P 0 1)
    (add : ∀ n x y, P n x → P n y → P n (x+y))
    (scale : ∀ n x (q : ℚ), P n x → P n (q • x))
    (step : ∀ i j x y, y ∈ B.grade j → P j y → P (i+j) (gen m i x*y))
    {n z} (hz : z ∈ B.grade n) : P n z := by
  obtain ⟨z,rfl⟩ := m.e.surjective z
  replace hz := (m.graded n z).mp hz
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; apply zero
  | add _ _ _ _ h k => rw [map_add]; exact add _ _ _ h k
  | smul q _ _ h => rw [map_smul]; exact scale _ _ q h
  | mem z hz =>
    change Monomial m.V n z at hz
    induction hz with
    | unit => rw [map_one]; exact one
    | cons i x h ih =>
      rw [map_mul]
      exact step _ _ x _ ((m.graded _ _).mpr (Submodule.subset_span h)) ih

structure Pair (B A C : CDGA) where
  f : B →ₐ[ℚ] C
  h : B →ₗ[ℚ] Form A
  fg : ∀ {i x}, x ∈ B.grade i → f x ∈ C.grade i
  hg : ∀ {i x}, x ∈ B.grade i → Grade A i (h x)
  unit : h 1 = constForm A 1
  mul : ∀ {i x}, x ∈ B.grade i → ∀ y, h (x*y) = prod A i (h x) (h y)

variable {C : CDGA.{v}}
structure Data (m : Minimal B) (A C : CDGA) (i : ℕ) where
  f : m.V i →ₗ[ℚ] C
  h : m.V i →ₗ[ℚ] Form A
  fg : ∀ x, f x ∈ C.grade i
  hg : ∀ x, Grade A i (h x)

theorem extend (m : Minimal B) (g : ∀ i, Data m A C i) :
    ∃ p : Pair B A C, ∀ i x, p.f (gen m i x) = (g i).f x ∧ p.h (gen m i x) = (g i).h x := by
  obtain ⟨F,hF,_⟩ := universal m.V C (fun i => (g i).f)
    (fun i j x y => C.comm ((g i).fg x) ((g j).fg y))
  obtain ⟨H,hH,_⟩ := universal m.V (Module.End ℚ (Form A)) (fun i => (op A i).comp (g i).h)
    (by
      intro i j x y
      simp only [LinearMap.comp_apply,opMul,prodComm ((g i).hg x) ((g j).hg y),map_smul,Nat.add_comm j i])
  let f := F.comp m.e.symm.toAlgHom
  let t := H.comp m.e.symm.toAlgHom
  let h := (LinearMap.applyₗ (R := ℚ) (constForm A 1)).comp t.toLinearMap
  have ef (i x) : f (gen m i x) = (g i).f x := by simp [f,gen,hF]
  have et (i x) : t (gen m i x) = op A i ((g i).h x) := by simp [t,gen,hH]
  have eh (i x) : h (gen m i x) = (g i).h x := by
    change t _ _ = _
    rw [et,opEval]
  have hu : h 1 = constForm A 1 := by change t 1 _ = _; rw [map_one]; rfl
  have hm {i x} (hx : t x = op A i (h x)) (y : B) : h (x*y) = prod A i (h x) (h y) := by
    change t (x*y) _ = _
    rw [map_mul,hx]
    rfl
  have aux := @byGen _ m (fun n z => f z ∈ C.grade n ∧ Grade A n (h z) ∧ t z = op A n (h z))
    (by intro n; simp [gradeZero])
    (by rw [map_one,hu,map_one t,opOne]; exact ⟨SetLike.one_mem_graded _,constG (SetLike.one_mem_graded _),rfl⟩)
    (by
      rintro n x y ⟨a,b,c⟩ ⟨d,e,k⟩
      rw [map_add,map_add,map_add,c,k,map_add]
      exact ⟨(C.grade n).add_mem a d,gradeAdd b e,rfl⟩)
    (by
      rintro n x q ⟨a,b,c⟩
      rw [map_smul,map_smul,map_smul,c,map_smul]
      exact ⟨(C.grade n).smul_mem q a,gradeSmul b q,rfl⟩)
    (by
      rintro i j x y _ ⟨a,b,c⟩
      rw [map_mul f,map_mul t,hm (show t (gen m i x) = op A i (h (gen m i x)) by rw [eh,et]),ef,eh,et,c,opMul]
      exact ⟨SetLike.mul_mem_graded ((g i).fg x) a,prodG ((g i).hg x) b,rfl⟩)
  exact ⟨⟨f,h,fun hx => (aux hx).1,fun hx => (aux hx).2.1,hu,fun hx => hm (aux hx).2.2⟩,
    fun i x => ⟨ef i x,eh i x⟩⟩

open GradedAlgebra
theorem pj {z : A} (hz : z ∈ A.grade i) (n : ℕ) :
    proj A.grade n z = if i = n then z else 0 := by
  by_cases e : i = n
  · subst n; simp [DirectSum.decompose_of_mem _ hz]
  · simp [DirectSum.decompose_of_mem _ hz,e,Ne.symm e,DirectSum.of_eq_of_ne]

theorem pd (A : CDGA) (i : ℕ) (z : A) :
    A.d (proj A.grade i z) = proj A.grade (i+1) (A.d z) := by
  induction z using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add x y h k => simp only [map_add,h,k]
  | @homogeneous j x =>
    rw [pj x.property,pj (A.degree x.property)]
    by_cases e : j = i <;> simp [e]

theorem pf (g : CDGA.Hom C A) (i : ℕ) (z : C) :
    g.toAlgHom (proj C.grade i z) = proj A.grade i (g.toAlgHom z) := by
  induction z using DirectSum.Decomposition.inductionOn C.grade with
  | zero => simp
  | add x y h k => simp only [map_add,h,k]
  | @homogeneous j x =>
    rw [pj x.property,pj (g.graded x.property)]
    split <;> simp

theorem exactLift (g : CDGA.Hom C A) (hg : g.IsQuasiIso) (c : C) (a : A)
    (hc : C.d c = 0) (ha : A.d a = g.toAlgHom c) :
    ∃ y : C, C.d y = c ∧ ∃ b : A, A.d b = a - g.toAlgHom y := by
  let z : C.cycles := ⟨c,hc⟩
  have h : Ideal.Quotient.mk C.boundaries z = 0 := by
    apply hg.1
    rw [map_zero]
    change Ideal.Quotient.mk A.boundaries (g.onCycles z) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨a,ha⟩
  obtain ⟨y,dy⟩ := Ideal.Quotient.eq_zero_iff_mem.mp h
  change C.d y = c at dy
  let r : A.cycles := ⟨a - g.toAlgHom y,by
    change A.d (a - g.toAlgHom y) = 0
    rw [map_sub,ha,← g.chain,dy,sub_self]⟩
  obtain ⟨u,hu⟩ := hg.2 (Ideal.Quotient.mk A.boundaries r)
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  change Ideal.Quotient.mk A.boundaries (g.onCycles v) = _ at hu
  obtain ⟨b,hb⟩ := Ideal.Quotient.eq.mp hu.symm
  change A.d b = a - g.toAlgHom y - g.toAlgHom v.val at hb
  exact ⟨y+v.val,by rw [map_add,dy,show C.d v.val = 0 from v.property,add_zero],
    b,by rw [map_add,← sub_sub]; exact hb⟩

theorem constD (a : A) : D A (constForm A a) = constForm A (A.d a) := by
  ext <;> simp [D,constForm]

theorem ce (a : A) : evZero A (constForm A a) = a ∧ evOne A (constForm A a) = a := by
  simp [evZero,evOne,constForm]

theorem liftPath (g : CDGA.Hom C A) (hg : g.IsQuasiIso) (n : ℕ)
    (c : C) (z : Form A) (a : A)
    (gc : c ∈ C.grade (n+1+1)) (gz : Grade A (n+1+1) z) (ga : a ∈ A.grade (n+1))
    (hc : C.d c = 0) (hz : D A z = 0)
    (h0 : evZero A z = g.toAlgHom c) (h1 : evOne A z = A.d a) :
    ∃ y ∈ C.grade (n+1), ∃ p : Form A, Grade A (n+1) p ∧
      C.d y = c ∧ D A p = z ∧ evZero A p = g.toAlgHom y ∧ evOne A p = a := by
  have hk := (kernelContraction A).1 z
  rw [hz,map_zero,add_zero,h0] at hk
  have kg := (kernelContraction A).2.1 _ _ gz
  have kd := (complexLaws A).2.2.2.1 (K A z)
  rw [hk,map_sub,h1,(ce _).2] at kd
  obtain ⟨y,dy,b,db⟩ := exactLift g hg c (a - evOne A (K A z)) hc
    (by rw [map_sub,← kd]; abel)
  let Y := proj C.grade (n+1) y
  let t : Form A := (single 1 (proj A.grade n b),0)
  have yg : Y ∈ C.grade (n+1) := (DirectSum.decompose C.grade y (n+1)).property
  have tg : Grade A n t := by
    refine ⟨.mono 1 _ (DirectSum.decompose A.grade b n).property,?_⟩
    cases n
    · rfl
    · exact Homogeneous.zero
  have t0 : evZero A t = 0 := by simp [t,evZero]
  have t1 : evOne A t = proj A.grade n b := by simp [t,evOne]
  have yd : C.d Y = c := by unfold Y; rw [pd,dy,pj gc,ite_eq_left rfl]
  refine ⟨Y,yg,K A z + constForm A (g.toAlgHom Y) + D A t,
    gradeAdd (gradeAdd kg (constG (g.graded yg))) ((complexLaws A).2.1 _ _ tg), yd, ?_, ?_, ?_⟩
  · rw [map_add,map_add,hk,constD,← g.chain,yd,(complexLaws A).1]; abel
  · rw [map_add,map_add,(kernelContraction A).2.2.2.1,(ce _).1,
      (complexLaws A).2.2.1,t0,map_zero,zero_add,add_zero]
  · rw [map_add,map_add,(ce _).2,(complexLaws A).2.2.2.1,t1,pd,db,map_sub,map_sub,
      pj ga,ite_eq_left rfl,pj ((complexLaws A).2.2.2.2 _ _ kg).2,ite_eq_left rfl,← pf]
    unfold Y
    abel

structure ClosedUnder (P : B → Prop) : Prop where
  zero : P 0
  one : P 1
  add : ∀ x y, P x → P y → P (x+y)
  scale : ∀ x (q : ℚ), P x → P (q • x)
  mul : ∀ {i x}, x ∈ B.grade i → ∀ y, P x → P y → P (x*y)

theorem propagate {P : B → Prop} (hp : ClosedUnder P) (m : Minimal B) (k : ℕ)
    (h : ∀ i, i < k → ∀ x, P (gen m i x)) {n z} (hz : z ∈ B.grade n) (hn : n < k) : P z :=
  byGen m (fun j y => j < k → P y) (fun _ _ => hp.zero) (fun _ => hp.one)
    (fun _ x y a b e => hp.add x y (a e) (b e))
    (fun _ x q a e => hp.scale x q (a e))
    (fun i j x y _ a e => hp.mul (genG m i x) y (h i (by omega) x) (a (by omega))) hz hn

theorem propagateD {P : B → Prop} (hp : ClosedUnder P) (m : Minimal B) (k : ℕ)
    (h : ∀ i, i < k → ∀ x, P (gen m i x)) (x : m.V k) : P (B.d (gen m k x)) := by
  have hd := m.decomposable k x
  change P (B.d (m.e (generator m.V k x)))
  generalize B.d (m.e (generator m.V k x)) = z at hd ⊢
  induction hd using Submodule.span_induction with
  | zero => exact hp.zero
  | add x y _ _ a b => exact hp.add x y a b
  | smul q x _ a => exact hp.scale x q a
  | mem z hz =>
    obtain ⟨i,j,hi,hj,e,a,ha,b,hb,rfl⟩ := hz
    exact hp.mul ha b (propagate hp m k h ha (by omega)) (propagate hp m k h hb (by omega))

variable (r : CDGA.Hom B A) (g : CDGA.Hom C A)
def Good (p : Pair B A C) (x : B) : Prop :=
  C.d (p.f x) = p.f (B.d x) ∧ D A (p.h x) = p.h (B.d x) ∧
  evZero A (p.h x) = g.toAlgHom (p.f x) ∧ evOne A (p.h x) = r.toAlgHom x

theorem goodClosed (p : Pair B A C) : ClosedUnder (Good r g p) where
  zero := by simp [Good]
  one := by
    unfold Good
    rw [map_one p.f,p.unit,B.d_one,map_zero,map_zero,C.d_one,constD,A.d_one,map_zero,
      (ce _).1,(ce _).2,map_one,map_one]
    simp
  add := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,l,k⟩
    simp only [Good,map_add,a,b,c,d,e,f,l,k,and_self]
  scale := by
    rintro x q ⟨a,b,c,d⟩
    simp only [Good,map_smul,a,b,c,d,and_self]
  mul := by
    rintro i x hx y ⟨a,b,c,d⟩ ⟨e,f,l,k⟩
    unfold Good
    rw [map_mul p.f,p.mul hx,B.leibniz,B.parity_mem hx,smul_mul_assoc,
      map_add,map_smul,map_mul p.f,map_mul p.f,map_add,map_smul,
      p.mul (B.degree hx),p.mul hx,C.leibniz,C.parity_mem (p.fg hx),smul_mul_assoc,
      prodD (p.hg hx),a,b,e,f,map_mul g.toAlgHom,map_mul r.toAlgHom,← c,← l,← d,← k]
    exact ⟨rfl,rfl,(ends (p.h x).1 (p.h y).1).1,(ends (p.h x).1 (p.h y).1).2⟩

theorem equalClosed (p q : Pair B A C) :
    ClosedUnder (fun x => p.f x = q.f x ∧ p.h x = q.h x) where
  zero := by simp
  one := by simp [p.unit,q.unit]
  add := by rintro x y ⟨a,b⟩ ⟨c,d⟩; simp [a,b,c,d]
  scale := by rintro x s ⟨a,b⟩; simp [a,b]
  mul := by rintro i x hx y ⟨a,b⟩ ⟨c,d⟩; simp [p.mul hx,q.mul hx,a,b,c,d]

variable (m : Minimal B)

def Fits (p : Pair B A C) (k : ℕ) : Prop := ∀ i, i < k → ∀ x, Good r g p (gen m i x)

def Same (p q : Pair B A C) (k : ℕ) : Prop :=
  ∀ i, i < k → ∀ x, p.f (gen m i x) = q.f (gen m i x) ∧ p.h (gen m i x) = q.h (gen m i x)

theorem transfer {p q : Pair B A C} {k} (hp : Fits r g m p k) (e : Same m q p k) :
    Fits r g m q k := by
  intro i hi x
  obtain ⟨a,b⟩ := e i hi x
  obtain ⟨c,d⟩ := propagateD (equalClosed q p) m i (fun j hj => e j (by omega)) x
  unfold Good
  rw [a,b,c,d]
  exact hp i hi x

def restrict (p : Pair B A C) (i : ℕ) : Data m A C i where
  f := p.f.toLinearMap.comp (gen m i)
  h := p.h.comp (gen m i)
  fg x := p.fg (genG m i x)
  hg x := p.hg (genG m i x)

theorem advance (hg : g.IsQuasiIso) (k : ℕ) (p : Pair B A C) (hp : Fits r g m p k) :
    ∃ q : Pair B A C, Fits r g m q (k+1) ∧ Same m q p k := by
  classical
  cases k with
  | zero =>
    refine ⟨p,?_,fun i hi => False.elim (by omega)⟩
    intro i hi x
    have := m.low i (by omega)
    rw [Subsingleton.elim x 0,map_zero]
    exact (goodClosed r g p).zero
  | succ n =>
    let L := Module.Free.chooseBasis ℚ (m.V (n+1))
    have solve (j : Module.Free.ChooseBasisIndex ℚ (m.V (n+1))) := by
      let x := gen m (n+1) (L j)
      have hx : x ∈ B.grade (n+1) := genG m _ _
      obtain ⟨a,b,c,d⟩ := propagateD (goodClosed r g p) m (n+1) hp (L j)
      rw [B.square,map_zero] at a b
      rw [r.chain] at d
      exact liftPath g hg n (p.f (B.d x)) (p.h (B.d x)) (r.toAlgHom x)
        (p.fg (B.degree hx)) (p.hg (B.degree hx)) (r.graded hx) a b c d
    choose y gy z gz dy dz z0 z1 using solve
    let F := L.constr ℚ y
    let H := L.constr ℚ z
    have span (x : m.V (n+1)) : x ∈ Submodule.span ℚ (Set.range L) := by
      rw [L.span_eq]; trivial
    have gr (x : m.V (n+1)) : F x ∈ C.grade (n+1) ∧ Grade A (n+1) (H x) := by
      induction span x using Submodule.span_induction with
      | zero => simp [gradeZero]
      | mem x h =>
        obtain ⟨j,rfl⟩ := h
        simpa [F,H] using And.intro (gy j) (gz j)
      | add x y _ _ a b =>
        rw [map_add,map_add]
        exact ⟨(C.grade _).add_mem a.1 b.1,gradeAdd a.2 b.2⟩
      | smul q x _ a =>
        rw [map_smul,map_smul]
        exact ⟨(C.grade _).smul_mem q a.1,gradeSmul a.2 q⟩
    let new : Data m A C (n+1) := ⟨F,H,fun x => (gr x).1,fun x => (gr x).2⟩
    obtain ⟨q,hq⟩ := extend m (Function.update (restrict m p) (n+1) new)
    have e : Same m q p (n+1) := by
      intro i hi x
      specialize hq i x
      rw [Function.update_of_ne hi.ne] at hq
      exact hq
    refine ⟨q,?_,e⟩
    intro i hi x
    by_cases lt : i < n+1
    · exact transfer r g m hp e i lt x
    obtain rfl : i = n+1 := by omega
    induction span x using Submodule.span_induction with
    | zero => rw [map_zero]; exact (goodClosed r g q).zero
    | add x y _ _ a b => rw [map_add]; exact (goodClosed r g q).add _ _ a b
    | smul s x _ a => rw [map_smul]; exact (goodClosed r g q).scale _ _ a
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      specialize hq (n+1) (L j)
      rw [Function.update_self] at hq
      change q.f _ = F (L j) ∧ q.h _ = H (L j) at hq
      simp only [F,H,Module.Basis.constr_basis] at hq
      obtain ⟨a,b⟩ := propagateD (equalClosed q p) m (n+1) e (L j)
      unfold Good
      rw [hq.1,hq.2,a,b]
      exact ⟨dy j,dz j,z0 j,z1 j⟩

include m in
theorem liftAll (hg : g.IsQuasiIso) : ∃ p : Pair B A C, ∀ x, Good r g p x := by
  classical
  obtain ⟨base,_⟩ := extend m (A := A) (C := C) (fun i =>
    ⟨0,0,fun _ => (C.grade i).zero_mem,fun _ => gradeZero i⟩)
  let Stage := fun n => {p : Pair B A C // Fits r g m p n}
  let next := fun n (s : Stage n) => advance r g m hg n s.val s.property
  let seq : ∀ n, Stage n := Nat.rec (motive := Stage)
    ⟨base,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    (fun n s => ⟨(next n s).choose,(next n s).choose_spec.1⟩)
  have step (n) : Same m (seq (n+1)).val (seq n).val n :=
    (next n (seq n)).choose_spec.2
  have stable (i n : ℕ) (hi : i < n) (x : m.V i) :
      (seq (i+1)).val.f (gen m i x) = (seq n).val.f (gen m i x) ∧
      (seq (i+1)).val.h (gen m i x) = (seq n).val.h (gen m i x) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases lt : i < n
      · obtain ⟨a,b⟩ := step n i lt x
        rw [a,b]
        exact ih lt
      · obtain rfl : i = n := by omega
        exact ⟨rfl,rfl⟩
  obtain ⟨p,ep⟩ := extend m (fun i => restrict m (seq (i+1)).val i)
  have all (n : ℕ) : Fits r g m p n := by
    apply transfer r g m (seq n).property
    intro i hi x
    obtain ⟨a,b⟩ := ep i x
    rw [a,b]
    exact stable i n hi x
  refine ⟨p,?_⟩
  intro x
  induction x using DirectSum.Decomposition.inductionOn B.grade with
  | zero => exact (goodClosed r g p).zero
  | add x y hx hy => exact (goodClosed r g p).add x y hx hy
  | @homogeneous n z =>
    exact propagate (goodClosed r g p) m (n+1) (all _) z.property (by omega)

theorem induced (p : Pair B A C) (hp : ∀ x, Good r g p x)
    (f : CDGA.Hom B C) (hf : f.toAlgHom = p.f) (x : B.Cohomology) :
    r.onCohomology x = g.onCohomology (f.onCohomology x) := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk A.boundaries (r.onCycles z) =
    Ideal.Quotient.mk A.boundaries (g.onCycles (f.onCycles z))
  apply Ideal.Quotient.eq.mpr
  refine ⟨H A (p.h z.val),?_⟩
  change A.d _ = r.toAlgHom z.val - g.toAlgHom (f.toAlgHom z.val)
  obtain ⟨_,a,b,c⟩ := hp z.val
  have h := (endpointHomotopy A).1 (p.h z.val)
  rw [a,show B.d z.val = 0 from z.property,map_zero,map_zero,add_zero,b,c] at h
  rw [hf]
  exact h

theorem comparison : Comparison.{u,v,w} := by
  intro A M N
  obtain ⟨p,hp⟩ := liftAll M.map N.map M.minimal N.quasi
  let f : CDGA.Hom M.source N.source :=
    { toAlgHom := p.f
      graded := fun h => p.fg h
      chain := fun x => (hp x).1.symm }
  refine ⟨f,?_,p.h,p.unit,fun _ _ hx => p.hg hx,fun _ _ hx => p.mul hx,
    fun x => (hp x).2.1.symm,fun x => (hp x).2.2.1,fun x => (hp x).2.2.2⟩
  have e := induced M.map N.map p hp f rfl
  constructor
  · intro x y h
    apply M.quasi.1
    rw [e,e y,h]
  · intro y
    obtain ⟨x,hx⟩ := M.quasi.2 (N.map.onCohomology y)
    exact ⟨x,N.quasi.1 ((e x).symm.trans hx)⟩

end JointTopology.Homotopy.MinimalCompare
