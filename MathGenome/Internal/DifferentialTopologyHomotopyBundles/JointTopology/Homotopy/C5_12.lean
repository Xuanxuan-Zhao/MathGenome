import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFormExtend
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPolynomialInterval

noncomputable section
namespace JointTopology.Homotopy.C5_12
open PL HFreeAlgebra C5_11 Finsupp
open JointTopology.Homotopy.Interval hiding D

variable (A : CDGA.{0})
abbrev EndF := Module.End ℚ (Form A)
def L (k : ℕ) (a : A) : Module.End ℚ (Poly A) :=
  lsum ℚ fun n => (lsingle (n+k)).comp (LinearMap.mulLeft ℚ a)

@[simp] theorem Lsingle (k n) (a b : A) :
    L A k a (single n b) = single (n+k) (a*b) := by simp [L]

theorem Lmul (k j) (a b : A) (p : Poly A) :
    L A k a (L A j b p) = L A (j+k) (a*b) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | single n x => simp [mul_assoc,Nat.add_assoc]

theorem Ladd (k) (a b : A) (p : Poly A) :
    L A k (a+b) p = L A k a p + L A k b p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp only [map_add,h,g]; abel
  | single n x => simp [add_mul,single_add]

theorem Lscale (k) (a : A) (q : ℚ) (p : Poly A) :
    L A k (q • a) p = q • L A k a p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h,g,smul_add]
  | single n x => simp [smul_single]

def X (a : A) : EndF A := (L A 1 a).prodMap (L A 1 a)
def Y (a : A) : EndF A :=
  ((L A 1 (A.d a)).comp (LinearMap.fst ..)).prod
    ((L A 0 a).coprod (-(L A 1 (A.d a))))

@[simp] theorem Xapp (a : A) (z : Form A) :
    X A a z = (L A 1 a z.1,L A 1 a z.2) := rfl
@[simp] theorem Yapp (a : A) (z : Form A) :
    Y A a z = (L A 1 (A.d a) z.1,L A 0 a z.1 + -(L A 1 (A.d a) z.2)) := rfl

def XL : A →ₗ[ℚ] EndF A where
  toFun := X A
  map_add' := by intros; apply LinearMap.ext; intro; simp [Ladd]
  map_smul' := by intros; apply LinearMap.ext; intro; simp [Lscale]
def YL : A →ₗ[ℚ] EndF A where
  toFun := Y A
  map_add' := by intros; apply LinearMap.ext; intro; simp [Ladd]; abel
  map_smul' := by intros; apply LinearMap.ext; intro; simp [Lscale,smul_add]

variable {A} {a b : A}
theorem central (ha : a ∈ A.grade 0) {i} (hb : b ∈ A.grade i) : a*b = b*a := by
  simpa using A.comm ha hb

theorem XX (ha : a ∈ A.grade 0) (hb : b ∈ A.grade 0) :
    X A a * X A b = X A b * X A a := by
  apply LinearMap.ext; intro z; simp [Lmul,central ha hb]
theorem XY (ha : a ∈ A.grade 0) (hb : b ∈ A.grade 0) :
    X A a * Y A b = Y A b * X A a := by
  apply LinearMap.ext; intro z; simp [Lmul,central ha hb,central ha (A.degree hb)]
theorem YY (ha : a ∈ A.grade 0) (hb : b ∈ A.grade 0) :
    Y A a * Y A b = -(Y A b * Y A a) := by
  have e : A.d a * A.d b = -(A.d b * A.d a) := by
    simpa using A.comm (A.degree ha) (A.degree hb)
  have neg (k) (x : A) (p : Poly A) : L A k (-x) p = -L A k x p := by
    simpa using Lscale A k x (-1) p
  apply LinearMap.ext; intro z
  simp [Lmul,central ha (A.degree hb),central hb (A.degree ha),e,neg]
  abel

theorem DX (ha : a ∈ A.grade 0) (z : Form A) :
    Interval.D A (X A a z) = Y A a z + X A a (Interval.D A z) := by
  have c (p : Poly A) : coeffD A (L A 1 a p) =
      L A 1 (A.d a) p + L A 1 a (coeffD A p) := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h g => simp only [map_add,h,g]; abel
    | single n x => simp [A.leibniz,A.parity_mem ha,single_add]
  have t (p : Poly A) : deriv A (L A 1 a p) =
      L A 0 a p + L A 1 a (deriv A p) := by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h g => simp only [map_add,h,g]; abel
    | single n x => cases n <;> simp [add_smul,add_comm]
  apply Prod.ext <;> simp [Interval.D,c,t] ; abel

theorem DY (ha : a ∈ A.grade 0) (z : Form A) :
    Interval.D A (Y A a z) = -Y A a (Interval.D A z) := by
  have h := congrArg (Interval.D A) (DX ha z)
  rw [(complexLaws A).1, map_add, DX ha, (complexLaws A).1, map_zero,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem gradeAdd {i} {z w : Form A} (h : Grade A i z) (g : Grade A i w) :
    Grade A i (z+w) := by
  refine ⟨h.1.add g.1,?_⟩
  cases i with
  | zero => change z.2 + w.2 = 0; rw [show z.2 = 0 from h.2,zero_add]; exact g.2
  | succ i => exact Homogeneous.add h.2 g.2

theorem gradeScale {i} {z : Form A} (h : Grade A i z) (q : ℚ) :
    Grade A i (q • z) := by
  refine ⟨h.1.scale q,?_⟩
  cases i with
  | zero => change q • z.2 = 0; rw [show z.2 = 0 from h.2,smul_zero]
  | succ i => exact Homogeneous.scale h.2 q

theorem gradeX (ha : a ∈ A.grade 0) {i} {z : Form A} (h : Grade A i z) :
    Grade A i (X A a z) := by
  have aux {j p} (hp : Homogeneous A j p) : Homogeneous A j (L A 1 a p) := by
    induction hp with
    | zero => rw [map_zero]; exact .zero
    | add _ _ u v => rw [map_add]; exact u.add v
    | mono n b hb =>
      rw [Lsingle]
      exact .mono _ _ (by simpa using SetLike.mul_mem_graded ha hb)
  refine ⟨aux h.1,?_⟩
  cases i with
  | zero => change L A 1 a z.2 = 0; rw [show z.2 = 0 from h.2,map_zero]
  | succ i => exact aux h.2

theorem gradeY (ha : a ∈ A.grade 0) {i} {z : Form A} (h : Grade A i z) :
    Grade A (i+1) (Y A a z) := by
  have d := (complexLaws A).2.1
  simpa only [DX ha,HFreeAlgebra.minus_one (X A a (Interval.D A z)),add_neg_cancel_right] using gradeAdd (d _ _ (gradeX ha h))
    (gradeScale (gradeX ha (d _ _ h)) (-1))

theorem endsL (a : A) (p : Poly A) :
    L A 1 a p 0 = 0 ∧ atOne A (L A 1 a p) = a * atOne A p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h,g,mul_add]
  | single n x => simp

variable (n : ℕ)
abbrev coord (x : W n 0) : affine n := generator (W n) 0 x
theorem degC (x : W n 0) : coord n x ∈ (affine n).grade 0 := gen_mem _ _ _

def act : ∀ i, W n i →ₗ[ℚ] EndF (affine n)
  | 0 => (XL (affine n)).comp (generator (W n) 0)
  | 1 => (YL (affine n)).comp (generator (W n) 0)
  | _+2 => 0

theorem action : ∃ F : Lambda (W n) →ₐ[ℚ] EndF (affine n),
    ∀ i x, F (generator (W n) i x) = act n i x := by
  refine (lift_exists (W n) (EndF (affine n)) (act n) ?_).exists
  intro i j x y
  match i,j with
  | 0,0 => rw [pow_zero,one_smul]; exact XX (degC n x) (degC n y)
  | 0,1 => rw [pow_zero,one_smul]; exact XY (degC n x) (degC n y)
  | 1,0 => rw [pow_zero,one_smul]; exact (XY (degC n y) (degC n x)).symm
  | 1,1 =>
    apply LinearMap.ext; intro z
    rw [pow_one,LinearMap.smul_apply,HFreeAlgebra.minus_one ((act n 1 y * act n 1 x) z)]
    exact LinearMap.congr_fun (YY (degC n x) (degC n y)) z
  | _+2,_ => simp [act]
  | _,_+2 => simp [act]

theorem high (k) (x : W n (k+2)) : generator (W n) (k+2) x = 0 := by
  have e : x = 0 := by
    ext i
    have hi := i.isLt
    simp at hi
  rw [e,map_zero]

theorem dz (x : W n 0) :
    (affine n).d (coord n x) = generator (W n) 1 x := dg n 0 x

theorem actLaws (i) (x : W n i) (z : Form (affine n)) :
    (∀ j, Grade (affine n) j z → Grade (affine n) (i+j) (act n i x z)) ∧
    evZero (affine n) (act n i x z) = 0 ∧
    evOne (affine n) (act n i x z) = generator (W n) i x * evOne (affine n) z := by
  have aux (a : affine n) := endsL a z.1
  match i with
  | 0 =>
    refine ⟨fun j h => ?_, (aux (coord n x)).1, (aux (coord n x)).2⟩
    rw [zero_add]; exact gradeX (degC n x) h
  | 1 =>
    refine ⟨fun j h => ?_, (aux ((affine n).d (coord n x))).1, ?_⟩
    · rw [Nat.add_comm]; exact gradeY (degC n x) h
    · rw [← dz]; exact (aux _).2
  | k+2 =>
    simp only [act,LinearMap.zero_apply,map_zero,high,zero_mul,and_true]
    intro j _
    rw [Nat.add_comm (k+2)]
    exact ⟨.zero,Homogeneous.zero⟩

theorem actD (F : Lambda (W n) →ₐ[ℚ] EndF (affine n))
    (hf : ∀ i x, F (generator (W n) i x) = act n i x)
    (i) (x : W n i) (z : Form (affine n)) :
    Interval.D _ (act n i x z) =
      F (delta n i x) z + ((-1 : ℚ)^i) • act n i x (Interval.D _ z) := by
  match i with
  | 0 =>
    rw [pow_zero,one_smul,delta,hf]
    exact DX (degC n x) z
  | 1 =>
    rw [pow_one,HFreeAlgebra.minus_one (act n 1 x (Interval.D _ z)),delta,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,zero_add]
    exact DY (degC n x) z
  | k+2 => simp [act,delta]

def good (ε : affine n →ₐ[ℚ] ℚ) (f : affine n →ₗ[ℚ] Form (affine n))
    (i : ℕ) (a : affine n) : Prop :=
  Grade (affine n) i (f a) ∧
  Interval.D _ (f a) = f (D n a) ∧
  evZero _ (f a) = algebraMap ℚ (affine n) (ε a) ∧
  evOne _ (f a) = a ∧ (i ≠ 0 → ε a = 0)

set_option maxHeartbeats 800000 in
theorem pullAffine :
    ∃ (ε : affine n →ₐ[ℚ] ℚ) (f : affine n →ₗ[ℚ] Form (affine n)),
    (∀ i, ε (bary n i) = if i = 0 then 1 else 0) ∧
    ∀ i a, a ∈ lambdaGrade (W n) i → good n ε f i a := by
  obtain ⟨F,hf⟩ := action n
  obtain ⟨ε,he,_⟩ := universal (W n) ℚ (fun _ => 0) (by intros; simp)
  let u : Form (affine n) := (single 0 1,0)
  let f : affine n →ₗ[ℚ] Form (affine n) :=
    (LinearMap.applyₗ (R := ℚ) u).comp F.toLinearMap
  have prod (i x b) : f (generator (W n) i x * b) = act n i x (f b) := by
    change F (_ * _) u = _
    rw [map_mul,hf]; rfl
  refine ⟨ε,f,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [bary,varAt,he]
    · simp [bary,varAt,he]
  intro i a ha
  induction ha using Submodule.span_induction with
  | zero =>
    unfold good
    simp only [map_zero]
    refine ⟨⟨.zero,?_⟩,trivial,trivial,trivial,fun _ => trivial⟩
    cases i with
    | zero => rfl
    | succ => exact .zero
  | add a b _ _ h k =>
    unfold good at *
    simp only [map_add,h.2.1,k.2.1,h.2.2.1,k.2.2.1,h.2.2.2.1,k.2.2.2.1]
    exact ⟨gradeAdd h.1 k.1,trivial,trivial,trivial,fun hi => by rw [h.2.2.2.2 hi,k.2.2.2.2 hi,add_zero]⟩
  | smul q a _ h =>
    unfold good at *
    simp only [map_smul,h.2.1,h.2.2.1,h.2.2.2.1]
    exact ⟨gradeScale h.1 _,trivial,by simp [Algebra.algebraMap_eq_smul_one,smul_smul],trivial,fun hi => by rw [h.2.2.2.2 hi,smul_zero]⟩
  | mem a ha =>
    change Monomial (W n) i a at ha
    induction ha with
    | unit =>
      have e : f 1 = u := by change F 1 u = u; rw [map_one]; rfl
      unfold good
      rw [e,show D n 1 = 0 from (affine n).d_one,map_zero,map_one,map_one]
      exact ⟨⟨.mono _ _ (SetLike.one_mem_graded _),rfl⟩,
        by simp [u,Interval.D]; rw [coeffD_single,deriv_single,CDGA.d_one]; simp,
        by simp [evZero,u],by exact atOne_single (affine n) 0 1,by simp⟩
    | @cons j b i x _ ih =>
      obtain ⟨g,e,t⟩ := actLaws n i x (f b)
      unfold good
      rw [prod,map_mul ε,he,LinearMap.zero_apply,zero_mul,map_zero]
      refine ⟨g j ih.1,?_,e,t.trans (by rw [ih.2.2.2.1]),fun _ => rfl⟩
      rw [actD n F hf,(der n).2 _ _ (gen_mem _ i x),dg,map_add,map_smul,prod,ih.2.1]
      change _ = F (_ * _) u + _
      rw [map_mul]; rfl

theorem retract {m : SimplexCategory} (S T : SimplexForms m) :
    ∃ (p : CDGA.Hom S.A T.A) (r : CDGA.Hom T.A S.A),
    (∀ i, p.toAlgHom (S.t i) = T.t i) ∧ ∀ a, r.toAlgHom (p.toAlgHom a) = a := by
  obtain ⟨p,hp,_⟩ := S.universal _ _ T.deg T.total
  obtain ⟨r,hr,_⟩ := T.universal _ _ S.deg S.total
  let c : CDGA.Hom S.A S.A :=
    ⟨r.toAlgHom.comp p.toAlgHom, fun h => r.graded (p.graded h),
      fun b => by simp only [AlgHom.comp_apply,p.chain,r.chain]⟩
  let idS : CDGA.Hom S.A S.A := ⟨AlgHom.id ℚ S.A,fun h => h,fun _ => rfl⟩
  have e : c = idS := (S.universal _ _ S.deg S.total).unique
    (fun i => by change r.toAlgHom (p.toAlgHom (S.t i)) = _; rw [hp,hr]) (fun _ => rfl)
  exact ⟨p,r,hp,fun a => congrArg (fun F : CDGA.Hom S.A S.A => F.toAlgHom a) e⟩

theorem affineIdentity (ε : affine n →ₐ[ℚ] ℚ) (f : affine n →ₗ[ℚ] Form (affine n))
    (hf : ∀ i a, a ∈ lambdaGrade (W n) i → good n ε f i a) (a : affine n) :
    ε ((affine n).d a) = 0 ∧
    (affine n).d (H _ (f a)) + H _ (f ((affine n).d a)) =
      a - algebraMap ℚ (affine n) (ε a) := by
  induction a using DirectSum.Decomposition.inductionOn (affine n).grade with
  | zero => simp
  | add x y h k =>
    simp only [map_add,h.1,k.1,add_zero,true_and]
    rw [add_add_add_comm,h.2,k.2]; abel
  | @homogeneous i x =>
    have g := hf i _ x.property
    refine ⟨(hf (i+1) _ ((affine n).degree x.property)).2.2.2.2 (by omega),?_⟩
    have e := (endpointHomotopy (affine n)).1 (f x)
    rw [g.2.1,g.2.2.1,g.2.2.2.1] at e
    exact e

theorem contraction : simplexContraction := by
  intro m S
  have iso : ∃ (p : CDGA.Hom S.A (affine m.len)) (r : CDGA.Hom (affine m.len) S.A),
      (∀ i, p.toAlgHom (S.t i) = bary m.len i) ∧ ∀ a, r.toAlgHom (p.toAlgHom a) = a :=
    retract S (simplex m)
  obtain ⟨p,r,hp,hr⟩ := iso
  obtain ⟨ε,f,he,hf⟩ := pullAffine m.len
  let h := (H (affine m.len)).comp f
  refine ⟨ε.comp p.toAlgHom,r.toAlgHom.toLinearMap.comp (h.comp p.toAlgHom.toLinearMap),
    ?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [AlgHom.comp_apply,hp]; exact he i
  · intro i a ha
    exact (hf (i+1) _ (p.graded ha)).2.2.2.2 (by omega)
  · intro a
    rw [AlgHom.comp_apply,p.chain]
    exact (affineIdentity _ ε f hf _).1
  · intro i a ha
    exact r.graded ((endpointHomotopy (affine m.len)).2.1 i _ (hf _ _ (p.graded ha)).1)
  · intro a ha
    change r.toAlgHom (H _ (f (p.toAlgHom a))) = 0
    rw [(endpointHomotopy (affine m.len)).2.2 _ (hf 0 _ (p.graded ha)).1,map_zero]
  · intro a
    have e := congrArg r.toAlgHom (affineIdentity _ ε f hf (p.toAlgHom a)).2
    change S.A.d (r.toAlgHom (h (p.toAlgHom a))) +
      r.toAlgHom (h (p.toAlgHom (S.A.d a))) = _
    rw [p.chain]
    rw [map_add,r.chain,map_sub,hr,AlgHom.commutes] at e
    exact e

theorem restrictionAndContraction : PL.restrictionAndContraction :=
  ⟨HFormExtend.extension,contraction⟩

end JointTopology.Homotopy.C5_12
