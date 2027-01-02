import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hopf
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHopf
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Tactic.Ring

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open HHopf hiding base vec
open P202Specs.Topology P202.Topology NormedSpace
open scoped unitInterval ComplexConjugate
namespace IndexGeometry.TOP05
namespace Whitehead
open WhiteheadSpec HopfSpec
set_option maxHeartbeats 1000000

@[simp] lemma zb : z base = 1 := rfl
@[simp] lemma wb : w base = 0 := rfl
@[simp] lemma ub : u base = 1 := by simp [u]
@[simp] lemma vb : v base = 1 := by simp [v]
@[simp] lemma rb : radius base = 1 := by simp [radius]
@[fun_prop] lemma cz : Continuous z := by unfold z; fun_prop
@[fun_prop] lemma cw : Continuous w := by unfold w; fun_prop
@[fun_prop] lemma cu : Continuous u := cz.add cw
@[fun_prop] lemma cv : Continuous v := cz.sub cw
@[fun_prop] lemma cr : Continuous radius := cu.norm.max cv.norm
@[fun_prop] lemma cvec {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => vec (a x) (b x) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact ha
  · exact hb

lemma parts {a b : ℂ} (h : vec a b = 0) : a = 0 ∧ b = 0 :=
  ⟨congrArg (fun y : V => y 0) h,congrArg (fun y : V => y 1) h⟩

lemma nzPair (x : S) (h : z x = 0) (k : w x = 0) : False := by
  apply nz x
  ext j
  fin_cases j
  · exact h
  · exact k

lemma nzUV (x : S) (h : u x = 0) (k : v x = 0) : False := by
  unfold u at h
  unfold v at k
  exact nzPair x (by linear_combination (h+k)/2) (by linear_combination (h-k)/2)

lemma pos (x : S) : 0 < radius x := by
  by_contra! e
  exact nzUV x (norm_le_zero_iff.mp ((le_max_left _ _).trans e))
    (norm_le_zero_iff.mp ((le_max_right _ _).trans e))

/-- Quaternion product in complex coordinates. Normalization below only needs nonvanishing. -/
def mulV (x y : S) := vec (z x*z y - w x*conj (w y)) (z x*w y + w x*conj (z y))

lemma mul_ne (x y : S) : mulV x y ≠ 0 := by
  intro e
  obtain ⟨a,b⟩ := parts e
  have h : z y * conj (z y) + w y * conj (w y) ≠ 0 := by
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add, ne_eq,Complex.ofReal_eq_zero]
    intro he
    exact nzPair y (Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (z y), Complex.normSq_nonneg (w y)]))
      (Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg (z y),Complex.normSq_nonneg (w y)]))
  apply nzPair x
  · apply (mul_eq_zero.mp (show z x * (z y * conj (z y) + w y * conj (w y)) = 0 by
      linear_combination conj (z y) * a + conj (w y) * b)).resolve_right h
  · apply (mul_eq_zero.mp (show w x * (z y * conj (z y) + w y * conj (w y)) = 0 by
      linear_combination z y * b - w y * a)).resolve_right h

def mul (x y : S) := normS _ (mul_ne x y)
lemma normEq {a : V} {ha : a ≠ 0} {x : S} (h : a = x.val) : normS a ha = x := by
  apply Subtype.ext
  change normalize a = _
  rw [h,normalize_eq_self_of_norm_eq_one (HHopf.unit x)]

lemma pairEq (x : S) : vec (z x) (w x) = x.val := by
  ext j
  fin_cases j <;> rfl

@[simp] lemma mulL (x : S) : mul base x = x := by
  apply normEq
  simp [mulV,pairEq]
@[simp] lemma mulR (x : S) : mul x base = x := by
  apply normEq
  simp [mulV,pairEq]

def multiplication : PointedMap (S × S) S (base,base) base :=
  ⟨⟨fun q => mul q.1 q.2, cont_normS (f := fun q : S × S => mulV q.1 q.2) (by unfold mulV; fun_prop) (fun q => mul_ne q.1 q.2)⟩, mulL _⟩

def squareMap : BasedMap (source base) (source base) :=
  ⟨multiplication.map.comp (⟨fun x => (x,x), continuous_id.prodMk continuous_id⟩ : C(S,S × S)), multiplication.point⟩

abbrev pairPt := (base,base)
def fst : PointedMap (S × S) S pairPt base := ⟨⟨_,continuous_fst⟩,rfl⟩
def snd : PointedMap (S × S) S pairPt base := ⟨⟨_,continuous_snd⟩,rfl⟩

lemma pairExt (a b : HigherPi 3 (S × S) pairPt)
    (h : higherInduced 2 fst a = higherInduced 2 fst b)
    (k : higherInduced 2 snd a = higherInduced 2 snd b) : a = b := by
  obtain ⟨q,rfl⟩ := cubeClass_surjective a
  obtain ⟨r,rfl⟩ := cubeClass_surjective b
  obtain ⟨H⟩ := (higherClassEquality _ _ _ (cubeMap fst q) (cubeMap fst r)).mp h
  obtain ⟨K⟩ := (higherClassEquality _ _ _ (cubeMap snd q) (cubeMap snd r)).mp k
  apply (higherClassEquality _ _ _ q r).mpr
  exact ⟨⟨⟨⟨fun t => (H t,K t),H.continuous.prodMk K.continuous⟩,
    fun t => Prod.ext (H.apply_zero t) (K.apply_zero t),
    fun t => Prod.ext (H.apply_one t) (K.apply_one t)⟩,
    fun s t ht => Prod.ext (H.eq_fst s ht) (K.eq_fst s ht)⟩⟩

/-- The diagonal induces the product of the two axis inclusions on π₃.
Composing with multiplication therefore doubles the identity class. -/
lemma sqDegree : Degree squareMap 2 := by
  obtain ⟨_,a,_,_,h⟩ := Hopf.Degrees.sourceDegree base
  apply (h squareMap 2).mpr
  obtain ⟨q,rfl⟩ := cubeClass_surjective a
  let d : PointedMap S (S × S) base pairPt := ⟨⟨_,continuous_id.prodMk continuous_id⟩,rfl⟩
  let l : PointedMap S (S × S) base pairPt := ⟨⟨_,continuous_id.prodMk continuous_const⟩,rfl⟩
  let r : PointedMap S (S × S) base pairPt := ⟨⟨_,continuous_const.prodMk continuous_id⟩,rfl⟩
  let A := cubeClass q
  have e : higherInduced 2 d A = higherInduced 2 l A * higherInduced 2 r A := by
    apply pairExt
    · rw [map_mul, show higherInduced 2 fst (higherInduced 2 r A) = 1 from rfl,mul_one]
      rfl
    · rw [map_mul, show higherInduced 2 snd (higherInduced 2 l A) = 1 from rfl,one_mul]
      rfl
  change higherInduced 2 multiplication (higherInduced 2 d A) = A ^ (2 : ℤ)
  rw [e,map_mul,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,pow_two]
  congr 1
  · exact congrArg cubeClass (show cubeMap multiplication (cubeMap l q) = q from
      Subtype.ext (ContinuousMap.ext fun t => mulR (q t)))
  · exact congrArg cubeClass (show cubeMap multiplication (cubeMap r q) = q from
      Subtype.ext (ContinuousMap.ext fun t => mulL (q t)))

def weight (t : I) (x : S) (a : ℂ) : ℝ :=
  (1 - (t:ℝ)) * (radius x - ‖a‖) + t

lemma weight_pos (t : I) (x : S) : 0 < weight t x 0 := by
  simp only [weight,norm_zero,sub_zero]
  rcases lt_or_eq_of_le t.property.1 with h|h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (pos x).le) h
  · rw [← h]; simpa using pos x

/-- At time zero the lift factors on each face as one nonzero boundary
coordinate times the homogeneous coordinates of the other disk. At time
one the two components are z² - w² and 2w. -/
def first (t : I) (x : S) : V := vec (u x*v x)
  (u x * ↑(weight t x (v x)) - v x * ↑(weight t x (u x)))

lemma first_ne (t : I) (x : S) : first t x ≠ 0 := by
  intro h
  obtain ⟨a,b⟩ := parts h
  have e := Complex.ofReal_ne_zero.mpr (weight_pos t x).ne'
  rcases mul_eq_zero.mp a with hu|hv
  · rw [hu,zero_mul,zero_sub,neg_eq_zero] at b
    exact nzUV x hu ((mul_eq_zero.mp b).resolve_right e)
  · rw [hv,zero_mul,sub_zero] at b
    exact nzUV x ((mul_eq_zero.mp b).resolve_right e) hv

/-- The imaginary term keeps this coefficient nonzero at all interior times,
allowing the first component to deform freely when w is nonzero. -/
def coeff (s : ℝ) (a : ℂ) : ℂ :=
  ↑(2*(1-s) + 2*s*a.re) + ↑(s*(1-s)) * Complex.I

def second (t : I) (x : S) : V :=
  vec (z x ^ 2 - w x * ((1-(t:ℝ) : ℂ)*w x + (t:ℝ)*conj (w x)))
    (coeff t (z x) * w x)

lemma second_start (x : S) : second 0 x = first 1 x := by
  simp [second,coeff,first,weight,u,v]
  congr 1 <;> ring

lemma second_end (x : S) : second 1 x = mulV x x := by
  have he : (2 : ℂ) * (z x).re = z x + conj (z x) := by apply Complex.ext <;> simp; ring
  simp [second,coeff,mulV,he]
  congr 1 <;> ring

lemma second_ne (t : I) (x : S) : second t x ≠ 0 := by
  by_cases h : t = 0
  · rw [h,second_start]; exact first_ne _ _
  by_cases k : t = 1
  · rw [k,second_end]; exact mul_ne _ _
  intro e
  obtain ⟨a,b⟩ := parts e
  have hc : coeff t (z x) ≠ 0 := by
    intro eq
    have hi := congrArg Complex.im eq
    simp [coeff] at hi
    rcases hi with ht|ht
    · exact h ht
    · exact k (Subtype.ext (sub_eq_zero.mp ht).symm)
  have hw := (mul_eq_zero.mp b).resolve_left hc
  rw [hw,zero_mul,sub_zero] at a
  exact nzPair x (sq_eq_zero_iff.mp a) hw

def stageA : C(I × S,S) :=
  ⟨fun q => normS _ (first_ne q.1 q.2), cont_normS (f := fun q : I × S => first q.1 q.2)
    (by unfold first weight; fun_prop) _⟩
def stageB : C(I × S,S) :=
  ⟨fun q => normS _ (second_ne q.1 q.2), cont_normS (f := fun q : I × S => second q.1 q.2)
    (by unfold second coeff; fun_prop) _⟩
lemma fixedA (t : I) : stageA (t,base) = base := by
  apply normEq (ha := first_ne t base)
  simp [first]
  rfl
lemma fixedB (t : I) : stageB (t,base) = base := by
  apply normEq (ha := second_ne t base)
  simp [second]
  rfl

def liftMap : C(S,S) := stageA.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
def foldMap : BasedMap (source base) (target p base) :=
  ⟨p.comp liftMap, congrArg p (fixedA 0)⟩

lemma normCongr {a b : V} {ha : a ≠ 0} {hb : b ≠ 0} (h : a = b) :
    normS a ha = normS b hb := Subtype.ext (congrArg NormedSpace.normalize h)

lemma liftHom : liftMap.HomotopicRel squareMap.hom {base} := by
  let m : C(S,S) := stageA.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  apply ContinuousMap.HomotopicRel.trans (g := m)
  · refine ⟨⟨⟨stageA,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    rintro t _ (rfl : _ = base)
    exact (fixedA t).trans (fixedA 0).symm
  · refine ⟨⟨⟨stageB,fun x => normCongr (ha := second_ne 0 x) (hb := first_ne 1 x) (second_start x),
        fun x => normCongr (ha := second_ne 1 x) (hb := mul_ne x x) (second_end x)⟩,?_⟩⟩
    rintro t _ (rfl : _ = base)
    exact (fixedB t).trans (fixedA 1).symm

lemma repOf (x : S) (a b c : ℂ) (hc : c ≠ 0) (e : first 0 x = c • vec a b) :
    Represents p a b (foldMap x) := by
  refine ⟨liftMap x,rfl,((‖first 0 x‖⁻¹ : ℝ) : ℂ)*c,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (first_ne _ _)))) hc,?_⟩
  change ‖first 0 x‖⁻¹ • first 0 x = _
  rw [mul_smul,Complex.coe_smul]
  exact congrArg (fun y : V => ‖first 0 x‖⁻¹ • y) e

lemma faceNZ (x : S) {a : ℂ} (h : ‖a‖ = radius x) : a ≠ 0 :=
  norm_ne_zero_iff.mp (h.symm ▸ (pos x).ne' : ‖a‖ ≠ 0)

lemma fold : Fold p foldMap := by
  intro x
  constructor
  · intro h
    apply repOf _ _ _ _ (faceNZ x h)
    ext j
    fin_cases j <;> simp [first,vec,weight,h] <;> ring
  · intro h
    apply repOf _ _ _ _ (faceNZ x h)
    ext j
    fin_cases j <;> simp [first,vec,weight,h]

lemma represented {a b : ℂ} {l : L} (h : Represents p a b l)
    (hn : vec a b ≠ 0) : l = p (normS _ hn) := by
  obtain ⟨y,rfl,c,_,he⟩ := h
  apply HHopf.same (c := c * ↑‖vec a b‖)
  rw [he,mul_smul,Complex.coe_smul]
  exact congrArg (fun v : V => c • v) (norm_smul_normalize _).symm

def slide (t : I) (x : S) (a : ℂ) : ℂ := (1-(t:ℝ) : ℂ)*a + (t:ℝ)*radius x
def disk (b : ℂ) (x : S) (a : ℂ) := vec a (b * (↑(radius x) - ↑‖a‖))
lemma disk_ne {b : ℂ} (hb : b ≠ 0) (x : S) (a : ℂ) : disk b x a ≠ 0 := by
  intro e
  obtain ⟨rfl,h⟩ := parts e
  simp [hb,(pos x).ne'] at h

def contract (b : ℂ) (hb : b ≠ 0) (a : C(S,ℂ)) : C(I × S,L) :=
  p.comp ⟨_,cont_normS (f := fun q : I × S => disk b q.2 (slide q.1 q.2 (a q.2)))
    (by unfold disk slide; fun_prop) (fun q => disk_ne hb q.2 _)⟩

lemma disk_base {b : ℂ} (hb : b ≠ 0) (x : S) (a : ℂ) (h : ‖a‖ = radius x) :
    p (normS _ (disk_ne hb x a)) = p base := by
  symm
  apply represented (hn := disk_ne hb x a)
  refine ⟨base,rfl,a⁻¹,inv_ne_zero (faceNZ x h),?_⟩
  ext j
  fin_cases j <;> simp [base,vec,h,faceNZ x h]

lemma start (b : ℂ) (hb : b ≠ 0) (a : C(S,ℂ)) (x : S) :
    contract b hb a (0,x) = p (normS _ (disk_ne hb x (a x))) := by
  apply congrArg p
  apply normCongr (ha := disk_ne hb x (slide 0 x (a x))) (hb := disk_ne hb x (a x))
  simp [slide]

lemma finish (b : ℂ) (hb : b ≠ 0) (a : C(S,ℂ)) (x : S) :
    contract b hb a (1,x) = p base := by
  apply disk_base hb x (slide 1 x (a x))
  simp [slide,abs_of_pos (pos x)]

lemma fixed (b : ℂ) (hb : b ≠ 0) (a : C(S,ℂ)) (ha : a base = 1) (t : I) :
    contract b hb a (t,base) = p base := by
  apply disk_base hb base (slide t base (a base))
  simp [slide,ha]

def left : C(I × S,L) := contract (-1) (by simp) ⟨u,cu⟩
def right : C(I × S,L) := contract 1 one_ne_zero ⟨v,cv⟩

lemma onLeft (x : S) (h : ‖u x‖ ≤ ‖v x‖) :
    left (0,x) = foldMap x ∧ right (0,x) = p base := by
  have he : ‖v x‖ = radius x := (max_eq_right h).symm
  unfold left right
  rw [start,start]
  constructor
  · symm
    apply represented (hn := disk_ne (show (-1 : ℂ) ≠ 0 by simp) x (u x))
    simpa using (fold x).1 he
  · exact disk_base one_ne_zero x (v x) he

lemma onRight (x : S) (h : ‖v x‖ ≤ ‖u x‖) :
    left (0,x) = p base ∧ right (0,x) = foldMap x := by
  have he : ‖u x‖ = radius x := (max_eq_left h).symm
  unfold left right
  rw [start,start]
  constructor
  · exact disk_base (show (-1 : ℂ) ≠ 0 by simp) x (u x) he
  · symm
    apply represented (hn := disk_ne (show (1 : ℂ) ≠ 0 by simp) x (v x))
    simpa using (fold x).2 he

open Cofiber CofiberSpec

/-- On a union of two closed faces, if a map is obtained by folding two
null maps supported on opposite faces, its reduced suspension is null. -/
lemma pinch {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    (a b : C(X,ℝ)) (g h : C(I × X,Y))
    (l : ∀ x, a x ≤ b x → g (0,x) = f x ∧ h (0,x) = Y.point)
    (r : ∀ x, b x ≤ a x → g (0,x) = Y.point ∧ h (0,x) = f x)
    (eg : ∀ x, g (1,x) = Y.point) (eh : ∀ x, h (1,x) = Y.point)
    (pg : ∀ t, g (t,X.point) = Y.point) (ph : ∀ t, h (t,X.point) = Y.point) :
    cls (suspMap f) = cls (.const _ _) := by
  let y := (suspension Y).point
  let j : C(Y,Path y y) := (adj (BasedMap.id (suspension Y))).hom
  have jp : j Y.point = Path.refl y := (adj (BasedMap.id (suspension Y))).point_eq
  let F : C(I × X,Path y y) :=
    ⟨fun q => (j (g q)).trans (j (h q)), Path.continuous_trans.comp
      ((j.continuous.comp g.continuous).prodMk (j.continuous.comp h.continuous))⟩
  have fp (s : I) : F (s,X.point) = Path.refl y := by
    change (j (g _)).trans (j (h _)) = _
    rw [pg,ph,jp,Path.refl_trans_refl]
  let m : BasedMap X (loops (suspension Y)) :=
    ⟨F.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩,fp 0⟩
  apply (adjEq _ _).mpr
  apply Eq.trans (b := cls m)
  · symm
    have c : Continuous fun q : I × X => (q.1,j (f q.2)) :=
      continuous_fst.prodMk (j.continuous.comp (f.hom.continuous.comp continuous_snd))
    let K : C(I × X,Path y y) :=
      ⟨fun q => if a q.2 ≤ b q.2 then Path.delayReflRight q.1 (j (f q.2))
        else Path.delayReflLeft q.1 (j (f q.2)),
        Continuous.if_le (Path.continuous_delayReflRight.comp c)
          (Path.continuous_delayReflLeft.comp c)
          (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd) (by
            intro q e
            have eq := (l q.2 e.le).1.symm.trans (r q.2 e.ge).1
            change Path.delayReflRight q.1 (j (f q.2)) = Path.delayReflLeft q.1 (j (f q.2))
            rw [eq,jp]
            rfl)⟩
    apply rel K
    · intro x
      change (if a x ≤ b x then Path.delayReflRight 0 (j (f x))
        else Path.delayReflLeft 0 (j (f x))) = (j (g (0,x))).trans (j (h (0,x)))
      split
      · rename_i e
        rw [(l x e).1,(l x e).2,jp,Path.delayReflRight_zero]
      · rename_i e
        rw [(r x (le_of_not_ge e)).1,(r x (le_of_not_ge e)).2,jp,Path.delayReflLeft_zero]
    · intro x
      change (if a x ≤ b x then Path.delayReflRight 1 (j (f x))
        else Path.delayReflLeft 1 (j (f x))) = j (f x)
      simp [Path.delayReflRight_one,Path.delayReflLeft_one]
    · intro s
      change (if a X.point ≤ b X.point then Path.delayReflRight s (j (f X.point))
        else Path.delayReflLeft s (j (f X.point))) = Path.refl y
      rw [f.point_eq,jp]
      split <;> rfl
  · apply rel F (fun _ => rfl) _ fp
    intro x
    change (j (g (1,x))).trans (j (h (1,x))) = Path.refl y
    rw [eg,eh,jp,Path.refl_trans_refl]

lemma nullSusp : cls (suspMap foldMap) = cls (.const _ _) :=
  pinch foldMap ⟨fun x => ‖u x‖,cu.norm⟩ ⟨fun x => ‖v x‖,cv.norm⟩ left right onLeft onRight
    (finish (-1) (by simp) ⟨u,cu⟩) (finish 1 one_ne_zero ⟨v,cv⟩)
    (fixed (-1) (by simp) ⟨u,cu⟩ ub) (fixed 1 one_ne_zero ⟨v,cv⟩ vb)

end Whitehead

open Whitehead WhiteheadSpec in
theorem whiteheadSquare : WhiteheadSpec.whitehead := by
  intro q hq
  rw [Hopf.projection_unique hq]
  exact ⟨foldMap,fold,⟨squareMap,sqDegree,liftHom.comp_continuousMap p⟩,Cofiber.hom nullSusp⟩

end IndexGeometry.TOP05
