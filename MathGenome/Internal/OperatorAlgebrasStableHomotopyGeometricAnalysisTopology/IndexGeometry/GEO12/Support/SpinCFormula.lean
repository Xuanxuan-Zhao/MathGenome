import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinCFormula
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_03
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.SpinC
open Geometry Spin Set
open scoped _root_.Manifold TensorProduct Matrix ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
  {L E W T : SmoothBundle M ℂ} {P : FrameLift g o true} {m : L.Metric}
  {N : L.Connection} {α : LocalForm M} {l : LineCoords L}
  {U : Set M} {x p : M} {X Y : TangentField M}

lemma lineFrames (h : Determinant P m N α) : ∃ l, LineFrame P m N α l := by
  obtain ⟨l,t,k,s,a⟩ := h.2
  exact ⟨l,t,k,s,fun p x hx v => (a p x hx v).1⟩

def unitSec (l : LineCoords L) (p : M) : Sec L := fun y => (l p y).symm 1
def coeff (α : LocalForm M) (p : M) (X : TangentField M) (x : M) := α p x (X x)

section
variable (hl : LineFrame P m N α l)
include hl

lemma unitSmooth (hu : U ⊆ P.U p) : L.SectionOn U (unitSec l p) :=
  fun a i => (hl.2.2.1 p 1 a i).mono (inter_subset_inter_left_or_right hu)
  where
    inter_subset_inter_left_or_right {V S T : Set M} (h : V ⊆ S) : V ∩ T ⊆ S ∩ T :=
      fun _ e => ⟨h e.1,e.2⟩

lemma coeffSmooth (ho : IsOpen U) (hu : U ⊆ P.U p) (hY : VectorFieldOn M U Y) :
    ScalarOn M U (coeff α p Y) := by
  have hs := unitSmooth hl hu
  apply (m.smooth U ho _ _ (N.smooth U ho _ _ hs hY) hs).congr
  intro y hy
  rw [hl.2.1 p y (hu hy),coeff,hl.2.2.2 p y (hu hy)]
  simp [unitSec,covD]
  rfl

lemma unitDeriv (hp : x ∈ P.U p) (v : Tangent M x) :
    covD N (unitSec l p) x v = α p x v • unitSec l p x := by
  apply (l p x).injective
  rw [hl.2.2.2 p x hp]
  simp [unitSec]
  rfl

lemma lineSecond (ho : IsOpen U) (hu : U ⊆ P.U p) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (v : Tangent M x) :
    l p x (covD N (bundleNabla N Y (unitSec l p)) x v) =
      diff (coeff α p Y) x v + α p x (Y x) * α p x v := by
  have hs := unitSmooth hl hu
  have hc := coeffSmooth hl ho hu hY
  have ht : L.SectionOn U (fun y => coeff α p Y y • unitSec l p y) := by
    intro a i
    apply (N.smooth U ho _ _ hs hY a i).congr
    intro y hy
    exact congrArg (fun z : L.fiber y => L.coord a y z i) (unitDeriv hl (hu hy.1) (Y y)).symm
  have e := N.locality U ho _ _ (N.smooth U ho _ _ hs hY) ht
    (fun y hy => unitDeriv hl (hu hy) _) x hx
  unfold bundleNabla covD
  rw [e,N.leibniz U ho _ _ hc hs x hx,map_add,map_smul,map_smul]
  change diff (coeff α p Y) x v • l p x (unitSec l p x) +
    coeff α p Y x • l p x (covD N (unitSec l p) x v) = _
  rw [unitDeriv hl (hu hx)]
  simp [unitSec,coeff]

lemma lineExterior (ho : IsOpen U) (hu : U ⊆ P.U p) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    l p x (bundleCurvature N X Y (unitSec l p) x) =
      diff (coeff α p Y) x (X x) - diff (coeff α p X) x (Y x) - α p x (bracket X Y x) := by
  change l p x (covD N (bundleNabla N Y (unitSec l p)) x (X x) - covD N (bundleNabla N X (unitSec l p)) x (Y x) - covD N (fun y => (l p y).symm 1) x (bracket X Y x)) = _
  rw [map_sub,map_sub,lineSecond hl ho hu hx hY,lineSecond hl ho hu hx hX,
    ← hl.2.2.2 p x (hu hx) (bracket X Y x)]
  ring
end

variable (C : CliffordModule g E)

lemma expandVector (b : Frame M x) (hb : orthonormal g x b) (v : Tangent M x) :
    C.c x v = ∑ i, (g.g x v (b i) : ℂ) • C.c x (b i) := by
  have h (i j) : g.g x (b i) (b j) = if i = j then 1 else 0 :=
    congrArg (fun A : Rotation M.dim => A i j) hb
  have coord (i) : g.g x v (b i) = b.repr v i := by
    rw [g.symm]
    conv_lhs => rhs; rw [← b.sum_repr v]
    rw [map_sum]
    simp [h]
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord,map_smul,Complex.coe_smul]

def grav (b : Frame M x) (v w : Tangent M x) (u : E.fiber x) :=
  ∑ i, ∑ j, (rm g x v w (b i) (b j) : ℂ) • C.c x (b i) (C.c x (b j) u)

lemma gravMixed (b d : Frame M x) (hb : orthonormal g x b) (hd : orthonormal g x d)
    (v w : Tangent M x) (u : E.fiber x) :
    grav C b v w u = ∑ i, ∑ j, (rm g x v w (b i) (d j) : ℂ) •
      C.c x (b i) (C.c x (d j) u) := by
  apply Finset.sum_congr rfl
  intro i _
  have e (r : Frame M x) (hr : orthonormal g x r) :
      (∑ j, (rm g x v w (b i) (r j) : ℂ) • C.c x (b i) (C.c x (r j) u)) =
      C.c x (b i) (C.c x (curvature g (extend x v) (extend x w) (extend x (b i)) x) u) := by
    rw [expandVector C r hr (curvature _ _ _ _ _)]
    simp only [rm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact (e b hb).trans (e d hd).symm

lemma gravChange (b d : Frame M x) (hb : orthonormal g x b) (hd : orthonormal g x d)
    (v w : Tangent M x) (u : E.fiber x)
    (sk : ∀ y z, rm g x v w y z = -rm g x v w z y) :
    grav C b v w u = grav C d v w u := by
  rw [gravMixed C b d hb hd, Finset.sum_comm,grav, Finset.sum_comm (f := fun i j => (rm g x v w (d i) (d j) : ℂ) • C.c x (d i) (C.c x (d j) u))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (r : Frame M x) (hr : orthonormal g x r) :
      (∑ i, (rm g x v w (r i) (d j) : ℂ) • C.c x (r i) (C.c x (d j) u)) =
      -C.c x (curvature g (extend x v) (extend x w) (extend x (d j)) x) (C.c x (d j) u) := by
    rw [expandVector C r hr (curvature _ _ _ _ _),LinearMap.sum_apply,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sk,Complex.ofReal_neg,neg_smul,LinearMap.smul_apply]
    rfl
  exact (e b hb).trans (e d hd).symm

lemma upperContract (b : Frame M x) (hb : orthonormal g x b) (u : E.fiber x)
    (sk : ∀ y z t r, rm g x y z t r = -rm g x z y t r)
    (hc : (∑ i, ∑ j, C.c x (b i) (C.c x (b j) (grav C b (b i) (b j) u))) =
      (2 * (scalar g x : ℂ)) • u)
    (split : ∀ f : Fin M.dim → Fin M.dim → E.fiber x,
      ∑ i, ∑ j, f i j = (∑ i, f i i) +
        ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (f i j + f j i)) :
    (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      C.c x (b i) (C.c x (b j) ((1/4 : ℂ) • grav C b (b i) (b j) u))) =
    ((scalar g x : ℂ)/4) • u := by
  let H i j := grav C b (b i) (b j) u
  let A i j := C.c x (b i) (C.c x (b j) (H i j))
  have h (i j) : H i j = -H j i := by
    unfold H grav
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
    rw [sk,Complex.ofReal_neg,neg_smul]
  have zero (i) : A i i = 0 := by
    have he : H i i = 0 := by
      apply smul_right_injective (E.fiber x) (two_ne_zero : (2:ℂ) ≠ 0)
      dsimp only
      rw [two_smul,smul_zero,← sub_neg_eq_add,← h,sub_self]
    simp [A,he]
  have swap (i j) (hij : i < j) : A j i = A i j := by
    have hg : g.g x (b j) (b i) = 0 := by
      change gram g x b j i = _
      rw [show gram g x b = 1 from hb,Matrix.one_apply_ne hij.ne']
    have ht := LinearMap.congr_fun (C.clifford x (b j) (b i)) (H i j)
    simp only [hg,Complex.ofReal_zero,mul_zero,zero_smul,LinearMap.zero_apply,
      LinearMap.add_apply,Module.End.mul_apply] at ht
    unfold A
    rw [h j i,map_neg,map_neg,eq_neg_of_add_eq_zero_left ht,neg_neg]
  change (∑ i, ∑ j, A i j) = _ at hc
  rw [split A] at hc
  simp only [zero,Finset.sum_const_zero,zero_add] at hc
  have he : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (A i j + A j i)) =
      (2 : ℂ) • ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), A i j := by
    simp only [Finset.smul_sum,two_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [swap i j (Finset.mem_filter.mp hj).2]
  rw [he,mul_smul] at hc
  have hsum := smul_right_injective (E.fiber x) (two_ne_zero : (2 : ℂ) ≠ 0) hc
  simp only [map_smul,← Finset.smul_sum]
  change (1/4 : ℂ) • (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), A i j) = _
  rw [hsum]
  module

variable (P : FrameLift g o true) (f : SpinCoordinates E)

abbrev axis (p : M) (i : Fin M.dim) : TangentField M := fun y => P.e p y i

def rot (p x : M) (v : Tangent M x) : Module.End ℂ (E.fiber x) :=
  ∑ i, C.c x (P.e p x i) * C.c x (leviCivita g (axis P p i) x v)

lemma rotate (ha : SpinAction P f C.c) (hp : x ∈ P.U p) (v : Tangent M x)
    (u : E.fiber x) :
    f p x ((1/4 : ℂ) • rot C P p x v u) = (spinMatrix P p x v).mulVec (f p x u) := by
  simp only [rot,LinearMap.sum_apply,Module.End.mul_apply,map_smul,map_sum,
    spinMatrix,Matrix.smul_mulVec,Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expandVector C _ (P.orth p x hp) (leviCivita _ _ _ _)]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,ha p x hp,
    Matrix.mulVec_mulVec]

def fixed (p : M) (u : Spinor M.dim) : Sec E := fun y => (f p y).symm u

lemma fixedDeriv (ha : SpinAction P f C.c) (hd : SpinConnection P f α C.D)
    (hf : Associated P f) (hp : x ∈ P.U p) (v : Tangent M x) (u : Spinor M.dim) :
    covD C.D (fixed f p u) x v =
      (1/4 : ℂ) • rot C P p x v (fixed f p u x) +
      (α p x v / 2) • fixed f p u x := by
  apply (f p x).injective
  rw [map_add,rotate C P f ha hp,map_smul]
  funext i
  rw [hd.2 p _ (P.opened p) Subset.rfl (fixed f p u) (hf.2 p u) x hp]
  have eq : (fun y => f p y (fixed f p u y) i) = fun _ => u i := by
    simp [fixed]
  rw [eq]
  simp [diff,mfderiv_const]

lemma detGauge {q : M} (hl : LineFrame P m N α l) (hx : x ∈ P.U p ∩ P.U q)
    (v : Tangent M x) :
    diff (P.det p q) x v + P.det p q x * α p x v = P.det p q x * α q x v := by
  let U := P.U p ∩ P.U q
  have ho : IsOpen U := (P.opened p).inter (P.opened q)
  have hp : L.SectionOn U (unitSec l p) := unitSmooth hl inter_subset_left
  have hq : L.SectionOn U (unitSec l q) := unitSmooth hl inter_subset_right
  have e (y) (hy : y ∈ U) : unitSec l q y = P.det p q y • unitSec l p y := by
    apply (l p y).injective
    rw [hl.1 p q y hy,map_smul]
    simp [unitSec]
  have ht : L.SectionOn U (fun y => P.det p q y • unitSec l p y) := by
    intro a i
    exact (hq a i).congr fun y hy => congrArg (fun z : L.fiber y => L.coord a y z i) (e y hy.1).symm
  have he := N.locality U ho _ _ hq ht e x hx
  have eh : covD N (unitSec l q) x v =
      diff (P.det p q) x v • unitSec l p x + P.det p q x • covD N (unitSec l p) x v := by
    unfold covD
    rw [he]
    exact N.leibniz U ho _ _ (P.smoothDet p q) hp x hx v
  rw [unitDeriv hl hx.1,unitDeriv hl hx.2,e x hx] at eh
  have h := congrArg (l p x) eh
  simp only [map_add,map_smul,unitSec,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one] at h
  exact h.symm.trans (mul_comm _ _)

lemma imaginary (hl : LineFrame P m N α l) (hn : Unitary m N) (hp : x ∈ P.U p)
    (v : Tangent M x) : star (α p x v) = -α p x v := by
  have hs : L.SectionOn (P.U p) (unitSec l p) := hl.2.2.1 p 1
  have h := hn _ (P.opened p) _ _ hs hs x hp v
  have he : (fun y => m.h y (unitSec l p y) (unitSec l p y)) =ᶠ[nhds x] fun _ => (1:ℂ) := by
    apply Filter.eventuallyEq_of_mem ((P.opened p).mem_nhds hp)
    intro y hy
    simp [hl.2.1 p y hy,unitSec]
  rw [unitDeriv hl hp,hl.2.1 p x hp,hl.2.1 p x hp] at h
  unfold diff at h
  rw [he.mfderiv_eq] at h
  simp [unitSec,mfderiv_const] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma scalarUnit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def,Complex.conj_mul',hz]
  norm_num

lemma centralLift {n : ℕ} {R : Rotation n} {B : Mat n} {z : ℂ}
    (hB : Bᴴ * B = 1) (hv : ∀ v, B * vectorMatrix v = vectorMatrix (R.mulVec v) * B)
    (hz : ‖z‖ = 1) :
    (-z) • (-B) = z • B ∧ (-z)^2 = z^2 ∧
    (z • B)ᴴ * (z • B) = 1 ∧
    ∀ v, (z • B) * vectorMatrix v = vectorMatrix (R.mulVec v) * (z • B) := by
  refine ⟨by simp,by ring,?_,fun v => ?_⟩
  · rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,hB,smul_smul,scalarUnit hz,one_smul]
  · rw [smul_mul_assoc,hv,mul_smul_comm]

def mixed (p x : M) (X Y : TangentField M) : Module.End ℂ (E.fiber x) :=
  ∑ i, C.c x (nabla g X (axis P p i) x) * C.c x (nabla g Y (axis P p i) x)

def secondRot (p x : M) (X Y : TangentField M) : Module.End ℂ (E.fiber x) :=
  ∑ i, C.c x (P.e p x i) * C.c x (nabla g X (nabla g Y (axis P p i)) x)

def total (α : LocalForm M) (p x : M) (v : Tangent M x) (u : E.fiber x) :=
  (1/4 : ℂ) • rot C P p x v u + (α p x v / 2) • u

lemma cancelCross (X Y : TangentField M) (u : E.fiber x)
    (comm : rot C P p x (X x) * rot C P p x (Y x) - rot C P p x (Y x) * rot C P p x (X x) =
      (4:ℂ) • (mixed C P p x X Y - mixed C P p x Y X)) :
    (1/4 : ℂ) • (mixed C P p x X Y u - mixed C P p x Y X u) +
      total C P α p x (Y x) (total C P α p x (X x) u) -
      total C P α p x (X x) (total C P α p x (Y x) u) = 0 := by
  have h := LinearMap.congr_fun comm u
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply] at h
  simp only [total,map_add,map_smul]
  rw [sub_eq_iff_eq_add.mp h]
  module

def rotated (p : M) (Y : TangentField M) (s : Sec E) : Sec E :=
  fun y => rot C P p y (Y y) (s y)

lemma rotateDerivative (ho : IsOpen U) (hu : U ⊆ P.U p) (hx : x ∈ U)
    (hz : ∀ i, VectorFieldOn M U (nabla g Y (axis P p i)))
    (sumRule : ∀ t : Fin M.dim → Sec E, (∀ i, E.SectionOn U (t i)) →
      E.SectionOn U (∑ i, t i) ∧ covD C.D (∑ i, t i) x (X x) = ∑ i, covD C.D (t i) x (X x))
    {s : Sec E} (hs : E.SectionOn U s) :
    E.SectionOn U (rotated C P p Y s) ∧
    covD C.D (rotated C P p Y s) x (X x) =
      mixed C P p x X Y (s x) + secondRot C P p x X Y (s x) +
        rot C P p x (Y x) (covD C.D s x (X x)) := by
  let Z i := nabla g Y (axis P p i)
  let w (i : Fin M.dim) : Sec E := fun y => C.c y (Z i y) (s y)
  let t (i : Fin M.dim) : Sec E := fun y => C.c y (P.e p y i) (w i y)
  have he (i) : VectorFieldOn M U (axis P p i) := (P.smooth p i).mono hu
  have hw (i) : E.SectionOn U (w i) := C.smooth U ho _ _ (hz i) hs
  have ht (i) : E.SectionOn U (t i) := C.smooth U ho _ _ (he i) (hw i)
  have eq : rotated C P p Y s = ∑ i, t i := by
    funext y
    simp only [rotated,rot,LinearMap.sum_apply,Module.End.mul_apply,Finset.sum_apply]
    rfl
  rw [eq,(sumRule t ht).2]
  refine ⟨(sumRule t ht).1,?_⟩
  simp only [mixed,secondRot,rot,LinearMap.sum_apply,Module.End.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (C.compatible U ho _ _ (he i) (hw i) x hx (X x)).trans ?_
  have d : covD C.D (w i) x (X x) = _ := C.compatible U ho _ _ (hz i) hs x hx (X x)
  rw [d,map_add,← add_assoc]
  rfl

lemma secondDerivative (hl : LineFrame P m N α l)
    (ha : SpinAction P f C.c) (hd : SpinConnection P f α C.D) (hf : Associated P f)
    (ho : IsOpen U) (hu : U ⊆ P.U p) (hx : x ∈ U)
    (hY : VectorFieldOn M U Y) (u : Spinor M.dim)
    (hprod : ∀ (r : M → ℂ) (t : Sec E), ScalarOn M U r → E.SectionOn U t →
      E.SectionOn U (fun y => r y • t y))
    (hrot : let s := fixed f p u
            E.SectionOn U (rotated C P p Y s) ∧
            covD C.D (rotated C P p Y s) x (X x) =
            mixed C P p x X Y (s x) + secondRot C P p x X Y (s x) +
              rot C P p x (Y x) (covD C.D s x (X x))) :
    let s := fixed f p u
    covD C.D (bundleNabla C.D Y s) x (X x) =
      (1/4:ℂ) • (mixed C P p x X Y (s x) + secondRot C P p x X Y (s x)) +
      total C P α p x (Y x) (total C P α p x (X x) (s x)) +
      (diff (coeff α p Y) x (X x) / 2) • s x := by
  intro s
  have hs : E.SectionOn U s := fun a i => (hf.2 p u a i).mono fun _ h => ⟨hu h.1,h.2⟩
  let c := coeff α p Y
  let t := rotated C P p Y s
  let w : Sec E := fun y => c y • s y
  have hc := coeffSmooth hl ho hu hY
  have hw : E.SectionOn U w := hprod c s hc hs
  have ht : E.SectionOn U t := hrot.1
  have h₁ := hprod (fun _ => (1/4 : ℂ)) t contMDiffOn_const ht
  have h₂ := hprod (fun _ => (1/2 : ℂ)) w contMDiffOn_const hw
  have hab : E.SectionOn U (fun y => (1/4 : ℂ) • t y + (1/2 : ℂ) • w y) := by
    intro a i
    apply ((h₁ a i).add (h₂ a i)).congr
    intro y _
    exact congrFun (map_add (E.coord a y) _ _) i
  have he := C.D.locality U ho (bundleNabla C.D Y s) _ (C.D.smooth U ho _ _ hs hY) hab
    (fun y hy => by
      change covD C.D (fixed f p u) y (Y y) = _
      rw [fixedDeriv C P f ha hd hf (hu hy)]
      change _ + (c y / 2) • s y = _ + (1/2:ℂ) • c y • s y
      rw [smul_smul,show (1/2:ℂ)*c y = c y / 2 by ring]
      rfl) x hx
  have constD (z : ℂ) (r : Sec E) (hr : E.SectionOn U r) :
      covD C.D (fun y => z • r y) x (X x) = z • covD C.D r x (X x) := by
    unfold covD
    rw [C.D.leibniz U ho (fun _ => z) _ contMDiffOn_const hr x hx]
    simp [mfderiv_const]
  have dw : covD C.D w x (X x) = diff c x (X x) • s x + c x • covD C.D s x (X x) :=
    C.D.leibniz U ho c s hc hs x hx _
  have dt : covD C.D t x (X x) = mixed C P p x X Y (s x) + secondRot C P p x X Y (s x) +
      rot C P p x (Y x) (covD C.D s x (X x)) := hrot.2
  rw [C.D.add U ho _ _ h₁ h₂ x hx] at he
  refine (LinearMap.congr_fun he (X x)).trans ?_
  change covD C.D (fun y => (1/4:ℂ) • t y) x (X x) +
    covD C.D (fun y => (1/2:ℂ) • w y) x (X x) = _
  rw [constD _ _ ht,constD _ _ hw,dt,dw]
  have ds : covD C.D s x (X x) = total C P α p x (X x) (s x) :=
    fixedDeriv C P f ha hd hf (hu hx) _ _
  rw [ds]
  unfold total c coeff
  module

lemma rotComm (hp : x ∈ P.U p) (v : Tangent M x)
    (sk : ∀ i j, g.g x (leviCivita g (axis P p i) x v) (P.e p x j) =
      -g.g x (leviCivita g (axis P p j) x v) (P.e p x i)) (i : Fin M.dim) :
    rot C P p x v * C.c x (P.e p x i) - C.c x (P.e p x i) * rot C P p x v =
      (4:ℂ) • C.c x (leviCivita g (axis P p i) x v) := by
  let b := P.e p x
  let d j := leviCivita g (axis P p j) x v
  have hb := P.orth p x hp
  have alg (j) :
      C.c x (b j) * C.c x (d j) * C.c x (b i) -
        C.c x (b i) * (C.c x (b j) * C.c x (d j)) =
      ((2:ℂ) * g.g x (b i) (b j)) • C.c x (d j) +
      ((2:ℂ) * g.g x (d i) (b j)) • C.c x (b j) := by
    have he : g.g x (d j) (b i) = -g.g x (d i) (b j) := sk j i
    rw [show ∀ A B D : Module.End ℂ (E.fiber x),
        A * B * D - D * (A * B) = A * (B * D + D * B) - (D * A + A * D) * B
        from by intros; noncomm_ring]
    rw [C.clifford,C.clifford,he,Complex.ofReal_neg,mul_smul_comm,smul_mul_assoc,
      one_mul,mul_one,neg_mul_neg,neg_mul,neg_smul,sub_neg_eq_add,add_comm]
  change (∑ j, C.c x (b j) * C.c x (d j)) * C.c x (b i) -
      C.c x (b i) * (∑ j, C.c x (b j) * C.c x (d j)) = (4:ℂ) • C.c x (d i)
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  have hg (j) : g.g x (b i) (b j) = if i = j then 1 else 0 :=
    congrArg (fun A : Rotation M.dim => A i j) hb
  simp only [alg,Finset.sum_add_distrib,hg,mul_smul,← Finset.smul_sum,← expandVector C b hb]
  simp
  module

lemma curvatureSplit (hl : LineFrame P m N α l)
    (ha : SpinAction P f C.c) (hd : SpinConnection P f α C.D) (hf : Associated P f)
    (ho : IsOpen U) (hu : U ⊆ P.U p) (hx : x ∈ U)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (u : Spinor M.dim)
    (comm : rot C P p x (X x) * rot C P p x (Y x) - rot C P p x (Y x) * rot C P p x (X x) =
      (4:ℂ) • (mixed C P p x X Y - mixed C P p x Y X))
    (hprod : ∀ (r : M → ℂ) (t : Sec E), ScalarOn M U r → E.SectionOn U t →
      E.SectionOn U (fun y => r y • t y))
    (hz : ∀ Z, VectorFieldOn M U Z → ∀ i, VectorFieldOn M U (nabla g Z (axis P p i)))
    (sumRule : ∀ v, ∀ t : Fin M.dim → Sec E, (∀ i, E.SectionOn U (t i)) →
      E.SectionOn U (∑ i, t i) ∧ covD C.D (∑ i, t i) x v = ∑ i, covD C.D (t i) x v)
    (rep : Specs.IndexGeometry.GEO12.TensorCalculus.representsCurvature) :
    bundleCurvature C.D X Y (fixed f p u) x =
      (1/4:ℂ) • grav C (P.e p x) (X x) (Y x) (fixed f p u x) +
      (l p x (bundleCurvature N X Y (unitSec l p) x) / 2) • fixed f p u x := by
  let s := fixed f p u
  have hs : E.SectionOn U s := fun a i => (hf.2 p u a i).mono fun _ h => ⟨hu h.1,h.2⟩
  have deriv (A B : TangentField M) (hB : VectorFieldOn M U B) :=
    secondDerivative C P f (X:=A) hl ha hd hf ho hu hx hB u hprod
      (rotateDerivative C P (X:=A) ho hu hx (hz B hB) (sumRule (A x)) hs)
  have cur : grav C (P.e p x) (X x) (Y x) (s x) =
      secondRot C P p x X Y (s x) - secondRot C P p x Y X (s x) -
        rot C P p x (bracket X Y x) (s x) := by
    simp only [grav,secondRot,rot,LinearMap.sum_apply,Module.End.mul_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : VectorFieldOn M U (axis P p i) := (P.smooth p i).mono hu
    have e := rep M g U ho X Y _ hX hY he x hx
    simp only [show axis P p i x = P.e p x i from rfl] at e
    simp_rw [← e]
    have h := congrArg (fun A : Module.End ℂ (E.fiber x) => C.c x (P.e p x i) (A (s x)))
      (expandVector C _ (P.orth p x (hu hx)) (curvature g X Y (axis P p i) x))
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul] at h
    rw [← h]
    simp only [curvature,map_sub,LinearMap.sub_apply]
    rfl
  have cancel := cancelCross C P (α:=α) X Y (s x) comm
  change covD C.D (bundleNabla C.D Y (fixed f p u)) x (X x) -
    covD C.D (bundleNabla C.D X (fixed f p u)) x (Y x) -
    covD C.D (fixed f p u) x (bracket X Y x) = _
  rw [deriv X Y hY,deriv Y X hX,fixedDeriv C P f ha hd hf (hu hx),
    lineExterior hl ho hu hx hX hY]
  unfold s at cur cancel
  rw [cur,← sub_eq_zero,← cancel]
  module

section TwistCalculation
variable {h : W.Metric} {D : W.Connection} {J : TensorFrame E W T}
  {k : T.Metric} {B : T.Connection} {a : Action T}

lemma twistSum (H : Twist C h D J k B a)
    (b : Frame M x) (u : E.fiber x) (w : W.fiber x)
    (R : Fin M.dim → Fin M.dim → E.fiber x)
    (F : Fin M.dim → Fin M.dim → W.fiber x)
    (z : Fin M.dim → Fin M.dim → ℂ)
    (hR : (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), C.c x (b i) (C.c x (b j) (R i j))) =
      ((scalar g x : ℂ)/4) • u) :
    (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      a x (b i) (a x (b j) (J x ((R i j + z i j • u) ⊗ₜ[ℂ] w) + J x (u ⊗ₜ[ℂ] F i j)))) -
      ((scalar g x : ℂ)/4) • J x (u ⊗ₜ[ℂ] w) =
    ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      a x (b i) (a x (b j) (J x (u ⊗ₜ[ℂ] (F i j + z i j • w)))) := by
  have he (i j) : J x ((R i j + z i j • u) ⊗ₜ[ℂ] w) + J x (u ⊗ₜ[ℂ] F i j) =
      J x (R i j ⊗ₜ[ℂ] w) + J x (u ⊗ₜ[ℂ] (F i j + z i j • w)) := by
    rw [TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.smul_tmul,
      map_add,map_add,add_assoc,add_comm (J x (u ⊗ₜ[ℂ] (z i j • w)))]
  simp only [he,map_add,Finset.sum_add_distrib]
  rw [add_sub_right_comm,sub_eq_zero.mpr (show (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      a x (b i) (a x (b j) (J x (R i j ⊗ₜ[ℂ] w)))) =
       ((scalar g x : ℂ)/4) • J x (u ⊗ₜ[ℂ] w) from ?_),zero_add]
  simp only [H.2.2.1]
  have e := congrArg (fun v => J x (v ⊗ₜ[ℂ] w)) hR
  simpa only [TensorProduct.sum_tmul,map_sum,← TensorProduct.smul_tmul',map_smul] using e

lemma subtractReal (k : T.Metric) (V : EndField T)
    (hv : ∀ x u v, k.h x (V x u) v = k.h x u (V x v)) (r : M → ℂ)
    (hr : ∀ x, star (r x) = r x) (x : M) (u v : T.fiber x) :
    k.h x (V x u - r x • u) v = k.h x u (V x v - r x • v) := by
  have hsub (a b c : T.fiber x) : k.h x (a - b) c = k.h x a c - k.h x b c := by
    rw [sub_eq_add_neg, k.add, ← neg_one_smul ℂ b,k.linear,neg_one_mul,sub_eq_add_neg]
  rw [hsub,hv,k.linear,k.hermitian x (V x v - r x • v),hsub,k.linear,star_sub,
    star_mul,hr,← k.hermitian,← k.hermitian,mul_comm]
end TwistCalculation

open Support.CompatibleDirac Transport.Native TensorCalculus

theorem central : Specs.IndexGeometry.GEO12.SpinC.central := by
  intro n R B z h hz
  have r := SpinAction.representation h
  exact centralLift r.1 r.2.2.1 hz

lemma rotBracket (hp : x ∈ P.U p) (X Y : TangentField M) :
    rot C P p x (X x) * rot C P p x (Y x) - rot C P p x (Y x) * rot C P p x (X x) =
      (4:ℂ) • (mixed C P p x X Y - mixed C P p x Y X) := by
  have h := C0503.commSum (fun i => C.c x (P.e p x i))
    (fun i => (4:ℂ) • C.c x (nabla g X (axis P p i) x))
    (fun i => C.c x (nabla g Y (axis P p i) x))
    (fun i j => (SpinAction.omegaEntry P p x (Y x) i j : ℂ)) (rot C P p x (X x))
    (fun i j => by rw [SpinAction.omegaSkew P p x hp _ i j,Complex.ofReal_neg])
    (fun i => expandVector C _ (P.orth p x hp) _)
    (rotComm C P hp (X x) (SpinAction.omegaSkew P p x hp _))
  simp only [smul_mul_assoc,mul_smul_comm,← Finset.smul_sum,← smul_sub] at h
  exact h

lemma spinCurvature (hl : LineFrame P m N α l) (hf : Associated P f)
    (ha : SpinAction P f C.c) (hd : SpinConnection P f α C.D)
    (hp : x ∈ P.U p) (b : Frame M x) (hb : orthonormal g x b)
    (u : Spinor M.dim) (v w : Tangent M x) :
    bundleCurvature C.D (extend x v) (extend x w) (fixed f p u) x =
      (1/4:ℂ) • grav C b v w (fixed f p u x) +
      (lineCurv N l p x v w / 2) • fixed f p u x := by
  let S := P.U p ∩ (extChartAt M.model x).source
  have ho : IsOpen S := (P.opened p).inter (isOpen_extChartAt_source x)
  have hx : x ∈ S := ⟨hp,mem_extChartAt_source x⟩
  have he (t) : VectorFieldOn M S (extend x t) := (extend_smooth x t).mono inter_subset_right
  have h := curvatureSplit C P f hl ha hd hf ho inter_subset_left hx (he v) (he w) u
    (rotBracket C P hp _ _) (fun _ _ => C0501.secSmul)
    (fun _ hZ i => nabla_smooth g ho hZ ((P.smooth p i).mono inter_subset_left))
    (fun t s hs => C0503.sumD C ho hx s hs t) representsCurvature
  rw [extend_self,extend_self,gravChange C _ b (P.orth p x hp) hb v w _
    (fun y z => (curvatureIdentities M g x v w y z).1)] at h
  exact h

lemma scalarPart (b : Frame M x) (hb : orthonormal g x b) (u : E.fiber x) :
    (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      C.c x (b i) (C.c x (b j) ((1/4 : ℂ) • grav C b (b i) (b j) u))) =
    ((scalar g x : ℂ)/4) • u := by
  apply upperContract C b hb u (firstSkew M g x) _ splitSum
  simp only [grav,map_sum,map_smul]
  exact C0503.contract C b hb u

theorem formula : Specs.IndexGeometry.GEO12.SpinC.formula := by
  intro M g o E L W T P f C m N α _hn hf _hm ha hd h D J k B a H d
  obtain ⟨V,hv,hq⟩ := square (C0501.productModule H)
  let r (x : M) := (scalar g x : ℂ)/4
  refine ⟨fun x => V x - r x • (LinearMap.id : Module.End ℂ (T.fiber x)),
    subtractReal k V hv r (by simp [r]),?_,?_⟩
  · intro l hl p U ho t ht x hx hp b hb u
    let S := U ∩ P.U p ∩ (extChartAt M.model x).source
    have hS : IsOpen S := (ho.inter (P.opened p)).inter (isOpen_extChartAt_source x)
    have hxS : x ∈ S := ⟨⟨hx,hp⟩,mem_extChartAt_source x⟩
    let s := fixed f p (f p x u)
    have hs : E.SectionOn S s := restrictSec (hf.2 p _) fun _ e => e.1.2
    have htS : W.SectionOn S t := restrictSec ht fun _ e => e.1.1
    have he (v) : VectorFieldOn M S (extend x v) := (extend_smooth x v).mono inter_subset_right
    have hq' := ((hq S hS _ (H.2.2.2 S hS s t hs htS).1).2.2 x hxS).2 b hb |>.2
    change V x (J x (s x ⊗ₜ[ℂ] t x)) = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
      a x (b i) (a x (b j) (bundleCurvature B (extend x (b i)) (extend x (b j))
        (pureSection J s t) x)) at hq'
    have hcur (i j) := C0503.pureCurv H hS hxS hs htS (he (b i)) (he (b j))
    have eq : fixed f p (f p x u) x = u := (f p x).symm_apply_apply _
    simp only [hcur,s,spinCurvature C P f hl hf ha hd hp b hb,eq] at hq'
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hq']
    exact twistSum C H b u (t x) (fun i j => (1/4:ℂ) • grav C b (b i) (b j) u)
      (fun i j => bundleCurvature D (extend x (b i)) (extend x (b j)) t x)
      (fun i j => lineCurv N l p x (b i) (b j) / 2) (scalarPart C b hb u)
  · intro U ho s hs
    obtain ⟨_,hV,hD⟩ := hq U ho s hs
    refine ⟨subSmooth hV (C0501.secSmul (C0503.scalarSmooth g) hs),?_⟩
    intro x hx
    change d (d s) x = roughLaplacian g B s x + r x • s x + (V x (s x) - r x • s x)
    exact (show d (d s) x = roughLaplacian g B s x + V x (s x) from (hD x hx).1).trans
      (by abel)

open SpinAction Filter Topology Matrix
open private scalarMulOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction

lemma liftRep {q : M} (hx : x ∈ P.U p ∩ P.U q) :
    (P.A p q x)ᴴ * P.A p q x = 1 ∧ P.A p q x * (P.A p q x)ᴴ = 1 ∧
    ∀ v, P.A p q x * vectorMatrix v =
      vectorMatrix (((P.e p x).toMatrix (P.e q x)).mulVec v) * P.A p q x := by
  obtain ⟨B,z,h,hz,_,eq,_⟩ := P.lift p q x hx
  rw [eq]
  obtain ⟨_,_,hu,hv⟩ := central h hz
  refine ⟨hu,?_,hv⟩
  rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,(representation h).2.1,
    smul_smul,mul_comm,scalarUnit hz,one_smul]

def localVector (p x : M) (v : Tangent M x) := vectorMatrix ⇑((P.e p x).repr v)

lemma intertwine {q : M} (hx : x ∈ P.U p ∩ P.U q) (v : Tangent M x) :
    P.A p q x * localVector P q x v = localVector P p x v * P.A p q x := by
  have h := (liftRep P hx).2.2 ⇑((P.e q x).repr v)
  rw [Module.Basis.toMatrix_mulVec_repr] at h
  exact h

lemma coordinate (hp : x ∈ P.U p) (v : Tangent M x) (i : Fin M.dim) :
    (P.e p x).repr v i = g.g x (P.e p x i) v := by
  have h (j) : g.g x (P.e p x i) (P.e p x j) = if i = j then 1 else 0 :=
    congrArg (fun A : Rotation M.dim => A i j) (P.orth p x hp)
  conv_rhs => rhs; rw [← (P.e p x).sum_repr v]
  rw [map_sum]
  simp [h]

lemma vectorSmooth (ho : IsOpen U) (hu : U ⊆ P.U p) (hX : VectorFieldOn M U X) :
    matSmooth U (fun y => localVector P p y (X y)) := by
  intro i j
  simp only [localVector,vectorMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine contMDiffOn_finsetSum fun k _ => scalarMulOn
    (Complex.ofRealCLM.contMDiff.comp_contMDiffOn ?_) contMDiffOn_const
  exact (g.smooth U ho _ _ ((P.smooth p k).mono hu) hX).congr
    fun y hy => coordinate P (hu hy) _ _

lemma vectorD (ho : IsOpen U) (hu : U ⊆ P.U p) (hX : VectorFieldOn M U X)
    (hx : x ∈ U) (v : Tangent M x) :
    matDiff (fun y => localVector P p y (X y)) x v +
      (spinMatrix P p x v * localVector P p x (X x) - localVector P p x (X x) * spinMatrix P p x v) =
      localVector P p x (leviCivita g X x v) := by
  let a (i : Fin M.dim) (y : M) := (P.e p y).repr (X y) i
  let L i := leviCivita g (axis P p i) x v
  have hs (i) : ScalarOn M U (a i) :=
    (g.smooth U ho _ _ ((P.smooth p i).mono hu) hX).congr fun y hy => coordinate P (hu hy) _ _
  have hd (i) : d (a i) x v + ∑ j, a j x * (P.e p x).repr (L j) i =
      (P.e p x).repr (leviCivita g X x v) i := by
    have h := compatible M g _ (ho.inter (isOpen_extChartAt_source x))
      (extend x v) (axis P p i) X ((extend_smooth x v).mono inter_subset_right)
      ((P.smooth p i).mono (inter_subset_left.trans hu)) (hX.mono inter_subset_left)
      x ⟨hx,mem_extChartAt_source x⟩
    have e : (fun y => g.g y (axis P p i y) (X y)) =ᶠ[𝓝 x] a i :=
      eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => (coordinate P (hu hy) _ _).symm
    rw [d_congr e] at h
    simp only [nabla,extend_self] at h
    have sum : (∑ j, a j x * (P.e p x).repr (L j) i) = -g.g x (L i) (X x) := by
      conv_rhs => arg 1; rhs; rw [← (P.e p x).sum_repr (X x)]
      rw [map_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coordinate P (hu hx),g.symm x (P.e p x i),map_smul,smul_eq_mul]
      change a j x * omegaEntry P p x v j i = -(a j x * omegaEntry P p x v i j)
      rw [omegaSkew P p x (hu hx) _ j i,mul_neg]
    rw [h,sum,coordinate P (hu hx)]
    change g.g x (L i) (X x) + g.g x (P.e p x i) _ + -g.g x (L i) (X x) = _
    abel
  have deriv : matDiff (fun y => localVector P p y (X y)) x v =
      ∑ i, (d (a i) x v : ℂ) • generator M.dim i := by
    ext I J
    simp only [matDiff,Matrix.of_apply,localVector,vectorMatrix,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul]
    have hh (i) : ScalarOn M U (fun y => (a i y : ℂ)) :=
      Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hs i)
    rw [diffSum (fun i y => (a i y : ℂ) * generator M.dim i I J) (ho.mem_nhds hx)
      (fun i => scalarMulOn (hh i) contMDiffOn_const)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : diff (fun y => (a i y : ℂ)) x v = (d (a i) x v : ℂ) :=
      diffCLM (ho.mem_nhds hx) (hs i) Complex.ofRealCLM v
    rw [diffMul (ho.mem_nhds hx) (hh i) (contMDiffOn_const (c:=generator M.dim i I J)),he]
    simp [diff,mfderiv_const]
  rw [deriv]
  simp only [localVector,vectorMatrix,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_sub,spinMatrixComm P p x (hu hx),Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm (f:=fun i j => ((a i x:ℂ) * ((P.e p x).repr (L i) j : ℂ)) • generator M.dim j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hd]
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,add_smul,Finset.sum_smul]

def weight (z d : ℂ) := star z / 2 + (z / 2) * star d

lemma normalizeReal {q : M} (hx : x ∈ P.U p ∩ P.U q) (z : ℂ) :
    RealSpin (weight z (P.det p q x) • P.A p q x) := by
  obtain ⟨B,t,h,ht,_,e,r⟩ := P.lift p q x hx
  have he : weight z (t^2) * t = star z / 2 * t + z / 2 * star t := by
    unfold weight
    rw [star_pow,add_mul,mul_assoc (z / 2),pow_two,mul_assoc (star t),scalarUnit ht,mul_one]
  rw [r,e,smul_smul,he]
  unfold RealSpin
  rw [mul_smul_comm,barSmul,smul_mul_assoc,show chargeMatrix _ * B = _ from pairReal h]
  congr 1
  simp only [star_add,star_mul,star_div₀,star_star,star_ofNat]
  ring

lemma normalizeJet {q : M} (hx : x ∈ P.U p ∩ P.U q)
    (hn : Unitary m N) (hl : LineFrame P m N α l)
    (v : Tangent M x) (z : ℂ) (hz : ‖z‖ = 1) (he : P.det p q x = z^2) :
    RealSpin (star z • (matDiff (P.A p q) x v +
      ((α p x v - α q x v) / 2) • P.A p q x)) := by
  let w := fun y => weight z (P.det p q y)
  let S := P.U p ∩ P.U q
  have hs : S ∈ 𝓝 x := ((P.opened p).inter (P.opened q)).mem_nhds hx
  have hc : ScalarOn M S (fun y => star (P.det p q y)) :=
    Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (P.smoothDet p q)
  have ht := scalarMulOn (contMDiffOn_const (c:=z/2)) hc
  have hw : ScalarOn M S w := contMDiffOn_const.add ht
  have hA : matSmooth S (P.A p q) := P.smoothA p q
  have hh := matDiffReal (F:=fun y => w y • P.A p q y) hs
    (fun i j => scalarMulOn hw (hA i j)) (fun _ hy => normalizeReal P hy z) v
  have hzz : z * star (P.det p q x) = star z := by
    rw [he,star_pow,pow_two,← mul_assoc,mul_comm z,scalarUnit hz,one_mul]
  have h0 : w x = star z := by
    unfold w weight
    linear_combination hzz / 2
  have h1 : diff w x v = star z * ((α p x v - α q x v) / 2) := by
    have dc : diff (fun y => star (P.det p q y)) x v = star (diff (P.det p q) x v) :=
      diffCLM hs (P.smoothDet p q) Complex.conjCLE.toContinuousLinearMap v
    have dg := detGauge P hl hx v
    unfold w weight
    rw [diffAdd hs (contMDiffOn_const (c:=star z / 2)) ht,
      diffMul hs (contMDiffOn_const (c:=z/2)) hc,dc,eq_sub_of_add_eq dg,
      star_sub,star_mul,star_mul,imaginary P hl hn hx.1,imaginary P hl hn hx.2]
    have dz (c : ℂ) : diff (fun _ => c) x v = 0 := by simp [diff]
    rw [dz,dz]
    linear_combination (α p x v - α q x v) / 2 * hzz
  have jet : matDiff (fun y => w y • P.A p q y) x v =
      star z • (matDiff (P.A p q) x v + ((α p x v - α q x v) / 2) • P.A p q x) := by
    ext i j
    change diff (fun y => w y * P.A p q y i j) x v = _
    rw [diffMul hs hw (hA i j),h0,h1]
    simp only [matDiff,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rwa [jet] at hh

section Algebra
variable {n : ℕ} {A D S T G F K : Mat n}

lemma gaugeAlgebra (hu : Aᴴ * A = 1) (hr : A * Aᴴ = 1)
    (ha : A * G = F * A) (hd : D * G = K * A + F * D)
    (ht : A * (T * G - G * T) = (K + (S*F-F*S))*A) :
    (Aᴴ * (D + S*A) - T)*G = G*(Aᴴ * (D + S*A) - T) := by
  have l : Aᴴ * F = G * Aᴴ := by
    calc
      _ = Aᴴ * (F * A) * Aᴴ := by simp [mul_assoc,hr]
      _ = _ := by rw [← ha,← mul_assoc,hu,one_mul]
  have e : (D + S*A)*G = F*(D+S*A) + A*(T*G-G*T) := by
    rw [ht,add_mul,hd,mul_assoc S A G,ha]
    noncomm_ring
  rw [sub_mul,mul_sub,mul_assoc,e,mul_add,← mul_assoc Aᴴ F,l,mul_assoc G,
    ← mul_assoc Aᴴ A,hu,one_mul]
  abel

lemma normalizedGauge (hl : Aᴴ*A = 1) (hr : A*Aᴴ = 1)
    (hs : RealSpin S) (ht : RealSpin T) (ss : Sᴴ = -S) (st : Tᴴ = -T)
    (du : Dᴴ * A + Aᴴ * D = 0)
    (hc : ∀ i, (Aᴴ * (D + S*A) - T) * generator n i =
      generator n i * (Aᴴ * (D + S*A) - T))
    (z r : ℂ) (hz : ‖z‖ = 1) (hi : star r = -r)
    (ha : RealSpin (star z • A)) (hd : RealSpin (star z • (D + r • A))) :
    D + r • A + S*A = A*T := by
  have hj : (star z • A)ᴴ * (star z • A) = 1 := by
    rw [conjTranspose_smul,star_star,smul_mul_assoc,mul_smul_comm,hl,
      smul_smul,mul_comm,scalarUnit hz,one_smul]
  have hk : (star z • A) * (star z • A)ᴴ = 1 := by
    rw [conjTranspose_smul,star_star,smul_mul_assoc,mul_smul_comm,hr,
      smul_smul,scalarUnit hz,one_smul]
  have eq (B : Mat n) : (star z • A)ᴴ * (star z • B) = Aᴴ * B := by
    rw [conjTranspose_smul,star_star,smul_mul_assoc,mul_smul_comm,
      smul_smul,mul_comm,scalarUnit hz,one_smul]
  have h := gaugeUnique hj hk ha hd hs ht ss st (by
    rw [eq,conjTranspose_smul,star_star,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_comm z,scalarUnit hz,one_smul,conjTranspose_add,conjTranspose_smul,
      hi,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,neg_smul]
    exact (by rw [← du]; abel)) (by
    intro i
    rw [mul_smul_comm,← smul_add,eq,add_right_comm D,mul_add,mul_smul_comm,hl,
      add_sub_right_comm,add_mul,mul_add (generator n i),hc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one])
  rw [mul_smul_comm,← smul_add,smul_mul_assoc] at h
  exact smul_right_injective _ (show star z ≠ 0 by
    intro h0
    have := scalarUnit hz
    simp [h0] at this) h
end Algebra

lemma gaugeCommC {q : M} (hx : x ∈ P.U p ∩ P.U q) (v : Tangent M x) (i : Fin M.dim) :
    let A := P.A p q x
    let D := matDiff (P.A p q) x v
    let S := spinMatrix P p x v
    let T := spinMatrix P q x v
    (Aᴴ * (D + S*A) - T) * generator M.dim i =
      generator M.dim i * (Aᴴ * (D + S*A) - T) := by
  let F y := localVector P p y (P.e q y i)
  have ha (y) (hy : y ∈ P.U p ∩ P.U q) : P.A p q y * generator M.dim i = F y * P.A p q y := by
    have e : localVector P q y (P.e q y i) = generator M.dim i := by
      simp [localVector,vectorMatrix,Module.Basis.repr_self,Finsupp.single_apply,ite_smul]
    rw [← e]
    exact intertwine P hy _
  have ho := (P.opened p).inter (P.opened q)
  have hn := ho.mem_nhds hx
  have hX : VectorFieldOn M (P.U p ∩ P.U q) (axis P q i) := (P.smooth q i).mono inter_subset_right
  have hF : matSmooth (P.U p ∩ P.U q) F := vectorSmooth P ho inter_subset_left hX
  have e : (fun y => P.A p q y * generator M.dim i) =ᶠ[𝓝 x] (fun y => F y * P.A p q y) :=
    eventuallyEq_of_mem hn ha
  have h := matDiffCongr e v
  have sm : matSmooth (P.U p ∩ P.U q) (P.A p q) := P.smoothA p q
  rw [matDiffMul hn sm (smoothConst _),matDiffMul hn hF sm,matDiffConst,mul_zero,add_zero] at h
  refine gaugeAlgebra (liftRep P hx).1 (liftRep P hx).2.1 (ha x hx) h ?_
  have t := intertwine P hx (leviCivita g (axis P q i) x v)
  rw [← vectorD P ho inter_subset_left hX hx v] at t
  rw [spinMatrixComm P q x hx.2]
  exact t

def forms (α : LocalForm M) (p x : M) (v : Tangent M x) :=
  spinMatrix P p x v + (α p x v / 2) • (1 : Mat M.dim)

lemma gauge {q : M} (hx : x ∈ P.U p ∩ P.U q)
    (hn : Unitary m N) (hl : LineFrame P m N α l) (v : Tangent M x) :
    matDiff (P.A p q) x v + forms P α p x v * P.A p q x =
      P.A p q x * forms P α q x v := by
  obtain ⟨B,z,h,hz,_,he,hd⟩ := P.lift p q x hx
  have hreal : RealSpin (star z • P.A p q x) := by
    rw [he,smul_smul,scalarUnit hz,one_smul]
    exact pairReal h
  have hi : star ((α p x v - α q x v)/2) = -((α p x v - α q x v)/2) := by
    rw [star_div₀,star_sub,star_ofNat,imaginary P hl hn hx.1,imaginary P hl hn hx.2]
    ring
  have hu := liftRep P hx
  have hS : matSmooth (P.U p ∩ P.U q) (P.A p q) := P.smoothA p q
  have du := matDiffUnit (((P.opened p).inter (P.opened q)).mem_nhds hx) hS
    (fun _ hy => (liftRep P hy).1) v
  have e := normalizedGauge hu.1 hu.2.1 (spinMatrixReal P p x v) (spinMatrixReal P q x v)
    (spinMatrixSkew P p x hx.1 v) (spinMatrixSkew P q x hx.2 v) du (gaugeCommC P hx v)
    z _ hz hi hreal (normalizeJet P hx hn hl v z hz hd)
  unfold forms
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,← e,sub_div,sub_smul]
  abel

abbrev rep (p x : M) := spinCoords P p x
def comp (p : M) (s : Sec (spinBundle P)) (y : M) := rep P p y (s y)

lemma dotFrame (hp : x ∈ P.U p) (u v : (spinBundle P).fiber x) :
    rep P p x u ⬝ᵥ star (rep P p x v) = rep P x x u ⬝ᵥ star (rep P x x v) := by
  have e := (spinAssociated P).1 p x x ⟨hp,P.covers x⟩
  unfold rep
  rw [e u,e v,unitaryDot (liftRep P ⟨hp,P.covers x⟩).1]

def metric : (spinBundle P).Metric where
  h x u v := rep P x x u ⬝ᵥ star (rep P x x v)
  add := by intros; rw [map_add,add_dotProduct]
  linear := by intros; rw [map_smul,smul_dotProduct]; rfl
  hermitian := by intros; simp [dotProduct,star_sum,mul_comm]
  positive x u hu := by
    have h : rep P x x u ≠ 0 := fun e => hu ((rep P x x).injective (e.trans (map_zero _).symm))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change 0 < Complex.re _
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj,
      Complex.re_sum,Complex.ofReal_re]
    apply Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    exact ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  smooth U ho s t hs ht := by
    intro x hx
    have h : ScalarOn M (U ∩ P.U x) (fun y => comp P x s y ⬝ᵥ star (comp P x t y)) :=
      contMDiffOn_finsetSum (f:=fun i y => comp P x s y i * star (comp P x t y i))
        fun i _ => scalarMulOn (coordSmooth P hs x i)
          (Complex.conjCLE.toContinuousLinearMap.contMDiff.comp_contMDiffOn (coordSmooth P ht x i))
    have hh := h.congr (f₁:=fun y => rep P y y (s y) ⬝ᵥ star (rep P y y (t y)))
      (fun y hy => (dotFrame P hy.2 _ _).symm)
    exact (hh.contMDiffAt ((ho.inter (P.opened x)).mem_nhds ⟨hx,P.covers x⟩)).contMDiffWithinAt

def act : Action (spinBundle P) := fun x => {
  toFun := fun v => (rep P x x).symm.toLinearMap.comp
    ((localVector P x x v).mulVecLin.comp (rep P x x).toLinearMap)
  map_add' := by
    intro v w
    ext u
    simp [localVector,vectorMatrix,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    ext u
    have he : localVector P x x (r • v) = (r:ℂ) • localVector P x x v := by
      simp only [localVector,vectorMatrix,map_smul,Finsupp.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.smul_sum,smul_smul]
    change (rep P x x).symm ((localVector P x x (r • v)).mulVec (rep P x x u)) =
      r • (rep P x x).symm ((localVector P x x v).mulVec (rep P x x u))
    rw [he,Matrix.smul_mulVec,map_smul,Complex.coe_smul] }

lemma actFrame (hp : x ∈ P.U p) (v : Tangent M x) (u : (spinBundle P).fiber x) :
    rep P p x (act P x v u) = (localVector P p x v).mulVec (rep P p x u) := by
  have hh : rep P x x (act P x v u) = (localVector P x x v).mulVec (rep P x x u) :=
    (rep P x x).apply_symm_apply _
  have h (w) : rep P p x w = (P.A p x x).mulVec (rep P x x w) :=
    (spinAssociated P).1 p x x ⟨hp,P.covers x⟩ w
  rw [h,h u,hh,mulVec_mulVec,mulVec_mulVec,intertwine P ⟨hp,P.covers x⟩]

lemma actSmooth (ho : IsOpen U) (hX : VectorFieldOn M U X)
    {s : Sec (spinBundle P)} (hs : (spinBundle P).SectionOn U s) :
    (spinBundle P).SectionOn U (fun y => act P y (X y) (s y)) := by
  intro p j
  let i := indexSpin M.dim j
  have hv := vectorSmooth P (ho.inter (P.opened p)) inter_subset_right (hX.mono inter_subset_left)
  have h : ScalarOn M (U ∩ P.U p) (fun y => (localVector P p y (X y)).mulVec (comp P p s y) i) := by
    unfold Matrix.mulVec dotProduct
    apply contMDiffOn_finsetSum
    intro k _
    exact scalarMulOn (hv i k) (coordSmooth P hs p k)
  exact h.congr fun y hy => congrFun (actFrame P hy.2 _ _) i

def localCov (α : LocalForm M) (p : M) (s : Sec (spinBundle P)) (x : M) (v : Tangent M x) :=
  vecDiff (comp P p s) x v + (forms P α p x v).mulVec (comp P p s x)

variable (hn : Unitary m N) (hl : LineFrame P m N α l)

def deriv (hl : LineFrame P m N α l) (s : Sec (spinBundle P)) (x : M) :
    Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ ((spinBundle P).fiber x) where
  toFun v := (rep P x x).symm (localCov P α x s x v)
  map_add' v w := by
    have ha : α x x (v+w) = α x x v + α x x w := by
      simp only [hl.2.2.2 x x (P.covers x),covD,map_add]
    have he (i) : leviCivita g (axis P x i) x (v+w) =
        leviCivita g (axis P x i) x v + leviCivita g (axis P x i) x w :=
      map_add (leviLinear g (diff_of_smooth (P.opened x) (P.covers x) (P.smooth x i))) v w
    have hm : forms P α x x (v+w) = forms P α x x v + forms P α x x w := by
      unfold axis at he
      simp only [forms,spinMatrix,ha,add_div,he,map_add,LinearMap.add_apply,Complex.ofReal_add,
        add_smul,Finset.sum_add_distrib,smul_add]
      abel
    have hd : vecDiff (comp P x s) x (v+w) = vecDiff (comp P x s) x v + vecDiff (comp P x s) x w :=
      funext fun i => map_add _ v w
    unfold localCov
    rw [hm,hd,Matrix.add_mulVec,add_add_add_comm,map_add]
  map_smul' r v := by
    have ha : α x x (r • v) = (r:ℂ) * α x x v := by
      rw [hl.2.2.2 x x (P.covers x),hl.2.2.2 x x (P.covers x)]
      have h : covD N (unitSec l x) x (r • v) = (r:ℂ) • covD N (unitSec l x) x v := by
        rw [Complex.coe_smul]
        exact map_smul (N.D _ x) r v
      change l x x (covD N (unitSec l x) x (r • v)) = _
      rw [h,map_smul]
      rfl
    have he (i) : leviCivita g (axis P x i) x (r • v) =
        r • leviCivita g (axis P x i) x v :=
      map_smul (leviLinear g (diff_of_smooth (P.opened x) (P.covers x) (P.smooth x i))) r v
    have hm : forms P α x x (r • v) = (r:ℂ) • forms P α x x v := by
      unfold axis at he
      unfold forms spinMatrix
      rw [smul_add,smul_comm (r:ℂ) (1/4:ℂ)]
      simp only [ha,he,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
        Finset.smul_sum,smul_smul,mul_div_assoc]
    have hd : vecDiff (comp P x s) x (r • v) = (r:ℂ) • vecDiff (comp P x s) x v := by
      rw [Complex.coe_smul]
      exact funext fun i => map_smul (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => comp P x s y i) x) r v
    unfold localCov
    rw [hm,hd,Matrix.smul_mulVec,← smul_add,map_smul]
    rfl

include hn hl in
lemma derivFrame (ho : IsOpen U) {s : Sec (spinBundle P)} (hs : (spinBundle P).SectionOn U s)
    (hx : x ∈ U) (hp : x ∈ P.U p) (v : Tangent M x) :
    rep P p x (deriv P hl s x v) = localCov P α p s x v := by
  have e (y) (hy : y ∈ P.U p ∩ P.U x) :
      comp P p s y = (P.A p x y).mulVec (comp P x s y) := (spinAssociated P).1 p x y hy _
  have h : comp P p s =ᶠ[𝓝 x] (fun y => (P.A p x y).mulVec (comp P x s y)) :=
    eventuallyEq_of_mem (((P.opened p).inter (P.opened x)).mem_nhds ⟨hp,P.covers x⟩) e
  have hh : rep P x x (deriv P hl s x v) = localCov P α x s x v := (rep P x x).apply_symm_apply _
  have he (u) : rep P p x u = (P.A p x x).mulVec (rep P x x u) :=
    (spinAssociated P).1 p x x ⟨hp,P.covers x⟩ u
  have hv := ((ho.inter (P.opened p)).inter (P.opened x)).mem_nhds ⟨⟨hx,hp⟩,P.covers x⟩
  have hA : matSmooth (U ∩ P.U p ∩ P.U x) (P.A p x) :=
    fun i j => (P.smoothA p x i j).mono (fun _ h => ⟨h.1.2,h.2⟩)
  rw [he,hh]
  unfold localCov
  rw [vecDiffCongr h,vecDiffMul (u:=comp P x s) hv hA (fun i =>
    (coordSmooth P hs x i).mono (fun _ t => ⟨t.1.1,t.2⟩)),h.self_of_nhds,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← gauge P ⟨hp,P.covers x⟩ hn hl,
    Matrix.add_mulVec]
  abel

include hl in
lemma formsSmooth (ho : IsOpen U) (hu : U ⊆ P.U p) (hX : VectorFieldOn M U X) :
    matSmooth U (fun y => forms P α p y (X y)) := by
  intro I J
  simp only [forms,spinMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    div_eq_mul_inv]
  refine ContMDiffOn.add (scalarMulOn contMDiffOn_const ?_)
    (scalarMulOn (scalarMulOn (coeffSmooth hl ho hu hX) contMDiffOn_const) contMDiffOn_const)
  refine contMDiffOn_finsetSum fun i _ => contMDiffOn_finsetSum fun j _ =>
    scalarMulOn (Complex.ofRealCLM.contMDiff.comp_contMDiffOn ?_) contMDiffOn_const
  exact g.smooth U ho _ _ (nabla_smooth g ho hX ((P.smooth p i).mono hu)) ((P.smooth p j).mono hu)

def conn (hn : Unitary m N) (hl : LineFrame P m N α l) : (spinBundle P).Connection where
  D := deriv P hl
  smooth U ho s X hs hX := by
    intro p j
    let i := indexSpin M.dim j
    have hv := ho.inter (P.opened p)
    have h : ScalarOn M (U ∩ P.U p) (fun y => localCov P α p s y (X y) i) := by
      apply ContMDiffOn.add
      · exact DeRhamSquare.dir_smooth hv (coordSmooth P hs p i) (hX.mono inter_subset_left)
      unfold Matrix.mulVec dotProduct
      apply contMDiffOn_finsetSum
      intro k _
      exact scalarMulOn (formsSmooth P hl hv inter_subset_right (hX.mono inter_subset_left) i k)
        (coordSmooth P hs p k)
    exact h.congr fun y hy => congrFun (derivFrame P hn hl ho hs hy.1 hy.2 (X y)) i
  locality U ho s t _ _ he x hx := by
    apply LinearMap.ext
    intro v
    have e : comp P x s =ᶠ[𝓝 x] comp P x t :=
      eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => congrArg (rep P x y) (he y hy)
    change (rep P x x).symm (localCov P α x s x v) = (rep P x x).symm (localCov P α x t x v)
    rw [localCov,localCov,vecDiffCongr e,e.self_of_nhds]
  add U ho s t hs ht x hx := by
    apply LinearMap.ext
    intro v
    have e : comp P x (fun y => s y + t y) = fun y => comp P x s y + comp P x t y :=
      funext fun y => map_add _ _ _
    have d : vecDiff (fun y => comp P x s y + comp P x t y) x v =
        vecDiff (comp P x s) x v + vecDiff (comp P x t) x v :=
      funext fun i => diffAdd ((ho.inter (P.opened x)).mem_nhds ⟨hx,P.covers x⟩)
        (coordSmooth P hs x i) (coordSmooth P ht x i) v
    change (rep P x x).symm (localCov P α x (fun y => s y + t y) x v) =
      (rep P x x).symm (localCov P α x s x v) + (rep P x x).symm (localCov P α x t x v)
    unfold localCov
    rw [e,d,Matrix.mulVec_add,add_add_add_comm,map_add]
  leibniz U ho r s hr hs x hx v := by
    have e : comp P x (fun y => r y • s y) = fun y => r y • comp P x s y :=
      funext fun y => map_smul _ _ _
    have d : vecDiff (fun y => r y • comp P x s y) x v =
        diff r x v • comp P x s x + r x • vecDiff (comp P x s) x v :=
      funext fun i => diffMul ((ho.inter (P.opened x)).mem_nhds ⟨hx,P.covers x⟩)
        (hr.mono inter_subset_left) (coordSmooth P hs x i) v
    change (rep P x x).symm (localCov P α x (fun y => r y • s y) x v) =
      diff r x v • s x + r x • (rep P x x).symm (localCov P α x s x v)
    unfold localCov
    rw [e,d,Matrix.mulVec_smul,add_assoc,← smul_add,map_add,map_smul,map_smul,comp,
      LinearEquiv.symm_apply_apply]

include hn hl
lemma connAt (s : Sec (spinBundle P)) (x : M) (v : Tangent M x) :
    rep P x x (covD (conn P hn hl) s x v) = localCov P α x s x v :=
  (rep P x x).apply_symm_apply _

lemma unitaryConn : Unitary (metric P) (conn P hn hl) := by
  intro U ho s t hs ht x hx v
  have hv := (ho.inter (P.opened x)).mem_nhds ⟨hx,P.covers x⟩
  have e : (fun y => (metric P).h y (s y) (t y)) =ᶠ[𝓝 x]
      (fun y => comp P x s y ⬝ᵥ star (comp P x t y)) :=
    eventuallyEq_of_mem hv fun _ hy => (dotFrame P hy.2 _ _).symm
  have h : (forms P α x x v)ᴴ = -forms P α x x v := by
    rw [forms,conjTranspose_add,spinMatrixSkew P x x (P.covers x),conjTranspose_smul,
      conjTranspose_one,star_div₀,star_ofNat,imaginary P hl hn (P.covers x),neg_div,
      neg_smul,neg_add]
  rw [diffCongr e,diffDot (s:=comp P x s) (t:=comp P x t) hv
    (coordSmooth P hs x) (coordSmooth P ht x)]
  change _ = rep P x x (covD (conn P hn hl) s x v) ⬝ᵥ star (comp P x t x) +
    comp P x s x ⬝ᵥ star (rep P x x (covD (conn P hn hl) t x v))
  rw [connAt,connAt,localCov,localCov,add_dotProduct,star_add,dotProduct_add,skewDot h]
  abel

lemma compatConn (ho : IsOpen U) (hX : VectorFieldOn M U X)
    {s : Sec (spinBundle P)} (hs : (spinBundle P).SectionOn U s)
    (hx : x ∈ U) (v : Tangent M x) :
    covD (conn P hn hl) (fun y => act P y (X y) (s y)) x v =
      act P x (leviCivita g X x v) (s x) + act P x (X x) (covD (conn P hn hl) s x v) := by
  let A (y) := localVector P x y (X y)
  have hv := ho.inter (P.opened x)
  have hp := P.covers x
  have he : comp P x (fun y => act P y (X y) (s y)) =ᶠ[𝓝 x]
      (fun y => (A y).mulVec (comp P x s y)) :=
    eventuallyEq_of_mem ((P.opened x).mem_nhds hp) fun y hy => actFrame P hy _ _
  have hA : matSmooth (U ∩ P.U x) A :=
    vectorSmooth P hv inter_subset_right (hX.mono inter_subset_left)
  have e : matDiff A x v + (forms P α x x v * A x - A x * forms P α x x v) =
      localVector P x x (leviCivita g X x v) := by
    rw [forms,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,add_sub_add_right_eq_sub]
    exact vectorD P hv inter_subset_right (hX.mono inter_subset_left) ⟨hx,hp⟩ v
  apply (rep P x x).injective
  rw [map_add,actFrame P hp,actFrame P hp,connAt,connAt]
  unfold localCov
  rw [vecDiffCongr he,he.self_of_nhds,vecDiffMul (u:=comp P x s) (hv.mem_nhds ⟨hx,hp⟩)
    hA (coordSmooth P hs x),matrixConnectionRule,e]
  rfl

def moduleC (hn : Unitary m N) (hl : LineFrame P m N α l) :
    CliffordModule g (spinBundle P) where
  closed := P.closed
  h := metric P
  D := conn P hn hl
  unitary := unitaryConn P hn hl
  c := act P
  smooth _ ho _ _ hX hs := actSmooth P ho hX hs
  clifford x v w := by
    have hg : g.g x v w = ∑ i, (P.e x x).repr v i * (P.e x x).repr w i := by
      conv_lhs => lhs; rhs; rw [← (P.e x x).sum_repr v]
      rw [map_sum,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,LinearMap.smul_apply,coordinate P (P.covers x) w]
      rfl
    ext u
    apply (rep P x x).injective
    simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_add,map_smul,actFrame P (P.covers x),localVector,
      Matrix.mulVec_mulVec,← Matrix.add_mulVec,(clifford _ _).2,
      Matrix.smul_mulVec,Matrix.one_mulVec,hg]
  skew x v u w := by
    change rep P x x (act P x v u) ⬝ᵥ star (rep P x x w) =
      -(rep P x x u ⬝ᵥ star (rep P x x (act P x v w)))
    rw [actFrame P (P.covers x),actFrame P (P.covers x)]
    exact skewDot (clifford _ 0).1 _ _
  compatible _ ho _ _ hX hs _ hx v := compatConn P hn hl ho hX hs hx v

omit hn hl in
theorem descent : Specs.IndexGeometry.GEO12.SpinC.descent := by
  intro M g o L P m N α H
  obtain ⟨l,hl⟩ := lineFrames H
  refine ⟨spinBundle P,spinCoords P,moduleC P H.1 hl,spinAssociated P,?_,?_,?_⟩
  · intro p x hp u v
    exact (dotFrame P hp u v).symm
  · intro p x hp i u
    change rep P p x (act P x (P.e p x i) u) = _
    rw [actFrame P hp]
    have e : localVector P p x (P.e p x i) = generator M.dim i := by
      simp [localVector,vectorMatrix,Module.Basis.repr_self,Finsupp.single_apply,ite_smul]
    rw [e]
  · refine ⟨by simp only [ite_true]; exact ⟨L,m,N,H⟩,?_⟩
    intro p U ho hu s hs x hx v i
    have h := derivFrame P H.1 hl ho hs hx (hu hx) v
    rw [localCov,forms,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← add_assoc] at h
    exact congrFun h i

end IndexGeometry.GEO12.SpinC
