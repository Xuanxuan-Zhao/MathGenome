import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_A3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SixPlane

noncomputable section
namespace IndexGeometry.TOP05.LowOrthogonal
open ClassicalGroups SixPlane SixPlane.LoopIndex SixPlane.Finish
open JointTopology.Bundles.Clutch P202Specs.Topology JointTopology.Homotopy
open JointTopology.EulerOb (S asContinuous)
open Matrix Submodule Metric
open scoped unitInterval
open private mat reflMat refl_cont column col_serre embed_standard col_range from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups
open private rimHomeo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
open private movePi from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/- We compute the image of stabilization directly. The normalized Clifford
map lifts the product of two hyperplane reflections. The detector of
SixPlane takes value one on this lift, so the product generates π₅ O(6). -/
def spin (v : S 6) : SU ℂ 4 :=
  ⟨cliff v,by
    obtain ⟨a,ha⟩ := X_unit v.val (mem_sphere_zero_iff_norm.mp v.property)
    change (X v.val).det = 1
    rw [← ha,a.property]⟩

def pair (u w : S 6) : SU ℂ 4 :=
  ⟨(spin u).val * (spin w).val⁻¹,by
    change ((spin u).val.val * star (spin w).val.val).det = 1
    rw [det_mul,(spin u).property,one_mul]
    simpa only [det_mul,(spin w).property,mul_one,det_one] using
      congrArg Matrix.det (spin w).val.property.1⟩

lemma pair_matrix (u w : S 6) :
    orth (pair u w) = reflMat u.val * reflMat w.val := by
  apply Subtype.ext
  apply ext_iff_mulVec.mpr
  intro v
  let z : E := WithLp.toLp 2 v
  rw [reflMat,reflMat,← map_mul]
  change (orth _).val.mulVec z.ofLp = (mat _).val.mulVec z.ofLp
  rw [mat_vec]
  refine congrArg (fun x : E => x.ofLp) (show WithLp.toLp 2 ((orth (pair u w)).val.mulVec z.ofLp) = _ from ?_)
  apply X_inj
  rw [orth_X]
  change act (X u.val * star (X w.val)) (X z) =
    X ((ℝ ∙ u.val)ᗮ.reflection ((ℝ ∙ w.val)ᗮ.reflection z))
  have ht : (star (X w.val))ᵀ = -star (X w.val) := by
    change star ((X w.val)ᵀ) = _
    rw [(X_fixed _).1,star_neg]
  rw [X_reflect _ _ (mem_sphere_zero_iff_norm.mp u.property),
    X_reflect _ _ (mem_sphere_zero_iff_norm.mp w.property),act,transpose_mul,ht,(X_fixed _).1]
  simp [star_mul,Matrix.mul_assoc]

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
lemma entry {n : ℕ} (v : Vec n) (i j : Fin n) :
    (reflMat v).val i j = (if i = j then 1 else 0) - 2 * (v j / ‖v‖^2) * v i := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change LinearMap.toMatrixOrthonormal e (ℝ ∙ v)ᗮ.reflection.toLinearMap i j = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  change inner ℝ (e i) ((ℝ ∙ v)ᗮ.reflection (e j)) = _
  simp [reflection_orthogonal_apply,reflection_singleton_apply,e,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
  ring

def pad {n : ℕ} (v : Vec n) (t : ℝ) : Vec (n+1) := WithLp.toLp 2 (Fin.snoc v.ofLp t : Fin (n+1) → ℝ)
lemma pad_block {n : ℕ} (v : Vec n) : reflMat (pad v 0) = (step ℝ n).map (reflMat v) := by
  have h : ‖pad v 0‖^2 = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
    simp [pad]
  apply Subtype.ext
  rw [step_std]
  ext i j
  rw [entry,h]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [block,entry,pad]
  exact Ne.symm (Fin.castSucc_ne_last _)

def v (x : Rim 6) := (rimHomeo 6).symm x

def rot (b : Rim 6) : C(Rim 6,SU ℂ 4) :=
  ⟨fun x => pair (v x) (v b),by
    apply Continuous.subtype_mk
    exact (cliff.continuous.comp (rimHomeo 6).symm.continuous).mul continuous_const⟩

lemma rot_base (b : Rim 6) : rot b b = origin ℂ 4 :=
  Subtype.ext (mul_inv_cancel _)

def gen (b : Rim 6) : T ℝ b 6 :=
  ⟨⟨_,orth_cont.comp (rot b).continuous⟩,
    (congrArg orth (rot_base b)).trans orth_origin⟩

lemma gen_one (d : Detector) (b : Rim 6) : d.χ (a (gen b)) = 1 := by
  have hl : rot b = lift (j := 5) (by decide) (gen b) :=
    (lifts (j := 5) (by decide) (gen b)).choose_spec.2 _ ⟨rot_base b,rfl⟩
  have e : a (gen b) = cliff * ContinuousMap.const _ (cliff (v b))⁻¹ := by
    apply ContinuousMap.ext
    intro x
    change (lift (j := 5) (by decide) (gen b) (rimHomeo 6 x)).val = _
    rw [← hl]
    exact congrArg (fun y => cliff y * (cliff (v b))⁻¹) ((rimHomeo 6).symm_apply_apply x)
  rw [e,d.add,const_zero,add_zero,d.detects]

/-- Push each normal toward the new axis. At the endpoint the two
reflections coincide, and at the basepoint they coincide throughout. -/
def slide (t : I) (x : Rim 6) := pad ((1-(t : ℝ)) • (v x).val) t

lemma slide_ne (t : I) (x : Rim 6) : slide t x ≠ 0 := by
  intro h
  have ht := congrArg (fun z : Vec 7 => z (Fin.last 6)) h
  change (Fin.snoc ((1-(t : ℝ)) • (v x).val).ofLp (t : ℝ) : Fin 7 → ℝ) (Fin.last 6) = 0 at ht
  rw [Fin.snoc_last] at ht
  have hv : (v x).val = 0 := by
    ext i
    simpa [slide,pad,ht] using congrArg (fun z : Vec 7 => z i.castSucc) h
  have := mem_sphere_zero_iff_norm.mp (v x).property
  simp [hv] at this

lemma slide_cont : Continuous (fun p : I × Rim 6 => reflMat (slide p.1 p.2)) := by
  apply refl_cont.comp (f := fun p : I × Rim 6 => ⟨slide p.1 p.2,slide_ne _ _⟩)
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 _).comp ?_
  apply continuous_pi
  intro i
  cases i using Fin.lastCases
  · change Continuous (fun p : I × Rim 6 => (Fin.snoc ((1-(p.1 : ℝ)) • (v p.2).val).ofLp (p.1 : ℝ) : Fin 7 → ℝ) (Fin.last 6))
    simp only [Fin.snoc_last]
    fun_prop
  · simp [v]
    fun_prop

lemma square_one {n} (w : Vec n) : reflMat w * reflMat w = 1 := by
  rw [reflMat,← map_mul,reflection_mul_reflection,map_one]

lemma kill (b : Rim 6) : push ℝ b 6 (cls (gen b)) = 0 := by
  change cls ((step ℝ 6).comp (gen b)) = cls (neutral ℝ b 7)
  apply cls_eq.mpr
  refine ⟨{ toFun := fun p => reflMat (slide p.1 p.2) * reflMat (slide p.1 b)
            continuous_toFun := slide_cont.mul (slide_cont.comp (f := fun p : I × Rim 6 => (p.1,b)) (continuous_fst.prodMk continuous_const))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    change _ = (step ℝ 6).map (orth (pair (v x) (v b)))
    simp only [slide,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,one_smul,pad_block,pair_matrix]
    apply Subtype.ext
    rw [UnitaryGroup.mul_val,step_std,step_std,step_std,block_mul,one_mul]
  · intro x
    change _ = (1 : U ℝ 7)
    simp only [slide,show ((1 : I) : ℝ) = 1 from rfl,sub_self,zero_smul,square_one]
  · intro t x hx
    obtain rfl : x = b := hx
    refine (square_one (slide t x)).trans ?_
    exact ((step ℝ 6).comp (gen x)).point.symm

def coord {r} {b : Rim r} {L : T ℝ b 6 → ℤ} (h : SixPlaneSpec.Cyclic b L) :
    ClassicalGroups.Classes ℝ b 6 ≃+ ℤ := by
  let f : ClassicalGroups.Classes ℝ b 6 →+ ℤ := AddMonoidHom.mk'
    (Quotient.lift L (fun g k e => (h.2.2 g k).mpr e)) (by
      rintro ⟨g⟩ ⟨k⟩
      exact h.2.1 g k)
  exact AddEquiv.ofBijective f ⟨by
    rintro ⟨g⟩ ⟨k⟩ e
    exact cls_eq.mpr ((h.2.2 g k).mp e),fun x => by
      obtain ⟨g,hg⟩ := h.1 x
      exact ⟨cls g,hg⟩⟩

lemma five (b : Rim 6) : Subsingleton (ClassicalGroups.Classes ℝ b 7) := by
  obtain ⟨d⟩ := detector
  let e := coord (coordinates d b).1
  have hz (x : ClassicalGroups.Classes ℝ b 6) : push ℝ b 6 x = 0 := by
    have hx : x = e x • cls (gen b) := by
      apply e.injective
      rw [map_zsmul,show e (cls (gen b)) = 1 from gen_one d b]
      simp
    rw [hx,map_zsmul,kill,smul_zero]
  have all (x : ClassicalGroups.Classes ℝ b 7) : x = 0 := by
    obtain ⟨g⟩ := x
    obtain ⟨k,hk⟩ := (((stability 6 (by decide)).1 _ step_std).2 5 b).1 (by decide) g
    exact (cls_eq.mpr hk).symm.trans (hz (cls k))
  exact ⟨fun x y => (all x).trans (all y).symm⟩

lemma pi_trivial {r n : ℕ} (b : Rim (r+2)) (h : Subsingleton (ClassicalGroups.Classes ℝ b n)) :
    Subsingleton (HigherPi (r+1) (U ℝ n) 1) := by
  obtain ⟨_,F,_,_,_,_,_,_,hs,he,_⟩ := higher r b (U ℝ n)
  constructor
  intro x y
  obtain ⟨g,rfl⟩ := hs x
  obtain ⟨k,rfl⟩ := hs y
  exact (he _ _).mpr (cls_eq.mp (h.elim _ _))

lemma pi_five (b : Rim 6) : Nonempty (Additive (HigherPi 5 (U ℝ 6) 1) ≃+ ℤ) := by
  obtain ⟨_,F,_,_,_,_,hf,_,hs,he,_⟩ := higher 4 b (U ℝ 6)
  let f : ClassicalGroups.Classes ℝ b 6 →+ Additive (HigherPi 5 (U ℝ 6) 1) :=
    AddMonoidHom.mk' (Quotient.lift (fun g => Additive.ofMul (cubeClass (F g)))
      (fun g h e => congrArg Additive.ofMul ((he g h).mpr e))) (by
        rintro ⟨g⟩ ⟨k⟩
        refine congrArg Additive.ofMul (cube_product (F g) (F k) (F (ClassicalGroups.product g k)) ?_)
        intro t
        change (F (ClassicalGroups.product g k)).val t = (F g).val t * (F k).val t
        simp only [hf]
        rfl)
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨g⟩ ⟨k⟩ e
      exact cls_eq.mpr ((he g k).mp (congrArg Additive.toMul e))
    · intro x
      obtain ⟨g,hg⟩ := hs x.toMul
      exact ⟨cls g,congrArg Additive.ofMul hg⟩
  obtain ⟨_,hc⟩ := SixPlane.groups.1 5 (.inr rfl) b
  exact ⟨(AddEquiv.ofBijective f h).symm.trans (coord hc)⟩

lemma inj_delta {A B : Type} [Group A] [Group B] (e : Additive A ≃+ ℤ)
    (f : Additive B ≃+ ℤ) (d : A → B) (hd : ∀ a b, d (a*b) = d a * d b)
    (hs : Function.Surjective d) : Function.Injective d := by
  let D := AddMonoidHom.mk' (fun a : Additive A => Additive.ofMul (d a.toMul))
    (fun x y => congrArg Additive.ofMul (hd x.toMul y.toMul))
  let l := (f.toAddMonoidHom.comp D).comp e.symm.toAddMonoidHom
  have hm (z : ℤ) : l z = z * l 1 := by simpa using map_zsmul l z (1 : ℤ)
  have he (x : A) : l (e (Additive.ofMul x)) = f (Additive.ofMul (d x)) := by
    simp [l,D]
  obtain ⟨a,ha⟩ := hs (f.symm 1).toMul
  have hn : l 1 ≠ 0 := by
    have h := he a
    rw [hm,ha] at h
    change _ = f (f.symm 1) at h
    rw [f.apply_symm_apply] at h
    exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  intro x y h
  have hv := (he x).trans ((congrArg (fun z => f (Additive.ofMul z)) h).trans (he y).symm)
  rw [hm (e (Additive.ofMul x)),hm (e (Additive.ofMul y))] at hv
  exact congrArg Additive.toMul (e.injective (mul_right_cancel₀ hn hv))

open C1_8.Spec C1_4.Spec

/-- Exactness and π₅ O(7) = 0 make the last-column boundary surjective.
Both its source and target are infinite cyclic, so its kernel vanishes.
Thus π₆ O(7) is an image of the trivial π₆ O(6). -/
lemma six_pi (b : Rim 6) (c : Rim 7) : Subsingleton (HigherPi 6 (U ℝ 7) 1) := by
  let p := column ℝ 6
  let i := step ℝ 6
  let e : U ℝ 6 ≃ₜ F p 1 := (embed_standard i step_std).toHomeomorph.trans
    (Homeomorph.setCongr (col_range i step_std))
  have he : e 1 = pt p 1 := Subtype.ext i.point
  have h5 := pi_trivial (r := 4) b (five b)
  have h6 : Subsingleton (ClassicalGroups.Classes ℝ c 6) := by
    constructor
    rintro ⟨g⟩ ⟨h⟩
    exact cls_eq.mpr (SixPlane.groups.2 6 (.inr (.inr rfl)) c g h)
  have hU := pi_trivial (r := 5) c h6
  have h6' := (movePi 5 e he).symm.injective.subsingleton
  let := ClassicalGroups.matrixCountable (K := ℝ) (n := 7)
  obtain ⟨L,_,_,_,_,hm,hker,hran,hproj,_⟩ := C1_8.sequence p (col_serre i step_std) 1
  obtain ⟨⟨q,hq⟩,hd⟩ := JointTopology.EulerOb.higher 4 (p 1)
  obtain ⟨D,_⟩ := hd q hq (p 1)
  obtain ⟨A⟩ := pi_five b
  have hinj := inj_delta D ((movePi 4 e he).symm.toAdditive.trans A)
    (delta p 1 L 4) (hm 4) (fun x => (hker 4 x).mpr (h5.elim _ _))
  have hs : Function.Surjective (higherInduced 5 (incl (pt p 1))) := by
    intro x
    apply (hran 5 x).mpr
    apply hinj
    exact ((hproj 4 _).mp ⟨x,rfl⟩).trans ((hproj 4 _).mp ⟨1,map_one _⟩).symm
  exact hs.subsingleton

lemma six (c : Rim 7) : Subsingleton (ClassicalGroups.Classes ℝ c 7) := by
  let b := rimHomeo 6 ⟨EuclideanSpace.single 0 1,by simp⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := higher 5 c (U ℝ 7)
  constructor
  rintro ⟨g⟩ ⟨h⟩
  exact cls_eq.mpr ((he g h).mp ((six_pi b c).elim _ _))

lemma propagate {j m n : ℕ} (b : Rim (j+1)) (hm : j < m) (hn : m ≤ n)
    (h : Subsingleton (ClassicalGroups.Classes ℝ b m)) : Subsingleton (ClassicalGroups.Classes ℝ b n) := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have hs : Function.Surjective (push ℝ b n) := by
      rintro ⟨g⟩
      obtain ⟨k,hk⟩ := (((stability n (by omega)).1 _ step_std).2 j b).1 (by omega) g
      exact ⟨cls k,cls_eq.mpr hk⟩
    exact hs.subsingleton

lemma three (b : Rim 4) (n : ℕ) (hn : 5 ≤ n) : Nonempty (ClassicalGroups.Classes ℝ b n ≃+ ℤ) := by
  obtain ⟨_,hc⟩ := SixPlane.groups.1 3 (.inl rfl) b
  have eqv (m : ℕ) (hm : 5 ≤ m) : ClassicalGroups.Classes ℝ b m ≃+ ClassicalGroups.Classes ℝ b (m+1) :=
    AddEquiv.ofBijective _ (push_bij (real_range (j := 3) b) hm)
  induction n,hn using Nat.le_induction with
  | base => exact ⟨(eqv 5 le_rfl).trans (coord hc)⟩
  | succ n hn ih => exact ⟨(eqv n hn).symm.trans ih.some⟩

theorem result : table := by
  refine ⟨ClassicalGroups.components,low,?_,?_⟩
  · intro n hn b
    obtain ⟨e⟩ := three b n hn
    refine ⟨fun g => e (cls g),?_,fun g h => map_add e (cls g) (cls h),fun g h => ?_⟩
    · intro z
      obtain ⟨⟨g⟩,hg⟩ := e.surjective z
      exact ⟨g,hg⟩
    · rw [e.injective.eq_iff,cls_eq]
  · intro j hj hk n hn b g h
    apply cls_eq.mp
    suffices Subsingleton (ClassicalGroups.Classes ℝ b n) from this.elim _ _
    interval_cases j
    · apply propagate (j := 4) (m := 6) b (by decide) hn
      constructor
      rintro ⟨x⟩ ⟨y⟩
      exact cls_eq.mpr (SixPlane.groups.2 4 (.inr (.inl rfl)) b x y)
    · exact propagate (j := 5) b (by decide) hn (five b)
    · exact propagate (j := 6) (m := 7) b (by decide) (by omega) (six b)

end IndexGeometry.TOP05.LowOrthogonal
