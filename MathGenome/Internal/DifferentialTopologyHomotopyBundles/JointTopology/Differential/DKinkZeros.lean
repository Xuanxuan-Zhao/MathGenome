import Mathlib.LinearAlgebra.Matrix.Block
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DKinkZeros
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DKinkMap
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace JointTopology.Kink
open DoubleData Filter Matrix
open scoped Topology ContDiff
variable {m : ℕ} [NeZero m] {θ : ℝ → ℝ} {R t : ℝ} {w : X m}

lemma root_bounds : 0 < rootSq ∧ rootSq < 1 := by
  unfold rootSq
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

lemma root_eq : t^2 = rootSq ↔ (1+t^2)^2 = 2*(1-t^2) := by
  unfold rootSq
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor
  · intro e
    rw [e]
    nlinarith
  · intro e
    have h1 : (t^2+2)^2 = Real.sqrt 5 ^ 2 := by linarith
    have := (sq_eq_sq₀ (by positivity : 0 ≤ t^2+2) (Real.sqrt_nonneg 5)).mp h1
    linarith

omit [NeZero m] in
lemma inner_a (h : Cutoff θ) (hr : 2 < R) {x : X m} (hx : radiusSq x < R^2) :
    a θ R x = 1 / denom x := by
  have hp : 0 < R^2 := by nlinarith
  rw [a, h.inner (radiusSq x / R^2) ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le,
     (div_le_iff₀ hp).mpr (by simpa using hx.le)⟩]

def b (θ : ℝ → ℝ) (R : ℝ) (x : X m) :=
  fderiv ℝ (a θ R) x (axis m 1)

lemma inner_b (h : Cutoff θ) (hr : 2 < R) {x : X m} (hx : radiusSq x < R^2) :
    b θ R x = -2*x 0/((1+x 0^2)*denom x) := by
  let p := path x (axis m 1)
  let c := ∏ i ∈ Finset.univ.erase (0 : Fin m), (1+x i^2)
  have he (s : ℝ) : denom (p s) = (1+p s 0^2)*c := by
    unfold denom
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [p,path,axis,(Finset.mem_erase.mp hi).1]
  have hp : p 0 = x := path_zero _ _
  have hc := he 0
  rw [hp] at hc
  have hd : HasDerivAt (denom ∘ p) (2*x 0*c) 0 := by
    simp only [Function.comp_def, he]
    simpa [p] using ((((path_deriv x (axis m 1) 0).pow 2).const_add 1).mul_const c)
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), radiusSq (p s) < R^2 :=
    (smoothRadius.continuous.continuousAt.comp
      (show ContinuousAt p 0 from (hasDerivAt_pi.mpr (path_deriv x (axis m 1))).continuousAt)).eventually
        (gt_mem_nhds (by simpa [hp]))
  apply (along (smoothA h R) x (axis m 1)).unique
  have hd' := (hasDerivAt_const (0:ℝ) (1:ℝ)).div hd (by
    simp only [Function.comp_apply,hp]; exact (denom_pos x).ne')
  simp only [Function.comp_apply,hp] at hd'
  convert hd'.congr_of_eventuallyEq (f₁ := a θ R ∘ p) (by
    filter_upwards [hn] with s hs using inner_a h hr hs) using 1
  have := denom_pos x
  field_simp
  rw [hc]
  ring


lemma bound_axis (h : Cutoff θ) (hr : 2 < R) (ht : R^2 ≤ t^2) :
    a θ R (axis m t) + t*b θ R (axis m t) < 1/2 := by
  have rp : 0 < R^2 := by nlinarith
  have tp : 0 < t^2 := by linarith
  let g := fun s : ℝ => θ (s/R^2)/(1+s)
  have hg : AntitoneOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    have hn : 0 ≤ θ (y/R^2) := by
      rcases le_total (y/R^2) 4 with he|he
      · have := h.anti (Set.mem_Ici.mpr (div_nonneg hy rp.le)) (by norm_num : (4:ℝ) ∈ Set.Ici 0) he
        rwa [h.outer 4 le_rfl] at this
      rw [h.outer _ he]
    have hle := (h.anti (Set.mem_Ici.mpr (div_nonneg hx rp.le))
      (Set.mem_Ici.mpr (div_nonneg hy rp.le)) (div_le_div_of_nonneg_right hxy rp.le))
    exact div_le_div₀ (hn.trans hle) hle (by positivity) (by linarith)
  have dg : DifferentiableAt ℝ g (t^2) := by
    have := h.smooth.differentiable (by simp)
    unfold g
    fun_prop (disch := positivity)
  have hn : deriv g (t^2) ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds tp)]
    exact hg.derivWithin_nonpos
  have hb : b θ R (axis m t) = deriv g (t^2) * (2*t) := by
    apply (along (smoothA h R) (axis m t) (axis m 1)).unique
    have he : a θ R ∘ path (axis m t) (axis m 1) = g ∘ (fun s => (t+s)^2) := by
      ext s
      have ep : path (axis m t) (axis m 1) s = axis m (t+s) := by
        ext i
        by_cases hi : i = 0 <;> simp [axis,path,hi]
      simp [ep,g,a,radius_axis,denom_axis]
    rw [he]
    have dp : HasDerivAt (fun s => (t+s)^2) (2*t) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).const_add t).pow 2)
    exact dg.hasDerivAt.comp_of_eq 0 dp (by simp)
  have hu := h.anti (Set.mem_Ici.mpr (le_refl (0:ℝ)))
    (Set.mem_Ici.mpr (div_nonneg tp.le rp.le)) (div_nonneg tp.le rp.le)
  rw [h.inner 0 (by simp)] at hu
  rw [hb,a,radius_axis,denom_axis]
  have hu' : θ (t^2/R^2)/(1+t^2) < 1/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn tp.le]

lemma zero_only (h : Cutoff θ) (hr : 2 < R) (hw : ∀ i, w i ≠ 0) (x : X m)
    (hz : sectionE (F θ R w) x = 0) : ∃ t : ℝ, t^2 = rootSq ∧ x = axis m t := by
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero (tangentRange (F θ R w) x)).mp hz
  change fderiv ℝ (F θ R w) x v = normalE m at hv
  rw [differential h] at hv
  have hb : fderiv ℝ (a θ R) x v = 1 := by
    simpa [normalE] using congrFun (congrArg Prod.snd hv) 0
  have hzv (i) (hi : i ≠ 0) : v i = 0 := by
    simpa [normalE,hi] using congrFun (congrArg Prod.fst hv) i
  have ef := congrFun (congrArg Prod.fst hv) 0
  simp [normalE,hb] at ef
  have ev : v = v 0 • axis m 1 := by
    ext i
    by_cases hi : i = 0 <;> simp [axis,hi,hzv]
  have ec : v 0 * b θ R x = 1 := by
    unfold b
    rw [← smul_eq_mul, ← map_smul, ← ev,hb]
  have vn : v 0 ≠ 0 := left_ne_zero_of_mul_eq_one ec
  have ex : x = axis m (x 0) := by
    ext i
    by_cases hi : i = 0
    · simp [hi]
    have es := congrFun (congrArg Prod.snd hv) i
    simp [normalE,axis,hi,hb,hzv i hi,hw i] at es
    simp [axis,hi]
    apply mul_left_cancel₀ vn
    linarith [congrArg (fun r => r*x i) ef]
  have ed : a θ R x + x 0*b θ R x = 1/2 := by
    apply mul_left_cancel₀ vn
    linarith [congrArg (fun r => x 0*r) ec]
  have hi : radiusSq x < R^2 := by
    by_contra! hn
    rw [ex,radius_axis] at hn
    have he := bound_axis (m := m) h hr hn
    rw [← ex] at he
    linarith
  refine ⟨x 0,root_eq.mpr ?_,ex⟩
  rw [inner_a h hr hi,inner_b h hr hi, show denom x = 1+x 0^2 from
    (congrArg denom ex).trans (denom_axis _)] at ed
  field_simp at ed
  linarith

lemma reprE (h : Cutoff θ) (hr : 2 < R) (w x : X m) (hi : radiusSq x < R^2)
    (ht : x 0 ≠ 0) :
    sectionE (F θ R w) x = (tangentRange (F θ R w) x).mkQ (liftQ (coords w x)) := by
  apply (Submodule.Quotient.eq (tangentRange (F θ R w) x)).mpr
  let c := -((1+x 0^2)*denom x)/(2*x 0)
  refine ⟨c • axis m 1, ?_⟩
  change fderiv ℝ (F θ R w) x (c • axis m 1) = _
  rw [map_smul,differential h]
  have hb := inner_b h hr hi
  unfold b at hb
  have := denom_pos x
  ext i <;> by_cases ei : i = 0 <;>
    simp [hb,inner_a h hr hi,normalE,liftQ,coords,axis,ei,c] <;>
    field_simp <;> ring

lemma near_root (hr : 2 < R) (ht : t^2 = rootSq) :
    radiusSq (axis m t) < R^2 ∧ t ≠ 0 := by
  rw [radius_axis]
  constructor
  · nlinarith [root_bounds.2]
  intro he
  rw [he] at ht
  nlinarith [root_bounds.1]

lemma zero_at (h : Cutoff θ) (hr : 2 < R) (w : X m) (ht : t^2 = rootSq) :
    sectionE (F θ R w) (axis m t) = 0 := by
  obtain ⟨hi,hn⟩ := near_root (m := m) hr ht
  rw [reprE h hr w _ hi (by simpa using hn)]
  have he : liftQ (coords w (axis m t)) = 0 := by
    ext i <;> by_cases ei : i = 0 <;>
      simp only [liftQ,coords,denom_axis,axis_zero] <;>
      simp [axis,ei,← sq,root_eq.mp ht]
  rw [he,map_zero]

lemma smooth_coords (w x : X m) (ht : x 0 ≠ 0) : ContDiffAt ℝ ∞ (coords w) x := by
  have hd : ContDiff ℝ ∞ (denom (m := m)) := by unfold denom; fun_prop
  apply contDiffAt_pi.mpr
  intro i
  unfold coords
  by_cases hi : i = 0 <;> simp only [hi,ite_true,ite_false] <;>
    fun_prop (disch := exact mul_ne_zero (by norm_num) ht)

def diagQ (w : X m) (t : ℝ) : X m :=
  fun i => if i = 0 then 2*(2+t^2) else w i*(1-t^2)/(2*t)

lemma jac_eq (w : X m) (ht : t^2 = rootSq) :
    jac w (axis m t) = diagonal (diagQ w t) := by
  have hn := (near_root (m := m) (show (2:ℝ) < 3 by norm_num) ht).2
  have hx : axis m t 0 ≠ 0 := by simpa
  have hc := (smooth_coords w _ hx).differentiableAt (by simp)
  ext i j
  let v : X m := Pi.single j 1
  let p := path (axis m t) v
  have hd : HasDerivAt (coords w ∘ p) (fderiv ℝ (coords w) (axis m t) v) 0 :=
    hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_pi.mpr (path_deriv _ _)) (path_zero _ _).symm
  have di := hasDerivAt_pi.mp hd i
  change fderiv ℝ (coords w) (axis m t) v i = _
  apply di.unique
  have dt := path_deriv (axis m t) v 0
  have dn : 2*p 0 0 ≠ 0 := by simp [p,hn]
  by_cases hi : i = 0
  · subst i
    have d := ((((dt.pow 2).const_add 1).mul (denom_deriv t v)).sub
      (((dt.pow 2).const_sub 1).const_mul 2)).div (dt.const_mul 2) dn
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Function.comp_apply,path_zero,axis_zero,denom_axis] at d
    simp only [Function.comp_apply,coords,ite_true,p]
    convert d using 1 <;> try rfl
    simp only [diagonal_apply,diagQ,ite_true,v,Pi.single_apply]
    rw [← sq (1+t^2),root_eq.mp ht]
    split <;> field_simp <;> ring
  · have d := ((((path_deriv (axis m t) v i).const_mul (w i)).mul
      ((dt.pow 2).const_sub 1))).div (dt.const_mul 2) dn
    simp only [Pi.pow_apply,Pi.mul_apply,path_zero,axis_zero,show axis m t i = 0 by simp [axis,hi]] at d
    simp only [Function.comp_apply,coords,ite_eq_right hi,p]
    convert d using 1
    simp only [diagonal_apply,diagQ,ite_eq_right hi,v,Pi.single_apply]
    split <;> field_simp <;> ring

lemma basis_eq (h : Cutoff θ) (R : ℝ) (w x : X m) :
    basisDet (F θ R w) x = -b θ R x := by
  let M := joinFrames (frame (F θ R w) x) (qFrame m)
  let σ := Equiv.swap (Sum.inl (0 : Fin m)) (Sum.inr (0 : Fin m))
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    if i = 0 then fderiv ℝ (a θ R) x (Pi.single j 1) else (Pi.single j 1 : X m) i
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => M (σ (.inr i)) (.inl j)
  have he : M.submatrix σ id = fromBlocks A 0 C 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hi : i = 0 <;>
          simp [M,σ,Equiv.swap_apply_def,hi,joinFrames,frame,A,differential h]
      | inr j =>
        by_cases hi : i = 0 <;>
          simp [M,σ,Equiv.swap_apply_def,hi,joinFrames,qFrame,liftQ,axis]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        by_cases hi : i = 0 <;>
          simp [M,σ,Equiv.swap_apply_def,hi,joinFrames,qFrame,liftQ,axis,Matrix.one_apply,Pi.single_apply]
  have hu : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hij).ne'
    simp [A,hi,Pi.single_apply,hij.ne']
  have ha : A.det = b θ R x := by
    rw [det_of_isUpperTriangular hu, Finset.prod_eq_single 0]
    · have ep : Pi.single (0 : Fin m) (1:ℝ) = axis m 1 := by
        ext i
        simp [axis,Pi.single_apply]
      simp [A,ep,b]
    · intro i _ hi
      simp [A,hi]
    simp
  have hd := congrArg Matrix.det he
  rw [det_permute,det_fromBlocks_zero₁₂,det_one,mul_one,ha] at hd
  have hs : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by simp)
  rw [hs] at hd
  change M.det = _
  simp at hd
  exact neg_eq_iff_eq_neg.mp hd

lemma local_repr (h : Cutoff θ) (hr : 2 < R) (w : X m) (ht : t^2 = rootSq) :
    ∀ᶠ y in 𝓝 (axis m t), basisDet (F θ R w) y ≠ 0 ∧
      sectionE (F θ R w) y = (tangentRange (F θ R w) y).mkQ (liftQ (coords w y)) := by
  obtain ⟨hi,hn⟩ := near_root (m := m) hr ht
  filter_upwards [smoothRadius.continuous.continuousAt.eventually (gt_mem_nhds hi),
    (continuous_apply (0 : Fin m) : Continuous (fun y : X m => y 0)).continuousAt.eventually
      (eventually_ne_nhds (show axis m t 0 ≠ 0 by simpa))] with y hy hne
  refine ⟨?_,reprE h hr w y hy hne⟩
  rw [basis_eq h,inner_b h hr hy]
  have := denom_pos y
  change y 0 ≠ 0 at hne
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hne) (by positivity))

def atRoot (t : ℝ) := -2*t/(1+t^2)^2
def dtRoot (t : ℝ) := 2*t*(t^2-3)/(1+t^2)^3
def jacFactor (m : ℕ) (t : ℝ) :=
  (-1 / atRoot t)^m * (-2 * dtRoot t) * (1/2)^(m-1)

lemma factor_det (hw : w 0 = 1) (ht : t^2 = rootSq) :
    (jac w (axis m t)).det = jacFactor m t * ∏ i, w i := by
  have hn := (near_root (m := m) (show (2:ℝ) < 3 by norm_num) ht).2
  let c := -1 / atRoot t
  have e0 : 2*(2+t^2) = c * (-2 * dtRoot t) := by
    unfold c atRoot dtRoot
    field_simp
    linarith [root_eq.mp ht]
  have ei : (1-t^2)/(2*t) = c * (1/2) := by
    unfold c atRoot
    field_simp
    linarith [root_eq.mp ht]
  rw [jac_eq w ht,det_diagonal,← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
  have hp : (∏ i ∈ Finset.univ.erase (0 : Fin m), diagQ w t i) =
      (∏ i ∈ Finset.univ.erase (0 : Fin m), w i * (c * (1/2))) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [diagQ,ite_eq_right (Finset.mem_erase.mp hi).1,← ei]
    ring
  rw [hp,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin, Finset.prod_erase _ hw,mul_pow]
  simp only [diagQ,ite_true,e0,jacFactor]
  change c * _ * _ = c^m * _ * _ * _
  rw [show c^m = c^(m-1)*c by rw [← pow_succ,Nat.sub_add_cancel (NeZero.one_le : 1 ≤ m)]]
  ring


lemma factors (ht : t^2 = rootSq) :
    atRoot t ≠ 0 ∧ 0 < -atRoot t * (-2 * dtRoot t) := by
  have hn : t ≠ 0 := by
    intro e
    rw [e] at ht
    nlinarith [root_bounds.1]
  constructor
  · exact div_ne_zero (mul_ne_zero (by norm_num) hn) (by positivity)
  have he : -atRoot t * (-2 * dtRoot t) = 8*t^2*(3-t^2)/(1+t^2)^5 := by
    unfold atRoot dtRoot
    field_simp
    ring
  rw [he]
  have : 0 < 3-t^2 := by linarith [root_bounds.2]
  positivity

omit [NeZero m] in
lemma sign_factor (ht : t^2 = rootSq) (hm : Even m) :
    0 < -atRoot t * jacFactor m t := by
  obtain ⟨hn,hp⟩ := factors ht
  have he : -atRoot t * jacFactor m t =
      (-atRoot t * (-2 * dtRoot t)) * (-1 / atRoot t)^m * (1/2)^(m-1) := by
    unfold jacFactor
    ring
  rw [he]
  exact mul_pos (mul_pos hp (hm.pow_pos (div_ne_zero (by norm_num) hn))) (by positivity)

lemma index_formula (h : Cutoff θ) (hr : 2 < R) (hw : w 0 = 1) (ht : t^2 = rootSq) :
    indexE θ R w (axis m t) =
      Real.sign ((-atRoot t * jacFactor m t) * ∏ i, w i) := by
  rw [indexE,basis_eq h,inner_b h hr (near_root hr ht).1,axis_zero,denom_axis,
    factor_det hw ht,← mul_assoc]
  simp only [atRoot, sq]

lemma normal_model (h : Cutoff θ) (hr : 2 < R) (hw : w 0 = 1) (hn : ∀ i, w i ≠ 0)
    (hp : (∏ i, w i) = 1 ∨ (∏ i, w i) = -1) : normalModel θ R w := by
  constructor
  · intro x
    refine ⟨zero_only h hr hn x, ?_⟩
    rintro ⟨t,ht,rfl⟩
    exact zero_at h hr w ht
  intro t ht
  obtain ⟨_,htn⟩ := near_root (m := m) hr ht
  refine ⟨local_repr h hr w ht, smooth_coords w _ (by simpa), factor_det hw ht, ?_, ?_⟩
  · rw [factor_det hw ht]
    obtain ⟨ha,hb⟩ := factors ht
    have hd := right_ne_zero_of_mul hb.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero m (div_ne_zero (by norm_num) ha)) hd) (by positivity))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)
  · intro hm
    rw [index_formula h hr hw ht]
    rcases hp with e|e
    · rw [e,mul_one,Real.sign_of_pos (sign_factor ht hm)]
    · rw [e,mul_neg_one,Real.sign_neg,Real.sign_of_pos (sign_factor ht hm)]

theorem normalZeros : normalZerosType := by
  intro m _ hm θ h R hr
  refine ⟨root_bounds.1, normal_model h hr (by simp) (by simp) (by simp), ?_⟩
  intro j hj
  have hw : reflect j 0 = 1 := by simp [reflect,hj.symm]
  have hp : (∏ i, reflect j i) = -1 := by
    rw [Finset.prod_eq_single j]
    · simp [reflect]
    · intro i _ hi
      simp [reflect,hi]
    simp
  refine ⟨?_,?_,?_,normal_model h hr hw (by intro i; unfold reflect; split <;> norm_num)
    (.inr hp),?_,((kink hm h hr).2 j hj).2⟩
  · ext i <;> by_cases hi : i = 0 <;> simp [mirror,normalE,axis,hi,hw]
  · intro x
    ext i <;> simp [mirror]
  · intro x
    ext i <;> by_cases hi : i = 0 <;> simp [F,mirror,hi,hw]
  · intro t ht
    rw [index_formula h hr hw ht,index_formula h hr (show (1 : X m) 0 = 1 by simp) ht,hp]
    simp [Real.sign_neg]

end JointTopology.Kink
