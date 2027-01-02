import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationPlane
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottKoszul

noncomputable section
namespace IndexGeometry.GEO12.RotationPlane
open RotationBlock Vertical BottKoszul Complex Equivariant Equivariant.Relative
open scoped ComplexConjugate _root_.Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
theorem block_bott (x η : ℂ) (v : Pair) :
    odd (block x η v) = bott orthonormalBasisOneI x η (even v) := by
  ext s
  have cases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0,1} := by
    revert s
    decide
  have sw : ({1,0} : Finset (Fin 2)) = {0,1} := by decide
  have er : ({0,1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have fi : ({0} : Finset (Fin 2)).filter (· = 0) = {0} := by decide
  have ne : ({0} : Finset (Fin 2)) ≠ {0,1} := by decide
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [odd, block, bott, c, cHat, Fin.sum_univ_two, orthonormalBasisOneI_repr_apply,
      eps_val, iota_val, even, PiLp.single_apply, Vertical.sign, sw, er, fi,
      ne, Ne.symm ne] <;> ring

lemma odd_injective : Function.Injective odd := by
  intro u v h
  have h₀ := congrArg (fun w : Fiber 2 => w {0}) h
  have h₁ := congrArg (fun w : Fiber 2 => w {1}) h
  apply Prod.ext
  · simpa [odd,PiLp.single_apply] using h₀
  · simpa [odd,PiLp.single_apply] using h₁

lemma pair_ext {u v : Pair} (p : plus u = plus v) (m : minus u = minus v) : u = v := by
  unfold plus at p
  unfold minus at m
  apply Prod.ext
  · linear_combination p / 2 + m / 2
  · apply mul_left_cancel₀ I_ne_zero
    linear_combination p / 2 - m / 2

lemma plus_block (x η : ℂ) (v : Pair) :
    plus (block x η v) = I * η * minus v + x * plus v := by
  unfold plus minus block
  conv_rhs =>
    rw [← re_add_im η, ← re_add_im x]
  dsimp
  ring_nf; simp [show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]; ring

lemma minus_block (x η : ℂ) (v : Pair) :
    minus (block x η v) = conj x * minus v + I * conj η * plus v := by
  unfold plus minus block
  conv_rhs =>
    rw [← re_add_im (conj η), ← re_add_im (conj x)]
  simp only [conj_re, conj_im, ofReal_neg]
  ring_nf; simp [show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]; ring

lemma plus_rotate (g : Circle) (v : Pair) : plus (rotate g v) = (g : ℂ) * plus v := by
  unfold plus rotate
  conv_rhs => rw [← re_add_im (g : ℂ)]
  dsimp
  ring_nf; simp; ring

lemma minus_rotate (g : Circle) (v : Pair) : minus (rotate g v) = conj (g : ℂ) * minus v := by
  unfold minus rotate
  conv_rhs => rw [← re_add_im (conj (g : ℂ))]
  simp only [conj_re, conj_im, ofReal_neg]
  ring_nf; simp; ring

theorem block_equivariant (g : Circle) (x η : ℂ) (v : Pair) :
    block (g * x) (g * η) v = rotate g (block x η v) := by
  apply pair_ext
  · rw [plus_rotate, plus_block, plus_block]
    ring
  · rw [minus_rotate, minus_block, minus_block, map_mul, map_mul]
    ring


open SmoothManifolds
abbrev H := ModelData.ModelSpace 2 .euclidean
abbrev V := Fin 2 → ℝ
def mdl : ModelWithCorners ℝ V H :=
  ModelWithCorners.ofConvexRange (Homeomorph.Set.univ V).toPartialEquiv rfl convex_univ
    continuous_subtype_val (continuous_id.subtype_mk _) (by change (interior (Set.univ : Set V)).Nonempty; simp)

lemma atlasOK : IsContDiffAtlas (⊤ : ℕ∞) (n := 2) (kind := .euclidean) (atlas H H) := by
  refine ⟨fun p => ⟨chartAt H p,chart_mem_atlas H p,mem_chart_source H p⟩, ?_⟩
  rintro c (rfl : c = OpenPartialHomeomorph.refl H) d (rfl : d = OpenPartialHomeomorph.refl H)
  constructor <;> intro x hx <;> exact ⟨Set.univ,isOpen_univ,trivial,id,contDiffOn_id,fun _ _ _ => rfl⟩

def U : Manifold where
  dim := 2
  kind := .euclidean
  carrier := H
  presentation := ⟨⟨inferInstance,inferInstance,atlas H H,atlasOK.1⟩,
    ⟨_,maximalExtension_isMaximal atlasOK⟩⟩
  model := mdl
  inclusion _ := rfl
  compatible := subset_maximalExtension atlasOK
  regular := inferInstanceAs (IsManifold mdl ∞ H)

def L : V ≃L[ℝ] ℂ := basisOneI.equivFun.symm.toContinuousLinearEquiv
def f : U ≃ₘ^∞⟮U.model,𝓘(ℝ,ℂ)⟯ ℂ := by
  change H ≃ₘ^∞⟮mdl,𝓘(ℝ,ℂ)⟯ ℂ
  have h : ContMDiff 𝓘(ℝ,V) mdl ∞ mdl.symm := by
    rw [← contMDiffOn_univ, ← show Set.range mdl = Set.univ from
      Set.range_eq_univ.mpr (fun x => ⟨⟨x,trivial⟩,rfl⟩)]
    exact mdl.contMDiffOn_symm
  exact ⟨(Homeomorph.Set.univ V).toEquiv.trans L.toEquiv,
    L.contDiff.contMDiff.comp mdl.contMDiff, h.comp L.symm.contDiff.contMDiff⟩

lemma df_aux (x : H) (v : V) : mfderiv mdl 𝓘(ℝ,ℂ) (L.toContinuousLinearMap ∘ mdl) x v = L v := by
  rw [mfderiv_comp (x : H) L.toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt
    (mdl.contMDiff.mdifferentiable (n := ∞) (by simp) (x : H)),
    L.toContinuousLinearMap.hasMFDerivAt.mfderiv]
  have h : mfderiv mdl 𝓘(ℝ,V) mdl (x : H) = ContinuousLinearMap.id ℝ V :=
    mfderiv_extChartAt_self (I := mdl) (x := (x : H))
  rw [h]
  rfl
lemma df (x : U) (v : Tangent U x) : mfderiv U.model 𝓘(ℝ,ℂ) f x v = L v := df_aux x v

local instance actU : MulAction Circle U where
  smul g x := f.symm ((g : ℂ) * f x)
  one_smul x := by change f.symm (((1 : Circle) : ℂ) * f x) = x; simp
  mul_smul g h x := by
    change f.symm (((g*h : Circle) : ℂ) * f x) = f.symm (g * f (f.symm (h * f x)))
    simp [mul_assoc]

lemma equiv (g : Circle) (x : U) : f (g • x) = g * f x := f.apply_symm_apply _

lemma circleSmooth : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun g : Circle => (g : ℂ)) :=
  by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact contMDiff_coe_sphere

local instance reg : ContMDiffSMul (𝓡 1) U.model ∞ Circle U where
  contMDiff_smul := f.symm.contMDiff.comp (((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.comp (circleSmooth.comp contMDiff_fst)).clm_apply
    (f.contMDiff.comp contMDiff_snd))

def B : SmoothBundle U ℂ where
  rank := 2
  fiber _ := Pair
  patch _ := Set.univ
  opened _ := isOpen_univ
  covers _ := trivial
  coord _ _ := (LinearEquiv.finTwoArrow ℂ ℂ).symm
  transition _ _ _ _ := contMDiffOn_const

def op : DifferentialOperator B B 0 where
  act := LinearMap.id
  coeff _ _ _ _ := 1
  smooth _ _ _ _ _ _ := contMDiffOn_const
  formula a x hx s i := by
    simp [jetEntry, Matrix.one_apply, iteratedFDerivWithin_zero_apply]
    rfl

lemma op_id (x : U) (v : B.fiber x) : op.symbol x 0 v = v := by
  have h : op.symbolMatrix x 0 = 1 := by
    ext i j
    simp [DifferentialOperator.symbolMatrix,op, Matrix.one_apply,apply_ite Complex.re,apply_ite Complex.im,apply_ite Complex.ofReal]
  simp [DifferentialOperator.symbol,h]

def D : Psi.Summand U where
  B := B
  e := op
  point _ x := (op_id x _).symm
  idem x _ := op_id x _

def E (x : U) : D.fiber x ≃ₗ[ℂ] Pair where
  toFun v := v.val
  invFun v := ⟨v,sub_eq_zero.mpr (op_id x v)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma project (x : U) (v : Pair) : E x (D.project x v) = v := op_id x v

lemma frame : RotationBlock.Frame D E := by
  constructor
  · intro a v
    change ContinuousOn (fun x : U => E x (D.project x (LinearEquiv.finTwoArrow ℂ ℂ v))) _
    simp_rw [project]
    exact continuousOn_const
  · intro a v
    change ContinuousOn (fun _ : U => (LinearEquiv.finTwoArrow ℂ ℂ).symm v) _
    exact continuousOn_const

def action (ρ : Circle → Pair →ₗ[ℂ] Pair)
    (h1 : ∀ v, ρ 1 v = v) (hm : ∀ g h v, ρ g (ρ h v) = ρ (g*h) v)
    (hs : ∀ v, ContMDiff (𝓡 1) 𝓘(ℝ,Pair) ∞ (fun g => ρ g v)) :
    SummandAction (G := Circle) (𝓡 1) D where
  act g x := (E x).symm.toLinearMap.comp ((ρ g).comp (E _).toLinearMap)
  unit s x := by
    apply (E x).injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,h1]
    exact congrArg (fun y => E y (s y)) (by simp)
  mul s g h x := by
    apply (E x).injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,hm]
    exact congrArg (fun y => ρ (g*h) (E y (s y))) (by rw [mul_inv_rev,mul_smul])
  regular a b v g x _ _ := by
    let c := LinearEquiv.finTwoArrow ℂ ℂ
    change ContMDiffAt _ 𝓘(ℝ,Fin 2 → ℂ) ∞ (fun p : Circle × U =>
      c.symm (ρ p.1 (E _ (D.project _ (c v))))) (g,x)
    simp_rw [project]
    have hh : ContMDiff (𝓡 1) 𝓘(ℝ,Fin 2 → ℂ) ∞ (fun g => c.symm (ρ g (c v))) :=
      (c.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.comp (hs (c v))
    exact hh.comp contMDiff_fst (g,x)

def a := action (fun _ => LinearMap.id) (fun _ => rfl) (fun _ _ _ => rfl)
  (fun _ => contMDiff_const)

def rot (g : Circle) : Pair →ₗ[ℂ] Pair where
  toFun := rotate g
  map_add' u v := by ext1 <;> simp [rotate] <;> ring
  map_smul' c u := by ext1 <;> simp [rotate] <;> ring

def b := action rot
  (by intro v; change rotate 1 v = v; simp [rotate])
  (by
    intro g h v
    change rotate g (rotate h v) = rotate (g*h) v
    apply pair_ext <;> simp [plus_rotate,minus_rotate,mul_assoc])
  (by
    intro v
    have hr := ofRealCLM.contDiff.contMDiff.comp (reCLM.contDiff.contMDiff.comp circleSmooth)
    have hi := ofRealCLM.contDiff.contMDiff.comp (imCLM.contDiff.contMDiff.comp circleSmooth)
    have mulR (w : ℂ) := (ContinuousLinearMap.mul ℝ ℂ w).contDiff.contMDiff.comp hr
    have mulI (w : ℂ) := (ContinuousLinearMap.mul ℝ ℂ w).contDiff.contMDiff.comp hi
    have hh := ((mulR v.1).sub (mulI v.2)).prodMk_space ((mulI v.1).add (mulR v.2))
    convert hh using 1
    funext g
    change rotate g v = (v.1 * ↑(g : ℂ).re - v.2 * ↑(g : ℂ).im,
      v.1 * ↑(g : ℂ).im + v.2 * ↑(g : ℂ).re)
    simp [rotate,mul_comm])

set_option backward.isDefEq.respectTransparency false
def vec {x : U} (ξ : Cotangent U x) : ℂ :=
  (ξ (L.symm 1) : ℂ) + (ξ (L.symm I) : ℂ) * I

lemma vec_smul {x : U} (ξ : Cotangent U x) (c : ℝ) : vec (c • ξ) = c • vec ξ := by
  simp only [vec,LinearMap.smul_apply,smul_eq_mul,ofReal_mul,real_smul,mul_add,mul_assoc]

def pull (x : U) (η : ℂ) : Cotangent U x :=
  (metricDual ℂ η).toLinearMap.comp (mfderiv U.model 𝓘(ℝ,ℂ) f x).toLinearMap

lemma pull_val (x : U) (η : ℂ) (v : Tangent U x) :
    pull x η v = (L v * conj η).re := by
  change (InnerProductSpace.toDual ℝ ℂ η) (mfderiv U.model 𝓘(ℝ,ℂ) f x v) = _
  rw [df,InnerProductSpace.toDual_apply_apply,Complex.inner]

lemma vec_pull (x : U) (η : ℂ) : vec (pull x η) = η := by
  unfold vec
  rw [pull_val,pull_val]
  simp

lemma pull_vec {x : U} (ξ : Cotangent U x) : pull x (vec ξ) = ξ := by
  ext v
  rw [pull_val]
  have hv : v = (L v).re • L.symm 1 + (L v).im • L.symm I := by
    apply L.injective
    simp [real_smul]
  let l : V →ₗ[ℝ] ℝ := ξ
  change (L v * conj ((l (L.symm 1) : ℂ) + (l (L.symm I) : ℂ) * I)).re = l v
  conv_rhs => rw [hv,map_add,map_smul,map_smul]
  simp

lemma vec_ne {x : U} {ξ : Cotangent U x} (h : ξ ≠ 0) : vec ξ ≠ 0 := by
  intro e
  apply h
  rw [← pull_vec ξ,e]
  ext v
  simp [pull_val]

lemma chart_std (u x : U) (i : Fin U.dim) : chartBasis u x i = Pi.single i (1 : ℝ) := by
  let t := trivializationAt (Model U) (TangentSpace U.model) u
  have hx : x ∈ t.baseSet := Set.mem_univ _
  rw [chartBasis,dite_eq_left hx,Module.Basis.map_apply,Pi.basisFun_apply]
  change (t.continuousLinearEquivAt ℝ x hx).symm _ = _
  have eq : t.symmL ℝ x = ContinuousLinearMap.id ℝ V := by
    unfold t
    rw [TangentBundle.symmL_trivializationAt_eq_core (show x ∈ (chartAt _ u).source from Set.mem_univ _)]
    exact tangentBundleCore_coordChange_model_space (I := mdl) (show H from u) (show H from x) (show H from x)
  rw [t.symm_continuousLinearEquivAt_eq hx,eq]; rfl

lemma cov_val (u x : U) (w : Fin U.dim → ℝ) (v : Tangent U x) :
    cov u x w v = ∑ i, v i * w i := by
  have h : chartBasis u x = Pi.basisFun ℝ (Fin U.dim) := by
    ext i
    exact chart_std u x i |>.trans (Pi.basisFun_apply ℝ _ i).symm
  unfold cov
  rw [h]
  change (Pi.basisFun ℝ (Fin U.dim)).constr ℝ w (show V from v) = _
  simp

lemma back_df (g : Circle) (x : U) (v : Tangent U x) :
    L (mfderiv U.model U.model (backMap (𝓡 1) g).f x v) = (↑g⁻¹ : ℂ) * L v := by
  let j := backMap (𝓡 1) g (M := U)
  let m := ContinuousLinearMap.mul ℝ ℂ (↑g⁻¹ : ℂ)
  have eq : f ∘ j.f = m ∘ f := funext (equiv g⁻¹)
  have h := congrArg (fun k : U → ℂ => mfderiv U.model 𝓘(ℝ,ℂ) k x v) eq
  rw [mfderiv_comp x (f.contMDiff.mdifferentiable (by simp) _)
      ((show ContMDiff U.model U.model ∞ j.f from j.smooth).mdifferentiable (by simp) _),
    mfderiv_comp x m.hasMFDerivAt.mdifferentiableAt (f.contMDiff.mdifferentiable (by simp) _),
    m.hasMFDerivAt.mfderiv] at h
  exact (df (j.f x) (mfderiv U.model U.model j.f x v)).symm.trans
    (h.trans (congrArg m (df x v)))

lemma vec_back (g : Circle) (x : U) (ξ : Cotangent U x) :
    vec (Excision.push (backMap (𝓡 1) g) x ξ) = (↑g⁻¹ : ℂ) * vec ξ := by
  let j := backMap (𝓡 1) g (M := U)
  let d := LinearEquiv.ofBijective (mfderiv U.model U.model j.f x).toLinearMap (j.regular x)
  have hh : Excision.push j x ξ = pull (j.f x) ((↑g⁻¹ : ℂ) * vec ξ) := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := d.surjective w
    change ξ (d.symm (d v)) = _
    rw [d.symm_apply_apply, pull_val, show L (d v) = (↑g⁻¹ : ℂ) * L v from back_df g x v,
      map_mul, show ∀ z y t : ℂ, z * y * (conj z * t) = z * conj z * (y * t) by intros; ring,
      mul_conj,normSq_eq_norm_sq,Circle.norm_coe,one_pow,ofReal_one,one_mul]
    exact (congrArg (fun l : Cotangent U x => l v) (pull_vec ξ)).symm.trans (pull_val x _ v)
  rw [hh,vec_pull]

/- The base and cotangent vector may vanish separately on the edge.
   Eliminate each coordinate using the determinant in the two weight spaces. -/
def mat (z η : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun := block z η
  map_add' u v := by ext1 <;> simp [block] <;> ring
  map_smul' c u := by ext1 <;> simp [block] <;> ring

lemma mat_iso {z η : ℂ} (h : z ≠ 0 ∨ η ≠ 0) : Function.Bijective (mat z η) := by
  suffices hi : Function.Injective (mat z η) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change block z η v = 0 at hv
  have hp := plus_block z η v
  have hm := minus_block z η v
  rw [hv,show plus 0 = 0 by simp [plus]] at hp
  rw [hv,show minus 0 = 0 by simp [minus]] at hm
  have hd : z * conj z + η * conj η ≠ 0 := by
    rw [mul_conj,mul_conj, ← ofReal_add,ofReal_ne_zero,normSq_eq_norm_sq,normSq_eq_norm_sq]
    rcases h with h|h <;> positivity
  apply pair_ext
  · rw [show plus 0 = 0 by simp [plus]]
    apply mul_left_cancel₀ hd
    linear_combination -conj z * hp + I * η * hm + η * conj η * plus v * I_sq
  · rw [show minus 0 = 0 by simp [minus]]
    apply mul_left_cancel₀ hd
    linear_combination -z * hm + I * conj η * hp + η * conj η * minus v * I_sq

def ray (r : ℝ) (η : ℂ) := (r / ‖η‖) • η
lemma ray_scale (r : ℝ) (η : ℂ) (c : ℝ) (hc : 0 < c) : ray r (c • η) = ray r η := by
  unfold ray
  rw [norm_smul,Real.norm_of_nonneg hc.le,smul_smul,mul_comm c,div_mul_eq_div_div,
    div_mul_cancel₀ _ hc.ne']

lemma ray_rot (r : ℝ) (η : ℂ) (g : Circle) : ray r (g * η) = g * ray r η := by
  simp [ray]; ring

open Filter Topology
lemma ray_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {η : X → ℂ} {x : X}
    (hr : ContinuousAt r x) (he : ContinuousAt η x) (h : r x = 0 ∨ η x ≠ 0) :
    ContinuousAt (fun y => ray (r y) (η y)) x := by
  rcases h with h|h
  · rw [ContinuousAt,show ray (r x) (η x) = 0 by simp [ray,h]]
    apply squeeze_zero_norm' (a := fun y => ‖r y‖)
    · filter_upwards with y
      simp only [ray,norm_smul,norm_div,norm_norm]
      by_cases hy : η y = 0
      · simp [hy]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
    · simpa [h] using hr.norm.tendsto
  · exact (hr.div he.norm (norm_ne_zero_iff.mpr h)).smul he

def K : Set U := {x | f x = 0}
def sym (r : ℝ) : D.Symb D := fun x ξ =>
  (E x).symm.toLinearMap.comp ((mat (f x) (ray r (vec ξ))).comp (E x).toLinearMap)

lemma apply_sym (r : ℝ) (x : U) (ξ : Cotangent U x) (v : D.fiber x) :
    E x (sym r x ξ v) = block (f x) (ray r (vec ξ)) (E x v) :=
  (E x).apply_symm_apply _

lemma sym_cont : ContinuousSeam K (fun _ => sym) := by
  intro u v
  let c := LinearEquiv.finTwoArrow ℂ ℂ
  let X := ℝ × U × ℝ × (Fin U.dim → ℝ)
  let y := fun p : X => p.2.1
  let r := fun p : X => p.2.2.1
  let η := fun p : X => vec (cov u (y p) p.2.2.2)
  have hc : Continuous η := by
    unfold η vec
    simp_rw [cov_val]
    fun_prop
  have hz : Continuous (fun p : X => f (y p)) := f.contMDiff.continuous.comp continuous_snd.fst
  have hb : Continuous (fun t : ℂ × ℂ => c.symm (block t.1 t.2 (c v))) := by
    apply c.symm.toContinuousLinearEquiv.continuous.comp
    unfold block
    fun_prop
  intro p hp
  have he : Edge K (y p) (r p) (cov u (y p) p.2.2.2) := hp.2.2
  have hr : ContinuousAt (fun t => ray (r t) (η t)) p :=
    ray_cont continuous_snd.snd.fst.continuousAt hc.continuousAt (he.2.2.imp_right vec_ne)
  change ContinuousWithinAt (fun t : X => c.symm (E _ (sym (r t) (y t) (cov u (y t) t.2.2.2) (D.project (y t) (c v))))) _ p
  simp_rw [apply_sym,project]
  exact (hb.continuousAt.comp (x := p) (hz.continuousAt.prodMk hr)).continuousWithinAt

lemma move {x y : U} (h : x = y) (v : D.fiber x) : E y (moveFiber D h v) = E x v := by
  subst y
  rfl

lemma inv_act (g : Circle) (x : U) (v : D.fiber x) :
    E _ (inverseAct a g x v) = E x v := by
  unfold inverseAct
  rw [LinearMap.comp_apply]
  exact move (y := (g⁻¹)⁻¹ • g⁻¹ • x) (by simp) v

def seam : Seam a b where
  K := K
  compact := by
    have e : K = {f.symm 0} := by
      ext x
      change f x = 0 ↔ x = f.symm 0
      constructor
      · intro h
        exact f.injective (h.trans (f.apply_symm_apply 0).symm)
      · rintro rfl
        exact f.apply_symm_apply _
    rw [e]
    exact isCompact_singleton
  stable g x hx := by
    change f x = 0 at hx
    change f (g • x) = 0
    rw [equiv,hx,mul_zero]
  s := sym
  continuous := sym_cont
  iso x r ξ he := by
    have h : f x ≠ 0 ∨ ray r (vec ξ) ≠ 0 := by
      rcases he.2.1 with h|h
      · subst r
        have hn := vec_ne (he.2.2.resolve_left one_ne_zero)
        exact Or.inr (smul_ne_zero (div_ne_zero one_ne_zero (norm_ne_zero_iff.mpr hn)) hn)
      · exact Or.inl h
    exact (E x).symm.bijective.comp ((mat_iso h).comp (E x).bijective)
  rays x r ξ _ c hc := by
    unfold sym
    rw [vec_smul,ray_scale _ _ _ hc]
  center x _ ξ := by simp [sym,ray]
  invariant g x r ξ _ := by
    apply LinearMap.ext
    intro v
    apply (E x).injective
    let j := backMap (𝓡 1) g (M := U)
    change rotate g (E _ (sym r (j.f x) (Excision.push j x ξ) (inverseAct a g x v))) = _
    have hi : E (j.f x) (inverseAct a g x v) = E x v := inv_act g x v
    have hv : vec (Excision.push j x ξ) = (↑g⁻¹ : ℂ) * vec ξ := vec_back g x ξ
    rw [apply_sym,hi,apply_sym,hv,ray_rot,show f (j.f x) = (↑g⁻¹ : ℂ) * f x from equiv g⁻¹ x]
    rw [← block_equivariant]
    have cancel (z : ℂ) : (g : ℂ) * ((↑g⁻¹ : ℂ) * z) = z := by
      rw [← mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,one_mul]
    rw [cancel,cancel]

theorem result : Spec.result := by
  refine ⟨U,actU,reg,D,D,a,b,seam,f,E,E,equiv,frame,frame,fun _ _ _ => rfl,
    fun _ _ _ => rfl,rfl,?_⟩
  intro x r η ξ _ v
  change odd (E x (sym r x (pull x η) v)) = _
  rw [apply_sym,vec_pull,block_bott]
  rfl

end IndexGeometry.GEO12.RotationPlane
