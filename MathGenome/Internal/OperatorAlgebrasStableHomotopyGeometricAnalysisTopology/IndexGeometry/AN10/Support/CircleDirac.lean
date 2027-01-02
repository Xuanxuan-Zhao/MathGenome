import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CircleDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.UnboundedSpectral
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.DiagonalCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_06
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
open MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09 Filter
open scoped Real ContDiff ComplexConjugate Topology
namespace IndexGeometry.AN10.CircleDirac
set_option maxHeartbeats 800000

def diag (x y : H) : Prop := ∀ k : ℤ, basis.repr y k = k * basis.repr x k

def G : Submodule ℂ (H × H) where
  carrier := {p | diag p.1 p.2}
  zero_mem' := by intro k; simp
  add_mem' := by
    intro a b ha hb k
    simp only [Prod.fst_add, Prod.snd_add, map_add, lp.coeFn_add, Pi.add_apply,
      ha k, hb k, mul_add]
  smul_mem' := by
    intro c a ha k
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ha k, mul_left_comm]

abbrev D := G.toLinearPMap

lemma graph (x y : H) : (x,y) ∈ D.graph ↔ diag x y := by
  rw [Submodule.toLinearPMap_graph_eq]
  · rfl
  rintro ⟨a,b⟩ (h : diag a b) (rfl : a = 0)
  apply basis.repr.injective
  apply lp.ext
  funext k
  simpa using h k

lemma pair (x y : H) : diag x y ↔ ∃ h : x ∈ D.domain, D ⟨x,h⟩ = y := by
  rw [← graph, LinearPMap.mem_graph_iff]
  simp only [Subtype.exists, exists_and_left, exists_eq_left]

lemma action (x : D.domain) : diag x.val (D x) := (graph _ _).mp (D.mem_graph x)

lemma domain (x : H) :
    x ∈ D.domain ↔ Summable (fun k : ℤ => (k : ℝ)^2 * ‖basis.repr x k‖^2) := by
  let f : ℤ → ℂ := fun k => k * basis.repr x k
  have he : x ∈ D.domain ↔ Memℓp f 2 := by
    constructor
    · intro h
      have e : f = ⇑(basis.repr (D ⟨x,h⟩)) := (funext (action ⟨x,h⟩)).symm
      rw [e]
      exact lp.memℓp _
    · intro h
      let v : lp (fun _ : ℤ => ℂ) 2 := ⟨f,h⟩
      have hd : diag x (basis.repr.symm v) := by
        intro k
        rw [LinearIsometryEquiv.apply_symm_apply]
      exact ((pair _ _).mp hd).choose
  rw [he, memℓp_gen_iff (by norm_num)]
  simp [f, mul_pow, Complex.norm_intCast, sq_abs]

lemma eigen (k : ℤ) : diag (basis k) ((k : ℂ) • basis k) := by
  intro j
  rw [map_smul, basis.repr_self]
  by_cases h : k = j <;> simp [h, lp.single_apply]

lemma symmetric {x y u v : H} (h : diag x y) (g : diag u v) :
    inner ℂ y u = inner ℂ x v := by
  rw [← basis.tsum_inner_mul_inner, ← basis.tsum_inner_mul_inner x]
  apply tsum_congr
  intro k
  rw [← inner_conj_symm y (basis k), ← inner_conj_symm x (basis k),
      ← basis.repr_apply_apply, ← basis.repr_apply_apply, ← basis.repr_apply_apply,
      ← basis.repr_apply_apply, h k, g k]
  simp [mul_assoc, mul_left_comm, mul_comm]

lemma selfAdj : SymmetricSpec.selfAdjoint D := by
  have hd : Dense (D.domain : Set H) := by
    have hs : Submodule.span ℂ (Set.range basis) ≤ D.domain := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact ((pair _ _).mp (eigen k)).choose
    intro x
    apply closure_mono (show (↑(Submodule.span ℂ (Set.range basis)) : Set H) ⊆ D.domain from hs)
    change x ∈ (Submodule.span ℂ (Set.range basis)).topologicalClosure
    rw [basis.dense_span]
    trivial
  have hs : D.IsFormalAdjoint D := fun x y => symmetric (action x) (action y)
  refine ⟨hd, le_antisymm (hs.le_adjoint hd) ?_⟩
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x,rfl⟩ := D.adjoint.mem_graph_iff'.mp hp
  apply (graph _ _).mpr
  intro k
  obtain ⟨hm,he⟩ := (pair _ _).mp (eigen k)
  have h := (LinearPMap.adjoint_isFormalAdjoint hd).symm ⟨basis k,hm⟩ x
  rw [he, inner_smul_left] at h
  rw [basis.repr_apply_apply, basis.repr_apply_apply]
  simpa using h.symm

lemma resolvent : Triple.Spec.CompactResolvent D := by
  let e := (Denumerable.eqv ℤ).symm
  have hv : ⊤ ≤ (Submodule.span ℂ (Set.range (basis ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp, basis.dense_span]
  let b := HilbertBasis.mk (basis.orthonormal.comp e e.injective) hv
  let a := fun n : ℕ => ((e n : ℂ) - Complex.I)⁻¹
  have ht : Tendsto a atTop (𝓝 0) := by
    have h : Tendsto (fun n => (e n : ℝ)) atTop (Bornology.cobounded ℝ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact Int.tendsto_coe_cofinite.comp (e.injective.tendsto_cofinite.mono_left atTop_le_cofinite)
    apply tendsto_inv₀_cobounded.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply tendsto_atTop_mono _ (tendsto_norm_cobounded_atTop.comp h)
    intro n
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm ((e n : ℂ) - Complex.I)
  obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
  obtain ⟨T,hT⟩ := diagonal_exists a ⟨C, fun n => hC (Set.mem_range_self n)⟩
  have hc := diagonal_compact a T hT ht
  let U := b.repr.toLinearIsometry.toContinuousLinearMap
  let V := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  let R := V.comp (T.comp U)
  have hr (x : H) (k : ℤ) : basis.repr (R x) k = ((k : ℂ) - Complex.I)⁻¹ * basis.repr x k := by
    obtain ⟨n,rfl⟩ := e.surjective k
    have he (y : H) : basis.repr y (e n) = b.repr y n := by
      rw [basis.repr_apply_apply, b.repr_apply_apply]
      simp [b, HilbertBasis.coe_mk]
    rw [he, he]
    change b.repr (b.repr.symm (T (b.repr x))) n = _
    rw [LinearIsometryEquiv.apply_symm_apply, hT]
  have hn (k : ℤ) : (k : ℂ) - Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im (sub_eq_zero.mp h)
  refine ⟨R, (hc.comp_clm U).clm_comp V, ?_, ?_⟩
  · intro y
    have h : diag (R y) (y + Complex.I • R y) := by
      intro k
      simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hr]
      field_simp [hn k]
      ring
    obtain ⟨hm,he⟩ := (pair _ _).mp h
    exact ⟨hm, by rw [he, add_sub_cancel_right]⟩
  · intro x
    apply basis.repr.injective
    apply lp.ext
    funext k
    rw [hr]
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, action x k, ← sub_mul, inv_mul_cancel_left₀ (hn k)]

lemma projection : ∃ E : ProjectionValuedMeasure ℝ H,
    PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
    ∀ k : ℤ, E (Set.Ici 0) (basis k) = if 0 ≤ k then basis k else 0 := by
  obtain ⟨_,_,E,C,hC,hE,_⟩ := UnboundedSpectral.spectral D selfAdj
  have hi : pvmIntegral E Complex.ofReal = D := (hE _ Complex.measurable_ofReal).symm.trans hC
  refine ⟨E,hi,?_⟩
  intro k
  let F := pvmImage E Complex.ofReal Complex.measurable_ofReal
  have hf : pvmIntegral F id = D :=
    ((pvmImageLaws E Complex.ofReal Complex.measurable_ofReal).2.2.1 id measurable_id).1.trans hi
  have hr := pvmIntegral_eigenspace F id measurable_id ((k : ℝ) : ℂ)
  rw [hf] at hr
  have hm : basis k ∈ Set.range (F {z | id z = ((k : ℝ) : ℂ)}) := by
    rw [← hr, Complex.ofReal_intCast]
    exact (pair _ _).mp (eigen k)
  have he : F {z | id z = ((k : ℝ) : ℂ)} = E {(k : ℝ)} := by
    change E {r : ℝ | (r : ℂ) = ((k : ℝ) : ℂ)} = _
    simp only [Complex.ofReal_inj]; rfl
  rw [he] at hm
  obtain ⟨v,hv⟩ := hm
  rw [← hv, ← mul_apply_eq_comp, E.inter _ _ measurableSet_Ici (measurableSet_singleton _)]
  split
  · next h => rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr
      (show (k : ℝ) ∈ Set.Ici 0 by rw [Set.mem_Ici]; exact_mod_cast h))]
  · next h =>
      have h' : ¬ (0 : ℝ) ≤ k := by exact_mod_cast h
      simp [Set.inter_singleton_of_notMem (show (k : ℝ) ∉ Set.Ici 0 from h')]


def A : StarSubalgebra ℂ Symbol where
  carrier := {f | ContDiff ℝ ∞ (fun t : ℝ => f t)}
  zero_mem' := by exact (contDiff_const (c := (0 : ℂ)) (𝕜 := ℝ) (E := ℝ) (n := ∞))
  one_mem' := by exact (contDiff_const (c := (1 : ℂ)) (𝕜 := ℝ) (E := ℝ) (n := ∞))
  add_mem' := fun {_ _} hf hg => by simp only [Set.mem_ofPred_eq] at hf hg; exact ContDiff.add hf hg
  mul_mem' := fun {_ _} hf hg => by simp only [Set.mem_ofPred_eq] at hf hg; exact ContDiff.mul hf hg
  algebraMap_mem' c := by exact (contDiff_const (c := c) (𝕜 := ℝ) (E := ℝ) (n := ∞))
  star_mem' := fun {_} hf => by simp only [Set.mem_ofPred_eq] at hf; exact Complex.conjCLE.contDiff.comp hf

lemma modeSmooth (k : ℤ) : smooth (fourier k) := by
  unfold smooth
  simp_rw [fourier_coe_apply]
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

lemma denseA : Dense (A : Set Symbol) := by
  have hs : Submodule.span ℂ (Set.range (@fourier period)) ≤ A.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact modeSmooth k
  intro f
  apply closure_mono (show (↑(Submodule.span ℂ (Set.range (@fourier period))) : Set Symbol) ⊆ A from hs)
  change f ∈ (Submodule.span ℂ (Set.range (@fourier period))).topologicalClosure
  rw [span_fourier_closure_eq_top]
  trivial

lemma modeDeriv (k : ℤ) : derivative (fourier k) ((k : ℂ) • fourier k) := by
  intro t
  convert hasDerivAt_fourier period k t using 1
  simp only [ContinuousMap.smul_apply, smul_eq_mul, period, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

lemma existsDeriv (f : Symbol) (hf : smooth f) : ∃ g, derivative f g := by
  let u : ℝ → ℂ := fun t => f t
  have hd : Differentiable ℝ u := ContDiff.differentiable hf (by simp)
  have hp : Function.Periodic u period := by
    intro t
    simp [u]
  let v : ℝ → ℂ := fun t => -Complex.I * deriv u t
  have hv : Function.Periodic v period := by
    intro t
    have h := (hd (t + period)).hasDerivAt.comp_add_const t period
    simp_rw [hp _] at h
    exact congrArg (-Complex.I * ·) (h.unique (hd t).hasDerivAt)
  have hc : Continuous v := continuous_const.mul (ContDiff.continuous_deriv hf (by simp))
  have hl : Continuous hv.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff.mpr
    exact hc
  refine ⟨⟨hv.lift,hl⟩,?_⟩
  intro t
  change HasDerivAt u (Complex.I * hv.lift (t : X)) t
  rw [hv.lift_coe]
  simp only [v, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  exact (hd t).hasDerivAt

lemma testDiag {f g : Symbol} (h : derivative f g) : diag (vec f) (vec g) := by
  intro k
  let m : ℝ → ℂ := fun t => @fourier period (-k) t
  let u : ℝ → ℂ := fun t => m t * f t
  let v : ℝ → ℂ := fun t => m t * g t
  have hu : Continuous u := by unfold u m; fun_prop
  have hv : Continuous v := by unfold v m; fun_prop
  have hd (t : ℝ) : HasDerivAt u (Complex.I * (v t - k * u t)) t := by
    convert (modeDeriv (-k) t).mul (h t) using 1
    simp only [u,v,m,ContinuousMap.smul_apply, smul_eq_mul, Int.cast_neg]
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := period)
    (fun t _ => hd t) ((continuous_const.mul (hv.sub (continuous_const.mul hu))).intervalIntegrable _ _)
  have ep : u period = u 0 := by unfold u m; rw [AddCircle.coe_period, AddCircle.coe_zero]
  rw [ep, sub_self, intervalIntegral.integral_const_mul, mul_eq_zero,
    or_iff_right Complex.I_ne_zero, intervalIntegral.integral_sub (g := fun t => (k : ℂ) * u t) (hv.intervalIntegrable _ _)
      ((continuous_const.mul hu).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    sub_eq_zero] at eq
  unfold basis vec
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp,
    fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [smul_eq_mul]
  change (1 / period) • (∫ t in (0 : ℝ)..period, v t) =
    (k : ℂ) * ((1 / period) • (∫ t in (0 : ℝ)..period, u t))
  rw [eq, mul_smul_comm]

lemma weak (x y : H) : (x,y) ∈ D.graph ↔ weakGraph x y := by
  rw [graph]
  constructor
  · intro h f g _ hd
    exact (symmetric (testDiag hd) h).symm
  intro h k
  have he := h _ _ (modeSmooth k) (modeDeriv k)
  unfold vec at he
  rw [map_smul, inner_smul_left] at he
  rw [basis.repr_apply_apply, basis.repr_apply_apply]
  simp only [basis, coe_fourierBasis, fourierLp]
  simpa using he

lemma prodBound (f : Symbol) (x : H) (t : X) :
    ‖f t * x t‖ ≤ ‖f‖ * ‖x t‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _)

def product (f : Symbol) (x : H) : H :=
  (MemLp.of_le_mul (Lp.memLp x)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    (Eventually.of_forall (prodBound f x))).toLp _

lemma product_ae (f : Symbol) (x : H) : ⇑(product f x) =ᵐ[μ] fun t => f t * x t :=
  MemLp.coeFn_toLp _

lemma product_norm (f : Symbol) (x : H) : ‖product f x‖ ≤ ‖f‖ * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [product_ae f x] with t ht
  rw [ht]
  exact prodBound f x t

def mult (f : Symbol) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := product f
       map_add' := by
         intro x y
         apply Lp.ext
         filter_upwards [product_ae f (x+y), Lp.coeFn_add x y, Lp.coeFn_add (product f x) (product f y),
           product_ae f x, product_ae f y] with t h1 h2 h3 h4 h5
         simp only [h1,h2,h3,Pi.add_apply,h4,h5,mul_add]
       map_smul' := by
         intro c x
         apply Lp.ext
         filter_upwards [product_ae f (c • x), Lp.coeFn_smul c x, Lp.coeFn_smul c (product f x),
           product_ae f x] with t h1 h2 h3 h4
         simp only [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,h4,smul_eq_mul,mul_left_comm] } : H →ₗ[ℂ] H)
    ‖f‖ (product_norm f)

lemma mult_ae (f : Symbol) (x : H) : ⇑(mult f x) =ᵐ[μ] fun t => f t * x t :=
  product_ae f x

lemma mult_inner (f : Symbol) (x y : H) :
    inner ℂ (mult (star f) x) y = inner ℂ x (mult f y) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae (star f) x, mult_ae f y] with t hx hy
  simp [hx,hy,mul_left_comm, mul_comm]

def M : Symbol →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := mult
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    simpa using mult_ae 1 x
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    exact (mult_ae 0 x).trans (by simp only [ContinuousMap.zero_apply,zero_mul]; exact (Lp.coeFn_zero ℂ 2 μ).symm)
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro x
    change mult (f+g) x = mult f x + mult g x
    apply Lp.ext
    filter_upwards [mult_ae (f+g) x, mult_ae f x, mult_ae g x,
      Lp.coeFn_add (mult f x) (mult g x)] with t h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3,ContinuousMap.add_apply,add_mul]
  map_mul' f g := by
    apply ContinuousLinearMap.ext
    intro x
    change mult (f*g) x = mult f (mult g x)
    apply Lp.ext
    filter_upwards [mult_ae (f*g) x, mult_ae f (mult g x), mult_ae g x] with t h1 h2 h3
    simp [h1,h2,h3,mul_assoc]
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    change mult _ x = c • x
    apply Lp.ext
    exact (mult_ae _ x).trans (Lp.coeFn_smul c x).symm
  map_star' f := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    exact (mult_inner f x y).trans (ContinuousLinearMap.adjoint_inner_left (mult f) y x).symm

lemma mult_vec (f g : Symbol) : mult f (vec g) = vec (f*g) := by
  apply Lp.ext
  refine (mult_ae _ _).trans ?_
  unfold vec
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f*g)] with t h1 h2
  rw [h1,h2,ContinuousMap.mul_apply]

lemma inj : Function.Injective M := by
  intro f g h
  have he : mult f (vec 1) = mult g (vec 1) := DFunLike.congr_fun h _
  rw [mult_vec, mult_vec, mul_one, mul_one] at he
  exact ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) μ he

lemma testProduct {f g a b : Symbol} (h : derivative f g) (d : derivative a b) :
    derivative (star f * a) (star f * b - star g * a) := by
  intro t
  convert (h t).star.mul (d t) using 1
  · rfl
  · simp [star_mul]; ring

lemma comm (f g : Symbol) (hf : f ∈ A) (h : derivative f g) :
    Triple.Spec.BoundedCommutator D (M f) (M g) := by
  intro x
  have hx := (weak _ _).mp (D.mem_graph x)
  have he : weakGraph (mult f x) (mult f (D x) + mult g x) := by
    intro a b ha d
    have e := hx _ _ (show star f * a ∈ A from A.mul_mem (A.star_mem' hf) ha) (testProduct h d)
    have es (u v : Symbol) : vec (u-v) = vec u - vec v := map_sub (ContinuousMap.toLp 2 μ ℂ) u v
    rw [es, inner_sub_left, ← mult_vec, ← mult_vec, ← mult_vec, mult_inner, mult_inner, mult_inner] at e
    rw [inner_add_right,e,sub_add_cancel]
  obtain ⟨hm,heq⟩ := (pair _ _).mp ((graph _ _).mp ((weak _ _).mpr he))
  exact ⟨hm, (congrArg (· - mult f (D x)) heq).trans (add_sub_cancel_left _ _)⟩

lemma closureM (f : Symbol) : M f ∈ Triple.Spec.B (M.comp A.subtype) := by
  have hc : Continuous M := by
    let L := M.toAlgHom.toLinearMap
    have h (g : Symbol) : ‖L g‖ ≤ 1 * ‖g‖ := by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (product_norm g)
    exact (L.mkContinuous 1 h).continuous
  change M f ∈ closure (↑(M.comp A.subtype).range : Set (H →L[ℂ] H))
  apply closure_mono _ (mem_closure_image hc.continuousAt (denseA f))
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

theorem circle : Spec.circle := by
  obtain ⟨E,hE,hp⟩ := projection
  refine ⟨A,M,D,E,fun _ => Iff.rfl,mult_ae,weak,domain,action,?_,hE,hp,denseA,closureM⟩
  refine ⟨fun _ _ h => Subtype.ext (inj h),selfAdj,resolvent,?_⟩
  intro f
  obtain ⟨g,hg⟩ := existsDeriv f f.property
  exact ⟨M g,comm f g f.property hg⟩

end IndexGeometry.AN10.CircleDirac
