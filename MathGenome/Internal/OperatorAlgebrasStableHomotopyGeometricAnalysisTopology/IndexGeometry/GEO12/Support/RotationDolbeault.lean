import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RotationDolbeault
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RotationSphere
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace IndexGeometry.GEO12.RotationDolbeault
open RotationSphere Equivariant Complex
open scoped ComplexConjugate _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open Filter Topology

/-- In the affine coordinate, global holomorphic sections of O(-n) have
transition f(z) = z^(-n) h(1/z) with h regular at zero. -/
theorem affine_kernel (n : ℕ) {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hh : ContinuousAt h 0) (glue : ∀ z : ℂ, z ≠ 0 → f z = z⁻¹ ^ n * h z⁻¹) :
    ∀ z, f z = (0 : ℂ)^n * h 0 := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  intro z
  apply hf.apply_eq_of_tendsto_cocompact
  apply ((hi.pow n).mul (hh.tendsto.comp hi)).congr'
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
  exact (glue w hw).symm

lemma cr {f : ℂ → ℂ} (hf : Differentiable ℝ f) (h : ∀ z, barD f z = 0) :
    Differentiable ℂ f := by
  intro z
  let L := fderiv ℝ f z
  have hi : L I = I * L 1 := by
    have e : L 1 + I * L I = 0 := h z
    apply mul_left_cancel₀ I_ne_zero
    rw [← mul_assoc, ← sq, I_sq]
    linear_combination e
  suffices HasFDerivAt f ((L 1) • (1 : ℂ →L[ℂ] ℂ)) z from this.differentiableAt
  apply hasFDerivAt_of_restrictScalars ℝ (hf z).hasFDerivAt
  ext w : 1
  change L 1 * w = L w
  have hw : w.re • (1 : ℂ) + w.im • I = w := by simp [real_smul]
  conv_rhs => rw [← hw, map_add, map_smul, map_smul, hi]
  conv_lhs => rw [← hw]
  simp only [real_smul]
  ring

lemma dual_cr {f : ℂ → ℂ} (hf : Differentiable ℝ f) (h : ∀ z, holD f z = 0) :
    Differentiable ℂ (fun z => conj (f z)) := by
  apply cr (Complex.differentiable_conj.comp hf)
  intro z
  have e := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv
  unfold barD
  rw [show fderiv ℝ (⇑(conj : ℂ →+* ℂ) ∘ f) z = _ from e]
  simpa [holD, sub_eq_add_neg] using congrArg (conj : ℂ → ℂ) (h z)

lemma sc_ne (z : ℂ) : (scale z : ℂ) ≠ 0 := by
  apply ofReal_ne_zero.mpr
  unfold scale
  positivity

lemma rad_ne (z : ℂ) : radius z ≠ 0 := by
  unfold radius
  exact ofReal_ne_zero.mpr (by positivity)

lemma rad_inv {z : ℂ} (hz : z ≠ 0) : radius z⁻¹ = radius z / ‖z‖ := by
  unfold radius
  rw [← ofReal_div, norm_inv, ← Real.sqrt_sq (norm_nonneg z)]
  congr 1
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  rw [Real.sqrt_sq (norm_nonneg z)]
  field_simp
  ring

lemma scale_inv {z : ℂ} (hz : z ≠ 0) : (scale z⁻¹ : ℂ) = scale z * (‖z‖ : ℂ)^2 := by
  rw [← ofReal_pow, ← ofReal_mul, ofReal_inj]
  unfold scale
  rw [norm_inv]
  field_simp
  ring

variable (S : RotationSphere.Model)
lemma swap (z : ℂ) (hz : z ≠ 0) :
    (S.c true).invFun z⁻¹ = (S.c false).invFun z := by
  have ht : z ∈ (S.c false).target := by rw [(S.c false).onto]; trivial
  have hx : (S.c false).invFun z ∈ (S.c false).source := (S.c false).map_target ht
  have e : (S.c false).toFun ((S.c false).invFun z) = z := (S.c false).right_inv ht
  have hy : (S.c false).invFun z ∈ (S.c true).source := (S.overlap false _ hx).mpr (by rw [e]; exact hz)
  have eq := S.reciprocal false _ hx hy
  rw [e] at eq
  rw [← eq]
  exact (S.c true).left_inv hy

lemma src_change (s : S.D.sections) (z : ℂ) (hz : z ≠ 0) :
    src S true s z⁻¹ = diag 1 (tau z * phase z) (src S false s z) := by
  have ht : z ∈ (S.c false).target := by rw [(S.c false).onto]; trivial
  have hx : (S.c false).invFun z ∈ (S.c false).source := (S.c false).map_target ht
  have e : (S.c false).toFun ((S.c false).invFun z) = z := (S.c false).right_inv ht
  have hy : (S.c false).invFun z ∈ (S.c true).source := (S.overlap false _ hx).mpr (by rw [e]; exact hz)
  unfold src
  rw [swap S z hz]
  simp only [S.changeD _ hx hy, e]


lemma read_smooth {M : Manifold} {D : Psi.Summand M} {h : D.B.Metric}
    {c : RotationSphere.Chart M} (E : UnitFrame D h c) (s : D.sections) :
    ContDiff ℝ ∞ (fun z => E.e (c.invFun z) (D.project _ (s.val.val _))) := by
  let f := fun x => E.e x (D.project x (s.val.val x))
  have hf (a : M) (ha : a ∈ c.source) : ContMDiffAt M.model 𝓘(ℝ,Pair) ∞ f a := by
    let e := Pi.basisFun ℂ (Fin D.B.rank)
    let w := fun x => D.B.coord a x (s.val.val x)
    let L := fun x => (E.e x).toLinearMap.comp
      ((D.project x).comp (D.B.coord a x).symm.toLinearMap)
    have eq : f = fun x => ∑ j, w x j • L x (e j) := by
      funext x
      simpa [f,L,w,e] using (congrArg (L x) (e.sum_repr (w x))).symm
    rw [eq]
    apply ContMDiffAt.sum
    intro j _
    exact (((ContinuousLinearMap.lsmul ℝ ℂ (E := Pair)).contMDiff.contMDiffAt.comp a ((s.val.property a j).contMDiffAt ((isOpen_univ.inter (D.B.opened a)).mem_nhds
      ⟨Set.mem_univ _,D.B.covers a⟩))).clm_apply ((E.read a (e j)).contMDiffAt
        ((c.open_source.inter (D.B.opened a)).mem_nhds ⟨ha,D.B.covers a⟩)))
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact contMDiffAt_iff_contDiffAt.mp ((hf _ (c.map_target
    (show z ∈ c.target by rw [c.onto]; trivial))).comp z (c.backward z))

lemma radius_diff : Differentiable ℝ radius := by
  exact Complex.differentiable_ofReal.comp
    ((differentiable_const (1 : ℝ) |>.add (contDiff_norm_sq ℝ (E := ℂ) (n := 1) |>.differentiable (by simp))).sqrt
      (fun z => by dsimp; positivity))

lemma weight_diff : Differentiable ℝ (fun z => (scale z : ℂ) * radius z) :=
  (Complex.differentiable_ofReal.comp
    (RotationSphere.Affine.smooth_scale.differentiable (by simp))).mul radius_diff


lemma negative_twist (n : ℕ) (hn : n ≠ 0) (f : Bool → ℂ → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i))
    (h : ∀ z : ℂ, z ≠ 0 → f true z⁻¹ = z^n * f false z) :
    ∀ i z, f i z = 0 := by
  have glue (i : Bool) (z : ℂ) (hz : z ≠ 0) : f i z = z⁻¹^n * f (!i) z⁻¹ := by
    cases i
    · simp only [Bool.not_false, h z hz, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hz), one_mul]
    · simpa using h z⁻¹ (inv_ne_zero hz)
  intro i z
  simpa [zero_pow hn] using affine_kernel n (hf i) (hf (!i)).continuous.continuousAt (glue i) z

lemma second_factor (z u : ℂ) (hz : z ≠ 0) :
    conj ((scale z⁻¹ : ℂ) * radius z⁻¹ * (tau z * phase z * u)) =
      -(z * conj ((scale z : ℂ) * radius z * u)) := by
  have ht : tau z * phase z = -conj (phase z) := by
    rw [tau, neg_mul, sq, mul_assoc, phase_unit hz, mul_one]
  rw [ht, scale_inv hz, rad_inv hz]
  simp only [map_mul, map_neg, starRingEnd_self_apply, map_div₀, conj_ofReal, map_pow, phase]
  have hn : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  field_simp

/-- Conjugation of the weighted second component gives the negative twist of degree one. The first component has trivial transition. -/
theorem kernel_coordinates {P : S.D.Op S.T} (hp : Formula S P)
    {s : S.D.sections} (hs : P s = 0) :
    ∃ a : ℂ, ∀ i z, src S i s z = (a,0) := by
  have hd (i) : Differentiable ℝ (src S i s) :=
    (read_smooth (S.E i) s).differentiable (by simp)
  let f := fun i z => (src S i s z).1
  let k := fun i z => (scale z : ℂ) * radius z * (src S i s z).2
  have eq (i z) : barD (f i) z = 0 ∧ holD (k i) z = 0 := by
    have e := hp i s z
    rw [hs] at e
    have zero : dst S i 0 z = (0,0) := by unfold dst; dsimp only; change (S.F i).e _ (S.T.project _ 0) = 0; rw [map_zero, map_zero]
    rw [zero] at e
    exact ⟨(div_eq_zero_iff.mp (congrArg Prod.fst e.symm)).resolve_right (sc_ne z),
      (div_eq_zero_iff.mp (congrArg Prod.snd e.symm)).resolve_right
        (mul_ne_zero (pow_ne_zero 2 (sc_ne z)) (rad_ne z))⟩
  have hf (i) : Differentiable ℂ (f i) := cr (hd i).fst (fun z => (eq i z).1)
  have glue (i : Bool) (z : ℂ) (hz : z ≠ 0) : f i z = z⁻¹^0 * f (!i) z⁻¹ := by
    cases i
    · simp [f, src_change S s z hz, diag]
    · have he := congrArg Prod.fst (src_change S s z⁻¹ (inv_ne_zero hz))
      simpa [f,diag] using he
  have first (i z) : f i z = f (!i) 0 := by
    simpa using affine_kernel 0 (hf i) (hf (!i)).continuous.continuousAt (glue i) z
  let g := fun (i : Bool) z => if i then -conj (k i z) else conj (k i z)
  have hg (i) : Differentiable ℂ (g i) := by
    have h : Differentiable ℂ (fun z => conj (k i z)) :=
      dual_cr (weight_diff.mul (hd i).snd) (fun z => (eq i z).2)
    cases i
    · exact h
    · exact h.neg
  have van := negative_twist 1 (by decide) g hg (by
    intro z hz
    simp only [g, k, src_change S s z hz, diag, LinearMap.coe_mk, AddHom.coe_mk,
      second_factor z _ hz, ↓reduceIte, Bool.false_eq_true, neg_neg, pow_one])
  refine ⟨f true 0, fun i z => Prod.ext ?_ ?_⟩
  · cases i
    · exact first false z
    · exact (first true z).trans (first false 0)
  · have he := van i z
    cases i <;> simpa [g,k,ofReal_ne_zero.mp (sc_ne z),rad_ne] using he


lemma proj_val {M : Manifold} {D : Psi.Summand M} (hd : ∀ x, D.p x = LinearMap.id)
    (x : M) (v : D.B.fiber x) : (D.project x v).val = v :=
  DFunLike.congr_fun (hd x) v

lemma section_ext {M : Manifold} {D : Psi.Summand M} (hd : ∀ x, D.p x = LinearMap.id)
    {h : D.B.Metric} {c : Bool → RotationSphere.Chart M}
    (cover : ∀ x, x ∈ (c false).source ∨ x ∈ (c true).source)
    (E : ∀ i, UnitFrame D h (c i)) {s t : D.sections}
    (he : ∀ i (z : ℂ), let x := (c i).invFun z
                       (E i).e x (D.project x (s.val.val x)) =
                         (E i).e x (D.project x (t.val.val x))) : s = t := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ : ∃ i, x ∈ (c i).source := (cover x).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have e := he i ((c i).toFun x)
  have ex : (c i).invFun ((c i).toFun x) = x := (c i).left_inv hi
  rw [ex] at e
  have eq := congrArg Subtype.val (((E i).e x).injective e)
  simpa only [proj_val hd] using eq

def unitField (x : S.M) : S.D.fiber x := ((S.E (S.pick x)).e x).symm (1,0)

lemma unit_coords (i : Bool) (x : S.M) (hi : x ∈ (S.c i).source) :
    (S.E i).e x (unitField S x) = (1,0) := by
  have h := S.mem_pick x
  have e : (S.E (S.pick x)).e x (unitField S x) = (1,0) :=
    LinearEquiv.apply_symm_apply _ _
  cases hp : S.pick x <;> rw [hp] at h e <;> cases i
  · exact e
  · rw [S.changeD x h hi, e]
    simp [diag]
  · rw [S.changeD x hi h] at e
    have fst : ((S.E false).e x (unitField S x)).1 = 1 := by
      simpa [diag] using congrArg Prod.fst e
    have hz := (S.overlap false x hi).mp h
    have ht' := right_ne_zero_of_mul_eq_one (tau_unit hz)
    have hp' := right_ne_zero_of_mul_eq_one (phase_unit hz)
    exact Prod.ext fst ((mul_eq_zero.mp (congrArg Prod.snd e)).resolve_left (mul_ne_zero ht' hp'))
  · exact e

def unitSection : S.D.sections := S.D.proj ⟨fun x => (unitField S x).val, by
  intro a j x hx
  let i := S.pick x
  have hi : x ∈ (S.c i).source := S.mem_pick x
  have hn := ((S.c i).open_source.inter (S.D.B.opened a)).mem_nhds ⟨hi,hx.2⟩
  have hs := contMDiffAt_pi_module_iff.mp (((S.E i).write a (1,0)).contMDiffAt hn) j
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  have e := ((S.E i).e y).symm_apply_eq.mpr (unit_coords S i y hy.1).symm
  rw [e]⟩

lemma unit_val (x : S.M) : (unitSection S).val.val x = (unitField S x).val := by
  unfold unitSection
  exact (S.D.point _ x).trans (proj_val S.fullD x _)

lemma unit_src (i : Bool) (z : ℂ) : src S i (unitSection S) z = (1,0) := by
  have hx : (S.c i).invFun z ∈ (S.c i).source :=
    (S.c i).map_target (by rw [(S.c i).onto]; trivial)
  unfold src
  dsimp only
  rw [unit_val, show S.D.project _ (unitField S _).val = unitField S ((S.c i).invFun z) from
    Subtype.ext (proj_val S.fullD _ _)]
  exact unit_coords S i _ hx

theorem smooth_kernel {P : S.D.Op S.T} (hp : Formula S P) :
    ∃ u : S.D.sections, u ≠ 0 ∧ LinearMap.ker P = ℂ ∙ u ∧
      ∀ (A : Representation ℂ Circle S.D.sections), Translates S.a A → ∀ g, A g u = u := by
  have hu : P (unitSection S) = 0 := by
    apply section_ext S.fullT S.cover S.F
    intro i z
    change dst S i (P (unitSection S)) z = dst S i 0 z
    rw [hp]
    simp only [unit_src, mul_zero, barD, holD, fderiv_const_apply, zero_apply,
      add_zero, sub_zero, zero_div]
    unfold dst
    dsimp only
    change (0 : Pair) = (S.F i).e _ (S.T.project _ 0)
    rw [map_zero,map_zero]
  refine ⟨unitSection S, ?_, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr hu), ?_⟩
  · intro he
    have e := unit_src S false 0
    rw [he] at e
    unfold src at e
    dsimp only at e
    change (S.E false).e _ (S.D.project _ 0) = (1,0) at e
    rw [map_zero,map_zero] at e
    simpa using congrArg Prod.fst e
  · intro s hs
    obtain ⟨a,ha⟩ := kernel_coordinates S hp hs
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, section_ext S.fullD S.cover S.E ?_⟩
    intro i z
    change src S i (a • unitSection S) z = src S i s z
    rw [ha, show src S i (a • unitSection S) z = a • src S i (unitSection S) z by
      unfold src
      dsimp only
      rw [← map_smul, ← map_smul]
      rfl, unit_src]
    simp
  · intro A hA g
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hA, unit_val, unit_val]
    apply congrArg Subtype.val
    let i := S.pick x
    have hx : x ∈ (S.c i).source := S.mem_pick x
    have hy := (S.rotate i g⁻¹ x hx).1
    apply ((S.E i).e x).injective
    rw [S.weightD i g x hx, unit_coords S i x hx,
      show S.D.project _ (unitField S (g⁻¹ • x)).val = unitField S _ from
        Subtype.ext (proj_val S.fullD _ _), unit_coords S i _ hy]
    simp [diag]

lemma dst_change (s : S.T.sections) (z : ℂ) (hz : z ≠ 0) :
    dst S true s z⁻¹ = diag (tau z) (phase z) (dst S false s z) := by
  have ht : z ∈ (S.c false).target := by rw [(S.c false).onto]; trivial
  have hx : (S.c false).invFun z ∈ (S.c false).source := (S.c false).map_target ht
  have e : (S.c false).toFun ((S.c false).invFun z) = z := (S.c false).right_inv ht
  have hy : (S.c false).invFun z ∈ (S.c true).source := (S.overlap false _ hx).mpr (by rw [e]; exact hz)
  unfold dst
  rw [swap S z hz]
  simp only [S.changeT _ hx hy, e]


/-- Equations for the two components of the formal adjoint in unit frames. -/
def DualEquations (v : S.T.sections) : Prop :=
  ∀ i z, holD (fun w => (scale w : ℂ) * (dst S i v w).1) z = 0 ∧
    barD (fun w => (dst S i v w).2 / radius w) z = 0

lemma scale_diff : Differentiable ℝ (fun z => (scale z : ℂ)) :=
  Complex.differentiable_ofReal.comp
    (RotationSphere.Affine.smooth_scale.differentiable (by simp))

lemma canonical_factor (z u : ℂ) (hz : z ≠ 0) :
    -conj ((scale z⁻¹ : ℂ) * (tau z * u)) = z^2 * conj ((scale z : ℂ) * u) := by
  rw [scale_inv hz]
  simp only [tau,map_mul,map_neg,map_pow,starRingEnd_self_apply,conj_ofReal,phase]
  have hn : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  field_simp

/-- The two dual equations give holomorphic sections of O(-2) and O(-1). -/
theorem dual_zero (v : S.T.sections) (h : DualEquations S v) : v = 0 := by
  have hd (i) : Differentiable ℝ (dst S i v) :=
    (read_smooth (S.F i) v).differentiable (by simp)
  let k := fun i z => (scale z : ℂ) * (dst S i v z).1
  let f := fun (i : Bool) z => if i then -conj (k i z) else conj (k i z)
  let g := fun i z => (dst S i v z).2 / radius z
  have hf (i) : Differentiable ℂ (f i) := by
    have e : Differentiable ℂ (fun z => conj (k i z)) :=
      dual_cr (scale_diff.mul (hd i).fst) (fun z => (h i z).1)
    cases i
    · exact e
    · exact e.neg
  have hg (i) : Differentiable ℂ (g i) :=
    cr (by simp only [g,div_eq_mul_inv]; exact (hd i).snd.mul (radius_diff.inv rad_ne)) (fun z => (h i z).2)
  have vf := negative_twist 2 (by decide) f hf (by
    intro z hz
    simp only [f,k,dst_change S v z hz, diag, LinearMap.coe_mk, AddHom.coe_mk,
      ↓reduceIte, Bool.false_eq_true]
    exact canonical_factor z _ hz)
  have vg := negative_twist 1 (by decide) g hg (by
    intro z hz
    simp only [g,dst_change S v z hz,diag,LinearMap.coe_mk,AddHom.coe_mk,rad_inv hz,phase]
    have hn : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
    field_simp)
  apply section_ext S.fullT S.cover S.F
  intro i z
  change dst S i v z = dst S i 0 z
  have zero : dst S i 0 z = (0,0) := by
    unfold dst
    dsimp only
    change (S.F i).e _ (S.T.project _ 0) = 0
    rw [map_zero, map_zero]
  rw [zero]
  apply Prod.ext
  · have he := vf i z
    cases i <;> simpa [f,k,ofReal_ne_zero.mp (sc_ne z)] using he
  · exact (div_eq_zero_iff.mp (vg i z)).resolve_right (rad_ne z)


lemma coord_iso (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source) :
    ((S.c i).d x).IsInvertible := by
  have inj : Function.Injective ((S.c i).d x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra ne
    have e := S.round i x hx v v
    change (S.c i).d x v = 0 at hv
    rw [hv, inner_zero_left, mul_zero] at e
    exact (S.metric.positive x v ne).ne' e
  have hd : Module.finrank ℝ (Tangent S.M x) = Module.finrank ℝ ℂ := by
    rw [(tangentSpaceCastModel S.M.model x).finrank_eq, finrank_real_complex]
    change Module.finrank ℝ (Fin S.M.dim → ℝ) = 2
    simpa using S.dim
  have bij : Function.Bijective ((S.c i).d x).toLinearMap :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj⟩
  exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv, rfl⟩

lemma coeff_ne (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (ξ : Cotangent S.M x) (hn : ξ ≠ 0) : (S.c i).coeff x ξ ≠ 0 := by
  intro h
  let L := ξ.comp ((S.c i).d x).inverse.toLinearMap
  change (L 1 : ℂ) + I * (L I : ℂ) = 0 at h
  have h₁ : L 1 = 0 := by simpa using congrArg Complex.re h
  have h₂ : L I = 0 := by simpa using congrArg Complex.im h
  have hl (w : ℂ) : L w = 0 := by
    have e : w.re • (1 : ℂ) + w.im • I = w := by simp [real_smul]
    rw [← e, map_add, map_smul, map_smul, h₁, h₂, smul_zero, smul_zero, add_zero]
  apply hn
  ext v
  have e := hl ((S.c i).d x v)
  change ξ (((S.c i).d x).inverse ((S.c i).d x v)) = 0 at e
  rw [(coord_iso S i x hx).inverse_apply_eq.mpr rfl] at e
  exact e

lemma diag_bijective {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Bijective (diag a b) := by
  constructor
  · intro u v h
    exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
      (mul_left_cancel₀ hb (congrArg Prod.snd h))
  · intro v
    exact ⟨(v.1/a,v.2/b), Prod.ext (mul_div_cancel₀ _ ha) (mul_div_cancel₀ _ hb)⟩

theorem elliptic (x : S.M) (ξ : Cotangent S.M x) (hn : ξ ≠ 0) :
    Function.Bijective (leading S x ξ) := by
  let i := S.pick x
  have hi := S.mem_pick x
  have he : phase ((S.c i).coeff x ξ) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (phase_unit (coeff_ne S i x hi ξ hn))
  have hs : Function.Bijective (S.symbol x ξ) := by
    rw [compatible S i x hi]
    exact ((S.F i).e x).symm.bijective.comp
      ((diag_bijective (mul_ne_zero I_ne_zero he)
        (mul_ne_zero I_ne_zero (by simpa using he : conj (phase ((S.c i).coeff x ξ)) ≠ 0))).comp
          ((S.E i).e x).bijective)
  have hr : (Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (OrderChange.dualPos S.metric hn)).ne'
  exact (LinearEquiv.smulOfNeZero ℂ (S.T.fiber x) _ hr).bijective.comp hs


lemma linear_pair (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a + I * L (a * I) = conj a * (L 1 + I * L I) ∧
    L a - I * L (a * I) = a * (L 1 - I * L I) := by
  have e (w : ℂ) : L w = w.re * L 1 + w.im * L I := by
    have hw : w.re • (1 : ℂ) + w.im • I = w := by simp [real_smul]
    rw [← hw, map_add, map_smul, map_smul]; simp [real_smul]
  rw [e a, e (a * I)]
  constructor <;> apply Complex.ext <;> simp <;> ring

lemma rotate_derivatives (f : ℂ → ℂ) (hf : Differentiable ℝ f) (a b z : ℂ) :
    barD (fun w => b * f (a * w)) z = b * conj a * barD f (a*z) ∧
    holD (fun w => b * f (a * w)) z = b * a * holD f (a*z) := by
  let L := ContinuousLinearMap.mul ℝ ℂ a
  let R := ContinuousLinearMap.mul ℝ ℂ b
  have d := (R.hasFDerivAt.comp z ((hf (L z)).hasFDerivAt.comp z L.hasFDerivAt)).fderiv
  have e (v : ℂ) : fderiv ℝ (fun w => b * f (a*w)) z v =
      b * fderiv ℝ f (a*z) (a*v) := DFunLike.congr_fun d v
  unfold barD holD
  rw [e,e,mul_one]
  obtain ⟨p,q⟩ := linear_pair (fderiv ℝ f (a*z)) a
  constructor
  · linear_combination b * p
  · linear_combination b * q

def rot (i : Bool) (g : Circle) : ℂ := if i then ↑g else ↑(g⁻¹)

lemma rotate_chart (i : Bool) (g : Circle) (z : ℂ) :
    (S.c i).invFun (rot i g * z) = g⁻¹ • (S.c i).invFun z := by
  have ht : z ∈ (S.c i).target := by rw [(S.c i).onto]; trivial
  have hx : (S.c i).invFun z ∈ (S.c i).source := (S.c i).map_target ht
  have e : (S.c i).toFun ((S.c i).invFun z) = z := (S.c i).right_inv ht
  obtain ⟨hy,he⟩ := S.rotate i g⁻¹ _ hx
  rw [inv_inv, e] at he
  unfold rot
  rw [← he]
  exact (S.c i).left_inv hy

lemma src_rot (i : Bool) (g : Circle) (z : ℂ) (s : S.D.sections)
    {A : Representation ℂ Circle S.D.sections} (h : Translates S.a A) :
    src S i (A g s) z =
      diag 1 (if i then ↑(g⁻¹) else 1) (src S i s (rot i g * z)) := by
  have hx : (S.c i).invFun z ∈ (S.c i).source :=
    (S.c i).map_target (by rw [(S.c i).onto]; trivial)
  unfold src
  rw [rotate_chart]
  dsimp only
  rw [h]
  have e (x) (u : S.D.fiber x) : S.D.project x u.val = u := Subtype.ext (proj_val S.fullD _ _)
  rw [e, S.weightD i g _ hx]

lemma dst_rot (i : Bool) (g : Circle) (z : ℂ) (s : S.T.sections)
    {B : Representation ℂ Circle S.T.sections} (h : Translates S.b B) :
    dst S i (B g s) z = diag (if i then ↑(g⁻¹) else ↑g)
      (if i then 1 else ↑(g⁻¹)) (dst S i s (rot i g * z)) := by
  have hx : (S.c i).invFun z ∈ (S.c i).source :=
    (S.c i).map_target (by rw [(S.c i).onto]; trivial)
  unfold dst
  rw [rotate_chart]
  dsimp only
  rw [h]
  have e (x) (u : S.T.fiber x) : S.T.project x u.val = u := Subtype.ext (proj_val S.fullT _ _)
  rw [e, S.weightT i g _ hx]

theorem intertwines {P : S.D.Op S.T} (hp : Formula S P)
    (A : Representation ℂ Circle S.D.sections)
    (B : Representation ℂ Circle S.T.sections) (ha : Translates S.a A) (hb : Translates S.b B)
    (g : Circle) (s : S.D.sections) : P (A g s) = B g (P s) := by
  apply section_ext S.fullT S.cover S.F
  intro i z
  change dst S i (P (A g s)) z = dst S i (B g (P s)) z
  rw [dst_rot S i g z _ hb, hp, hp]
  have hd : Differentiable ℝ (src S i s) :=
    (read_smooth (S.E i) s).differentiable (by simp)
  let b : ℂ := if i then ↑(g⁻¹) else 1
  have hn (w : ℂ) : ‖rot i g * w‖ = ‖w‖ := by cases i <;> simp [rot]
  have hs (w : ℂ) : scale (rot i g * w) = scale w := by simp only [scale,hn]
  have hr (w : ℂ) : radius (rot i g * w) = radius w := by simp only [radius,hn]
  have e : (fun w => (scale w : ℂ) * radius w * (src S i (A g s) w).2) =
      fun w => b * ((scale (rot i g * w) : ℂ) * radius (rot i g * w) *
        (src S i s (rot i g * w)).2) := by
    funext w
    rw [src_rot S i g w s ha, hs, hr]
    change _ * (b * _) = _
    ring
  rw [e, (rotate_derivatives (fun w => (scale w : ℂ) * radius w * (src S i s w).2) (weight_diff.mul hd.snd) (rot i g) b z).2]
  have e₁ : (fun w => (src S i (A g s) w).1) =
      fun w => 1 * (src S i s (rot i g * w)).1 := by
    funext w
    rw [src_rot S i g w s ha]
    rfl
  rw [e₁, (rotate_derivatives _ hd.fst (rot i g) 1 z).1, hs, hr]
  have hg : (↑(g⁻¹) : ℂ) * ↑g = 1 := by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [Circle.coe_inv_eq_conj] at hg
  cases i <;> simp only [diag,b,rot,Circle.coe_inv_eq_conj, LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte,starRingEnd_self_apply,hg,one_mul,← mul_div_assoc]

lemma full_bij {M : Manifold} {D : Psi.Summand M} (hd : ∀ x, D.p x = LinearMap.id)
    (x : M) : Function.Bijective (D.project x) ∧ Function.Bijective (D.fiber x).subtype := by
  have p := proj_val hd x
  exact ⟨⟨Function.LeftInverse.injective p, fun v => ⟨v.val,Subtype.ext (p _)⟩⟩,
    Subtype.val_injective,fun v => ⟨D.project x v,p v⟩⟩

open Psi.Summand
lemma ambient_elliptic {P : S.D.Op S.T} (hp : Principal 1 P (leading S)) :
    Psi.Elliptic 1 (extendOp P) := by
  refine ⟨extendSym (leading S),hp,fun x ξ hn => ?_⟩
  exact (full_bij S.fullT x).2.comp ((elliptic S x ξ hn).comp (full_bij S.fullD x).1)

lemma full_section {M : Manifold} {D : Psi.Summand M} (hd : ∀ x, D.p x = LinearMap.id)
    (s : D.B.sections) : (D.proj s).val = s := by
  apply Subtype.ext
  funext x
  exact (D.point s x).trans (proj_val hd _ _)

open Sobolev.Scale in
/-- Identify the smooth cokernel with the space of smooth weak adjoint solutions through the Sobolev quotient. -/
theorem surjective_of_dual (ν : Sobolev.DensityMeasure S.density)
    {P : S.D.Op S.T} (hp : Principal 1 P (leading S))
    (weak : ∀ v, C01_04.Null ν S.hT (extendOp P) v → DualEquations S (S.T.proj v)) :
    Function.Surjective P := by
  have ep := ambient_elliptic S hp
  obtain ⟨U⟩ := partition_exists S.closed S.D.B
  obtain ⟨V⟩ := partition_exists S.closed S.T.B
  obtain ⟨X⟩ := model_exists (d := S.density) S.closed U (0+1)
  obtain ⟨Y⟩ := model_exists (d := S.density) S.closed V 0
  obtain ⟨Z⟩ := model_exists (d := S.density) S.closed V (-0)
  obtain ⟨K,hK,_,_,_,H⟩ := (C01_04.elliptic S.closed ep ν S.hD S.hT U V).2.2
  obtain ⟨i,j,_,_,L,hi,hj,_,_,hl,hf,_,_,⟨e,_⟩,_⟩ := H 0 X Y Z
  obtain ⟨c⟩ := D01_01.smoothCokernel S.closed ep hl hf hi hj
  have vanish (v : K) : v = 0 := by
    have h := dual_zero S _ (weak _ ((hK _).mp v.property))
    apply Subtype.ext
    exact (full_section S.fullT v.val).symm.trans (congrArg Subtype.val h)
  intro v
  have hv : (LinearMap.range (extendOp P)).mkQ v.val = 0 := by
    apply (c.trans e).injective
    rw [map_zero]
    exact vanish _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨u,hu⟩ := hv
  exact ⟨S.D.proj u, Subtype.ext hu⟩


lemma reciprocal_derivatives {f : ℂ → ℂ} (hf : Differentiable ℝ f) {z : ℂ} (hz : z ≠ 0) :
    barD (fun w => f w⁻¹) z = conj (-(z^2)⁻¹) * barD f z⁻¹ ∧
    holD (fun w => f w⁻¹) z = -(z^2)⁻¹ * holD f z⁻¹ := by
  have d := ((hf z⁻¹).hasFDerivAt.comp z (hasDerivAt_inv hz).complexToReal_fderiv).fderiv
  have e (v : ℂ) : fderiv ℝ (fun w => f w⁻¹) z v =
      fderiv ℝ f z⁻¹ (-(z^2)⁻¹*v) := DFunLike.congr_fun d v
  unfold barD holD
  rw [e,e,mul_one]
  exact linear_pair _ _

lemma holD_twist {f : ℂ → ℂ} (hf : Differentiable ℝ f) (z : ℂ) :
    holD (fun w => -conj w * f w) z = -conj z * holD f z := by
  have e := (conjCLE.toContinuousLinearMap.hasFDerivAt.neg.mul (hf z).hasFDerivAt).fderiv
  unfold holD
  rw [show fderiv ℝ (fun w => -conj w * f w) z = _ from e]
  simp
  ring_nf
  simp [I_sq]

def first (i : Bool) (s : S.D.sections) (z : ℂ) := (src S i s z).1
def second (i : Bool) (s : S.D.sections) (z : ℂ) :=
  (scale z : ℂ) * radius z * (src S i s z).2
def localOp (i : Bool) (s : S.D.sections) (z : ℂ) : Pair :=
  (barD (first S i s) z / scale z,
    holD (second S i s) z / ((scale z : ℂ)^2 * radius z))

lemma first_smooth (i : Bool) (s : S.D.sections) : ContDiff ℝ ∞ (first S i s) :=
  (read_smooth (S.E i) s).fst

lemma scale_smooth : ContDiff ℝ ∞ (fun z => (scale z : ℂ)) :=
  ofRealCLM.contDiff.comp RotationSphere.Affine.smooth_scale

lemma radius_smooth : ContDiff ℝ ∞ radius :=
  ofRealCLM.contDiff.comp ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ) |>.sqrt
    (fun z : ℂ => by dsimp; positivity))

lemma second_smooth (i : Bool) (s : S.D.sections) : ContDiff ℝ ∞ (second S i s) :=
  (scale_smooth.mul radius_smooth).mul (read_smooth (S.E i) s).snd

lemma overlap_derivatives (s : S.D.sections) (z : ℂ) (hz : z ≠ 0) :
    conj (-(z^2)⁻¹) * barD (first S true s) z⁻¹ = barD (first S false s) z ∧
    -(z^2)⁻¹ * holD (second S true s) z⁻¹ = -conj z * holD (second S false s) z := by
  constructor
  · rw [← (reciprocal_derivatives ((first_smooth S true s).differentiable (by simp)) hz).1]
    have e : (fun w => first S true s w⁻¹) =ᶠ[𝓝 z] first S false s := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp [first,src_change S s w hw,diag]
    unfold barD
    rw [e.fderiv_eq]
  · rw [← (reciprocal_derivatives ((second_smooth S true s).differentiable (by simp)) hz).2,
        ← holD_twist ((second_smooth S false s).differentiable (by simp))]
    have e : (fun w => second S true s w⁻¹) =ᶠ[𝓝 z] fun w => -conj w * second S false s w := by
      filter_upwards [eventually_ne_nhds hz] with w hw
      unfold second
      rw [src_change S s w hw]
      apply (conj : ℂ →+* ℂ).injective
      rw [show (diag 1 (tau w * phase w) (src S false s w)).2 =
        tau w * phase w * (src S false s w).2 from rfl, second_factor w _ hw]
      simp
    unfold holD
    rw [e.fderiv_eq]

lemma local_change (s : S.D.sections) (z : ℂ) (hz : z ≠ 0) :
    localOp S true s z⁻¹ = diag (tau z) (phase z) (localOp S false s z) := by
  obtain ⟨a,b⟩ := overlap_derivatives S s z hz
  have hn : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  have hc : conj z ≠ 0 := by simpa
  have hs := sc_ne z
  have hr := rad_ne z
  unfold localOp
  rw [scale_inv hz,rad_inv hz]
  apply Prod.ext
  · simp only [diag, LinearMap.coe_mk, AddHom.coe_mk, tau,phase,map_div₀,conj_ofReal,← a,
      map_neg,map_inv₀,map_pow]
    field_simp
  · have e : holD (second S true s) z⁻¹ = z^2 * conj z * holD (second S false s) z := by
      field_simp at b
      simpa using b
    simp only [diag, LinearMap.coe_mk, AddHom.coe_mk,phase,e]
    rw [sq z,mul_assoc z z (conj z),mul_comm z (conj z),Complex.conj_mul']
    field_simp


lemma smooth_local (i : Bool) (s : S.D.sections) : ContDiff ℝ ∞ (localOp S i s) := by
  have d {f : ℂ → ℂ} (h : ContDiff ℝ ∞ f) (v : ℂ) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have df := d (first_smooth S i s)
  have dg := d (second_smooth S i s)
  have a : ContDiff ℝ ∞ (barD (first S i s)) :=
    (df 1).add (contDiff_const.mul (df I))
  have b : ContDiff ℝ ∞ (holD (second S i s)) :=
    (dg 1).sub (contDiff_const.mul (dg I))
  unfold localOp
  simp only [div_eq_mul_inv]
  exact (a.mul (scale_smooth.inv sc_ne)).prodMk
    (b.mul (((scale_smooth.pow 2).mul radius_smooth).inv
      (fun z => mul_ne_zero (pow_ne_zero 2 (sc_ne z)) (rad_ne z))))

def output (s : S.D.sections) (x : S.M) : S.T.fiber x :=
  let i := S.pick x
  ((S.F i).e x).symm (localOp S i s ((S.c i).toFun x))

lemma output_coord (s : S.D.sections) (i : Bool) (x : S.M) (hi : x ∈ (S.c i).source) :
    (S.F i).e x (output S s x) = localOp S i s ((S.c i).toFun x) := by
  have e : (S.F (S.pick x)).e x (output S s x) =
      localOp S (S.pick x) s ((S.c (S.pick x)).toFun x) :=
    LinearEquiv.apply_symm_apply _ _
  have h := S.mem_pick x
  cases hp : S.pick x <;> rw [hp] at h e <;> cases i
  · exact e
  · have hw : (S.c true).toFun x = ((S.c false).toFun x)⁻¹ := S.reciprocal false _ h hi
    rw [S.changeT x h hi,e,hw,local_change S s _ ((S.overlap false x h).mp hi)]
  · have hw : (S.c true).toFun x = ((S.c false).toFun x)⁻¹ := S.reciprocal false _ hi h
    have hz := (S.overlap false x hi).mp h
    rw [S.changeT x hi h,hw,local_change S s _ hz] at e
    exact (diag_bijective (right_ne_zero_of_mul_eq_one (tau_unit hz))
      (right_ne_zero_of_mul_eq_one (phase_unit hz))).1 e
  · exact e

lemma smooth_write {M : Manifold} {D : Psi.Summand M} {h : D.B.Metric}
    {c : RotationSphere.Chart M} (E : UnitFrame D h c) (f : ℂ → Pair)
    (hf : ContDiff ℝ ∞ f) (a x : M) (hx : x ∈ c.source ∩ D.B.patch a) :
    ContMDiffAt M.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
      (fun y => D.B.coord a y ((E.e y).symm (f (c.toFun y))).val) x := by
  let L (y : M) := (D.B.coord a y).toLinearMap.comp
    ((D.fiber y).subtype.comp (E.e y).symm.toLinearMap)
  let w (y : M) := f (c.toFun y)
  have e : (fun y => D.B.coord a y ((E.e y).symm (f (c.toFun y))).val) =
      fun y => (w y).1 • L y (1,0) + (w y).2 • L y (0,1) := by
    funext y
    change L y (w y) = _
    rw [← map_smul,← map_smul,← map_add]
    simp
  have hw : ContMDiffAt M.model 𝓘(ℝ,Pair) ∞ w x :=
    hf.contMDiff.contMDiffAt.comp _ (c.forward.contMDiffAt (c.open_source.mem_nhds hx.1))
  have hs (v : Pair) {u : M → ℂ} (hu : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ u x) :
      ContMDiffAt M.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞ (fun y => u y • L y v) x :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := Fin D.B.rank → ℂ)).contMDiff.contMDiffAt.comp x hu).clm_apply
      ((E.write a v).contMDiffAt ((c.open_source.inter (D.B.opened a)).mem_nhds hx))
  rw [e]
  have hw' := (contMDiffAt_prod_module_iff _).mp hw
  exact (hs _ hw'.1).add (hs _ hw'.2)

def applyOp (s : S.D.sections) : S.T.sections :=
  S.T.proj ⟨fun x => (output S s x).val, by
    intro a j x hx
    let i := S.pick x
    have hi : x ∈ (S.c i).source := S.mem_pick x
    have h := smooth_write (S.F i) _ (smooth_local S i s) a x ⟨hi,hx.2⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_pi_module_iff.mp h j).congr_of_eventuallyEq
    filter_upwards [(S.c i).open_source.mem_nhds hi] with y hy
    rw [← output_coord S s i y hy,LinearEquiv.symm_apply_apply]⟩

lemma applyOp_coord (i : Bool) (s : S.D.sections) (z : ℂ) :
    dst S i (applyOp S s) z = localOp S i s z := by
  have ht : z ∈ (S.c i).target := by rw [(S.c i).onto]; trivial
  have hx : (S.c i).invFun z ∈ (S.c i).source := (S.c i).map_target ht
  have e : (S.c i).toFun ((S.c i).invFun z) = z := (S.c i).right_inv ht
  have h (x) : S.T.project x ((applyOp S s).val.val x) = output S s x := by
    apply Subtype.ext
    rw [proj_val S.fullT]
    unfold applyOp
    rw [full_section S.fullT]
  unfold dst
  dsimp only
  rw [h, output_coord S s i _ hx,e]


lemma src_add (i : Bool) (s t : S.D.sections) (z : ℂ) :
    src S i (s+t) z = src S i s z + src S i t z := by
  unfold src
  dsimp only
  rw [← map_add,← map_add]
  rfl

lemma src_smul (i : Bool) (s : S.D.sections) (a z : ℂ) :
    src S i (a • s) z = a • src S i s z := by
  unfold src
  dsimp only
  rw [← map_smul,← map_smul]
  rfl

lemma dst_add (i : Bool) (s t : S.T.sections) (z : ℂ) :
    dst S i (s+t) z = dst S i s z + dst S i t z := by
  unfold dst
  dsimp only
  rw [← map_add,← map_add]
  rfl

lemma dst_smul (i : Bool) (s : S.T.sections) (a z : ℂ) :
    dst S i (a • s) z = a • dst S i s z := by
  unfold dst
  dsimp only
  rw [← map_smul,← map_smul]
  rfl

/-- Twice the scalar Dolbeault operator plus the negative adjoint of twice the tautological Dolbeault operator, in the round unit frames. -/
def operator : S.D.Op S.T where
  toFun := applyOp S
  map_add' s t := by
    apply section_ext S.fullT S.cover S.F
    intro i z
    change dst S i (applyOp S (s+t)) z = dst S i (applyOp S s + applyOp S t) z
    rw [dst_add,applyOp_coord,applyOp_coord,applyOp_coord]
    have a : first S i (s+t) = first S i s + first S i t := by
      funext w
      simp [first,src_add]
    have b : second S i (s+t) = second S i s + second S i t := by
      funext w
      simp [second,src_add,mul_add]
    unfold localOp barD holD
    have df (u) := (first_smooth S i u).differentiable (by simp) z
    have dg (u) := (second_smooth S i u).differentiable (by simp) z
    rw [a,b,fderiv_add (df s) (df t),fderiv_add (dg s) (dg t)]
    apply Prod.ext <;> simp only [add_apply,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a s := by
    apply section_ext S.fullT S.cover S.F
    intro i z
    change dst S i (applyOp S (a • s)) z = dst S i (a • applyOp S s) z
    rw [dst_smul,applyOp_coord,applyOp_coord]
    have e : first S i (a • s) = a • first S i s := by
      funext w
      simp [first,src_smul]
    have b : second S i (a • s) = a • second S i s := by
      funext w
      simp [second,src_smul,mul_left_comm]
    unfold localOp barD holD
    have df := (first_smooth S i s).differentiable (by simp) z
    have dg := (second_smooth S i s).differentiable (by simp) z
    rw [e,b,fderiv_const_smul df,fderiv_const_smul dg]
    apply Prod.ext <;> simp only [smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem formula : Formula S (operator S) := applyOp_coord S

theorem realizes_of_weak (ν : Sobolev.DensityMeasure S.density)
    (hp : Principal 1 (operator S) (leading S))
    (weak : ∀ v, C01_04.Null ν S.hT (extendOp (operator S)) v → DualEquations S (S.T.proj v)) :
    Realizes S (operator S) :=
  ⟨formula S,hp,elliptic S,intertwines S (formula S),smooth_kernel S (formula S),
    surjective_of_dual S ν hp weak⟩


open scoped InnerProductSpace
lemma complex_components (z : ℂ) :
    (⟪z, (1 : ℂ)⟫_ℝ : ℂ) + I * (⟪z, I⟫_ℝ : ℂ) = z := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply]
  rw [mul_comm I, re_add_im]

lemma chart_length (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (ξ : Cotangent S.M x) :
    Real.sqrt (ξ (Geometry.sharp S.metric x ξ)) =
      ‖(S.c i).coeff x ξ‖ / scale ((S.c i).toFun x) := by
  let v := Geometry.sharp S.metric x ξ
  let d := (S.c i).d x
  let l := scale ((S.c i).toFun x)
  have hl : 0 < l := by unfold l scale; positivity
  have hv : S.metric.g x v = ξ := OrderChange.dual S.metric (Geometry.basis x) ξ
  have pair (w : ℂ) : ξ (d.inverse w) = l^2 * ⟪d v, w⟫_ℝ := by
    rw [← hv,S.round i x hx]
    have e : d (d.inverse w) = w := ((coord_iso S i x hx).inverse_apply_eq.mp rfl).symm
    change l^2 * ⟪d v,d (d.inverse w)⟫_ℝ = _
    rw [e]
  have he : (S.c i).coeff x ξ = (l : ℂ)^2 * d v := by
    change (ξ (d.inverse 1) : ℂ) + I * (ξ (d.inverse I) : ℂ) = _
    rw [pair,pair,ofReal_mul,ofReal_mul,ofReal_pow]
    conv_rhs => rw [← complex_components (d v)]
    ring
  have eq : ξ v = l^2 * ‖d v‖^2 := by
    rw [← hv,S.round i x hx,real_inner_self_eq_norm_sq]
  change Real.sqrt (ξ v) = _ / l
  rw [eq,← mul_pow, Real.sqrt_sq (by positivity),he,norm_mul,norm_pow,norm_real,
    Real.norm_of_nonneg hl.le]
  field_simp

lemma leading_coord (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (ξ : Cotangent S.M x) (hn : ξ ≠ 0) (u : S.D.fiber x) :
    let η := (S.c i).coeff x ξ
    let l : ℂ := scale ((S.c i).toFun x)
    (S.F i).e x (leading S x ξ u) =
      diag (I * η / l) (I * conj η / l) ((S.E i).e x u) := by
  have hη : (‖(S.c i).coeff x ξ‖ : ℂ) ≠ 0 := by simp [coeff_ne S i x hx ξ hn]
  unfold leading
  rw [chart_length S i x hx,compatible S i x hx,LinearMap.smul_apply,map_smul]
  simp only [RotationSphere.Model.localSymbol, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,diag,LinearMap.coe_mk,AddHom.coe_mk,phase,map_div₀,conj_ofReal,
    ofReal_div]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp


namespace Presentation
open SymbolRules
open scoped _root_.Manifold
variable {M : Manifold} {D : SmoothBundle M ℂ} {a : M} {U : Set M}
  {c : RotationSphere.Chart M}

lemma chart_diff (hm : Closed M) (ho : IsOpen U) (ha : U ⊆ chartDomain a ∩ D.patch a)
    (hc : U ⊆ c.source) (f : D.sections → ℂ → ℂ)
    (hf : Expr D a U 0 (fun s y => f s (c.toFun y))) (v : ℂ) :
    Expr D a U 1 (fun s y => fderiv ℝ (f s) (c.toFun y) v) := by
  let A := extChartAt M.model a
  let t := A ∘ c.invFun
  let r := fun y => fderiv ℝ t (c.toFun y) v
  have hct (x : M) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ t (c.toFun x) := by
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp _ ?_ (c.backward _)
    rw [show c.invFun (c.toFun x) = x from c.left_inv (hc hx)]
    exact chartSmooth (ha hx).1
  have hr (j : Fin M.dim) (x : M) (hx : x ∈ U) :
      ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => (r y j : ℂ)) x := by
    have hd := (hct x hx).fderiv_right (m := ∞) (by simp)
    have ht := hd.contMDiffAt.comp x (c.forward.contMDiffAt (c.open_source.mem_nhds (hc hx)))
    exact contMDiffAt_const.clm_apply (g := fun _ => ofRealCLM)
      (contMDiffAt_const.clm_apply (g := fun _ => (ContinuousLinearMap.proj j :
        IndexGeometry.GEO12.Model M →L[ℝ] ℝ)) (ht.clm_apply contMDiffAt_const))
  refine (Expr.sum Finset.univ fun j _ =>
    (hf.diff hm ho ha (fun _ h => (ha h).1) j).mul (hr j)).congr ?_
  intro s y hy
  let g := (f s ∘ c.toFun) ∘ A.symm
  have ht : t (c.toFun y) = A y := congrArg A (c.left_inv (hc hy))
  have hd : DifferentiableAt ℝ g (t (c.toFun y)) := by
    rw [ht]
    exact (inChart hm (ha hy).1 (hf.smoothAt hm ho ha s hy)).differentiableAt (by simp)
  have he : f s =ᶠ[𝓝 (c.toFun y)] g ∘ t := by
    have h := (c.backward (c.toFun y)).continuousAt
    unfold ContinuousAt at h
    rw [show c.invFun (c.toFun y) = y from c.left_inv (hc hy)] at h
    filter_upwards [h.eventually (extChartAt_source_mem_nhds' (ha hy).1)] with z hz
    have h₁ : A.symm (A (c.invFun z)) = c.invFun z := A.left_inv hz
    have h₂ : c.toFun (c.invFun z) = z := c.right_inv (by rw [c.onto]; trivial)
    simp only [g,t,Function.comp_apply,h₁,h₂]
  dsimp only
  rw [he.fderiv_eq,fderiv_comp _ hd ((hct y hy).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,ht]
  have eq : r y = ∑ j, r y j • (Pi.single j 1 : IndexGeometry.GEO12.Model M) := by
    ext l
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = fderiv ℝ g (A y) (r y)
  conv_rhs => rw [eq,map_sum]
  simp only [map_smul,real_smul]
  rfl

def patch (a : S.M) (i : Bool) :=
  operatorPatch S.D.B S.T.B a ∩ (S.c i).source

lemma patch_open (a : S.M) (i : Bool) : IsOpen (patch S a i) :=
  (((isOpen_extChartAt_source a).inter (S.D.B.opened a)).inter (S.T.B.opened a)).inter
    (S.c i).open_source

lemma src_expr (a : S.M) (i : Bool) (l : Pair →L[ℂ] ℂ) :
    Expr S.D.B a (patch S a i) 0
      (fun s y => l (src S i (S.D.proj s) ((S.c i).toFun y))) := by
  let e := Pi.basisFun ℂ (Fin S.D.B.rank)
  let L := fun y => l.toLinearMap.comp (((S.E i).e y).toLinearMap.comp
    ((S.D.project y).comp (S.D.B.coord a y).symm.toLinearMap))
  have hs (j) (x : S.M) (hx : x ∈ patch S a i) :
      ContMDiffAt S.M.model 𝓘(ℝ,ℂ) ∞ (fun y => L y (e j)) x :=
    (l.restrictScalars ℝ).contMDiff.contMDiffAt.comp x
      (((S.E i).read a (e j)).contMDiffAt
        (((S.c i).open_source.inter (S.D.B.opened a)).mem_nhds ⟨hx.2,hx.1.1.2⟩))
  refine (Expr.sum Finset.univ fun j _ =>
    (Expr.coordinates (E := S.D.B) (a := a) (U := patch S a i)
      (fun _ h => h.1.1.1) j).mul (hs j)).congr ?_
  intro s y hy
  have ey : (S.c i).invFun ((S.c i).toFun y) = y := (S.c i).left_inv hy.2
  unfold src
  dsimp only
  rw [ey,full_section S.fullD]
  have eq := congrArg (L y) (e.sum_repr (S.D.B.coord a y (s.val y)))
  simpa [L,e,mul_comm] using eq


lemma local_expr (a : S.M) (i : Bool) (j : Fin S.T.B.rank) :
    Expr S.D.B a (patch S a i) 1 (fun s y =>
      S.T.B.coord a y ((extendOp (operator S) s).val y) j) := by
  let U := patch S a i
  let c := S.c i
  have hc : U ⊆ c.source := fun _ hx => hx.2
  have ha : U ⊆ chartDomain a ∩ S.D.B.patch a := fun _ hx => hx.1.1
  have sm (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (x : S.M) (hx : x ∈ U) :
      ContMDiffAt S.M.model 𝓘(ℝ,ℂ) ∞ (fun y => f (c.toFun y)) x :=
    hf.contMDiff.contMDiffAt.comp _ (c.forward.contMDiffAt (c.open_source.mem_nhds (hc hx)))
  have e₁ : Expr S.D.B a U 0 (fun s y => first S i (S.D.proj s) (c.toFun y)) :=
    src_expr S a i (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have e₂ : Expr S.D.B a U 0 (fun s y => second S i (S.D.proj s) (c.toFun y)) :=
    (src_expr S a i (ContinuousLinearMap.snd ℂ ℂ ℂ)).mul
      (sm _ (scale_smooth.mul radius_smooth))
  have d₁ := chart_diff S.closed (patch_open S a i) ha hc (fun s => first S i (S.D.proj s)) e₁
  have d₂ := chart_diff S.closed (patch_open S a i) ha hc (fun s => second S i (S.D.proj s)) e₂
  have e₃ : Expr S.D.B a U 1 (fun s y => (localOp S i (S.D.proj s) (c.toFun y)).1) := by
    refine (((d₁ 1).add ((d₁ I).mul (fun _ _ => contMDiffAt_const (c := I)))).mul
      (sm _ (scale_smooth.inv sc_ne))).congr ?_
    intro s y _
    simp [localOp,barD,div_eq_mul_inv,mul_comm]
  have e₄ : Expr S.D.B a U 1 (fun s y => (localOp S i (S.D.proj s) (c.toFun y)).2) := by
    refine (((d₂ 1).add ((d₂ I).mul (fun _ _ => contMDiffAt_const (c := -I)))).mul
      (sm _ (((scale_smooth.pow 2).mul radius_smooth).inv
        (fun z => mul_ne_zero (pow_ne_zero 2 (sc_ne z)) (rad_ne z))))).congr ?_
    intro s y _
    simp [localOp,holD,div_eq_mul_inv,sub_eq_add_neg,mul_comm]
  let L (y : S.M) := (S.T.B.coord a y).toLinearMap.comp
    ((S.T.fiber y).subtype.comp ((S.F i).e y).symm.toLinearMap)
  have hl (v : Pair) (x : S.M) (hx : x ∈ U) :
      ContMDiffAt S.M.model 𝓘(ℝ,ℂ) ∞ (fun y => L y v j) x :=
    contMDiffAt_pi_module_iff.mp (((S.F i).write a v).contMDiffAt
      ((c.open_source.inter (S.T.B.opened a)).mem_nhds ⟨hc hx,hx.1.2⟩)) j
  refine ((e₃.mul (hl (1,0))).add (e₄.mul (hl (0,1)))).congr ?_
  intro s y hy
  let t := S.D.proj s
  let w := localOp S i t (c.toFun y)
  have he : w.1 • ((1,0) : Pair) + w.2 • ((0,1) : Pair) = w := by simp
  have he' : L y w = S.T.B.coord a y ((extendOp (operator S) s).val y) := by
    have h : w = (S.F i).e y (output S t y) := (output_coord S t i y (hc hy)).symm
    rw [h]
    change S.T.B.coord a y (((S.F i).e y).symm _).val =
      S.T.B.coord a y ((applyOp S t).val.val y)
    rw [LinearEquiv.symm_apply_apply]
    unfold applyOp
    rw [full_section S.fullT]
  have eq := congrFun ((congrArg (L y) he).trans he') j
  simpa only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm,w,t] using eq

theorem differential :
    ∃ R : DifferentialOperator S.D.B S.T.B 1, R.act = extendOp (operator S) :=
  operatorOfExpressions S.closed _ (fun b => (S.c (S.pick b)).source)
    (fun b => (S.c (S.pick b)).open_source) S.mem_pick (fun a b => local_expr S a (S.pick b))


lemma chart_back (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source) :
    mfderiv 𝓘(ℝ,ℂ) S.M.model (S.c i).invFun ((S.c i).toFun x) = ((S.c i).d x).inverse := by
  let c := S.c i
  have e : c.toFun ∘ c.invFun = id := by
    funext z
    exact c.right_inv (by rw [c.onto]; trivial)
  have ex : c.invFun (c.toFun x) = x := c.left_inv hx
  have hd : MDifferentiableAt S.M.model 𝓘(ℝ,ℂ) c.toFun (c.invFun (c.toFun x)) := by
    rw [ex]
    exact (c.forward.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (c.toFun x) hd ((c.backward _).mdifferentiableAt (by simp))
  rw [e,mfderiv_id,ex] at h
  ext v : 1
  exact ((coord_iso S i x hx).inverse_apply_eq.mpr (DFunLike.congr_fun h v)).symm

lemma phase_chart (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (ξ : Cotangent S.M x) (v : ℂ) :
    fderiv ℝ (SymbolRules.phase ℂ x ξ ∘ (S.c i).invFun) ((S.c i).toFun x) v =
      (ξ (((S.c i).d x).inverse v) : ℂ) := by
  let c := S.c i
  let A := extChartAt S.M.model x
  let z := c.toFun x
  have ex : c.invFun z = x := c.left_inv hx
  have hd : ContMDiffAt S.M.model 𝓘(ℝ,IndexGeometry.GEO12.Model S.M) ∞ A (c.invFun z) := by
    rw [ex]
    exact contMDiffAt_extChartAt
  have h := mfderiv_comp z (hd.mdifferentiableAt (by simp))
    ((c.backward z).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,ex,show mfderiv S.M.model 𝓘(ℝ,IndexGeometry.GEO12.Model S.M) A x =
    ContinuousLinearMap.id ℝ _ from mfderiv_extChartAt_self ..] at h
  have eq : fderiv ℝ (A ∘ c.invFun) z v = ((S.c i).d x).inverse v := by
    rw [← chart_back S i x hx]
    exact DFunLike.congr_fun h v
  have ht : ContDiffAt ℝ ∞ (A ∘ c.invFun) z :=
    (hd.comp z (c.backward z)).contDiffAt
  let L : IndexGeometry.GEO12.Model S.M →L[ℝ] ℂ :=
    ofRealCLM.comp (LinearMap.toContinuousLinearMap (show IndexGeometry.GEO12.Model S.M →ₗ[ℝ] ℝ from ξ))
  have d := L.hasFDerivAt.comp z ((ht.differentiableAt (by simp)).hasFDerivAt.sub_const (A x))
  change fderiv ℝ (L ∘ (fun y => (A ∘ c.invFun) y - A x)) z v = _
  rw [d.fderiv,ContinuousLinearMap.comp_apply,eq]
  rfl


def Test (x : S.M) (ξ : Cotangent S.M x) (v : S.D.B.fiber x) (s : S.D.B.sections) :=
  ∀ᶠ y in 𝓝 x, s.val y = SymbolRules.phase ℂ x ξ y •
    (S.D.B.coord x y).symm (S.D.B.coord x x v)

lemma test_symbol (R : DifferentialOperator S.D.B S.T.B 1) (x : S.M)
    (ξ : Cotangent S.M x) (v : S.D.B.fiber x) (s : S.D.B.sections) (hs : Test S x ξ v s) :
    R.symbol x ξ v = I • (R.act s).val x := by
  let A := extChartAt S.M.model x
  have hx : x ∈ chartDomain x := mem_extChartAt_source x
  have germ : TestGerm S.D.B x x ξ 1 s v := by
    refine ⟨SymbolRules.phase ℂ x ξ ∘ A.symm,fun j _ => S.D.B.coord x x v j,
      inChart S.closed hx (phaseSmooth ℂ x ξ).self_of_nhds,fun _ => contDiffAt_const,?_,?_,
      phaseDerivative ℂ S.closed hx ξ,fun _ => rfl⟩
    · rw [Function.comp_apply, A.left_inv hx]
      simp [SymbolRules.phase]
      exact map_zero ξ
    · intro j
      filter_upwards [(symmTendsto S.closed hx).eventually hs] with y hy
      simp only [A,hy,map_smul,LinearEquiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul,
        Function.comp_apply,pow_one]
  have he := testColumn R x x (patch_self _ _ _) ξ s v germ
  have col (B : SmoothBundle S.M ℂ) (u : B.fiber x) : column B x x u = B.coord x x u := by
    ext j : 1
    simp [column,complexify]
  rw [col,col,centered,pow_one,Nat.factorial_one,Nat.cast_one,one_smul] at he
  apply (S.T.B.coord x x).injective
  rw [map_smul,← he.symm]
  simp [DifferentialOperator.symbol]

lemma zero_product {f g u : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hz : f z = 0)
    (hu : u =ᶠ[𝓝 z] fun w => f w * g w) (v : ℂ) :
    fderiv ℝ u z v = fderiv ℝ f z v * g z := by
  rw [hu.fderiv_eq]
  change fderiv ℝ (f*g) z v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [hz,mul_comm]

lemma test_derivatives (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (ξ : Cotangent S.M x) (v : S.D.B.fiber x) (s : S.D.B.sections) (hs : Test S x ξ v s)
    (u : ℂ) :
    let z := (S.c i).toFun x
    let w := (S.E i).e x (S.D.project x v)
    let p : ℂ := ξ (((S.c i).d x).inverse u)
    fderiv ℝ (first S i (S.D.proj s)) z u = p * w.1 ∧
    fderiv ℝ (second S i (S.D.proj s)) z u = p * ((scale z : ℂ) * radius z * w.2) := by
  let c := S.c i
  let z := c.toFun x
  let f := SymbolRules.phase ℂ x ξ ∘ c.invFun
  let b := fun y => (S.E i).e y (S.D.project y ((S.D.B.coord x y).symm (S.D.B.coord x x v)))
  let g := b ∘ c.invFun
  have ex : c.invFun z = x := c.left_inv hx
  have h₀ : f z = 0 := by
    unfold f
    rw [Function.comp_apply, ex]
    simp [SymbolRules.phase]
    exact map_zero ξ
  have hf : DifferentiableAt ℝ f z := by
    have h : ContDiffAt ℝ ∞ f z := by
      apply ContMDiffAt.contDiffAt
      refine ContMDiffAt.comp _ ?_ (c.backward z)
      rw [ex]
      exact (phaseSmooth ℂ x ξ).self_of_nhds
    exact h.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g z := by
    have h : ContDiffAt ℝ ∞ g z := by
      apply ContMDiffAt.contDiffAt
      refine ContMDiffAt.comp _ ?_ (c.backward z)
      rw [ex]
      exact ((S.E i).read x _).contMDiffAt
        ((c.open_source.inter (S.D.B.opened x)).mem_nhds ⟨hx,S.D.B.covers x⟩)
    exact h.differentiableAt (by simp)
  have e : src S i (S.D.proj s) =ᶠ[𝓝 z] fun w => f w • g w := by
    have ht := (c.backward z).continuousAt
    unfold ContinuousAt at ht
    rw [ex] at ht
    filter_upwards [ht.eventually hs] with w hw
    change _ = SymbolRules.phase ℂ x ξ (c.invFun w) • b (c.invFun w)
    unfold src
    rw [full_section S.fullD]
    dsimp only
    rw [show s.val ((S.c i).invFun w) = _ from hw,map_smul,map_smul]
  have e₁ : first S i (S.D.proj s) =ᶠ[𝓝 z] fun w => f w * (g w).1 := by
    filter_upwards [e] with w hw
    simp [first,hw]
  have e₂ : second S i (S.D.proj s) =ᶠ[𝓝 z] fun w =>
      f w * ((scale w : ℂ) * radius w * (g w).2) := by
    filter_upwards [e] with w hw
    simp [second,hw,mul_left_comm]
  have a := zero_product hf hg.fst h₀ e₁ u
  have d := zero_product hf ((weight_diff z).mul hg.snd) h₀ e₂ u
  have gv : g z = (S.E i).e x (S.D.project x v) := by
    unfold g
    rw [Function.comp_apply,ex]
    simp [b]
  have fv : fderiv ℝ f z u = (ξ (((S.c i).d x).inverse u) : ℂ) := phase_chart S i x hx ξ u
  simp only [Pi.mul_apply] at d
  rw [gv,fv] at a d
  exact ⟨a,d⟩


lemma symbol_eq (R : DifferentialOperator S.D.B S.T.B 1) (he : R.act = extendOp (operator S))
    (x : S.M) (ξ : Cotangent S.M x) (hn : ξ ≠ 0) :
    R.symbol x ξ = extendSym (leading S) x ξ := by
  apply LinearMap.ext
  intro v
  obtain ⟨s,hs⟩ := extendScalarColumn S.D.B x v (SymbolRules.phase ℂ x ξ) (phaseSmooth ℂ x ξ)
  rw [test_symbol S R x ξ v s hs,he]
  let i := S.pick x
  have hx : x ∈ (S.c i).source := S.mem_pick x
  let z := (S.c i).toFun x
  have ex : (S.c i).invFun z = x := (S.c i).left_inv hx
  let t := S.D.proj s
  have e : (S.F i).e x (S.T.project x ((extendOp (operator S) s).val x)) =
      localOp S i t z := by
    have h := applyOp_coord S i t z
    unfold dst at h
    rw [ex] at h
    exact h
  apply (full_bij S.fullT x).1.1
  apply ((S.F i).e x).injective
  have pr (u : S.T.fiber x) : S.T.project x u.val = u := Subtype.ext (proj_val S.fullT _ _)
  change (S.F i).e x (S.T.project x (I • (extendOp (operator S) s).val x)) =
    (S.F i).e x (S.T.project x ((leading S x ξ) (S.D.project x v)).val)
  rw [map_smul,map_smul,e,pr,leading_coord S i x hx ξ hn]
  have h₁ := test_derivatives S i x hx ξ v s hs 1
  have h₂ := test_derivatives S i x hx ξ v s hs I
  have hl := sc_ne z
  have hr := rad_ne z
  change (scale ((S.c i).toFun x) : ℂ) ≠ 0 at hl
  change radius ((S.c i).toFun x) ≠ 0 at hr
  apply Prod.ext <;>
    simp only [localOp,barD,holD,t,z,h₁.1,h₂.1,h₁.2,h₂.2,RotationSphere.Chart.coeff,
      diag,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      map_add,map_mul,conj_ofReal,conj_I] <;> field_simp
  ring

end Presentation

/-- Compute the principal action using a test section vanishing to first order. Only the values of the frame changes enter this calculation. -/
theorem principal : Principal 1 (operator S) (leading S) := by
  obtain ⟨R,he⟩ := Presentation.differential S
  have hp : Psi.PrincipalSymbol 1 R.act R.symbol := by
    simpa using LocalCalculus.differential S.closed R
  obtain ⟨C,K,a,hk,hc,hl,hr⟩ := hp
  unfold Principal
  rw [← he]
  refine ⟨C,K,a,hk,hc,hl,?_⟩
  intro i x hx ξ hn v
  rw [← Presentation.symbol_eq S R he x ξ hn]
  exact hr i x hx ξ hn v


namespace Volume
open SymbolRules MeasureTheory Set
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

def basisC : OrthonormalBasis (Fin S.M.dim) ℝ ℂ :=
  orthonormalBasisOneI.reindex (finCongr S.dim.symm)

def L : ℂ ≃L[ℝ] IndexGeometry.GEO12.Model S.M :=
  (basisC S).toBasis.equivFun.toContinuousLinearEquiv

/-- Transport coordinate Lebesgue measure to the complex plane using the orthonormal basis. -/
def μ : Measure ℂ := Measure.map (L S).symm volume

instance : (μ S).IsAddHaarMeasure := (L S).symm.isAddHaarMeasure_map volume

lemma round_density (i : Bool) (x : S.M) (hx : x ∈ (S.c i).source)
    (b : Frame S.M x) (hb : ∀ j, (S.c i).d x (b j) = basisC S j) :
    S.density.value x b = scale ((S.c i).toFun x)^2 := by
  let l := scale ((S.c i).toFun x)
  have e : Geometry.gram S.metric x b = (l^2) • (1 : Matrix (Fin S.M.dim) (Fin S.M.dim) ℝ) := by
    ext j k
    simp only [Geometry.gram,Matrix.of_apply,S.round i x hx,hb,
      orthonormal_iff_ite.mp (basisC S).orthonormal,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,l]
  rw [S.volume,Geometry.volumeDensity,e,Matrix.det_smul,Matrix.det_one,mul_one,
    Fintype.card_fin,S.dim,Real.sqrt_sq (sq_nonneg l)]

lemma coord_deriv (i : Bool) (a x : S.M) (ha : x ∈ chartDomain a)
    (hx : x ∈ (S.c i).source) (j : Fin S.M.dim) :
    fderiv ℝ ((S.c i).toFun ∘ (extChartAt S.M.model a).symm)
      (extChartAt S.M.model a x) (Pi.single j 1) =
        (S.c i).d x (chartBasis a x j) := by
  let c := S.c i
  let A := extChartAt S.M.model a
  let B := extChartAt S.M.model x
  have ex : A.symm (A x) = x := A.left_inv ha
  have hc := (c.forward.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt S.M.model 𝓘(ℝ,IndexGeometry.GEO12.Model S.M) B x :=
    (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have hd := (inverseSmooth S.closed ha).mdifferentiableAt (by simp)
  have e := mfderiv_comp (A x) (show MDifferentiableAt S.M.model 𝓘(ℝ,ℂ) c.toFun
    (A.symm (A x)) from by rw [ex]; exact hc) hd
  have f := mfderiv_comp (A x) (show MDifferentiableAt S.M.model 𝓘(ℝ,IndexGeometry.GEO12.Model S.M)
    B (A.symm (A x)) from by rw [ex]; exact hb) hd
  rw [mfderiv_eq_fderiv,ex] at e f
  rw [show mfderiv S.M.model 𝓘(ℝ,IndexGeometry.GEO12.Model S.M) B x =
    ContinuousLinearMap.id ℝ _ from mfderiv_extChartAt_self ..] at f
  rw [basisDerivative S.closed ha]
  exact (DFunLike.congr_fun e (Pi.single j 1)).trans
    (congrArg ((S.c i).d x) (DFunLike.congr_fun f (Pi.single j 1)).symm)

lemma jacobian (i : Bool) (a x : S.M) (ha : x ∈ chartDomain a)
    (hx : x ∈ (S.c i).source) :
    densityAt S.density a x =
      |(fderiv ℝ (L S ∘ ((S.c i).toFun ∘ (extChartAt S.M.model a).symm))
        (extChartAt S.M.model a x)).det| * scale ((S.c i).toFun x)^2 := by
  obtain ⟨e,he⟩ := coord_iso S i x hx
  let b := (basisC S).toBasis.map e.symm.toLinearEquiv
  have hb (j) : (S.c i).d x (b j) = basisC S j := by
    rw [← he]
    exact e.apply_symm_apply _
  let A := extChartAt S.M.model a
  let D := fderiv ℝ (L S ∘ ((S.c i).toFun ∘ A.symm)) (A x)
  have hd (j : Fin S.M.dim) : D (Pi.single j 1) = b.equivFun (chartBasis a x j) := by
    have hc := inChart S.closed ha ((S.c i).forward.contMDiffAt
      ((S.c i).open_source.mem_nhds hx))
    unfold D A
    rw [fderiv_comp _ (L S).differentiableAt (hc.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,(L S).hasFDerivAt.fderiv,coord_deriv S i a x ha hx]
    rw [← he]
    ext k
    simp [b,L]
  have mat : b.toMatrix (chartBasis a x) = LinearMap.toMatrix' D.toLinearMap := by
    ext j k
    rw [Module.Basis.toMatrix_apply,← Module.Basis.equivFun_apply,← hd,
      LinearMap.toMatrix'_apply]
    rfl
  unfold densityAt
  rw [S.density.change x b (chartBasis a x),mat,LinearMap.det_toMatrix',round_density S i x hx b hb]


lemma substitution (i : Bool) (a : S.M) (K : Set S.M) (hk : IsCompact K)
    (ha : K ⊆ chartDomain a) (hc : K ⊆ (S.c i).source)
    (F : S.M → ℂ) (hf : ∀ y ∉ K, F y = 0) :
    chartIntegral S.density a F =
      ∫ z, (scale z : ℂ)^2 * F ((S.c i).invFun z) ∂μ S := by
  let c := S.c i
  let A := extChartAt S.M.model a
  let T := L S ∘ (c.toFun ∘ A.symm)
  let G := fun z => (scale z : ℂ)^2 * F (c.invFun z)
  have he (y : S.M) (hy : y ∈ K) : T (A y) = L S (c.toFun y) := by
    simp only [T,Function.comp_apply,A.left_inv (ha hy)]
  have ho := (hk.image_of_continuousOn ((continuousOn_extChartAt a).mono ha)).measurableSet
  have hi : InjOn T (A '' K) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
    rw [he _ hy,he _ hz] at h
    exact congrArg A (c.injOn (hc hy) (hc hz) ((L S).injective h))
  have hd : ∀ z ∈ A '' K, HasFDerivWithinAt T (fderiv ℝ T z) (A '' K) z := by
    rintro _ ⟨y,hy,rfl⟩
    have h := inChart S.closed (ha hy)
      (c.forward.contMDiffAt (c.open_source.mem_nhds (hc hy)))
    exact ((L S).differentiableAt.comp _ (h.differentiableAt (by simp))).hasFDerivAt.hasFDerivWithinAt
  have eq : (∫ z, G z ∂μ S) = ∫ y in T '' (A '' K), G ((L S).symm y) := by
    unfold μ
    have emb : Topology.IsClosedEmbedding (L S).symm := (L S).symm.toHomeomorph.isClosedEmbedding
    rw [emb.integral_map]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : c.invFun ((L S).symm y) ∉ K := by
      intro h
      apply hy
      refine ⟨_,⟨_,h,rfl⟩,?_⟩
      rw [he _ h,show c.toFun (c.invFun ((L S).symm y)) = (L S).symm y from
        c.right_inv (by rw [c.onto]; trivial),ContinuousLinearEquiv.apply_symm_apply]
    simp only [G,hf _ hn,mul_zero]
  let p := fun x => (densityAt S.density a x : ℂ) * F x
  have hz (y) (hy : y ∉ K) : p y = 0 := by simp [p,hf y hy]
  change _ = ∫ z, G z ∂μ S
  rw [eq,integral_image_eq_integral_abs_det_fderiv_smul volume ho hd hi,
    chartIntegral_eq_raw S.closed]
  change raw a p = _
  rw [raw_restrict a _ hz]
  apply setIntegral_congr_fun ho
  rintro _ ⟨y,hy,rfl⟩
  rw [liftAt _ (ha hy)]
  dsimp only
  rw [he _ hy,ContinuousLinearEquiv.symm_apply_apply]
  have ey : c.invFun (c.toFun y) = y := c.left_inv (hc hy)
  simp only [p,G,ey,jacobian S i a y (ha hy) (hc hy),ofReal_mul,ofReal_pow,real_smul,mul_assoc]
  rfl


lemma local_zero (s : S.D.B.sections) (x : S.M) (h : ∀ᶠ y in 𝓝 x, s.val y = 0) :
    (extendOp (operator S) s).val x = 0 := by
  let i := S.pick x
  let c := S.c i
  let z := c.toFun x
  have hx : x ∈ c.source := S.mem_pick x
  have ex : c.invFun z = x := c.left_inv hx
  have ht := (c.backward z).continuousAt
  unfold ContinuousAt at ht
  rw [ex] at ht
  have e : src S i (S.D.proj s) =ᶠ[𝓝 z] fun _ => (0 : Pair) := by
    filter_upwards [ht.eventually h] with w hw
    unfold src
    rw [full_section S.fullD]
    dsimp only
    rw [show s.val ((S.c i).invFun w) = 0 from hw,map_zero,map_zero]
  have a : first S i (S.D.proj s) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [e] with w hw
    simp [first,hw]
  have b : second S i (S.D.proj s) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [e] with w hw
    simp [second,hw]
  have eq := applyOp_coord S i (S.D.proj s) z
  unfold dst localOp barD holD at eq
  rw [ex,a.fderiv_eq,b.fderiv_eq] at eq
  apply (full_bij S.fullT x).1.1
  apply ((S.F i).e x).injective
  rw [map_zero,map_zero]
  change (S.F i).e x (S.T.project x ((applyOp S (S.D.proj s)).val.val x)) = _
  rw [eq]
  simp

lemma test_section (i : Bool) (K : Set ℂ) (hk : IsCompact K) (f : ℂ → Pair)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ z ∉ K, f z = 0) :
    ∃ s : S.D.B.sections, src S i (S.D.proj s) = f ∧
      ∀ x ∉ (S.c i).invFun '' K, s.val x = 0 := by
  classical
  let c := S.c i
  let u := fun x => if x ∈ c.source then (((S.E i).e x).symm (f (c.toFun x))).val else 0
  have hu (x) (hx : x ∉ c.invFun '' K) : u x = 0 := by
    unfold u
    split
    · next h =>
        have hn : c.toFun x ∉ K := fun h' => hx ⟨_,h',c.left_inv h⟩
        rw [hz _ hn,map_zero]
        rfl
    · rfl
  have hs : S.D.B.SectionOn univ u := by
    intro a j x hx
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x ∈ c.source
    · apply (contMDiffAt_pi_module_iff.mp
        (smooth_write (S.E i) f hf a x ⟨h,hx.2⟩) j).congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds h] with y hy
      simp only [u,ite_eq_left hy]
      rfl
    · have hn : x ∉ c.invFun '' K := by
        rintro ⟨w,_,rfl⟩
        exact h (c.map_target (by rw [c.onto]; trivial))
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(hk.image c.backward.continuous).isClosed.isOpen_compl.mem_nhds hn] with y hy
      simp only [hu y hy,map_zero,Pi.zero_apply]
  refine ⟨⟨u,hs⟩,?_,hu⟩
  funext z
  have ht : z ∈ c.target := by rw [c.onto]; trivial
  have h : c.invFun z ∈ c.source := c.map_target ht
  have e : c.toFun (c.invFun z) = z := c.right_inv ht
  unfold src
  rw [full_section S.fullD]
  change (S.E i).e (c.invFun z) (S.D.project _ (u (c.invFun z))) = _
  unfold u
  rw [ite_eq_left h,e]
  have pr (x) (v : S.D.fiber x) : S.D.project x v.val = v := Subtype.ext (proj_val S.fullD _ _)
  rw [pr, LinearEquiv.apply_symm_apply]


/-- Test against arbitrary compactly supported pairs after absorbing the weight into the second input. The two surviving terms are integrated against flat measure. -/
lemma weak_chart (ν : Sobolev.DensityMeasure S.density) (v : S.T.B.sections)
    (hv : C01_04.Null ν S.hT (extendOp (operator S)) v)
    (i : Bool) (a : S.M) (K : Set ℂ) (hk : IsCompact K)
    (ha : K ⊆ (S.c i).invFun ⁻¹' chartDomain a)
    (p q : ℂ → ℂ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hz : ∀ z ∉ K, p z = 0 ∧ q z = 0) :
    let w := dst S i (S.T.proj v)
    (∫ z, barD p z * conj ((scale z : ℂ) * (w z).1) +
      holD q z * conj ((w z).2 / radius z) ∂μ S) = 0 := by
  let c := S.c i
  let f := fun z => (p z, q z * ((scale z : ℂ) * radius z)⁻¹)
  have hf : ContDiff ℝ ∞ f :=
    hp.prodMk (hq.mul ((scale_smooth.mul radius_smooth).inv fun z => mul_ne_zero (sc_ne z) (rad_ne z)))
  obtain ⟨s,hs,hz'⟩ := test_section S i K hk f hf (by
    intro z h
    simp [f,(hz z h).1,(hz z h).2])
  have h₁ : first S i (S.D.proj s) = p := by unfold first; rw [hs]
  have h₂ : second S i (S.D.proj s) = q := by
    funext z
    unfold second
    rw [hs]
    change _ * (q z * _) = _
    have hs' := sc_ne z
    have hr := rad_ne z
    field_simp
  let t := extendOp (operator S) s
  let F := fun x => S.hT.h x (t.val x) (v.val x)
  have hc := hk.image c.backward.continuous
  have hsub : c.invFun '' K ⊆ chartDomain a := image_subset_iff.mpr ha
  have hsrc : c.invFun '' K ⊆ c.source := by
    rintro _ ⟨z,_,rfl⟩
    exact c.map_target (by rw [c.onto]; trivial)
  have hF (x) (hx : x ∉ c.invFun '' K) : F x = 0 := by
    have ht : t.val x = 0 := local_zero S s x (by
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz' y hy)
    unfold F
    rw [ht,Sobolev.Scale.metric_zero]
  have h := hv s
  change (∫ x in univ, F x ∂ν.μ) = 0 at h
  have hcont : Continuous F :=
    continuousOn_univ.mp (S.hT.smooth _ isOpen_univ _ _ t.property v.property).continuousOn
  rw [OrderChange.integrateChart S.closed ν a F hcont
    (fun x hx => hF x (fun he => hx (hsub he))),
    substitution S i a _ hc hsub hsrc F hF] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  let x := c.invFun z
  have hx : x ∈ c.source := c.map_target (by rw [c.onto]; trivial)
  have e : F x = (localOp S i (S.D.proj s) z).1 * conj (dst S i (S.T.proj v) z).1 +
      (localOp S i (S.D.proj s) z).2 * conj (dst S i (S.T.proj v) z).2 := by
    rw [← applyOp_coord]
    unfold dst
    rw [full_section S.fullT]
    have e := (S.F i).unitary x hx (S.T.project x (t.val x)) (S.T.project x (v.val x))
    rw [proj_val S.fullT,proj_val S.fullT] at e
    exact e
  have hr := rad_ne z
  have hl := sc_ne z
  have cr : conj (radius z) = radius z := conj_ofReal _
  rw [show F ((S.c i).invFun z) = _ from e]
  simp only [localOp,h₁,h₂,map_mul,map_div₀,conj_ofReal,cr]
  field_simp


def wirtinger (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ f z 1 + a * fderiv ℝ f z I

lemma partial_cont {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    Continuous (fun z => fderiv ℝ g z v) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

lemma parts (a : ℂ) (f g : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport f) :
    (∫ z, wirtinger a f z * g z ∂μ S) = - ∫ z, f z * wirtinger a g z ∂μ S := by
  have h₁ (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * g z) (μ S) :=
    ((partial_cont hf v).mul hg.continuous).integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ v).mul_right)
  have h₂ (v : ℂ) : Integrable (fun z => f z * fderiv ℝ g z v) (μ S) :=
    (hf.continuous.mul (partial_cont hg v)).integrable_of_hasCompactSupport hk.mul_right
  have h₃ : Integrable (fun z => f z * g z) (μ S) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_right
  have h (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₁ v) (h₂ v) h₃
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  simp only [wirtinger,mul_add,add_mul,mul_assoc, mul_left_comm (f _) a]
  rw [integral_add (h₁ 1) ((h₁ I).const_mul a),integral_add (h₂ 1) ((h₂ I).const_mul a),
    integral_const_mul,integral_const_mul,h 1,h I]
  ring

lemma detect {U : Set ℂ} (ho : IsOpen U) (a : ℂ) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g)
    (h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ z, wirtinger a f z * conj (g z) ∂μ S) = 0) (z : ℂ) (hz : z ∈ U) :
    wirtinger (conj a) g z = 0 := by
  let k := fun w => conj (g w)
  have hk : ContDiff ℝ ∞ k := conjCLE.contDiff.comp hg
  have hc : Continuous (wirtinger a k) :=
    (partial_cont hk 1).add (continuous_const.mul (partial_cont hk I))
  have ae : ∀ᵐ w ∂μ S, w ∈ U → wirtinger a k w = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.locallyIntegrable (μ := μ S)).locallyIntegrableOn U)
    intro φ hφ hK hU
    let f := fun w => (φ w : ℂ)
    have hf : ContDiff ℝ ∞ f := ofRealCLM.contDiff.comp hφ
    have sub : tsupport f ⊆ tsupport φ :=
      closure_mono (by intro w hw; exact fun he => hw (by simp [f,he]))
    have hs := h f hf (hK.of_isClosed_subset (isClosed_tsupport _) sub) (sub.trans hU)
    have he := parts S a f k hf hk (hK.of_isClosed_subset (isClosed_tsupport _) sub)
    rw [show (∫ z, wirtinger a f z * k z ∂μ S) = 0 from hs] at he
    simp only [real_smul]
    exact neg_eq_zero.mp he.symm
  have he : wirtinger a k z = 0 :=
    Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℂ))
      ((ae_restrict_iff' ho.measurableSet).mpr ae) ho hc.continuousOn continuousOn_const hz
  have d := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (hg.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold wirtinger at he
  rw [show fderiv ℝ k z = _ from d] at he
  simpa [wirtinger] using congrArg (conj : ℂ → ℂ) he

/-- Integration by parts and the fundamental lemma on each chart give the two pointwise adjoint equations. -/
theorem weak_dual (ν : Sobolev.DensityMeasure S.density) (v : S.T.B.sections)
    (hv : C01_04.Null ν S.hT (extendOp (operator S)) v) :
    DualEquations S (S.T.proj v) := by
  intro i z
  let c := S.c i
  let x := c.invFun z
  let U := c.invFun ⁻¹' chartDomain x
  have ho : IsOpen U := (isOpen_extChartAt_source x).preimage c.backward.continuous
  have hz : z ∈ U := mem_extChartAt_source x
  let w := dst S i (S.T.proj v)
  have hw : ContDiff ℝ ∞ w := read_smooth (S.F i) _
  let g := fun y => (scale y : ℂ) * (w y).1
  let k := fun y => (w y).2 / radius y
  have hg : ContDiff ℝ ∞ g := scale_smooth.mul hw.fst
  have hk : ContDiff ℝ ∞ k := by
    simp only [k,div_eq_mul_inv]
    exact hw.snd.mul (radius_smooth.inv rad_ne)
  constructor
  · have h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        (∫ y, wirtinger I f y * conj (g y) ∂μ S) = 0 := by
      intro f hf hK hU
      have e := weak_chart S ν v hv i x (tsupport f) hK hU f (fun _ => 0) hf contDiff_const
        (fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy,rfl⟩)
      simpa only [wirtinger,g,w,barD,holD,fderiv_const_apply,zero_apply,mul_zero,sub_zero,zero_mul,add_zero] using e
    simpa only [g,w,holD,wirtinger,conj_I,neg_mul,← sub_eq_add_neg] using detect S ho I g hg h z hz
  · have h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        (∫ y, wirtinger (-I) f y * conj (k y) ∂μ S) = 0 := by
      intro f hf hK hU
      have e := weak_chart S ν v hv i x (tsupport f) hK hU (fun _ => 0) f contDiff_const hf
        (fun y hy => ⟨rfl,image_eq_zero_of_notMem_tsupport hy⟩)
      simpa only [wirtinger,neg_mul,← sub_eq_add_neg,holD,barD,fderiv_const_apply,zero_apply,
        mul_zero,add_zero,zero_mul,zero_add] using e
    simpa only [k,w,barD,wirtinger,map_neg,conj_I,neg_neg] using detect S ho (-I) k hk h z hz

end Volume

theorem result : Spec.result := by
  intro S
  let _ := S.closed.1
  obtain ⟨ν⟩ := D01_02.Density.existsMeasure S.density (Sobolev.Scale.openTarget S.closed)
    (fun ha hb => Sobolev.Scale.rho_change S.density ha hb)
  exact ⟨operator S, realizes_of_weak S ν (principal S) (Volume.weak_dual S ν)⟩

end IndexGeometry.GEO12.RotationDolbeault
