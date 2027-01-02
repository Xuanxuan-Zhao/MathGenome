import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BottSignTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BottTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignBlock
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignKernelAction

noncomputable section
namespace IndexGeometry.GEO12.Support.BottSignTrace
open D01_03 SignBlock Equivariant ExpandedFA.Fredholm Complex LiftBundleGeometry
open scoped Real ContDiff _root_.Manifold
set_option maxHeartbeats 800000

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev Torus := AddCircle (2 * π)
def infinity : Torus := ↑(-π)
def angle := AddCircle.openPartialHomeomorphCoe (2 * π) (-π)
def inclusion (x : ℝ) : Torus := ↑(2 * Real.arctan x)

lemma in_angle (x : ℝ) : 2 * Real.arctan x ∈ angle.source := by
  change -π < 2 * Real.arctan x ∧ 2 * Real.arctan x < -π + 2 * π
  constructor <;> linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x]

lemma inclusion_injective : Function.Injective inclusion := by
  intro x y e
  have eq := angle.injOn (in_angle x) (in_angle y) e
  exact Real.arctan_injective (by linarith)

lemma circle_cases (z : Torus) : z = infinity ∨ ∃ x, inclusion x = z := by
  by_cases h : z = infinity
  · exact .inl h
  have hz : z ∈ angle.target := h
  obtain ⟨a,b⟩ : -π < angle.symm z ∧ angle.symm z < -π + 2 * π := angle.map_target hz
  refine .inr ⟨Real.tan (angle.symm z / 2), ?_⟩
  unfold inclusion
  rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact angle.right_inv hz

def multiplier (z : Torus) : ℂ := -fourier (-1) z
lemma multiplier_coe (θ : ℝ) : multiplier (↑θ) = twist θ := by
  simpa [multiplier] using (twistMode θ 0).symm

def symbol (z : Torus) (y : ℝ) : ℂ :=
  (1 + multiplier z) / 2 + y * ((multiplier z - 1) / 2)

lemma symbol_coe (θ y : ℝ) : symbol (↑θ) y = disk θ y := by
  rw [symbol, multiplier_coe]; rfl

lemma continuous_symbol : Continuous (fun p : Torus × ℝ => symbol p.1 p.2) := by
  unfold symbol multiplier
  fun_prop

lemma symbol_infinity (y : ℝ) : symbol infinity y = 1 := by
  rw [infinity,symbol_coe]
  exact (relativeExtensionResult.2.2.2.1 y).2

lemma symbol_zero (z : Torus) (y : ℝ) : symbol z y = 0 ↔ z = 0 ∧ y = 0 := by
  rcases circle_cases z with rfl|⟨x,rfl⟩
  · have hn : inclusion 0 ≠ infinity := angle.map_source (in_angle 0)
    have h0 : infinity ≠ 0 := by simpa [inclusion] using hn.symm
    simp [symbol_infinity,h0]
  · have h : inclusion x = 0 ↔ x = 0 := by
      simpa [show inclusion 0 = 0 by simp [inclusion]] using
        (inclusion_injective.eq_iff (a := x) (b := 0))
    rw [h,inclusion,symbol_coe]
    exact (relativeExtensionResult.2.2.2.2 x y).2

def oddFrame (x : ℝ) : ℂ := ((x : ℂ) - I)⁻¹

lemma frame_ne (x : ℝ) : oddFrame x ≠ 0 :=
  inv_ne_zero (extensionResult.2.2.2.2 x).2.1

lemma frame_smooth : ContDiff ℝ ∞ oddFrame := by
  exact (Complex.ofRealCLM.contDiff.sub contDiff_const).inv
    (fun x => (extensionResult.2.2.2.2 x).2.1)

lemma frame_symbol (x y : ℝ) :
    symbol (inclusion x) y = oddFrame x * (x + I * y) := by
  rw [inclusion,symbol_coe,(relativeExtensionResult.2.2.2.2 x y).1,
    div_eq_mul_inv,mul_comm]; rfl

lemma frame_twist (x : ℝ) : multiplier (inclusion x) * oddFrame (-x) = -oddFrame x := by
  rw [inclusion,multiplier_coe,oddFrame,Complex.ofReal_neg]
  exact (extensionResult.2.2.2.2 x).2.2.1

lemma symbol_flip (z : Torus) (y : ℝ) : multiplier z * symbol (-z) (-y) = symbol z y := by
  induction z using QuotientAddGroup.induction_on with
  | _ θ =>
    change multiplier (↑θ) * symbol (-(↑θ : Torus)) (-y) = symbol (↑θ) y
    rw [← AddCircle.coe_neg,multiplier_coe,symbol_coe,symbol_coe]
    exact (relativeExtensionResult.2.2.1 θ y).2.1

lemma multiplier_flip (z : Torus) : multiplier z * multiplier (-z) = 1 := by
  have h := symbol_flip z (-1)
  unfold symbol at h
  push_cast at h
  linear_combination h

def factor (s : ℤˣ) (z : Torus) : ℂ := if s = 1 then 1 else multiplier z

lemma factor_mul (s t : ℤˣ) (z : Torus) :
    factor (s*t) z = factor s z * factor t ((s : ℤ) • z) := by
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    rcases Int.units_eq_one_or t with rfl|rfl <;> simp [factor,multiplier_flip]

lemma equivariant (s : ℤˣ) (z : Torus) (y : ℝ) :
    factor s z * symbol ((s : ℤ) • z) ((s : ℤ) • y) = symbol z y := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp [factor,symbol_flip]

lemma inclusion_equivariant (s : ℤˣ) (x : ℝ) :
    inclusion ((s : ℤ) • x) = (s : ℤ) • inclusion x := by
  rcases Int.units_eq_one_or s with rfl|rfl <;>
    simp [inclusion,Real.arctan_neg]

lemma frame_equivariant (s : ℤˣ) (x : ℝ) :
    factor s (inclusion x) * oddFrame ((s : ℤ) • x) = (s : ℤ) • oddFrame x := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp [factor,frame_twist]

def series (u : H) (z : Torus) := ∑' n, u n * fourier n z

lemma reflect_series {R T : Equivariant.Action ℤˣ H}
    (h : ∀ u : H, ∀ n : ℤ, R (-1) u n = u (-n) ∧ T (-1) u n = -u (-n-1))
    (s : ℤˣ) (u : H) (z : Torus) :
    series (R s u) z = series u ((s : ℤ) • z) ∧
    series (T s u) z = factor s z * series u ((s : ℤ) • z) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simp [factor]
  simp only [Units.val_neg,Units.val_one,neg_smul,one_smul,
    show factor (-1) z = multiplier z by rfl,series,← tsum_mul_left]
  constructor
  · rw [← (Equiv.neg ℤ).tsum_eq (fun n => R (-1) u n * fourier n z)]
    apply tsum_congr
    intro n
    simp [(h u _).1]
  · let e := Function.Involutive.toPerm (fun n : ℤ => -n-1) (by intro n; dsimp; omega)
    rw [← e.tsum_eq (fun n => T (-1) u n * fourier n z)]
    apply tsum_congr
    intro n
    change T (-1) u (-n-1) * _ = _
    rw [(h u _).2,show -(-n-1)-1 = n by omega, reflectionMode]
    have hz : multiplier z * fourier (-n) z = -fourier (-n-1) z := by
      rw [multiplier,neg_mul,← fourier_add,show -1 + -n = -n-1 by omega]
    rw [mul_left_comm,hz]
    rw [neg_mul,mul_neg]; rfl

/-- The Hilbert representative has the same twist, both ray coefficients and
zero mode as the disk family. Series identities use the totalized sum and
in particular apply to absolutely summable Fourier data. -/
theorem fourier_realization {Γ : Type} [Group Γ] (a : Γ →* ℤˣ) :
    ∃ (A : Op) (R T : Equivariant.Action Γ H),
      Chart A (fun θ => symbol (↑θ) 1) (fun θ => symbol (↑θ) (-1))
        (fun θ => symbol (↑θ) 0) ∧
      (∀ g u z, series (R g u) z = series u ((a g : ℤ) • z) ∧
        series (T g u) z = factor (a g) z * series u ((a g : ℤ) • z)) ∧
      Function.Surjective A ∧ A.ker = Submodule.span ℂ {generator} ∧
      generator ≠ 0 ∧ (∀ g, R g generator = generator) ∧
      ∃ (h : IsFredholm A) (e : Intertwines R T A),
        index R T A h e = unitIndex Γ := by
  obtain ⟨_,_,_,_,_,_,P,Q,A,R,T,_,_,_,_,_,_,hc,hr,_,hs,hk,hn,hg,h,e,hi⟩ :=
    compactIndexResult
  refine ⟨A,R.comp a,T.comp a,?_,fun g => reflect_series hr (a g),
    hs,hk,hn,fun g => hg (a g),h,fun g => e (a g),funext fun g => funext fun z => hi (a g) z⟩
  have hp : (fun θ : ℝ => symbol (↑θ) 1) = twist := by
    funext θ
    rw [symbol_coe,disk]
    push_cast
    ring
  have hm : (fun θ : ℝ => symbol (↑θ) (-1)) = fun _ => (1 : ℂ) := by
    funext θ
    rw [symbol_coe,disk]
    push_cast
    ring
  rw [hp,hm]
  simpa [symbol_coe,disk] using hc

def compactification : OpenPartialHomeomorph ℝ Torus where
  toFun := inclusion
  invFun := fun z => Real.tan (angle.symm z / 2)
  source := Set.univ
  target := {infinity}ᶜ
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  map_source' x _ := angle.map_source (in_angle x)
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := by
    have e : angle.symm (inclusion x) = 2 * Real.arctan x := angle.left_inv (in_angle x)
    rw [e,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.tan_arctan]
  right_inv' z hz := by
    obtain ⟨x,rfl⟩ := (circle_cases z).resolve_left hz
    have e : angle.symm (inclusion x) = 2 * Real.arctan x := angle.left_inv (in_angle x)
    rw [e,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.tan_arctan]
  continuousOn_toFun := ((AddCircle.continuous_mk' (2*π)).comp
    (continuous_const.mul Real.continuous_arctan)).continuousOn
  continuousOn_invFun := by
    apply Real.continuousOn_tan_Ioo.comp (angle.continuousOn_invFun.div_const 2)
    intro z hz
    obtain ⟨a,b⟩ : -π < angle.symm z ∧ angle.symm z < -π + 2 * π := angle.map_target hz
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩

def radial (r ξ : ℝ) := (r / ‖ξ‖) • ξ

lemma radial_norm (r ξ : ℝ) (h : ξ ≠ 0) : ‖radial r ξ‖ = ‖r‖ := by
  rw [radial,norm_smul,norm_div,Real.norm_of_nonneg (norm_nonneg _),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

lemma radial_ray (r ξ c : ℝ) (hc : 0 < c) : radial r (c * ξ) = radial r ξ := by
  unfold radial
  rw [norm_mul,Real.norm_of_nonneg hc.le,smul_eq_mul,smul_eq_mul]
  by_cases h : ξ = 0
  · simp [h]
  field_simp

open Filter Topology in
lemma radial_continuous {X : Type} [TopologicalSpace X] {r ξ : X → ℝ}
    {x : X} {s : Set X} (hr : ContinuousWithinAt r s x) (hξ : ContinuousWithinAt ξ s x)
    (hx : r x = 0 ∨ ξ x ≠ 0) :
    ContinuousWithinAt (fun t => radial (r t) (ξ t)) s x := by
  rcases hx with h|h
  · show Tendsto _ _ (𝓝 (radial (r x) (ξ x)))
    rw [h,show radial 0 (ξ x) = 0 by simp [radial]]
    apply squeeze_zero_norm (a := fun t => ‖r t‖)
    · intro t
      by_cases ht : ξ t = 0
      · simp [ht,radial]
      exact (radial_norm _ _ ht).le
    simpa [h] using hr.norm.tendsto
  exact (hr.div hξ.norm (norm_ne_zero_iff.mpr h)).smul hξ

def edgeSymbol (z : Torus) (r ξ : ℝ) := symbol z (radial r ξ)

lemma edge_nonzero {z : Torus} {r ξ : ℝ} (hc : r = 1 ∨ z ≠ 0)
    (hr : r = 0 ∨ ξ ≠ 0) : edgeSymbol z r ξ ≠ 0 := by
  intro he
  obtain ⟨hz,hy⟩ := (symbol_zero _ _).mp he
  have h := hc.resolve_right (not_not.mpr hz)
  have hn := radial_norm r ξ (hr.resolve_left (by simp [h]))
  rw [hy,h] at hn; simp at hn

lemma edge_continuous {X : Type} [TopologicalSpace X] {z : X → Torus} {r ξ : X → ℝ}
    {x : X} {s : Set X} (hz : ContinuousWithinAt z s x)
    (hr : ContinuousWithinAt r s x) (hξ : ContinuousWithinAt ξ s x)
    (hx : r x = 0 ∨ ξ x ≠ 0) :
    ContinuousWithinAt (fun t => edgeSymbol (z t) (r t) (ξ t)) s x :=
  by
    have hy := radial_continuous hr hξ hx
    have hm : ContinuousWithinAt (fun t => multiplier (z t)) s x :=
      (show Continuous multiplier by unfold multiplier; fun_prop).continuousAt.comp_continuousWithinAt hz
    unfold edgeSymbol symbol
    exact ((continuousWithinAt_const.add hm).div_const _).add
      ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hy).mul
        ((hm.sub continuousWithinAt_const).div_const _))

lemma edge_flip (s : ℤˣ) (z : Torus) (r ξ : ℝ) :
    factor s z * edgeSymbol ((s : ℤ) • z) r ((s : ℤ) • ξ) = edgeSymbol z r ξ := by
  have h : radial r ((s : ℤ) • ξ) = (s : ℤ) • radial r ξ := by
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp [radial]
  unfold edgeSymbol
  rw [h,equivariant]

def basis := OrthonormalBasis.singleton (Fin 1) ℝ

lemma edge_bott (x r ξ c : ℝ) (hc : 0 < c) (v : ℂ) :
    edgeSymbol (inclusion x) r (c * ξ) * v =
      oddFrame x * (Vertical.bott basis x (radial r ξ)
        (v • EuclideanSpace.single ∅ 1)) {0} := by
  erw [edgeSymbol,radial_ray _ _ _ hc,frame_symbol,map_smul,extensionResult.1]
  erw [show basis.repr x 0 = x from OrthonormalBasis.singleton_repr _ _,
    show basis.repr (radial r ξ) 0 = radial r ξ from OrthonormalBasis.singleton_repr _ _]
  simp [mul_comm,mul_left_comm]

namespace Atlas
open SmoothManifolds Filter Topology Set
abbrev Space := ModelData.ModelSpace 1 .euclidean
abbrev Coord := Fin 1 → ℝ

def model : ModelWithCorners ℝ Coord Space :=
  ModelWithCorners.ofConvexRange (Homeomorph.Set.univ Coord).toPartialEquiv
    rfl convex_univ continuous_subtype_val (continuous_id.subtype_mk _)
    (by change (interior (Set.univ : Set Coord)).Nonempty; simp)

def identify : ℝ ≃ₜ Space where
  toFun x := ⟨fun _ => x,trivial⟩
  invFun v := v.val 0
  left_inv _ := rfl
  right_inv v := Subtype.ext (funext fun i => congrArg v.val (Subsingleton.elim 0 i))
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

def window (a : ℝ) := AddCircle.openPartialHomeomorphCoe (2*π) a
def patch (a : ℝ) := (window a).symm.trans identify.toOpenPartialHomeomorph

lemma cover (z : Torus) : ∃ p ∈ Set.range patch, z ∈ p.source := by
  induction z using QuotientAddGroup.induction_on with
  | _ θ =>
    have h : θ ∈ (window (θ-π)).source := by
      change θ - π < θ ∧ θ < θ - π + 2*π
      constructor <;> linarith [Real.pi_pos]
    exact ⟨_,⟨θ-π,rfl⟩,(window _).map_source h,trivial⟩

abbrev charts : ChartedSpace Space Torus where
  atlas := Set.range patch
  chartAt z := (cover z).choose
  mem_chart_source z := (cover z).choose_spec.2
  chart_mem_atlas z := (cover z).choose_spec.1

def region (a b : ℝ) := model.symm ⁻¹' ((patch a).symm.trans (patch b)).source
def changeCoord (a b : ℝ) (v : Coord) : Coord :=
  model (patch b ((patch a).symm (model.symm v)))

lemma coord_formula (a b : ℝ) (v : Coord) :
    changeCoord a b v = fun _ => (window b).symm (↑(v 0)) := rfl

lemma smooth (a b : ℝ) : ContDiffOn ℝ ∞ (changeCoord a b) (region a b) := by
  intro v hv
  have h : (↑(v 0) : Torus) ∈ (window b).target := hv.2.1
  let t := (window b).symm (↑(v 0))
  let f : Coord → ℝ := fun w => t + (w 0 - v 0)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hm : ∀ᶠ w in 𝓝 v, f w ∈ (window b).source := by
    apply hf.continuous.continuousAt.preimage_mem_nhds
    apply (window b).open_source.mem_nhds
    simpa [f,t] using (window b).map_target h
  have eq : changeCoord a b =ᶠ[𝓝 v] fun w _ => f w := by
    filter_upwards [hm] with w hw
    have e : (window b) (f w) = (↑(w 0) : Torus) := by
      change (↑(t + (w 0 - v 0)) : Torus) = _
      rw [AddCircle.coe_add,AddCircle.coe_sub,show (↑t : Torus) = ↑(v 0) from (window b).right_inv h]
      abel
    rw [coord_formula,← e,(window b).left_inv hw]
  exact ((contDiff_pi.mpr (fun _ => hf)).contDiffAt.congr_of_eventuallyEq eq).contDiffWithinAt

lemma transition (a b : ℝ) :
    ContDiffOnModel (⊤ : ℕ∞) ((patch a).symm.trans (patch b))
      ((patch a).symm.trans (patch b)).source := by
  intro x hx
  exact ⟨region a b, ((patch a).symm.trans (patch b)).open_source.preimage
    model.continuous_symm,hx,changeCoord a b,smooth a b,fun _ _ _ => rfl⟩

lemma valid : IsContDiffAtlas (⊤ : ℕ∞) (n := 1) (kind := .euclidean) (Set.range patch) := by
  refine ⟨cover,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨transition a b,transition b a⟩

def circle : Manifold := by
  letI := charts
  haveI : IsManifold model ∞ Torus := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact (smooth a b).mono inter_subset_left
  exact {
    dim := 1
    kind := .euclidean
    carrier := Torus
    presentation := ⟨⟨inferInstance,inferInstance,_,cover⟩,⟨_,maximalExtension_isMaximal valid⟩⟩
    model := model
    inclusion := fun _ => rfl
    charts := charts
    compatible := subset_maximalExtension valid
    regular := inferInstance }

lemma circle_closed : Closed circle := by
  refine ⟨inferInstanceAs (CompactSpace Torus),?_⟩
  let : circle.model.Boundaryless := ⟨Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩⟩
  exact ModelWithCorners.Boundaryless.boundary_eq_empty (I := circle.model) (M := circle)

local instance circleCharts : ChartedSpace Space circle := circle.charts
local instance circleRegular : IsManifold model ∞ circle := circle.regular

abbrev chart (a : ℝ) : OpenPartialHomeomorph circle Space := patch a

lemma member (a : ℝ) : chart a ∈ atlas Space circle := ⟨a,rfl⟩

def param (θ : ℝ) : circle := (↑θ : Torus)
def lift (a : ℝ) (z : circle) : ℝ := (window a).symm z

lemma smooth_param : ContMDiff 𝓘(ℝ,ℝ) circle.model ∞ param := by
  have hi : ContMDiff 𝓘(ℝ,ℝ) model ∞ identify := by
    have h : ContMDiff 𝓘(ℝ,Coord) model ∞ model.symm := by
      rw [← contMDiffOn_univ,← show Set.range model = Set.univ from
        Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩]
      exact model.contMDiffOn_symm
    exact h.comp (show ContDiff ℝ ∞ (fun x : ℝ => fun _ : Fin 1 => x) by fun_prop).contMDiff
  intro θ
  have hθ : identify θ ∈ (chart (θ-π)).target := by
    refine ⟨trivial,?_⟩
    change θ - π < θ ∧ θ < θ - π + 2*π
    constructor <;> linarith [Real.pi_pos]
  exact (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := model) (n := ∞) (member (θ-π))) hθ).comp θ (hi θ)

lemma smooth_lift {a : ℝ} {z : circle} (hz : z ∈ (chart a).source) :
    ContMDiffAt circle.model 𝓘(ℝ,ℝ) ∞ (lift a) z := by
  have h := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := model) (n := ∞) (member a)) hz
  exact ((show ContDiff ℝ ∞ (fun v : Coord => v 0) by fun_prop).contMDiff.comp
    model.contMDiff).contMDiffAt.comp z h

lemma smooth_periodic {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Torus → W) (hf : ContDiff ℝ ∞ (fun x : ℝ => f (↑x))) :
    ContMDiff circle.model 𝓘(ℝ,W) ∞ (show circle → W from f) := by
  intro z
  obtain ⟨_,⟨a,rfl⟩,hz⟩ := cover z
  apply (hf.contMDiff.contMDiffAt.comp z (smooth_lift (a := a) hz)).congr_of_eventuallyEq
  filter_upwards [(chart a).open_source.mem_nhds hz] with w hw
  exact congrArg f ((window a).right_inv hw.1).symm

lemma smooth_multiplier :
    ContMDiff circle.model 𝓘(ℝ,ℂ) ∞ (show circle → ℂ from multiplier) := by
  apply smooth_periodic
  simpa only [multiplier_coe] using
    (show ContDiff ℝ ∞ twist from extensionResult.2.1)


def move (s : ℤˣ) (z : circle) : circle := (s : ℤ) • (show Torus from z)

lemma smooth_move (s : ℤˣ) : ContMDiff circle.model circle.model ∞ (move s) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · have e : move 1 = id := funext fun z => show (1 : ℤ) • (show Torus from z) = _ from one_smul _ _
    rw [e]
    exact contMDiff_id
  intro z
  obtain ⟨_,⟨a,rfl⟩,hz⟩ := cover z
  apply (smooth_param.contMDiffAt.comp z (smooth_lift (a := a) hz).neg).congr_of_eventuallyEq
  filter_upwards [(chart a).open_source.mem_nhds hz] with w hw
  change (-1 : ℤ) • (show Torus from w) = (↑(-lift a w) : Torus)
  rw [neg_smul,one_smul,AddCircle.coe_neg]
  exact congrArg Neg.neg ((window a).right_inv hw.1).symm

variable {K : CompactGroup} (a : K.G →* ℤˣ)

abbrev action : MulAction K.G circle where
  smul g := move (a g)
  one_smul z := by change move (a 1) z = z; rw [map_one]; exact one_smul ℤ (show Torus from z)
  mul_smul g h z := by
    change move (a (g*h)) z = move (a g) (move (a h) z)
    rw [map_mul]
    exact mul_smul (a g : ℤ) (a h : ℤ) (show Torus from z)

lemma smooth_family {N E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [TopologicalSpace L] [ChartedSpace L N] (J : ModelWithCorners ℝ E L) (ha : IsLocallyConstant a)
    (f : ℤˣ → circle → N) (hf : ∀ s, ContMDiff circle.model J ∞ (f s)) :
    ContMDiff (K.G.model.prod circle.model) J ∞
      (fun p : K.G × circle => f (a p.1) p.2) := by
  intro p
  apply ((hf (a p.1)).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [((ha.isOpen_fiber (a p.1)).preimage
    (show Continuous (Prod.fst : K.G × circle → K.G) from continuous_fst)).mem_nhds (show a p.1 = a p.1 from rfl)] with q h
  exact congrArg (fun s => f s q.2) (show a q.1 = a p.1 from h)

lemma smooth_action (ha : IsLocallyConstant a) :
    letI := action (K := K) a
    ContMDiffSMul K.G.model circle.model ∞ K.G circle :=
  letI := action (K := K) a
  ⟨smooth_family (K := K) a circle.model ha move smooth_move⟩

lemma smooth_factor (ha : IsLocallyConstant a) :
    ContMDiff (K.G.model.prod circle.model) 𝓘(ℝ,ℂ) ∞
      (fun p : K.G × circle => factor (a p.1) p.2) := by
  apply smooth_family (K := K) a 𝓘(ℝ,ℂ) ha (fun s z => factor s z)
  intro s
  by_cases h : s = 1
  · simpa only [factor,h,ite_true] using
      (show ContMDiff circle.model 𝓘(ℝ,ℂ) ∞ (fun _ : circle => (1 : ℂ)) from contMDiff_const)
  simpa only [factor,h,ite_false] using smooth_multiplier


def line (M : Manifold) : SmoothBundle M ℂ := RadialSeams.trivial M 1

section
variable {M : Manifold} [MulAction K.G M]

def scalarAction (w : K.G → M → ℂ)
    (hw : ContMDiff (K.G.model.prod M.model) 𝓘(ℝ,ℂ) ∞ (Function.uncurry w))
    (h1 : ∀ x, w 1 x = 1)
    (hm : ∀ g h x, w (g*h) x = w g x * w h (g⁻¹ • x)) :
    BundleAction (G := K.G) K.G.model (line M) where
  act g x := w g x • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] _)
  unit s x := by
    let f : M → Fin 1 → ℂ := s
    change w 1 x • f ((1 : K.G)⁻¹ • x) = f x
    rw [h1,one_smul,inv_one,one_smul]
  mul s g h x := by
    let f : M → Fin 1 → ℂ := s
    change w g x • w h (g⁻¹ • x) • f (h⁻¹ • g⁻¹ • x) = w (g*h) x • f ((g*h)⁻¹ • x)
    rw [hm,mul_smul,mul_inv_rev,mul_smul]
  regular i j v g x _ _ := by
    let u : Fin 1 → ℂ := v
    have h : ContDiff ℝ ∞ (fun c : ℂ => c • u) := by fun_prop
    exact (h.contMDiff.comp hw) (g,x)
end

def sourceAction :
    letI := action (K := K) a
    BundleAction (G := K.G) K.G.model (line circle) :=
  letI := action (K := K) a
  scalarAction (K := K) (fun _ _ => 1) contMDiff_const (fun _ => rfl)
    (fun _ _ _ => (one_mul _).symm)

def targetAction (ha : IsLocallyConstant a) :
    letI := action (K := K) a
    BundleAction (G := K.G) K.G.model (line circle) := by
  letI := action (K := K) a
  refine scalarAction (K := K) (fun g z => factor (a g) z)
    (smooth_factor (K := K) a ha) (fun z => by simp [factor]) ?_
  intro g h z
  have e : (g⁻¹ • z : circle) = move (a g) z := by
    change move (a g⁻¹) z = _
    rw [map_inv]
    rcases Int.units_eq_one_or (a g) with he|he <;> simp [he]
  rw [map_mul,e]
  exact factor_mul _ _ _

lemma spaceAtlas : IsContDiffAtlas (⊤ : ℕ∞) (n := 1) (kind := .euclidean)
    (atlas Space Space) := by
  constructor
  · exact fun x => ⟨chartAt Space x,chart_mem_atlas _ x,mem_chart_source _ x⟩
  · rintro c (rfl : c = OpenPartialHomeomorph.refl Space)
      d (rfl : d = OpenPartialHomeomorph.refl Space)
    constructor <;> intro x _ <;> exact
      ⟨Set.univ,isOpen_univ,trivial,id,contDiffOn_id,fun _ _ _ => rfl⟩

def domain : Manifold where
  dim := 1
  kind := .euclidean
  carrier := Space
  presentation := ⟨⟨inferInstance,inferInstance,_,spaceAtlas.1⟩,
    ⟨_,maximalExtension_isMaximal spaceAtlas⟩⟩
  model := model
  inclusion _ := rfl
  compatible := subset_maximalExtension spaceAtlas
  regular := inferInstanceAs (IsManifold model ∞ Space)

def realCoord : domain ≃ₘ^∞⟮domain.model,𝓘(ℝ,ℝ)⟯ ℝ := by
  change Space ≃ₘ^∞⟮model,𝓘(ℝ,ℝ)⟯ ℝ
  have h : ContMDiff 𝓘(ℝ,Coord) model ∞ model.symm := by
    rw [← contMDiffOn_univ,← show Set.range model = Set.univ from
        Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩]
    exact model.contMDiffOn_symm
  exact ⟨identify.symm.toEquiv,
    (show ContDiff ℝ ∞ (fun v : Coord => v 0) by fun_prop).contMDiff.comp model.contMDiff,
    h.comp (show ContDiff ℝ ∞ (fun x : ℝ => fun _ : Fin 1 => x) by fun_prop).contMDiff⟩

def stereo : PartialDiffeomorph 𝓘(ℝ,ℝ) circle.model ℝ circle ∞ where
  toPartialEquiv := compactification.toPartialEquiv
  open_source := compactification.open_source
  open_target := compactification.open_target
  contMDiffOn_toFun := (smooth_param.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => 2 * Real.arctan x) from
      contDiff_const.mul Real.contDiff_arctan).contMDiff).contMDiffOn
  contMDiffOn_invFun := by
    intro z hz
    have h := smooth_lift (a := -π) (z := z) ⟨hz,trivial⟩
    obtain ⟨ha,hb⟩ : -π < lift (-π) z ∧ lift (-π) z < -π + 2*π := angle.map_target hz
    have ht : ContDiffAt ℝ ∞ Real.tan (lift (-π) z / 2) :=
      Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩).ne'
    have hd : ContDiff ℝ ∞ (fun t : ℝ => t / 2) := by fun_prop
    exact ((ht.comp (f := fun t : ℝ => t / 2) (lift (-π) z) hd.contDiffAt).contMDiffAt.comp z h).contMDiffWithinAt

lemma stereo_local (x : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) circle.model ∞ stereo x :=
  ⟨stereo,trivial,Set.eqOn_refl _ _⟩

def intoCircle : D01_02.Inclusion domain circle where
  f := stereo ∘ realCoord
  smooth := by
    intro x
    exact ((stereo_local (realCoord x)).contMDiffAt).comp x
      realCoord.contMDiffAt
  embedding := (compactification.isOpenEmbedding rfl).comp realCoord.toHomeomorph.isOpenEmbedding
  regular x := by
    have h := (realCoord.isLocalDiffeomorph x).comp circle.model circle
      (stereo_local (realCoord x))
    exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective


abbrev domainAction (j : K.G →* (ℝ ≃ₗᵢ[ℝ] ℝ)) : MulAction K.G domain where
  smul g x := realCoord.symm (j g (realCoord x))
  one_smul x := by
    change realCoord.symm (j 1 (realCoord x)) = x
    rw [map_one]
    exact realCoord.symm_apply_apply _
  mul_smul g h x := by
    change realCoord.symm (j (g*h) (realCoord x)) =
      realCoord.symm (j g (realCoord (realCoord.symm (j h (realCoord x)))))
    rw [map_mul,realCoord.apply_symm_apply]
    rfl

variable (j : K.G →* (ℝ ≃ₗᵢ[ℝ] ℝ))

lemma domain_smooth (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    letI := domainAction (K := K) j
    ContMDiffSMul K.G.model domain.model ∞ K.G domain := by
  let := domainAction (K := K) j
  constructor
  intro p
  have h : ContMDiff (K.G.model.prod domain.model) domain.model ∞
      (fun q : K.G × domain => realCoord.symm (j p.1 (realCoord q.2))) :=
    realCoord.symm.contMDiff.comp ((j p.1).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (realCoord.contMDiff.comp contMDiff_snd))
  apply (h p).congr_of_eventuallyEq
  filter_upwards [((ha.isOpen_fiber (a p.1)).preimage
    (show Continuous (Prod.fst : K.G × domain → K.G) from continuous_fst)).mem_nhds
      (show a p.1 = a p.1 from rfl)] with q hq
  change realCoord.symm (j q.1 (realCoord q.2)) = _
  rw [hj,hj,show a q.1 = a p.1 from hq]

lemma into_equivariant (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    letI := domainAction (K := K) j
    letI := action (K := K) a
    ∀ (g : K.G) x, intoCircle.f (g • x) = g • intoCircle.f x := by
  let := domainAction (K := K) j
  let := action (K := K) a
  intro g x
  change inclusion (realCoord (realCoord.symm (j g (realCoord x)))) =
    (a g : ℤ) • inclusion (realCoord x)
  rw [realCoord.apply_symm_apply,hj,inclusion_equivariant]


open Equivariant.Relative
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma angle_chart (x : circle) : ∃ b : ℝ,
    (fun v : Coord => (extChartAt circle.model x).symm v) = (fun v => param (v 0)) ∧
    (fun z : circle => extChartAt circle.model x z) = (fun z (_ : Fin 1) => lift b z) ∧
    ∀ z ∈ chartDomain x, (show Torus from z) ∈ (window b).target := by
  obtain ⟨b,h⟩ := (cover x).choose_spec.1
  refine ⟨b,?_,?_,?_⟩
  · change (fun v : Coord => (cover x).choose.symm (model.symm v)) = _
    rw [← h]; rfl
  · change (fun z : Torus => model ((cover x).choose z)) = _
    rw [← h]; rfl
  · intro z hz
    rw [chartDomain,extChartAt_source] at hz
    change z ∈ (cover x).choose.source at hz
    rw [← h] at hz
    exact hz.1

lemma coord_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {p : X} (hf : DifferentiableAt ℝ f p) (x : circle)
    (h : param (f p) ∈ chartDomain x) (v : X) :
    fderiv ℝ (fun u => extChartAt circle.model x (param (f u))) p v =
      (fun _ : Fin 1 => fderiv ℝ f p v) := by
  obtain ⟨b,_,he,hb⟩ := angle_chart x
  have ht := hb _ h
  let t := lift b (param (f p))
  let g := fun w => t + (f w - f p)
  have hg : HasFDerivAt g (fderiv ℝ f p) p := (hf.hasFDerivAt.sub_const _).const_add _
  have hm : ∀ᶠ w in 𝓝 p, g w ∈ (window b).source := by
    apply hg.continuousAt.preimage_mem_nhds
    apply (window b).open_source.mem_nhds
    simpa [g,t,lift] using (window b).map_target ht
  let L : ℝ →L[ℝ] Coord := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have eq : (fun u => extChartAt circle.model x (param (f u))) =ᶠ[𝓝 p] L ∘ g := by
    filter_upwards [hm] with w hw
    have e : (window b) (g w) = param (f w) := by
      change (↑(t + (f w - f p)) : Torus) = _
      rw [AddCircle.coe_add,AddCircle.coe_sub,show (↑t : Torus) = ↑(f p) from (window b).right_inv ht]
      change _ = (↑(f w) : Torus)
      abel
    rw [congrFun he,← e]
    change (fun _ : Fin 1 => (window b).symm ((window b) (g w))) = _
    rw [(window b).left_inv hw]
    rfl
  rw [eq.fderiv_eq,(L.hasFDerivAt.comp p hg).fderiv]
  rfl

lemma circle_basis {u z : circle} (hz : z ∈ chartDomain u) :
    chartBasis u z (0 : Fin 1) = (1 : Coord) := by
  rw [SymbolRules.basisDerivative circle_closed hz]
  obtain ⟨_,hi,_,_⟩ := angle_chart u
  let p : Coord := extChartAt circle.model u z
  have hp : param (p 0) = z := (congrFun hi p).symm.trans ((extChartAt circle.model u).left_inv hz)
  have h : param (p 0) ∈ chartDomain z := by rw [hp]; exact mem_extChartAt_source z
  change fderiv ℝ (fun v : Coord => extChartAt circle.model z ((extChartAt circle.model u).symm v))
    p (Pi.single (0 : Fin 1) 1) = (1 : Coord)
  simp_rw [congrFun hi]
  let L : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  erw [coord_deriv (p := p) (f := ⇑L) L.differentiableAt z h,L.hasFDerivAt.fderiv]
  funext i
  change ((Pi.single (0 : Fin 1) 1) : Coord) 0 = 1
  simp

def coord0 : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma domain_basis (u z : domain) : chartBasis u z (0 : Fin 1) = (1 : Coord) := by
  have hb : z ∈ (trivializationAt (Model domain) (TangentSpace domain.model) u).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact trivial
  unfold chartBasis
  simp only [dite_eq_left hb, Module.Basis.map_apply, Pi.basisFun_apply]
  let L := (trivializationAt (Model domain) (TangentSpace domain.model) u).continuousLinearEquivAt ℝ z hb
  change L.symm _ = _
  apply L.injective
  rw [L.apply_symm_apply]
  have ht := congrArg Prod.snd (trivializationAt_model_space_apply
    (I := model) (⟨z,(1 : Coord)⟩ : TangentBundle model Space) u)
  change ((Pi.single (0 : Fin 1) 1) : Coord) = _
  exact (show ((Pi.single (0 : Fin 1) 1) : Coord) = (1 : Coord) by
    funext i; rw [Subsingleton.elim i 0]; simp).trans ht.symm

lemma domain_deriv (x : domain) : mfderiv domain.model 𝓘(ℝ,ℝ) realCoord x (1 : Coord) = 1 := by
  rw [mfderiv,ite_eq_left (realCoord.mdifferentiable (by simp) x)]
  change fderivWithin ℝ coord0 (Set.range model) _ (1 : Coord) = _
  rw [show Set.range model = Set.univ from Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩,
    fderivWithin_univ,coord0.hasFDerivAt.fderiv]
  rfl

lemma to_circle_deriv {M : Manifold}
    (hr : Set.range M.model = Set.univ) (i : D01_02.Inclusion M circle)
    (x : M) (f : Model M → ℝ)
    (he : ∀ v, i.f ((extChartAt M.model x).symm v) = param (f v))
    (hf : DifferentiableAt ℝ f (extChartAt M.model x x)) (v : Model M) :
    mfderiv M.model circle.model i.f x v =
      (fun _ : Fin 1 => fderiv ℝ f (extChartAt M.model x x) v) := by
  have h : param (f (extChartAt M.model x x)) = i.f x := by
    rw [← he,(extChartAt M.model x).left_inv (mem_extChartAt_source _)]
  have h' : param (f (extChartAt M.model x x)) ∈ chartDomain (i.f x) := by
    rw [h]; exact mem_extChartAt_source _
  rw [mfderiv,ite_eq_left ((show ContMDiff M.model circle.model ∞ i.f from i.smooth).mdifferentiable (by simp) x),hr,fderivWithin_univ]
  change fderiv ℝ (fun w => extChartAt circle.model (i.f x)
    (i.f ((extChartAt M.model x).symm w))) _ v = _
  simp_rw [he]
  exact coord_deriv hf _ h' v

lemma push_eval {U M : Manifold} (i : D01_02.Inclusion U M) (x : U)
    (ξ : Cotangent U x) (v : Tangent U x) :
    Excision.push i x ξ (mfderiv U.model M.model i.f x v) = ξ v := by
  let L := LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)
  exact congrArg ξ (L.symm_apply_apply v)

lemma into_deriv (x : domain) :
    mfderiv domain.model circle.model intoCircle.f x (1 : Coord) =
      (2 * (1 / (1 + realCoord x ^ 2))) • (1 : Coord) := by
  let f := fun v : Coord => 2 * Real.arctan (coord0 v)
  have hd := ((Real.hasDerivAt_arctan (realCoord x)).const_mul 2).hasFDerivAt.comp
    (extChartAt domain.model x x) (coord0.hasFDerivAt)
  have he (v : Model domain) : intoCircle.f ((extChartAt domain.model x).symm v) = param (f v) := rfl
  rw [to_circle_deriv (M := domain) (hr := Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩)
    intoCircle x f he hd.differentiableAt]
  change (fun _ : Fin 1 => fderiv ℝ ((fun t => 2 * Real.arctan t) ∘ coord0)
    (extChartAt domain.model x x) (1 : Coord)) = _
  rw [hd.fderiv]
  funext k
  change (1 : ℝ) * (2 * (1 / (1 + realCoord x ^ 2))) = _ * (1 : ℝ)
  simp

lemma into_push (x : domain) (ξ : Cotangent domain x) :
    Excision.push intoCircle x ξ (1 : Coord) =
      (2 * (1 / (1 + realCoord x ^ 2)))⁻¹ * ξ (1 : Coord) := by
  have h := push_eval intoCircle x ξ (1 : Coord)
  rw [into_deriv,map_smul,smul_eq_mul] at h
  rw [← h,inv_mul_cancel_left₀ (by positivity)]

lemma move_deriv (s : ℤˣ) (i : D01_02.Inclusion circle circle)
    (hi : ∀ x, i.f x = move s x) (x : circle) :
    mfderiv circle.model circle.model i.f x (1 : Coord) = (s : ℤ) • (1 : Coord) := by
  obtain ⟨_,he,_,_⟩ := angle_chart x
  let L : Coord →L[ℝ] ℝ := (s : ℤ) • coord0
  have h (v : Model circle) : i.f ((extChartAt circle.model x).symm v) = param (L v) := by
    rw [hi,congrFun he]
    exact (AddCircle.coe_zsmul (p := 2*π) (n := (s : ℤ)) (x := v (0 : Fin 1))).symm
  rw [to_circle_deriv (M := circle) (hr := Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩)
    i x L h L.differentiableAt, L.hasFDerivAt.fderiv]
  rfl

lemma signed_push {M : Manifold} (s : ℤˣ) (i : D01_02.Inclusion M M)
    (x : M) (v : Model M) (h : mfderiv M.model M.model i.f x v = (s : ℤ) • v)
    (ξ : Cotangent M x) : Excision.push i x ξ v = (s : ℤ) • ξ v := by
  have e := push_eval i x ξ v
  rw [h,map_zsmul] at e
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp_all; linarith

section Line
variable (M : Manifold)

def projector : DifferentialOperator (line M) (line M) 0 where
  act := LinearMap.id
  coeff _ _ _ _ := 1
  smooth _ _ _ _ _ _ := contMDiffOn_const
  formula _ _ hx s i := by
    simp [SymbolRules.jetZero hx.1.1,Matrix.one_apply]

lemma project_id (x : M) (v : (line M).fiber x) : (projector M).symbol x 0 v = v := by
  have hm : (projector M).symbolMatrix x 0 = 1 := by
    ext i j
    simp [DifferentialOperator.symbolMatrix,projector,Matrix.one_apply,
      apply_ite Complex.re,apply_ite Complex.im,apply_ite Complex.ofReal]
  simp [DifferentialOperator.symbol,hm]

def summand : Psi.Summand M where
  B := line M
  e := projector M
  point _ x := (project_id M x _).symm
  idem x _ := project_id M x _

variable {M}
def value (x : M) : (summand M).fiber x ≃ₗ[ℂ] ℂ where
  toFun v := (show Fin 1 → ℂ from v.val) 0
  invFun w := ⟨(fun _ : Fin 1 => w),sub_eq_zero.mpr (project_id M x _)⟩
  left_inv v := by
    apply Subtype.ext
    change (fun _ : Fin 1 => (show Fin 1 → ℂ from v.val) 0) = _
    funext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma value_project (x : M) (v : Fin 1 → ℂ) :
    value x ((summand M).project x v) = v 0 := congrFun (project_id M x v) 0

def times {N : Manifold} (x : M) (y : N) (c : ℂ) :
    (summand M).fiber x →ₗ[ℂ] (summand N).fiber y :=
  (value y).symm.toLinearMap.comp (c • (value x).toLinearMap)

@[simp] lemma value_times {N : Manifold} (x : M) (y : N) (c : ℂ) (v : (summand M).fiber x) :
    value y (times x y c v) = c * value x v := (value y).apply_symm_apply _

lemma times_bij {N : Manifold} (x : M) (y : N) {c : ℂ} (hc : c ≠ 0) :
    Function.Bijective (times x y c) := by
  constructor
  · intro v w h
    apply (value x).injective
    apply mul_left_cancel₀ hc
    rw [← value_times x y,← value_times x y,h]
  · intro w
    refine ⟨(value x).symm (c⁻¹ * value y w),(value y).injective ?_⟩
    rw [value_times,LinearEquiv.apply_symm_apply,mul_inv_cancel_left₀ hc]

variable [MulAction K.G M]
def onLine (b : BundleAction (G := K.G) K.G.model (line M)) :
    SummandAction (G := K.G) K.G.model (summand M) where
  act g x := ((b.act g x).comp ((summand M).fiber _).subtype).codRestrict _
    fun _ => sub_eq_zero.mpr (project_id M x _)
  unit s x := Subtype.ext (b.unit (fun y => (s y).val) x)
  mul s g h x := Subtype.ext (b.mul (fun y => (s y).val) g h x)
  regular u v w g x hu hv := by
    apply (b.regular u v w g x hu hv).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro p
    change (line M).coord u p.2 (b.act p.1 p.2 ((projector M).symbol _ 0 _)) = _
    rw [project_id]
    rfl

lemma value_move {x y : M} (e : x = y) (v : (summand M).fiber x) :
    value y (moveFiber (summand M) e v) = value x v := by subst y; rfl

end Line

section Scalar
variable {M : Manifold}

def multSym (b : ℝ → ∀ x : M, Cotangent M x → ℂ) (r : ℝ) :
    (summand M).Symb (summand M) := fun x ξ => times x x (b r x ξ)

lemma mult_cont (C : Set M) (b : ℝ → ∀ x : M, Cotangent M x → ℂ)
    (h : ∀ u, ContinuousOn (fun p : ℝ × M × ℝ × Model M =>
      b p.2.2.1 p.2.1 (cov u p.2.1 p.2.2.2))
      {p | p.2.1 ∈ chartDomain u ∧ Edge C p.2.1 p.2.2.1 (cov u p.2.1 p.2.2.2)}) :
    ContinuousSeam C (fun _ => multSym b) := by
  intro u v
  let w : Fin 1 → ℂ := v
  have hc : Continuous (fun c : ℂ => fun _ : Fin 1 => c * w 0) := by fun_prop
  apply (hc.comp_continuousOn (h u)).mono (fun p hp => ⟨hp.2.1.1.1,hp.2.2⟩) |>.congr
  intro p _
  change (fun _ : Fin 1 => b p.2.2.1 p.2.1 (cov u p.2.1 p.2.2.2) *
    value p.2.1 ((summand M).project p.2.1 w)) = _
  rw [value_project]
  rfl

def plain [MulAction K.G M] :
    SummandAction (G := K.G) K.G.model (summand M) :=
  onLine (K := K) (scalarAction (K := K) (fun _ _ => 1) contMDiff_const (fun _ => rfl)
    (fun _ _ _ => (one_mul _).symm))

variable [MulAction K.G M] [ContMDiffSMul K.G.model M.model ∞ K.G M]

lemma value_plain (g : K.G) (x : M) (v : (summand M).fiber (g⁻¹ • x)) :
    value x ((plain (K := K)).act g x v) = value _ v := by
  change (1 : ℂ) * value _ v = _
  rw [one_mul]

lemma mult_invariant (d : SummandAction (G := K.G) K.G.model (summand M))
    (w : K.G → M → ℂ)
    (hd : ∀ g x v, value x (d.act g x v) = w g x * value _ v)
    (b : ℝ → ∀ x : M, Cotangent M x → ℂ) (g : K.G) (x : M) (r : ℝ) (ξ : Cotangent M x)
    (he : w g x * b r (g⁻¹ • x) (Excision.push (backMap K.G.model g) x ξ) = b r x ξ) :
    symbolOrbit (plain (K := K)) d (multSym b r) g x ξ = multSym b r x ξ := by
  apply LinearMap.ext
  intro v
  apply (value x).injective
  unfold symbolOrbit multSym inverseAct
  erw [LinearMap.comp_apply,hd,LinearMap.comp_apply,value_times (g⁻¹ • x) (g⁻¹ • x),LinearMap.comp_apply,
    value_plain (K := K) g⁻¹ (g⁻¹ • x),value_move (x := x) (y := g⁻¹⁻¹ • g⁻¹ • x),← mul_assoc,he,value_times x x]
end Scalar

def closedScalar (r : ℝ) (z : circle) (ξ : Cotangent circle z) : ℂ :=
  edgeSymbol z r (ξ (1 : Coord))

lemma nonzero_eval {M : Manifold} (x : M) (k : Fin M.dim) (hs : ∀ i, i = k)
    (v : Tangent M x) (hv : chartBasis x x k = v) {ξ : Cotangent M x}
    (h : ξ ≠ 0) : ξ v ≠ 0 := by
  intro e
  apply h
  apply (chartBasis x x).ext
  intro i
  rw [hs i,hv,e]
  rfl

lemma circle_ne (x : circle) {ξ : Cotangent circle x} (h : ξ ≠ 0) :
    ξ (1 : Coord) ≠ 0 :=
  nonzero_eval x (0 : Fin 1) (fun i => Subsingleton.elim (show Fin 1 from i) 0)
    _ (circle_basis (mem_extChartAt_source x)) h

lemma circle_cont : ContinuousSeam ({(0 : Torus)} : Set circle) (fun _ => multSym closedScalar) := by
  apply mult_cont
  intro u
  let f := fun p : ℝ × circle × ℝ × Model circle =>
    edgeSymbol p.2.1 p.2.2.1 (p.2.2.2 (0 : Fin 1))
  have e (z : circle) (hz : z ∈ chartDomain u) (v : Model circle) :
      cov u z v (1 : Coord) = v (0 : Fin 1) := by
    rw [← circle_basis hz,cov,Module.Basis.constr_basis]
  refine ContinuousOn.congr (f := f) ?_ ?_
  swap
  · intro p hp
    dsimp only [closedScalar]
    rw [e _ hp.1]
  intro p hp
  apply edge_continuous (z := fun q : ℝ × circle × ℝ × Model circle => q.2.1)
    (r := fun q => q.2.2.1) (ξ := fun q => q.2.2.2 (0 : Fin 1))
  · exact continuous_snd.fst.continuousWithinAt
  · exact continuous_snd.snd.fst.continuousWithinAt
  · exact ((continuous_apply (0 : Fin 1)).comp continuous_snd.snd.snd).continuousWithinAt
  exact hp.2.2.2.imp_right fun h => by rw [← e _ hp.1 p.2.2.2]; exact circle_ne _ h

def closedSeam (ha : IsLocallyConstant a) :
    letI := action (K := K) a
    letI := smooth_action (K := K) a ha
    Seam (plain (K := K) (M := circle)) (onLine (K := K) (targetAction (K := K) a ha)) := by
  letI := action (K := K) a
  letI := smooth_action (K := K) a ha
  have inv (g : K.G) (z : circle) : g⁻¹ • z = move (a g) z := by
    change move (a g⁻¹) z = _
    rw [map_inv]
    rcases Int.units_eq_one_or (a g) with h|h <;> simp [h]
  refine ⟨{(0 : Torus)},isCompact_singleton,?_,multSym closedScalar,circle_cont,?_,?_,?_,?_⟩
  · rintro g _ rfl
    exact show (a g : ℤ) • (0 : Torus) = 0 from smul_zero _
  · intro x r ξ h
    apply times_bij
    exact edge_nonzero h.2.1 (h.2.2.imp_right (circle_ne x))
  · intro x r ξ _ c hc
    unfold multSym closedScalar edgeSymbol
    rw [LinearMap.smul_apply,smul_eq_mul,radial_ray _ _ _ hc]
  · intro x _ ξ
    simp [multSym,closedScalar,edgeSymbol,radial]
  · intro g x r ξ _
    apply mult_invariant (K := K) _ (fun g x => factor (a g) x) (fun _ _ _ => rfl)
    have d := move_deriv (a g) (backMap (M := circle) K.G.model g) (inv g) x
    have h := signed_push (a g) (backMap (M := circle) K.G.model g) x (1 : Coord) d ξ
    change factor (a g) x * edgeSymbol (g⁻¹ • x) r _ = _
    erw [h,inv]
    exact edge_flip (a g) x r _

lemma line_deriv (s : ℤˣ) (i : D01_02.Inclusion domain domain)
    (hi : ∀ x, realCoord (i.f x) = (s : ℤ) • realCoord x) (x : domain) :
    mfderiv domain.model domain.model i.f x (1 : Coord) = (s : ℤ) • (1 : Coord) := by
  let L : Coord →L[ℝ] Coord := (s : ℤ) • ContinuousLinearMap.id ℝ Coord
  have he : writtenInExtChartAt domain.model domain.model x i.f = ⇑L := by
    funext v k
    have hk : k = (0 : Fin 1) := Subsingleton.elim (show Fin 1 from k) 0
    subst k
    exact hi ((extChartAt domain.model x).symm v)
  have hd : Smooth domain domain i.f := i.smooth
  rw [mfderiv,ite_eq_left (show MDifferentiableAt domain.model domain.model i.f x from
    (show ContMDiff domain.model domain.model ∞ i.f from hd).mdifferentiable (by simp) _),he,
    show Set.range domain.model = Set.univ from Set.range_eq_univ.mpr fun v => ⟨⟨v,trivial⟩,rfl⟩,
    fderivWithin_univ,L.hasFDerivAt.fderiv]
  rfl

def localScalar (r : ℝ) (x : domain) (ξ : Cotangent domain x) :=
  (realCoord x : ℂ) + I * (radial r (ξ (1 : Coord)) : ℂ)

lemma match_scalar (x : domain) (r : ℝ) (ξ : Cotangent domain x) :
    closedScalar r (intoCircle.f x) (Excision.push intoCircle x ξ) =
      oddFrame (realCoord x) * localScalar r x ξ := by
  unfold closedScalar edgeSymbol
  rw [into_push,radial_ray _ _ _ (by positivity)]
  exact frame_symbol _ _

lemma domain_ne (x : domain) {ξ : Cotangent domain x} (h : ξ ≠ 0) :
    ξ (1 : Coord) ≠ 0 :=
  nonzero_eval x (0 : Fin 1) (fun i => Subsingleton.elim (show Fin 1 from i) 0)
    _ (domain_basis x x) h

def core := {x : domain | realCoord x = 0}

lemma domain_cont : ContinuousSeam core (fun _ => multSym localScalar) := by
  apply mult_cont
  intro u
  let f := fun p : ℝ × domain × ℝ × Model domain =>
    (realCoord p.2.1 : ℂ) + I * (radial p.2.2.1 (p.2.2.2 (0 : Fin 1)) : ℂ)
  have e (z : domain) (v : Model domain) : cov u z v (1 : Coord) = v (0 : Fin 1) := by
    rw [← domain_basis u z,cov,Module.Basis.constr_basis]
  refine ContinuousOn.congr (f := f) ?_ ?_
  · intro p hp
    have hy : ContinuousWithinAt (fun q : ℝ × domain × ℝ × Model domain =>
        radial q.2.2.1 (q.2.2.2 (0 : Fin 1))) Set.univ p :=
      radial_continuous (r := fun q : ℝ × domain × ℝ × Model domain => q.2.2.1) (ξ := fun q : ℝ × domain × ℝ × Model domain => q.2.2.2 (0 : Fin 1))
        continuous_snd.snd.fst.continuousWithinAt
        ((continuous_apply (0 : Fin 1)).comp continuous_snd.snd.snd).continuousWithinAt
        (hp.2.2.2.imp_right fun h => by rw [← e p.2.1 p.2.2.2]; exact domain_ne _ h)
    unfold f
    exact ((Complex.continuous_ofReal.comp (realCoord.continuous.comp continuous_snd.fst)).continuousWithinAt).add
      (continuousWithinAt_const.mul (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hy.mono (Set.subset_univ _))))
  intro p _
  dsimp only [localScalar]
  rw [e]

def odd (ha : IsLocallyConstant a) [MulAction K.G domain] :
    SummandAction (G := K.G) K.G.model (summand domain) := by
  apply onLine (K := K)
  refine scalarAction (K := K) (fun g _ => (a g : ℤ)) ?_
    (fun _ => by simp) (fun _ _ _ => by simp)
  intro p
  apply (contMDiffAt_const (c := ((a p.1 : ℤ) : ℂ))).congr_of_eventuallyEq
  filter_upwards [((ha.isOpen_fiber (a p.1)).preimage
    (show Continuous (Prod.fst : K.G × domain → K.G) from continuous_fst)).mem_nhds
      (show a p.1 = a p.1 from rfl)] with q hq
  exact congrArg (fun s : ℤˣ => ((s : ℤ) : ℂ)) (show a q.1 = a p.1 from hq)

lemma domain_inverse (hj : ∀ g x, j g x = (a g : ℤ) • x) (g : K.G) (x : domain) :
    letI := domainAction (K := K) j
    realCoord (g⁻¹ • x) = (a g : ℤ) • realCoord x := by
  change realCoord (realCoord.symm (j g⁻¹ (realCoord x))) = _
  rw [realCoord.apply_symm_apply,hj,map_inv]
  rcases Int.units_eq_one_or (a g) with e|e <;> simp [e]

def localSeam (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    letI := domainAction (K := K) j
    letI := domain_smooth (K := K) a j ha hj
    Seam (plain (K := K) (M := domain)) (odd (K := K) a ha) := by
  letI := domainAction (K := K) j
  letI := domain_smooth (K := K) a j ha hj
  refine ⟨core,?_,?_,multSym localScalar,domain_cont,?_,?_,?_,?_⟩
  · have h : core = {realCoord.symm 0} := by
      ext x
      exact realCoord.eq_symm_apply.symm
    rw [h]
    exact isCompact_singleton
  · intro g x hx
    change realCoord x = 0 at hx
    change realCoord (realCoord.symm (j g (realCoord x))) = 0
    rw [realCoord.apply_symm_apply,hx,map_zero]
  · intro x r ξ h
    apply times_bij
    intro he
    obtain ⟨hx,hy⟩ := (symbol_zero _ _).mp (show
        symbol (inclusion (realCoord x)) (radial r (ξ (1 : Coord))) = 0 by
      rw [frame_symbol]
      exact mul_eq_zero_of_right _ he)
    have h0 : realCoord x = 0 := inclusion_injective (hx.trans (by simp [inclusion]))
    have hr := h.2.1.resolve_right (fun hn => hn h0)
    have hn := radial_norm r _ (domain_ne x (h.2.2.resolve_left (by simp [hr])))
    rw [hy,hr] at hn
    simp at hn
  · intro x r ξ _ c hc
    unfold multSym localScalar
    rw [LinearMap.smul_apply,smul_eq_mul,radial_ray _ _ _ hc]
  · intro x _ ξ
    simp [multSym,localScalar,radial]
  · intro g x r ξ _
    apply mult_invariant (K := K) _ (fun g _ => (a g : ℤ)) (fun _ _ _ => rfl)
    have e := domain_inverse (K := K) a j hj g
    have d := line_deriv (a g) (backMap (M := domain) K.G.model g) e x
    have h := signed_push (a g) (backMap (M := domain) K.G.model g) x (1 : Coord) d ξ
    unfold localScalar
    erw [h,e]
    rcases Int.units_eq_one_or (a g) with he|he <;> simp [he,radial]; ring

section Along
variable [MulAction K.G domain] [MulAction K.G circle]
    (b : SummandAction (G := K.G) K.G.model (summand domain))
    (d : SummandAction (G := K.G) K.G.model (summand circle))

def alongLine (hi : ∀ (g : K.G) x, intoCircle.f (g • x) = g • intoCircle.f x)
    (u : K.G → domain → ℂ) (v : K.G → circle → ℂ)
    (hb : ∀ g x w, value x (b.act g x w) = u g x * value _ w)
    (hd : ∀ g x w, value x (d.act g x w) = v g x * value _ w)
    (c : domain → ℂ) (hc : Continuous c)
    (he : ∀ g x, c x * u g x = v g (intoCircle.f x) * c (g⁻¹ • x)) :
    Along intoCircle Set.univ b d where
  f x := times x (intoCircle.f x) (c x)
  continuous i l w := by
    let y : Fin 1 → ℂ := w
    apply (show Continuous (fun x : domain => fun _ : Fin 1 => c x * y 0) by fun_prop).continuousOn.congr
    intro x _
    change (fun _ : Fin 1 => c x * value x ((summand domain).project x y)) = _
    rw [value_project]
  equiv g x _ s t h := by
    apply (value _).injective
    have e : value (g⁻¹ • intoCircle.f x) (t _) = c (g⁻¹ • x) * value _ (s (g⁻¹ • x)) := by
      rw [← hi,h _ trivial,value_times]
    rw [value_times,hb,hd,e,← mul_assoc,← mul_assoc,he]

end Along

def extension (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    letI := domainAction (K := K) j
    letI := domain_smooth (K := K) a j ha hj
    letI := action (K := K) a
    letI := smooth_action (K := K) a ha
    Extension intoCircle (localSeam (K := K) a j ha hj) (closedSeam (K := K) a ha) := by
  letI := domainAction (K := K) j
  letI := domain_smooth (K := K) a j ha hj
  letI := action (K := K) a
  letI := smooth_action (K := K) a ha
  have hi := into_equivariant (K := K) a j hj
  let src := alongLine (K := K) plain plain hi (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => 1) continuous_const (fun _ _ => rfl)
  have he (g : K.G) (x : domain) :
      oddFrame (realCoord x) * (a g : ℤ) =
        factor (a g) (intoCircle.f x) * oddFrame (realCoord (g⁻¹ • x)) := by
    rw [domain_inverse (K := K) a j hj]
    change _ = factor (a g) (inclusion (realCoord x)) * _
    rw [frame_equivariant,zsmul_eq_mul,mul_comm]
  let dst := alongLine (K := K) (odd (K := K) a ha) (onLine (K := K) (targetAction (K := K) a ha))
    hi (fun g _ => (a g : ℤ)) (fun g x => factor (a g) x) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x => oddFrame (realCoord x)) (frame_smooth.continuous.comp realCoord.continuous) he
  let back := fun x : domain => times (intoCircle.f x) x 1
  have zeroKer (x : domain) (w : LinearMap.ker (back x)) : w.val = 0 :=
    (times_bij (intoCircle.f x) x one_ne_zero).1 (w.property.trans (map_zero (back x)).symm)
  refine {
    W := Set.univ
    opened := isOpen_univ
    stable := fun _ _ _ => trivial
    core := Set.subset_univ _
    image := ?_
    src := src
    dst := dst
    back := back
    retract := ?_
    continuous := ?_
    equiv := ?_
    extra := fun _ => 0
    regular := ?_
    intertwine := ?_
    target := ?_
    block := ?_ }
  · change ({(0 : Torus)} : Set circle) = intoCircle.f '' core
    have e (x : domain) (hx : x ∈ core) : intoCircle.f x = (0 : Torus) := by
      change realCoord x = 0 at hx
      change inclusion (realCoord x) = _
      simp [hx,inclusion]
    exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr
      ⟨realCoord.symm 0,realCoord.apply_symm_apply _,e _ (realCoord.apply_symm_apply _)⟩)
      (by rintro _ ⟨x,hx,rfl⟩; exact e _ hx)
  · intro x _ v
    apply (value x).injective
    change value x (times _ x 1 (times x (intoCircle.f x) 1 v)) = _
    rw [value_times,value_times,one_mul,one_mul]
  · intro u v w
    let y : Fin 1 → ℂ := w
    apply (continuousOn_const (c := fun _ : Fin 1 => (1 : ℂ) * y 0)).congr
    intro x _
    change (fun _ : Fin 1 => (1 : ℂ) * value (intoCircle.f x)
      ((summand circle).project _ y)) = _
    rw [value_project]
  · intro g x _ t s h
    apply (value x).injective
    change value x (times _ x 1 ((plain (K := K)).act g (intoCircle.f x) (t _))) =
      value x ((plain (K := K)).act g x (s _))
    rw [value_times,value_plain (K := K),value_plain (K := K),h _ trivial]
    unfold back
    rw [value_times,hi]
  · intro u v w
    exact continuousOn_const
  · intro g x _ t s h
    have h0 : s (g⁻¹ • intoCircle.f x) = 0 := by rw [← hi,h _ trivial,LinearMap.zero_apply]
    rw [h0,map_zero,LinearMap.zero_apply]
  · intro x _
    have hb : Function.Bijective (dst.f x) :=
      times_bij x (intoCircle.f x) (frame_ne _)
    constructor
    · rintro ⟨v,w⟩ ⟨v',w'⟩ h
      simp only [LinearMap.zero_apply,add_zero] at h
      exact Prod.ext (hb.1 h) (Subtype.ext ((zeroKer x w).trans (zeroKer x w').symm))
    intro y
    obtain ⟨v,hv⟩ := hb.2 y
    exact ⟨⟨v,0⟩,by simp [hv]⟩
  · intro x _ r ξ _ v w
    rw [zeroKer,add_zero,map_zero,add_zero]
    apply (value _).injective
    change value _ (times _ _ (closedScalar r (intoCircle.f x) (Excision.push intoCircle x ξ))
      (times x (intoCircle.f x) 1 v)) =
      value _ (times x (intoCircle.f x) (oddFrame (realCoord x)) (times x x (localScalar r x ξ) v))
    rw [value_times,value_times,value_times,value_times,one_mul,match_scalar,mul_assoc]

open Vertical
abbrev Subset1 := Finset (Fin 1)

lemma subsets (s : Subset1) : s = ∅ ∨ s = {0} := by
  by_cases h : 0 ∈ s
  · right; ext i; rw [Subsingleton.elim i 0]; simp [h]
  left; ext i; rw [Subsingleton.elim i 0]; simp [h]

lemma twice : Function.Involutive (grading 1) := by
  intro v
  ext s
  rw [BottKoszul.grade_val,BottKoszul.grade_val]
  rcases subsets s with rfl|rfl <;> simp

def parityIso : Fiber 1 ≃ₗᵢ[ℂ] Fiber 1 where
  toFun := grading 1
  invFun := grading 1
  left_inv := twice
  right_inv := twice
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' v := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [BottKoszul.grade_val]

def parityAction : Equivariant.Action ℤˣ (Fiber 1) where
  toFun s := if s = 1 then 1 else parityIso
  map_one' := by simp
  map_mul' g h := by
    have hs : parityIso * parityIso = 1 := LinearIsometryEquiv.ext twice
    rcases Int.units_eq_one_or g with rfl|rfl <;>
      rcases Int.units_eq_one_or h with rfl|rfl <;> simp [hs]

def entry (s : Subset1) (x : domain) : (summand domain).fiber x →ₗ[ℂ] Fiber 1 :=
  (value x).toLinearMap.smulRight (EuclideanSpace.single s 1)

lemma entry_apply (s : Subset1) (x : domain) (v : (summand domain).fiber x) :
    entry s x v = value x v • EuclideanSpace.single s 1 := rfl

lemma grade_single (s : Subset1) :
    grading 1 (EuclideanSpace.single s 1) = (-1 : ℂ)^s.card • EuclideanSpace.single s 1 := by
  ext i
  rw [BottKoszul.grade_val]
  by_cases h : i = s <;> simp [h,PiLp.single_apply]

lemma frame_entry (s : Subset1) : frame (summand domain) (entry s) ((-1 : ℂ) ^ s.card) := by
  have recover (w : Fiber 1) (hw : grading 1 w = (-1 : ℂ)^s.card • w) :
      w s • EuclideanSpace.single s (1 : ℂ) = w := by
    ext i
    by_cases h : i = s
    · simp [h]
    have hn : (-1 : ℂ)^i.card ≠ (-1 : ℂ)^s.card := by
      rcases subsets i with rfl|rfl <;> rcases subsets s with rfl|rfl <;> norm_num at *
    have he : (-1 : ℂ)^i.card * w i = (-1 : ℂ)^s.card * w i := by
      rw [← BottKoszul.grade_val,hw]; rfl
    have hz := (mul_eq_mul_right_iff.mp he).resolve_left hn
    simp [hz,h]
  refine ⟨fun x => ⟨?_,?_⟩,?_,?_⟩
  · intro v w he
    have h := congrArg (fun z : Fiber 1 => z s) he
    apply (value x).injective
    simpa [entry_apply,PiLp.single_apply] using h
  · ext w
    constructor
    · rintro ⟨v,rfl⟩
      change grading 1 _ = _
      rw [entry_apply,map_smul,grade_single,smul_comm]
    intro h
    refine ⟨(value x).symm (w s),?_⟩
    rw [entry_apply,LinearEquiv.apply_symm_apply,recover w h]
  · intro u v
    let y : Fin 1 → ℂ := v
    apply (continuousOn_const (c := y 0 • EuclideanSpace.single s (1 : ℂ))).congr
    intro x _
    dsimp only [entry_apply]
    change value x ((summand domain).project x y) • _ = _
    rw [value_project]
  · intro w hw
    refine ⟨fun x => (value x).symm (w s),fun x => ?_,fun _ => continuousOn_const⟩
    rw [entry_apply,LinearEquiv.apply_symm_apply,recover w hw]

lemma parity_cov (s : ℤˣ) (x y : ℝ) (w : Fiber 1) :
    parityAction s (bott basis x y w) =
      bott basis ((s : ℤ) • x) ((s : ℤ) • y) (parityAction s w) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simp
  change grading 1 (bott basis x y w) = bott basis ((-1 : ℤ) • x) ((-1 : ℤ) • y) (grading 1 w)
  erw [BottKoszul.oddSymbol]
  simp [bott,add_comm]

lemma parity_even (s : ℤˣ) : parityAction s (EuclideanSpace.single ∅ 1) =
    EuclideanSpace.single ∅ 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simp
  change grading 1 _ = _
  rw [grade_single]
  simp

lemma parity_odd (s : ℤˣ) : parityAction s (EuclideanSpace.single {0} 1) =
    ((s : ℤ) : ℂ) • EuclideanSpace.single {0} 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simp
  change grading 1 _ = _
  rw [grade_single]
  simp

lemma local_bott (x : domain) (r η : ℝ) (v : (summand domain).fiber x) :
    let ξ : Cotangent domain x := (metricDual ℝ η).toLinearMap.comp
      (mfderiv domain.model 𝓘(ℝ,ℝ) realCoord x).toLinearMap
    entry {0} x (multSym localScalar r x ξ v) =
      bott basis (realCoord x) (radial r η) (entry ∅ x v) := by
  intro ξ
  have hx : ξ (1 : Coord) = η := by
    change Inner.inner ℝ η (mfderiv domain.model 𝓘(ℝ,ℝ) realCoord x (1 : Coord)) = _
    rw [domain_deriv,Real.inner_apply]
    simp
  unfold multSym
  rw [entry_apply,value_times,entry_apply,map_smul]
  erw [extensionResult.1,
    show basis.repr (realCoord x) 0 = realCoord x from OrthonormalBasis.singleton_repr _ _,
    show basis.repr (radial r η) 0 = radial r η from OrthonormalBasis.singleton_repr _ _]
  unfold localScalar
  rw [hx]
  ext i
  by_cases hi : i = {0} <;> simp [hi,mul_comm]

lemma local_model (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    letI := domainAction (K := K) j
    letI := domain_smooth (K := K) a j ha hj
    traceModel basis (K := K) j (localSeam (K := K) a j ha hj) := by
  let := domainAction (K := K) j
  let := domain_smooth (K := K) a j ha hj
  refine ⟨realCoord,entry ∅,entry {0},parityAction.comp a,?_,?_,?_,fun g => parity_even (a g),
    ?_,?_,?_,rfl,fun x r η _ => local_bott x r η⟩
  · exact fun g x => realCoord.apply_symm_apply _
  · simpa using frame_entry ∅
  · simpa using frame_entry {0}
  · intro g x y w
    rw [hj,hj]
    exact parity_cov (a g) x y w
  · intro g x v
    change entry ∅ x ((plain (K := K)).act g x v) = parityAction (a g) (entry ∅ _ v)
    rw [entry_apply,value_plain (K := K),entry_apply,map_smul,parity_even]
  · intro g x v
    change entry {0} x ((odd (K := K) a ha).act g x v) = parityAction (a g) (entry {0} _ v)
    rw [entry_apply,entry_apply,map_smul,parity_odd,smul_comm]
    change (((a g : ℤ) : ℂ) * value _ v) • _ = _
    rw [mul_smul]

lemma trace_of_closed (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x)
    (k : K.G → ℂ → ℤ)
    (hk : letI := action (K := K) a
          letI := smooth_action (K := K) a ha
          ClosedValue (closedSeam (K := K) a ha) k) :
    D01_03.BottTrace K j (char k) := by
  let := domainAction (K := K) j
  let := domain_smooth (K := K) a j ha hj
  let := action (K := K) a
  let := smooth_action (K := K) a ha
  let p := localSeam (K := K) a j ha hj
  have hp : Relative.Path p p :=
    ⟨_,p.compact,p.stable,Subset.rfl,Subset.rfl,fun _ => p,p.continuous,
      fun _ _ => Subset.rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  exact ⟨1,basis,domain,_,_,_,_,_,_,p,local_model (K := K) a j ha hj,k,
    ⟨p,hp,circle,_,_,circle_closed,intoCircle,into_equivariant (K := K) a j hj,_,_,_,_,
      closedSeam (K := K) a ha,⟨extension (K := K) a j ha hj⟩,hk⟩,fun _ => rfl⟩

/-- One regular realization on the same smooth sections is enough, with
no isometry required between its norm and the Sobolev norm. -/
lemma closed_of_model {M : Manifold} [MulAction K.G M]
    [ContMDiffSMul K.G.model M.model ∞ K.G M]
    {D T : Psi.Summand M} {b : SummandAction (G := K.G) K.G.model D}
    {d : SummandAction (G := K.G) K.G.model T}
    (hm : Closed M) (q : Seam b d)
    {P : D.Op T} (hP : Psi.Summand.Principal 0 P (q.s 1))
    {A : Op} (m : RegularModel (X := D.sections) (Y := T.sections) (E := H) (F := H) K.G P A)
    (hs : Translates b m.src) (ht : Translates d m.dst) :
    ClosedValue q (index m.A m.B A m.fred m.inter) := by
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  obtain ⟨_,_,models⟩ := invariantModels (G := K.G) K.G.model hm
  obtain ⟨X⟩ := models D b
  obtain ⟨Y⟩ := models T d
  have ex (g : K.G) (s : D.sections) : X.rep g s = m.src g s :=
    Subtype.ext (Subtype.ext (funext fun x => (X.translates g s x).trans (hs g s x).symm))
  have ey (g : K.G) (s : T.sections) : Y.rep g s = m.dst g s :=
    Subtype.ext (Subtype.ext (funext fun x => (Y.translates g s x).trans (ht g s x).symm))
  obtain ⟨l,eq⟩ := liftSpecified X Y hm (p := q) hP
    (fun g s => by rw [ex,ey,m.commutes])
  have h : l.value = index m.A m.B A m.fred m.inter := by
    apply smoothTransferUnbundled l.model m LinearMap.id LinearMap.id LinearMap.id LinearMap.id
    · intro x; simp [eq]
    · intro x; simp [eq]
    · intro g x; simp [l.src,ex]
    · intro g x; simp [l.dst,ey]
    · exact fun _ _ => rfl
    · intro y; simp
    · exact fun _ _ => rfl
    · intro y; simp
  rw [← h]
  obtain ⟨C,B,f,_,_,hf,hr⟩ := hP
  exact ⟨q,⟨_,q.compact,q.stable,Subset.rfl,Subset.rfl,fun _ => q,q.continuous,
    fun _ _ => Subset.rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩,⟨C,f,hf.1,hr⟩,l.computes perturbation hm⟩

theorem exists_trace (ha : IsLocallyConstant a) (hj : ∀ g x, j g x = (a g : ℤ) • x) :
    ∃ k, D01_03.BottTrace K j (char k) := by
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  let := action (K := K) a
  let := smooth_action (K := K) a ha
  obtain ⟨k,hk,_⟩ := closedValue circle_closed (closedSeam (K := K) a ha)
  exact ⟨k,trace_of_closed (K := K) a j ha hj k hk⟩

namespace Fourier
open MeasureTheory
abbrev S := (summand circle).sections

def scalar (s : S) (z : Torus) : ℂ := (show Fin 1 → ℂ from s.val.val z) 0

lemma scalar_smooth (s : S) : ContMDiff circle.model 𝓘(ℝ,ℂ) ∞
    (show circle → ℂ from scalar s) := by
  rw [← contMDiffOn_univ]
  have h := s.val.property (param 0) (0 : Fin 1)
  exact h.mono (fun _ _ => ⟨trivial,trivial⟩)

lemma scalar_angle (s : S) : ContDiff ℝ ∞ (fun θ : ℝ => scalar s (↑θ)) :=
  contMDiff_iff_contDiff.mp ((scalar_smooth s).comp smooth_param)

def read : S →ₗ[ℂ] C(Torus,ℂ) where
  toFun s := ⟨scalar s,(scalar_smooth s).continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def write (f : Torus → ℂ) (h : ContDiff ℝ ∞ (fun θ : ℝ => f (↑θ))) : S :=
  ⟨⟨fun z (_ : Fin 1) => f z,fun _ _ => (smooth_periodic f h).contMDiffOn⟩,sub_eq_zero.mpr rfl⟩

lemma read_inj : Function.Injective read := by
  intro s t h
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change (show Fin 1 → ℂ from s.val.val z) = _
  funext k
  rw [Subsingleton.elim k 0]
  exact DFunLike.congr_fun h z

abbrev μ := AddCircle.haarAddCircle (T := 2*π)
def coeff : S →ₗ[ℂ] H :=
  (fourierBasis (T := 2*π)).repr.toLinearEquiv.toLinearMap.comp
    ((ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp read)

lemma coeff_apply (s : S) (n : ℤ) : coeff s n = fourierCoeff (read s) n := by
  exact (fourierBasis_repr (ContinuousMap.toLp 2 μ ℂ (read s)) n).trans
    (fourierCoeff_toLp _ _)

lemma coeff_inj : Function.Injective coeff :=
  fourierBasis.repr.injective.comp ((ContinuousMap.toLp_injective μ).comp read_inj)

def Rapid (u : ℤ → ℂ) : Prop := ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℤ, ‖n‖ ^ k * ‖u n‖ ≤ C

def diffFn (s : S) (z : Torus) := deriv (fun t : ℝ => scalar s (z + ↑t)) 0

lemma diff_angle (s : S) :
    (fun θ : ℝ => diffFn s (↑θ)) = deriv (fun θ : ℝ => scalar s (↑θ)) := by
  funext θ
  change deriv (fun t : ℝ => scalar s (↑(θ + t) : Torus)) 0 = _
  simpa using deriv_comp_const_add (fun x : ℝ => scalar s (↑x)) θ 0

def diff (s : S) : S := write (diffFn s) (by
  rw [diff_angle]
  exact (contDiff_infty_iff_deriv.mp (scalar_angle s)).2)

lemma interval_coeff (s : S) (n : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 2*π by positivity) (fun θ => scalar s (↑θ)) n =
      coeff s n := by
  rw [coeff_apply,fourierCoeffOn_eq_integral,fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add,sub_zero]
  have hh : (fun x : ℝ => @fourier (2*π-0) (-n) x) = (fun x : ℝ => @fourier (2*π) (-n) x) :=
    congrArg (fun t : ℝ => fun x : ℝ => @fourier t (-n) x) (sub_zero _)
  simp_rw [congrFun hh]
  rfl

lemma diff_weight (s : S) (n : ℤ) (hn : n ≠ 0) :
    ‖n‖ * ‖coeff s n‖ = ‖coeff (diff s) n‖ := by
  have h := fourierCoeffOn_of_hasDerivAt (show (0:ℝ) < 2*π by positivity)
    (f := fun θ => scalar s (↑θ)) (f' := fun θ => scalar (diff s) (↑θ)) hn
    (fun x _ => by
      change HasDerivAt _ (diffFn s (↑x)) x
      rw [congrFun (diff_angle s) x]
      exact ((scalar_angle s).differentiable (by simp) x).hasDerivAt)
    ((scalar_angle (diff s)).continuous.intervalIntegrable _ _)
  rw [interval_coeff,interval_coeff,AddCircle.coe_period,AddCircle.coe_zero] at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : I * (n : ℂ) * coeff s n = coeff (diff s) n := by
    rw [h,AddCircle.coe_zero,sub_self,mul_zero,zero_sub]
    push_cast
    field_simp
    simp
  simpa [norm_mul,Int.norm_eq_abs] using congrArg norm e

lemma coeff_rapid (s : S) : Rapid (coeff s) := by
  intro k
  induction k generalizing s with
  | zero =>
    refine ⟨‖coeff s‖,fun n => ?_⟩
    rw [pow_zero,one_mul]
    exact lp.norm_apply_le_norm (by norm_num) _ _
  | succ k ih =>
    obtain ⟨C,h⟩ := ih (diff s)
    refine ⟨max 0 C,fun n => ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    rw [pow_succ,mul_assoc,diff_weight s n hn]
    exact (h n).trans (le_max_right _ _)

lemma rapid_sum {u : ℤ → ℂ} (h : Rapid u) : Summable u := by
  obtain ⟨C,hc⟩ := h 2
  have hs := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_right C
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
  have hp : 0 < (n : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
  simpa [Int.norm_eq_abs,sq_abs] using hc n

lemma reconstruct (s : S) (z : Torus) : series (coeff s) z = scalar s z := by
  have he : (fun n => coeff s n) = fourierCoeff (read s) := funext (coeff_apply s)
  have h : Summable (fourierCoeff (read s)) := he ▸ rapid_sum (coeff_rapid s)
  unfold series
  simp_rw [coeff_apply]
  exact (has_pointwise_sum_fourier_series_of_summable h z).tsum_eq

def freq (u : ℤ → ℂ) (n : ℤ) := u n * (I * (n : ℂ))
def expansion (u : ℤ → ℂ) (θ : ℝ) := ∑' n, u n * fourier n (θ : Torus)

lemma rapid_freq {u : ℤ → ℂ} (h : Rapid u) : Rapid (freq u) := by
  intro k
  obtain ⟨C,hC⟩ := h (k+1)
  refine ⟨C,fun n => ?_⟩
  simp only [freq,norm_mul,norm_I,one_mul,Complex.norm_intCast]
  rw [← Int.norm_eq_abs,mul_comm ‖u n‖,← mul_assoc,← pow_succ]
  exact hC n

lemma expansion_deriv {u : ℤ → ℂ} (h : Rapid u) (θ : ℝ) :
    HasDerivAt (expansion u) (expansion (freq u) θ) θ := by
  let g := fun (n : ℤ) (t : ℝ) => u n * fourier n (t : Torus)
  let d := fun (n : ℤ) (t : ℝ) => freq u n * fourier n (t : Torus)
  apply hasDerivAt_tsum (g := g) (g' := d) (y₀ := 0) (rapid_sum (rapid_freq h)).norm
  · intro n t
    have he : (2 * (π : ℂ) * I * (n : ℂ) / ((2*π : ℝ) : ℂ)) = I * n := by
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    have ht := (hasDerivAt_fourier (2*π) n t).const_mul (u n)
    rw [he] at ht
    simpa only [g,d,freq,mul_assoc] using ht
  · intro n t
    change ‖freq u n * fourier n (t : Torus)‖ ≤ ‖freq u n‖
    rw [norm_mul,show ‖fourier n (t : Torus)‖ = 1 from Circle.norm_coe _,mul_one]
  exact Summable.of_norm_bounded (rapid_sum h).norm fun n => by simp [g,norm_mul,fourier_apply]

lemma expansion_smooth {u : ℤ → ℂ} (h : Rapid u) : ContDiff ℝ ∞ (expansion u) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing u with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (expansion_deriv h t).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (expansion_deriv h t).differentiableAt,by simp,?_⟩
    rw [show deriv (expansion u) = expansion (freq u) from funext fun t =>
      (expansion_deriv h t).deriv]
    exact ih (rapid_freq h)

def synthesize (u : H) (hu : Rapid u) : S :=
  write (series u) (expansion_smooth hu)

lemma coeff_synthesize (u : H) (hu : Rapid u) : coeff (synthesize u hu) = u := by
  have hs : Summable (fun n : ℤ => u n • (fourier n : C(Torus,ℂ))) := by
    apply Summable.of_norm_bounded (rapid_sum hu).norm
    intro n
    rw [norm_smul,fourier_norm,mul_one]
  have he : HasSum (fun n => u n • (fourier n : C(Torus,ℂ))) (read (synthesize u hu)) := by
    have e : (∑' n, u n • (fourier n : C(Torus,ℂ))) = read (synthesize u hu) := by
      ext z
      exact ((ContinuousMap.evalCLM ℂ z).hasSum hs.hasSum).tsum_eq.symm
    exact e ▸ hs.hasSum
  have h1 := (ContinuousMap.toLp 2 μ ℂ).hasSum he
  have h2 := (fourierBasis (T := 2*π)).hasSum_repr_symm u
  simp only [map_smul] at h1
  rw [coe_fourierBasis] at h2
  exact fourierBasis.repr.eq_symm_apply.mp (h1.unique h2)

lemma range_iff (u : H) : u ∈ LinearMap.range coeff ↔ Rapid u := by
  constructor
  · rintro ⟨s,rfl⟩
    exact coeff_rapid s
  exact fun h => ⟨_,coeff_synthesize u h⟩

lemma coeff_dense : DenseRange coeff := by
  intro u
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) u)
  apply Filter.Eventually.of_forall
  intro t
  apply (LinearMap.range coeff).sum_mem
  intro i _
  apply (range_iff _).mpr
  intro k
  refine ⟨‖i‖^k * ‖u i‖,fun n => ?_⟩
  by_cases h : n = i
  · subst n; simp
  simp [lp.single_apply,Pi.single_apply,h]
  positivity

lemma rapid_change {u v : H} (hu : Rapid u)
    (h : ∀ n : ℤ, 2 ≤ ‖n‖ → ∃ m : ℤ, ‖n‖ ≤ 2 * ‖m‖ ∧ ‖v n‖ = ‖u m‖) :
    Rapid v := by
  intro k
  obtain ⟨C,hc⟩ := hu k
  refine ⟨max (2^k * ‖v‖) (2^k * C),fun n => ?_⟩
  rcases le_total ‖n‖ 2 with hn|hn
  · exact le_max_of_le_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn _)
      (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (by positivity))
  obtain ⟨m,hm,e⟩ := h n hn
  apply le_max_of_le_right
  rw [e]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm k)
    (norm_nonneg (u m))).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc m) (by positivity)

open private A R T aapply rapply tapply intertwine fred count noCoker charts modes from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignBlock

lemma shift_est (n m : ℤ) (h : ‖n - m‖ ≤ 1) (hn : 2 ≤ ‖n‖) : ‖n‖ ≤ 2 * ‖m‖ := by
  linarith [norm_sub_norm_le n m]

lemma rapid_A (u : H) : Rapid (A u) ↔ Rapid u := by
  constructor
  · intro hu
    apply rapid_change hu
    intro n hn
    have h : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1 := by
      refine ⟨?_,?_,?_⟩ <;> intro e <;> simp [e] at hn <;> linarith
    by_cases hneg : n < 0
    · exact ⟨n,by linarith,by simp [aapply,hneg,h.1,h.2.2]⟩
    refine ⟨n-1,shift_est _ _ (by simp) hn,?_⟩
    rw [aapply,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    simp
  intro hu
  apply rapid_change hu
  intro n hn
  have h : n ≠ 0 ∧ n ≠ -1 := by
    constructor <;> intro e <;> simp [e] at hn <;> linarith
  by_cases hneg : n < 0
  · exact ⟨n,by linarith,by simp [aapply,hneg,h.1,h.2]⟩
  exact ⟨n+1,shift_est _ _ (by simp) hn,by simp [aapply,hneg,h.1,h.2]⟩

def operator : S →ₗ[ℂ] S where
  toFun s := synthesize (A (coeff s)) ((rapid_A _).mpr (coeff_rapid s))
  map_add' x y := by
    apply coeff_inj
    rw [coeff_synthesize,map_add coeff (synthesize _ _) _,coeff_synthesize,coeff_synthesize,map_add,map_add]
  map_smul' c x := by
    apply coeff_inj
    rw [coeff_synthesize,map_smul coeff _ (synthesize _ _),coeff_synthesize,map_smul,map_smul]
    rfl

lemma coeff_op (s : S) : coeff (operator s) = A (coeff s) := coeff_synthesize _ ((rapid_A _).mpr (coeff_rapid s))

lemma source_rapid (s : ℤˣ) (u : H) (hu : Rapid u) : Rapid (R s u) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa using hu
  apply rapid_change hu
  exact fun n hn => ⟨-n,by rw [norm_neg]; linarith,by rw [rapply]⟩

lemma target_rapid (s : ℤˣ) (u : H) (hu : Rapid u) : Rapid (T s u) := by
  rcases Int.units_eq_one_or s with rfl|rfl
  · simpa using hu
  apply rapid_change hu
  intro n hn
  refine ⟨-n-1,?_,by rw [tapply,norm_neg]⟩
  simpa only [norm_neg] using shift_est (-n) (-n-1) (by simp) (by rwa [norm_neg])

lemma coeff_eq_of_series {s : S} {u : H} (hu : Rapid u)
    (he : ∀ z, scalar s z = series u z) : coeff s = u := by
  have e : s = synthesize u hu := read_inj (ContinuousMap.ext he)
  rw [e,coeff_synthesize]

lemma coeff_source (g : ℤˣ) (s t : S)
    (he : ∀ z, scalar t z = scalar s ((g : ℤ) • z)) :
    coeff t = R g (coeff s) := by
  refine coeff_eq_of_series (source_rapid g _ (coeff_rapid s)) (fun z => ?_)
  rw [he,(reflect_series (R := R) (T := T) (fun u n => ⟨rapply u n,tapply u n⟩) g (coeff s) z).1,
    reconstruct]

lemma coeff_target (g : ℤˣ) (s t : S)
    (he : ∀ z, scalar t z = factor g z * scalar s ((g : ℤ) • z)) :
    coeff t = T g (coeff s) := by
  refine coeff_eq_of_series (target_rapid g _ (coeff_rapid s)) (fun z => ?_)
  rw [he,(reflect_series (R := R) (T := T) (fun u n => ⟨rapply u n,tapply u n⟩) g (coeff s) z).2,
    reconstruct]

def Classical : Prop :=
  Psi.Summand.Principal 0 (D := summand circle) (T := summand circle) operator
    (multSym closedScalar 1)

lemma scalar_translate [MulAction K.G circle] (b : SummandAction (G := K.G) K.G.model (summand circle))
    (r : Representation ℂ K.G S) (hr : Translates b r) (s : S) (g : K.G) (z : circle) :
    scalar (r g s) z = value z (b.act g z ((summand circle).project _ (s.val.val (g⁻¹ • z)))) :=
  congrFun (show (show Fin 1 → ℂ from (r g s).val.val z) = _ from hr g s z) 0

theorem unit_value (ha : IsLocallyConstant a) (hp : Classical) :
    letI := action (K := K) a
    letI := smooth_action (K := K) a ha
    ClosedValue (closedSeam (K := K) a ha) (unitIndex K.G) := by
  let : ContMDiffMul K.G.model ∞ K.G := { contMDiff_mul := K.mul }
  let : LieGroup K.G.model ∞ K.G := { contMDiff_inv := K.inv }
  letI := action (K := K) a
  letI := smooth_action (K := K) a ha
  let b := plain (M := circle) (K := K)
  let d := onLine (K := K) (targetAction (K := K) a ha)
  have hinv (g : K.G) (z : circle) : g⁻¹ • z = move (a g) z := by
    change move (a g⁻¹) z = _
    rw [map_inv]
    rcases Int.units_eq_one_or (a g) with h|h <;> simp [h]
  have hb (g : K.G) (s : S) : coeff (b.rep g s) = R (a g) (coeff s) := by
    apply coeff_source
    intro z
    rw [scalar_translate (K := K) b b.rep (fun _ _ _ => rfl) s g (show circle from z)]
    erw [value_plain (K := K) g (show circle from z),value_project (M := circle)]
    exact congrArg (scalar s) (hinv g z)
  have hd (g : K.G) (s : S) : coeff (d.rep g s) = T (a g) (coeff s) := by
    apply coeff_target
    intro z
    rw [scalar_translate (K := K) d d.rep (fun _ _ _ => rfl) s g (show circle from z)]
    let x : circle := z
    change factor (a g) z * value (M := circle) (g⁻¹ • x)
      ((summand circle).project (g⁻¹ • x) (s.val.val (g⁻¹ • x))) = _
    erw [value_project (M := circle)]
    exact congrArg (fun w => factor (a g) z * scalar s w) (hinv g z)
  let m : RegularModel (X := S) (Y := S) (E := H) (F := H) K.G operator A := {
    src := b.rep
    dst := d.rep
    A := R.comp a
    B := T.comp a
    i := coeff
    j := coeff
    injI := coeff_inj
    injJ := coeff_inj
    denseI := coeff_dense
    denseJ := coeff_dense
    equivI := hb
    equivJ := hd
    extend := fun s => (coeff_op s).symm
    fred := fred
    inter := fun g => intertwine (a g)
    regular := fun u h => (range_iff _).mpr ((rapid_A u).mp ((range_iff _).mp h)) }
  have h := closed_of_model (K := K) circle_closed (closedSeam (K := K) a ha)
    (P := operator) hp m (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have eq : index m.A m.B A m.fred m.inter = unitIndex K.G := by
    funext g z
    change Equivariant.multiplicity A (R (a g)) z -
      Equivariant.multiplicity A.adjoint (T (a g)) z = _
    rw [count,noCoker,sub_zero]
    rfl
  rw [eq] at h
  exact h

section LocalSymbol
open JointExpansions.AN19 TopologicalSpace
open private diagonalSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

open SignDiagonal (ray cut_principal)

lemma edge_ray (θ t : ℝ) (hn : t ≠ 0) :
    edgeSymbol (↑θ) 1 t = SignBlock.principal θ t := by
  rw [edgeSymbol,symbol_coe]
  rcases lt_or_gt_of_ne hn with h|h
  · have e : radial 1 t = -1 := by
      rw [radial,Real.norm_of_nonpos h.le,smul_eq_mul]
      field_simp
    rw [e,((relativeExtensionResult.2.2.1 θ (-1)).2.2 (.inr rfl)).1]
    simp [SignBlock.principal,not_lt.mpr h.le]
  · have e : radial 1 t = 1 := by
      rw [radial,Real.norm_of_nonneg h.le,smul_eq_mul]
      field_simp
    rw [e,((relativeExtensionResult.2.2.1 θ 1).2.2 (.inl rfl)).1]
    simp [SignBlock.principal,h]

abbrev Frames := Psi.Presentation (summand circle).B (summand circle).B

theorem classical_of_kernel (C : Frames) (L : BundleKernel C.src C.dst)
    (hA : Psi.Acts C L (Psi.Summand.extendOp (D := summand circle) (T := summand circle) operator))
    (ho : BundleSmoothOffDiagonal L) {χ : E 1 → ℂ} (hc : SymbolCutoff χ)
    (hl : ∀ i u v, HasLeftSymbol 0 (diagonalKernel L i u v) (fun z => χ z.2 * ray z)) :
    Classical := by
  have ha (i u v) : HasLocalLeftSymbol (JointExpansions.AN19.patch C.atlas i) 0 (diagonalKernel L i u v)
      (fun z => χ z.2 * ray z) := ⟨_,⟨le_rfl,fun _ => rfl⟩,hl i u v⟩
  have hk : IsClassicalBundlePsi 0 L := by
    refine ⟨ho,fun i u v => ⟨Change.psi_of_left (diagonalSmooth ho i u v)
      (fun x hx => ⟨_,_,hx,ha i u v⟩),?_⟩⟩
    intro x hx
    obtain ⟨χ',b,hb,_⟩ := cut_principal (JointExpansions.AN19.patch C.atlas i) hc
    exact ⟨_,hx,_,ha i u v,χ',b,hb⟩
  obtain ⟨b,hb⟩ := BundleCalculus.principal hk
  refine ⟨C,L,b,hA,hk,hb,?_⟩
  intro i x hx ξ hn v
  let t := C.atlas.chart i (C.base x)
  let η : E 1 := WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l))
  have ht : t ∈ JointExpansions.AN19.patch C.atlas i := (C.atlas.chart i).map_source hx
  have hx' : x ∈ chartDomain (C.center i) := (C.domain i x hx).1.1
  have eη : η 0 = ξ (1 : Coord) := congrArg ξ (circle_basis hx')
  have hη : η ≠ 0 := fun h => circle_ne x hn (eη.symm.trans (congrArg (fun w : E 1 => w 0) h))
  have et : (↑(t (0 : Fin 1)) : Torus) = x := by
    obtain ⟨d,_,e,hd⟩ := angle_chart (C.center i)
    have eq := congrFun e x
    change extChartAt circle.model (C.center i) x = _ at eq
    unfold t
    erw [C.coordinates i x hx,eq]
    exact (window d).right_inv (hd x hx')
  have eb (u v : Fin 1) : b i (t,η) u v = closedScalar 1 x ξ := by
    have eq := (hb.2 i t ht η hη u v _).mp
      ⟨_,_,_,ht,ha i u v,cut_principal (JointExpansions.AN19.patch C.atlas i) hc,rfl⟩
    refine eq.symm.trans ?_
    change SignBlock.principal (t (0 : Fin 1)) (η 0) = edgeSymbol x 1 (ξ (1 : Coord))
    rw [eη,← edge_ray _ _ (circle_ne x hn),et]
  change (fun _ : Fin 1 => closedScalar 1 x ξ * value x ((summand circle).project x v)) =
    Matrix.toLin' (show Matrix (Fin 1) (Fin 1) ℂ from b i (t,η)) (show Fin 1 → ℂ from v)
  funext u
  rw [value_project,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_one]
  exact congrArg (fun c => c * (show Fin 1 → ℂ from v) 0) (eb u 0).symm

namespace AngleCharts
open SignKernel (point)

lemma frames_exist : Nonempty Frames := by
  obtain ⟨C,_⟩ := LocalCalculus.triple circle_closed (summand circle).B
    (summand circle).B (summand circle).B
  exact ⟨C⟩

variable (C : Frames)
abbrev U (i : C.atlas.Index) : Opens (E 1) := JointExpansions.AN19.patch C.atlas i
lemma coordinate {i : C.atlas.Index} {x : circle}
    (h : C.base x ∈ (C.atlas.chart i).source) : point (C.atlas.chart i (C.base x)) = x := by
  obtain ⟨d,_,e,hd⟩ := angle_chart (C.center i)
  have eq := congrFun e x
  change extChartAt circle.model (C.center i) x = _ at eq
  unfold point
  erw [C.coordinates i x h,eq]
  exact (window d).right_inv (hd x (C.domain i x h).1.1)

lemma inverse {i : C.atlas.Index} {t : E 1} (h : t ∈ U C i) :
    C.base (point t) = (C.atlas.chart i).symm t := by
  have hh := (C.atlas.chart i).map_target h
  have hs := coordinate C (i := i) (x := C.base.symm ((C.atlas.chart i).symm t))
    (by rw [Homeomorph.apply_symm_apply]; exact hh)
  rw [Homeomorph.apply_symm_apply,(C.atlas.chart i).right_inv h] at hs
  rw [hs,Homeomorph.apply_symm_apply]

lemma shift {i j : C.atlas.Index} {t : E 1} (h : t ∈ overlap C.atlas i j) :
    point (JointExpansions.AN19.transition C.atlas i j t) = point t := by
  have hi : C.base (point t) ∈ (C.atlas.chart i).source := by rw [inverse C h.1]; exact h.2
  rw [JointExpansions.AN19.transition,← inverse C h.1]
  exact coordinate C hi

lemma jac_one {i j : C.atlas.Index} {t : E 1} (h : t ∈ overlap C.atlas i j) :
    absJacobian (JointExpansions.AN19.transition C.atlas i j) t = 1 := by
  let F : E 1 → E 1 := JointExpansions.AN19.transition C.atlas i j
  let g := fun u : E 1 => u + (F t - t)
  have ht : g t = F t := by unfold g; abel
  have ho : IsOpen (overlap C.atlas i j) :=
    (C.atlas.chart j).symm.isOpen_inter_preimage (C.atlas.chart i).open_source
  have hc : ContinuousAt F t :=
    ((C.atlas.smooth i j).continuousOn.continuousAt (ho.mem_nhds h))
  let a := F t 0 - π
  have hw : F t 0 ∈ (window a).source := by
    change a < F t 0 ∧ F t 0 < a + 2*π
    unfold a
    constructor <;> linarith [Real.pi_pos]
  have w : ∀ᶠ v : E 1 in 𝓝 (F t), v 0 ∈ (window a).source :=
    (show Continuous (fun v : E 1 => v 0) by fun_prop).continuousAt
      ((window a).open_source.mem_nhds hw)
  have he : F =ᶠ[𝓝 t] g := by
    have hg : Tendsto g (𝓝 t) (𝓝 (F t)) := ht ▸ (show Continuous g by unfold g; fun_prop).continuousAt
    filter_upwards [ho.mem_nhds h,hc.eventually w,hg.eventually w] with u hu h1 h2
    have e : point (F u) = point (g u) := by
      rw [show point (F u) = point u from shift C hu]
      have et : (↑(F t 0) : Torus) = ↑(t 0) := shift C h
      simp [g,point,AddCircle.coe_add,AddCircle.coe_sub,et]
    ext k
    rw [Subsingleton.elim k 0]
    exact (window a).injOn h1 h2 e
  change |LinearMap.det (fderiv ℝ F t).toLinearMap| = _
  rw [he.fderiv_eq]
  have hg : HasFDerivAt g (ContinuousLinearMap.id ℝ (E 1)) t := (hasFDerivAt_id (𝕜 := ℝ) t).add_const (F t - t)
  rw [hg.fderiv]
  simp

lemma same_frame {i j : C.atlas.Index} {t : E 1} (h : t ∈ overlap C.atlas i j)
    (u v : Fin 1) : C.src.S i j t u v = 1 ∧ C.dst.S i j t u v = 1 := by
  have hi : C.base (point t) ∈ (C.atlas.chart i).source := by rw [inverse C h.1]; exact h.2
  have hj : C.base (point t) ∈ (C.atlas.chart j).source := by
    rw [inverse C h.1]; exact (C.atlas.chart j).map_target h.1
  have e (M : Matrix (Fin 1) (Fin 1) ℂ) (he : Matrix.toLin' M (fun _ => 1) = (fun _ => 1)) :
      M u v = 1 := by
    have h1 := congrFun he u
    rw [Subsingleton.elim v 0]
    simpa [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_one] using h1
  have eq := (congrArg (C.atlas.chart j) (inverse C h.1)).trans ((C.atlas.chart j).right_inv h.1)
  constructor
  · apply e
    have h' := C.src_change i j (point t) hi hj (fun _ : Fin 1 => 1)
    rw [eq] at h'
    exact h'
  · apply e
    have h' := C.dst_change i j (point t) hi hj (fun _ : Fin 1 => 1)
    rw [eq] at h'
    exact h'


lemma point_injective (i : C.atlas.Index) : Set.InjOn point (U C i) := by
  intro t ht u hu he
  apply (C.atlas.chart i).symm.injOn ht hu
  rw [← inverse C ht,← inverse C hu,he]

lemma in_window (i : C.atlas.Index) :
    ∃ a : ℝ, ∀ y ∈ U C i, a < y 0 ∧ y 0 < a + 2*π := by
  obtain ⟨d,_,e,hd⟩ := angle_chart (C.center i)
  refine ⟨d,fun y hy => ?_⟩
  have hx : C.base (point y) ∈ (C.atlas.chart i).source := by
    rw [inverse C hy]
    exact (C.atlas.chart i).map_target hy
  have eq := C.coordinates i (point y) hx (0 : Fin 1)
  have el := congrFun e (point y)
  change extChartAt circle.model (C.center i) (point y) = _ at el
  erw [inverse C hy,(C.atlas.chart i).right_inv hy,el] at eq
  rw [eq]
  exact (window d).map_target (hd (point y) (C.domain i _ hx).1.1)

/-- On the support of the output test, Fourier synthesis in angle coordinates
recovers the output section in the preferred frame. -/
lemma output_pair (i : C.atlas.Index) (s : S) (v : TestSpace (U C i)) :
    testPairing (fun x : E 1 => synth (A (coeff s)) (x 0)) v =
    testPairing (fun t => scalar (operator s) (C.base.symm ((C.atlas.chart i).symm t))) v := by
  unfold testPairing
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ U C i
  · rw [← inverse C ht,Homeomorph.symm_apply_apply,← coeff_op]
    exact congrArg (· * v t) (reconstruct (operator s) (point t))
  · have hv : v t = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => ht (v.tsupport_subset h))
    simp [hv]

lemma acts {G D : ℂ → ℂ} (hr : SignKernel.RayData G D) (L : BundleKernel C.src C.dst)
    (hL : ∀ i j a b (φ : RectangleTest (U C i) (U C j)),
      Tendsto (fun s => ∫ z, SignKernel.regular G s z * φ z
        ∂(euclideanVolume 1).prod (euclideanVolume 1)) (𝓝[>] 0) (𝓝 (L.val i j a b φ))) :
    Psi.Acts C L (Psi.Summand.extendOp (D := summand circle) (T := summand circle) operator) := by
  intro i j s hs u hu v
  let w : S := (summand circle).proj s
  have hf (t : Torus) (ht : t ∉ point '' (U C j : Set (E 1))) : read w t = 0 := by
    have he : s.val t = 0 := by
      by_contra hn
      have hm : C.base t ∈ (C.atlas.chart j).source :=
        hs (subset_closure (show t ∈ {x | s.val x ≠ 0} from hn))
      exact ht ⟨_,(C.atlas.chart j).map_source hm,coordinate C hm⟩
    change (show Fin 1 → ℂ from s.val t) 0 = 0
    rw [he]; rfl
  have ht (y : E 1) (hy : y ∈ U C j) : u (0 : Fin 1) y = read w (point y) := by
    have hm : C.base (point y) ∈ (C.atlas.chart j).source := by
      rw [inverse C hy]
      exact (C.atlas.chart j).map_target hy
    have e := hu (point y) hm (0 : Fin 1)
    rw [inverse C hy,(C.atlas.chart j).right_inv hy] at e
    exact e
  have h := SignKernel.action G D hr (U C i) (U C j) (point_injective C j)
    (in_window C j) (v (0 : Fin 1)) (u (0 : Fin 1)) (read w) hf ht
    (coeff w) (coeff_apply w) A modes.2.2 (rapid_sum (coeff_rapid w))
    (rapid_sum ((rapid_A _).mpr (coeff_rapid w)))
  have e := tendsto_nhds_unique (hL i j (0 : Fin 1) (0 : Fin 1)
    (productTest (v (0 : Fin 1)) (u (0 : Fin 1)))) h
  unfold bundleKernelAction
  erw [Fin.sum_univ_one,Fin.sum_univ_one,Fin.sum_univ_one]
  exact e.trans (output_pair C i w (v (0 : Fin 1)))

theorem classical : Classical := by
  obtain ⟨C⟩ := frames_exist
  obtain ⟨G,D,L,hr,ho,hL⟩ := SignKernel.exists_kernel C.atlas C.base
    (fun _ _ h => inverse C h) C.src C.dst
    (fun _ _ _ h u v => (same_frame C h u v).1)
    (fun _ _ _ h u v => (same_frame C h u v).2)
    (fun _ _ _ h => jac_one C h)
  obtain ⟨χ,hχ,hl⟩ := SignDiagonal.leftSymbol G D hr
  exact classical_of_kernel C L (acts C hr L hL) ho hχ
    (fun i u v => hl (U C i) (point_injective C i) (diagonalKernel L i u v) (hL i i u v))

end AngleCharts
end LocalSymbol

end Fourier
end Atlas

theorem sign_trace_of_classical (hp : Atlas.Fourier.Classical) : Spec.sign_trace := by
  intro K _ a ha j hj
  exact Atlas.trace_of_closed (K := K) a j ha hj (unitIndex K.G)
    (Atlas.Fourier.unit_value (K := K) a ha hp)

theorem sign_trace : Spec.sign_trace :=
  sign_trace_of_classical Atlas.Fourier.AngleCharts.classical

end IndexGeometry.GEO12.Support.BottSignTrace
