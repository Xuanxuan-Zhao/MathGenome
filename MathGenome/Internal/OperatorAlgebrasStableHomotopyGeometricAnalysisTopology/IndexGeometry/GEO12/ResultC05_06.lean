import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinCFormula
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace IndexGeometry.GEO12.C0506
open Geometry Spin Support.CompatibleDirac TensorCalculus Transport.Native SymbolRules
open Set Filter Realization C05_02
open scoped _root_.Manifold ContDiff Topology InnerProductSpace TensorProduct
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}

lemma second {f u : ℝ → ℝ} {v : ℝ} (hm : ∀ t, f t ≤ f 0)
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (u t) t) (hu : HasDerivAt u v 0) :
    u 0 = 0 ∧ v ≤ 0 := by
  have hz : u 0 = 0 := hf.self_of_nhds.deriv.symm.trans
    (IsLocalMax.deriv_eq_zero (Eventually.of_forall hm))
  refine ⟨hz,le_of_not_gt fun hv => ?_⟩
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < u t := by
    have h := hu.tendsto_slope_zero_right
    filter_upwards [h.eventually (lt_mem_nhds hv),self_mem_nhdsWithin] with t ht hpos
    have ht' : 0 < t := hpos
    simp [hz,smul_eq_mul,inv_mul_eq_div,div_pos_iff_of_pos_right ht'] at ht
    exact ht
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hf.filter_mono nhdsWithin_le_nhds).and hp)
  obtain ⟨a,ha,hb'⟩ := exists_between (show 0 < b from hb)
  have hd (t) (ht : t ∈ Icc 0 a) : HasDerivAt f (u t) t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t; exact hf.self_of_nhds
    exact (h ⟨e,ht.2.trans_lt hb'⟩).1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f u ha
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact (h (show c ∈ Ioo 0 b from ⟨hc.1,hc.2.trans hb'⟩)).2.not_ge
    (he.le.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm a)) (by linarith)))

lemma maximum (h : Closed M) (x : M) (f : M → ℝ) (hf : ScalarOn M univ f)
    (hm : ∀ y, f y ≤ f x) (v : Tangent M x) :
    d f x v = 0 ∧ act (extend x v) (act (extend x v) f) x ≤ 0 := by
  let e := extChartAt M.model x
  let p (t : ℝ) := e x + t • components x x v
  have dp (t) : HasDerivAt p (components x x v) t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const (components x x v)).const_add (e x))
  have p0 : p 0 = e x := by simp [p]
  have aux (w : M → ℝ) (t : ℝ) (ht : p t ∈ e.target)
      (hw : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ w (e.symm (p t))) :
      HasDerivAt ((w ∘ e.symm) ∘ p) (act (extend x v) w (e.symm (p t))) t := by
    let y := e.symm (p t)
    have hy : y ∈ chartDomain x := e.map_target ht
    have ey : e y = p t := e.right_inv ht
    have hd : DifferentiableAt ℝ (w ∘ e.symm) (e y) :=
      (inChart h hy hw).differentiableAt (by simp)
    have he : w =ᶠ[𝓝 y] (w ∘ e.symm) ∘ e := by
      filter_upwards [extChartAt_source_mem_nhds' hy] with z hz
      exact congrArg w (e.left_inv hz).symm
    have eq : act (extend x v) w y = fderiv ℝ (w ∘ e.symm) (e y) (components x x v) := by
      unfold act d
      rw [he.mfderiv_eq]
      erw [mfderiv_comp_apply y hd.mdifferentiableAt
        ((chartSmooth hy).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
      exact congrArg (fderiv ℝ (w ∘ e.symm) (e y))
        ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    rw [ey] at hd eq
    rw [show act (extend x v) w (e.symm (p t)) = _ from eq]
    exact hd.hasFDerivAt.comp_hasDerivAt t (dp t)
  have hx : x ∈ e.source := mem_extChartAt_source x
  have et : ∀ᶠ t in 𝓝 0, p t ∈ e.target :=
    (dp 0).continuousAt.preimage_mem_nhds (by rw [p0]; exact chartTarget h hx)
  have hh := second (f := (f ∘ e.symm) ∘ p) (u := (act (extend x v) f ∘ e.symm) ∘ p)
    (fun t => by simp only [Function.comp_apply,p0,e.left_inv hx]; exact hm _)
    (et.mono fun t ht => aux f t ht (hf.contMDiffAt (univ_mem)))
    (aux _ 0 et.self_of_nhds ((directional_smooth (isOpen_extChartAt_source x)
      (hf.mono (subset_univ _)) (extend_smooth x v)).contMDiffAt
        ((isOpen_extChartAt_source x).mem_nhds (e.map_target et.self_of_nhds))))
  simp only [Function.comp_apply,p0,e.left_inv hx] at hh
  exact ⟨by simpa only [act,extend_self] using hh.1,hh.2⟩

variable (C : CliffordModule g E)
local notation "R" => Complex.reCLM

lemma nonnegative (x : M) (v : E.fiber x) : 0 ≤ R (C.h.h x v v) := by
  by_cases h : v = 0
  · subst v
    change 0 ≤ R (left C x 0 0)
    simp
  exact (C.h.positive x v h).le

lemma roughAtMax (s : E.sections) (x : M)
    (hm : ∀ y, pair C R s.val s.val y ≤ pair C R s.val s.val x) :
    0 ≤ R (C.h.h x (roughLaplacian g C.D s.val x) (s.val x)) := by
  have hf := pairSmooth C R isOpen_univ s.property s.property
  have h := maximum C.closed x _ hf hm
  have sym (u : E.fiber x) : R (C.h.h x (s.val x) u) = R (C.h.h x u (s.val x)) := by
    rw [C.h.hermitian]; rfl
  have neg (v : Tangent M x) : R (C.h.h x (hessian C s.val x v v) (s.val x)) ≤ 0 := by
    let X := extend x v
    have ho := isOpen_extChartAt_source (I := M.model) x
    have hx := mem_extChartAt_source (I := M.model) x
    have hs := restrictSec s.property (subset_univ (extChartAt M.model x).source)
    have ht := (h v).2
    rw [twicePair C R ho hx hs hs (extend_smooth x v) (extend_smooth x v)] at ht
    have hd := pairDiff C R ho hs hs hx (leviCivita g X x v)
    erw [(h (leviCivita g X x v)).1, sym] at hd
    unfold pair at ht
    rw [sym] at ht
    unfold hessian
    change R (left C x (s.val x) (_ - _)) ≤ 0
    rw [map_sub,map_sub]
    simp only [bundleNabla,extend_self] at ht
    have hn := nonnegative C x (covD C.D s.val x v)
    change R (C.h.h x (covD C.D (bundleNabla C.D X s.val) x v) (s.val x)) -
      R (C.h.h x (covD C.D s.val x (leviCivita g X x v)) (s.val x)) ≤ 0
    linarith only [ht,hd,hn]
  obtain ⟨b,hb⟩ := frameExists g x
  obtain ⟨H,hH⟩ := hessianLinear C isOpen_univ s.property (mem_univ x)
  have e := tracePoint b hb (LinearMap.compRight ℝ (testFiber C R x (s.val x)) ∘ₗ H)
  change traceMetric g x (fun u v => R (C.h.h x (H u v) (s.val x))) =
      ∑ i, R (C.h.h x (H (b i) (b i)) (s.val x)) at e
  simp only [hH,traceMetric] at e
  have mul (r : ℝ) (w : ℂ) : R ((r : ℂ) • w) = r * R w := by
    rw [Complex.coe_smul,map_smul,smul_eq_mul]
  change 0 ≤ R (left C x (s.val x) _)
  simp only [roughLaplacian,map_neg,map_sum,map_smul,RCLike.ofReal_eq_complex_ofReal,mul]
  exact neg_nonneg.mpr (e.le.trans (Finset.sum_nonpos fun i _ => neg (b i)))

lemma smoothZero (V : ∀ x, E.fiber x → E.fiber x)
    (hsq : ∀ s : E.sections, ∀ x, dirac C (dirac C s.val) x =
      roughLaplacian g C.D s.val x + V x (s.val x))
    (hp : ∀ x u, u ≠ 0 → 0 < R (C.h.h x (V x u) u)) :
    ∀ s : E.sections, dirac C s.val = 0 → s = 0 := by
  intro s hs
  apply Subtype.ext
  funext y
  change s.val y = 0
  by_contra hy
  letI : CompactSpace M := C.closed.1
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn (nonempty_of_mem (mem_univ y))
    (pairSmooth C R isOpen_univ s.property s.property).continuousOn
  have hmax (z) := hm (mem_univ z)
  have hx : s.val x ≠ 0 := by
    intro hz
    have hpos : 0 < R (left C x (s.val x) (s.val x)) :=
      (C.h.positive y _ hy).trans_le (hmax y)
    rw [hz,map_zero,map_zero] at hpos
    exact lt_irrefl _ hpos
  have h0 : dirac C (dirac C s.val) x = 0 := by
    rw [hs]
    exact congrArg (fun z : E.sections => z.val x) (map_zero (action C))
  rw [hsq] at h0
  have hu := add_pos_of_nonneg_of_pos (roughAtMax C s x hmax) (hp x _ hx)
  rw [← map_add,← C.h.add,h0] at hu
  change 0 < R (left C x (s.val x) 0) at hu
  simpa using hu

lemma analytic (hz : ∀ s : E.sections, dirac C s.val = 0 → s = 0) :
    Vanishes g C.h (dirac C) := by
  refine ⟨hz, (op C).act, fun _ => rfl, ?_⟩
  intro d ν hv A X Y H _ _ _ e j hj graph
  obtain ⟨D,hD,_,_,_,realize⟩ := diracIndex C
  have eq : D.act = (op C).act := LinearMap.ext fun s => Subtype.ext (hD s)
  obtain ⟨I,L,T,_,hi,hl,_,hg,_,hc,_,_⟩ := realize ν hv X Y e j hj
  rw [eq] at hl hc
  have zero (u : H) (hu : (u,0) ∈ graph) : u = 0 := by
    change (u,0) ∈ closure (range (fun f => (j f,j ((op C).act f)))) at hu
    rw [hc] at hu
    obtain ⟨x,rfl,hx⟩ := (hg u 0).mp hu
    obtain ⟨K,hK,_,hs⟩ := fullMap ν (zero_add 1).symm X Y (psiEll C)
    have h := EllipticRegularity.uniqueExtension C.closed hK hl
    subst K
    obtain ⟨s,hs⟩ := hs x (by simp [hx])
    have he := (hj.1.2.2 _ _).mp (hl s x hs)
    have heq : (op C).act s = 0 := by
      apply hj.1.1
      rw [he]; simp [hx]
    have hsz := hz s (congrArg Subtype.val heq)
    have hjs : j s = I x :=
      e.symm.injective ((hj.1.2.2 _ _).mp (by rw [hi]; exact hs))
    rw [← hjs,hsz,map_zero]
  refine ⟨zero,?_⟩
  intro _ B hb hd G
  obtain ⟨D',hD',_,_,_,realize'⟩ := diracIndex B
  have eq' : D'.act = (op C).act :=
    LinearMap.ext fun s => Subtype.ext ((hD' s).trans (congrFun hd s.val))
  obtain ⟨i,l,t,hin,hcoord,_,_,hgraph,_,hcl,_,hgr⟩ :=
    realize' ν hv X Y e j (by rw [hb]; exact hj)
  rw [eq'] at hcl
  have graphEq (u v : H) : (u,v) ∈ graph ↔ ∃ x, i x = u ∧ l x = v := by
    change (u,v) ∈ closure (range (fun f => (j f,j ((op C).act f)))) ↔ _
    rw [hcl]; exact hgraph u v
  have inj (x) (hx : l x = 0) : x = 0 :=
    hin ((zero _ ((graphEq _ _).mpr ⟨x,rfl,hx⟩)).trans (map_zero i).symm)
  obtain ⟨r,hr,P,N,hP,hN,_,_,_,hf,idx⟩ := hgr G
  refine ⟨i,l,hin,hcoord,graphEq,r,hr,P,hP,hf,?_⟩
  have hpk : ∀ x : P.ker, x = 0 := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply inj
    rw [← hP,show P x.val = 0 from x.property]
    rfl
  have hnk : ∀ x : N.ker, x = 0 := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply inj
    rw [← hN,show N x.val = 0 from x.property]
    rfl
  let : Subsingleton P.ker := ⟨fun x y => (hpk x).trans (hpk y).symm⟩
  let : Subsingleton N.ker := ⟨fun x y => (hnk x).trans (hnk y).symm⟩
  rw [idx,Module.finrank_zero_of_subsingleton,Module.finrank_zero_of_subsingleton,sub_self]

lemma potential (V : EndField E)
    (hsq : ∀ s : E.sections, ∀ x, dirac C (dirac C s.val) x =
      roughLaplacian g C.D s.val x + ((scalar g x : ℂ)/4) • s.val x + V x (s.val x))
    (hp : Positive g C.h V) : Vanishes g C.h (dirac C) := by
  obtain ⟨δ,hδ,hp⟩ := hp
  apply analytic
  apply smoothZero C (fun x u => ((scalar g x : ℂ)/4) • u + V x u)
  · intro s x
    rw [hsq,add_assoc]
  exact fun x u hu => (mul_pos hδ (C.h.positive x u hu)).trans_le (hp x u)

theorem spinVanishing : spin := by
  intro M g o E W T P f C hf hm ha hd
  obtain ⟨untw,tw⟩ := C0503.formula (W := W) (T := T) P f C hf hm ha hd
  constructor
  · intro hp
    apply analytic
    apply smoothZero C (fun x u => ((scalar g x : ℂ)/4) • u)
    · exact fun s x => untw univ isOpen_univ _ s.property x (mem_univ x)
    intro x u hu
    rw [C.h.linear]
    change 0 < (((scalar g x : ℂ)/4) * C.h.h x u u).re
    rw [show (scalar g x : ℂ)/4 = ((scalar g x/4 : ℝ) : ℂ) by norm_cast]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (div_pos (hp x) (by norm_num)) (C.h.positive x u hu)
  · intro h D F k B a H d
    obtain ⟨V,hV,he,hsq⟩ := tw h D F k B a H
    exact ⟨V,hV,he,potential (C0501.productModule H) V
      (fun s x => (hsq univ isOpen_univ _ s.property).2 x (mem_univ x))⟩

theorem spinCVanishing : spinC := by
  intro M g o E L W T P f C m N α hn hf hm ha hd h D F k B a H d
  obtain ⟨V,hV,he,hsq⟩ := SpinC.formula P f C m N α hn hf hm ha hd h D F k B a H
  exact ⟨V,hV,he,potential (C0501.productModule H) V
    (fun s x => (hsq univ isOpen_univ _ s.property).2 x (mem_univ x))⟩

end IndexGeometry.GEO12.C0506
