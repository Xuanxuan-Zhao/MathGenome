import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthAddition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.MetricVariation
open IndexGeometry.GEO12.LengthAddition IndexGeometry.GEO12.ActionMinimum
open IndexGeometry.GEO12.Support.LengthIntegral
namespace IndexGeometry.GEO12.Support.LengthFamily

open private decompose from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

variable {M : Manifold} {g : ℝ → RiemannianMetric M} {t₀ u b ρ : ℝ}
  {A : Addition M} {B : Logarithm M} {c : ℝ → M}

theorem raySmooth (h : AdditionData g t₀ A B ρ) (hu : u ∈ Icc 0 t₀)
    (y : M) (w : Tangent M y) :
    ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ (fun q : ℝ => A u y (q • w)) 0 := by
  have hy := mem_extChartAt_source (I := M.model) y
  let v := components y y w
  let F := fun q : ℝ => (u,y,q • v)
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (M.model.prod 𝓘(ℝ, Model M))) ∞ F 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk
      ((show ContDiffAt ℝ ∞ (fun q : ℝ => q • v) 0 by fun_prop).contMDiffAt))
  have he (q : ℝ) : inFrame y y (q • v) = q • w := by
    rw [show q • v = components y y (q • w) from (map_smul _ q w).symm]
    exact decompose hy _
  have hs := h.smooth u hu y y hy ((0:ℝ) • v) (by rw [he]; simpa using h.positive)
  rw [← contMDiffWithinAt_univ]
  have hh := hs.comp 0 hf.contMDiffWithinAt
    (show MapsTo F univ (Icc 0 t₀ ×ˢ univ) from fun _ _ => ⟨hu,mem_univ _⟩)
  simpa only [Function.comp_def,F,he] using hh

def vary (A : Addition M) (B : Logarithm M) (t₀ u b : ℝ) (c : ℝ → M)
    (E : Frame M (c b)) (V : Fin M.dim → ∀ r, Tangent M (c r)) (z : M) (r : ℝ) : M :=
  if r ∈ Icc 0 b then
    A (t₀-r^2) (c r) ((r/b) • ∑ i, (E.repr (B u (c b) z) i) • V i r)
  else c r

variable {E : Frame M (c b)} {V : Fin M.dim → ∀ r, Tangent M (c r)}

theorem radialVariation (h : AdditionData g t₀ A B ρ) (hu : u ∈ Icc 0 t₀)
    (hv : ∀ i, V i b = E i) (i : Fin M.dim) {r : ℝ} (hr : r ∈ Icc 0 b)
    (ht : t₀-r^2 ∈ Icc 0 t₀) :
    RadialJet (g (t₀-r^2)) (c r) ((r/b) • V i r)
      (fun q : ℝ => vary A B t₀ u b c E V (A u (c b) (q • V i b)) r) := by
  have hsmall : ∀ᶠ q : ℝ in 𝓝 0, (g t₀).g (c b) (q • V i b) (q • V i b) < ρ := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (show ContinuousAt (fun q : ℝ => q * (q * (g t₀).g (c b) (V i b) (V i b))) 0
      by fun_prop).eventually (gt_mem_nhds (by simpa using h.positive))
  have he : (fun q : ℝ => vary A B t₀ u b c E V (A u (c b) (q • V i b)) r) =ᶠ[𝓝 0]
      fun q : ℝ => A (t₀-r^2) (c r) (q • (r/b) • V i r) := by
    filter_upwards [hsmall] with q hq
    rw [vary, ite_eq_left hr, h.left _ hu _ _ hq, hv i, map_smul, E.repr_self]
    simp [Finsupp.single_apply, ite_smul, smul_comm (r/b) q]
  intro a ha
  have hc := he.fun_comp (extChartAt M.model a)
  obtain ⟨h₁,h₂⟩ := h.jet _ ht (c r) ((r/b) • V i r) a ha
  exact ⟨h₁.congr_of_eventuallyEq hc, h₂.congr_of_eventuallyEq hc.deriv⟩

theorem familyOfSmooth (h : AdditionData g t₀ A B ρ) (hu : u ∈ Icc 0 t₀)
    (hb : 0 < b) (ht : t₀-b^2 = u) (hv : ∀ i, V i b = E i)
    {U : Set M} {p y : M} (hc : c 0 = p) (hy : c b = y)
    (hd : B u (c b) (c b) = 0) (hi : ∀ z ∈ U, A u (c b) (B u (c b) z) = z)
    (hs : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun q : M × ℝ => vary A B t₀ u b c E V q.1 q.2) (U ×ˢ Icc 0 b)) :
    Family g t₀ u b p y U c V (vary A B t₀ u b c E V) := by
  have hm (r : ℝ) (hr : r ∈ Icc 0 b) : t₀-r^2 ∈ Icc 0 t₀ :=
    ⟨by nlinarith [hu.1,hr.1,hr.2],sub_le_self _ (sq_nonneg _)⟩
  subst y
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · funext r
    by_cases hr : r ∈ Icc 0 b
    · simp [vary,hr,hd,h.zero _ (hm r hr)]
    · simp [vary,hr]
  · intro z _
    have hr := left_mem_Icc.mpr hb.le
    rw [vary, ite_eq_left hr, zero_div, zero_smul, h.zero _ (hm 0 hr),hc]
  · intro z hz
    rw [vary, ite_eq_left (right_mem_Icc.mpr hb.le), ht, div_self hb.ne', one_smul]
    simp_rw [hv]
    rw [E.sum_repr,hi z hz]
  · intro i
    exact ⟨_,raySmooth h hu _ (V i b),by simp [h.zero _ hu],h.jet _ hu _ _,
      fun r hr => radialVariation h hu hv i hr (hm r hr)⟩

theorem massBound {D K δ : ℝ} {e : ℝ → ℝ}
    (hD : 0 < D) (hK : 0 < K) (hd : 0 < δ) (hb : δ ≤ b)
    (he : IntegrableOn e (Icc 0 b)) (hk : (∫ r in Icc 0 b, e r) ≤ K) :
    (∫ r in Icc 0 b, D * (1 + e r)) / (2*b) ≤ D * (1 + K/δ) := by
  have h := hd.trans_le hb
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  rw [integral_const_mul,integral_add hi he,setIntegral_const,Real.volume_real_Icc,
    sub_zero,max_eq_left h.le,smul_eq_mul,mul_one]
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD.le
  have hl : K ≤ K/δ*b := by
    exact le_trans (div_mul_cancel₀ K hd.ne').symm.le
      (mul_le_mul_of_nonneg_left hb (by positivity))
  linarith

theorem metricNonneg (h : RiemannianMetric M) (z : M) (v : Tangent M z) :
    0 ≤ h.g z v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (h.positive z v hv).le

theorem enlarge {D C : ℝ} {U : Set M} {F : M → ℝ → ℝ} {e : ℝ → ℝ}
    {h : RiemannianMetric M} (he : IntegrableOn e (Icc 0 b))
    (hn : ∀ r, 0 ≤ e r) (hle : D ≤ C)
    (H : DensityBounds h U b F (fun r => D * (1 + e r))) :
    DensityBounds h U b F (fun r => C * (1 + e r)) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  refine ⟨H.pos,H.opened,H.smooth,(hi.integrable.add he).const_mul C,?_⟩
  intro z hz r hr v
  exact (H.bound z hz r hr v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (add_nonneg zero_le_one (hn r))) (metricNonneg h z v))

/-- The remaining local estimate concerns the explicit addition formula only.
We allow any smooth central curve and measure its speed in the fixed metric. -/
def LocalEstimate (M : Manifold) : Prop :=
  ∀ {g : ℝ → RiemannianMetric M} {T t₀ δ : ℝ} {A : Addition M} {B : Logarithm M} {ρ : ℝ},
    Closed M → IsFlow g (Ico 0 T) → t₀ ∈ Ico 0 T → 0 < δ →
    AdditionData g t₀ A B ρ → ∀ x : M, ∀ W : Set M, IsOpen W → x ∈ W →
    ∃ (U : Set M) (D : ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ 0 < D ∧
      ∀ u ∈ Icc 0 t₀, ∀ b : ℝ, δ ≤ b → t₀-b^2 = u →
      ∀ c : ℝ → M, c b ∈ U → ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b) →
      ∀ E : Frame M (c b), orthonormal (g u) (c b) E →
      ∀ V : Fin M.dim → ∀ r, Tangent M (c r),
        (∀ i, V i b = E i) → (∀ i, Transport g t₀ b c (V i)) →
        let a := vary A B t₀ u b c E V
        let F := densityAt g t₀ b a
        ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
          (fun q : M × ℝ => a q.1 q.2) (U ×ˢ Icc 0 b) ∧
        ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : M × ℝ => F q.1 q.2) (U ×ˢ Icc 0 b) ∧
        ∀ z ∈ U, ∀ r ∈ Icc 0 b, ∀ v : Tangent M z,
          |hess (g u) (fun w => F w r) z v v| ≤
            D * (1 + speedSq (g t₀) c (Icc 0 b) r) * (g u).g z v v

set_option maxHeartbeats 1000000 in
theorem uniformFamily_of_estimate (estimate : ∀ M, LocalEstimate M) :
    Specs.IndexGeometry.GEO12.Support.LengthFamily.uniformFamily := by
  intro M g T t₀ p t x h hg hd
  have ht : t₀ ∈ Ico 0 T := ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  obtain ⟨A,B,ρ,hA⟩ := LengthAddition.existence h hg ht.1 ht.2
  obtain ⟨W,hw,hx,hwB⟩ := hA.diagonal x
  obtain ⟨J,N,K,hJ,hjt,hN,hnx,hK,henergy⟩ := LengthEnergy.localEnergy M g T t₀ p t x h hg hd
  let δ := Real.sqrt ((t₀-t)/2)
  have hd' : 0 < δ := Real.sqrt_pos.mpr (half_pos (sub_pos.mpr hd.2.1))
  obtain ⟨U,D,hU,hux,hs,hD,H⟩ := estimate M h hg ht hd' hA x (W ∩ N)
    (hw.inter hN) ⟨hx,hnx⟩
  let C := D * (1 + K/δ)
  have hDC : D ≤ C := le_mul_of_one_le_right hD.le (le_add_of_nonneg_right (by positivity))
  refine ⟨J ∩ Iio ((t₀+t)/2),U,C,hJ.inter isOpen_Iio,⟨hjt,?_⟩,hU,hux,hD.trans_le hDC,?_⟩
  · exact mem_Iio.mpr (by linarith [hd.2.1])
  intro u hu y hy hu' γ ha he b c E ho V hv hV
  have hut : u ∈ Icc 0 t₀ := ⟨hu'.1,hu'.2.1.le⟩
  have hb : δ ≤ b := Real.sqrt_le_sqrt (by
    unfold backwardTime
    linarith [mem_Iio.mp hu.2])
  have hpos := hd'.trans_le hb
  have hsq : b^2 = backwardTime t₀ u := Real.sq_sqrt (sub_nonneg.mpr hut.2)
  have htime : t₀-b^2 = u := by rw [hsq,backwardTime,sub_sub_cancel]
  have hcb : c b = y := by change γ (b^2) = y; rw [hsq]; exact ha.2.1
  have hc0 : c 0 = p := by simpa [c] using ha.1
  have hcu : c b ∈ U := hcb.symm ▸ hy
  have hc := (regularity M g T t₀ p u y h hg hu' γ ha he).1
  obtain ⟨haS,hF,hbound⟩ := H u hut b hb htime c hcu hc E ho V hv hV
  have hinv := hwB u hut (c b) (hs hcu).1
  let a := vary A B t₀ u b c E V
  have hf : Family g t₀ u b p y U c V a := familyOfSmooth hA hut hpos htime hv hc0 hcb
    (hinv _ (hs hcu).1).2.2.1 (fun z hz => (hinv z (hs hz).1).2.1) haS
  obtain ⟨hei,hek⟩ := henergy u hu.1 y (hs hy).2 hu' γ ha he
  let e := speedSq (g t₀) c (Icc 0 b)
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Icc 0 b) := continuousOn_const.integrableOn_Icc
  have hden : DensityBounds (g u) U b (densityAt g t₀ b a) (fun r => D * (1 + e r)) :=
    ⟨hpos,hU,hF,(hi.integrable.add hei).const_mul D,hbound⟩
  obtain ⟨hsf,hbf⟩ := integralSupport hden
  refine ⟨a,hf,enlarge (e := e) hei (speedSq_nonneg _ _ _) hDC hden,hsf,?_⟩
  intro z hz v
  exact (hbf z hz v).trans (mul_le_mul_of_nonneg_right
    (massBound hD hK hd' hb hei hek) (metricNonneg _ z v))

def displacement (B : Logarithm M) (u b : ℝ) (c : ℝ → M)
    (E : Frame M (c b)) (V : Fin M.dim → ∀ r, Tangent M (c r)) (z : M) (r : ℝ) :=
  (r/b) • ∑ i, (E.repr (B u (c b) z) i) • V i r

set_option maxHeartbeats 1000000 in
theorem varySmooth {U : Set M} (h : AdditionData g t₀ A B ρ)
    (hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Icc 0 t₀))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hv : ∀ i, ∀ r ∈ Icc 0 b, ContDiffWithinAt ℝ ∞
      (fun s => components (c r) (c s) (V i s)) (Icc 0 b) r)
    (hl : ∀ i, ContMDiffOn M.model 𝓘(ℝ, ℝ) ∞
      (fun z => E.repr (B u (c b) z) i) U)
    (hd : ∀ z ∈ U, ∀ r ∈ Icc 0 b, let w := displacement B u b c E V z r
      (g t₀).g (c r) w w < ρ) :
    ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun q : M × ℝ => vary A B t₀ u b c E V q.1 q.2) (U ×ˢ Icc 0 b) := by
  rintro ⟨z,r⟩ ⟨hz,hr⟩
  let S := U ×ˢ Icc 0 b
  let a := c r
  let w := displacement B u b c E V
  let d := fun q : M × ℝ => components a (c q.2) (w q.1 q.2)
  have h₂ : ContMDiffWithinAt (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ Prod.snd S (z,r) :=
    contMDiffWithinAt_snd
  have h₁ : ContMDiffWithinAt (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞ Prod.fst S (z,r) :=
    contMDiffWithinAt_fst
  have m₂ : MapsTo Prod.snd S (Icc 0 b) := fun _ hq => hq.2
  have m₁ : MapsTo Prod.fst S U := fun _ hq => hq.1
  have hC := (hc r hr).comp (z,r) h₂ m₂
  have hT := (show ContDiff ℝ ∞ (fun s : ℝ => t₀-s^2) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt.comp
    (z,r) h₂ m₂
  have hD : ContMDiffWithinAt (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Model M) ∞ d S (z,r) := by
    simp only [d,w,displacement,components,map_smul,map_sum]
    refine ContMDiffWithinAt.smul (I := 𝓘(ℝ, ℝ)) (f := fun q : M × ℝ => q.2/b) (g := fun q => ∑ i, E.repr (B u (c b) q.1) i • components a (c q.2) (V i q.2)) ?_ ?_
    · exact (show ContDiff ℝ ∞ (fun s : ℝ => s/b) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt.comp
        (z,r) h₂ m₂
    apply contMDiffWithinAt_finsetSum
    intro i _
    exact ((hl i z hz).comp (z,r) h₁ m₁).smul
      ((hv i r hr).contMDiffWithinAt.comp (z,r) h₂ m₂)
  have ha := mem_extChartAt_source (I := M.model) a
  have he (s : ℝ) (hs : c s ∈ (extChartAt M.model a).source) (v : M) :
      inFrame a (c s) (d (v,s)) = w v s := decompose hs _
  have hs := h.smooth _ (hm hr) a (c r) ha (d (z,r)) (by rw [he r ha]; exact hd z hz r hr)
  have H := hs.comp (z,r) (hT.prodMk (hC.prodMk hD))
    (show MapsTo (fun q : M × ℝ => (t₀-q.2^2,c q.2,d q)) S (Icc 0 t₀ ×ˢ univ) from fun q hq => ⟨hm hq.2,mem_univ _⟩)
  apply H.congr_of_eventuallyEq_of_mem _ ⟨hz,hr⟩
  filter_upwards [self_mem_nhdsWithin,
    hC.continuousWithinAt ((isOpen_extChartAt_source a).mem_nhds ha)] with q hq hqa
  change vary _ _ _ _ _ _ _ _ _ _ = A _ (c q.2) (inFrame a (c q.2) (d (q.1,q.2)))
  rw [he q.2 hqa,vary,ite_eq_left hq.2]
  rfl

theorem smoothCoefficient {U : Set M} {y : M} (e : Frame M y) (i : Fin M.dim)
    (hu : u ∈ Icc 0 t₀)
    (hl : ∀ z ∈ U, ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (M.model.prod M.model)) 𝓘(ℝ, Model M) ∞
      (fun p : ℝ × M × M => components y p.2.1 (B p.1 p.2.1 p.2.2))
      (Icc 0 t₀ ×ˢ univ) (u,y,z)) :
    ContMDiffOn M.model 𝓘(ℝ, ℝ) ∞ (fun z => e.repr (B u y z) i) U := by
  let L : Model M →ₗ[ℝ] ℝ :=
    (e.coord i).comp (tangentSpaceCastModel M.model y).symm.toLinearEquiv.toLinearMap
  have hL (w : Tangent M y) : L (components y y w) = e.repr w i := by
    unfold components
    erw [mfderiv_extChartAt_self]
    change e.coord i ((tangentSpaceCastModel M.model y).symm ((tangentSpaceCastModel M.model y) w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, Module.Basis.coord_apply]
  intro z hz
  have hF : ContMDiffWithinAt M.model (𝓘(ℝ, ℝ).prod (M.model.prod M.model)) ∞
      (fun w : M => (u,y,w)) U z :=
    contMDiffWithinAt_const.prodMk (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id)
  have hc := (hl z hz).comp z hF
    (show MapsTo (fun w : M => (u,y,w)) U (Icc 0 t₀ ×ˢ univ) from fun _ _ => ⟨hu,mem_univ _⟩)
  have H := L.toContinuousLinearMap.contDiff.contDiffAt.comp_contMDiffWithinAt hc
  change ContMDiffWithinAt _ _ _ (fun w => L (components y y (B u y w))) U z at H
  simpa only [hL] using H

theorem displacementSmall {K : ℝ} (hK : 0 < K) (hb : 0 < b)
    {r : ℝ} (hr : r ∈ Icc 0 b) (z : M)
    (he : orthonormal (g u) (c b) E)
    (hv : ∀ i j, (g (t₀-r^2)).g (c r) (V i r) (V j r) = if i = j then 1 else 0)
    (hcomp : ∀ w, (g t₀).g (c r) w w ≤ K * (g (t₀-r^2)).g (c r) w w)
    (hcomp' : ∀ w, (g u).g (c b) w w ≤ K * (g t₀).g (c b) w w)
    (hz : (g t₀).g (c b) (B u (c b) z) (B u (c b) z) < ρ / (K*K)) :
    let w := displacement B u b c E V z r
    (g t₀).g (c r) w w < ρ := by
  let l := B u (c b) z
  let v := ∑ i, E.repr l i • V i r
  have he' (i j) : (g u).g (c b) (E i) (E j) = if i = j then 1 else 0 :=
    congrArg (fun P : Matrix (Fin M.dim) (Fin M.dim) ℝ => P i j) he
  have hiso : (g (t₀-r^2)).g (c r) v v = (g u).g (c b) l l := by
    calc
      _ = (g u).g (c b) (∑ i, E.repr l i • E i) (∑ i, E.repr l i • E i) := by
        simp only [v,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,hv,he']
      _ = _ := by rw [E.sum_repr]
  have hq := div_nonneg hr.1 hb.le
  have hq' := (div_le_one hb).mpr hr.2
  have hle : (r/b)*(r/b) ≤ 1 := (mul_le_of_le_one_left hq hq').trans hq'
  refine (hcomp ((r/b) • v)).trans_lt ?_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hiso]
  rw [← mul_assoc (r/b)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (metricNonneg _ _ _) hle) hK.le)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcomp' l) hK.le)
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < K*K)).mp hz

def SmoothFields (b : ℝ) (c : ℝ → M) (V : Fin M.dim → ∀ r, Tangent M (c r)) : Prop :=
  ∀ i, ∀ r ∈ Icc 0 b, ContDiffWithinAt ℝ ∞
    (fun s => components (c r) (c s) (V i s)) (Icc 0 b) r

def IsometryAlong (g : ℝ → RiemannianMetric M) (t₀ b : ℝ) (c : ℝ → M)
    (V : Fin M.dim → ∀ r, Tangent M (c r)) : Prop :=
  ∀ r ∈ Icc 0 b, ∀ i j, (g (t₀-r^2)).g (c r) (V i r) (V j r) = if i = j then 1 else 0

set_option maxHeartbeats 800000 in
theorem smoothNeighborhood {T : ℝ} (h : Closed M) (hg : IsFlow g (Ico 0 T))
    (ht : t₀ ∈ Ico 0 T) (hA : AdditionData g t₀ A B ρ) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ u ∈ Icc 0 t₀, ∀ b : ℝ, 0 < b → t₀-b^2 = u →
      ∀ c : ℝ → M, c b ∈ U → ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b) →
      ∀ E : Frame M (c b), orthonormal (g u) (c b) E →
      ∀ V : Fin M.dim → ∀ r, Tangent M (c r), SmoothFields b c V →
        IsometryAlong g t₀ b c V →
        ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
          (fun q : M × ℝ => vary A B t₀ u b c E V q.1 q.2) (U ×ˢ Icc 0 b) := by
  have hsub : Icc 0 t₀ ⊆ Ico 0 T := fun _ hr => ⟨hr.1,hr.2.trans_lt ht.2⟩
  obtain ⟨K,hK,hcmp⟩ := metric_comparison h hg.1 isCompact_Icc hsub
  obtain ⟨W,hw,hx,hlog⟩ := hA.diagonal x
  have hrho := div_pos hA.positive (mul_pos hK hK)
  obtain ⟨N,hn,hxn,hsmall⟩ := LengthAddition.uniform_diagonal
    (P := fun s y z => (g t₀).g y (B s y z) (B s y z) < ρ/(K*K)) (t₀ := t₀) x
    (fun s hs => LengthAddition.small_log hg.1 ht (hlog s hs x hx x hx).2.2.2
      (hlog s hs x hx x hx).2.2.1 hrho)
  refine ⟨W ∩ N,hw.inter hn,⟨hx,hxn⟩,?_⟩
  intro u hu b hb heq c hy hc E he V hv hiso
  have hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Icc 0 t₀) := by
    intro r hr
    exact ⟨by nlinarith [hu.1,hr.1,hr.2],sub_le_self _ (sq_nonneg _)⟩
  have ht' := right_mem_Icc.mpr ht.1
  refine varySmooth hA hm hc hv (fun i => smoothCoefficient E i hu ?_) ?_
  · intro z hz
    exact (hlog u hu (c b) hy.1 z hz.1).2.2.2 _ (mem_extChartAt_source _)
  · intro z hz r hr
    exact displacementSmall hK hb hr z he (hiso r hr) (hcmp _ _ ht' _ (hm hr))
      (hcmp _ _ hu _ ht') (hsmall u hu _ hy.2 z hz.2)

/-- Bootstrapping on relatively open pieces also includes the end points. -/
theorem smoothSystem {S : Set ℝ} (hs : UniqueDiffOn ℝ S)
    (f : ℝ → Model M) (L : Fin M.dim → ℝ → Model M)
    (hL : ∀ i, ContDiffOn ℝ ∞ (L i) S)
    (hf : ∀ r ∈ S, HasDerivWithinAt f (∑ i, f r i • L i r) S r) :
    ContDiffOn ℝ ∞ f S := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun r hr => (hf r hr).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun r hr => (hf r hr).differentiableWithinAt,by simp,?_⟩
    have hd : ContDiffOn ℝ n (fun r => ∑ i, f r i • L i r) S := by
      apply ContDiffOn.sum
      intro i _
      exact ((contDiffOn_pi.mp ih) i).smul (contDiffOn_infty.mp (hL i) n)
    exact hd.congr fun r hr => (hf r hr).derivWithin (hs r hr)

theorem smoothFieldsOfSystems (hb : 0 < b)
    (h : ∀ i, ∀ r ∈ Icc 0 b, ∃ (S : Set ℝ) (L : Fin M.dim → ℝ → Model M),
      S ∈ 𝓝[Icc 0 b] r ∧ S ⊆ Icc 0 b ∧
      (∀ i, ContDiffOn ℝ ∞ (L i) S) ∧
      ∀ s ∈ S, let f := fun q => components (c r) (c q) (V i q)
               HasDerivWithinAt f (∑ j, f s j • L j s) (Icc 0 b) s) :
    SmoothFields b c V := by
  intro i r hr
  obtain ⟨S,L,hs,_,hL,hf⟩ := h i r hr
  let J := Icc 0 b ∩ interior (S ∪ (Icc 0 b)ᶜ)
  have hr' : r ∈ interior (S ∪ (Icc 0 b)ᶜ) := by
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨W,hw,hwS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
    filter_upwards [hw] with s hsw
    exact or_iff_not_imp_right.mpr fun h => hwS ⟨hsw,not_not.mp h⟩
  have hj : J ⊆ S := by
    intro s h
    exact (interior_subset h.2).resolve_right (not_not.mpr h.1)
  have hu : UniqueDiffOn ℝ J := (uniqueDiffOn_Icc hb).inter isOpen_interior
  have H := smoothSystem hu (fun q => components (c r) (c q) (V i q)) L
    (fun j => (hL j).mono hj) (fun s h => (hf s (hj h)).mono inter_subset_left)
  exact (H r ⟨hr,hr'⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hr')))

open TensorCalculus Transport.Native
variable {T : ℝ}
open SpatialTimeDerivative
open private chartSmooth pull domain timeRate chartD from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem along_root_chain {s b : ℝ} {U : Set M} {F : ℝ → M → ℝ} {B : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hs : s ∈ Icc 0 b) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (ho : IsOpen U) (hx : c s ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => F z.1 z.2) (Ico 0 T ×ˢ U))
    (hb : HasDerivWithinAt (fun r => F r (c s)) B (Ico 0 T) (t₀ - s^2)) :
    HasDerivWithinAt (fun r => F (t₀-r^2) (c r))
      (d (F (t₀-s^2)) (c s) (velocity c (Icc 0 b) s) - 2*s*B) (Icc 0 b) s := by
  let y := c s
  let e := extChartAt M.model y
  let I := Icc 0 b
  have ha : c s ∈ e.source := mem_extChartAt_source _
  have hu := ht s hs
  let L := fderivWithin ℝ (pull F y) (domain M (Ico 0 T)) (t₀-s^2,e y)
  have hL : HasFDerivWithinAt (pull F y) L (domain M (Ico 0 T)) (t₀-s^2,e y) :=
    ((chartSmooth (F := F) ho hf hu hx ha).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have htime : L (1,0) = B := by
    have h := timeRate (S := range M.model) (z := e y) (mem_range_self _) hL
    have hq := h.congr (fun r _ => congrArg (F r) (e.left_inv ha).symm) (congrArg (F _) (e.left_inv ha).symm)
    have hd := uniqueDiffOn_Ico _ _ _ hu
    exact (hq.derivWithin hd).symm.trans (hb.derivWithin hd)
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (c s) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hq : HasDerivWithinAt (e ∘ c) (components y y (velocity c I s)) I s :=
    (he.hasMFDerivAt.comp_hasMFDerivWithinAt s
      ((hc.mdifferentiableOn (by simp) s hs).hasMFDerivWithinAt)).hasFDerivWithinAt.hasDerivWithinAt
  have hk : HasDerivAt (fun r => t₀-r^2) (-(2*s)) s := by
    simpa using ((hasDerivAt_id' s).pow 2).const_sub t₀
  have h := hL.comp_hasDerivWithinAt s ((hk.hasDerivWithinAt (s := I)).prodMk hq)
    (by intro r hr; exact ⟨ht r hr,mem_range_self _⟩)
  have eq : d (F (t₀-s^2)) y (velocity c I s) - 2*s*B =
      L (-(2*s),components y y (velocity c I s)) := by
    rw [chartD (F := F) ho hf hu hx ha, ← htime]
    change L _ - (2*s) • L _ = _
    rw [← map_smul,← map_sub]
    simp [y]
  rw [eq]
  apply h.congr_of_eventuallyEq_of_mem _ hs
  filter_upwards [hc.continuousOn s hs ((isOpen_extChartAt_source y).mem_nhds ha)] with r hr
  exact congrArg (F (t₀-r^2)) (e.left_inv hr).symm

open ActionVariation
open private varying from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartEquation

theorem moving_eval {s : ℝ} {J : Set ℝ} (hs : s ∈ J) (hu : UniqueDiffWithinAt ℝ J s) {V : ∀ r, Tangent M (c r)} {D : Tangent M (c s)}
    {A : ∀ r, Cotangent M (c r)} {b : Tangent M (c s) → ℝ}
    (hc : ContinuousWithinAt c J s)
    (hv : HasDerivWithinAt (fun r => components (c s) (c r) (V r)) (components (c s) (c s) D) J s)
    (hf : ∀ v, HasDerivWithinAt (fun r => A r (Geometry.extend (c s) v (c r))) (b v) J s) :
    HasDerivWithinAt (fun r => A r (V r)) (b (V s) + A s D) J s := by
  let y := c s
  let B := fun r i => A r (coordField y i (c r))
  let W := fun r => components y (c r) (V r)
  have he : ∀ᶠ r in 𝓝[J] s, c r ∈ (extChartAt M.model y).source :=
    hc ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
  have exp (r) (hr : c r ∈ (extChartAt M.model y).source) (v : Tangent M (c r)) :
      (∑ i, B r i * components y (c r) v i) = A r v := by
    simpa only [B, map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (A r) (decompose hr v)
  have hfix : HasDerivWithinAt (fun r => ∑ i, B r i * W s i) (b (V s)) J s := by
    apply (hf (V s)).congr_of_eventuallyEq_of_mem _ hs
    filter_upwards [he] with r hr
    have eq : components y (c r) (Geometry.extend y (V s) (c r)) = W s :=
      ((isInvertible_mfderiv_extChartAt hr).inverse_apply_eq.mp rfl).symm
    exact (show (∑ i, B r i * W s i) = _ by
      rw [← eq]; exact exp r hr _)
  have h := varying (A := B) (V := W) hu
    (fun i => (hf (basis y i)).differentiableWithinAt)
    hv hfix
  rw [exp s (mem_extChartAt_source y) D] at h
  apply h.congr_of_eventuallyEq_of_mem _ hs
  filter_upwards [he] with r hr using (exp r hr (V r)).symm

set_option maxHeartbeats 1200000 in
theorem moving_metric (hg : IsFlow g (Ico 0 T)) (hb : 0 < b)
    (htime : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b)) {s : ℝ} (hs : s ∈ Icc 0 b)
    (V W : ∀ r, Tangent M (c r)) (P Q : Tangent M (c s)) :
    let y := c s
    let X := velocity c (Icc 0 b) s
    let h := g (t₀-s^2)
    let C := fun v => leviCivita h (Geometry.extend y v) y X
    HasDerivWithinAt (fun r => components y (c r) (V r)) (components y y (P - C (V s))) (Icc 0 b) s →
    HasDerivWithinAt (fun r => components y (c r) (W r)) (components y y (Q - C (W s))) (Icc 0 b) s →
    HasDerivWithinAt (fun r => (g (t₀-r^2)).g (c r) (V r) (W r))
      (4*s * ricci h y (V s) (W s) + h.g y P (W s) + h.g y (V s) Q) (Icc 0 b) s := by
  intro y X h C hv hw
  let F := Geometry.extend y
  let H := fun (r : ℝ) => (g (t₀-r^2)).g (c r)
  have hcc := hc.continuousOn s hs
  have ht := htime s hs
  let U := (extChartAt M.model y).source
  have ho : IsOpen U := isOpen_extChartAt_source y
  have hy : y ∈ U := mem_extChartAt_source y
  let B := fun u v => h.g y (C u) v + h.g y u (C v) - 2*s*(-2 * ricci h y u v)
  have fixed (u v : Tangent M y) :
      HasDerivWithinAt (fun r => H r (F u (c r)) (F v (c r))) (B u v) (Icc 0 b) s := by
    let G := fun r z => (g r).g z (F u z) (F v z)
    have hg' : HasDerivWithinAt (fun r => G r y) (-2 * ricci h y u v) (Ico 0 T) (t₀-s^2) := by
      simpa only [G, F, extend_self] using hg.2 (t₀-s^2) ht y u v
    have h₁ := along_root_chain (F := G) hc hs htime ho hy
      (hg.1 U ho _ _ (extend_smooth y u) (extend_smooth y v)) hg'
    have h₂ := compatible M h U ho _ _ _ (extend_smooth y X) (extend_smooth y u)
      (extend_smooth y v) y hy
    simp only [nabla, extend_self] at h₂
    have h₃ : d (G (t₀-s^2)) y X = h.g y (C u) v + h.g y u (C v) := h₂
    change HasDerivWithinAt _ (d (G (t₀-s^2)) y X - _) (Icc 0 b) s at h₁
    rw [h₃] at h₁
    exact h₁
  have left (u : Tangent M y) :
      HasDerivWithinAt (fun r => H r (V r) (F u (c r)))
        (B u (V s) + H s (F u y) (P - C (V s))) (Icc 0 b) s := by
    have z := moving_eval hs (uniqueDiffOn_Icc hb s hs) (A := fun r => H r (F u (c r))) (b := B u) hcc hv (fixed u)
    exact z.congr_of_eventuallyEq_of_mem (Eventually.of_forall fun r => (g (t₀-r^2)).symm _ _ _) hs
  have z := moving_eval hs (uniqueDiffOn_Icc hb s hs) (A := fun r => H r (V r))
    (b := fun u => B u (V s) + H s (F u y) (P - C (V s))) hcc hw left
  have sym : ricci h y (W s) (V s) = ricci h y (V s) (W s) :=
    (curvatureIdentities M h y (W s) (V s) X X).2.2.2
  have e : B (W s) (V s) + H s (F (W s) y) (P - C (V s)) +
      H s (V s) (Q - C (W s)) =
      4*s * ricci h y (V s) (W s) + h.g y P (W s) + h.g y (V s) Q := by
    change B _ _ + h.g y (Geometry.extend y (W s) y) _ + h.g y (V s) _ = _
    unfold B
    rw [extend_self, map_sub, map_sub, sym, h.symm y (C (W s)), h.symm y P]
    ring
  rw [e] at z
  exact z

set_option maxHeartbeats 900000 in
theorem isometryOfTransport (hg : IsFlow g (Ico 0 T)) (hb : 0 < b)
    (htime : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T) (hu : t₀-b^2 = u)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (he : orthonormal (g u) (c b) E) (hv : ∀ i, V i b = E i)
    (hV : ∀ i, Transport g t₀ b c (V i)) : IsometryAlong g t₀ b c V := by
  intro r hr i j
  let F := fun s => (g (t₀-s^2)).g (c s) (V i s) (V j s)
  have hd (s) (hs : s ∈ Icc 0 b) : HasDerivWithinAt F 0 (Icc 0 b) s := by
    let k := g (t₀-s^2)
    let y := c s
    have H := moving_metric hg hb htime hc hs (V i) (V j)
      ((-2*s) • sharp k y (ricci k y (V i s))) ((-2*s) • sharp k y (ricci k y (V j s)))
      (hV i s hs) (hV j s hs)
    have e (v w : Tangent M y) : k.g y v (sharp k y (ricci k y w)) = ricci k y w v :=
      metricDual M k y (ricciForm k y w) v
    have sym : ricci k y (V j s) (V i s) = ricci k y (V i s) (V j s) :=
      (curvatureIdentities M k y (V j s) (V i s) (V i s) (V i s)).2.2.2
    apply H.congr_deriv
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [k.symm y (sharp _ _ _),e,e,sym]
    ring
  have hconst : F r = F b := by
    apply (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun s hs => (hd s hs).differentiableWithinAt) _ hr (right_mem_Icc.mpr hb.le)
    intro s hs
    rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb s hs)]
    simp
  apply hconst.trans
  dsimp [F]
  rw [hu,hv,hv]
  exact congrArg (fun P : Matrix (Fin M.dim) (Fin M.dim) ℝ => P i j) he



theorem chartVelocitySmooth (hb : 0 < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    {J : Set ℝ} (hs : J ⊆ Icc 0 b) {a : M} (ha : MapsTo c J (extChartAt M.model a).source) :
    ContDiffOn ℝ ∞ (fun r => components a (c r) (velocity c (Icc 0 b) r)) J := by
  let S := Icc 0 b ∩ c ⁻¹' (extChartAt M.model a).source
  have hS : UniqueDiffOn ℝ S := fun r hr => (uniqueDiffOn_Icc hb r hr.1).inter'
    (hc.continuousOn r hr.1 ((isOpen_extChartAt_source a).mem_nhds hr.2))
  have H : ContDiffOn ℝ ∞ (extChartAt M.model a ∘ c) S :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp
      (hc.mono inter_subset_left) (fun _ h => by simpa using h.2))
  apply ((contDiffOn_infty_iff_derivWithin hS).mp H).2.mono (show J ⊆ S from fun _ h => ⟨hs h,ha h⟩) |>.congr
  intro r hr
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) (c r) :=
    mdifferentiableAt_extChartAt (by simpa using ha hr)
  have hd := hc.mdifferentiableOn (by simp) r (hs hr)
  have hu := (hS r ⟨hs hr,ha hr⟩).uniqueMDiffWithinAt
  have e := mfderiv_comp_mfderivWithin r he (hd.mono (show S ⊆ Icc 0 b from inter_subset_left)) hu
  rw [mfderivWithin_subset inter_subset_left hu hd, mfderivWithin_eq_fderivWithin] at e
  exact congrArg (fun L => L (1 : ℝ)) e.symm


open ConnectionTimeDerivative
open private solutionSmooth chartDet from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
open private timeSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum

set_option maxHeartbeats 1000000 in
theorem ricciCoeffSmooth (hg : IsFlow g (Ico 0 T)) (hn : (Ico 0 T).Nontrivial)
    (a : M) (i j : Fin M.dim) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => components a p.2
      (raiseEnd (g p.1) (ricciForm (g p.1)) p.2 (coordField a i p.2)) j)
      (Ico 0 T ×ˢ (extChartAt M.model a).source) := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  let E := coordField a
  have hE (i) : VectorFieldOn M U (E i) := extend_smooth a _
  let W := fun p : ℝ × M => raiseEnd (g p.1) (ricciForm (g p.1)) p.2 (E i p.2)
  let A := fun p : ℝ × M => Matrix.of fun u v => (g p.1).g p.2 (E u p.2) (E v p.2)
  let R := fun (p : ℝ × M) k => ricci (g p.1) p.2 (E i p.2) (E k p.2)
  let z := fun (p : ℝ × M) k => coframe a k p.2 (W p)
  have hb (k) : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => R p k) (Ico 0 T ×ˢ U) := by
    have h := timeSmooth (F := fun t y => (g t).g y (E i y) (E k y))
      (R := fun t y => -2 * ricci (g t) y (E i y) (E k y))
      ho (convex_Ico _ _) hn (hg.1 U ho _ _ (hE i) (hE k))
      (fun t ht y _ => hg.2 t ht y _ _)
    apply (h.div₀ (contMDiffOn_const (c := (-2:ℝ))) (fun _ _ => by norm_num)).congr
    intro y _
    simp [R]
  refine solutionSmooth (S := Ico 0 T ×ˢ U) A R z
    (fun i j => hg.1 U ho _ _ (hE i) (hE j)) hb
    (fun p hp => chartDet _ _ _ hp.2) ?_ j
  intro p hp
  funext k
  have e : R p k = (g p.1).g p.2 (E k p.2) (W p) :=
    (metricDual M (g p.1) p.2 (ricciForm (g p.1) p.2 (E i p.2)) _).symm
  change _ = R p k
  rw [e]
  conv_rhs => rw [← coframe_span hp.2 (W p)]

  simp [A,z,E,Matrix.mulVec,dotProduct,mul_comm]
def chartColumn (c : ℝ → M) (b : ℝ) (G : ℝ → RiemannianMetric M)
    (B : ∀ r, Tangent M (c r) →ₗ[ℝ] Tangent M (c r)) (a : M) (i : Fin M.dim) (r : ℝ) :=
  components a (c r) (B r (coordField a i (c r)) -
    leviCivita (G r) (coordField a i) (c r) (velocity c (Icc 0 b) r))
def rootRate (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (c : ℝ → M)
    (r : ℝ) : Tangent M (c r) →ₗ[ℝ] Tangent M (c r) :=
  (-2*r) • raiseEnd (g (t₀-r^2)) (ricciForm (g (t₀-r^2))) (c r)

set_option maxHeartbeats 1200000 in
theorem smoothColumn (hg : IsFlow g (Ico 0 T)) (hn : (Ico 0 T).Nontrivial)
    (hb : 0 < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Ico 0 T))
    {J : Set ℝ} (hs : J ⊆ Icc 0 b) {a : M} (ha : MapsTo c J (extChartAt M.model a).source)
    (i : Fin M.dim) :
    ContDiffOn ℝ ∞ (chartColumn c b (fun r => g (t₀-r^2)) (rootRate g t₀ c) a i) J := by
  let u := fun r : ℝ => t₀-r^2
  let D := velocity c (Icc 0 b)
  let E := coordField a
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hE (k) : VectorFieldOn M U (E k) := extend_smooth a _
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞ (fun r => (u r,c r)) J :=
    (show ContDiff ℝ ∞ u by unfold u; fun_prop).contMDiff.contMDiffOn.prodMk (hc.mono hs)
  have hv := chartVelocitySmooth hb hc hs ha
  apply contDiffOn_pi.mpr
  intro j
  have h₁ := (ricciCoeffSmooth hg hn a i j).comp hp (fun r hr => ⟨hm (hs hr),ha hr⟩)
  have h₂ (k) := (connectionSmooth (convex_Ico _ _) hg.1 ho (hE k) (hE i) a j).comp
    hp (fun r hr => ⟨hm (hs hr),ha hr,ha hr⟩)
  have h₃ (k : Fin M.dim) := ((contDiffOn_pi.mp hv) k).mul (contMDiffOn_iff_contDiffOn.mp (h₂ k))
  have h₄ : ContDiffOn ℝ ∞ (fun r : ℝ => -2*r) J := by fun_prop
  apply ((h₄.mul (contMDiffOn_iff_contDiffOn.mp h₁)).sub (ContDiffOn.sum (s := Finset.univ) fun k _ => h₃ k)).congr
  intro r hr
  let L := leviLinear (g (u r)) (diff_of_smooth ho (ha hr) (hE i))
  let α := coframe a j (c r)
  change α ((-2*r) • raiseEnd (g (u r)) (ricciForm (g (u r))) (c r) (E i (c r)) -
    L (D r)) = -2*r * α (raiseEnd (g (u r)) (ricciForm (g (u r))) (c r) (E i (c r))) -
      ∑ k, components a (c r) (D r) k * α (L (E k (c r)))
  rw [map_sub,map_smul,smul_eq_mul]
  congr 1
  conv_lhs => rw [← decompose (ha hr) (D r)]
  simp only [E,map_sum,map_smul,smul_eq_mul]

private theorem realDeriv {f : ℝ → ℝ} {l : ℝ →L[ℝ] ℝ} {S : Set ℝ} {s : ℝ}
    (h : HasFDerivWithinAt f l S s) : HasDerivWithinAt f (l 1) S s :=
  h.hasDerivWithinAt

set_option maxHeartbeats 1200000 in
theorem transportInChart (hb : 0 < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    {s : ℝ} (hs : s ∈ Icc 0 b) {a : M} (ha : c s ∈ (extChartAt M.model a).source)
    (W : ∀ r, Tangent M (c r)) (hw : Transport g t₀ b c W) :
    let f := fun q => components a (c q) (W q)
    let L := chartColumn c b (fun r => g (t₀-r^2)) (rootRate g t₀ c) a
    HasDerivWithinAt f (∑ j, f s j • L j s) (Icc 0 b) s := by
  intro f L
  apply hasDerivWithinAt_pi.mpr
  intro i
  let y := c s
  let h := g (t₀-s^2)
  let D := velocity c (Icc 0 b) s
  let R := rootRate g t₀ c s
  let α := coframe a i
  let β := covectorD h (Geometry.extend y D) α y
  let C := fun v => leviCivita h (Geometry.extend y v) y D
  let S := (extChartAt M.model a).source ∩ (extChartAt M.model y).source
  have ho : IsOpen S := (isOpen_extChartAt_source a).inter (isOpen_extChartAt_source y)
  have hy : y ∈ S := ⟨ha,mem_extChartAt_source _⟩
  have hα : CovectorFieldOn M S α := fun U hu hu' => coframe_smooth i U hu (hu'.trans inter_subset_left)
  have hD := (extend_smooth y D).mono (show S ⊆ _ from inter_subset_right)
  have fixed (v : Tangent M y) : HasDerivWithinAt (fun r => α (c r) (Geometry.extend y v (c r)))
      (β v + α y (C v)) (Icc 0 b) s := by
    have hz := (extend_smooth y v).mono (show S ⊆ _ from inter_subset_right)
    have e := covectorD_eval h ho hy hα hD hz
    simp only [dualD,nabla,extend_self] at e
    unfold β C
    rw [e,sub_add_cancel]
    have H := (diff_scalar_on ho hy (hα S ho Subset.rfl _ hz)).hasMFDerivAt
    have K := H.comp_hasMFDerivWithinAt s
      ((hc.mdifferentiableOn (by simp) s hs).hasMFDerivWithinAt)
    have K₁ := K.hasFDerivWithinAt
    have K₂ := realDeriv K₁
    exact K₂
  have H := moving_eval hs (uniqueDiffOn_Icc hb s hs) (V := W) (A := fun r => α (c r))
    (D := R (W s) - C (W s)) (b := fun v => β v + α y (C v))
    (hc.continuousOn s hs) (hw s hs) fixed
  apply H.congr_deriv
  have hβ (j) : β (coordField a j y) = -α y (leviCivita h (coordField a j) y D) := by
    have hz := (extend_smooth a (basis a j)).mono (show S ⊆ _ from inter_subset_left)
    have e := covectorD_eval h ho hy hα hD hz
    have eq : (fun z => α z (coordField a j z)) =ᶠ[𝓝 y]
        (fun _ => components a a (basis a j) i) := by
      filter_upwards [ho.mem_nhds hy] with z hz'
      have hh : components a z (coordField a j z) = components a a (basis a j) :=
        ((isInvertible_mfderiv_extChartAt hz'.1).inverse_apply_eq.mp rfl).symm
      exact congrFun hh i
    unfold coordField at eq ⊢
    simp only [dualD,nabla,extend_self,d_congr eq] at e
    rw [e,d,mfderiv_const]
    exact zero_sub _
  rw [map_sub,add_assoc,add_sub_cancel]
  change β (W s) + α y (R (W s)) = _
  conv_lhs => rw [← decompose ha (W s)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hβ j]
  change f s j * -α y _ + f s j * α y _ = f s j * α y (R _ - _)
  rw [map_sub,← mul_add,neg_add_eq_sub]

theorem smoothOfTransport (hg : IsFlow g (Ico 0 T)) (hb : 0 < b)
    (htime : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hV : ∀ i, Transport g t₀ b c (V i)) : SmoothFields b c V := by
  have ht := htime 0 (left_mem_Icc.mpr hb.le)
  have hT := ht.1.trans_lt ht.2
  have hn : (Ico 0 T).Nontrivial := ⟨0,left_mem_Ico.mpr hT,T/2,⟨(half_pos hT).le,half_lt_self hT⟩,(half_pos hT).ne⟩
  apply smoothFieldsOfSystems hb
  intro i r hr
  let S := Icc 0 b ∩ c ⁻¹' (extChartAt M.model (c r)).source
  have hs : S ∈ 𝓝[Icc 0 b] r := inter_mem self_mem_nhdsWithin
    (hc.continuousOn r hr ((isOpen_extChartAt_source (c r)).mem_nhds (mem_extChartAt_source _)))
  refine ⟨S,chartColumn c b (fun q => g (t₀-q^2)) (rootRate g t₀ c) (c r),hs,
    inter_subset_left,?_,?_⟩
  · exact smoothColumn hg hn hb hc (fun {_} h => htime _ h) inter_subset_left (fun _ h => h.2)
  · exact fun s h => transportInChart hb hc h.1 h.2 _ (hV i)

private theorem modelDeriv {f : ℝ → Model M} {l : ℝ →L[ℝ] Model M} {S : Set ℝ} {s : ℝ}
    (h : HasFDerivWithinAt f l S s) : HasDerivWithinAt f (l 1) S s := h.hasDerivWithinAt

set_option maxHeartbeats 1000000 in
theorem speedOnRectangle {a : M → ℝ → M} {U : Set M} {J : Set ℝ} (hU : IsOpen U)
    (hJ : Convex ℝ J) (hn : J.Nontrivial) (hs : J ⊆ Icc 0 b)
    (ha : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun p : M × ℝ => a p.1 p.2) (U ×ˢ Icc 0 b))
    (hg : SmoothMetrics g (Ico 0 T)) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (x : M) (hx : ∀ z ∈ U, ∀ r ∈ J, a z r ∈ (extChartAt M.model x).source) :
    ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => speedSq (g (t₀-p.2^2)) (a p.1) (Icc 0 b) p.2) (U ×ˢ J) := by
  let e := extChartAt M.model x
  let v := fun r z => components x (a z r) (velocity (a z) (Icc 0 b) r)
  have hA := ha.mono (prod_mono (Subset.rfl : U ⊆ U) hs)
  have hm : MapsTo (fun p : M × ℝ => a p.1 p.2) (U ×ˢ J) e.source :=
    fun _ h => hx _ h.1 _ h.2
  have he : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Model M) ∞
      (fun p : M × ℝ => e (a p.1 p.2)) (U ×ˢ J) :=
    contMDiffOn_extChartAt.comp hA (by intro p hp; simpa [e] using hm hp)
  have hw (i) : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => v p.2 p.1 i) (U ×ˢ J) := by
    have hf := (contMDiffOn_pi_module_iff.mp he i).comp
      (contMDiffOn_snd.prodMk contMDiffOn_fst)
      (show MapsTo (fun p : ℝ × M => (p.2,p.1)) (J ×ˢ U) (U ×ˢ J) from fun _ h => ⟨h.2,h.1⟩)
    have hd (r) (hr : r ∈ J) (z) (hz : z ∈ U) :
        HasDerivWithinAt (fun t => e (a z t) i) (v r z i) J r := by
      have hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (a z) (Icc 0 b) :=
        ha.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ h => ⟨hz,h⟩)
      have hh : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (a z r) :=
        mdifferentiableAt_extChartAt (by simpa using hx z hz r hr)
      have H := hh.hasMFDerivAt.comp_hasMFDerivWithinAt r
        ((hc.mdifferentiableOn (by simp) r (hs hr)).hasMFDerivWithinAt)
      exact (hasDerivWithinAt_pi.mp (modelDeriv H.hasFDerivWithinAt) i).mono hs
    have H := timeSmooth (F := fun t z => e (a z t) i) hU hJ hn hf hd
    exact H.comp (contMDiffOn_snd.prodMk contMDiffOn_fst)
      (show MapsTo (fun p : M × ℝ => (p.2,p.1)) (U ×ˢ J) (J ×ˢ U) from fun _ h => ⟨h.2,h.1⟩)
  have ht' : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => t₀-p.2^2) (U ×ˢ J) :=
    (show ContDiff ℝ ∞ (fun r : ℝ => t₀-r^2) by fun_prop).contMDiff.comp_contMDiffOn contMDiffOn_snd
  have hf (i) : VectorFieldOn M e.source (coordField x i) := extend_smooth x _
  have hk (i j) := (hg _ (isOpen_extChartAt_source x) _ _ (hf i) (hf j)).comp
    (ht'.prodMk hA) (fun p hp => ⟨ht _ (hs hp.2),hm hp⟩)
  apply (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
    contMDiffOn_finsetSum (t := Finset.univ) fun j _ =>
      (hw i).mul ((hw j).mul (hk j i))).congr
  intro p hp
  rw [speedSq,← coordQuad_components _ (hm hp)]
  simp only [v,coordQuad,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,Pi.mul_apply,Function.comp_apply]

theorem densitySmooth {a : M → ℝ → M} {U : Set M} (hU : IsOpen U) (hb : 0 < b)
    (ha : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun p : M × ℝ => a p.1 p.2) (U ×ˢ Icc 0 b))
    (hg : IsFlow g (Ico 0 T)) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T) :
    ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => densityAt g t₀ b a p.1 p.2) (U ×ˢ Icc 0 b) := by
  have hh := ht 0 (left_mem_Icc.mpr hb.le)
  have hT := hh.1.trans_lt hh.2
  have hn : (Ico 0 T).Nontrivial :=
    ⟨0,left_mem_Ico.mpr hT,T/2,⟨(half_pos hT).le,half_lt_self hT⟩,(half_pos hT).ne⟩
  have ht' : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => t₀-p.2^2) (U ×ˢ Icc 0 b) :=
    (show ContDiff ℝ ∞ (fun r : ℝ => t₀-r^2) by fun_prop).contMDiff.comp_contMDiffOn contMDiffOn_snd
  have hR := (scalar_smooth hg (convex_Ico _ _) hn).comp (ht'.prodMk ha)
    (fun _ h => ⟨ht _ h.2,mem_univ _⟩)
  have hw : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => 2*p.2^2) (U ×ˢ Icc 0 b) :=
    (show ContDiff ℝ ∞ (fun r : ℝ => 2*r^2) by fun_prop).contMDiff.comp_contMDiffOn contMDiffOn_snd
  unfold densityAt
  refine ContMDiffOn.add (ContMDiffOn.div₀ ?_ contMDiffOn_const (by intros; norm_num)) (hw.mul hR)
  rintro ⟨z,r⟩ ⟨hz,hr⟩
  let x := a z r
  have he := ha.continuousOn (z,r) ⟨hz,hr⟩
    ((isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x))
  obtain ⟨W,hW,N,hN,hsub⟩ := mem_nhdsWithin_prod_iff.mp he
  rw [hU.nhdsWithin_eq hz] at hW
  obtain ⟨O,ho,hO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ho
  let V := U ∩ interior W
  let J := Metric.ball r ε ∩ Icc 0 b
  have hv : IsOpen V := hU.inter isOpen_interior
  have hzv : z ∈ V := ⟨hz,mem_interior_iff_mem_nhds.mpr hW⟩
  have hrj : r ∈ J := ⟨Metric.mem_ball_self hε,hr⟩
  have hj : Convex ℝ J := (convex_ball _ _).inter (convex_Icc _ _)
  have hnJ : J.Nontrivial := by
    rw [hj.nontrivial_iff_nonempty_interior,interior_inter,Metric.isOpen_ball.interior_eq,interior_Icc]
    have hcl : r ∈ closure (Ioo 0 b) := by rwa [closure_Ioo hb.ne]
    exact mem_closure_iff.mp hcl _ Metric.isOpen_ball hrj.1
  have H := speedOnRectangle hv hj hnJ inter_subset_right
    (ha.mono (prod_mono inter_subset_left Subset.rfl)) hg.1 ht x
    (fun y hy s hs => hsub (show (y,s) ∈ W ×ˢ N from
      ⟨interior_subset hy.2,hO ⟨hball hs.1,hs.2⟩⟩))
  apply (H (z,r) ⟨hzv,hrj⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_prod_iff.mpr ⟨V,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hzv),J,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin,
    Subset.rfl⟩

def UniformDensityHessian (M : Manifold) : Prop :=
  ∀ {g : ℝ → RiemannianMetric M} {T t₀ δ : ℝ} {A : Addition M} {B : Logarithm M} {ρ : ℝ},
    Closed M → IsFlow g (Ico 0 T) → t₀ ∈ Ico 0 T → 0 < δ →
    AdditionData g t₀ A B ρ → ∀ x : M, ∀ W : Set M, IsOpen W → x ∈ W →
    ∃ (U : Set M) (D : ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ 0 < D ∧
      ∀ u ∈ Icc 0 t₀, ∀ b : ℝ, δ ≤ b → t₀-b^2 = u →
      ∀ c : ℝ → M, c b ∈ U → ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b) →
      ∀ E : Frame M (c b), orthonormal (g u) (c b) E →
      ∀ V : Fin M.dim → ∀ r, Tangent M (c r),
        (∀ i, V i b = E i) → (∀ i, Transport g t₀ b c (V i)) →
        IsometryAlong g t₀ b c V →
        let a := vary A B t₀ u b c E V
        let F := densityAt g t₀ b a
        ∀ z ∈ U, ∀ r ∈ Icc 0 b, ∀ v : Tangent M z,
          |hess (g u) (fun w => F w r) z v v| ≤
            D * (1 + speedSq (g t₀) c (Icc 0 b) r) * (g u).g z v v

theorem uniformFamily_of_densityHessian (bound : ∀ M, UniformDensityHessian M) :
    Specs.IndexGeometry.GEO12.Support.LengthFamily.uniformFamily := by
  apply uniformFamily_of_estimate
  intro M g T t₀ δ A B ρ h hg ht hd hA x W hw hx
  obtain ⟨N,hn,hxn,H⟩ := smoothNeighborhood h hg ht hA x
  obtain ⟨U,D,hu,hxu,hs,hD,H'⟩ := bound M h hg ht hd hA x (W ∩ N) (hw.inter hn) ⟨hx,hxn⟩
  refine ⟨U,D,hu,hxu,hs.trans inter_subset_left,hD,?_⟩
  intro u hut b hb he c hy hc E he' V hv hV
  have hb' := hd.trans_le hb
  have hm (r) (hr : r ∈ Icc 0 b) : t₀-r^2 ∈ Ico 0 T :=
    ⟨by nlinarith [hut.1,hr.1,hr.2],(sub_le_self _ (sq_nonneg _)).trans_lt ht.2⟩
  have hiso := isometryOfTransport hg hb' hm he hc he' hv hV
  have hfields := smoothOfTransport hg hb' hm hc hV
  have ha := (H u hut b hb' he c (hs hy).2 hc E he' V hfields hiso).mono
    (prod_mono (hs.trans inter_subset_right) Subset.rfl)
  exact ⟨ha,densitySmooth hu hb' ha hg hm,H' u hut b hb he c hy hc E he' V hv hV hiso⟩

end IndexGeometry.GEO12.Support.LengthFamily


/-!
## Uniform Hessian estimate

In a fixed pair of charts the competing position depends on two sets of
parameters. Only the running time, position and scaled moving frame change
along the curve. Divide their derivative by the square root of one plus
the fixed-metric speed squared. The kinetic term then picks up precisely
the reciprocal of this weight. The normalized derivative remains bounded
by the transport equation.

To prove a uniform estimate near x, let both endpoints tend to x along
an arbitrary ultrafilter of evaluations. Compactness gives limits of the
remaining parameters. The limiting displacement is zero, so the formula
using the local addition is smooth there. Two spatial derivatives of the
normalized density are continuous up to this limit.
-/

namespace IndexGeometry.GEO12.Support.LengthFamily
namespace Estimate
open private decompose from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum


/- Derivatives in the last variable and compactness. -/
section
variable {M : Manifold}
section Calculus
variable {P L : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {S : Set P} {p : P} {z : L} {G : P × L → ℝ}

def diffZ (S : Set P) (G : P × L → ℝ) (q : P × L) (v : L) :=
  fderivWithin ℝ G (S ×ˢ univ) q (0,v)

def secondZ (S : Set P) (G : P × L → ℝ) (q : P × L) (v w : L) :=
  fderivWithin ℝ (fderivWithin ℝ G (S ×ˢ univ)) (S ×ˢ univ) q (0,v) (0,v) -
  diffZ S G q w

theorem applyLimit {ι R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] {l : Filter ι}
    {f : ι → P →L[ℝ] R} {x : ι → P} {A : P →L[ℝ] R} {y : P}
    (hf : Tendsto f l (𝓝 A)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (A y)) :=
  (show Continuous (fun z : (P →L[ℝ] R) × P => z.1 z.2) by fun_prop).continuousAt.tendsto.comp
    (hf.prodMk_nhds hx)

theorem secondZ_cont {ι : Type} {l : Filter ι} {q : P × L} {d a : L}
    {u : ι → P × L} {v w : ι → L} (hu : UniqueDiffOn ℝ S)
    (hq : q ∈ S ×ˢ (univ : Set L)) (hg : ContDiffWithinAt ℝ ∞ G (S ×ˢ univ) q)
    (ht : Tendsto u l (𝓝 q)) (hm : ∀ᶠ i in l, (u i).1 ∈ S)
    (hv : Tendsto v l (𝓝 d)) (hw : Tendsto w l (𝓝 a)) :
    Tendsto (fun i => secondZ S G (u i) (v i) (w i)) l (𝓝 (secondZ S G q d a)) := by
  have h₁ := hg.fderivWithin_right (m := ∞) (hu.prod uniqueDiffOn_univ) (by simp) hq
  have h₂ := h₁.fderivWithin_right (m := ∞) (hu.prod uniqueDiffOn_univ) (by simp) hq
  have H := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := S ×ˢ (univ : Set L)) _ ht (hm.mono fun _ h => ⟨h,mem_univ _⟩)
  have V := (tendsto_const_nhds (x := (0:P))).prodMk_nhds hv
  have W := (tendsto_const_nhds (x := (0:P))).prodMk_nhds hw
  exact (applyLimit (applyLimit (h₂.continuousWithinAt.tendsto.comp H) V) V).sub
    (applyLimit (h₁.continuousWithinAt.tendsto.comp H) W)

theorem partial_Z (hp : p ∈ S) (hg : DifferentiableWithinAt ℝ G (S ×ˢ univ) (p,z))
    (v : L) : fderiv ℝ (fun w => G (p,w)) z v = diffZ S G (p,z) v := by
  have h := hg.hasFDerivWithinAt.comp_hasFDerivAt z
    ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    (by filter_upwards with y using ⟨hp,mem_univ _⟩)
  exact congrArg (fun D => D v) h.fderiv

theorem second_Z (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hg : ContDiffWithinAt ℝ 2 G (S ×ˢ univ) (p,z)) (v : L) :
    HasFDerivAt (fun w => diffZ S G (p,w) v)
      (((fderivWithin ℝ (fderivWithin ℝ G (S ×ˢ univ)) (S ×ˢ univ) (p,z)).flip (0,v)).comp
        (ContinuousLinearMap.inr ℝ P L)) z := by
  have h := hg.fderivWithin_right (m := 1) (hu.prod uniqueDiffOn_univ) (by norm_num) ⟨hp,mem_univ _⟩
  have H := ((h.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const (0,v) _ _))
  simp only [ContinuousLinearMap.comp_zero, zero_add] at H
  exact H.comp_hasFDerivAt z ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    (by filter_upwards with y using ⟨hp,mem_univ _⟩)

end Calculus

section Compact
variable {ι X : Type} [TopologicalSpace X] {l : Ultrafilter ι}

theorem cluster {K : Set X} (hk : IsCompact K) (f : ι → X)
    (h : ∀ᶠ i in (l : Filter ι), f i ∈ K) :
    ∃ x ∈ K, Tendsto f (l : Filter ι) (𝓝 x) :=
  hk.ultrafilter_le_nhds' (l.map f) h

theorem boundedCluster {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ι → E) (C : ℝ)
    (h : ∀ᶠ i in (l : Filter ι), ‖f i‖ ^ 2 ≤ C) :
    ∃ x, Tendsto f (l : Filter ι) (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := cluster (l := l) (isCompact_closedBall (0:E) (Real.sqrt C)) f
    (h.mono fun i hi => by simpa [Metric.mem_closedBall] using Real.le_sqrt_of_sq_le hi)
  exact ⟨x,hx⟩

end Compact

/-- An unbounded family near the diagonal would yield an ultrafilter
with both points tending to x and values tending to positive infinity. -/
theorem uniformOfLimits {ι X : Type} [TopologicalSpace X] (x : X) (y z : ι → X) (f : ι → ℝ)
    (h : ∀ l : Ultrafilter ι, Tendsto y (l : Filter ι) (𝓝 x) →
      Tendsto z (l : Filter ι) (𝓝 x) → ∃ a, Tendsto f (l : Filter ι) (𝓝 a)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ D : ℝ, 0 < D ∧
      ∀ i, y i ∈ U → z i ∈ U → f i ≤ D := by
  by_contra! H
  let F := fun i => ((y i,z i),f i)
  let L := 𝓝 (x,x) ×ˢ (atTop : Filter ℝ)
  have hL : NeBot (comap F L) := by
    apply comap_neBot
    intro s hs
    obtain ⟨A,hA,B,hB,hsub⟩ := mem_prod_iff.mp hs
    obtain ⟨C,hC,D,hD,he⟩ := mem_nhds_prod_iff.mp hA
    obtain ⟨r,hr⟩ := mem_atTop_sets.mp hB
    obtain ⟨i,hi,hj,hk⟩ := H (interior (C ∩ D)) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (inter_mem hC hD)) (max 1 r) (lt_max_of_lt_left zero_lt_one)
    exact ⟨i,hsub (show F i ∈ A ×ˢ B from
      ⟨he ⟨(interior_subset hi).1,(interior_subset hj).2⟩,hr _ ((le_max_right _ _).trans hk.le)⟩)⟩
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (comap F L)
  have ht : Tendsto F (l : Filter ι) L := tendsto_iff_comap.mpr hl
  have h₁ : Tendsto (fun i => (y i,z i)) (l : Filter ι) (𝓝 (x,x)) := tendsto_fst.comp ht
  have h₂ : Tendsto f (l : Filter ι) atTop := tendsto_snd.comp ht
  rw [nhds_prod_eq] at h₁
  obtain ⟨a,ha⟩ := h l h₁.fst h₁.snd
  exact not_tendsto_atTop_of_tendsto_nhds ha h₂

abbrev Col (M : Manifold) := Fin M.dim → Model M
/-- A time, a chart position, and a matrix of moving vectors or terminal coordinates. -/
abbrev Pack (M : Manifold) := ℝ × Model M × Col M
abbrev Base (M : Manifold) := Pack M × Pack M
abbrev Aug (M : Manifold) := Base M × Pack M × ℝ

def packSet (M : Manifold) (t₀ : ℝ) : Set (Pack M) := Icc 0 t₀ ×ˢ univ
def baseSet (M : Manifold) (t₀ : ℝ) : Set (Base M) := packSet M t₀ ×ˢ packSet M t₀
def augSet (M : Manifold) (t₀ : ℝ) : Set (Aug M) := baseSet M t₀ ×ˢ univ

theorem baseUD {t₀ : ℝ} (ht : 0 < t₀) : UniqueDiffOn ℝ (baseSet M t₀) :=
  ((uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ).prod ((uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ)

def disp (v e : Col M) (w : Model M) : Model M :=
  ∑ i, (∑ j, w j * e j i) • v i

theorem dispSmooth : ContDiff ℝ ∞ (fun p : Col M × Col M × Model M => disp p.1 p.2.1 p.2.2) := by
  unfold disp
  fun_prop

def quadratic (g : ℝ → RiemannianMetric M) (a : M) (s : ℝ) (y : M) (v : Model M) : ℝ :=
  (g s).g y (inFrame a y v) (inFrame a y v)

def pos (A : Addition M) (B : Logarithm M) (a x : M) (q : Base M × Model M) : M :=
  let m := (extChartAt M.model a).symm q.1.1.2.1
  let y := (extChartAt M.model x).symm q.1.2.2.1
  let z := (extChartAt M.model x).symm q.2
  let d := disp q.1.1.2.2 q.1.2.2.2 (components x y (B q.1.2.1 y z))
  A q.1.1.1 m (inFrame a m d)

def posC (A : Addition M) (B : Logarithm M) (a x : M) :=
  extChartAt M.model a ∘ pos A B a x

def kin (A : Addition M) (B : Logarithm M) (a x : M) (t₀ : ℝ)
    (q : Aug M × Model M) : Model M :=
  fderivWithin ℝ (posC A B a x) (baseSet M t₀ ×ˢ univ) (q.1.1,q.2) ((q.1.2.1,0),0)

/-- Density divided by one plus the fixed-metric speed squared. The last scalar
parameter is the root time divided by the square root of this weight. -/
def modelF (g : ℝ → RiemannianMetric M) (A : Addition M) (B : Logarithm M) (a x : M) (t₀ : ℝ)
    (q : Aug M × Model M) : ℝ :=
  let y := pos A B a x (q.1.1,q.2)
  let s := q.1.1.1.1
  quadratic g a s y (kin A B a x t₀ q)/2 + 2*q.1.2.2^2 * scalar (g s) y
end

/- The position formula at coincident endpoints. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
def center (a x : M) (s u : ℝ) (V E : Col M) : Base M × Model M :=
  (( (s,extChartAt M.model a a,V), (u,extChartAt M.model x x,E)),extChartAt M.model x x)

theorem selfInverse (a : M) (ha : (extChartAt M.model a).target ∈ 𝓝 (extChartAt M.model a a)) :
    ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (extChartAt M.model a).symm (extChartAt M.model a a) :=
  (contMDiffOn_extChartAt_symm a _ ((extChartAt M.model a).map_source
    (mem_extChartAt_source a))).contMDiffAt ha

set_option maxHeartbeats 1200000 in
theorem posSmooth (hA : AdditionData g t₀ A B ρ) (a x : M) {s u : ℝ}
    (hs : s ∈ Icc 0 t₀) (hu : u ∈ Icc 0 t₀) (V E : Col M)
    (ha : (extChartAt M.model a).target ∈ 𝓝 (extChartAt M.model a a))
    (hx : (extChartAt M.model x).target ∈ 𝓝 (extChartAt M.model x x)) :
    pos A B a x (center a x s u V E) = a ∧
    ContMDiffWithinAt 𝓘(ℝ, Base M × Model M) M.model ∞ (pos A B a x)
      (baseSet M t₀ ×ˢ univ) (center a x s u V E) := by
  obtain ⟨U,_,hxU,H⟩ := hA.diagonal x
  obtain ⟨_,_,hz,hB⟩ := H u hu x hxU x hxU
  let Q := Base M × Model M
  let q := center a x s u V E
  let S := baseSet M t₀ ×ˢ (univ : Set (Model M))
  let m := fun p : Q => (extChartAt M.model a).symm p.1.1.2.1
  let y := fun p : Q => (extChartAt M.model x).symm p.1.2.2.1
  let z := fun p : Q => (extChartAt M.model x).symm p.2
  let w := fun p : Q => components x (y p) (B p.1.2.1 (y p) (z p))
  let d := fun p : Q => disp p.1.1.2.2 p.1.2.2.2 (w p)
  have hm : m q = a := (extChartAt M.model a).left_inv (mem_extChartAt_source a)
  have hy : y q = x := (extChartAt M.model x).left_inv (mem_extChartAt_source x)
  have hz' : z q = x := hy
  have hd : d q = 0 := by
    change disp V E (components x (y q) (B u (y q) (z q))) = 0
    rw [hy,hz',hz]
    rw [show components x x 0 = 0 from map_zero (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) x)]
    simp [disp]
  constructor
  · change A s (m q) (inFrame a (m q) (d q)) = a
    rw [hm,hd]
    simpa [inFrame] using hA.zero s hs a
  have h₁ : ContMDiffWithinAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun p : Q => p.1.2.1) S q :=
    (show ContDiff ℝ ∞ (fun p : Q => p.1.2.1) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt
  have h₂ : ContMDiffWithinAt 𝓘(ℝ,Q) 𝓘(ℝ,ℝ) ∞ (fun p : Q => p.1.1.1) S q :=
    (show ContDiff ℝ ∞ (fun p : Q => p.1.1.1) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt
  have hM : ContMDiffWithinAt 𝓘(ℝ,Q) M.model ∞ m S q :=
    (selfInverse a ha).comp_contMDiffWithinAt q
      ((show ContDiff ℝ ∞ (fun p : Q => p.1.1.2.1) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt)
  have hY : ContMDiffWithinAt 𝓘(ℝ,Q) M.model ∞ y S q :=
    (selfInverse x hx).comp_contMDiffWithinAt q
      ((show ContDiff ℝ ∞ (fun p : Q => p.1.2.2.1) by fun_prop).contDiffAt.contDiffWithinAt.contMDiffWithinAt)
  have hZ : ContMDiffWithinAt 𝓘(ℝ,Q) M.model ∞ z S q :=
    (selfInverse x hx).comp_contMDiffWithinAt q contDiffWithinAt_snd.contMDiffWithinAt
  have hW : ContDiffWithinAt ℝ ∞ w S q := by
    apply contMDiffWithinAt_iff_contDiffWithinAt.mp
    exact (hB x (mem_extChartAt_source x)).comp_of_eq (h₁.prodMk (hY.prodMk hZ))
      (fun p hp => ⟨hp.1.2.1,mem_univ _⟩) (by simp only [hy,hz']; rfl)
  have hD : ContDiffWithinAt ℝ ∞ d S q :=
    dispSmooth.contDiffAt.comp_contDiffWithinAt q
      ((show ContDiffWithinAt ℝ ∞ (fun p : Q => p.1.1.2.2) S q by fun_prop).prodMk
        ((show ContDiffWithinAt ℝ ∞ (fun p : Q => p.1.2.2.2) S q by fun_prop).prodMk hW))
  have h := hA.smooth s hs a a (mem_extChartAt_source _) 0
    (by simpa [inFrame] using hA.positive)
  exact h.comp_of_eq (h₂.prodMk (hM.prodMk hD.contMDiffWithinAt))
    (fun p hp => ⟨hp.1.1.1,mem_univ _⟩) (by simp only [hm,hd]; rfl)
end

/- Regularity of the normalized model density. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
theorem quadraticSmooth {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {S : Set R} {q : R} {t : R → ℝ} {m : R → M} {v : R → Model M}
    (hg : SmoothMetrics g (Ico 0 T)) (a : M)
    (he : m q ∈ (extChartAt M.model a).source)
    (ht : ContDiffWithinAt ℝ ∞ t S q) (hm : ContMDiffWithinAt 𝓘(ℝ,R) M.model ∞ m S q)
    (hv : ContDiffWithinAt ℝ ∞ v S q) (hsub : MapsTo t S (Ico 0 T)) (hq : q ∈ S) :
    ContDiffWithinAt ℝ ∞ (fun p => quadratic g a (t p) (m p) (v p)) S q := by
  let U := (extChartAt M.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hf (i) : VectorFieldOn M U (coordField a i) := by
    exact Transport.Native.extend_smooth a _
  have hk (i j) : ContDiffWithinAt ℝ ∞ (fun p => (g (t p)).g (m p)
      (coordField a i (m p)) (coordField a j (m p))) S q := by
    have h := hg _ ho _ _ (hf i) (hf j) (t q,m q) ⟨hsub hq,he⟩
    apply contMDiffWithinAt_iff_contDiffWithinAt.mp
    exact (h.comp q ((ht.contMDiffWithinAt.prodMk hm).mono
      (inter_subset_left (t := m ⁻¹' U))) (show MapsTo (fun p => (t p,m p)) (S ∩ m ⁻¹' U) (Ico 0 T ×ˢ U) from fun _ hp => ⟨hsub hp.1,hp.2⟩)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (hm.continuousWithinAt (ho.mem_nhds he)))
  have hV := contDiffWithinAt_pi.mp hv
  apply (ContDiffWithinAt.sum (s := Finset.univ) fun i _ =>
    ContDiffWithinAt.sum (s := Finset.univ) fun j _ =>
      (hV i).mul ((hV j).mul (hk j i))).congr
  all_goals
    intros
    simp only [quadratic,inFrame,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,Finset.mul_sum]

set_option maxHeartbeats 1300000 in
theorem modelSmooth (hg : IsFlow g (Ico 0 T)) (ht : 0 < t₀) (ht' : t₀ < T)
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => scalar (g p.1) p.2) (Ico 0 T ×ˢ univ))
    (a x : M) (q : Aug M × Model M) (hq : q ∈ augSet M t₀ ×ˢ univ)
    (hp : ContMDiffWithinAt 𝓘(ℝ, Base M × Model M) M.model ∞ (pos A B a x)
      (baseSet M t₀ ×ˢ univ) (q.1.1,q.2))
    (he : pos A B a x (q.1.1,q.2) ∈ (extChartAt M.model a).source) :
    ContDiffWithinAt ℝ ∞ (modelF g A B a x t₀) (augSet M t₀ ×ˢ univ) q := by
  let Q := Aug M × Model M
  let S := augSet M t₀ ×ˢ (univ : Set (Model M))
  let f := fun p : Q => (p.1.1,p.2)
  let t := fun p : Q => p.1.1.1.1
  have hf : ContDiffWithinAt ℝ ∞ f S q := by unfold f; fun_prop
  have hsub : MapsTo f S (baseSet M t₀ ×ˢ univ) := fun _ h => ⟨h.1.1,mem_univ _⟩
  have htq : ContDiffWithinAt ℝ ∞ t S q := by unfold t; fun_prop
  have hm := hp.comp q hf.contMDiffWithinAt hsub
  have htime : MapsTo t S (Ico 0 T) := fun _ h => ⟨h.1.1.1.1.1,h.1.1.1.1.2.trans_lt ht'⟩
  have hc : ContDiffWithinAt ℝ ∞ (posC A B a x) (baseSet M t₀ ×ˢ univ) (f q) :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((contMDiffAt_extChartAt' (by simpa using he)).comp_contMDiffWithinAt _ hp)
  have hd := hc.fderivWithin_right (m := ∞) ((baseUD ht).prod uniqueDiffOn_univ)
    (by simp) (hsub hq)
  have hw : ContDiffWithinAt ℝ ∞ (fun p : Q => ((p.1.2.1,(0 : Pack M)),(0 : Model M))) S q := by
    fun_prop
  have hk : ContDiffWithinAt ℝ ∞ (kin A B a x t₀) S q :=
    (hd.comp q hf hsub).clm_apply hw
  have h₁ := quadraticSmooth (m := pos A B a x ∘ f) (q := q) hg.1 a he htq hm hk htime hq
  have h₂ := contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((hR _ (show (t q,(pos A B a x ∘ f) q) ∈ Ico 0 T ×ˢ univ from
      ⟨htime hq,mem_univ _⟩)).comp q (htq.contMDiffWithinAt.prodMk hm)
        (show MapsTo (fun p => (t p,(pos A B a x ∘ f) p)) S (Ico 0 T ×ˢ univ) from fun _ h => ⟨htime h,mem_univ _⟩))
  have h₃ : ContDiffWithinAt ℝ ∞ (fun p : Q => 2*p.1.2.2^2) S q := by fun_prop
  exact (h₁.div_const 2).add (h₃.mul h₂)
end

/- Spatial derivatives in a fixed chart. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
section Chart
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {p : P} {x z : M} {G : P × Model M → ℝ} {f : M → ℝ} {k : ℝ}

theorem chartDScalar {H : Model M → ℝ} {L : Model M →L[ℝ] ℝ}
    (hz : z ∈ (extChartAt M.model x).source)
    (hh : HasFDerivAt H L (extChartAt M.model x z))
    (he : f =ᶠ[𝓝 z] fun y => k * H (extChartAt M.model x y)) (v : Tangent M z) :
    d f z v = k * L (components x z v) := by
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (extChartAt M.model x) z :=
    contMDiffAt_extChartAt' (by simpa using hz)
  have hm := (hh.hasMFDerivAt.comp z (hc.mdifferentiableAt (by simp)).hasMFDerivAt).const_smul k
  unfold d
  rw [(hm.congr_of_eventuallyEq he).mfderiv]
  rfl

theorem chartPartial (hp : p ∈ S) (hz : z ∈ (extChartAt M.model x).source)
    (hg : DifferentiableWithinAt ℝ G (S ×ˢ univ) (p,extChartAt M.model x z))
    (he : f =ᶠ[𝓝 z] fun y => k * G (p,extChartAt M.model x y)) (v : Tangent M z) :
    d f z v = k * diffZ S G (p,extChartAt M.model x z) (components x z v) := by
  have h := hg.hasFDerivWithinAt.comp_hasFDerivAt (extChartAt M.model x z)
    ((hasFDerivAt_const p _).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))
    (by filter_upwards with y using ⟨hp,mem_univ _⟩)
  exact chartDScalar hz h he v

set_option maxHeartbeats 800000 in
theorem chartSecond (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hz : z ∈ (extChartAt M.model x).source)
    (hg : ContDiffWithinAt ℝ 2 G (S ×ˢ univ) (p,extChartAt M.model x z))
    (he : f =ᶠ[𝓝 z] fun y => k * G (p,extChartAt M.model x y))
    (X : TangentField M) (v w : Tangent M z)
    (hv : ∀ᶠ y in 𝓝 z, components x y (X y) = components x z v) :
    d (fun y => d f y (X y)) z v - d f z w =
      k * secondZ S G (p,extChartAt M.model x z) (components x z v) (components x z w) := by
  let e := extChartAt M.model x
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ e z := contMDiffAt_extChartAt' (by simpa using hz)
  have ht : Tendsto (fun y => (p,e y)) (𝓝 z) (𝓝[S ×ˢ univ] (p,e z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds (x := p)).prodMk_nhds hc.continuousAt.tendsto)
      (Eventually.of_forall fun _ => ⟨hp,mem_univ _⟩)
  have hnear := hg.eventually (by simp)
  rw [insert_eq_of_mem (show (p,e z) ∈ S ×ˢ univ from ⟨hp,mem_univ _⟩)] at hnear
  have h₁ : (fun y => d f y (X y)) =ᶠ[𝓝 z] fun y => k * diffZ S G (p,e y) (components x z v) := by
    filter_upwards [ht.eventually hnear, (isOpen_extChartAt_source (I := M.model) x).mem_nhds hz, hv,
      he.eventuallyEq_nhds] with y hy hy' hxy he'
    rw [chartPartial hp hy' (hy.differentiableWithinAt (by norm_num)) he',hxy]
  have hd := second_Z hu hp hg (components x z v)
  rw [chartDScalar hz hd h₁,chartPartial hp hz (hg.differentiableWithinAt (by norm_num)) he,
    ← mul_sub]
  rfl

theorem scaleSecond (q : P × Model M) (v w : Model M) (r : ℝ) :
    secondZ S G q (r • v) ((r^2) • w) = r^2 * secondZ S G q v w := by
  unfold secondZ diffZ
  rw [show ((0:P),r • v) = r • ((0:P),v) by simp,
      show ((0:P),r^2 • w) = r^2 • ((0:P),w) by simp]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem gammaScale (h : RiemannianMetric M) (x z : M) (v : Model M) (r : ℝ) :
    gamma h x z (r • v) = r^2 • gamma h x z v := by
  funext i
  simp only [gamma,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end Chart
end

/- Bounds for coordinate components and convergence of Christoffel terms. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative

section Limits
variable {ι : Type} {l : Filter ι}
def Converges (l : Filter ι) {X : Type} [TopologicalSpace X] (f : ι → X) :=
  ∃ y, Tendsto f l (𝓝 y)

theorem convPi {I E : Type} [TopologicalSpace E] {f : ι → I → E}
    (h : ∀ i, Converges l (fun t => f t i)) : Converges l f := by
  unfold Converges at *
  choose y hy using h
  exact ⟨y,tendsto_pi_nhds.mpr hy⟩

theorem convSum {I : Type} [Fintype I] {f : I → ι → ℝ}
    (h : ∀ i, Converges l (f i)) : Converges l (fun t => ∑ i, f i t) := by
  unfold Converges at *
  choose y hy using h
  exact ⟨_,tendsto_finsetSum _ fun i _ => hy i⟩

theorem convMul {f k : ι → ℝ} (hf : Converges l f) (hk : Converges l k) :
    Converges l (fun t => f t * k t) := by
  obtain ⟨_,a⟩ := hf
  obtain ⟨_,b⟩ := hk
  exact ⟨_,a.mul b⟩

theorem sourceEventually {m : ι → M} {a : M} (hm : Tendsto m l (𝓝 a)) :
    ∀ᶠ i in l, m i ∈ (extChartAt M.model a).source :=
  hm ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))

theorem chartLimit {m : ι → M} {a : M} (hm : Tendsto m l (𝓝 a)) :
    Tendsto (fun i => extChartAt M.model a (m i)) l (𝓝 (extChartAt M.model a a)) :=
  (show ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (extChartAt M.model a) a from
    contMDiffAt_extChartAt' (mem_chart_source _ _)).continuousAt.tendsto.comp hm

theorem connectionLimit (hg : SmoothMetrics g (Ico 0 T)) {s : ι → ℝ} {m : ι → M}
    {a : M} {r : ℝ} (hr : r ∈ Ico 0 T) (hs : Tendsto s l (𝓝 r))
    (hm : Tendsto m l (𝓝 a)) (hi : ∀ i, s i ∈ Ico 0 T) (j k n : Fin M.dim) :
    Converges l (fun i => components a (m i)
      (nabla (g (s i)) (coordField a j) (coordField a k) (m i)) n) := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  have ha := mem_extChartAt_source (I := M.model) a
  have hf (i) : VectorFieldOn M (extChartAt M.model a).source (coordField a i) := extend_smooth a _
  have H := (connectionSmooth (convex_Ico _ _) hg ho (hf j) (hf k) a n).continuousOn
    (r,a) ⟨hr,ha,ha⟩
  exact ⟨_,H.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hs.prodMk_nhds hm) ((sourceEventually hm).mono fun i h => ⟨hi i,h,h⟩))⟩

theorem gammaLimit (hg : SmoothMetrics g (Ico 0 T)) {s : ι → ℝ} {m : ι → M}
    {a : M} {r : ℝ} (hr : r ∈ Ico 0 T) (hs : Tendsto s l (𝓝 r))
    (hm : Tendsto m l (𝓝 a)) (hi : ∀ i, s i ∈ Ico 0 T)
    {v : ι → Model M} {w : Model M} (hv : Tendsto v l (𝓝 w)) :
    Converges l (fun i => gamma (g (s i)) a (m i) (v i)) := by
  apply convPi
  intro n
  unfold gamma
  apply convSum
  intro j
  apply convMul _ ⟨_,tendsto_pi_nhds.mp hv j⟩
  apply convSum
  intro k
  exact convMul (connectionLimit hg hr hs hm hi j k n) ⟨_,tendsto_pi_nhds.mp hv k⟩

variable {L : Ultrafilter ι}

theorem boundedCoords (h : Closed M) (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ < T)
    {m : ι → M} {a : M} (hm : Tendsto m (L : Filter ι) (𝓝 a))
    (s : ι → ℝ) (hs : ∀ i, s i ∈ Icc 0 t₀) (v : ∀ i, Tangent M (m i))
    (hv : ∀ i, (g (s i)).g (m i) (v i) (v i) ≤ 1) :
    Converges (L : Filter ι) (fun i => components a (m i) (v i)) := by
  let _ : CompactSpace M := h.1
  have ho := isOpen_extChartAt_source (I := M.model) a
  obtain ⟨K,hk,ha,hka⟩ := exists_compact_subset ho (mem_extChartAt_source a)
  obtain ⟨C,hC,H⟩ := coordQuad_bounds hg isCompact_Icc
    (show Icc 0 t₀ ⊆ Ico 0 T from fun _ h => ⟨h.1,h.2.trans_lt ht⟩) hk hka
  apply boundedCluster _ C
  filter_upwards [hm (mem_interior_iff_mem_nhds.mp ha)] with i hi
  have hh := (H _ (hs i) _ hi (components a (m i) (v i))).2
  rw [coordQuad_components _ (hka hi)] at hh
  exact hh.trans (mul_le_of_le_one_right hC.le (hv i))

theorem reprPair (k : RiemannianMetric M) {y : M} {E : Frame M y} (he : orthonormal k y E)
    (v : Tangent M y) (i) : E.repr v i = k.g y v (E i) := by
  have H (j) : k.g y (E j) (E i) = if j = i then 1 else 0 :=
    congrArg (fun P : Matrix (Fin M.dim) (Fin M.dim) ℝ => P j i) he
  conv_rhs => rw [← E.sum_repr v]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,H,smul_eq_mul]
  simp

theorem frameCoords (hg : SmoothMetrics g (Ico 0 T)) {s : ι → ℝ} {m : ι → M}
    {a : M} {r : ℝ} (hr : r ∈ Ico 0 T) (hs : Tendsto s (L : Filter ι) (𝓝 r))
    (hm : Tendsto m (L : Filter ι) (𝓝 a)) (hi : ∀ i, s i ∈ Ico 0 T)
    (E : ∀ i, Frame M (m i)) (he : ∀ i, orthonormal (g (s i)) (m i) (E i)) :
    Converges (L : Filter ι) (fun i j k => (E i).repr (coordField a j (m i)) k) := by
  apply convPi
  intro j
  apply convPi
  intro k
  have ho := isOpen_extChartAt_source (I := M.model) a
  have ha := mem_extChartAt_source (I := M.model) a
  let X := coordField a j
  have hf : VectorFieldOn M (extChartAt M.model a).source X := extend_smooth a _
  have H := (hg _ ho _ _ hf hf).continuousOn (r,a) ⟨hr,ha⟩
  have hh := H.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hs.prodMk_nhds hm) ((sourceEventually hm).mono fun i h => ⟨hi i,h⟩))
  apply boundedCluster _ ((g r).g a (X a) (X a) + 1)
  filter_upwards [hh.eventually (gt_mem_nhds (lt_add_one ((g r).g a (X a) (X a))))] with i hi'
  let v := X (m i)
  let w := E i k
  let G := g (s i)
  let d := G.g (m i) v w
  have hw : G.g (m i) w w = 1 := by
    rw [← reprPair _ (he i) _ k]
    simp [w]
  have hn : 0 ≤ G.g (m i) (v - d • w) (v - d • w) := by
    by_cases hv : v - d • w = 0
    · simp [hv]
    exact (G.positive _ _ hv).le
  simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hw,
    G.symm _ w v] at hn
  rw [reprPair _ (he i),Real.norm_eq_abs,sq_abs]
  change d^2 ≤ _
  change G.g (m i) v v < _ at hi'
  unfold d at *
  nlinarith only [hn,hi']
end Limits
end

/- Packing the data of one evaluation into the model parameters. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative
structure Sample (g : ℝ → RiemannianMetric M) (t₀ δ : ℝ) where
  u : ℝ
  b : ℝ
  c : ℝ → M
  E : Frame M (c b)
  V : Fin M.dim → ∀ r, Tangent M (c r)
  z : M
  r : ℝ
  v : Tangent M z
  hu : u ∈ Icc 0 t₀
  hδ : 0 < δ
  hb : δ ≤ b
  ht : t₀-b^2 = u
  hr : r ∈ Icc 0 b
  hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b)
  he : orthonormal (g u) (c b) E
  hv : ∀ i, V i b = E i
  hV : ∀ i, Transport g t₀ b c (V i)
  iso : IsometryAlong g t₀ b c V

variable {δ : ℝ}
namespace Sample
variable (p : Sample g t₀ δ)
def y := p.c p.b
def m := p.c p.r
def s := t₀-p.r^2
def J := Icc 0 p.b
def energy := 1 + speedSq (g t₀) p.c p.J p.r
def scale := (Real.sqrt p.energy)⁻¹
def normSq := (g p.u).g p.z p.v p.v
def factor := (Real.sqrt p.normSq)⁻¹
def funF (A : Addition M) (B : Logarithm M) (z : M) :=
  densityAt g t₀ p.b (vary A B t₀ p.u p.b p.c p.E p.V) z p.r
def quotient (A : Addition M) (B : Logarithm M) :=
  |hess (g p.u) (p.funF A B) p.z p.v p.v| / (p.energy * p.normSq)
theorem bpos : 0 < p.b := p.hδ.trans_le p.hb
theorem time (r : ℝ) (hr : r ∈ p.J) : t₀-r^2 ∈ Icc 0 t₀ :=
  ⟨by nlinarith [p.ht,p.hu.1,hr.1,hr.2],sub_le_self _ (sq_nonneg _)⟩
theorem positive : 0 < p.energy :=
  add_pos_of_pos_of_nonneg one_pos (speedSq_nonneg _ _ _ _)
theorem scaleSq : p.scale^2 = p.energy⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt p.positive.le]
theorem normNonneg : 0 ≤ p.normSq := metricNonneg _ _ _
theorem factorSq : p.factor^2 = p.normSq⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt p.normNonneg]

def mat (a : M) (r : ℝ) : Col M := fun i => components a (p.c r) (p.V i r)
def terminal (x : M) : Col M := fun j k => p.E.repr (coordField x j p.y) k
def path (a : M) (r : ℝ) : Pack M :=
  (t₀-r^2,extChartAt M.model a (p.c r),(r/p.b) • p.mat a r)
def colD (a : M) (j : Fin M.dim) :=
  chartColumn p.c p.b (fun r => g (t₀-r^2)) (rootRate g t₀ p.c) a j p.r
def matD (a : M) : Col M :=
  fun i => ∑ j, p.mat a p.r i j • p.colD a j
def vel (a : M) := components a p.m (velocity p.c p.J p.r)
def pathD (a : M) : Pack M :=
  (-(2*p.r),p.vel a,(1/p.b) • p.mat a p.r + (p.r/p.b) • p.matD a)
def endPack (x : M) : Pack M := (p.u,extChartAt M.model x p.y,p.terminal x)
def param (a x : M) : Aug M :=
  ((p.path a p.r,p.endPack x),p.scale • p.pathD a,p.scale*p.r)
def point (a x : M) : Aug M × Model M := (p.param a x,extChartAt M.model x p.z)
theorem paramMem (a x : M) : p.param a x ∈ augSet M t₀ :=
  ⟨⟨⟨p.time _ p.hr,mem_univ _⟩,⟨p.hu,mem_univ _⟩⟩,mem_univ _⟩

theorem chartDeriv {a : M} {d : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ d p.J)
    (ha : d p.r ∈ (extChartAt M.model a).source) :
    HasDerivWithinAt (extChartAt M.model a ∘ d)
      (components a (d p.r) (velocity d p.J p.r)) p.J p.r := by
  have h : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) (d p.r) :=
    mdifferentiableAt_extChartAt (by simpa using ha)
  have H := h.hasMFDerivAt.comp_hasMFDerivWithinAt p.r
    ((hc.mdifferentiableOn (by simp) p.r p.hr).hasMFDerivWithinAt)
  exact modelDeriv H.hasFDerivWithinAt

theorem pathDeriv {a : M} (ha : p.m ∈ (extChartAt M.model a).source) :
    HasDerivWithinAt (p.path a) (p.pathD a) p.J p.r := by
  have hM : HasDerivWithinAt (p.mat a) (p.matD a) p.J p.r :=
    hasDerivWithinAt_pi.mpr fun i => transportInChart p.bpos p.hc p.hr ha _ (p.hV i)
  have h₁ : HasDerivAt (fun r => t₀-r^2) (-(2*p.r)) p.r := by
    simpa using ((hasDerivAt_id' p.r).pow 2).const_sub t₀
  have h₂ := ((hasDerivAt_id' p.r).div_const p.b).hasDerivWithinAt.smul hM
  exact h₁.hasDerivWithinAt.prodMk ((p.chartDeriv p.hc ha).prodMk (h₂.congr_deriv (add_comm _ _)))

theorem reprInChart {x : M} (hx : p.y ∈ (extChartAt M.model x).source)
    (w : Tangent M p.y) (i : Fin M.dim) :
    (∑ j, components x p.y w j * p.terminal x j i) = p.E.repr w i := by
  conv_rhs => rw [← decompose hx w]
  erw [map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  erw [map_smul]
  rfl

theorem posEq {a x z : M} (hx : p.y ∈ (extChartAt M.model x).source)
    (hz : z ∈ (extChartAt M.model x).source) {r : ℝ}
    (hr : r ∈ p.J) (ha : p.c r ∈ (extChartAt M.model a).source) :
    pos A B a x ((p.path a r,p.endPack x),extChartAt M.model x z) =
      vary A B t₀ p.u p.b p.c p.E p.V z r := by
  simp only [pos,path,endPack]
  erw [(extChartAt M.model a).left_inv ha,(extChartAt M.model x).left_inv hx,(extChartAt M.model x).left_inv hz,vary,ite_eq_left hr]
  simp only [disp,Pi.smul_apply,p.reprInChart hx]
  congr 1
  have hq : (∑ i, p.E.repr (B p.u p.y z) i • (r/p.b) • p.mat a r i) =
      components a (p.c r) ((r/p.b) • ∑ i, p.E.repr (B p.u p.y z) i • p.V i r) := by
    simp only [mat,components,map_smul,map_sum,Finset.smul_sum,smul_comm (r/p.b)]
    rfl
  rw [hq]
  exact decompose ha _

end Sample
end

/- Comparison of the model density and Hessian with the geometric ones. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative
variable {δ : ℝ}
namespace Sample
variable (p : Sample g t₀ δ)
def good (A : Addition M) (B : Logarithm M) (a x : M) (z : M) :=
  let q := ((p.path a p.r,p.endPack x),extChartAt M.model x z)
  DifferentiableWithinAt ℝ (posC A B a x) (baseSet M t₀ ×ˢ univ) q ∧
    pos A B a x q ∈ (extChartAt M.model a).source

set_option maxHeartbeats 1200000 in
theorem densityEq {a x z : M} (ha : p.m ∈ (extChartAt M.model a).source)
    (hx : p.y ∈ (extChartAt M.model x).source) (hz : z ∈ (extChartAt M.model x).source)
    (h : p.good A B a x z)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (vary A B t₀ p.u p.b p.c p.E p.V z) p.J) :
    p.funF A B z = p.energy * modelF g A B a x t₀ (p.param a x, extChartAt M.model x z) := by
  let d := vary A B t₀ p.u p.b p.c p.E p.V z
  let q := fun t => ((p.path a t,p.endPack x),extChartAt M.model x z)
  have hq : HasDerivWithinAt q ((p.pathD a,0),0) p.J p.r :=
    ((p.pathDeriv ha).prodMk (hasDerivWithinAt_const _ _ _)).prodMk (hasDerivWithinAt_const _ _ _)
  have hd := h.1.hasFDerivWithinAt.comp_hasDerivWithinAt p.r hq
    (show MapsTo q p.J (baseSet M t₀ ×ˢ univ) from fun t ht =>
      ⟨⟨⟨p.time t ht,mem_univ _⟩,⟨p.hu,mem_univ _⟩⟩,mem_univ _⟩)
  have he : extChartAt M.model a ∘ d =ᶠ[𝓝[p.J] p.r] (posC A B a x) ∘ q := by
    filter_upwards [self_mem_nhdsWithin,p.hc.continuousOn p.r p.hr
      ((isOpen_extChartAt_source a).mem_nhds ha)] with t ht ht'
    exact congrArg (extChartAt M.model a) (p.posEq hx hz ht ht').symm
  have hpos : pos A B a x (q p.r) = d p.r := p.posEq hx hz p.hr ha
  have hmem : d p.r ∈ (extChartAt M.model a).source := hpos ▸ h.2
  have hu := uniqueDiffOn_Icc p.bpos p.r p.hr
  have H := ((hd.congr_of_eventuallyEq_of_mem he p.hr).derivWithin hu).symm.trans
    ((p.chartDeriv hs hmem).derivWithin hu)
  have hk : kin A B a x t₀ (p.param a x,extChartAt M.model x z) =
      p.scale • components a (d p.r) (velocity d p.J p.r) := by
    unfold kin
    change fderivWithin ℝ _ _ (q p.r) ((p.scale • p.pathD a,0),0) = _
    rw [show ((p.scale • p.pathD a,(0:Pack M)),(0:Model M)) =
      p.scale • ((p.pathD a,(0:Pack M)),(0:Model M)) by simp,map_smul,H]
  unfold modelF
  rw [hk]
  change p.funF A B z = p.energy *
    (coordQuad (g p.s) a (pos A B a x (q p.r))
      (p.scale • components a (d p.r) (velocity d p.J p.r)) / 2 +
      2 * (p.scale*p.r)^2 * scalar (g p.s) (pos A B a x (q p.r)))
  rw [hpos,coordQuad_smul,coordQuad_components _ hmem,mul_pow,p.scaleSq]
  change (g p.s).g (d p.r) (velocity d p.J p.r) (velocity d p.J p.r) / 2 +
    2 * p.r^2 * scalar (g p.s) (d p.r) = _
  have hne := p.positive.ne'
  field_simp

open private hessLocal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthIntegral
open LengthAddition
set_option maxHeartbeats 1000000 in
theorem hessEq {a x : M} {U : Set M} (ho : IsOpen U) (hu : p.z ∈ U)
    (hf : ScalarOn M U (p.funF A B))
    (hz : p.z ∈ (extChartAt M.model x).source)
    (ht : 0 < t₀)
    (hd : ContDiffWithinAt ℝ 2 (modelF g A B a x t₀) (augSet M t₀ ×ˢ univ) (p.point a x))
    (he : p.funF A B =ᶠ[𝓝 p.z] fun y => p.energy *
      modelF g A B a x t₀ (p.param a x, extChartAt M.model x y)) :
    let v := p.factor • components x p.z p.v
    p.quotient A B = |secondZ (augSet M t₀) (modelF g A B a x t₀) (p.point a x) v
      (gamma (g p.u) x p.z v)| := by
  let v := components x p.z p.v
  let X := fixed x v
  have hX : X p.z = p.v := by
    apply (isInvertible_mfderiv_extChartAt hz).injective
    exact components_frame hz v
  have hhy := hessLocal (g p.u) (ho.inter (isOpen_extChartAt_source x))
    (hf.mono inter_subset_left) ((smooth_fixed x v).mono inter_subset_right)
    (show p.z ∈ U ∩ (extChartAt M.model x).source from ⟨hu,hz⟩)
  rw [show fixed x v p.z = p.v from hX,fixed_accel _ hz] at hhy
  have hv : ∀ᶠ y in 𝓝 p.z, components x y (X y) = components x p.z p.v :=
    ((isOpen_extChartAt_source x).eventually_mem hz).mono fun y hy => components_frame hy v
  have hZ := chartSecond ((baseUD ht).prod uniqueDiffOn_univ) (p.paramMem a x) hz hd he X p.v
    (inFrame x p.z (gamma (g p.u) x p.z v)) hv
  rw [components_frame hz] at hZ
  dsimp only
  unfold quotient
  rw [hhy,hZ,gammaScale,scaleSecond,p.factorSq,abs_mul,abs_of_pos p.positive,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr p.normNonneg)]
  rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_right_comm p.energy,mul_inv_cancel₀ p.positive.ne',one_mul,mul_comm]
  rfl

end Sample

theorem goodNear {a x : M} {p : Sample g t₀ δ}
    (hz : p.z ∈ (extChartAt M.model x).source)
    (hn : ∀ᶠ q in 𝓝[baseSet M t₀ ×ˢ (univ : Set (Model M))]
        ((p.param a x).1,extChartAt M.model x p.z),
      DifferentiableWithinAt ℝ (posC A B a x) (baseSet M t₀ ×ˢ univ) q ∧
        pos A B a x q ∈ (extChartAt M.model a).source) :
    ∀ᶠ z in 𝓝 p.z, p.good A B a x z := by
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (extChartAt M.model x) p.z :=
    contMDiffAt_extChartAt' (by simpa using hz)
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := baseSet M t₀ ×ˢ (univ : Set (Model M))) _
    ((tendsto_const_nhds (x := (p.param a x).1)).prodMk_nhds hc.continuousAt.tendsto)
    (Eventually.of_forall fun _ => ⟨(p.paramMem a x).1,mem_univ _⟩)).eventually hn

theorem nearOfWithin {E : Type} [TopologicalSpace E] {S : Set E} {p : E}
    {P : E → Prop} (h : ∀ᶠ z in 𝓝[S] p, P z) :
    ∀ᶠ q in 𝓝[S] p, ∀ᶠ z in 𝓝[S] q, P z :=
  eventually_eventually_nhdsWithin.mpr h

theorem quotientEq {a x : M} {p : Sample g t₀ δ} {U : Set M}
    (ht : 0 < t₀) (ho : IsOpen U) (hu : p.z ∈ U)
    (hf : ScalarOn M U (p.funF A B))
    (hs : ∀ z ∈ U, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (vary A B t₀ p.u p.b p.c p.E p.V z) p.J)
    (ha : p.m ∈ (extChartAt M.model a).source)
    (hx : p.y ∈ (extChartAt M.model x).source)
    (hz : p.z ∈ (extChartAt M.model x).source)
    (hd : ContDiffWithinAt ℝ 2 (modelF g A B a x t₀) (augSet M t₀ ×ˢ univ) (p.point a x))
    (hn : ∀ᶠ z in 𝓝 p.z, p.good A B a x z) :
    let v := p.factor • components x p.z p.v
    p.quotient A B = |secondZ (augSet M t₀) (modelF g A B a x t₀) (p.point a x) v
      (gamma (g p.u) x p.z v)| := by
  apply p.hessEq ho hu hf hz ht hd
  filter_upwards [hn,ho.mem_nhds hu,(isOpen_extChartAt_source x).mem_nhds hz] with z h h' h''
  exact p.densityEq ha hx h'' h (hs z h')
end

/- Convergence of the normalized derivative of the moving parameters. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative
variable {δ : ℝ}
namespace Sample

theorem colEq (p : Sample g t₀ δ) {a : M} (ha : p.m ∈ (extChartAt M.model a).source) (i j : Fin M.dim) :
    p.scale * p.colD a i j =
      (p.scale * (-2*p.r)) * components a p.m
        (raiseEnd (g p.s) (ricciForm (g p.s)) p.m (coordField a i p.m)) j -
      ∑ k, (p.scale • p.vel a) k *
        components a p.m (nabla (g p.s) (coordField a k) (coordField a i) p.m) j := by
  let Y := coordField a i
  have hy : VectorFieldOn M (extChartAt M.model a).source Y := extend_smooth a _
  let L := leviLinear (g p.s) (diff_of_smooth (isOpen_extChartAt_source a) ha hy)
  let α := coframe a j p.m
  let D := velocity p.c p.J p.r
  have hd : α (L D) = ∑ k, p.vel a k * α (L (coordField a k p.m)) := by
    conv_lhs => rw [← decompose ha D]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  change p.scale * α ((-2*p.r) • raiseEnd (g p.s) (ricciForm (g p.s)) p.m (Y p.m) - L D) =
    p.scale * (-2*p.r) * α (raiseEnd (g p.s) (ricciForm (g p.s)) p.m (Y p.m)) -
    ∑ k, (p.scale • p.vel a) k * α (L (coordField a k p.m))
  rw [map_sub,map_smul,smul_eq_mul,hd,mul_sub,Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem velNorm (p : Sample g t₀ δ) :
    let w := p.scale • velocity p.c p.J p.r
    (g t₀).g p.m w w ≤ 1 := by
  let w : Tangent M p.m := velocity p.c p.J p.r
  change (g t₀).g p.m (p.scale • w) (p.scale • w) ≤ 1
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,p.scaleSq,inv_mul_le_iff₀ p.positive,mul_one]
  change speedSq (g t₀) p.c p.J p.r ≤ 1 + speedSq (g t₀) p.c p.J p.r
  exact le_add_of_nonneg_left zero_le_one

theorem endNorm (p : Sample g t₀ δ) :
    (g p.u).g p.z (p.factor • p.v) (p.factor • p.v) ≤ 1 := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,p.factorSq]
  change p.normSq⁻¹ * p.normSq ≤ 1
  by_cases h : p.normSq = 0
  · simp [h]
  exact (inv_mul_cancel₀ h).le

variable {l : Ultrafilter (Sample g t₀ δ)}
local notation "ℱ" => (l : Filter (Sample g t₀ δ))

theorem scaleLimit : Converges ℱ (fun p => p.scale) := by
  apply boundedCluster _ 1
  filter_upwards with p
  rw [Real.norm_eq_abs,sq_abs,p.scaleSq,inv_le_one_iff₀]
  exact Or.inr (le_add_of_nonneg_right (speedSq_nonneg _ _ _ _))

theorem velLimit (h : Closed M) (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    {a : M} (hm : Tendsto Sample.m ℱ (𝓝 a)) :
    Converges ℱ (fun p => p.scale • p.vel a) := by
  have H := boundedCoords h hg ht.2 hm (fun _ => t₀) (fun _ => right_mem_Icc.mpr ht.1)
    (fun p => p.scale • velocity p.c p.J p.r) velNorm
  obtain ⟨w,hw⟩ := H
  refine ⟨w,hw.congr' (Eventually.of_forall fun p => ?_)⟩
  exact map_smul (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) p.m) p.scale (velocity p.c p.J p.r)

theorem matLimit (h : Closed M) (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    {a : M} (hm : Tendsto Sample.m ℱ (𝓝 a)) :
    Converges ℱ (fun p => p.mat a p.r) := by
  apply convPi
  intro i
  apply boundedCoords h hg ht.2 hm Sample.s (fun p => p.time _ p.hr) (fun p => p.V i p.r)
  intro p
  exact (p.iso p.r p.hr i i).trans_le (by simp)

theorem colLimit (hg : IsFlow g (Ico 0 T)) (hn : (Ico 0 T).Nontrivial)
    {a : M} (hm : Tendsto Sample.m ℱ (𝓝 a)) {s₀ : ℝ} (hs₀ : s₀ ∈ Ico 0 T)
    (hs : Tendsto Sample.s ℱ (𝓝 s₀)) (hi : ∀ p : Sample g t₀ δ, p.s ∈ Ico 0 T)
    {r₀ : ℝ} (hr : Tendsto Sample.r ℱ (𝓝 r₀))
    (hw : Converges ℱ (fun p => p.scale • p.vel a)) (i : Fin M.dim) :
    Converges ℱ (fun p => p.scale • p.colD a i) := by
  apply convPi
  intro j
  obtain ⟨w,hw⟩ := hw
  obtain ⟨k,hk⟩ := scaleLimit (l := l)
  have hc := (ricciCoeffSmooth hg hn a i j).continuousOn (s₀,a) ⟨hs₀,mem_extChartAt_source a⟩
  have hR := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hs.prodMk_nhds hm) ((sourceEventually hm).mono fun p h => ⟨hi p,h⟩))
  have hG : Converges ℱ (fun p => ∑ k, (p.scale • p.vel a) k *
        components a p.m (nabla (g p.s) (coordField a k) (coordField a i) p.m) j) := by
    apply convSum
    intro n
    exact convMul ⟨_,tendsto_pi_nhds.mp hw n⟩ (connectionLimit hg.1 hs₀ hs hm hi n i j)
  obtain ⟨_,hG⟩ := hG
  exact ⟨_,(((hk.mul (tendsto_const_nhds.mul hr)).mul hR).sub hG).congr'
    ((sourceEventually hm).mono fun p h => (p.colEq h i j).symm)⟩

theorem pathDLimit {a : M} {b₀ r₀ : ℝ} (hb : Tendsto Sample.b ℱ (𝓝 b₀)) (hb' : 0 < b₀)
    (hr : Tendsto Sample.r ℱ (𝓝 r₀)) (hw : Converges ℱ (fun p => p.scale • p.vel a))
    (hv : Converges ℱ (fun p => p.mat a p.r))
    (hc : ∀ i, Converges ℱ (fun p => p.scale • p.colD a i)) :
    Converges ℱ (fun p => p.scale • p.pathD a) := by
  obtain ⟨k,hk⟩ := scaleLimit (l := l)
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  unfold Converges at hc
  choose C hC using hc
  have hd : Tendsto (fun p => p.scale • p.matD a) ℱ
      (𝓝 (fun i => ∑ j, v i j • C j : Col M)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv i) j).smul (hC j)
    apply H.congr'
    filter_upwards with p
    simp only [Pi.smul_apply,matD,Finset.smul_sum,smul_comm p.scale]
  have h₁ := hk.mul (tendsto_const_nhds (x := (-2:ℝ)) |>.mul hr)
  have h₂ := ((hk.mul ((tendsto_const_nhds (x := (1:ℝ))).div hb hb'.ne')).smul hv).add
    ((hr.div hb hb'.ne').smul hd)
  refine ⟨_,(h₁.prodMk_nhds (hw.prodMk_nhds h₂)).congr' ?_⟩
  filter_upwards with p
  apply Prod.ext
  · simp [pathD]
  apply Prod.ext
  · rfl
  change (p.scale * (1 / p.b)) • p.mat a p.r + (p.r / p.b) • p.scale • p.matD a =
    p.scale • ((1 / p.b) • p.mat a p.r + (p.r / p.b) • p.matD a)
  rw [smul_add,mul_smul,smul_comm (p.r / p.b) p.scale]

theorem endLimit (h : Closed M) (hg : SmoothMetrics g (Ico 0 T)) (ht : t₀ < T)
    {x : M} (hz : Tendsto Sample.z ℱ (𝓝 x)) :
    Converges ℱ (fun p => p.factor • components x p.z p.v) := by
  have H := boundedCoords h hg ht hz Sample.u Sample.hu (fun p => p.factor • p.v) endNorm
  obtain ⟨w,hw⟩ := H
  refine ⟨w,hw.congr' (Eventually.of_forall fun p => ?_)⟩
  exact map_smul (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) p.z) p.factor p.v
end Sample
end

/- Evaluation at the limiting parameters. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative
variable {δ : ℝ}
variable {l : Ultrafilter (Sample g t₀ δ)}
local notation "ℱ" => (l : Filter (Sample g t₀ δ))

theorem slabNontrivial (ht : 0 < T) : (Ico 0 T).Nontrivial :=
  ⟨0,left_mem_Ico.mpr ht,T/2,⟨(half_pos ht).le,half_lt_self ht⟩,(half_pos ht).ne⟩

set_option maxHeartbeats 1200000 in
theorem smoothSample (h : Closed M) (hg : IsFlow g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    (hA : AdditionData g t₀ A B ρ) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ p : Sample g t₀ δ, p.y ∈ U →
      ScalarOn M U (p.funF A B) ∧
      ∀ z ∈ U, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (vary A B t₀ p.u p.b p.c p.E p.V z) p.J := by
  obtain ⟨U,ho,hx,H⟩ := smoothNeighborhood h hg ht hA x
  refine ⟨U,ho,hx,?_⟩
  intro p hy
  have htime (r) (hr : r ∈ p.J) : t₀-r^2 ∈ Ico 0 T :=
    ⟨(p.time r hr).1,(p.time r hr).2.trans_lt ht.2⟩
  have ha := H p.u p.hu p.b p.bpos p.ht p.c hy p.hc p.E p.he p.V
    (smoothOfTransport hg p.bpos htime p.hc p.hV) p.iso
  have hd := densitySmooth ho p.bpos ha hg htime
  exact ⟨hd.comp (contMDiffOn_id.prodMk contMDiffOn_const) (show MapsTo (fun z : M => (z,p.r)) U (U ×ˢ Icc 0 p.b) from fun _ h => ⟨h,p.hr⟩),
    fun z hz => ha.comp (contMDiffOn_const.prodMk contMDiffOn_id) (show MapsTo (fun r => (z,r)) p.J (U ×ˢ Icc 0 p.b) from fun _ h => ⟨hz,h⟩)⟩

set_option maxHeartbeats 1500000 in
theorem valueLimit (h : Closed M) (hg : IsFlow g (Ico 0 T)) (ht : 0 < t₀) (ht' : t₀ < T)
    (hA : AdditionData g t₀ A B ρ) {x a : M} (hy : Tendsto Sample.y ℱ (𝓝 x))
    (hz : Tendsto Sample.z ℱ (𝓝 x)) (hm : Tendsto Sample.m ℱ (𝓝 a))
    {u s : ℝ} (hu : u ∈ Icc 0 t₀) (hs : s ∈ Icc 0 t₀) (hut : Tendsto Sample.u ℱ (𝓝 u))
    {V E : Col M} {D : Pack M × ℝ}
    (hq : Tendsto (fun p => p.point a x) ℱ
      (𝓝 (((center a x s u V E).1,D),(center a x s u V E).2))) :
    Converges ℱ (fun p => p.quotient A B) := by
  let c := center a x s u V E
  let q : Aug M × Model M := ((c.1,D),c.2)
  let S := baseSet M t₀ ×ˢ (univ : Set (Model M))
  let J := augSet M t₀ ×ˢ (univ : Set (Model M))
  have hc : c ∈ S := ⟨⟨⟨hs,mem_univ _⟩,⟨hu,mem_univ _⟩⟩,mem_univ _⟩
  have hj : q ∈ J := ⟨⟨hc.1,mem_univ _⟩,mem_univ _⟩
  have hq' : Tendsto (fun p => p.point a x) ℱ (𝓝[J] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq
      (Eventually.of_forall fun p => ⟨p.paramMem a x,mem_univ _⟩)
  have hc' : Tendsto (fun p => ((p.param a x).1,extChartAt M.model x p.z)) ℱ (𝓝[S] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((show Continuous (fun w : Aug M × Model M => (w.1.1,w.2)) by fun_prop).continuousAt
        (x := q)).tendsto.comp hq)
      (Eventually.of_forall fun p => ⟨(p.paramMem a x).1,mem_univ _⟩)
  obtain ⟨he,hp⟩ := posSmooth hA a x hs hu V E
    (LengthAddition.chart_target h (mem_extChartAt_source a))
    (LengthAddition.chart_target h (mem_extChartAt_source x))
  have hmem : pos A B a x c ∈ (extChartAt M.model a).source := by
    rw [show pos A B a x c = a from he]
    exact mem_extChartAt_source a
  have hpc : ContDiffWithinAt ℝ ∞ (posC A B a x) S c :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((contMDiffAt_extChartAt' (by simpa using hmem)).comp_contMDiffWithinAt _ hp)
  have hgood : ∀ᶠ p in ℱ, ∀ᶠ z in 𝓝 p.z, p.good A B a x z := by
    have hd := (hpc.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
    rw [insert_eq_of_mem hc] at hd
    have ho := hp.continuousWithinAt ((isOpen_extChartAt_source a).mem_nhds hmem)
    have hh := hc'.eventually (nearOfWithin (hd.and ho))
    filter_upwards [sourceEventually hz,hh] with p hz' hh'
    exact goodNear hz' (hh'.mono fun _ h => ⟨h.1.differentiableWithinAt one_ne_zero,h.2⟩)
  have hG := modelSmooth hg ht ht'
    (scalar_smooth hg (convex_Ico _ _) (slabNontrivial (ht.trans ht'))) a x q hj hp hmem
  have hd := (hG.of_le (show 2 ≤ ∞ by simp)).eventually (by simp)
  rw [insert_eq_of_mem hj] at hd
  obtain ⟨v,hv⟩ := Sample.endLimit h hg.1 ht' hz
  obtain ⟨w,hw⟩ := gammaLimit hg.1 (show u ∈ Ico 0 T from ⟨hu.1,hu.2.trans_lt ht'⟩) hut hz
    (fun p => ⟨p.hu.1,p.hu.2.trans_lt ht'⟩) hv
  have H := secondZ_cont ((baseUD ht).prod uniqueDiffOn_univ) hj hG hq
    (Eventually.of_forall fun p => p.paramMem a x) hv hw
  obtain ⟨U,ho,hx,H'⟩ := smoothSample (δ := δ) h hg ⟨ht.le,ht'⟩ hA x
  refine ⟨_,H.abs.congr' ?_⟩
  filter_upwards [hy (ho.mem_nhds hx),hz (ho.mem_nhds hx),sourceEventually hm,
    sourceEventually hy,sourceEventually hz,hq'.eventually hd,hgood] with p hpy hpz ha hy' hz' hd' hgood'
  exact (quotientEq ht ho hpz (H' p hpy).1 (H' p hpy).2 ha hy' hz' hd' hgood').symm
end

/- Compactness and the uniform estimate. -/
section
variable {M : Manifold}
variable {g : ℝ → RiemannianMetric M} {t₀ T ρ : ℝ} {A : Addition M} {B : Logarithm M}
open TensorCalculus Transport.Native ConnectionTimeDerivative
variable {δ : ℝ}
variable {l : Ultrafilter (Sample g t₀ δ)}
local notation "ℱ" => (l : Filter (Sample g t₀ δ))
set_option maxHeartbeats 1200000 in
theorem quotientLimit (h : Closed M) (hg : IsFlow g (Ico 0 T)) (ht : t₀ ∈ Ico 0 T)
    (hd : 0 < δ) (hA : AdditionData g t₀ A B ρ) {x : M}
    (hy : Tendsto Sample.y ℱ (𝓝 x)) (hz : Tendsto Sample.z ℱ (𝓝 x)) :
    Converges ℱ (fun p => p.quotient A B) := by
  let _ : CompactSpace M := h.1
  have hsub : Icc 0 t₀ ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hbnd (p : Sample g t₀ δ) : p.b ≤ t₀ + 1 := by nlinarith [p.ht,p.hu.1]
  obtain ⟨b,hb,hbt⟩ := cluster (l := l) (isCompact_Icc (a := δ) (b := t₀+1)) Sample.b
    (Eventually.of_forall fun p => ⟨p.hb,hbnd p⟩)
  obtain ⟨r,_,hrt⟩ := cluster (l := l) (isCompact_Icc (a := (0:ℝ)) (b := t₀+1)) Sample.r
    (Eventually.of_forall fun p => ⟨p.hr.1,p.hr.2.trans (hbnd p)⟩)
  obtain ⟨s,hs,hst⟩ := cluster (l := l) (isCompact_Icc (a := (0:ℝ)) (b := t₀)) Sample.s
    (Eventually.of_forall fun p => p.time _ p.hr)
  obtain ⟨u,hu,hut⟩ := cluster (l := l) isCompact_Icc Sample.u (Eventually.of_forall Sample.hu)
  obtain ⟨a,_,hm⟩ := cluster (l := l) isCompact_univ Sample.m (Eventually.of_forall fun _ => mem_univ _)
  have hb' := hd.trans_le hb.1
  have ht' : 0 < t₀ := by
    obtain ⟨p,_⟩ := (Eventually.of_forall (f := ℱ) fun _ => trivial).exists
    nlinarith [p.bpos,p.ht,p.hu.1]
  have he := frameCoords hg.1 (hsub hu) hut hy (fun p => hsub p.hu) Sample.E Sample.he
  obtain ⟨E,hE⟩ := he
  have hw := Sample.velLimit h hg.1 ht hm
  have hv := Sample.matLimit h hg.1 ht hm
  have hC := Sample.colLimit hg (slabNontrivial (ht'.trans ht.2)) hm (hsub hs) hst
    (fun p => hsub (p.time _ p.hr)) hrt hw
  obtain ⟨D,hD⟩ := Sample.pathDLimit hbt hb' hrt hw hv hC
  obtain ⟨V,hV⟩ := hv
  obtain ⟨k,hk⟩ := Sample.scaleLimit (l := l)
  have h₁ := hst.prodMk_nhds ((chartLimit hm).prodMk_nhds ((hrt.div hbt hb'.ne').smul hV))
  have h₂ := hut.prodMk_nhds ((chartLimit hy).prodMk_nhds hE)
  have h₃ := hD.prodMk_nhds (hk.mul hrt)
  exact valueLimit h hg ht' ht.2 hA hy hz hm hu hs hut (V := (r/b) • V) (E := E)
    (D := (D,k*r)) (((h₁.prodMk_nhds h₂).prodMk_nhds h₃).prodMk_nhds (chartLimit hz))

theorem densityHessian (M : Manifold) : UniformDensityHessian M := by
  intro g T t₀ δ A B ρ h hg ht hd hA x W hw hx
  obtain ⟨U,ho,hxU,D,hD,H⟩ := uniformOfLimits x Sample.y Sample.z
    (fun p : Sample g t₀ δ => p.quotient A B)
    (fun l => quotientLimit (l := l) h hg ht hd hA)
  refine ⟨W ∩ U,D,hw.inter ho,⟨hx,hxU⟩,inter_subset_left,hD,?_⟩
  intro u hu b hb he c hy hc E he' V hv hV hi a F z hz r hr v
  let p : Sample g t₀ δ := ⟨u,b,c,E,V,z,r,v,hu,hd,hb,he,hr,hc,he',hv,hV,hi⟩
  change |hess (g p.u) (p.funF A B) p.z p.v p.v| ≤ D * p.energy * p.normSq
  by_cases hn : p.v = 0
  · unfold Sample.normSq hess
    simp [hn]
  have hpos : 0 < p.normSq := (g p.u).positive _ _ hn
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos p.positive hpos)).mp (H p hy.2 hz.2)

end

end Estimate

theorem uniformFamily : Specs.IndexGeometry.GEO12.Support.LengthFamily.uniformFamily :=
  uniformFamily_of_densityHessian Estimate.densityHessian

end IndexGeometry.GEO12.Support.LengthFamily
