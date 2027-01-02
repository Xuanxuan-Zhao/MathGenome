import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.Concentration
open Geometry Gauge GaugeCompact BoundaryHodge
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}
variable {s : Solution g G} {c : LocalChart M} {z : X}
private theorem frameMulSmooth {f g : X → Mat r} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (fun y => f y * g y) z := by
  let L : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mul ℝ (Mat r)))
  exact (L.contDiff.contDiffAt.comp z hf).clm_apply hg

section Radial

private abbrev W := Metric.ball (0 : X) 1
private abbrev times := Icc (0 : ℝ) 1

private def Lifted (s : Solution g G) (c : LocalChart M) (f : X → ℝ) : Prop :=
  ∃ v : M → X → Mat r, ∀ z ∈ W,
    (∀ i, c.e (f z • z) ∈ s.B.patch i → ContDiffAt ℝ ∞ (v i) z ∧ v i z ∈ G.carrier) ∧
    (∀ i j, c.e (f z • z) ∈ s.B.patch i → c.e (f z • z) ∈ s.B.patch j →
      s.B.t i j (c.e (f z • z)) * v j z = v i z)

private theorem radialSmooth (hdom : c.e.source = W) {f : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (ht : MapsTo f W times) (hz : z ∈ W) :
    ContMDiffAt 𝓘(ℝ,X) M.model ∞ (fun z => c.e (f z • z)) z := by
  have h : f z • z ∈ c.e.source := by
    have h1 := ht hz
    rw [hdom,W,Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1.2).trans_lt (by
      simpa [W,Metric.mem_ball] using hz)
  exact (c.smooth.contMDiffAt (c.e.open_source.mem_nhds h)).comp (f := fun x : X => f x • x) z
    (((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).smul contDiffAt_id).contMDiffAt)

set_option maxHeartbeats 600000 in
private theorem moveFrame (hdom : c.e.source = W) {f k : X → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (ht : MapsTo f W times)
    (hk : ContDiffOn ℝ ∞ k W) (hu : MapsTo k W times)
    (p : M) (V : Set X) (ho : IsOpen V)
    (hp : ∀ z ∈ W, z ∈ V → c.e (f z • z) ∈ s.B.patch p ∧ c.e (k z • z) ∈ s.B.patch p)
    (he : ∀ z ∈ W, z ∉ V → k =ᶠ[𝓝 z] f) (h : Lifted s c f) : Lifted s c k := by
  classical
  obtain ⟨v,hv⟩ := h
  let w := fun i z => if z ∈ V then s.B.t i p (c.e (k z • z)) * v p z else v i z
  refine ⟨w,?_⟩
  intro z hz
  by_cases ha : z ∈ V
  · obtain ⟨h₁,h₂⟩ := hp z hz ha
    obtain ⟨hd,hm⟩ := (hv z hz).1 p h₁
    constructor
    · intro i hi
      refine ⟨?_,by simpa only [w,ite_eq_left ha] using (G.mul _ (s.B.group i p _ ⟨hi,h₂⟩) _ hm)⟩
      let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
      have h' : ContDiffAt ℝ ∞ (fun x a b => s.B.t i p (c.e (k x • x)) a b) z :=
        contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
          (((s.B.smooth i p a b).contMDiffAt
            ((s.B.opened i |>.inter (s.B.opened p)).mem_nhds ⟨hi,h₂⟩)).comp (g := fun y => s.B.t i p y a b) z
            (radialSmooth hdom hk hu hz)).contDiffAt
      have h'' : ContDiffAt ℝ ∞ (fun x => s.B.t i p (c.e (k x • x))) z :=
        L.contDiff.contDiffAt.comp z h'
      apply (frameMulSmooth h'' hd).congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds ha] with x hx using ite_eq_left hx
    · intro i j hi hj
      simp only [w,ite_eq_left ha,← mul_assoc,s.B.cocycle i j p _ ⟨⟨hi,hj⟩,h₂⟩]
  · have eq := he z hz ha
    rw [eq.eq_of_nhds]
    constructor
    · intro i hi
      obtain ⟨hd,hm⟩ := (hv z hz).1 i hi
      refine ⟨hd.congr_of_eventuallyEq ?_,by simpa only [w,ite_eq_right ha] using hm⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds hz,eq,
        (radialSmooth hdom hf ht hz).continuousAt ((s.B.opened i).mem_nhds hi)] with x hx ex hix
      by_cases hV : x ∈ V
      · simp only [w,ite_eq_left hV,ex]
        exact (hv x hx).2 i p hix (hp x hx hV).1
      · exact ite_eq_right hV
    · intro i j hi hj
      simpa only [w,ite_eq_right ha] using (hv z hz).2 i j hi hj


private abbrev Kball := Metric.closedBall (0 : X) 1

private def advance (s : Solution g G) (c : LocalChart M) (t b : ℝ) (A : Set X) :=
  ∀ f : X → ℝ, ContDiffOn ℝ ∞ f W → MapsTo f W (uIcc t b) → Lifted s c f →
  ∀ d ∈ uIcc t b, ∃ k : X → ℝ, ContDiffOn ℝ ∞ k W ∧ MapsTo k W (uIcc t b) ∧
    Lifted s c k ∧ ∀ x ∈ W, x ∈ A ∨ f x = d → k x = d

private theorem advanceNear (s : Solution g G) (hdom : c.e.source = W)
    (hb : ContinuousOn c.e Kball) (t : ℝ) (ht : t ∈ times) :
    ∀ᶠ b in 𝓝[times] t, advance s c t b Kball := by
  apply (isCompact_closedBall (0 : X) 1).induction_on
    (p := fun A => ∀ᶠ b in 𝓝[times] t, advance s c t b A)
  · exact .of_forall fun _ f hf hft h _ _ => ⟨f,hf,hft,h,fun _ _ hx => hx.resolve_left id⟩
  · intro A B hAB hB
    filter_upwards [hB] with b H
    intro f hf hft h d hd
    obtain ⟨k,hk,hkt,l,e⟩ := H f hf hft h d hd
    exact ⟨k,hk,hkt,l,fun x hx he => e x hx (he.imp_left (@hAB x))⟩
  · intro A B hA hB
    filter_upwards [hA,hB] with b H J
    intro f hf hft h d hd
    obtain ⟨k,hk,hkt,l,e⟩ := H f hf hft h d hd
    obtain ⟨m,hm,hmt,n,q⟩ := J k hk hkt l d hd
    refine ⟨m,hm,hmt,n,fun x hx he => q x hx ?_⟩
    rcases he with (ha|hb')|he
    · exact .inr (e x hx (.inl ha))
    · exact .inl hb'
    · exact .inr (e x hx (.inr he))
  intro x hx
  let p := c.e (t • x)
  have H : ContinuousOn (fun y : ℝ × X => c.e (y.1 • y.2)) (times ×ˢ Kball) := by
    refine hb.comp (continuous_fst.smul continuous_snd).continuousOn ?_
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    change a • y ∈ Kball
    simp only [Kball,Metric.mem_closedBall,dist_zero_right] at hy ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hy
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (H (t,x) ⟨ht,hx⟩ ((s.B.opened p).mem_nhds (s.B.covers p)))
  let χ : ContDiffBump x := ⟨ε/4,ε/2,by linarith,by linarith⟩
  refine ⟨Metric.closedBall x χ.rIn, mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds _ χ.rIn_pos),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds t hε)] with b hbt hbe
  have sub := uIcc_subset_Icc ht hbt
  have distSub := (convex_ball t ε).ordConnected.uIcc_subset
    (Metric.mem_ball_self hε) hbe
  intro f hf hft h d hd
  let k := fun y => (1 - χ y) * f y + χ y * d
  have hk : ContDiffOn ℝ ∞ k W :=
    ((contDiffOn_const.sub χ.contDiff.contDiffOn).mul hf).add
      (χ.contDiff.contDiffOn.mul contDiffOn_const)
  have hkt : MapsTo k W (uIcc t b) := fun y hy =>
    convex_uIcc (𝕜 := ℝ) t b (hft hy) hd (sub_nonneg.mpr χ.le_one) χ.nonneg (sub_add_cancel ..)
  refine ⟨k,hk,hkt,moveFrame hdom hf (fun _ hy => sub (hft hy)) hk
    (fun _ hy => sub (hkt hy)) p (Metric.ball x ε) Metric.isOpen_ball ?_ ?_ h,?_⟩
  · intro y hy he
    have mem (a : ℝ) (ha : a ∈ uIcc t b) : c.e (a • y) ∈ s.B.patch p := by
      apply @hsub (a,y)
      exact ⟨Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (distSub ha) he),
        sub ha,Metric.ball_subset_closedBall hy⟩
    exact ⟨mem _ (hft hy),mem _ (hkt hy)⟩
  · intro y _ he
    have hn : y ∉ tsupport χ := by
      rw [χ.tsupport_eq,Metric.mem_closedBall]
      change ¬dist y x ≤ ε/2
      rw [Metric.mem_ball] at he
      linarith
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
    simp [k,show χ z = 0 from hz]
  · intro y _ he
    rcases he with he|he
    · simp [k,χ.one_of_mem_closedBall he]
    · unfold k
      rw [he]
      ring

private theorem radialFrame (s : Solution g G) (hdom : c.e.source = W)
    (hb : ContinuousOn c.e Kball) : ∃ u, LocalFrame s c.e u := by
  let P := fun t : ℝ => Lifted s c (fun _ => t)
  have h0 : P 0 := by
    let p := c.e 0
    refine ⟨fun i _ => s.B.t i p p,?_⟩
    intro y _
    simp only [zero_smul]
    exact ⟨fun i hi => ⟨contDiffAt_const,s.B.group i p p ⟨hi,s.B.covers p⟩⟩,
      fun i j hi hj => s.B.cocycle i j p p ⟨⟨hi,hj⟩,s.B.covers p⟩⟩
  have step (t : ℝ) (ht : t ∈ times) :
      ∀ᶠ b in 𝓝[times] t, (P t → P b) ∧ (P b → P t) := by
    filter_upwards [advanceNear s hdom hb t ht] with b H
    have h (a d : ℝ) (ha : a ∈ uIcc t b) (hd : d ∈ uIcc t b) : P a → P d := by
      intro h
      obtain ⟨k,_,_,⟨w,hw⟩,he⟩ := H (fun _ => a) contDiffOn_const (fun _ _ => ha) h d hd
      refine ⟨w,fun y hy => ?_⟩
      have hh := hw y hy
      rw [he y hy (.inl (Metric.ball_subset_closedBall hy))] at hh
      exact hh
    exact ⟨h _ _ left_mem_uIcc right_mem_uIcc,h _ _ right_mem_uIcc left_mem_uIcc⟩
  obtain ⟨v,hv⟩ := (isPreconnected_Icc.induction₂' (fun a d => P a → P d) step
    (fun _ _ _ _ _ _ f g => g ∘ f) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)) h0
  have H (x : M) (hx : x ∈ c.e.target) := hv (c.e.symm x) (hdom ▸ c.e.map_target hx)
  simp +contextual only [one_smul,c.e.right_inv] at H
  refine ⟨fun i => v i ∘ c.e.symm,fun i => ⟨?_,fun x hx => ((H x hx.1).1 i hx.2).2⟩,
    fun i j x hx => (H x hx.1.1).2 i j hx.1.2 hx.2⟩
  intro a b x hx
  let E := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
  have hh := E.contDiff.contDiffAt.comp _ ((H x hx.1).1 i hx.2).1
  exact (hh.comp_contMDiffAt (c.inverse.contMDiffAt
    (c.e.open_target.mem_nhds hx.1))).contMDiffWithinAt

end Radial
section Pullback
open VectorField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem LocalChart.frameMD (c : LocalChart M) : c.e.MDifferentiable 𝓘(ℝ,X) M.model :=
  ⟨c.smooth.mdifferentiableOn (by simp),c.inverse.mdifferentiableOn (by simp)⟩

private noncomputable def LocalChart.radialVector (c : LocalChart M) (v : X) : TangentField M :=
  mpullback M.model 𝓘(ℝ,X) c.e.symm (fun y => (v : TangentSpace 𝓘(ℝ,X) y))

private theorem LocalChart.radialVector_eq (c : LocalChart M) (v : X) (hz : z ∈ c.e.source) :
    c.radialVector v (c.e z) = mfderiv 𝓘(ℝ,X) M.model c.e z v := by
  have hi : (mfderiv M.model 𝓘(ℝ,X) c.e.symm (c.e z)).IsInvertible :=
    ⟨c.frameMD.symm.mfderiv (c.e.map_source hz),rfl⟩
  exact hi.inverse_apply_eq.mpr ((c.frameMD.mfderiv hz).symm_apply_apply v).symm

private theorem frameConstantVF (v y : X) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,X) X)) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const

private theorem LocalChart.radialVector_smooth (c : LocalChart M) (v : X) {x : M} (hx : x ∈ c.e.target) :
    C601.VF x (c.radialVector v) :=
  (frameConstantVF v (c.e.symm x)).mpullback_vectorField_preimage
    (c.inverse.contMDiffAt (c.e.open_target.mem_nhds hx)) ⟨c.frameMD.symm.mfderiv hx,rfl⟩ (by simp)

variable {u : M → M → Mat r}

private theorem sameTransform (hu : LocalFrame s c.e u) (x p q : M)
    (hx : x ∈ c.e.target) (hp : x ∈ s.B.patch p) (hq : x ∈ s.B.patch q)
    (v : Tangent M x) :
    transform (s.A p) (u p) x v = transform (s.A q) (u q) x v := by
  have he : s.B.t p q * u q =ᶠ[𝓝 x] u p := by
    filter_upwards [c.e.open_target.mem_nhds hx,(s.B.opened p).mem_nhds hp,
      (s.B.opened q).mem_nhds hq] with y hy hpy hqy using hu.2 p q y ⟨⟨hy,hpy⟩,hqy⟩
  have ht : C601.S x (s.B.t p q) := fun i j => (s.B.smooth p q i j).contMDiffAt
    (((s.B.opened p).inter (s.B.opened q)).mem_nhds ⟨hp,hq⟩)
  have hq' : C601.S x (u q) := fun i j => ((hu.1 q).1 i j).contMDiffAt
    ((c.e.open_target.inter (s.B.opened q)).mem_nhds ⟨hx,hq⟩)
  have hd := (C601.dir_congr (X := extend x v) he).symm.trans
    (C601.dir_mul ht hq')
  unfold C601.dir at hd
  rw [C601.ext_self] at hd
  unfold transform
  rw [hd,← hu.2 p q x ⟨⟨hx,hp⟩,hq⟩,s.ym.1.2 p q x ⟨hp,hq⟩,transform,
    Matrix.conjTranspose_mul,mul_add,← mul_assoc _ (s.B.t p q x) (Gauge.diff (u q) x v),
    mul_assoc _ (s.B.t p q x)ᴴ (s.B.t p q x),
    (G.unitary _ (s.B.group p q x ⟨hp,hq⟩)).1,mul_one]
  simp only [mul_add,add_mul,mul_assoc,add_assoc]

private def potentialIn (s : Solution g G) (c : LocalChart M) (u : M → M → Mat r)
    (y : X) : One r :=
  ((C601.L (C601.transformed (s.A (c.e y)) (u (c.e y))) (c.e y)).comp
    (mfderiv 𝓘(ℝ,X) M.model c.e y).toLinearMap).toContinuousLinearMap

private theorem inPatchFormula (hu : LocalFrame s c.e u) (y : X) (hy : y ∈ c.e.source)
    (p : M) (hp : c.e y ∈ s.B.patch p) (v : X) :
    potentialIn s c u y v =
      transform (s.A p) (u p) (c.e y) (mfderiv 𝓘(ℝ,X) M.model c.e y v) :=
  sameTransform hu _ _ _ (c.e.map_source hy) (s.B.covers _) hp _

private theorem smoothIn (hu : LocalFrame s c.e u) :
    ContDiffOn ℝ ∞ (potentialIn s c u) c.e.source := by
  apply contDiffOn_clm_apply.mpr
  intro v y hy
  let p := c.e y
  have hp := s.B.covers p
  have ht := c.e.map_source hy
  have sv : ∀ᶠ x in 𝓝 p, C601.VF x (c.radialVector v) :=
    (c.e.open_target.eventually_mem ht).mono fun _ hx => c.radialVector_smooth _ hx
  have su : C601.S p (u p) := fun i j => ((hu.1 p).1 i j).contMDiffAt
    ((c.e.open_target.inter (s.B.opened p)).mem_nhds ⟨ht,hp⟩)
  have sa := C601.evS (s.B.opened p) (s.ym.1.1 p).1 hp sv
  let f := C601.ev (C601.transformed (s.A p) (u p)) (c.radialVector v)
  have hs : C601.S p f := by
    unfold f
    rw [C601.transform_eq]
    exact ((su.star.times sa).times su).plus (su.star.times (su.along sv.self_of_nhds))
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have H : ContDiffAt ℝ ∞ (fun z i j => f (c.e z) i j) y :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      ((hs i j).comp y (c.smooth.contMDiffAt (c.e.open_source.mem_nhds hy))).contDiffAt
  have H' : ContDiffAt ℝ ∞ (f ∘ c.e) y := L.contDiff.contDiffAt.comp y H
  apply ContDiffAt.contDiffWithinAt
  apply H'.congr_of_eventuallyEq
  filter_upwards [c.e.open_source.mem_nhds hy,c.e.continuousAt hy ((s.B.opened p).mem_nhds hp)]
    with z hz hzp
  change potentialIn s c u z v = transform (s.A p) (u p) (c.e z) (c.radialVector v (c.e z))
  rw [c.radialVector_eq _ hz,inPatchFormula hu z hz p hzp]

open private entryDeriv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

private theorem lieIn (hu : LocalFrame s c.e u) (y : X) (hy : y ∈ c.e.source) (v : X) :
    potentialIn s c u y v ∈ G.lie := by
  let p := c.e y
  let w := mfderiv 𝓘(ℝ,X) M.model c.e y v
  have hp := s.B.covers p
  have ht := c.e.map_source hy
  have hm := ((hu.1 p).2 p ⟨ht,hp⟩)
  rw [inPatchFormula hu y hy p hp,transform]
  refine G.lie.add_mem (GaugeSpaces.conjugate_mem G hm ((s.ym.1.1 p).2 p hp w)) ?_
  let l := fun t : ℝ => y + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have h0 : l 0 = y := by simp [l]
  let γ := u p ∘ c.e ∘ l
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ G.carrier := by
    have H : Tendsto l (𝓝 0) (𝓝 y) := h0 ▸ hl.continuousAt.tendsto
    filter_upwards [H.eventually (c.e.continuousAt hy
      ((c.e.open_target.inter (s.B.opened p)).mem_nhds ⟨ht,hp⟩))] with t h
    exact (hu.1 p).2 _ h
  have hd (i j : Fin r) : HasDerivAt (fun t => γ t i j) (Gauge.diff (u p) p w i j) 0 := by
    have h := ((hu.1 p).1 i j).contMDiffAt
      ((c.e.open_target.inter (s.B.opened p)).mem_nhds ⟨ht,hp⟩)
    have hc := c.smooth.contMDiffAt (c.e.open_source.mem_nhds hy)
    have eq := mfderiv_comp_apply y (h.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at eq
    have D := ((h.comp y hc).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have H := D.comp_hasDerivAt_of_eq 0 hl h0.symm
    change fderiv ℝ ((fun x => u p x i j) ∘ c.e) y v = Gauge.diff (u p) p w i j at eq
    rw [eq] at H
    exact H
  have H := GaugeSpaces.logDeriv_mem G he (entryDeriv hd)
  rw [show γ 0 = u p (c.e y) by simp [γ,h0]] at H
  exact H

end Pullback

theorem ballRepresentation {M : Manifold} (_hc : Closed M) (_dim : M.dim = 4)
    {g : RiemannianMetric M} {r : ℕ} {G : StructureGroup r} (s : Solution g G)
    (c : LocalChart M) (hdom : c.e.source = Metric.ball (0 : X) 1)
    (hb : ContinuousOn c.e (Metric.closedBall (0 : X) 1)) :
    ∃ (a : X → One r) (u : M → M → Mat r), Represents s c u a := by
  obtain ⟨u,hu⟩ := radialFrame s hdom hb
  exact ⟨potentialIn s c u,u,hu,⟨smoothIn hu,lieIn hu⟩,inPatchFormula hu⟩

end IndexGeometry.GEO12.Concentration
