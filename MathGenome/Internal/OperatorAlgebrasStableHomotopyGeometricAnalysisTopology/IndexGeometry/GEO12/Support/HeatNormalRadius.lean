import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HeatNormalRadius
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial
open Geometry Sobolev TensorCalculus Transport.Native C0303
namespace NormalConstruction
set_option maxHeartbeats 1500000
variable {M : Manifold} {g : RiemannianMetric M} (B : Gauge g)
local notation "J" => Geometry.unitInterval

private theorem scalar {c : ℝ → M} {t : ℝ} {U : Set M} (hu : U ∈ 𝓝 (c t))
    {f : M → ℝ} (hf : ScalarOn M U f) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J)
    (ht : t ∈ J) :
    HasDerivWithinAt (fun r => f (c r)) (d f (c t) (velocity c J t)) J t := by
  have ha := (hf.contMDiffAt hu).mdifferentiableAt (by simp)
  have hb := (hc t ht).mdifferentiableWithinAt (by simp)
  have h := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (ha.comp_mdifferentiableWithinAt t hb)).hasDerivWithinAt
  have he := mfderiv_comp_mfderivWithin t ha hb (unitUnique ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hh : derivWithin (f ∘ c) J t = d f (c t) (velocity c J t) :=
    congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ,ℝ) ((f ∘ c) t) =>
      @id ℝ (D (1:ℝ))) he
  rw [hh] at h
  exact h

/-- Subtract the frozen extension of the velocity. Its difference from the velocity
vanishes at the base time, so derivatives of the frame change drop out. -/
private theorem parallel_of_coeff {c : ℝ → M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 c J) (hm : MapsTo c J B.src)
    (hd : ∀ t ∈ J, ∀ i, HasDerivWithinAt
      (fun s => (B.b (c s)).equivFun (velocity c J s) i)
      (g.g (c t) (velocity c J t) (leviCivita g (fun u => B.b u i) (c t) (velocity c J t))) J t) :
    geodesic g c J := by
  refine ⟨hc,?_⟩
  intro t ht
  let x := c t
  let V := velocity c J
  let Y := Geometry.extend x (V t)
  let L := leviCivita g Y x (V t)
  let U := (chart x).source ∩ B.src
  have ho : IsOpen U := (isOpen_extChartAt_source x).inter (isOpen_extChartAt_source B.a)
  have hx : x ∈ U := ⟨mem_extChartAt_source _,hm ht⟩
  have hy : VectorFieldOn M U Y := (extend_smooth x (V t)).mono inter_subset_left
  have ey : Y x = V t := extend_self _ _
  let a := fun (s : ℝ) (i : Fin M.dim) =>
    (B.b (c s)).equivFun (V s) i - (B.b (c s)).equivFun (Y (c s)) i
  have ha (i) : HasDerivWithinAt (fun s => a s i) (-((B.b x).equivFun L i)) J t := by
    let W : TangentField M := fun u => B.b u i
    have hw : VectorFieldOn M U W := (B.smooth i).mono inter_subset_right
    have h := scalar (ho.mem_nhds hx) (g.smooth U ho Y W hy hw) hc ht
    have he := compatible M g U ho Y Y W hy hy hw x hx
    unfold nabla at he
    rw [ey] at he
    change HasDerivWithinAt _ (d _ x (V t)) J t at h
    rw [he] at h
    have hh := (hd t ht i).sub h
    erw [B.coeff_eq x L i]
    change HasDerivWithinAt _ (g.g x (V t) (leviCivita g W x (V t)) -
      (g.g x L (W x) + g.g x (V t) (leviCivita g W x (V t)))) J t at hh
    rw [sub_add_cancel_right] at hh
    refine hh.congr_of_mem ?_ ht
    intro s _
    exact congrArg (_ - ·) (B.coeff_eq _ _ i)
  apply hasDerivWithinAt_pi.mpr
  intro k
  let f := fun i s => coframe x k (c s) (B.b (c s) i)
  have hp (i) : HasDerivWithinAt (fun s => a s i * f i s)
      (-((B.b x).equivFun L i) * f i t) J t := by
    have hf := scalar (ho.mem_nhds hx) (coframe_smooth k U ho inter_subset_left _
      ((B.smooth i).mono inter_subset_right)) hc ht
    have hz : a t i = 0 := sub_eq_zero.mpr (congrArg (fun w => (B.b x).equivFun w i) ey.symm)
    simpa only [hz,zero_mul,add_zero] using! (ha i).mul hf
  have span (s : ℝ) (w : Tangent M (c s)) :
      ∑ i, (B.b (c s)).equivFun w i * f i s = components x (c s) w k := by
    have he := congrArg (coframe x k (c s)) ((B.b (c s)).sum_repr w)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hp i)
  simp only [neg_mul,Finset.sum_neg_distrib] at hs
  rw [span t L] at hs
  refine (hs.add_const (components x x (V t) k)).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hc.continuousOn t ht (ho.mem_nhds hx)] with s h
  have he : components x (c s) (Y (c s)) = components x x (V t) :=
    ((isInvertible_mfderiv_extChartAt h.1).inverse_apply_eq.mp rfl).symm
  change components x (c s) (V s) k = (∑ i, a s i * f i s) + _
  simp only [a,sub_mul,Finset.sum_sub_distrib,span,he,sub_add_cancel]

structure Solution (q : ℝ → Flat M) : Prop where
  mem : ∀ s ∈ J, (q s).1 ∈ B.tgt
  ode : ∀ s ∈ J, HasDerivWithinAt q (B.rhs (q s)) J s

def base (q : ℝ → Flat M) (s : ℝ) := (chart B.a).symm (q s).1

variable {B} {q : ℝ → Flat M}

theorem Solution.smooth (h : Solution B q) (cl : Closed M) :
    ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 (base B q) J := by
  have hc : ContinuousOn q J := fun s hs => (h.ode s hs).continuousWithinAt
  have hd : ContDiffOn ℝ 1 q J := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
    refine ⟨fun s hs => (h.ode s hs).differentiableWithinAt,?_⟩
    have hh : ContinuousOn (B.rhs ∘ q) J := fun s hs =>
      (B.smooth_rhs cl _ (h.mem s hs)).continuousAt.comp_continuousWithinAt (hc s hs)
    exact hh.congr fun s hs => (h.ode s hs).derivWithin (unitUnique hs)
  exact ((contMDiffOn_extChartAt_symm (I := M.model) (n := 1) B.a)).comp
    (contMDiffOn_iff_contDiffOn.mpr hd.fst) (fun _ hs => h.mem _ hs)

theorem Solution.code (h : Solution B q) (cl : Closed M) (s : ℝ) (hs : s ∈ J) :
    B.code (liftPath (base B q) s) = q s := by
  let c := base B q
  have hx : c s ∈ B.src := (chart B.a).map_target (h.mem s hs)
  have ha := (contMDiffAt_extChartAt' (I := M.model) (n := ∞)
    (x := B.a) (by simpa only [extChartAt_source] using hx)).mdifferentiableAt (by simp)
  have hb := (h.smooth cl s hs).mdifferentiableWithinAt (by simp)
  have he := mfderiv_comp_mfderivWithin s ha hb (unitUnique hs).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  have hh : derivWithin (chart B.a ∘ c) J s = components B.a (c s) (velocity c J s) :=
    congrArg (fun D : TangentSpace 𝓘(ℝ,ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ,X M) ((chart B.a ∘ c) s) =>
      @id (X M) (D (1:ℝ))) he
  have eq (r : ℝ) (hr : r ∈ J) : (chart B.a ∘ c) r = (q r).1 :=
    (chart B.a).right_inv (h.mem r hr)
  have hp : HasDerivWithinAt (fun r => (q r).1) (B.rhs (q s)).1 J s :=
    (ContinuousLinearMap.fst ℝ (X M) (X M)).hasFDerivAt.comp_hasDerivWithinAt s (h.ode s hs)
  have hd := (hp.congr_of_mem eq hs).derivWithin (unitUnique hs)
  let w : X M := (B.b (c s)).equivFun.symm (q s).2
  have e : B.code (c s,w) = q s := B.code_read (h.mem s hs)
  have h1 : (B.rhs (q s)).1 = components B.a (c s) w :=
    congrArg Prod.fst ((congrArg B.rhs e.symm).trans (B.rhs_code _ w hx))
  have h2 : velocity c J s = w :=
    (isInvertible_mfderiv_extChartAt hx).bijective.1 (hh.symm.trans (hd.trans h1))
  change B.code (c s,velocity c J s) = _
  rw [h2]
  exact e

theorem Solution.geo (h : Solution B q) (cl : Closed M) : geodesic g (base B q) J := by
  let c := base B q
  have hm : MapsTo c J B.src := fun _ hs => (chart B.a).map_target (h.mem _ hs)
  apply parallel_of_coeff B (h.smooth cl) hm
  intro t ht i
  have hd : HasDerivWithinAt (fun r => B.code (liftPath c r))
      (B.rhs (q t)) J t := (h.ode t ht).congr_of_mem (h.code cl) ht
  rw [← h.code cl t ht] at hd
  erw [liftPath,B.rhs_code _ (velocity c J t) (hm ht)] at hd
  have hv := (ContinuousLinearMap.snd ℝ (X M) (X M)).hasFDerivAt.comp_hasDerivWithinAt t hd
  exact hasDerivWithinAt_pi.mp hv i

variable (B)

def Ends (w : Flat M) (u : X M) : Prop :=
  ∃ q : ℝ → Flat M, Solution B q ∧ q 0 = w ∧ (q 1).1 = u

/-- Rescale the local flow from a small positive time to time one, scaling
the input and output velocities by reciprocal factors. -/
theorem endpoints (cl : Closed M) (a : X M) (ha : a ∈ B.tgt) :
    ∃ F : Flat M → X M, ∀ᶠ w in 𝓝 (a,(0 : X M)), ContDiffAt ℝ ∞ F w ∧ Ends B w (F w) := by
  let D : Set (Flat M) := {w | w.1 ∈ B.tgt}
  have ho : IsOpen D := (B.open_tgt cl).preimage continuous_fst
  obtain ⟨Φ,T,U,hT,hU,hΦ⟩ := chart_flow B.rhs D ho
    (fun q hq => (B.smooth_rhs cl q hq).contDiffWithinAt) (a,0) ha
  obtain ⟨l,b,ht,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨k,hk,hkb⟩ := exists_between ht.2
  have hT' (s : ℝ) (hs : s ∈ J) : k*s ∈ T :=
    H ⟨ht.1.trans_le (mul_nonneg hk.le hs.1), (mul_le_of_le_one_right hk.le hs.2).trans_lt hkb⟩
  let R (c : ℝ) := (ContinuousLinearMap.fst ℝ (X M) (X M)).prod
    (c • ContinuousLinearMap.snd ℝ (X M) (X M))
  refine ⟨fun w => (Φ k (R k⁻¹ w)).1,?_⟩
  have e : R k⁻¹ (a,0) = (a,0) := Prod.ext rfl (smul_zero k⁻¹)
  have hu : ∀ᶠ w in 𝓝 (a,(0 : X M)), R k⁻¹ w ∈ U :=
    (R k⁻¹).continuous.continuousAt (by rwa [e])
  filter_upwards [hu] with w hw
  let z := R k⁻¹ w
  have hj : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have ht' : k ∈ T := by simpa using hT' 1 hj
  refine ⟨(((hΦ z hw).2 k ht').2.2.comp w (R k⁻¹).contDiff.contDiffAt).fst,
    fun s => R k (Φ (k*s) z),⟨fun s hs => ((hΦ z hw).2 _ (hT' s hs)).1,?_⟩,?_,?_⟩
  · intro s hs
    have hf : HasDerivAt (fun r => k*r) k s := by
      simpa using (hasDerivAt_id' s).const_mul k
    have hd := ((hΦ z hw).2 _ (hT' s hs)).2.1.scomp s hf
    have eq (p : Flat M) : B.rhs (R k p) = R k (k • B.rhs p) := by
      change B.rhs (p.1,k • p.2) =
        ((k • B.rhs p).1,k • (k • B.rhs p).2)
      ext i <;> simp only [Gauge.rhs,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,Prod.smul_snd,
        Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro j _
      · ring
      · apply Finset.sum_congr rfl
        intro m _
        ring
    rw [eq]
    exact ((R k).hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt
  · change R k (Φ (k*0) z) = w
    rw [mul_zero,(hΦ z hw).1]
    exact Prod.ext rfl (smul_inv_smul₀ hk.ne' w.2)
  · change (Φ (k*1) z).1 = (Φ k z).1
    rw [mul_one]

variable {B}

private theorem radial (cl : Closed M) {a v u : X M} (h : Solution B q)
    (h0 : q 0 = (a,v)) {s : ℝ} (hs : s ∈ J) (he : Ends B (a,s • v) u) :
    u = (q s).1 := by
  obtain ⟨p,hp,hp0,hp1⟩ := he
  have hj : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have ht : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have ini {r : ℝ → Flat M} (hr : Solution B r) :
      liftPath (base B r) 0 = B.read (r 0) := by
    rw [← hr.code cl 0 hj, B.read_code (p := liftPath (base B r) 0)
      ((chart B.a).map_target (hr.mem 0 hj))]
  have ha := (lift_trajectory (h.geo cl)).affine s 0 (by
    intro r hr
    change s*r+0 ∈ J
    rw [add_zero]
    exact ⟨mul_nonneg hs.1 hr.1,(mul_le_of_le_one_right hs.1 hr.2).trans hs.2⟩)
  have hi : liftPath (base B p) 0 = dilate s (liftPath (base B q) (s*0+0)) := by
    rw [mul_zero,add_zero,ini hp,ini h,hp0,h0]
    exact Prod.ext rfl (map_smul _ s v)
  have hh := (lift_trajectory (hp.geo cl)).unique cl ha hi ht
  change liftPath _ 1 = dilate s (liftPath _ (s*1+0)) at hh
  rw [mul_one,add_zero] at hh
  rw [← hp1,← hp.code cl 1 ht,hh]
  exact (congrArg Prod.fst (h.code cl s hs) : (B.code (liftPath (base B q) s)).1 = (q s).1)

/-- Use uniqueness along radial lines to compute the velocity derivative
at zero. Testing a small positive multiple suffices in each direction. -/
private theorem nonsingular (cl : Closed M) {a : X M} {F : Flat M → X M}
    (hf : ∀ᶠ w in 𝓝 (a,(0 : X M)), ContDiffAt ℝ ∞ F w ∧ Ends B w (F w)) :
    Function.Injective (fderiv ℝ (fun v => F (a,v)) 0) := by
  let f := fun v => F (a,v)
  have hd : DifferentiableAt ℝ f 0 :=
    (hf.self_of_nhds.1.comp (0 : X M) (f := fun v => (a,v))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have he : ∀ᶠ v in 𝓝 (0 : X M), Ends B (a,v) (f v) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hf.mono fun _ h => h.2)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, Ends B (a,s • v) (f (s • v)) :=
    (show ContinuousWithinAt (fun s : ℝ => s • v) (Ioi 0) 0 by fun_prop).eventually
      (p := fun u => Ends B (a,u) (f u))
      (by simpa using he)
  obtain ⟨s,hs,hh⟩ := (eventually_mem_nhdsWithin.and hm).exists
  let w := s • v
  obtain ⟨q,hq,h0,_⟩ := hh
  have hj : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have ha : HasDerivAt (fun r : ℝ => r • w) w 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const w
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ha (zero_smul ℝ w).symm
  have hz : fderiv ℝ f 0 w = 0 := by
    change fderiv ℝ f 0 (s • v) = _
    rw [map_smul,show fderiv ℝ f 0 v = 0 from hv,smul_zero]
  rw [hz] at hcomp
  have eq : (fun r => (q r).1) =ᶠ[𝓝[J] 0] (f ∘ fun r : ℝ => r • w) := by
    filter_upwards [self_mem_nhdsWithin,ha.continuousAt.continuousWithinAt.eventually
      (by simpa only [zero_smul] using he :
        ∀ᶠ u in 𝓝 ((fun r : ℝ => r • w) 0), Ends B (a,u) (f u))] with r hr hu
    exact (radial cl hq h0 hr hu).symm
  have h1 := hcomp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem eq hj
  have h2 := (ContinuousLinearMap.fst ℝ (X M) (X M)).hasFDerivAt.comp_hasDerivWithinAt 0 (hq.ode 0 hj)
  have h3 : (B.rhs (q 0)).1 = 0 :=
    (h2.derivWithin (unitUnique hj)).symm.trans (h1.derivWithin (unitUnique hj))
  let x := (chart B.a).symm a
  have hx : x ∈ B.src := (chart B.a).map_target (by
    have h := hq.mem 0 hj
    rwa [h0] at h)
  let u := (B.b x).equivFun.symm w
  have ec : B.code (x,u) = q 0 := by
    rw [h0]
    apply B.code_read (p := (a,w))
    simpa only [h0] using hq.mem 0 hj
  rw [← ec,B.rhs_code x u hx] at h3
  have hu : u = 0 := (isInvertible_mfderiv_extChartAt hx).bijective.1
    (h3.trans (map_zero _).symm)
  have hw : w = 0 := (B.b x).equivFun.symm.injective (hu.trans (map_zero _).symm)
  exact (smul_eq_zero.mp hw).resolve_left (ne_of_gt (show 0 < s from hs))

/-- Invert the joint map retaining the base coordinate. Openness of invertibility
gives smoothness of the inverse at every nearby smooth point of the forward map. -/
private theorem inverse_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] (F : V × V → V) (a : V)
    (hs : ContDiffAt ℝ ∞ F (a,0))
    (hi : Function.Injective (fderiv ℝ (fun v => F (a,v)) 0)) :
    ∃ E : OpenPartialHomeomorph (V × V) (V × V),
      (∀ p, E p = (p.1,F p)) ∧ ∀ᶠ p in 𝓝 (a,(0 : V)), p ∈ E.source ∧
        (ContDiffAt ℝ ∞ F p → ContDiffAt ℝ ∞ E.symm (E p)) := by
  let H := fun p : V × V => (p.1,F p)
  let z := (a,(0 : V))
  have hh : ContDiffAt ℝ ∞ H z := contDiffAt_fst.prodMk hs
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  let D := (ContinuousLinearMap.fst ℝ V V).prod (fderiv ℝ F z)
  have hD : HasFDerivAt H D z := hasFDerivAt_fst.prodMk hd
  have hinc : HasFDerivAt (fun w : V => (a,w)) (ContinuousLinearMap.inr ℝ V V) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) a 0).prodMk (hasFDerivAt_id _)
  have e0 : fderiv ℝ (fun v => F (a,v)) 0 = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ V V) := (hd.comp 0 hinc).fderiv
  rw [e0] at hi
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,w⟩ h
    change (u,fderiv ℝ F z (u,w)) = (0,0) at h
    obtain ⟨rfl,h2⟩ := Prod.mk.inj h
    exact Prod.ext rfl (hi (h2.trans (map_zero _).symm))
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hE : HasFDerivAt H (e : V × V →L[ℝ] V × V) z := hD
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let E := hh.toOpenPartialHomeomorph H hE hn
  have hz : z ∈ E.source := hh.mem_toOpenPartialHomeomorph_source hE hn
  have ho : (fderiv ℝ H z).IsInvertible := ⟨e,hE.fderiv.symm⟩
  refine ⟨E,fun _ => rfl,?_⟩
  filter_upwards [E.open_source.mem_nhds hz,
    (hh.continuousAt_fderiv hn).eventually ho.eventually_nhds] with p hp h
  refine ⟨hp,fun hf => ?_⟩
  obtain ⟨d,he⟩ := h
  have hs' : ContDiffAt ℝ ∞ H p := contDiffAt_fst.prodMk hf
  apply E.contDiffAt_symm (f₀' := d) (E.map_source hp)
  · rw [E.left_inv hp,he]
    exact (hs'.differentiableAt hn).hasFDerivAt
  · rw [E.left_inv hp]
    exact hs'

def Good (g : RiemannianMetric M) (y : M) (r : ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph (X M) M,
    e.source = {v | radius g y v < r} ∧
    (∀ v ∈ e.source, expGraph g y v (e v)) ∧
    ContMDiffOn 𝓘(ℝ, X M) M.model ∞ e e.source ∧
    ContMDiffOn M.model 𝓘(ℝ, X M) ∞ e.symm e.target

private theorem graph_of_ends (cl : Closed M) {y : M} (hy : y ∈ B.src)
    {v u : X M} (he : Ends B (B.code (y,v)) u) :
    u ∈ B.tgt ∧ expGraph g y v ((chart B.a).symm u) := by
  obtain ⟨q,hq,h0,rfl⟩ := he
  have hj : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have ht : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have hi : liftPath (base B q) 0 = (y,v) :=
    (B.read_code (p := liftPath (base B q) 0) ((chart B.a).map_target (hq.mem 0 hj))).symm.trans
      ((congrArg B.read ((hq.code cl 0 hj).trans h0)).trans (B.read_code hy))
  refine ⟨hq.mem 1 ht,base B q,hq.geo cl,⟨congrArg Prod.fst hi,?_⟩,rfl⟩
  have aux {x z : M} (h : x = z) (w : Tangent M x) :
      (show X M from (show Tangent M z from h ▸ w)) = (show X M from w) := by
    subst z
    rfl
  exact (aux (congrArg Prod.fst hi) _).trans (congrArg Prod.snd hi)

variable (B)

/-- Fix the base point and restrict the joint inverse to the image of the
metric ball. The target conditions describe this image as an open set. -/
private theorem slice (cl : Closed M) (y : M) (hy : y ∈ B.src)
    (r : ℝ) (F : Flat M → X M) (E : OpenPartialHomeomorph (Flat M) (Flat M))
    (he : ∀ p, E p = (p.1,F p))
    (h : ∀ v : X M, sizeVector (M := M) v < r →
      let p := (chart B.a y,v)
      ContDiffAt ℝ ∞ F p ∧ Ends B p (F p) ∧ p ∈ E.source ∧
        ContDiffAt ℝ ∞ E.symm (E p)) : Good g y r := by
  let a := chart B.a y
  let L : X M ≃L[ℝ] X M := (show X M ≃ₗ[ℝ] X M from (B.b y).equivFun).toContinuousLinearEquiv
  let P := fun v => (a,L v)
  let Q := fun x => (a,chart B.a x)
  let f := fun v => (chart B.a).symm (F (P v))
  let k := fun x => L.symm (E.symm (Q x)).2
  let U := {v | sizeVector (M := M) (L v) < r}
  let W := {x | x ∈ B.src ∧ Q x ∈ E.target ∧ k x ∈ U}
  have hu : IsOpen U := by
    apply isOpen_lt _ continuous_const
    unfold sizeVector
    fun_prop
  have eq : U = {v | radius g y v < r} := by
    ext v
    have hh := radius_frame g y (B.ortho y) ((B.b y).equivFun v)
    erw [(B.b y).equivFun.symm_apply_apply] at hh
    change sizeVector (M := M) (L v) < r ↔ radius g y v < r
    rw [hh]
    rfl
  have hf (v) (hv : v ∈ U) : ContMDiffAt 𝓘(ℝ, X M) M.model ∞ f v ∧
      expGraph g y v (f v) ∧ f v ∈ B.src ∧ Q (f v) = E (P v) := by
    obtain ⟨hs,hd,_,_⟩ := h (L v) hv
    obtain ⟨ht,hg⟩ := graph_of_ends (v := v) cl hy hd
    have hm : F (P v) ∈ B.tgt := ht
    have hp : ContDiffAt ℝ ∞ P v := contDiffAt_const.prodMk L.contDiff.contDiffAt
    refine ⟨((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) B.a).contMDiffAt
      ((B.open_tgt cl).mem_nhds hm)).comp v
        (contMDiffAt_iff_contDiffAt.mpr (hs.comp v hp)),hg,(chart B.a).map_target hm,?_⟩
    rw [he]
    exact Prod.ext rfl ((chart B.a).right_inv hm)
  have hl (v) (hv : v ∈ U) : k (f v) = v := by
    unfold k
    rw [(hf v hv).2.2.2,E.left_inv (show P v ∈ E.source from (h (L v) hv).2.2.1)]
    exact L.symm_apply_apply _
  have hr (x) (hx : x ∈ W) : P (k x) = E.symm (Q x) ∧ f (k x) = x := by
    have ee := E.right_inv hx.2.1
    rw [he] at ee
    have e : P (k x) = E.symm (Q x) := Prod.ext (congrArg Prod.fst ee).symm
      (L.apply_symm_apply _)
    refine ⟨e,?_⟩
    unfold f
    rw [e]
    exact (congrArg (chart B.a).symm (congrArg Prod.snd ee)).trans ((chart B.a).left_inv hx.1)
  have hq (x) (hx : x ∈ B.src) : ContMDiffAt M.model 𝓘(ℝ, X M) ∞ (chart B.a) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have hk (x) (hx : x ∈ W) : ContMDiffAt M.model 𝓘(ℝ, X M) ∞ k x := by
    have hh : ContDiffAt ℝ ∞ E.symm (E (P (k x))) := (h _ hx.2.2).2.2.2
    rw [(hr x hx).1,E.right_inv hx.2.1] at hh
    have hd : ContDiffAt ℝ ∞ (fun z => L.symm (E.symm (a,z)).2) (chart B.a x) :=
      L.symm.contDiff.contDiffAt.comp _ (hh.comp _ (f := fun z => (a,z))
        (contDiffAt_const.prodMk contDiffAt_id)).snd
    exact (contMDiffAt_iff_contDiffAt.mpr hd).comp x (hq x hx.1)
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc : ContinuousAt Q x := continuousAt_const.prodMk (hq x hx.1).continuousAt
    exact inter_mem ((isOpen_extChartAt_source B.a).mem_nhds hx.1)
      (inter_mem (hc (E.open_target.mem_nhds hx.2.1)) ((hk x hx).continuousAt (hu.mem_nhds hx.2.2)))
  have hs : ContMDiffOn 𝓘(ℝ, X M) M.model ∞ f U := fun v hv =>
    (hf v hv).1.contMDiffWithinAt
  have hi : ContMDiffOn M.model 𝓘(ℝ, X M) ∞ k W := fun x hx => (hk x hx).contMDiffWithinAt
  let e : OpenPartialHomeomorph (X M) M :=
    { toFun := f
      invFun := k
      source := U
      target := W
      map_source' := by
        intro v hv
        refine ⟨(hf v hv).2.2.1,?_,by rwa [hl v hv]⟩
        rw [(hf v hv).2.2.2]
        exact E.map_source (h _ hv).2.2.1
      map_target' := fun _ hx => hx.2.2
      left_inv' := hl
      right_inv' := fun x hx => (hr x hx).2
      continuousOn_toFun := hs.continuousOn
      continuousOn_invFun := hi.continuousOn
      open_source := hu
      open_target := hw }
  exact ⟨e,eq,fun v hv => (hf v hv).2.1,hs,hi⟩

theorem nearby (g : RiemannianMetric M) (cl : Closed M) (x : M) :
    ∃ U : Set M, ∃ r : ℝ, IsOpen U ∧ x ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ d : ℝ, d ≤ r → Good g y d := by
  let C := gaugeAt g x
  have hx : x ∈ C.src := mem_extChartAt_source _
  let a := chart C.a x
  obtain ⟨F,hf⟩ := endpoints C cl a ((chart C.a).map_source hx)
  obtain ⟨E,he,hh⟩ := inverse_family F a hf.self_of_nhds.1 (nonsingular cl hf)
  have hs := hf.and hh
  rw [nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hc : ContinuousAt (chart C.a) x := continuousAt_extChartAt' hx
  obtain ⟨W,hW,ho,hxW⟩ := mem_nhds_iff.mp
    (inter_mem ((isOpen_extChartAt_source C.a).mem_nhds hx) (hc hU))
  refine ⟨W,r,ho,hxW,hr,?_⟩
  intro y hy d hd
  apply slice C cl y (hW hy).1 d F E he
  intro v hv
  have hv' : ‖v‖ ≤ sizeVector (M := M) v := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hvm : v ∈ V := hrV (by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hv'.trans_lt hv).trans_le hd)
  have h := hsub (show (chart C.a y,v) ∈ U ×ˢ V from ⟨(hW hy).2,hvm⟩)
  exact ⟨h.1.1,h.1.2,h.2.1,h.2.2 h.1.1⟩

end NormalConstruction

/-- On a closed manifold the exponential charts exist on a common ball
strictly larger than the radius used in the heat construction. -/
theorem normal_exists {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) :
    ∃ ρ : ℝ, Nonempty (Normal A.g ρ) := by
  have : CompactSpace M := A.closed.1
  choose U r ho hx hr h using NormalConstruction.nearby A.g A.closed
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨R,hR,hle⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ s, R ≤ r x := by
    by_cases hn : s.Nonempty
    · obtain ⟨x,_,hm⟩ := s.exists_min_image r hn
      exact ⟨r x,hr x,hm⟩
    · exact ⟨1,one_pos,fun x hxs => (hn ⟨x,hxs⟩).elim⟩
  have hall (y : M) : NormalConstruction.Good A.g y R := by
    obtain ⟨x,hxs,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact h x y hy R (hle x hxs)
  unfold NormalConstruction.Good at hall
  choose e he hgeo hsm hinv using hall
  exact ⟨R/2,⟨⟨half_pos hR,R,half_lt_self hR,e,he,hgeo,hsm,hinv⟩⟩⟩

end IndexGeometry.GEO12.Heat.Radial
