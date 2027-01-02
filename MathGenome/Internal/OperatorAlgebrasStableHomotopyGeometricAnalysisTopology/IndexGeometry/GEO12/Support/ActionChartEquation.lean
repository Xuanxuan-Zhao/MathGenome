import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionChartEquation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.ActionVariation
open Geometry RicciFlow ReducedLength Transport.Native TensorCalculus
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {T t₀ s : ℝ}
  {a : M} {I J : Set ℝ} {O : Set (Model M)}

private theorem pull_smooth {D : Set M} {F : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ F (I ×ˢ D))
    (ht : MapsTo (fun u : ℝ => t₀-u^2) J I)
    (ho : O ⊆ (extChartAt M.model a).target)
    (hm : MapsTo (extChartAt M.model a).symm O D) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Model M => F (t₀-z.1^2,(extChartAt M.model a).symm z.2))
      (J ×ˢ O) := by
  intro z hz
  have h₁ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, ℝ) ∞
      (fun w => t₀-w.1^2) (J ×ˢ O) z :=
    (contDiffWithinAt_const.sub (contDiffWithinAt_fst.pow 2)).contMDiffWithinAt
  have h₂ : ContMDiffWithinAt 𝓘(ℝ, ℝ × Model M) 𝓘(ℝ, Model M) ∞ Prod.snd (J ×ˢ O) z :=
    contDiffWithinAt_snd.contMDiffWithinAt
  have h₃ := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) a (ho hz.2)).comp
    z h₂ (fun _ hw => extChartAt_target_subset_range a (ho hw.2))
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  exact (hf _ ⟨ht hz.1,hm hz.2⟩).comp z (h₁.prodMk h₃) (fun _ hw => ⟨ht hw.1,hm hw.2⟩)

private def liftVec (a : M) (v : Model M) : Tangent M a := ∑ i, v i • basis a i

set_option backward.isDefEq.respectTransparency false in
private theorem comp_lift (a : M) (v : Model M) : components a a (liftVec a v) = v := by
  unfold components liftVec
  erw [mfderiv_extChartAt_self, map_sum]
  simp only [map_smul]
  exact (Pi.basisFun ℝ (Fin M.dim)).sum_repr v

private theorem lift_comp (a : M) (v : Tangent M a) : liftVec a (components a a v) = v := by
  apply (isInvertible_mfderiv_extChartAt (I := M.model) (mem_extChartAt_source a)).injective
  exact comp_lift a _

set_option backward.isDefEq.respectTransparency false in
private theorem ext_sum (a : M) (v : Model M) (y : M) :
    Geometry.extend a (liftVec a v) y = ∑ i, v i • coordField a i y := by
  simp only [Geometry.extend, liftVec, components, map_sum, map_smul, coordField]

private theorem pair_sum (k : RiemannianMetric M) (a y : M) (v : Model M) :
    (∑ i, ∑ j, k.g y (coordField a i y) (coordField a j y) * v i * v j) =
    k.g y (Geometry.extend a (liftVec a v) y) (Geometry.extend a (liftVec a v) y) := by
  simp only [ext_sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_comm, mul_left_comm, k.symm]

private theorem positive (k : RiemannianMetric M) {a y : M}
    (hy : y ∈ (extChartAt M.model a).source) {v : Model M} (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, k.g y (coordField a i y) (coordField a j y) * v i * v j := by
  rw [pair_sum]
  apply k.positive
  intro hz
  have h := (isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp hz
  apply hv
  rw [← comp_lift a v, h, map_zero]
  rfl

private theorem velocity_eq {c : ℝ → M} {v : Model M}
    (hs : s ∈ J) (hi : J ∈ 𝓝[I] s) (hu : UniqueDiffWithinAt ℝ I s)
    (hc : MapsTo c J (extChartAt M.model a).source)
    (hq : HasDerivWithinAt (extChartAt M.model a ∘ c) v J s) :
    components a (c s) (velocity c I s) = v := by
  let e := extChartAt M.model a
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) M.model c I s := by
    apply MDifferentiableWithinAt.mono_of_mem_nhdsWithin _ hi
    have h := mdifferentiableWithinAt_extChartAt_symm (e.map_source (hc hs))
    exact (h.comp s hq.differentiableWithinAt.mdifferentiableWithinAt
      (fun _ _ => mem_range_self _)).congr (fun _ hx => (e.left_inv (hc hx)).symm)
        (e.left_inv (hc hs)).symm
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (c s) :=
    mdifferentiableAt_extChartAt (by simpa using hc hs)
  have h := mfderiv_comp_mfderivWithin s he hd hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h
  exact (congrArg (fun L => L (1 : ℝ)) h.symm).trans
    ((hq.mono_of_mem_nhdsWithin hi).derivWithin hu)

private theorem spatial {F : Model M → ℝ} {R : M → ℝ}
    (h : DifferentiableAt ℝ F (extChartAt M.model a a))
    (he : R =ᶠ[𝓝 a] F ∘ extChartAt M.model a) (w : Tangent M a) :
    d R a w = fderiv ℝ F (extChartAt M.model a a) (components a a w) := by
  have he' : MDifferentiableAt M.model 𝓘(ℝ, Model M) (extChartAt M.model a) a :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hh := (h.hasFDerivAt.hasMFDerivAt.comp a he'.hasMFDerivAt).congr_of_eventuallyEq he
  unfold d
  rw [hh.mfderiv]
  rfl

private theorem slice {H : ℝ × Model M → ℝ} {y : Model M}
    (ho : IsOpen O) (hy : y ∈ O) {L : ℝ × Model M →L[ℝ] ℝ}
    (hs : s ∈ J) (h : HasFDerivWithinAt H L (J ×ˢ O) (s,y)) :
    HasFDerivAt (fun z => H (s,z)) (L.comp (ContinuousLinearMap.inr ℝ ℝ (Model M))) y := by
  have d' : HasFDerivAt (fun z : Model M => (s,z)) (ContinuousLinearMap.inr ℝ ℝ (Model M)) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id _)
  exact h.comp_hasFDerivAt y d' (by filter_upwards [ho.mem_nhds hy] with z hz using ⟨hs,hz⟩)

-- Split the joint differential into time and space directions. Only the
-- space slice uses an open neighborhood, so this also works at the time boundary.
private theorem along {H : ℝ × Model M → ℝ} {q : ℝ → Model M} {R : M → ℝ}
    {w : Tangent M a} {b : ℝ} (hs : s ∈ J) (hu : UniqueDiffWithinAt ℝ J s)
    (ho : IsOpen O) (hm : MapsTo q J O) (he : q s = extChartAt M.model a a)
    (hq : HasDerivWithinAt q (components a a w) J s)
    (h : ContDiffOn ℝ ∞ H (J ×ˢ O))
    (ht : HasDerivWithinAt (fun u => H (u,q s)) b J s)
    (hr : R =ᶠ[𝓝 a] (fun y => H (s,y)) ∘ extChartAt M.model a) :
    HasDerivWithinAt (fun u => H (u,q u)) (b + d R a w) J s := by
  let L := fderivWithin ℝ H (J ×ˢ O) (s,q s)
  have hL : HasFDerivWithinAt H L (J ×ˢ O) (s,q s) :=
    (h.differentiableOn (by simp) _ ⟨hs,hm hs⟩).hasFDerivWithinAt
  have hb : HasDerivWithinAt (fun u => H (u,q s)) (L (1,0)) J s :=
    hL.comp_hasDerivWithinAt s
      (((hasDerivAt_id' s).prodMk (hasDerivAt_const s (q s))).hasDerivWithinAt)
      (by intro u hx; exact ⟨hx,hm hs⟩)
  have hd := slice ho (hm hs) hs hL
  have hd' : d R a w = L (0,components a a w) := by
    rw [he] at hd
    rw [spatial hd.differentiableAt hr, hd.fderiv]
    rfl
  rw [← ht.derivWithin hu, hb.derivWithin hu, hd', ← map_add]
  simpa only [Prod.mk_add_mk, add_zero, zero_add, Function.comp_def] using
    hL.comp_hasDerivWithinAt s ((hasDerivAt_id' s).hasDerivWithinAt.prodMk hq)
      (by intro u hx; exact ⟨hx,hm hx⟩)

-- Recover the velocity contribution from the product rule with the
-- second factor first held fixed at its value at s.
private theorem varying {n : ℕ} {A V : ℝ → Fin n → ℝ} {D : Fin n → ℝ} {b : ℝ}
    (hu : UniqueDiffWithinAt ℝ J s)
    (hA : ∀ i, DifferentiableWithinAt ℝ (fun u => A u i) J s)
    (hV : HasDerivWithinAt V D J s)
    (h : HasDerivWithinAt (fun u => ∑ i, A u i * V s i) b J s) :
    HasDerivWithinAt (fun u => ∑ i, A u i * V u i) (b + ∑ i, A s i * D i) J s := by
  have h₁ := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hA i).hasDerivWithinAt.mul_const (V s i)
  have h₂ := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hA i).hasDerivWithinAt.mul (hasDerivWithinAt_pi.mp hV i)
  rw [← h.derivWithin hu, h₁.derivWithin hu]
  simpa only [Finset.sum_add_distrib, Pi.mul_apply] using! h₂

set_option backward.isDefEq.respectTransparency false in
private theorem mom_pair (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (a : M)
    (s : ℝ) {y : M} (hy : y ∈ (extChartAt M.model a).source) (v : Model M) (i : Fin M.dim) :
    momentum (chartMetric g t₀ a) s (extChartAt M.model a y) v i =
    (g (t₀-s^2)).g y (Geometry.extend a (liftVec a v) y) (coordField a i y) := by
  rw [(g _).symm]
  simp only [momentum,chartMetric,Matrix.of_apply,
    ext_sum,map_sum,map_smul,smul_eq_mul,mul_comm]
  erw [(extChartAt M.model a).left_inv hy]

private abbrev SmoothG (g : ℝ → RiemannianMetric M) (t₀ : ℝ) (a : M)
    (J : Set ℝ) (O : Set (Model M)) :=
  ∀ i j, ContDiffOn ℝ ∞ (fun z => chartMetric g t₀ a z i j) (J ×ˢ O)

set_option backward.isDefEq.respectTransparency false in
private theorem force_pair (ho : IsOpen O) (hs : s ∈ J) (hy : extChartAt M.model a a ∈ O)
    (hG : SmoothG g t₀ a J O)
    (hR : ContDiffOn ℝ ∞ (fun z : ℝ × Model M =>
      scalar (g (t₀-z.1^2)) ((extChartAt M.model a).symm z.2)) (J ×ˢ O))
    (v : Model M) (i : Fin M.dim) :
    let k := g (t₀-s^2)
    let X := Geometry.extend a (liftVec a v)
    force (chartMetric g t₀ a) (chartPotential g t₀ a) s (extChartAt M.model a a) v i =
      d (fun y => k.g y (X y) (X y)) a (basis a i) / 2 +
      2*s^2 * d (scalar k) a (basis a i) := by
  let e := extChartAt M.model a
  let K := fun z => ∑ j, ∑ l, chartMetric g t₀ a z j l * v j * v l
  have hk : ContDiffOn ℝ ∞ K (J ×ˢ O) :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      ((hG j l).mul contDiffOn_const).mul contDiffOn_const
  have h₁ := slice ho hy hs ((hk.differentiableOn (by simp)) _ ⟨hs,hy⟩).hasFDerivWithinAt
  have h₂ := slice ho hy hs ((hR.differentiableOn (by simp)) _ ⟨hs,hy⟩).hasFDerivWithinAt
  have hb : components a a (basis a i) = Pi.single i 1 := by
    rw [← Pi.basisFun_apply]
    unfold components
    erw [mfderiv_extChartAt_self]
    rfl
  dsimp only
  rw [spatial h₁.differentiableAt (by
        filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a)] with y hy'
        simp only [Function.comp_apply,K,chartMetric,Matrix.of_apply,pair_sum]
        erw [e.left_inv hy']),
      spatial h₂.differentiableAt (by
        filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a)] with y hy'
        exact congrArg (scalar (g (t₀-s^2))) (e.left_inv hy').symm), hb]
  unfold force lagrangian chartPotential
  simp only [div_eq_mul_inv]
  rw [((h₁.mul_const (2:ℝ)⁻¹).fun_add (h₂.const_mul (2*s^2))).fderiv,h₁.fderiv,h₂.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_comm]

private theorem mom_rate (hg : IsFlow g (Ico 0 T))
    (ht : MapsTo (fun u : ℝ => t₀-u^2) J (Ico 0 T))
    (ho : IsOpen O) (hs : s ∈ J) (hu : UniqueDiffWithinAt ℝ J s)
    (hG : SmoothG g t₀ a J O)
    {q V : ℝ → Model M} {D : Model M}
    (hm : MapsTo q J O) (he : q s = extChartAt M.model a a)
    (hq : HasDerivWithinAt q (V s) J s)
    (hV : HasDerivWithinAt V D J s) (i : Fin M.dim) :
    let k := g (t₀-s^2)
    let w := liftVec a (V s)
    HasDerivWithinAt (fun u => momentum (chartMetric g t₀ a) u (q u) (V u) i)
      (4*s * ricci k a w (basis a i) +
       d (fun y => k.g y (Geometry.extend a w y) (coordField a i y)) a w +
       k.g a (basis a i) (liftVec a D)) J s := by
  let k := g (t₀-s^2)
  let w := liftVec a (V s)
  let G := chartMetric g t₀ a
  let H := fun z : ℝ × Model M => momentum G z.1 z.2 (V s) i
  have hH : ContDiffOn ℝ ∞ H (J ×ˢ O) :=
    ContDiffOn.sum fun j _ => (hG i j).mul contDiffOn_const
  -- Flow time has derivative -2s and the flow has derivative -2 Ric.
  have htime : HasDerivWithinAt (fun u => H (u,q s)) (4*s * ricci k a w (basis a i)) J s := by
    have hsq : HasDerivWithinAt (fun u : ℝ => u^2) (2*s) J s := by
      simpa using! ((hasDerivAt_id' s).pow 2).hasDerivWithinAt (s := J)
    have h := (hg.2 _ (ht hs) a w (basis a i)).comp s (hsq.const_sub t₀) ht
    have eq : (fun u => H (u,q s)) = fun u => (g (t₀-u^2)).g a w (basis a i) := by
      funext u
      change momentum (chartMetric g t₀ a) u (q s) (V s) i = _
      rw [he,mom_pair g t₀ a u (mem_extChartAt_source a)]
      simp only [coordField,extend_self,w]
    rw [eq,show 4*s * ricci k a w (basis a i) =
      -2 * ricci k a w (basis a i) * -(2*s) by ring]
    exact h
  have hq' : HasDerivWithinAt q (components a a w) J s := by rwa [comp_lift]
  have hf := along (R := fun y => k.g y (Geometry.extend a w y) (coordField a i y))
    hs hu ho hm he hq' hH htime (by
      filter_upwards [(isOpen_extChartAt_source (I := M.model) a).mem_nhds
        (mem_extChartAt_source a)] with y hy
      exact (mom_pair g t₀ a s hy (V s) i).symm)
  have hA (j) : DifferentiableWithinAt ℝ (fun u => G (u,q u) i j) J s :=
    ((hG i j).differentiableOn (by simp) (s,q s) ⟨hs,hm hs⟩).comp s (g := fun z => G z i j) (f := fun u => (u,q u))
      ((differentiableWithinAt_id (𝕜 := ℝ) (s := J) (x := s)).prodMk hq.differentiableWithinAt) (by intro u hu; exact ⟨hu,hm hu⟩)
  have h := varying (A := fun u => G (u,q u) i) hu hA hV hf
  have eq : (∑ j, G (s,q s) i j * D j) = k.g a (basis a i) (liftVec a D) := by
    change momentum (chartMetric g t₀ a) s (q s) D i = _
    rw [he,mom_pair g t₀ a s (mem_extChartAt_source a)]
    simp only [coordField,extend_self,k.symm,k]
  rw [eq] at h
  exact h

-- After pairing against each basis vector, the spatial derivative of
-- momentum minus the kinetic force is the Christoffel term.
private theorem identify (k : RiemannianMetric M) (a : M) (s : ℝ)
    (w B : Tangent M a)
    (h : ∀ i, d (fun y => k.g y (Geometry.extend a w y) (Geometry.extend a w y)) a (basis a i) / 2 +
        2*s^2 * d (scalar k) a (basis a i) =
        4*s * ricci k a w (basis a i) +
        d (fun y => k.g y (Geometry.extend a w y) (coordField a i y)) a w +
        k.g a (basis a i) B) :
    B = (2*s^2) • gradient k (scalar k) a - (4*s) • sharp k a (ricci k a w) -
      leviCivita k (Geometry.extend a w) a w := by
  apply metric_ext k a
  intro i
  have he : (fun y => k.g y (coordField a i y) (Geometry.extend a w y)) =
      fun y => k.g y (Geometry.extend a w y) (coordField a i y) :=
    funext fun y => k.symm y _ _
  unfold Geometry.gradient
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    sharp_basis,sharp_basis,christoffel k a w w i,he]
  linarith only [h i]

set_option maxHeartbeats 800000 in
theorem chart_equation : ChartEquation := by
  intro M g T t₀ p t x _closed hg hd hR I a l r O J e G U hl hj ho he
  have ht : MapsTo (fun u : ℝ => t₀-u^2) J (Ico 0 T) := by
    intro u hu
    have h := hj hu
    have h' : u^2 ≤ t₀-t := (pow_le_pow_left₀ h.1 h.2 2).trans_eq
      (Real.sq_sqrt (sub_nonneg.mpr hd.2.1.le))
    exact ⟨by linarith [hd.1], by linarith [sq_nonneg u,hd.2.2.1]⟩
  have hG : SmoothG g t₀ a J O := fun i j =>
    pull_smooth (hg.1 _ (isOpen_extChartAt_source (I := M.model) a) _ _
      (extend_smooth a (basis a i)) (extend_smooth a (basis a j))) ht he
      (fun _ hy => e.map_target (he hy))
  have hS := pull_smooth hR ht he (fun _ _ => mem_univ _)
  refine ⟨hG, (contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hS, ?_, ?_, ?_⟩
  · intro z _ i j
    exact (g (t₀-z.1^2)).symm _ _ _
  · intro z hz v hv
    exact positive (g (t₀-z.1^2)) (e.map_target (he hz.2)) hv
  intro c V q _hc ha hm _hs hV hq hp s hs hn hcenter W k
  subst a
  have hu := uniqueDiffOn_Icc hl s hs
  have hui : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (Real.sqrt_pos.mpr (sub_pos.mpr hd.2.1))
  have hw : liftVec (c s) (V s) = W s := by
    rw [← velocity_eq hs hn (hui s (hj hs)) ha (hq s hs),lift_comp]
  let D := derivWithin V J s
  have hD : HasDerivWithinAt V D J s := (hV.differentiableOn (by simp) s hs).hasDerivWithinAt
  have hB : liftVec (c s) D = (2*s^2) • gradient k (scalar k) (c s) -
      (4*s) • sharp k (c s) (ricci k (c s) (W s)) -
      leviCivita k (Geometry.extend (c s) (W s)) (c s) (W s) := by
    rw [← hw]
    apply identify
    intro i
    have h₁ := mom_rate hg ht ho hs hu hG hm rfl (hq s hs) hD i
    have h₂ := hp s hs i
    exact (force_pair ho hs (hm hs) hG hS (V s) i).symm.trans
      ((h₂.derivWithin hu).symm.trans (h₁.derivWithin hu))
  rw [← hB,comp_lift]
  apply (hD.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ (hj hs)
  filter_upwards [hn,eventually_mem_nhdsWithin_iff.mpr hn] with u hu hn'
  exact velocity_eq hu hn' (hui u (hj hu)) ha (hq u hu)

end IndexGeometry.GEO12.ActionVariation

namespace IndexGeometry.GEO12.Support.ActionChartEquation

abbrev chartMetric := @_root_.IndexGeometry.GEO12.ActionVariation.chartMetric
abbrev chartPotential := @_root_.IndexGeometry.GEO12.ActionVariation.chartPotential

end IndexGeometry.GEO12.Support.ActionChartEquation
