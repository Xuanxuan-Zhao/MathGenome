import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.HighFixed
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FatouComponents
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Inv

open D12Complex Function Set Filter Metric
open D12Complex.SphericalLimits
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open scoped Topology

namespace YeChenExp

open private normal_seq_iff normal_iterates normal_tail_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws

private theorem component_domain {c z : ℂ} (hz : z ∈ Fatou c) :
    IsDomain (fatouComponent c z) :=
  ⟨⟨z, mem_connectedComponentIn hz⟩, (fatou_isOpen c).connectedComponentIn,
    isPreconnected_connectedComponentIn⟩

private theorem sphericalLineElement_inv {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hne : g z ≠ 0) :
    sphericalLineElement ((g z)⁻¹) (deriv (fun w => (g w)⁻¹) z) =
      sphericalLineElement (g z) (deriv g z) := by
  change sphericalLineElement (g z)⁻¹ (deriv g⁻¹ z) = _
  rw [(hg.hasDerivAt.inv hne).deriv]
  change ‖-(deriv g z) / g z ^ 2‖ / (1 + ‖(g z)⁻¹‖ ^ 2) =
    ‖deriv g z‖ / (1 + ‖g z‖ ^ 2)
  rw [norm_div, norm_neg, norm_pow, norm_inv]
  have hn : ‖g z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hp : 0 < 1 + ‖g z‖ ^ 2 := by positivity
  field_simp
  ring

private theorem sphericalLineElement_le_norm (w v : ℂ) :
    sphericalLineElement w v ≤ ‖v‖ :=
  div_le_self (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

/-- A boundary bound for an entire map gives a derivative bound on a compact
subset of the bounded interior, with a common Cauchy radius. -/
private theorem deriv_bound_of_frontier {A : Set ℂ} (hA : Bornology.IsBounded A)
    {K : Set ℂ} {r M : ℝ} (hr : 0 < r) (hKr : thickening (2 * r) K ⊆ A)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hM : ∀ w ∈ frontier A, ‖g w‖ ≤ M) (z : ℂ) (hz : z ∈ K) :
    ‖deriv g z‖ ≤ M / r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hg.diffContOnCl
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hA hg.diffContOnCl hM
  apply subset_closure
  apply hKr
  exact mem_thickening_iff.mpr ⟨z, hz, by rw [mem_sphere.mp hw]; linarith⟩

private theorem polygon_inside_fatou {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ Fatou c)
    (γ : RegularJordanLoop) (hγ : γ.trace ⊆ fatouComponent c z)
    {A B : Set ℂ} (hside : IsJordanSides γ A B) : A ⊆ Fatou c := by
  classical
  let U := fatouComponent c z
  have hU : IsDomain U := component_domain hz
  have hA : IsDomain A :=
    ⟨hside.connected_inside.1, hside.open_inside, hside.connected_inside.2⟩
  have hfront : frontier A ⊆ U := hside.frontier_inside ▸ hγ
  have hcompact : IsCompact (frontier A) := by
    rw [hside.frontier_inside]
    exact isCompact_range γ.curve.continuous
  have hd (n : ℕ) : Differentiable ℂ ((f c)^[n]) :=
    fun w => (hasDerivAt_iterate c n w).differentiableAt
  let p : ℕ → ℂ → ℂ := fun n => (f c)^[n + 1]
  have hp (n : ℕ) : Differentiable ℂ (p n) := hd (n + 1)
  have hpn (n : ℕ) (w : ℂ) : p n w ≠ 0 := iterate_ne_zero hc (Nat.succ_pos n) w
  have hn : NormalOn U (range fun n : ℕ => (f c)^[n]) :=
    normal_iterates.mpr (normal_on_fatouComponent c z hz)
  have hnA : NormalOn A (range p) := by
    apply (normal_seq_iff hA (fun n => ⟨hA.2.1, fun w _ => hp n w⟩)).mpr
    intro K hK hKA
    -- If Marty’s criterion fails, select iterates with unbounded spherical derivatives.
    by_contra! h
    choose a x hx hlarge using fun j : ℕ => h (j : ℝ)
    obtain ⟨δ, hδ, hKδ⟩ := hK.exists_thickening_subset_open hA.2.1 hKA
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    have hKr : thickening (2 * r) K ⊆ A := by
      convert hKδ using 2
      dsimp [r]
      ring
    obtain ⟨φ, F, hφ, hconv, hlim⟩ := normal_subsequence U
      (range fun n : ℕ => (f c)^[n]) hU
      (by rintro _ ⟨n, rfl⟩; exact ⟨hU.2.1, fun w _ => hd n w⟩) hn
      (p ∘ a) (fun j => ⟨a j + 1, rfl⟩)
    let g : ℕ → ℂ → ℂ := fun j => p (a (φ j))
    have eventualBound : ∃ C : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
        sphericalLineElement (g j w) (deriv (g j) w) ≤ C := by
      -- Apply the maximum modulus principle to the iterates or their reciprocals.
      rcases hlim with ⟨_, hF, hfinite⟩ | hinfty
      · obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn
          ((fun w hw => (hF.2 w (hfront hw)).continuousAt.continuousWithinAt) :
            ContinuousOn (scalarFinitePart F) (frontier A))
        have hclose := Metric.tendstoUniformlyOn_iff.mp
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mp hfinite
            (frontier A) hfront hcompact) 1 one_pos
        refine ⟨(M + 1) / r, ?_⟩
        filter_upwards [hclose] with j hj w hw
        apply (sphericalLineElement_le_norm _ _).trans
        apply deriv_bound_of_frontier hside.bounded_inside hr hKr (hp (a (φ j))) _ w hw
        intro v hv
        have hdist : dist (scalarFinitePart F v) (g j v) < 1 := hj v hv
        exact ((norm_le_insert' (g j v) (scalarFinitePart F v)).trans
          (add_le_add (hM v hv) (by rw [← dist_eq_norm, dist_comm]; exact hdist.le)))
      · have hclose := hconv (frontier A) hcompact hfront (1 / 2) (by norm_num)
        refine ⟨1 / r, ?_⟩
        filter_upwards [hclose] with j hj w hw
        rw [← sphericalLineElement_inv (hp (a (φ j)) w) (hpn (a (φ j)) w)]
        apply (sphericalLineElement_le_norm _ _).trans
        apply deriv_bound_of_frontier hside.bounded_inside hr hKr
          (fun v => (hp (a (φ j)) v).inv (hpn (a (φ j)) v)) _ w hw
        intro v hv
        have hdist := hj v hv
        rw [hinfty (hfront hv)] at hdist
        change Chordal.chordal sphereInfty (sphereFinite (g j v)) < 1 / 2 at hdist
        rw [(Chordal.chordal_infty.2 (g j v)).2, div_lt_div_iff₀
          (by positivity) (by norm_num)] at hdist
        have hs : Real.sqrt (1 + ‖g j v‖ ^ 2) ^ 2 = 1 + ‖g j v‖ ^ 2 :=
          Real.sq_sqrt (by positivity)
        change ‖(g j v)⁻¹‖ ≤ 1
        rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr (hpn (a (φ j)) v))]
        have hsq : (2 : ℝ) ^ 2 < Real.sqrt (1 + ‖g j v‖ ^ 2) ^ 2 :=
          pow_lt_pow_left₀ (by simpa using hdist) (by norm_num) (by decide)
        by_contra! hsmall
        have : ‖g j v‖ ^ 2 < (1 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hsmall (norm_nonneg _) (by decide)
        linarith
    obtain ⟨C, hC⟩ := eventualBound
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    obtain ⟨m, hm⟩ := exists_nat_gt C
    let j := max m N
    have hCj := hN j (le_max_right _ _) (x (φ j)) (hx (φ j))
    have hjm : (m : ℝ) ≤ (φ j : ℝ) := by
      exact_mod_cast (le_max_left m N).trans (hφ.id_le j)
    exact (not_lt_of_ge hCj) ((hm.trans_le hjm).trans (hlarge (φ j)))
  have hnAall := (normal_tail_iff hA).mp hnA
  intro w hw
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hA.2.1 w hw
  refine ⟨w, r, mem_ball_self hr, normal_iterates.mp ?_⟩
  exact (normal_seq_iff ⟨⟨w, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩
    (fun n => ⟨isOpen_ball, fun v _ => hd n v⟩)).mpr
    (fun K hK hKB => (normal_seq_iff hA (fun n => ⟨hA.2.1, fun v _ => hd n v⟩)).mp
      hnAall K hK (hKB.trans hsub))

theorem fatouComponent_proper_simplyConnected :
    Specs.YeChenExp.FatouComponents.fatouComponent_proper_simplyConnected_type := by
  intro c hc z hz
  have hU := component_domain hz
  refine ⟨hU, ?_, ?_⟩
  · obtain ⟨K, _, hK⟩ := high_fixed_points hc
    obtain ⟨p, _, _, _, _, _, hp⟩ := (hK K le_rfl).2.2.2.2
    have hJ : p ∉ Fatou c := repelling_mem_julia c hc 1 p hp
    intro h
    have hm : p ∈ Specs.YeChenExp.Julia.fatouComponent c z := by rw [h]; trivial
    exact hJ (connectedComponentIn_subset _ z hm)
  · apply (simplyConnected_iff_fillsPolygons _ hU).mpr
    intro γ _ hγ A B hside
    have hA := polygon_inside_fatou hc hz γ hγ hside
    have hcl : closure A ⊆ Fatou c := by
      rw [closure_eq_self_union_frontier, hside.frontier_inside]
      exact union_subset hA (hγ.trans (connectedComponentIn_subset _ _))
    have hinter : (closure A ∩ fatouComponent c z).Nonempty := by
      obtain ⟨v⟩ := (inferInstance : Nonempty Specs.YeChenExp.JordanSides.ParameterCircle)
      have hv : γ.curve v ∈ γ.trace := mem_range_self v
      exact ⟨γ.curve v, frontier_subset_closure (hside.frontier_inside ▸ hv), hγ hv⟩
    have hpre := IsPreconnected.union' hinter hside.connected_inside.2.closure hU.2.2
    have hsub := hpre.subset_connectedComponentIn
      (mem_union_right _ (mem_connectedComponentIn hz))
      (union_subset hcl (connectedComponentIn_subset _ _))
    exact subset_closure.trans (subset_union_left.trans hsub)

theorem fatouComponent_biholomorphism :
    Specs.YeChenExp.FatouComponents.fatouComponent_biholomorphism_type := by
  intro c hc z hz hzero
  let U := fatouComponent c z
  let V := fatouComponent c (f c z)
  have hinv (w : ℂ) : f c w ∈ Fatou c ↔ w ∈ Fatou c :=
    Set.ext_iff.mp (preimage_fatou c hc) w
  have hfz := (hinv z).mpr hz
  have hU := component_domain hz
  obtain ⟨hV, _, hVsc⟩ := fatouComponent_proper_simplyConnected c hc (f c z) hfz
  have hfu : HolomorphicOn U (f c) :=
    ⟨hU.2.1, fun w _ => (hasDerivAt_f c w).differentiableAt⟩
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hzV : f c z ∈ V := mem_connectedComponentIn hfz
  have hfmap : MapsTo (f c) U V := by
    apply mapsTo_iff_image_subset.mpr
    apply hU.2.2.image _ (fun w hw => (hfu.2 w hw).continuousAt.continuousWithinAt)
      |>.subset_connectedComponentIn (mem_image_of_mem _ hzU)
    rintro _ ⟨w, hw, rfl⟩
    exact (hinv w).mpr (connectedComponentIn_subset _ _ hw)
  obtain ⟨L, hL, hexp⟩ := exists_holomorphicLog V hV hVsc (fun w => w / c)
    ⟨hV.2.1, fun _ _ => differentiableAt_id.div_const c⟩
    (fun w hw => div_ne_zero (fun heq => hzero (heq ▸ hw)) hc)
  have hright (w : ℂ) (hw : w ∈ V) : f c (L w) = w := by
    change c * Complex.exp (L w) = w
    rw [hexp w hw, mul_comm, div_mul_cancel₀ _ hc]
  obtain ⟨k, hk⟩ := (f_eq_iff hc z (L (f c z))).mp (hright _ hzV).symm
  let g : ℂ → ℂ := fun w => L w + (k : ℂ) * (2 * Real.pi * Complex.I)
  have hgz : g (f c z) = z := hk.symm
  have hg : HolomorphicOn V g :=
    ⟨hV.2.1, fun w hw => (hL.2 w hw).add_const _⟩
  have hfg : RightInvOn g (f c) V := by
    intro w hw
    exact ((f_eq_iff hc (g w) (L w)).mpr ⟨k, rfl⟩).trans (hright w hw)
  have hgmap : MapsTo g V U := by
    apply mapsTo_iff_image_subset.mpr
    apply hV.2.2.image _ (fun w hw => (hg.2 w hw).continuousAt.continuousWithinAt)
      |>.subset_connectedComponentIn (show z ∈ g '' V from ⟨f c z, hzV, hgz⟩)
    rintro _ ⟨w, hw, rfl⟩
    apply (hinv (g w)).mp
    rw [hfg hw]
    exact connectedComponentIn_subset _ _ hw
  -- The inverse branch agrees with the identity after composition on the source
  -- component because that composition has derivative one and fixes the mark.
  have hcomp : EqOn (f c ∘ (g ∘ f c)) (f c) U :=
    fun w hw => hfg (hfmap hw)
  have hdiff (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ (g ∘ f c) w :=
    (hg.2 _ (hfmap hw)).comp w (hfu.2 w hw)
  have hderiv : EqOn (deriv (g ∘ f c)) (deriv (id : ℂ → ℂ)) U := by
    intro w hw
    have hh := ((hasDerivAt_f c ((g ∘ f c) w)).comp w (hdiff w hw).hasDerivAt).deriv
    rw [(hcomp.eventuallyEq_of_mem (hU.2.1.mem_nhds hw)).deriv_eq,
      (hasDerivAt_f c w).deriv, show f c ((g ∘ f c) w) = f c w from hcomp hw] at hh
    rw [(hasDerivAt_id w).deriv]
    exact mul_left_cancel₀ (f_ne_zero hc w) (hh.symm.trans (mul_one _).symm)
  have hleft : LeftInvOn g (f c) U :=
    hU.2.1.eqOn_of_deriv_eq hU.2.2 (fun w hw => (hdiff w hw).differentiableWithinAt)
      differentiable_id.differentiableOn hderiv hzU hgz
  exact ⟨g, hfu, hg, hfmap, hgmap, hleft, hfg⟩

end YeChenExp
