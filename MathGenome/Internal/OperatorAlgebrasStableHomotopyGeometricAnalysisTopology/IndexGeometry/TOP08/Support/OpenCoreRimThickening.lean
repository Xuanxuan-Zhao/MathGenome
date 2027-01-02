import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreRimThickening
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open scoped ContDiff Topology
open Filter Set
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec OpenCoreSpec
set_option maxHeartbeats 1500000

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y]

private def gap (p : Coord k) : ℝ := min (1 - ‖p.1‖ ^ 2) ‖p.2‖

private theorem core_of_gap {p : Coord k} (hp : p ∈ rimDomain k) (h : gap p ≤ 0) :
    p ∈ rimCore k := by
  refine ⟨hp, ?_⟩
  rcases min_le_iff.mp h with h | h
  · right
    nlinarith [hp.1, norm_nonneg p.1]
  · exact Or.inl (norm_le_zero_iff.mp h)

private theorem pair_control (f : Coord k → Y) (G : Set (Coord k))
    (hc : ∀ p ∈ rimCore k, ContinuousWithinAt f (rimDomain k) p)
    (hi : InjOn f (rimCore k))
    (hl : ∀ p ∈ rimCore k, ∃ U ∈ 𝓝[rimDomain k] p, InjOn f U)
    (hg : ∀ p ∈ rimCore k, G ∈ 𝓝[rimDomain k] p) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ rimDomain k, ∀ q ∈ rimDomain k,
      gap p < d → gap q < d → p ∈ G ∧ (f p = f q → p = q) := by
  let W := rimDomain k
  let S := W ×ˢ W
  let T : Set (Coord k × Coord k) := {z | z.1 ∈ G ∧ (f z.1 = f z.2 → z.1 = z.2)}
  let V := interior {z | z ∈ S → z ∈ T}
  have cover (p q : Coord k) (hp : p ∈ rimCore k) (hq : q ∈ rimCore k) :
      (p,q) ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ z in 𝓝 (p,q), z ∈ S → z ∈ T
    rw [← mem_nhdsWithin_iff_eventually]
    unfold S
    rw [nhdsWithin_prod_eq]
    by_cases e : p = q
    · subst q
      obtain ⟨U,hU,hf⟩ := hl p hp
      exact mem_of_superset (prod_mem_prod (inter_mem (hg p hp) hU) hU)
        fun z hz => ⟨hz.1.1, hf hz.1.2 hz.2⟩
    · obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := t2_separation (fun h => e (hi hp hq h))
      have pa := (hc p hp).preimage_mem_nhdsWithin (hA.mem_nhds ha)
      have qb := (hc q hq).preimage_mem_nhdsWithin (hB.mem_nhds hb)
      refine mem_of_superset (prod_mem_prod (inter_mem (hg p hp) pa) qb) ?_
      intro z hz
      refine ⟨hz.1.1, fun he => False.elim (Set.disjoint_left.mp hd hz.1.2 ?_)⟩
      rw [he]
      exact hz.2
  have cw : IsCompact W := by
    have eq : W = Metric.closedBall (0 : E k) 1 ×ˢ Metric.closedBall (0 : E (k+1)) (5/4) := by
      ext p
      simp [W, rimDomain, Metric.mem_closedBall]
    rw [eq]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have cs : IsCompact (S \ V) := (cw.prod cw).diff isOpen_interior
  let g : Coord k × Coord k → ℝ := fun z => max (gap z.1) (gap z.2)
  have cg : Continuous g := by unfold g gap; fun_prop
  have bound : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S \ V, d ≤ g z := by
    by_cases ne : (S \ V).Nonempty
    · obtain ⟨z,hz,hm⟩ := cs.exists_isMinOn ne cg.continuousOn
      refine ⟨g z, lt_of_not_ge fun h => hz.2 ?_, fun _ hu => hm hu⟩
      exact cover _ _ (core_of_gap hz.1.1 (max_le_iff.mp h).1)
        (core_of_gap hz.1.2 (max_le_iff.mp h).2)
    · exact ⟨1, one_pos, fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨d,hd,hb⟩ := bound
  refine ⟨d,hd,?_⟩
  intro p hp q hq h1 h2
  have hz : (p,q) ∈ S := ⟨hp,hq⟩
  have hv : (p,q) ∈ V := by
    by_contra hn
    exact (max_lt h1 h2).not_ge (hb (p,q) ⟨hz,hn⟩)
  exact (show (p,q) ∈ {z | z ∈ S → z ∈ T} from interior_subset hv) hz

private theorem smooth_scale {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (rimScale (k := k) h) :=
  contDiff_fst.prodMk ((hs.comp (contDiff_fst.norm_sq (𝕜 := ℝ))).smul contDiff_snd)

private theorem scale_injections {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (hp : ∀ t, 0 < h t) :
    Function.Injective (rimScale (k := k) h) ∧
    ∀ p : Coord k, Function.Injective (fderiv ℝ (rimScale h) p) := by
  let H := rimScale (k := k) h
  let L := rimScale (k := k) (fun t => (h t)⁻¹)
  have inv : Function.LeftInverse L H := by
    intro p
    change (p.1, (h (‖p.1‖ ^ 2))⁻¹ • h (‖p.1‖ ^ 2) • p.2) = p
    rw [inv_smul_smul₀ (hp _).ne']
  refine ⟨inv.injective, ?_⟩
  intro p
  have dl : ContDiff ℝ ∞ L := smooth_scale (hs.inv fun t => (hp t).ne')
  have dh : ContDiff ℝ ∞ H := smooth_scale hs
  have e := fderiv_comp p (dl.differentiable (by simp) (H p))
    (dh.differentiable (by simp) p)
  rw [show L ∘ H = id from funext inv, fderiv_id] at e
  have left : Function.LeftInverse (fderiv ℝ L (H p)) (fderiv ℝ H p) := by
    intro v
    exact DFunLike.congr_fun e.symm v
  exact left.injective

private theorem scale_cutoff {l c b : ℝ} (hl : 0 < l) (hu : l ≤ 1) (hcb : c < b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < h t ∧ h t ≤ 1) ∧
      (∀ t, t ≤ c → h t = l) ∧ (∀ t, b ≤ t → h t = 1) := by
  let u := fun t : ℝ => Real.smoothTransition ((t - c) / (b - c))
  have su : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨fun t => l + (1-l) * u t, contDiff_const.add (contDiff_const.mul su), ?_, ?_, ?_⟩
  · intro t
    have hn : 0 ≤ u t := Real.smoothTransition.nonneg _
    have ht : u t ≤ 1 := Real.smoothTransition.le_one _
    constructor
    · exact add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hu) hn)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]
  · intro t ht
    have e : u t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hcb.le))
    simp [e]
  · intro t ht
    have e : u t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hcb)).mpr (by linarith))
    simp [e]

theorem rim_thickening : rimThickeningStatement := by
  intro k _ Y _ _ f G hc hi hl hg a ε _ ha he
  obtain ⟨d,hd,ctrl⟩ := pair_control f G hc hi hl hg
  let l := min (min ε 1) (d/2)
  have lp : 0 < l := lt_min (lt_min he one_pos) (by linarith)
  have lu : l ≤ min ε 1 := min_le_left _ _
  have ld : l ≤ d/2 := min_le_right _ _
  let c := max a (1-d)
  have cu : c < 1 := max_lt ha (by linarith)
  obtain ⟨b,cb,bu⟩ := exists_between cu
  obtain ⟨h,hs,hp,hcst,hend⟩ := scale_cutoff lp (lu.trans (min_le_right _ _)) cb
  have ac : a ≤ c := le_max_left _ _
  have small (p : Coord k) (hw : p ∈ rimDomain k) :
      rimScale h p ∈ rimDomain k ∧ gap (rimScale h p) < d := by
    let t := ‖p.1‖ ^ 2
    have eq : ‖(rimScale h p).2‖ = h t * ‖p.2‖ := by
      change ‖h t • p.2‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp t).1]
    refine ⟨⟨hw.1, ?_⟩, ?_⟩
    · rw [eq]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp t).2).trans hw.2
    · unfold gap
      rw [eq]
      by_cases ht : t ≤ c
      · apply lt_of_le_of_lt (min_le_right _ _)
        rw [hcst t ht]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw.2 lp.le) (by linarith)
      · apply lt_of_le_of_lt (min_le_left _ _)
        change 1 - t < d
        have : 1 - d ≤ c := le_max_right _ _
        linarith
  obtain ⟨inj,der⟩ := scale_injections (k := k) hs (fun t => (hp t).1)
  refine ⟨l,b,h,lp,lu,ac.trans_lt cb,bu,hs,hp,
    fun t ht => hcst t (ht.trans ac),hend,?_,?_,smooth_scale hs,der⟩
  · intro p hw
    obtain ⟨hw',hd'⟩ := small p hw
    exact ⟨hw',(ctrl _ hw' _ hw' hd' hd').1⟩
  · intro p hw q hq e
    obtain ⟨wp,dp⟩ := small p hw
    obtain ⟨wq,dq⟩ := small q hq
    exact inj ((ctrl _ wp _ wq dp dq).2 e)

end IndexGeometry.TOP08.OpenCore
