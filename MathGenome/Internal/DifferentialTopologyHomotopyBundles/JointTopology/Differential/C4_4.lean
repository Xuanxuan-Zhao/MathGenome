import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGerms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.HadamardLocal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace JointTopology.SurfaceGerm
noncomputable section
open Filter Topology ContDiff Set

private def dy (g : Plane → ℝ) (z : Plane) := fderiv ℝ g z (0,1)

private lemma dy_smooth {g : Plane → ℝ} {z : Plane} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (dy g) z :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

private lemma vertical_path {g : Plane → ℝ} {x y u t : ℝ}
    (h : ContDiffAt ℝ ∞ g (x,y+t*u)) :
    HasDerivAt (fun s => g (x,y+s*u)) (u * dy g (x,y+t*u)) t := by
  have hp : HasDerivAt (fun s => (x,y+s*u)) (0,u) t := by
    simpa using (hasDerivAt_const t x).prodMk (((hasDerivAt_id' t).mul_const u).const_add y)
  have he : (0,u) = u • ((0,1) : Plane) := by simp
  rw [he] at hp
  simpa only [dy, Function.comp_def, map_smul, smul_eq_mul] using
    (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp

private lemma graph_change {g : Plane → ℝ} (h : SmoothNear g 0) (hz : g 0 = 0)
    (hd : dy g 0 ≠ 0) : LocalChange (GraphMap g) 0 0 := by
  let T := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g 0)
  have hk : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ (hv : (x, fderiv ℝ g 0 (x,y)) = ((0,0) : Plane))
    obtain ⟨rfl, hy⟩ := Prod.mk.inj hv
    have he : y * dy g 0 = 0 := by
      simpa [dy] using ((fderiv ℝ g 0).map_smul y ((0,1) : Plane)).symm.trans
        (by simpa using hy : fderiv ℝ g 0 (y • ((0,1) : Plane)) = 0)
    simp [(mul_eq_zero.mp he).resolve_right hd]
  have hr := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  have hs : SmoothNear (GraphMap g) 0 :=
    h.mono fun _ hx => contDiffAt_fst.prodMk hx
  have hc := localChange_of_deriv hs (A := ContinuousLinearEquiv.ofBijective T hk hr)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
  rwa [show GraphMap g 0 = 0 from Prod.ext rfl hz] at hc

private lemma critical {g : Plane → ℝ} (h : SmoothNear g 0) (hd : dy g 0 = 0)
    (hdd : dy (dy g) 0 ≠ 0) :
    ∃ c : ℝ → ℝ, c 0 = 0 ∧ SmoothNear c 0 ∧ ∀ᶠ x in 𝓝 (0 : ℝ), dy g (x,c x) = 0 := by
  obtain ⟨b,hb,hl,hr⟩ := (graph_change (g := dy g) (h.mono fun _ => dy_smooth) hd hdd).2.2
  have hb0 : b 0 = 0 := by
    have e := hl.self_of_nhds
    rwa [show GraphMap (dy g) 0 = 0 from Prod.ext rfl hd] at e
  have ht : Tendsto (fun x : ℝ => (x,(0 : ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun x => (b (x,0)).2, congrArg Prod.snd hb0, ?_, ?_⟩
  · filter_upwards [ht.eventually hb] with x hx
    exact (hx.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd
  · filter_upwards [ht.eventually hr] with x hx
    obtain ⟨he,hg⟩ := Prod.mk.inj hx
    change (b (x,0)).1 = x at he
    rw [show (x,(b (x,0)).2) = b (x,0) from Prod.ext he.symm rfl]
    exact hg

private lemma remainder {g : Plane → ℝ} {x y u : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g (x,y+t*u))
    (hc : dy g (x,y+u) = 0) :
    g (x,y) - g (x,y+u) =
      u^2 * ∫ t in (0 : ℝ)..1, t * dy (dy g) (x,y+t*u) := by
  let p := fun t : ℝ => (x,y+t*u)
  let F := fun t : ℝ => t*u*dy g (p t) - g (p t)
  let D := fun t : ℝ => u^2 * (t * dy (dy g) (p t))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (D t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have h := hs t ht
    have e := (((hasDerivAt_id' t).mul_const u).mul
      (vertical_path (dy_smooth h))).sub (vertical_path h)
    convert e using 1
    dsimp [D,p]
    ring
  have hD : ContinuousOn D (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hp : ContinuousAt p t := by unfold p; fun_prop
    exact (continuousAt_const.mul (continuousAt_id.mul
      ((dy_smooth (dy_smooth (hs t ht))).continuousAt.comp (f := p) hp))).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hD.intervalIntegrable
  simpa [F, D, p, hc, sub_eq_add_neg, add_comm] using e.symm

private lemma factor {g : Plane → ℝ} {c : ℝ → ℝ} (hg : SmoothNear g 0)
    (hdd : dy (dy g) 0 ≠ 0) (hc : SmoothNear c 0) (hc0 : c 0 = 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), dy g (x,c x) = 0) :
    ∃ a : Plane → ℝ, SmoothNear a 0 ∧ a 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : Plane), g z - g (z.1,c z.1) = (c z.1 - z.2)^2 * a z := by
  obtain ⟨U,hU,oU,zU⟩ := mem_nhds_iff.mp hg
  obtain ⟨B,hB,oB,zB⟩ := mem_nhds_iff.mp hc
  let p : Plane × ℝ → Plane := fun w =>
    (w.1.1, w.1.2 + w.2 * (c w.1.1 - w.1.2))
  let W := {w : Plane × ℝ | w.1.1 ∈ B ∧ p w ∈ U}
  have hp (w : Plane × ℝ) (hw : w.1.1 ∈ B) : ContDiffAt ℝ ∞ p w := by
    have h : ContDiffAt ℝ ∞ c w.1.1 := hB hw
    exact contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.add (contDiffAt_snd.mul
      ((h.comp w contDiffAt_fst.fst).sub contDiffAt_fst.snd)))
  have oW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem ((continuous_fst.fst.continuousAt).preimage_mem_nhds (oB.mem_nhds hw.1))
      ((hp w hw.1).continuousAt.preimage_mem_nhds (oU.mem_nhds hw.2))
  have p0 (t : ℝ) : p (0,t) = 0 := by simp [p,hc0]
  have hs : ({0} : Set Plane) ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    obtain rfl : z = 0 := hz
    exact ⟨zB, by rw [p0]; exact zU⟩
  obtain ⟨V,T,oV,_,zV,hT,hW⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc oW hs
  have hv (z) (hz : z ∈ V) (t) (ht : t ∈ Icc (0 : ℝ) 1) : (z,t) ∈ W :=
    hW ⟨hz,hT ht⟩
  let K : Plane × ℝ → ℝ := fun w => w.2 * dy (dy g) (p w)
  have hK : ContDiffOn ℝ ∞ K W := by
    intro w hw
    have h : ContDiffAt ℝ ∞ g (p w) := hU hw.2
    exact (contDiffAt_snd.mul ((dy_smooth (dy_smooth h)).comp w (hp w hw.1))).contDiffWithinAt
  have hi := SmoothManifolds.Hadamard.contDiffOn_integral W oW K hK V oV hv
  have hV := oV.eventually_mem (zV (mem_singleton (0 : Plane)))
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, K (z,t),
    hV.mono (fun _ hz => hi.contDiffAt (oV.mem_nhds hz)), ?_, ?_⟩
  · simp only [K,p0, intervalIntegral.integral_mul_const, integral_id]
    exact mul_ne_zero (by norm_num) hdd
  · have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [hV,ht.eventually he] with z hz hez
    have e := remainder (g := g) (x := z.1) (y := z.2) (u := c z.1 - z.2)
      (fun t h => hU (hv z hz t h).2) (by rw [add_sub_cancel]; exact hez)
    rw [add_sub_cancel] at e
    exact e

private lemma along_axis {g : Plane → ℝ} (hg : SmoothNear g 0) :
    HasDerivAt (fun t => g (0,t)) (dy g 0) (0 : ℝ) :=
  (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' 0))

theorem foldNormalForm : Contracts.foldNormalForm := by
  intro g hg g0 hd hdd
  obtain ⟨c,c0,hc,he⟩ := critical hg hd hdd
  obtain ⟨a,ha,a0,eq⟩ := factor hg hdd hc c0 he
  have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  let j : Plane → Plane := fun z => (z.1,c z.1)
  have hj : SmoothNear j 0 :=
    (ht.eventually hc).mono fun z hz => contDiffAt_fst.prodMk (hz.comp z contDiffAt_fst)
  have tj : Tendsto j (𝓝 0) (𝓝 0) := by
    have h := hj.self_of_nhds.continuousAt.tendsto
    rwa [show j 0 = 0 from Prod.ext rfl c0] at h
  let r : Plane → ℝ := fun z => Real.sqrt (a 0 * a z)
  have pos : 0 < a 0 * a 0 := mul_self_pos.mpr a0
  have hpos : ∀ᶠ z in 𝓝 (0 : Plane), 0 < a 0 * a z :=
    (continuousAt_const.mul ha.self_of_nhds.continuousAt).eventually (lt_mem_nhds pos)
  have hr : SmoothNear r 0 := by
    filter_upwards [ha,hpos] with z hz hp
    exact (contDiffAt_const.mul hz).sqrt hp.ne'
  let A : Plane → ℝ := fun z => (c z.1 - z.2) * r z
  let B : Plane → ℝ := fun z => a 0 * (z.2 - g (j z))
  have sA : SmoothNear A 0 := by
    filter_upwards [hj,hr] with z hz hw
    exact (hz.snd.sub contDiffAt_snd).mul hw
  have sB : SmoothNear B 0 := by
    filter_upwards [hj,tj.eventually hg] with z hz hw
    exact contDiffAt_const.mul (contDiffAt_snd.sub (hw.comp z hz))
  have dA : dy A 0 ≠ 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_sub (c 0)).mul (along_axis hr)
    have e := (along_axis sA).unique h
    rw [e]
    simpa [c0] using (show r (0,0) ≠ 0 from (Real.sqrt_pos_of_pos pos).ne')
  have dB : dy B 0 ≠ 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).sub_const (g (0,c 0))).const_mul (a 0)
    have e := (along_axis sB).unique h
    simpa [e] using a0
  have b := graph_change sB (by simp [B,j,c0,show g (0,0) = 0 from g0]) dB
  refine ⟨GraphMap A, GraphMap B, graph_change sA (by simp [A,c0]) dA, ?_, ?_⟩
  · rw [show GraphMap g 0 = 0 from Prod.ext rfl g0]
    simp only [Prod.snd_zero, zero_pow (by decide : 2 ≠ 0)]
    exact b
  · filter_upwards [eq,hpos] with z hz hp
    refine Prod.ext rfl ?_
    change a 0 * (g z - g (z.1,c z.1)) = ((c z.1 - z.2) * Real.sqrt (a 0 * a z))^2
    rw [hz, mul_pow, Real.sq_sqrt hp.le]
    ring

end
end JointTopology.SurfaceGerm
