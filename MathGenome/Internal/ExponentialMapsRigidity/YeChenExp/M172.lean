import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M172
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchPair
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MMatchPair
open Filter Function Set Metric
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.MImages (sourceImage)
open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem sourceImage_shift (c : ℂ) (r : ℕ → ℝ) (H : MImages.SourceDiskData)
    (n i j : ℕ) (hr : r n ≠ 0) (hij : i ≤ j) (hjq : j ≤ H.q n) (z : ℂ) :
    Scales.rescaledIterate c r (fun _ => j - i) n (sourceImage c r H n j z) =
      sourceImage c r H n i z := by
  simp only [Scales.rescaledIterate, MImages.sourceImage,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr), ← Function.iterate_add_apply]
  rw [show j - i + (H.q n - j) = H.q n - i by omega]

private theorem sourceImage_holomorphic (c : ℂ) (r : ℕ → ℝ) (H : MImages.SourceDiskData)
    (n i : ℕ) (hchart : D12Complex.HolomorphicOn Base.unitDisk (H.chart n (H.q n))) :
    D12Complex.HolomorphicOn Base.unitDisk (sourceImage c r H n i) := by
  have hf : Differentiable ℂ (Exp.f c) := Complex.differentiable_exp.const_mul c
  exact ⟨hchart.1, fun z hz => (((hf.iterate _ _).comp z (hchart.2 z hz)).div_const _)⟩

private theorem fixedDomain_holomorphic_limit {l : Filter ℕ} {A : Set ℂ}
    {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hF : D12Complex.HolomorphicOn A F)
    (hf : ∀ᶠ n in l, D12Complex.HolomorphicOn A (f n))
    (h : TendstoLocallyUniformlyOn f F l A) :
    Limits.HolomorphicConvergesOn l (fun _ => A) A f F := by
  refine ⟨hF, hf, ?_⟩
  intro K hK hKA
  exact ⟨Eventually.of_forall fun _ => hKA,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hF.1).1 h K hKA hK⟩

theorem matching_at_prescribed_endpoint_conditional :
    MMatchPair.source_matching_pair_type →
      Specs.YeChenExp.M172.matching_at_prescribed_endpoint_type := by
  intro matching c μ Γ U r m H w h
  let l := Limits.freeFilter U
  let : l.NeBot := inferInstanceAs (NeBot U.1.toFilter)
  obtain ⟨G₀, a, b, ρ, u, h₀, h₀w, hab, hρ, hρ1, _, hG, hinj, hGw, ha, hb⟩ :=
    matching c μ Γ U r m H w h
  let A := ball (0 : ℂ) ρ
  let G := fun z : ℂ => G₀ (u * z)
  let g (i : ℕ → ℕ) n := sourceImage c r H n (i n)
  let D n := b n - a n
  have hA : A ⊆ Base.unitDisk := ball_subset_ball hρ1.le
  have hzero : (0 : ℂ) ∈ A := mem_ball_self hρ
  have hscale : Scales.IsScale U r := h.1.2.2.1
  have hcharts : ∀ᶠ n in l, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n)) :=
    h.1.2.2.2.1.mono fun n hn => hn.2.2 _ le_rfl
  have hhol (i : ℕ → ℕ) : ∀ᶠ n in l, D12Complex.HolomorphicOn Base.unitDisk (g i n) :=
    hcharts.mono fun n hn => sourceImage_holomorphic c r H n (i n) hn.1.1
  have hconv (i : ℕ → ℕ) (hi : TendstoLocallyUniformlyOn (g i) G l A) :
      Limits.HolomorphicConvergesOn l (fun _ => A) A (g i) G :=
    fixedDomain_holomorphic_limit hG
      ((hhol i).mono fun _ hi => ⟨isOpen_ball, fun z hz => hi.2 z (hA hz)⟩) hi
  have hderiv : deriv G 0 ≠ 0 := deriv_ne_zero_of_univalent ⟨hG, hinj⟩ hzero
  obtain ⟨t, s, ht, hs, htA, _, B, _, _, _, _, hB, _, _⟩ :=
    regularInverseGermConvergence l (fun _ => A) A (g b) G 0 A
      (hconv b hb) hzero hderiv isOpen_ball hzero
  rw [show G 0 = w from hGw] at hB
  have hK : closedBall (0 : ℂ) t ⊆ A := htA.trans inter_subset_left
  have hUa := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp ha
    _ hK (isCompact_closedBall _ _)
  have hUb := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hb
    _ hK (isCompact_closedBall _ _)
  refine ⟨D, s, hs, hab.mono (fun n hn => ?_), ?_, ?_⟩
  · change 1 ≤ b n - a n ∧ b n - a n ≤ H.q n
    omega
  · -- The inverse of the earlier-lag map lifts the center value of the later-lag map.
    have hb0 : Tendsto (fun n => g b n 0) l (𝓝 (G 0)) := hb.tendsto_at hzero
    obtain ⟨_, _, I, Iₙ, hI0, _, _, hI, hIlim⟩ :=
      markedInverseGermConvergence l (fun _ => A) A (g a) G 0 (fun _ => 0)
        (fun n => g b n 0) (hconv a ha) hzero hderiv tendsto_const_nhds hb0
    have hx : Tendsto (fun n => Iₙ n (g b n 0)) l (𝓝 0) := by
      simpa only [iteratedDeriv_zero, hI0] using hIlim 0
    have hclosed : closedBall (0 : ℂ) (1 / 2) ⊆ Base.unitDisk :=
      closedBall_subset_ball (by norm_num)
    have hxK : Tendsto (fun n => Iₙ n (g b n 0)) l (𝓝[closedBall (0 : ℂ) (1 / 2)] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx, hx.eventually (closedBall_mem_nhds _ (by norm_num))⟩
    have hG₀cont : ContinuousOn G₀ Base.unitDisk :=
      h₀.continuousOn ((hhol (fun _ => 0)).mono fun _ hn z hz =>
        (hn.2 z hz).continuousAt.continuousWithinAt).frequently
    have hmark := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h₀
      _ hclosed (isCompact_closedBall _ _)).tendsto_comp
        (hG₀cont.mono hclosed 0 (mem_closedBall_self (by norm_num))) hxK
    rw [h₀w] at hmark
    refine hmark.congr' ?_
    filter_upwards [hI, hab, hcharts] with n hn horder hchart
    change g (fun _ => 0) n (Iₙ n (g b n 0)) =
      CPuzzleDef.lagPoint c (H.x n) (H.q n) (D n) / (r n : ℂ)
    have hr := (hscale.1 n).ne'
    calc
      _ = Scales.rescaledIterate c r (fun _ => a n - 0) n (g b n 0) := by
        exact (sourceImage_shift c r H n 0 (a n) hr (Nat.zero_le _)
          (horder.1.le.trans horder.2.le) _).symm.trans
            (congrArg (Scales.rescaledIterate c r (fun _ => a n - 0) n) (hn.1 hn.2.1))
      _ = sourceImage c r H n (D n) 0 := by
        have hdiff : b n - D n = a n := Nat.sub_sub_self horder.1.le
        simpa only [Nat.sub_zero, hdiff] using
          sourceImage_shift c r H n (D n) (b n) hr (Nat.sub_le _ _) horder.2.le 0
      _ = _ := by
        have hcenter : H.chart n (H.q n) 0 = H.x n := by
          simpa [CPuzzleDef.lagPoint] using hchart.2
        simp only [MImages.sourceImage, CPuzzleDef.lagPoint, hcenter]
  · -- On the fixed target disk, both maps are close at the same lifted point.
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hB, hab, Metric.tendstoUniformlyOn_iff.mp hUa (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp hUb (ε / 2) (half_pos hε)] with n hBn horder han hbn
    intro z hz
    have hmem := ball_subset_closedBall (hBn.2.2.1 hz)
    have hright : g b n (B n z) = z := hBn.2.2.2 hz
    have hshift : Scales.rescaledIterate c r D n z = g a n (B n z) := by
      exact (congrArg (Scales.rescaledIterate c r D n) hright.symm).trans
        (sourceImage_shift c r H n (a n) (b n) (hscale.1 n).ne' horder.1.le horder.2.le _)
    change dist z (Scales.rescaledIterate c r D n z) < ε
    calc
      _ = dist (g b n (B n z)) (g a n (B n z)) := congrArg₂ dist hright.symm hshift
      _ ≤ dist (G (B n z)) (g b n (B n z)) + dist (G (B n z)) (g a n (B n z)) :=
        dist_triangle_left _ _ _
      _ < ε := by linarith [han _ hmem, hbn _ hmem]

end YeChenExp

theorem _root_.«YeChenExp».«matching_at_prescribed_endpoint» : _root_.«Specs».«YeChenExp».«M172».«matching_at_prescribed_endpoint_type» :=
  @_root_.«YeChenExp».«matching_at_prescribed_endpoint_conditional» (@_root_.«YeChenExp».«source_matching_pair»)
