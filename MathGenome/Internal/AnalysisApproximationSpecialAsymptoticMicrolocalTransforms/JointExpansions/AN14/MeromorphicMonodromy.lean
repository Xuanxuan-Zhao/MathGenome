import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MeromorphicMonodromy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PolygonHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SubgroupCoverConstruction
import Mathlib.Topology.Connected.LocallyPathConnected
open Set Filter Topology Metric P202Specs.Topology
open scoped unitInterval
namespace JointExpansions.AN14

theorem planeUniversalCover : Expected.planeUniversalCover := by
  intro D hD hc a
  let := hD.locallyPathConnectedSpace
  let := isPathConnected_iff_pathConnectedSpace.mp (hD.isConnected_iff_isPathConnected.mp hc)
  have hs : SemilocallySimplyConnected D := by
    intro x
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hD x x.property
    have hx := mem_ball_self hr (x := (x : ℂ))
    refine ⟨Subtype.val ⁻¹' ball (x : ℂ) r, isOpen_ball.preimage continuous_subtype_val,
      hx, fun q hq => ?_⟩
    let H : I × I → D := fun t =>
      ⟨(q t.2 : ℂ) + (t.1 : ℝ) • ((x : ℂ) - q t.2),
       hsub ((convex_ball _ _).add_smul_sub_mem (hq t.2) hx t.1.property)⟩
    have hom : q.Homotopic (Path.refl x) := by
      refine ⟨⟨⟨⟨H, ?_⟩, ?_, ?_⟩, ?_⟩⟩
      · unfold H
        fun_prop
      · intro t
        apply Subtype.ext
        simp [H]
      · intro t
        apply Subtype.ext
        simp [H]
      · intro t s h
        rcases h with rfl | h
        · apply Subtype.ext
          simp [H]
        · obtain rfl : s = 1 := h
          apply Subtype.ext
          simp [H]
    exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr hom)
  exact ⟨(P202.Topology.coveringBridge _ _ _).mp
    (P202.Topology.SubgroupCoverConstruction.covering D hs a ⊥),
    P202.Topology.SubgroupCoverConstruction.simplyConnected D hs a⟩

namespace Mono
variable {E : Type} [TopologicalSpace E] {a x y : E} {z : E → ℂ} {D : Set ℂ}
private abbrev J := Icc (0 : ℝ) 1
private lemma j0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
private lemma j1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
private noncomputable def clip := projIcc (0 : ℝ) 1 zero_le_one
@[simp] private lemma c0 : clip 0 = 0 := projIcc_of_mem _ j0
@[simp] private lemma c1 : clip 1 = 1 := projIcc_of_mem _ j1
private lemma cc : Continuous clip := continuous_projIcc

private noncomputable def proj (z : E → ℂ) (q : Path a x) (t : ℝ) := z (q (clip t))

private lemma plane (hz : Continuous z) (hd : ∀ b, z b ∈ D) (q : Path a x) :
    PlanePath D (z a) (z x) (proj z q) :=
  ⟨(hz.comp (q.continuous.comp cc)).continuousOn, fun _ _ => hd _, by simp [proj], by simp [proj]⟩

private lemma fixed [SimplyConnectedSpace E] (hz : Continuous z) (hd : ∀ b, z b ∈ D)
    (q w : Path a x) : FixedHomotopy D (z a) (z x) (proj z q) (proj z w) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q w
  refine ⟨fun t => z (H (clip t.1, clip t.2)), ?_, fun s _ =>
    ⟨?_, fun _ _ => hd _, ?_, ?_⟩, ?_⟩
  · exact (hz.comp (H.continuous.comp ((cc.comp continuous_fst).prodMk
      (cc.comp continuous_snd)))).continuousOn
  · exact (hz.comp (H.continuous.comp ((continuous_const (y := clip s)).prodMk cc))).continuousOn
  · simp [H.source]
  · simp [H.target]
  · intro t _
    simp only [c0,c1,proj]
    exact ⟨congrArg z (H.map_zero_left _), congrArg z (H.map_one_left _)⟩

private def Straight (z : E → ℂ) (w : Path x y) : Prop :=
  ∀ t : I, z (w t) = z x + (t : ℝ) • (z y - z x)

private lemma straightNear (hz : IsLocalHomeomorph z) (x : E) :
    ∀ᶠ y in 𝓝 x, (∃ w : Path x y, Straight z w) ∧ (∃ w : Path y x, Straight z w) := by
  obtain ⟨e,he,rfl⟩ := hz x
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source he)
  have aux (u v : E) (hu : u ∈ e.source) (hv : v ∈ e.source)
      (bu : e u ∈ ball (e x) r) (bv : e v ∈ ball (e x) r) :
      ∃ w : Path u v, Straight (⇑e) w := by
    let L := fun t : I => e u + (t : ℝ) • (e v - e u)
    have hL : ∀ t, L t ∈ e.target :=
      fun t => hsub ((convex_ball _ _).add_smul_sub_mem bu bv t.property)
    refine ⟨⟨⟨e.symm ∘ L, e.symm.continuousOn.comp_continuous
      (by unfold L; fun_prop) hL⟩, ?_, ?_⟩, fun t => e.right_inv (hL t)⟩
    · simp [L,e.left_inv hu]
    · simp [L,e.left_inv hv]
  filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he) (ball_mem_nhds _ hr)]
    with y hy by'
  exact ⟨aux x y he hy (mem_ball_self hr) by',aux y x hy he by' (mem_ball_self hr)⟩

private lemma first (q : Path a x) (w : Path x y) {t : ℝ} (ht : t ∈ J)
    (h : t ≤ 1/2) : proj z (q.trans w) t = proj z q (2*t) := by
  have h' : 2*t ∈ J := ⟨by linarith [ht.1], by linarith⟩
  unfold proj clip
  rw [projIcc_of_mem _ ht, projIcc_of_mem _ h', Path.trans_apply, dite_eq_left h]

private lemma last (q : Path a x) (w : Path x y) (hw : Straight z w)
    {t : ℝ} (ht : t ∈ J) (h : 1/2 ≤ t) :
    proj z (q.trans w) t = z x + (2*t-1) • (z y - z x) := by
  rcases h.eq_or_lt with h|h
  · rw [first q w ht h.ge, ← h]
    norm_num [proj]
  unfold proj clip
  rw [projIcc_of_mem _ ht, Path.trans_apply, dite_eq_right h.not_ge]
  exact hw _

private lemma appendPoly {q : Path a x} {w : Path x y}
    (hq : PolygonOn 0 1 (proj z q)) (hw : Straight z w) :
    PolygonOn 0 1 (proj z (q.trans w)) := by
  obtain ⟨S,hS⟩ := hq
  refine ⟨insert (1/2) (S.image (fun t => t/2)), fun u v hu huv hv hc => ?_⟩
  by_cases h : v ≤ 1/2
  · obtain ⟨A,B,hAB⟩ := hS (2*u) (2*v) (by linarith) (by linarith) (by linarith)
      (fun s hs h' => hc (s/2) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs))
        ⟨by linarith [h'.1], by linarith [h'.2]⟩)
    refine ⟨A,(2 : ℝ) • B, fun t ht => ?_⟩
    rw [first q w ⟨hu.trans ht.1,ht.2.trans hv⟩ (ht.2.trans h),
      hAB _ ⟨by linarith [ht.1],by linarith [ht.2]⟩, mul_comm, mul_smul]
  have h' : 1/2 ≤ u := le_of_not_gt fun e => hc _ (Finset.mem_insert_self ..)
    ⟨e,lt_of_not_ge h⟩
  refine ⟨z x - (z y - z x), (2 : ℝ) • (z y - z x), fun t ht => ?_⟩
  rw [last q w hw ⟨hu.trans ht.1,ht.2.trans hv⟩ (h'.trans ht.1)]
  module

private lemma reach [PreconnectedSpace E] (hz : IsLocalHomeomorph z) (a x : E) :
    ∃ q : Path a x, PolygonOn 0 1 (proj z q) := by
  let P := fun u => ∃ q : Path a u, PolygonOn 0 1 (proj z q)
  have h : P a ↔ P x := by
    refine isPreconnected_univ.induction₂ (fun u v => P u ↔ P v) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (mem_univ a) (mem_univ x)
    intro u _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (straightNear hz u)] with v hv
    obtain ⟨⟨w,hw⟩,⟨w',hw'⟩⟩ := hv
    exact ⟨fun ⟨q,hq⟩ => ⟨q.trans w, appendPoly hq hw⟩,
      fun ⟨q,hq⟩ => ⟨q.trans w', appendPoly hq hw'⟩⟩
  exact h.mp ⟨Path.refl a, ∅, fun _ _ _ _ _ _ => ⟨z a,0,fun t _ => by simp [proj]⟩⟩

open private changePath from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PolygonHomotopy

private lemma appendGerm {q : Path a x} {w : Path x y} {F G : ℝ → ℂ → ℂ}
    {f : ℂ → ℂ} (hw : Straight z w)
    (hF : StartsChain (z a) f (proj z q) F)
    (hG : StartsChain (z a) f (proj z (q.trans w)) G)
    (hm : ∀ t ∈ J, MeromorphicAt (F 1) (z x + t • (z y - z x))) :
    F 1 =ᶠ[𝓝[≠] (z y)] G 1 := by
  let P := proj z (q.trans w)
  let l := fun t : ℝ => t/2
  let r := fun t : ℝ => (t+1)/2
  have hl : MapsTo l J J := by
    intro t ht
    exact ⟨by dsimp [l]; linarith [ht.1], by dsimp [l]; linarith [ht.2]⟩
  have hr : MapsTo r J J := by
    intro t ht
    exact ⟨by dsimp [r]; linarith [ht.1], by dsimp [r]; linarith [ht.2]⟩
  have hL : MerChain J (proj z q) (G ∘ l) := by
    refine changePath (reparamChain (φ := l) hG.1 (by unfold l; fun_prop) hl)
      hF.1.1 ?_
    intro t ht
    rw [Function.comp_apply,first q w (hl ht) (by unfold l; linarith [ht.2]),
      show 2*l t = t by unfold l; ring]
  have mid : F 1 =ᶠ[𝓝[≠] (z x)] G (1/2) := by
    have h := merIdentity isPreconnected_Icc hF.1 hL j0
      (by simpa [proj,l] using hF.2.trans hG.2.symm) 1 j1
    simpa [proj,l] using h
  have hR : MerChain J (P ∘ r) (G ∘ r) :=
    reparamChain hG.1 (by unfold r; fun_prop) hr
  have eq (t : ℝ) (ht : t ∈ J) : (P ∘ r) t = z x + t • (z y - z x) := by
    unfold P
    rw [Function.comp_apply,last q w hw (hr ht) (by unfold r; linarith [ht.1]),
      show 2*r t-1 = t by unfold r; ring]
  have hC : MerChain J (P ∘ r) (fun _ => F 1) :=
    ⟨hR.1, fun t ht => ⟨by rw [eq t ht]; exact hm t ht,
      Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
  have h := merIdentity isPreconnected_Icc hC hR j0
    (by rw [eq 0 j0]; simpa [r] using mid) 1 j1
  rw [eq 1 j1] at h
  norm_num [r] at h
  exact h

private lemma nearMer {f : ℂ → ℂ} {b : ℂ} (hf : MeromorphicAt f b) :
    ∀ᶠ c in 𝓝 b, ∀ t ∈ J, MeromorphicAt f (b + t • (c - b)) := by
  have he : ∀ᶠ c in 𝓝 b, MeromorphicAt f c := by
    filter_upwards [eventually_nhdsWithin_iff.mp hf.eventually_analyticAt] with c hc
    by_cases h : c = b
    · exact h.symm ▸ hf
    exact (hc h).meromorphicAt
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds b hr] with c hc
  exact fun _ ht => hsub ((convex_ball _ _).add_smul_sub_mem (mem_ball_self hr) hc ht)

private lemma unique [PathConnectedSpace E] (hz : Continuous z) {f : ℂ → ℂ}
    {u v : E → Option ℂ} (hu : MeromorphicContinuation z a f u)
    (hv : MeromorphicContinuation z a f v) : u = v := by
  obtain ⟨F,hF,eF⟩ := hu
  obtain ⟨G,hG,eG⟩ := hv
  funext x
  let q := PathConnectedSpace.somePath a x
  have chain (H : E → ℂ → ℂ) (w : E → Option ℂ)
      (h : ∀ b, MeromorphicAt (H b) (z b) ∧ w b = sphericalValue (H b) (z b) ∧
        ∀ᶠ y in 𝓝 b, H b =ᶠ[𝓝[≠] (z y)] H y) :
      MerChain J (proj z q) (fun t => H (q (clip t))) := by
    have hc := q.continuous.comp cc
    refine ⟨(hz.comp hc).continuousOn,fun t ht => ⟨(h _).1,?_⟩⟩
    exact (hc.continuousWithinAt (s := J) (x := t)).eventually (h _).2.2
  have e := merIdentity isPreconnected_Icc (chain F u eF) (chain G v eG) j0
    (by simpa [proj] using hF.trans hG.symm) 1 j1
  rw [(eF x).2.1,(eG x).2.1]
  exact sphericalCongr (by simpa [proj] using e)

private lemma construct [SimplyConnectedSpace E] (hD : IsOpen D)
    (hz : IsLocalHomeomorph z) (hd : ∀ b, z b ∈ D)
    (f : ℂ → ℂ) (hf : MeromorphicAt f (z a)) (hc : PolygonContinuation D (z a) f) :
    ∃! u, MeromorphicContinuation z a f u := by
  choose q hq using reach hz a
  choose F hF using fun x => hc _ _ (plane hz.continuous hd (q x)) (hq x)
  have agree (x : E) (w : Path a x) (hw : PolygonOn 0 1 (proj z w))
      (G : ℝ → ℂ → ℂ) (hg : StartsChain (z a) f (proj z w) G) :
      G 1 =ᶠ[𝓝[≠] (z x)] F x 1 :=
    polygonHomotopy hD hf hc (plane hz.continuous hd w) (plane hz.continuous hd (q x))
      hw (hq x) (fixed hz.continuous hd w (q x)) hg (hF x)
  have init : F a 1 =ᶠ[𝓝[≠] (z a)] f := by
    apply EventuallyEq.symm
    refine agree a (Path.refl a) ⟨∅,fun _ _ _ _ _ _ =>
      ⟨z a,0,fun t _ => by simp [proj]⟩⟩ (fun _ => f)
      ⟨⟨(plane hz.continuous hd _).1,fun t _ =>
        ⟨by simpa [proj] using hf, Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩,
        EventuallyEq.rfl⟩
  let u := fun x => sphericalValue (F x 1) (z x)
  have hu : MeromorphicContinuation z a f u := by
    refine ⟨fun x => F x 1, init, fun x => ?_⟩
    have hm : MeromorphicAt (F x 1) (z x) := by
      simpa [proj] using ((hF x).1.2 1 j1).1
    refine ⟨hm,rfl,?_⟩
    filter_upwards [straightNear hz x, (hz.continuous.tendsto x).eventually (nearMer hm)]
      with y hy he
    obtain ⟨w,hw⟩ := hy.1
    have hp := appendPoly (hq x) hw
    obtain ⟨G,hG⟩ := hc _ _ (plane hz.continuous hd ((q x).trans w)) hp
    exact (appendGerm hw (hF x) hG he).trans (agree y _ hp G hG)
  exact ⟨u,hu,fun _ h => unique hz.continuous h hu⟩

end Mono

theorem meromorphicMonodromy : Expected.meromorphicMonodromy := by
  intro D hD E _ _ p hp a f hf hc
  exact Mono.construct hD (hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    hp.isLocalHomeomorph) (fun b => (p b).property) f hf hc

theorem meromorphicDescent : Expected.meromorphicDescent := by
  intro D _ hD a f hf hc
  exact Mono.construct hD hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (fun b => b.property) f hf hc

end JointExpansions.AN14
