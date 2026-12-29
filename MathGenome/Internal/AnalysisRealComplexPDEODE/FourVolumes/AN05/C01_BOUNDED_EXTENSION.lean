import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import Mathlib.Analysis.Complex.RemovableSingularity
import Batteries.Tactic.OpenPrivate

open Filter Topology Set Metric Complex Real
namespace FourVolumes.AN05
open private eqOnBall from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
variable {n : ℕ} {U Z : Set (Cn n)} {f : Cn n → ℂ}

namespace BoundedExtension

private lemma dense (h : IsAnalyticSubset U Z)
    (hc : ∀ x ∈ U, ¬ connectedComponentIn U x ⊆ Z) :
    U ⊆ closure (U \ Z) := by
  intro a ha
  by_contra hn
  have hi : a ∈ interior Z := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h.1.mem_nhds ha, isClosed_closure.isOpen_compl.mem_nhds hn] with y hy hy'
    exact by_contra fun e => hy' (subset_closure ⟨hy, e⟩)
  apply hc a ha
  apply Subset.trans _ (interior_subset (s := Z))
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
    ⟨a, mem_connectedComponentIn ha, hi⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨V, ho, hv, _, k, g, hg, he⟩ := h.2.2 x (connectedComponentIn_subset U a hx')
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho x hv
  obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.mp hx _ isOpen_ball (mem_ball_self hr)
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds x hr)
  intro z hz
  apply (he z (hs hz)).mpr
  intro i
  apply eqOnBall ((powerDifferentiable (hg i)).mono hs) (differentiableOn_const (0 : ℂ)) hy _ hz
  filter_upwards [ho.mem_nhds (hs hy), mem_interior_iff_mem_nhds.mp hy'] with w hw hw'
  exact (he w hw).mp hw' i

private lemma openDiff (h : IsAnalyticSubset U Z) : IsOpen (U \ Z) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨V, ho, hv, hs, k, g, hg, he⟩ := h.2.2 x hx.1
  obtain ⟨i, hi⟩ := not_forall.mp (mt (he x hv).mpr hx.2)
  have ht := ((powerDifferentiable (hg i)).differentiableAt (ho.mem_nhds hv)).continuousAt
  filter_upwards [ho.mem_nhds hv, ht.eventually_ne hi] with y hy hy'
  exact ⟨hs hy, fun hz => hy' ((he y hy).mp hz i)⟩

private lemma removable {p : ℂ → ℂ} {x : ℂ} {M : ℝ}
    (hd : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ p z ∧ ‖p z‖ ≤ M) :
    DifferentiableAt ℂ (fun z => limUnder (𝓝[≠] z) p) x := by
  let S := {z | z ≠ x → DifferentiableAt ℂ p z ∧ ‖p z‖ ≤ M}
  have hs : S ∈ 𝓝 x := eventually_nhdsWithin_iff.mp hd
  have d : DifferentiableOn ℂ p (S \ {x}) :=
    fun _ hz => (hz.1 hz.2).1.differentiableWithinAt
  have b : BddAbove ((norm ∘ p) '' (S \ {x})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hz.1 hz.2).2
  apply ((Complex.differentiableOn_update_limUnder_of_bddAbove hs d b).differentiableAt hs).congr_of_eventuallyEq
  filter_upwards [hs] with z hz
  by_cases e : z = x
  · subst z
    simp
  rw [Function.update_of_ne e]
  exact ((hz e).1.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.limUnder_eq

private lemma isolated {T : Set ℂ} {q : ℂ → ℂ} {a x : ℂ}
    (ho : IsOpen T) (hc : Convex ℝ T) (hq : DifferentiableOn ℂ q T)
    (ha : a ∈ T) (hne : q a ≠ 0) (hx : x ∈ T) :
    ∀ᶠ z in 𝓝[≠] x, q z ≠ 0 := by
  by_contra e
  have he : ∃ᶠ z in 𝓝[≠] x, q z = 0 := e
  exact hne ((hq.analyticOnNhd ho).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hc.isPreconnected hx he ha)

private lemma slice {T : Set ℂ} {q p : ℂ → ℂ} {R M : ℝ}
    (ho : IsOpen T) (hc : Convex ℝ T) (hq : DifferentiableOn ℂ q T)
    (hr : 0 < R) (hs : closedBall (0 : ℂ) R ⊆ T)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, q z ≠ 0)
    (hd : ∀ z ∈ T, q z ≠ 0 → DifferentiableAt ℂ p z ∧ ‖p z‖ ≤ M)
    (h0 : DifferentiableAt ℂ p 0) :
    (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, R), p z * z ^ (-(0 : ℤ) - 1)) = p 0 := by
  let P := fun z : ℂ => limUnder (𝓝[≠] z) p
  have eq {z} (h : DifferentiableAt ℂ p z) : P z = p z :=
    (h.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.limUnder_eq
  have ha : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [abs_of_pos hr]
  have d : DifferentiableOn ℂ P T := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply removable (M := M)
    filter_upwards [isolated ho hc hq (hs (sphere_subset_closedBall ha)) (hne _ ha) hx,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with z hz hz'
    exact hd z hz' hz
  have h := ((d.mono (closure_ball_subset_closedBall.trans hs)).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hr))
  rw [eq h0, smul_eq_mul] at h
  refine Eq.trans ?_ h
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  dsimp only
  rw [eq (hd z (hs (sphere_subset_closedBall hz)) (hne z hz)).1]
  simp [smul_eq_mul, mul_comm]

private lemma lineConvex (a v x : Cn n) (r : ℝ) :
    Convex ℝ ((fun t : ℂ => a + t • v) ⁻¹' ball x r) :=
  ((convex_ball x r).translate_preimage_right a).linear_preimage
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v).restrictScalars ℝ)

private lemma tube {x : Cn n} {K : Set ℂ} {W : Set (Cn n × ℂ)}
    (hk : IsCompact K) (hw : IsOpen W) (h : ∀ z ∈ K, (x,z) ∈ W) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, (y,z) ∈ W := by
  obtain ⟨A,B,ho,_,ha,hb,hs⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hk hw (by
      rintro ⟨y,z⟩ ⟨hy,hz⟩
      simp only [mem_singleton_iff] at hy
      subst y
      exact h z hz)
  filter_upwards [ho.mem_nhds (ha rfl)] with y hy
  exact fun z hz => hs ⟨hy, hb hz⟩

private lemma patch {x b : Cn n} {g : Cn n → ℂ} {r M : ℝ}
    (hr : 0 < r) (hb : b ∈ ball x r) (hg : DifferentiableOn ℂ g (ball x r))
    (hne : g b ≠ 0)
    (hs : ∀ y ∈ ball x r, g y ≠ 0 → y ∈ U \ Z ∧ ‖f y‖ ≤ M)
    (hf : ∀ y ∈ U \ Z, DifferentiableAt ℂ f y) :
    ∃ A ∈ 𝓝 x, IsOpen A ∧ ∃ F, HolomorphicOn F A ∧ EqOn F f (A ∩ (U \ Z)) := by
  let v := b - x
  let L := fun (y : Cn n) (z : ℂ) => y + z • v
  have dl (y) : Differentiable ℂ (L y) :=
    (differentiable_const y).add ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).smul_const v)
  let T := fun y => L y ⁻¹' ball x r
  have ot (y) : IsOpen (T y) := isOpen_ball.preimage (dl y).continuous
  have dq (y) : DifferentiableOn ℂ (g ∘ L y) (T y) :=
    hg.comp (dl y).differentiableOn (mapsTo_preimage _ _)
  have h1 : L x 1 = b := by simp [L, v]
  have h0 : (0 : ℂ) ∈ T x := by
    change L x 0 ∈ ball x r
    simpa [L] using hr
  have hi := isolated (ot x) (lineConvex x v x r) (dq x)
    (show (1 : ℂ) ∈ T x from (show L x 1 ∈ ball x r by rwa [h1]))
    (by simpa [Function.comp, h1] using hne) h0
  obtain ⟨R,hR,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ot x).eventually_mem h0 |>.and (eventually_nhdsWithin_iff.mp hi))
  let D := ball x r ∩ {y | g y ≠ 0}
  have od : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (isOpen_ball.mem_nhds hy.1)
      ((hg.differentiableAt (isOpen_ball.mem_nhds hy.1)).continuousAt.eventually_ne hy.2)
  let H := fun p : Cn n × ℂ => L p.1 p.2
  have dh : Differentiable ℂ H := differentiable_fst.add (differentiable_snd.smul_const v)
  have t1 := tube (x := x) (isCompact_closedBall (0 : ℂ) R)
    ((isOpen_ball : IsOpen (ball x r)).preimage dh.continuous)
    (fun z hz => (hc hz).1)
  have t2 := tube (x := x) (isCompact_sphere (0 : ℂ) R) (od.preimage dh.continuous)
    (fun z hz => ⟨(hc (sphere_subset_closedBall hz)).1,
      (hc (sphere_subset_closedBall hz)).2 (dist_pos.mp (hR.trans_eq (mem_sphere.mp hz).symm))⟩)
  obtain ⟨A,ha,oa,ax⟩ := _root_.mem_nhds_iff.mp (t1.and t2)
  have sub : A ×ˢ sphere 0 R ⊆ H ⁻¹' D := fun p hp => (ha hp.1).2 p.2 hp.2
  have df : DifferentiableOn ℂ f D :=
    fun y hy => (hf y (hs y hy.1 hy.2).1).differentiableWithinAt
  refine ⟨A, oa.mem_nhds ax, oa, _, laurentHolomorphic oa (od.preimage dh.continuous)
    hR sub (df.comp dh.differentiableOn (mapsTo_preimage H D)) 0, ?_⟩
  intro y hy
  have e : L y 0 = y := by simp [L]
  have d0 : DifferentiableAt ℂ (f ∘ L y) 0 :=
    (hf _ (e.symm ▸ hy.2 : L y 0 ∈ U \ Z)).comp 0 (dl y 0)
  refine (slice (M := M) (ot y) (lineConvex y v x r) (dq y) hR
    (fun z hz => (ha hy.1).1 z hz) (fun z hz => ((ha hy.1).2 z hz).2) ?_ d0).trans
      (congrArg f e)
  intro z hz hn
  obtain ⟨hm, hbound⟩ := hs (L y z) hz hn
  exact ⟨(hf _ hm).comp z (dl y z), hbound⟩

private lemma localExtension (h : IsAnalyticSubset U Z) (hd : U ⊆ closure (U \ Z))
    (hf : HolomorphicOn f (U \ Z))
    (hb : ∀ x ∈ Z, ∃ M : ℝ, ∀ᶠ y in 𝓝[U \ Z] x, ‖f y‖ ≤ M)
    (x : Cn n) (hx : x ∈ U) :
    ∃ A ∈ 𝓝 x, IsOpen A ∧ ∃ F, HolomorphicOn F A ∧ EqOn F f (A ∩ (U \ Z)) := by
  have ho := openDiff h
  by_cases hz : x ∈ Z
  · obtain ⟨V, hv, xv, vu, k, g, hg, he⟩ := h.2.2 x hx
    obtain ⟨M, hm⟩ := hb x hz
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
      ((hv.eventually_mem xv).and (eventually_nhdsWithin_iff.mp hm))
    obtain ⟨b, hbr, hbu⟩ := _root_.mem_closure_iff.mp (hd hx) _ isOpen_ball (mem_ball_self hr)
    obtain ⟨i, hi⟩ := not_forall.mp (mt (he b (hs hbr).1).mpr hbu.2)
    refine patch (M := M) hr hbr ((powerDifferentiable (hg i)).mono (fun _ hy => (hs hy).1))
      hi ?_ (fun _ hy => (powerDifferentiable hf).differentiableAt (ho.mem_nhds hy))
    intro y hy hn
    have hy' : y ∈ U \ Z := ⟨vu (hs hy).1, fun e => hn ((he y (hs hy).1).mp e i)⟩
    exact ⟨hy', (hs hy).2 hy'⟩
  exact ⟨_, ho.mem_nhds ⟨hx, hz⟩, ho, f, hf, fun _ _ => rfl⟩

private lemma limit_eq {A : Set (Cn n)} {G : Cn n → ℂ} (ha : IsOpen A)
    (hg : HolomorphicOn G A) (he : EqOn G f (A ∩ (U \ Z)))
    {x : Cn n} (hx : x ∈ A) (hd : x ∈ closure (U \ Z)) :
    limUnder (𝓝[U \ Z] x) f = G x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hd
  apply Tendsto.limUnder_eq
  have ht := ((powerDifferentiable hg).differentiableAt (ha.mem_nhds hx)).continuousAt
  apply (ht.continuousWithinAt (s := U \ Z)).tendsto.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ha.mem_nhds hx), self_mem_nhdsWithin] with y hy hz
  exact he ⟨hy, hz⟩

end BoundedExtension
open BoundedExtension

theorem boundedExtension :
  ∀ {n : ℕ} {U Z : Set (Cn n)} {f : Cn n → ℂ},
    IsAnalyticSubset U Z →
    (∀ x ∈ U, ¬ connectedComponentIn U x ⊆ Z) →
    HolomorphicOn f (U \ Z) →
    (∀ x ∈ Z, ∃ M : ℝ, ∀ᶠ y in 𝓝[U \ Z] x, ‖f y‖ ≤ M) →
    ∃ F : Cn n → ℂ, HolomorphicOn F U ∧ Set.EqOn F f (U \ Z) ∧
      ∀ G : Cn n → ℂ, HolomorphicOn G U → Set.EqOn G f (U \ Z) → Set.EqOn G F U := by
  intro n U Z f h hc hf hb
  have hd := BoundedExtension.dense h hc
  let F := fun x => limUnder (𝓝[U \ Z] x) f
  refine ⟨F, (holomorphicIff h.1).mpr ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, ha, oa, G, hg, he⟩ := localExtension h hd hf hb x hx
    apply DifferentiableAt.differentiableWithinAt
    apply ((powerDifferentiable hg).differentiableAt ha).congr_of_eventuallyEq
    filter_upwards [ha, h.1.mem_nhds hx] with y hy hu
    exact limit_eq oa hg he hy (hd hu)
  · intro x hx
    exact limit_eq (openDiff h) hf (fun _ _ => rfl) hx (hd hx.1)
  · intro G hg he x hx
    exact (limit_eq h.1 hg (fun _ hy => he hy.2) hx (hd hx)).symm

end FourVolumes.AN05
