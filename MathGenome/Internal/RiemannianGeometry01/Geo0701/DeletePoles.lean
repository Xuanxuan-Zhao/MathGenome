import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DeletePoles
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

open Set

namespace Geo0701

private theorem isConnected_punctured_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hdim : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have htarget : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hzero : e 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have himage : e '' ({0}ᶜ : Set E) = Metric.ball c r \ {c} := by
    rw [compl_eq_univ_sdiff, ← hsource, e.injOn.image_sdiff_subset
      (by rw [hsource]; exact subset_univ _), e.image_source_eq_target,
      image_singleton, hzero, htarget]
  rw [← himage]
  exact (isConnected_compl_singleton_of_one_lt_rank hdim 0).image e
    (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

/-- Inside any open neighborhood of a chart center there is an open neighborhood
whose puncture is nonempty and connected. -/
private theorem exists_connected_punctured_neighborhood {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (hdim : 1 < Module.rank ℝ E) {s : Set M} (hs : IsOpen s) {a : M} (ha : a ∈ s) :
    ∃ w : Set M, a ∈ w ∧ IsOpen w ∧ w ⊆ s ∧ IsConnected (w \ {a}) := by
  let e := chartAt E a
  have hae : a ∈ e.source := mem_chart_source E a
  have hopen : IsOpen (e '' (e.source ∩ s)) := e.isOpen_image_source_inter hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (mem_image_of_mem e (show a ∈ e.source ∩ s from ⟨hae, ha⟩)))
  have hball_target : Metric.ball (e a) r ⊆ e.target :=
    hball.trans (image_mono inter_subset_left |>.trans e.image_source_subset)
  have hcenter : e a ∈ Metric.ball (e a) r := Metric.mem_ball_self hr
  refine ⟨e.symm '' Metric.ball (e a) r, ⟨e a, hcenter, e.left_inv hae⟩,
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball_target, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hball hx
    simpa only [e.left_inv hy.1] using hy.2
  · have himage :
        e.symm '' (Metric.ball (e a) r \ {e a}) = e.symm '' Metric.ball (e a) r \ {a} := by
      rw [(e.symm.injOn.mono hball_target).image_sdiff_subset
        (singleton_subset_iff.mpr hcenter), image_singleton, e.left_inv hae]
    rw [← himage]
    exact (isConnected_punctured_ball hdim (e a) hr).image e.symm
      (e.symm.continuousOn.mono (sdiff_subset.trans hball_target))

/-- A separation after deleting a point would extend across its neighborhood by
assigning the point to the side containing the entire punctured neighborhood. -/
private theorem isConnected_sdiff_singleton_of_neighborhood {M : Type*}
    [TopologicalSpace M] [T1Space M] {s w : Set M} {a : M}
    (hs : IsPreconnected s) (ha : a ∈ w) (hw : IsOpen w) (hws : w ⊆ s)
    (hwc : IsConnected (w \ {a})) : IsConnected (s \ {a}) := by
  have hsub : w \ {a} ⊆ s \ {a} := sdiff_subset_sdiff_left hws
  refine ⟨hwc.nonempty.mono hsub, ?_⟩
  intro u v hu hv hcover hsu hsv
  by_contra hnonempty
  have hside : ∀ x ∈ s \ {a}, x ∈ u → x ∈ v → False :=
    fun x hx xu xv => hnonempty ⟨x, hx, xu, xv⟩
  have extend (b c : Set M) (hb : IsOpen b) (hc : IsOpen c)
      (hbc : s \ {a} ⊆ b ∪ c) (hsb : (s \ {a} ∩ b).Nonempty)
      (hsc : (s \ {a} ∩ c).Nonempty) (hwb : w \ {a} ⊆ b)
      (hdisj : ∀ x ∈ s \ {a}, x ∈ b → x ∈ c → False) : False := by
    have hcover' : s ⊆ (b ∪ w) ∪ (c ∩ {a}ᶜ) := by
      intro x hx
      by_cases hxa : x ∈ ({a} : Set M)
      · exact Or.inl (Or.inr ((mem_singleton_iff.mp hxa).symm ▸ ha))
      · rcases hbc ⟨hx, hxa⟩ with hxb | hxc
        · exact Or.inl (Or.inl hxb)
        · exact Or.inr ⟨hxc, hxa⟩
    obtain ⟨x, hx, hxbw, hxc, hxa⟩ := hs _ _ (hb.union hw)
      (hc.inter isOpen_compl_singleton) hcover'
      (hsb.mono fun _ hy => ⟨hy.1.1, Or.inl hy.2⟩)
      (hsc.mono fun _ hy => ⟨hy.1.1, hy.2, hy.1.2⟩)
    exact hdisj x ⟨hx, hxa⟩ (hxbw.elim id fun hxw => hwb ⟨hxw, hxa⟩) hxc
  by_cases hwu : w \ {a} ⊆ u
  · exact extend u v hu hv hcover hsu hsv hwu hside
  · have hwv : w \ {a} ⊆ v := by
      by_contra hwv
      obtain ⟨xu, hxu, hxnu⟩ := not_subset.mp hwu
      obtain ⟨xv, hxv, hxnv⟩ := not_subset.mp hwv
      obtain ⟨x, hx, hxu', hxv'⟩ := hwc.isPreconnected u v hu hv (hsub.trans hcover)
        ⟨xv, hxv, (hcover (hsub hxv)).resolve_right hxnv⟩
        ⟨xu, hxu, (hcover (hsub hxu)).resolve_left hxnu⟩
      exact hside x (hsub hx) hxu' hxv'
    exact extend v u hv hu (union_comm u v ▸ hcover) hsv hsu hwv
      (fun x hx hxv hxu => hside x hx hxu hxv)

/-- The complement of two distinct points in a connected manifold without
boundary of real dimension at least two is nonempty and connected. -/
theorem isConnected_compl_pair {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [ConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) {p q : M} (hpq : p ≠ q) :
    IsConnected ({p, q}ᶜ : Set M) := by
  have hrank : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank hdim
  obtain ⟨w, hp, hw, hws, hwc⟩ :=
    exists_connected_punctured_neighborhood hrank (s := (univ : Set M)) isOpen_univ
      (mem_univ p)
  have hpcompl : IsConnected ({p}ᶜ : Set M) := by
    simpa only [← compl_eq_univ_sdiff] using
      isConnected_sdiff_singleton_of_neighborhood isPreconnected_univ hp hw hws hwc
  have hq : q ∈ ({p}ᶜ : Set M) := by simpa using hpq.symm
  obtain ⟨z, hzq, hz, hzs, hzc⟩ :=
    exists_connected_punctured_neighborhood hrank isOpen_compl_singleton hq
  simpa only [Set.sdiff_eq, ← compl_union, union_singleton, pair_comm] using
    isConnected_sdiff_singleton_of_neighborhood hpcompl.isPreconnected hzq hz hzs hzc

open SmoothManifolds.ModelData SmoothManifolds.AtlasData

/-- In the pinned boundaryless smooth manifold, both poles may be removed while
preserving connectedness in the given topology. -/
theorem isConnected_compl_pair_smoothManifold {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ConnectedSpace M] (S : SmoothManifold n .euclidean M)
    (hdim : 2 ≤ n) {p q : M} (hpq : p ≠ q) : IsConnected ({p, q}ᶜ : Set M) := by
  let T := S.topologicalManifold
  let : T2Space M := T.hausdorff
  let : SecondCountableTopology M := T.secondCountable
  let model : ModelSpace n .euclidean ≃ₜ Euclidean n := Homeomorph.Set.univ (Euclidean n)
  let chart (c : ModelChart n .euclidean M) := c.transHomeomorph model
  let : ChartedSpace (Euclidean n) M :=
    { atlas := chart '' T.atlas
      chartAt := fun x => chart (Classical.choose (T.covers x))
      mem_chart_source := fun x => (Classical.choose_spec (T.covers x)).2
      chart_mem_atlas := fun x => mem_image_of_mem chart (Classical.choose_spec (T.covers x)).1 }
  exact isConnected_compl_pair (E := Euclidean n)
    (by simpa only [Module.finrank_fin_fun] using hdim) hpq

end Geo0701
