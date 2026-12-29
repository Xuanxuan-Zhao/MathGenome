import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_REMOVAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import Batteries.Tactic.OpenPrivate

open Filter Topology Set TopologicalSpace
universe u
namespace FourVolumes.AN05
namespace Removal
open private openDiff from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_BOUNDED_EXTENSION
variable {X : TopCat.{u}} {A : ComplexAtlas X} {E : Set X} {f : X → ℂ}
  {n : ℕ} {e : OpenPartialHomeomorph X (Cn n)}

lemma pullback {U : Set X} (hf : ManifoldHolomorphicOn A f U)
    (he : e ∈ A.charts n) {z : Cn n} (hz : z ∈ e.target) (hu : e.symm z ∈ U) :
    DifferentiableAt ℂ (f ∘ e.symm) z := by
  obtain ⟨o,h⟩ := hf
  obtain ⟨g, ⟨r,c,hg⟩, V,hv,eq⟩ := h ⟨e.symm z,hu⟩ n e he (e.map_target hz)
  change HasPolydiscSeries g c (e (e.symm z)) r at hg
  rw [e.right_inv hz] at hg
  have hz' : z ∈ polydisc z r := fun j => by simpa using r.property j
  apply ((Power.base hg).df hz').1.differentiableAt.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hz, (e.continuousAt_symm hz) (o.mem_nhds hu),
    (e.continuousAt_symm hz) (V.isOpen.mem_nhds hv)] with w hw wu wv
  have h' : f (e.symm w) = g (e (e.symm w)) := eq ⟨e.symm w,wu⟩ wv
  rwa [e.right_inv hw] at h'

lemma continuous (hf : ManifoldHolomorphicOn A f univ) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n,e,he,hx⟩ := A.cover x
  apply ((pullback hf he (e.map_source hx) trivial).continuousAt.comp (e.continuousAt hx)).congr
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy)

lemma chartExtension (ha : ManifoldAnalyticSubset A E) (hi : interior E = ∅)
    (hf : ManifoldHolomorphicOn A f Eᶜ)
    (hb : ∀ x ∈ E, ∃ M : ℝ, ∀ᶠ y in 𝓝[Eᶜ] x, ‖f y‖ ≤ M)
    (he : e ∈ A.charts n) :
    ∃ G : Cn n → ℂ, HolomorphicOn G e.target ∧ EqOn (G ∘ e) f (e.source ∩ Eᶜ) := by
  let Z := e.target ∩ e.symm ⁻¹' E
  have ho := openDiff (ha n e he)
  have hc : ∀ z ∈ e.target, ¬ connectedComponentIn e.target z ⊆ Z := by
    intro z hz h
    have hm : E ∈ 𝓝 (e.symm z) := by
      have ht := e.continuousAt (e.map_target hz)
      rw [ContinuousAt, e.right_inv hz] at ht
      filter_upwards [e.open_source.mem_nhds (e.map_target hz),
        ht (connectedComponentIn_mem_nhds (e.open_target.mem_nhds hz))] with y hy hy'
      simpa only [mem_preimage, e.left_inv hy] using (h hy').2
    exact Set.notMem_empty _ (hi ▸ mem_interior_iff_mem_nhds.mpr hm : e.symm z ∈ (∅ : Set X))
  have hp : HolomorphicOn (f ∘ e.symm) (e.target \ Z) := by
    apply (holomorphicIff ho).mpr
    intro z hz
    exact (pullback hf he hz.1 (fun h => hz.2 ⟨hz.1,h⟩)).differentiableWithinAt
  have hq : ∀ z ∈ Z, ∃ M : ℝ, ∀ᶠ w in 𝓝[e.target \ Z] z, ‖(f ∘ e.symm) w‖ ≤ M := by
    intro z hz
    obtain ⟨M,hM⟩ := hb _ hz.2
    refine ⟨M, ?_⟩
    have ht : Tendsto e.symm (𝓝[e.target \ Z] z) (𝓝[Eᶜ] (e.symm z)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt_symm hz.1).continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun h => hw.2 ⟨hw.1,h⟩
    exact ht.eventually hM
  obtain ⟨G,hG,eq,_⟩ := boundedExtension (ha n e he) hc hp hq
  refine ⟨G,hG,?_⟩
  intro x hx
  have hh : e x ∈ e.target \ Z :=
    ⟨e.map_source hx.1, fun h => hx.2 (by simpa only [mem_preimage, e.left_inv hx.1] using h.2)⟩
  exact (eq hh).trans (congrArg f (e.left_inv hx.1))

lemma extension (ha : ManifoldAnalyticSubset A E) (hi : interior E = ∅) (hd : Dense Eᶜ)
    (hf : ManifoldHolomorphicOn A f Eᶜ)
    (hb : ∀ x ∈ E, ∃ M : ℝ, ∀ᶠ y in 𝓝[Eᶜ] x, ‖f y‖ ≤ M) :
    ∃! F : X → ℂ, ManifoldHolomorphicOn A F univ ∧ EqOn F f Eᶜ := by
  let F := fun x => limUnder (𝓝[Eᶜ] x) f
  have agree {m : ℕ} (d : OpenPartialHomeomorph X (Cn m)) {G : Cn m → ℂ}
      (hg : HolomorphicOn G d.target) (eq : EqOn (G ∘ d) f (d.source ∩ Eᶜ)) :
      EqOn F (G ∘ d) d.source := by
    intro x hx
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
    have ht := ((powerDifferentiable hg).differentiableAt
      (d.open_target.mem_nhds (d.map_source hx))).continuousAt.comp (d.continuousAt hx)
    apply Tendsto.limUnder_eq
    apply (ht.continuousWithinAt (s := Eᶜ)).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hx),
      self_mem_nhdsWithin] with y hy hy'
    exact eq ⟨hy,hy'⟩
  have hF : ManifoldHolomorphicOn A F univ := by
    refine ⟨isOpen_univ, ?_⟩
    intro x m d he hx
    obtain ⟨G,hg,eq⟩ := chartExtension ha hi hf hb he
    obtain ⟨r,_,c,hc⟩ := hg _ (d.map_source hx)
    exact ⟨G,⟨r,c,hc⟩,⟨d.source,d.open_source⟩,hx,fun _ hy => agree d hg eq hy⟩
  have heq : EqOn F f Eᶜ := by
    intro x hx
    obtain ⟨m,d,he,hy⟩ := A.cover x
    obtain ⟨G,hg,eq⟩ := chartExtension ha hi hf hb he
    exact (agree d hg eq hy).trans (eq ⟨hy,hx⟩)
  exact ⟨F,⟨hF,heq⟩,fun G hG =>
    Continuous.ext_on hd (continuous hG.1) (continuous hF) (hG.2.trans heq.symm)⟩

lemma openComplement (ha : ManifoldAnalyticSubset A E) : IsOpen Eᶜ := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨m,d,he,hy⟩ := A.cover x
  have hm : d x ∈ d.target \ (d.target ∩ d.symm ⁻¹' E) :=
    ⟨d.map_source hy, fun h => hx (by simpa only [mem_preimage,d.left_inv hy] using h.2)⟩
  filter_upwards [d.open_source.mem_nhds hy,
    (d.continuousAt hy) ((openDiff (ha m d he)).mem_nhds hm)] with y hy' h
  exact fun hE => h.2 ⟨h.1, by simpa only [mem_preimage,d.left_inv hy'] using hE⟩

lemma locallyConstant (A : ComplexAtlas X) (ho : IsOpen Eᶜ)
    (hl : ∀ x ∈ Eᶜ, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ Eᶜ, y ∈ V → f y = f x) :
    ManifoldHolomorphicOn A f Eᶜ := by
  refine ⟨ho, ?_⟩
  intro x m d _ _
  obtain ⟨V,hV,hx,eq⟩ := hl x.val x.property
  have hc : HolomorphicOn (fun _ : Cn m => f x.val) univ :=
    (holomorphicIff isOpen_univ).mpr (differentiableOn_const _)
  obtain ⟨r,_,c,hs⟩ := hc (d x.val) trivial
  exact ⟨_,⟨r,c,hs⟩,⟨V,hV⟩,hx,fun y hy => eq y.val y.property hy⟩

end Removal

/-- Extend the characteristic function of a proposed separation. Density forces
its continuous extension to remain two-valued. -/
theorem removal : Expected.removal.{u} := by
  classical
  intro X A inst E ha hi
  have hd : Dense Eᶜ := by
    intro x
    rw [closure_compl, hi, compl_empty]
    trivial
  refine ⟨⟨hd.nonempty, ?_⟩, fun _ hf hb => Removal.extension ha hi hd hf hb⟩
  intro U V hu hv cover hU hV
  by_contra hn
  let f : X → ℂ := fun x => if x ∈ U then 0 else 1
  have fu : ∀ x ∈ U, f x = 0 := fun x hx => if_pos hx
  have fv : ∀ x ∈ Eᶜ, x ∈ V → f x = 1 :=
    fun x hx hy => if_neg fun h => hn ⟨x,hx,h,hy⟩
  have hf : ManifoldHolomorphicOn A f Eᶜ := by
    apply Removal.locallyConstant A (Removal.openComplement ha)
    intro x hx
    rcases cover hx with h | h
    · exact ⟨U,hu,h,fun y _ hy => (fu y hy).trans (fu x h).symm⟩
    · exact ⟨V,hv,h,fun y ey hy => (fv y ey hy).trans (fv x hx h).symm⟩
  have hb : ∀ x ∈ E, ∃ M : ℝ, ∀ᶠ y in 𝓝[Eᶜ] x, ‖f y‖ ≤ M := by
    intro x _
    exact ⟨1, Eventually.of_forall fun y => by unfold f; split <;> simp⟩
  obtain ⟨F,⟨hF,eq⟩,_⟩ := Removal.extension ha hi hd hf hb
  have hc := Removal.continuous hF
  have h0 : IsClosed {x | F x = 0} := isClosed_eq hc continuous_const
  have h1 : IsClosed {x | F x = 1} := isClosed_eq hc continuous_const
  have range : Eᶜ ⊆ {x | F x = 0} ∪ {x | F x = 1} := by
    intro x hx
    exact (cover hx).imp (fun h => (eq hx).trans (fu x h)) (fun h => (eq hx).trans (fv x hx h))
  obtain ⟨x,hx,xu⟩ := hU
  obtain ⟨y,hy,yv⟩ := hV
  have fx := (eq hx).trans (fu x xu)
  have fy := (eq hy).trans (fv y hy yv)
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ (α := X) _ _ h0.isOpen_compl h1.isOpen_compl
    (fun w _ => show F w ≠ 0 ∨ F w ≠ 1 from
      or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm ▸ zero_ne_one)
    ⟨y,trivial,show F y ≠ 0 by rw [fy]; exact one_ne_zero⟩
    ⟨x,trivial,show F x ≠ 1 by rw [fx]; exact zero_ne_one⟩
  exact (closure_minimal range (h0.union h1) (hd z)).elim hz hz'

end FourVolumes.AN05
