import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Models
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.C04_03
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.Mobius
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.CompactMapFiniteness

open D12Complex D12Complex.Surfaces D12Complex.Mobius Set Topology Filter
open scoped Topology
universe u v w
namespace FourVolumeAnalysis.AN04.D04_03

theorem injection : Specs.FourVolumeAnalysis.AN04.D04_03.injection := by
  intro X Y _ _ S T f hf hi
  constructor
  · intro x
    obtain ⟨_, e, he, d, hd, hx, hy, _⟩ := hf x
    have h := coordinate_holomorphicOn hf (subset_maximalAtlas S.isAtlas he)
      (subset_maximalAtlas T.isAtlas hd)
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp h.1 _ (mem_coordinateDomain hx hy)
    have hu : IsDomain (Metric.ball (e.val x) r) :=
      ⟨⟨_, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
    obtain ⟨g, hg⟩ := C01_05.univalentInverse _ (coordinateMap e d f) hu
      ⟨hu.2.1, fun z hz => h.2 z (hs hz)⟩ (by
        intro z hz w hw heq
        exact e.val.symm.injOn (hs hz).1 (hs hw).1
          (hi (d.val.injOn (hs hz).2 (hs hw).2 heq)))
    refine ⟨e, he, d, hd, hx, hy, _, _, g, Metric.mem_ball_self hr, hs, ?_, hg⟩
    rintro _ ⟨z, hz, rfl⟩
    exact d.val.map_source (hs hz).2
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap
      (holomorphicMap_continuous S T f hf) hi
    apply holomorphicMap_isOpenMap S T f hf
    rintro ⟨c, hc⟩
    let := S.connected
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨e, _, hx⟩ := S.isAtlas.1 x
    have ha := e.val.map_source hx
    have hn : ∀ᶠ z in 𝓝[≠] (e.val x), z ∈ e.val.target :=
      mem_nhdsWithin_of_mem_nhds (e.val.open_target.mem_nhds ha)
    obtain ⟨z, hz, hne⟩ := (hn.and self_mem_nhdsWithin).exists
    exact hne (e.val.symm.injOn hz ha (hi ((hc _).trans (hc _).symm)))

theorem meromorphic : Specs.FourVolumeAnalysis.AN04.D04_03.meromorphic := by
  intro X _ S f hf x
  have h := scalarMeromorphic_sphereValuedHolomorphic S f hf
  obtain ⟨e, he, hx⟩ := S.isAtlas.1 x
  obtain ⟨_, d, hd, hg⟩ := (h.2 e he).2 _ (e.val.map_source hx)
  simp only [Function.comp_apply, e.val.left_inv hx] at hd
  refine ⟨h.1.continuousAt, e, he, ?_⟩
  cases d
  · exact ⟨finite, by simp [sphere], hx, hd, hg⟩
  · exact ⟨reciprocal, by simp [sphere], hx, hd, hg⟩


variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : RiemannSurface X} {T : RiemannSurface Y} {R : RiemannSurface Z}

theorem biholomorphic_of_bijective {f : X → Y} (hf : HolomorphicMap S T f)
    (hb : Function.Bijective f) : ∃ e, Biholomorphism S T e := by
  let b := Equiv.ofBijective f hb
  obtain ⟨hl, ho⟩ := injection S T f hf hb.1
  refine ⟨b, hf, ?_⟩
  intro y
  have hc : Continuous b.symm :=
    (b.toHomeomorphOfContinuousOpen ho.continuous ho.isOpenMap).continuous_symm
  obtain ⟨x, rfl⟩ := hb.2 y
  obtain ⟨e, he, d, hd, hx, hy, U, V, g, hu, hs, ht, _, hg, hm, hn, _, hr⟩ := hl x
  have hv := hm hu
  simp only [coordinateMap, e.val.left_inv hx] at hv
  have hb' (x : X) : b.symm (f x) = x := b.symm_apply_apply _
  refine ⟨hc.continuousAt, d, hd, e, he, hy, by rwa [hb'], ?_⟩
  apply (show HolomorphicGermAt g (d.val (f x)) from ⟨V, hv, hg⟩).congr
  filter_upwards [hg.1.mem_nhds hv] with z hz
  have hgz := hs (hn hz)
  have heq : d.val.symm z = f (e.val.symm (g z)) :=
    (congrArg d.val.symm (hr hz)).symm.trans (d.val.left_inv hgz.2)
  simp only [coordinateMap, heq, hb', e.val.right_inv hgz.1]

private theorem exclude (h : ¬ ∃ e, Biholomorphism T R e)
    (a : ∃ e, Biholomorphism S T e) (b : ∃ e, Biholomorphism S R e) : False := by
  obtain ⟨i, hi, hi'⟩ := a
  obtain ⟨j, hj, hj'⟩ := b
  exact h ⟨i.symm.trans j, holomorphic_comp (f := i.symm) (g := j) hj hi',
    holomorphic_comp (f := j.symm) (g := i) hi hj'⟩

private theorem move (p : RiemannSphere) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M p = sphereInfty := by
  induction p using OnePoint.rec with
  | infty => exact ⟨1, by simp [Regular], by rw [mobiusMap_one]; rfl⟩
  | coe z =>
    let M : Coefficients := !![0, 1; 1, -z]
    have h : Regular M := by simp [Regular, M, Matrix.det_fin_two]
    exact ⟨M, h, by simpa [M, sphereFinite] using mobiusMap_pole M h (by simp [M])⟩

private theorem mobHol {M : Coefficients} (h : Regular M) :
    HolomorphicMap sphere sphere (mobiusMap M) := by
  intro p
  obtain ⟨hc, c, d, hp, hq, hg⟩ := (mobiusMap_holomorphic M h).2 p trivial
  cases c <;> cases d
  · exact ⟨hc, finite, by simp [sphere], finite, by simp [sphere], hp, hq, hg⟩
  · exact ⟨hc, finite, by simp [sphere], reciprocal, by simp [sphere], hp, hq, hg⟩
  · exact ⟨hc, reciprocal, by simp [sphere], finite, by simp [sphere], hp, hq, hg⟩
  · exact ⟨hc, reciprocal, by simp [sphere], reciprocal, by simp [sphere], hp, hq, hg⟩

theorem omitted {f : X → RiemannSphere} (sc : SimplyConnectedSpace X)
    (hf : HolomorphicMap S sphere f) (hi : Function.Injective f)
    (p : RiemannSphere) (hp : p ∉ range f) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M p = sphereInfty ∧
      ∃ g : X → ℂ, (∀ x, sphereFinite (g x) = mobiusMap M (f x)) ∧
        HolomorphicMap S plane g ∧ IsOpenEmbedding g ∧ IsDomain (range g) ∧
        IsSimplyConnected (range g) ∧ (range g = univ ↔ range f = {p}ᶜ) := by
  obtain ⟨M, hm, hm'⟩ := move p
  have hb := mobiusMap_bijective M hm
  let F := mobiusMap M ∘ f
  have hF : HolomorphicMap S sphere F := holomorphic_comp (mobHol hm) hf
  have hfin (x : X) : F x ∈ finite.val.source := by
    change mobiusMap M (f x) ≠ sphereInfty
    exact fun h => hp ⟨x, hb.1 (h.trans hm'.symm)⟩
  let g := finite.val ∘ F
  have he (x : X) : sphereFinite (g x) = mobiusMap M (f x) :=
    finite.val.left_inv (hfin x)
  have hg : HolomorphicMap S plane g := by
    intro x
    obtain ⟨e, he', hx⟩ := S.isAtlas.1 x
    obtain ⟨d, hd, hy⟩ := plane.isAtlas.1 (g x)
    refine ⟨(finite.val.continuousAt (hfin x)).comp (hF x).1, e, he', d, hd, hx, hy, ?_⟩
    change d ∈ ({_} : Set (ComplexChart ℂ)) at hd
    rw [mem_singleton_iff] at hd
    subst d
    exact holomorphicMapAt_chart_independent S sphere F x (hF x)
      e (subset_maximalAtlas S.isAtlas he') finite
      (subset_maximalAtlas sphere.isAtlas (by simp [sphere])) hx (hfin x)
  have ig : Function.Injective g := fun x y h =>
    hi (hb.1 ((he x).symm.trans ((congrArg sphereFinite h).trans (he y))))
  have ho := (injection S plane g hg ig).2
  have hs : SimplyConnectedSpace (range g) :=
    ho.toIsEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp sc
  refine ⟨M, hm, hm', g, he, hg, ho,
    ⟨range_nonempty _, ho.isOpen_range, isPreconnected_range ho.continuous⟩, hs, ?_⟩
  constructor
  · intro h
    apply Subset.antisymm
    · exact fun y hy hy' => hp ((show y = p from hy') ▸ hy)
    intro y hy
    have hn : mobiusMap M y ≠ sphereInfty := fun h' => hy (hb.1 (h'.trans hm'.symm))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    obtain ⟨x, hx⟩ := (range_eq_univ.mp h) z
    exact ⟨x, hb.1 ((he x).symm.trans ((congrArg sphereFinite hx).trans hz))⟩
  · intro h
    apply range_eq_univ.mpr
    intro z
    obtain ⟨y, hy⟩ := hb.2 (sphereFinite z)
    have hn : y ≠ p := by
      rintro rfl
      exact OnePoint.coe_ne_infty z (hy.symm.trans hm')
    obtain ⟨x, rfl⟩ : y ∈ range f := h.symm ▸ (show y ∈ ({p} : Set _)ᶜ from hn)
    exact ⟨x, OnePoint.coe_injective ((he x).trans hy)⟩

theorem disk_of_proper {g : X → ℂ} (hg : HolomorphicMap S plane g)
    (hi : Function.Injective g) (hd : IsDomain (range g))
    (hs : IsSimplyConnected (range g)) (hn : range g ≠ univ) :
    ∃ e, Biholomorphism S disk e := by
  obtain ⟨a, ha⟩ := hd.1
  obtain ⟨F, ⟨⟨G, hF, _, hm, hm', hl, hr⟩, _⟩, _⟩ :=
    normalizedRiemannMapping _ hd hs hn a ha
  let k : X → Metric.ball (0 : ℂ) 1 := fun x => ⟨F (g x), hm (mem_range_self x)⟩
  apply biholomorphic_of_bijective (f := k)
  · intro x
    obtain ⟨hc, e, he, d, hd', hx, _, h⟩ := hg x
    change d ∈ ({_} : Set (ComplexChart ℂ)) at hd'
    rw [mem_singleton_iff] at hd'
    subst d
    have hk : ContinuousAt k x :=
      by rw [ContinuousAt, tendsto_subtype_rng]; exact (hF.2 _ (mem_range_self x)).continuousAt.comp hc
    refine ⟨hk, e, he, planeChart _ diskDomain, by rw [disk, planeDomain_atlas]; exact rfl,
      hx, by rw [planeChart_source]; trivial, ?_⟩
    change HolomorphicGermAt (fun z => g (e.val.symm z)) (e.val x) at h
    have hf : HolomorphicGermAt F (g (e.val.symm (e.val x))) :=
      ⟨_, mem_range_self _, hF⟩
    exact HolomorphicGermAt.comp (f := fun z => g (e.val.symm z)) (g := F) hf h
  · constructor
    · intro x y he
      apply hi
      exact hl.injOn (mem_range_self x) (mem_range_self y) (congrArg Subtype.val he)
    · intro z
      obtain ⟨x, hx⟩ := hm' z.property
      refine ⟨x, Subtype.ext ?_⟩
      change F (g x) = z.val
      rw [hx, hr z.property]

theorem recognition : Specs.FourVolumeAnalysis.AN04.D04_03.recognition := by
  intro X _ S f sc h hi
  have hf := h.elim id (meromorphic S f)
  refine ⟨?_, omitted sc hf hi⟩
  by_cases hs : Function.Surjective f
  · have ha := biholomorphic_of_bijective hf ⟨hi, hs⟩
    exact Or.inl ⟨hs, ha, exclude Models.spherePlane ha, exclude Models.sphereDisk ha⟩
  right
  obtain ⟨p, hp⟩ : ∃ p, p ∉ range f := by
    by_contra! h
    exact hs h
  obtain ⟨_, _, _, g, _, hg, ho, hd, hc, he⟩ := omitted sc hf hi p hp
  by_cases hu : range g = univ
  · have hb := biholomorphic_of_bijective hg ⟨ho.injective, range_eq_univ.mp hu⟩
    exact Or.inl ⟨⟨p, he.mp hu⟩, hb, fun ha => exclude Models.spherePlane ha hb,
      exclude Models.planeDisk hb⟩
  have hdisk := disk_of_proper hg ho.injective hd hc hu
  refine Or.inr ⟨?_, hdisk, fun ha => exclude Models.sphereDisk ha hdisk,
    fun hb => exclude Models.planeDisk hb hdisk⟩
  by_contra! h
  apply hu
  apply he.mpr
  ext q
  constructor
  · intro hq heq
    exact hp ((show q = p from heq) ▸ hq)
  · intro hq
    exact h p q (Ne.symm hq) hp

end FourVolumeAnalysis.AN04.D04_03
