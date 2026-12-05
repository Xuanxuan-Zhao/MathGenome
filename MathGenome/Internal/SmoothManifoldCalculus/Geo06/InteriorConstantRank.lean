import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorConstantRank
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.MultivariableAnalysis.D04.C04.SubmersionImmersion
import MathGenome.Internal.MultivariableAnalysis.D04.C04.ImplicitFunction

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
namespace Geo06.InteriorConstantRank

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.InteriorConstantRank
open Specs.Geo06.ManifoldMapClasses (chart_invariantsType rankAtValue IsImmersionAtValue
  IsSubmersionAtValue)
open Set Filter
open scoped Topology ContDiff
universe u v

private noncomputable def toL2 (m : ℕ) : Euclidean m ≃L[ℝ] E m :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm

private noncomputable def interiorChart {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (e : ModelChart m a M) :
    OpenPartialHomeomorph M (E m) :=
  (_root_.SmoothManifolds.InteriorInverse.ambientChart e).transHomeomorph (toL2 m).toHomeomorph

private theorem compatibleCoordinates {m : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (r : ℕ∞) (e : ModelChart m a M)
    (Φ : OpenPartialHomeomorph (E m) (E m))
    (hΦ : ContDiffOn ℝ r Φ Φ.source) (hΦi : ContDiffOn ℝ r Φ.symm Φ.target) :
    CompatibleCoordinates r e ((interiorChart e).trans Φ) := by
  let A := (toL2 m).toHomeomorph.transOpenPartialHomeomorph Φ
  refine ⟨A, hΦ.comp (toL2 m).contDiff.contDiffOn (fun _ hx => hx),
    (toL2 m).symm.contDiff.comp_contDiffOn hΦi,
    fun _ hx => hx.1, fun _ hx => ⟨hx.2, rfl⟩, fun _ hz => hz.1, ?_⟩
  intro z hz
  change (_root_.SmoothManifolds.InteriorInverse.ambientChart e)
    ((_root_.SmoothManifolds.InteriorInverse.ambientChart e).symm ((toL2 m).symm (Φ.symm z))) = _
  exact (_root_.SmoothManifolds.InteriorInverse.ambientChart e).right_inv hz.2

section Representatives

variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

/-- One open Euclidean representative and the correspondence of its Jacobian
with the full chart differential throughout its domain. -/
private structure Representative (r : ℕ∞) (e : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (p : M) where
  domain : Set (E m)
  isOpen : IsOpen domain
  point_mem : interiorChart e p ∈ domain
  map : E m → E n
  regular : ContDiffOn ℝ r map domain
  source_mem : p ∈ (interiorChart e).source
  target_mem : f p ∈ (interiorChart d).source
  agrees : ∀ z ∈ domain, z ∈ (interiorChart e).target ∧
    f ((interiorChart e).symm z) ∈ (interiorChart d).source ∧
    map z = interiorChart d (f ((interiorChart e).symm z))
  invariants : ∀ x ∈ (interiorChart e).source, interiorChart e x ∈ domain →
    let L := chartDerivative e d f x
    let J := fderiv ℝ map (interiorChart e x)
    Module.finrank ℝ (LinearMap.range L.toLinearMap) =
      Module.finrank ℝ (LinearMap.range J.toLinearMap) ∧
    (Function.Injective L ↔ Function.Injective J) ∧
    (Function.Surjective L ↔ Function.Surjective J)

private theorem exists_representative (r : ℕ∞) (hr : (1 : ℕ∞ω) ≤ r)
    (e : ModelChart m a M) (d : ModelChart n b N) (f : M → N) (p : M)
    (hp : p ∈ (interiorChart e).source) (hfp : f p ∈ (interiorChart d).source)
    (hf : ContinuousAt f p) (hchart : ChartContDiffAt r e d f p) :
    Nonempty (Representative r e d f p) := by
  let C := interiorChart e
  let D := interiorChart d
  obtain ⟨O, hO, hpO, F, hF, heq⟩ := hchart
  obtain ⟨V, hsub, hV, hpV⟩ := mem_nhds_iff.mp
    (heq.and (hf.preimage_mem_nhds (D.open_source.mem_nhds hfp)))
  let U := (C.target ∩ C.symm ⁻¹' V) ∩ (toL2 m).symm ⁻¹' O
  have hU : IsOpen U := (C.symm.isOpen_inter_preimage hV).inter
    (hO.preimage (toL2 m).symm.continuous)
  have hpU : C p ∈ U := by
    refine ⟨⟨C.map_source hp, ?_⟩, ?_⟩
    · change C.symm (C p) ∈ V
      rwa [C.left_inv hp]
    · change (toL2 m).symm (toL2 m (e p).val) ∈ O
      rwa [ContinuousLinearEquiv.symm_apply_apply]
  let g : E m → E n := fun z => toL2 n (F ((toL2 m).symm z))
  have hg : ContDiffOn ℝ r g U := (toL2 n).contDiff.comp_contDiffOn
    (hF.comp (toL2 m).symm.contDiff.contDiffOn (fun _ hz => hz.2))
  refine ⟨⟨U, hU, hpU, g, hg, hp, hfp, ?_, ?_⟩⟩
  · intro z hz
    refine ⟨hz.1.1, (hsub hz.1.2).2, ?_⟩
    have he : g (C (C.symm z)) = D (f (C.symm z)) := by
      change toL2 n (F ((toL2 m).symm (toL2 m (e (C.symm z)).val))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (toL2 n) (hsub hz.1.2).1
    rwa [C.right_inv hz.1.1] at he
  · intro x hx hxU
    have hxV : x ∈ V := by
      have h : C.symm (C x) ∈ V := hxU.1.2
      rwa [C.left_inv hx] at h
    have hxO : (e x).val ∈ O := by
      have h : (toL2 m).symm (toL2 m (e x).val) ∈ O := hxU.2
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
    have hr0 : (r : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
    have hFx := ((hF.contDiffAt (hO.mem_nhds hxO)).differentiableAt hr0).hasFDerivAt
    have hEq : (fun y => F (e y).val) =ᶠ[𝓝 x] (fun y => (d (f y)).val) := by
      filter_upwards [hV.mem_nhds hxV] with y hy
      exact (hsub hy).1
    have hL : chartDerivative e d f x = fderiv ℝ F (e x).val :=
      _root_.SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ x hx.1 _ ⟨F, hFx, hEq⟩
    have hFx' : HasFDerivAt F (fderiv ℝ F (e x).val) ((toL2 m).symm (C x)) := by
      change HasFDerivAt F _ ((toL2 m).symm (toL2 m (e x).val))
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    have hJ : HasFDerivAt g
        ((toL2 n).toContinuousLinearMap.comp
          ((fderiv ℝ F (e x).val).comp (toL2 m).symm.toContinuousLinearMap)) (C x) :=
      (toL2 n).hasFDerivAt.comp (C x) (hFx'.comp (C x) (toL2 m).symm.hasFDerivAt)
    exact _root_.SmoothManifolds.MapClasses.linear_invariants (toL2 m).toLinearEquiv (toL2 n).toLinearEquiv
      (chartDerivative e d f x).toLinearMap (fderiv ℝ g (C x)).toLinearMap (by
        intro z
        rw [hL, hJ.fderiv]
        simp)

private theorem chart_near (e : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (p : M) (hp : p ∈ e.source) (hfp : f p ∈ d.source)
    (hf : ContinuousAt f p) :
    ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ f x ∈ d.source :=
  inter_mem (e.open_source.mem_nhds hp) (hf.preimage_mem_nhds (d.open_source.mem_nhds hfp))

private theorem Representative.eventually_maps {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M}
    (R : Representative r e d f p) :
    ∀ᶠ x in 𝓝 p, x ∈ (interiorChart e).source ∧ interiorChart e x ∈ R.domain :=
  inter_mem ((interiorChart e).open_source.mem_nhds R.source_mem)
    (((interiorChart e).continuousAt R.source_mem).preimage_mem_nhds
      (R.isOpen.mem_nhds R.point_mem))

private theorem Representative.transport {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M} (R : Representative r e d f p) (k : ℕ)
    (hn : Specs.D04.C04.ConstantRank.RankNormalForm r R.domain R.map (interiorChart e p) k) :
    ∃ c t, RankCoordinates r e d f p k c t := by
  let C := interiorChart e
  let D := interiorChart d
  obtain ⟨Φ, Ψ, ha, hsub, hΦa, hfa, hΨa, hΦ, hΦi, hΨ, hΨi, hmap, heq⟩ := hn
  have hdata (x : M) (hx : x ∈ C.source) (hxu : C x ∈ R.domain) :
      f x ∈ D.source ∧ R.map (C x) = D (f x) := by
    have h := (R.agrees (C x) hxu).2
    change f (C.symm (C x)) ∈ D.source ∧ R.map (C x) = D (f (C.symm (C x))) at h
    rwa [C.left_inv hx] at h
  have hpdata := hdata p R.source_mem (hsub ha)
  refine ⟨C.trans Φ, D.trans Ψ, compatibleCoordinates r e Φ hΦ hΦi,
    compatibleCoordinates r d Ψ hΨ hΨi, ⟨R.source_mem, ha⟩, hΦa,
    ⟨R.target_mem, ?_⟩, ?_, ?_, ?_⟩
  · change D (f p) ∈ Ψ.source
    rwa [← hpdata.2]
  · change Ψ (D (f p)) = 0
    rw [← hpdata.2, hΨa]
  · intro x hx
    have h := hdata x hx.1 (hsub hx.2)
    refine ⟨h.1, ?_⟩
    change D (f x) ∈ Ψ.source
    rw [← h.2]
    exact hmap hx.2
  · intro z hz
    change Ψ (D (f (C.symm (Φ.symm z)))) = _
    rw [← (R.agrees (Φ.symm z) (hsub (Φ.map_target hz.1))).2.2, heq z hz.1]

private theorem Representative.constantRank {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M} (R : Representative r e d f p)
    (hr : (1 : ℕ∞ω) ≤ r) (k : ℕ)
    (hk : ∀ᶠ x in 𝓝 p, Module.finrank ℝ (LinearMap.range
        (chartDerivative e d f x).toLinearMap) = k) :
    k ≤ min m n ∧ ∃ c t, RankCoordinates r e d f p k c t := by
  let C := interiorChart e
  have hkn : Specs.D04.C04.ConstantRank.NeighborhoodRank R.map (C p) k := by
    have hpre := (C.symm.continuousAt (C.map_source R.source_mem)).preimage_mem_nhds
      (show {x | Module.finrank ℝ (LinearMap.range (chartDerivative e d f x).toLinearMap) =
        k} ∈ 𝓝 (C.symm (C p)) from by rwa [C.left_inv R.source_mem])
    filter_upwards [R.isOpen.mem_nhds R.point_mem, hpre] with z hz hzr
    have ht := (R.agrees z hz).1
    have hz' := C.right_inv ht
    have hi := (R.invariants (C.symm z) (C.map_target ht) (hz'.symm ▸ hz)).1
    rw [hz'] at hi
    exact hi.symm.trans hzr
  exact ⟨(D04.constant_rank_bounds R.map (C p) k hkn).2,
    R.transport k (D04.ConstantRank.rankNormalForm r hr R.domain R.isOpen R.map
      R.regular (C p) R.point_mem k hkn)⟩

private theorem Representative.immersion {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M} (R : Representative r e d f p)
    (hr : (1 : ℕ∞ω) ≤ r) (hp : Function.Injective (chartDerivative e d f p)) :
    m ≤ n ∧ (∃ c t, RankCoordinates r e d f p m c t) ∧
    ∀ᶠ x in 𝓝 p, Function.Injective (chartDerivative e d f x) ∧
      Module.finrank ℝ (LinearMap.range (chartDerivative e d f x).toLinearMap) = m := by
  let C := interiorChart e
  have hi : D04.ImmersionAt R.map (C p) :=
    (R.invariants p R.source_mem R.point_mem).2.1.mp hp
  obtain ⟨hmn, hn, hpersist⟩ := D04.SubmersionImmersion.immersion_normal_form r
    hr R.domain R.isOpen R.map R.regular (C p) R.point_mem hi
  refine ⟨hmn, R.transport m hn, ?_⟩
  filter_upwards [R.eventually_maps,
    (C.continuousAt R.source_mem).preimage_mem_nhds hpersist] with x hx hi
  have hc := R.invariants x hx.1 hx.2
  exact ⟨hc.2.1.mpr hi, hc.1.trans (D04.SubmersionImmersion.rank_of_immersion R.map _ hi)⟩

private theorem RankCoordinates.levelSlice {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M}
    {c : OpenPartialHomeomorph M (E m)} {t : OpenPartialHomeomorph N (E n)}
    (h : RankCoordinates r e d f p n c t) (hnm : n ≤ m) : LevelSlice n f p c := by
  obtain ⟨_, _, _, _, hfp, hzero, hmaps, hform⟩ := h
  intro z hz
  have hproj : f (c.symm z) = f p ↔ normalProjection m n n z = 0 := by
    rw [← hform z hz, ← hzero]
    exact ⟨congrArg t, t.injOn (hmaps (c.map_target hz)) hfp⟩
  rw [hproj]
  constructor
  · intro heq j hj
    have hcoord := congrArg (fun w : E n => w ⟨j.val, hj⟩) heq
    simpa [Specs.D04.C04.ConstantRank.normalProjection, hj, j.isLt] using hcoord
  · intro h
    ext j
    have hj : j.val < m := lt_of_lt_of_le j.isLt hnm
    simpa [Specs.D04.C04.ConstantRank.normalProjection, j.isLt, hj] using h ⟨j.val, hj⟩ j.isLt

private theorem Representative.submersion {r : ℕ∞} {e : ModelChart m a M}
    {d : ModelChart n b N} {f : M → N} {p : M} (R : Representative r e d f p)
    (hr : (1 : ℕ∞ω) ≤ r) (hp : Function.Surjective (chartDerivative e d f p)) :
    n ≤ m ∧ (∃ c t, RankCoordinates r e d f p n c t ∧ LevelSlice n f p c) ∧
    ∀ᶠ x in 𝓝 p, Function.Surjective (chartDerivative e d f x) ∧
      Module.finrank ℝ (LinearMap.range (chartDerivative e d f x).toLinearMap) = n := by
  let C := interiorChart e
  have hi : D04.SubmersionAt R.map (C p) :=
    (R.invariants p R.source_mem R.point_mem).2.2.mp hp
  obtain ⟨hnm, hn, hpersist⟩ := D04.SubmersionImmersion.submersion_normal_form r
    hr R.domain R.isOpen R.map R.regular (C p) R.point_mem hi
  obtain ⟨c, t, hcoord⟩ := R.transport n hn
  refine ⟨hnm, ⟨c, t, hcoord, RankCoordinates.levelSlice hcoord hnm⟩, ?_⟩
  filter_upwards [R.eventually_maps,
    (C.continuousAt R.source_mem).preimage_mem_nhds hpersist] with x hx hi
  have hc := R.invariants x hx.1 hx.2
  exact ⟨hc.2.2.mpr hi, hc.1.trans (D04.SubmersionImmersion.rank_of_submersion R.map _ hi)⟩

end Representatives

theorem mixed_interior_constant_rank_conditional : mixed_interior_constant_rankType.{u,v} := by
  intro m n M N _ _ r hr A B _ _ f hf p e d he hd hp hfp hei hdi k hk
  obtain ⟨R⟩ := exists_representative r (by exact_mod_cast hr) e.2 d.2 f p
    ⟨hp, hei⟩ ⟨hfp, hdi⟩ (hf p).1 ((hf p).2 e he d hd hp hfp)
  exact R.constantRank (by exact_mod_cast hr) k hk

theorem mixed_interior_immersion_conditional : mixed_interior_immersionType.{u,v} := by
  intro m n M N _ _ r hr A B _ _ f hf p e d he hd hp hfp hei hdi hi
  obtain ⟨R⟩ := exists_representative r (by exact_mod_cast hr) e.2 d.2 f p
    ⟨hp, hei⟩ ⟨hfp, hdi⟩ (hf p).1 ((hf p).2 e he d hd hp hfp)
  exact R.immersion (by exact_mod_cast hr) hi

theorem mixed_interior_submersion_conditional : mixed_interior_submersionType.{u,v} := by
  intro m n M N _ _ r hr A B _ _ f hf p e d he hd hp hfp hei hdi hi
  obtain ⟨R⟩ := exists_representative r (by exact_mod_cast hr) e.2 d.2 f p
    ⟨hp, hei⟩ ⟨hfp, hdi⟩ (hf p).1 ((hf p).2 e he d hd hp hfp)
  exact R.submersion (by exact_mod_cast hr) hi

section Uniform

variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

private theorem atlas_one {r : ℕ∞} (hr : (1 : ℕ∞ω) ≤ r)
    {A : Set (ModelChart m a M)} (hA : IsContDiffAtlas r A) : IsContDiffAtlas 1 A := by
  have lower {g : ModelSpace m a → ModelSpace m a} {s : Set (ModelSpace m a)}
      (h : ContDiffOnModel r g s) : ContDiffOnModel 1 g s := by
    intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := h x hx
    exact ⟨U, hU, hxU, F, hF.of_le hr, heq⟩
  exact ⟨hA.1, fun e he d hd => ⟨lower (hA.2 e he d hd).1, lower (hA.2 e he d hd).2⟩⟩

private theorem map_one {r : ℕ∞} (hr : (1 : ℕ∞ω) ≤ r)
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
    {f : M → N} (hf : ManifoldContDiff r A B f) : ManifoldContDiff 1 A B f := by
  intro x
  refine ⟨(hf x).1, fun e he d hd hx hfx => ?_⟩
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := (hf x).2 e he d hd hx hfx
  exact ⟨U, hU, hxU, F, hF.of_le hr, heq⟩

end Uniform

theorem interior_constant_rank_conditional
    (invariants : chart_invariantsType.{u,v}) : interior_constant_rankType.{u,v} := by
  intro m n a b M N _ _ r hr A B hA hB f hf p hpi hfpi k hk
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  obtain ⟨_, ⟨e, he, rfl⟩, hp, hei⟩ := hpi
  obtain ⟨_, ⟨d, hd, rfl⟩, hfp, hdi⟩ := hfpi
  obtain ⟨R⟩ := exists_representative r hr' e d f p ⟨hp, hei⟩ ⟨hfp, hdi⟩
    (hf p).1 ((hf p).2 e he d hd hp hfp)
  have hA1 := atlas_one hr' hA
  have hB1 := atlas_one hr' hB
  have hf1 := map_one hr' hf
  have hk' : ∀ᶠ x in 𝓝 p, Module.finrank ℝ (LinearMap.range
      (chartDerivative e d f x).toLinearMap) = k := by
    filter_upwards [chart_near e d f p hp hfp (hf p).1, hk] with x hx h
    exact (invariants hA1 hB1 f x (hf1 x) e d he hd hx.1 hx.2).1.symm.trans h
  obtain ⟨hbound, c, t, hcoord⟩ := R.constantRank hr' k hk'
  exact ⟨hbound, e, he, d, hd, c, t, hcoord⟩

theorem interior_immersion_conditional
    (invariants : chart_invariantsType.{u,v}) : interior_immersionType.{u,v} := by
  intro m n a b M N _ _ r hr A B hA hB f hf p hpi hfpi hi
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  obtain ⟨_, ⟨e, he, rfl⟩, hp, hei⟩ := hpi
  obtain ⟨_, ⟨d, hd, rfl⟩, hfp, hdi⟩ := hfpi
  obtain ⟨R⟩ := exists_representative r hr' e d f p ⟨hp, hei⟩ ⟨hfp, hdi⟩
    (hf p).1 ((hf p).2 e he d hd hp hfp)
  have hA1 := atlas_one hr' hA
  have hB1 := atlas_one hr' hB
  have hf1 := map_one hr' hf
  have hi' := (invariants hA1 hB1 f p (hf1 p) e d he hd hp hfp).2.1.mp hi
  obtain ⟨hbound, ⟨c, t, hcoord⟩, hpersist⟩ := R.immersion hr' hi'
  refine ⟨hbound, ⟨e, he, d, hd, c, t, hcoord⟩, ?_⟩
  filter_upwards [chart_near e d f p hp hfp (hf p).1, hpersist] with x hx h
  have hInv := invariants hA1 hB1 f x (hf1 x) e d he hd hx.1 hx.2
  exact ⟨hInv.2.1.mpr h.1, hInv.1.trans h.2⟩

theorem interior_submersion_conditional
    (invariants : chart_invariantsType.{u,v}) : interior_submersionType.{u,v} := by
  intro m n a b M N _ _ r hr A B hA hB f hf p hpi hfpi hi
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  obtain ⟨_, ⟨e, he, rfl⟩, hp, hei⟩ := hpi
  obtain ⟨_, ⟨d, hd, rfl⟩, hfp, hdi⟩ := hfpi
  obtain ⟨R⟩ := exists_representative r hr' e d f p ⟨hp, hei⟩ ⟨hfp, hdi⟩
    (hf p).1 ((hf p).2 e he d hd hp hfp)
  have hA1 := atlas_one hr' hA
  have hB1 := atlas_one hr' hB
  have hf1 := map_one hr' hf
  have hi' := (invariants hA1 hB1 f p (hf1 p) e d he hd hp hfp).2.2.mp hi
  obtain ⟨hbound, ⟨c, t, hcoord, hslice⟩, hpersist⟩ := R.submersion hr' hi'
  refine ⟨hbound, ⟨e, he, d, hd, c, t, hcoord, hslice⟩, ?_⟩
  filter_upwards [chart_near e d f p hp hfp (hf p).1, hpersist] with x hx h
  have hInv := invariants hA1 hB1 f x (hf1 x) e d he hd hx.1 hx.2
  exact ⟨hInv.2.2.mpr h.1, hInv.1.trans h.2⟩

theorem implicit_graph_conditional : implicit_graphType := by
  intro s t r hr W G a b c hW hab hG hc hminor
  let L := (fderiv ℝ G (a, b)).comp (ContinuousLinearMap.inr ℝ (E s) (E t))
  have hInv : (Specs.D04.C04.ImplicitFunction.Model.solvedDerivative G (a, b)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hminor).toContinuousLinearEquiv, rfl⟩
  rcases eq_or_ne r ⊤ with rfl | hrfin
  · obtain ⟨U, V, g, hg, hreg⟩ := D04.implicit_function_smooth W G a b c
      hW ((D04.smoothOn_iff_contDiffOn W G hW).mpr hG) hab hc hInv
    obtain ⟨hU, hV, ha, hb, hsub, hmaps, hga, heq, _, _⟩ := hg
    exact ⟨U, V, g, hU, hV, ha, hb, hsub,
      (D04.smoothOn_iff_contDiffOn U g hU).mp hreg, hmaps, hga, heq⟩
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hrfin
    obtain ⟨U, V, g, hg, hreg⟩ := D04.implicit_function_finite r W G a b c
      (ENat.natCast_le_natCast.mp hr) hW ((D04.crOn_iff_contDiffOn r W G hW).mpr hG) hab hc hInv
    obtain ⟨hU, hV, ha, hb, hsub, hmaps, hga, heq, _, _⟩ := hg
    exact ⟨U, V, g, hU, hV, ha, hb, hsub,
      (D04.crOn_iff_contDiffOn r U g hU).mp hreg, hmaps, hga, heq⟩

end Geo06.InteriorConstantRank

universe v8_closure_8c53083f056c3d9e_u0 v8_closure_8c53083f056c3d9e_u1
theorem _root_.«Geo06».«InteriorConstantRank».«implicit_graph» : _root_.«Specs».«Geo06».«InteriorConstantRank».«implicit_graphType» :=
  @_root_.«Geo06».«InteriorConstantRank».«implicit_graph_conditional»
theorem _root_.«Geo06».«InteriorConstantRank».«interior_constant_rank» : _root_.«Specs».«Geo06».«InteriorConstantRank».«interior_constant_rankType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«interior_constant_rank_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} (@_root_.«Geo06».«ManifoldMapClasses».«chart_invariants».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1})
theorem _root_.«Geo06».«InteriorConstantRank».«interior_immersion» : _root_.«Specs».«Geo06».«InteriorConstantRank».«interior_immersionType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«interior_immersion_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} (@_root_.«Geo06».«ManifoldMapClasses».«chart_invariants».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1})
theorem _root_.«Geo06».«InteriorConstantRank».«interior_submersion» : _root_.«Specs».«Geo06».«InteriorConstantRank».«interior_submersionType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«interior_submersion_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} (@_root_.«Geo06».«ManifoldMapClasses».«chart_invariants».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1})
theorem _root_.«Geo06».«InteriorConstantRank».«mixed_interior_constant_rank» : _root_.«Specs».«Geo06».«InteriorConstantRank».«mixed_interior_constant_rankType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«mixed_interior_constant_rank_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1}
theorem _root_.«Geo06».«InteriorConstantRank».«mixed_interior_immersion» : _root_.«Specs».«Geo06».«InteriorConstantRank».«mixed_interior_immersionType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«mixed_interior_immersion_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1}
theorem _root_.«Geo06».«InteriorConstantRank».«mixed_interior_submersion» : _root_.«Specs».«Geo06».«InteriorConstantRank».«mixed_interior_submersionType».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1} :=
  @_root_.«Geo06».«InteriorConstantRank».«mixed_interior_submersion_conditional».{v8_closure_8c53083f056c3d9e_u0, v8_closure_8c53083f056c3d9e_u1}
