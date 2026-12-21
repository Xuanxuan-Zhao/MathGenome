import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LiftedGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.UniversalCover
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold
open Set Function

namespace GeoEleven.D02

open private coveringCharts from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LiftedGroup

section Charts

variable {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [TopologicalSpace C] [ChartedSpace E G]
  {p : C → G} (hp : IsCoveringMap p)

private noncomputable def coveringSheet (x : C) : OpenPartialHomeomorph C G :=
  (hp.isLocalHomeomorph x).choose

private theorem coveringSheet_apply (x y : C) : coveringSheet hp x y = p y :=
  (congrFun (hp.isLocalHomeomorph x).choose_spec.2 y).symm

private theorem coveringCharts_isManifold [IsManifold 𝓘(ℝ, E) ∞ G] :
    let := coveringCharts (E := E) hp
    IsManifold 𝓘(ℝ, E) ∞ C := by
  let := coveringCharts (E := E) hp
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  let a := chartAt E (p x)
  let b := chartAt E (p y)
  let A := (coveringSheet hp x).trans a
  let B := (coveringSheet hp y).trans b
  change ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ A.symm.trans B ∘ 𝓘(ℝ, E).symm)
    (𝓘(ℝ, E).symm ⁻¹' (A.symm.trans B).source ∩ range 𝓘(ℝ, E))
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
    preimage_id, range_id, inter_univ]
  have smooth := (mem_groupoid_of_pregroupoid.mpr
    (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (p x)) (IsManifold.chart_mem_maximalAtlas (p y)))).1
  change ContDiffOn ℝ ∞ (𝓘(ℝ, E) ∘ a.symm.trans b ∘ 𝓘(ℝ, E).symm)
    (𝓘(ℝ, E).symm ⁻¹' (a.symm.trans b).source ∩ range 𝓘(ℝ, E)) at smooth
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
    preimage_id, range_id, inter_univ] at smooth
  have aux (z : E) (hz : z ∈ (A.symm.trans B).source) :
      z ∈ a.target ∧ a.symm z = p (A.symm z) ∧ p (A.symm z) ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
    obtain ⟨hzA, hzB⟩ := hz
    change A.symm z ∈ B.source at hzB
    have hA : A.symm z ∈ A.source := A.map_target hzA
    have hAt : p (A.symm z) ∈ a.source := by
      simpa [A, OpenPartialHomeomorph.trans_source, coveringSheet_apply] using hA.2
    have heq : a (p (A.symm z)) = z := by
      simpa only [A, OpenPartialHomeomorph.trans_apply, coveringSheet_apply] using A.right_inv hzA
    refine ⟨heq ▸ a.map_source hAt, ?_, ?_⟩
    · exact (congrArg a.symm heq.symm).trans (a.left_inv hAt)
    · have hb : coveringSheet hp y (A.symm z) ∈ b.source := hzB.2
      simpa only [coveringSheet_apply] using hb
  refine (smooth.mono (fun z hz => ?_)).congr (fun z hz => ?_)
  · obtain ⟨ht, hEq, hs⟩ := aux z hz
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨ht, by simpa only [mem_preimage, hEq] using hs⟩
  · simp only [OpenPartialHomeomorph.trans_apply, B, coveringSheet_apply, (aux z hz).2.1]

private theorem coveringCharts_isLocalDiffeomorph [IsManifold 𝓘(ℝ, E) ∞ G] :
    let := coveringCharts (E := E) hp
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p := by
  let := coveringCharts (E := E) hp
  let := coveringCharts_isManifold (E := E) hp
  change IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p
  intro x
  let A := chartAt E x
  let a := chartAt E (p x)
  let s := A.trans a.symm
  have hA : A = (coveringSheet hp x).trans a := rfl
  have heq : EqOn p s s.source := by
    intro y hy
    have hyA : y ∈ A.source := hy.1
    have hya : p y ∈ a.source := by
      rw [hA, OpenPartialHomeomorph.trans_source] at hyA
      simpa only [mem_preimage, coveringSheet_apply] using hyA.2
    simp [s, hA, OpenPartialHomeomorph.trans_apply, coveringSheet_apply, a.left_inv hya]
  refine ⟨{ toPartialEquiv := s.toPartialEquiv
            open_source := s.open_source
            open_target := s.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, heq⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := p x)).comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)).mono inter_subset_left) inter_subset_right
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := p x)).mono inter_subset_left) inter_subset_right
  · refine ⟨mem_chart_source E x, ?_⟩
    change A x ∈ a.target
    rw [hA, OpenPartialHomeomorph.trans_apply, coveringSheet_apply]
    exact a.map_source (mem_chart_source E (p x))

end Charts

section LocalInverse

variable {E F H M N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [sourceCharts : ChartedSpace H M]
  [TopologicalSpace N] [targetCharts : ChartedSpace E N]
  [TopologicalSpace P] [ChartedSpace E P]
  {f : M → N} {p : N → P}

/-- A continuous map into a local diffeomorphism's domain is smooth when its projection is smooth. -/
private theorem contMDiff_of_lift (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p)
    (hf : Continuous f) (hpf : ContMDiff I 𝓘(ℝ, E) ∞ (p ∘ f)) :
    ContMDiff I 𝓘(ℝ, E) ∞ f := by
  intro x
  let h := hp (f x)
  have hlocal := h.contMDiffAt_localInverse.comp x (hpf x)
  apply hlocal.congr_of_eventuallyEq
  exact (h.localInverse_eventuallyEq_left.comp_tendsto hf.continuousAt).symm

end LocalInverse

section Cover

variable {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] [TopologicalSpace G] [Group C] [Group G]

private theorem discrete_central_kernel [IsTopologicalGroup C] [PreconnectedSpace C]
    (f : C →* G) (hf : IsCoveringMap f) :
    DiscreteTopology f.ker ∧ f.ker ≤ Subgroup.center C := by
  have hd : DiscreteTopology (f.ker : Set C) :=
    (hf 1).discreteTopology_fiber
  let := hd
  refine ⟨hd, ?_⟩
  intro k hk
  let c : C → f.ker := fun x => ⟨x * k * x⁻¹, by
    simp [MonoidHom.mem_ker.mp hk]⟩
  have hc : Continuous c :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  rw [Subgroup.mem_center_iff]
  intro x
  have heq := congrArg Subtype.val
    (PreconnectedSpace.constant (inferInstance : PreconnectedSpace C) hc (x := x) (y := 1))
  change x * k * x⁻¹ = 1 * k * (1 : C)⁻¹ at heq
  simpa using congrArg (· * x) heq

end Cover

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

theorem exists_universalCoverLieGroup : GeoElevenSpecs.D02.Expected.exists_universalCoverLieGroup := by
  intro E G C _ _ _ _ _ _ _ _ _ _ _ _ p e h
  obtain ⟨law, hlaw, -⟩ := existsUnique_liftedGroup (E := E) p e h
  obtain ⟨hT, hCount, -⟩ := liftedGroupTopology (E := E) p e h
  let : T2Space C := hT
  let : SecondCountableTopology C := hCount
  let : SimplyConnectedSpace C := h.2
  let := law
  let : IsTopologicalGroup C := hlaw.1
  have hp := h.1.1
  let charts := coveringCharts (E := E) hp
  let := charts
  let hm := coveringCharts_isManifold (E := E) hp
  have hloc := coveringCharts_isLocalDiffeomorph (E := E) hp
  let f : C →* G :=
    { toFun := p
      map_one' := (congrArg p hlaw.2.1).trans h.1.2.2
      map_mul' := hlaw.2.2 }
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f : C → G) := hloc.contMDiff
  have hLie : LieGroup 𝓘(ℝ, E) ∞ C := by
    refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
    · apply contMDiff_of_lift hloc continuous_mul
      change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : C × C => f (z.1 * z.2))
      simp_rw [map_mul]
      exact (hf.comp contMDiff_fst).mul (hf.comp contMDiff_snd)
    · apply contMDiff_of_lift hloc continuous_inv
      change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : C => f x⁻¹)
      simp_rw [map_inv]
      exact hf.inv
  let := hLie
  obtain ⟨hd, hc⟩ := discrete_central_kernel f hp
  refine ⟨hT, hCount, law, charts, hlaw, hm, hLie, f, rfl, hloc, hd, hc, ?_⟩
  let D := GeoEleven.lieHomDifferential f hf
  let A := (hloc (1 : C)).mfderivToContinuousLinearEquiv (by simp)
  have hA : ∀ v, D v = (tangentSpaceCast 𝓘(ℝ, E) (f 1) 1) (A v) := by
    intro v
    change GeoEleven.groupHomDifferential f v = _
    rw [GeoEleven.groupHomDifferential_apply]
    rfl
  refine ⟨LieEquiv.ofBijective D ?_, fun _ => rfl⟩
  simpa only [show (D : _ → _) = (tangentSpaceCast 𝓘(ℝ, E) (f 1) 1) ∘ A from funext hA] using
    (tangentSpaceCast 𝓘(ℝ, E) (f 1) 1).bijective.comp A.bijective

private theorem smoothIdentity_of_localDiffeomorph
    {E G C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [t : TopologicalSpace C]
    {c d : ChartedSpace E C} {p : C → G}
    (hc : letI := c; IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p)
    (hd : letI := d; IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) :
    GeoEleven.SameSmoothStructure 𝓘(ℝ, E) 𝓘(ℝ, E) C c d := by
  have hcs : letI := c; ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p := by
    let := c
    exact hc.contMDiff
  have hds : letI := d; ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p := by
    let := d
    exact hd.contMDiff
  refine ⟨@Diffeomorph.mk ℝ _ E _ _ E _ _ E _ E _ 𝓘(ℝ, E) 𝓘(ℝ, E) C t c C t d ∞
    (Equiv.refl C) ?_ ?_, fun _ => rfl⟩
  · exact contMDiff_of_lift (sourceCharts := c) (targetCharts := d) (f := id)
      hd continuous_id hcs
  · exact contMDiff_of_lift (sourceCharts := d) (targetCharts := c) (f := id)
      hc continuous_id hds

theorem unique_universalCoverLieGroup : GeoElevenSpecs.D02.Expected.unique_universalCoverLieGroup := by
  intro E G C _ _ _ _ _ _ _ _ _ _ _ _ p e h law₁ law₂ charts₁ charts₂ hl₁ hl₂ hc hd
  obtain ⟨law, -, hUnique⟩ := existsUnique_liftedGroup (E := E) p e h
  exact ⟨(hUnique law₁ hl₁).trans (hUnique law₂ hl₂).symm,
    smoothIdentity_of_localDiffeomorph (E := E) (p := p) hc hd⟩

end GeoEleven.D02
