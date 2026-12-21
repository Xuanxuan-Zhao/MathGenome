import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RankForms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MultivariableAnalysis.D04.C04.SubmersionImmersion

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace GeoEleven

open private smoothChart from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

private abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def modelPartialDiffeomorph {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : OpenPartialHomeomorph X Y)
    (hc : ContDiffOn ℝ ∞ c c.source) (hci : ContDiffOn ℝ ∞ c.symm c.target) :
    PartialDiffeomorph 𝓘(ℝ, X) 𝓘(ℝ, Y) X Y ∞ where
  toPartialEquiv := c.toPartialEquiv
  open_source := c.open_source
  open_target := c.open_target
  contMDiffOn_toFun := hc.contMDiffOn
  contMDiffOn_invFun := hci.contMDiffOn

section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private noncomputable def euclideanChart (x : M) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, Coord (Module.finrank ℝ E)) M
      (Coord (Module.finrank ℝ E)) ∞ :=
  (smoothChart x).trans
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm :
      E ≃L[ℝ] Coord (Module.finrank ℝ E)).toDiffeomorph.toPartialDiffeomorph

private theorem mem_euclideanChart_source (x : M) : x ∈ (euclideanChart (E := E) x).source :=
  ⟨mem_chart_source E x, mem_univ _⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Differentiating the expression of a map in smooth coordinates gives
the intrinsic differential composed with the differentials of the coordinate changes. -/
private theorem chartDerivativeCoordinates {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, X) M X ∞)
    (b : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, Y) N Y ∞)
    {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {z : X} (hz : z ∈ a.target) (hfb : f (a.symm z) ∈ b.source) :
    ∃ (P : X ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (a.symm z))
      (Q : TangentSpace 𝓘(ℝ, F) (f (a.symm z)) ≃L[ℝ] Y),
      fderiv ℝ (b ∘ (f ∘ a.symm)) z =
        Q.toContinuousLinearMap.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (a.symm z)).comp P.toContinuousLinearMap) := by
  have hia : IsLocalDiffeomorphAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ a.symm z :=
    ⟨a.symm, hz, Set.eqOn_refl _ _⟩
  have hib : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, Y) ∞ b (f (a.symm z)) :=
    ⟨b, hfb, Set.eqOn_refl _ _⟩
  let P := hia.mfderivToContinuousLinearEquiv (by simp)
  let Q := hib.mfderivToContinuousLinearEquiv (by simp)
  have ha := a.symm.mdifferentiableAt (by simp) hz
  have hb := b.mdifferentiableAt (by simp) hfb
  have hd := (hf (a.symm z)).mdifferentiableAt (by simp)
  let g : X → Y := b ∘ (f ∘ a.symm)
  let fromX := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let fromY := NormedSpace.fromTangentSpace (𝕜 := ℝ) (g z)
  refine ⟨fromX.symm.trans P, Q.trans fromY, ?_⟩
  calc
    fderiv ℝ g z = fromY.toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) g z).comp fromX.symm.toContinuousLinearMap) := by
      ext v
      have h := DFunLike.congr_fun (mfderiv_eq_fderiv (f := g) (x := z)) (fromX.symm v)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply, fromX, fromY]
        using congrArg fromY h.symm
    _ = _ := by
      unfold g
      rw [mfderiv_comp z hb (hd.comp z ha), mfderiv_comp z hd ha]
      ext v
      rfl

private theorem rank_in_coordinates {X X' Y Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace X'] [AddCommGroup X'] [Module ℝ X']
    [TopologicalSpace Y'] [AddCommGroup Y'] [Module ℝ Y']
    (L : X' →L[ℝ] Y') (P : X ≃L[ℝ] X') (Q : Y' ≃L[ℝ] Y) :
    Module.finrank ℝ (LinearMap.range
      (Q.toContinuousLinearMap.comp (L.comp P.toContinuousLinearMap)).toLinearMap) =
    Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
  change Module.finrank ℝ (LinearMap.range
    (Q.toLinearEquiv.toLinearMap.comp (L.toLinearMap.comp P.toLinearEquiv.toLinearMap))) = _
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top L.toLinearMap P.toLinearEquiv.range]
  exact Q.toLinearEquiv.finrank_map_eq _

private theorem rankNormalFormOfRankHypothesis
    {f : M → N} {x : M} {r : ℕ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hr : (∀ᶠ y in 𝓝 x, Module.finrank ℝ
          (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap) = r) ∨
      (r = Module.finrank ℝ E ∧ Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) ∨
      (r = Module.finrank ℝ F ∧ Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))) :
    RankNormalFormAt (E := E) (F := F) f x r := by
  let m := Module.finrank ℝ E
  let n := Module.finrank ℝ F
  let a := euclideanChart (E := E) x
  let b := euclideanChart (E := F) (f x)
  let g : Coord m → Coord n := b ∘ (f ∘ a.symm)
  let U := a.target ∩ (f ∘ a.symm) ⁻¹' b.source
  have hx : x ∈ a.source := mem_euclideanChart_source x
  have hfx : f x ∈ b.source := mem_euclideanChart_source (f x)
  have hleft : a.symm (a x) = x := a.left_inv hx
  have hU : IsOpen U :=
    (hf.continuous.comp_continuousOn a.symm.contMDiffOn.continuousOn).isOpen_inter_preimage
      a.open_target b.open_source
  have ha : a x ∈ U := ⟨a.map_source hx, by
    change f (a.symm (a x)) ∈ b.source
    simpa only [hleft] using hfx⟩
  have hg : ContDiffOn ℝ ∞ g U :=
    (b.contMDiffOn.comp (hf.comp_contMDiffOn (a.symm.contMDiffOn.mono inter_subset_left))
      inter_subset_right).contDiffOn
  have hgr : Specs.D04.C04.ConstantRank.NeighborhoodRank g (a x) r := by
    rcases hr with hc | ⟨hr, hi⟩ | ⟨hr, hs⟩
    · have hca : ContinuousAt a.symm (a x) :=
        a.toOpenPartialHomeomorph.continuousAt_symm (a.map_source hx)
      have hc' : ∀ᶠ z in 𝓝 (a x), Module.finrank ℝ
          (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (a.symm z)).toLinearMap) = r :=
        hca.eventually (hleft.symm ▸ hc)
      filter_upwards [hc', hU.mem_nhds ha] with z hz hzU
      obtain ⟨P, Q, hPQ⟩ := chartDerivativeCoordinates a b hf hzU.1 hzU.2
      change Module.finrank ℝ (LinearMap.range (fderiv ℝ g z).toLinearMap) = r
      rw [hPQ, rank_in_coordinates, hz]
    · subst r
      obtain ⟨P, Q, hPQ⟩ := chartDerivativeCoordinates a b hf ha.1 ha.2
      have hinj : Injective (fderiv ℝ g (a x)) := by
        rw [hPQ]
        have h : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (a.symm (a x))) := hleft.symm ▸ hi
        exact Q.injective.comp (h.comp P.injective)
      exact (D04.SubmersionImmersion.immersion_persists ∞ (by simp) U hU g hg (a x) ha hinj).mono
        (fun z hz => D04.SubmersionImmersion.rank_of_immersion g z hz)
    · subst r
      obtain ⟨P, Q, hPQ⟩ := chartDerivativeCoordinates a b hf ha.1 ha.2
      have hsurj : Surjective (fderiv ℝ g (a x)) := by
        rw [hPQ]
        have h' : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (a.symm (a x))) := hleft.symm ▸ hs
        exact Q.surjective.comp (h'.comp P.surjective)
      exact (D04.SubmersionImmersion.submersion_persists ∞ (by simp) U hU g hg (a x) ha hsurj).mono
        (fun z hz => D04.SubmersionImmersion.rank_of_submersion g z hz)
  have hbounds : r ≤ min m n := (D04.constant_rank_bounds g (a x) r hgr).2
  obtain ⟨Φ, Ψ, hΦx, hΦU, hΦ0, hΨfx, hΨ0, hΦ, hΦi, hΨ, hΨi, hmap, hnormal⟩ :=
    D04.ConstantRank.rankNormalForm ∞ (by simp) U hU g hg (a x) ha r hgr
  let S := D04.ConstantRank.coordinateSplit m r (hbounds.trans (min_le_left _ _))
  let T := D04.ConstantRank.coordinateSplit n r (hbounds.trans (min_le_right _ _))
  let A := (a.trans (modelPartialDiffeomorph Φ hΦ hΦi)).trans S.toDiffeomorph.toPartialDiffeomorph
  let B := (b.trans (modelPartialDiffeomorph Ψ hΨ hΨi)).trans T.toDiffeomorph.toPartialDiffeomorph
  have hg_eq {y : M} (hy : y ∈ a.source) : g (a y) = b (f y) := by
    change b (f (a.symm (a y))) = b (f y)
    exact congrArg (fun w : M => b (f w)) (a.left_inv hy)
  have hy_map {y : M} (hy : y ∈ a.source) (hyΦ : a y ∈ Φ.source) :
      f y ∈ b.source ∧ b (f y) ∈ Ψ.source := by
    have hmem := (hΦU hyΦ).2
    change f (a.symm (a y)) ∈ b.source at hmem
    have he : a.symm (a y) = y := a.left_inv hy
    exact ⟨he ▸ hmem, hg_eq hy ▸ hmap hyΦ⟩
  refine ⟨hbounds, A, B, ⟨⟨hx, hΦx⟩, mem_univ _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change S (Φ (a x)) = 0
    rw [hΦ0, map_zero]
  · have hbfx : b (f x) ∈ Ψ.source := hg_eq hx ▸ hΨfx
    exact ⟨⟨hfx, hbfx⟩, mem_univ _⟩
  · change T (Ψ (b (f x))) = 0
    rw [← hg_eq hx, hΨ0, map_zero]
  · intro y hy
    exact ⟨hy_map hy.1.1 hy.1.2, mem_univ _⟩
  · intro y hy
    have hyΦ : a y ∈ Φ.source := hy.1.2
    have h := hnormal (Φ (a y)) (Φ.map_source hyΦ)
    rw [Φ.left_inv hyΦ, hg_eq hy.1.1] at h
    change T (Ψ (b (f y))) = ((S (Φ (a y))).1, 0)
    rw [h, ← D04.ConstantRank.coordinateSplit_projection m n r
      (hbounds.trans (min_le_left _ _)) (hbounds.trans (min_le_right _ _)),
      ContinuousLinearEquiv.apply_symm_apply]

end

open Specs.GeoEleven.RankForms

theorem constantRankNormalForm : @constantRankNormalFormType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f x r hf hr
  exact rankNormalFormOfRankHypothesis hf (Or.inl hr)

theorem immersionNormalForm : @immersionNormalFormType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f x hf hi
  exact rankNormalFormOfRankHypothesis hf (Or.inr (Or.inl ⟨rfl, hi⟩))

theorem submersionNormalForm : @submersionNormalFormType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f x hf hs
  exact rankNormalFormOfRankHypothesis hf (Or.inr (Or.inr ⟨rfl, hs⟩))

end GeoEleven
