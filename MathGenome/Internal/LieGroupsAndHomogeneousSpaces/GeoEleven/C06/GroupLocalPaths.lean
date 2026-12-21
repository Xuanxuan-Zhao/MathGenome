import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GroupLocalPaths
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

open Set
open scoped ContDiff Manifold Topology

namespace GeoEleven.GroupLocalPaths

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [ConnectedSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "expG" => (fun X : E => Exponential.exp (G := G) X)

private noncomputable def timeCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1 / 2)

private theorem smooth_timeCutoff : ContMDiff R R ∞ timeCutoff :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff

private theorem timeCutoff_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : timeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem timeCutoff_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : timeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem exists_stationary_path {V : Set G} (hV : V ∈ 𝓝 (1 : G))
    (hExp : V ⊆ range expG) (g : G) :
    ∃ p : ℝ → G, ContMDiff R I ∞ p ∧
      (∀ t ≤ 1 / 4, p t = 1) ∧ (∀ t ≥ 3 / 4, p t = g) := by
  let P : Subgroup G :=
    { carrier := {a | ∃ p : ℝ → G, ContMDiff R I ∞ p ∧
        (∀ t ≤ 1 / 4, p t = 1) ∧ (∀ t ≥ 3 / 4, p t = a)}
      one_mem' := ⟨fun _ => 1, contMDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨p, hp, hp₀, hp₁⟩ ⟨q, hq, hq₀, hq₁⟩
        exact ⟨fun t => p t * q t, hp.mul hq,
          fun t ht => by dsimp only; rw [hp₀ t ht, hq₀ t ht, mul_one],
          fun t ht => by dsimp only; rw [hp₁ t ht, hq₁ t ht]⟩
      inv_mem' := by
        rintro a ⟨p, hp, hp₀, hp₁⟩
        exact ⟨fun t => (p t)⁻¹, hp.inv, fun t ht => by dsimp only; rw [hp₀ t ht, inv_one],
          fun t ht => by dsimp only; rw [hp₁ t ht]⟩ }
  have hVP : V ⊆ (P : Set G) := by
    intro a ha
    obtain ⟨X, rfl⟩ := hExp ha
    refine ⟨fun t => expG (timeCutoff t • X),
      Exponential.contMDiff_exp.comp (smooth_timeCutoff.smul contMDiff_const), ?_, ?_⟩
    · intro t ht
      dsimp only
      rw [timeCutoff_eq_zero ht, zero_smul]
      exact Exponential.exp_zero
    · intro t ht
      dsimp only
      rw [timeCutoff_eq_one ht, one_smul]
  have hTop : Subgroup.closure V = ⊤ :=
    closure_eq_top_of_connectedLieGroup (E := E) hV
  have hLe : Subgroup.closure V ≤ P := (Subgroup.closure_le P).mpr hVP
  rw [hTop] at hLe
  exact hLe (Subgroup.mem_top g)

/-- The path families and the subordinate weights used in the averaging homotopy. -/
theorem existsLocalPaths : Specs.GeoEleven.GroupLocalPaths.existsLocalPathsType := by
  classical
  intro F H _ _ _ _ _ _ _ _ _ _ _ _
  let expH : F → H := fun X => Exponential.exp (G := H) X
  let : IsTopologicalGroup H := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  obtain ⟨d, hZero, _, hEq, _, hRight, _⟩ := ExpLocal.exists_localLog (E := F) (G := H)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (d.open_source.mem_nhds hZero)
  let V : Set H := expH '' Metric.ball 0 r
  have hVeq : V = d.toOpenPartialHomeomorph '' Metric.ball 0 r :=
    Set.image_congr (fun _ hx => hEq (hBall hx))
  have hV : IsOpen V := hVeq ▸
    d.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball hBall
  have hOne : (1 : H) ∈ V :=
    ⟨0, Metric.mem_ball_self hr, Exponential.exp_zero⟩
  have hTarget : V ⊆ d.target := by
    rintro _ ⟨X, hX, rfl⟩
    have h : expH X = d X := hEq (hBall hX)
    rw [h]
    exact d.toPartialEquiv.mapsTo (hBall hX)
  let W (a : H) : Set H := (a * ·) '' V
  have hWOpen (a : H) : IsOpen (W a) := isOpenMap_mul_left a _ hV
  have hWCover : (univ : Set H) ⊆ ⋃ a, W a := by
    intro g _
    exact mem_iUnion.mpr ⟨g, 1, hOne, mul_one g⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWOpen hWCover
  let e := Fintype.equivFin {a : H // a ∈ s}
  let center (j : Fin (Fintype.card {a : H // a ∈ s})) : H := (e.symm j).val
  let U (j : Fin (Fintype.card {a : H // a ∈ s})) : Set H := W (center j)
  have hCover : (univ : Set H) ⊆ ⋃ j, U j := by
    intro g hg
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hg)
    obtain ⟨has, hag⟩ := mem_iUnion.mp ha
    apply mem_iUnion.mpr
    refine ⟨e ⟨a, has⟩, ?_⟩
    simpa [U, center, e] using hag
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F) isClosed_univ U
    (fun j => hWOpen (center j)) hCover
  have hPath (a : H) := exists_stationary_path (E := F) (hV.mem_nhds hOne)
    (show V ⊆ range expH from image_subset_range _ _) a
  choose p hp hp₀ hp₁ using hPath
  let γ (j : Fin (Fintype.card {a : H // a ∈ s})) (z : ℝ × H) : H :=
    p (center j) z.1 * expH (timeCutoff z.1 • d.symm ((center j)⁻¹ * z.2))
  refine ⟨_, U, center, r, γ, ρ, 1 / 4, hr, by norm_num, by norm_num,
    subset_antisymm (subset_univ _) hCover, hρ, ?_⟩
  intro j
  have hTranslate {g : H} (hg : g ∈ U j) : (center j)⁻¹ * g ∈ d.target := by
    obtain ⟨v, hv, rfl⟩ := hg
    simpa using hTarget hv
  refine ⟨hWOpen (center j), image_image _ _ _, ?_, ?_⟩
  · have hArg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
        (fun z : ℝ × H => (center j)⁻¹ * z.2) (univ ×ˢ U j) :=
      (contMDiff_const.mul contMDiff_snd).contMDiffOn
    have hLog := d.symm.contMDiffOn.comp hArg (fun z hz => hTranslate hz.2)
    exact ((hp (center j)).comp contMDiff_fst).contMDiffOn.mul
      (Exponential.contMDiff_exp.comp_contMDiffOn
        ((smooth_timeCutoff.comp contMDiff_fst).contMDiffOn.smul hLog))
  · intro g hg
    constructor
    · intro t ht
      dsimp [γ]
      have h : expH 0 = 1 := Exponential.exp_zero
      rw [hp₀ _ t ht, timeCutoff_eq_zero ht, zero_smul, h, mul_one]
    · intro t ht
      have ht' : 3 / 4 ≤ t := by linarith
      dsimp [γ]
      have h : expH (d.symm ((center j)⁻¹ * g)) = (center j)⁻¹ * g :=
        hRight (hTranslate hg)
      rw [hp₁ _ t ht', timeCutoff_eq_one ht', one_smul, h]
      simp

end GeoEleven.GroupLocalPaths
