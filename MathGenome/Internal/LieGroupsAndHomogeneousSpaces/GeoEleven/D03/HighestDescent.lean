import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ConnectedTorusLift
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SmoothRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UnitarySchur

open scoped ContDiff Manifold
open Specs.GeoEleven
open Specs.GeoEleven.D03.ComplexActions
open AN06.Groups

namespace GeoEleven.D03.HighestDescent

open Specs.GeoEleven.D03.HighestDescent
open Specs.GeoEleven.D03.HighestCharacters
open Specs.GeoEleven.CharacterDefs

set_option maxHeartbeats 800000 in
private theorem kernel_le_connectedLift
    {E G F L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ConnectedSpace L] [ChartedSpace F L] [IsManifold 𝓘(ℝ, F) ∞ L]
    [LieGroup 𝓘(ℝ, F) ∞ L] [IsTopologicalGroup L]
    (p : L →* G) (hc : GeoElevenSpecs.D02.BasedCover p 1 1)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p : L → G))
    (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T) :
    p.ker ≤ connectedTorusLift p T ∧ p.ker ≤ Subgroup.center L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hconnected, _, hker, hcenter, _⟩ :=
    GeoEleven.D03.ConnectedTorusLift.connectedTorusLift p hc hp T hT
  refine ⟨?_, hcenter⟩
  intro γ hγ
  change γ ∈ (Subgroup.connectedComponentOfOne (T.comap p)).map (T.comap p).subtype
  refine ⟨⟨γ, hker hγ⟩, ?_, rfl⟩
  change (⟨γ, hker hγ⟩ : T.comap p) ∈ connectedComponent (1 : T.comap p)
  rw [hconnected]
  exact Set.mem_univ _

private theorem factorMonoidHom
    {L G H : Type*} [Group L] [Group G] [Monoid H] (p : L →* G)
    (hp : Function.Surjective p) (ρ : L →* H) (hρ : p.ker ≤ ρ.ker) :
    ∃ σ : G →* H, σ.comp p = ρ := by
  have hUnits : p.ker ≤ ρ.toHomUnits.ker := by simpa only [MonoidHom.ker_toHomUnits] using hρ
  let τ := p.liftOfSurjective hp ⟨ρ.toHomUnits, hUnits⟩
  have hτ : τ.comp p = ρ.toHomUnits :=
    p.liftOfRightInverse_comp (Function.surjInv hp) (Function.rightInverse_surjInv hp) ⟨ρ.toHomUnits, hUnits⟩
  refine ⟨(Units.coeHom H).comp τ, MonoidHom.ext fun x => ?_⟩
  exact congrArg Units.val (DFunLike.congr_fun hτ x)

private theorem irreducible_of_pullback
    {L G V : Type*} [Group L] [Group G] [AddCommGroup V] [Module ℂ V]
    (p : L →* G) (σ : Representation ℂ G V) [h : Representation.IsIrreducible (σ.comp p)] :
    σ.IsIrreducible := by
  let pull (S : Subrepresentation σ) :
      Subrepresentation (σ.comp p) :=
    ⟨S.toSubmodule, fun g _ hx => S.apply_mem_toSubmodule (p g) hx⟩
  have hne : (⊥ : Subrepresentation σ) ≠ ⊤ := by
    intro heq
    have hpull : pull ⊥ = pull ⊤ := congrArg pull heq
    exact IsSimpleOrder.bot_ne_top hpull
  let : Nontrivial (Subrepresentation σ) := nontrivial_of_ne _ _ hne
  refine ⟨fun S => ?_⟩
  rcases eq_bot_or_eq_top (pull S) with hS | hS
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun Q : Subrepresentation (σ.comp p) => Q.toSubmodule) hS))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun Q : Subrepresentation (σ.comp p) => Q.toSubmodule) hS))

set_option backward.isDefEq.respectTransparency false in
theorem eigenlineDescent : eigenlineDescentType := by
  intro E G F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hcover hp
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  intro T hT V _ _ _ ρ hρ χ heigen
  let := hρ
  obtain ⟨v, hv, heig⟩ := heigen
  obtain ⟨hLift, hCenter⟩ := kernel_le_connectedLift p hcover hp T hT
  have hscalar (γ : connectedTorusLift p T) (hγ : (γ : L) ∈ p.ker) (w : V) :
      ρ.toRepresentation γ w = χ γ • w := by
    let Tγ := (ρ.toRepresentation γ).intertwiningMap_of_isIntertwiningMap
      ρ.toRepresentation ρ.toRepresentation (by
        intro g x
        change (ρ.toRepresentation (γ : L) * ρ.toRepresentation g) x =
          (ρ.toRepresentation g * ρ.toRepresentation (γ : L)) x
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hCenter hγ) g])
    obtain ⟨c, hc⟩ := GeoEleven.D03.intertwinerScalar ρ.toRepresentation Tγ
    change ∀ z, ρ.toRepresentation γ z = c • z at hc
    have heq : c = χ γ := smul_left_injective ℂ hv ((hc v).symm.trans (heig γ))
    exact heq ▸ hc w
  have htrivial (γ : connectedTorusLift p T) (hγ : ρ.toRepresentation γ = 1) :
      χ γ = 1 := by
    apply smul_left_injective ℂ hv
    simpa [hγ] using (heig γ).symm
  have hkill (h : ∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → χ γ = 1) :
      p.ker ≤ ρ.toRepresentation.ker := by
    intro γ hγ
    let t : connectedTorusLift p T := ⟨γ, hLift hγ⟩
    change ρ.toRepresentation t = 1
    ext w
    simp [hscalar t hγ w, h t hγ]
  have hdesc (h : Descends p ρ) :
      ∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → χ γ = 1 := by
    obtain ⟨σ, ⟨⟨e, he⟩⟩⟩ := h
    intro γ hγ
    apply htrivial γ
    ext w
    apply e.injective
    change e (ρ.toRepresentation γ w) = e w
    rw [he]
    change σ.toRepresentation (p γ) (e w) = e w
    rw [MonoidHom.mem_ker.mp hγ, map_one]
    rfl
  have hfactor (h : ∀ γ : connectedTorusLift p T, (γ : L) ∈ p.ker → χ γ = 1) :
      ∃ σ : ContinuousRepresentation G V, σ.toRepresentation.comp p = ρ.toRepresentation := by
    obtain ⟨τ, hτ⟩ := factorMonoidHom p hcover.2.1 ρ.toRepresentation (hkill h)
    refine ⟨⟨τ, fun w => ?_⟩, hτ⟩
    apply (hcover.1.isQuotientMap hcover.2.1).continuous_iff.mpr
    change Continuous (fun l : L => (τ.comp p) l w)
    rw [hτ]
    exact ρ.continuous_orbit w
  refine ⟨hscalar, ?_, ⟨hdesc, ?_⟩⟩
  · constructor
    · intro h
      obtain ⟨σ, hσ⟩ := hfactor h
      let : Representation.IsIrreducible (σ.toRepresentation.comp p) := by
        rw [hσ]
        exact hρ
      exact ⟨σ, irreducible_of_pullback p σ.toRepresentation, hσ,
        fun b => GeoEleven.D03.matrixRepresentation_smooth b σ⟩
    · rintro ⟨σ, _, hσ, _⟩ γ hγ
      apply htrivial γ
      rw [← hσ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hγ, map_one]
  · intro h
    obtain ⟨σ, hσ⟩ := hfactor h
    exact ⟨σ, ⟨⟨LinearEquiv.refl ℂ V, fun g w =>
      (congrArg (fun ρ' : Representation ℂ L V => ρ' g w) hσ).symm⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem highestCharacterDescent : highestCharacterDescentType := by
  intro E G F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hcover hp
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  intro T hT A B V _ _ _ _ _ _ _ _ _ x ρ χ hρ hhighest
  obtain ⟨v, hweight, hv, _⟩ := hhighest
  let η := Circle.coeHom.comp (characterHomValue χ)
  have heigen : ∃ v : V, v ≠ 0 ∧ ∀ t : connectedTorusLift p T,
      (unitaryToContinuous ρ).toRepresentation t v = η t • v := ⟨v, hv, hweight⟩
  obtain ⟨hscalar, _, _⟩ :=
    eigenlineDescent p hcover hp T hT (unitaryToContinuous ρ)
      ((GeoEleven.D03.unitaryIrreducibleIff ρ).mp hρ) η heigen
  refine ⟨hscalar, ?_⟩
  constructor
  · rintro ⟨σ, _, hσ, _⟩ γ hγ
    have heq (w : V) : ρ γ w = w := by
      rw [← hσ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hγ, map_one]
      rfl
    apply Subtype.ext
    change (characterHomValue χ γ : ℂ) = (1 : ℂ)
    apply smul_left_injective ℂ hv
    have hs : ρ γ v = (characterHomValue χ γ : ℂ) • v := hscalar γ hγ v
    simpa only [one_smul] using hs.symm.trans (heq v)
  · intro h
    obtain ⟨hLift, _⟩ := kernel_le_connectedLift p hcover hp T hT
    have hkill : p.ker ≤ ρ.toMonoidHom.ker := by
      intro γ hγ
      let t : connectedTorusLift p T := ⟨γ, hLift hγ⟩
      change ρ t = 1
      ext w
      change ρ t w = w
      have hs : ρ t w = (characterHomValue χ t : ℂ) • w := hscalar t hγ w
      simpa [h t hγ] using hs
    obtain ⟨τ, hτ⟩ := factorMonoidHom p hcover.2.1 ρ.toMonoidHom hkill
    let σ : UnitaryRepresentation G V := ⟨τ, fun w => by
      apply (hcover.1.isQuotientMap hcover.2.1).continuous_iff.mpr
      change Continuous (fun l : L => (τ.comp p) l w)
      rw [hτ]
      exact ρ.continuous_orbit w⟩
    refine ⟨σ, ⟨hρ.1, ?_⟩, hτ,
      fun b => GeoEleven.D03.matrixRepresentation_smooth b (unitaryToContinuous σ)⟩
    intro S hclosed hinv
    apply hρ.2 S hclosed
    intro g w hw
    have hg := hinv (p g) w hw
    change (τ.comp p) g w ∈ S at hg
    rw [hτ] at hg
    exact hg

end GeoEleven.D03.HighestDescent
