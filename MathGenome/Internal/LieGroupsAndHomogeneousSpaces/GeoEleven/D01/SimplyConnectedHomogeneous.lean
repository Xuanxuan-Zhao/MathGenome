import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SimplyConnectedHomogeneous
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Analysis.LocallyConvex.WithSeminorms

open Function Set unitInterval
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.BundleCharts
universe u v

/-- Local product charts lift a path from any prescribed point over its start. -/
private theorem liftPathThroughTrivializations
    {P B F : Type*} [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace F]
    {π : P → B} (charts : ∀ b : B, ∃ c : Bundle.Trivialization F π, b ∈ c.baseSet)
    (γ : C(I, B)) (p : P) (hp : π p = γ 0) :
    ∃ Γ : C(I, P), (∀ t, π (Γ t) = γ t) ∧ Γ 0 = p := by
  classical
  choose c hc using charts
  obtain ⟨t, ht, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun b ↦ (c b).open_baseSet.preimage γ.continuous)
      (fun s _ ↦ mem_iUnion.mpr ⟨γ s, hc (γ s)⟩)
  have extend : ∀ n, ∃ Γ : I → P, ContinuousOn Γ (Icc 0 (t n)) ∧
      (∀ s ∈ Icc 0 (t n), π (Γ s) = γ s) ∧ Γ 0 = p := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ p, continuous_const.continuousOn, ?_, rfl⟩
      intro s hs
      rw [ht, Icc_self, mem_singleton_iff] at hs
      simpa only [hs] using hp
    | succ n ih =>
      obtain ⟨Γ, hΓ, hproj, hstart⟩ := ih
      obtain ⟨b, hb⟩ := hsub n
      have h0n : 0 ≤ t n := bot_le
      have hnn : t n ≤ t (n + 1) := hmono (Nat.le_succ n)
      have hπ : π (Γ (t n)) = γ (t n) := hproj _ ⟨h0n, le_rfl⟩
      let f : I → P := fun s ↦ (c b).lift (Γ (t n)) (γ s)
      have hagree : f (t n) = Γ (t n) := by
        change (c b).lift (Γ (t n)) (γ (t n)) = Γ (t n)
        rw [← hπ]
        exact (c b).lift_self (hπ ▸ hb ⟨le_rfl, hnn⟩)
      have hf : ContinuousOn f (Icc (t n) (t (n + 1))) := by
        apply (c b).toOpenPartialHomeomorph.continuousOn_symm.comp
          (γ.continuous.prodMk continuous_const).continuousOn
        exact fun s hs ↦ (c b).mem_target.mpr (hb hs)
      refine ⟨fun s ↦ if s ≤ t n then Γ s else f s, ?_, ?_, ?_⟩
      · apply ContinuousOn.if
        · intro s hs
          have hst : s = t n := frontier_Iic_subset _ hs.2
          exact hst ▸ hagree.symm
        · refine hΓ.mono fun s hs ↦ ⟨hs.1.1, ?_⟩
          have hc : s ∈ closure (Iic (t n)) := hs.2
          rwa [isClosed_Iic.closure_eq] at hc
        · refine hf.mono fun s hs ↦ ⟨?_, hs.1.2⟩
          apply closure_minimal (s := {x : I | ¬ x ≤ t n}) (t := Ici (t n)) _ isClosed_Ici hs.2
          exact fun x hx ↦ (lt_of_not_ge hx).le
      · intro s hs
        dsimp only
        split_ifs with h
        · exact hproj s ⟨hs.1, h⟩
        · exact (c b).proj_lift (hb ⟨(lt_of_not_ge h).le, hs.2⟩)
      · simpa only [ite_eq_left h0n] using hstart
  obtain ⟨Γ, hΓ, hproj, hstart⟩ := extend N
  have hinterval : Icc (0 : I) (t N) = univ := by
    rw [hN N le_rfl]
    exact eq_univ_of_forall fun s ↦ ⟨bot_le, le_top⟩
  rw [hinterval] at hΓ hproj
  exact ⟨⟨Γ, continuousOn_univ.mp hΓ⟩, fun s ↦ hproj s (mem_univ s), hstart⟩

/-- The quotient by a connected closed subgroup of a simply connected Lie group
is simply connected. -/
theorem simplyConnectedSpace_coset :
    Specs.GeoEleven.SimplyConnectedHomogeneous.simplyConnectedSpace_cosetType.{u,v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ H _ hH
  let := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞ (G := G)
  obtain ⟨_, _, A, B, cH, cQ, _, _, _, _, _, hprincipal, _⟩ :=
    cosetPrincipalBundle.{u,v} (E := E) H hH
  let := cH
  let := cQ
  let := Specs.GeoEleven.CosetPrincipal.rightMulAction H
  let : LocallyPathConnectedSpace H := ChartedSpace.locallyPathConnectedSpace A H
  let : PathConnectedSpace H := PathConnectedSpace.of_locallyPathConnectedSpace
  let π : G → G ⧸ H := QuotientGroup.mk
  have hp : Continuous π := hprincipal.1.continuous
  have hsur : Surjective π := hprincipal.2.1
  have charts (b : G ⧸ H) : ∃ c : Bundle.Trivialization H π, b ∈ c.baseSet := by
    obtain ⟨c, hb⟩ := hprincipal.2.2.2.2 b
    exact ⟨{ toOpenPartialHomeomorph := c.chart
             baseSet := c.baseSet
             open_baseSet := c.baseSet.isOpen
             source_eq := c.source_eq
             target_eq := c.target_eq
             proj_toFun := c.over_base }, hb⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hsur.pathConnectedSpace hp, ?_⟩
  intro b γ
  obtain ⟨g, hg⟩ := hsur b
  obtain ⟨Γ, hΓ, hΓ0⟩ := liftPathThroughTrivializations charts γ.toContinuousMap g (by simpa using hg)
  have hend : π (Γ 1) = π g := by rw [hΓ, hg]; exact γ.target
  let h : H := ⟨(Γ 1)⁻¹ * g, QuotientGroup.eq.mp hend⟩
  let δ : Path (1 : H) h := PathConnectedSpace.somePath 1 h
  -- Correct the endpoint by pointwise right multiplication in the fiber.
  let loop : Path g g :=
    { toFun := fun s ↦ Γ s * (δ s : H).val
      continuous_toFun := Γ.continuous.mul (continuous_subtype_val.comp δ.continuous)
      source' := by
        rw [hΓ0, δ.source]
        exact mul_one g
      target' := by
        rw [δ.target]
        exact mul_inv_cancel_left (Γ 1) g }
  have hmap : (loop.map hp).cast hg.symm hg.symm = γ := by
    ext s
    change π (Γ s * (δ s).val) = γ s
    exact (QuotientGroup.mk_mul_of_mem _ (δ s).property).trans (hΓ s)
  have hconstant : ((Path.refl g).map hp).cast hg.symm hg.symm = Path.refl b := by
    ext s
    exact hg
  obtain ⟨K⟩ := (SimplyConnectedSpace.paths_homotopic loop (Path.refl g)).map ⟨π, hp⟩
  exact ⟨(K.pathCast hg.symm hg.symm).cast hmap hconstant⟩

end GeoEleven
