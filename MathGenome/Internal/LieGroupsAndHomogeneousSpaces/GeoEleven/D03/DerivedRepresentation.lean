import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.RepresentationDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.DerivedRepresentation

open Set
open scoped ContDiff Manifold TensorProduct Specs.GeoEleven.MatrixGL Topology

noncomputable section

namespace GeoEleven.D03.DerivedRepresentation

open Specs.GeoEleven.D03.DerivedRepresentation
open RepresentationDifferential

set_option linter.overlappingInstances false

@[local instance]
private theorem lieGroup_minSmoothness {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "𝔤ℂ(" E "," G ")" => Complexification (GroupLieAlgebra 𝓘(ℝ, E) G)

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

local notation "B(" V ")" => (V →L[ℂ] V)
local notation "bundle" => Specs.GeoEleven.MatrixGL.endToContinuousValue

omit [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] in
private theorem toGL_val (ρ : Representation ℂ G V) (g : G) :
    (toGL ρ g : B(V)) = bundle (ρ g) :=
  rfl

theorem map_exp : map_expType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ X
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, B(V))
  let f := toGL ρ
  obtain ⟨geometry, ⟨group⟩, finite, t2, secondCountable⟩ := MatrixGL.endGLGeometry ℂ V
  let : FiniteDimensional ℝ B(V) := finite
  let : T2Space B(V)ˣ := t2
  let : SecondCountableTopology B(V)ˣ := secondCountable
  let : LieGroup J ∞ B(V)ˣ := group
  have hf : ContMDiff I J ∞ f := hρ
  have hn := congrArg (Units.val : B(V)ˣ → B(V)) (Exponential.map_exp f hf X)
  let Y := groupHomDifferential (E := E) (F := B(V)) f X
  have hc : mfderiv I J (Units.val ∘ f) (1 : G) X =
      mfderiv J J (Units.val : B(V)ˣ → B(V)) 1 Y := by
    dsimp only [Y]
    rw [groupHomDifferential_apply]
    exact mfderiv_comp_apply_of_eq 1
      (geometry.2.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) f.map_one X
  let b : Module.End ℂ V ≃ₐ[ℂ] B(V) := bundle
  have hd : b (realDifferential ρ X) = mfderiv I J (Units.val ∘ f) (1 : G) X :=
    b.apply_symm_apply _
  change b (ρ (Exponential.exp X)) = NormedSpace.exp (b (realDifferential ρ X))
  rw [hd, hc]
  exact (toGL_val ρ _).symm.trans (hn.trans (LinearExp.unitsExp Y))

theorem map_exp_apply_of_eigen : map_exp_apply_of_eigenType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ X v z hv
  let A : B(V) := bundle (realDifferential ρ X)
  have hA : A v = z • v := hv
  have hp (n : ℕ) : (A ^ n) v = (z ^ n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, map_smul, hA, smul_smul]
      rw [mul_comm]
  have h₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ V v)
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).mapL
    (ContinuousLinearMap.toSpanSingleton ℂ v)
  have he : NormedSpace.exp A v = Complex.exp z • v := by
    rw [Complex.exp_eq_exp_ℂ]
    refine HasSum.unique h₁ ?_
    change HasSum _ (ContinuousLinearMap.toSpanSingleton ℂ v (NormedSpace.exp z))
    convert h₂ using 1
    ext n
    simp [hp, smul_smul, smul_eq_mul]
  have h := DFunLike.congr_fun (map_exp ρ hρ X) v
  exact h.trans he

/-- The range of the exponential generates a connected Lie group. -/
private theorem closure_exp_range [ConnectedSpace G] :
    Subgroup.closure (Set.range (fun X : 𝔤 => Exponential.exp (G := G) X)) = ⊤ := by
  obtain ⟨d, _, hone, _, _, hright, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  apply closure_eq_top_of_connectedLieGroup (E := E)
  refine Filter.mem_of_superset (d.open_target.mem_nhds hone) ?_
  intro g hg
  exact ⟨d.symm g, hright hg⟩

/-- Differentiation along real rays and closure under the exponential series
compare a group action and its differential inside any closed subalgebra. -/
private theorem image_mem_iff_differential_mem [ConnectedSpace G]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (π : G →* R) (D : 𝔤 →ₗ[ℝ] R)
    (hExp : ∀ X : 𝔤, π (Exponential.exp X) = NormedSpace.exp (D X))
    (S : Subalgebra ℝ R) (hClosed : IsClosed (S : Set R)) :
    (∀ g : G, π g ∈ S) ↔ ∀ X : 𝔤, D X ∈ S := by
  constructor
  · intro h X
    have hc (t : ℝ) : NormedSpace.exp (t • D X) ∈ S := by
      rw [← D.map_smul, ← hExp]
      exact h _
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • D X)) (D X) 0 := by
      simpa using hasDerivAt_exp_smul_const (D X) (0 : ℝ)
    apply hClosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd)
    exact Filter.Eventually.of_forall fun t => by
      rw [slope_def_module]
      exact S.smul_mem (S.sub_mem (hc t) (hc 0)) _
  · intro h
    let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    have hexp (X : 𝔤) : π (Exponential.exp X) ∈ S := by
      rw [hExp]
      exact NormedSpace.exp_mem (R := ℝ) hClosed (h X)
    let H : Subgroup G :=
      { carrier := {g | π g ∈ S ∧ π g⁻¹ ∈ S}
        one_mem' := by simp [S.one_mem]
        mul_mem' := by
          intro a b ha hb
          change π (a * b) ∈ S ∧ π ((a * b)⁻¹) ∈ S
          rw [mul_inv_rev, map_mul, map_mul]
          exact ⟨S.mul_mem ha.1 hb.1, S.mul_mem hb.2 ha.2⟩
        inv_mem' := by
          intro a ha
          exact ⟨ha.2, by simpa using ha.1⟩ }
    have hH : Subgroup.closure (Set.range (fun X : 𝔤 => Exponential.exp (G := G) X)) ≤ H := by
      apply (Subgroup.closure_le H).mpr
      rintro _ ⟨X, rfl⟩
      exact ⟨hexp X, Exponential.exp_neg X ▸ hexp (-X)⟩
    rw [closure_exp_range] at hH
    intro g
    exact (hH (Subgroup.mem_top g)).1

private def continuousRepresentation (ρ : Representation ℂ G V) : G →* B(V) :=
  let b : Module.End ℂ V ≃ₐ[ℂ] B(V) := bundle
  b.toAlgHom.toMonoidHom.comp ρ

private def continuousDifferential (ρ : Representation ℂ G V) : 𝔤 →ₗ[ℝ] B(V) :=
  let b : Module.End ℂ V ≃ₐ[ℂ] B(V) := bundle
  (b.toLinearEquiv.restrictScalars ℝ).toLinearMap.comp (realDifferential ρ)

private theorem group_invariant_iff_real [ConnectedSpace G]
    (ρ : Representation ℂ G V) (hρ : IsSmooth (E := E) ρ) (U : Submodule ℂ V) :
    (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ↔
      ∀ (X : 𝔤) (v : V), v ∈ U → realDifferential ρ X v ∈ U := by
  let S : Subalgebra ℝ B(V) :=
    { carrier := { A | ∀ v : V, v ∈ U → A v ∈ U }
      zero_mem' := fun _ _ => U.zero_mem
      one_mem' := fun _ hv => hv
      add_mem' := fun ha hb v hv => U.add_mem (ha v hv) (hb v hv)
      mul_mem' := fun ha hb v hv => ha _ (hb v hv)
      algebraMap_mem' := fun r v hv => by
        change (r : ℂ) • v ∈ U
        exact U.smul_mem _ hv }
  have hClosed : IsClosed (S : Set B(V)) := by
    change IsClosed { A : B(V) | ∀ v : V, v ∈ U → A v ∈ U }
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ : v ∈ U =>
      U.closed_of_finiteDimensional.preimage (ContinuousLinearMap.apply ℂ V v).continuous
  exact image_mem_iff_differential_mem (E := E)
    (continuousRepresentation ρ) (continuousDifferential ρ) (map_exp ρ hρ) S hClosed

theorem invariant_iff : invariant_iffType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ U
  change (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ↔
    (∀ (X : 𝔤ℂ(E,G)) (v : V), v ∈ U → complexDifferential ρ X v ∈ U)
  rw [group_invariant_iff_real ρ hρ]
  constructor
  · intro h X v hv
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      exact U.smul_mem z (h X v hv)
    | add X Y hX hY =>
      rw [map_add]
      exact U.add_mem hX hY
  · intro h X v hv
    have hX := h ((1 : ℂ) ⊗ₜ[ℝ] X) v hv
    change (1 : ℂ) • realDifferential ρ X v ∈ U at hX
    simpa only [one_smul] using hX

private theorem group_intertwines_iff_real [ConnectedSpace G]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : IsSmooth (E := E) ρ) (hσ : IsSmooth (E := E) σ) (T : V →ₗ[ℂ] W) :
    (∀ (g : G) (v : V), T (ρ g v) = σ g (T v)) ↔
      ∀ (X : 𝔤) (v : V), T (realDifferential ρ X v) = realDifferential σ X (T v) := by
  let S : Subalgebra ℝ (B(V) × B(W)) :=
    { carrier := { A | ∀ v : V, T (A.1 v) = A.2 (T v) }
      zero_mem' := fun v => by simp
      one_mem' := fun _ => rfl
      add_mem' := by
        intro A B hA hB v
        change T (A.1 v + B.1 v) = A.2 (T v) + B.2 (T v)
        rw [map_add, hA, hB]
      mul_mem' := by
        intro A B hA hB v
        change T (A.1 (B.1 v)) = A.2 (B.2 (T v))
        rw [hA, hB]
      algebraMap_mem' := by
        intro r v
        change T ((r : ℂ) • v) = (r : ℂ) • T v
        exact map_smul T _ _ }
  have hClosed : IsClosed (S : Set (B(V) × B(W))) := by
    change IsClosed { A : B(V) × B(W) | ∀ v : V, T (A.1 v) = A.2 (T v) }
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_eq
      (T.toContinuousLinearMap.continuous.comp
        ((ContinuousLinearMap.apply ℂ V v).continuous.comp continuous_fst))
      ((ContinuousLinearMap.apply ℂ W (T v)).continuous.comp continuous_snd)
  let π := (continuousRepresentation ρ).prod (continuousRepresentation σ)
  let D := (continuousDifferential (E := E) ρ).prod (continuousDifferential (E := E) σ)
  let : NormedAlgebra ℚ B(V) := NormedAlgebra.restrictScalars ℚ ℝ B(V)
  let : NormedAlgebra ℚ B(W) := NormedAlgebra.restrictScalars ℚ ℝ B(W)
  have hExp (X : 𝔤) : π (Exponential.exp X) = NormedSpace.exp (D X) := by
    apply Prod.ext
    · rw [Prod.fst_exp]
      exact map_exp ρ hρ X
    · rw [Prod.snd_exp]
      exact map_exp σ hσ X
  exact image_mem_iff_differential_mem π D hExp S hClosed

theorem intertwines_iff : intertwines_iffType := by
  intro E G V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hρ hσ T
  change (∀ (g : G) (v : V), T (ρ g v) = σ g (T v)) ↔
    (∀ (X : 𝔤ℂ(E,G)) (v : V), T (complexDifferential ρ X v) = complexDifferential σ X (T v))
  rw [group_intertwines_iff_real ρ σ hρ hσ]
  constructor
  · intro h X v
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      change T (z • realDifferential ρ X v) = z • realDifferential σ X (T v)
      rw [map_smul, h]
    | add X Y hX hY =>
      simp only [map_add, LinearMap.add_apply, hX, hY]
  · intro h X v
    have hX := h ((1 : ℂ) ⊗ₜ[ℝ] X) v
    change T ((1 : ℂ) • realDifferential ρ X v) = (1 : ℂ) • realDifferential σ X (T v) at hX
    simpa only [one_smul] using hX

theorem irreducible_iff : irreducible_iffType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ m
  change (∀ (X : 𝔤ℂ(E,G)) (v : V), ⁅X, v⁆ = complexDifferential ρ X v) →
    (ρ.IsIrreducible ↔ IsSimpleOrder (LieSubmodule ℂ 𝔤ℂ(E,G) V))
  intro hm
  have h (U : Submodule ℂ V) :
      (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ↔
        (∀ (X : 𝔤ℂ(E,G)) (v : V), v ∈ U → ⁅X, v⁆ ∈ U) := by
    simpa only [hm, RepresentationDifferential.complexDifferential] using invariant_iff ρ hρ U
  let e : Subrepresentation ρ ≃o LieSubmodule ℂ 𝔤ℂ(E,G) V :=
    { toFun := fun U => ⟨U.toSubmodule, fun {x v} hv =>
        (h U.toSubmodule).mp (fun g _ hv => U.apply_mem_toSubmodule g hv) x v hv⟩
      invFun := fun U => ⟨U.toSubmodule, fun g {v} hv =>
        (h U.toSubmodule).mpr (fun _ _ => U.lie_mem) g v hv⟩
      left_inv := fun _ => Subrepresentation.toSubmodule_injective rfl
      right_inv := fun _ => LieSubmodule.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

end GeoEleven.D03.DerivedRepresentation
