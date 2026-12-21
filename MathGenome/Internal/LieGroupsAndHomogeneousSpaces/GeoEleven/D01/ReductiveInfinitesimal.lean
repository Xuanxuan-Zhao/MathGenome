import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveInfinitesimal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Batteries.Tactic.OpenPrivate

open Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.ReductiveInfinitesimal

set_option linter.overlappingInstances false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

private def subgroupExp (H : Subgroup G) (hH : IsClosed (H : Set G))
    (X : subgroupLieSubmodule (E := E) H) (t : ℝ) : H :=
  ⟨Exponential.exp (E := E) (t • (X : 𝔤)), by
    have hX := X.property
    rw [← SetLike.mem_coe, subgroupLieSubmodule_eq_directions (E := E) H hH] at hX
    exact hX t⟩

private theorem subgroupExp_zero {H : Subgroup G} (X : subgroupLieSubmodule (E := E) H)
    (hH : IsClosed (H : Set G)) : subgroupExp H hH X 0 = 1 := by
  apply Subtype.ext
  change Exponential.exp (E := E) ((0 : ℝ) • (X : 𝔤)) = 1
  rw [zero_smul, Exponential.exp_zero]

private theorem subgroupExp_mem_component (H : Subgroup G) (hH : IsClosed (H : Set G))
    (X : subgroupLieSubmodule (E := E) H) (t : ℝ) :
    subgroupExp H hH X t ∈ connectedComponent (1 : H) := by
  let v : E := X.val
  have hr : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hcont : Continuous (subgroupExp H hH X) :=
    ((Exponential.contMDiff_exp (G := G)).continuous.comp hr).subtype_mk _
  rw [← subgroupExp_zero X hH]
  apply hcont.image_connectedComponent_subset (0 : ℝ)
  exact ⟨t, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, rfl⟩

open private connectedComponent_subset_closure_of_mem_nhds from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration

/-- Any subgroup containing the exponentials of the subgroup Lie algebra contains
the identity component. Use the local exponential chart on the embedded subgroup. -/
private theorem component_subset_of_subgroupExp (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (K : Subgroup H)
    (hK : ∀ X : subgroupLieSubmodule (E := E) H, subgroupExp H hH X 1 ∈ K) :
    connectedComponent (1 : H) ⊆ (K : Set H) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, c, hM, hG, hEmb, ⟨e, he⟩, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace A H := c
  let : IsManifold 𝓘(ℝ, A) ∞ H := hM
  let : LieGroup 𝓘(ℝ, A) ∞ H := hG
  let : SecondCountableTopology H := Subtype.secondCountableTopology (H : Set G)
  obtain ⟨d, _, hOne, _, _, hRight, _⟩ := ExpLocal.exists_localLog (E := A) (G := H)
  have hTarget : d.target ⊆ (K : Set H) := by
    intro h hh
    let Y : GroupLieAlgebra 𝓘(ℝ, A) H := d.symm h
    let X : subgroupLieSubmodule (E := E) H := ⟨(e Y : 𝔤), by
      rw [← SetLike.mem_coe, subgroupLieSubmodule_eq_directions (E := E) H hH, ← hL]
      exact (e Y).property⟩
    have hEq : subgroupExp H hH X 1 = h := by
      apply Subtype.ext
      change Exponential.exp (E := E) ((1 : ℝ) • (X : 𝔤)) = (h : G)
      rw [one_smul]
      change Exponential.exp (E := E) (e Y : 𝔤) = (h : G)
      rw [he Y]
      exact (Exponential.map_exp (E := A) (F := E) H.subtype hEmb.1.1 Y).symm.trans
        (congrArg Subtype.val (hRight hh))
    exact hEq ▸ hK X
  intro h hh
  exact ((Subgroup.closure_le K).mpr hTarget)
    (connectedComponent_subset_closure_of_mem_nhds (d.open_target.mem_nhds hOne) hh)

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
private theorem adjoint_mul_apply (g h : G) (x : E) :
    adjointLinear (E := E) (g * h) x =
      adjointLinear (E := E) g (adjointLinear (E := E) h x) := by
  change (adjoint (E := E) (g * h) : E →L[ℝ] E) x = _
  rw [map_mul]
  rfl

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
private theorem adjoint_one_apply (x : E) : adjointLinear (E := E) (1 : G) x = x := by
  change (adjoint (E := E) (1 : G) : E →L[ℝ] E) x = x
  rw [map_one]
  rfl

/-- Infinitesimal stability implies adjoint stability under the subgroup identity component. -/
theorem adjointPreservesComplement (H : Subgroup G) (hH : IsClosed (H : Set G))
    (m : Submodule ℝ 𝔤) (_ : IsCompl (subgroupLieSubmodule (E := E) H) m)
    (hBracket : ∀ X Y : 𝔤, X ∈ subgroupLieSubmodule (E := E) H → Y ∈ m →
      ⁅X, Y⁆ ∈ m) (h : H) (hh : h ∈ connectedComponent (1 : H)) :
    m.map (adjointLinear (E := E) (h : G)).toLinearMap = m := by
  let S : Submodule ℝ E := m
  change S.map (adjointLinear (E := E) (h : G)).toLinearMap = S
  let stable (g : G) : Prop := ∀ x : E, x ∈ S → adjointLinear (E := E) g x ∈ S
  let K : Subgroup H :=
    { carrier := { h | stable h ∧ stable (h : G)⁻¹ }
      one_mem' := by
        simp only [Set.mem_ofPred_eq, Subgroup.coe_one, inv_one, stable, adjoint_one_apply]
        exact ⟨fun _ hx => hx, fun _ hx => hx⟩
      mul_mem' := by
        intro a b ha hb
        change stable a ∧ stable (a : G)⁻¹ at ha
        change stable b ∧ stable (b : G)⁻¹ at hb
        change stable ((a : G) * (b : G)) ∧ stable (((a : G) * (b : G))⁻¹)
        constructor
        · intro x hx
          rw [adjoint_mul_apply]
          exact ha.1 _ (hb.1 _ hx)
        · intro x hx
          rw [mul_inv_rev, adjoint_mul_apply]
          exact hb.2 _ (ha.2 _ hx)
      inv_mem' := by
        intro a ha
        change stable (a : G)⁻¹ ∧ stable ((a : G)⁻¹)⁻¹
        rw [inv_inv]
        exact ⟨ha.2, ha.1⟩ }
  have hexp (X : subgroupLieSubmodule (E := E) H) (t : ℝ) :
      stable (Exponential.exp (E := E) (t • (X : 𝔤))) := by
    intro x hx
    have hMap := adjoint_exp_submodule (E := E) (G := G) (X : 𝔤) S
      (fun y hy => hBracket X y X.property hy) t
    have hMem : Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
        (Specs.GeoEleven.Exponential.expValue (E := E) (t • (X : 𝔤))) x ∈
          S.map (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
            (Specs.GeoEleven.Exponential.expValue (E := E) (t • (X : 𝔤)))).toLinearMap :=
      Submodule.mem_map_of_mem hx
    rw [hMap] at hMem
    exact hMem
  have hExpK (X : subgroupLieSubmodule (E := E) H) : subgroupExp H hH X 1 ∈ K := by
    change stable (Exponential.exp (E := E) ((1 : ℝ) • (X : 𝔤))) ∧
      stable (Exponential.exp (E := E) ((1 : ℝ) • (X : 𝔤)))⁻¹
    refine ⟨hexp X 1, ?_⟩
    rw [← Exponential.exp_neg, ← neg_smul]
    exact hexp X (-1)
  have hK : h ∈ K := component_subset_of_subgroupExp (E := E) H hH K hExpK hh
  change stable h ∧ stable (h : G)⁻¹ at hK
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hK.1 x hx
  · intro x hx
    refine ⟨adjointLinear (E := E) (h : G)⁻¹ x, hK.2 x hx, ?_⟩
    change adjointLinear (E := E) (h : G) (adjointLinear (E := E) (h : G)⁻¹ x) = x
    rw [← adjoint_mul_apply, mul_inv_cancel, adjoint_one_apply]

section InnerProduct

variable {H : Subgroup G} (P : ReductivePresentation (E := E) H)

local notation "ρ" => P.adjointOnComplement

private abbrev complementInModel : Submodule ℝ E := P.m

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
private theorem complementAction_one (x : P.m) : ρ 1 x = x := by
  apply Subtype.ext
  exact adjoint_one_apply (E := E) (G := G) (x : 𝔤)

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
private theorem complementAction_mul (a b : H) (x : P.m) : ρ (a * b) x = ρ a (ρ b x) := by
  apply Subtype.ext
  exact adjoint_mul_apply (E := E) (a : G) (b : G) (x : 𝔤)

private theorem hasDerivAt_adjointSubgroupExp (hH : IsClosed (H : Set G))
    (X : subgroupLieSubmodule (E := E) H) (x : E) (t : ℝ) :
    HasDerivAt (fun s => adjointLinear (E := E) (subgroupExp H hH X s : G) x)
      (adOperator (E := E) (G := G) (X : 𝔤)
        (adjointLinear (E := E) (subgroupExp H hH X t : G) x)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := adOperator (E := E) (G := G) (X : 𝔤)
  have hExp (s : ℝ) :
      adjointLinear (E := E) (subgroupExp H hH X s : G) =
        NormedSpace.exp (s • A) := by
    change Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
      (Specs.GeoEleven.Exponential.expValue (E := E) (s • (X : 𝔤))) = _
    rw [adjoint_exp]
    congr 1
    apply ContinuousLinearMap.ext
    intro y
    change Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G)
      (s • (X : 𝔤)) y = s • (Specs.GeoEleven.InfinitesimalAdjoint.adValue
        (E := E) (G := G) (X : 𝔤) y)
    rw [map_smul]
    rfl
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hd := ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (fun s => NormedSpace.exp (s • A) x)
    (A (NormedSpace.exp (t • A) x)) t at hd
  simpa only [← hExp] using hd

private theorem hasDerivAt_complementAction
    (X : subgroupLieSubmodule (E := E) H) (x : P.m) (t : ℝ) :
    HasDerivAt (fun s => (show complementInModel P from ρ (subgroupExp H P.isClosed X s) x))
      (P.projM ⁅(X : 𝔤), ((ρ (subgroupExp H P.isClosed X t) x : P.m) : 𝔤)⁆) t := by
  let p : E →L[ℝ] complementInModel P :=
    LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] complementInModel P from P.projM)
  have hCurve : (fun s => p (adjointLinear (E := E) (subgroupExp H P.isClosed X s : G)
      (x : 𝔤))) = fun s => (show complementInModel P from ρ (subgroupExp H P.isClosed X s) x) := by
    funext s
    change P.projM ((ρ (subgroupExp H P.isClosed X s) x : P.m) : 𝔤) = _
    exact Submodule.projectionOnto_apply_left P.isCompl.symm _
  rw [← hCurve]
  exact p.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_adjointSubgroupExp P.isClosed X x.val t)

/-- The projected infinitesimal action on the reductive complement agrees with the
ambient bracket. This identifies the operator in the inner product criterion. -/
theorem ReductivePresentation.coe_projM_lie
    (X : subgroupLieSubmodule (E := E) H) (x : P.m) :
    (P.projM ⁅(X : 𝔤), (x : 𝔤)⁆ : 𝔤) = ⁅(X : 𝔤), (x : 𝔤)⁆ := by
  let i : complementInModel P →L[ℝ] E := (complementInModel P).subtypeL
  have hComplement := i.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_complementAction P X x 0)
  have hAmbient := hasDerivAt_adjointSubgroupExp P.isClosed X x.val 0
  have he := hComplement.unique hAmbient
  change (P.projM ⁅(X : 𝔤), (ρ (subgroupExp H P.isClosed X 0) x : 𝔤)⁆ : 𝔤) =
    ⁅(X : 𝔤), (ρ (subgroupExp H P.isClosed X 0) x : 𝔤)⁆ at he
  simpa only [subgroupExp_zero, complementAction_one] using he

private theorem hasDerivAt_bilinForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) {f g : ℝ → V}
    {f' g' : V} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => B (f s) (g s)) (B f' (g t) + B (f t) g') t := by
  let Bc : V →L[ℝ] V →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).toLinearMap.comp B)
  exact (Bc.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

private theorem hasDerivAt_complementPairing (B : LinearMap.BilinForm ℝ P.m)
    (X : subgroupLieSubmodule (E := E) H) (x y : P.m) (t : ℝ) :
    let f := fun s z => ρ (subgroupExp H P.isClosed X s) z
    HasDerivAt (fun s => B (f s x) (f s y))
      (B (P.projM ⁅(X : 𝔤), (f t x : 𝔤)⁆) (f t y) +
        B (f t x) (P.projM ⁅(X : 𝔤), (f t y : 𝔤)⁆)) t := by
  exact hasDerivAt_bilinForm (V := complementInModel P) B
    (hasDerivAt_complementAction P X x t) (hasDerivAt_complementAction P X y t)

end InnerProduct

/-- The identity component fixes the inner product exactly when its infinitesimal action
is skew-adjoint. -/
theorem invariantInnerProductIdentityComponent_iff : invariantInnerProductIdentityComponent_iffType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P B _ _
  change ReductivePresentation (E := E) H at P
  constructor
  · intro hInv X x y
    have hCurve : (fun t => B (P.adjointOnComplement (subgroupExp H P.isClosed X t) x)
        (P.adjointOnComplement (subgroupExp H P.isClosed X t) y)) =
        fun _ : ℝ => B x y := by
      funext t
      exact hInv _ (subgroupExp_mem_component H P.isClosed X t) x y
    have hd := hasDerivAt_complementPairing P B X x y 0
    dsimp only at hd
    rw [hCurve, subgroupExp_zero, complementAction_one, complementAction_one] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (B x y))
  · intro hSkew h hh
    let ρ := P.adjointOnComplement
    let preserves (a : H) := ∀ x y : P.m, B (ρ a x) (ρ a y) = B x y
    let K : Subgroup H :=
      { carrier := { a | preserves a }
        one_mem' := by
          intro x y
          simp only [ρ, complementAction_one]
        mul_mem' := by
          intro a b ha hb x y
          change B (P.adjointOnComplement (a * b) x) (P.adjointOnComplement (a * b) y) = _
          rw [complementAction_mul, complementAction_mul]
          exact (ha _ _).trans (hb _ _)
        inv_mem' := by
          intro a ha x y
          have he := ha (ρ a⁻¹ x) (ρ a⁻¹ y)
          change B (P.adjointOnComplement a (P.adjointOnComplement a⁻¹ x))
            (P.adjointOnComplement a (P.adjointOnComplement a⁻¹ y)) = _ at he
          rw [← complementAction_mul, ← complementAction_mul, mul_inv_cancel,
            complementAction_one, complementAction_one] at he
          exact he.symm }
    have hAll : ∀ X : subgroupLieSubmodule (E := E) H, subgroupExp H P.isClosed X 1 ∈ K := by
      intro X x y
      let f := fun t => B (ρ (subgroupExp H P.isClosed X t) x)
        (ρ (subgroupExp H P.isClosed X t) y)
      have hd (t : ℝ) : HasDerivAt f 0 t := by
        have ht := hasDerivAt_complementPairing P B X x y t
        dsimp only at ht
        rwa [hSkew] at ht
      have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) 1 0
      simpa only [f, ρ, subgroupExp_zero, complementAction_one] using he
    exact component_subset_of_subgroupExp (E := E) H P.isClosed K hAll hh

end GeoEleven
