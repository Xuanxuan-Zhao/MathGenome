import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylChambers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.PeriodNormalization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylFaithful
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MirrorTransitivity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.RootReflections
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold TensorProduct InnerProductSpace
open Set Function

namespace GeoEleven.C05

open Specs.GeoEleven
open Specs.GeoEleven.C05.WeylChambers
open Specs.GeoEleven.C05.RootReflections
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.WeylDefs
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open GeoEleven.D01.MirrorChambers

open private weylLie_intertwines weylTorusAction_smooth_of_embedding from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylFaithful
open private complexAdjointHom complexAdjoint_tmul complexAdjoint_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
open private radian_eq from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.PeriodNormalization
open private character_coe_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition

set_option linter.style.haveILetI false

noncomputable section

private theorem isometry_eq_reflection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ)
    (a : E ≃ₗᵢ[ℝ] E) (v : E) (hv : f v ≠ 0) (hneg : a v = -v)
    (hfix : ∀ x ∈ f.ker, a x = x) : a = f.ker.reflection := by
  have hvperp : v ∈ f.kerᗮ := by
    intro x hx
    have h := a.inner_map_map x v
    rw [hfix x hx, hneg, inner_neg_right] at h
    linarith
  ext x
  let c := f x / f v
  let y := x - c • v
  have hy : y ∈ f.ker := by
    change f (x - c • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]
  have hx : x = y + c • v := (sub_add_cancel x (c • v)).symm
  have hrv := f.ker.reflection_mem_subspace_orthogonalComplement_eq_neg hvperp
  have hry := f.ker.reflection_mem_subspace_eq_self hy
  change a x = f.ker.reflection x
  rw [hx, map_add, map_add, map_smul, map_smul, hfix y hy, hneg, hry, hrv]

private theorem chamber_transporter {W ι E : Type*} [Group W] [Finite W] [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (forms : ι → E →ₗ[ℝ] ℝ) (act : W →* (E ≃ₗᵢ[ℝ] E)) (s : ι → W)
    (hf : ∀ i, forms i ≠ 0)
    (hp : ∀ w i, ∃ j, act w '' ((forms i).ker : Set E) = (forms j).ker)
    (hs : ∀ i, act (s i) = (forms i).ker.reflection)
    {x y : E} (hx : x ∈ regularSet forms) (hy : y ∈ regularSet forms) :
    ∃ w ∈ Subgroup.closure (range s),
      act w '' connectedComponentIn (regularSet forms) x =
        connectedComponentIn (regularSet forms) y := by
  haveI : Finite act.range := Finite.of_surjective act.rangeRestrict
    (MonoidHom.rangeRestrict_surjective act)
  have hperm : ∀ g ∈ act.range, ∀ i, ∃ j,
      g '' ((forms i).ker : Set E) = (forms j).ker := by
    rintro g ⟨w, rfl⟩
    exact hp w
  have href : ∀ i, (forms i).ker.reflection ∈ act.range := fun i => ⟨s i, hs i⟩
  obtain ⟨g, hg, _, hxy, _⟩ :=
    GeoEleven.D01.MirrorTransitivity.exists_reflection_product forms act.range hf hperm href x hx y hy
  have hset : range (fun i => (forms i).ker.reflection) = act '' range s := by
    rw [← range_comp]
    exact congrArg range (funext fun i => (hs i).symm)
  rw [hset, ← MonoidHom.map_closure] at hg
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨w, hw, hxy⟩

@[instance_reducible] private def metricCore {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ x y, b x y = b y x)
    (hp : ∀ x ≠ 0, 0 < b x x) : InnerProductSpace.Core ℝ E where
  inner x y := b x y
  conj_inner_symm x y := hs y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst x
      simp
    · exact (hp x hx).le
  definite x hx := by
    by_contra hn
    exact (hp x hn).ne' hx
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl

@[instance_reducible] private def restrictCore {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (b : InnerProductSpace.Core ℝ E)
    (d : F →ₗ[ℝ] E) (hd : Injective d) : InnerProductSpace.Core ℝ F where
  inner x y := b.inner (d x) (d y)
  conj_inner_symm x y := b.conj_inner_symm _ _
  re_inner_nonneg x := b.re_inner_nonneg _
  definite x hx := hd ((b.definite _ hx).trans (map_zero d).symm)
  add_left x y z := by rw [map_add]; exact b.add_left _ _ _
  smul_left x y r := by rw [map_smul]; exact b.smul_left _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
theorem weylChambers : weylChambersType := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  obtain ⟨sc, grpSU, δ, hδ, sm, hsm, hexp, n, hn, hTor⟩ :=
    rootReflections (V := V) (G := G)
  letI : ChartedSpace Specs.GeoEleven.C05.CompactCoroot.SU2Model
    Specs.GeoEleven.QuaternionMatrices.SU₂ := sc
  letI : LieGroup 𝓘(ℝ, Specs.GeoEleven.C05.CompactCoroot.SU2Model) ∞
    Specs.GeoEleven.QuaternionMatrices.SU₂ := grpSU
  obtain ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, hRefl⟩ := hTor T hT
  let U : Submodule ℝ V := A.toSubmodule
  haveI : FiniteDimensional ℝ A := FiniteDimensional.of_injective
    A.incl.toLinearMap Subtype.val_injective
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grpT
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  refine ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, ?_⟩
  let N := Subgroup.normalizer (T : Set G)
  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
  let R := {χ : SmoothCharacterValue U T // χ ≠ 0 ∧ W χ ≠ ⊥}
  let f : R → A →ₗ[ℝ] ℝ := fun χ =>
    (realCharacterValue χ.val).comp e.symm.toLinearMap
  letI : InnerProductSpace.Core ℂ (ℂ ⊗[ℝ] V) := core
  letI : NormedSpace ℝ (space L) := NormedSpace.restrictScalars ℝ ℂ _
  let Z := complexAdjointHom (E := V) (G := G)
  have hZ (t : T) : (ρ t).toLinearEquiv.toLinearMap = (Z t.val).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    exact (hρ t z x).trans (complexAdjoint_tmul (E := V) (t : G) z x).symm
  have hZapply (t : T) (x : space L) : ρ t x = Z t.val x :=
    LinearMap.congr_fun (hZ t) x
  have hρsm (x : space L) : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, space L) ∞ (fun t => ρ t x) := by
    simp only [hZapply]
    exact complexAdjoint_smooth (E := V) (core := core) (T.subtype : T → G) emb.1.1 x
  letI : FiniteDimensional ℂ (space L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  have hfiniteR : Finite R := by
    have hfinite := (GeoEleven.TorusWeightDecomposition.weightDecomposition ρ hρsm).1
    exact Set.Finite.subset hfinite (fun _ h => h.2)
  -- Transport the differentiated conjugation action to the full torus Lie algebra.
  let d (w : WeylGroupValue T) : U →L[ℝ] U := weylLieDifferentialValue hT.1 w
  obtain ⟨hd1, hdm⟩ := weylLieDifferential_action_of_embedding emb hT.1
  have hd_inv (w : WeylGroupValue T) (x : U) : d w⁻¹ (d w x) = x := by
    have h := (hdm w⁻¹ w).symm
    rw [inv_mul_cancel, hd1] at h
    exact DFunLike.congr_fun h x
  let a (w : WeylGroupValue T) : U ≃ₗ[ℝ] U :=
    { (d w).toLinearMap with
      invFun := d w⁻¹
      left_inv := hd_inv w
      right_inv := fun x => by
        change d w (d w⁻¹ x) = x
        simpa only [inv_inv] using hd_inv w⁻¹ x }
  let b (w : WeylGroupValue T) : A ≃ₗ[ℝ] A := (e.symm.trans (a w)).trans e
  have hb (w : WeylGroupValue T) (x : A) : b w x = e (d w (e.symm x)) := rfl
  have hbrep (g : N) (x : A) :
      (b (weylGroupMkValue T g) x : L) = Adjoint.adjointLinearValue (E := V) (g : G) (x : L) := by
    let D := LieGroups.groupHomDifferentialValue (E := U) (F := V) T.subtype
    calc
      (b (weylGroupMkValue T g) x : L) = D (d (weylGroupMkValue T g) (e.symm x)) := he _
      _ = Adjoint.adjointLinearValue (E := V) (g : G) (D (e.symm x)) :=
        weylLie_intertwines (E := V) (F := U) emb hT.1 g (e.symm x)
      _ = Adjoint.adjointLinearValue (E := V) (g : G) (x : L) := by
        have hx : (x : L) = D (e.symm x) := by
          simpa only [e.apply_symm_apply] using he (e.symm x)
        exact congrArg (fun z : L => Adjoint.adjointLinearValue (E := V) (g : G) z) hx.symm
  have hb1 (x : A) : b 1 x = x := by
    rw [hb, show d 1 = ContinuousLinearMap.id ℝ U from hd1]
    exact e.apply_symm_apply x
  have hbm (w z : WeylGroupValue T) (x : A) : b (w * z) x = b w (b z x) := by
    rw [hb, hb, hb, e.symm_apply_apply, show d (w * z) = (d w).comp (d z) from hdm w z]
    rfl
  -- The normalized coroot velocity lies off its mirror by the pairing identity.
  have hchar (χ : R) : ∃ v : U, ∃ c : SmoothCocharacterValue U T, ∃ g : N,
      f χ (e v) ≠ 0 ∧ characterPairingValue χ.val c = 2 ∧
        ReflectsRoot (V := V) hT.1 χ.val v (g : G) c := by
    obtain ⟨⟨u, w, huw, hu, hw⟩, v, c, hv, hc, hp, ht⟩ := hRefl χ
    obtain ⟨_, _, φ, _, _, _, _, _, _, hφ⟩ := ht u w huw hu hw
    rcases hφ.2.2 with ⟨hg, _⟩
    obtain ⟨l, ⟨_, hl, hdif⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm χ.val
    have hPair := (GeoEleven.C05.TorusLattices.pairingInteger χ.val c l v hl hc).2
    refine ⟨v, c, ⟨φ.val n, hg⟩, ?_, hp, hφ⟩
    change realCharacterValue χ.val (e.symm (e v)) ≠ 0
    rw [e.symm_apply_apply]
    rw [hp] at hPair
    exact fun hz => by
      have heq : (2 * Real.pi) * realCharacterValue χ.val v = l v :=
        radian_eq hdif v
      rw [hz, mul_zero, ← hPair] at heq
      norm_num at heq
  choose velocities coroots reps hvel hpair href using hchar
  have hf (χ : R) : f χ ≠ 0 := by
    intro heq
    exact hvel χ (DFunLike.congr_fun heq (e (velocities χ)))
  have hker (χ : R) (x : A) :
      x ∈ (f χ).ker ↔ characterDifferentialValue χ.val (e.symm x) = 0 := by
    change realCharacterValue χ.val (e.symm x) = 0 ↔ _
    rw [(GeoEleven.D02.PeriodNormalization.realCharacterFormula χ.val (e.symm x)).2]
    have hne : (2 * (Real.pi : ℂ)) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [mul_eq_zero, or_iff_right hne, Complex.ofReal_eq_zero]
  have hfix (χ : R) (x : A) (hx : x ∈ (f χ).ker) :
      b (weylGroupMkValue T (reps χ)) x = x := by
    apply Subtype.ext
    rw [hbrep]
    have hp := (href χ).1 (e.symm x) ((hker χ x).mp hx)
    rw [← he, e.apply_symm_apply] at hp
    exact hp
  have hneg (χ : R) :
      b (weylGroupMkValue T (reps χ)) (e (velocities χ)) = -(e (velocities χ)) := by
    apply Subtype.ext
    rw [hbrep]
    have hp := (href χ).2.1
    rw [← he] at hp
    exact hp
  -- Conjugating a weight vector transports its character by inverse pullback.
  have hpermB (w : WeylGroupValue T) (χ : R) :
      ∃ ψ : R, ∀ x : A, f ψ (b w x) = f χ x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf N) w
    let w := weylGroupMkValue T g
    let c (z : WeylGroupValue T) : MulAut T := weylTorusActionValue hT.1 z
    have hcs (z : WeylGroupValue T) : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, U) ∞ (c z : T → T) :=
      weylTorusAction_smooth_of_embedding emb hT.1 z
    have hcInv (t : T) : c w⁻¹ (c w t) = t := by
      change (c w⁻¹ * c w) t = t
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    let ψ : SmoothCharacterValue U T :=
      Additive.ofMul ⟨(characterHomValue χ.val).comp (c w⁻¹).toMonoidHom,
        (GeoEleven.characterHom_smooth χ.val).comp (hcs w⁻¹)⟩
    have hψ (t : T) : characterHomValue ψ (c w t) = characterHomValue χ.val t := by
      change characterHomValue χ.val (c w⁻¹ (c w t)) = _
      rw [hcInv]
    have hψ0 : ψ ≠ 0 := by
      intro hzero
      apply χ.property.1
      apply Subtype.ext
      apply MonoidHom.ext
      intro t
      change characterHomValue χ.val t = 1
      rw [← hψ, hzero]
      rfl
    have hconj (t : T) : (c w⁻¹ t : G) = (g : G)⁻¹ * (t : G) * g := by
      change (weylTorusActionValue hT.1 ((weylGroupMkValue T) g)⁻¹ t : G) = _
      rw [← map_inv]
      change (weylTorusAction hT.1 (weylGroupMk T g⁻¹) t : G) = _
      simpa only [Subgroup.coe_inv, inv_inv] using weylTorusAction_mk hT.1 g⁻¹ t
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.property.2
    have hzu : Z (g : G) u ∈ W ψ := by
      intro t
      have hχ := hu (c w⁻¹ t)
      change ρ (c w⁻¹ t) u = (characterHomValue χ.val (c w⁻¹ t) : ℂ) • u at hχ
      change ρ t (Z (g : G) u) = (characterHomValue χ.val (c w⁻¹ t) : ℂ) • Z (g : G) u
      rw [hZapply] at hχ ⊢
      have hmul : (t : G) * (g : G) = (g : G) * (c w⁻¹ t : G) := by
        rw [hconj]
        group
      calc
        Z (t : G) (Z (g : G) u) = Z ((t : G) * (g : G)) u := by rw [map_mul]; rfl
        _ = Z (g : G) (Z (c w⁻¹ t : G) u) := by rw [hmul, map_mul]; rfl
        _ = _ := by rw [hχ, map_smul]
    have hψW : W ψ ≠ ⊥ := by
      intro hbot
      rw [hbot] at hzu
      exact hu0 ((Z (g : G)).map_eq_zero_iff.mp ((Submodule.mem_bot ℂ).mp hzu))
    refine ⟨⟨ψ, hψ0, hψW⟩, ?_⟩
    intro x
    have hdif : characterDifferentialValue ψ (d w (e.symm x)) =
        characterDifferentialValue χ.val (e.symm x) := by
      have hh := mvfderiv_comp_apply_of_eq (1 : T)
        ((character_coe_smooth ψ).mdifferentiableAt (by simp))
        ((hcs w).mdifferentiableAt (by simp)) ((c w).map_one) (e.symm x)
      change (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, ℂ)
        (fun t => (characterHomValue ψ (c w t) : ℂ)) 1) (e.symm x) = _ at hh
      rw [show (fun t => (characterHomValue ψ (c w t) : ℂ)) =
        (fun t => (characterHomValue χ.val t : ℂ)) from funext fun t =>
          congrArg (fun z : Circle => (z : ℂ)) (hψ t)] at hh
      change characterDifferentialValue ψ
        (groupHomDifferential (E := U) (F := U) (c w).toMonoidHom (e.symm x)) = _
      rw [groupHomDifferential_apply (c w).toMonoidHom]
      exact hh.symm
    change realCharacterValue ψ (e.symm (b w x)) = realCharacterValue χ.val (e.symm x)
    rw [hb, e.symm_apply_apply]
    exact congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ * z.im) hdif
  obtain ⟨m, hm, hm'⟩ :=
    GeoEleven.C06.BiInvariantMetric.exists_biInvariantMetric (E := V) (G := G)
  let ambient : InnerProductSpace.Core ℝ L :=
    metricCore (m.inner 1).toBilinForm (m.symm 1) (m.pos 1)
  have hInv : ∀ (g : G) (x y : L),
      ambient.inner (Adjoint.adjointLinearValue (E := V) g x)
        (Adjoint.adjointLinearValue (E := V) g y) = ambient.inner x y :=
    (GeoEleven.C06.BiInvariantMetric.rightInvariant_iff_adInvariant (E := V) (G := G) m hm).mp hm'
  let restricted : InnerProductSpace.Core ℝ A := restrictCore ambient A.incl.toLinearMap Subtype.val_injective
  refine ⟨ambient, hInv, restricted, fun _ _ => rfl, ?_⟩
  -- The restricted invariant metric induces the existing topology in finite dimension.
  let originalTopology : TopologicalSpace A := inferInstance
  have hOriginal : originalTopology = moduleTopology ℝ U := by
    letI : IsModuleTopology ℝ U := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ U
  letI := restricted.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore restricted.toCore
  let metricTopology : TopologicalSpace A :=
    restricted.toNormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hMetric : metricTopology = moduleTopology ℝ A := by
    letI : TopologicalSpace A := metricTopology
    letI : IsModuleTopology ℝ A := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ A
  have hTopology := hOriginal.trans hMetric.symm
  let iso (w : WeylGroupValue T) : A ≃ₗᵢ[ℝ] A :=
    (b w).isometryOfInner (by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf N) w
      intro x y
      change ambient.inner (b (weylGroupMkValue T g) x).val (b (weylGroupMkValue T g) y).val =
        ambient.inner x.val y.val
      rw [hbrep, hbrep, hInv])
  let act : WeylGroupValue T →* (A ≃ₗᵢ[ℝ] A) :=
    { toFun := iso
      map_one' := LinearIsometryEquiv.ext hb1
      map_mul' := fun w z => LinearIsometryEquiv.ext (hbm w z) }
  let s (χ : R) := weylGroupMkValue T (reps χ)
  haveI : Finite (WeylGroupValue T) := weylGroup_finite (E := V) (G := G) hT
  haveI : Finite R := hfiniteR
  letI (χ : R) : (f χ).ker.HasOrthogonalProjection := by
    letI : CompleteSpace (f χ).ker := FiniteDimensional.complete ℝ _
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace (f χ).ker
  have hs (χ : R) : act (s χ) = (f χ).ker.reflection :=
    isometry_eq_reflection _ _ _ (hvel χ) (hneg χ) (hfix χ)
  have hperm : ∀ w χ, ∃ ψ : R, act w '' ((f χ).ker : Set A) = (f ψ).ker := by
    intro w χ
    obtain ⟨ψ, hψ⟩ := hpermB w χ
    refine ⟨ψ, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change f ψ (b w x) = 0
      exact (hψ x).trans hx
    · intro hy
      refine ⟨(b w).symm y, ?_, (b w).apply_symm_apply y⟩
      change f χ ((b w).symm y) = 0
      rw [← hψ, (b w).apply_symm_apply]
      exact hy
  refine ⟨act, s, inferInstance, inferInstance, hbrep, hf, hperm, ?_, ?_, ?_, ?_⟩
  · exact fun χ => ⟨hs χ, velocities χ, coroots χ, reps χ, rfl, hpair χ, href χ⟩
  · change ∀ x ∈ regularSet f,
      @IsOpen A originalTopology (@connectedComponentIn A originalTopology (regularSet f) x) ∧
        Convex ℝ (@connectedComponentIn A originalTopology (regularSet f) x)
    rw [hTopology]
    exact fun x hx => ⟨isOpen_component f hf x hx, convex_component f hf x hx⟩
  · change ∀ x ∈ regularSet f, ∀ y ∈ regularSet f,
      ∃ w ∈ Subgroup.closure (range s),
        act w '' @connectedComponentIn A originalTopology (regularSet f) x =
          @connectedComponentIn A originalTopology (regularSet f) y
    rw [hTopology]
    exact fun x hx y hy => chamber_transporter f act s hf hperm hs hx hy
  · intro hEmpty x
    have he : regularSet f = univ := by
      ext y
      exact ⟨fun _ => trivial, fun _ i => isEmptyElim i⟩
    change @connectedComponentIn A originalTopology (regularSet f) x = univ
    rw [hTopology, he]
    letI : TopologicalSpace A := metricTopology
    letI : PathConnectedSpace A := IsTopologicalAddGroup.pathConnectedSpace (E := A)
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

end

end GeoEleven.C05
