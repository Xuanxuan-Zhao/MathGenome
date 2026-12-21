import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanConjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeyl
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SingularWeylOrbits
import Mathlib.Analysis.Calculus.MeanValue

open scoped ContDiff Manifold
open Set NormedSpace

noncomputable section

namespace GeoEleven.D01.SingularWeylOrbits

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie (identityComponentValue)
open Specs.GeoEleven.D01.CartanData (Data kValue pValue killingFormValue)
open Specs.GeoEleven.D01.RestrictedWeyl
open Specs.GeoEleven.D01.CartanConjugacy (adjointMap)
open Specs.GeoEleven.D01.SingularWeylOrbits

open private compact_mem_iff_commutes adjointLieEquiv adjointLieEquiv_apply preserves_p
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanConjugacy

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

universe u v

section

variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G
local instance : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
local instance : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
variable [IsTopologicalGroup G]

private theorem mem_cartan (d : Data L) (A : G →* identityComponentValue L)
    (hA : ∀ (g : G) (x : L), (A g).val.val x = adjointMap (E := E) g x)
    (g : G) :
    g ∈ cartanSubgroupValue d A ↔
      ∀ x : L, d.theta (adjointMap (E := E) g x) = adjointMap (E := E) g (d.theta x) := by
  change (A g).val ∈ Specs.GeoEleven.D01.AdjointPolar.compactSubgroupValue d ↔ _
  simpa only [hA] using compact_mem_iff_commutes d (A g)

private theorem mem_stabilizer (d : Data L) (A : G →* identityComponentValue L)
    (hA : ∀ (g : G) (x : L), (A g).val.val x = adjointMap (E := E) g x)
    (Y : L) (g : G) :
    g ∈ stabilizer d A Y ↔ g ∈ cartanSubgroupValue d A ∧ adjointMap (E := E) g Y = Y := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.property, (hA k Y).symm.trans hk⟩
  · rintro ⟨hg, hfix⟩
    exact ⟨⟨g, hg⟩, (hA g Y).trans hfix, rfl⟩

private theorem continuous_adjoint_apply (Y : L) :
    Continuous (fun g : G => (show E from adjointMap (E := E) g Y)) :=
  (ContinuousLinearMap.apply ℝ E Y).continuous.comp
    (GeoEleven.contMDiff_adjointLinear (E := E) (G := G)).continuous

private theorem stabilizer_compact [ConnectedSpace G]
    (d : Data L) (A : G →* identityComponentValue L)
    (hA : ∀ (g : G) (x : L), (A g).val.val x = adjointMap (E := E) g x)
    (hc : (Subgroup.center G : Set G).Finite) (Y : L) :
    IsCompact (stabilizer d A Y : Set G) := by
  obtain ⟨A', hA', hK, _⟩ := CartanPolar.cartanPolar (E := E) (G := G) d hc
  change IsCompact (cartanSubgroupValue d A' : Set G) at hK
  have heq : cartanSubgroupValue d A = cartanSubgroupValue d A' := by
    ext g
    rw [mem_cartan d A hA, mem_cartan d A' hA']
  have hset : (stabilizer d A Y : Set G) = (cartanSubgroupValue d A : Set G) ∩
      {g | (show E from adjointMap (E := E) g Y) = (show E from Y)} := by
    ext g
    exact mem_stabilizer d A hA Y g
  rw [hset, heq]
  exact hK.inter_right (isClosed_eq (continuous_adjoint_apply Y) continuous_const)

private theorem component_compact (S : Subgroup G) (hS : IsCompact (S : Set G)) :
    IsCompact (↑((Subgroup.connectedComponentOfOne S).map S.subtype) : Set G) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

private theorem adjoint_curve (Z y : L) (t : ℝ) :
    adjointMap (E := E) (G := G) (Exponential.expValue (E := E) (t • Z)) y =
      (show L from exp (t • AdExp.adOperatorValue (E := E) (G := G) Z) y) := by
  change (Adjoint.adjointLinearValue (E := E) (Exponential.expValue (E := E) (t • Z))) y = _
  rw [GeoEleven.adjoint_exp]
  congr 1
  congr 1
  ext z
  change (⁅t • Z, (show L from z)⁆ : L) = t • (⁅Z, (show L from z)⁆ : L)
  exact smul_lie t Z (show L from z)

private theorem adjoint_curve_deriv (Z y : L) :
    HasDerivAt (fun t : ℝ => (show E from
      adjointMap (E := E) (G := G) (Exponential.expValue (E := E) (t • Z)) y))
      (show E from (⁅Z, y⁆ : L)) 0 := by
  let D := AdExp.adOperatorValue (E := E) (G := G) Z
  have hd : HasDerivAt (fun t : ℝ => exp (t • D)) D 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const D (0 : ℝ)
  have h := (ContinuousLinearMap.apply ℝ E y).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t : ℝ => exp (t • D) y) (show E from (⁅Z, y⁆ : L)) 0 at h
  simpa only [adjoint_curve] using h

private theorem exp_fixes (Z y : L) (hy : ⁅Z, y⁆ = 0) (t : ℝ) :
    adjointMap (E := E) (G := G) (Exponential.expValue (E := E) (t • Z)) y = y := by
  let D := AdExp.adOperatorValue (E := E) (G := G) Z
  let f (s : ℝ) := exp (s • D) y
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have h := (ContinuousLinearMap.apply ℝ E y).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const D s)
    change HasDerivAt f (exp (s • D) (D y)) s at h
    simpa only [show D y = 0 from hy, map_zero] using h
  rw [adjoint_curve]
  exact (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0).trans (by simp [f])

private theorem exp_mem_cartan (d : Data L) (A : G →* identityComponentValue L)
    (hA : ∀ (g : G) (x : L), (A g).val.val x = adjointMap (E := E) g x)
    (Z : L) (hZ : Z ∈ kValue L d) (t : ℝ) :
    Exponential.expValue (E := E) (t • Z) ∈ cartanSubgroupValue d A := by
  let T₀ : E →ₗ[ℝ] E := d.theta.toLinearEquiv.toLinearMap
  let T : E →L[ℝ] E := T₀.toContinuousLinearMap
  let D := AdExp.adOperatorValue (E := E) (G := G) Z
  have h : Commute T D := by
    show T * D = D * T
    ext y
    change d.theta ⁅Z, (show L from y)⁆ = ⁅Z, d.theta (show L from y)⁆
    rw [d.theta.map_lie, (CartanAlgebra.mem_k_iff d).mp hZ]
  apply (mem_cartan d A hA _).mpr
  intro y
  simp only [adjoint_curve]
  exact DFunLike.congr_fun (h.smul_right t).exp_right.eq y

private theorem directions_stabilizer (d : Data L) (A : G →* identityComponentValue L)
    (hA : ∀ (g : G) (x : L), (A g).val.val x = adjointMap (E := E) g x)
    (Y : L) :
    ClosedDirections.directionsValue (E := E) (stabilizer d A Y) =
      (↑(kValue L d ⊓ LinearMap.ker (LieAlgebra.ad ℝ L Y)) : Set L) := by
  ext Z
  constructor
  · intro hZ
    have hfix (t : ℝ) := (mem_stabilizer d A hA Y _).mp (hZ t)
    have hcomm (t : ℝ) := (mem_cartan d A hA _).mp (hfix t).1
    have hzY : ⁅Z, Y⁆ = 0 := by
      have hd := adjoint_curve_deriv Z Y
      rw [show (fun t : ℝ => (show E from adjointMap (E := E)
          (Exponential.expValue (E := E) (t • Z)) Y)) =
          (fun _ => (show E from Y)) from funext fun t => (hfix t).2] at hd
      exact hd.unique (hasDerivAt_const 0 (show E from Y))
    refine ⟨(CartanAlgebra.mem_k_iff d).mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · let T : E →L[ℝ] E := d.theta.toLinearEquiv.toLinearMap.toContinuousLinearMap
      have had (y : L) : d.theta ⁅Z, y⁆ = ⁅Z, d.theta y⁆ := by
        have hd := T.hasFDerivAt.comp_hasDerivAt 0 (adjoint_curve_deriv Z y)
        have hd' := adjoint_curve_deriv Z (d.theta y)
        have heq : (fun t : ℝ => T (adjointMap (E := E)
            (Exponential.expValue (E := E) (t • Z)) y)) =
            (fun t : ℝ => (show E from adjointMap (E := E)
              (Exponential.expValue (E := E) (t • Z)) (d.theta y))) :=
          funext fun t => hcomm t y
        rw [← heq] at hd'
        exact hd.unique hd'
      have hcentral : d.theta Z - Z ∈ LieAlgebra.center ℝ L := by
        rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
        intro y
        obtain ⟨x, rfl⟩ := d.theta.surjective y
        change ⁅d.theta x, d.theta Z - Z⁆ = 0
        rw [← lie_skew, sub_lie, ← d.theta.map_lie, had, sub_self, neg_zero]
      rw [GeoEleven.D02.SemisimpleAlgebra.semisimple_center_eq_bot ℝ L d.radical_eq_bot] at hcentral
      exact sub_eq_zero.mp ((LieSubmodule.mem_bot _).mp hcentral)
    · change ⁅Y, Z⁆ = 0
      rw [← lie_skew, hzY, neg_zero]
  · rintro ⟨hk, hY⟩
    have hZY : ⁅Z, Y⁆ = 0 := by
      have h : ⁅Y, Z⁆ = 0 := LinearMap.mem_ker.mp hY
      rw [← lie_skew, h, neg_zero]
    intro t
    exact (mem_stabilizer d A hA Y _).mpr
      ⟨exp_mem_cartan d A hA Z hk t, exp_fixes Z Y hZY t⟩

private theorem directions_component (S : Subgroup G) :
    ClosedDirections.directionsValue (E := E) ((Subgroup.connectedComponentOfOne S).map S.subtype) =
      ClosedDirections.directionsValue (E := E) S := by
  ext Z
  constructor
  · intro hZ t
    obtain ⟨s, _, heq⟩ := hZ t
    rw [← heq]
    exact s.property
  · intro hZ
    let γ (t : ℝ) : S := ⟨Exponential.expValue (E := E) (t • Z), hZ t⟩
    have hγ : Continuous γ := by
      apply Continuous.subtype_mk
      exact (GeoEleven.Exponential.contMDiff_exp (E := E) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)
    have hzero : γ 0 = 1 := by
      apply Subtype.ext
      change Exponential.exp (E := E) (G := G) ((0 : ℝ) • Z) = 1
      rw [zero_smul, GeoEleven.Exponential.exp_zero]
    intro t
    refine ⟨γ t, ?_, rfl⟩
    change γ t ∈ connectedComponent (1 : S)
    rw [← hzero]
    exact hγ.image_connectedComponent_subset 0 ⟨t, by simp, rfl⟩

private theorem embeddedLieAlgebra_of_directions (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (V : Submodule ℝ E)
    (hV : ClosedDirections.directionsValue (E := E) H = (↑V : Set E)) :
    IsEmbeddedLieAlgebra (E := E) H V := by
  obtain ⟨T, hT, c, m, g, hemb, he, _⟩ := GeoEleven.closedSubgroup.{u, v, 0, 0, 0} (E := E) H hH
  exact ⟨T, SetLike.coe_injective (hT.trans hV), c, m, g, hemb, he⟩

private theorem adjoint_mul_apply (g h : G) (x : L) :
    adjointMap (E := E) (g * h) x = adjointMap (E := E) g (adjointMap (E := E) h x) := by
  change (GeoEleven.adjoint (E := E) (g * h)).val x =
    (GeoEleven.adjoint (E := E) g).val ((GeoEleven.adjoint (E := E) h).val x)
  rw [map_mul]
  rfl

private theorem stationary_pairing (Q : Subgroup G) (hc : IsCompact (Q : Set G))
    (Y H : L) :
    ∃ g ∈ Q, ∀ Z ∈ ClosedDirections.directionsValue (E := E) Q,
      killingFormValue L ⁅Z, adjointMap (E := E) g Y⁆ H = 0 := by
  let B := killingFormValue L
  let P : E →L[ℝ] ℝ := (B.flip H).toContinuousLinearMap
  let f (g : G) := P (adjointMap (E := E) g Y)
  obtain ⟨g, hg, hmax⟩ := hc.exists_isMaxOn ⟨1, Q.one_mem⟩
    (P.continuous.comp (continuous_adjoint_apply Y)).continuousOn
  refine ⟨g, hg, ?_⟩
  intro Z hZ
  let curve (t : ℝ) : G := Exponential.expValue (E := E) (t • Z) * g
  have hcurve (t : ℝ) : curve t ∈ Q := Q.mul_mem (hZ t) hg
  have hzero : curve 0 = g := by
    change Exponential.exp (E := E) (G := G) ((0 : ℝ) • Z) * g = g
    rw [zero_smul, GeoEleven.Exponential.exp_zero, one_mul]
  have hlocal : IsLocalMax (f ∘ curve) 0 := by
    apply IsMaxOn.isLocalMax (s := univ) _ Filter.univ_mem
    apply isMaxOn_univ_iff.mpr
    intro t
    change f (curve t) ≤ f (curve 0)
    rw [hzero]
    exact hmax (hcurve t)
  apply hlocal.hasDerivAt_eq_zero
  change HasDerivAt (fun t : ℝ => P (adjointMap (E := E) (curve t) Y)) _ 0
  simp only [curve, adjoint_mul_apply]
  exact P.hasFDerivAt.comp_hasDerivAt 0 (adjoint_curve_deriv Z (adjointMap (E := E) g Y))

end

theorem stabilizer_lie_algebra : StabilizerLieAlgebra := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  intro d hc A hA Y
  have hS := stabilizer_compact d A hA hc Y
  have hH := component_compact _ hS
  have hdir := directions_stabilizer d A hA Y
  exact ⟨hS.isClosed, hH.isClosed,
    embeddedLieAlgebra_of_directions _ hS.isClosed _ hdir,
    embeddedLieAlgebra_of_directions _ hH.isClosed _ ((directions_component _).trans hdir)⟩

set_option maxHeartbeats 1200000 in
theorem normalize : Normalize := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  intro d hc A hA a ha X Y k hk
  let K := cartanSubgroupValue d A
  let ρ := cartanActionValue d A
  let S := stabilizer d A (Y : L)
  let Q := (Subgroup.connectedComponentOfOne S).map S.subtype
  obtain ⟨H, hH⟩ := RestrictedRegular.exists_regular L d a ha
  have hcentral := (RestrictedRegular.regular_centralizer L d a ha H hH).2.1
  have hkXY : adjointMap (E := E) (k : G) X = (Y : L) := (hA k X).symm.trans hk
  obtain ⟨g, hg, hstationary⟩ := stationary_pairing Q
    (component_compact S (stabilizer_compact d A hA hc (Y : L)))
    (adjointMap (E := E) (k : G) H) H
  obtain ⟨s, hs, rfl⟩ := hg
  have hs' := (mem_stabilizer d A hA (Y : L) (s : G)).mp s.property
  let gk : K := ⟨(s : G) * (k : G), K.mul_mem hs'.1 k.property⟩
  let e := adjointLieEquiv (E := E) (gk : G)
  have he (x : L) : e x = adjointMap (E := E) (gk : G) x := adjointLieEquiv_apply _ _
  have hρ (x : L) : ρ gk x = e x := (hA gk x).trans (he x).symm
  have heX : e (X : L) = (Y : L) := by
    rw [he]
    change adjointMap (E := E) ((s : G) * (k : G)) X = _
    rw [adjoint_mul_apply, hkXY, hs'.2]
  have hp (x : L) : e x ∈ pValue L d ↔ x ∈ pValue L d :=
    preserves_p d e.toLinearEquiv.toLinearMap
      (fun z => by simpa only [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, he] using
        (mem_cartan d A hA (gk : G)).mp gk.property z)
      e.injective x
  have hcomm₁ : ⁅(Y : L), (H : L)⁆ = 0 := ha.2.1 _ Y.property _ H.property
  have hcomm₂ : ⁅(Y : L), e (H : L)⁆ = 0 := by
    rw [← heX, ← e.map_lie, ha.2.1 _ X.property _ H.property, map_zero]
  let W : L := ⁅e (H : L), (H : L)⁆
  have hWk : W ∈ kValue L d :=
    CartanAlgebra.bracket_pp d ((hp _).mpr (ha.1 H.property)) (ha.1 H.property)
  have hWY : W ∈ LinearMap.ker (LieAlgebra.ad ℝ L (Y : L)) := by
    apply LinearMap.mem_ker.mpr
    change ⁅(Y : L), ⁅e (H : L), (H : L)⁆⁆ = 0
    rw [leibniz_lie, hcomm₁, hcomm₂, zero_lie, lie_zero, add_zero]
  have hWdir : W ∈ ClosedDirections.directionsValue (E := E) Q := by
    rw [directions_component, directions_stabilizer d A hA]
    exact ⟨hWk, hWY⟩
  have hstat : killingFormValue L ⁅W, e (H : L)⁆ H = 0 := by
    rw [he]
    change killingFormValue L ⁅W, adjointMap (E := E) ((s : G) * (k : G)) H⁆ H = 0
    rw [adjoint_mul_apply]
    exact hstationary W hWdir
  have hBW : killingFormValue L W W = 0 :=
    (LieModule.traceForm_apply_lie_apply ℝ L L W (e (H : L)) H).symm.trans hstat
  have hWzero : W = 0 := by
    by_contra hne
    exact (ne_of_lt (CartanAlgebra.killing_negative_on_k d hWk hne)) hBW
  have heH : e (H : L) ∈ a := by
    have hker : e (H : L) ∈ LinearMap.ker (LieAlgebra.ad ℝ L (H : L)) :=
      LinearMap.mem_ker.mpr (by
        change ⁅(H : L), e (H : L)⁆ = 0
        rw [← lie_skew, show ⁅e (H : L), (H : L)⁆ = 0 from hWzero, neg_zero])
    exact hcentral.le ⟨hker, (hp _).mpr (ha.1 H.property)⟩
  have hle : a ≤ a.map e.toLinearEquiv.toLinearMap := by
    intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    refine Submodule.mem_map.mpr ⟨y, ?_, rfl⟩
    rw [← hcentral]
    refine ⟨LinearMap.mem_ker.mpr ?_, (hp y).mp (ha.1 hx)⟩
    change ⁅(H : L), y⁆ = 0
    apply e.injective
    change e ⁅(H : L), y⁆ = e 0
    calc
      e ⁅(H : L), y⁆ = ⁅e (H : L), e y⁆ := e.map_lie _ _
      _ = 0 := ha.2.1 _ heH _ hx
      _ = e 0 := (map_zero e).symm
  have hmap : a.map e.toLinearEquiv.toLinearMap = a := by
    refine le_antisymm (ha.2.2 _ ?_ ?_ hle) hle
    · rintro _ ⟨y, hy, rfl⟩
      exact (hp y).mpr (ha.1 hy)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change ⁅e x, e y⁆ = 0
      rw [← e.map_lie, ha.2.1 x hx y hy, map_zero]
  have hn : gk ∈ normalizerValue ρ a := (RestrictedWeyl.mem_normalizer_iff ρ a gk).mpr (by
    have hmaps : (ρ gk).toLinearMap = e.toLinearEquiv.toLinearMap := LinearMap.ext hρ
    rwa [hmaps])
  refine ⟨⟨s, hs⟩, ⟨gk, hn⟩, rfl, Subtype.ext ?_⟩
  exact (hρ X).trans heX

theorem orbit_equivalence : OrbitEquivalence := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro d hc A hA a ha X Y
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨_, n, _, hn⟩ := normalize (E := E) (G := G) d hc A hA a ha X Y k hk
    exact ⟨QuotientGroup.mk n, hn⟩
  · rintro ⟨w, hw⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n.val, congrArg Subtype.val hw⟩

end GeoEleven.D01.SingularWeylOrbits
