import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantDensity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.HaarDensity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilLocalProduct
import Batteries.Tactic.OpenPrivate

open Function Set MeasureTheory Module
open scoped ContDiff Manifold Topology

namespace GeoEleven.WeilLocalProduct

open Specs.GeoEleven.DensityDefs Specs.GeoEleven.DensityMeasure
open Specs.GeoEleven.HaarDensity Specs.GeoEleven.InvariantDensity
open Specs.GeoEleven.WeilLocalProduct
open Specs.GeoEleven.DensityQuotient (ShortExactSequence)
open private pullback_trans pullback_refl fixed_iff_det positive_pullback actionDifferential_comp
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantDensity

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

/-- Pulling a quotient-normalized density back by a splitting gives a product density. -/
private theorem pullback_split
    {U V W X Y : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (S : ShortExactSequence U V W)
    (u : DensityValue U) (v : DensityValue V) (w : DensityValue W)
    (hw : S.IsQuotientDensity u v w)
    (a : X ≃ₗ[ℝ] W) (b : Y ≃ₗ[ℝ] U) (T : (X × Y) →ₗ[ℝ] V)
    (hproj : ∀ z, S.projection (T z) = a z.1)
    (hvert : ∀ y, T (0, y) = S.inclusion (b y)) :
    ∃ D : (X × Y) ≃ₗ[ℝ] V, D.toLinearMap = T ∧
      pullbackValue D v = GeoEleven.Density.prod (pullbackValue a w) (pullbackValue b u) := by
  let lift : W →ₗ[ℝ] V := T.comp ((LinearMap.inl ℝ X Y).comp a.symm.toLinearMap)
  have hlift (z : W) : S.projection (lift z) = z := by
    change S.projection (T (a.symm z, 0)) = z
    rw [hproj, a.apply_symm_apply]
  let D := (a.prodCongr b).trans (S.splitEquiv lift hlift)
  have hD (z : X × Y) : D z = T z := by
    change S.splitEquiv lift hlift (a z.1, b z.2) = T z
    rw [ShortExactSequence.splitEquiv_apply, ← hvert]
    change T (a.symm (a z.1), 0) + T (0, z.2) = T z
    rw [a.symm_apply_apply, ← map_add]
    congr 1
    simp
  refine ⟨D, LinearMap.ext hD, ?_⟩
  apply GeoEleven.Density.ext_at ((finBasis ℝ X).prod (finBasis ℝ Y))
  rw [GeoEleven.Density.prod_apply]
  let bx := finBasis ℝ X
  let by' := finBasis ℝ Y
  change v.val ((bx.prod by').map D) = w.val (bx.map a) * u.val (by'.map b)
  apply hw (bx.map a) (by'.map b)
  constructor
  · intro i
    simp [hD, hproj]
  · intro j
    simp [hD, hvert]

section Local

variable {E G F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (H : Subgroup G)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]
  [ChartedSpace F (G ⧸ H)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ H)]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [ChartedSpace K H] [IsManifold 𝓘(ℝ, K) ∞ H] [LieGroup 𝓘(ℝ, K) ∞ H]

local notation "Q" => G ⧸ H
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "GI" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "L" => 𝓘(ℝ, K)
local notation "P" => ModelWithCorners.prod J L

private theorem sectionProduct
    (hp : SmoothSubmersion GI J π)
    (hi : SmoothEmbedding L GI (H.subtype : H → G))
    (hs : ContMDiffSMul GI J ∞ G Q)
    (A : Submodule ℝ E) (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J (π 1))
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hint : ∀ (h : H) (w : E ⧸ A), e (ρ h w) =
      mfderiv J J (fun y : Q => (h : G) • y) (π 1) (e w))
    (S : ShortExactSequence (TangentSpace L (1 : H)) (TangentSpace GI (1 : G))
      (TangentSpace J (π 1)))
    (hinc : S.inclusion = (mfderiv L GI (H.subtype : H → G) 1).toLinearMap)
    (hproj : S.projection = (mfderiv GI J π 1).toLinearMap)
    (uG : DensityValue (TangentSpace GI (1 : G)))
    (uH : DensityValue (TangentSpace L (1 : H)))
    (dQ : DensityFieldValue (M := Q) J)
    (hd : IsInvariant H hs dQ) (hw : S.IsQuotientDensity uH uG (dQ (π 1))) :
    SectionProduct H hs A e ρ S (leftDensityValue uG) dQ (leftDensityValue uH) := by
  intro U s hU hsmooth hsec x hx h
  let f : Q × H → G := fun z => s z.1 * (z.2 : G)
  let g := f (x, h)
  -- Left translation sends the section point to the identity.
  let k : Q × H → G := fun z => g⁻¹ * f z
  have hk : k (x, h) = 1 := inv_mul_cancel g
  have hf : MDifferentiableAt P GI f (x, h) := by
    have hsx := (hsmooth x hx).contMDiffAt (hU.mem_nhds hx)
    have hpairs : ContMDiffAt P (ModelWithCorners.prod GI GI) ∞
        (fun z : Q × H => (s z.1, (z.2 : G))) (x,h) :=
      (hsx.comp _ contMDiffAt_fst).prodMk (hi.1.1.contMDiffAt.comp _ contMDiffAt_snd)
    exact ((contMDiff_mul GI ∞).contMDiffAt.comp _ hpairs).mdifferentiableAt (by simp)
  have hlG : MDifferentiableAt GI GI (fun t : G => g⁻¹ * t) g :=
    (contMDiff_mul_left (I := GI) (n := ∞) (a := g⁻¹)).contMDiffAt.mdifferentiableAt (by simp)
  have hkdiff : MDifferentiableAt P GI k (x, h) := hlG.comp (x,h) hf
  let a : TangentSpace J x ≃ₗ[ℝ] TangentSpace J (π 1) :=
    actionDifferential H hs g⁻¹ x
  let b : TangentSpace L h ≃ₗ[ℝ] TangentSpace L (1 : H) :=
    leftDifferentialValue h⁻¹ h
  let lG : TangentSpace GI g ≃ₗ[ℝ] TangentSpace GI (1 : G) :=
    leftDifferentialValue g⁻¹ g
  have hgQ : g⁻¹ • x = π 1 := by
    have hg : π g = x := by
      change π (s x * (h : G)) = x
      rw [QuotientGroup.mk_mul_of_mem _ h.prop, hsec x hx]
    rw [← hg]
    change π (g⁻¹ * g) = π 1
    rw [inv_mul_cancel]
  have ha : pullbackValue a (dQ (π 1)) = dQ x := by
    have hh := hd g⁻¹ x
    rw [hgQ] at hh
    exact hh
  let T : (TangentSpace J x × TangentSpace L h) →ₗ[ℝ] TangentSpace GI (1 : G) :=
    (mfderiv P GI k (x, h)).toLinearMap
  have htop (z : TangentSpace J x × TangentSpace L h) :
      S.projection (T z) = a z.1 := by
    have heq : (π ∘ k) =ᶠ[𝓝 (x,h)] (fun z : Q × H => g⁻¹ • z.1) := by
      filter_upwards [continuous_fst.continuousAt.eventually_mem (hU.mem_nhds hx)] with y hy
      change g⁻¹ • π (s y.1 * (y.2 : G)) = g⁻¹ • y.1
      rw [QuotientGroup.mk_mul_of_mem _ y.2.prop, hsec _ hy]
    have hh := heq.mfderiv_eq (I := P) (I' := J)
    have hact : MDifferentiableAt J J (fun y : Q => g⁻¹ • y) x :=
      (actionDiffeomorph H hs g⁻¹).contMDiff_toFun.contMDiffAt.mdifferentiableAt (by simp)
    change mfderiv P J (π ∘ k) (x,h) =
      (tangentSpaceCast J _ _).toContinuousLinearMap.comp
        (mfderiv P J ((fun y : Q => g⁻¹ • y) ∘ Prod.fst) (x,h)) at hh
    rw [mfderiv_comp _ (hp.1.contMDiffAt.mdifferentiableAt (by simp)) hkdiff,
      mfderiv_comp _ hact mdifferentiableAt_fst, mfderiv_fst] at hh
    rw [hproj]
    have hh' := DFunLike.congr_fun hh z
    change mfderiv GI J π (k (x,h)) (T z) = a z.1 at hh'
    rwa [hk] at hh'
  have hbottom (y : TangentSpace L h) : T (0, y) = S.inclusion (b y) := by
    have heq : (fun t : H => k (x,t)) = (H.subtype : H → G) ∘ (fun t => h⁻¹ * t) := by
      funext t
      simp [k, f, g, mul_assoc]
    have hleft : MDifferentiableAt L L (fun t : H => h⁻¹ * t) h :=
      (contMDiff_mul_left (I := L) (n := ∞) (a := h⁻¹)).contMDiffAt.mdifferentiableAt (by simp)
    have hh := mfderiv_prod_eq_add_apply (v := ((0, y) : TangentSpace P (x,h))) hkdiff
    change T (0,y) = mfderiv J GI (fun z => k (z,h)) x 0 +
      mfderiv L GI (fun t => k (x,t)) h y at hh
    rw [map_zero, zero_add, heq,
      mfderiv_comp h (hi.1.1.contMDiffAt.mdifferentiableAt (by simp)) hleft] at hh
    rw [hinc]
    change T (0,y) = mfderiv L GI (H.subtype : H → G) 1 (b y)
    change T (0,y) = mfderiv L GI (H.subtype : H → G) (h⁻¹ * h) (b y) at hh
    rwa [inv_mul_cancel] at hh
  obtain ⟨D, hD, hprod⟩ := pullback_split S uH uG (dQ (π 1)) hw a b T htop hbottom
  have hnorm (z : TangentSpace J x × TangentSpace L h) : lG ((D.trans lG.symm) z) = T z := by
    change lG (lG.symm (D z)) = T z
    rw [LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hD z
  refine ⟨D.trans lG.symm, ?_, ?_, ?_, ?_⟩
  · have hchain := mfderiv_comp (x,h) hlG hf
    have hl (z : TangentSpace P (x,h)) : D z = lG (mfderiv P GI f (x,h) z) := by
      have hz := DFunLike.congr_fun hchain z
      change T z = lG (mfderiv P GI f (x,h) z) at hz
      exact (congrArg (fun M : (TangentSpace P (x,h)) →ₗ[ℝ] _ => M z) hD).trans hz
    ext z
    change lG.symm (D z) = mfderiv P GI f (x,h) z
    rw [hl, LinearEquiv.symm_apply_apply]
  · intro v
    change S.projection (lG ((D.trans lG.symm) (v, 0))) = _
    refine (congrArg S.projection (hnorm (v, 0))).trans ((htop (v, 0)).trans ?_)
    have hxBase : (s x)⁻¹ • x = π 1 := by
      calc
        (s x)⁻¹ • x = (s x)⁻¹ • π (s x) :=
          congrArg (fun q : Q => (s x)⁻¹ • q) (hsec x hx).symm
        _ = π 1 := by
          change π ((s x)⁻¹ * s x) = π 1
          rw [inv_mul_cancel]
    have hgInv : g⁻¹ = ((h⁻¹ : H) : G) * (s x)⁻¹ := by
      simp [g, f, mul_inv_rev]
    have hc := DFunLike.congr_fun
      (actionDifferential_comp H hs ((h⁻¹ : H) : G) (s x)⁻¹ x) v
    change actionDifferential H hs ((h⁻¹ : H) : G) ((s x)⁻¹ • x)
      (actionDifferential H hs (s x)⁻¹ x v) = _ at hc
    have hstep (w : TangentSpace J (π 1)) :
        actionDifferential H hs ((h⁻¹ : H) : G) (π 1) w = e (ρ h⁻¹ (e.symm w)) := by
      have hh := hint h⁻¹ (e.symm w)
      rw [LinearEquiv.apply_symm_apply] at hh
      exact hh.symm
    have hcomp : actionDifferential H hs ((h⁻¹ : H) : G) (π 1)
        (actionDifferential H hs (s x)⁻¹ x v) = a v := by
      rw [← hgInv] at hc
      rw [hxBase] at hc
      exact hc
    exact hcomp.symm.trans (hstep _)
  · intro v
    change lG ((D.trans lG.symm) (0, v)) = S.inclusion (b v)
    exact (hnorm (0, v)).trans (hbottom v)
  · intro ι _ c
    change (pullbackValue (D.trans lG.symm) (pullbackValue lG uG)).val c =
      productValues (dQ x) (pullbackValue b uH) c
    rw [← pullback_trans, LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self,
      LinearEquiv.trans_refl, hprod, ha]
    rfl

end Local

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- The quotient density normalized by the two Haar measures satisfies the local Weil product identity. -/
theorem localProduct : localProductSpec := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  obtain ⟨t, sc, A, B, hA, hAB, c, m, -, hp, hs, hsurj, hker, e, ρ, he, hρ, hint⟩ :=
    exists_cosetIsotropy (E := E) H hH
  let := t
  let := sc
  let := c
  let := m
  obtain ⟨A', hA', cH, mH, lH, hi, ⟨eH, heH⟩, -⟩ := exists_cosetProduct (E := E) H hH
  have hEq : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  let := cH
  let := mH
  let := lH
  let := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
  let := topologicalGroup_of_lieGroup (G := H) 𝓘(ℝ, A) ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace A H
  let π : G → G ⧸ H := QuotientGroup.mk
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, B)
  let L := 𝓘(ℝ, A)
  let inc := (mfderiv L I (H.subtype : H → G) 1).toLinearMap
  let pr := (mfderiv I J π 1).toLinearMap
  let i₀ : A →ₗ[ℝ] E := (Specs.GeoEleven.LieGroups.groupHomDifferentialValue
    (E := A) (F := E) H.subtype).toLinearMap
  have hinc : i₀ = inc := LinearMap.ext fun v => groupHomDifferential_apply H.subtype v
  have hRange : LinearMap.range i₀ = A := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change Specs.GeoEleven.LieGroups.groupHomDifferentialValue H.subtype w ∈ A
      rw [← heH w]
      exact (eH w).prop
    · intro hv
      let w := eH.symm ⟨v, hv⟩
      exact ⟨w, (heH w).symm.trans (congrArg Subtype.val (eH.apply_symm_apply ⟨v, hv⟩))⟩
  let S : ShortExactSequence (TangentSpace L (1 : H)) (TangentSpace I (1 : G))
      (TangentSpace J (π 1)) :=
    ⟨inc, pr, hi.1.2 1, hsurj, by rw [← hinc]; exact hRange.trans hker.symm⟩
  refine ⟨t, sc, A, B, hA, hAB, c, cH, m, mH, lH, hp, hi, hs, e, ρ, S, rfl, rfl, he, hρ, ?_⟩
  intro μG μH hG hHaarH hmod
  let := hi.2.secondCountableTopology
  have hGh := (GeoEleven.C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μG).mp hG
  have hHh := (GeoEleven.C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μH).mp hHaarH
  obtain ⟨uG, ⟨huG, hmG⟩, -⟩ := GeoEleven.HaarDensity.existsUnique_densityOf_leftHaar
    (E := E) μG hGh
  obtain ⟨uH, ⟨huH, hmH⟩, -⟩ := GeoEleven.HaarDensity.existsUnique_densityOf_leftHaar
    (E := A) μH hHh
  obtain ⟨w, ⟨hw, hquot⟩, -⟩ := GeoEleven.ShortExactSequence.existsUnique_quotientDensity S uH uG huH huG
  have hdet := ((GeoEleven.InvariantDensity.modular_quotient (E := E) (U := A)
    H A ρ hi hRange hρ μG μH hG hHaarH).2).mpr hmod
  obtain ⟨Φ, hΦ⟩ := GeoEleven.InvariantDensity.evaluation (E := E) (F := B)
    H hp hs A e ρ hint
  let υ : {u : DensityValue (E ⧸ A) // ∀ h : H, pullbackValue (ρ h) u = u} :=
    ⟨pullbackValue e w, fun h =>
      (fixed_iff_det (ρ h) _ ((positive_pullback e w).mpr hw)).mpr (hdet h)⟩
  let d := Φ.symm υ
  have hval : pullbackValue e (d.val (π 1)) = pullbackValue e w :=
    ((hΦ d).1.symm.trans (congrArg Subtype.val (Φ.apply_symm_apply υ)))
  have hbase : d.val (π 1) = w := by
    have hh := congrArg (pullbackValue e.symm) hval
    rwa [← pullback_trans, ← pullback_trans, LinearEquiv.symm_trans_self,
      pullback_refl, pullback_refl] at hh
  have hpos : PositiveFieldValue J d.val := (hΦ d).2.mp (by
    rw [(hΦ d).1, hval]
    exact (positive_pullback e w).mpr hw)
  have hq : S.IsQuotientDensity uH uG (d.val (π 1)) := hbase ▸ hquot
  refine ⟨fun h => hdet h⁻¹, uG, uH, d.val, huG, huH, hmG, hmH, d.property.1, d.property.2, hpos, hq,
    sectionProduct H hp hi hs A e ρ hint S rfl rfl uG uH d.val d.property.2 hq⟩

end GeoEleven.WeilLocalProduct
