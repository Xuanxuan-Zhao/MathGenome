import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationDifferential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ConjugationJacobian
import Batteries.Tactic.OpenPrivate

open Function Set MeasureTheory Module
open scoped CompactlySupported ContDiff Manifold

namespace GeoEleven.ConjugationJacobian

open Specs.GeoEleven.ConjugationJacobian
open Specs.GeoEleven.DensityDefs Specs.GeoEleven.DensityMeasure
open Specs.GeoEleven.DensityQuotient (ShortExactSequence)
open Specs.GeoEleven.HaarDensity (leftDensityValue leftDifferentialValue)
open Specs.GeoEleven.InvariantDensity (actionDifferential)
open Specs.GeoEleven.Adjoint (adjointLinearValue)
open Specs.GeoEleven.C06.WeilIntegration (WeilFormula)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)
open Specs.AN06.Groups.Haar (compactHaar_expected)
open private conjugationMap_smooth conjugationMap_deriv_base conjugationMap_deriv_transport
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationDifferential
open private coordinateAbsDet_same from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.DensityDefs
open private density_map_eq_det from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.InvariantDensity
open private integral_of_sectionProducts invariantRadon_of_density productDensity productDensity_smooth_positive
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.WeilIntegration

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

noncomputable section

private theorem bijective_iff_det {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : V →ₗ[ℝ] V) : Bijective D ↔ D.det ≠ 0 := by
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact ⟨Bijective.injective, fun h => ⟨h, LinearMap.surjective_of_injective h⟩⟩

private theorem abs_det_inv_sub_id {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a b : V ≃ₗ[ℝ] V)
    (hab : ∀ v, b (a v) = v) (hb : |b.toLinearMap.det| = 1) :
    |(b.toLinearMap - LinearMap.id).det| = |(LinearMap.id - a.toLinearMap).det| := by
  have he : b.toLinearMap - LinearMap.id =
      b.toLinearMap.comp (LinearMap.id - a.toLinearMap) := by
    ext v
    simp [map_sub, hab]
  rw [he, LinearMap.det_comp, abs_mul, hb, one_mul]

private theorem det_quotient_sub_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : Submodule ℝ V) (a : V →ₗ[ℝ] V)
    (r : (V ⧸ A) →ₗ[ℝ] (V ⧸ A))
    (hr : ∀ x, r (A.mkQ x) = A.mkQ (a x))
    (hfix : ∀ x ∈ A, a x = x)
    (b : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ x ≠ 0, 0 < b x x)
    (hinv : ∀ x y, b (a x) (a y) = b x y) :
    |(LinearMap.id - r).det| ≠ 0 ↔ LinearMap.ker (LinearMap.id - a) = A := by
  rw [ne_eq, abs_eq_zero, ← ne_eq, ← bijective_iff_det]
  have hzero (x : V) : ((LinearMap.id : (V ⧸ A) →ₗ[ℝ] (V ⧸ A)) - r) (A.mkQ x) = 0 ↔ x - a x ∈ A := by
    change A.mkQ x - r (A.mkQ x) = 0 ↔ _
    rw [hr, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have heq (x : V) (hx : x - a x ∈ A) : x - a x = 0 := by
    let v := x - a x
    have hv : a v = v := hfix _ hx
    have h := hinv x v
    rw [hv] at h
    have hvv : b v v = 0 := by
      change b (x - a x) v = 0
      rw [map_sub b]
      change b x v - b (a x) v = 0
      rw [h, sub_self]
    by_contra hn
    exact (ne_of_gt (hpos v hn)) hvv
  constructor
  · intro hj
    ext x
    rw [LinearMap.mem_ker]
    change x - a x = 0 ↔ x ∈ A
    refine ⟨fun hx => ?_, fun hx => sub_eq_zero.mpr (hfix x hx).symm⟩
    have hxA : x - a x ∈ A := by rw [hx]; exact A.zero_mem
    have hz := hj.1 (((hzero x).mpr hxA).trans (map_zero _).symm)
    exact (Submodule.Quotient.mk_eq_zero (p := A)).mp hz
  · intro hk
    apply (bijective_iff_det _).mpr
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    obtain ⟨x, rfl⟩ := A.mkQ_surjective w
    have hx : x ∈ LinearMap.ker (LinearMap.id - a) :=
      LinearMap.mem_ker.mpr (heq x ((hzero x).mp hw))
    rw [hk] at hx
    exact (Submodule.Quotient.mk_eq_zero (p := A)).mpr hx

private theorem coordinateAbsDet_transports
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ι : Type} [Fintype ι] (b : Basis ι ℝ V) (s : V ≃ₗ[ℝ] W)
    (a : V ≃ₗ[ℝ] V) (c : W ≃ₗ[ℝ] W)
    (M : V →ₗ[ℝ] W) (D : W →ₗ[ℝ] W)
    (h : c.symm.toLinearMap.comp (M.comp a.toLinearMap) = D.comp s.toLinearMap) :
    Specs.GeoEleven.DensityDefs.coordinateAbsDet (b.map a) ((b.map s).map c) (Equiv.refl ι) M = |D.det| := by
  classical
  rw [coordinateAbsDet_same, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, h,
    ← LinearMap.toMatrix_map_left b (b.map s) D s, LinearMap.det_toMatrix]

section ConjugationTransport

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

/-- Conjugation in left tangent frames is the adjoint at the identity. -/
private theorem conjugation_in_left_frames (g x : G) (v : E) :
    leftDifferentialValue (conjugation g x)⁻¹ (conjugation g x)
        (mfderiv I I (conjugation g) x v) =
      adjointLinearValue (E := E) g (leftDifferentialValue x⁻¹ x v) := by
  let c := conjugation g
  let L : G → G := ((c x)⁻¹ * ·)
  let l : G → G := (x⁻¹ * ·)
  have hc : ContMDiff I I ∞ c := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hL : ContMDiff I I ∞ L := contMDiff_mul_left
  have hl : ContMDiff I I ∞ l := contMDiff_mul_left
  have he : L ∘ c = c ∘ l := by
    funext y
    simp [L, l, c, conjugation, mul_assoc]
  have h₁ := mfderiv_comp_apply x (hL.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v
  have h₂ := mfderiv_comp_apply_of_eq x (hc.mdifferentiableAt (by simp) (x := (1 : G)))
    (hl.mdifferentiableAt (by simp)) (inv_mul_cancel x) v
  rw [he] at h₁
  exact h₁.symm.trans h₂

private theorem leftDensity_conjugation_frame
    (u : DensityValue E) (g x : G) (C : E ≃ₗ[ℝ] E)
    (hC : ∀ v, C v = mfderiv I I (conjugation g) x v)
    (hdet : |(adjointLinearValue (E := E) g).det| = 1)
    {ι : Type} [Fintype ι] (b : Basis ι ℝ E) :
    (leftDensityValue (G := G) u (conjugation g x)).val (b.map C) =
      (leftDensityValue (G := G) u x).val b := by
  obtain ⟨c, hc⟩ := conjugation_isDiffeomorph (E := E) g
  let e : E ≃ₗ[ℝ] E := (c.mfderivToContinuousLinearEquiv (by simp) (1 : G)).toLinearEquiv
  have he (v : E) : e v = adjointLinearValue (E := E) g v := by
    change mfderiv I I c 1 v = _
    rw [hc]
    rfl
  have hmap : (b.map C).map (leftDifferentialValue (conjugation g x)⁻¹ (conjugation g x)) =
      (b.map (leftDifferentialValue x⁻¹ x)).map e := by
    ext i
    change (leftDifferentialValue (conjugation g x)⁻¹ (conjugation g x) : E ≃ₗ[ℝ] E)
      (C (b i)) = e ((leftDifferentialValue x⁻¹ x : E ≃ₗ[ℝ] E) (b i))
    calc
      _ = (leftDifferentialValue (conjugation g x)⁻¹ (conjugation g x) : E ≃ₗ[ℝ] E)
          (mfderiv I I (conjugation g) x (b i)) := congrArg _ (hC _)
      _ = _ := (conjugation_in_left_frames g x (b i)).trans (he _).symm
  change u.val ((b.map C).map _) = u.val (b.map _)
  have hed : e.toLinearMap = (adjointLinearValue (E := E) g).toLinearMap := LinearMap.ext he
  rw [hmap, density_map_eq_det, hed]
  rw [show |(adjointLinearValue (E := E) g).toLinearMap.det| = 1 from hdet, one_mul]

end ConjugationTransport

theorem conjugationJacobian : conjugationJacobianType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let I := 𝓘(ℝ, E)
  have hclosed : IsClosed (T : Set G) := hT.1.1.isClosed
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) I ∞
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let : LocallyCompactSpace T := hclosed.locallyCompactSpace
  let : IsClosed (T : Set G) := hclosed
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  obtain ⟨ht2, hsc, A, B, _, hAB, cQ, cT, mQ, mT, lT, hp, hi, hs, eT, ρ, ST,
    hSinc, hSpr, he, hρ, hlocal⟩ := WeilLocalProduct.localProduct (E := E) T hclosed
  let := ht2
  let := hsc
  let := cQ
  let := cT
  let := mQ
  let := mT
  let := lT
  let : SecondCountableTopology T := hi.2.secondCountableTopology
  let : LocallyCompactSpace (G ⧸ T) := ChartedSpace.locallyCompactSpace B (G ⧸ T)
  let J := 𝓘(ℝ, A)
  let Q := 𝓘(ℝ, B)
  let π : G → G ⧸ T := QuotientGroup.mk
  let q := conjugationMap T hT
  let o := π 1
  let : ChartedSpace (B × A) ((G ⧸ T) × T) :=
    inferInstanceAs (ChartedSpace (ModelProd B A) ((G ⧸ T) × T))
  let : IsManifold 𝓘(ℝ, B × A) ∞ ((G ⧸ T) × T) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := Q) (I' := J) (G ⧸ T) T
  let e : (E ⧸ A) ≃ₗ[ℝ] B := eT
  let S : ShortExactSequence A E B := ST
  change ∀ v : E, e (A.mkQ v) = S.projection v at he
  let split : (B × A) ≃ₗ[ℝ] E := S.splitEquiv S.sectionMap S.sectionMap_rightInverse
  have hdim : finrank ℝ (B × A) = finrank ℝ E := split.finrank_eq
  have split_projection (v : B × A) : S.projection (split v) = v.1 := by
    simp [split, S.sectionMap_rightInverse v.1, S.projection_inclusion]
  have hker : LinearMap.ker S.projection = A := by
    ext x
    rw [LinearMap.mem_ker, ← he, e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hiA : LinearMap.range (mfderiv J I (T.subtype : T → G) 1).toLinearMap = A := by
    rw [← hSinc, S.exactness, hker]
  have hq : ContMDiff (Q.prod J) I ∞ q := conjugationMap_smooth hT hi.1.1 hp
  have modularAgreement (μG : Measure G) (μT : Measure T)
      (hG : leftHaarValue μG) (hTμ : leftHaarValue μT) (t : T) :
      modularFunction_value μG (t : G) = modularFunction_value μT t :=
    (GeoEleven.C06.HaarProbability.compact_modularFunction_eq_one μG hG (t : G)).trans
      (GeoEleven.C06.HaarProbability.compact_modularFunction_eq_one μT hTμ t).symm
  have hρunit : ∀ t : T, |(ρ t⁻¹).toLinearMap.det| = 1 := by
    have hG := GeoEleven.C06.HaarProbability.isLeftHaarMeasure_compactHaar G
    have hTμ := GeoEleven.C06.HaarProbability.isLeftHaarMeasure_compactHaar T
    exact (hlocal _ _ hG hTμ (modularAgreement _ _ hG hTμ)).1
  have hρunit' (t : T) : |(ρ t).toLinearMap.det| = 1 := by simpa using hρunit t⁻¹
  let D (t : T) : E →ₗ[ℝ] E :=
    (leftDifferentialValue (E := E) (t : G)⁻¹ (t : G)).toLinearMap.comp
      ((mfderiv (Q.prod J) I q (o, t)).toLinearMap.comp
        (((LinearEquiv.refl ℝ B).prodCongr
          (leftDifferentialValue (E := A) t (1 : T))).toLinearMap.comp split.symm.toLinearMap))
  have hD (t : T) (X : E) (Y : A) :
      D t (split (e (A.mkQ X), Y)) =
        adjointLinearValue (E := E) (t : G)⁻¹ X - X + S.inclusion Y := by
    let a : A ≃ₗ[ℝ] A := leftDifferentialValue (E := A) t (1 : T)
    let b : E ≃ₗ[ℝ] E := leftDifferentialValue (E := E) (t : G)⁻¹ (t : G)
    let M : (B × A) →ₗ[ℝ] E := (mfderiv (Q.prod J) I q (o, t)).toLinearMap
    change b (M (((LinearEquiv.refl ℝ B).prodCongr a) (split.symm (split (e (A.mkQ X), Y))))) = _
    rw [split.symm_apply_apply]
    change b (M (e (A.mkQ X), a Y)) = _
    rw [he]
    have hpr (x : E) : S.projection x = mfderiv I Q π (1 : G) x :=
      DFunLike.congr_fun hSpr x
    have hinc (y : A) : S.inclusion y = mfderiv J I (T.subtype : T → G) (1 : T) y :=
      DFunLike.congr_fun hSinc y
    rw [hpr, hinc]
    exact conjugationMap_deriv_base hT hi.1.1 hp hq t X Y
  have hfixInv (t : T) (X : E) (hX : X ∈ A) :
      adjointLinearValue (E := E) (t : G)⁻¹ X = X := by
    have h := hD t X 0
    have hXq : A.mkQ X = 0 := (Submodule.Quotient.mk_eq_zero (p := A)).mpr hX
    rw [hXq, map_zero] at h
    have hzero : (0 : B × A) = (0, 0) := rfl
    rw [← hzero, map_zero, map_zero, map_zero, add_zero] at h
    exact sub_eq_zero.mp h.symm
  have hfix (t : T) (X : E) (hX : X ∈ A) :
      adjointLinearValue (E := E) (t : G) X = X := by
    simpa using hfixInv t⁻¹ X hX
  have hdet (t : T) : |(D t).det| = |(LinearMap.id - (ρ t).toLinearMap).det| := by
    let C := (ρ t⁻¹).toLinearMap - LinearMap.id
    let C' : B →ₗ[ℝ] B := e.toLinearMap.comp (C.comp e.symm.toLinearMap)
    have hcomm : S.Commutes S LinearMap.id (D t) C' := by
      constructor
      · intro Y
        simpa [split, adjointLinearValue] using hD t 0 Y
      · intro X
        obtain ⟨x, hx⟩ := A.mkQ_surjective (e.symm (split.symm X).1)
        have hx' : e (A.mkQ x) = (split.symm X).1 := by rw [hx, e.apply_symm_apply]
        have hX : split (e (A.mkQ x), (split.symm X).2) = X := by
          rw [hx', Prod.mk.eta, split.apply_symm_apply]
        rw [← hX, hD, map_add, map_sub, S.projection_inclusion, add_zero, ← he, ← he,
          split_projection]
        simp only [C', LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, C,
          LinearMap.sub_apply, LinearMap.id_apply, map_sub]
        rw [hρ t⁻¹ x]
        rfl
    have hh := ShortExactSequence.abs_det_eq_mul S (LinearMap.id : A →ₗ[ℝ] A)
      (D t) C' hcomm
    rw [LinearMap.det_id, abs_one, one_mul] at hh
    change |(D t).det| = |C'.det| at hh
    have hC' : C'.det = C.det := LinearMap.det_conj C e
    rw [hC'] at hh
    refine hh.trans (abs_det_inv_sub_id (ρ t) (ρ t⁻¹) ?_ (hρunit t))
    intro v
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hbijBase (t : T) :
      Bijective (mfderiv (Q.prod J) I q (o, t)) ↔ Bijective (D t) := by
    let a := ((LinearEquiv.refl ℝ B).prodCongr (leftDifferentialValue (E := A) t (1 : T)))
    let b := leftDifferentialValue (E := E) (t : G)⁻¹ (t : G)
    change Bijective (mfderiv (Q.prod J) I q (o, t)) ↔
      Bijective (b ∘ (mfderiv (Q.prod J) I q (o, t)) ∘ a ∘ split.symm)
    rw [b.bijective.of_comp_iff', Bijective.of_comp_iff _ (a.bijective.comp split.symm.bijective)]
  have hs' : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G)
      (M := G ⧸ T) Q := hs
  have htransport (g : G) (t : T) (v : B × A) :
      mfderiv (Q.prod J) I q (π g, t) (actionDifferential T hs g o v.1, v.2) =
        mfderiv I I (conjugation g) (t : G) (mfderiv (Q.prod J) I q (o, t) v) :=
    conjugationMap_deriv_transport hT hs' hq g t v.1 v.2
  have hreg (z : (G ⧸ T) × T) : IsLocalDiffeomorphAt (Q.prod J) I ∞ q z ↔
      LinearMap.ker ((LinearMap.id : E →ₗ[ℝ] E) -
        (adjointLinearValue (E := E) (z.2 : G)).toLinearMap) = A := by
    obtain ⟨z, t⟩ := z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨c, hc⟩ := conjugation_isDiffeomorph (E := E) g
    let c' : E ≃ₗ[ℝ] E := (c.mfderivToContinuousLinearEquiv (by simp) (t : G)).toLinearEquiv
    let L := (actionDifferential T hs g o).prodCongr (LinearEquiv.refl ℝ A)
    have hc' (w : E) : c' w = mfderiv I I (conjugation g) (t : G) w :=
      congrArg (fun f : G → G => (show E from mfderiv I I f (t : G) w)) hc
    have heq : (mfderiv (Q.prod J) I q (π g, t)) ∘ L =
        c' ∘ mfderiv (Q.prod J) I q (o, t) := by
      funext v
      exact (htransport g t v).trans (hc' _).symm
    have hbij : Bijective (mfderiv (Q.prod J) I q (π g, t)) ↔
        Bijective (mfderiv (Q.prod J) I q (o, t)) := by
      rw [← Bijective.of_comp_iff _ L.bijective, heq, c'.bijective.of_comp_iff']
    have hloc : IsLocalDiffeomorphAt (Q.prod J) I ∞ q (π g, t) ↔
        Bijective (mfderiv (Q.prod J) I q (π g, t)) := by
      constructor
      · intro hf
        exact (hf.mfderivToContinuousLinearEquiv (by simp)).bijective
      · intro hf
        have hmodel : 𝓘(ℝ, B × A) = Q.prod J := modelWithCornersSelf_prod
        rw [← hmodel] at hq hf ⊢
        exact (localInverse hq hf).choose
    obtain ⟨m, hmL, hmR⟩ := GeoEleven.C06.BiInvariantMetric.exists_biInvariantMetric (E := E) (G := G)
    have hInv := (GeoEleven.C06.BiInvariantMetric.rightInvariant_iff_adInvariant m hmL).mp hmR
    rw [hloc, hbij, hbijBase, bijective_iff_det, ne_eq, ← abs_eq_zero, hdet, ← ne_eq]
    exact det_quotient_sub_ne_zero A _ _ (hρ t) (fun X hX => hfix t X hX)
      (m.inner (1 : G)) (m.pos 1) (hInv (t : G))
  refine ⟨ht2, hsc, A, B, hAB, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, hiA, hρ,
    hρunit', hreg, ?_⟩
  intro μG μT hμG hμT hmassG hmassT
  obtain ⟨_, uG, uT, dQ, huG, huT, hmG, hmT, hsQ, hiQ, hpQ, hQuot, hSec⟩ :=
    hlocal μG μT hμG hμT (modularAgreement μG μT hμG hμT)
  let dG := leftDensityValue uG
  let dT := leftDensityValue uT
  obtain ⟨hsG, hpG⟩ := HaarDensity.leftDensity_smooth_positive uG huG
  obtain ⟨hsT, hpT⟩ := HaarDensity.leftDensity_smooth_positive uT huT
  let dP : DensityFieldValue (M := (G ⧸ T) × T) (Q.prod J) :=
    productDensity T dQ dT
  have hpP : PositiveFieldValue (Q.prod J) dP :=
    (productDensity_smooth_positive T dQ dT hsQ hsT hpQ hpT).2
  have hmQ : IsDensityMeasure dQ (μG.map π) := by
    obtain ⟨ν, hν, -⟩ := existsUnique_densityMeasure dQ hsQ hpQ
    obtain ⟨_, hνinv⟩ := invariantRadon_of_density T hs dQ hsQ hpQ hiQ ν hν
    let : ν.Regular := (D11.Ch18.isRadon_iff_regular ν).mp hνinv.1
    let : IsProbabilityMeasure μG := ⟨hmassG⟩
    let : μG.IsHaarMeasure := (GeoEleven.C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μG).mp hμG
    let : μT.IsHaarMeasure := (GeoEleven.C06.HaarProbability.isLeftHaarMeasure_iff_isHaarMeasure μT).mp hμT
    obtain ⟨L, LC, hL, hLC, _, _⟩ := GeoEleven.C06.WeilTest.existsWeilTest T μT hclosed
    have integrate {𝕜 : Type} [RCLike 𝕜] (L₀ : C_c(G, 𝕜) →ₗ[𝕜] C_c(G ⧸ T, 𝕜))
        (hL₀ : Specs.GeoEleven.C06.WeilTest.IsFiberAverage μT L₀) (f : C_c(G, 𝕜)) :
        (∫ g, f g ∂μG) = ∫ x, L₀ f x ∂ν := by
      refine integral_of_sectionProducts T hp hi dG dQ dT hsG hsQ hsT hpG hpQ hpT hmG hν hmT
        ?_ L₀ hL₀ f
      intro U s ho hsm hsec x hx t
      obtain ⟨D, hD, _, _, hform⟩ := hSec U s ho hsm hsec x hx t
      exact ⟨D, hD, @hform⟩
    have hWeil : WeilFormula μG μT ν := ⟨L, LC, hL, hLC, integrate L hL, integrate LC hLC⟩
    have hνeq := GeoEleven.C06.WeilProbability.eq_map_of_weilFormula T hclosed μG μT ν
      hmassT hWeil
    rwa [← hνeq]
  refine ⟨dG, dT, dQ, dP, hsG, hpG, hmG, hsT, hpT, hmT, hsQ, hpQ, hmQ,
    (by intros; rfl), ?_⟩
  rintro ⟨z, t⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨c, hc⟩ := conjugation_isDiffeomorph (E := E) g
  let c' : E ≃ₗ[ℝ] E := (c.mfderivToContinuousLinearEquiv (by simp) (t : G)).toLinearEquiv
  let a : B ≃ₗ[ℝ] B := actionDifferential T hs g o
  let k : A ≃ₗ[ℝ] A := leftDifferentialValue (E := A) t (1 : T)
  let l : E ≃ₗ[ℝ] E := leftDifferentialValue (E := E) (t : G)⁻¹ (t : G)
  let bQ := finBasis ℝ B
  let bT := finBasis ℝ A
  let b := bQ.prod bT
  let bG := b.map split
  let bP := b.map (a.prodCongr k)
  let bTarget := bG.map (l.symm.trans c')
  have hc' (v : E) : c' v = mfderiv I I (conjugation g) (t : G) v :=
    congrArg (fun f : G → G => (show E from mfderiv I I f (t : G) v)) hc
  have hbG : uG.val bG = (dQ o).val bQ * uT.val bT := by
    apply hQuot bQ bT bG
    constructor
    · intro i
      change S.projection (bG (Sum.inl i)) = bQ i
      simp only [bG, Basis.map_apply, split_projection, b, Basis.prod_apply_inl_fst]
    · intro i
      change bG (Sum.inr i) = S.inclusion (bT i)
      simp [bG, b, Basis.prod_apply, split]
  have hbP : (dP (π g, t)).val bP = (dQ o).val bQ * uT.val bT := by
    have hb : bP = (bQ.map a).prod (bT.map k) := by
      apply DFunLike.ext
      intro i
      cases i <;> simp [bP, b, Basis.prod_apply]
    rw [hb]
    change (Density.prod (dQ (π g)) (dT t)).val _ = _
    rw [Density.prod_apply]
    congr 1
    · have h := congrArg (fun d : DensityValue B => d.val bQ) (hiQ g o)
      have hg : g • o = π g := by
        change π (g * 1) = π g
        rw [mul_one]
      exact (congrArg (fun x => (dQ x).val (bQ.map a)) hg).symm.trans h
    · have h := HaarDensity.leftDensity_invariant uT t (1 : T)
      rw [show t * 1 = t from mul_one t, HaarDensity.leftDensity_at_one] at h
      exact congrArg (fun d : DensityValue A => d.val bT) h
  have hGdet : |(adjointLinearValue (E := E) g).det| = 1 := by
    have h := HaarModular.modularFunction_eq_abs_det_adjoint_inv (E := E) μG hμG g⁻¹
    have hOne : modularFunction_value μG g⁻¹ = 1 :=
      GeoEleven.C06.HaarProbability.compact_modularFunction_eq_one μG hμG g⁻¹
    simpa only [inv_inv] using h.symm.trans hOne
  have hbTarget : (dG (q (π g, t))).val bTarget = uG.val bG := by
    have h := leftDensity_conjugation_frame (E := E) uG g (t : G) c' hc' hGdet (bG.map l.symm)
    change (dG (conjugation g (t : G))).val ((bG.map l.symm).map c') =
      uG.val ((bG.map l.symm).map l) at h
    have hqgt : q (π g, t) = conjugation g (t : G) := rfl
    have hl : (bG.map l.symm).map l = bG := by
      apply DFunLike.ext
      intro i
      simp
    have hr : (bG.map l.symm).map c' = bTarget := by
      apply DFunLike.ext
      intro i
      rfl
    rw [hl, hr] at h
    exact (congrArg (fun x => (dG x).val bTarget) hqgt).trans h
  let M : (B × A) →ₗ[ℝ] E := (mfderiv (Q.prod J) I q (π g, t)).toLinearMap
  have hnorm : (l.symm.trans c').symm.toLinearMap.comp (M.comp
      (a.prodCongr k).toLinearMap) = (D t).comp split.toLinearMap := by
    apply LinearMap.ext
    intro v
    change (l.symm.trans c').symm (M (a v.1, k v.2)) = D t (split v)
    have ht := htransport g t (v.1, k v.2)
    change M (a v.1, k v.2) =
      mfderiv I I (conjugation g) (t : G) (mfderiv (Q.prod J) I q (o, t) (v.1, k v.2)) at ht
    rw [ht, ← hc']
    change l (c'.symm (c' _)) = _
    rw [c'.symm_apply_apply]
    let M₀ : (B × A) →ₗ[ℝ] E := (mfderiv (Q.prod J) I q (o, t)).toLinearMap
    change l (M₀ (v.1, k v.2)) =
      l (M₀ (((LinearEquiv.refl ℝ B).prodCongr k) (split.symm (split v))))
    rw [split.symm_apply_apply]
    rfl
  have hmatrix : Specs.GeoEleven.DensityDefs.coordinateAbsDet bP bTarget (Equiv.refl _) M =
      |(D t).det| :=
    coordinateAbsDet_transports b split (a.prodCongr k) (l.symm.trans c') M (D t) hnorm
  change absJacobianValue (Q.prod J) I hdim q dP dG (π g, t) =
    |(LinearMap.id - (ρ t).toLinearMap).det|
  rw [absJacobian_apply hdim q dP dG hpP (π g, t) bP bTarget (Equiv.refl _),
    hbTarget, hbP, hbG]
  change (dQ o).val bQ * uT.val bT *
    Specs.GeoEleven.DensityDefs.coordinateAbsDet bP bTarget (Equiv.refl _) M /
      ((dQ o).val bQ * uT.val bT) = _
  rw [hmatrix, hdet]
  have hn : (dQ o).val bQ * uT.val bT ≠ 0 :=
    (mul_pos (hpQ o bQ) (huT bT)).ne'
  exact mul_div_cancel_left₀ _ hn

end

end GeoEleven.ConjugationJacobian
