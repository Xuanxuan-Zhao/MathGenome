import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointN
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TriangularBCH
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp

open scoped ContDiff Manifold Matrix.Norms.Operator
open Set Function Topology
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.UnitriangularLog

noncomputable section

namespace GeoEleven.D01.IwasawaAdjointN

open Specs.GeoEleven.D01.IwasawaAdjointN
open Specs.GeoEleven.D01.RestrictedRootDefs
open private directions_identityComponent directions_iff identityComponent_le
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AutomorphismLie
open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
open private exp_preserves_submodule from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
open private log_contDiff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.UnitriangularLog
open private matrix_derivative_bracket from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TriangularBCH

set_option backward.isDefEq.respectTransparency false
attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local instance : NormedAlgebra ℚ (End L) := NormedAlgebra.restrictScalars ℚ ℝ _

private theorem expAd_val (x : L) : (expAd x : End L) = NormedSpace.exp (adEnd x) :=
  IsUnit.unit_spec _

private theorem adEnd_apply (x y : L) : adEnd x y = ⁅x, y⁆ :=
  DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) x) y

theorem expAd_mem : expAd_memType := by
  intro L _ _ _ x
  let X : GroupLieAlgebra 𝓘(ℝ, End L) (End L)ˣ := adEnd x
  have hA : adEnd x = mfderiv 𝓘(ℝ, End L) 𝓘(ℝ, End L) (Units.val : (End L)ˣ → End L) 1 X := by
    rw [unitsDerivative]
    rfl
  have hd : X ∈ Specs.GeoEleven.ClosedDirections.directionsValue (E := End L) (identityComponentValue L) := by
    rw [directions_identityComponent]
    exact (directions_iff X (adEnd x) hA).2 ⟨LieDerivation.ad ℝ L x, rfl⟩
  have h := hd 1
  rw [one_smul] at h
  have he : (Exponential.exp (G := (End L)ˣ) X : (End L)ˣ) = expAd x := by
    apply Units.ext
    rw [LinearExp.unitsExp, expAd_val, ← hA]
  exact he ▸ h

private theorem expAd_neg (x : L) : expAd (-x) = (expAd x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  change (expAd (-x) : End L) * (expAd x : End L) = 1
  have hn : adEnd (-x) = -adEnd x := by
    ext y
    simp [adEnd_apply]
  rw [expAd_val, expAd_val, hn, ← NormedSpace.exp_add_of_commute (Commute.refl (adEnd x)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

private theorem normalizes {a : Submodule ℝ L} (n : LieSubalgebra ℝ L)
    (hn : ∀ x ∈ a, ∀ y ∈ n, ⁅x, y⁆ ∈ n) (x : a) (y : n) :
    ∃ z : n, expAd (z : L) = expAd (x : L) * expAd (y : L) * (expAd (x : L))⁻¹ := by
  let s := expAd (x : L)
  have hs := identityComponent_le (expAd_mem (x : L))
  have hz : (s : End L) y ∈ n := by
    change (expAd (x : L) : End L) (y : L) ∈ n.toSubmodule
    rw [expAd_val]
    exact exp_preserves_submodule n.toSubmodule (adEnd (x : L))
      (fun v hv => by rw [adEnd_apply]; exact hn x x.property v hv) y y.property
  refine ⟨⟨(s : End L) y, hz⟩, Units.ext ?_⟩
  have hconj : adEnd ((s : End L) y) = (s : End L) * adEnd (y : L) * (s⁻¹ : (End L)ˣ).val := by
    ext v
    have h := hs (y : L) ((s⁻¹ : (End L)ˣ).val v)
    have hcancel : (s : End L) ((s⁻¹ : (End L)ˣ).val v) = v :=
      congrArg (fun u : (End L)ˣ => u.val v) (mul_inv_cancel s)
    change adEnd ((s : End L) y) v = (s : End L) (adEnd (y : L) ((s⁻¹ : (End L)ˣ).val v))
    simp only [adEnd_apply]
    rw [hcancel] at h
    exact h.symm
  change (expAd ((s : End L) y) : End L) = (s : End L) * (expAd (y : L) : End L) * (s⁻¹ : (End L)ˣ).val
  calc
    _ = NormedSpace.exp (adEnd ((s : End L) y)) := expAd_val _
    _ = (s : End L) * NormedSpace.exp (adEnd (y : L)) * (s⁻¹ : (End L)ˣ).val := by
      rw [hconj, NormedSpace.exp_units_conj]
    _ = _ := by rw [expAd_val (y : L)]

private theorem factorAdjoint {A : Submodule ℝ (End L)} [c : ChartedSpace A (identityComponentValue L)]
    [LieGroup 𝓘(ℝ, A) ∞ (identityComponentValue L)]
    (hinc : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, End L) ((identityComponentValue L).subtype : (identityComponentValue L) → (End L)ˣ))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V → (End L)ˣ) (hf : ∀ x, f x ∈ (identityComponentValue L)) (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, End L) ∞ f) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, A) ∞ (fun x => (⟨f x, hf x⟩ : (identityComponentValue L))) := by
  let : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  obtain ⟨K, _, d, dm, _, _, _, hfactor, hunique⟩ :=
    GeoEleven.closedSubgroup (E := End L) (identityComponentValue L) (GeoEleven.AutomorphismLie.identityComponentClosed (L := L))
  obtain ⟨q, hq⟩ := hunique c ⟨inferInstance, hinc⟩
  have heq : (fun x => (⟨f x, hf x⟩ : (identityComponentValue L))) =
      (q.symm : (identityComponentValue L) → (identityComponentValue L)) ∘ (fun x => (⟨f x, hf x⟩ : (identityComponentValue L))) := by
    funext x
    exact (q.apply_symm_apply _).symm.trans (hq _)
  have hs' := q.symm.contMDiff.comp (hfactor f hf hs)
  exact heq.symm ▸ hs'

private def matrixCoordinates {k : ℕ} (b : Module.Basis (Fin k) ℝ L) :
    (End L) ≃ₐ[ℝ] Mat k :=
  Specs.GeoEleven.MatrixGL.endToContinuousValue.symm.trans (LinearMap.toMatrixAlgEquiv b)

private def adLie : L →ₗ⁅ℝ⁆ (End L) :=
  Specs.GeoEleven.MatrixGL.endToContinuousValue.toLieEquiv.toLieHom.comp (LieAlgebra.ad ℝ L)

private theorem adLie_eq (x : L) : adLie x = adEnd x := by
  ext y
  exact (adEnd_apply x y).symm

private theorem adLie_injective (d : Specs.GeoEleven.D01.CartanData.Data L) :
    Function.Injective (adLie (L := L)) := by
  intro x y h
  apply LieDerivation.injective_ad_of_center_eq_bot
    (GeoEleven.D02.SemisimpleAlgebra.semisimple_center_eq_bot ℝ L d.radical_eq_bot)
  ext v
  change adEnd x v = adEnd y v
  rw [← adLie_eq, ← adLie_eq, h]

private theorem matrixComplete (k : ℕ) : CompleteSpace (Mat k) :=
  FiniteDimensional.complete ℝ (Mat k)

set_option maxHeartbeats 1000000 in
theorem adjointN : adjointNType := by
  classical
  intro L _ _ _ d a ha H₀ h₀ H A c lg hA
  let I := 𝓘(ℝ, A)
  let J := 𝓘(ℝ, End L)
  let : FiniteDimensional ℝ (End L) := (GeoEleven.MatrixGL.endGLGeometry ℝ L).2.2.1
  let : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : T2Space H := IsEmbedding.subtypeVal.t2Space
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨n, hn, _⟩ := GeoEleven.D01.IwasawaAlgebra.nilpotent_positive L d a ha H₀ h₀
  obtain ⟨b, χ, _, _, _, hb⟩ := GeoEleven.D01.IwasawaAlgebra.ordered_joint_basis L d a ha H₀ h₀
  let k := Module.finrank ℝ L
  let M := Mat k
  let α := matrixCoordinates b
  let αL : End L →L[ℝ] M := α.toLinearMap.toContinuousLinearMap
  let β := α.toLieEquiv.toLieHom.comp adLie
  have hβ (x : L) : β x = α (adEnd x) := congrArg α (adLie_eq x)
  have hβi : Injective β := α.injective.comp (adLie_injective d)
  let u := n.map β
  have hu : ∀ Z ∈ u, Z ∈ strictUpperValue k := by
    rintro Z ⟨x, hx, rfl⟩ i j hij
    have hx' : x ∈ Specs.GeoEleven.D01.IwasawaAlgebra.positiveSubspaceValue L a H₀ := by
      rw [← hn]
      exact hx
    have heq := congrArg (fun Z : Mat k => Z i j) (hβ x)
    refine heq.trans ?_
    change LinearMap.toMatrixAlgEquiv b (adEnd x).toLinearMap i j = 0
    rw [LinearMap.toMatrixAlgEquiv_apply]
    change b.repr (adEnd x (b j)) i = 0
    rw [adEnd_apply]
    exact hb x hx' i j hij
  obtain ⟨T, _, _, hT, hTrange, _⟩ := GeoEleven.TriangularBCH.subgroup k u hu
  let φ : H →* Mˣ := (Units.map α.toRingEquiv.toMonoidHom).comp H.subtype
  let N := T.comap φ
  let : CompleteSpace M := matrixComplete k
  have hφ : Continuous φ := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
    (αL.continuous.comp (Units.continuous_val.comp continuous_subtype_val))
  have hN : IsClosed (N : Set H) := hT.preimage hφ
  let : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ (Mat k)
  have hMapExp (x : L) : α (expAd x : End L) = NormedSpace.exp (β x) := by
    rw [expAd_val, hβ]
    exact NormedSpace.map_exp α αL.continuous _
  have hmem (g : H) : g ∈ N ↔ ∃ x : n, expAd (x : L) = g.val := by
    constructor
    · intro hg
      have ht : (φ g : M) ∈ Set.range (fun t : T => (t.val : M)) := ⟨⟨φ g, hg⟩, rfl⟩
      rw [hTrange] at ht
      obtain ⟨⟨_, x, hx, rfl⟩, heq⟩ := ht
      exact ⟨⟨x, hx⟩, Units.ext (α.injective ((hMapExp x).trans heq))⟩
    · rintro ⟨x, hx⟩
      have ht : (φ g : M) ∈ Set.range (fun z : u => NormedSpace.exp (z : M)) :=
        ⟨⟨β x, x, x.property, rfl⟩, (hMapExp x).symm.trans (congrArg (fun z : (End L)ˣ => α z.val) hx)⟩
      rw [← hTrange] at ht
      obtain ⟨t, ht⟩ := ht
      change φ g ∈ T
      rw [← Units.ext ht]
      exact t.property
  obtain ⟨W, _, cN, mN, lgN, hEmb, _, hFactor, _⟩ := GeoEleven.closedSubgroup.{_, _, _, _, 0} (E := A) N hN
  let : SecondCountableTopology N := IsEmbedding.subtypeVal.secondCountableTopology
  let B : Submodule ℝ A := W.toSubmodule
  let : ChartedSpace B N := cN
  let : IsManifold 𝓘(ℝ, B) ∞ N := mN
  let : LieGroup 𝓘(ℝ, B) ∞ N := lgN
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := N)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := N)
  let K := 𝓘(ℝ, B)
  let V := ↥n.toSubmodule
  let IV := 𝓘(ℝ, V)
  let βV : V →ₗ[ℝ] M := β.toLinearMap.comp n.toSubmodule.subtype
  let adV : V →L[ℝ] (End L) := (adLie.toLinearMap.comp n.toSubmodule.subtype).toContinuousLinearMap
  have hsExp : ContDiff ℝ ∞ (NormedSpace.exp : End L → End L) :=
    AnalyticOnNhd.contDiff fun z _ => NormedSpace.exp_analytic z
  have hs (x : V) : expAd (x : L) ∈ H := expAd_mem (x : L)
  let f (x : V) : H := ⟨expAd x, hs x⟩
  have hf : ContMDiff IV I ∞ f := by
    apply factorAdjoint hA _ hs
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    change ContMDiff IV J ∞ (fun x : V => (expAd (x : L) : End L))
    simp only [expAd_val, ← adLie_eq]
    exact (hsExp.comp adV.contDiff).contMDiff
  have hfN (x : V) : f x ∈ N := (hmem _).2 ⟨⟨x, x.property⟩, rfl⟩
  let E (x : V) : N := ⟨f x, hfN x⟩
  have hEs : ContMDiff IV K ∞ E := hFactor f hfN hf
  let F (g : N) : End L := g.val.val
  have hFs : ContMDiff K J ∞ F := Units.contMDiff_val.comp (hA.1.1.comp hEmb.1.1)
  have hLexp (x : V) : logValue (α (F (E x))) = βV x :=
    (congrArg logValue (hMapExp x)).trans
      (GeoEleven.UnitriangularLog.log_exp k (βV x) (hu _ ⟨x, x.property, rfl⟩)).2
  have hinj : Injective βV := hβi.comp Subtype.val_injective
  let P : M →L[ℝ] V := βV.leftInverse.toContinuousLinearMap
  let ell : N → V := P ∘ logValue ∘ αL ∘ F
  have hEll : ContMDiff K IV ∞ ell :=
    P.contDiff.contMDiff.comp ((log_contDiff k).contMDiff.comp (αL.contDiff.contMDiff.comp hFs))
  have hleft : LeftInverse ell E := by
    intro x
    change P (logValue (α (F (E x)))) = x
    rw [hLexp]
    exact LinearMap.congr_fun (βV.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr hinj)) x
  have hsurj : Surjective E := by
    intro g
    obtain ⟨x, hx⟩ := (hmem g.val).1 g.property
    exact ⟨⟨x, x.property⟩, Subtype.ext (Subtype.ext hx)⟩
  let e : Diffeomorph IV K V N ∞ :=
    ⟨⟨E, ell, hleft, hleft.rightInverse_of_surjective hsurj⟩, hEs, hEll⟩
  refine ⟨n, N, hn, hN, hmem, B, cN, lgN, hEmb, ⟨e, fun _ => rfl⟩, ?_, ?_⟩
  · let t : GroupLieAlgebra K N ≃ₗ[ℝ] ↥n :=
      (e.symm.mfderivToContinuousLinearEquiv (by simp) (1 : N)).toLinearEquiv
    have hEq : F = (NormedSpace.exp ∘ adV) ∘ e.symm := by
      funext g
      change F g = NormedSpace.exp (adV (e.symm g))
      calc
        F g = F (e (e.symm g)) := congrArg F (e.apply_symm_apply g).symm
        _ = NormedSpace.exp (adV (e.symm g)) :=
          (expAd_val _).trans (congrArg NormedSpace.exp (adLie_eq _).symm)
    have hOne : e 0 = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      change (expAd (0 : L) : End L) = 1
      rw [expAd_val, ← adLie_eq, map_zero, NormedSpace.exp_zero]
    have hZero : e.symm (1 : N) = 0 := by rw [← hOne, e.symm_apply_apply]
    have hDer (v : GroupLieAlgebra K N) : (mfderiv K J F 1 v : End L) = adEnd (t v : L) := by
      have hd := mfderiv_comp_apply_of_eq (I := K) (I' := IV) (I'' := J) (1 : N)
        ((hsExp.comp adV.contDiff).contMDiff.mdifferentiableAt (by simp) (x := (0 : V)))
        (e.symm.contMDiff.mdifferentiableAt (by simp)) hZero v
      rw [← hEq, mfderiv_eq_fderiv] at hd
      have hExp0 : HasFDerivAt (NormedSpace.exp : End L → End L) (ContinuousLinearMap.id ℝ (End L)) 0 :=
        hasFDerivAt_exp_zero
      have hExp0' : HasFDerivAt (NormedSpace.exp : End L → End L)
          (ContinuousLinearMap.id ℝ (End L)) (adV (0 : V)) := by
        simpa only [map_zero] using hExp0
      have hd0 := hExp0'.comp (0 : V) adV.hasFDerivAt
      rw [hd0.fderiv] at hd
      exact hd.trans (adLie_eq _)
    let FM : N → M := αL ∘ F
    have hα : ContMDiff J 𝓘(ℝ, M) ∞ αL := αL.contDiff.contMDiff
    have hFM : ContMDiff K 𝓘(ℝ, M) ∞ FM := hα.comp hFs
    have hD (v : GroupLieAlgebra K N) : (mfderiv K 𝓘(ℝ, M) FM 1 v : M) = β (t v : L) := by
      rw [mfderiv_comp_apply _ (hα.mdifferentiableAt (by simp))
        (hFs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, αL.fderiv, hDer, hβ]
      rfl
    refine ⟨{ t with map_lie' := ?_ }, hDer⟩
    intro v w
    apply Subtype.ext
    apply hβi
    have hz := matrix_derivative_bracket FM hFM (map_one α)
      (fun g h => map_mul α (F g) (F h)) v w
    rw [hD, hD, hD] at hz
    exact hz.trans (β.map_lie _ _).symm
  · intro x s hs g
    have hforward (x : a) (s : H) (hs : s.val = expAd (x : L)) (g : H) (hg : g ∈ N) :
        s * g * s⁻¹ ∈ N := by
      obtain ⟨y, hy⟩ := (hmem g).1 hg
      obtain ⟨z, hz⟩ := normalizes n (by
        change ∀ v ∈ a, ∀ w ∈ n.toSubmodule, ⁅v, w⁆ ∈ n.toSubmodule
        rw [hn]
        exact GeoEleven.D01.IwasawaAlgebra.normalizes_positive L d a ha H₀ h₀) x y
      apply (hmem _).2
      exact ⟨z, by simpa only [Subgroup.coe_mul, Subgroup.coe_inv, hs, ← hy] using hz⟩
    refine ⟨fun hg => ?_, hforward x s hs g⟩
    have hi : (s⁻¹ : H).val = expAd ((-x : a) : L) := by
      change s.val⁻¹ = expAd (-(x : L))
      rw [hs, expAd_neg]
    simpa [mul_assoc] using hforward (-x) s⁻¹ hi (s * g * s⁻¹) hg

end GeoEleven.D01.IwasawaAdjointN
