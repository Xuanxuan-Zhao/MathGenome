import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaLift
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CoverConnectedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointA
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointN
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LieI
import Mathlib.Analysis.Convex.Contractible

open Set Topology TopologicalSpace Function
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01

open Specs.GeoEleven
open Specs.GeoEleven.CoverConnectedSubgroup
open Specs.GeoEleven.D01.IwasawaLift
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.IwasawaAdjointN (adEnd expAd)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

universe e f g b u v

/-- A diffeomorphism over a group homomorphism is multiplicative when the
target inclusion is injective. -/
private def liftGroupEquiv {G B : Type*} [Group G] [Group B]
    {K : Subgroup G} {H : Subgroup B} (p : G →* B) (j : K ≃ H)
    (hj : ∀ x, (j x : B) = p x) : K ≃* H :=
  { j with
    map_mul' := fun x y => Subtype.ext (by
      change (j (x * y) : B) = (j x : B) * (j y : B)
      rw [hj, hj, hj]
      exact p.map_mul _ _) }

set_option maxHeartbeats 800000 in
private theorem liftAnalyticSubgroup
    {E : Type e} {F : Type f} {G : Type g} {B : Type b}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace F B] [IsManifold 𝓘(ℝ, F) ∞ B] [LieGroup 𝓘(ℝ, F) ∞ B]
    (p : G →* B) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (hcover : IsCoveringMap p)
    (hbij : Bijective (groupHomDifferential (E := E) (F := F) p))
    (V : Submodule ℝ E) (H : Subgroup B) (hH : IsClosed (H : Set B))
    (hsc : SimplyConnectedSpace H)
    (D : Submodule ℝ F) [cH : ChartedSpace D H] [IsManifold 𝓘(ℝ, D) ∞ H]
    [LieGroup 𝓘(ℝ, D) ∞ H]
    (hEmb : SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, F) (H.subtype : H → B))
    (hV : ∀ x : E, (∃ y : D, groupHomDifferential (E := D) (F := F) H.subtype y =
      groupHomDifferential (E := E) (F := F) p x) ↔ x ∈ V) :
    LiftedSubgroup.{e, f, g, b, u, v} (E := E) (F := F) p V H := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let K := preimageIdentityComponent p H
  obtain ⟨hK, hconn, hKsc, L, M, _, _, cK, dH, mK, mH, gK, _, hiK, _, _, _, hsame, j, hj⟩ :=
    coverConnectedSubgroup (E := E) (F := F) p hp hcover hbij H hH hsc
  let W : Submodule ℝ E := L.toSubmodule
  let D' : Submodule ℝ F := M.toSubmodule
  letI : ChartedSpace W K := cK
  letI : IsManifold 𝓘(ℝ, W) ∞ K := mK
  letI : LieGroup 𝓘(ℝ, W) ∞ K := gK
  letI : ChartedSpace D' H := dH
  letI : IsManifold 𝓘(ℝ, D') ∞ H := mH
  letI : ConnectedSpace K := hconn
  letI : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
  letI : SecondCountableTopology H := Subtype.secondCountableTopology (H : Set B)
  obtain ⟨idH, hidH⟩ := hsame cH ⟨inferInstance, hEmb⟩
  let j' : Diffeomorph 𝓘(ℝ, W) 𝓘(ℝ, D) K H ∞ := j.trans idH.symm
  have hidInv (z : H) : idH.symm z = z := by
    rw [← hidH z, idH.symm_apply_apply, hidH]
  have hj' (x : K) : (j' x : B) = p x := by
    change (idH.symm (j x) : B) = _
    rw [hidInv, hj]
  let q := liftGroupEquiv p j'.toEquiv hj'
  have hqs : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, D) ∞ q := j'.contMDiff
  have hqsi : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, W) ∞ q.symm := j'.symm.contMDiff
  let dq := groupHomDifferential (E := W) (F := D) q.toMonoidHom
  let di := groupHomDifferential (E := W) (F := E) K.subtype
  let dj := groupHomDifferential (E := D) (F := F) H.subtype
  let dp := groupHomDifferential (E := E) (F := F) p
  letI := TangentLie.tangentLieRingValue (E := W) (G := K)
  letI := TangentLie.tangentLieAlgebraValue (E := W) (G := K)
  letI := TangentLie.tangentLieRingValue (E := D) (G := H)
  letI := TangentLie.tangentLieAlgebraValue (E := D) (G := H)
  obtain ⟨dqEquiv, hdq, _⟩ := exists_lieEquivDifferential q hqs hqsi
  have hqsurj : Surjective dq := fun y => by
    obtain ⟨z, hz⟩ := dqEquiv.surjective y
    exact ⟨z, (hdq z).symm.trans hz⟩
  have hchain (z : W) : dj (dq z) = dp (di z) := by
    have h₁ := groupHomDifferential_comp q.toMonoidHom H.subtype hqs hEmb.1.1
    have h₂ := groupHomDifferential_comp K.subtype p hiK.1.1 hp
    have heq : H.subtype.comp q.toMonoidHom = p.comp K.subtype := MonoidHom.ext hj'
    rw [heq, h₂] at h₁
    exact (congrArg (fun a : _ →L[ℝ] _ => a z) h₁).symm
  let S : ImmersedSubgroup.Inclusion W K E G :=
    ⟨K.subtype, Subtype.val_injective, hiK.1.1, hiK.1.2⟩
  have halg : ImmersedSubgroup.algebraImageValue S = V := by
    ext x
    change (∃ z : W, di z = x) ↔ x ∈ V
    rw [← hV x]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨dq z, hchain z⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hqsurj y
      exact ⟨z, hbij.injective ((hchain z).symm.trans hy)⟩
  refine ⟨hK, hconn, hKsc, W, cK, mK, gK, S, rfl, halg, hiK, ?_,
    D, cH, hH, hEmb, ⟨q, hqs, hqsi⟩, hj'⟩
  intro P T _ _ _ _ _ _ _ _ _ _ _ i hi
  exact LieI.connectedImmersedSubgroup_unique i S (hi.trans halg.symm)

private theorem simplyConnectedTarget {P Q Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [TopologicalSpace Y] [ChartedSpace Q Y]
    (φ : Diffeomorph 𝓘(ℝ, P) 𝓘(ℝ, Q) P Y ∞) :
    SimplyConnectedSpace Y :=
  φ.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

set_option maxHeartbeats 1000000 in
theorem iwasawaLift : iwasawaLiftType.{e, g, u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ L d a ha H₀ hreg hcenter B n
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let I := 𝓘(ℝ, E)
  let R := End L
  letI : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space B := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨F, c, m, gB, hB, ε, hε, p, hAdj, hsurj, hp, _, hcover, hker, hfib, _, hdp⟩ :=
    adjointCover (E := E) (G := G) d.radical_eq_bot hcenter
  let J := 𝓘(ℝ, F)
  letI : ChartedSpace F B := c
  letI : IsManifold J ∞ B := m
  letI : LieGroup J ∞ B := gB
  letI := TangentLie.tangentLieRingValue (E := F) (G := B)
  letI := TangentLie.tangentLieAlgebraValue (E := F) (G := B)
  have hadi : Injective (LieDerivation.ad ℝ L) :=
    LieDerivation.injective_ad_of_center_eq_bot
      (GeoEleven.D02.SemisimpleAlgebra.semisimple_center_eq_bot ℝ L d.radical_eq_bot)
  have hads : Surjective (LieDerivation.ad ℝ L) :=
    fun D => (GeoEleven.D02.SemisimpleAlgebra.derivation_inner_unique ℝ L d.radical_eq_bot D).exists
  let dp := groupHomDifferential (E := E) (F := F) p
  have hbij : Bijective dp := by
    refine ⟨fun x y h => hadi ((hdp x).symm.trans ((congrArg ε h).trans (hdp y))), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := hads (ε y)
    exact ⟨x, ε.injective ((hdp x).trans hx)⟩
  have lift (V : Submodule ℝ L) (H : Subgroup B) (hH : IsClosed (H : Set B))
      (hsc : SimplyConnectedSpace H)
      (D : Submodule ℝ F) [ChartedSpace D H] [IsManifold 𝓘(ℝ, D) ∞ H]
      [LieGroup 𝓘(ℝ, D) ∞ H]
      (hEmb : SmoothEmbedding 𝓘(ℝ, D) J (H.subtype : H → B))
      (halg : Set.range (fun y : D => ε (groupHomDifferential (E := D) (F := F) H.subtype y)) =
        Set.range (fun x : V => LieDerivation.ad ℝ L (x : L))) :
      LiftedSubgroup.{e, e, g, e, u, v} (E := E) (F := F) p V H := by
    apply liftAnalyticSubgroup p hp hcover hbij V H hH hsc D hEmb
    intro x
    constructor
    · rintro ⟨y, hy⟩
      have hm : LieDerivation.ad ℝ L x ∈
          Set.range (fun y : D => ε (groupHomDifferential (E := D) (F := F) H.subtype y)) :=
        ⟨y, (congrArg ε hy).trans (hdp x)⟩
      rw [halg] at hm
      obtain ⟨X, hX⟩ := hm
      exact hadi hX ▸ X.property
    · intro hx
      have hm : LieDerivation.ad ℝ L x ∈
          Set.range (fun X : V => LieDerivation.ad ℝ L (X : L)) := ⟨⟨x, hx⟩, rfl⟩
      rw [← halg] at hm
      obtain ⟨y, hy⟩ := hm
      exact ⟨y, ε.injective (hy.trans (hdp x).symm)⟩
  obtain ⟨Abar, hAclosed, DA, cA, mA, gA, hAemb, hAalg, φA, hφA⟩ :=
    IwasawaAdjointA.adjointA L d a ha H₀ hreg F hB ε hε
  letI : ChartedSpace DA Abar := cA
  letI : IsManifold 𝓘(ℝ, DA) ∞ Abar := mA
  letI : LieGroup 𝓘(ℝ, DA) ∞ Abar := gA
  have hAclosed' : IsClosed (Abar : Set B) := by
    have hpre : B.subtype ⁻¹' (B.subtype '' (Abar : Set B)) = (Abar : Set B) :=
      preimage_image_eq _ Subtype.val_injective
    rw [← hpre]
    exact hAclosed.preimage continuous_subtype_val
  have hφAu (x : a) : (φA x).val.val = expAd (x : L) := Units.ext (hφA x)
  have hAmem (b : B) : b ∈ Abar ↔ ∃ x : a, expAd (x : L) = b.val := by
    constructor
    · intro hb
      obtain ⟨x, hx⟩ := φA.surjective ⟨b, hb⟩
      exact ⟨x, (hφAu x).symm.trans (congrArg (fun z : Abar => z.val.val) hx)⟩
    · rintro ⟨x, hx⟩
      have h : (φA x).val = b := Subtype.ext ((hφAu x).trans hx)
      exact h ▸ (φA x).property
  obtain ⟨n', Nbar, hn', hNclosed, hNmem, DN, cN, gN, hNemb, ⟨φN, _⟩, ⟨εN, hεN⟩, _⟩ :=
    IwasawaAdjointN.adjointN d a ha H₀ hreg F hB
  letI : ChartedSpace DN Nbar := cN
  letI : LieGroup 𝓘(ℝ, DN) ∞ Nbar := gN
  let K := 𝓘(ℝ, DN)
  letI := TangentLie.tangentLieRingValue (E := DN) (G := Nbar)
  letI := TangentLie.tangentLieAlgebraValue (E := DN) (G := Nbar)
  have hNder (z : DN) :
      ε (groupHomDifferential (E := DN) (F := F) Nbar.subtype z) =
        LieDerivation.ad ℝ L (εN z : L) := by
    ext x
    rw [hε]
    have hs : ContMDiff J 𝓘(ℝ, R) ∞ (fun b : B => (b.val : R)) :=
      Units.contMDiff_val.comp hB.1.1
    have hc := mfderiv_comp_apply_of_eq (I := K) (I' := J) (I'' := 𝓘(ℝ, R))
      (1 : Nbar) (hs.mdifferentiableAt (by simp)) (hNemb.1.1.mdifferentiableAt (by simp))
      Nbar.subtype.map_one z
    rw [groupHomDifferential_apply]
    exact congrArg (fun T : R => T x) (hc.symm.trans (hεN z))
  have hNalg : Set.range (fun z : DN =>
      ε (groupHomDifferential (E := DN) (F := F) Nbar.subtype z)) =
      Set.range (fun x : n'.toSubmodule => LieDerivation.ad ℝ L (x : L)) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨εN z, (εN z).property⟩, (hNder z).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := εN.surjective ⟨x, x.property⟩
      exact ⟨z, (hNder z).trans (congrArg (fun w : n' => LieDerivation.ad ℝ L (w : L)) hz)⟩
  have hAsc : SimplyConnectedSpace Abar :=
    @simplyConnectedTarget _ _ _ _ _ _ _ _ _ φA
  have hNsc : SimplyConnectedSpace Nbar :=
    @simplyConnectedTarget _ _ _ _ _ _ _ _ _ φN
  have hNl : LiftedSubgroup.{e, e, g, e, u, v} (E := E) (F := F) p n'.toSubmodule Nbar :=
    lift n'.toSubmodule Nbar hNclosed hNsc DN hNemb hNalg
  change n'.toSubmodule = n at hn'
  refine ⟨F, c, m, gB, hB, p, hAdj, hp, hcover, hsurj, hker, hfib,
    Abar, Nbar, hAmem, ?_, lift a Abar hAclosed' hAsc DA hAemb hAalg, hn' ▸ hNl⟩
  rw [← hn']
  exact hNmem

end GeoEleven.D01
