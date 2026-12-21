import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaLift
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IwasawaAdjointProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanPolar

open scoped ContDiff Manifold
open Set Topology

noncomputable section

namespace GeoEleven.D01

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.CoverConnectedSubgroup (preimageIdentityComponent)
open Specs.GeoEleven.D01.IwasawaProduct

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Compare two embedded manifold structures on the same closed subgroup. -/
private theorem embeddedIdentity
    {E : Type u} {G : Type w} {V W : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {S : Subgroup G} (hS : IsClosed (S : Set G))
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [cV : ChartedSpace V S] [IsManifold 𝓘(ℝ, V) ∞ S]
    [cW : ChartedSpace W S] [IsManifold 𝓘(ℝ, W) ∞ S]
    (hV : SmoothEmbedding 𝓘(ℝ, V) 𝓘(ℝ, E) (S.subtype : S → G))
    (hW : SmoothEmbedding 𝓘(ℝ, W) 𝓘(ℝ, E) (S.subtype : S → G)) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (id : S → S) := by
  obtain ⟨_, _, _, _, _, _, _, _, hCompare⟩ := closedSubgroup.{u, w, 0, 0, v} (E := E) S hS
  obtain ⟨v, hv⟩ := hCompare cV ⟨inferInstance, hV⟩
  obtain ⟨w, hw⟩ := hCompare cW ⟨inferInstance, hW⟩
  have h : (v.trans w.symm : S → S) = id := by
    funext s
    change w.symm (v s) = s
    calc
      w.symm (v s) = w.symm (w s) :=
        congrArg (fun z => w.symm z) ((hv s).trans (hw s).symm)
      _ = s := w.symm_apply_apply s
  rw [← h]
  exact (v.trans w.symm).contMDiff

/-- Factor a smooth ambient map through the specified embedded subgroup. -/
private theorem embeddedFactor
    {E G W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {S : Subgroup G} (hS : IsClosed (S : Set G))
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [c : ChartedSpace W S] [IsManifold 𝓘(ℝ, W) ∞ S]
    (hW : SmoothEmbedding 𝓘(ℝ, W) 𝓘(ℝ, E) (S.subtype : S → G))
    (f : G → S) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => (f x).val)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ f := by
  obtain ⟨_, _, _, _, _, _, _, factor, compare⟩ := closedSubgroup (E := E) S hS
  obtain ⟨j, hj⟩ := compare c ⟨inferInstance, hW⟩
  have h := j.symm.contMDiff.comp (factor _ (fun x => (f x).property) hf)
  convert h using 1
  funext x
  change f x = j.symm (f x)
  calc
    f x = j.symm (j (f x)) := (j.symm_apply_apply _).symm
    _ = j.symm (f x) := congrArg (fun z => j.symm z) (hj _)

universe e g

set_option maxHeartbeats 2400000 in
theorem iwasawaProduct : iwasawaProductType.{e, g} := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ I L d a ha H₀ hreg hcenter B Kbar n
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨F, cB, mB, gB, hB, p, hp, hps, _, _, _, _, Abar, Nbar, hAbar, hNbar, hA, hN⟩ :=
    iwasawaLift.{e, g, e, g} (E := E) (G := G) d a ha H₀ hreg hcenter
  letI : ChartedSpace F B := cB
  letI : IsManifold 𝓘(ℝ, F) ∞ B := mB
  letI : LieGroup 𝓘(ℝ, F) ∞ B := gB
  letI : T2Space (End L)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology (End L)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space B := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  let K := Kbar.comap (B.subtype.comp p)
  let A := preimageIdentityComponent p Abar
  let N := preimageIdentityComponent p Nbar
  obtain ⟨q, hq, hKcompact, hKconn, _, _, T, hT, cK, mK, gK, hK, ⟨lK, hlK⟩, _, _⟩ :=
    CartanPolar.cartanPolar (E := E) (G := G) d hcenter
  have hpq : p = q := by
    ext x : 1
    apply Subtype.ext
    apply Units.ext
    let t := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L t _ L t _ _ _
    intro v
    exact (hp x v).trans (hq x v).symm
  subst q
  let WK : Submodule ℝ E := T.toSubmodule
  letI : ChartedSpace WK K := cK
  letI : IsManifold 𝓘(ℝ, WK) ∞ K := mK
  letI : LieGroup 𝓘(ℝ, WK) ∞ K := gK
  obtain ⟨hAc, hAconn, hAsc, WA, cA, mA, gA, sA, hsA, halgA, heA, _,
    _, _, _, _, liftA, hliftA⟩ := hA
  obtain ⟨hNc, hNconn, hNsc, WN, cN, mN, gN, sN, hsN, halgN, heN, _,
    _, _, _, _, liftN, hliftN⟩ := hN
  letI : ChartedSpace WA A := cA
  letI : ChartedSpace WN N := cN
  letI : IsManifold 𝓘(ℝ, WA) ∞ A := mA
  letI : IsManifold 𝓘(ℝ, WN) ∞ N := mN
  letI : LieGroup 𝓘(ℝ, WA) ∞ A := gA
  letI : LieGroup 𝓘(ℝ, WN) ∞ N := gN
  obtain ⟨_, VK, _, cVK, _, _, _, gVK, _, heKbar, _, _⟩ :=
    AdjointPolar.polar d
  letI : ChartedSpace VK Kbar := cVK
  letI : LieGroup 𝓘(ℝ, VK) ∞ Kbar := gVK
  obtain ⟨Abar', Nbar', hAbar', hNbar', VA, VN, cVA, cVN, gVA, gVN, heAbar', heNbar',
    product, hproduct⟩ :=
    IwasawaAdjointProduct.adjointProduct L d a ha H₀ hreg F VK hB heKbar
  have eqA : Abar' = Abar := Subgroup.ext fun x => (hAbar' x).trans (hAbar x).symm
  have eqN : Nbar' = Nbar := Subgroup.ext fun x => (hNbar' x).trans (hNbar x).symm
  subst Abar'
  subst Nbar'
  letI : ChartedSpace VA Abar := cVA
  letI : ChartedSpace VN Nbar := cVN
  letI : LieGroup 𝓘(ℝ, VA) ∞ Abar := gVA
  letI : LieGroup 𝓘(ℝ, VN) ∞ Nbar := gVN
  let IK := 𝓘(ℝ, WK)
  let IA := 𝓘(ℝ, WA)
  let IN := 𝓘(ℝ, WN)
  let J := 𝓘(ℝ, F)
  let coordinates (x : G) : Kbar × Abar × Nbar := product.symm (p x)
  let xA (x : G) : A := liftA.val.symm (coordinates x).2.1
  let xN (x : G) : N := liftN.val.symm (coordinates x).2.2
  have hcoordinates (x : G) :
      (p x).val = (coordinates x).1.val * (p (xA x).val).val * (p (xN x).val).val := by
    have h := hproduct (coordinates x)
    change (product (product.symm (p x))).val = _ at h
    rw [product.apply_symm_apply] at h
    have h1 := hliftA (xA x)
    have h2 := hliftN (xN x)
    change (liftA.val (liftA.val.symm (coordinates x).2.1)).val = _ at h1
    change (liftN.val (liftN.val.symm (coordinates x).2.2)).val = _ at h2
    rw [MulEquiv.apply_symm_apply] at h1 h2
    rw [← h1, ← h2]
    exact h
  let xK (x : G) : K := ⟨x * (xN x).val⁻¹ * (xA x).val⁻¹, by
    change (p (x * (xN x).val⁻¹ * (xA x).val⁻¹)).val ∈ Kbar
    simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      hcoordinates x, mul_inv_cancel_right] using (coordinates x).1.property⟩
  have hcs : ContMDiff I (𝓘(ℝ, VK).prod (𝓘(ℝ, VA).prod 𝓘(ℝ, VN))) ∞ coordinates :=
    product.symm.contMDiff.comp hps
  -- Use local inverses of the adjoint cover to verify smoothness of the lifts.
  obtain ⟨F', cB', mB', _, hB', _, _, p', hp', _, _, hlocal, _, _, _, _, _⟩ :=
    adjointCover (E := E) (G := G) d.radical_eq_bot hcenter
  have hpp' : p = p' := by
    ext x : 1
    apply Subtype.ext
    apply Units.ext
    let t := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L t _ L t _ _ _
    intro v
    exact (hp x v).trans (hp' x v).symm
  subst p'
  let J' := 𝓘(ℝ, F')
  letI : ChartedSpace F' B := cB'
  letI : IsManifold J' ∞ B := mB'
  have hBclosed : IsClosed (B : Set (End L)ˣ) := AutomorphismLie.identityComponentClosed
  have hId : ContMDiff J J' ∞ (id : B → B) := embeddedIdentity hBclosed hB hB'
  have smoothOfLift (f : G → G) (hf : Continuous f)
      (hs : ContMDiff I J' ∞ (p ∘ f)) : ContMDiff I I ∞ f := by
    intro x
    have h := (hlocal (f x)).contMDiffAt_localInverse.comp x (hs x)
    exact h.congr_of_eventuallyEq
      (((hlocal (f x)).localInverse_eventuallyEq_left.comp_tendsto
        (hf.continuousAt (x := x)).tendsto).symm)
  have hAs : ContMDiff I IA ∞ xA := by
    apply embeddedFactor hAc heA
    apply smoothOfLift
    · exact continuous_subtype_val.comp (liftA.property.2.continuous.comp
        (continuous_fst.comp (continuous_snd.comp hcs.continuous)))
    · have h := hId.comp (heAbar'.1.1.comp (contMDiff_fst.comp (contMDiff_snd.comp hcs)))
      convert h using 1
      funext x
      exact (hliftA (xA x)).symm.trans (congrArg Subtype.val (liftA.val.apply_symm_apply _))
  have hNs : ContMDiff I IN ∞ xN := by
    apply embeddedFactor hNc heN
    apply smoothOfLift
    · exact continuous_subtype_val.comp (liftN.property.2.continuous.comp
        (continuous_snd.comp (continuous_snd.comp hcs.continuous)))
    · have h := hId.comp (heNbar'.1.1.comp (contMDiff_snd.comp (contMDiff_snd.comp hcs)))
      convert h using 1
      funext x
      exact (hliftN (xN x)).symm.trans (congrArg Subtype.val (liftN.val.apply_symm_apply _))
  have hKs : ContMDiff I IK ∞ xK :=
    embeddedFactor hKcompact.isClosed hK xK
      ((contMDiff_id.mul (heN.1.1.comp hNs).inv).mul (heA.1.1.comp hAs).inv)
  let multiplication (z : K × A × N) : G := z.1.val * z.2.1.val * z.2.2.val
  let inverse (x : G) : K × A × N := (xK x, xA x, xN x)
  have hright (x : G) : multiplication (inverse x) = x := by
    change x * (xN x).val⁻¹ * (xA x).val⁻¹ * (xA x).val * (xN x).val = x
    simp only [inv_mul_cancel_right]
  have hleft (z : K × A × N) : inverse (multiplication z) = z := by
    let zbar : Kbar × Abar × Nbar :=
      (⟨(p z.1.val).val, z.1.property⟩, liftA.val z.2.1, liftN.val z.2.2)
    have hz : product zbar = p (multiplication z) := by
      apply Subtype.ext
      rw [hproduct]
      change (p z.1.val).val * (liftA.val z.2.1).val.val * (liftN.val z.2.2).val.val =
        (p (z.1.val * z.2.1.val * z.2.2.val)).val
      simp only [hliftA, hliftN, map_mul, Subgroup.coe_mul]
    have hcoord : coordinates (multiplication z) = zbar := by
      change product.symm (p (multiplication z)) = zbar
      rw [← hz, product.symm_apply_apply]
    have hza : xA (multiplication z) = z.2.1 := by simp [xA, hcoord, zbar]
    have hzn : xN (multiplication z) = z.2.2 := by simp [xN, hcoord, zbar]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext hza hzn)
    change multiplication z * (xN (multiplication z)).val⁻¹ *
      (xA (multiplication z)).val⁻¹ = z.1.val
    rw [hza, hzn]
    simp only [multiplication, mul_inv_cancel_right]
  have hrK : (LieGroups.groupHomDifferentialValue (E := WK) (F := E)
      K.subtype).toLinearMap.range = Specs.GeoEleven.D01.CartanData.kValue L d := by
    ext x
    change (∃ y, LieGroups.groupHomDifferentialValue (E := WK) (F := E) K.subtype y = x) ↔ _
    rw [← SetLike.mem_coe, ← hT]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← hlK y]
      exact (lK y).property
    · intro hx
      obtain ⟨y, hy⟩ := lK.surjective ⟨x, hx⟩
      exact ⟨y, (hlK y).symm.trans (congrArg Subtype.val hy)⟩
  have hrA : (LieGroups.groupHomDifferentialValue (E := WA) (F := E)
      A.subtype).toLinearMap.range = a := by
    unfold ImmersedSubgroup.algebraImageValue at halgA
    rw [hsA] at halgA
    exact halgA
  have hrN : (LieGroups.groupHomDifferentialValue (E := WN) (F := E)
      N.subtype).toLinearMap.range = n := by
    unfold ImmersedSubgroup.algebraImageValue at halgN
    rw [hsN] at halgN
    exact halgN
  refine ⟨p, hp, hKcompact, hKconn, A, N, hAc, hAconn, hAsc, hNc, hNconn, hNsc,
    WK, WA, WN, cK, cA, cN, mK, mA, mN, gK, gA, gN, hK, heA, heN, hrK, hrA, hrN, ?_⟩
  refine ⟨⟨⟨multiplication, inverse, hleft, hright⟩, ?_, hKs.prodMk (hAs.prodMk hNs)⟩,
    fun _ => rfl⟩
  exact ((hK.1.1.comp contMDiff_fst).mul (heA.1.1.comp (contMDiff_fst.comp contMDiff_snd))).mul
    (heN.1.1.comp (contMDiff_snd.comp contMDiff_snd))

end GeoEleven.D01
