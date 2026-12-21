import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviCoverFactors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LeviSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteCenter

open scoped ContDiff Manifold Pointwise Topology
open Function Set Filter
open Specs.GeoEleven.TangentLie
open Specs.GeoEleven.LieGroups (groupHomDifferentialValue)

namespace GeoEleven.D02.LeviCoverFactors

private theorem radical_map_le
    {V W : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W] (D : V ≃ₗ⁅ℝ⁆ W) :
    (LieAlgebra.radical ℝ V).map D.toLieHom ≤ LieAlgebra.radical ℝ W := by
  let A := LieAlgebra.radical ℝ V
  let C := A.map D.toLieHom
  have hC : C.toLieSubalgebra = A.toLieSubalgebra.map D.toLieHom := by
    apply SetLike.ext
    intro x
    change x ∈ C.toSubmodule ↔ x ∈ A.toSubmodule.map D.toLinearMap
    rw [LieIdeal.coe_map_of_surjective D.surjective]
  have hsolv : LieAlgebra.IsSolvable C.toLieSubalgebra := by
    rw [hC]
    exact (LieAlgebra.solvable_iff_equiv_solvable
      (A.toLieSubalgebra.equivMapOfInjective D.toLieHom D.injective)).mp
      (show LieAlgebra.IsSolvable A from inferInstance)
  exact (LieAlgebra.LieIdeal.solvable_iff_le_radical ℝ W C).mp hsolv

private theorem map_mem_radical
    {V W : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    (D : V ≃ₗ⁅ℝ⁆ W) (x : V) (hx : x ∈ LieAlgebra.radical ℝ V) :
    D x ∈ LieAlgebra.radical ℝ W := by
  apply radical_map_le D
  change D x ∈ ((LieAlgebra.radical ℝ V).map D.toLieHom).toSubmodule
  rw [LieIdeal.coe_map_of_surjective D.surjective]
  exact ⟨x, hx, rfl⟩

private theorem mem_radical_iff
    {V W : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W] (D : V ≃ₗ⁅ℝ⁆ W) (x : V) :
    D x ∈ LieAlgebra.radical ℝ W ↔ x ∈ LieAlgebra.radical ℝ V :=
  ⟨fun h => by simpa using map_mem_radical D.symm (D x) h, map_mem_radical D x⟩

private noncomputable def radicalQuotientEquiv
    {W V : Type*} [LieRing W] [LieAlgebra ℝ W] [FiniteDimensional ℝ W]
    [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V] (D : W ≃ₗ⁅ℝ⁆ V) :
    (W ⧸ LieAlgebra.radical ℝ W) ≃ₗ⁅ℝ⁆ (V ⧸ LieAlgebra.radical ℝ V) := by
  let A := (LieAlgebra.radical ℝ W).toSubmodule
  let B := (LieAlgebra.radical ℝ V).toSubmodule
  have hmap : A.map D.toLinearMap = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_radical_iff D x).2 hx
    · intro hy
      change y ∈ LieAlgebra.radical ℝ V at hy
      exact ⟨D.symm y, (mem_radical_iff D _).1 (by simpa using hy), D.apply_symm_apply y⟩
  refine { Submodule.Quotient.equiv A B D.toLinearEquiv hmap with map_lie' := ?_ }
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      change (LieSubmodule.Quotient.mk (D ⁅a,b⁆) : V ⧸ LieAlgebra.radical ℝ V) =
        LieSubmodule.Quotient.mk ⁅D a,D b⁆
      rw [D.map_lie]

private theorem comap_map_ker
    {U G S : Type*} [Group U] [Group G] [Group S]
    (π : U →* G) (p : U →* S) :
    (p.ker.map π).comap π = (π.ker.map p).comap p := by
  ext x
  constructor
  · rintro ⟨r, hr, he⟩
    refine ⟨r⁻¹ * x, ?_, ?_⟩
    · change π (r⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    · change p r = 1 at hr
      simp [hr]
  · rintro ⟨g, hg, he⟩
    refine ⟨x * g⁻¹, ?_, ?_⟩
    · change p (x * g⁻¹) = 1
      rw [map_mul, map_inv, he, mul_inv_cancel]
    · change π g = 1 at hg
      simp [hg]

private theorem comap_map_eq_mul_ker
    {U G : Type*} [Group U] [Group G] (π : U →* G) (R : Subgroup U) :
    ((R.map π).comap π : Set U) = (R : Set U) * (π.ker : Set U) := by
  ext x
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, r⁻¹ * x, by change π (r⁻¹ * x) = 1; simp [he], by simp⟩
  · rintro ⟨r, hr, g, hg, rfl⟩
    change π g = 1 at hg
    exact ⟨r, hr, by simp [hg]⟩

private theorem map_le_center
    {U S : Type*} [Group U] [Group S] (p : U →* S) (hp : Surjective p)
    (Γ : Subgroup U) (hΓ : Γ ≤ Subgroup.center U) :
    Γ.map p ≤ Subgroup.center S := by
  rintro s ⟨x, hx, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨z, rfl⟩ := hp y
  simpa only [map_mul] using congrArg p (Subgroup.mem_center_iff.mp (hΓ hx) z)

private theorem eventuallyEq_ker_comap
    {U S : Type*} [Group U] [Group S] [TopologicalSpace U] [TopologicalSpace S]
    (p : U →* S) (hp : Continuous p) (Δ : Subgroup S)
    (hΔ : DiscreteTopology Δ) :
    (Δ.comap p : Set U) =ᶠ[nhds (1 : U)] (p.ker : Set U) := by
  obtain ⟨O, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (isDiscrete_iff_discreteTopology.mpr hΔ) 1 Δ.one_mem
  have h1 : (1 : S) ∈ O := by
    have : (1 : S) ∈ O ∩ (Δ : Set S) := he.symm ▸ mem_singleton 1
    exact this.1
  filter_upwards [(ho.preimage hp).mem_nhds (show p 1 ∈ O by simpa)] with x hx
  apply propext
  change p x ∈ Δ ↔ p x = 1
  exact ⟨fun hd => mem_singleton_iff.mp (he ▸ ⟨hx, hd⟩),
    fun h => h.symm ▸ Δ.one_mem⟩

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_quotient
    {E U G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group U] [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
    [ChartedSpace E U] [IsManifold 𝓘(ℝ,E) ∞ U] [LieGroup 𝓘(ℝ,E) ∞ U] [ConnectedSpace U]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (π : U →* G) (hc : GeoElevenSpecs.D02.BasedCover π 1 1)
    (hl : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ π)
    (hd : DiscreteTopology π.ker) (hz : π.ker ≤ Subgroup.center U) :
    ∃ (B : Submodule ℝ E) (c : ChartedSpace B (U ⧸ π.ker)),
      letI := c
      ∃ (_ : IsManifold 𝓘(ℝ,B) ∞ (U ⧸ π.ker)) (_ : LieGroup 𝓘(ℝ,B) ∞ (U ⧸ π.ker))
        (q : (U ⧸ π.ker) ≃* G) (d : Diffeomorph 𝓘(ℝ,B) 𝓘(ℝ,E) (U ⧸ π.ker) G ∞),
        IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (QuotientGroup.mk : U → U ⧸ π.ker) ∧
        (∀ x, q (QuotientGroup.mk x) = π x) ∧ ∀ x, d x = q x := by
  let Γ := π.ker
  obtain ⟨_, t2, sc, B, c, m, lg, hs, cov, surj, loc, _⟩ :=
    discreteCentralQuotient (E := E) Γ hz (isDiscrete_iff_discreteTopology.mpr hd)
  let Q := U ⧸ Γ
  let mk : U →* Q := QuotientGroup.mk' Γ
  let q : Q ≃* G := QuotientGroup.quotientKerEquivOfSurjective π hc.2.1
  have hq (x : U) : q (mk x) = π x := rfl
  have hker : mk.ker = π.ker := QuotientGroup.ker_mk' Γ
  have hc' : GeoElevenSpecs.D02.BasedCover mk 1 1 := ⟨cov, surj, map_one mk⟩
  obtain ⟨a, ⟨ha, haeq⟩, _⟩ :=
    (coverDescent mk π hc' loc hl.contMDiff).1 hker.le
  obtain ⟨b, ⟨hb, hbeq⟩, _⟩ :=
    (coverDescent π mk hc hl hs).1 hker.ge
  have ha' : (a : Q → G) = q := by
    funext y
    obtain ⟨x, rfl⟩ := surj y
    exact (DFunLike.congr_fun haeq x).trans (hq x).symm
  have hb' : (b : G → Q) = q.symm := by
    funext y
    obtain ⟨x, rfl⟩ := hc.2.1 y
    exact (DFunLike.congr_fun hbeq x).trans (q.symm_apply_eq.mpr (hq x).symm).symm
  let d : Diffeomorph 𝓘(ℝ,B) 𝓘(ℝ,E) Q G ∞ :=
    { q.toEquiv with
      contMDiff_toFun := ha' ▸ ha
      contMDiff_invFun := hb' ▸ hb }
  exact ⟨B, c, m, lg, q, d, loc, hq, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem leviCoverFactors : Specs.GeoEleven.D02.LeviCoverFactors.leviCoverFactorsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I V rad L e he
  letI := tangentLieRingValue (E := E) (G := G)
  letI := tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨U, tU, f, pt, hf⟩ :=
    exists_basedUniversalCover E G (show IsManifold I ∞ G from inferInstance) 1
  obtain ⟨t2U, scU, law, cU, _, mU, lgU, π, hπeq, hloc, hΓd, hΓz, D, hD⟩ :=
    exists_universalCoverLieGroup (E := E) f pt hf
  letI := law
  letI := cU
  letI := mU
  letI := lgU
  letI : SimplyConnectedSpace U := hf.2
  letI : ConnectedSpace U := inferInstance
  letI := tangentLieRingValue (E := E) (G := U)
  letI := tangentLieAlgebraValue (E := E) (G := U)
  let W := GroupLieAlgebra I U
  letI : FiniteDimensional ℝ W := inferInstanceAs (FiniteDimensional ℝ E)
  have hlocπ : IsLocalDiffeomorph I I ∞ π := hπeq.symm ▸ hloc
  have hπ : GeoElevenSpecs.D02.BasedCover π 1 1 :=
    ⟨hπeq.symm ▸ hf.1.1, hπeq.symm ▸ hf.1.2.1, map_one π⟩
  have hquot := smooth_quotient π hπ hlocπ hΓd hΓz
  let Lup := L.map D.symm.toLieHom
  let mL : L ≃ₗ⁅ℝ⁆ Lup := L.equivMapOfInjective D.symm.toLieHom D.symm.injective
  have hmL (x : Lup) : (mL.symm x : V) = D (x : W) := by
    have hx : (mL (mL.symm x) : W) = (x : W) := congrArg Subtype.val (mL.apply_symm_apply x)
    change D.symm (mL.symm x : V) = (x : W) at hx
    exact D.symm_apply_eq.mp hx
  let qD := radicalQuotientEquiv D
  have hqD (x : W) : qD (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (D x) := rfl
  let eup := (mL.symm.trans e).trans qD.symm
  have heup (x : Lup) : eup x = LieSubmodule.Quotient.mk (x : W) := by
    apply qD.injective
    change qD (qD.symm (e (mL.symm x))) = qD (LieSubmodule.Quotient.mk (x : W))
    rw [qD.apply_symm_apply, hqD, he, hmL]
  obtain ⟨F, S, nF, sF, fF, gS, tS, t2S, scS, conS, spS, cS, mS, lgS,
    mark, p, i, hp, hi, hsemi, hsplit, hsub, hemb, hclosedS, _, hclosedR, hnormalR,
    conR, spR, solvR, cR, mR, lgR, hembR, _, α, d, prod, hα, hαsmooth, hd, _, hprod⟩ :=
    LeviSplit.leviSplit (E := E) (G := U) Lup eup heup
  let J := 𝓘(ℝ, F)
  letI := tangentLieRingValue (E := F) (G := S)
  letI := tangentLieAlgebraValue (E := F) (G := S)
  let markG := mark.trans mL.symm
  have hpG (v : W) : e (markG (groupHomDifferentialValue p.val v)) =
      LieSubmodule.Quotient.mk (N := rad) (D v) := by
    have h := congrArg qD (hp v)
    change qD (qD.symm (e (markG (groupHomDifferentialValue p.val v)))) = _ at h
    simpa only [qD.apply_symm_apply, hqD] using h
  have hiG (v : GroupLieAlgebra J S) :
      D (groupHomDifferentialValue i.val v) = (markG v : V) := by
    rw [hi, ← hmL]
    rfl
  let R := p.val.ker
  let Δ := π.ker.map p.val
  let RG := R.map π
  have hzΔ : Δ ≤ Subgroup.center S := map_le_center p.val hsplit.surjective π.ker hΓz
  obtain ⟨hclΔ, hdΔ⟩ := DiscreteCenter.subgroup_closed_discrete (E := F) hsemi Δ hzΔ
  have hpre : RG.comap π = Δ.comap p.val := comap_map_ker π p.val
  have hnear : (RG.comap π : Set U) =ᶠ[nhds (1 : U)] (R : Set U) :=
    hpre.symm ▸ eventuallyEq_ker_comap p.val p.property.continuous Δ hdΔ
  have hclRG : IsClosed (RG : Set G) := by
    have hq := hlocπ.isOpenMap.isQuotientMap hlocπ.contMDiff.continuous hπ.2.1
    apply (hq.isCoinducing.isClosed_preimage (s := (RG : Set G))).mp
    change IsClosed (RG.comap π : Set U)
    rw [hpre]
    exact hclΔ.preimage p.property.continuous
  let rπ : R →* RG := π.subgroupMap R
  have hsurjR : Surjective rπ := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcRG : ConnectedSpace RG := by
    apply hsurjR.connectedSpace
    exact (hlocπ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk
      (fun x : R => (rπ x).property)
  have hnRG : RG.Normal := hnormalR.map π hπ.2.1
  have hsRG : Group.IsSolvable RG := Group.isSolvable_of_surjective (f := rπ) hsurjR
  obtain ⟨_, t2Q, scQ, B, cQ, mQ, lgQ, hsmQ, _, _, _, DQ, hDQ⟩ :=
    discreteCentralQuotient (E := F) Δ hzΔ (isDiscrete_iff_discreteTopology.mpr hdΔ)
  letI : Δ.Normal := Δ.normal_of_le_center hzΔ
  letI := tangentLieRingValue (E := B) (G := S ⧸ Δ)
  letI := tangentLieAlgebraValue (E := B) (G := S ⧸ Δ)
  let q : S →* S ⧸ Δ := QuotientGroup.mk' Δ
  have hqker : q.ker = Δ := QuotientGroup.ker_mk' Δ
  let u := q.comp p.val
  have hu : ContMDiff I 𝓘(ℝ, B) ∞ u := hsmQ.comp p.property
  have huker : u.ker = RG.comap π := by
    rw [hpre]
    exact congrArg (Subgroup.comap p.val) hqker
  have hle : π.ker ≤ u.ker := by
    rw [huker, hpre]
    exact Subgroup.le_comap_map _ _
  obtain ⟨g, ⟨hg, hge⟩, _⟩ :=
    (coverDescent π u hπ hlocπ hu).1 hle
  have hgker : g.ker = RG := by
    ext y
    obtain ⟨x, rfl⟩ := hπ.2.1 y
    change g (π x) = 1 ↔ x ∈ RG.comap π
    rw [← huker]
    change (g.comp π) x = 1 ↔ u x = 1
    rw [hge]
  have hdg (x : W) :
      groupHomDifferentialValue g (D x) = DQ (groupHomDifferentialValue p.val x) := by
    rw [hD, hDQ]
    have h₁ := groupHomDifferential_comp π g hlocπ.contMDiff hg
    have h₂ := groupHomDifferential_comp p.val q p.property hsmQ
    rw [hge] at h₁
    exact (DFunLike.congr_fun h₁ x).symm.trans (DFunLike.congr_fun h₂ x)
  have hdirs : Specs.GeoEleven.ClosedDirections.directionsValue RG = (rad : Set V) := by
    ext v
    obtain ⟨x, rfl⟩ := D.surjective v
    have h := InjectiveDifferential.differential_eq_zero_iff_exp_mem_ker (E := E) (F := B) g hg (D x)
    change (∀ t : ℝ, Specs.GeoEleven.Exponential.expValue (E := E) (t • D x) ∈ RG) ↔ D x ∈ rad
    rw [← hgker]
    rw [← h, hdg]
    constructor
    · intro hz
      have hpzero : groupHomDifferentialValue p.val x = 0 :=
        DQ.injective (hz.trans DQ.map_zero.symm)
      exact (LieSubmodule.Quotient.mk_eq_zero' (N := rad)).mp (by
        rw [← hpG, hpzero, map_zero, map_zero])
    · intro hx
      have hzero : e (markG (groupHomDifferentialValue p.val x)) = 0 :=
        (hpG x).trans ((LieSubmodule.Quotient.mk_eq_zero' (N := rad)).mpr hx)
      rw [← e.map_zero] at hzero
      have hzero' := e.injective hzero
      rw [← markG.map_zero] at hzero'
      rw [markG.injective hzero', map_zero]
  obtain ⟨A, hA, cRG, mRG, lgRG, embRG, ⟨eRG, heRG⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) RG hclRG
  have hAeq : A = rad.toLieSubalgebra := SetLike.coe_injective (hA.trans hdirs)
  have hrad : (let K : Submodule ℝ E := rad.toSubmodule
                ∃ c : ChartedSpace K RG,
                  letI := c
                  ∃ (_ : IsManifold 𝓘(ℝ,K) ∞ RG) (_ : LieGroup 𝓘(ℝ,K) ∞ RG),
                    letI := tangentLieRingValue (E := K) (G := RG)
                    letI := tangentLieAlgebraValue (E := K) (G := RG)
                    SmoothEmbedding 𝓘(ℝ,K) I (RG.subtype : RG → G) ∧
                    ∃ j : GroupLieAlgebra 𝓘(ℝ,K) RG ≃ₗ⁅ℝ⁆ rad,
                      ∀ v, (j v : V) = groupHomDifferentialValue RG.subtype v) := by
    subst A
    exact ⟨cRG, mRG, lgRG, embRG, eRG, heRG⟩
  let w := π.comp prod.toMonoidHom
  have hwz : w.ker ≤ Subgroup.center (R ⋊[α] S) := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply prod.injective
    simpa only [map_mul] using
      Subgroup.mem_center_iff.mp (hΓz (show prod x ∈ π.ker from hx)) (prod y)
  exact ⟨U, law, tU, t2U, scU, cU, mU, lgU, hf.2, π, D,
    ⟨hπ, hf.2⟩, hlocπ, hD, hΓd, hΓz, hquot,
    F, S, nF, sF, fF, gS, tS, t2S, scS, conS, spS, cS, mS, lgS,
    p, i, markG, hpG, hiG, hsemi, hsplit, hsub, hemb, hclosedS,
    hzΔ, hclΔ, hdΔ, comap_map_eq_mul_ker π R, hpre, hnear, hclRG, hcRG, hnRG, hsRG,
    hrad, hclosedR, hnormalR, conR, spR, solvR, cR, mR, lgR, hembR,
    α, d, prod, hα, hαsmooth, hd, hprod, hwz,
    QuotientGroup.quotientKerEquivOfSurjective w (hπ.2.1.comp prod.surjective), fun _ => rfl⟩

end GeoEleven.D02.LeviCoverFactors
