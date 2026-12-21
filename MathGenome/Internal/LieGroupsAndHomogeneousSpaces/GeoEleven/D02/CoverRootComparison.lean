import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TransportLieRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverRootComparison

open scoped TensorProduct Manifold ContDiff

namespace GeoEleven.D02.CoverRootComparison

open Specs.GeoEleven.D02.CoverRootComparison
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map mapEquiv)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

local notation "κ" => ((2 * Real.pi : ℝ) : ℂ) * Complex.I

private theorem complexSubalgebra_map {D E : Type*} [LieRing D] [LieAlgebra ℝ D]
    [LieRing E] [LieAlgebra ℝ E] (e : D ≃ₗ⁅ℝ⁆ E)
    (C : LieSubalgebra ℝ D) (H : LieSubalgebra ℝ E)
    (h : C.map (e : D →ₗ⁅ℝ⁆ E) = H) :
    (complexSubalgebra C).map (mapEquiv e : space D →ₗ⁅ℂ⁆ space E) =
      complexSubalgebra H := by
  let g := e.ofSubalgebras C H h
  have compat (x : space C) :
      mapEquiv e (map C.incl x) = map H.incl (mapEquiv g x) := by
    induction x using TensorProduct.inductionOn with
    | tmul z x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨mapEquiv g y, (compat y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (mapEquiv g).surjective y
    exact ⟨map C.incl z, ⟨z, rfl⟩, compat z⟩

private theorem real_to_complex_commutes {L M D E : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [LieRing D] [LieAlgebra ℝ D] [LieRing E] [LieAlgebra ℝ E]
    (f : L →ₗ⁅ℝ⁆ M) (j : D →ₗ⁅ℝ⁆ L) (m : E →ₗ⁅ℝ⁆ M) (e : D ≃ₗ⁅ℝ⁆ E)
    (hf : ∀ x, f (j x) = m (e x)) (x : space D) :
    map f (map j x) = map m (mapEquiv e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x =>
    change z ⊗ₜ[ℝ] f (j x) = z ⊗ₜ[ℝ] m (e x)
    rw [hf]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem compare : compareType := by
  intro U V L M D E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Λ Γ A B p q k l j m C H i o
    a b f d e h hsD hsE hC hH hl hi hd hf hio
  let ec := mapEquiv e
  have hc := complexSubalgebra_map e C H h
  let g := ec.ofSubalgebras (complexSubalgebra C) (complexSubalgebra H) hc
  have tr := GeoEleven.TransportLieRoots.transportsRoots hsD hsE ec _ _ hc hC hH
  obtain ⟨r, hr⟩ := tr.roots
  let F := a.roots.trans (r.trans b.roots.symm)
  have hF (α : A.roots) : b.roots (F α) = r (a.roots α) := b.roots.apply_symm_apply _
  have hweight (α : A.roots) := congrArg Subtype.val (hF α) |>.trans (hr (a.roots α))
  have hcoroot (α : A.roots) :
      d ((A.pairing α).val : U) = ((B.pairing (F α)).val : V) := by
    apply hl
    apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
    change ofReal M (l (d ((A.pairing α).val : U))) = _
    rw [hd]
    change map f (ofReal L (k ((A.pairing α).val : U))) =
      ofReal M (l ((B.pairing (F α)).val : V))
    rw [a.coroot, b.coroot, map_smul, real_to_complex_commutes f j m e hf]
    have hh := tr.coroot (a.roots α).val
    rw [hweight α]
    exact congrArg (fun x : complexSubalgebra H => κ • map m (x : space E)) hh
  refine ⟨hc, F, hweight, ?_, ?_, ?_⟩
  · intro α x z hz
    rw [map_add, b.vanishes_center _ _ hz, add_zero]
    obtain ⟨y, rfl⟩ := hi x
    rw [hio]
    let ey := e.ofSubalgebras C H h y
    have hpt : g (cartanPoint C 1 y) = cartanPoint H 1 ey := Subtype.ext rfl
    have heval : (b.roots (F α)).val (cartanPoint H 1 ey) =
        (a.roots α).val (cartanPoint C 1 y) := by
      rw [← hpt, hweight α]
      change (a.roots α).val (g.symm (g (cartanPoint C 1 y))) = _
      rw [g.symm_apply_apply]
    rw [b.root_apply, a.root_apply] at heval
    have hκ : κ ≠ 0 := mul_ne_zero (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity))
      Complex.I_ne_zero
    exact Complex.ofReal_injective (mul_left_cancel₀ hκ heval)
  · exact hcoroot
  · rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨α, ha⟩ := A.pairing.surjective ⟨v, hv⟩
      exact ⟨(B.pairing (F α)).val, (B.pairing (F α)).property, by
        change ((B.pairing (F α)).val : V) = d (v : U)
        rw [← hcoroot α, ha]⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨β, hb⟩ := B.pairing.surjective ⟨v, hv⟩
      obtain ⟨α, rfl⟩ := F.surjective β
      exact ⟨_, ⟨(A.pairing α).val, (A.pairing α).property, rfl⟩, by
        change d ((A.pairing α).val : U) = (v : V)
        rw [hcoroot α, hb]⟩

open Specs.GeoEleven
open CharacterDefs PeriodNormalization
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem compactNormalized : compactNormalizedType := by
  classical
  intro W G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, W) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := W) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := W) (G := G)
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ W›
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  obtain ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, _, c, a, p, datum, r, hΛ, hp,
    _, ha, _, hroots, hnorm, _, hcenter, _⟩ := GeoEleven.C05.CompactRootDatum.compactRootDatum (V := W) T hT
  refine ⟨A, hA, atlas, grpT, emb, e, he, hΛ, datum, p, ?_⟩
  let U : Submodule ℝ W := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grpT
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  let Λ := periodLatticeValue U T
  let R := {χ : SmoothCharacterValue U T |
    χ ≠ 0 ∧ characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ) χ ≠ ⊥}
  let g : R ≃ datum.roots := (Equiv.Set.image a R a.injective).trans (Set.equivOfEq hroots.symm)
  have hp1 (u : Λ) : p (IntegralRootDatum.toReal u) = (u : U) := by
    simpa only [IntegralRootDatum.toReal, TensorProduct.mk_apply, one_smul] using hp 1 u
  have hform (χ : SmoothCharacterValue U T) : rootForm p (a χ) = realCharacterValue χ := by
    ext x
    obtain ⟨y, rfl⟩ := p.surjective x
    have hy (y : IntegralRootDatum.Realification Λ) :
        IntegralRootDatum.realRoot (a χ) y = realCharacterValue χ (p y) := by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul t u =>
        have ht : t • IntegralRootDatum.toReal u = t ⊗ₜ[ℤ] u := by
          change t • ((1 : ℝ) ⊗ₜ[ℤ] u) = _
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [← ht, map_smul, map_smul, hp1, map_smul, IntegralRootDatum.realRoot_toReal, ha χ u]
    change IntegralRootDatum.realRoot (a χ) (p.symm (p y)) = _
    rw [p.symm_apply_apply]
    exact hy y
  refine ⟨{
    roots := g.symm.trans r
    realification := ?_
    root_apply := ?_
    coroot := ?_
    vanishes_center := ?_ }⟩
  · exact hp1
  · intro α x
    obtain ⟨χ, rfl⟩ := g.surjective α
    change (r (g.symm (g χ))).val _ = κ * (rootForm p (a χ.val) _ : ℂ)
    rw [g.symm_apply_apply, hform]
    push_cast
    exact (hnorm χ).1 x
  · intro α
    obtain ⟨χ, rfl⟩ := g.surjective α
    change _ = κ • map D.incl (coroot_value _ (r (g.symm (g χ))).val : space D)
    rw [g.symm_apply_apply]
    push_cast
    exact (hnorm χ).2
  · intro α x hx
    have hx' : (e x : L) ∈ LieAlgebra.center ℝ L := hx
    have hk : (e x : L) ∈ (LieAlgebra.center ℝ L).toSubmodule := hx'
    rw [← hcenter] at hk
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hk
    have hpy : p y = x := e.injective (Subtype.ext hyx)
    change IntegralRootDatum.realRoot α.val (p.symm x) = 0
    rw [← hpy, p.symm_apply_apply]
    exact LinearMap.mem_ker.mp
      ((iInf_le (fun β : datum.roots => (IntegralRootDatum.realRoot β.val).ker) α) hy)


set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem compareCover : compareCoverType := by
  classical
  intro W G V K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro q mark T TK hT hTK hq hdir
  let L := GroupLieAlgebra 𝓘(ℝ, W) G
  let N := GroupLieAlgebra 𝓘(ℝ, V) K
  letI : LieRing L := TangentLie.tangentLieRingValue (E := W) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := W) (G := G)
  letI : LieRing N := TangentLie.tangentLieRingValue (E := V) (G := K)
  letI : LieAlgebra ℝ N := TangentLie.tangentLieAlgebraValue (E := V) (G := K)
  let S := LieAlgebra.derivedSeries ℝ L 1
  let D := LieAlgebra.derivedSeries ℝ N 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ W›
  letI : FiniteDimensional ℝ N := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space S) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  obtain ⟨AG, hAG, atlasG, grpG, embG, eG, heG, hΛG, B, pG, ⟨b⟩⟩ :=
    compactNormalized (W := W) T hT
  obtain ⟨AK, hAK, atlasK, grpK, embK, eK, heK, hΛK, A, pK, ⟨a⟩⟩ :=
    compactNormalized (W := V) TK hTK
  let g : TorusChart (W := W) T := ⟨AG, hAG, atlasG, grpG, embG, eG, heG⟩
  let k : TorusChart (W := V) TK := ⟨AK, hAK, atlasK, grpK, embK, eK, heK⟩
  obtain ⟨_, _, _, _, _, _, hsS, hsSC⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := W) (G := G)
  obtain ⟨_, _, _, _, hcompl, _, _, hsDC⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := V) (G := K)
  have hcenS := GeoEleven.D02.SemisimpleAlgebra.semisimple_center_eq_bot ℝ S hsS
  have hcenN : LieAlgebra.center ℝ N = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hm : mark x ∈ LieAlgebra.center ℝ S := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      obtain ⟨z, rfl⟩ := mark.surjective y
      change ⁅mark z, mark x⁆ = 0
      calc
        ⁅mark z, mark x⁆ = mark ⁅z, x⁆ := (mark.map_lie z x).symm
        _ = mark 0 := congrArg mark ((LieModule.mem_maxTrivSubmodule ℝ N N x).mp hx z)
        _ = 0 := mark.map_zero
    have hm0 : mark x = 0 := by
      rwa [hcenS, LieSubmodule.mem_bot] at hm
    have hx0 : x = 0 := mark.injective (hm0.trans mark.map_zero.symm)
    rw [LieSubmodule.mem_bot, hx0]
  have hDtop : D = ⊤ := by
    have hj : LieAlgebra.center ℝ N ⊔ D = ⊤ := hcompl.sup_eq_top
    rwa [hcenN, bot_sup_eq] at hj
  have hD (x : N) : x ∈ D := by rw [hDtop]; exact LieSubmodule.mem_top x
  let e := LieEquiv.ofBijective (mark.toLieHom.comp D.incl)
    ⟨mark.injective.comp Subtype.val_injective, fun z => by
      obtain ⟨x, rfl⟩ := mark.surjective z
      exact ⟨⟨x, hD x⟩, rfl⟩⟩
  let C := AK.comap D.incl
  let H := AG.comap S.incl
  have ht (x : N) : x ∈ AK ↔ (mark x : L) ∈ AG := by
    change x ∈ (AK : Set N) ↔ (mark x : L) ∈ (AG : Set L)
    rw [hAK, hAG]
    exact hdir x
  have hCH : C.map (e : D →ₗ⁅ℝ⁆ S) = H := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, he⟩
      change e z = e x at he
      have heq := e.injective he
      subst z
      exact (ht x).mp hz
    · intro hx
      exact ⟨x, (ht x).mpr hx, rfl⟩
  obtain ⟨AG', hAG', _, _, _, _, hHG, _⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := W) T hT
  obtain ⟨AK', hAK', _, _, _, _, hHK, _⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := V) TK hTK
  have heqG : AG' = AG := SetLike.coe_injective (hAG'.trans hAG.symm)
  have heqK : AK' = AK := SetLike.coe_injective (hAK'.trans hAK.symm)
  subst AG'
  subst AK'
  let f : N →ₗ⁅ℝ⁆ L := S.incl.comp mark.toLieHom
  let t : AK →ₗ[ℝ] AG := (f.toLinearMap.comp AK.incl.toLinearMap).codRestrict
    AG.toSubmodule (fun x => (ht x).mp x.property)
  let d := eG.symm.toLinearMap.comp (t.comp eK.toLinearMap)
  have hdk (x : AK.toSubmodule) : (eG (d x) : L) = f (eK x : N) :=
    congrArg Subtype.val (eG.apply_symm_apply (t (eK x)))
  have hsurj : Function.Surjective (eK.symm.toLinearMap.comp
      ((D.incl.toLinearMap.comp C.incl.toLinearMap).codRestrict AK.toSubmodule
        (fun y => y.property) : C →ₗ[ℝ] AK)) := by
    intro x
    refine ⟨⟨⟨eK x, hD (eK x)⟩, (eK x).property⟩, ?_⟩
    exact eK.symm_apply_apply x
  obtain ⟨_, F, _, hroot, hco, hspan⟩ := compare a b f d e hCH hsDC hsSC hHK hHG
    (Subtype.val_injective.comp eG.injective) hsurj hdk (fun _ => rfl) (by
      intro x
      change eG.symm (t (eK (eK.symm ⟨(x.val : N), x.property⟩))) = _
      rw [eK.apply_symm_apply]
      rfl)
  exact ⟨g, k, B, A, pG, pK, d, F, ⟨b⟩, ⟨a⟩, hΛG, hΛK,
    fun x => (hdk x).trans (hq (eK x)).symm, hroot, hco, hspan⟩


open Specs.GeoEleven.LieGroups (groupHomDifferentialValue)

set_option linter.overlappingInstances false in
set_option linter.style.haveILetI false in
/-- The derivative on the second group factor is the second summand of a split covering derivative. -/
theorem compactFactorDifferential
    {Z V W A K G : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group A] [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace Z A] [IsManifold 𝓘(ℝ, Z) ∞ A] [LieGroup 𝓘(ℝ, Z) ∞ A]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace V K] [IsManifold 𝓘(ℝ, V) ∞ K] [LieGroup 𝓘(ℝ, V) ∞ K]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace W G] [IsManifold 𝓘(ℝ, W) ∞ G] [LieGroup 𝓘(ℝ, W) ∞ G]
    (p : A × K →* G)
    (u : GroupLieAlgebra 𝓘(ℝ, Z) A →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, W) G)
    (v : GroupLieAlgebra 𝓘(ℝ, V) K →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, W) G) :
    letI : ChartedSpace (Z × V) (A × K) := prodChartedSpace Z A V K
    ContMDiff 𝓘(ℝ, Z × V) 𝓘(ℝ, W) ∞ (p : A × K → G) →
    (∀ x, groupHomDifferentialValue (E := Z × V) p x =
      u (groupHomDifferentialValue (E := Z × V) (F := Z) (MonoidHom.fst A K) x) +
      v (groupHomDifferentialValue (E := Z × V) (F := V) (MonoidHom.snd A K) x)) →
    ∀ x, groupHomDifferentialValue (p.comp (MonoidHom.inr A K)) x = v x := by
  intro hp
  letI : ChartedSpace (Z × V) (A × K) := prodChartedSpace Z A V K
  letI : IsManifold 𝓘(ℝ, Z × V) ∞ (A × K) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, V)) A K
  letI : LieGroup 𝓘(ℝ, Z × V) ∞ (A × K) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, V))
  intro hsum x
  have hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Z × V) ∞ (MonoidHom.inr A K : K → A × K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hfst : ContMDiff 𝓘(ℝ, Z × V) 𝓘(ℝ, Z) ∞ (MonoidHom.fst A K : A × K → A) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, Z × V) 𝓘(ℝ, V) ∞ (MonoidHom.snd A K : A × K → K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  let y := groupHomDifferentialValue (E := V) (F := Z × V) (MonoidHom.inr A K) x
  have h₁ : groupHomDifferentialValue (E := Z × V) (F := Z) (MonoidHom.fst A K) y = 0 := by
    change ((groupHomDifferentialValue (E := Z × V) (F := Z) (MonoidHom.fst A K)).comp
      (groupHomDifferentialValue (E := V) (F := Z × V) (MonoidHom.inr A K))) x = 0
    erw [← groupHomDifferential_comp _ _ hr hfst, MonoidHom.fst_comp_inr]
    change groupHomDifferential (E := V) (F := Z) (1 : K →* A) x = 0
    have hzero : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Z) (1 : K →* A) (1 : K) = 0 := by
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Z) (fun _ : K => (1 : A)) (1 : K) = 0
      rw [mfderiv_const]
    rw [groupHomDifferential_apply, hzero, zero_apply, map_zero]
  have h₂ : groupHomDifferentialValue (E := Z × V) (F := V) (MonoidHom.snd A K) y = x := by
    change ((groupHomDifferentialValue (E := Z × V) (F := V) (MonoidHom.snd A K)).comp
      (groupHomDifferentialValue (E := V) (F := Z × V) (MonoidHom.inr A K))) x = x
    erw [← groupHomDifferential_comp _ _ hr hsnd, MonoidHom.snd_comp_inr, groupHomDifferential_id]
    rfl
  erw [groupHomDifferential_comp (E := V) (F := Z × V) (P := W) _ _ hr hp]
  change groupHomDifferentialValue (E := Z × V) p y = v x
  rw [hsum, h₁, h₂, map_zero, zero_add]

end GeoEleven.D02.CoverRootComparison
