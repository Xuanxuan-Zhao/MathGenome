import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCentralKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumFullLattice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianExponential
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RootDecomposition

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumCompactFactor
open scoped ContDiff Manifold TensorProduct GeoEleven.VectorGroup
open Set Function Topology

noncomputable section

namespace GeoEleven.D02.DatumCentralKernel

open Specs.GeoEleven
open Specs.GeoEleven.D02.DatumCentralKernel (split)
open IntegralRootDatum IntegralDatumSpecs
open DatumCompactFormSpecs (periodScalar)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition
open private scalarExtension_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

universe u

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- Extending the real eigenvalue functional gives a weight on the complex Cartan. -/
private theorem complexWeight {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L) (d : A →ₗ[ℝ] ℂ) (v : space L)
    (hv : ∀ a : A, ⁅ofReal L (a : L), v⁆ = d a • v) :
    ∃ β : Module.Dual ℂ (complexSubalgebra A),
      (∀ a, β (cartanPoint A 1 a) = d a) ∧
      v ∈ rootSpace_value (complexSubalgebra A) β := by
  let k := map A.incl
  have hk : Function.Injective k := scalarExtension_injective _ Subtype.val_injective
  let e : space A ≃ₗ[ℂ] complexSubalgebra A :=
    LinearEquiv.ofInjective k.toLinearMap hk
  let δ := d.liftBaseChange ℂ
  let β := δ.comp e.symm.toLinearMap
  have hpoint (a : A) : e ((1 : ℂ) ⊗ₜ[ℝ] a) = cartanPoint A 1 a := rfl
  refine ⟨β, fun a => ?_, ?_⟩
  · rw [← hpoint]
    change δ (e.symm (e ((1 : ℂ) ⊗ₜ[ℝ] a))) = d a
    rw [e.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
  · apply (LieAlgebrasAndRepresentations.mem_rootSpace _ _ _).2
    intro a
    obtain ⟨w, rfl⟩ := e.surjective a
    change ⁅k w, v⁆ = δ (e.symm (e w)) • v
    rw [e.symm_apply_apply]
    induction w using TensorProduct.inductionOn with
    | tmul z a =>
      rw [LinearMap.liftBaseChange_tmul]
      change ⁅z ⊗ₜ[ℝ] (a : L), v⁆ = (z • d a) • v
      have hz : z ⊗ₜ[ℝ] (a : L) = z • ofReal L (a : L) := by
        change _ = z • ((1 : ℂ) ⊗ₜ[ℝ] (a : L))
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, smul_lie (R := ℂ) (L := space L) (M := space L), hv, smul_assoc]
    | add a b ha hb => rw [map_add, add_lie, ha, hb, map_add, add_smul]

/-- An open local homeomorphism carries a saturated closed discrete set to
a closed discrete subset of its target when the map is surjective. -/
private theorem closedDiscrete_of_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hLocal : IsLocalHomeomorph f) (hsurj : Surjective f) (s : Set Y)
    (hc : IsClosed (f ⁻¹' s)) (hd : IsDiscrete (f ⁻¹' s)) :
    IsClosed s ∧ IsDiscrete s := by
  refine ⟨(hLocal.isOpenMap.isQuotientMap hLocal.continuous hsurj).isClosed_preimage.mp hc, ?_⟩
  apply IsDiscrete.of_nhdsWithin
  intro y hy
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨U, hx, hU⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hLocal x
  let g := U.domRestrict f
  have hg : IsDiscrete (g ⁻¹' s) :=
    hd.preimage continuous_subtype_val.continuousOn Subtype.val_injective
  have hlocalD := hg.image hU.isEmbedding.isInducing
  rw [image_preimage_eq_inter_range] at hlocalD
  have ht : f x ∈ range g := ⟨⟨x, mem_of_mem_nhds hx⟩, rfl⟩
  rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.isOpen_range.mem_nhds ht))]
  exact (hlocalD.nhdsWithin _ ⟨hy, ht⟩).le

/-- The product of the identity on a vector group and the exponential
on an abelian Lie group has local smooth inverses. -/
private theorem vector_prod_exp_local {Z F T : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace F T] [LieGroup 𝓘(ℝ, F) ∞ T] :
    IsLocalDiffeomorph (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) ∞
      (fun p : Multiplicative Z × F => (p.1, Exponential.exp (G := T) p.2)) := by
  intro p
  let : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  obtain ⟨d, hd, _, hdexp, _⟩ := GeoEleven.ExpLocal.exists_localLog (E := F) (G := T)
  let a : F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F :=
    { (Homeomorph.addLeft (-p.2)) with
      contMDiff_toFun := contMDiff_const.add contMDiff_id
      contMDiff_invFun := contMDiff_const.add contMDiff_id }
  let b : T ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ T :=
    { (Homeomorph.mulLeft (Exponential.exp (G := T) p.2)) with
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  let q := (a.toPartialDiffeomorph.trans d).trans b.toPartialDiffeomorph
  let idZ := PartialEquiv.refl (Multiplicative Z)
  let P : PartialDiffeomorph (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) (𝓘(ℝ, Z).prod 𝓘(ℝ, F))
      (Multiplicative Z × F) (Multiplicative Z × T) ∞ :=
    { toPartialEquiv := idZ.prod q.toPartialEquiv
      open_source := isOpen_univ.prod q.open_source
      open_target := isOpen_univ.prod q.open_target
      contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk <|
        q.contMDiffOn.comp contMDiff_snd.contMDiffOn fun _ hp => hp.2
      contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk <|
        q.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn fun _ hp => hp.2 }
  refine ⟨P, ⟨mem_univ _, ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩⟩, ?_⟩
  · change -p.2 + p.2 ∈ d.source
    rwa [neg_add_cancel]
  · intro w hw
    have hwd : -p.2 + w.2 ∈ d.source := hw.2.1.2
    change (w.1, Exponential.exp (G := T) w.2) =
      (w.1, Exponential.exp (G := T) p.2 * d (-p.2 + w.2))
    congr 1
    rw [← hdexp hwd, ← GeoEleven.AbelianExponential.exp_add (E := F)]
    congr 1
    rw [← add_assoc, add_neg_cancel, zero_add]

section Centrality

open Classical

variable {E K F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group K] [TopologicalSpace K] [T2Space K]
  [SecondCountableTopology K] [ConnectedSpace K] [ChartedSpace E K]
  [LieGroup 𝓘(ℝ, E) ∞ K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [CompactSpace T] [ConnectedSpace T] [ChartedSpace F T]
  [LieGroup 𝓘(ℝ, F) ∞ T]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) K
local instance : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue

/-- All the eigenspaces for the torus action are fixed if every nonzero
root evaluates to an integral number of turns. -/
private theorem central_of_integral_weights
    (A : LieSubalgebra ℝ L) (e : GroupLieAlgebra 𝓘(ℝ, F) T ≃ₗ[ℝ] A)
    (i : T → K)
    (core : InnerProductSpace.Core ℂ (space L)) :
    letI := core.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore core.toCore
    ∀ (ρ : AN06.Groups.UnitaryRepresentation T (space L)),
      (∀ (t : T) (z : ℂ) (x : L),
        ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (i t) x) →
      (∀ v, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, space L) ∞ (fun t => ρ t v)) →
      (∀ v X, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, space L)
        (fun t => ρ t v) (1 : T) X = ⁅ofReal L (e X : L), v⁆) →
      DirectSum.IsInternal (characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)) →
      ∀ X : GroupLieAlgebra 𝓘(ℝ, F) T,
        (∀ β : rootSet_value (complexSubalgebra A), ∃ n : ℤ,
          β.val (cartanPoint A 1 (e X)) = periodScalar * (n : ℂ)) →
        i (Exponential.exp (G := T) X) ∈ Subgroup.center K := by
  classical
  intro ρ hρ hs hd hsum X hInt
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  letI : FiniteDimensional ℂ (space L) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  let W := characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)
  let t := Exponential.exp (G := T) X
  have hfix (χ : SmoothCharacterValue F T) (v : space L) (hv : v ∈ W χ) :
      ρ t v = v := by
    by_cases h : v = 0
    · simp [h]
    let d := (characterDifferentialValue χ).toLinearMap.comp e.symm.toLinearMap
    have hEigen (a : A) : ⁅ofReal L (a : L), v⁆ = d a • v := by
      have heig := (GeoEleven.TorusWeightDecomposition.mem_weightSpace_iff_derived
        (E := F) ρ hs χ v).mp hv (e.symm a)
      rw [hd, e.apply_symm_apply] at heig
      exact heig
    obtain ⟨β, hβ, hvβ⟩ := complexWeight A d v hEigen
    have hdX : ∃ n : ℤ, characterDifferentialValue χ X = periodScalar * (n : ℂ) := by
      have hcomp : β (cartanPoint A 1 (e X)) = characterDifferentialValue χ X := by
        rw [hβ]
        change characterDifferentialValue χ (e.symm (e X)) = _
        rw [e.symm_apply_apply]
      by_cases hb : β = 0
      · refine ⟨0, ?_⟩
        simp [← hcomp, hb]
      · have hroot : β ∈ rootSet_value (complexSubalgebra A) :=
          ⟨hb, fun hbot => h ((Submodule.mem_bot ℂ).mp (hbot ▸ hvβ))⟩
        exact hcomp ▸ hInt ⟨β, hroot⟩
    obtain ⟨l, ⟨_, hl, hdl⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm (E := F) (T := T) χ
    obtain ⟨n, hn⟩ := hdX
    have hAngle : l X = (n : ℝ) * (2 * Real.pi) := by
      have hc : (l X : ℂ) * Complex.I = ((n : ℝ) * (2 * Real.pi) : ℝ) * (Complex.I : ℂ) := by
        rw [← hdl X, hn, periodScalar]
        push_cast
        ring
      exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero hc)
    have hχ : characterHomValue χ t = 1 := (hl X).trans
      (hAngle ▸ Circle.exp_int_mul_two_pi n)
    have hh : ρ t v = (characterHomValue χ t : ℂ) • v := hv t
    simpa [hχ] using hh
  let P := ((ρ t).toLinearEquiv.toLinearMap - LinearMap.id).ker
  have hP : (⊤ : Submodule ℂ (space L)) ≤ P := by
    rw [← hsum.submodule_iSup_eq_top]
    exact iSup_le fun χ v hv => by simpa [P, LinearMap.mem_ker, sub_eq_zero] using hfix χ v hv
  rw [← GeoEleven.AdKernel.adjoint_ker (E := E) (G := K), MonoidHom.mem_ker]
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro x
  let y : L := x
  let w : space L := (1 : ℂ) ⊗ₜ[ℝ] y
  have hw : w ∈ P := hP Submodule.mem_top
  change ρ t w - w = 0 at hw
  have heq := sub_eq_zero.mp hw
  change ρ t ((1 : ℂ) ⊗ₜ[ℝ] y) = (1 : ℂ) ⊗ₜ[ℝ] y at heq
  rw [hρ] at heq
  have hreal : (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (i t) y : L) = y := by
    simpa using congrArg (LieAlgebrasAndRepresentations.RealForms.tensorRe L) heq
  exact hreal

end Centrality

set_option maxHeartbeats 1600000 in
theorem realization_conditional
    (factor : Specs.GeoEleven.D02.DatumCompactFactor.realizationType.{u}) :
    Specs.GeoEleven.D02.DatumCentralKernel.realizationType.{u} := by
  classical
  intro Λ _ _ D
  obtain ⟨E, K, nE, sE, finE, gK, tK, hK2, hKcount, hKconn, hKsc, cK, mK, lK,
    hKcomp, hrad, T, A, j, hT, hA, hImage, hper, r, hroot, hcoroot⟩ := factor D
  let L := GroupLieAlgebra 𝓘(ℝ, E) K
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
  have hTclosed : IsClosed (T : Set K) := hT.1.1.isClosed
  obtain ⟨A', hA', _, _, _, _, _, _, atlas, hLie, hEmb, e, he, _, _, _, core, _,
      ρ, hρ, hsm, hderiv, _, _, _, hsum⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := E) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  let F : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F T := atlas
  letI : LieGroup 𝓘(ℝ, F) ∞ T := hLie
  let hman : IsManifold 𝓘(ℝ, F) ∞ T := inferInstance
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : T2Space T := hEmb.2.t2Space
  letI : SecondCountableTopology T := hEmb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  let eT : GroupLieAlgebra 𝓘(ℝ, F) T ≃ₗ[ℝ] A := e
  let V := Realification Λ
  letI := D.finite
  letI := D.free
  letI := Specs.GeoEleven.VectorGroup.basisNormValue V
  letI := Specs.GeoEleven.VectorGroup.basisNormedSpaceValue V
  let Z := rootKernel D.roots
  have htop : (inferInstance : TopologicalSpace V) =
      DatumFullLatticeSpecs.realificationTopology Λ := by
    letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ V
  refine ⟨E, K, nE, sE, finE, gK, tK, hK2, hKcount, hKconn, hKsc, cK, mK, lK,
    hKcomp, hrad, T, A, j, hT, hA, hImage, hper, ⟨r, hroot, hcoroot⟩,
    atlas, hman, hLie, hEmb, eT, he, htop, ?_⟩
  let a : V ≃ₗ[ℝ] Z × F := (split D).trans
    ((LinearEquiv.refl ℝ Z).prodCongr (j.trans eT.symm))
  obtain ⟨expT, hexpT, _, hsurjT, _⟩ :=
    GeoEleven.AbelianExponential.exists_expHom (E := F) (G := T)
  let f : Multiplicative V →* Multiplicative Z × T :=
    ((MonoidHom.id _).prodMap expT).comp (AddEquiv.toMultiplicative a.toAddEquiv).toMonoidHom
  have hf (x : V) : f (Multiplicative.ofAdd x) =
      (Multiplicative.ofAdd (split D x).1, Exponential.exp (eT.symm (j (split D x).2))) :=
    Prod.ext rfl (hexpT (eT.symm (j (split D x).2)))
  have hsurj : Surjective f := (surjective_id.prodMap hsurjT).comp a.surjective
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, V) (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) ∞ f := by
    letI : FiniteDimensional ℝ (Z × F) := FiniteDimensional.of_injective a.symm.toLinearMap a.symm.injective
    let dif : Diffeomorph 𝓘(ℝ, V) (𝓘(ℝ, Z).prod 𝓘(ℝ, F))
        (Multiplicative V) (Multiplicative Z × F) ∞ :=
      { toEquiv := a.toEquiv
        contMDiff_toFun := ((LinearMap.fst ℝ Z F).comp a.toLinearMap).toContinuousLinearMap.contDiff.contMDiff.prodMk
          ((LinearMap.snd ℝ Z F).comp a.toLinearMap).toContinuousLinearMap.contDiff.contMDiff
        contMDiff_invFun := a.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd) }
    intro x
    have hc := IsLocalDiffeomorphAt.comp _ _ (dif.isLocalDiffeomorph x)
      (vector_prod_exp_local (T := T) (dif x))
    have heq : ⇑f = (fun p : Multiplicative Z × F =>
        (p.1, Exponential.exp (G := T) p.2)) ∘ dif :=
      funext fun x => Prod.ext rfl (hexpT (a x.toAdd).2)
    rw [heq]
    exact hc
  let lattice : Subgroup (Multiplicative V) := toReal.range.toAddSubgroup.toSubgroup
  let ΓT := lattice.map f
  let ι : Multiplicative Z × T →* Multiplicative Z × K :=
    (MonoidHom.id _).prodMap T.subtype
  have hExp (y : corootSpan D.coroots) :
      ((Exponential.exp (G := T) (eT.symm (j y)) : T) : K) =
        Exponential.exp (G := K) (j y : L) := by
    let X := eT.symm (j y)
    have h := GeoEleven.Exponential.map_exp (E := F) (F := E) T.subtype hEmb.1.1 X
    refine h.trans (congrArg (Exponential.exp (G := K)) ?_)
    exact (he X).symm.trans (congrArg Subtype.val (eT.apply_symm_apply (j y)))
  have hker : f.ker ≤ lattice := by
    intro x hx
    have heq := (hf x.toAdd).symm.trans (MonoidHom.mem_ker.mp hx)
    have hz : (split D x.toAdd).1 = 0 :=
      congrArg (fun p : Multiplicative Z × T => p.1.toAdd) heq
    have ht : Exponential.exp (G := K) (j (split D x.toAdd).2 : L) = 1 :=
      (hExp _).symm.trans (congrArg (fun p : Multiplicative Z × T => (p.2 : K)) heq)
    obtain ⟨l, _, hl⟩ := (hper _).mp ht
    refine ⟨l, hl.trans ?_⟩
    have hsum := (split D).symm_apply_apply x.toAdd
    change ((split D x.toAdd).1 : V) + ((split D x.toAdd).2 : V) = x.toAdd at hsum
    simpa [hz] using hsum
  have hpull : f ⁻¹' (ΓT : Set (Multiplicative Z × T)) = (lattice : Set _) :=
    congrArg SetLike.coe (Subgroup.comap_map_eq_self hker)
  have hLattice : IsClosed (lattice : Set (Multiplicative V)) ∧
      IsDiscrete (lattice : Set (Multiplicative V)) := by
    change IsClosed (Set.range (toReal (Λ := Λ))) ∧ IsDiscrete (Set.range (toReal (Λ := Λ)))
    exact Eq.mpr (congrArg (fun t : TopologicalSpace V =>
      @IsClosed V t (Set.range toReal) ∧ @IsDiscrete V t (Set.range toReal)) htop)
      (IntegralRootDatum.toReal_closedDiscrete (Λ := Λ)).2
  have hΓT := closedDiscrete_of_preimage hloc.isLocalHomeomorph hsurj (ΓT : Set _)
    (hpull.symm ▸ hLattice.1) (hpull.symm ▸ hLattice.2)
  have hi : IsClosedEmbedding ι := (Homeomorph.refl (Multiplicative Z)).isClosedEmbedding.prodMap
    (IsClosedEmbedding.subtypeVal hTclosed)
  refine ⟨f, hf, hsurj, hloc, hpull, ?_, hΓT.1, hΓT.2,
    hi.isClosedMap _ hΓT.1, hΓT.2.image hi.isEmbedding.isInducing⟩
  rintro _ ⟨_, ⟨x, ⟨l, rfl⟩, rfl⟩, rfl⟩
  change ι (f (Multiplicative.ofAdd (toReal l))) ∈ Subgroup.center _
  rw [hf (toReal l)]
  rw [Subgroup.mem_center_iff]
  intro p
  apply Prod.ext
  · exact mul_comm _ _
  · apply Subgroup.mem_center_iff.mp
      (show ((Exponential.exp (G := T) (eT.symm (j (split D (toReal l)).2)) : T) : K)
        ∈ Subgroup.center K from ?_) p.2
    apply central_of_integral_weights A eT Subtype.val core ρ hρ hsm hderiv hsum
    intro β
    let α := r.symm β
    refine ⟨α.val l, ?_⟩
    rw [eT.apply_symm_apply, ← r.apply_symm_apply β, hroot]
    congr 1
    have hz : realRoot α.val (split D (toReal l)).1 = 0 :=
      ((Submodule.mem_iInf _).mp (split D (toReal l)).1.property α)
    have hsplit := (split D).symm_apply_apply (toReal l)
    change ((split D (toReal l)).1 : V) + ((split D (toReal l)).2 : V) = toReal l at hsplit
    have hEval := congrArg (realRoot α.val) hsplit
    rw [map_add, hz, zero_add, IntegralRootDatum.realRoot_toReal] at hEval
    exact_mod_cast hEval

end GeoEleven.D02.DatumCentralKernel

universe v8_closure_371444a1d0ab410a_u0
theorem _root_.«GeoEleven».«D02».«DatumCentralKernel».«realization» : _root_.«Specs».«GeoEleven».«D02».«DatumCentralKernel».«realizationType».{v8_closure_371444a1d0ab410a_u0} :=
  @_root_.«GeoEleven».«D02».«DatumCentralKernel».«realization_conditional».{v8_closure_371444a1d0ab410a_u0} (@_root_.«GeoEleven».«D02».«DatumCompactFactor».«realization».{v8_closure_371444a1d0ab410a_u0})
