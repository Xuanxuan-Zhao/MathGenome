import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.ConjugationJacobian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ConjugationRootProduct
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Topology.Connected.TotallyDisconnected
import Batteries.Tactic.OpenPrivate

open MeasureTheory Module Classical
open scoped BigOperators ContDiff Manifold TensorProduct

namespace GeoEleven.ConjugationRootProduct

open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.ConjugationRootProduct

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

noncomputable section

/-- Removing the zero summand and taking one basis vector in every remaining
line yields a basis after passing to the quotient. -/
private theorem exists_quotientWeightBasis {ι V Q : Type*} [Zero ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    (W : ι → Submodule ℂ V) (p : V →ₗ[ℂ] Q) (hp : Function.Surjective p)
    (hk : LinearMap.ker p = W 0) (R : Set ι)
    (hR : ∀ i, i ∈ R ↔ i ≠ 0 ∧ W i ≠ ⊥)
    (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤)
    (hdim : ∀ i ∈ R, finrank ℂ (W i) = 1) :
    ∃ (b : Basis R ℂ Q) (v : R → V), (∀ i, v i ∈ W i.val) ∧ ∀ i, b i = p (v i) := by
  classical
  let S := ⨆ i ∈ R, W i
  have hle (i : R) : W i.val ≤ S := le_iSup₂ (f := fun i (_ : i ∈ R) => W i) i.val i.property
  have hdis : Disjoint (W 0) S := hind.disjoint_biSup (by simp [hR])
  have hsup : W 0 ⊔ S = ⊤ := by
    rw [← htop]
    refine le_antisymm (sup_le (le_iSup W 0) (iSup₂_le fun i _ => le_iSup W i)) ?_
    refine iSup_le fun i => ?_
    by_cases hi : i = 0
    · subst i
      exact le_sup_left
    by_cases hz : W i = ⊥
    · simp [hz]
    exact (hle ⟨i, (hR i).mpr ⟨hi, hz⟩⟩).trans le_sup_right
  have hbij : Function.Bijective (p.comp S.subtype) := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_comp, hk]
      apply eq_bot_iff.mpr
      intro x hx
      have hx' : (x : V) ∈ (⊥ : Submodule ℂ V) := hdis.le_bot ⟨hx, x.property⟩
      simpa only [Submodule.mem_bot] using (show x = 0 from Subtype.ext (by simpa using hx'))
    · intro y
      obtain ⟨x, rfl⟩ := hp y
      obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.mp (show x ∈ W 0 ⊔ S by simp [hsup])
      refine ⟨⟨v, hv⟩, ?_⟩
      change p v = p x
      rw [← hk] at hu
      rw [← h, map_add]
      simp [LinearMap.mem_ker.mp hu]
  let e : S ≃ₗ[ℂ] Q := LinearEquiv.ofBijective (p.comp S.subtype) hbij
  let W' (i : R) := (W i.val).comap S.subtype
  have hW' : DirectSum.IsInternal W' :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep R (hind.comp Subtype.val_injective)
  let eW (i : R) : W' i ≃ₗ[ℂ] W i.val := Submodule.comapSubtypeEquivOfLe (hle i)
  have hb (i : R) : Nonempty (Basis Unit ℂ (W' i)) :=
    (finrank_eq_one_iff Unit).mp ((eW i).finrank_eq.trans (hdim i.val i.property))
  let B (i : R) := (hb i).some
  let bS := (hW'.collectedBasis B).reindex (Equiv.sigmaUnique R (fun _ => Unit))
  refine ⟨bS.map e, fun i => (bS i).val, ?_, fun _ => rfl⟩
  intro i
  have hm := hW'.collectedBasis_mem B ⟨i, ()⟩
  change ((hW'.collectedBasis B ⟨i, ()⟩ : S) : V) ∈ W i.val at hm
  simpa only [bS, Basis.reindex_apply, Equiv.sigmaUnique_symm_apply] using hm

private theorem abs_det_eq_product {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] E) (b : Basis ι ℂ (space E)) (a : ι → ℂ)
    (hb : ∀ i, D.baseChange ℂ (b i) = a i • b i) :
    |D.det| = ∏ i, ‖a i‖ := by
  classical
  have hm : LinearMap.toMatrix b b (D.baseChange ℂ) = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, Finsupp.smul_apply, Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    split_ifs with h <;> simp_all [eq_comm]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖algebraMap ℝ ℂ D.det‖ = _
  rw [← LinearMap.det_baseChange, ← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal, norm_prod]

private theorem prod_opposite_pairs {ι : Type*} [AddGroup ι] (R P : Finset ι)
    (hP : P ⊆ R) (hopp : ∀ i ∈ R, -i ∈ R)
    (hselect : ∀ i ∈ R, i ∈ P ↔ -i ∉ P)
    (a : ι → ℝ) (ha : ∀ i, a (-i) = a i) :
    (∏ i ∈ R, a i) = ∏ i ∈ P, a i ^ 2 := by
  classical
  let neg : ι ↪ ι := ⟨Neg.neg, neg_injective⟩
  have hm (i : ι) : i ∈ P.map neg ↔ -i ∈ P := by
    constructor
    · rintro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
      change -j = i at hji
      simpa [← hji] using hj
    · intro hi
      exact Finset.mem_map.mpr ⟨-i, hi, neg_neg i⟩
  have hdis : Disjoint P (P.map neg) :=
    Finset.disjoint_left.mpr fun _ hi hn => (hselect _ (hP hi)).mp hi ((hm _).mp hn)
  have hu : P ∪ P.map neg = R := by
    ext i
    rw [Finset.mem_union, hm]
    exact ⟨fun hi => hi.elim (fun h => hP h) (fun h => by simpa using hopp _ (hP h)),
      fun hi => (_root_.em (i ∈ P)).imp_right fun h => by
        by_contra hn
        exact h ((hselect i hi).mpr hn)⟩
  rw [← hu, Finset.prod_union hdis, Finset.prod_map, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp [neg, ha, pow_two]

private theorem quotient_det_product {E F T : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group T] [TopologicalSpace T] [ChartedSpace F T]
    (A : Submodule ℝ E) (D : T → E →ₗ[ℝ] E)
    (ρ : T →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A)))
    (hρ : ∀ t x, ρ t (A.mkQ x) = A.mkQ (D t x))
    (σ : T →* (space E →ₗ[ℂ] space E)) (hσ : ∀ t, σ t = (D t).baseChange ℂ)
    (R : Finset (SmoothCharacterValue F T))
    (hR : ∀ χ, χ ∈ R ↔ χ ≠ 0 ∧ characterWeightSpaceValue σ χ ≠ ⊥)
    (hint : DirectSum.IsInternal (characterWeightSpaceValue (E := F) σ))
    (hzero : characterWeightSpaceValue σ (0 : SmoothCharacterValue F T) = A.baseChange ℂ)
    (hdim : ∀ χ ∈ R, finrank ℂ (characterWeightSpaceValue σ χ) = 1) (t : T) :
    |((LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap).det| =
      ∏ χ ∈ R, ‖1 - (characterHomValue χ t : ℂ)‖ := by
  classical
  let p := A.mkQ.baseChange ℂ
  have hp := LinearMap.baseChange_surjective ℂ A.mkQ_surjective
  have hk : LinearMap.ker p = characterWeightSpaceValue σ (0 : SmoothCharacterValue F T) := by
    rw [hzero]
    change LinearMap.ker (A.mkQ.baseChange ℂ) = LinearMap.range (A.subtype.baseChange ℂ)
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor]
    change v ∈ LinearMap.ker (A.mkQ.lTensor ℂ) ↔ v ∈ LinearMap.range (A.subtype.lTensor ℂ)
    rw [lTensor_mkQ]
  obtain ⟨b, v, hv, hb⟩ :=
    exists_quotientWeightBasis (characterWeightSpaceValue σ) p hp hk (R : Set _)
      hR hint.submodule_iSupIndep hint.submodule_iSup_eq_top hdim
  have hcomp : ((ρ t).toLinearMap.baseChange ℂ).comp p = p.comp (σ t) := by
    rw [hσ, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext (hρ t))
  let D' := (LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap
  have heig (i : (R : Set (SmoothCharacterValue F T))) :
      D'.baseChange ℂ (b i) = (1 - (characterHomValue i.val t : ℂ)) • b i := by
    have h := LinearMap.congr_fun hcomp (v i)
    change (ρ t).toLinearMap.baseChange ℂ (p (v i)) = p (σ t (v i)) at h
    have hw : σ t (v i) = (characterHomValue i.val t : ℂ) • v i := hv i t
    rw [hw, map_smul, ← hb] at h
    dsimp only [D']
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.sub_apply,
      LinearMap.id_apply, h, sub_smul, one_smul]
  rw [← Finset.prod_coe_sort]
  exact abs_det_eq_product D' b (fun i => 1 - (characterHomValue i.val t : ℂ)) heig

private theorem mem_zero_weight {F T V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group T] [TopologicalSpace T] [ChartedSpace F T] [AddCommGroup V] [Module ℂ V]
    (σ : T →* (V →ₗ[ℂ] V)) (v : V) :
    v ∈ characterWeightSpaceValue σ (0 : SmoothCharacterValue F T) ↔ ∀ t, σ t v = v := by
  change (∀ t : T, σ t v = (characterHomValue (0 : SmoothCharacterValue F T) t : ℂ) • v) ↔ _
  simp only [show ∀ t : T, (characterHomValue (0 : SmoothCharacterValue F T) t : ℂ) = 1
    from fun _ => rfl, one_smul]

private theorem characterHom_neg_coe {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group T] [TopologicalSpace T] [ChartedSpace F T] (χ : SmoothCharacterValue F T) (t : T) :
    (characterHomValue (-χ) t : ℂ) = starRingEnd ℂ (characterHomValue χ t : ℂ) :=
  Circle.coe_inv_eq_conj (characterHomValue χ t)

private theorem character_neg_ne_self {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group T] [TopologicalSpace T] [ChartedSpace F T] [ConnectedSpace T]
    (χ : SmoothCharacterValue F T) (hχ : χ ≠ 0) : -χ ≠ χ := by
  intro heq
  let f (t : T) : ℂ := characterHomValue χ t
  have hf : Continuous f := continuous_subtype_val.comp χ.toMul.property.continuous
  have hr : Set.range f ⊆ {1, -1} := by
    rintro _ ⟨t, rfl⟩
    have h : (characterHomValue χ t : ℂ)⁻¹ = f t :=
      congrArg (fun x => (characterHomValue x t : ℂ)) heq
    have hs : f t * f t = 1 := by
      nth_rewrite 1 [← h]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by simp))
    have hmul : (f t - 1) * (f t + 1) = 0 := by linear_combination hs
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero, add_eq_zero_iff_eq_neg] using
      mul_eq_zero.mp hmul
  have hd := (Set.finite_singleton (-1 : ℂ)).insert (1 : ℂ)
  have hp : IsPreconnected (Set.range f) := isPreconnected_range hf
  have hc := hp.isDiscrete_iff_subsingleton.mp ((hd.subset hr).isDiscrete)
  apply hχ
  apply Subtype.ext
  apply MonoidHom.ext
  intro t
  apply Subtype.ext
  change f t = 1
  have h1 : f 1 = 1 := by simp [f]
  exact (hc ⟨t, rfl⟩ ⟨1, rfl⟩).trans h1

open Specs.GeoEleven
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open private complexAdjoint complexAdjoint_smooth
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

private theorem range_mfderiv_le_of_comp_id
    {F K E T G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] [c : ChartedSpace F T] [d : ChartedSpace K T]
    [TopologicalSpace G] [ChartedSpace E G]
    (f : T → G) (x : T)
    (hf : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ f)
    (hid : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, K) ∞ (id : T → T)) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap.range ≤
      (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) f x).toLinearMap.range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, K) id x v, ?_⟩
  exact (mfderiv_comp_apply x ((hf x).mdifferentiableAt (by simp))
    ((hid x).mdifferentiableAt (by simp)) v).symm

/-- An embedded torus chart has the same identity tangent image as the
closed-subgroup chart, since the identity is a diffeomorphism. -/
private theorem range_of_closed_torus {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : Subgroup G) (hT : IsClosed (T : Set G))
    [c : ChartedSpace F T] [IsManifold 𝓘(ℝ, F) ∞ T]
    (hi : SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (Subtype.val : T → G)) :
    (↑(show Submodule ℝ E from
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (Subtype.val : T → G) 1).toLinearMap.range) : Set E) =
      ClosedDirections.directionsValue T := by
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨A, hA, d, _, _, hj, ⟨e, he⟩, _, hu⟩ :=
    closedSubgroup.{_, _, 0, 0, _} (E := E) T hT
  let F' : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F' T := d
  obtain ⟨g, hg⟩ := hu c ⟨inferInstance, hi⟩
  have hgd : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F') ∞ (id : T → T) := by
    rw [show (id : T → T) = g from (funext hg).symm]
    exact g.contMDiff
  have hgc : ContMDiff 𝓘(ℝ, F') 𝓘(ℝ, F) ∞ (id : T → T) := by
    have hg' (x : T) : g.symm x = x := (hg _).symm.trans (g.apply_symm_apply x)
    rw [show (id : T → T) = g.symm from (funext hg').symm]
    exact g.symm.contMDiff
  have hr := le_antisymm (range_mfderiv_le_of_comp_id _ 1 hj.1.1 hgd)
    (range_mfderiv_le_of_comp_id _ 1 hi.1.1 hgc)
  refine (congrArg (fun U : Submodule ℝ E => (U : Set E)) hr).trans (?_ : _ = _)
  refine Eq.trans ?_ hA
  ext x
  change (∃ v, mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) (Subtype.val : T → G) 1 v = x) ↔ x ∈ A
  have happly (v : F') :
      ((e v).val : E) = mfderiv 𝓘(ℝ, F') 𝓘(ℝ, E) (Subtype.val : T → G) 1 v :=
    (he v).trans (groupHomDifferential_apply T.subtype v)
  constructor
  · rintro ⟨v, rfl⟩
    rw [← happly]
    exact (e v).property
  · intro hx
    obtain ⟨v, hv⟩ := e.surjective ⟨x, hx⟩
    exact ⟨v, (happly v).symm.trans (congrArg Subtype.val hv)⟩

private theorem neg_weight_ne_bot {L F T : Type*} [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group T] [TopologicalSpace T] [ChartedSpace F T]
    (σ : T →* (space L →ₗ[ℂ] space L)) (D : T → L →ₗ[ℝ] L)
    (hσ : ∀ t, σ t = (D t).baseChange ℂ)
    (χ : SmoothCharacterValue F T) (hχ : characterWeightSpaceValue σ χ ≠ ⊥) :
    characterWeightSpaceValue σ (-χ) ≠ ⊥ := by
  let τ := GeoEleven.Complexification.conjugation L
  have hτinj := (GeoEleven.Complexification.conjugation_involutive L).injective
  have hcomm (t : T) (v : space L) : σ t (τ v) = τ (σ t v) := by
    rw [hσ]
    induction v using TensorProduct.inductionOn <;> simp_all [τ]
  obtain ⟨v, hv, hv0⟩ := (characterWeightSpaceValue σ χ).ne_bot_iff.mp hχ
  refine (characterWeightSpaceValue σ (-χ)).ne_bot_iff.mpr ⟨τ v, ?_, ?_⟩
  · intro t
    rw [hcomm, show σ t v = _ from hv t, characterHom_neg_coe]
    exact GeoEleven.Complexification.conjugation_smul L _ _
  · intro hn
    apply hv0
    exact hτinj (hn.trans (map_zero τ).symm)

set_option maxHeartbeats 950000 in
theorem conjugationRootProduct : conjugationRootProductType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let I := 𝓘(ℝ, E)
  letI := topologicalGroup_of_lieGroup (G := G) I ∞
  letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have hclosed := hT.1.1.isClosed
  letI : LocallyCompactSpace T := hclosed.locallyCompactSpace
  obtain ⟨ht2, hsc, A, B, hAB, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, hA, hρ,
    _, _, hdensity⟩ := ConjugationJacobian.conjugationJacobian (E := E) T hT
  letI := cT
  letI := cQ
  letI := mT
  letI := lT
  letI := mQ
  have hAdir : (A : Set E) = ClosedDirections.directionsValue T :=
    (congrArg (fun U : Submodule ℝ E => (U : Set E)) hA).symm.trans
      (range_of_closed_torus T hclosed hi)
  let L := GroupLieAlgebra I G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  obtain ⟨K, _, _, atlas, lR, hEmb, _, _, core, U, hU, _, _, _, _, _, _, hline, _⟩ :=
    C05.CompactRootSpaces.compactRootSpaces (E := E) T hT
  let F : Submodule ℝ E := K.toSubmodule
  letI : ChartedSpace F T := atlas
  letI : LieGroup 𝓘(ℝ, F) ∞ T := lR
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  letI : SecondCountableTopology T := hEmb.2.secondCountableTopology
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  letI : FiniteDimensional ℂ (space L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  let D (t : T) : L →ₗ[ℝ] L := (Adjoint.adjointLinearValue (E := E) (t : G)).toLinearMap
  let σ := unitaryToRepresentation U
  have hσ (t : T) : σ t = (D t).baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    exact hU t
  have hsm (v : space L) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, space L) ∞ (fun t => U t v) := by
    have heq (t : T) : (complexAdjoint (E := E) (t : G)) v = U t v := by
      change (D t).baseChange ℂ v = σ t v
      rw [hσ]
    have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, space L) ∞
        (fun t : T => (show space L from complexAdjoint (E := E) (t : G) v)) :=
      complexAdjoint_smooth (E := E) (core := core) T.subtype hEmb.1.1 v
    exact funext heq ▸ hs
  let W := characterWeightSpaceValue (E := F) σ
  obtain ⟨hfin, _, hint⟩ := GeoEleven.TorusWeightDecomposition.weightDecomposition (E := F) (V := space L) U hsm
  have hzero : W 0 = A.baseChange ℂ := by
    obtain ⟨K₀, hK₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, core₀, _,
      U₀, hU₀, _, _, hzero₀, _, _, _⟩ :=
      C05.AdjointWeights.adjointWeights (E := E) T hT
    have hKA : K₀.toSubmodule = A := SetLike.coe_injective (hK₀.trans hAdir.symm)
    letI : NormedAddCommGroup (space L) := core₀.toNormedAddCommGroup
    letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core₀.toCore
    let σ₀ := unitaryToRepresentation U₀
    have hσ₀ (t : T) : σ₀ t = σ t := by
      rw [hσ]
      apply TensorProduct.AlgebraTensorModule.ext
      exact hU₀ t
    ext v
    have hh := hzero₀ v
    rw [mem_zero_weight] at hh
    change (∀ t : T, σ₀ t v = v) ↔ v ∈ K₀.toSubmodule.baseChange ℂ at hh
    change v ∈ characterWeightSpaceValue σ (0 : SmoothCharacterValue F T) ↔ _
    rw [mem_zero_weight]
    simpa only [hσ₀, hKA] using hh
  have hfinR : {χ : SmoothCharacterValue F T | χ ≠ 0 ∧ W χ ≠ ⊥}.Finite :=
    hfin.subset (fun _ h => h.2)
  let R := hfinR.toFinset
  have hR (χ : SmoothCharacterValue F T) : χ ∈ R ↔ χ ≠ 0 ∧ W χ ≠ ⊥ :=
    hfinR.mem_toFinset
  have hopp (χ : SmoothCharacterValue F T) (hχ : χ ∈ R) : -χ ∈ R ∧ -χ ≠ χ := by
    obtain ⟨hn, hw⟩ := (hR χ).mp hχ
    exact ⟨(hR _).mpr ⟨neg_ne_zero.mpr hn, neg_weight_ne_bot σ D hσ χ hw⟩,
      character_neg_ne_self χ hn⟩
  have hd (χ : SmoothCharacterValue F T) (hχ : χ ∈ R) : finrank ℂ (W χ) = 1 :=
    hline ⟨χ, (hR χ).mp hχ⟩
  refine ⟨ht2, hsc, A, B, hAB, cT, cQ, mT, lT, mQ, hi, hp, hq, hdim, ρ, hA, hρ,
    F, atlas, lR, hEmb, σ, hU, R, hR, hopp, ?_⟩
  intro P hP hselect
  have hdet (t : T) :
      |((LinearMap.id : (E ⧸ A) →ₗ[ℝ] (E ⧸ A)) - (ρ t).toLinearMap).det| =
        ∏ χ ∈ P, ‖1 - (characterHomValue χ t : ℂ)‖ ^ 2 := by
    rw [quotient_det_product A D ρ hρ σ hσ R hR hint hzero hd]
    apply prod_opposite_pairs R P hP (fun χ hχ => (hopp χ hχ).1) hselect
    intro χ
    calc
      ‖1 - (characterHomValue (-χ) t : ℂ)‖ =
          ‖starRingEnd ℂ (1 - (characterHomValue χ t : ℂ))‖ := by
        rw [map_sub, map_one, characterHom_neg_coe]
      _ = _ := Complex.norm_conj _
  refine ⟨hdet, ?_⟩
  intro μG μT hG hTμ hG1 hT1
  obtain ⟨dG, dT, dQ, dP, hGs, hGp, hGμ, hTs, hTp, hTμ', hQs, hQp, hQμ, hprod, hJ⟩ :=
    hdensity μG μT hG hTμ hG1 hT1
  exact ⟨dG, dT, dQ, dP, hGs, hGp, hGμ, hTs, hTp, hTμ', hQs, hQp, hQμ, hprod,
    fun z => (hJ z).trans (hdet z.2)⟩

end

end GeoEleven.ConjugationRootProduct
