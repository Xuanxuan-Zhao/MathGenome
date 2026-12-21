import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.RootReflections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.Sl2Model
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Batteries.Tactic.OpenPrivate

open scoped Quaternion ContDiff Manifold Matrix TensorProduct Matrix.Norms.Operator
open Topology

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace GeoEleven.C05

open Specs.GeoEleven
open Specs.GeoEleven.C05.RootReflections
open Specs.GeoEleven.C05.CompactCoroot
open Specs.GeoEleven.C05.CompactRankOneLie (SU2Lie SL2Lie diagonal)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.WeylDefs
open Specs.GeoEleven.QuaternionMatrices (SU₂ Mat₂ UnitQuaternion quaternionEntries)
open Specs.GeoEleven.MatrixModels (subgroupMatrixValValue)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.Sl2Model (E F H)
open LieAlgebrasAndRepresentations.RealForms (one_tmul_injective)

noncomputable section

open private toSU2 from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.QuaternionMatrices

private theorem exists_reflectionMatrix :
    ∃ n : SU₂, subgroupMatrixValValue SU₂ n = !![0, -1; 1, 0] := by
  let r : ℍ := ⟨0, 0, -1, 0⟩
  have hr : Quaternion.normSq r = 1 := by
    norm_num [r, Quaternion.normSq_def']
  have hnorm : ‖r‖ = 1 :=
    (mul_self_inj_of_nonneg (norm_nonneg r) zero_le_one).mp
      (by simpa [Quaternion.normSq_eq_norm_mul_self] using hr)
  let u : UnitQuaternion := ⟨r, by simpa using hnorm⟩
  refine ⟨toSU2 u, ?_⟩
  change quaternionEntries r = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionEntries, r, Complex.ext_iff]

private theorem reflectionMatrix_mul_diagonal
    (n : SU₂) (hn : subgroupMatrixValValue SU₂ n = !![0, -1; 1, 0])
    (δ : Circle →* SU₂) (hδ : IsDiagonalCircle δ) (z : Circle) :
    n * δ z = δ z⁻¹ * n := by
  apply (show Function.Injective (subgroupMatrixValValue SU₂) from
    fun _ _ h => Subtype.ext (Units.ext h))
  rw [map_mul, map_mul, hn, hδ z, hδ z⁻¹, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

section Adjoint

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, V) G
local instance rootReflectionsLieRing : LieRing L :=
  TangentLie.tangentLieRingValue (E := V) (G := G)
local instance rootReflectionsLieAlgebra : LieAlgebra ℝ L :=
  TangentLie.tangentLieAlgebraValue (E := V) (G := G)

private def adjointLie (g : G) : L →ₗ⁅ℝ⁆ L where
  toLinearMap := (Adjoint.adjointLinearValue (E := V) g).toLinearMap
  map_lie' := fun {x y} => GeoEleven.adjoint_preservesBracket g x y

private theorem map_conjugation' {D D' : Type*}
    [LieRing D] [LieAlgebra ℝ D] [LieRing D'] [LieAlgebra ℝ D']
    (f : D →ₗ⁅ℝ⁆ D') (x : space D) :
    map f (Specs.GeoEleven.C05.Complexification.conjugation D x) =
      Specs.GeoEleven.C05.Complexification.conjugation D' (map f x) :=
  GeoEleven.Complexification.map_conjugation f x

section Unitary

variable [core : InnerProductSpace.Core ℂ (ℂ ⊗[ℝ] V)]
local instance rootReflectionsNormedAddCommGroup : NormedAddCommGroup (space L) :=
  core.toNormedAddCommGroup
local instance rootReflectionsInnerProductSpace : InnerProductSpace ℂ (space L) :=
  InnerProductSpace.ofCore core.toCore

private theorem complexAdjoint_eq {T : Subgroup G} (t : T)
    (ρ : AN06.Groups.UnitaryRepresentation T (space L))
    (hρ : ∀ (t : T) (z : ℂ) (x : L),
      ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := V) (t : G) x)
    (x : space L) : ρ t x = map (adjointLie (V := V) (t : G)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z x => exact hρ t z x
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A torus element in the kernel of a root fixes the entire rank-one image. -/
private theorem adjoint_fixes_rankOne
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Subgroup G}
    [ChartedSpace U T] (α : SmoothCharacterValue U T) (t : T)
    (ρ : AN06.Groups.UnitaryRepresentation T (space L))
    (hρ : ∀ (t : T) (z : ℂ) (x : L),
      ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := V) (t : G) x)
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] (j : D →ₗ⁅ℝ⁆ L)
    {h u w : space D} (ht : IsCompactTriple h u w)
    (hu : map j u ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) α)
    (hα : characterHomValue α t = 1)
    (p : SL2Lie →ₗ⁅ℂ⁆ space D) (q : SU2Lie →ₗ⁅ℝ⁆ L)
    (hpE : p (E ℂ) = u) (hpF : p (F ℂ) = w) (hpH : p (H ℂ) = h)
    (hpq : ∀ x : SU2Lie, ∀ y : SL2Lie, y.val = x.val → ofReal L (q x) = map j (p y))
    (x : SU2Lie) : Adjoint.adjointLinearValue (E := V) (t : G) (q x) = q x := by
  let A := map (adjointLie (V := V) (t : G))
  have hU : A (map j u) = map j u := by
    change ∀ s : T, ρ s (map j u) = _ at hu
    rw [← complexAdjoint_eq t ρ hρ]
    simpa [hα] using hu t
  have hW : A (map j w) = map j w := by
    have hw : map j w = -Specs.GeoEleven.C05.Complexification.conjugation L (map j u) := by
      rw [← map_conjugation', ht.2.2.2.2.1, map_neg, neg_neg]
    rw [hw, map_neg, map_conjugation', hU]
  have hH : A (map j h) = map j h := by
    rw [← ht.2.2.2.1, LieHom.map_lie, LieHom.map_lie, hU, hW]
  obtain ⟨b, hb0, hb1, hb2⟩ := LieAlgebrasAndRepresentations.sl2_basis ℂ
  have hAll (y : SL2Lie) : A (map j (p y)) = map j (p y) := by
    have hm : (A.comp ((map j).comp p)).toLinearMap = ((map j).comp p).toLinearMap := by
      apply b.ext
      intro i
      change A (map j (p (b i))) = map j (p (b i))
      fin_cases i
      · change A (map j (p (b 0))) = map j (p (b 0))
        rw [hb0, hpE]
        exact hU
      · change A (map j (p (b 1))) = map j (p (b 1))
        rw [hb1, hpF]
        exact hW
      · change A (map j (p (b 2))) = map j (p (b 2))
        rw [hb2, hpH]
        exact hH
    exact LinearMap.congr_fun hm y
  let y : SL2Lie := ⟨x.val, x.property.2⟩
  apply one_tmul_injective (V := L)
  change A (ofReal L (q x)) = ofReal L (q x)
  rw [hpq x y rfl]
  exact hAll y

end Unitary

private theorem smul_exp_injective {x y : L}
    (h : ∀ a : ℝ, Exponential.expValue (G := G) (a • x) =
      Exponential.expValue (G := G) (a • y)) : x = y := by
  have he : Exponential.gamma (G := G) x = Exponential.gamma (G := G) y := by
    funext a
    rw [Exponential.gamma_eq_exp_smul, Exponential.gamma_eq_exp_smul]
    exact h a
  have hx := (Exponential.gamma_hasInitialVelocity (G := G) x).2.2.2
  have hy := (Exponential.gamma_hasInitialVelocity (G := G) y).2.2.2
  rw [he] at hx
  exact hx.symm.trans hy

end Adjoint

section Torus

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {T : Subgroup G} [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]

private def characterEval (t : T) : Multiplicative (SmoothCharacterValue U T) →* Circle :=
  (MonoidHom.eval t).comp (smoothHomSubgroupValue (E := U) (G := T) (H := Circle)).subtype

private def cocharacterEval {S : Type*} [CommGroup S] [TopologicalSpace S]
    [ChartedSpace U S] [LieGroup 𝓘(ℝ, U) ∞ S] (z : Circle) :
    Multiplicative (SmoothCocharacterValue U S) →* S :=
  (MonoidHom.eval z).comp (smoothHomSubgroupValue (F := U) (G := Circle) (H := S)).subtype

/-- Recover the Weyl action from conjugation on the root hyperplane and coroot circle. -/
private theorem reflection_from_radial
    (hT : TorusDefs.IsTorusValue T)
    (emb : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, V) (T.subtype : T → G))
    (α : SmoothCharacterValue U T) (g : G) (v : U) :
    letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
    ∀ (c : SmoothCocharacterValue U T),
    (∀ a : ℝ, cocharacterHomValue c (Circle.exp a) = Exponential.expValue (G := T) (a • v)) →
    characterPairingValue α c = 2 →
    (∀ X : U, characterHomValue α (Exponential.expValue (G := T) X) = 1 →
      (MulAut.conj g) ((Exponential.expValue (G := T) X : T) : G) =
        ((Exponential.expValue (G := T) X : T) : G)) →
    (∀ z : Circle, (MulAut.conj g) ((cocharacterHomValue c z : T) : G) =
       ((cocharacterHomValue c z⁻¹ : T) : G)) →
    ReflectsRoot (V := V) hT α v g c := by
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.2.1
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  intro c hc hp hfix hrev
  let expT := fun X : U => Exponential.expValue (G := T) X
  let expG := fun X : V => Exponential.expValue (G := G) X
  let d : U →L[ℝ] V := LieGroups.groupHomDifferentialValue T.subtype
  let K : G →* G := (MulAut.conj g).toMonoidHom
  have hK : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ K :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd (X : U) : (expT X : G) = expG (d X) :=
    GeoEleven.Exponential.map_exp (E := U) (F := V) T.subtype emb.1.1 X
  have hKd (X : V) : K (expG X) = expG (Adjoint.adjointLinearValue (E := V) g X) := by
    rw [show K (expG X) = expG (LieGroups.groupHomDifferentialValue (E := V) (F := V) K X) from
      GeoEleven.Exponential.map_exp (E := V) (F := V) K hK X]
    exact congrArg expG (GeoEleven.groupHomDifferential_apply (E := V) (F := V) K X)
  obtain ⟨l, ⟨_, hl, hlD⟩, _⟩ := TorusLattices.characterLinearForm (E := U) α
  have hlv : l v = 2 := by
    have h := (TorusLattices.pairingInteger (E := U) α c l v hl hc).2
    rw [hp] at h
    norm_num at h
    exact h.symm
  have hrevExp (a : ℝ) : K (expT (a • v) : G) = (expT ((-a) • v) : G) := by
    have hc' (b : ℝ) : cocharacterHomValue c (Circle.exp b) = expT (b • v) := hc b
    rw [← hc' a, ← hc' (-a), Circle.exp_neg]
    exact hrev _
  have hFixAd (X : U) (hX : characterDifferentialValue α X = 0) :
      Adjoint.adjointLinearValue (E := V) g (d X) = d X := by
    have hzero : l X = 0 := by
      rw [hlD] at hX
      exact_mod_cast (mul_eq_zero.mp hX).resolve_right Complex.I_ne_zero
    apply smul_exp_injective (V := V) (G := G)
    intro a
    have hχ : characterHomValue α (expT (a • X)) = 1 := by
      rw [hl, map_smul, hzero, smul_zero, Circle.exp_zero]
    have hk : K (expT (a • X) : G) = (expT (a • X) : G) := hfix _ hχ
    simpa only [hd, map_smul, hKd] using hk
  have hRevAd : Adjoint.adjointLinearValue (E := V) g (d v) = -(d v) := by
    apply smul_exp_injective (V := V) (G := G)
    intro a
    simpa only [hd, map_smul, hKd, neg_smul, smul_neg, map_neg] using hrevExp a
  -- Pairing two makes the coroot complement to the root hyperplane.
  let R (X : U) : U := X - l X • v
  have hlR (X : U) : l (R X) = -l X := by
    simp only [R, map_sub, map_smul, smul_eq_mul, hlv]
    ring
  have hRR (X : U) : R (R X) = X := by
    simp only [R, show l (X - l X • v) = -l X from hlR X, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  have hAdR (X : U) : Adjoint.adjointLinearValue (E := V) g (d X) = d (R X) := by
    let a := l X / 2
    have h0 : characterDifferentialValue α (X - a • v) = 0 := by
      rw [hlD, map_sub, map_smul, smul_eq_mul, hlv]
      have hz : l X - a * 2 = 0 := by dsimp [a]; ring
      rw [hz]
      simp
    have h := hFixAd (X - a • v) h0
    simp only [map_sub, map_smul, hRevAd, smul_neg, sub_neg_eq_add] at h
    simp only [R, map_sub, map_smul]
    have ha : l X • d v = a • d v + a • d v := by
      rw [← add_smul]
      congr 1
      dsimp [a]
      ring
    rw [ha]
    calc
      _ = (Adjoint.adjointLinearValue (E := V) g (d X) + a • d v) - a • d v := by abel
      _ = (d X - a • d v) - a • d v := by rw [h]
      _ = _ := by abel
  have hExpR (X : U) : K (expT X : G) = (expT (R X) : G) := by
    rw [hd, hd, hKd, hAdR]
  obtain ⟨f, hf, _, hfs, _⟩ := AbelianExponential.exists_expHom (E := U) (G := T)
  have hexp : Function.Surjective expT := fun t => by
    obtain ⟨x, hx⟩ := hfs t
    exact ⟨x.toAdd, (hf x.toAdd).symm.trans hx⟩
  have hg : g ∈ Subgroup.normalizer (T : Set G) := by
    apply Subgroup.mem_normalizer_iff_conj_image_eq.mpr
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨X, hX⟩ := hexp ⟨y, hy⟩
      have hX' : (expT X : G) = y := congrArg Subtype.val hX
      rw [← hX']
      change K (expT X : G) ∈ T
      rw [hExpR]
      exact (expT (R X)).property
    · intro ht
      obtain ⟨X, hX⟩ := hexp ⟨t, ht⟩
      refine ⟨expT (R X), (expT (R X)).property, ?_⟩
      change K (expT (R X) : G) = t
      rw [hExpR, hRR]
      exact congrArg Subtype.val hX
  let w := weylGroupMkValue T ⟨g, hg⟩
  let A := weylTorusActionValue hT w
  have hA (X : U) : A (expT X) = expT (R X) := Subtype.ext (hExpR X)
  have hAinv (X : U) : weylTorusActionValue hT w⁻¹ (expT X) = expT (R X) := by
    apply A.injective
    rw [hA, hRR, map_inv]
    exact A.apply_symm_apply _
  have hLattice (χ : SmoothCharacterValue U T) (X : U) :
      characterHomValue (χ - characterPairingValue χ c • α) (expT X) =
        characterHomValue χ (expT (R X)) := by
    obtain ⟨k, ⟨_, hk, _⟩, _⟩ := TorusLattices.characterLinearForm (E := U) χ
    have hpair := (TorusLattices.pairingInteger (E := U) χ c k v hk hc).2
    change characterEval (expT X) (Multiplicative.ofAdd
      (χ - characterPairingValue χ c • α)) = _
    change characterEval (expT X)
      (Multiplicative.ofAdd χ / Multiplicative.ofAdd α ^ characterPairingValue χ c) = _
    rw [map_div, map_zpow]
    change characterHomValue χ (expT X) / characterHomValue α (expT X) ^
      characterPairingValue χ c = _
    rw [hk, hl, hk, ← Circle.exp_intCast_mul, ← Circle.exp_sub]
    congr 1
    simp [R, hpair, mul_comm]
  refine ⟨hFixAd, hRevAd, hg, ?_, ?_⟩
  · intro χ t
    obtain ⟨X, rfl⟩ := hexp t
    rw [hAinv]
    exact (hLattice χ X).symm
  · intro η z
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨u, ⟨_, hu⟩, _⟩ := TorusLattices.cocharacterVelocity (E := U) η
    have hpair := (TorusLattices.pairingInteger (E := U) α η l u hl hu).2
    change A (cocharacterHomValue η (Circle.exp a)) = _
    rw [hu, hA]
    change _ = cocharacterEval (Circle.exp a)
      (Multiplicative.ofAdd η / Multiplicative.ofAdd c ^ characterPairingValue α η)
    rw [map_div, map_zpow]
    change _ = cocharacterHomValue η (Circle.exp a) /
      cocharacterHomValue c (Circle.exp a) ^ characterPairingValue α η
    rw [hu, ← map_zpow, ← Circle.exp_intCast_mul, hc]
    change Exponential.exp (G := T) (R (a • u)) =
      Exponential.exp (G := T) (a • u) /
        Exponential.exp (G := T) (((characterPairingValue α η : ℝ) * a) • v)
    rw [div_eq_mul_inv, ← Exponential.exp_neg, ← AbelianExponential.exp_add]
    congr 1
    simp [R, hpair, mul_comm, sub_eq_add_neg]

end Torus

section Integration

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂]

private theorem commutes_of_fixed_differential
    (φ : LieGroups.SmoothGroupHomValue (E := SU2Model) (F := V) SU₂ G) (a : G)
    (h : ∀ X : SU2Model, Adjoint.adjointLinearValue (E := V) a
      (LieGroups.groupHomDifferentialValue φ.val X) = LieGroups.groupHomDifferentialValue φ.val X)
    (n : SU₂) : Commute a (φ.val n) := by
  letI : ConnectedSpace SU₂ := GeoEleven.SU2Sphere.su2Connected
  letI : T2Space SU₂ := (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).t2Space
  letI : SecondCountableTopology SU₂ :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding SU₂).secondCountableTopology
  let K := (MulAut.conj a).toMonoidHom
  have hK : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ K :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have heq : K.comp φ.val = φ.val := by
    refine hom_eq_of_differential_eq (E := SU2Model) (F := V)
      (K.comp φ.val) φ.val (hK.comp φ.property) φ.property ?_
    rw [groupHomDifferential_comp φ.val K φ.property hK]
    apply ContinuousLinearMap.ext
    intro X
    change groupHomDifferential (E := V) (F := V) K
      (groupHomDifferential (E := SU2Model) (F := V) φ.val X) = _
    exact (groupHomDifferential_apply K _).trans (h X)
  have ha : a * φ.val n * a⁻¹ = φ.val n := DFunLike.congr_fun heq n
  exact mul_inv_eq_iff_eq_mul.mp ha

end Integration

set_option maxHeartbeats 1000000 in
theorem rootReflections : rootReflectionsType := by
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let D := LieAlgebra.derivedSeries ℝ L 1
  obtain ⟨sc, grp, δ, hδ, s, hs, hδexp, htorus⟩ :=
    GeoEleven.C05.CompactCoroot.compactCoroot (V := V) (G := G)
  letI : ChartedSpace SU2Model SU₂ := sc
  letI : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂ := grp
  obtain ⟨n, hn⟩ := exists_reflectionMatrix
  refine ⟨sc, grp, δ, hδ, s, hs, hδexp, n, hn, ?_⟩
  intro T hMax
  obtain ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, hcoroot⟩ :=
    htorus T hMax
  let U : Submodule ℝ V := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grpT
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hMax.1.2.2 }
  refine ⟨A, hA, atlas, grpT, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, ?_⟩
  intro α
  obtain ⟨htriple, v, hv, _, c, hc, _, _, hp, hinter⟩ := hcoroot α
  refine ⟨htriple, v, c, hv, hc, hp, ?_⟩
  intro u w ht hu _hw
  obtain ⟨p, q, φ, hpE, hpF, hpH, hpq, hdφ, hφδ⟩ := hinter u w ht
  refine ⟨p, q, φ, hpE, hpF, hpH, hpq, hdφ, hφδ, ?_⟩
  have huwt : map D.incl u ∈ characterWeightSpaceValue (unitaryToRepresentation ρ) α.val := by
    rw [← hw α]
    exact ⟨u, hu, rfl⟩
  refine reflection_from_radial hMax.1 emb α.val (φ.val n) v c hc hp ?_ ?_
  · intro X hX
    let t : T := Exponential.expValue (G := T) X
    have hfix := adjoint_fixes_rankOne (V := V) (G := G) (U := U) (T := T) (core := core) α.val t ρ hρ D.incl ht huwt hX p q hpE hpF hpH hpq
    have hcomm := commutes_of_fixed_differential (V := V) (G := G) φ (t : G)
      (fun Y => by rw [hdφ]; exact hfix (s Y)) n
    change φ.val n * (t : G) * (φ.val n)⁻¹ = t
    rw [hcomm.eq.symm, mul_assoc, mul_inv_cancel, mul_one]
  · intro z
    have hz := congrArg φ.val (reflectionMatrix_mul_diagonal n hn δ hδ z)
    rw [map_mul, map_mul, hφδ, hφδ] at hz
    change φ.val n * (cocharacterHomValue c z : G) * (φ.val n)⁻¹ =
      (cocharacterHomValue c z⁻¹ : G)
    rw [hz, mul_assoc, mul_inv_cancel, mul_one]

end
end GeoEleven.C05
