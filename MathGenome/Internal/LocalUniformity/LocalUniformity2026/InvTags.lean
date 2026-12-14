import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTags
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvUnit
import Batteries.Tactic.OpenPrivate

open scoped BigOperators Matrix

namespace LocalUniformity.InvTags

open Classical InvTagsSpec GradedSpec InvMultidegreeDataSpec InvSizeSpec
open InvRankDataSpec.Filtration InvUnitSpec InvExtensionSpec
open InvGridSpec GridsSpec RationalOpsSpec

noncomputable section

universe u v

open private mem_supported tag_degree_pos
  coordinates_leftInverse height_weaken count_weaken
  referenceBasis reference_apply reference_height reference_group_grid reference_support_span
  rational_reference_filtration packedDim taggedRealization ComponentIndex one_le_Q
  packedBasis_component_self packedBasis_component_zero
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private filtration_nilpotent
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra
open private Q_mono Q_mul_le Q_prod_le ceil_Q cast_rat_mul_of_dvd
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private entryHeight_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

theorem trajectory : InvTagsSpec.trajectoryStatement.{u,v} := by
  intro N t d M B A c s L b q G hL m hm constant amplitude β h
  let X (a : Tag (totalDegreeSet 2 t)) : L.layer (index a) :=
    (LinearEquiv.ofEq _ _ (hL _ a.property.1).symm)
      (if index a 1 = 0 then s.lift (tagDegree a) (constant (tagDegree a))
       else ∑ j, Int.fract (β j * (h : ℝ)) • s.lift (tagDegree a) (amplitude (tagDegree a) j))
  let x (i : Fin (t + 1)) : Model L := fun a => if index a ∈ squareZeroSupport ∧ tagDegree a = i then X a else 0
  let z (i : Fin (t + 1)) : supported L (squareZeroSupport : Set _) :=
    ⟨x i, mem_supported.mpr (fun a ha => ite_eq_right (fun he => ha he.1))⟩
  let p : G.space.AdaptedPolynomial := ⟨fun i => G.coordinates (z i), fun i => by
    apply (G.ordinary_coordinates i (z i)).2
    apply mem_supported.mpr
    intro a ha
    have hi : tagDegree a ≠ i := by
      intro he
      apply ha
      change max 1 i.val ≤ (tagDegree a).val
      rw [he]
      exact max_le (by rw [← he]; exact tag_degree_pos a) le_rfl
    exact ite_eq_right (fun h => hi h.2)⟩
  have hx (n : ℝ) (a : Tag (totalDegreeSet 2 t)) :
      ((G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • p.coefficient i) :
        supported L (squareZeroSupport : Set _)).val a) = if index a ∈ squareZeroSupport then n ^ (tagDegree a).val • X a else 0 := by
    simp only [map_sum, map_smul, p, LinearEquiv.symm_apply_apply]
    let pr := (LinearMap.proj a).comp (supported L (squareZeroSupport : Set _)).subtype
    change pr (∑ i, n ^ i.val • z i) = _
    rw [map_sum]
    simp only [map_smul]
    change (∑ i : Fin (t + 1), n ^ i.val • x i a) = _
    rw [Finset.sum_eq_single (tagDegree a)]
    · simp [x]
    · intro i _ hi
      simp [x, Ne.symm hi]
    · simp
  refine ⟨p, ?_, ?_⟩
  · change G.group.exp (∑ i : Fin (t + 1), (0 : ℝ) ^ i.val • p.coefficient i) = 1
    rw [show (∑ i : Fin (t + 1), (0 : ℝ) ^ i.val • p.coefficient i) = 0 by
      apply G.coordinates.symm.injective
      rw [map_zero]
      apply Subtype.ext
      funext a
      rw [hx]
      change (if index a ∈ squareZeroSupport then (0 : ℝ) ^ (tagDegree a).val • X a else 0) = 0
      have hpos : (tagDegree a).val ≠ 0 := Nat.ne_of_gt (tag_degree_pos a)
      split_ifs
      · rw [zero_pow hpos, zero_smul]
      · rfl]
    exact (ExpDerivative.exponential G.group).1.1
  · intro n a ha
    have he := (hx n a).trans (ite_eq_left ha)
    change (((G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • p.coefficient i)).val a) : N.Algebra) = _
    rw [he]
    change n ^ (tagDegree a).val • (X a : N.Algebra) = _
    congr 1
    change (((if index a 1 = 0 then s.lift (tagDegree a) (constant (tagDegree a))
      else ∑ j, Int.fract (β j * (h : ℝ)) • s.lift (tagDegree a) (amplitude (tagDegree a) j)) :
      lieLayerSpace M.toFilteredLieGroup (tagDegree a)) : N.Algebra) = _
    split_ifs
    · rfl
    · simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- A positive common denominator whose size allows the coordinate count to vary. -/
private theorem clearCoordinates {A : ℝ} (hA : 2 ≤ A) {c e d : ℕ}
    (hd : ControlledCount A e d) (x : Fin d → ℝ)
    (hx : ∀ i, RationalEntryHeightAtMost (x i) (Q A c)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q A (c + e) ∧
      ∀ i, ∃ z : ℤ, (q : ℝ) * x i = (z : ℝ) := by
  choose r hr hR using hx
  let q := ∏ i, (r i).den
  have hq : 0 < q := Finset.prod_pos fun i _ => (r i).pos
  have hbound : (q : ℝ) ≤ Q A (c + e) := by
    apply Q_prod_le hA (fun i => (r i).den)
    · exact fun i => (Nat.cast_le.mpr (le_max_right _ _)).trans (hR i)
    · simpa [ControlledCount, power] using hd
  refine ⟨q, hq, hbound, fun i => ?_⟩
  rw [← hr i]
  exact cast_rat_mul_of_dvd (r i) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private theorem sumProductHeight (c e : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A → ∀ (d : ℕ), ControlledCount A e d →
      ∀ x y : Fin d → ℝ,
      (∀ i, RationalEntryHeightAtMost (x i) (Q A c)) →
      (∀ i, RationalEntryHeightAtMost (y i) (Q A c)) →
      RationalEntryHeightAtMost (∑ i, x i * y i) (Q A C) := by
  obtain ⟨C, hC⟩ := Grids.budget.2.2 1 e (c + 1)
  refine ⟨C, fun A hA d hd x y hx hy => ?_⟩
  let M := ⌈Q A c⌉₊
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA c
  have hb := (RationalOps.iteratedGrowth d M 0 d hM le_rfl).1.2.2.1
  have hl : M ≤ GridsSpec.budget d M 0 := by
    simp [GridsSpec.budget, RationalOpsSpec.iteratedBudget, Nat.le_mul_of_pos_left]
  let H := GridsSpec.budget d M 0
  have hH : 1 ≤ H := hM.trans hl
  have hQH : Q A c ≤ (H : ℝ) := hQM.trans (Nat.cast_le.mpr hl)
  apply height_weaken (entryHeight_sum_mul hH x y
    (fun i => height_weaken (hx i) hQH) (fun i => height_weaken (hy i) hQH))
  exact (Nat.cast_le.mpr hb).trans (hC A d M hA hM hd hMQ)

private theorem frequencyValues (t c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ {N : NilpotentLieGroup.{u,v}} {d e : ℕ} {M : FilteredNilmanifold N t}
        (B : AdaptedIntegralBasis M d) {T : Submodule ℝ N.Algebra}
        (b : Module.Basis (Fin e) ℝ T) (η : T →ₗ[ℝ] ℝ),
        ControlledModel B A c → ControlledCentralBasis B A c b →
        InvPolySpec.IntegralFrequency M η → (∀ j, |η (b j)| ≤ Q A c) →
        ∀ j, RationalEntryHeightAtMost (η (b j)) (Q A C) := by
  obtain ⟨g, hg⟩ := Grids.ambientGrids.{u,v} t t
  obtain ⟨D, hD⟩ := Grids.budget.2.2 g c c
  let E := max D (c + c) + 1
  refine ⟨max (max E c + 1) E + 1, fun A hA N d e M B T b η hB hb hη hnorm j => ?_⟩
  obtain ⟨H, hH, hHQ, hbr⟩ := hB.2
  obtain ⟨inner, outer, hi, ho, grids, _⟩ :=
    hg N d H M B (filtration_nilpotent M.toFilteredLieGroup) hH hbr
  obtain ⟨q, hq, hqQ, hqZ⟩ :=
    clearCoordinates hA hB.1 (fun i => B.basis.repr (b j : N.Algebra) i) (hb.2.1 j)
  choose z hz using hqZ
  let K := inner * q
  have hK : 0 < K := Nat.mul_pos grids.2.1 hq
  have hKQ : (K : ℝ) ≤ Q A E := by
    rw [show (K : ℝ) = (inner : ℝ) * q by simp [K]]
    exact (mul_le_mul ((Nat.cast_le.mpr hi).trans (hD A d H hA hH hB.1 hHQ))
      hqQ (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans (Q_mul_le hA D (c + c))
  have hmem : N.exp (((K : ℝ) • b j : T) : N.Algebra) ∈ M.lattice := by
    convert grids.2.2.1 z using 2
    apply B.basis.equivFun.injective
    ext i
    rw [ChartSpec.fromCoords, ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    change (K : ℝ) * B.basis.repr (b j : N.Algebra) i = (inner : ℝ) * (z i : ℝ)
    rw [← hz, show (K : ℝ) = (inner : ℝ) * q by simp [K], mul_assoc]
  obtain ⟨n, hn⟩ := hη ((K : ℝ) • b j) hmem
  have hηn : (K : ℝ) * η (b j) = (n : ℝ) := by simpa using hn
  have hKn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨(n : ℚ) / (K : ℚ), ?_, ?_⟩
  · push_cast
    exact (div_eq_iff hKn).mpr (by linarith)
  · have hheight := (RationalOps.arithmetic (n : ℚ) (K : ℚ)⁻¹).1
    change (RationalOpsSpec.height ((n : ℚ) / (K : ℚ)) : ℝ) ≤ _
    rw [div_eq_mul_inv]
    refine (Nat.cast_le.mpr hheight).trans ?_
    rw [Nat.cast_mul]
    have hinv : (RationalOpsSpec.height (K : ℚ)⁻¹ : ℝ) ≤ Q A E :=
      (Nat.cast_le.mpr (RationalOps.arithmetic (K : ℚ) 1).2.2.2).trans (by
        simpa [RationalOpsSpec.height, max_eq_left (Nat.succ_le_of_lt hK)] using hKQ)
    have hnQ : |(n : ℝ)| ≤ Q A (max E c + 1) := by
      rw [← hηn, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul hKQ (hnorm j) (abs_nonneg _) (Real.exp_nonneg _)).trans (Q_mul_le hA E c)
    have hn' : (RationalOpsSpec.height (n : ℚ) : ℝ) ≤ Q A (max E c + 1) := by
      simp only [RationalOpsSpec.height, Rat.num_intCast, Rat.den_intCast, Nat.cast_max,
        Nat.cast_one, max_le_iff]
      exact ⟨by simpa using hnQ, one_le_Q hA _⟩
    exact (mul_le_mul hn' hinv (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans
      (Q_mul_le hA (max E c + 1) E)

private theorem extendFrequency (t c : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
      ∀ {N : NilpotentLieGroup.{u,v}} {d e : ℕ} {M : FilteredNilmanifold N t}
        (B : AdaptedIntegralBasis M d) {T : Submodule ℝ N.Algebra}
        (b : Module.Basis (Fin e) ℝ T) (η : T →ₗ[ℝ] ℝ),
        ControlledModel B A c → ControlledCentralBasis B A c b →
        InvPolySpec.IntegralFrequency M η → (∀ j, |η (b j)| ≤ Q A c) →
        ∃ f : N.Algebra →ₗ[ℝ] ℝ, (∀ x : T, f x = η x) ∧
          ∀ j, RationalEntryHeightAtMost (f (B.basis j)) (Q A C) := by
  obtain ⟨J, hJ⟩ := frequencyValues.{u,v} t c
  obtain ⟨K, hK⟩ := Grids.budget.2.2 1 c (c + 1)
  obtain ⟨C, hC⟩ := sumProductHeight (max J K) c
  refine ⟨C, fun A hA N d e M B T b η hB hb hη hnorm => ?_⟩
  let M₀ := ⌈Q A c⌉₊
  obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA c
  let H := GridsSpec.budget d M₀ 0
  have hMH : M₀ ≤ H := by
    simp [H, RationalOpsSpec.iteratedBudget, Nat.le_mul_of_pos_left]
  have he : e ≤ d := by
    let := Module.Finite.of_basis B.basis
    have hLI := b.linearIndependent.map' T.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    simpa [Module.finrank_eq_card_basis B.basis] using hLI.fintype_card_le_finrank
  choose R hR hRh using hb.2.1
  obtain ⟨S, hS, hSx⟩ := coordinates_leftInverse B.basis b T.subtype Subtype.val_injective
    (fun i j => R j i) (fun i j => (hR i j).symm) H (hM.trans hMH)
    (fun i j => (Nat.cast_le.mp ((hRh j i).trans hQM)).trans hMH)
  have hSK i j : (RationalOpsSpec.height (S i j) : ℝ) ≤ Q A K :=
    (Nat.cast_le.mpr ((hS i j).trans
      (RationalOps.iteratedGrowth d M₀ 0 e hM he).1.2.2.2.2.1)).trans
      (hK A d M₀ hA hM hB.1 hMQ)
  let f : N.Algebra →ₗ[ℝ] ℝ :=
    ∑ i, η (b i) • ∑ j, (S i j : ℝ) • B.basis.coord j
  have hf (x : N.Algebra) : f x = ∑ i, η (b i) * (∑ j, (S i j : ℝ) * B.basis.repr x j) := by
    simp [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨f, ?_, ?_⟩
  · intro x
    rw [hf]
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hSx x i]
    exact mul_comm _ _
  · intro j
    rw [hf]
    have hsingle (i) : (∑ k, (S i k : ℝ) * B.basis.repr (B.basis j) k) = (S i j : ℝ) := by
      simp [Finsupp.single_apply, mul_ite]
    simp_rw [hsingle]
    exact hC A hA e hb.1 _ _
      (fun i => height_weaken (hJ A hA B b η hB hb hη hnorm i) (Q_mono hA (le_max_left _ _)))
      (fun i => ⟨S i j, rfl, (hSK i j).trans (Q_mono hA (le_max_right _ _))⟩)

open private TaggedRealization.group TaggedRealization.ordinary
  TaggedRealization.coordinates TaggedRealization.nilpotent TaggedRealization.ordinary_mem
  TaggedRealization.bracket_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Graded
open private rational_norm_le_height from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Chart

private theorem abs_le_of_height {x H : ℝ} (hx : RationalEntryHeightAtMost x H) : |x| ≤ H := by
  obtain ⟨r, rfl, hr⟩ := hx
  exact (Real.norm_eq_abs _ ▸ rational_norm_le_height r).trans hr

private theorem integralOnGrid {P : NilpotentLieGroup.{u,v}} {d q : ℕ}
    (a : Module.Basis (Fin d) ℝ P.Algebra) (f : P.Algebra →ₗ[ℝ] ℝ)
    (hq : ∀ i, ∃ z : ℤ, (q : ℝ) * f (a i) = (z : ℝ))
    {Γ : Subgroup P.G} (hΓ : (Γ : Set P.G) = expCoords a '' Grid d q)
    (x : P.Algebra) (hx : P.exp x ∈ Γ) :
    ∃ n : ℤ, f x = (n : ℝ) := by
  change P.exp x ∈ (Γ : Set P.G) at hx
  rw [hΓ] at hx
  obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hx
  have he : a.equivFun.symm (fun i => (q : ℝ) * (z i : ℝ)) = x :=
    (Bch.diffeomorphism P).1.injective hy
  choose w hw using hq
  refine ⟨∑ i, z i * w i, ?_⟩
  rw [← he, ← a.sum_repr (a.equivFun.symm _)]
  simp only [map_sum, map_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw]
  change a.equivFun (a.equivFun.symm (fun j => (q : ℝ) * (z j : ℝ))) i * _ = _
  rw [LinearEquiv.apply_symm_apply]
  ring

private theorem componentBasisVector_eq_packedBasis {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (totalDegreeSet 2 t)} (b : ComponentBases L)
    (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport) (i : Fin (b.dim a)) :
    componentBasisVector b a ha i =
      Graded.packedBasis b (squareZeroSupport : Set _) ⟨⟨a, ha⟩, i⟩ := by
  let k : ComponentIndex b (squareZeroSupport : Set _) := ⟨⟨a, ha⟩, i⟩
  apply Subtype.ext
  funext a'
  change (Pi.single a (b.basis a i) : Model L) a' =
    (Graded.packedBasis b (squareZeroSupport : Set _) k).val a'
  by_cases h : a' = a
  · subst a'
    rw [Pi.single_eq_same]
    exact (packedBasis_component_self b _ k).symm
  · rw [Pi.single_eq_of_ne h]
    exact (packedBasis_component_zero b _ k a' h).symm

theorem modelWithCoordinateBounds : modelWithCoordinateBoundsStatement.{u,v} := by
  intro t c
  obtain ⟨CE, hExtend⟩ := extendFrequency.{u,v} t c
  obtain ⟨CB, hBasis⟩ := Graded.basis.{u,v} 2 t c
  obtain ⟨CF, hForm⟩ := sumProductHeight (max CE CB) c
  obtain ⟨CD, hDiv⟩ := InvGrid.divisibility.{0,0,0,0} t t CB
  let CQ := max CD (CF + CB) + 1
  let CA := max CB CQ
  obtain ⟨CG, hAdapt⟩ := InvGrid.adaptedGrid.{0,0} t t CA
  let CU := max (CG + 1) (max CB CF)
  obtain ⟨CT, hUnit⟩ := InvUnit.existsUnitVector.{0,0} t t CU
  let C := max (max (max CE CB) CQ) (max CU CT)
  refine ⟨C, ?_⟩
  intro A hA N d M B l η ht hl hr hModel hInt ⟨e, a, ha, hη⟩
  obtain ⟨ηplus, hExtendEq, hExtendHeight⟩ :=
    hExtend A hA B a η hModel ha hInt hη
  have hbr : B.structureConstantsHeightAtMost (Q A c) := by
    obtain ⟨H, hH, hHQ, hB⟩ := hModel.2
    exact fun i j k => height_weaken (hB i j k) hHQ
  obtain ⟨L, hL, hLayers, _⟩ := Graded.ordinary (r := 2) M B A c hbr hModel.1
  have hLayers' : UsesOriginalLayers M.toFilteredLieGroup L := fun α _ =>
    SetLike.coe_injective ((hLayers α).trans
      (InvRankAlgebra.layer N t M.toFilteredLieGroup _).symm)
  obtain ⟨b, hb⟩ := hBasis B L A hA le_rfl hL
  let S : Set (Fin 2 → ℕ) := squareZeroSupport
  let R := taggedRealization b squareZeroSupport
  let P := TaggedRealization.group R
  let coord := TaggedRealization.coordinates R
  let hNil := TaggedRealization.nilpotent R
  let hBracket := TaggedRealization.bracket_mem R
  let a₀ := referenceBasis R b
  let D₀ := packedDim b S
  have hd₀ : ControlledCount A CB D₀ := (Nat.cast_le.mpr (Graded.packed_card b S)).trans hb.1
  let f : P.Algebra →ₗ[ℝ] ℝ :=
    ηplus.comp ((GradedSpec.evaluate L).comp
      ((supported L S).subtype.comp coord.symm.toLinearMap))
  have hfHeight (i : Fin D₀) : RationalEntryHeightAtMost (f (a₀ i)) (Q A CF) := by
    obtain ⟨j, rfl⟩ := (Fintype.equivFin (ComponentIndex b S)).surjective i
    change RationalEntryHeightAtMost (f (referenceBasis R b (Fintype.equivFin _ j))) _
    rw [reference_apply]
    change RationalEntryHeightAtMost
      (ηplus (GradedSpec.evaluate L (coord.symm (coord (Graded.packedBasis b S j))).val)) _
    rw [coord.symm_apply_apply]
    let z := GradedSpec.evaluate L (Graded.packedBasis b S j).val
    have hfz : ηplus z = ∑ k, B.basis.repr z k * ηplus (B.basis k) := by
      conv_lhs => rw [← B.basis.sum_repr z]
      simp only [map_sum, map_smul, smul_eq_mul]
    change RationalEntryHeightAtMost (ηplus z) _
    rw [hfz]
    exact hForm A hA d hModel.1 _ _
      (fun k => height_weaken (Graded.packed_eval_height B b hb S j k)
        (Q_mono hA (le_max_right _ _)))
      (fun k => height_weaken (hExtendHeight k) (Q_mono hA (le_max_left _ _)))
  obtain ⟨q₁, hq₁, hQ₁, hqZ⟩ := clearCoordinates hA hd₀ (fun i => f (a₀ i)) hfHeight
  have hRef := reference_height R b B hA hb
  let T : Fin 0 → LatticeTarget (N := P) t := Fin.elim0
  have hzero : ControlledCount A CB 0 := by simp [ControlledCount, power]; positivity
  obtain ⟨q₀, hq₀, hQ₀, hDiv'⟩ :=
    hDiv A hA P D₀ 0 a₀ T hNil hd₀ hzero hRef (fun j => j.elim0)
  let q := q₀ * q₁
  have hq : 0 < q := Nat.mul_pos hq₀ hq₁
  have hqQ : (q : ℝ) ≤ Q A CQ := by
    rw [show (q : ℝ) = (q₀ : ℝ) * q₁ by simp [q]]
    exact (mul_le_mul hQ₀ hQ₁ (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans (Q_mul_le hA _ _)
  obtain ⟨Γ, hΓ, _⟩ := hDiv' q hq (dvd_mul_right _ _)
  have hQCA := Q_mono hA (le_max_left CB CQ)
  obtain ⟨Y, BY, hY, hYlayers, hBY, _, hWB⟩ := hAdapt A hA P D₀ a₀ (TaggedRealization.ordinary R) q Γ
    hNil (count_weaken hA (le_max_left _ _) hd₀) hq (hqQ.trans (Q_mono hA (le_max_right _ _)))
    (fun i j k => height_weaken (hRef i j k) hQCA)
    (rational_reference_filtration R b (one_le_Q hA CA)) hΓ
  obtain ⟨F, hF⟩ := Graded.realizedMultifiltration S coord hBracket
  have hYord (i : ℕ) (x : supported L S) :
      coord x ∈ Y.lieLayer i ↔ x.val ∈ ordinaryTail L i := by
    change P.exp (coord x) ∈ Y.layer i ↔ _
    rw [hYlayers i]
    exact TaggedRealization.ordinary_mem R i x
  let G : GridModel b q S :=
    ⟨P, Y, D₀, BY, F, coord, hBracket,
      fun x => by
        rw [hY]
        change P.exp (coord x) ∈ (Γ : Set P.G) ↔ _
        rw [hΓ, reference_group_grid],
      hYord, hF⟩
  let U := lieLayerSpace Y.toFilteredLieGroup t
  let ξ := f.comp U.subtype
  have hξ : InvPolySpec.IntegralFrequency Y ξ := by
    intro x hx
    apply integralOnGrid a₀ f (q := q) _ hΓ (x : P.Algebra) (by simpa [hY] using hx)
    intro i
    obtain ⟨z, hz⟩ := hqZ i
    refine ⟨(q₀ : ℤ) * z, ?_⟩
    simp [q, Nat.cast_mul, mul_assoc, hz]
  have hModelY : ControlledModel BY A CU := by
    obtain ⟨hM, hQM, hMQ⟩ := ceil_Q hA CG
    refine ⟨count_weaken hA (by dsimp [CU]; omega) hd₀, ⌈Q A CG⌉₊, hM,
      hMQ.trans (Q_mono hA (le_max_left _ _)), fun i j k => height_weaken (hBY i j k) hQM⟩
  let I : Set (Fin D₀) :=
    {j | max 1 t ≤ InvPolySpec.totalDegree
      (index ((Fintype.equivFin (ComponentIndex b S)).symm j).1.val)}
  have hU : U = Submodule.span ℝ (a₀ '' I) := by
    calc
      U = ((ordinaryTail L t).comap (supported L S).subtype).map coord.toLinearMap := by
        ext z
        obtain ⟨x, rfl⟩ := coord.surjective z
        rw [Submodule.mem_map_equiv, coord.symm_apply_apply]
        change coord x ∈ U ↔ x.val ∈ ordinaryTail L t
        rw [← SetLike.mem_coe, InvRankAlgebra.layer P t Y.toFilteredLieGroup t]
        exact hYord t x
      _ = _ := reference_support_span R b {a | max 1 t ≤ InvPolySpec.totalDegree a}
  let := Module.Finite.of_basis a₀
  obtain ⟨g, hg, hs, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (a₀ '' I)
  let aU := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (hs.trans hU.symm))
  have haU j : (aU j : P.Algebra) = g j := by simp [aU]
  have heU : ControlledCount A CU (Module.finrank ℝ (Submodule.span ℝ (a₀ '' I))) := by
    have hle : Module.finrank ℝ (Submodule.span ℝ (a₀ '' I)) ≤ D₀ := by
      calc
        _ ≤ Module.finrank ℝ P.Algebra := Submodule.finrank_le _
        _ = D₀ := by rw [Module.finrank_eq_card_basis a₀, Fintype.card_fin]
    exact (Nat.cast_le.mpr hle).trans (count_weaken hA (by dsimp [CU]; omega) hd₀)
  have haU' : ControlledCentralBasis BY A CU aU := by
    refine ⟨heU, ?_, ?_⟩
    · intro i j
      rw [haU]
      obtain ⟨k, _, hk⟩ := hg i
      rw [← hk]
      exact height_weaken (hWB k j) (Q_mono hA (by dsimp [CU]; omega))
    · intro z x
      have h := (InvRankAlgebra.lastSpaces P t Y.toFilteredLieGroup).2.2 1
        (by decide)
      apply h.2.2 _ _ x
      rw [(InvRankAlgebra.lastSpaces P t Y.toFilteredLieGroup).1]
      exact z.property
  have hξB j : |ξ (aU j)| ≤ Q A CU := by
    change |f (aU j : P.Algebra)| ≤ _
    rw [haU]
    obtain ⟨k, _, hk⟩ := hg j
    rw [← hk]
    exact (abs_le_of_height (hfHeight k)).trans (Q_mono hA (by dsimp [CU]; omega))
  obtain ⟨m, Θ, hΘ, huΘ, hvΘ⟩ :=
    hUnit A hA P D₀ _ Y BY U aU ξ hNil hModelY haU' hξ hξB
  have hbC : IsControlledBasis b B A C := by
    have hBC : CB ≤ C := by dsimp [C]; omega
    exact ⟨count_weaken hA hBC hb.1,
      fun i j k => height_weaken (hb.2.1 i j k) (Q_mono hA hBC),
      fun i j k p q r h => height_weaken (hb.2.2 i j k p q r h) (Q_mono hA hBC)⟩
  refine ⟨ηplus, L, b, q, G, ξ, m, Θ, hExtendEq, fun j =>
    height_weaken (hExtendHeight j) (Q_mono hA (by dsimp [C]; omega)),
    hLayers', hbC, hq, hqQ.trans (Q_mono hA (by dsimp [C]; omega)),
    ?_, fun _ => rfl, hξ, ?_, huΘ, hvΘ, ?_⟩
  · obtain ⟨hn, H, hH, hHQ, hH'⟩ := hModelY
    have hCU : CU ≤ C := by dsimp [C]; omega
    exact ⟨count_weaken hA hCU hn, H, hH, hHQ.trans (Q_mono hA hCU), hH'⟩
  · have hCT : CT ≤ C := by dsimp [C]; omega
    have hQ := Q_mono hA hCT
    obtain ⟨hs, hlo, hsn, hln, hbnd, hsup, hlip⟩ := hΘ.2
    exact ⟨hΘ.1.trans hQ, hs, hlo, hsn, hln, hbnd.trans hQ, hsup, hlip⟩
  · intro a ha i j
    let k : ComponentIndex b S := ⟨⟨a, ha⟩, i⟩
    change RationalEntryHeightAtMost (BY.basis.repr
      (coord (componentBasisVector b a ha i)) j) (Q A C)
    rw [componentBasisVector_eq_packedBasis b a ha i]
    have hk := reference_apply R b k
    change a₀ (Fintype.equivFin _ k) = coord (Graded.packedBasis b S k) at hk
    rw [← hk]
    exact height_weaken (hWB (Fintype.equivFin _ k) j) (Q_mono hA (by dsimp [C, CU]; omega))

theorem model : modelStatement.{u,v} := by
  intro t c
  obtain ⟨C, hC⟩ := modelWithCoordinateBounds.{u,v} t c
  refine ⟨C, fun A hA N d M B l η ht hl hr hModel hInt hη => ?_⟩
  obtain ⟨ηplus, L, b, q, G, ξ, m, Θ, hExt, hHeight, hLayers, hb, hq, hqQ, hG,
    hFreq, hIntegral, hObs, hUnit, hVertical, _⟩ :=
    hC A hA N d M B l η ht hl hr hModel hInt hη
  exact ⟨ηplus, L, b, q, G, ξ, m, Θ, hExt, hHeight, hLayers, hb, hq, hqQ, hG,
    hFreq, hIntegral, hObs, hUnit, hVertical⟩

end

end LocalUniformity.InvTags
