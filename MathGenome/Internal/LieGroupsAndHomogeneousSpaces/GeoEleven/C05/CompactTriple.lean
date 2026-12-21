import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactTriple
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.RealRootComparison
import Mathlib.Analysis.Real.Sqrt

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.CompactTriple

open Specs.GeoEleven.C05.CompactTriple
open Specs.GeoEleven.CharacterDefs (SmoothCharacterValue characterWeightSpaceValue characterHomValue)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.GeoEleven.C05.Complexification (space)

local notation "coefficientConjugation" => Specs.GeoEleven.C05.Complexification.conjugation
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (imaginaryCartan)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace
open LieAlgebrasAndRepresentations (mem_rootSpace IsSemisimple IsMaximalToral
  killingCoroot tAlpha tAlpha_pairing rootForm opposite_root_bracket killingForm_symmetric)
open LieAlgebrasAndRepresentations.RealForms (tensorRe tensorIm tensor_decomposition)

open private conjugation_eq_neg_of_mem_imaginaryCartan from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.RealRootComparison

noncomputable section

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D]

/-- The Killing form on a vector and its compact conjugate is the sum of
the real Killing squares of its real and imaginary parts. -/
private theorem killing_conjugation_negative [FiniteDimensional ℝ D]
    (hD : ∀ a : D, a ≠ 0 → killingForm ℝ D a a < 0)
    {x : space D} (hx : x ≠ 0) :
    ∃ b : ℝ, b < 0 ∧ killingForm ℂ (space D) x (coefficientConjugation D x) = (b : ℂ) := by
  let a := tensorRe D x
  let b := tensorIm D x
  have hx' : (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b = x := tensor_decomposition D x
  have nonpos (y : D) : killingForm ℝ D y y ≤ 0 := by
    by_cases hy : y = 0
    · simp [hy]
    · exact (hD y hy).le
  refine ⟨killingForm ℝ D a a + killingForm ℝ D b b, ?_, ?_⟩
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hx
        simpa [ha, hb] using hx'.symm
      exact add_neg_of_nonpos_of_neg (nonpos a) (hD b hb)
    · exact add_neg_of_neg_of_nonpos (hD a ha) (nonpos b)
  · have hBase : killingForm ℂ (space D) = (killingForm ℝ D).baseChange ℂ :=
      GeoEleven.Complexification.killingForm_baseChange D
    rw [← hx']
    have hconj : coefficientConjugation D ((1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b) =
        (1 : ℂ) ⊗ₜ[ℝ] a + (-Complex.I) ⊗ₜ[ℝ] b := by
      change GeoEleven.Complexification.conjugation D _ = _
      simp
    rw [hconj, hBase]
    simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul,
      one_mul, mul_one, Complex.real_smul, mul_neg, Complex.I_mul_I, neg_neg, Complex.ofReal_add]
    have hsym : killingForm ℝ D b a = killingForm ℝ D a b := killingForm_symmetric ℝ D b a
    rw [hsym]
    ring

variable [FiniteDimensional ℂ (space D)]

private theorem conjugation_mem_opposite {C : LieSubalgebra ℝ D}
    (d : Realization (complexSubalgebra C))
    (hCartan : realCartan (complexSubalgebra C) = imaginaryCartan C)
    {α : Module.Dual ℂ (complexSubalgebra C)} (hα : α ∈ rootSet_value (complexSubalgebra C))
    (x : space D) :
    coefficientConjugation D x ∈ rootSpace_value (complexSubalgebra C) (-α) ↔
      x ∈ rootSpace_value (complexSubalgebra C) α := by
  let H := complexSubalgebra C
  let τ := coefficientConjugation D
  have hτ (u : realCartan H) : τ ((u : H) : space D) = -((u : H) : space D) :=
    conjugation_eq_neg_of_mem_imaginaryCartan C (hCartan ▸ u.property)
  have hreal (u : realCartan H) : star (α (u : H)) = α (u : H) := by
    rw [d.roots_restrict_real α hα u]
    simp
  have oneWay (β : Module.Dual ℂ H)
      (hβ : ∀ u : realCartan H, star (β (u : H)) = β (u : H))
      (y : space D) (hy : y ∈ rootSpace_value H β) :
      τ y ∈ rootSpace_value H (-β) := by
    apply (mem_rootSpace H (-β) (τ y)).mpr
    have eig (u : realCartan H) :
        ⁅((u : H) : space D), τ y⁆ = (-β) (u : H) • τ y := by
      have he := congrArg τ ((mem_rootSpace H β y).mp hy (u : H))
      change coefficientConjugation D _ = coefficientConjugation D _ at he
      rw [(coefficientConjugation D).map_lie, show coefficientConjugation D ((u : H) : space D) = _ from hτ u, neg_lie,
        show coefficientConjugation D (β (u : H) • y) = star (β (u : H)) • τ y from
          GeoEleven.Complexification.conjugation_smul D _ _, hβ] at he
      rw [LinearMap.neg_apply, neg_smul, ← he, neg_neg]
    intro h
    obtain ⟨⟨u, v⟩, huv⟩ := d.cartan_sum.surjective h
    change (u : H) + Complex.I • (v : H) = h at huv
    rw [← huv]
    change ⁅((u : H) : space D) + Complex.I • ((v : H) : space D), τ y⁆ = _
    rw [add_lie, smul_lie Complex.I ((v : H) : space D) (τ y), eig u, eig v,
      map_add, map_smul, add_smul, smul_assoc]
  constructor
  · intro hx
    have hn (u : realCartan H) : star ((-α) (u : H)) = (-α) (u : H) := by
      simpa only [LinearMap.neg_apply, star_neg, neg_inj] using hreal u
    have h := oneWay (-α) hn (τ x) hx
    simpa only [neg_neg, show τ (τ x) = x from
      GeoEleven.Complexification.conjugation_involutive D x] using h
  · exact oneWay α hreal x

/-- The scalar can be chosen real and positive because the two Killing
values have opposite signs. -/
private theorem normalize (H : LieSubalgebra ℂ (space D))
    (hss : IsSemisimple ℂ (space D)) (hmax : IsMaximalToral H)
    (α : Module.Dual ℂ H) (x : space D)
    (hx : x ∈ rootSpace_value H α) (hx0 : x ≠ 0)
    (hop : ∀ y : space D, coefficientConjugation D y ∈ rootSpace_value H (-α) ↔ y ∈ rootSpace_value H α)
    (htwo : α (coroot_value H α) = 2)
    {p b : ℝ} (hp : 0 < p) (hb : b < 0)
    (hP : killingForm ℂ (space D) (coroot_value H α : space D) (coroot_value H α : space D) =
      (p : ℂ))
    (hB : killingForm ℂ (space D) x (coefficientConjugation D x) = (b : ℂ)) :
    ∃ c : ℝ, 0 < c ∧
      let u := (c : ℂ) • x
      let v := -coefficientConjugation D u
      u ≠ 0 ∧ u ∈ rootSpace_value H α ∧ v ∈ rootSpace_value H (-α) ∧
      ⁅(coroot_value H α : space D), u⁆ = (2 : ℂ) • u ∧
      ⁅(coroot_value H α : space D), v⁆ = (-2 : ℂ) • v ∧
      ⁅u, v⁆ = (coroot_value H α : space D) ∧ coefficientConjugation D v = -u := by
  let τ := coefficientConjugation D
  let B := killingForm ℂ (space D)
  let h := coroot_value H α
  change α h = 2 at htwo
  let c := Real.sqrt (p / (-2 * b))
  have hden : 0 < -2 * b := mul_pos_of_neg_of_neg (by norm_num) hb
  have hratio := div_pos hp hden
  have hc : 0 < c := Real.sqrt_pos.2 hratio
  have hcSq : c ^ 2 = p / (-2 * b) := Real.sq_sqrt hratio.le
  let u := (c : ℂ) • x
  let v := -τ u
  have hu : u ∈ rootSpace_value H α := (rootSpace_value H α).smul_mem _ hx
  have hv : v ∈ rootSpace_value H (-α) := (rootSpace_value H (-α)).neg_mem ((hop u).mpr hu)
  have hcor : (h : space D) = (2 / rootForm H α α) • (tAlpha H α : space D) := rfl
  have hh : B (h : space D) (h : space D) = (2 / rootForm H α α) * 2 := calc
    _ = B ((2 / rootForm H α α) • (tAlpha H α : space D)) (h : space D) :=
      congrArg (fun y => B y (h : space D)) hcor
    _ = _ := by
      change killingForm ℂ (space D) _ _ = _
      have hpair : killingForm ℂ (space D) (tAlpha H α : space D) (h : space D) = α h :=
        tAlpha_pairing hss H hmax α h
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair, htwo]
  have huv : B u v = (p : ℂ) / 2 := by
    have hv' : v = -((c : ℂ) • τ x) := by
      change -coefficientConjugation D ((c : ℂ) • x) = _
      rw [show coefficientConjugation D ((c : ℂ) • x) = star (c : ℂ) • τ x from
        GeoEleven.Complexification.conjugation_smul D _ _]
      simp
    change B ((c : ℂ) • x) v = _
    rw [hv']
    dsimp only [B]
    rw [map_smul, LinearMap.smul_apply, map_neg, map_smul, hB]
    simp only [smul_eq_mul]
    have hcEq : -(c * (c * b)) = p / 2 := by
      have hs := (eq_div_iff hden.ne').mp hcSq
      nlinarith only [hs]
    exact_mod_cast (show c * -(c * b) = p / 2 by linarith [hcEq])
  have huv' : B u v = 2 / rootForm H α α := by
    rw [huv]
    apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    exact hP.symm.trans hh
  refine ⟨c, hc, smul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hx0, hu, hv, ?_, ?_, ?_, ?_⟩
  · simpa only [htwo] using (mem_rootSpace H α u).mp hu h
  · simpa only [LinearMap.neg_apply, htwo] using (mem_rootSpace H (-α) v).mp hv h
  · exact (opposite_root_bracket hss H hmax α u v hu hv).trans (by change B u v • _ = _; rw [huv', ← hcor])
  · change coefficientConjugation D (-coefficientConjugation D u) = -u
    rw [map_neg, show coefficientConjugation D (coefficientConjugation D u) = u from
      GeoEleven.Complexification.conjugation_involutive D u]

/-- An adjoint action extended from a real representation intertwines
coefficient conjugation, which sends circle eigenvalues to their inverses. -/
private theorem conjugation_mem_oppositeWeight {L M T : Type*}
    [LieRing L] [LieAlgebra ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [Group T] [TopologicalSpace T] [ChartedSpace M T]
    (ρ : T →* (space L →ₗ[ℂ] space L)) (f : T → L → L)
    (hρ : ∀ (t : T) (z : ℂ) (a : L), ρ t (z ⊗ₜ[ℝ] a) = z ⊗ₜ[ℝ] f t a)
    (χ : SmoothCharacterValue M T) (y : space L) :
    coefficientConjugation L y ∈ characterWeightSpaceValue ρ (-χ) ↔
      y ∈ characterWeightSpaceValue ρ χ := by
  let τ := coefficientConjugation L
  have commute (t : T) (w : space L) : ρ t (τ w) = τ (ρ t w) := by
    induction w using TensorProduct.inductionOn with
    | tmul z a =>
      have ht (z : ℂ) (a : L) : τ (z ⊗ₜ[ℝ] a) = (star z) ⊗ₜ[ℝ] a :=
        GeoEleven.Complexification.conjugation_tmul L z a
      rw [ht, hρ, hρ, ht]
    | add w v hw hv => simp only [map_add, hw, hv]
  have oneWay (ψ : SmoothCharacterValue M T) (w : space L)
      (hw : w ∈ characterWeightSpaceValue ρ ψ) :
      τ w ∈ characterWeightSpaceValue ρ (-ψ) := by
    change ∀ t, ρ t (τ w) = _ at ⊢
    intro t
    have he : ρ t w = (characterHomValue ψ t : ℂ) • w := hw t
    rw [commute, he, show τ ((characterHomValue ψ t : ℂ) • w) =
      star (characterHomValue ψ t : ℂ) • τ w from
        GeoEleven.Complexification.conjugation_smul L _ _]
    change star (characterHomValue ψ t : ℂ) • τ w =
      (((characterHomValue ψ t)⁻¹ : Circle) : ℂ) • τ w
    rw [Circle.coe_inv_eq_conj]
    rfl
  constructor
  · intro hy
    simpa only [show τ (τ y) = y from GeoEleven.Complexification.conjugation_involutive L y,
      neg_neg] using oneWay (-χ) (τ y) hy
  · exact oneWay χ y

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactTriple : compactTripleType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  obtain ⟨A, hA, _, atlas, grp, emb, e, he, core, ρ, hρ, i, hi, r, hr, _, hw, _, _⟩ :=
    CompactRootSpaces.compactRootSpaces (E := E) T hT
  obtain ⟨A', hA', _, _, _, _, hmax, _⟩ := AdjointWeights.adjointWeights (E := E) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  obtain ⟨A', hA', d, hCartan, hCoroot, _⟩ := RealRootComparison.realRootComparison (E := E) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  obtain ⟨_, _, _, _, _, hD, _, hss⟩ :=
    CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  letI : ChartedSpace A.toSubmodule T := atlas
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  refine ⟨A, hA, atlas, grp, emb, e, he, core, ρ, hρ, i, hi, r, hr, hw, ?_, hCartan, ?_⟩
  · exact conjugation_mem_oppositeWeight (unitaryToRepresentation ρ)
      (fun t => Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (t : G)) hρ
  intro χ
  let H := complexSubalgebra (A.comap D.incl)
  let α := (r χ).val
  let h := coroot_value H α
  have hα : α ∈ rootSet_value H := (r χ).property
  obtain ⟨hτ, hp, htwo, _⟩ := hCoroot α hα
  have hop := conjugation_mem_opposite d hCartan hα
  have hh : h ∈ realCartan H := Submodule.subset_span ⟨α, hα, rfl⟩
  let q : realCartan H := ⟨h, hh⟩
  let p := realKilling H q q
  have hP : killingForm ℂ (space D) (h : space D) (h : space D) = (p : ℂ) :=
    d.killing_restrict_real q q
  have hp' : 0 < p := by
    change 0 < (killingForm ℂ (space D) (h : space D) (h : space D)).re at hp
    simpa only [hP, Complex.ofReal_re] using hp
  refine ⟨htwo, hτ, ⟨p, hp', hP⟩, hop, ?_⟩
  intro x hx hx0
  obtain ⟨b, hb, hB⟩ := killing_conjugation_negative hD hx0
  exact ⟨⟨b, hb, hB⟩, normalize H hss hmax α x hx hx0 hop htwo hp' hb hP hB⟩

end

end GeoEleven.C05.CompactTriple
