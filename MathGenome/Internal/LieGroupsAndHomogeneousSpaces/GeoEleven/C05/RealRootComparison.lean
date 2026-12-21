import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.RealRootComparison
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealRootSpace
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.C05.RealRootComparison

open Specs.GeoEleven.C05.RealRootComparison
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.CharacterDefs
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace
open LieAlgebrasAndRepresentations (killingCoroot killingCoroot_pairing rootForm_self_ne_zero)
open LieAlgebrasAndRepresentations.RealForms (tensorRe tensorIm tensor_decomposition)

open private scalarExtension_injective from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

noncomputable section

section Cartan

variable {D : Type*} [LieRing D] [LieAlgebra ℝ D]
variable (C : LieSubalgebra ℝ D)

private theorem cartanPoint_coe (z : ℂ) (a : C) :
    (cartanPoint C z a : space D) = z ⊗ₜ[ℝ] (a : D) := rfl

private theorem cartanPoint_I (a : C) :
    cartanPoint C Complex.I a = Complex.I • cartanPoint C 1 a := by
  apply Subtype.ext
  simp [cartanPoint_coe, TensorProduct.smul_tmul', smul_eq_mul]

private theorem cartanPoint_decomposition (x : complexSubalgebra C) :
    ∃ a b : C, x = cartanPoint C 1 a + cartanPoint C Complex.I b := by
  obtain ⟨w, hw⟩ := x.property
  refine ⟨tensorRe C w, tensorIm C w, Subtype.ext ?_⟩
  change (x : space D) = map C.incl (1 ⊗ₜ[ℝ] tensorRe C w) +
    map C.incl (Complex.I ⊗ₜ[ℝ] tensorIm C w)
  rw [← map_add, tensor_decomposition]
  exact hw.symm

private theorem conjugation_eq_neg_of_mem_imaginaryCartan
    {x : complexSubalgebra C} (hx : x ∈ imaginaryCartan C) :
    Specs.GeoEleven.C05.Complexification.conjugation D (x : space D) = -(x : space D) := by
  obtain ⟨a, rfl⟩ := hx
  rw [cartanPoint_coe]
  change GeoEleven.Complexification.conjugation D (Complex.I ⊗ₜ[ℝ] (a : D)) = _
  simp [TensorProduct.neg_tmul]

variable [FiniteDimensional ℂ (space D)]

/-- Roots separate the complex Cartan. Their imaginary values on the compact
Cartan and real values on the coroot span determine the latter uniquely. -/
private theorem realCartan_eq_imaginaryCartan
    (d : Realization (complexSubalgebra C))
    (hImag : ∀ α ∈ rootSet_value (complexSubalgebra C), ∀ a : C,
      (α (cartanPoint C 1 a)).re = 0) :
    realCartan (complexSubalgebra C) = imaginaryCartan C := by
  let H := complexSubalgebra C
  have separates (x : H) (hx : ∀ α ∈ rootSet_value H, α x = 0) : x = 0 := by
    apply Module.eval_apply_injective ℂ
    rw [map_zero]
    apply LinearMap.ext_on d.roots_span
    exact hx
  have realOnImaginary (α : Module.Dual ℂ H) (hα : α ∈ rootSet_value H)
      (a : C) : (α (cartanPoint C Complex.I a)).im = 0 := by
    rw [cartanPoint_I, map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      hImag α hα a]
    simp
  have realOnSpan (α : Module.Dual ℂ H) (hα : α ∈ rootSet_value H)
      (x : realCartan H) : (α x).im = 0 := by
    rw [d.roots_restrict_real α hα x, Complex.ofReal_im]
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, h⟩ := cartanPoint_decomposition C x
    have ha : cartanPoint C 1 a = 0 := by
      apply separates
      intro α hα
      have he := realOnSpan α hα ⟨x, hx⟩
      change (α x).im = 0 at he
      rw [h, map_add, Complex.add_im, realOnImaginary α hα b, add_zero] at he
      apply Complex.ext
      · simpa using hImag α hα a
      · simpa using he
    exact ⟨b, by simpa only [ha, zero_add] using h.symm⟩
  · rintro x ⟨a, rfl⟩
    obtain ⟨⟨u, v⟩, huv⟩ := d.cartan_sum.surjective (cartanPoint C Complex.I a)
    change (u : H) + Complex.I • (v : H) = cartanPoint C Complex.I a at huv
    have hv : (v : H) = 0 := by
      apply separates
      intro α hα
      have he := congrArg (fun w : H => (α w).im) huv
      rw [map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, realOnSpan α hα u, realOnImaginary α hα a] at he
      have hre : (α v).re = 0 := by simpa using he
      apply Complex.ext
      · simpa using hre
      · simpa using realOnSpan α hα v
    rw [hv, smul_zero, add_zero] at huv
    exact huv ▸ u.property

end Cartan

set_option backward.isDefEq.respectTransparency false in
theorem realRootComparison : realRootComparisonType := by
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
  obtain ⟨A, hA, _, atlas, _, _, e, _, core, ρ, _, i, hi, r, hr, _, _, _, _⟩ :=
    CompactRootSpaces.compactRootSpaces (E := E) T hT
  obtain ⟨A', hA', _, _, _, _, hmax, _⟩ := AdjointWeights.adjointWeights (E := E) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  obtain ⟨_, _, _, _, _, _, _, hss⟩ :=
    CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  let C := A.comap D.incl
  let H := complexSubalgebra C
  let d : Realization H :=
    LieAlgebrasAndRepresentations.RealRootSpace.realization_of_maximalToral hss H hmax
  let F : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace F T := atlas
  have hImag (α : Module.Dual ℂ H) (hα : α ∈ rootSet_value H) (a : C) :
      (α (cartanPoint C 1 a)).re = 0 := by
    obtain ⟨χ, hχ⟩ := r.surjective ⟨α, hα⟩
    have hαχ : (r χ : Module.Dual ℂ H) = α := congrArg Subtype.val hχ
    let aT : A := ⟨((a : D) : L), a.property⟩
    have hi' : i (cartanPoint C 1 a) = (1 : ℂ) ⊗ₜ[ℝ] aT :=
      scalarExtension_injective A.incl Subtype.val_injective ((hi _).trans rfl)
    have hval : α (cartanPoint C 1 a) = characterDifferentialValue χ.val (e.symm aT) := calc
      _ = (r χ : Module.Dual ℂ H) (cartanPoint C 1 a) :=
        congrArg (fun β : Module.Dual ℂ H => β (cartanPoint C 1 a)) hαχ.symm
      _ = (complexCharacterDifferentialValue χ.val)
          ((e.symm.toLinearMap.baseChange ℂ) (i (cartanPoint C 1 a))) :=
        LinearMap.congr_fun (hr χ) _
      _ = (complexCharacterDifferentialValue χ.val) ((1 : ℂ) ⊗ₜ[ℝ] e.symm aT) :=
        congrArg (fun w : space A =>
          (complexCharacterDifferentialValue χ.val) ((e.symm.toLinearMap.baseChange ℂ) w)) hi'
      _ = _ := (GeoEleven.complexCharacterDifferential_tmul χ.val 1 (e.symm aT)).trans (one_mul _)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
      (GeoEleven.characterDifferential_mem χ.val (e.symm aT))
    exact (congrArg Complex.re (hval.trans hk.symm)).trans (by simp [Complex.real_smul])
  have hCartan := realCartan_eq_imaginaryCartan C d hImag
  refine ⟨A, hA, d, hCartan, ?_, ?_⟩
  · intro α hα
    let h : H := coroot_value H α
    have hh : h ∈ realCartan H := Submodule.subset_span ⟨α, hα, rfl⟩
    have htwo : α h = 2 := by
      change α (killingCoroot H α) = 2
      rw [killingCoroot_pairing hss H hmax, mul_div_cancel_right₀ _ (rootForm_self_ne_zero hss H hmax α hα)]
    have hn : (⟨h, hh⟩ : realCartan H) ≠ 0 := by
      intro hz
      have hh0 : h = 0 := congrArg Subtype.val hz
      rw [hh0, map_zero] at htwo
      norm_num at htwo
    refine ⟨conjugation_eq_neg_of_mem_imaginaryCartan C (hCartan ▸ hh),
      d.killing_positive ⟨h, hh⟩ hn, htwo, ?_⟩
    intro x
    have he := d.extension_formula x ⟨h, hh⟩ 0
    simp only [Submodule.coe_zero, smul_zero, add_zero, map_zero, Complex.ofReal_zero, mul_zero] at he
    exact Complex.ofReal_injective (he.symm.trans (d.coroot_evaluation x α hα))
  · intro hz
    change rootSet_value H = ∅ at hz
    have hb : realCartan H = ⊥ := by
      simp only [realCartan, hz, Set.image_empty, Submodule.span_empty]
    have he : realRoots H = ∅ := by simp only [realRoots, hz, Set.image_empty]
    have hi0 : imaginaryCartan C = ⊥ := hCartan.symm.trans hb
    refine ⟨he, hi0, ?_⟩
    rw [hi0]
    infer_instance

end

end GeoEleven.C05.RealRootComparison
