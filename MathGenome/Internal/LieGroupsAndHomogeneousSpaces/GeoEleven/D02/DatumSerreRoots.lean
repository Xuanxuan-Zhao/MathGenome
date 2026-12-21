import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSerreRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SerreCartan
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealRootSpace
import Mathlib.Tactic.Ring

noncomputable section

namespace GeoEleven.D02.DatumSerreRoots

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs DatumSerreAlgebraSpecs
open SerreCartanSpecs DatumSerreRootsSpecs
open LieAlgebrasAndRepresentations.Serre
open _root_.Specs.LieAlgebrasAndRepresentations.RootDecomposition

universe u

/-- If two normalized reflections preserve a finite set, they agree on every
member: the composite would otherwise generate an infinite arithmetic progression. -/
private theorem reflection_pairing_eq {V : Type u} [AddCommGroup V] [Module ℂ V]
    {R : Set (Module.Dual ℂ V)} (hR : R.Finite) {a : Module.Dual ℂ V}
    (ha : a ≠ 0) {v w : V} (hv : a v = 2) (hw : a w = 2)
    (h₁ : ∀ b ∈ R, b - b v • a ∈ R) (h₂ : ∀ b ∈ R, b - b w • a ∈ R)
    {b : Module.Dual ℂ V} (hb : b ∈ R) : b v = b w := by
  by_contra hne
  let c := b v - b w
  have hc : c ≠ 0 := sub_ne_zero.mpr hne
  let t (n : ℕ) : Module.Dual ℂ V := b + ((n : ℂ) * c) • a
  have ht : ∀ n, t n ∈ R := by
    intro n
    induction n with
    | zero => simpa [t] using hb
    | succ n ih =>
      have hmem := h₂ _ (h₁ _ ih)
      convert hmem using 1
      ext z
      simp only [t, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, Nat.cast_succ, hv, hw, c]
      ring
  have hinj : Function.Injective t := by
    intro m n hmn
    obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
      by_contra! hz
      exact ha (LinearMap.ext fun z => hz z)
    have he := LinearMap.congr_fun hmn z
    simp only [t, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    exact_mod_cast (mul_right_cancel₀ hc (mul_right_cancel₀ hz (add_left_cancel he)))
  exact (Set.infinite_range_of_injective hinj).not_finite
    (hR.subset (Set.range_subset_iff.mpr ht))

private theorem restrictRoot_corootVector {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    (D : IntegralRootDatum Λ) (α β : D.roots) :
    restrictRoot D.coroots β.val (corootVector D α) = (β.val (D.pairing α).val : ℝ) :=
  realRoot_toReal β.val (D.pairing α).val

open LieAlgebrasAndRepresentations in
private theorem datum_reflection {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    (D : IntegralRootDatum Λ) (α : D.roots) :
    restrictRoot D.coroots α.val (corootVector D α) = 2 ∧
    ∀ β : D.roots, ∃ γ : D.roots,
      restrictRoot D.coroots γ.val =
        restrictRoot D.coroots β.val -
          (restrictRoot D.coroots β.val (corootVector D α)) • restrictRoot D.coroots α.val := by
  let E := Module.Dual ℝ (corootSpan D.coroots)
  obtain ⟨metric, hR, hpair⟩ := D.euclidean
  let : InnerProductSpace.Core ℝ E := metric
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ E)
  let a : E := restrictRoot D.coroots α.val
  have ha : a ∈ restrictedRoots D.roots D.coroots := ⟨α.val, α.property, rfl⟩
  have hn : inner ℝ a a ≠ 0 := by
    intro hz
    exact hR.nonzero _ ha (inner_self_eq_zero.mp hz)
  constructor
  · rw [restrictRoot_corootVector, hpair α α]
    change 2 * inner ℝ a a / inner ℝ a a = 2
    exact mul_div_cancel_right₀ _ hn
  · intro β
    have hb : restrictRoot D.coroots β.val ∈ restrictedRoots D.roots D.coroots :=
      ⟨β.val, β.property, rfl⟩
    obtain ⟨γ, hγ, he⟩ := hR.reflection_mem _ ha _ hb
    refine ⟨⟨γ, hγ⟩, ?_⟩
    rw [restrictRoot_corootVector, hpair α β]
    exact he

open private rootSet_spans rootSet_separates from
  MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealRootSpace

theorem coroot_correspondence : corootCorrespondenceType.{u} := by
  classical
  intro Λ _ _ D x
  let A := cartanMatrixValue D x
  let H := cartanValue D x
  have hfin : Module.Finite ℂ (Algebra A) := (DatumSerreAlgebra.finite_type D x).1
  let : Module.Finite ℂ (Algebra A) := hfin
  obtain ⟨b, hb, e, he, _⟩ := SerreCartan.root_correspondence D x
  obtain ⟨_, ⟨d, hd⟩, _⟩ := simple_bases D x
  let F : corootSpan D.coroots →ₗ[ℝ] H := d.constr ℝ b
  have hF (i : Simple D x) : F (d i) = b i := d.constr_basis ℝ b i
  have hcoord (i : Simple D x) (y : corootSpan D.coroots) :
      (b.repr (F y) i).re = d.repr y i := by
    let p : H →ₗ[ℝ] ℝ := Complex.reLm.comp ((b.coord i).restrictScalars ℝ)
    have hp : p.comp F = d.coord i := by
      apply d.ext
      intro j
      change (b.repr (F (d j)) i).re = d.repr (d j) i
      rw [hF]
      by_cases hij : j = i <;> simp [hij]
    exact LinearMap.congr_fun hp y
  have hF_inj : Function.Injective F := by
    intro y z hyz
    apply d.repr.injective
    ext i
    rw [← hcoord, ← hcoord, hyz]
  have hF_span : Submodule.span ℂ (Set.range F) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨d i, hF i⟩
  have hroot (β : D.roots) (y : corootSpan D.coroots) :
      (e β).val (F y) = (restrictRoot D.coroots β.val y : ℂ) := by
    have hl : ((e β).val.restrictScalars ℝ).comp F =
        Complex.ofRealLI.toLinearMap.comp (restrictRoot D.coroots β.val) := by
      apply d.ext
      intro i
      change (e β).val (F (d i)) = (restrictRoot D.coroots β.val (d i) : ℂ)
      rw [hF, he, hd, restrictRoot_corootVector, Complex.ofReal_intCast]
      rfl
    exact LinearMap.congr_fun hl y
  refine ⟨hfin, F, hF_inj, hF_span, fun i => ?_, e, hroot, ?_⟩
  · rw [← hd, hF, hb]
  · intro α
    let a : Module.Dual ℂ H := (e α).val
    let v : H := F (corootVector D α)
    let w : H := _root_.Specs.LieAlgebrasAndRepresentations.RootForm.coroot_value H a
    have hss : LieAlgebrasAndRepresentations.IsSemisimple ℂ (Algebra A) :=
      DatumSerreAlgebra.semisimple D x
    have hH : LieAlgebrasAndRepresentations.IsMaximalToral H :=
      (SerreCartan.cartan_properties D x).2.2.1
    have ha : a ∈ rootSet_value H := (e α).property
    obtain ⟨hav, hreflection⟩ := datum_reflection D α
    have hv : a v = 2 := by simp [a, v, hroot, hav]
    have hw : a w = 2 := by
      change a (LieAlgebrasAndRepresentations.killingCoroot H a) = 2
      rw [LieAlgebrasAndRepresentations.killingCoroot_pairing hss H hH]
      exact mul_div_cancel_right₀ _
        (LieAlgebrasAndRepresentations.rootForm_self_ne_zero hss H hH a ha)
    have h₁ (β : Module.Dual ℂ H) (hβ : β ∈ rootSet_value H) :
        β - β v • a ∈ rootSet_value H := by
      obtain ⟨δ, hδ⟩ := e.surjective ⟨β, hβ⟩
      obtain ⟨γ, hγ⟩ := hreflection δ
      have hβδ : (e δ).val = β := congrArg Subtype.val hδ
      rw [← hβδ]
      have heq : (e γ).val = (e δ).val - (e δ).val v • a := by
        apply LinearMap.ext_on hF_span
        rintro _ ⟨y, rfl⟩
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, a, v, hroot,
          hγ, Complex.ofReal_sub, Complex.ofReal_mul]
      exact heq ▸ (e γ).property
    have h₂ (β : Module.Dual ℂ H) (hβ : β ∈ rootSet_value H) :
        β - β w • a ∈ rootSet_value H :=
      LieAlgebrasAndRepresentations.RootStrings.reflection_mem_rootSet hss H hH a β ha hβ
    have hfinite : (rootSet_value H).Finite :=
      LieAlgebrasAndRepresentations.rootSet_finite H hH.1
    apply sub_eq_zero.mp
    apply rootSet_separates (rootSet_spans hss hH)
    intro β hβ
    rw [map_sub, reflection_pairing_eq hfinite ha.1 hv hw h₁ h₂ hβ, sub_self]

end GeoEleven.D02.DatumSerreRoots
