import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbFunctor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupOfIdeal
import Mathlib.RingTheory.Flat.TorsionFree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.BlowupOfIdeal (imageIdealSections)
open SchemeFoundations.LineBundleSpecs (DualIsLineBundle)
open Specs.GeoVolumeTwo.LineMaps (Defines)
universe u
noncomputable section
namespace GeoVolumeTwo.DivFamilies
open Divisor
set_option backward.isDefEq.respectTransparency false

def presheaf : Specs.GeoVolumeTwo.DivFamilies.presheafType.{u} := @Divisor.presheaf
def twist : Specs.GeoVolumeTwo.DivFamilies.twistType.{u} := @Divisor.twist
def sectionOf : Specs.GeoVolumeTwo.DivFamilies.sectionType.{u} := @Divisor.sectionOf

theorem canonical : Specs.GeoVolumeTwo.DivFamilies.canonical.{u} := by
  intro B X T n h D
  exact Classical.choose_spec ((h _).2.1 (effective X D))

variable {Y Z B : Scheme.{u}}

lemma comap_mul (f : Z ⟶ Y) (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  have cover (x : Z) : ∃ (U : Y.affineOpens) (V : Z.affineOpens),
      x ∈ V.1 ∧ V.1 ≤ f ⁻¹ᵁ U.1 := by
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
      (show f x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨V, hV, h, le⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ f ⁻¹ᵁ U from hx)
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, h, le⟩
  choose U V hx le using cover
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V ?_ ?_
  · apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  · intro x
    have eq (K : Y.IdealSheafData) : (K.comap f).ideal (V x) =
        (K.ideal (U x)).map (f.appLE _ _ (le x)).hom :=
      imageIdealSections K f (U x) (V x) (le x)
    simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, eq, Ideal.map_mul]

lemma restrictEquation {I : Y.IdealSheafData} {U V : Y.affineOpens} (h : V ≤ U)
    {a : Γ(Y, U.1)} (ha : a ∈ nonZeroDivisors Γ(Y, U.1))
    (he : I.ideal U = Ideal.span {a}) :
    ∃ b : Γ(Y, V.1), b ∈ nonZeroDivisors Γ(Y, V.1) ∧ I.ideal V = Ideal.span {b} := by
  let ρ := Y.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op
  have hf : ρ.hom.Flat := by
    have h' := (𝟙 Y : Y ⟶ Y).flat_appLE U.2 V.2
      (show V.1 ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ U.1 from by simpa using (show V.1 ≤ U.1 from h))
    convert h' using 1
    congr 1
  let : Algebra Γ(Y, U.1) Γ(Y, V.1) := ρ.hom.toAlgebra
  have : Module.Flat Γ(Y, U.1) Γ(Y, V.1) := hf
  refine ⟨ρ a, mem_nonZeroDivisors_iff_left.mpr ?_, ?_⟩
  · intro b hb
    apply (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(Y, V.1)) ha).right_eq_zero_of_smul
    rwa [Algebra.smul_def]
  · rw [← I.map_ideal h, he, Ideal.map_span, Set.image_singleton]
    rfl

lemma effective_mul {I J : Y.IdealSheafData} (hi : IsEffectiveCartier I)
    (hj : IsEffectiveCartier J) : IsEffectiveCartier (I * J) := by
  intro x
  obtain ⟨U, hu, a, ha, ea⟩ := hi x
  obtain ⟨V, hv, b, hb, eb⟩ := hj x
  obtain ⟨W, hw, hx, le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.1 ⊓ V.1 from ⟨hu, hv⟩)
  let A : Y.affineOpens := ⟨W, hw⟩
  obtain ⟨c, hc, ec⟩ := restrictEquation (show A ≤ U from le.trans inf_le_left) ha ea
  obtain ⟨d, hd, ed⟩ := restrictEquation (show A ≤ V from le.trans inf_le_right) hb eb
  refine ⟨A, hx, c * d, (nonZeroDivisors _).mul_mem hc hd, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ec, ed, Ideal.span_singleton_mul_span_singleton]

variable (X : Over B) {T : Over B} {m n : Option ℕ}

def add (D : Family X m T) (E : Family X n T) : Family X none T := by
  refine ⟨D.val * E.val, ?_, fun d h => nomatch h⟩
  intro U f
  rw [inverse, comap_mul]
  exact effective_mul (D.property.1 f) (E.property.1 f)

theorem addition : Specs.GeoVolumeTwo.DivFamilies.addition.{u} := by
  intro B X T m n D E
  exact ⟨add X D E, rfl, fun f => comap_mul (Hilb.change X f) D.val E.val⟩

abbrev line (D : Family X n T) :=
  twist X LineMaps.cartier LineMaps.operations.2.2.1 D

def canonicalSection (D : Family X n T) : Γ((line X D).val, ⊤) :=
  sectionOf X LineMaps.cartier LineMaps.operations.2.2.1 D

lemma inverse_eq_hilb {U : Over B} (f : U ⟶ T) (I : (Hilb.space X T).IdealSheafData) :
    inverse X f I = Hilb.inverseIdeal X f I :=
  (HilbFunctor.squareKer (IsPullback.of_hasPullback (Hilb.change X f) I.subschemeι).flip).symm

/-- Any generator on an affine open is regular, even if the original
Cartier charts were smaller. -/
lemma regular_generator {I : Y.IdealSheafData} (hi : IsEffectiveCartier I)
    (U : Y.affineOpens) (a : Γ(Y, U.1)) (ha : I.ideal U = Ideal.span {a}) :
    a ∈ nonZeroDivisors Γ(Y, U.1) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  refine Y.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨V, hv, c, hc, ec⟩ := hi x
  obtain ⟨W, hw, hy, le⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.1 ⊓ V.1 from ⟨hx, hv⟩)
  let A : Y.affineOpens := ⟨W, hw⟩
  have hu : W ≤ U.1 := le.trans inf_le_left
  obtain ⟨d, hd, ed⟩ := restrictEquation (show A ≤ V from le.trans inf_le_right) hc ec
  let r := Y.presheaf.map (homOfLE hu).op
  have ea : I.ideal A = Ideal.span {r a} := by
    rw [← I.map_ideal (show A ≤ U from hu), ha, Ideal.map_span, Set.image_singleton]
    rfl
  have hmem : d ∈ Ideal.span {r a} := by
    rw [← ea, ed]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨W, hu, hy, ?_⟩
  change r b = r 0
  rw [map_zero]
  apply mem_nonZeroDivisors_iff_left.mp hd
  change d * r b = 0
  rw [he, mul_right_comm, ← map_mul, hb, map_zero, zero_mul]

/-- A local equation remains regular on every affine chart after
arbitrary base change, in particular on each geometric fibre. -/
lemma regular_after_change (D : Family X n T) (U : (Hilb.space X T).affineOpens)
    (a : Γ(Hilb.space X T, U.1)) (ha : D.val.ideal U = Ideal.span {a})
    {S : Over B} (f : S ⟶ T) (V : (Hilb.space X S).affineOpens)
    (h : V.1 ≤ Hilb.change X f ⁻¹ᵁ U.1) :
    (Hilb.change X f).appLE U.1 V.1 h a ∈ nonZeroDivisors Γ(Hilb.space X S, V.1) := by
  apply regular_generator (D.property.1 f) V
  exact (imageIdealSections D.val (Hilb.change X f) U V h).trans (by
    rw [ha, Ideal.map_span, Set.image_singleton])

end GeoVolumeTwo.DivFamilies
