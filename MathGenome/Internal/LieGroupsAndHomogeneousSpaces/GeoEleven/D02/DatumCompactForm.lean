import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSerreRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.CompactConjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Flat.Basic
import Batteries.Tactic.OpenPrivate

open scoped TensorProduct ComplexConjugate

namespace GeoEleven.D02.DatumCompactForm

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open DatumSerreAlgebraSpecs DatumCompactFormSpecs SerreCartanSpecs
open LieAlgebrasAndRepresentations.Serre LieAlgebrasAndRepresentations.RealForms
open _root_.Specs.LieAlgebrasAndRepresentations
open _root_.Specs.LieAlgebrasAndRepresentations.CompactConjugation
  (ConjugateMap PreservesBracket)

universe u v

private theorem periodScalar_ne_zero : periodScalar ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    Complex.I_ne_zero

section Cartan

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- A fixed real subspace that spans a complex Cartan contains all of its fixed points. -/
private theorem fixed_mem_range (σ : Conjugation L) (H : LieSubalgebra ℂ L)
    (G : V →ₗ[ℝ] H) (hspan : Submodule.span ℂ (Set.range G) = ⊤)
    (hfix : ∀ y, σ.map (G y : L) = (G y : L))
    (q : H) (hq : σ.map (q : L) = (q : L)) : q ∈ LinearMap.range G := by
  have hqspan : q ∈ Submodule.span ℂ (Set.range G) := by rw [hspan]; trivial
  have hr : ∀ (a : ℂ), ∃ y : V,
      (G y : L) = a • (q : L) + σ.map (a • (q : L)) := by
    clear hq
    induction hqspan using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨y, rfl⟩ := hr
      intro a
      have ha : ((a.re + a.re : ℝ) : ℂ) = a + star a := by
        apply Complex.ext <;> simp
      refine ⟨(a.re + a.re) • y, ?_⟩
      rw [map_smul, σ.antilinear, hfix]
      change ((a.re + a.re : ℝ) : ℂ) • (G y : L) = _
      rw [ha, add_smul]
    | zero =>
      intro a
      exact ⟨0, by simp⟩
    | add r s _ _ hr hs =>
      intro a
      obtain ⟨y, hy⟩ := hr a
      obtain ⟨z, hz⟩ := hs a
      refine ⟨y + z, ?_⟩
      rw [map_add]
      change (G y : L) + (G z : L) = a • ((r : L) + (s : L)) +
        σ.map (a • ((r : L) + (s : L)))
      rw [hy, hz, smul_add, map_add, add_add_add_comm]
    | smul a r _ hr =>
      intro b
      change ∃ y, (G y : L) = b • (a • (r : L)) + σ.map (b • (a • (r : L)))
      simpa only [smul_smul] using hr (b * a)
  obtain ⟨y, hy⟩ := hr (2⁻¹ : ℂ)
  refine ⟨y, Subtype.ext ?_⟩
  rw [hy, σ.antilinear, hq, ← add_smul]
  have hhalf : (2⁻¹ : ℂ) + star (2⁻¹ : ℂ) = 1 := by
    simp only [star_inv₀, star_ofNat]
    norm_num
  rw [hhalf, one_smul]

/-- Intersect the complex Cartan with the compact form and compare their
complexifications by the inclusion into the ambient algebra. -/
private theorem descendCartan (σ : Conjugation L) (H : LieSubalgebra ℂ L)
    (hAb : IsLieAbelian H) (hCent : MaximalTori.toralCentralizer_value H = H)
    (G : V →ₗ[ℝ] H) (hInj : Function.Injective G)
    (hspan : Submodule.span ℂ (Set.range G) = ⊤)
    (hfix : ∀ y, σ.map (G y : L) = (G y : L))
    (E : Complexification σ.fixed ≃ₗ⁅ℂ⁆ L)
    (hE : ∀ (z : ℂ) (v : σ.fixed), E (z ⊗ₜ[ℝ] v) = z • (v : L)) :
    ∃ (T : LieSubalgebra ℝ σ.fixed) (j : V ≃ₗ[ℝ] T)
        (Eₜ : Complexification T ≃ₗ⁅ℂ⁆ H),
      IsLieAbelian T ∧ (∀ v : σ.fixed, (∀ t : T, ⁅(t : σ.fixed), v⁆ = 0) → v ∈ T) ∧
      (∀ w, (Eₜ w : L) = E (Complexification.map T.incl w)) ∧
      ∀ y, Eₜ (1 ⊗ₜ[ℝ] j y) = G y := by
  let T : LieSubalgebra ℝ σ.fixed :=
    { carrier := {v | (v : L) ∈ H}
      zero_mem' := H.zero_mem
      add_mem' := fun hv hw => H.add_mem hv hw
      smul_mem' := fun a _ hv => H.smul_mem (a : ℂ) hv
      lie_mem' := fun hv hw => H.lie_mem hv hw }
  let J : V →ₗ[ℝ] T :=
    { toFun := fun y => ⟨⟨G y, hfix y⟩, (G y).property⟩
      map_add' := fun v w => Subtype.ext (Subtype.ext (congrArg (fun q : H => (q : L)) (G.map_add v w)))
      map_smul' := fun a v => Subtype.ext (Subtype.ext (congrArg (fun q : H => (q : L)) (G.map_smul a v))) }
  have hJ (y : V) : ((J y : σ.fixed) : L) = (G y : L) := rfl
  let j := LinearEquiv.ofBijective J
    ⟨fun v w hvw => hInj (Subtype.ext (congrArg (fun t : T => ((t : σ.fixed) : L)) hvw)),
     fun t => by
      let q : H := ⟨(t : σ.fixed), t.property⟩
      obtain ⟨y, hy⟩ := fixed_mem_range σ H G hspan hfix q (t : σ.fixed).property
      exact ⟨y, Subtype.ext (Subtype.ext (congrArg (fun q : H => (q : L)) hy))⟩⟩
  let C : Complexification T →ₗ⁅ℂ⁆ L := E.toLieHom.comp (Complexification.map T.incl)
  have hC (z : ℂ) (t : T) : C (z ⊗ₜ[ℝ] t) = z • ((t : σ.fixed) : L) :=
    hE z (t : σ.fixed)
  have hCH (w : Complexification T) : C w ∈ H := by
    induction w using TensorProduct.inductionOn with
    | tmul z t => rw [hC]; exact H.smul_mem z t.property
    | add a b ha hb => rw [map_add]; exact H.add_mem ha hb
  let Cₕ : Complexification T →ₗ⁅ℂ⁆ H :=
    { C.toLinearMap.codRestrict H.toSubmodule hCH with
      map_lie' := fun {a b} => Subtype.ext (C.map_lie a b) }
  have hCJ (y : V) : Cₕ (1 ⊗ₜ[ℝ] j y) = G y := by
    apply Subtype.ext
    change C (1 ⊗ₜ[ℝ] j y) = (G y : L)
    rw [hC, one_smul]
    exact hJ y
  have hCI : Function.Injective Cₕ := by
    have hmap : Function.Injective (Complexification.map T.incl) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) T.incl.toLinearMap
        Subtype.val_injective
    exact fun _ _ h => hmap (E.injective (congrArg Subtype.val h))
  have hCS : Function.Surjective Cₕ := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact ⟨1 ⊗ₜ[ℝ] j y, hCJ y⟩
  refine ⟨T, j, LieEquiv.ofBijective Cₕ ⟨hCI, hCS⟩, ⟨?_⟩, ?_, fun _ => rfl, hCJ⟩
  · intro a b
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : H => (q : L)) (hAb.trivial (⟨_, a.property⟩ : H) ⟨_, b.property⟩)
  · intro v hv
    change (v : L) ∈ H
    rw [← hCent]
    change ∀ q : H, ⁅(q : L), (v : L)⁆ = 0
    intro q
    have hm : q ∈ Submodule.span ℂ (Set.range G) := by rw [hspan]; trivial
    induction hm using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨y, rfl⟩ := hr
      exact congrArg Subtype.val (hv (J y))
    | zero => simp
    | add a b _ _ ha hb =>
      change ⁅(a : L) + (b : L), (v : L)⁆ = 0
      rw [add_lie, ha, hb, add_zero]
    | smul a b _ hb =>
      change ⁅a • (b : L), (v : L)⁆ = 0
      rw [smul_lie, hb, smul_zero]

end Cartan

open private restrictRoot_corootVector from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSerreRoots

set_option maxHeartbeats 1000000 in
theorem realization : realizationType.{u} := by
  classical
  intro Λ _ _ D x
  let A := cartanMatrixValue D x
  let L := Algebra A
  let H := cartanValue D x
  obtain ⟨hfin, F, hInj, hSpan, hGen, e, hRoots, hCoroots⟩ :=
    DatumSerreRoots.coroot_correspondence D x
  let : Module.Finite ℂ L := hfin
  have hss : SolvableRadical.IsSemisimple_value ℂ L := DatumSerreAlgebra.semisimple D x
  obtain ⟨_, hCent, hMax, _⟩ := SerreCartan.cartan_properties D x
  obtain ⟨b, hb, e', he', _, φ, hφ, _, hSimple⟩ := SerreCartan.root_correspondence D x
  have hEq (β : D.roots) : (e β).val = (e' β).val := by
    apply b.ext
    intro i
    have hbi : F (corootVector D (simpleRoot D i)) = b i :=
      Subtype.ext ((hGen i).trans (hb i).symm)
    rw [← hbi, hRoots, restrictRoot_corootVector, Complex.ofReal_intCast, hbi, he']
    rfl
  obtain ⟨_, _, _, τ, hτ, _, _, _, _, _, _, hi, hτH, _, _, _, _, _, hNeg, _, _, _⟩ :=
    LieAlgebrasAndRepresentations.CompactConjugation.construction hss H hMax φ hφ
  let σ : Conjugation L :=
    { map :=
        { toFun := τ
          map_add' := map_add τ
          map_smul' := fun a l => by
            change τ ((a : ℂ) • l) = (a : ℂ) • τ l
            rw [map_smulₛₗ, Complex.conj_ofReal]
          map_lie' := fun {a b} => hτ a b }
      antilinear := map_smulₛₗ τ
      involutive := hi }
  have τsimple (i : Simple D x) :
      σ.map (F (corootVector D (simpleRoot D i)) : L) =
        -(F (corootVector D (simpleRoot D i)) : L) := by
    let k : SerreRelations.simple H φ :=
      ⟨(e (simpleRoot D i)).val, by
        change (e (simpleRoot D i)).val ∈ LieAlgebrasAndRepresentations.HighestRoot.simpleRoots H φ
        rw [hSimple, hEq]
        exact ⟨i, rfl⟩⟩
    rw [hCoroots]
    exact hτH k
  obtain ⟨_, ⟨d, hd⟩, _⟩ := IntegralRootDatum.simple_bases D x
  let f : corootSpan D.coroots →ₗ[ℝ] L := (H.toSubmodule.subtype.restrictScalars ℝ).comp F
  have hn (y : corootSpan D.coroots) : σ.map (F y : L) = -(F y : L) := by
    have hf : σ.map.toLinearMap.comp f = -f := by
      apply d.ext
      intro i
      change σ.map (F (d i) : L) = -(F (d i) : L)
      rw [hd]
      exact τsimple i
    exact LinearMap.congr_fun hf y
  let G : corootSpan D.coroots →ₗ[ℝ] H :=
    ((periodScalar • (LinearMap.id : H →ₗ[ℂ] H)).restrictScalars ℝ).comp F
  have hG (y : corootSpan D.coroots) : G y = periodScalar • F y := rfl
  have hGF : ∀ y, periodScalar⁻¹ • G y = F y := by
    intro y
    rw [hG, smul_smul, inv_mul_cancel₀ periodScalar_ne_zero, one_smul]
  have hGI : Function.Injective G := by
    intro y z hy
    apply hInj
    rw [← hGF y, ← hGF z, hy]
  have hGS : Submodule.span ℂ (Set.range G) = ⊤ := by
    apply top_unique
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    rw [← hGF y]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  have hGfixed (y : corootSpan D.coroots) : σ.map (G y : L) = (G y : L) := by
    have hp : star periodScalar = -periodScalar := by
      simp [periodScalar]
    rw [hG, Submodule.coe_smul, σ.antilinear, hp, hn, smul_neg, neg_smul, neg_neg]
  obtain ⟨E, hE⟩ := Complexification.fixedComplexification σ
  obtain ⟨T, j, Eₜ, hAb, hCentral, hIncl, hj⟩ :=
    descendCartan σ H hMax.1.1 hCent G hGI hGS hGfixed E hE
  have hfinS : Module.Finite ℝ σ.fixed :=
    Module.Finite.of_injective σ.fixed.incl.toLinearMap Subtype.val_injective
  refine ⟨hfin, σ, hfinS, T, j, E, Eₜ, e, hNeg, hAb, hCentral, hE, hIncl, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hj, hG, Submodule.coe_smul, hGen]
  · intro β y
    rw [hj, hG, map_smul, hRoots, smul_eq_mul]
  · intro β
    rw [hj, hGF, hCoroots]
  · intro β γ
    rw [← hCoroots, hRoots]

end GeoEleven.D02.DatumCompactForm
