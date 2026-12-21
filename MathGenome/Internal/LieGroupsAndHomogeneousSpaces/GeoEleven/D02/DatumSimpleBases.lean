import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSimpleBases
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.SimpleRoots
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.Basic

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.IntegralDatum
noncomputable section

set_option linter.style.haveILetI false

open Module
open LieAlgebrasAndRepresentations hiding simpleRoots positiveRoots
open scoped TensorProduct

namespace GeoEleven.D02
namespace IntegralRootDatum

open IntegralDatumSpecs DatumSimpleBasesSpecs

universe u
variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

theorem exists_regular_conditional : regularType.{u} := by
  intro Λ _ _ D
  obtain ⟨metric, hR, _⟩ := D.euclidean
  letI := metric
  letI := InnerProductSpace.Core.toNormedAddCommGroup
    (𝕜 := ℝ) (F := Module.Dual ℝ (corootSpan D.coroots))
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  letI : Finite D.roots := D.roots_finite.to_subtype
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : D.roots => realRoot α.val) (fun α => by
      by_contra! h
      exact hR.nonzero _ ⟨α.val, α.property, rfl⟩ (LinearMap.ext fun y => h y.val))
  exact ⟨x, fun α hα => hx ⟨α, hα⟩⟩

private theorem realRoot_eq_zero_on_kernel (D : IntegralRootDatum Λ) (α : D.roots)
    (z : rootKernel D.roots) : realRoot α.val z.val = 0 :=
  LinearMap.mem_ker.mp ((iInf_le (fun a : D.roots => (realRoot a.val).ker) α) z.property)

private theorem root_add (α β : Module.Dual ℤ Λ) :
    realRoot (α + β) = realRoot α + realRoot β := by
  apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'
  intro r m
  change realRoot (α + β) (r ⊗ₜ[ℤ] m) = realRoot α (r ⊗ₜ[ℤ] m) + realRoot β (r ⊗ₜ[ℤ] m)
  simp [realRoot, LinearMap.liftBaseChange_tmul, mul_add]

private theorem restrict_sum_iff (hval : realRootToRealType.{u}) (D : IntegralRootDatum Λ)
    (α β γ : D.roots) :
    restrictRoot D.coroots α.val = restrictRoot D.coroots β.val + restrictRoot D.coroots γ.val ↔
      α.val = β.val + γ.val := by
  constructor
  · intro h
    ext m
    let y := (Submodule.prodEquivOfIsCompl _ _ D.isCompl).symm (toReal m)
    have hy : toReal m = y.1.val + y.2.val :=
      ((Submodule.prodEquivOfIsCompl _ _ D.isCompl).apply_symm_apply (toReal m)).symm
    have hv (a : D.roots) : (a.val m : ℝ) = restrictRoot D.coroots a.val y.1 := by
      rw [← hval, hy, map_add, realRoot_eq_zero_on_kernel D a, add_zero]
      rfl
    exact_mod_cast (show (α.val m : ℝ) = (β.val m : ℝ) + (γ.val m : ℝ) from by
      rw [hv, hv, hv, h, LinearMap.add_apply])
  · intro h
    ext y
    change realRoot α.val y.val = realRoot β.val y.val + realRoot γ.val y.val
    rw [h, root_add, LinearMap.add_apply]

private theorem simple_image (hval : realRootToRealType.{u}) (D : IntegralRootDatum Λ)
    (metric : InnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
    (x : {x // isRegularValue D x}) (v : Module.Dual ℝ (corootSpan D.coroots)) :
    letI := metric
    letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    letI := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
    (∀ α : D.roots, inner ℝ v (restrictRoot D.coroots α.val) = realRoot α.val x.val) →
    restrictRoot D.coroots '' Simple D x =
      LieAlgebrasAndRepresentations.simpleRoots (restrictedRoots D.roots D.coroots) v := by
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  intro hv
  have hp (α : D.roots) : restrictRoot D.coroots α.val ∈
      LieAlgebrasAndRepresentations.positiveRoots (restrictedRoots D.roots D.coroots) v ↔
      α.val ∈ positiveRootsValue D x := by
    change (_ ∈ restrictedRoots D.roots D.coroots ∧ _) ↔ (_ ∈ D.roots ∧ _)
    rw [hv]
    exact and_congr_left' (iff_of_true ⟨_, α.property, rfl⟩ α.property)
  ext a
  constructor
  · rintro ⟨a, ha, rfl⟩
    let α : D.roots := ⟨a, ha.1.1⟩
    refine ⟨(hp α).2 ha.1, ?_⟩
    rintro _ ⟨⟨b, hb, rfl⟩, hbp⟩ _ ⟨⟨c, hc, rfl⟩, hcp⟩ heq
    let β : D.roots := ⟨b, hb⟩
    let γ : D.roots := ⟨c, hc⟩
    exact ha.2 ⟨b, (hp β).1 ⟨⟨b, hb, rfl⟩, hbp⟩,
      c, (hp γ).1 ⟨⟨c, hc, rfl⟩, hcp⟩, (restrict_sum_iff hval D α β γ).1 heq⟩
  · rintro ⟨⟨⟨a, ha, rfl⟩, hap⟩, hind⟩
    let α : D.roots := ⟨a, ha⟩
    refine ⟨a, ⟨(hp α).1 ⟨⟨a, ha, rfl⟩, hap⟩, ?_⟩, rfl⟩
    rintro ⟨b, hb, c, hc, heq⟩
    let β : D.roots := ⟨b, hb.1⟩
    let γ : D.roots := ⟨c, hc.1⟩
    exact hind _ ((hp β).2 hb) _ ((hp γ).2 hc) ((restrict_sum_iff hval D α β γ).2 heq)

private def innerEquiv (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃ₗ[ℝ] Module.Dual ℝ E :=
  (InnerProductSpace.toDual ℝ E).toLinearEquiv ≪≫ₗ LinearMap.toContinuousLinearMap.symm

private theorem direction_representation (D : IntegralRootDatum Λ)
    (metric : InnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
    [FiniteDimensional ℝ (corootSpan D.coroots)]
    (x : Realification Λ) :
    letI := metric
    letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    letI := InnerProductSpace.ofCore
      (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
    ∃ v : Module.Dual ℝ (corootSpan D.coroots),
      ∀ α : D.roots, inner ℝ v (restrictRoot D.coroots α.val) = realRoot α.val x := by
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  let y := (Submodule.prodEquivOfIsCompl _ _ D.isCompl).symm x
  let f := innerEquiv (Module.Dual ℝ (corootSpan D.coroots))
  refine ⟨f.symm (Module.Dual.eval ℝ _ y.1), fun α => ?_⟩
  change f (f.symm (Module.Dual.eval ℝ _ y.1)) (restrictRoot D.coroots α.val) = _
  rw [LinearEquiv.apply_symm_apply]
  conv_rhs =>
    rw [← (Submodule.prodEquivOfIsCompl _ _ D.isCompl).apply_symm_apply x,
      Submodule.coe_prodEquivOfIsCompl', map_add, realRoot_eq_zero_on_kernel D α, add_zero]
  rfl

private theorem finiteDimensional_corootSpan (D : IntegralRootDatum Λ) :
    FiniteDimensional ℝ (corootSpan D.coroots) := by
  letI : Finite D.roots := D.roots_finite.to_subtype
  letI : Finite D.coroots := Finite.of_equiv D.roots D.pairing
  exact FiniteDimensional.span_of_finite ℝ ((Set.toFinite D.coroots).image _)

section Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : Set E} {v : E}

private theorem coroot_scale_pos (hR : IsRootSystem R) {a : E} (ha : a ∈ R) :
    0 < 2 / inner ℝ a a :=
  div_pos (by norm_num) (real_inner_self_pos.mpr (hR.nonzero _ ha))

private theorem dual_regular (hR : IsRootSystem R) (hv : RootRegular R v) :
    RootRegular (coroot '' R) v := by
  rintro _ ⟨a, ha, rfl⟩
  rw [coroot, real_inner_smul_right]
  exact mul_ne_zero (ne_of_gt (coroot_scale_pos hR ha)) (hv a ha)

/-- The image of each simple root is indecomposable among positive dual roots. -/
private theorem simple_coroot_subset (hR : IsRootSystem R) (hv : RootRegular R v) :
    coroot '' LieAlgebrasAndRepresentations.simpleRoots R v ⊆
      LieAlgebrasAndRepresentations.simpleRoots (coroot '' R) v := by
  classical
  obtain ⟨b, hb⟩ := simpleRoots_basis R hR v hv
  have positive_coord {a : E} (ha : a ∈ LieAlgebrasAndRepresentations.positiveRoots R v) (j) :
      0 ≤ b.repr a j := by
    have hc := positive_mem_closure_simple hR.toRootAxioms v ha
    clear ha
    induction hc using AddSubmonoid.closure_induction with
    | mem a ha =>
      change 0 ≤ b.repr (⟨a, ha⟩ : LieAlgebrasAndRepresentations.simpleRoots R v).val j
      rw [← hb ⟨a, ha⟩, b.repr_self_apply]
      split_ifs <;> norm_num
    | zero => simp
    | add a c _ _ ha hc => simpa only [map_add, Finsupp.add_apply] using add_nonneg ha hc
  rintro _ ⟨a, ha, rfl⟩
  let i : LieAlgebrasAndRepresentations.simpleRoots R v := ⟨a, ha⟩
  have dual_sign {z : E} : inner ℝ v (coroot z) = (2 / inner ℝ z z) * inner ℝ v z := by
    rw [coroot, real_inner_smul_right]
  refine ⟨⟨⟨a, ha.1.1, rfl⟩, ?_⟩, ?_⟩
  · rw [dual_sign]
    exact mul_pos (coroot_scale_pos hR ha.1.1) ha.1.2
  · rintro _ ⟨⟨p, hp, rfl⟩, hpp⟩ _ ⟨⟨q, hq, rfl⟩, hqp⟩ heq
    have pp : p ∈ LieAlgebrasAndRepresentations.positiveRoots R v :=
      ⟨hp, pos_of_mul_pos_right (dual_sign ▸ hpp) (coroot_scale_pos hR hp).le⟩
    have qp : q ∈ LieAlgebrasAndRepresentations.positiveRoots R v :=
      ⟨hq, pos_of_mul_pos_right (dual_sign ▸ hqp) (coroot_scale_pos hR hq).le⟩
    have hoff (j) (hji : j ≠ i) : b.repr p j = 0 := by
      have hh := congrArg (fun z : E => b.repr z j) heq
      change b.repr (coroot a) j = b.repr (coroot p + coroot q) j at hh
      simp only [coroot, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hh
      have hz : b.repr a j = 0 := by
        change b.repr i.val j = 0
        rw [← hb i, b.repr_self_apply, ite_eq_right (Ne.symm hji)]
      rw [hz, mul_zero] at hh
      have h₁ := mul_nonneg (coroot_scale_pos hR hp).le (positive_coord pp j)
      have h₂ := mul_nonneg (coroot_scale_pos hR hq).le (positive_coord qp j)
      exact (mul_eq_zero.mp (show (2 / inner ℝ p p) * b.repr p j = 0 by linarith)).resolve_left
        (coroot_scale_pos hR hp).ne'
    have hspan : p ∈ Submodule.span ℝ {a} := by
      apply Submodule.mem_span_singleton.2
      refine ⟨b.repr p i, b.repr.injective ?_⟩
      change b.repr (b.repr p i • i.val) = b.repr p
      rw [← hb i]
      ext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [Ne.symm hji, hoff _ hji]
    have hpa : p = a := by
      rcases hR.reduced a ha.1.1 p hp hspan with h | h
      · exact h
      · have hh := pp.2
        rw [h, inner_neg_right] at hh
        linarith [ha.1.2]
    rw [hpa] at heq
    have hqzero : coroot q = 0 := by
      exact add_left_cancel (show coroot a + coroot q = coroot a + 0 by simpa using heq.symm)
    exact (ne_of_gt hqp) (by rw [hqzero, inner_zero_right])

private theorem simple_coroot_image (hR : IsRootSystem R) (hv : RootRegular R v) :
    coroot '' LieAlgebrasAndRepresentations.simpleRoots R v =
      LieAlgebrasAndRepresentations.simpleRoots (coroot '' R) v := by
  refine Set.Subset.antisymm (simple_coroot_subset hR hv) ?_
  intro a ha
  have h := simple_coroot_subset (dual_isRootSystem R hR) (dual_regular hR hv)
    (Set.mem_image_of_mem coroot ha)
  rw [double_dual R] at h
  exact ⟨coroot a, h, coroot_coroot a⟩

end Euclidean

theorem simple_coroot_compatibility_conditional (hval : realRootToRealType.{u}) :
    dualCompatibilityType.{u} := by
  intro Λ _ _ D x
  obtain ⟨metric, hR, hPair⟩ := D.euclidean
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  letI := finiteDimensional_corootSpan D
  let R := restrictedRoots D.roots D.coroots
  obtain ⟨v, hv⟩ := direction_representation D metric x.val
  have hreg : RootRegular R v := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hv ⟨a, ha⟩]
    exact x.property a ha
  refine ⟨metric, v, hv, hR, dual_isRootSystem R hR, ?_, ?_⟩
  · rw [simple_image hval D metric x v hv]
    exact simple_coroot_image hR hreg
  · intro i j
    change (((simpleRoot D j).val (D.pairing (simpleRoot D i)).val : ℤ) : ℝ) = _
    rw [hPair (simpleRoot D i) (simpleRoot D j)]
    simp only [coroot, real_inner_smul_right]
    simp only [simpleRoot]
    ring

private def equivImageOfInjOn {A B : Type u} {s : Set A} {t : Set B} (f : A → B)
    (hinj : Set.InjOn f s) (h : f '' s = t) : s ≃ t :=
  Equiv.ofBijective (fun a : s => ⟨f a.val, h ▸ Set.mem_image_of_mem f a.property⟩)
    ⟨fun a b hab => Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)),
      fun b => by
        have hb : b.val ∈ f '' s :=
          Eq.mpr (congrArg (fun U : Set B => b.val ∈ U) h) b.property
        obtain ⟨a, ha, hab⟩ := hb
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩

private def latticeCoroot (D : IntegralRootDatum Λ) (α : D.roots) : corootLatticeValue D :=
  ⟨(D.pairing α).val, Submodule.subset_span (D.pairing α).property⟩

private def latticeSubtype (D : IntegralRootDatum Λ) : corootLatticeValue D →ₗ[ℤ] Λ where
  toFun := Subtype.val
  map_add' := fun _ _ => rfl
  map_smul' n z := by
    change ((n • z : corootLatticeValue D) : Λ) = (inferInstance : Module ℤ Λ).smul n z.val
    rw [int_smul_eq_zsmul (inferInstance : Module ℤ Λ)]
    rfl

private def realCorootLattice (D : IntegralRootDatum Λ) :
    corootLatticeValue D →ₗ[ℤ] corootSpan D.coroots :=
  (toReal.comp (latticeSubtype D)).codRestrict
    ((corootSpan D.coroots).restrictScalars ℤ) fun z => by
      have hle : corootLatticeValue D ≤
          Submodule.comap toReal ((corootSpan D.coroots).restrictScalars ℤ) :=
        Submodule.span_le.mpr fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
      exact hle z.property

private theorem realCorootLattice_injective (D : IntegralRootDatum Λ) :
    Function.Injective (realCorootLattice D) := by
  letI := D.free
  have hi : Function.Injective (toReal : Λ →ₗ[ℤ] Realification Λ) :=
    Module.Flat.tensorProduct_mk_injective (R := ℤ) (S := ℝ) (M := Λ)
  intro a b h
  exact Subtype.ext (hi (congrArg Subtype.val h))

private theorem lattice_basis_of_expansions {E : Type u} [AddCommGroup E] [Module ℝ E]
    (D : IntegralRootDatum Λ) (x : {x // isRegularValue D x})
    (g : corootLatticeValue D →ₗ[ℤ] E) (hg : Function.Injective g)
    (b : Basis (Simple D x) ℝ E)
    (hb : ∀ i, b i = g (latticeCoroot D (simpleRoot D i)))
    (hexpand : ∀ α : D.roots, ∃ c : Simple D x →₀ ℤ,
      Finsupp.linearCombination ℤ b c = g (latticeCoroot D α)) :
    ∃ b : Basis (Simple D x) ℤ (corootLatticeValue D),
      ∀ i, (b i : Λ) = (D.pairing (simpleRoot D i)).val := by
  let f (i : Simple D x) := latticeCoroot D (simpleRoot D i)
  have hbf : (b : Simple D x → E) = g ∘ f := funext hb
  have hind : LinearIndependent ℤ f :=
    LinearIndependent.of_comp g (hbf ▸ b.linearIndependent.restrict_scalars' ℤ)
  let P := Submodule.span ℤ (Set.range f)
  have hmem (α : D.roots) : latticeCoroot D α ∈ P := by
    obtain ⟨c, hc⟩ := hexpand α
    have heq : Finsupp.linearCombination ℤ f c = latticeCoroot D α := by
      apply hg
      rw [Finsupp.apply_linearCombination, ← hbf, hc]
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, heq⟩
  have hle : corootLatticeValue D ≤ P.map (latticeSubtype D) := by
    apply Submodule.span_le.mpr
    intro a ha
    let α := D.pairing.symm ⟨a, ha⟩
    exact ⟨latticeCoroot D α, hmem α, congrArg Subtype.val (D.pairing.apply_symm_apply ⟨a, ha⟩)⟩
  have htop : ⊤ ≤ P := by
    intro z _
    obtain ⟨w, hw, heq⟩ := hle z.property
    exact (Subtype.ext heq : w = z) ▸ hw
  exact ⟨Basis.mk hind htop, fun i => congrArg Subtype.val (Basis.mk_apply hind htop i)⟩

theorem simple_bases_conditional (hval : realRootToRealType.{u})
    (hinj : restrictRootInjectiveType.{u}) : basesType.{u} := by
  classical
  intro Λ _ _ D x
  obtain ⟨metric, hR, hPair⟩ := D.euclidean
  let S := corootSpan D.coroots
  let E := Module.Dual ℝ S
  letI := metric
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI : FiniteDimensional ℝ S := finiteDimensional_corootSpan D
  let R := restrictedRoots D.roots D.coroots
  obtain ⟨v, hv⟩ := direction_representation D metric x.val
  have hreg : RootRegular R v := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hv ⟨a, ha⟩]
    exact x.property a ha
  have hImage := simple_image hval D metric x v hv
  let er := equivImageOfInjOn (restrictRoot D.coroots)
    ((hinj D).mono (fun _ h => h.1.1)) hImage
  obtain ⟨br, hbr⟩ := simpleRoots_basis R hR v hreg
  refine ⟨⟨br.reindex er.symm, fun i => ?_⟩, ?_⟩
  · rw [Basis.reindex_apply, Equiv.symm_symm]
    exact hbr (er i)
  let T := coroot '' R
  have hT : IsRootSystem T := dual_isRootSystem R hR
  have hregT : RootRegular T v := dual_regular hR hreg
  have hImageT : (coroot ∘ restrictRoot D.coroots) '' Simple D x =
      LieAlgebrasAndRepresentations.simpleRoots T v := by
    rw [Set.image_comp, hImage]
    exact simple_coroot_image hR hreg
  have coroot_inj : Function.Injective (coroot : E → E) :=
    (show Function.Involutive (coroot : E → E) from coroot_coroot).injective
  let ec := equivImageOfInjOn (coroot ∘ restrictRoot D.coroots)
    (coroot_inj.injOn.comp ((hinj D).mono (fun _ h => h.1.1)) (fun _ _ => Set.mem_univ _)) hImageT
  let e : S ≃ₗ[ℝ] E := Module.evalEquiv ℝ S ≪≫ₗ (innerEquiv E).symm
  have he (α : D.roots) : e (corootVector D α) = coroot (restrictRoot D.coroots α.val) := by
    apply (innerEquiv E).injective
    apply LinearMap.ext_on hR.span_eq_top
    rintro _ ⟨β, hβ, rfl⟩
    change innerEquiv E ((innerEquiv E).symm (Module.Dual.eval ℝ S (corootVector D α)))
      (restrictRoot D.coroots β) = inner ℝ (coroot (restrictRoot D.coroots α.val))
        (restrictRoot D.coroots β)
    rw [LinearEquiv.apply_symm_apply, real_inner_comm]
    change realRoot β (toReal (D.pairing α).val) = _
    rw [hval, show (β (D.pairing α).val : ℝ) = _ from hPair α ⟨β, hβ⟩]
    simp only [coroot, real_inner_smul_right]
    ring
  obtain ⟨bc, hbc⟩ := simpleRoots_basis T hT v hregT
  let b := bc.reindex ec.symm
  have hb (i : Simple D x) : b i = coroot (restrictRoot D.coroots i.val) := by
    change (bc.reindex ec.symm) i = _
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact hbc (ec i)
  refine ⟨⟨b.map e.symm, fun i => ?_⟩, ?_⟩
  · apply e.injective
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply, hb, he]
    rfl
  let g := (e.toLinearMap.restrictScalars ℤ).comp (realCorootLattice D)
  have hg (α : D.roots) : g (latticeCoroot D α) = coroot (restrictRoot D.coroots α.val) :=
    he α
  apply lattice_basis_of_expansions D x g (e.injective.comp (realCorootLattice_injective D)) b
  · intro i
    rw [hb, hg]
    rfl
  · intro α
    obtain ⟨c, hc, _⟩ := simpleRoots_coefficients T hT v hregT
      (coroot (restrictRoot D.coroots α.val)) ⟨_, ⟨_, α.property, rfl⟩, rfl⟩
    refine ⟨c.mapDomain ec.symm, ?_⟩
    rw [Finsupp.linearCombination_mapDomain, hg]
    have hb' : (b : Simple D x → E) ∘ ec.symm = fun j => j.val := by
      funext j
      rw [Function.comp_apply, hb]
      exact congrArg Subtype.val (ec.apply_symm_apply j)
    rwa [hb']

end IntegralRootDatum
end GeoEleven.D02

universe v8_closure_58da48b39984966b_u0
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«exists_regular» : _root_.«GeoEleven».«D02».«DatumSimpleBasesSpecs».«regularType».{v8_closure_58da48b39984966b_u0} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«exists_regular_conditional».{v8_closure_58da48b39984966b_u0}
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«simple_bases» : _root_.«GeoEleven».«D02».«DatumSimpleBasesSpecs».«basesType».{v8_closure_58da48b39984966b_u0} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«simple_bases_conditional».{v8_closure_58da48b39984966b_u0} (@_root_.«GeoEleven».«D02».«IntegralRootDatum».«realRoot_toReal».{v8_closure_58da48b39984966b_u0}) (@_root_.«GeoEleven».«D02».«IntegralRootDatum».«restrictRoot_injOn».{v8_closure_58da48b39984966b_u0})
theorem _root_.«GeoEleven».«D02».«IntegralRootDatum».«simple_coroot_compatibility» : _root_.«GeoEleven».«D02».«DatumSimpleBasesSpecs».«dualCompatibilityType».{v8_closure_58da48b39984966b_u0} :=
  @_root_.«GeoEleven».«D02».«IntegralRootDatum».«simple_coroot_compatibility_conditional».{v8_closure_58da48b39984966b_u0} (@_root_.«GeoEleven».«D02».«IntegralRootDatum».«realRoot_toReal».{v8_closure_58da48b39984966b_u0})
