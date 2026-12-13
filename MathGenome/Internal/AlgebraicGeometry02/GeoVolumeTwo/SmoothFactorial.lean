import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SmoothFactorial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularDeterminant
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Divisors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import Mathlib.RingTheory.Ideal.UFD
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open SchemeFoundations
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

noncomputable section
universe u
namespace GeoVolumeTwo.SmoothFactorial
open RegularDeterminant

theorem factorial_of_principal (h : Specs.GeoVolumeTwo.SmoothFactorial.principal.{u}) :
    Specs.GeoVolumeTwo.SmoothFactorial.factorial.{u} := by
  intro R _ _
  let := AdvCommAlg.Normality.regularLocal_isDomain R
  exact ⟨inferInstance, UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one (h R)⟩

theorem comparison_of_factorial (h : Specs.GeoVolumeTwo.SmoothFactorial.factorial.{u}) :
    Specs.GeoVolumeTwo.SmoothFactorial.comparison.{u} := by
  intro k _ X f _ _ _
  have hf : CartierWeilSpecs.LocallyFactorial X := by
    intro x
    let := regularStalks_of_smooth f x
    exact (h _).2
  have hn : Specs.SchemeFoundations.NormalSchemes.isNormal X := by
    intro x
    let := hf x
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨w, he, hp, hi, hb, G, hu, ht, c, hc, hci, hcb⟩ := Divisors.comparison X hn
  exact ⟨hf, w, he, hp, hi, hb hf, G, hu, ht, c, hc, hci, hcb hf⟩

open AdvCommAlg.Normality
variable {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]

lemma intersection (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (z : FractionRing R) (h : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 →
      z ∈ Set.range (algebraMap (Localization.AtPrime q) (FractionRing R))) :
    z ∈ Set.range (algebraMap R (FractionRing R)) := by
  have hn := RegDepth.normal_of_regular R fun q =>
    AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime R q.asIdeal
  have hd : 0 < ringKrullDim R := by
    apply lt_of_lt_of_le _ p.height_le_ringKrullDim_of_isPrime
    rw [hp]
    exact zero_lt_one
  change z ∈ (algebraMap R (FractionRing R)).range
  rw [RegDepth.heightOne_intersection_eq R _ hn hd]
  refine Subring.mem_iInf.mpr fun q => Subring.mem_iInf.mpr fun hq => ?_
  have he : atPrimeToFractionField R (FractionRing R) q =
      algebraMap (Localization.AtPrime q.asIdeal) (FractionRing R) := by
    apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
    ext x
    exact (atPrimeToFractionField_algebraMap R _ q x).trans
      (IsScalarTower.algebraMap_apply R (Localization.AtPrime q.asIdeal) _ x)
  rw [he]
  exact h _ hq

open scoped Classical
lemma local_generator (q : Ideal R) [q.IsPrime] (hq : q.height = 1)
    (z : FractionRing R) (b : Prop)
    (hz : Based.order q hq z = WithZero.exp (if b then 1 else 0)) :
    ∃ a : Localization.AtPrime q, algebraMap _ (FractionRing R) a = z ∧
      Ideal.span {a} = if b then IsLocalRing.maximalIdeal _ else ⊤ := by
  let A := Localization.AtPrime q
  have hd : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q, hq]; rfl
  let := (RegDepth.dimensionOne A hd).2.mp
    (AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime R q)
  let f := algebraMap A (FractionRing R)
  have hw : ∃ w : A, Ring.ordFrac A (f w) = Based.order q hq z ∧
      Ideal.span {w} = if b then IsLocalRing.maximalIdeal A else ⊤ := by
    rw [hz]
    split
    · obtain ⟨w,hw⟩ := IsDiscreteValuationRing.exists_irreducible A
      exact ⟨w, Ring.ordFrac_irreducible hw, ((IsDiscreteValuationRing.irreducible_iff_uniformizer w).mp hw).symm⟩
    · exact ⟨1, by simp, by simp⟩
  obtain ⟨w,hw,he⟩ := hw
  obtain ⟨u,hu⟩ := Ring.associated_of_ordFrac_eq (R := A) (f w) z hw
  refine ⟨w * ↑u, ?_, ?_⟩
  · change f (w * ↑u) = z
    rw [map_mul, mul_comm]
    exact (Algebra.smul_def (u : A) (f w)).symm.trans hu
  · exact (Ideal.span_singleton_eq_span_singleton.mpr
      (show Associated (w * ↑u) w from (show Associated w (w * ↑u) from ⟨u,rfl⟩).symm)).trans he

lemma principal_of_orders (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (z : FractionRing R) (hz : z ≠ 0)
    (ho : ∀ (q : Ideal R) [q.IsPrime] (hq : q.height = 1),
      Based.order q hq z = WithZero.exp (if q = p then 1 else 0)) :
    p.IsPrincipal := by
  have hl := fun (q : Ideal R) [q.IsPrime] (hq : q.height = 1) =>
    local_generator q hq z (q = p) (ho q hq)
  obtain ⟨a, ha⟩ := intersection p hp z fun q _ hq => by
    obtain ⟨b,hb,_⟩ := hl q hq
    exact ⟨b,hb⟩
  refine ⟨a, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
  · intro x hx
    obtain ⟨y,hy⟩ := intersection p hp (algebraMap R (FractionRing R) x / z) fun q _ hq => by
      obtain ⟨b,hb,he⟩ := hl q hq
      have hmem : algebraMap R (Localization.AtPrime q) x ∈ Ideal.span {b} := by
        rw [he]
        split
        · next h =>
          subst q
          exact Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime p)) hx |>
            fun h => (IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)) ▸ h
        · exact Submodule.mem_top
      obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨t, (eq_div_iff hz).mpr ?_⟩
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime q) _ x, ht, map_mul, hb, mul_comm]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨y, IsFractionRing.injective R (FractionRing R) ?_⟩
    rw [map_mul, ha, mul_comm]
    exact ((eq_div_iff hz).mp hy).symm
  · obtain ⟨b,hb,he⟩ := hl p hp
    rw [ite_eq_left rfl] at he
    have hab : algebraMap R (Localization.AtPrime p) a = b := by
      apply IsFractionRing.injective _ (FractionRing R)
      rw [← IsScalarTower.algebraMap_apply, ha, hb]
    have hm : algebraMap R (Localization.AtPrime p) a ∈ IsLocalRing.maximalIdeal _ := by
      rw [hab, ← he]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact (show a ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime p)).under R from hm) |>
      fun h => by rwa [IsLocalization.AtPrime.under_maximalIdeal _ p] at h

lemma principal_of_complex (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (C : Based R) (h : C.Exact) (hn : 0 < C.N)
    (hzero : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 →
      C.len q 0 = if q = p then 1 else 0)
    (hpos : ∀ (q : Ideal R) [q.IsPrime], q.height = 1 →
      ∀ i : ℕ, 0 < i → C.len q i = 0) :
    p.IsPrincipal := by
  obtain ⟨⟨L,hl⟩, hdet⟩ := determinant R C h
  obtain ⟨_,hz,_,ho⟩ := hdet L hl
  apply principal_of_orders p hp _ hz
  intro q _ hq
  rw [(ho q hq).2, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [hzero q hq]
    by_cases e : q = p <;> simp [e, WithZero.exp_eq_coe_ofAdd]
  · intro i _ hi
    simp [hpos q hq i (Nat.pos_of_ne_zero hi)]

open LinearMap Matrix
omit [IsDomain R] in
lemma matrix_resolution (p : Ideal R) [p.IsPrime] :
    ∃ (C : Based R) (g : (Fin (C.n 1) → R) →ₗ[R] R ⧸ p),
      0 < C.N ∧ Function.Surjective g ∧ Function.Exact (C.d 1).mulVecLin g ∧
      ∀ i : ℕ, Function.Exact (C.d (i+2)).mulVecLin (C.d (i+1)).mulVecLin := by
  let M := ModuleCat.of R (R ⧸ p)
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top)
  have hdim : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl
  obtain ⟨e,he⟩ := AdvCommAlg.Depth.exists_depth_eq_nat M
  obtain ⟨P,hfin,hfr,hhigh⟩ := RegDepth.finiteResolution R M d e hdim he
  let n : ℕ → ℕ
    | 0 => 0
    | i+1 => Module.finrank R (P.complex.X i)
  let E (i : ℕ) : P.complex.X i ≃ₗ[R] (Fin (n (i+1)) → R) :=
    (Module.finBasis R (P.complex.X i)).equivFun
  let D : ∀ i, Matrix (Fin (n i)) (Fin (n (i+1))) R
    | 0 => 0
    | i+1 => toMatrix' ((E i).toLinearMap ∘ₗ (P.complex.d (i+1) i).hom ∘ₗ (E (i+1)).symm.toLinearMap)
  have hD (i : ℕ) (x : Fin (n (i+2)) → R) :
      (D (i+1)).mulVecLin x = E i ((P.complex.d (i+1) i) ((E (i+1)).symm x)) := by
    rw [← Matrix.toLin'_apply', show D (i+1) = _ from rfl]
    simp [D]
  have hex (i : ℕ) : Function.Exact (D (i+2)).mulVecLin (D (i+1)).mulVecLin := by
    have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.exact_succ i)
    intro x
    rw [hD, map_eq_zero_iff _ (E i).injective]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (h ((E (i+1)).symm x)).mp hx
      refine ⟨E (i+2) y, ?_⟩
      rw [hD, LinearEquiv.symm_apply_apply]
      exact (E (i+1)).eq_symm_apply.mp hy
    · rintro ⟨y,rfl⟩
      rw [hD, LinearEquiv.symm_apply_apply]
      exact (h _).mpr ⟨_,rfl⟩
  let C : Based R := {
    N := d + 1
    n := n
    low := rfl
    high := by
      rintro (_|i) hi
      · omega
      let := hhigh i (by omega)
      exact Module.finrank_zero_of_subsingleton
    d := D
    sq := by
      rintro (_|i)
      · exact Matrix.zero_mul _
      apply Matrix.toLin'.injective
      rw [map_zero, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
      exact LinearMap.ext fun x => (hex i _).mpr ⟨x,rfl⟩ }
  let g : (Fin (n 1) → R) →ₗ[R] R ⧸ p := (P.π.f 0).hom ∘ₗ (E 0).symm.toLinearMap
  refine ⟨C,g,Nat.succ_pos _, ?_, ?_,hex⟩
  · exact ((ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance).comp (E 0).symm.surjective
  · have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp P.exact₀
    intro x
    change (P.π.f 0) ((E 0).symm x) = 0 ↔ x ∈ Set.range (D 1).mulVecLin
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (h ((E 0).symm x)).mp hx
      refine ⟨E 1 y, ?_⟩
      rw [hD 0, LinearEquiv.symm_apply_apply]
      exact (E 0).eq_symm_apply.mp hy
    · rintro ⟨y,rfl⟩
      rw [hD 0, LinearEquiv.symm_apply_apply]
      exact (h _).mpr ⟨_,rfl⟩

section Localization
variable {B : Type u} [CommRing B] (S : Submonoid B) (A : Type u) [CommRing A]
  [Algebra B A] [IsLocalization S A] {m n l : ℕ}

abbrev vecMap (B A : Type u) [CommRing B] [CommRing A] [Algebra B A] (n : ℕ) :=
  LinearMap.pi fun i : Fin n => (Algebra.linearMap B A) ∘ₗ (LinearMap.proj i : (Fin n → B) →ₗ[B] B)

lemma map_matrix (D : Matrix (Fin m) (Fin n) B) :
    IsLocalizedModule.map S (vecMap B A n) (vecMap B A m) D.mulVecLin =
      (D.map (algebraMap B A)).mulVecLin.restrictScalars B := by
  apply IsLocalizedModule.linearMap_ext S (vecMap B A n) (vecMap B A m)
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
  exact funext (RingHom.map_mulVec (algebraMap B A) D x)

include S in
lemma matrix_exact (D : Matrix (Fin m) (Fin n) B) (E : Matrix (Fin l) (Fin m) B)
    (h : Function.Exact D.mulVecLin E.mulVecLin) :
    range (D.map (algebraMap B A)).mulVecLin = ker (E.map (algebraMap B A)).mulVecLin := by
  have h' := IsLocalizedModule.map_exact S (vecMap B A n) (vecMap B A m) (vecMap B A l) _ _ h
  rw [map_matrix, map_matrix] at h'
  exact (Function.Exact.linearMap_ker_eq (R := A) (f := (D.map (algebraMap B A)).mulVecLin)
    (g := (E.map (algebraMap B A)).mulVecLin) h').symm

include S in
lemma matrix_coker (D : Matrix (Fin m) (Fin n) B) (p : Ideal B)
    (g : (Fin m → B) →ₗ[B] B ⧸ p) (hg : Function.Surjective g)
    (h : Function.Exact D.mulVecLin g) :
    ∃ f : (Fin m → A) →ₗ[A] A ⧸ p.map (algebraMap B A),
      Function.Surjective f ∧ ker f = range (D.map (algebraMap B A)).mulVecLin := by
  have he : p.map (algebraMap B A) = p.localized' A S (Algebra.linearMap B A) := by
    rw [Submodule.localized'_eq_span]; rfl
  rw [he]
  let ι := p.toLocalizedQuotient' A S (Algebra.linearMap B A)
  have h' := IsLocalizedModule.map_exact S (vecMap B A n) (vecMap B A m) ι _ _ h
  rw [map_matrix] at h'
  let f := (IsLocalizedModule.map S (vecMap B A m) ι g).extendScalarsOfIsLocalization S A
  exact ⟨f, IsLocalizedModule.map_surjective S (vecMap B A m) ι g hg,
    Function.Exact.linearMap_ker_eq (f := (D.map (algebraMap B A)).mulVecLin) (g := f) h'⟩
end Localization

omit [IsDomain R] [IsRegularLocalRing R] in
lemma ker_zero_slot (C : Based R) (A : Type u) [CommRing A] [Algebra R A] :
    ker (C.D A 0).mulVecLin = ⊤ := by
  have : IsEmpty (Fin (C.n 0)) := by rw [C.low]; infer_instance
  exact top_unique fun x _ => show (C.D A 0).mulVecLin x = 0 from Subsingleton.elim _ _

omit [IsDomain R] [IsRegularLocalRing R] in
lemma length_zero_slot (C : Based R) (p : Ideal R)
    (g : (Fin (C.n 1) → R) →ₗ[R] R ⧸ p) (hg : Function.Surjective g)
    (h : Function.Exact (C.d 1).mulVecLin g) (q : Ideal R) [q.IsPrime] :
    C.len q 0 = Module.length (Localization.AtPrime q)
      (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) := by
  let A := Localization.AtPrime q
  obtain ⟨f,hf,hk⟩ := matrix_coker q.primeCompl A (C.d 1) p g hg h
  let Z := ker (C.D A 0).mulVecLin
  have hs : Function.Surjective (f ∘ₗ Z.subtype) := by
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨⟨x, by rw [show Z = ⊤ from ker_zero_slot C A]; trivial⟩, hx⟩
  have he := (LinearMap.quotKerEquivOfSurjective _ hs).length_eq
  rw [LinearMap.ker_comp, hk] at he
  exact he

theorem principal : Specs.GeoVolumeTwo.SmoothFactorial.principal.{u} := by
  intro B _ _ p _ hp
  let := AdvCommAlg.Normality.regularLocal_isDomain B
  obtain ⟨C,g,hn,hg,h,hpos⟩ := matrix_resolution p
  refine principal_of_complex p hp C ?_ hn ?_ ?_
  · rintro (_|i)
    · obtain ⟨f,_,hk⟩ := matrix_coker (nonZeroDivisors B) (FractionRing B) (C.d 1) p g hg h
      obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p.ne_bot_of_height_eq_one hp)
      have ht : p.map (algebraMap B (FractionRing B)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
          (IsLocalization.map_units (FractionRing B)
            (⟨x,mem_nonZeroDivisors_of_ne_zero hx0⟩ : nonZeroDivisors B))
      have : Subsingleton (FractionRing B ⧸ p.map (algebraMap B (FractionRing B))) :=
        Submodule.Quotient.subsingleton_iff.mpr ht
      unfold Based.F
      rw [ker_zero_slot]
      exact hk.symm.trans (top_unique fun x _ => show f x = 0 from Subsingleton.elim _ _)
    · exact matrix_exact (nonZeroDivisors B) (FractionRing B) _ _ (hpos i)
  · intro q _ hq
    rw [length_zero_slot C p g hg h q]
    split
    · next e =>
      subst q
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal]
      exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr
        (IsLocalRing.maximalIdeal.isMaximal _).out)
    · next e =>
      have hle : ¬p ≤ q := fun hle =>
        (Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle (Ne.symm e))).ne
          (hp.trans hq.symm)
      obtain ⟨x,hx,hxq⟩ := Set.not_subset.mp (show ¬ (p : Set B) ⊆ q from hle)
      exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
          (IsLocalization.map_units (Localization.AtPrime q) (⟨x,hxq⟩ : q.primeCompl))))
  · intro q _ _ i hi
    obtain _|i := i
    · omega
    apply Module.length_eq_zero_iff.mpr
    apply Submodule.Quotient.subsingleton_iff.mpr
    have he := matrix_exact q.primeCompl (Localization.AtPrime q) _ _ (hpos i)
    apply top_unique
    intro x _
    exact SetLike.ext_iff.mp he.symm x.val |>.mp x.property

theorem factorial : Specs.GeoVolumeTwo.SmoothFactorial.factorial.{u} :=
  factorial_of_principal principal

theorem comparison : Specs.GeoVolumeTwo.SmoothFactorial.comparison.{u} :=
  comparison_of_factorial factorial

open TopologicalSpace SchemeFoundations.DivisorSpecs
open private exists_generator_on_away from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
open private isEffectiveCartier_mul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open private map_affine_primeOf_height affine_primeOf_le from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
open ChowCycleSpecs
attribute [local instance] specializationOrder

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
lemma prime_effective (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (y : X) (hy : Order.coheight y = 1) : IsEffectiveCartier (reducedClosureIdeal y) := by
  intro x
  by_cases hs : y ⤳ x
  · obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    let V : X.affineOpens := ⟨U,hU⟩
    have hyU := hs.mem_open U.isOpen hx
    let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    let I : Ideal Γ(X,U) := (reducedClosureIdeal y).ideal V
    have he : I = (hU.primeIdealOf ⟨y,hyU⟩).asIdeal :=
      CartierRestrictionStalks.reducedClosureIdealOnChart V ⟨y,hyU⟩
    let S := X.presheaf.stalk x
    let : Nonempty U := ⟨⟨x,hx⟩⟩
    let : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian V
    let : Algebra Γ(X,U) S := X.presheaf.algebra_section_stalk (show U from ⟨x,hx⟩)
    let : IsLocalization.AtPrime S P := hU.isLocalization_stalk ⟨x,hx⟩
    have ht : (I.map (algebraMap Γ(X,U) S)).height = 1 := by
      change (I.map (X.presheaf.germ U x hx).hom).height = 1
      rw [he, map_affine_primeOf_height hU (x := ⟨x,hx⟩) (y := ⟨y,hyU⟩) hs, hy]
    have hprime : (I.map (algebraMap Γ(X,U) S)).IsPrime := by
      rw [he]
      refine IsLocalization.isPrime_of_isPrime_disjoint (S := S) P.primeCompl _ inferInstance ?_
      exact Set.disjoint_left.mpr fun a ha hb =>
        (show a ∉ P from ha) (affine_primeOf_le hU (x := ⟨x,hx⟩) (y := ⟨y,hyU⟩) hs hb)
    have hne : I ≠ ⊥ := fun h => Ideal.ne_bot_of_height_eq_one ht (by rw [h, Ideal.map_bot])
    let : IsRegularLocalRing S := hreg x
    obtain ⟨a,_,ha,t,hP,hgen⟩ := exists_generator_on_away P I hne (principal S _ ht)
    let W := X.affineBasicOpen (U := V) t
    have hxW : x ∈ W.1 := by
      have h : hU.primeIdealOf ⟨x,hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen t := by
        rw [hU.fromSpec_preimage_basicOpen]
        exact hP
      change hU.fromSpec (hU.primeIdealOf ⟨x,hx⟩) ∈ X.basicOpen t at h
      rwa [hU.fromSpec_primeIdealOf] at h
    let i := homOfLE (X.affineBasicOpen_le (V := V) t)
    let r := X.presheaf.map i.op
    let : Algebra Γ(X,U) Γ(X,W.1) := r.hom.toAlgebra
    let : IsLocalization.Away t Γ(X,W.1) := hU.isLocalization_basicOpen t
    let : Nonempty W.1 := ⟨⟨x,hxW⟩⟩
    refine ⟨W,hxW,r a,mem_nonZeroDivisors_of_ne_zero ?_,?_⟩
    · exact (map_ne_zero_iff r.hom (map_injective_of_isIntegral X i)).mpr ha
    · rw [← (reducedClosureIdeal y).map_ideal (X.affineBasicOpen_le (V := V) t)]
      exact hgen (A := Γ(X,W.1))
  · obtain ⟨_,⟨U,hU,rfl⟩,hx,hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (closure ({y} : Set X))ᶜ from mt specializes_iff_mem_closure.mpr hs)
      isClosed_closure.isOpen_compl
    refine ⟨⟨U,hU⟩,hx,1,one_mem _,?_⟩
    rw [Ideal.span_singleton_one]
    change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure ({y} : Set X)) = ⊤
    have he : hU.fromSpec ⁻¹' closure ({y} : Set X) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hle ((Set.ext_iff.mp hU.range_fromSpec _).mp ⟨z,rfl⟩) hz
    rw [he, PrimeSpectrum.vanishingIdeal_empty]

lemma sum_effective (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (s : Set X) (hs : s.Finite) (hc : ∀ y ∈ s, Order.coheight y = 1) :
    ∃ I : X.IdealSheafData, IsEffectiveCartier I ∧ (I.support : Set X) = closure s := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨⊤, ?_, by rw [closure_empty]; rfl⟩
    intro x
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    exact ⟨⟨U,hU⟩,hx,1,one_mem _,Ideal.span_singleton_one.symm⟩
  | @insert y s _ _ ih =>
    obtain ⟨I,hI,he⟩ := ih fun z hz => hc z (Set.mem_insert_of_mem _ hz)
    refine ⟨_,isEffectiveCartier_mul (prime_effective hreg y (hc y (Set.mem_insert _ _))) hI,?_⟩
    rw [Scheme.IdealSheafData.support_mul, ← Set.singleton_union, closure_union, ← he]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma affine_extension (hN : X.IsNormal) {V W : X.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) [Nonempty V] [Nonempty W] (i : W ≤ V)
    (hc : ∀ y : V, Order.coheight y.val = 1 → y.val ∈ W) : V ≤ W := by
  let r := X.presheaf.map (homOfLE i).op
  have hr : IsIso r := by
    refine (ConcreteCategory.isIso_iff_bijective r).mpr
      ⟨map_injective_of_isIntegral X (homOfLE i), ?_⟩
    intro b
    by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    have hn : X.germToFunctionField W b ≠ 0 :=
      (map_ne_zero_iff (X.germToFunctionField W).hom (X.germToFunctionField_injective W)).mpr hb
    have ho (y : V) (hy : Order.coheight y.val = 1) :
        0 ≤ Scheme.ord (X.germToFunctionField W b) y.val :=
      (Divisors.order_nonnegative_iff hN hy hn).mpr
        ⟨_, X.algebraMap_germ_eq_germToFunctionField (hc y hy) b⟩
    obtain ⟨a,ha⟩ := Divisors.regular_on_affine hN hV hn ho
    refine ⟨a, X.germToFunctionField_injective W ?_⟩
    obtain ⟨⟨x,hx⟩⟩ := ‹Nonempty W›
    rw [← X.algebraMap_germ_eq_germToFunctionField hx, ← ha,
      ← X.algebraMap_germ_eq_germToFunctionField (i hx)]
    exact congrArg _ (X.presheaf.germ_res_apply (homOfLE i) x hx a)
  intro x hx
  obtain ⟨p,rfl⟩ := (Set.ext_iff.mp hV.range_fromSpec x).mpr hx
  obtain ⟨q,rfl⟩ := (Spec.map r).surjective p
  apply (Set.ext_iff.mp hW.range_fromSpec _).mp
  exact ⟨q, congrArg (fun f : Spec Γ(X,W) ⟶ X => f q) (hV.map_fromSpec hW (homOfLE i).op).symm⟩

theorem boundary : Specs.GeoVolumeTwo.SmoothFactorial.boundary.{u} := by
  intro k _ Y f _ _ _ _ _ U hU hne
  let : AlgebraicGeometry.IsNoetherian Y :=
    SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType f
  let : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
    infer_instance
  have hreg : ∀ x : Y, IsRegularLocalRing (Y.presheaf.stalk x) := regularStalks_of_smooth f
  have hN : Y.IsNormal := by
    intro x
    let := hreg x
    let := (factorial (Y.presheaf.stalk x)).2
    exact ⟨inferInstance, inferInstance⟩
  let Z := (U : Set Y)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  let : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  have hn : closure Z ≠ Set.univ := by
    rw [hZ.closure_eq]
    obtain ⟨⟨x,hx⟩⟩ := hne
    exact fun h => (show x ∈ Z from h.symm ▸ Set.mem_univ x) hx
  obtain ⟨I,hI,he⟩ := sum_effective hreg _
    (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hn) (fun _ h => h.2)
  refine ⟨⟨I,hI⟩, he.trans (Set.Subset.antisymm
    (closure_minimal (fun _ h => h.1) hZ) ?_)⟩
  intro x hx
  by_contra hc
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (closure {y ∈ Z | Order.coheight y = 1})ᶜ from hc) isClosed_closure.isOpen_compl
  let : Nonempty V := ⟨⟨x,hxV⟩⟩
  have hVU : Nonempty ↥(V ⊓ U : Y.Opens) := ⟨⟨genericPoint Y,
    ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›),
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hne)⟩⟩
  have hsub : V ≤ V ⊓ U := by
    refine @affine_extension Y _ _ hN V (V ⊓ U) hV (hV.inf hU) _ hVU inf_le_left ?_
    intro y hy
    exact ⟨y.property, by
      by_contra hu
      exact hle y.property (subset_closure ⟨hu,hy⟩)⟩
  exact hx (hsub hxV).2

end GeoVolumeTwo.SmoothFactorial
