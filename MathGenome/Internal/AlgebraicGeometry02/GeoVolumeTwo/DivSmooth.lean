import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CompletionAtContractedCurve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.FlatLocalRegularity
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IntersectionEulerCompletion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.AlgebraicGeometry.Artinian
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA03
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.MvPowerSeries.Equiv
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbCharts
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Field

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Hilb IsLocalRing
universe u
noncomputable section
namespace GeoVolumeTwo.DivSmooth

section Monic
open Polynomial
variable {A : Type u} [CommRing A] [IsLocalRing A] {n : ℕ}

def equation (a : Fin n → maximalIdeal A) : A[X] :=
  X ^ n + ∑ i, C (a i).val * X ^ i.val

lemma equation_monic (a : Fin n → maximalIdeal A) : (equation a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt fun i => (a i).val)

lemma equation_degree (a : Fin n → maximalIdeal A) : (equation a).natDegree = n := by
  unfold equation
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt fun i => (a i).val

lemma quotient_basis (a : Fin n → maximalIdeal A) :
    ∃ v : Module.Basis (Fin n) A (AdjoinRoot (equation a)),
      ∀ j, v j = AdjoinRoot.root (equation a) ^ j.val := by
  let p := AdjoinRoot.powerBasis' (equation_monic a)
  let e : Fin p.dim ≃ Fin n := finCongr (equation_degree a)
  refine ⟨p.basis.reindex e, fun j => ?_⟩
  rw [Module.Basis.reindex_apply, p.basis_eq_pow]
  rfl

variable {R : Type u} [CommRing R] [Algebra A R]

lemma equation_iff (a : Fin n → maximalIdeal A) (z : R) :
    aeval z (equation a) = 0 ↔
      z ^ n + ∑ i, (a i).val • z ^ i.val = 0 := by
  simp [equation, Algebra.smul_def]

lemma root_relation (a : Fin n → maximalIdeal A) :
    let z := AdjoinRoot.root (equation a)
    z ^ n + ∑ i, (a i).val • z ^ i.val = 0 :=
  (equation_iff a _).mp (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

lemma nilpotent_of_relation [IsArtinianRing A] (a : Fin n → maximalIdeal A) (z : R)
    (h : z ^ n + ∑ i, (a i).val • z ^ i.val = 0) : IsNilpotent z := by
  have hn : z ^ n ∈ nilradical R := by
    rw [eq_neg_of_add_eq_zero_left h]
    apply (nilradical R).neg_mem
    apply (nilradical R).sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_right
    exact (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr (a i).property).map
      (algebraMap A R)
  obtain ⟨m, hm⟩ := (show IsNilpotent (z ^ n) from hn)
  exact ⟨n * m, by rw [pow_mul, hm]⟩

lemma quotient_nilpotent [IsArtinianRing A] (a : Fin n → maximalIdeal A) :
    IsNilpotent (AdjoinRoot.root (equation a)) :=
  nilpotent_of_relation a _ (root_relation a)

end Monic

variable {k : Type u} [Field k]

lemma smooth_zero (X : SchemeOverRing k) (h : Laws X 0) (H : SchemeOverRing k)
    (r : (presheaf X 0 h).RepresentableBy H) :
    SmoothOfRelativeDimension 0 H.hom ∧ schemeDimension H.left = 0 := by
  let e := r.uniqueUpToIso (HilbCharts.zeroRep X h)
  have eq : H.hom = e.hom.left := by simpa using (Over.w e.hom).symm
  have : IsIso H.hom := eq.symm ▸ (inferInstance : IsIso e.hom.left)
  refine ⟨inferInstance, ?_⟩
  unfold schemeDimension
  rw [IsHomeomorph.topologicalKrullDim_eq _ H.hom.homeomorph.isHomeomorph]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans (ringKrullDim_eq_zero_of_field k)

lemma empty_zero {X T : SchemeOverRing k} (D : Family X 0 T) :
    IsEmpty D.val.subscheme := by
  rw [← Scheme.Hom.ker_eq_top_iff_isEmpty D.val.subschemeι, D.val.ker_subschemeι]
  exact HilbCharts.zeroUnique D

lemma coordinates_zero {X : SchemeOverRing k} {A : Type u} [CommRing A] [Algebra k A]
    [IsLocalRing A] (J : Family X 0 (test k A)) {P : Fin 0 → X.left}
    (t : Parameters (X := X) P) {n : Fin 0 → ℕ} (a : Coeff n A) :
    HasCoordinates J t a := by
  have := empty_zero J
  exact ⟨Equiv.equivOfIsEmpty _ _, fun i => Fin.elim0 i⟩

lemma deformation_zero {X : SchemeOverRing k} (D : Family X 0 (test k k))
    {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A] (ε : A →ₐ[k] k)
    {P : Fin 0 → X.left} (t : Parameters (X := X) P) (n : Fin 0 → ℕ) :
    ∃ E : Deformation D ε ≃ Coeff n A, ∀ J a,
      E J = a ↔ HasCoordinates J.val t a := by
  let J : Family X 0 (test k A) := ⟨⊤, HilbCharts.emptyDegree _⟩
  have hJ := (HilbFunctor.laws X 0).stable (reduction ε) J
  let j : Deformation D ε := ⟨J, congrArg Subtype.val ((HilbCharts.zeroSubsingleton X _).elim
    (⟨_, hJ⟩ : Family X 0 (test k k)) D)⟩
  let E : Deformation D ε ≃ Coeff n A :=
    { toFun := fun _ => 0
      invFun := fun _ => j
      left_inv := fun _ => Subtype.ext ((HilbCharts.zeroSubsingleton X _).elim _ _)
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  exact ⟨E, fun I a => iff_of_true (funext fun i => Fin.elim0 i) (coordinates_zero I.val t a)⟩

lemma scalars_bijective {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsIso p] (x : Y) :
    Function.Bijective (scalars p x) := by
  refine ⟨(scalars p x).injective, fun y => ?_⟩
  obtain ⟨U, hx, s, hs⟩ := Y.presheaf.exists_germ_eq y
  have hU : U = ⊤ := top_unique fun z _ => by
    have hz : z = x := p.homeomorph.injective (Subsingleton.elim _ _)
    rwa [hz]
  subst U
  have : IsIso p.appTop := ⟨(inv p).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id]; simp, by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id]; simp⟩
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)).2 s
  exact ⟨a, hs⟩

lemma completion_field (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R]
    (h : Function.Bijective (algebraMap k R)) :
    Nonempty (AdicCompletion (maximalIdeal R) R ≃ₐ[k] MvPowerSeries (Fin 0) k) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k R) h
  have hf : IsField R := e.symm.toRingEquiv.toMulEquiv.isField (Field.toIsField k)
  have : IsAdicComplete (maximalIdeal R) R := by
    rw [isField_iff_maximalIdeal_eq.mp hf]
    infer_instance
  exact ⟨(((AdicCompletion.ofAlgEquiv (maximalIdeal R)).restrictScalars k).symm.trans
    e.symm).trans (MvPowerSeries.isEmptyEquiv (Fin 0) k).symm⟩

lemma completion_zero (X : SchemeOverRing k) (h : Laws X 0) (H : SchemeOverRing k)
    (r : (presheaf X 0 h).RepresentableBy H) (x : H.left) :
    let R := H.left.presheaf.stalk x
    letI := (scalars H.hom x).toAlgebra
    Nonempty (AdicCompletion (maximalIdeal R) R ≃ₐ[k] MvPowerSeries (Fin 0) k) := by
  let e := r.uniqueUpToIso (HilbCharts.zeroRep X h)
  have eq : H.hom = e.hom.left := by simpa using (Over.w e.hom).symm
  have : IsIso H.hom := eq.symm ▸ (inferInstance : IsIso e.hom.left)
  exact @completion_field k _ _ _ _ (scalars H.hom x).toAlgebra (scalars_bijective H.hom x)

lemma coefficients_unique {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R]
    [Algebra A R] {n : ℕ} (z : R) (v : Module.Basis (Fin n) A R)
    (hv : ∀ j, v j = z ^ j.val) (a b : Fin n → maximalIdeal A)
    (ha : z ^ n + ∑ i, (a i).val • z ^ i.val = 0)
    (hb : z ^ n + ∑ i, (b i).val • z ^ i.val = 0) : a = b := by
  have h := add_left_cancel (ha.trans hb.symm)
  simp_rw [← hv] at h
  funext j
  apply Subtype.ext
  simpa [map_sum, Module.Basis.repr_self, Finsupp.single_apply] using
    congrArg (fun w => v.repr w j) h

lemma HasCoordinates.unique {X : SchemeOverRing k} {A : Type u} [CommRing A]
    [Algebra k A] [IsLocalRing A] {b d : ℕ} {J : Family X d (test k A)}
    {P : Fin b → X.left} (hp : Function.Injective P) {t : Parameters (X := X) P}
    {n : Fin b → ℕ} {a c : Coeff n A}
    (ha : HasCoordinates J t a) (hc : HasCoordinates J t c) : a = c := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨f,hf⟩ := hc
  have ef : e = f := by
    ext i
    obtain ⟨j,hj⟩ := f.surjective (e i)
    have eq : j = i := hp (by rw [← (hf j).choose, hj, (he i).choose])
    exact eq ▸ hj.symm
  subst f
  funext i
  obtain ⟨h, ⟨v,hv⟩, h1⟩ := he i
  obtain ⟨_, _, h2⟩ := hf i
  let := (scalars (J.val.subschemeι ≫ proj X (test k A)) (e i)).toAlgebra
  exact coefficients_unique _ v hv _ _ h1 h2

section LocalAlgebra
variable {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] {n : ℕ}
local notation "mR" => Ideal.map (algebraMap A R) (maximalIdeal A)

/-- Lift the special fibre powers by Nakayama, then reduce the coordinates of -zⁿ. -/
lemma lift_powers [Module.Free A R] [Module.Finite A R] (z : R)
    (v : Module.Basis (Fin n) (A ⧸ maximalIdeal A) (R ⧸ mR))
    (hv : ∀ j, v j = Ideal.Quotient.mk mR z ^ j.val)
    (hz : Ideal.Quotient.mk mR z ^ n = 0) :
    (∃ w : Module.Basis (Fin n) A R, ∀ j, w j = z ^ j.val) ∧
    ∃! a : Fin n → maximalIdeal A, z ^ n + ∑ i, (a i).val • z ^ i.val = 0 := by
  let f : Fin n → R := fun j => z ^ j.val
  have hs : Submodule.span A (Set.range f) = ⊤ := by
    apply (quotient_span_eq_top_iff_span_eq_top _).mp
    rw [← Set.range_comp, show Ideal.Quotient.mk mR ∘ f = ⇑v by
      funext j; simp [f,hv]]
    exact v.span_eq
  have hc : Fintype.card (Fin n) = Module.finrank A R := by
    rw [← finrank_quotient_map, Module.finrank_eq_card_basis v]
  let w := basisOfTopLeSpanOfCardEqFinrank f hs.ge hc
  have hw : ∀ j, w j = z ^ j.val := by
    intro j
    unfold w
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  have hm (i) : w.repr (-(z ^ n)) i ∈ maximalIdeal A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← basisQuotient_repr]
    simp [hz]
  let a : Fin n → maximalIdeal A := fun i => ⟨_, hm i⟩
  have ha : z ^ n + ∑ i, (a i).val • z ^ i.val = 0 := by
    simp_rw [← hw]
    exact (congrArg (z ^ n + ·) (w.sum_repr (-(z ^ n)))).trans (add_neg_cancel _)
  exact ⟨⟨w,hw⟩, a, ha, fun b hb => coefficients_unique z w hw b a hb ha⟩

lemma quotient_equiv (a : Fin n → maximalIdeal A) (z : R)
    (v : Module.Basis (Fin n) A R) (hv : ∀ j, v j = z ^ j.val)
    (ha : z ^ n + ∑ i, (a i).val • z ^ i.val = 0) :
    ∃ e : AdjoinRoot (equation a) ≃ₐ[A] R, e (AdjoinRoot.root (equation a)) = z := by
  let f := AdjoinRoot.liftAlgHom (equation a) (Algebra.ofId A R) z
    (by exact (equation_iff a z).mpr ha)
  have hf : f (AdjoinRoot.root (equation a)) = z := AdjoinRoot.liftAlgHom_root _ _ _ _
  obtain ⟨w,hw⟩ := quotient_basis a
  have he : f.toLinearMap = (w.equiv v (Equiv.refl _)).toLinearMap := by
    apply w.ext
    intro i
    change f (w i) = (w.equiv v (Equiv.refl _)) (w i)
    rw [Module.Basis.equiv_apply, hw, map_pow, hf, hv]; rfl
  have hb : Function.Bijective f := by
    change Function.Bijective f.toLinearMap
    rw [he]
    exact (w.equiv v (Equiv.refl _)).bijective
  exact ⟨AlgEquiv.ofBijective f hb, hf⟩


lemma reduce_powers (a : Fin n → maximalIdeal A) (z : R)
    (v : Module.Basis (Fin n) A R) (hv : ∀ j, v j = z ^ j.val)
    (ha : z ^ n + ∑ i, (a i).val • z ^ i.val = 0) :
    (∃ w : Module.Basis (Fin n) (A ⧸ maximalIdeal A) (R ⧸ mR),
      ∀ j, w j = Ideal.Quotient.mk mR z ^ j.val) ∧ Ideal.Quotient.mk mR z ^ n = 0 := by
  let := Module.Finite.of_basis v
  let := Module.Free.of_basis v
  refine ⟨⟨basisQuotient v, fun j => by rw [basisQuotient_apply, hv, map_pow]⟩, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, eq_neg_of_add_eq_zero_left ha]
  apply (mR).neg_mem
  apply (mR).sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (a i).property)

end LocalAlgebra

/-- Assemble local special-fibre calculations into a unique tuple for the entire family. -/
lemma coordinates_of_fibres {X : SchemeOverRing k} {A : Type u} [CommRing A]
    [Algebra k A] [IsLocalRing A] {b d : ℕ} (J : Family X d (test k A))
    {P : Fin b → X.left} (hp : Function.Injective P) (t : Parameters (X := X) P)
    (n : Fin b → ℕ) (e : Fin b ≃ J.val.subscheme)
    (he : ∀ i, (J.val.subschemeι ≫ pullback.fst X.hom (test k A).hom) (e i) = P i)
    (h : ∀ i,
      let q := J.val.subschemeι ≫ pullback.fst X.hom (test k A).hom
      let R := J.val.subscheme.presheaf.stalk (e i)
      letI := (scalars (J.val.subschemeι ≫ proj X (test k A)) (e i)).toAlgebra
      let z : R := (q.stalkMap (e i)).hom ((he i).symm ▸ t i)
      let I := (maximalIdeal A).map (algebraMap A R)
      Module.Free A R ∧ Module.Finite A R ∧
        (∃ v : Module.Basis (Fin (n i)) (A ⧸ maximalIdeal A) (R ⧸ I),
          ∀ j, v j = Ideal.Quotient.mk I z ^ j.val) ∧
          Ideal.Quotient.mk I z ^ n i = 0) :
    ∃! a : Coeff n A, HasCoordinates J t a := by
  have hl (i : Fin b) :=
    letI := (scalars (J.val.subschemeι ≫ proj X (test k A)) (e i)).toAlgebra
    letI := (h i).1
    letI := (h i).2.1
    lift_powers (A := A) (R := J.val.subscheme.presheaf.stalk (e i)) _
      (h i).2.2.1.choose (h i).2.2.1.choose_spec (h i).2.2.2
  choose a ha using fun i => (hl i).2.exists
  have hc : HasCoordinates J t a := ⟨e, fun i => ⟨he i, (hl i).1, ha i⟩⟩
  exact ⟨a,hc,fun _ h' => HasCoordinates.unique hp h' hc⟩

section Parameter
open Polynomial
variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

lemma approximate (t : R) (h : ∀ x : R, ∃ c : k, t ∣ x - algebraMap k R c)
    (n : ℕ) (x : R) : ∃ p : k[X], t ^ n ∣ x - aeval t p := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c,y,hy⟩ := h x
    obtain ⟨p,r,hr⟩ := ih y
    refine ⟨C c + X * p, r, ?_⟩
    rw [map_add, map_mul, aeval_X, aeval_C, ← sub_sub, hy, ← mul_sub, hr, pow_succ', mul_assoc]

lemma reflects_power [IsDomain R] (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t)
    (n : ℕ) (p : k[X]) (h : t ^ n ∣ aeval t p) : X ^ n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    have hd : t ∣ aeval t p := dvd_trans (dvd_mul_right _ _) h
    have hc : t ∣ algebraMap k R (p.coeff 0) := by
      have he := congrArg (aeval t) (X_mul_divX_add p)
      rw [map_add, map_mul, aeval_X, aeval_C] at he
      rw [← he] at hd
      exact (dvd_add_right (dvd_mul_right _ _)).mp hd
    have hz : p.coeff 0 = 0 := by
      by_contra hn
      exact hu (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hn).map (algebraMap k R)))
    obtain ⟨q,rfl⟩ := X_dvd_iff.mpr hz
    rw [map_mul, aeval_X] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q ((mul_dvd_mul_iff_left ht).mp h))

/-- Evaluate a local parameter at a nilpotent element by finite approximation. -/
lemma parameter_map [IsDomain R] (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t)
    (h : ∀ x : R, ∃ c : k, t ∣ x - algebraMap k R c)
    (z : S) (hz : IsNilpotent z) : ∃! f : R →ₐ[k] S, f t = z := by
  obtain ⟨n,hn⟩ := hz
  let I := Ideal.span {t ^ n}
  let π := Ideal.Quotient.mkₐ k I
  let g := π.comp (aeval t)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p,hp⟩ := approximate t h n x
    exact ⟨p, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hp)).symm⟩
  have hk : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval z : k[X] →ₐ[k] S).toRingHom := by
    intro p hp
    change Ideal.Quotient.mk I (aeval t p) = 0 at hp
    obtain ⟨q,rfl⟩ := reflects_power t ht hu n p
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp))
    change aeval z _ = 0
    rw [map_mul, map_pow, aeval_X, hn, zero_mul]
  let f := (AlgHom.liftOfSurjective g hg (aeval z) hk).comp π
  have hf : f t = z := by
    have he := AlgHom.liftOfSurjective_apply g hg (aeval z) hk X
    unfold g at he
    rw [AlgHom.comp_apply, aeval_X, aeval_X] at he
    exact he
  refine ⟨f,hf,fun l hl => ?_⟩
  ext x
  obtain ⟨p,y,hy⟩ := approximate t h n x
  rw [sub_eq_iff_eq_add.mp hy]
  simp [hf,hl,hn, ← Polynomial.aeval_algHom_apply]

lemma parameter_map_local [IsDomain R] [IsLocalRing R]
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (t : R) (ht : t ≠ 0) (htm : Ideal.span {t} = maximalIdeal R)
    (z : S) (hz : IsNilpotent z) : ∃! f : R →ₐ[k] S, f t = z := by
  have hu : ¬IsUnit t := by
    intro h
    exact (maximalIdeal.isMaximal R).ne_top (htm.symm.trans (Ideal.span_singleton_eq_top.mpr h))
  refine parameter_map t ht hu (fun x => ?_) z hz
  obtain ⟨c,hc⟩ := hres (residue R x)
  refine ⟨c, Ideal.mem_span_singleton.mp ?_⟩
  rw [htm, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  exact sub_eq_zero.mpr hc.symm

end Parameter
end GeoVolumeTwo.DivSmooth

namespace GeoVolumeTwo.DivSmooth
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace TopCat.Presheaf

section Discrete
variable {Y : Scheme.{u}}

lemma germs_bijective (Y : Scheme.{u}) [DiscreteTopology Y] :
    Function.Bijective (fun s : Γ(Y, ⊤) => fun y : Y =>
      Y.presheaf.germ ⊤ y trivial s) := by
  constructor
  · intro s t h
    exact section_ext Y.sheaf ⊤ s t fun y _ => congrFun h y
  intro r
  let U : Y → Y.Opens := fun y => ⟨{y}, isOpen_discrete _⟩
  have hs (y : Y) : ∃ s : Γ(Y, U y), Y.presheaf.germ (U y) y (by exact rfl) s = r y := by
    obtain ⟨V,hy,s,h⟩ := Y.presheaf.exists_germ_eq (r y)
    have i : U y ≤ V := by
      intro z hz
      exact (show z = y from hz).symm ▸ hy
    exact ⟨Y.presheaf.map (homOfLE i).op s,
      (Y.presheaf.germ_res_apply (homOfLE i) y (by exact rfl) s).trans h⟩
  choose s hs using hs
  have hc : (⊤ : Y.Opens) ≤ iSup U := by
    intro y _
    exact Opens.mem_iSup.mpr ⟨y,rfl⟩
  have compat : IsCompatible Y.presheaf U s := by
    intro i j
    by_cases h : i = j
    · subst j
      congr 2
    apply section_ext Y.sheaf
    intro z hz
    exact (h ((show z = i from hz.1).symm.trans (show z = j from hz.2))).elim
  obtain ⟨a,ha,-⟩ := Y.sheaf.existsUnique_gluing' U ⊤ (fun y => (U y).leTop) hc s compat
  refine ⟨a, funext fun y => ?_⟩
  exact (Y.presheaf.germ_res_apply (U y).leTop y (by exact rfl) a).symm.trans
    ((congrArg (Y.presheaf.germ (U y) y (by exact rfl)) (ha y)).trans (hs y))

variable {A : Type u} [CommRing A] (p : Y ⟶ Spec (.of A))

abbrev globalScalars : A →+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom

def germLinear :
    letI := (globalScalars p).toAlgebra
    letI (y : Y) := (scalars p y).toAlgebra
    Γ(Y, ⊤) →ₗ[A] ∀ y : Y, Y.presheaf.stalk y :=
  letI := (globalScalars p).toAlgebra
  letI (y : Y) := (scalars p y).toAlgebra
  { toFun := fun s y => Y.presheaf.germ ⊤ y trivial s
    map_add' := fun s t => funext fun y => map_add (Y.presheaf.germ ⊤ y trivial).hom s t
    map_smul' := by
      intro a s
      funext y
      exact map_mul (Y.presheaf.germ ⊤ y trivial).hom (globalScalars p a) s }

lemma artinian_source [IsArtinianRing A] [IsFinite p] : IsArtinianScheme Y := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  let := (globalScalars p).toAlgebra
  have : Module.Finite A Γ(Y, ⊤) := p.finite_appTop.comp
    (RingHom.Finite.of_surjective (Scheme.ΓSpecIso (.of A)).inv.hom
      (ConcreteCategory.bijective_of_isIso _).2)
  have := IsArtinianRing.of_finite A Γ(Y, ⊤)
  have : IsLocallyArtinian Y := .of_isImmersion Y.isoSpec.hom
  exact ⟨⟩

open private AlgebraicGeometry.Scheme.Hom.finrank_eq_of_isAffine
  AlgebraicGeometry.IsAffine.finrank from Mathlib.AlgebraicGeometry.Morphisms.FlatRank

lemma globalFinite [IsFinite p] :
    letI := (globalScalars p).toAlgebra
    Module.Finite A Γ(Y, ⊤) :=
  p.finite_appTop.comp (RingHom.Finite.of_surjective (Scheme.ΓSpecIso (.of A)).inv.hom
    (ConcreteCategory.bijective_of_isIso _).2)

lemma globalFlat [Flat p] [IsAffine Y] :
    letI := (globalScalars p).toAlgebra
    Module.Flat A Γ(Y, ⊤) :=
  (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of A)).inv)).comp p.flat_appTop

lemma globalRank [IsLocalRing A] [IsFinite p] [Flat p] (x : Spec (.of A)) :
    letI := (globalScalars p).toAlgebra
    Module.finrank A Γ(Y, ⊤) = p.finrank x := by
  let := (globalScalars p).toAlgebra
  have : IsAffine Y := isAffine_of_isAffineHom p
  have := globalFinite p
  have := globalFlat p
  have : Module.Free A Γ(Y, ⊤) := Module.free_of_flat_of_isLocalRing
  rw [p.finrank_eq_of_isAffine]
  change _ = p.appTop.hom.finrank _
  refine Eq.trans ?_ (RingHom.finrank_comp_right_of_bijective
    (Scheme.ΓSpecIso (.of A)).inv.hom p.appTop.hom (ConcreteCategory.bijective_of_isIso _)
    p.finite_appTop p.flat_appTop _ _ rfl)
  change _ = (algebraMap A Γ(Y, ⊤)).finrank _
  rw [RingHom.finrank_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  rfl

variable [IsLocalRing A] [IsArtinianRing A] [IsFinite p] [Flat p]

omit [IsLocalRing A] in
lemma stalk_product :
    letI (y : Y) := (scalars p y).toAlgebra
    Module.Finite A (∀ y : Y, Y.presheaf.stalk y) ∧
      Module.Flat A (∀ y : Y, Y.presheaf.stalk y) := by
  let := (globalScalars p).toAlgebra
  let (y : Y) := (scalars p y).toAlgebra
  have : IsAffine Y := isAffine_of_isAffineHom p
  have := artinian_source p
  have := globalFinite p
  have := globalFlat p
  let e := LinearEquiv.ofBijective (germLinear p) (germs_bijective Y)
  exact ⟨Module.Finite.of_surjective (germLinear p) (germs_bijective Y).2,
    Module.Flat.of_retract e.symm.toLinearMap e.toLinearMap (by simp)⟩

lemma stalk_finite_free (y : Y) :
    letI := (scalars p y).toAlgebra
    Module.Finite A (Y.presheaf.stalk y) ∧ Module.Free A (Y.presheaf.stalk y) := by
  classical
  let (z : Y) := (scalars p z).toAlgebra
  obtain ⟨hf,ht⟩ := stalk_product p
  let M := fun z : Y => ↥(Y.presheaf.stalk z)
  let i := LinearMap.single A M y
  let r : (∀ z : Y, M z) →ₗ[A] M y := LinearMap.proj y
  have he : r.comp i = LinearMap.id := LinearMap.proj_comp_single_same A M y
  have hm : Module.Finite A (M y) :=
    Module.Finite.of_surjective r (fun a => ⟨i a, LinearMap.congr_fun he a⟩)
  have := Module.Flat.of_retract i r he
  exact ⟨hm, Module.free_of_flat_of_isLocalRing⟩

def multiplicity (y : Y) : ℕ :=
  letI := (scalars p y).toAlgebra
  Module.finrank A (Y.presheaf.stalk y)

lemma multiplicity_pos (y : Y) : 0 < multiplicity p y := by
  let := (scalars p y).toAlgebra
  obtain ⟨hf,hf'⟩ := stalk_finite_free p y
  exact (Module.finrank_pos_iff_of_free A (Y.presheaf.stalk y)).mpr inferInstance

lemma sum_multiplicity [Fintype Y] (x : Spec (.of A)) :
    ∑ y, multiplicity p y = p.finrank x := by
  let := (globalScalars p).toAlgebra
  let (y : Y) := (scalars p y).toAlgebra
  have := artinian_source p
  have hf (y : Y) := (stalk_finite_free p y).1
  have hg (y : Y) := (stalk_finite_free p y).2
  let e := LinearEquiv.ofBijective (germLinear p) (germs_bijective Y)
  exact (Module.finrank_pi_fintype A (M := fun y : Y => ↥(Y.presheaf.stalk y))).symm.trans
    (e.finrank_eq.symm.trans (globalRank p x))
end Discrete

section Special
open Polynomial IsDiscreteValuationRing
variable {k : Type u} [Field k] {R S : Type u} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

lemma special_powers [IsDomain R] [IsDiscreteValuationRing R] [IsLocalRing S]
    [IsArtinianRing S] (f : R →ₐ[k] S) (hf : Function.Surjective f)
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (t : R) (ht : Ideal.span {t} = IsLocalRing.maximalIdeal R) :
    (∃ w : Module.Basis (Fin (Module.finrank k S)) k S, ∀ j, w j = f t ^ j.val) ∧
      f t ^ Module.finrank k S = 0 := by
  have hirr := (irreducible_iff_uniformizer t).mpr ht.symm
  have := IsLocalHom.of_surjective f.toRingHom hf
  have hnil : IsNilpotent (f t) :=
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
      ((map_mem_nonunits_iff f.toRingHom t).mpr hirr.not_isUnit)
  have hk : RingHom.ker f.toRingHom ≠ ⊥ := by
    obtain ⟨m,hm⟩ := hnil
    intro he
    exact pow_ne_zero m hirr.ne_zero (by
      have hmem : t ^ m ∈ RingHom.ker f.toRingHom := by
        change f (t ^ m) = 0
        rwa [map_pow]
      rwa [he, Ideal.mem_bot] at hmem)
  obtain ⟨n,hn⟩ := ideal_eq_span_pow_irreducible hk hirr
  have hzero : f t ^ n = 0 := by
    rw [← map_pow]
    change t ^ n ∈ RingHom.ker f.toRingHom
    rw [hn]
    exact Ideal.subset_span (by simp)
  have heq : equation (0 : Fin n → maximalIdeal k) = X ^ n := by simp [equation]
  let g := AdjoinRoot.liftAlgHom (X ^ n : k[X]) (Algebra.ofId k S) (f t)
    (by change aeval (f t) (X ^ n : k[X]) = 0; simp [hzero])
  have hg (p : k[X]) : g (AdjoinRoot.mk _ p) = f (aeval t p) := by
    rw [← aeval_algHom_apply]
    rfl
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
    rw [hg] at ha
    change aeval t p ∈ RingHom.ker f.toRingHom at ha
    rw [hn, Ideal.mem_span_singleton] at ha
    exact AdjoinRoot.mk_eq_zero.mpr (reflects_power t hirr.ne_zero hirr.not_isUnit n p ha)
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := hf y
    have h (u : R) : ∃ c : k, t ∣ u - algebraMap k R c := by
      obtain ⟨c,hc⟩ := hres (residue R u)
      refine ⟨c, Ideal.mem_span_singleton.mp ?_⟩
      rw [ht, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hc.symm
    obtain ⟨p,hp⟩ := approximate t h n x
    refine ⟨AdjoinRoot.mk _ p, ?_⟩
    rw [hg, eq_comm, ← sub_eq_zero, ← map_sub]
    change x - aeval t p ∈ RingHom.ker f.toRingHom
    rw [hn, Ideal.mem_span_singleton]
    exact hp
  let e := AlgEquiv.ofBijective g ⟨hinj,hsur⟩
  have hb := quotient_basis (0 : Fin n → maximalIdeal k)
  rw [heq] at hb
  obtain ⟨w,hw⟩ := hb
  let v := w.map e.toLinearEquiv
  have hd : Module.finrank k S = n := by rw [Module.finrank_eq_card_basis v, Fintype.card_fin]
  rw [hd]
  refine ⟨⟨v,fun j => ?_⟩, hzero⟩
  change g (w j) = _
  rw [hw, map_pow, show g (AdjoinRoot.root _) = f t from AdjoinRoot.liftAlgHom_root _ _ _ _]
end Special
section Geometry
variable {k : Type u} [Field k] {X Y : Scheme.{u}}
open SchemeFoundations.Specs.IntegralSchemeDimension

lemma residue_surj [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    letI := (scalars p x).toAlgebra
    Function.Surjective (algebraMap k (ResidueField (X.presheaf.stalk x))) := by
  let := residueFieldAlgebra p x
  have : Algebra.IsAlgebraic k (X.residueField x) := trdeg_eq_zero_iff.mp (MODA03.closedTrdeg p x hx)
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := X.residueField x)).2

def stalkAlg (p : X ⟶ Spec (.of k)) (q : Y ⟶ X) (r : Y ⟶ Spec (.of k))
    (h : q ≫ p = r) (y : Y) :
    letI := (scalars p (q y)).toAlgebra
    letI := (scalars r y).toAlgebra
    X.presheaf.stalk (q y) →ₐ[k] Y.presheaf.stalk y := by

  letI := (scalars p (q y)).toAlgebra
  letI := (scalars r y).toAlgebra
  refine { (q.stalkMap y).hom with commutes' := ?_ }
  intro c
  subst r
  change (q.stalkMap y) (X.presheaf.germ ⊤ (q y) trivial (p.appTop _)) = scalars (q ≫ p) y c
  rw [q.germ_stalkMap_apply]
  simp only [scalars, Scheme.Hom.comp_appTop]
  rfl

lemma special_stalk [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    (q : Y ⟶ X) [IsClosedImmersion q] (r : Y ⟶ Spec (.of k)) [IsFinite r] [Flat r]
    (h : q ≫ p = r) (y : Y) (t : X.presheaf.stalk (q y))
    (ht : Ideal.span {t} = maximalIdeal (X.presheaf.stalk (q y))) :
    letI := (scalars r y).toAlgebra
    let z := (q.stalkMap y).hom t
    (∃ w : Module.Basis (Fin (multiplicity r y)) k (Y.presheaf.stalk y),
      ∀ j, w j = z ^ j.val) ∧ z ^ multiplicity r y = 0 := by
  have := artinian_source r
  have hx : IsClosed ({q y} : Set X) := by
    simpa using q.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := y))
  obtain ⟨hd,hv⟩ := MODA03.dvrOverField p (q y) hx
  have := SmoothOfRelativeDimension.smooth 1 p
  let := (scalars p (q y)).toAlgebra
  let := (scalars r y).toAlgebra
  have := (stalk_finite_free r y).1
  have := IsArtinianRing.of_finite k (Y.presheaf.stalk y)
  exact special_powers (stalkAlg p q r h y) (q.stalkMap_surjective y)
    (residue_surj p _ hx) t ht

end Geometry

variable {k : Type u} [Field k] {X : SchemeOverRing k} {d b : ℕ}

abbrev curveMap {A : Type u} [CommRing A] [Algebra k A]
    (J : Family X d (test k A)) :=
  J.val.subschemeι ≫ pullback.fst X.hom (test k A).hom

abbrev baseMap {A : Type u} [CommRing A] [Algebra k A]
    (J : Family X d (test k A)) :=
  J.val.subschemeι ≫ proj X (test k A)

lemma test_self : (test k k).hom = 𝟙 _ := by
  change Spec.map (𝟙 _) = _
  simp

lemma over_field (D : Family X d (test k k)) :
    curveMap D ≫ X.hom = baseMap D := by
  unfold curveMap baseMap proj
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact (congrArg (fun g => baseMap D ≫ g) test_self).trans (Category.comp_id _)

lemma special_closed (D : Family X d (test k k)) : IsClosedImmersion (curveMap D) := by
  have : IsIso (test k k).hom := by rw [test_self]; infer_instance
  unfold curveMap
  infer_instance

lemma support_data [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    (D : Family X d (test k k)) :
    ∃ (b : ℕ) (P : Fin b → X.left) (n : Fin b → ℕ),
      Function.Injective P ∧ (∀ i, IsClosed ({P i} : Set X.left)) ∧
      (∀ i, 0 < n i) ∧ (∑ i, n i) = d ∧
      (∃ t : Parameters (X := X) P, Uniformizers t) ∧
      ∀ t : Parameters (X := X) P, Uniformizers t → HasCoordinates D t (n := n) 0 := by
  classical
  have : SmoothOfRelativeDimension 1 X.hom := hX.1.2
  have := special_closed D
  obtain ⟨hf, ht, _, hr⟩ := D.property
  have := artinian_source (A := k) (baseMap D)
  let := Fintype.ofFinite D.val.subscheme
  let e := (Fintype.equivFin D.val.subscheme).symm
  let P := fun i => curveMap D (e i)
  let n := fun i => multiplicity (A := k) (baseMap D) (e i)
  have hc (i) : IsClosed ({P i} : Set X.left) := by
    simpa [P] using (curveMap D).isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := e i))
  refine ⟨_,P,n,(curveMap D).isClosedEmbedding.injective.comp e.injective,hc,
    fun i => multiplicity_pos (A := k) (baseMap D) (e i), ?_, ?_, ?_⟩
  · let x := IsLocalRing.closedPoint k
    exact (Equiv.sum_comp e (multiplicity (A := k) (baseMap D))).trans
      ((sum_multiplicity (A := k) (baseMap D) x).trans (hr x))
  · have hu (i) : ∃ t : X.left.presheaf.stalk (P i),
        Ideal.span {t} = maximalIdeal (X.left.presheaf.stalk (P i)) := by
      obtain ⟨hd,hv⟩ := MODA03.dvrOverField X.hom (P i) (hc i)
      obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.left.presheaf.stalk (P i))
      exact ⟨t,ht.maximalIdeal_eq.symm⟩
    exact ⟨fun i => (hu i).choose, fun i => (hu i).choose_spec⟩
  · intro t ht'
    refine ⟨e, fun i => ⟨rfl, ?_⟩⟩
    obtain ⟨hw,hz⟩ := special_stalk X.hom (curveMap D) (baseMap D) (over_field D)
      (e i) (t i) (ht' i)
    let := (scalars (A := k) (baseMap D) (e i)).toAlgebra
    refine ⟨hw, ?_⟩
    change (curveMap D).stalkMap (e i) (t i) ^ n i + ∑ j : Fin (n i), (0 : k) • ((curveMap D).stalkMap (e i) (t i)) ^ j.val = 0
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    exact hz

open SchemeFoundations.ProperIntersectionTorCycle
open private ker_spec_stalkMap globalToStalk globalToStalk_congr from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

section Reduction
variable {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]

omit [IsArtinianRing A] in
lemma ker_reduction {V Y : Scheme.{u}} (p : Y ⟶ Spec (.of A)) (q : V ⟶ Spec (.of k))
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A)
    (i : V ⟶ Y) (sq : IsPullback i q p (reduction ε).left) (v : V) :
    RingHom.ker (i.stalkMap v).hom = (maximalIdeal A).map (scalars p (i v)) := by
  let μ := CommRingCat.ofHom ε.toRingHom
  have hμ : Function.Surjective μ := fun y => ⟨algebraMap k A y, ε.commutes y⟩
  have : IsClosedImmersion (reduction ε).left := IsClosedImmersion.spec_of_surjective μ hμ
  have he : p (i v) = Spec.map μ (q v) := congrArg (fun l : V ⟶ Spec (.of A) => l v) sq.w
  let c := ((Spec (.of A)).presheaf.stalkCongr (.of_eq he)).hom
  rw [ker_stalkMap_of_isPullback sq v he]
  change (RingHom.ker (c ≫ (Spec.map μ).stalkMap (q v)).hom).map (p.stalkMap (i v)).hom = _
  rw [CommRingCat.hom_comp, ← RingHom.comap_ker, ker_spec_stalkMap μ hμ (q v)]
  have he' : globalToStalk (.of A) (p (i v)) ≫ c = globalToStalk (.of A) (Spec.map μ (q v)) :=
    globalToStalk_congr _ he
  rw [← he', CommRingCat.hom_comp, ← Ideal.map_map,
    Ideal.comap_map_of_surjective _ (ConcreteCategory.bijective_of_isIso c).2]
  change Ideal.map _ (_ ⊔ RingHom.ker c.hom) = _
  rw [
    (RingHom.injective_iff_ker_eq_bot c.hom).mp (ConcreteCategory.bijective_of_isIso c).1,
    sup_bot_eq, Ideal.map_map, ← CommRingCat.hom_comp]
  change (RingHom.ker ε.toRingHom).map _ = _
  rw [hε]
  unfold globalToStalk scalars
  rw [Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

lemma reduction_square (J : Family X d (test k A)) (D : Family X d (test k k))
    (ε : A →ₐ[k] k) (h : inverseIdeal X (reduction ε) J.val = D.val) :
    ∃ i : D.val.subscheme ⟶ J.val.subscheme,
      IsPullback i (baseMap D) (baseMap J) (reduction ε).left ∧
      i ≫ curveMap J = curveMap D ∧ IsClosedImmersion i ∧ Function.Bijective i := by
  have hD : (⟨_,(HilbFunctor.laws X d).stable (reduction ε) J⟩ : Family X d (test k k)) = D :=
    Subtype.ext h
  subst D
  obtain ⟨i,hi⟩ := HilbFunctor.kerSquare J.val.subschemeι (change X (reduction ε))
  have sq := hi.paste_vert (HilbFunctor.changeSquare X (reduction ε))
  have hc : IsClosedImmersion (reduction ε).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ε.toRingHom)
      (fun y => ⟨algebraMap k A y, ε.commutes y⟩)
  have hci : IsClosedImmersion i := MorphismProperty.of_isPullback sq.flip hc
  refine ⟨i,sq,?_,hci,i.isClosedEmbedding.injective,?_⟩
  · unfold curveMap
    rw [← Category.assoc, hi.w, Category.assoc]
    simp [inverseIdeal, change]
  · intro y
    obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback sq y (closedPoint k)
      (Ring.KrullDimLE.subsingleton_primeSpectrum A |>.elim _ _)
    exact ⟨z,hz⟩


omit [IsLocalRing A] [IsArtinianRing A] in
lemma scalars_square {V Y : Scheme.{u}} (p : Y ⟶ Spec (.of A)) (q : V ⟶ Spec (.of k))
    (ε : A →ₐ[k] k) (i : V ⟶ Y) (sq : IsPullback i q p (reduction ε).left) (v : V)
    (a : A) : (i.stalkMap v).hom (scalars p (i v) a) = scalars q v (ε a) := by
  have h : (Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ i.appTop =
      CommRingCat.ofHom ε.toRingHom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop, sq.w, Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom ε.toRingHom)).appTop ≫ _ = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change i.stalkMap v (Y.presheaf.germ ⊤ (i v) trivial (p.appTop _)) = _
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact congrArg (V.presheaf.germ ⊤ v trivial) (congrArg (fun g => (CommRingCat.Hom.hom g) a) h)

lemma mod_equiv {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C)
    (hf : Function.Surjective f) (I : Ideal B) (he : RingHom.ker f = I) :
    ∃ e : B ⧸ I ≃+* C, ∀ x, e (Ideal.Quotient.mk I x) = f x := by
  subst I
  exact ⟨RingHom.quotientKerEquivOfSurjective hf,fun _ => rfl⟩

omit [IsArtinianRing A] in
lemma powers_mod_iff {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra k C]
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A)
    (f : B →+* C) (hf : Function.Surjective f)
    (hk : RingHom.ker f = (maximalIdeal A).map (algebraMap A B))
    (hs : ∀ a, f (algebraMap A B a) = algebraMap k C (ε a))
    {n : ℕ} (z : B)
    : ((∃ w : Module.Basis (Fin n) k C, ∀ j, w j = f z ^ j.val) ∧ f z ^ n = 0) ↔
    let I := (maximalIdeal A).map (algebraMap A B)
    (∃ v : Module.Basis (Fin n) (A ⧸ maximalIdeal A) (B ⧸ I),
      ∀ j, v j = Ideal.Quotient.mk I z ^ j.val) ∧ Ideal.Quotient.mk I z ^ n = 0 := by
  let I := (maximalIdeal A).map (algebraMap A B)
  obtain ⟨e,he⟩ := mod_equiv ε.toRingHom (fun y => ⟨algebraMap k A y, ε.commutes y⟩) _ hε
  obtain ⟨g,hg⟩ := mod_equiv f hf I hk
  let := Algebra.compHom C e.toRingHom
  have hc (a : A ⧸ maximalIdeal A) :
      g (algebraMap (A ⧸ maximalIdeal A) (B ⧸ I) a) = algebraMap (A ⧸ maximalIdeal A) C a := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change g (Ideal.Quotient.mk I (algebraMap A B x)) =
      algebraMap k C (e (Ideal.Quotient.mk _ x))
    rw [hg, he]
    exact hs x
  let l : (B ⧸ I) ≃ₐ[A ⧸ maximalIdeal A] C := {g with commutes' := hc}
  have hc' (c : k) (x : C) : e.symm c • x = c • x := by
    change e (e.symm c) • x = c • x
    rw [e.apply_symm_apply]
  constructor
  · rintro ⟨⟨w,hw⟩,hz⟩
    refine ⟨⟨(w.mapCoeffs e.symm hc').map l.symm.toLinearEquiv, fun j => ?_⟩, ?_⟩
    · rw [Module.Basis.map_apply, Module.Basis.mapCoeffs_apply, hw]
      apply l.injective
      change l (l.symm _) = g _
      rw [l.apply_symm_apply, map_pow, hg]
    · apply g.injective
      rw [map_pow, hg, hz, map_zero]
  · rintro ⟨⟨v,hv⟩,hz⟩
    have hc'' (a : A ⧸ maximalIdeal A) (x : C) : e a • x = a • x := rfl
    refine ⟨⟨(v.map l.toLinearEquiv).mapCoeffs e hc'', fun j => ?_⟩, ?_⟩
    · rw [Module.Basis.mapCoeffs_apply, Module.Basis.map_apply, hv]
      change g _ = _
      rw [map_pow,hg]
    · rw [← hg, ← map_pow, hz, map_zero]

lemma pull_parameter {V Y Z : Scheme.{u}} (i : V ⟶ Y) (g : Y ⟶ Z) (f : V ⟶ Z)
    (h : i ≫ g = f) (v : V) (x : Z) (e : f v = x) (t : Z.presheaf.stalk x)
    (e' : g (i v) = x) :
    (i.stalkMap v).hom ((g.stalkMap (i v)).hom (e'.symm ▸ t)) =
      (f.stalkMap v).hom (e.symm ▸ t) := by
  subst f x
  rw [Scheme.Hom.stalkMap_comp]
  rfl

lemma reduced_stalk {D : Family X d (test k k)} {J : Family X d (test k A)}
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A)
    (i : D.val.subscheme ⟶ J.val.subscheme) [IsClosedImmersion i]
    (sq : IsPullback i (baseMap D) (baseMap J) (reduction ε).left)
    (y : D.val.subscheme) (m : ℕ) (z : J.val.subscheme.presheaf.stalk (i y))
    (h : letI := (scalars (A := k) (baseMap D) y).toAlgebra
         let z₀ := (i.stalkMap y).hom z
         (∃ w : Module.Basis (Fin m) k (D.val.subscheme.presheaf.stalk y),
            ∀ l, w l = z₀ ^ l.val) ∧ z₀ ^ m = 0) :
    let R := J.val.subscheme.presheaf.stalk (i y)
    letI := (scalars (A := A) (baseMap J) (i y)).toAlgebra
    let I := (maximalIdeal A).map (algebraMap A R)
    Module.Free A R ∧ Module.Finite A R ∧
        (∃ v : Module.Basis (Fin m) (A ⧸ maximalIdeal A) (R ⧸ I),
          ∀ j, v j = Ideal.Quotient.mk I z ^ j.val) ∧
          Ideal.Quotient.mk I z ^ m = 0 := by
  let := (scalars (A := k) (baseMap D) y).toAlgebra
  let := (scalars (A := A) (baseMap J) (i y)).toAlgebra
  obtain ⟨hf,ht,-⟩ := J.property
  obtain ⟨hm,hr⟩ := stalk_finite_free (A := A) (baseMap J) (i y)
  obtain ⟨⟨w,hw⟩,hz⟩ := h
  exact ⟨hr,hm,(powers_mod_iff ε hε (i.stalkMap y).hom (i.stalkMap_surjective y)
    (ker_reduction (baseMap J) (baseMap D) ε hε i sq y)
    (scalars_square (baseMap J) (baseMap D) ε i sq y) (n := m) z).mp ⟨⟨w,hw⟩,hz⟩⟩
lemma coefficients_exist {D : Family X d (test k k)} {P : Fin b → X.left}
    (hp : Function.Injective P) {t : Parameters (X := X) P} {n : Fin b → ℕ}
    (hD : HasCoordinates D t (n := n) 0)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A)
    (J : Deformation D ε) : ∃! a : Coeff n A, HasCoordinates J.val t a := by
  obtain ⟨i,sq,hq,hi,hbij⟩ := reduction_square J.val D ε J.property
  obtain ⟨e,he⟩ := hD
  let e' := e.trans (Equiv.ofBijective i hbij)
  have hpoint (j) : curveMap J.val (e' j) = P j :=
    (congrArg (fun f : D.val.subscheme ⟶ X.left => f (e j)) hq).trans (he j).choose
  apply coordinates_of_fibres J.val hp t n e' hpoint
  intro j
  let z := ((curveMap J.val).stalkMap (i (e j))).hom ((hpoint j).symm ▸ t j)
  let := (scalars (A := k) (baseMap D) (e j)).toAlgebra
  obtain ⟨h,⟨w,hw⟩,hz⟩ := he j
  have hz' := pull_parameter i (curveMap J.val) (curveMap D) hq (e j) _ h (t j) (hpoint j)
  apply reduced_stalk (D := D) (J := J.val) ε hε i sq (e j) (n j) z
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro m
    exact (hw m).trans (congrArg (fun x => x ^ m.val) hz'.symm)
  · let z₀ := (curveMap D).stalkMap (e j) (h.symm ▸ t j)
    change z₀ ^ n j + ∑ l : Fin (n j), (0 : k) • z₀ ^ l.val = 0 at hz
    simp only [zero_smul, Finset.sum_const_zero, add_zero] at hz
    exact (congrArg (fun x => x ^ n j) hz').trans hz

end Reduction
section Comparison
variable {A : Type u} [CommRing A] [Algebra k A]
  {V Y Z : Scheme.{u}}

lemma fromStalk_injective (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(Y, U)) (hs : (Y.fromSpecStalk y).app U s = 0) :
    Y.presheaf.germ U y hy s = 0 := by
  have he := Scheme.preimage_eq_top_of_closedPoint_mem (Y.fromSpecStalk y)
    (U := U) (by rwa [Scheme.fromSpecStalk_closedPoint])
  have hi : IsIso (homOfLE (le_top : (Y.fromSpecStalk y) ⁻¹ᵁ U ≤ ⊤)) := by
    rw [he]
    exact inferInstanceAs (IsIso (𝟙 _))
  rw [Scheme.fromSpecStalk_app hy, CommRingCat.comp_apply] at hs
  exact (ConcreteCategory.bijective_of_isIso _).1 (hs.trans (map_zero _).symm)

lemma ker_le_of_stalk (f : Y ⟶ Z) (g : V ⟶ Z) [QuasiCompact f]
    (h : ∀ y : Y, ∃ i : Spec (Y.presheaf.stalk y) ⟶ V,
      i ≫ g = Y.fromSpecStalk y ≫ f) : g.ker ≤ f.ker := by
  intro U
  rw [f.ker_apply]
  intro s hs
  change f.app U.val s = 0
  apply section_ext Y.sheaf
  intro y hy
  rw [map_zero]
  apply fromStalk_injective y _ hy
  obtain ⟨i,hi⟩ := h y
  have hm := ((i.le_ker_comp g) U) hs
  rw [hi] at hm
  have ha := (Y.fromSpecStalk y ≫ f).ideal_ker_le U hm
  change (Y.fromSpecStalk y ≫ f).app U.val s = 0 at ha
  rw [Scheme.Hom.comp_app, CommRingCat.comp_apply] at ha
  exact ha

lemma stalk_base (p : Y ⟶ Spec (.of A)) (y : Y) :
    Y.fromSpecStalk y ≫ p = Spec.map (CommRingCat.ofHom (scalars p y)) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq, ← Spec.map_comp,
    Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

def atPoint (f : Y ⟶ Z) (y : Y) {x : Z} (h : f y = x) :
    Z.presheaf.stalk x →+* Y.presheaf.stalk y :=
  h ▸ (f.stalkMap y).hom

lemma atPoint_apply (f : Y ⟶ Z) (y : Y) {x : Z} (h : f y = x) (t : Z.presheaf.stalk x) :
    atPoint f y h t = (f.stalkMap y).hom (h.symm ▸ t) := by subst x; rfl

lemma stalk_curve (f : Y ⟶ Z) (y : Y) {x : Z} (h : f y = x) :
    Y.fromSpecStalk y ≫ f =
      Spec.map (CommRingCat.ofHom (atPoint f y h)) ≫ Z.fromSpecStalk x := by
  subst x
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm

lemma atPoint_scalar (p : Z ⟶ Spec (.of k)) (f : Y ⟶ Z) (q : Y ⟶ Spec (.of A))
    (hf : f ≫ p = q ≫ (test k A).hom) (y : Y) {x : Z} (h : f y = x) (c : k) :
    atPoint f y h (scalars p x c) = scalars q y (algebraMap k A c) := by
  subst x
  let := (scalars p (f y)).toAlgebra
  let := (scalars (q ≫ (test k A).hom) y).toAlgebra
  have e := (stalkAlg p f (q ≫ (test k A).hom) hf y).commutes c
  change atPoint f y rfl (scalars p (f y) c) = scalars (q ≫ (test k A).hom) y c at e
  rw [e]
  unfold scalars
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop ≫
    q.appTop ≫ _).hom c = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl


lemma over_base (J : Family X d (test k A)) :
    curveMap J ≫ X.hom = baseMap J ≫ (test k A).hom := by
  unfold curveMap baseMap proj
  rw [Category.assoc, pullback.condition, Category.assoc]

variable [IsLocalRing A] [IsArtinianRing A]

def Model {R : Type u} [CommRing R] (p : A →+* R) (z : R)
    {m : ℕ} (a : Fin m → maximalIdeal A) : Prop :=
  letI := p.toAlgebra
  (∃ w : Module.Basis (Fin m) A R, ∀ l, w l = z ^ l.val) ∧
    z ^ m + ∑ l, (a l).val • z ^ l.val = 0

lemma model_compare {R S T : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [CommRing S] [CommRing T] (p : A →+* S) (q : A →+* T)
    (f : R →+* S) (g : R →+* T)
    (hf : ∀ c, f (algebraMap k R c) = p (algebraMap k A c))
    (hg : ∀ c, g (algebraMap k R c) = q (algebraMap k A c))
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (t : R) (ht : Ideal.span {t} = maximalIdeal R)
    {m : ℕ} (a : Fin m → maximalIdeal A) (hs : Model p (f t) a) (ht' : Model q (g t) a) :
    ∃ l : S →+* T, l.comp p = q ∧ l.comp f = g := by
  let := p.toAlgebra
  let := q.toAlgebra
  obtain ⟨⟨u,hu⟩,h1⟩ := hs
  obtain ⟨⟨v,hv⟩,h2⟩ := ht'
  obtain ⟨e,he⟩ := quotient_equiv a (f t) u hu h1
  obtain ⟨e',he'⟩ := quotient_equiv a (g t) v hv h2
  let l := e.symm.trans e'
  refine ⟨l.toRingEquiv.toRingHom, RingHom.ext l.commutes, ?_⟩
  let := (q.comp (algebraMap k A)).toAlgebra
  let φ : R →ₐ[k] T := { l.toRingEquiv.toRingHom.comp f with
    commutes' := fun c => by
      change l (f (algebraMap k R c)) = q (algebraMap k A c)
      rw [hf]
      exact l.commutes _ }
  let ψ : R →ₐ[k] T := { g with commutes' := hg }
  have hφ : φ t = g t := by
    change e' (e.symm (f t)) = g t
    rw [← he, AlgEquiv.symm_apply_apply, he']
  have hne := ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht.symm).ne_zero
  have eq : φ = ψ := (parameter_map_local hres t hne ht (g t)
    (nilpotent_of_relation a (g t) h2)).unique hφ rfl
  exact congrArg AlgHom.toRingHom eq

omit [IsLocalRing A] [IsArtinianRing A] in
lemma point_factor (J K : Family X d (test k A)) (y : J.val.subscheme) (v : K.val.subscheme)
    {x : X.left} (hy : curveMap J y = x) (hv : curveMap K v = x)
    (l : K.val.subscheme.presheaf.stalk v →+* J.val.subscheme.presheaf.stalk y)
    (hp : l.comp (scalars (A := A) (baseMap K) v) = scalars (A := A) (baseMap J) y)
    (hq : l.comp (atPoint (curveMap K) v hv) = atPoint (curveMap J) y hy) :
    ∃ i : Spec (J.val.subscheme.presheaf.stalk y) ⟶ K.val.subscheme,
      i ≫ K.val.subschemeι = J.val.subscheme.fromSpecStalk y ≫ J.val.subschemeι := by
  refine ⟨Spec.map (CommRingCat.ofHom l) ≫ K.val.subscheme.fromSpecStalk v, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc]
    change Spec.map (CommRingCat.ofHom l) ≫ K.val.subscheme.fromSpecStalk v ≫ curveMap K =
      J.val.subscheme.fromSpecStalk y ≫ curveMap J
    rw [stalk_curve _ _ hv, stalk_curve _ _ hy, ← Category.assoc, ← Spec.map_comp, ← hq]
    rfl
  · simp only [Category.assoc]
    change Spec.map (CommRingCat.ofHom l) ≫ K.val.subscheme.fromSpecStalk v ≫ baseMap K =
      J.val.subscheme.fromSpecStalk y ≫ baseMap J
    rw [stalk_base (A := A), stalk_base (A := A), ← Spec.map_comp, ← hp]
    rfl

omit [IsArtinianRing A] in
lemma coordinate_models {P : Fin b → X.left} {n : Fin b → ℕ}
    {t : Parameters (X := X) P} {a : Coeff n A}
    {J : Family X d (test k A)} (h : HasCoordinates J t a) :
    ∃ e : Fin b ≃ J.val.subscheme, ∀ j, ∃ h : curveMap J (e j) = P j,
      Model (scalars (A := A) (baseMap J) (e j)) (atPoint (curveMap J) (e j) h (t j)) (a j) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,fun j => ?_⟩
  obtain ⟨h,h'⟩ := he j
  refine ⟨h,?_⟩
  rw [atPoint_apply]
  exact h'

lemma coordinate_le [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {P : Fin b → X.left} (hc : ∀ j, IsClosed ({P j} : Set X.left))
    {n : Fin b → ℕ} {t : Parameters (X := X) P} (ht : Uniformizers t)
    {a : Coeff n A} {J K : Family X d (test k A)}
    (hJ : HasCoordinates J t a) (hK : HasCoordinates K t a) : K.val ≤ J.val := by
  have : SmoothOfRelativeDimension 1 X.hom := hX.1.2
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨e,he⟩ := coordinate_models hJ
  obtain ⟨e',he'⟩ := coordinate_models hK
  rw [← K.val.ker_subschemeι, ← J.val.ker_subschemeι]
  apply ker_le_of_stalk
  intro y
  obtain ⟨j,rfl⟩ := e.surjective y
  obtain ⟨h1,hm⟩ := he j
  obtain ⟨h2,hm'⟩ := he' j
  obtain ⟨hd,hv⟩ := MODA03.dvrOverField X.hom (P j) (hc j)
  let := (scalars X.hom (P j)).toAlgebra
  obtain ⟨l,hl,hl'⟩ := model_compare (scalars (A := A) (baseMap K) (e' j))
    (scalars (A := A) (baseMap J) (e j)) (atPoint (curveMap K) (e' j) h2)
    (atPoint (curveMap J) (e j) h1)
    (atPoint_scalar X.hom _ _ (over_base K) _ h2)
    (atPoint_scalar X.hom _ _ (over_base J) _ h1)
    (residue_surj X.hom (P j) (hc j)) (t j) (ht j) (a j) hm' hm
  exact point_factor J K _ _ h1 h2 l hl hl'

lemma coordinates_injective [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {P : Fin b → X.left} (hc : ∀ j, IsClosed ({P j} : Set X.left))
    {n : Fin b → ℕ} {t : Parameters (X := X) P} (ht : Uniformizers t)
    {a : Coeff n A} {J K : Family X d (test k A)}
    (hJ : HasCoordinates J t a) (hK : HasCoordinates K t a) : J = K :=
  Subtype.ext (le_antisymm (coordinate_le hX hc ht hK hJ) (coordinate_le hX hc ht hJ hK))

lemma coordinate_embedding [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {P : Fin b → X.left} (hp : Function.Injective P)
    (hc : ∀ j, IsClosed ({P j} : Set X.left))
    {n : Fin b → ℕ} {t : Parameters (X := X) P} (ht : Uniformizers t)
    {D : Family X d (test k k)} (hD : HasCoordinates D t (n := n) 0)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A) :
    ∃ E : Deformation D ε ↪ Coeff n A, ∀ J a, E J = a ↔ HasCoordinates J.val t a := by
  choose f hf using fun J => (coefficients_exist hp hD ε hε J).exists
  have hi : Function.Injective f := by
    intro J K h
    have hJ := hf J
    rw [h] at hJ
    exact Subtype.ext (coordinates_injective hX hc ht hJ (hf K))
  exact ⟨⟨f,hi⟩, fun J a => ⟨fun h => h ▸ hf J, fun h => HasCoordinates.unique hp (hf J) h⟩⟩
end Comparison
section Converse
variable {A : Type u} [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]

lemma reduction_coordinates {J : Family X d (test k A)} {P : Fin b → X.left}
    {n : Fin b → ℕ} {t : Parameters (X := X) P} {a : Coeff n A} (h : HasCoordinates J t a)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A)
    (D : Family X d (test k k)) (hd : inverseIdeal X (reduction ε) J.val = D.val) :
    HasCoordinates D t (n := n) 0 := by
  obtain ⟨i,sq,hq,hi,hbij⟩ := reduction_square J D ε hd
  obtain ⟨e,he⟩ := coordinate_models h
  let e' := e.trans (Equiv.ofBijective i hbij).symm
  refine ⟨e',fun j => ?_⟩
  have h' : ∃ h : curveMap J (i (e' j)) = P j,
      Model (scalars (A := A) (baseMap J) (i (e' j)))
        (atPoint (curveMap J) (i (e' j)) h (t j)) (a j) := by
    rw [show i (e' j) = e j from (Equiv.ofBijective i hbij).apply_symm_apply _]
    exact he j
  obtain ⟨h1,⟨w,hw⟩,hz⟩ := h'
  have h2 : curveMap D (e' j) = P j :=
    (congrArg (fun f : D.val.subscheme ⟶ X.left => f (e' j)) hq.symm).trans h1
  let z := atPoint (curveMap J) (i (e' j)) h1 (t j)
  let := (scalars (A := k) (baseMap D) (e' j)).toAlgebra
  let := (scalars (A := A) (baseMap J) (i (e' j))).toAlgebra
  have hp := (powers_mod_iff ε hε (i.stalkMap (e' j)).hom (i.stalkMap_surjective _)
    (ker_reduction (baseMap J) (baseMap D) ε hε i sq (e' j))
    (scalars_square (baseMap J) (baseMap D) ε i sq (e' j)) (n := n j) z).mpr
      (reduce_powers (a j) z w hw hz)
  have h3 : (i.stalkMap (e' j)).hom z =
      (curveMap D).stalkMap (e' j) (h2.symm ▸ t j) := by
    unfold z
    rw [atPoint_apply]
    exact pull_parameter i _ _ hq _ _ h2 _ h1
  rw [h3] at hp
  refine ⟨h2,hp.1,?_⟩
  let z₀ := (curveMap D).stalkMap (e' j) (h2.symm ▸ t j)
  change z₀ ^ n j + ∑ l : Fin (n j), (0 : k) • z₀ ^ l.val = 0
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  exact hp.2

end Converse

section Construction
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsArtinianRing A]

open Polynomial in
lemma model_local {m : ℕ} (a : Fin m → maximalIdeal A) (hm : 0 < m) :
    IsLocalRing (AdjoinRoot (equation a)) := by
  let B := AdjoinRoot (equation a)
  have hn : Nontrivial B := by
    obtain ⟨w,-⟩ := quotient_basis a
    exact ⟨_,_,w.ne_zero ⟨0,hm⟩⟩
  refine (((Ring.krullDimLE_zero_and_isLocalRing_tfae B).out 3 1 rfl rfl).mp ?_).2
  intro x
  refine ⟨fun h => h.not_isUnit, fun h => ?_⟩
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have he : AdjoinRoot.mk (equation a) p =
      AdjoinRoot.root (equation a) * AdjoinRoot.mk (equation a) p.divX +
      algebraMap A B (p.coeff 0) := by
    have he := congrArg (AdjoinRoot.mk (equation a)) (X_mul_divX_add p)
    rw [map_add, map_mul] at he
    exact he.symm
  rw [he] at h ⊢
  have hu : IsNilpotent (AdjoinRoot.root (equation a) * AdjoinRoot.mk (equation a) p.divX) :=
    (Commute.all _ _).isNilpotent_mul_right (quotient_nilpotent a)
  have hn' : ¬IsUnit (p.coeff 0) :=
    fun h' => h (hu.isUnit_add_right_of_commute (h'.map (algebraMap A B)) (Commute.all _ _))
  exact (nilradical B).add_mem hu ((Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr hn').map (algebraMap A B))

variable {B : Type u} [CommRing B] [Algebra A B]
variable [Algebra k A] {Y : Scheme.{u}}

omit [IsArtinianRing A] in
lemma model_pull {R : Type u} [CommRing R] (p : A →+* R)
    (l : R →+* B) (hl : Function.Bijective l) (hp : l.comp p = algebraMap A B)
    {m : ℕ} (a : Fin m → maximalIdeal A) (z : R)
    (w : Module.Basis (Fin m) A B) (hw : ∀ j, w j = l z ^ j.val)
    (hz : l z ^ m + ∑ j, (a j).val • l z ^ j.val = 0) :
    Model p z a := by
  let := p.toAlgebra
  let e : R ≃ₐ[A] B := { RingEquiv.ofBijective l hl with
    commutes' := fun c => DFunLike.congr_fun hp c }
  refine ⟨⟨w.map e.symm.toLinearEquiv,fun j => ?_⟩,?_⟩
  · rw [Module.Basis.map_apply, hw]
    change e.symm (e z ^ _) = _
    rw [map_pow, AlgEquiv.symm_apply_apply]
  · apply e.injective
    simp only [map_add, map_sum, map_pow, map_zero, map_smul]
    exact hz

omit [IsLocalRing A] [IsArtinianRing A] in
lemma scalars_spec {B : Type u} [CommRing B] [IsLocalRing B]
    (p : Y ⟶ Spec (.of A)) (j : Spec (.of B) ⟶ Y) (f : A →+* B)
    (h : j ≫ p = Spec.map (CommRingCat.ofHom f)) :
    (Scheme.stalkClosedPointTo j).hom.comp (scalars p (closedPoint B |> j)) = f := by
  suffices CommRingCat.ofHom (scalars p (j (closedPoint B))) ≫ Scheme.stalkClosedPointTo j = CommRingCat.ofHom f from congrArg CommRingCat.Hom.hom this
  apply Spec.map_inj.mp
  rw [Spec.map_comp, ← stalk_base, ← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, h]

omit [IsLocalRing A] [IsArtinianRing A] in
lemma component_root {B : Type u} [CommRing B] [IsLocalRing B]
    (g : Y ⟶ X.left) (j : Spec (.of B) ⟶ Y) {x : X.left}
    (f : X.left.presheaf.stalk x →+* B) [IsLocalHom f]
    (h : j ≫ g = Spec.map (CommRingCat.ofHom f) ≫ X.left.fromSpecStalk x) :
    ∃ he : g (j (closedPoint B)) = x,
      (Scheme.stalkClosedPointTo j).hom.comp (atPoint g _ he) = f := by
  have he : g (j (closedPoint B)) = x := by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, Spec_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint
  refine ⟨he, ?_⟩
  have hc : CommRingCat.ofHom (atPoint g _ he) ≫ Scheme.stalkClosedPointTo j =
      CommRingCat.ofHom f := by
    apply Spec.map_inj.mp
    apply (cancel_mono (X.left.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, ← stalk_curve, ← Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, h]
  exact congrArg CommRingCat.Hom.hom hc

omit [IsLocalRing A] [IsArtinianRing A] in
lemma span_surj {R : Type u} [CommRing R] (g : R →+* B)
    (h : ∀ c : A, algebraMap A B c ∈ g.range) (z : B) (hz : z ∈ g.range)
    {m : ℕ} (w : Module.Basis (Fin m) A B) (hw : ∀ l, w l = z ^ l.val) :
    Function.Surjective g := by
  intro y
  change y ∈ g.range
  rw [← w.sum_repr y]
  apply g.range.sum_mem
  intro j _
  rw [Algebra.smul_def, hw]
  exact g.range.mul_mem (h _) (g.range.pow_mem hz _)

omit [Algebra k A] [IsLocalRing A] [IsArtinianRing A] in
lemma component_surjective [IsLocalRing B] (j : Spec (.of B) ⟶ Y)
    (g : Y ⟶ X.left) (p : Y ⟶ Spec (.of A))
    (hp : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)))
    {x : X.left} (f : X.left.presheaf.stalk x →+* B) [IsLocalHom f]
    (h : j ≫ g = Spec.map (CommRingCat.ofHom f) ≫ X.left.fromSpecStalk x)
    (t : X.left.presheaf.stalk x) {m : ℕ}
    (w : Module.Basis (Fin m) A B) (hw : ∀ l, w l = f t ^ l.val) :
    Function.Surjective (Scheme.stalkClosedPointTo j).hom := by
  obtain ⟨he,hf⟩ := component_root g j f h
  apply span_surj _ _ _ _ w hw
  · intro c
    exact ⟨_, DFunLike.congr_fun (scalars_spec p j _ hp) c⟩
  · exact ⟨_, DFunLike.congr_fun hf t⟩

omit [IsLocalRing A] [IsArtinianRing A] in
lemma factor_surjective [IsLocalRing B] {Z : Scheme.{u}} (j : Spec (.of B) ⟶ Y)
    [IsOpenImmersion j] (g : Y ⟶ Z)
    (hs : Function.Surjective (Scheme.stalkClosedPointTo (j ≫ g)).hom) :
    Function.Surjective (g.stalkMap (j (closedPoint B))).hom := by
  rw [Scheme.stalkClosedPointTo_comp] at hs
  intro y
  obtain ⟨x,hx⟩ := hs (Scheme.stalkClosedPointTo j y)
  have : IsIso (Scheme.stalkClosedPointTo j) := by unfold Scheme.stalkClosedPointTo; infer_instance
  exact ⟨x, (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo j)).1 hx⟩


omit [IsLocalRing A] in
lemma finite_free_degree {T : Type u} [CommRing T] [Algebra A T] [Module.Free A T]
    [Module.Finite A T] :
    Degree (Spec.map (CommRingCat.ofHom (algebraMap A T))) (Module.finrank A T) := by
  refine ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A T)),
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A T)),
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr ?_, ?_⟩
  · exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType A T))
  · intro x
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl

lemma product_family {ι : Type u} [Fintype ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] [∀ i, IsLocalRing (R i)]
    [∀ i, IsArtinianRing (R i)] [∀ i, Module.Free A (R i)] [∀ i, Module.Finite A (R i)]
    (g : ∀ i, Spec (.of (R i)) ⟶ Y) :
    ∃ (V : Scheme.{u}) (q : V ⟶ Y) (p : V ⟶ Spec (.of A))
      (j : ∀ i, Spec (.of (R i)) ⟶ V),
      Degree p (∑ i, Module.finrank A (R i)) ∧
      (∀ i, IsOpenImmersion (j i)) ∧
      Function.Bijective (fun i => j i (closedPoint (R i))) ∧
      (∀ i, j i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A (R i)))) ∧
      (∀ i, j i ≫ q = g i) ∧
      ∀ (Z : Scheme.{u}) (r s : V ⟶ Z), (∀ i, j i ≫ r = j i ≫ s) → r = s := by
  let F := fun i => CommRingCat.of (R i)
  let j := fun i => Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i))
  refine ⟨Spec (.of (∀ i, R i)), inv (sigmaSpec F) ≫ Sigma.desc g,
    Spec.map (CommRingCat.ofHom (algebraMap A (∀ i, R i))), j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Module.finrank_pi_fintype]
    exact finite_free_degree
  · intro i
    unfold j
    infer_instance
  · have h : Function.Bijective (fun i => (⟨i,closedPoint (R i)⟩ : Σ i, PrimeSpectrum (R i))) := by
      constructor
      · exact fun i j he => congrArg Sigma.fst he
      · rintro ⟨i,x⟩
        exact ⟨i,congrArg (Sigma.mk i) ((Ring.KrullDimLE.subsingleton_primeSpectrum _).elim _ _)⟩
    exact (PrimeSpectrum.sigmaToPi_bijective R).comp h
  · intro i
    unfold j
    rw [← Spec.map_comp]
    rfl
  · intro i
    have he : j i = Sigma.ι _ i ≫ sigmaSpec F := (ι_sigmaSpec F i).symm
    rw [he, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  · intro Z r s h
    apply (cancel_epi (sigmaSpec F)).mp
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, ← Category.assoc, ι_sigmaSpec]
    exact h i

omit [IsLocalRing A] [IsArtinianRing A] in
lemma degree_image {Y Z T : Scheme.{u}} (j : Y ⟶ Z) [IsClosedImmersion j] (p : Z ⟶ T)
    (h : Degree (j ≫ p) d) : Degree (j.ker.subschemeι ≫ p) d := by
  have eq : j.ker.subschemeι ≫ p = inv j.toImage ≫ (j ≫ p) := by
    rw [← Category.assoc]
    have he : inv j.toImage ≫ j = j.ker.subschemeι := by
      rw [← cancel_epi j.toImage, IsIso.hom_inv_id_assoc]
      exact j.toImage_imageι.symm
    rw [he]
  rw [eq]
  obtain ⟨hf,ht,hp,hd⟩ := h
  exact ⟨inferInstance,inferInstance,inferInstance,fun x => by
    rw [Scheme.Hom.finrank_comp_left_of_isIso]; exact hd x⟩


lemma component_exists [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    (x : X.left) (hx : IsClosed ({x} : Set X.left))
    (t : X.left.presheaf.stalk x) (ht : Ideal.span {t} = maximalIdeal (X.left.presheaf.stalk x))
    {m : ℕ} (a : Fin m → maximalIdeal A) [IsLocalRing (AdjoinRoot (equation a))] :
    ∃ f : X.left.presheaf.stalk x →+* AdjoinRoot (equation a),
      IsLocalHom f ∧ f t = AdjoinRoot.root (equation a) ∧
      ∀ c : k, f (scalars X.hom x c) =
        algebraMap A (AdjoinRoot (equation a)) (algebraMap k A c) := by
  have : SmoothOfRelativeDimension 1 X.hom := hX.1.2
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨hd,hv⟩ := MODA03.dvrOverField X.hom x hx
  let := (scalars X.hom x).toAlgebra
  let := Algebra.compHom (AdjoinRoot (equation a)) (algebraMap k A)
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht.symm
  obtain ⟨f,hf,-⟩ := parameter_map_local (residue_surj X.hom x hx) t hi.ne_zero ht
    _ (quotient_nilpotent a)
  refine ⟨f.toRingHom,⟨fun u hu => ?_⟩,hf, f.commutes⟩
  by_contra h
  have hu' : u ∈ maximalIdeal (X.left.presheaf.stalk x) := h
  rw [← ht, Ideal.mem_span_singleton] at hu'
  exact (quotient_nilpotent a).not_isUnit (hf ▸ isUnit_of_dvd_unit (map_dvd f hu') hu)


omit [IsLocalRing A] [IsArtinianRing A] in
lemma component_over {x : X.left} (f : X.left.presheaf.stalk x →+* B)
    (hf : ∀ c : k, f (scalars X.hom x c) = algebraMap A B (algebraMap k A c)) :
    (Spec.map (CommRingCat.ofHom f) ≫ X.left.fromSpecStalk x) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (test k A).hom := by
  rw [Category.assoc, stalk_base, ← Spec.map_comp]
  change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))
  rw [← Spec.map_comp]
  congr 1
  ext c
  exact hf c

omit [Algebra k A] [IsArtinianRing A] in
lemma model_component [IsLocalRing B] (p : Y ⟶ Spec (.of A)) (g : Y ⟶ X.left)
    (j : Spec (.of B) ⟶ Y) [IsOpenImmersion j] {x : X.left}
    (f : X.left.presheaf.stalk x →+* B) [IsLocalHom f] (t : X.left.presheaf.stalk x)
    (hp : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (hg : j ≫ g = Spec.map (CommRingCat.ofHom f) ≫ X.left.fromSpecStalk x)
    {m : ℕ} (a : Fin m → maximalIdeal A)
    (w : Module.Basis (Fin m) A B) (hw : ∀ l, w l = f t ^ l.val)
    (hz : f t ^ m + ∑ l, (a l).val • f t ^ l.val = 0) :
    ∃ h : g (j (closedPoint B)) = x,
      Model (scalars p (j (closedPoint B))) (atPoint g _ h t) a := by
  obtain ⟨h,he⟩ := component_root g j f hg
  have : IsIso (Scheme.stalkClosedPointTo j) := by unfold Scheme.stalkClosedPointTo; infer_instance
  have he' := DFunLike.congr_fun he t
  change (Scheme.stalkClosedPointTo j).hom (atPoint g _ h t) = f t at he'
  refine ⟨h,model_pull _ _ (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo j))
    (scalars_spec p j _ hp) a _ w ?_ ?_⟩
  · rwa [he']
  · rwa [he']


lemma assemble {P : Fin b → X.left} (hp : Function.Injective P)
    [IsSeparated X.hom] {n : Fin b → ℕ} (hd : ∑ i, n i = d)
    (t : Parameters (X := X) P) (a : Coeff n A)
    (R : Fin b → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
    [∀ i, IsLocalRing (R i)] [∀ i, IsArtinianRing (R i)]
    (f : ∀ i, X.left.presheaf.stalk (P i) →+* R i) [∀ i, IsLocalHom (f i)]
    (hf : ∀ i (c : k), f i (scalars X.hom (P i) c) = algebraMap A (R i) (algebraMap k A c))
    (w : ∀ i, Module.Basis (Fin (n i)) A (R i))
    (hw : ∀ i l, w i l = f i (t i) ^ l.val)
    (hz : ∀ i, f i (t i) ^ n i + ∑ l, (a i l).val • f i (t i) ^ l.val = 0) :
    ∃ J : Family X d (test k A), HasCoordinates J t a := by
  have hfr (i) := Module.Free.of_basis (w i)
  have hfi (i) := Module.Finite.of_basis (w i)
  let g := fun i => Spec.map (CommRingCat.ofHom (f i)) ≫ X.left.fromSpecStalk (P i)
  let E : ULift.{u} (Fin b) ≃ Fin b := Equiv.ulift
  obtain ⟨V,q,p,j,hr,ho,hb,hs,hg,he⟩ :=
    product_family (A := A) (fun i => R (E i)) (fun i => g (E i))
  have hqp : q ≫ X.hom = p ≫ (test k A).hom := by
    apply he
    intro i
    rw [← Category.assoc, ← Category.assoc, hs, hg]
    exact component_over (f (E i)) (hf (E i))
  let r := pullback.lift q p hqp
  have hpr : r ≫ proj X (test k A) = p := pullback.lift_snd _ _ _
  have hqr : r ≫ pullback.fst X.hom (test k A).hom = q := pullback.lift_fst _ _ _
  have hpc (i) : q (j i (closedPoint (R (E i)))) = P (E i) :=
    (component_root q (j i) (f (E i)) (hg i)).choose
  have hri : Function.Injective r := by
    intro y z h
    obtain ⟨i,rfl⟩ := hb.2 y
    obtain ⟨l,rfl⟩ := hb.2 z
    have hi : i = l := E.injective (hp (by
      rw [← hpc, ← hpc, ← hqr, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]))
    subst l
    rfl
  have hdeg : Degree (r ≫ proj X (test k A)) d := by
    rw [hpr, ← hd, ← Equiv.sum_comp E n]
    have hh (i) : Module.finrank A (R i) = n i := by
      rw [Module.finrank_eq_card_basis (w i), Fintype.card_fin]
    simp_rw [hh] at hr
    exact hr
  have : IsFinite (r ≫ proj X (test k A)) := hdeg.1
  have : IsSeparated (proj X (test k A)) := by unfold proj; infer_instance
  have : IsProper r := IsProper.of_comp _ (proj X (test k A))
  have hc : IsClosedImmersion r := by
    refine { isClosedEmbedding := .of_continuous_injective_isClosedMap r.continuous hri r.isClosedMap, stalkMap_surjective := ?_ }
    intro y
    obtain ⟨i,rfl⟩ := hb.2 y
    apply factor_surjective (j i) r
    exact component_surjective (j i ≫ r) (pullback.fst X.hom (test k A).hom)
      (proj X (test k A)) (by rw [Category.assoc, hpr, hs]) (f (E i))
      (by rw [Category.assoc, hqr]; exact hg i) (t (E i)) (w (E i)) (hw (E i))
  let J : Family X d (test k A) := ⟨r.ker, degree_image r _ hdeg⟩
  let e := E.symm.trans ((Equiv.ofBijective _ hb).trans r.toImage.homeomorph.toEquiv)
  refine ⟨J,e,fun i => ?_⟩
  let l := j (E.symm i) ≫ r.toImage
  have hl : l ≫ J.val.subschemeι = j (E.symm i) ≫ r := by
    rw [Category.assoc]
    exact congrArg (j (E.symm i) ≫ ·) r.toImage_imageι
  have hlp : l ≫ baseMap J = Spec.map (CommRingCat.ofHom (algebraMap A (R i))) := by
    unfold baseMap
    rw [← Category.assoc, hl, Category.assoc, hpr]
    exact hs (E.symm i)
  have hlq : l ≫ curveMap J = g i := by
    unfold curveMap
    rw [← Category.assoc, hl, Category.assoc, hqr]
    exact hg (E.symm i)
  obtain ⟨h,hmodel⟩ := model_component (baseMap J) (curveMap J) l (f i) (t i)
    hlp hlq (a i) (w i) (hw i) (hz i)
  rw [atPoint_apply] at hmodel
  exact ⟨h,hmodel⟩


lemma realize [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {P : Fin b → X.left} (hp : Function.Injective P) (hc : ∀ j, IsClosed ({P j} : Set X.left))
    {n : Fin b → ℕ} (hn : ∀ j, 0 < n j) (hd : ∑ i, n i = d)
    {t : Parameters (X := X) P} (ht : Uniformizers t) (a : Coeff n A) :
    ∃ J : Family X d (test k A), HasCoordinates J t a := by
  have : IsProper X.hom := by
    obtain ⟨m, i, hi, he⟩ := hX.2
    have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) m
    rw [← he]
    infer_instance
  let R := fun i => AdjoinRoot (equation (a i))
  have hloc (i) : IsLocalRing (R i) := model_local (a i) (hn i)
  choose w hw using fun i => quotient_basis (a i)
  have hfi (i) : Module.Finite A (R i) := Module.Finite.of_basis (w i)
  have hart (i) : IsArtinianRing (R i) := IsArtinianRing.of_finite A (R i)
  choose f hf hf' hfc using fun i => component_exists hX (P i) (hc i) (t i) (ht i) (a i)
  refine assemble hp hd t a R f hfc w ?_ ?_
  · intro i l
    rw [hf']
    exact hw i l
  · intro i
    rw [hf']
    exact root_relation (a i)

lemma coordinate_equiv [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {P : Fin b → X.left} (hp : Function.Injective P) (hc : ∀ j, IsClosed ({P j} : Set X.left))
    {n : Fin b → ℕ} (hn : ∀ j, 0 < n j) (hd : ∑ i, n i = d)
    {t : Parameters (X := X) P} (ht : Uniformizers t)
    {D : Family X d (test k k)} (hD : HasCoordinates D t (n := n) 0)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = maximalIdeal A) :
    ∃ E : Deformation D ε ≃ Coeff n A, ∀ J a, E J = a ↔ HasCoordinates J.val t a := by
  obtain ⟨e,he⟩ := coordinate_embedding hX hp hc ht hD ε hε
  have hs : Function.Surjective e := by
    intro a
    obtain ⟨J,hJ⟩ := realize hX hp hc hn hd ht a
    let D' : Family X d (test k k) := ⟨_, (HilbFunctor.laws X d).stable (reduction ε) J⟩
    have hd' := reduction_coordinates hJ ε hε D' rfl
    have hred : inverseIdeal X (reduction ε) J.val = D.val :=
      congrArg Subtype.val (coordinates_injective hX hc ht hd' hD)
    exact ⟨⟨J,hred⟩,(he _ _).mpr hJ⟩
  exact ⟨Equiv.ofBijective e ⟨e.injective,hs⟩,he⟩

end Construction

theorem deformations : Specs.GeoVolumeTwo.DivSmooth.deformations.{u} := by
  intro k _ _ X hX _ d D
  obtain ⟨b,P,n,hp,hc,hn,hd,ht,h⟩ := support_data hX D
  refine ⟨b,P,n,hp,hc,hn,hd,ht,fun t hu => ⟨h t hu,?_⟩⟩
  intro A _ _ _ _ ε hε
  exact coordinate_equiv hX hp hc hn hd hu (h t hu) ε hε


section Smoothness
open CommutativeAlgebraNotes SchemeFoundations.SmoothDimensionStrata
open private smoothOfConstantRank rankSpecializes closedPointDimension heightFormula
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
open private topologicalKrullDim_eq_iSup_stalk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization

lemma completion_regular (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra k R] (e : AdicCompletion (maximalIdeal R) R ≃ₐ[k] MvPowerSeries (Fin d) k) :
    IsRegularLocalRing R ∧ ringKrullDim R = d := by
  obtain ⟨_,hreg,_,_,hd,-⟩ := CompleteRegularPowerSeries.overField k d
  let T := AdicCompletion (maximalIdeal R) R
  have : IsRegularLocalRing T := IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  exact ⟨isRegularLocalRing_of_flatLocal_target R T this,
    (Intersection.IntersectionEulerCompletion.completion_ring_dimension R).symm.trans
      ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans hd)⟩

lemma specializes_closed {Y : Scheme.{u}} [JacobsonSpace Y] (x : Y) :
    ∃ y, x ⤳ y ∧ IsClosed ({y} : Set Y) := by
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  exact ⟨y,specializes_iff_mem_closure.mpr hy,hc⟩

lemma smooth_of_closed [IsAlgClosed k] (H : SchemeOverRing k)
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (hne : Nonempty H.left)
    (h : ∀ x : H.left, IsClosed ({x} : Set H.left) →
      IsRegularLocalRing (H.left.presheaf.stalk x) ∧ ringKrullDim (H.left.presheaf.stalk x) = d) :
    SmoothOfRelativeDimension d H.hom ∧ schemeDimension H.left = d := by
  have : JacobsonSpace H.left := LocallyOfFiniteType.jacobsonSpace H.hom
  have hs : Smooth H.hom := by
    apply (Local.regular H).mpr
    intro x
    obtain ⟨y,hy,hc⟩ := specializes_closed x
    exact (Local.regularAt H x).mpr (hy.mem_open
      (Specs.SchemeFoundations.SmoothEtaleLoci.smoothLocusValue H.hom).isOpen
      ((Local.regularAt H y).mp (h y hc).1))
  have hr (x : H.left) : dimensionRank H.hom x = d := by
    obtain ⟨y,hy,hc⟩ := specializes_closed x
    rw [rankSpecializes H.hom hy]
    exact_mod_cast (closedPointDimension H.hom y hc).symm.trans (h y hc).2
  refine ⟨smoothOfConstantRank H.hom d hr,?_⟩
  rw [schemeDimension, topologicalKrullDim_eq_iSup_stalk]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    obtain ⟨l,r,he,_,heq⟩ := heightFormula H.hom x
    rw [he, ← hr x, ← heq]
    exact_mod_cast Nat.le_add_right l r
  · obtain ⟨x⟩ := hne
    obtain ⟨y,_,hc⟩ := specializes_closed x
    exact (h y hc).2.ge.trans (le_iSup (fun z : H.left =>
      ringKrullDim (H.left.presheaf.stalk z)) y)
lemma hilb_type (hX : IsSmoothProjectiveCurve X.hom)
    {h : Laws X d} {H : SchemeOverRing k} (r : (presheaf X d h).RepresentableBy H) :
    LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom ∧ IsSeparated H.hom := by
  obtain ⟨H',-,hs,ht,hq,r',-⟩ := HilbCharts.represents X hX.2 d h
  let e := r.uniqueUpToIso r'
  rw [← Over.w e.hom]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma hilb_nonempty [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    (hgi : GeometricallyIntegral X.hom) (hd : 0 < d)
    {h : Laws X d} {H : SchemeOverRing k} (r : (presheaf X d h).RepresentableBy H) :
    Nonempty H.left := by
  have : SmoothOfRelativeDimension 1 X.hom := hX.1.2
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  obtain ⟨hxD,hxV⟩ := MODA03.dvrOverField X.hom x hx
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.left.presheaf.stalk x)
  let P : Fin 1 → X.left := fun _ => x
  let n : Fin 1 → ℕ := fun _ => d
  let u : Parameters (X := X) P := fun _ => t
  have hu : Uniformizers u := fun _ => ht.maximalIdeal_eq.symm
  obtain ⟨D,-⟩ := realize hX (P := P) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => hx) (n := n) (fun _ => hd) (d := d) (by simp [n]) hu (A := k) 0
  let a : test k k ⟶ H := r.homEquiv.symm D
  exact ⟨a.left (closedPoint k)⟩

lemma smooth_of_completion (hc : Specs.GeoVolumeTwo.DivSmooth.completion.{u}) :
    Specs.GeoVolumeTwo.DivSmooth.smooth.{u} := by
  intro k _ _ X hX hgi d h H r
  by_cases hd : d = 0
  · subst d
    exact smooth_zero X h H r
  obtain ⟨ht,hq,hs⟩ := hilb_type hX r
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  apply smooth_of_closed H (hilb_nonempty hX hgi (Nat.pos_of_ne_zero hd) r)
  intro x hx
  let := (scalars H.hom x).toAlgebra
  obtain ⟨e⟩ := hc X hX hgi d h H r x hx
  exact completion_regular _ e
end Smoothness

/-- Augmented local Artin test rings. -/
structure Probe (k : Type u) [Field k] where
  carrier : Type u
  [ring : CommRing carrier]
  [alg : Algebra k carrier]
  [localRing : IsLocalRing carrier]
  [art : IsArtinianRing carrier]
  aug : carrier →ₐ[k] k

attribute [instance] Probe.ring Probe.alg Probe.localRing Probe.art
instance : CoeSort (Probe k) (Type u) := ⟨Probe.carrier⟩

section Formal
variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (ρ : R →ₐ[k] k) (σ : S →ₐ[k] k)

abbrev augIdeal := RingHom.ker ρ.toRingHom

lemma augMax : (augIdeal ρ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ρ.toRingHom fun c => ⟨algebraMap k R c, ρ.commutes c⟩

lemma augLocal [IsLocalRing R] : augIdeal ρ = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (augMax ρ)

abbrev Points (T : Probe k) := {f : R →ₐ[k] T // T.aug.comp f = ρ}

structure MatchPoints where
  equiv : ∀ T : Probe k, Points ρ T ≃ Points σ T
  natural : ∀ {T U : Probe k} (g : T →ₐ[k] U) (x : Points ρ T) (y : Points ρ U),
    g.comp x.val = y.val → g.comp (equiv T x).val = (equiv U y).val

variable {ρ σ}

lemma respects_aug {T U : Probe k} (g : T →ₐ[k] U) (x : Points ρ T) :
    U.aug.comp (g.comp x.val) = ρ := by
  have eq : U.aug.comp g = T.aug := by
    ext t
    have h : t - algebraMap k T (T.aug t) ∈ augIdeal T.aug := by
      change T.aug _ = 0
      simp
    rw [augLocal, ← augLocal (U.aug.comp g)] at h
    change U.aug.comp g _ = 0 at h
    simpa [sub_eq_zero] using h
  rw [← AlgHom.comp_assoc,eq,x.property]

def MatchPoints.symm (e : MatchPoints ρ σ) : MatchPoints σ ρ where
  equiv T := (e.equiv T).symm
  natural {T U} g x y h := by
    let z := (e.equiv T).symm x
    let w : Points ρ U := ⟨g.comp z.val,respects_aug g z⟩
    have he : e.equiv U w = y := by
      apply Subtype.ext
      rw [← e.natural g z w rfl]
      simpa [z] using h
    exact congrArg Subtype.val ((e.equiv U).eq_symm_apply.mpr he)

abbrev Cut (ρ : R →ₐ[k] k) (n : ℕ) := R ⧸ augIdeal ρ ^ n
abbrev cutMap (ρ : R →ₐ[k] k) (n : ℕ) : R →ₐ[k] Cut ρ n :=
  Ideal.Quotient.mkₐ k _

lemma cut_artinian [IsNoetherianRing R] (ρ : R →ₐ[k] k) {n : ℕ} (hn : n ≠ 0) :
    IsLocalRing (Cut ρ n) ∧ IsArtinianRing (Cut ρ n) := by
  let I := augIdeal ρ
  let q := Ideal.Quotient.mk (I ^ n)
  have hp : I ^ n ≤ I := Ideal.pow_le_self hn
  have hm := augMax ρ
  have h : ∃! J : Ideal (Cut ρ n), J.IsPrime := by
    have : Nontrivial (Cut ρ n) := Ideal.Quotient.nontrivial_iff.mpr
      (fun h => hm.ne_top (top_unique (h ▸ hp)))
    obtain ⟨J,hJ⟩ := Ideal.exists_maximal (Cut ρ n)
    have eq (L : Ideal (Cut ρ n)) (hL : L.IsPrime) : L.comap q = I := by
      have hle : I ^ n ≤ L.comap q := by
        intro a ha
        change q a ∈ L
        rw [show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact L.zero_mem
      exact (hm.eq_of_le (hL.comap q).ne_top (fun x hx =>
        (hL.comap q).mem_of_pow_mem n (hle (Ideal.pow_mem_pow hx n)))).symm
    refine ⟨J,hJ.isPrime,fun L hL => ?_⟩
    exact Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
      ((eq L hL).trans (eq J hJ.isPrime).symm)
  obtain ⟨hd,hl⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (Cut ρ n)).out 2 1 rfl rfl).mp h
  exact ⟨hl,isArtinianRing_iff_krullDimLE_zero.mpr hd⟩

variable [IsNoetherianRing R] [IsNoetherianRing S]

def cutProbe (ρ : R →ₐ[k] k) (n : ℕ) (hn : n ≠ 0) : Probe k where
  carrier := Cut ρ n
  localRing := (cut_artinian ρ hn).1
  art := (cut_artinian ρ hn).2
  aug := Ideal.Quotient.liftₐ _ ρ fun _ hx => Ideal.pow_le_self hn hx

def taut (ρ : R →ₐ[k] k) (n : ℕ) (hn : n ≠ 0) : Points ρ (cutProbe ρ n hn) :=
  ⟨cutMap ρ n,rfl⟩

omit [IsNoetherianRing S] in
lemma point_power (n : ℕ) (hn : n ≠ 0) (x : Points σ (cutProbe ρ n hn)) :
    augIdeal σ ^ n ≤ RingHom.ker x.val.toRingHom := by
  let q := (cutMap ρ n).toRingHom
  have h : (augIdeal σ).map x.val.toRingHom ≤ (augIdeal ρ).map q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change x.val y ∈ (augIdeal ρ).map q
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x.val y : Cut ρ n)
    rw [← hz]
    apply Ideal.mem_map_of_mem
    change ρ z = 0
    have hd := DFunLike.congr_fun x.property y
    change (cutProbe ρ n hn).aug (x.val y) = σ y at hd
    rw [← hz] at hd
    exact hd.trans (show σ y = 0 from hy)
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  have hz : (augIdeal ρ).map q ^ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  exact bot_unique ((Ideal.pow_right_mono h n).trans hz.le)

namespace MatchPoints
variable (e : MatchPoints ρ σ)

def step (n : ℕ) : Cut σ n →ₐ[k] Cut ρ n :=
  if hn : n = 0 then
    letI : Subsingleton (Cut ρ n) := Ideal.Quotient.subsingleton_iff.mpr (by simp [hn])
    { toFun := fun _ => 0
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  else
    Ideal.Quotient.liftₐ _ (e.equiv _ (taut ρ n hn)).val
      (fun _ hx => point_power n hn _ hx)

omit [IsNoetherianRing S] in
lemma step_mk {n : ℕ} (hn : n ≠ 0) (x : S) :
    e.step n (cutMap σ n x) = (e.equiv _ (taut ρ n hn)).val x := by
  rw [step, dite_eq_right hn]
  rfl

omit [IsNoetherianRing S] in
lemma step_compat {m n : ℕ} (h : m ≤ n) (x : Cut σ n) :
    Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := augIdeal ρ) h) (e.step n x) =
      e.step m (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h) x) := by
  by_cases hm : m = 0
  · have : Subsingleton (Cut ρ m) := Ideal.Quotient.subsingleton_iff.mpr (by simp [hm])
    exact Subsingleton.elim _ _
  have hn : n ≠ 0 := by omega
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right (I := augIdeal ρ) h) (e.step n (cutMap σ n s)) = e.step m (cutMap σ m s)
  rw [e.step_mk hn,e.step_mk hm]
  exact DFunLike.congr_fun (e.natural (T := cutProbe ρ n hn) (U := cutProbe ρ m hm) (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h))
    (taut ρ n hn) (taut ρ m hm) rfl) s

lemma step_inv (n : ℕ) (x : Cut σ n) : e.symm.step n (e.step n x) = x := by
  by_cases hn : n = 0
  · have : Subsingleton (Cut σ n) := Ideal.Quotient.subsingleton_iff.mpr (by simp [hn])
    exact Subsingleton.elim _ _
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective x
  have eq : (e.symm.step n).comp (cutMap ρ n) =
      (e.symm.equiv _ (taut σ n hn)).val := AlgHom.ext (e.symm.step_mk hn)
  have he := e.natural (e.symm.step n) (taut ρ n hn) (e.symm.equiv _ (taut σ n hn)) eq
  change e.symm.step n (e.step n (cutMap σ n s)) = _
  rw [e.step_mk hn]
  change _ = (taut σ n hn).val s
  have he' : e.equiv _ (e.symm.equiv _ (taut σ n hn)) = taut σ n hn :=
    Equiv.apply_symm_apply _ _
  rw [he'] at he
  exact DFunLike.congr_fun he s

open SchemeFoundations.CompletionAtContractedCurve
open private adicEval_factor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CompletionAtContractedCurve

def lift : AdicCompletion (augIdeal σ) S →ₐ[k] AdicCompletion (augIdeal ρ) R :=
  AdicCompletion.liftAlgHom (augIdeal ρ)
    (fun n => (e.step n).comp ((AdicCompletion.evalₐ (augIdeal σ) n).restrictScalars k))
    (by
      intro m n h
      apply AlgHom.ext
      intro x
      simp only [AlgHom.comp_apply,AlgHom.restrictScalars_apply,e.step_compat h]
      exact congrArg (e.step m) (adicEval_factor (augIdeal σ) h x))

omit [IsNoetherianRing S] in
lemma lift_eval (n : ℕ) (x : AdicCompletion (augIdeal σ) S) :
    AdicCompletion.evalₐ (augIdeal ρ) n (e.lift x) =
    e.step n (AdicCompletion.evalₐ (augIdeal σ) n x) := by
  unfold lift
  exact AdicCompletion.evalₐ_liftAlgHom (augIdeal ρ)
    (fun m => (e.step m).comp ((AdicCompletion.evalₐ (augIdeal σ) m).restrictScalars k))
    (by
      intro m l h
      apply AlgHom.ext
      intro y
      simp only [AlgHom.comp_apply,AlgHom.restrictScalars_apply,e.step_compat h]
      exact congrArg (e.step m) (adicEval_factor (augIdeal σ) h y)) n x

lemma lift_inv (x : AdicCompletion (augIdeal σ) S) : e.symm.lift (e.lift x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [lift_eval,lift_eval,step_inv]

def completed : AdicCompletion (augIdeal ρ) R ≃ₐ[k] AdicCompletion (augIdeal σ) S :=
  AlgEquiv.ofBijective e.symm.lift
    ⟨Function.LeftInverse.injective e.symm.lift_inv,Function.RightInverse.surjective e.lift_inv⟩
end MatchPoints
end Formal

section PolynomialPoints
open MvPolynomial
def origin (k : Type u) [Field k] (d : ℕ) : MvPolynomial (Fin d) k →ₐ[k] k :=
  aeval (fun _ => 0)

lemma origin_ideal : augIdeal (origin k d) = idealOfVars (Fin d) k := by
  let I := idealOfVars (Fin d) k
  have h : Ideal.Quotient.mkₐ k I = (Algebra.ofId k _).comp (origin k d) := by
    ext i
    simp only [AlgHom.comp_apply,origin,aeval_X,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  apply le_antisymm
  · intro p hp
    change origin k d p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k I p = 0
    rw [h,AlgHom.comp_apply,hp,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change origin k d (MvPolynomial.X i) = 0
    simp [origin]

variable {n : Fin b → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin d)
def polyCoords (T : Probe k) : Points (origin k d) T ≃ Coeff n T where
  toFun x i j := ⟨x.val (MvPolynomial.X (e ⟨i,j⟩)),by
    rw [← augLocal T.aug]
    change (T.aug.comp x.val) _ = 0
    simp [x.property,origin]⟩
  invFun a := ⟨aeval (fun i => (a (e.symm i).1 (e.symm i).2).val), by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,origin]
    have h := (a (e.symm i).1 (e.symm i).2).property
    exact (augLocal T.aug).ge h⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    simp
  right_inv a := by
    funext i j
    apply Subtype.ext
    simp
    exact congrArg (fun p : Σ i, Fin (n i) => a p.1 p.2) (e.symm_apply_apply ⟨i,j⟩)

include e in
lemma poly_ext {T U : Probe k} (g : T →ₐ[k] U) (x : Points (origin k d) T)
    (y : Points (origin k d) U)
    (h : ∀ i j, g (polyCoords e T x i j).val = (polyCoords e U y i j).val) :
    g.comp x.val = y.val := by
  ext l
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
  exact h i j

end PolynomialPoints

section StalkPoints
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
def testMap (g : A →ₐ[k] B) : test k B ⟶ test k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    unfold test
    simp only [Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    exact g.commutes x)

abbrev RingAt (H : SchemeOverRing k) (x : H.left) := H.left.presheaf.stalk x
local instance baseAt (H : SchemeOverRing k) (x : H.left) : Algebra k (RingAt H x) :=
  (scalars H.hom x).toAlgebra

variable (H : SchemeOverRing k) (x : H.left)

def pointMap (f : RingAt H x →ₐ[k] A) : test k A ⟶ H :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ H.left.fromSpecStalk x) (by
    rw [Category.assoc,stalk_base,← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap k A))
    congr 1
    ext c
    exact f.commutes c)

lemma pointMap_comp (g : A →ₐ[k] B) (f : RingAt H x →ₐ[k] A) :
    testMap g ≫ pointMap H x f = pointMap H x (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc,← Spec.map_comp]
  rfl

lemma pointMap_inj : Function.Injective (pointMap (A := A) H x) := by
  intro f g h
  have he := congrArg (fun m : test k A ⟶ H => m.left) h
  have h' : Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) :=
    (cancel_mono (H.left.fromSpecStalk x)).mp he
  exact AlgHom.ext fun a => DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h')) a

lemma pointMap_exists [IsLocalRing A] (L : test k A ⟶ H) (hx : L.left (closedPoint A) = x) :
    ∃ f : RingAt H x →ₐ[k] A, pointMap H x f = L := by
  subst x
  let f : RingAt H (L.left (closedPoint A)) →ₐ[k] A :=
    { (Scheme.stalkClosedPointTo L.left).hom with
      commutes' := fun c => DFunLike.congr_fun
        (scalars_spec H.hom L.left (algebraMap k A) (Over.w L)) c }
  exact ⟨f,Over.OverMorphism.ext (Scheme.Spec_stalkClosedPointTo_fromSpecStalk L.left)⟩

variable (ρ : RingAt H x →ₐ[k] k) {h : Laws X d} (r : (presheaf X d h).RepresentableBy H)

lemma pointMap_closed (T : Probe k) (L : test k T ⟶ H)
    (hL : reduction T.aug ≫ L = pointMap H x ρ) : L.left (closedPoint T) = x := by
  have ht := IsLocalHom.of_surjective T.aug.toRingHom
    (fun y => ⟨algebraMap k T y,T.aug.commutes y⟩)
  have hr := IsLocalHom.of_surjective ρ.toRingHom
    (fun y => ⟨algebraMap k (RingAt H x) y,ρ.commutes y⟩)
  have he := congrArg (fun m : test k k ⟶ H => m.left (closedPoint k)) hL
  change L.left (Spec.map (CommRingCat.ofHom T.aug.toRingHom) (closedPoint k)) =
    H.left.fromSpecStalk x (Spec.map (CommRingCat.ofHom ρ.toRingHom) (closedPoint k)) at he
  rw [Spec_closedPoint,Spec_closedPoint,Scheme.fromSpecStalk_closedPoint] at he
  exact he

def geomPoints (T : Probe k) :
    Points ρ T ≃ Deformation (r.homEquiv (pointMap H x ρ)) T.aug := by
  let F : Points ρ T → Deformation (r.homEquiv (pointMap H x ρ)) T.aug :=
    fun z => ⟨r.homEquiv (pointMap H x z.val),by
      have he : reduction T.aug ≫ pointMap H x z.val = pointMap H x ρ :=
        (pointMap_comp H x T.aug z.val).trans (congrArg _ z.property)
      rw [← he,r.homEquiv_comp]
      rfl⟩
  refine Equiv.ofBijective F ⟨fun z w hzw => Subtype.ext
    (pointMap_inj H x (r.homEquiv.injective (congrArg Subtype.val hzw))),?_⟩
  intro J
  obtain ⟨L,hL⟩ := r.homEquiv.surjective J.val
  have he : reduction T.aug ≫ L = pointMap H x ρ := by
    apply r.homEquiv.injective
    rw [r.homEquiv_comp]
    apply Subtype.ext
    change inverseIdeal X _ (r.homEquiv L).val = _
    rw [hL]
    exact J.property
  obtain ⟨f,rfl⟩ := pointMap_exists H x L (pointMap_closed H x ρ T L he)
  exact ⟨⟨f,pointMap_inj H x ((pointMap_comp H x T.aug f).symm.trans he)⟩,Subtype.ext hL⟩

lemma geom_comp {T U : Probe k} (g : T →ₐ[k] U) (z : Points ρ T) (w : Points ρ U)
    (he : g.comp z.val = w.val) :
    inverseIdeal X (testMap g) (geomPoints H x ρ r T z).val.val =
      (geomPoints H x ρ r U w).val.val := by
  change inverseIdeal X _ (r.homEquiv (pointMap H x z.val)).val =
    (r.homEquiv (pointMap H x w.val)).val
  rw [← he,← pointMap_comp,r.homEquiv_comp]
  rfl

end StalkPoints

section Naturality
variable {T U : Probe k} (g : T →ₐ[k] U)

lemma change_maps (J : Family X d (test k T)) (K : Family X d (test k U))
    (h : inverseIdeal X (testMap g) J.val = K.val) :
    ∃ i : K.val.subscheme ⟶ J.val.subscheme,
      IsPullback i (baseMap K) (baseMap J) (testMap g).left ∧
      i ≫ curveMap J = curveMap K := by
  have hK : (⟨_,(HilbFunctor.laws X d).stable (testMap g) J⟩ : Family X d (test k U)) = K :=
    Subtype.ext h
  subst K
  obtain ⟨i,hi⟩ := HilbFunctor.kerSquare J.val.subschemeι (change X (testMap g))
  refine ⟨i,hi.paste_vert (HilbFunctor.changeSquare X (testMap g)),?_⟩
  unfold curveMap
  rw [← Category.assoc, hi.w, Category.assoc]
  simp [inverseIdeal, change]

lemma model_change {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    {p : T →+* R} {q : U →+* S} {z : R} {w : S}
    {a : Fin m → maximalIdeal T} {c : Fin m → maximalIdeal U}
    (ha : Model p z a) (hc : Model q w c) (f : R →+* S)
    (h : ∀ x, f (p x) = q (g x)) (hz : f z = w) (l : Fin m) :
    g (a l).val = (c l).val := by
  let := p.toAlgebra
  let := q.toAlgebra
  let a' : Fin m → maximalIdeal U := fun j =>
    ⟨g (a j).val,(augLocal U.aug).le (show (U.aug.comp g) (a j).val = 0 from
      (augLocal (U.aug.comp g)).ge (a j).property)⟩
  obtain ⟨⟨v,hv⟩,hc⟩ := hc
  have h' := congrArg f ha.2
  simp only [Algebra.smul_def,map_zero,map_add,map_pow,map_sum,map_mul,hz] at h'
  change w ^ m + ∑ j, f (p (a j).val) * w ^ j.val = 0 at h'
  simp_rw [h] at h'
  have he := coefficients_unique w v hv a' c (by simp only [Algebra.smul_def]; exact h') hc
  exact congrArg Subtype.val (congrFun he l)

lemma change_scalars {V Y : Scheme.{u}} (p : Y ⟶ Spec (.of T)) (q : V ⟶ Spec (.of U))
    (i : V ⟶ Y) (sq : IsPullback i q p (testMap g).left) (v : V)
    (a : T) : (i.stalkMap v).hom (scalars p (i v) a) = scalars q v (g a) := by
  have h : (Scheme.ΓSpecIso (.of T)).inv ≫ p.appTop ≫ i.appTop =
      CommRingCat.ofHom g.toRingHom ≫ (Scheme.ΓSpecIso (.of U)).inv ≫ q.appTop := by
    rw [← Scheme.Hom.comp_appTop, sq.w, Scheme.Hom.comp_appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom g.toRingHom)).appTop ≫ _ = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change i.stalkMap v (Y.presheaf.germ ⊤ (i v) trivial (p.appTop _)) = _
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact congrArg (V.presheaf.germ ⊤ v trivial) (congrArg (fun g => (CommRingCat.Hom.hom g) a) h)

lemma coordinate_change {P : Fin b → X.left} {n : Fin b → ℕ} (hp : Function.Injective P)
    {t : Parameters (X := X) P} {a : Coeff n T} {c : Coeff n U}
    {J : Family X d (test k T)} {K : Family X d (test k U)}
    (ha : HasCoordinates J t a) (hc : HasCoordinates K t c)
    (h : inverseIdeal X (testMap g) J.val = K.val) (j : Fin b) (l : Fin (n j)) :
    g (a j l).val = (c j l).val := by
  obtain ⟨i,sq,hq⟩ := change_maps g J K h
  obtain ⟨e,he⟩ := coordinate_models ha
  obtain ⟨u,hu⟩ := coordinate_models hc
  obtain ⟨h2,hc⟩ := hu j
  have hi : i (u j) = e j := by
    obtain ⟨m,hm⟩ := e.surjective (i (u j))
    obtain ⟨h1,-⟩ := he m
    rw [hm] at h1
    have heq := congrArg (fun f : K.val.subscheme ⟶ X.left => f (u j)) hq
    have : m = j := hp (h1.symm.trans (heq.trans h2))
    exact hm.symm.trans (congrArg e this)
  have h' : ∃ h : curveMap J (i (u j)) = P j,
      Model (scalars (A := T) (baseMap J) (i (u j)))
        (atPoint (curveMap J) (i (u j)) h (t j)) (a j) := by
    rw [hi]
    exact he j
  obtain ⟨h1,hj⟩ := h'
  refine model_change g hj hc (i.stalkMap (u j)).hom
    (change_scalars g _ _ i sq (u j)) ?_ l
  rw [atPoint_apply,atPoint_apply]
  exact pull_parameter i _ _ hq _ _ h2 _ h1
end Naturality

attribute [local instance] baseAt

lemma hilb_points [IsAlgClosed k] (hX : IsSmoothProjectiveCurve X.hom)
    {h : Laws X d} {H : SchemeOverRing k} (r : (presheaf X d h).RepresentableBy H)
    (x : H.left) (ρ : RingAt H x →ₐ[k] k) :
    Nonempty (MatchPoints ρ (origin k d)) := by
  let D : Family X d (test k k) := r.homEquiv (pointMap H x ρ)
  obtain ⟨b,P,n,hp,hc,hn,hd,⟨t,ht⟩,hD⟩ := support_data hX D
  let e : (Σ i, Fin (n i)) ≃ Fin d :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hd])
  choose E hE using fun T : Probe k =>
    coordinate_equiv hX hp hc hn hd ht (hD t ht) T.aug (augLocal T.aug)
  let G := geomPoints H x ρ r
  let F (T : Probe k) := (G T).trans ((E T).trans (polyCoords e T).symm)
  have hf (T : Probe k) (z : Points ρ T) :
      HasCoordinates (G T z).val t (polyCoords e T (F T z)) := by
    apply (hE T _ _).mp
    exact ((polyCoords e T).apply_symm_apply _).symm
  refine ⟨⟨F,?_⟩⟩
  intro T U g z w he
  apply poly_ext e
  exact coordinate_change g hp (hf T z) (hf U w) (geom_comp H x ρ r g z w he)

lemma completed_coordinates {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra k R] {ρ : R →ₐ[k] k} (e : MatchPoints ρ (origin k d)) :
    Nonempty (AdicCompletion (maximalIdeal R) R ≃ₐ[k] MvPowerSeries (Fin d) k) := by
  have he := e.completed
  rw [augLocal,origin_ideal] at he
  exact ⟨he.trans ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) k).restrictScalars k).symm⟩

theorem completion : Specs.GeoVolumeTwo.DivSmooth.completion.{u} := by
  intro k _ _ X hX _ d h H r x hx
  have := (hilb_type hX r).1
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  let R := RingAt H x
  let e : k ≃ₐ[k] ResidueField R := AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨(algebraMap k (ResidueField R)).injective,residue_surj H.hom x hx⟩
  let ρ : RingAt H x →ₐ[k] k :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k R (ResidueField R))
  obtain ⟨m⟩ := hilb_points hX r x ρ
  exact completed_coordinates m

theorem smooth : Specs.GeoVolumeTwo.DivSmooth.smooth.{u} :=
  smooth_of_completion completion

end GeoVolumeTwo.DivSmooth
