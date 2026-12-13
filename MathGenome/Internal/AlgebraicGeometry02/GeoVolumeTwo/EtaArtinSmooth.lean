import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaArtinSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Batteries.Tactic.OpenPrivate

/-!
For a localized polynomial presentation S = P/I, write m for the maximal ideal of P.
Artin–Rees gives n with m^n ∩ I ⊆ mI. Lift S → P/(I + m^n) through
P/(mI + m^n). The difference between the quotient map on P and the composite
through S is a derivation into a square-zero ideal annihilated by m.
On I it agrees with the quotient map, whose kernel there is exactly mI.
Consequently a relation with vanishing differential at the point belongs to mI,
which is the injectivity required by the local Jacobian criterion.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential TensorProduct
open SchemeFoundations.SmoothEtaleLoci
open private affineAround smap from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
universe u
namespace GeoVolumeTwo.EtaArtinSmooth
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
variable {R P S : Type u} [CommRing R] [CommRing P] [CommRing S] [Algebra R P]

private lemma fiber_zero {K M : Type u} [Field K] [Algebra P K]
    [AddCommGroup M] [Module P M] [IsLocalRing P]
    (h : Function.Surjective (algebraMap P K)) (x : M) :
    (1 : K) ⊗ₜ[P] x = 0 ↔ x ∈ maximalIdeal P • (⊤ : Submodule P M) := by
  let f := Algebra.ofId P K
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f) h
  rw [← ker_eq_maximalIdeal _ h]
  change _ ↔ x ∈ RingHom.ker f • (⊤ : Submodule P M)
  let l := (e.symm.toLinearEquiv.rTensor M).trans
    (quotTensorEquivQuotSMul M (RingHom.ker f))
  rw [← l.injective.eq_iff, map_zero]
  simp only [l, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply,
    map_one, quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

private lemma artinQuot [IsLocalRing P] [IsNoetherianRing P] (J : Ideal P)
    [IsLocalRing (P ⧸ J)] {n : ℕ} (h : maximalIdeal P ^ n ≤ J) :
    IsArtinianRing (P ⧸ J) := by
  apply (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr
  refine ⟨n, ?_⟩
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact h

private lemma truncation [IsNoetherianRing P] (m I : Ideal P) :
    ∃ n : ℕ, n ≠ 0 ∧ m ^ n ⊓ I ≤ m * I := by
  obtain ⟨k,hk⟩ := m.exists_pow_inf_eq_pow_smul I
  have h := hk (k+1) (Nat.le_succ k)
  change m ^ (k+1) * ⊤ ⊓ I = m ^ (k+1-k) * (m ^ k * ⊤ ⊓ I) at h
  rw [Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at h
  exact ⟨_, Nat.succ_ne_zero k, h.le.trans (Ideal.mul_mono_right inf_le_right)⟩

private lemma detect [IsLocalRing P] {I J L : Ideal P}
    (hJ : J ≤ L) (hL : L ≤ maximalIdeal P)
    (hm : maximalIdeal P * L ≤ J) (hi : J ⊓ I ≤ maximalIdeal P * I)
    (g : P →ₐ[R] P ⧸ J) (hg : ∀ x, Ideal.Quotient.factor hJ (g x) = Ideal.Quotient.mk L x)
    (hz : ∀ x ∈ I, g x = 0)
    (x : I) (hx : D R P x.val ∈ maximalIdeal P • (⊤ : Submodule P Ω[P⁄R])) :
    x ∈ maximalIdeal P • (⊤ : Submodule P I) := by
  let f := Ideal.Quotient.mkₐ R J
  have kill (r : P) (hr : r ∈ maximalIdeal P) (z : P ⧸ J)
      (hz' : Ideal.Quotient.factor hJ z = 0) : f r * z = 0 := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk J r * _ = _
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hm (Ideal.mul_mem_mul hr (Ideal.Quotient.eq_zero_iff_mem.mp hz'))
  have diff (a : P) : Ideal.Quotient.factor hJ (f a - g a) = 0 := by
    rw [map_sub, hg]; exact sub_self _
  let d : Derivation R P (P ⧸ J) := Derivation.mk' (f.toLinearMap - g.toLinearMap) (by
    intro a b
    have h : (f a - g a) * (f b - g b) = 0 := by
      obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (f a - g a)
      have hy' := diff a
      rw [← hy] at hy' ⊢
      exact kill y (hL (Ideal.Quotient.eq_zero_iff_mem.mp hy')) _ (diff b)
    change f (a*b) - g (a*b) = f a * (f b - g b) + f b * (f a - g a)
    rw [map_mul, map_mul]
    linear_combination -h)
  have hd (v : Ω[P⁄R]) : Ideal.Quotient.factor hJ (d.liftKaehlerDifferential v) = 0 := by
    have hv : v ∈ Submodule.span P (Set.range (D R P)) := by
      rw [span_range_derivation]; trivial
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,rfl⟩ := hv
      rw [Derivation.liftKaehlerDifferential_comp_D]; exact diff a
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, zero_add]
    | smul a b _ hb => rw [map_smul, Algebra.smul_def, map_mul, hb, mul_zero]
  have hd' : d.liftKaehlerDifferential (D R P x.val) = 0 := by
    refine Submodule.smul_induction_on (p := fun w => d.liftKaehlerDifferential w = 0) hx ?_ ?_
    · intro r hr v _; rw [map_smul]; exact kill r hr _ (hd v)
    · intro a b ha hb; rw [map_add, ha, hb, zero_add]
  rw [Derivation.liftKaehlerDifferential_comp_D] at hd'
  change f x - g x = 0 at hd'
  rw [hz _ x.property, sub_zero] at hd'
  have hx' := hi (show x.val ∈ J ⊓ I from ⟨Ideal.Quotient.eq_zero_iff_mem.mp hd',x.property⟩)
  have he : Submodule.map I.subtype (maximalIdeal P • (⊤ : Submodule P I)) =
      maximalIdeal P * I := by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]; rfl
  rw [← he] at hx'
  obtain ⟨y,hy,he'⟩ := hx'
  exact I.subtype_injective he' ▸ hy

variable [IsLocalRing R] [Algebra R S]

private def Test (p : S →ₐ[R] ResidueField R) : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [IsArtinianRing A] [IsArtinianRing B]
    (q : A →ₐ[R] B) (_ : Function.Surjective q) (_ : IsNilpotent (RingHom.ker q))
    (e : B →ₐ[R] ResidueField R) (_ : Function.Surjective e)
    (a : S →ₐ[R] B), e.comp a = p → ∃ b : S →ₐ[R] A, q.comp b = a

private lemma surj (p : S →ₐ[R] ResidueField R) : Function.Surjective p := by
  intro x
  obtain ⟨r,rfl⟩ := residue_surjective (R := R) x
  exact ⟨_,p.commutes r⟩

set_option maxHeartbeats 800000 in
private lemma localCriterion [IsLocalRing P] [IsNoetherianRing P] [IsLocalRing S]
    [Algebra P S] [IsScalarTower R P S] [Algebra.FormallySmooth R P]
    [Module.Free P Ω[P⁄R]] [Module.Finite P Ω[P⁄R]]
    (hs : Function.Surjective (algebraMap P S))
    (p : S →ₐ[R] ResidueField R) (t : Test p) : Algebra.FormallySmooth R S := by
  let f := IsScalarTower.toAlgHom R P S
  let I := RingHom.ker (algebraMap P S)
  let m := maximalIdeal P
  have hI : I ≤ m := le_maximalIdeal (RingHom.ker_ne_top _)
  obtain ⟨n,hn,hn'⟩ := truncation m I
  let J := m * I ⊔ m ^ n
  let L := I ⊔ m ^ n
  have hj : J ≤ L := sup_le_sup_right Ideal.mul_le_right _
  have hl : L ≤ m := sup_le hI (Ideal.pow_le_self hn)
  have hm : m * L ≤ J := by
    unfold L; rw [Ideal.mul_sup]; exact sup_le_sup_left Ideal.mul_le_right _
  have hi : J ⊓ I ≤ m * I := by
    rw [show J = m * I ⊔ m ^ n from rfl, sup_inf_assoc_of_le _ Ideal.mul_le_right]
    exact sup_le le_rfl hn'
  have aux (U : Ideal P) (hu : U ≤ m) : IsLocalRing (P ⧸ U) := by
    have : Nontrivial (P ⧸ U) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal P).ne_top hu)
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk U) Ideal.Quotient.mk_surjective
  have := aux J (hj.trans hl)
  have := aux L hl
  have : IsArtinianRing (P ⧸ J) := artinQuot J (n := n) le_sup_right
  have : IsArtinianRing (P ⧸ L) := artinQuot L (n := n) le_sup_right
  let q := Ideal.Quotient.factorₐ R hj
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hj
  have nil : IsNilpotent (RingHom.ker q) := by
    obtain ⟨k,hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal (P ⧸ J)).mp inferInstance
    refine ⟨k,le_bot_iff.mp ?_⟩
    exact (Ideal.pow_right_mono (le_maximalIdeal (RingHom.ker_ne_top q)) k).trans hk.le
  have hker : L ≤ RingHom.ker (p.comp f) := by
    rw [show RingHom.ker (p.comp f) = m from
      ker_eq_maximalIdeal (p.comp f).toRingHom ((surj p).comp hs)]
    exact hl
  let e := Ideal.Quotient.liftₐ L (p.comp f) hker
  have ha : RingHom.ker f ≤ RingHom.ker (Ideal.Quotient.mkₐ R L) := by
    change I ≤ RingHom.ker (Ideal.Quotient.mk L)
    rw [Ideal.mk_ker]; exact le_sup_left
  let a := f.liftOfSurjective hs (Ideal.Quotient.mkₐ R L) ha
  have af (z : P) : a (f z) = Ideal.Quotient.mk L z := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have ea : e.comp a = p := by
    ext y
    obtain ⟨z,rfl⟩ := (show Function.Surjective f from hs) y
    rw [AlgHom.comp_apply, af]; rfl
  obtain ⟨b,hb⟩ := t _ _ q hq nil e (surj e) a ea
  apply (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField
    P hs (IsNoetherian.noetherian _)).mpr
  have hk : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp hs
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨x,rfl⟩ := TensorProduct.mk_surjective P I _ hk v
  change cotangentComplexBaseChange R S P (ResidueField S) (1 ⊗ₜ[P] x) = 0 at hv
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply] at hv
  apply (fiber_zero hk x).mpr
  refine detect hj hl hm hi (b.comp f) ?_ ?_ x ((fiber_zero hk _).mp hv)
  · intro z
    change (q.comp b) (f z) = _
    rw [hb, af]
  · intro z hz
    change b (f z) = 0
    rw [show f z = 0 from hz,map_zero]

private lemma testLocalization (p : S →ₐ[R] ResidueField R) (t : Test p)
    (M : Submonoid S) (h : ∀ y : M, IsUnit (p y)) :
    Test (IsLocalization.liftAlgHom h : Localization M →ₐ[R] ResidueField R) := by
  intro A B _ _ _ _ _ _ _ _ q hq hn e he a ea
  let i := IsScalarTower.toAlgHom R S (Localization M)
  have hi : e.comp (a.comp i) = p := by
    rw [← AlgHom.comp_assoc, ea]
    ext x
    simp [i]
  obtain ⟨b,hb⟩ := t _ _ q hq hn e he _ hi
  have hu (y : M) : IsUnit (b y) := by
    have : IsLocalHom q.toRingHom := IsLocalHom.of_surjective _ hq
    apply (isUnit_map_iff q.toRingHom _).mp
    change IsUnit ((q.comp b) _)
    rw [hb]
    exact (IsLocalization.map_units (Localization M) y).map a
  refine ⟨IsLocalization.liftAlgHom hu, IsLocalization.algHom_ext M ?_⟩
  change (q.comp _).comp i = a.comp i
  rw [← hb]
  ext x
  simp [i]

set_option maxHeartbeats 800000 in
private lemma affineCriterion [IsNoetherianRing R] [Algebra.FiniteType R S]
    (p : S →ₐ[R] ResidueField R) (t : Test p) :
    ∃ s : S, p s ≠ 0 ∧ Algebra.Smooth R (Localization.Away s) := by
  let Q := RingHom.ker p
  have : Q.IsPrime := RingHom.ker_isPrime _
  let M := Q.primeCompl
  let T := Localization.AtPrime Q
  have tt := testLocalization p t M (fun y => isUnit_iff_ne_zero.mpr y.property)
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let C := MvPolynomial (Fin n) R
  let U := M.comap f
  let L := Localization U
  let g : L →ₐ[R] T := IsLocalization.liftAlgHom (M := U)
      (f := (IsScalarTower.toAlgHom R S T).comp f) fun x => by
    simpa using IsLocalization.map_units (M := M) T ⟨f x.1, x.2⟩
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨s, rfl⟩ := hf s
    refine ⟨IsLocalization.mk' (M := U) _ x ⟨s, hs⟩, ?_⟩
    simp [g, IsLocalization.lift_mk', Units.mul_inv_eq_iff_eq_mul, IsUnit.liftRight]
  let := g.toAlgebra
  have : IsScalarTower R L T := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsLocalRing L := by
    let q := Q.comap f.toRingHom
    have : q.IsPrime := Ideal.comap_isPrime _ _
    exact inferInstanceAs (IsLocalRing (Localization.AtPrime q))
  have : Algebra.FormallyEtale C L := .of_isLocalization U
  have : Algebra.FormallySmooth R L := .comp _ C _
  have : Module.Free L Ω[L⁄R] :=
    .of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R C L)
  have : Algebra.IsSmoothAt R Q := localCriterion (P := L) (S := T) hg _ tt
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.IsSmoothAt.exists_notMem_smooth R Q

variable {X : SchemeOverRing R}

private lemma chartTest (p : FieldPoint X (ResidueField R)) (t : ArtinPointLifting p)
    (j : Spec (.of S) ⟶ X.left) [IsOpenImmersion j]
    (hj : j ≫ X.hom = smap (algebraMap R S)) (r : S →ₐ[R] ResidueField R)
    (hr : smap r.toRingHom ≫ j = p.left) : Test r := by
  intro A B _ _ _ _ _ _ _ _ q hq hn e he a ea
  have ha : (smap a.toRingHom ≫ j) ≫ X.hom = smap (algebraMap R B) := by
    rw [Category.assoc,hj]
    rw [← a.comp_algebraMap]
    simp only [smap,CommRingCat.ofHom_comp,Spec.map_comp]
    rfl
  have ha' : smap e.toRingHom ≫ smap a.toRingHom ≫ j = p.left := by
    rw [← hr, ← Category.assoc, ← ea]
    change _ = smap (e.toRingHom.comp a.toRingHom) ≫ j
    rw [show smap (e.toRingHom.comp a.toRingHom) = smap e.toRingHom ≫ smap a.toRingHom by
      simp only [smap,CommRingCat.ofHom_comp,Spec.map_comp]]
  obtain ⟨b,hb,hb'⟩ := t _ _ q hq hn e he _ ha ha'
  have range : Set.range b ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    have hc : b (closedPoint A) ∈ j.opensRange := by
      have : IsLocalHom q.toRingHom := IsLocalHom.of_surjective _ hq
      have h : smap q.toRingHom (closedPoint B) = closedPoint A := comap_closedPoint q.toRingHom
      rw [← h,← Scheme.Hom.comp_apply,hb']
      exact ⟨_,rfl⟩
    exact ((specializes_closedPoint z).map b.continuous).mem_open j.opensRange.isOpen hc
  obtain ⟨l,hl⟩ := Spec.map_surjective (IsOpenImmersion.lift j b range)
  have hl' : Spec.map l ≫ j = b := by rw [hl,IsOpenImmersion.lift_fac]
  have hcomp : CommRingCat.ofHom (algebraMap R S) ≫ l = CommRingCat.ofHom (algebraMap R A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← show j ≫ X.hom = Spec.map _ from hj, ← Category.assoc,hl',hb]
  let d : S →ₐ[R] A := ⟨l.hom, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp)⟩
  refine ⟨d, ?_⟩
  have hd : l ≫ CommRingCat.ofHom q.toRingHom = CommRingCat.ofHom a.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono j).mp
    rw [Spec.map_comp,Category.assoc,hl',hb']
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom hd)

private lemma chartSmooth [IsNoetherianRing R] [LocallyOfFiniteType X.hom]
    (p : FieldPoint X (ResidueField R)) (t : ArtinPointLifting p)
    (j : Spec (.of S) ⟶ X.left) [IsOpenImmersion j]
    (hj : j ≫ X.hom = smap (algebraMap R S)) (r : S →ₐ[R] ResidueField R)
    (hr : smap r.toRingHom ≫ j = p.left) :
    p.left (closedPoint (ResidueField R)) ∈ smoothLocus X.hom := by
  have ft : LocallyOfFiniteType (smap (algebraMap R S)) := by rw [← hj]; infer_instance
  have : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ft)
  obtain ⟨s,hs,hsm⟩ := affineCriterion r (chartTest p t j hj r hr)
  let a := smap (algebraMap S (Localization.Away s))
  have mem : smap r.toRingHom (closedPoint (ResidueField R)) ∈ a.opensRange := by
    rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of S)]
    change r s ∉ maximalIdeal (ResidueField R)
    simpa using hs
  have eq : (a ≫ j) ≫ X.hom = smap (algebraMap R (Localization.Away s)) := by
    rw [Category.assoc,hj,IsScalarTower.algebraMap_eq R S (Localization.Away s)]
    simp only [a,smap,CommRingCat.ofHom_comp,Spec.map_comp]
  apply (memSmoothLocus _ _).mpr
  refine ⟨(a ≫ j).opensRange,?_,?_⟩
  · rw [← hr]
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp mem
    exact ⟨z,congrArg j hz⟩
  · rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc,eq]
    have : Smooth (smap (algebraMap R (Localization.Away s))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hsm)
    infer_instance

theorem criterion : Specs.GeoVolumeTwo.EtaArtinSmooth.criterion.{u} := by
  intro R _ _ _ X _ p t
  obtain ⟨B,j,hj,hx,-⟩ := affineAround X.left ⊤ (p.left (closedPoint (ResidueField R))) trivial
  have hp : Set.range p.left ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim (α := ↥(Spec (CommRingCat.of (ResidueField R)))) z
      (closedPoint (ResidueField R))]
    exact hx
  obtain ⟨g,hg⟩ := Spec.map_surjective (j ≫ X.hom)
  obtain ⟨r,hr⟩ := Spec.map_surjective (IsOpenImmersion.lift j p.left hp)
  have hr' : Spec.map r ≫ j = p.left := by rw [hr,IsOpenImmersion.lift_fac]
  have he : g ≫ r = CommRingCat.ofHom (algebraMap R (ResidueField R)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,hg,← Category.assoc,hr']
    exact Over.w p
  let := g.hom.toAlgebra
  let a : B →ₐ[R] ResidueField R :=
    ⟨r.hom,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he)⟩
  exact chartSmooth (S := B) p t j hg.symm a hr'

end
end GeoVolumeTwo.EtaArtinSmooth
