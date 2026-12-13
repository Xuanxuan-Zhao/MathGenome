import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA11
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleEquation
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PowerSeries
import Mathlib.RingTheory.AdicCompletion.LocalRing
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.CoefficientRings.CompleteRegularPowerSeries
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.MaximalCohenMacaulayDuality
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RationalBlowup
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalGeneration

universe u
noncomputable section
namespace GeoVolumeTwo.DoubleEquation

/-! ### From the Hilbert function to a complete hypersurface -/
section
open IsLocalRing MvPolynomial CommutativeAlgebraNotes
variable {k : Type u} [Field k]
local notation "S" => MvPowerSeries (Fin 3) k
local notation "P" => MvPolynomial (Fin 3) k

theorem homogeneous_mem {n : ℕ} {p : P} (hp : p.IsHomogeneous n) :
    (p : S) ∈ maximalIdeal S ^ n := by
  have hm := (CompleteRegularPowerSeries.overField k 3).2.2.2.1
  have h : p ∈ idealOfVars (Fin 3) k ^ n :=
    (mem_pow_idealOfVars_iff' _ _).mpr fun _ hd => hp.coeff_eq_zero hd.ne
  have hg := Ideal.mem_map_of_mem coeToMvPowerSeries.ringHom h
  rw [Ideal.map_pow, idealOfVars, Ideal.map_span, ← Set.range_comp] at hg
  rw [hm]
  have e : (coeToMvPowerSeries.ringHom : P →+* S) ∘ X = MvPowerSeries.X := funext coe_X
  rw [e] at hg
  exact hg

theorem homogeneous_lift (n : ℕ) (g : S) (hg : g ∈ maximalIdeal S ^ n) :
    ∃ p : P, p.IsHomogeneous n ∧ g - (p : S) ∈ maximalIdeal S ^ (n+1) := by
  obtain ⟨_, _, _, hm, _, _, _, e, he⟩ := CompleteRegularPowerSeries.overField k 3
  induction n generalizing g with
  | zero =>
    refine ⟨C (MvPowerSeries.constantCoeff g), isHomogeneous_C _ _, ?_⟩
    rw [pow_one, ← residue_eq_zero_iff, ← e.map_eq_zero_iff, he, map_sub,
      coe_C, MvPowerSeries.constantCoeff_C, sub_self]
  | succ n ih =>
    let T (a : S) := ∃ p : P, p.IsHomogeneous (n+1) ∧
      a - (p : S) ∈ maximalIdeal S ^ (n+1+1)
    have hadd (a b : S) (ha : T a) (hb : T b) : T (a+b) := by
      obtain ⟨p,hp,ha⟩ := ha
      obtain ⟨q,hq,hb⟩ := hb
      refine ⟨p+q,hp.add hq,?_⟩
      rw [coe_add, add_sub_add_comm]
      exact add_mem ha hb
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on (C := T) hg ?_ hadd
    intro a ha b hb
    rw [hm] at hb
    revert a
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i,rfl⟩ := hb
      intro a ha
      obtain ⟨p,hp,hap⟩ := ih a ha
      refine ⟨p * X i, hp.mul (isHomogeneous_X _ _), ?_⟩
      rw [coe_mul, coe_X, ← sub_mul, pow_succ _ (n+1)]
      exact Ideal.mul_mem_mul hap (hm.symm ▸ Ideal.subset_span (Set.mem_range_self i))
    | zero =>
      intro a ha
      exact ⟨0, isHomogeneous_zero _ _ _, by simp⟩
    | add b c _ _ hb hc =>
      intro a ha
      rw [mul_add]
      exact hadd _ _ (hb a ha) (hc a ha)
    | smul r b _ hb =>
      intro a ha
      rw [smul_eq_mul, ← mul_assoc]
      exact hb _ (Ideal.mul_mem_right _ _ ha)

/-- Successive cancellation modulo powers of the maximal ideal gives zero in the
quotient by (f), by Krull intersection in that quotient. -/
theorem principal_of_reduction {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (K : Ideal R) (hK : K ≠ ⊤) (f : R) (hf : f ∈ K)
    (reduce : ∀ n : ℕ, ∀ g ∈ K, g ∈ maximalIdeal R ^ n →
      ∃ b, g - f*b ∈ maximalIdeal R ^ (n+1)) :
    K = Ideal.span {f} := by
  let I := Ideal.span ({f} : Set R)
  have hi : I ≤ K := (Ideal.span_singleton_le_iff_mem K).mpr hf
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (fun h => hK (top_unique (h ▸ hi)))
  let q := Ideal.Quotient.mk I
  have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hq : (maximalIdeal R).map q = maximalIdeal (R ⧸ I) := by
    rw [← maximalIdeal_comap q, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  refine le_antisymm ?_ hi
  intro g hg
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q g ∈ (⊥ : Ideal (R ⧸ I))
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal _) Ideal.IsPrime.ne_top',
    Ideal.mem_iInf]
  intro n
  have aux : ∃ a ∈ K, a ∈ maximalIdeal R ^ n ∧ q a = q g := by
    induction n with
    | zero => exact ⟨g,hg,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨a,ha,hn,he⟩ := ih
      obtain ⟨b,hb⟩ := reduce n a ha hn
      refine ⟨a-f*b, K.sub_mem ha (K.mul_mem_right b hf), hb, ?_⟩
      have hz : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_sub, map_mul, hz, zero_mul, sub_zero, he]
  obtain ⟨a,_,ha,he⟩ := aux
  rw [← he, ← hq, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem q ha


variable {A : CommRingCat.{u}} [IsLocalRing A]

theorem lift_equation (F : Series A →+* Hat A) (hF : Function.Surjective F)
    (hmap : (maximalIdeal (Series A)).map F =
      (maximalIdeal A).map (algebraMap A (Hat A)))
    (Q : Poly A) (hQ : Q.IsHomogeneous 2) (hgr : Graded A F Q) :
    ∃ f : Series A, RingHom.ker F = Ideal.span {f} ∧
      f - (Q : Series A) ∈ maximalIdeal (Series A) ^ 3 := by
  let m := maximalIdeal (Series A)
  have hrel : F Q ∈ (m ^ 3).map F := by
    rw [Ideal.map_pow, show m.map F = _ from hmap]
    exact ((hgr 2).1 Q hQ).2.mpr (.inr ⟨le_rfl, 1, isHomogeneous_one _ _, (mul_one Q).symm⟩)
  obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective F hF).mp hrel
  let f := (Q : Series A) - a
  have hf : f ∈ RingHom.ker F := by rw [RingHom.mem_ker, show f = _ from rfl, map_sub, he, sub_self]
  refine ⟨f, ?_, by simpa [f] using (m ^ 3).neg_mem ha⟩
  have hr : IsRegularLocalRing (Series A) :=
    (CompleteRegularPowerSeries.overField (ResidueField A) 3).2.1
  have hk : RingHom.ker F ≠ ⊤ := by
    intro h
    have h1 : F ((1 : Poly A) : Series A) = 0 := RingHom.mem_ker.mp (h.symm ▸ Submodule.mem_top)
    have hh := ((hgr 0).1 1 (isHomogeneous_one _ _)).2.mp (by rw [h1]; exact zero_mem _)
    simp at hh
  apply principal_of_reduction _ hk f hf
  intro n g hg hn
  obtain ⟨p,hp,hd⟩ := homogeneous_lift n g hn
  have hFp := Ideal.mem_map_of_mem F hd
  rw [Ideal.map_pow, hmap, map_sub, RingHom.mem_ker.mp hg, zero_sub, neg_mem_iff] at hFp
  rcases ((hgr n).1 p hp).2.mp hFp with h | ⟨hn',r,hr',he'⟩
  · exact ⟨0, by simpa [h] using hd⟩
  · refine ⟨(r : Series A), ?_⟩
    rw [he', coe_mul] at hd
    have hprod := Ideal.mul_mem_mul ha (homogeneous_mem hr')
    rw [← pow_add, show 3 + (n-2) = n+1 by omega] at hprod
    rw [show f = (Q : Series A) - a from rfl, sub_mul, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hd hprod


variable [IsNoetherianRing A]
open AdicCompletion

theorem contraction (n : ℕ) :
    ((maximalIdeal (Hat A)) ^ n).comap (algebraMap A (Hat A)) = maximalIdeal A ^ n := by
  ext a
  rw [Ideal.mem_comap, maximalIdeal_eq_map, ← Ideal.map_pow,
    ← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
    pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    LinearMap.mem_ker, AdicCompletion.algebraMap_apply]
  simp [AdicCompletion.eval, Ideal.mul_top, Ideal.Quotient.eq_zero_iff_mem]

theorem approximate (n : ℕ) (b : Hat A) :
    ∃ a : A, b - algebraMap A (Hat A) a ∈ maximalIdeal (Hat A) ^ n := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (b.1 n)
  refine ⟨a, ?_⟩
  rw [maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem A,
    ← Ideal.smul_top_eq_map, pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    LinearMap.mem_ker, AdicCompletion.algebraMap_apply]
  simpa [AdicCompletion.eval, sub_eq_zero] using ha.symm

theorem graded_of_kernel (F : Series A →+* Hat A) (hF : Function.Surjective F)
    (Q : Poly A)
    (hk : ∀ n : ℕ, ∀ p : Poly A, p.IsHomogeneous n →
      (F p ∈ maximalIdeal (Hat A) ^ (n+1) ↔
        p = 0 ∨ (2 ≤ n ∧ ∃ r : Poly A, r.IsHomogeneous (n-2) ∧ p = Q*r))) :
    Graded A F Q := by
  have := IsLocalHom.of_surjective F hF
  have hm (n : ℕ) : (maximalIdeal (Series A) ^ n).map F = maximalIdeal (Hat A) ^ n := by
    rw [Ideal.map_pow, ← maximalIdeal_comap F, Ideal.map_comap_of_surjective F hF]
  unfold Graded
  dsimp only
  rw [← maximalIdeal_eq_map]
  intro n
  refine ⟨fun p hp => ⟨?_, hk n p hp⟩, ?_, contraction _⟩
  · obtain ⟨a,ha⟩ := approximate (n+1) (F p)
    refine ⟨a,?_,ha⟩
    rw [← contraction (A := A) n, Ideal.mem_comap]
    have h := Ideal.mem_map_of_mem F (homogeneous_mem hp)
    rw [hm] at h
    simpa using sub_mem h (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
  · intro a ha
    have h := Ideal.mem_map_of_mem (algebraMap A (Hat A)) ha
    rw [Ideal.map_pow, ← maximalIdeal_eq_map, ← hm] at h
    obtain ⟨g,hg,he⟩ := (Ideal.mem_map_iff_of_surjective F hF).mp h
    obtain ⟨p,hp,hd⟩ := homogeneous_lift _ _ hg
    refine ⟨p,hp,?_⟩
    have ht := Ideal.mem_map_of_mem F hd
    rw [hm, map_sub, he] at ht
    exact sub_mem_comm_iff.mp ht

open AlgebraicGeometry CategoryTheory

theorem equal_char (h : SurfacePresentation (Spec A)) :
    ringChar (ResidueField (Hat A)) = ringChar (Hat A) := by
  obtain ⟨_,R,hR,D,alg,_,s,_⟩ := h
  let i := ((Scheme.ΓSpecIso D).inv ≫ s.appTop ≫ (Scheme.ΓSpecIso A).hom).hom
  let j := (algebraMap A (Hat A)).comp (i.comp (algebraMap R D))
  suffices ∃ (K : Type u) (_ : Field K), Nonempty (K →+* Hat A) by
    obtain ⟨K,_,⟨f⟩⟩ := this
    have := charP_of_injective_ringHom f.injective (ringChar K)
    have := charP_of_injective_ringHom ((residue _).comp f).injective (ringChar K)
    exact (ringChar.eq _ (ringChar K)).trans (ringChar.eq _ (ringChar K)).symm
  cases hR with
  | field K => exact ⟨K, inferInstance, ⟨j⟩⟩
  | series K => exact ⟨K, inferInstance, ⟨j.comp MvPowerSeries.C⟩⟩

theorem present (h : SurfacePresentation (Spec A)) (x : Fin 3 → A)
    (hx : Ideal.span (Set.range x) = maximalIdeal A) :
    ∃ F : Series A →+* Hat A, Function.Surjective F ∧
      (∀ a : A, F (MvPowerSeries.C (residue A a)) - algebraMap A (Hat A) a ∈
        (maximalIdeal A).map (algebraMap A (Hat A))) ∧
      (∀ i, F (MvPowerSeries.X i) = algebraMap A (Hat A) (x i)) := by
  have : IsNoetherianRing (Hat A) :=
    P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
  let j := algebraMap A (Hat A)
  let e := RingEquiv.ofBijective (ResidueField.map j) (residueField_map_bijective A)
  obtain ⟨σ,he,hp⟩ := PowerSeries.presentation (Hat A) (equal_char h) (ResidueField A) e
  have hm : Ideal.span (Set.range (j ∘ x)) = maximalIdeal (Hat A) := by
    rw [maximalIdeal_eq_map, Set.range_comp, ← Ideal.map_span, hx]
  obtain ⟨F,_,hs,hC,hX,_⟩ := hp 3 _ hm
  refine ⟨F,hs,fun a => ?_,hX⟩
  rw [← maximalIdeal_eq_map, ← residue_eq_zero_iff, map_sub, hC, sub_eq_zero]
  exact (RingHom.congr_fun he (residue A a)).trans (ResidueField.map_residue j a)

theorem three_generators (h : Hilbert A) :
    ∃ x : Fin 3 → A, Ideal.span (Set.range x) = maximalIdeal A := by
  have he : (maximalIdeal A).spanFinrank = 3 := by
    let I := maximalIdeal A
    have hn := h 1
    rw [pow_one] at hn
    have hc : Submodule.comap I.subtype (I ^ 2 : Ideal A) = LinearMap.ker I.toCotangent := by
      ext x
      exact I.mem_toCotangent_ker.symm
    change Module.length A (I ⧸ Submodule.comap I.subtype (I ^ 2 : Ideal A)) = _ at hn
    rw [hc, (LinearMap.quotKerEquivOfSurjective I.toCotangent I.toCotangent_surjective).length_eq] at hn
    change Module.length A (CotangentSpace A) = _ at hn
    rw [Module.length_eq_of_surjective (R := ResidueField A) («S» := A) residue_surjective,
      Module.length_eq_finrank] at hn
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact Nat.cast_injective (R := ℕ∞) (by simpa [show (2 : ℕ∞) + 1 = 3 by decide] using hn)
  obtain ⟨s,hs',hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  let e := Fintype.equivFinOfCardEq (show Fintype.card s = 3 by simpa [he] using hs')
  refine ⟨fun i => (e.symm i).val, ?_⟩
  have hr : Set.range (fun i => (e.symm i).val) = (s : Set A) := by
    ext a
    exact ⟨by rintro ⟨i,rfl⟩; exact (e.symm i).property,
      fun ha => ⟨e ⟨a,ha⟩, by simp⟩⟩
  rw [hr]
  exact hs

abbrev Forms (k : Type u) [Field k] (n : ℕ) := homogeneousSubmodule (Fin 3) k n

theorem forms_dim (k : Type u) [Field k] (n : ℕ) :
    Module.finrank k (Forms k n) = (n+2).choose 2 := by
  let t := (Finset.univ : Finset (Fin 3)).finsuppAntidiag n
  have ht : {d : Fin 3 →₀ ℕ | d.degree = n} = (t : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [t, Finsupp.degree_eq_sum]
  rw [Forms, homogeneousSubmodule_eq_finsupp_supported, ht,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq,
    Module.finrank_finsupp_self]
  refine (Fintype.card_coe t).trans ?_
  unfold t
  rw [Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin, show 3+n-1=n+2 by omega, Nat.choose_symm_add]

variable (F : Series A →+* Hat A)

def relations (n : ℕ) : Submodule (ResidueField A) (Forms (ResidueField A) n) where
  carrier := {p | F p.val ∈ maximalIdeal (Hat A) ^ (n+1)}
  zero_mem' := by change F (((0 : Poly A) : Series A)) ∈ maximalIdeal (Hat A) ^ (n+1); simp
  add_mem' := by
    intro a b ha hb
    change F (((a.val + b.val : Poly A) : Series A)) ∈ maximalIdeal (Hat A) ^ (n+1)
    rw [coe_add, map_add]
    exact add_mem ha hb
  smul_mem' := by
    intro r a ha
    change F (((r • a.val : Poly A) : Series A)) ∈ maximalIdeal (Hat A) ^ (n+1)
    rw [smul_eq_C_mul, coe_mul, map_mul]
    exact Ideal.mul_mem_left _ _ ha


/-- Compare forms and ideal powers in the same truncated completion. The form map
is A-linear since the difference of two lifts of a scalar raises the order by one. -/
theorem relations_dim (hF : Function.Surjective F)
    (hc : ∀ a : A, F (MvPowerSeries.C (residue A a)) - algebraMap A (Hat A) a ∈
      (maximalIdeal A).map (algebraMap A (Hat A)))
    (hh : Hilbert A) (n : ℕ) :
    2*n+1 + Module.finrank (ResidueField A) (relations F n) = (n+2).choose 2 := by
  let H := Forms (ResidueField A) n
  let I := maximalIdeal A ^ n
  let J := maximalIdeal (Hat A) ^ (n+1)
  let j := algebraMap A (Hat A)
  let q := Ideal.Quotient.mk J
  have := IsLocalHom.of_surjective F hF
  have hm (d : ℕ) : (maximalIdeal (Series A) ^ d).map F = maximalIdeal (Hat A) ^ d := by
    rw [Ideal.map_pow, ← maximalIdeal_comap F, Ideal.map_comap_of_surjective F hF]
  have mem (p : H) : F p.val ∈ maximalIdeal (Hat A) ^ n := by
    rw [← hm]
    exact Ideal.mem_map_of_mem F (homogeneous_mem p.property)
  let f : H →ₗ[A] Hat A ⧸ J :=
    { toFun := fun p => q (F p.val)
      map_add' := by
        intro p r
        simp only [Submodule.coe_add, coe_add, map_add]
      map_smul' := by
        intro a p
        change q (F (((residue A a • p.val : Poly A) : Series A))) = q (j a * F p.val)
        rw [smul_eq_C_mul, coe_mul, coe_C, map_mul, Ideal.Quotient.eq, ← sub_mul]
        have ha := hc a
        rw [← maximalIdeal_eq_map] at ha
        unfold J
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha (mem p) }
  let g := ((Ideal.Quotient.mkₐ A J).toLinearMap.comp (Algebra.linearMap A (Hat A))).comp I.subtype
  have eg : LinearMap.ker g = Submodule.comap I.subtype (maximalIdeal A ^ (n+1) : Ideal A) := by
    ext x
    change q (j x.val) = 0 ↔ x.val ∈ maximalIdeal A ^ (n+1)
    rw [Ideal.Quotient.eq_zero_iff_mem, ← contraction (A := A) (n+1)]
    rfl
  have er : LinearMap.range f = LinearMap.range g := by
    apply le_antisymm
    · rintro _ ⟨p,rfl⟩
      obtain ⟨a,ha⟩ := approximate (n+1) (F p.val)
      have ha' : a ∈ I := by
        rw [show I = _ from (contraction (A := A) n).symm, Ideal.mem_comap]
        simpa using sub_mem (mem p) (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
      exact ⟨⟨a,ha'⟩,(Ideal.Quotient.eq.mpr ha).symm⟩
    · rintro _ ⟨a,rfl⟩
      have h := Ideal.mem_map_of_mem j a.property
      unfold I j at h
      rw [Ideal.map_pow, ← maximalIdeal_eq_map, ← hm] at h
      obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective F hF).mp h
      obtain ⟨p,hp,hd⟩ := homogeneous_lift _ _ hb
      have ht := Ideal.mem_map_of_mem F hd
      rw [hm, map_sub, he] at ht
      exact ⟨⟨p,hp⟩,(Ideal.Quotient.eq.mpr ht).symm⟩
  have ef : LinearMap.ker f = (relations F n).restrictScalars A := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  have hl := hh n
  rw [← eg, g.quotKerEquivRange.length_eq, ← er, ← f.quotKerEquivRange.length_eq, ef] at hl
  have : Module.Finite (ResidueField A) H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  change Module.length A (H ⧸ relations F n) = _ at hl
  rw [Module.length_eq_of_surjective (R := ResidueField A) («S» := A) residue_surjective,
    Module.length_eq_finrank, ← Nat.cast_ofNat (R := ℕ∞) (n := 2), ← Nat.cast_mul,
    ← Nat.cast_succ, Nat.cast_inj] at hl
  rw [← forms_dim (ResidueField A), ← (relations F n).finrank_quotient_add_finrank, hl]


theorem quadratic_relation (hF : Function.Surjective F)
    (hc : ∀ a : A, F (MvPowerSeries.C (residue A a)) - algebraMap A (Hat A) a ∈
      (maximalIdeal A).map (algebraMap A (Hat A)))
    (hh : Hilbert A) :
    ∃ Q : Poly A, Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧ Graded A F Q := by
  have hd := relations_dim F hF hc hh
  have fin (n : ℕ) : Module.Finite (ResidueField A) (Forms (ResidueField A) n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have : Nontrivial (relations F 2) := Module.nontrivial_of_finrank_pos
    (R := ResidueField A) (by
      have h := hd 2
      change 5 + Module.finrank (ResidueField A) (relations F 2) = 6 at h
      omega)
  obtain ⟨q,hq⟩ := exists_ne (0 : relations F 2)
  let Q := q.val.val
  have hQ : Q ≠ 0 := fun h => hq (Subtype.ext (Subtype.ext h))
  have h2 : Q.IsHomogeneous 2 := q.val.property
  have h3 : F Q ∈ maximalIdeal (Hat A) ^ 3 := q.property
  refine ⟨Q,h2,hQ,graded_of_kernel F hF Q ?_⟩
  intro n p hp
  by_cases hn : 2 ≤ n
  · let mulQ : Forms (ResidueField A) (n-2) →ₗ[ResidueField A] Forms (ResidueField A) n :=
      { toFun := fun r => ⟨Q*r.val, by
          have h := h2.mul (show r.val.IsHomogeneous (n-2) from r.property)
          rwa [Nat.add_sub_of_le hn] at h⟩
        map_add' := fun a b => Subtype.ext (mul_add Q a.val b.val)
        map_smul' := fun a b => Subtype.ext (mul_smul_comm a Q b.val) }
    have hi : Function.Injective mulQ := by
      intro a b hab
      exact Subtype.ext (mul_left_cancel₀ hQ (congrArg Subtype.val hab))
    have hle : LinearMap.range mulQ ≤ relations F n := by
      rintro _ ⟨r,rfl⟩
      have hr := Ideal.mem_map_of_mem F (homogeneous_mem
        (show r.val.IsHomogeneous (n-2) from r.property))
      have := IsLocalHom.of_surjective F hF
      rw [Ideal.map_pow, ← maximalIdeal_comap F, Ideal.map_comap_of_surjective F hF] at hr
      change F ((Q*r.val : Poly A) : Series A) ∈ maximalIdeal (Hat A) ^ (n+1)
      rw [coe_mul, map_mul]
      have h := Ideal.mul_mem_mul h3 hr
      rwa [← pow_add, show 3+(n-2)=n+1 by omega] at h
    have eq : LinearMap.range mulQ = relations F n := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [LinearMap.finrank_range_of_inj hi, forms_dim, Nat.sub_add_cancel hn]
      have h := hd n
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ n 1, Nat.choose_one_right,
        Nat.choose_one_right] at h
      change 2*n+1 + Module.finrank (ResidueField A) (relations F n) = (n+1) + (n + n.choose 2) at h
      omega
    change (⟨p,hp⟩ : Forms (ResidueField A) n) ∈ relations F n ↔ _
    rw [← eq]
    constructor
    · rintro ⟨r,hr⟩
      exact .inr ⟨hn,r.val,r.property,congrArg Subtype.val hr.symm⟩
    · rintro (rfl | ⟨_,r,hr,rfl⟩)
      · exact ⟨0,map_zero mulQ⟩
      · exact ⟨⟨r,hr⟩,rfl⟩
  · have hzero : Module.finrank (ResidueField A) (relations F n) = 0 := by
      have h := hd n
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · change 1 + Module.finrank (ResidueField A) (relations F 0) = 1 at h
        omega
      · change 3 + Module.finrank (ResidueField A) (relations F 1) = 3 at h
        omega
    have : Subsingleton (relations F n) := (Module.finrank_zero_iff (R := ResidueField A)).mp hzero
    constructor
    · intro h
      have e : (⟨⟨p,hp⟩,h⟩ : relations F n) = 0 := Subsingleton.elim _ _
      exact .inl (congrArg (fun r : relations F n => r.val.val) e)
    · rintro (rfl | ⟨h,_⟩)
      · simp
      · exact (hn h).elim

theorem equation_of_hilbert (h : SurfacePresentation (Spec A)) (hh : Hilbert A) :
    Equation A := by
  obtain ⟨x,hx⟩ := three_generators hh
  obtain ⟨G,hs,hc,hX⟩ := present h x hx
  obtain ⟨Q,hQ,hne,hgr⟩ := quadratic_relation G hs hc hh
  have := IsLocalHom.of_surjective G hs
  have hm : (maximalIdeal (Series A)).map G =
      (maximalIdeal A).map (algebraMap A (Hat A)) := by
    rw [← maximalIdeal_eq_map, ← maximalIdeal_comap G, Ideal.map_comap_of_surjective G hs]
  obtain ⟨f,hf,ht⟩ := lift_equation G hs hm Q hQ hgr
  exact ⟨x,Q,G,f,hx,hQ,hne,hs,hc,hX,hgr,hf,ht⟩

end

/-! ### Canonical stalks and local properties of surface models -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open SchemeFoundations.LineBundleSpecs (unit StalkRing ModuleStalk)
open private affine_sections_surjective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
open private unitStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open private stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private residueFieldMap_finite_of_closedPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : Scheme.{u}} {W : X.Modules}

lemma closed_residue {A : CommRingCat.{u}} [IsLocalRing A] [IsAlgClosed (ResidueField A)]
    (q : X ⟶ Spec A) [IsProper q] (x : X) (hx : IsClosed ({x} : Set X))
    (he : q x = closedPoint A) : IsAlgClosed (ResidueField (X.presheaf.stalk x)) := by
  have h : IsAlgClosed (ResidueField ((Spec A).presheaf.stalk (q x))) := by
    rw [he]
    exact IsAlgClosed.of_ringEquiv _ _ (ResidueField.mapEquiv
      (stalkClosedPointIso A).symm.commRingCatIsoToRingEquiv)
  have : IsAlgClosed ((Spec A).residueField (q x)) := h
  let g := (q.residueFieldMap x).hom
  have hb := IsAlgClosed.ringHom_bijective_of_isIntegral g
    (residueFieldMap_finite_of_closedPoint q x hx).to_isIntegral
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective g hb)

lemma stalk_surj [W.IsQuasicoherent] (f : unit X ⟶ W) [Epi f] (x : X) :
    Function.Surjective (stalkMap f x) := by
  have := unit_isQuasicoherent X
  intro m
  obtain ⟨U,hx,a,rfl⟩ := W.presheaf.exists_germ_eq m
  obtain ⟨V,hV,hxV,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  obtain ⟨b,hb⟩ := affine_sections_surjective hV f (W.presheaf.map (homOfLE h).op a)
  refine ⟨(unit X).presheaf.germ V x hxV b, ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf b).trans
    ((congrArg (W.presheaf.germ V x hxV) hb).trans
      (W.presheaf.germ_res_apply (homOfLE h) x hxV a))

open AdvCommAlg.Gorenstein.Specs
def CanonicalStalks (W : X.Modules) : Prop :=
  ∀ x : X, ∃ _ : IsNoetherianRing (StalkRing x),
    ∃ _ : Module.Finite (StalkRing x) (ModuleStalk W x),
      IsCanonicalModuleValue (StalkRing x) (ModuleStalk W x)

/-- If a scalar kills the image of 1, surjectivity makes it annihilate the whole
canonical module. Injectivity of the homothety then makes the scalar zero. -/
lemma stalk_bijective [W.IsQuasicoherent] (hW : CanonicalStalks W)
    (f : unit X ⟶ W) [Epi f] (x : X) :
    Function.Bijective (stalkMap f x) := by
  obtain ⟨hn,hf,hc⟩ := hW x
  obtain ⟨e,he⟩ := AdvCommAlg.Gorenstein.canonical_scalar_isomorphism _ _ hc
  let t : ModuleStalk (unit X) x ≃ₗ[StalkRing x] StalkRing x := unitStalkEquiv x
  refine ⟨?_,stalk_surj f x⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  apply t.injective
  rw [map_zero]
  apply e.injective
  ext y
  rw [he,he,zero_smul]
  obtain ⟨z,rfl⟩ := stalk_surj f x y
  have h : t m • z = t z • m := by
    apply t.injective
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [← map_smul, h, map_smul, hm, smul_zero]

lemma canonical_iso [W.IsQuasicoherent] (hW : CanonicalStalks W)
    (f : unit X ⟶ W) [Epi f] : IsIso f := by
  let T : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf _
  have he : IsIso (T.map f) := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (stalk_bijective hW f x)
  have : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab X) (T.map f)
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

lemma canonical_gorenstein [W.IsQuasicoherent] (hW : CanonicalStalks W)
    (f : unit X ⟶ W) [Epi f] (x : X) [IsNoetherianRing (StalkRing x)] :
    LocalGorensteinValue (StalkRing x) := by
  obtain ⟨_,hf,hc⟩ := hW x
  let t : ModuleStalk (unit X) x ≃ₗ[StalkRing x] StalkRing x := unitStalkEquiv x
  let e := t.symm.trans (LinearEquiv.ofBijective (stalkMap f x) (stalk_bijective hW f x))
  change injectiveDimension (ModuleCat.of (StalkRing x) (StalkRing x)) ≠ ⊤
  rw [injectiveDimension_eq_of_iso e.toModuleIso]
  exact hc.2.2.2.2
open CommutativeAlgebraNotes.Excellence
lemma excellent_surface {R : CommRingCat.{u}} (h : IsSurfaceBase R)
    (T : Type u) [CommRing T] [Algebra R T] [Algebra.EssFiniteType R T] : Excellent T := by
  cases h with
  | field k => exact Regrings.excellentFieldAlgebra k T
  | series k =>
    have := (CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 2).2.2.1
    exact Regrings.excellentCompleteAlgebra (MvPowerSeries (Fin 2) k) T

lemma excellent_stalk {Y : Scheme.{u}} (hy : SurfacePresentation Y) (x : Y) :
    Excellent (Y.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hxu, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨_,R,hR,a,ha⟩ := SurfaceModels.chart hy hu
  let := Y.presheaf.algebra_section_stalk (⟨x,hxu⟩ : U)
  have := hu.isLocalization_stalk ⟨x,hxu⟩
  have := Algebra.EssFiniteType.of_isLocalization (Y.presheaf.stalk x)
    (hu.primeIdealOf ⟨x,hxu⟩).asIdeal.primeCompl
  obtain ⟨_,_⟩ := SurfaceModels.compose R Γ(Y,U) (Y.presheaf.stalk x)
  exact excellent_surface hR _

lemma singular_dimension (R : Type u) [CommRing R] [IsLocalRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (h : ringKrullDim R ≤ 2) (hn : ¬ IsRegularLocalRing R) :
    ringKrullDim R = 2 := by
  have hp : 0 < ringKrullDim R := by
    by_contra! hz
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hz
    have hf : IsField R := Ring.KrullDimLE.isField_of_isDomain
    apply hn
    rw [IsRegularLocalRing.iff_finrank_cotangentSpace,
      finrank_cotangentSpace_eq_zero_iff.mpr hf, ringKrullDim_eq_zero_of_isField hf]
    simp
  have ho : 1 ≤ ringKrullDim R := Order.succ_le_of_lt hp
  have ht := lt_of_le_of_ne ho (fun he =>
    hn ((RegDepth.dimensionOne R he.symm).1.mp inferInstance))
  exact le_antisymm h (Order.succ_le_of_lt ht)

end

/-! ### Successors and adjunction on the exceptional fibre -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open SchemeFoundations.LineBundleSpecs (unit StalkRing ModuleStalk dual)
open SchemeFoundations.LineBundles (pullbackUnitIso tensorIso tensorUnitLeft)
open GeoVolumeTwo.ExceptionalDual
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
lemma inherit [IsAlgClosed (ResidueField A)] (hs : SurfacePresentation (Spec A)) (hm : IsNormalModification (B A).hom)
    (hv : ∀ z : (B A).left, (B A).hom z = closedPoint A → IsClosed ({z} : Set (B A).left) →
      NormalModificationVanishing (Spec ((B A).left.presheaf.stalk z)))
    {W : (B A).left.Modules} [W.IsQuasicoherent] (hw : CanonicalStalks W)
    (f : unit (B A).left ⟶ W) [Epi f] : Successors A := by
  have : IsProper (B A).hom := hm.1.2.2.1
  have : IsIntegral (B A).left := hm.1.2.1
  have hb := SurfaceModels.transfer _ hm.1 hs
  intro z hz hc R hn
  have hp := (SurfaceModels.localRing _ hb z).1
  obtain ⟨hdom,hic⟩ := hm.2 z
  obtain ⟨hno,_⟩ := hw z
  have hdim : ringKrullDim R ≤ 2 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).symm.le.trans hp.1
  refine ⟨hno,hdom,hic,closed_residue (B A).hom z hc hz,singular_dimension R hdim hn,
    hn,hp,hv z hz hc,canonical_gorenstein hw f z,?_⟩
  exact Regrings.normalCompletion R
    (Regrings.excellentConsequences R (excellent_stalk hb z)).2.2
    ((RegDepth.normal_iff_integrallyClosed R).mpr hic)

/-- Trivialize the canonical sheaf on the blowup and restrict the trivialization
to compute the dualizing sheaf of the exceptional fibre by adjunction. -/
lemma geometric_input (h : Hyp A) :
    Successors A ∧ ∃ D : (E A).left.Modules, IsCoherent D ∧
      CurveDuality (E A).hom D ∧ Nonempty (D ≅ dual (L A)) := by
  obtain ⟨ha,hi,hk,hd,hn,hs,hv,hg,_⟩ := h
  obtain ⟨hm,hv',_,_,S,hS,alg,hq,d,N,M,i,W,D,hdS,hle,he,hW,hD,⟨e,hep⟩,_,_,_,⟨adj⟩⟩ :=
    SURA11.result A hd hn hs hv
  have : IsClosedImmersion i := hW.1
  obtain ⟨w⟩ := (CanonicalCM.properties S A hq (RegDepth.localCM A hd.le)
    d 2 hdS (by simpa using hd)).2.2.2.2.1.mp hg
  let a := (associatedSheaf A).mapIso w.toModuleIso ≪≫ tildeSelf
  let b := (modulePullback (B A).hom).mapIso a ≪≫ pullbackUnitIso (B A).hom
  let f : unit (B A).left ⟶ W := b.inv ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction (B A).hom).homEquiv _ W).symm e.hom
  have : Epi f := by unfold f; infer_instance
  have : W.IsQuasicoherent := coherent_isQuasicoherent hW.2.1
  have hw : CanonicalStalks W := fun x => (hW.2.2.2 x).2.2
  have := canonical_iso hw f
  let t := (modulePullback (inc A)).mapIso (asIso f).symm ≪≫ pullbackUnitIso (inc A)
  exact ⟨inherit hs hm hv' hw f, D, hD.2.1, fibreDuality hd hs hv hq M hdS hle i he D hD,
    ⟨adj ≪≫ tensorIso t (Iso.refl _) ≪≫ tensorUnitLeft _⟩⟩

end

/-! ### Cohomology of a generating pencil -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GeoVolumeTwo.ExceptionalDual
open SchemeFoundations.LineBundleSpecs (unit dual)
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (.of k))

/-- Every functional on H¹(D) is obtained from the trace by a scalar endomorphism. -/
lemma trace_rank [IsProper p] (D : X.Modules) (hc : IsCoherent D)
    (hd : CurveDuality p D) : cohomologyDimension p D 1 ≤ 1 := by
  let H := baseCohomology p ⊤ 1
  obtain ⟨tr,ht⟩ := hd.1
  let f : k →ₗ[k] Module.Dual k (H.obj D) := LinearMap.toSpanSingleton k _ tr
  have hs : Function.Surjective f := by
    intro l
    obtain ⟨g,rfl⟩ := (ht D hc).surjective l
    obtain ⟨a,rfl⟩ := hd.2.2.2.surjective g
    refine ⟨a, ?_⟩
    dsimp only
    rw [ZCoh.scalarAction]
    ext y
    change a * tr y = tr (a • y)
    rw [map_smul, smul_eq_mul]
  have : Module.Finite k (H.obj D) := (ProperCoh.affineFiniteness p D hc 1).1
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Subspace.dual_finrank_eq, Module.finrank_self] at h
  exact h

lemma rank_bound (S : ShortComplex (ModuleCat.{u} k)) (he : S.Exact)
    (_ : Module.Finite k S.X₁) (_ : Module.Finite k S.X₂) (_ : Module.Finite k S.X₃) :
    Module.finrank k S.X₂ ≤ Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have h := S.g.hom.finrank_range_add_finrank_ker
  rw [← (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp he] at h
  have hf := LinearMap.finrank_range_le S.f.hom
  have hg := (LinearMap.range S.g.hom).finrank_le
  omega

/-- Apply the long exact sequence to the pencil with kernel D. Its two generators
and the trace bound give at most three independent sections. -/
lemma pencil_bound [IsProper p] (M D : X.Modules) (hc : IsCoherent D)
    (hd : CurveDuality p D) (h₀ : cohomologyDimension p (unit X) 0 = 1)
    (hM : IsCoherent M) (b : unit X ⊞ unit X ⟶ M) [Epi b]
    (e : kernel b ≅ D) : cohomologyDimension p M 0 ≤ 3 := by
  let S := ShortComplex.mk (kernel.ι b) b (kernel.condition b)
  have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel b) }
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.2.2 p ⊤
  let H := baseCohomology p ⊤ 0
  have : H.Additive := he.additive 0
  have := preservesBinaryBiproducts_of_preservesBinaryProducts H
  let a := H.mapBiprod (unit X) (unit X) ≪≫ ModuleCat.biprodIsoProd _ _
  let t := (baseCohomology p ⊤ 1).mapIso e
  have : Module.Finite k (H.obj (unit X)) := Module.finite_of_finrank_pos
    (show 0 < cohomologyDimension p (unit X) 0 by omega)
  have : Module.Finite k (H.obj (unit X ⊞ unit X)) := Module.Finite.of_surjective
    a.symm.toLinearEquiv.toLinearMap a.symm.toLinearEquiv.surjective
  have : Module.Finite k (H.obj M) := (ProperCoh.affineFiniteness p M hM 0).1
  have : Module.Finite k ((baseCohomology p ⊤ 1).obj D) := (ProperCoh.affineFiniteness p D hc 1).1
  have : Module.Finite k ((baseCohomology p ⊤ 1).obj (kernel b)) :=
    Module.Finite.of_surjective t.symm.toLinearEquiv.toLinearMap t.symm.toLinearEquiv.surjective
  have h := rank_bound _ (he.exact₃ hs 0).exact (k := k)
    (by exact inferInstanceAs (Module.Finite k (H.obj (unit X ⊞ unit X))))
    (by exact inferInstanceAs (Module.Finite k (H.obj M)))
    (by exact inferInstanceAs (Module.Finite k ((baseCohomology p ⊤ 1).obj (kernel b))))
  change Module.finrank k (H.obj M) ≤ Module.finrank k (H.obj (unit X ⊞ unit X)) +
    Module.finrank k ((baseCohomology p ⊤ 1).obj (kernel b)) at h
  rw [a.toLinearEquiv.finrank_eq,t.toLinearEquiv.finrank_eq] at h
  change cohomologyDimension p M 0 ≤ Module.finrank k (H.obj (unit X) × H.obj (unit X)) +
    cohomologyDimension p D 1 at h
  rw [Module.finrank_prod, show Module.finrank k (H.obj (unit X)) = 1 from h₀] at h
  have := trace_rank p D hc hd
  omega

lemma euler_two_opens [IsProper p] {U V : X.Opens} (hu : IsAffineOpen U)
    (hv : IsAffineOpen V) (hc : U ⊔ V = ⊤)
    (F : X.Modules) (hf : IsCoherent F) :
    ∃ h : HasFiniteCohomology p F, eulerCharacteristic p F h =
      (cohomologyDimension p F 0 : ℤ) - cohomologyDimension p F 1 := by
  let C : ULift.{u} (Fin 2) → X.Opens := fun k => if k.down = 0 then U else V
  have hcov : (⨆ k, C k) = ⊤ := by
    apply top_unique
    rw [← hc]
    exact sup_le (le_iSup C ⟨0⟩) (le_iSup C ⟨1⟩)
  have ha : ∀ k, IsAffineOpen (C k) := by
    intro k
    unfold C
    split <;> assumption
  obtain ⟨e,_⟩ := ZCoh.cech.2.2 p C hcov (ZCoh.cech.1 p C ha)
  have hz (n : ℕ) (hn : 2 ≤ n) : Subsingleton ((baseCohomology p ⊤ n).obj F) := by
    have h := LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_homology_of_card_le
      (X := Over.mk p) C F n (by simpa using hn)
    exact ModuleCat.isZero_iff_subsingleton.mp (h.of_iso (e F (coherent_isQuasicoherent hf) n))
  refine ⟨⟨fun n => (ProperCoh.affineFiniteness p F hf n).1,2,hz⟩, ?_⟩
  unfold eulerCharacteristic
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ,sub_eq_add_neg]
  · intro n hn
    apply Finset.mem_range.mpr
    by_contra! h
    have := hz n h
    exact hn (by simp [cohomologyDimension,Module.finrank_zero_of_subsingleton])

lemma section_count (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (hz : Subsingleton ((baseCohomology p ⊤ 1).obj S.X₁))
    (hf : Module.Finite k ((baseCohomology p ⊤ 0).obj S.X₂)) :
    cohomologyDimension p S.X₂ 0 =
      cohomologyDimension p S.X₁ 0 + cohomologyDimension p S.X₃ 0 := by
  obtain ⟨_,he⟩ := ZCoh.boundaries.1.2.2 p ⊤
  let H := baseCohomology p ⊤ 0
  have : H.Additive := he.additive 0
  have hin : Mono (H.map S.f) := he.mono_zero hs
  have hout : Epi (H.map S.g) :=
    (he.exact₃ hs 0).exact.epi_f ((ModuleCat.isZero_iff_subsingleton.mpr hz).eq_of_tgt _ _)
  have hx : (S.map H).Exact := (he.exact₂ hs 0).exact
  have hk : LinearMap.range (H.map S.f).hom = LinearMap.ker (H.map S.g).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hx
  have h := (H.map S.g).hom.finrank_range_add_finrank_ker
  rw [← hk,LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective _).mp hin),
    LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hout),
    finrank_top,add_comm] at h
  exact h.symm

lemma recurrence (V : ℕ → X.Modules)
    (hf : ∀ n, Module.Finite k ((baseCohomology p ⊤ 0).obj (V n)))
    (hz : ∀ n, Subsingleton ((baseCohomology p ⊤ 1).obj (V n)))
    (seq : ∀ n, ∃ S : ShortComplex X.Modules, S.ShortExact ∧ Nonempty (S.X₁ ≅ V n) ∧
      Nonempty (S.X₂ ≅ V (n+1) ⊞ V (n+1)) ∧ Nonempty (S.X₃ ≅ V (n+2)))
    (h0 : cohomologyDimension p (V 0) 0 = 1) (h1 : cohomologyDimension p (V 1) 0 = 3)
    (n : ℕ) : cohomologyDimension p (V n) 0 = 2*n+1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih ih' =>
    obtain ⟨S,hs,⟨a⟩,⟨b⟩,⟨c⟩⟩ := seq n
    let H := baseCohomology p ⊤ 0
    obtain ⟨_,he⟩ := ZCoh.boundaries.1.2.2 p ⊤
    have : H.Additive := he.additive 0
    have := preservesBinaryBiproducts_of_preservesBinaryProducts H
    let t := H.mapIso b ≪≫ H.mapBiprod _ _ ≪≫ ModuleCat.biprodIsoProd _ _
    have : Module.Finite k (H.obj (V (n+1))) := hf _
    have h := section_count p S hs
      (ModuleCat.isZero_iff_subsingleton.mp ((ModuleCat.isZero_iff_subsingleton.mpr
        (hz n)).of_iso ((baseCohomology p ⊤ 1).mapIso a)))
      (Module.Finite.of_surjective t.symm.toLinearEquiv.toLinearMap t.symm.toLinearEquiv.surjective)
    change Module.finrank k (H.obj S.X₂) =
      Module.finrank k (H.obj S.X₁) + Module.finrank k (H.obj S.X₃) at h
    rw [t.toLinearEquiv.finrank_eq, (H.mapIso a).toLinearEquiv.finrank_eq,
      (H.mapIso c).toLinearEquiv.finrank_eq] at h
    change Module.finrank k (H.obj (V (n+1)) × H.obj (V (n+1))) =
      cohomologyDimension p (V n) 0 + cohomologyDimension p (V (n+2)) 0 at h
    rw [Module.finrank_prod,show Module.finrank k (H.obj (V (n+1))) = _ from ih',ih] at h
    omega

end

/-! ### Twisting the pencil by ideal powers -/
section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open SchemeFoundations.LineBundleSpecs (unit dual tensor tensorSection IsLineBundle tensorToSheaf)
open SchemeFoundations.LineBundles (tensorMap tensorMap_section tensor_hom_ext tensorUnitLeft
  tensorSymmetry dualEvaluation)
open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private tensorUnitLeft_section tensorPresheafDesc extendPresheaf extendPresheaf_fac sheafifyAdj from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private isIso_of_affineSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
open GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.ExceptionalPointConormal (idealPresheaf)
open Specs.SchemeFoundations.BlowupOfIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {X : Scheme.{u}}

def twistEquiv (M : X.Modules) (hM : IsLineBundle M) : X.Modules ≌ X.Modules := by
  let e := Classical.choose (dualEvaluation X M hM)
  have he := (Classical.choose_spec (dualEvaluation X M hM)).2
  let a := asIso e
  exact CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight (dual M))
    (tensorRightComp _ _ ≪≫ tensorRightCongr (tensorSymmetry M (dual M) ≪≫ a) ≪≫
      tensorRightUnit X).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr a ≪≫ tensorRightUnit X)

variable [IsLocallyNoetherian X] (I : X.IdealSheafData) (n : ℕ)

def multAt (U : X.Opens) :
    powerSections I U n →ₗ[Γ(X,U)] idealSections I U →ₗ[Γ(X,U)] powerSections I U (n+1) where
  toFun a :=
    { toFun := fun b => ⟨b.val * a.val, mulSec I n b.property a.property⟩
      map_add' := fun b c => Subtype.ext (add_mul b.val c.val a.val)
      map_smul' := fun r b => Subtype.ext (mul_assoc r b.val a.val) }
  map_add' a b := LinearMap.ext fun c => Subtype.ext (mul_add c.val a.val b.val)
  map_smul' r a := LinearMap.ext fun c => Subtype.ext (mul_left_comm c.val r a.val)

def multPresheaf := tensorPresheafDesc (P := (modI (I ^ n)).val) (Q := (modI I).val)
    (T := (modI (I ^ (n+1))).val) (fun U => multAt I n U.unop) (by
      intro U V i a b
      exact Subtype.ext (map_mul (X.presheaf.map i).hom (show Γ(X,U.unop) from b.val) (show Γ(X,U.unop) from a.val)))

def mult : tensor (modI (I ^ n)) (modI I) ⟶ modI (I ^ (n+1)) :=
  extendPresheaf (multPresheaf I n)

lemma mult_app (U : X.Opens) (a : powerSections I U n) (b : idealSections I U) :
    (mult I n).app U (tensorSection _ _ U a b) = multAt I n U a b := by
  have h := extendPresheaf_fac (multPresheaf I n)
  have hu : tensorToSheaf (modI (I ^ n)) (modI I) =
      (sheafifyAdj X).unit.app _ := by
    unfold tensorToSheaf
    rw [Adjunction.homEquiv_unit]
    exact Category.comp_id _
  unfold tensorSection
  rw [hu]
  exact congrArg (fun f => f.app (.op U) (a ⊗ₜ[Γ(X,U)] b)) h

open SchemeFoundations.DerivedSchemeSections (sections)

/-- Multiplication is injective because tensoring with the ideal line is an
equivalence. Surjectivity on affine opens follows from the product of ideals. -/
lemma mult_iso (hi : IsLineBundle (modI I)) : IsIso (mult I n) := by
  let j : modI (I ^ n) ⟶ unit X := ⟨(idealPresheaf _).ι⟩
  let l : modI (I ^ (n+1)) ⟶ unit X := ⟨(idealPresheaf _).ι⟩
  let t : modI I ⟶ unit X := ⟨(idealPresheaf _).ι⟩
  have hj : Mono j := (SheafOfModules.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (idealPresheaf (I ^ n)).ι))
  have ht : Mono t := (SheafOfModules.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (idealPresheaf I).ι))
  let T := twistEquiv (modI I) hi
  have he : mult I n ≫ l = T.functor.map j ≫ (tensorUnitLeft (modI I)).hom ≫ t := by
    apply tensor_hom_ext
    intro U a b
    change l.app U ((mult I n).app U (tensorSection _ _ U a b)) =
      t.app U ((tensorUnitLeft (modI I)).hom.app U
        ((tensorMap j (𝟙 _)).app U (tensorSection _ _ U a b)))
    rw [mult_app,tensorMap_section,tensorUnitLeft_section]
    exact mul_comm (show Γ(X,U) from b.val) (show Γ(X,U) from a.val)
  have : Mono (mult I n) := mono_of_mono_fac he
  apply isIso_of_affineSections
  intro U hu
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(ModuleCat.mono_iff_injective ((sections U).map (mult I n))).mp inferInstance, ?_⟩
  intro y
  let z : powerSections I U (n+1) := y
  have hz : z.val ∈ powerSections I U n * idealSections I U := by
    rw [powerSections_affine I ⟨U,hu⟩, SchemeFoundations.ClosedSubschemes.ideal_sections_on_affine _ ⟨U,hu⟩, ← pow_succ, ← powerSections_affine I ⟨U,hu⟩]
    exact z.property
  let g := ((sections U).map (mult I n)).hom
  have hl : powerSections I U n * idealSections I U ≤
      (LinearMap.range g).map (powerSections I U (n+1)).subtype := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ (fun _ _ ha hb => add_mem ha hb)
    intro a ha b hb
    let s : powerSections I U n := ⟨a,ha⟩
    let r : idealSections I U := ⟨b,hb⟩
    exact ⟨multAt I n U s r, ⟨tensorSection _ _ U s r,mult_app I n U s r⟩,mul_comm b a⟩
  obtain ⟨w,⟨v,hv⟩,hw⟩ := hl hz
  exact ⟨v,hv.trans (Subtype.ext hw : w = z)⟩

open SchemeFoundations.LineBundles (tensorIso tensorIsLineBundle unitIsLineBundle
  pullbackTensorHom isIso_pullbackTensorHom pullbackUnitIso)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)

omit [IsLocallyNoetherian X] in
lemma line_transport {M N : X.Modules} (e : M ≅ N) (h : IsLineBundle N) :
    IsLineBundle M := by
  intro x
  obtain ⟨U,hx,⟨t⟩⟩ := h x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ t⟩⟩

lemma power_line (h : IsLineBundle (idealModule I))
    (hz : Nonempty (idealModule (I ^ 0) ≅ unit X)) :
    IsLineBundle (idealModule (I ^ n)) := by
  obtain ⟨a⟩ := isoI I
  have hi := line_transport a.symm h
  induction n with
  | zero => exact line_transport hz.some (unitIsLineBundle X)
  | succ n ih =>
    have := mult_iso I n hi
    exact line_transport ((isoI _).some ≪≫ (asIso (mult I n)).symm)
      (tensorIsLineBundle X _ _ (line_transport (isoI _).some.symm ih) hi)

lemma power_step {Y : Scheme.{u}} (i : Y ⟶ X) (h : IsLineBundle (idealModule I))
    (hz : Nonempty (idealModule (I ^ 0) ≅ unit X)) :
    Nonempty ((modulePullback i).obj (idealModule (I ^ (n+1))) ≅
      tensor ((modulePullback i).obj (idealModule (I ^ n)))
        ((modulePullback i).obj (idealModule I))) := by
  obtain ⟨a⟩ := isoI I
  have := mult_iso I n (line_transport a.symm h)
  have := isIso_pullbackTensorHom i (power_line I n h hz) h
  let b := (isoI (I ^ (n+1))).some ≪≫ (asIso (mult I n)).symm ≪≫
    tensorIso (isoI (I ^ n)).some.symm a.symm
  exact ⟨(modulePullback i).mapIso b ≪≫ asIso (pullbackTensorHom i _ _)⟩

omit [IsLocallyNoetherian X] in
lemma twisted_pencil (M : X.Modules) (h : IsLineBundle M)
    (b : unit X ⊞ unit X ⟶ M) [Epi b] (e : kernel b ≅ dual M)
    (V : ℕ → X.Modules) (h0 : Nonempty (V 0 ≅ unit X))
    (step : ∀ n, Nonempty (V (n+1) ≅ tensor (V n) M)) (n : ℕ) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ Nonempty (S.X₁ ≅ V n) ∧
      Nonempty (S.X₂ ≅ V (n+1) ⊞ V (n+1)) ∧ Nonempty (S.X₃ ≅ V (n+2)) := by
  let T := (twistEquiv M h).functor
  have := preservesBinaryBiproducts_of_preservesBinaryProducts T
  have t (n : ℕ) : T.obj (V n) ≅ V (n+1) := (step n).some.symm
  induction n with
  | zero =>
    let S := ShortComplex.mk (kernel.ι b) b (kernel.condition b)
    have hs : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel b) }
    obtain ⟨a,_,ha⟩ := dualEvaluation X M h
    let w : M ≅ V 1 := (tensorUnitLeft M).symm ≪≫ T.mapIso h0.some.symm ≪≫ t 0
    let v := T.mapIso h0.some.symm ≪≫ t 0
    exact ⟨S.map T,hs.map_of_exact T,⟨T.mapIso e ≪≫ asIso a ≪≫ h0.some.symm⟩,
      ⟨T.mapBiprod _ _ ≪≫ biprod.mapIso v v⟩,⟨T.mapIso w ≪≫ t 1⟩⟩
  | succ n ih =>
    obtain ⟨S,hs,⟨a⟩,⟨c⟩,⟨d⟩⟩ := ih
    exact ⟨S.map T,hs.map_of_exact T,⟨T.mapIso a ≪≫ t n⟩,
      ⟨T.mapIso c ≪≫ T.mapBiprod _ _ ≪≫ biprod.mapIso (t _) (t _)⟩,⟨T.mapIso d ≪≫ t _⟩⟩

end

/-! ### Comparison with the maximal ideal filtration -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GeoVolumeTwo.ExceptionalDual GeoVolumeTwo.ExceptionalGeneration
open GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.ExceptionalPointConormal (IdealSheafCondition)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open SchemeFoundations.DerivedSchemeSections (sections)
open SchemeFoundations.LineBundleSpecs (unit dual)
open SchemeFoundations.LineBundles (pullbackUnitIso pullbackIsLineBundle)
open SchemeFoundations.FiniteTwistPresentations (lineBundle_coherent)
open private unitSectionMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (A : CommRingCat.{u}) [IsLocalRing A]

abbrev exceptionalIdeal := imageIdeal (center A) (B A).hom
abbrev twist (n : ℕ) := (modulePullback (inc A)).obj (idealModule (exceptionalIdeal A ^ n))

/-- Compute the length of the filtration quotient by identifying its residue-field
representation with the sections of the corresponding twist on the fibre. -/
lemma layer_length (hs : Sections (B A).hom)
    (c : ∀ n : ℕ, IdealSheafCondition (exceptionalIdeal A ^ n))
    (hg : RationalBlowup.Graded _ c (B A).hom) (n : ℕ)
    (e : RationalBlowup.layer _ c n ≅ (Scheme.Modules.pushforward (inc A)).obj (twist A n))
    (hfin : Module.Finite (ResidueField A) ((baseCohomology (E A).hom ⊤ 0).obj (twist A n))) :
    Module.length A ((maximalIdeal A ^ n : Ideal A) ⧸
      Submodule.comap (maximalIdeal A ^ n : Ideal A).subtype (maximalIdeal A ^ (n+1) : Ideal A)) =
      cohomologyDimension (E A).hom (twist A n) 0 := by
  let I := maximalIdeal A ^ n
  let J := exceptionalIdeal A
  let V := global (E A).hom (twist A n)
  let : Module A V := Module.compHom V (residue A)
  have : IsScalarTower A (ResidueField A) V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨a,_⟩ := ZCoh.degreeZero.2 (E A).hom ⊤
  let t := (a.app (twist A n)).toLinearEquiv
  have : Module.Finite (ResidueField A) V := Module.Finite.equiv t
  let f := (Scheme.ΓSpecIso A).inv ≫ (B A).hom.appTop
  let g := (Scheme.ΓSpecIso (CommRingCat.of (ResidueField A))).inv ≫ (E A).hom.appTop
  have := hs.1
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso f
  have eq : f ≫ (inc A).appTop = CommRingCat.ofHom (residue A) ≫ g := by
    have hc : inc A ≫ (B A).hom = (E A).hom ≫ point A := pullback.condition
    unfold point at hc
    unfold f g
    rw [Category.assoc,← Scheme.Hom.comp_appTop,hc,Scheme.Hom.comp_appTop,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
  let u : I → powerSections J ⊤ n := fun x =>
    ⟨f x.val, (hs.2 n).1.ge (Ideal.mem_map_of_mem _ x.property)⟩
  let b := cokernel.π (RationalBlowup.step J c n) ≫ e.hom
  let l : I →ₗ[A] V :=
    { toFun := fun x => b.app ⊤ (u x)
      map_add' := fun x y => by
        rw [show u (x+y) = u x + u y from Subtype.ext (map_add f.hom _ _)]
        exact (b.val.app (.op ⊤)).hom.map_add _ _
      map_smul' := fun r x => by
        rw [show u (r • x) = f r • u x from Subtype.ext (map_mul f.hom _ _),
          Scheme.Modules.Hom.app_smul]
        refine Eq.trans ?_ (scalar (E A).hom _ (residue A r) (b.app ⊤ (u x))).symm
        change (inc A).appTop (f r) • (show Γ(twist A n,⊤) from b.app ⊤ (u x)) = _
        rw [show (inc A).appTop (f r) = g (residue A r) from
          congrArg (fun k : A ⟶ Γ((E A).left,⊤) => k r) eq] }
  have hb : Function.Bijective (e.hom.app ⊤) :=
    ConcreteCategory.bijective_of_isIso ((sections ⊤).map e.hom)
  obtain ⟨_,hred,hker⟩ := hg.1 n
  have sur : Function.Surjective l := by
    have hu : Function.Surjective u := by
      intro y
      obtain ⟨x,hx,hxy⟩ := (Ideal.mem_map_iff_of_surjective _ hf.2).mp ((hs.2 n).1.le y.property)
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
    exact hb.2.comp (hred.comp hu)
  have ker : LinearMap.ker l = Submodule.comap I.subtype (maximalIdeal A ^ (n+1) : Ideal A) := by
    ext x
    change e.hom.app ⊤ (RationalBlowup.reduce J c n (u x)) = 0 ↔ x.val ∈ maximalIdeal A ^ (n+1)
    rw [map_eq_zero_iff _ hb.1,hker]
    exact ⟨fun ⟨z,hz,he⟩ => (show z = x.val from hf.1 he) ▸ hz,fun hx => ⟨_,hx,rfl⟩⟩
  rw [← ker,(LinearMap.quotKerEquivOfSurjective l sur).length_eq,
    Module.length_eq_of_surjective (R := ResidueField A) (S := A) residue_surjective,
    Module.length_eq_finrank,cohomologyDimension,t.finrank_eq]

/-- The singularity forces equality in the pencil bound. Twisting this same pencil
gives the second-order recurrence for the dimensions of sections. -/
lemma numerical [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (ResidueField A)] (hd : ringDimension A = 2) (hn : ¬ IsRegularLocalRing A)
    (hs : SurfacePresentation (Spec A)) (hr : NormalModificationVanishing (Spec A))
    (D : (E A).left.Modules) (hc : IsCoherent D) (ht : CurveDuality (E A).hom D)
    (e : D ≅ dual (L A)) : DegreeTwo A ∧ Hilbert A := by
  obtain ⟨_,_,_,_,hm,sec,_,c,hg⟩ := RationalBlowup.result A hd hs hr
  have := closedFibre A
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  have : IsLocallyNoetherian (E A).left := LocallyOfFiniteType.isLocallyNoetherian (inc A)
  have : IsProper (B A).hom := hm.1.2.2.1
  have : IsProper (E A).hom := inferInstanceAs (IsProper (pullback.snd (B A).hom (point A)))
  have : CompactSpace (E A).left := QuasiCompact.compactSpace_of_compactSpace (E A).hom
  have : IsNoetherian (E A).left := AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨h₀,hL,h₁,h₂⟩ := dimensions A (fibreIdeal A) (residueConstants A hd hs hr) sec c hg
  have hdim := (embeddingDimension A hd hn).trans_eq hL.symm
  obtain ⟨s,t,ha,hb,hcov⟩ := pair (E A).hom (line A) (fibreSystem A) (fibreDimension A hd hs hm.1)
  have hp := pencilOfSections s t hcov
  have := pencilEpi _ _ hp
  obtain ⟨ke⟩ := pencilKernel _ _ (line A) hp
  let b := biprod.desc (unitSectionMap _ s) (unitSectionMap _ t)
  have hco := lineBundle_coherent _ (line A)
  have h3 := le_antisymm (pencil_bound _ _ D hc ht h₀ hco b (ke ≪≫ e.symm)) hdim
  constructor
  · obtain ⟨hl,el⟩ := euler_two_opens (E A).hom ha hb hcov _ hco
    obtain ⟨ho,eo⟩ := euler_two_opens (E A).hom ha hb hcov _
      (SchemeFoundations.CoherentModules.coherent_structure_sheaf _)
    refine ⟨hl,ho,?_⟩
    have hv (F : (E A).left.Modules) (h : Subsingleton ((cohomology (X := (E A).left) ⊤ 1).obj F)) :
        cohomologyDimension (E A).hom F 1 = 0 := by
      have : Subsingleton ((baseCohomology (E A).hom ⊤ 1).obj F) := h
      exact Module.finrank_zero_of_subsingleton
    erw [el,eo,h₀,h3,hv _ h₁,hv _ h₂]
    decide
  · let J := exceptionalIdeal A
    have hz := zeroth J
    let a : twist A 0 ≅ unit (E A).left :=
      (modulePullback (inc A)).mapIso hz.some ≪≫ pullbackUnitIso _
    let w : twist A 1 ≅ L A := (modulePullback (inc A)).mapIso
      (eqToIso (congrArg idealModule (show J ^ 1 = J from pow_one J)))
    have htco (n : ℕ) : IsCoherent (twist A n) :=
      lineBundle_coherent _ (pullbackIsLineBundle _ _ (power_line J n (exceptionalLine A) hz))
    have hf (n : ℕ) := (ProperCoh.affineFiniteness (E A).hom _ (htco n) 0).1
    have iso (n : ℕ) := (restrictionIso (inc A) J (fibreIdeal A) c n).some
    have van (n : ℕ) : Subsingleton ((baseCohomology (E A).hom ⊤ 1).obj (twist A n)) :=
      vanishing (inc A) (htco n) (iso n) (hg.1 n).1
    have seq := twisted_pencil _ (line A) b ke (twist A) ⟨a⟩
      (fun n => power_step J n _ (exceptionalLine A) hz)
    have recu := recurrence (E A).hom (twist A) hf van seq
      (((baseCohomology (E A).hom ⊤ 0).mapIso a).toLinearEquiv.finrank_eq.trans h₀)
      (((baseCohomology (E A).hom ⊤ 0).mapIso w).toLinearEquiv.finrank_eq.trans h3)
    intro n
    rw [layer_length A sec c hg n (iso n) (hf n),recu]
    simp

end

theorem result : Specs.GeoVolumeTwo.DoubleEquation.result.{u} := by
  intro A _ _ h
  obtain ⟨hsucc,D,hc,ht,⟨e⟩⟩ := geometric_input h
  obtain ⟨ha,hi,hk,hd,hn,hs,hv,_⟩ := h
  obtain ⟨hdeg,hh⟩ := numerical A hd hn hs hv D hc ht e
  exact ⟨hsucc,hdeg,hh,equation_of_hilbert hs hh⟩

end GeoVolumeTwo.DoubleEquation
