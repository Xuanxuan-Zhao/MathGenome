import Mathlib.RingTheory.Unramified.LocalRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularAndCohenMacaulayNormality
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BIR02
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Order
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothDimensionStrata
open GeoVolumeTwo.Birational Specs.GeoVolumeTwo.BIR02
universe u
noncomputable section
open Classical
namespace GeoVolumeTwo.BIR02
variable {X Y : Scheme.{u}}

section Strict
variable {f : Y ⟶ X} {U : X.Opens} {D : QDiv X} {T : QDiv Y}

theorem strictClosure_point [IsIso (f ∣_ U)] (x : Y) (hx : f x ∈ U) :
    closure {x} = strictClosure f U (closure {f x}) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.singleton_subset_iff.mpr
      (subset_closure (show f x ∈ (U : Set X) ∩ closure {f x} from
        ⟨hx, subset_closure rfl⟩))) isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro z hz
  obtain ⟨hzU, hz'⟩ := hz
  let a : (f ⁻¹ᵁ U).toScheme := ⟨x,hx⟩
  let b : (f ⁻¹ᵁ U).toScheme := ⟨z,hzU⟩
  have h : (f ∣_ U) a ⤳ (f ∣_ U) b := by
    apply Topology.IsInducing.subtypeVal.specializes_iff.mp
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
    exact specializes_iff_mem_closure.mpr hz'
  have hab := h.map (inv (f ∣_ U)).continuous
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id] at hab
  change a ⤳ b at hab
  exact (hab.map (f ⁻¹ᵁ U).ι.continuous).mem_closure

theorem strict_of_ne (h : IsStrictTransform f U D T) (x : Y) (hx : T.val x ≠ 0) :
    f x ∈ U ∧ D.val (f x) = T.val x := by
  obtain ⟨y,hy,hD,he⟩ := (h.2.2.2 x _ hx).mp rfl
  have := h.2.2.1
  let a : U.toScheme := ⟨y,hy⟩
  let z := inv (f ∣_ U) a
  have hz : f z.val = y := by
    rw [← morphismRestrict_base_coe f U z]
    unfold z
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [← hz] at he
  have e : x = z.val := by
    apply (Inseparable.eq _)
    rw [inseparable_iff_closure_eq]
    exact he.trans (strictClosure_point z.val z.property).symm
  rw [show f x = y from (congrArg f e).trans hz]
  exact ⟨hy,hD⟩

theorem strict_outside (h : IsStrictTransform f U D T) (x : Y) (hx : f x ∈ U) :
    T.val x = D.val (f x) := by
  have := h.2.2.1
  by_cases hd : D.val (f x) = 0
  · by_contra hn
    rw [hd] at hn
    exact hn ((strict_of_ne h x hn).2.symm.trans hd)
  exact (h.2.2.2 x _ hd).mpr ⟨f x,hx,rfl,strictClosure_point x hx⟩

theorem strict_over_center (h : IsStrictTransform f U D T) (x : Y) (hx : f x ∉ U) :
    T.val x = 0 := by
  by_contra hn
  exact hx (strict_of_ne h x hn).1

end Strict

section Boundary
variable (I : X.IdealSheafData) [IrreducibleSpace (Z I)]

theorem center_generic :
    IsGenericPoint (i I (genericPoint (Z I))) (I.support : Set X) := by
  have h := (genericPoint_spec (Z I)).image (i I).continuous
  rw [Set.image_univ, show Set.range (i I) = (I.support : Set X) from I.range_subschemeι,
    I.support.isClosed.closure_eq] at h
  exact h

theorem contains_center (y : X) :
    (I.support : Set X) ⊆ closure {y} ↔ i I (genericPoint (Z I)) ∈ closure {y} := by
  rw [← (center_generic I).def, isClosed_closure.closure_subset_iff, Set.singleton_subset_iff]

variable {D : QDiv X} {U : X.affineOpens} {n : ℕ} {t : Fin n → Γ(X,U.1)}

theorem weight_on_chart (hU : i I (genericPoint (Z I)) ∈ U.1)
    (j : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n)
    (hj : ∀ y, ∀ x ∈ U.1, x ∈ closure ({y.val} : Set X) ↔ x ∈ X.zeroLocus {t (j y)}) :
    letI := Fintype.ofInjective j j.injective
    boundaryWeight I D = ∑ y, if i I (genericPoint (Z I)) ∈ X.zeroLocus {t (j y)}
      then D.val y.val else 0 := by
  let := Fintype.ofInjective j j.injective
  let S := {y : X | y ∈ U.1 ∧ D.val y ≠ 0}
  have hs : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective j j.injective)
  unfold boundaryWeight
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset),
    Finset.sum_subtype _ (p := fun y => y ∈ U.1 ∧ D.val y ≠ 0) (fun y => hs.mem_toFinset)]
  · apply Finset.sum_congr rfl
    intro y _
    simp only [contains_center, hj y _ hU]
  · intro y hy
    apply hs.mem_toFinset.mpr
    change (if (I.support : Set X) ⊆ closure {y} then D.val y else 0) ≠ 0 at hy
    split at hy
    · rename_i h
      exact ⟨(specializes_iff_mem_closure.mpr ((contains_center I y).mp h)).mem_open
        U.1.isOpen hU, hy⟩
    · exact (hy rfl).elim

end Boundary

section Coordinates
open MvPolynomial
variable {k : Type u} [Field k] {n c : ℕ}

theorem coordinatePrime (j : Fin c ↪ Fin n) :
    let J : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range fun a => MvPolynomial.X (j a))
    J.IsPrime ∧ ∀ l, MvPolynomial.X l ∈ J ↔ l ∈ Set.range j := by
  classical
  intro J
  let g : MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
    (aeval fun l => if l ∈ Set.range j then 0 else (MvPolynomial.X l :
      MvPolynomial (Fin n) k)).toRingHom
  have hg (l : Fin n) : g (MvPolynomial.X l) =
      if l ∈ Set.range j then 0 else MvPolynomial.X l := by simp [g]
  have hJ : J = RingHom.ker g := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨a,rfl⟩
      simp [RingHom.mem_ker, hg]
    · let q := Ideal.Quotient.mk J
      have hq : q.comp g = q := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [g]
        · intro l
          rw [RingHom.comp_apply, hg]
          split
          · rename_i h
            obtain ⟨a,rfl⟩ := h
            rw [map_zero]
            exact (Ideal.Quotient.eq_zero_iff_mem.mpr
              (show MvPolynomial.X (j a) ∈ J from Ideal.subset_span (Set.mem_range_self a))).symm
          · rfl
      intro r hr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q r = 0
      rw [← hq, RingHom.comp_apply, RingHom.mem_ker.mp hr, map_zero]
  rw [hJ]
  refine ⟨RingHom.ker_isPrime g, fun l => ?_⟩
  simp [RingHom.mem_ker,hg,MvPolynomial.X_ne_zero]

end Coordinates

section Lift
variable {k : Type u} [Field k] {n c : ℕ}

theorem liftCoordinatePrime {R : Type u} [CommRing R] [Algebra k R]
    (t : Fin n → R) (het : (MvPolynomial.aeval (R := k) t).toRingHom.Etale)
    (j : Fin c ↪ Fin n) (Q : PrimeSpectrum R) (hQ : ∀ a, t (j a) ∈ Q.asIdeal) :
    ∃ P : PrimeSpectrum R, ∀ l, t l ∈ P.asIdeal ↔ l ∈ Set.range j := by
  let A := MvPolynomial (Fin n) k
  let f : A →+* R := (MvPolynomial.aeval (R := k) t).toRingHom
  let : Algebra A R := f.toAlgebra
  have : Algebra.Etale A R := het
  have hf (l) : algebraMap A R (MvPolynomial.X l) = t l := by
    change f _ = _
    exact MvPolynomial.aeval_X _ _
  let J : Ideal A := Ideal.span (Set.range fun a => MvPolynomial.X (j a))
  have hp : J.IsPrime := (coordinatePrime (k := k) j).1
  have hle : J ≤ Q.asIdeal.under A := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change algebraMap A R (MvPolynomial.X (j a)) ∈ Q.asIdeal
    rw [hf]
    exact hQ a
  obtain ⟨P,_,hP,hPJ⟩ := Q.asIdeal.exists_ideal_le_liesOver_of_le (p := J)
    (q := Q.asIdeal.under A) hle
  refine ⟨⟨P,hP⟩, fun l => ?_⟩
  rw [← hf]
  change MvPolynomial.X l ∈ P.under A ↔ _
  rw [← hPJ.over]
  exact (coordinatePrime (k := k) j).2 l

theorem coordinate_at_generic (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) [IrreducibleSpace (Z I)]
    (U : X.affineOpens) (hU : i I (genericPoint (Z I)) ∈ U.1)
    (t : Fin n → Γ(X,U.1)) (j : Fin c ↪ Fin n)
    (het : EtaleFrame s U t)
    (hgen : I.ideal U = Ideal.span (Set.range fun a => t (j a))) (l : Fin n) :
    i I (genericPoint (Z I)) ∈ X.zeroLocus {t l} ↔ l ∈ Set.range j := by
  let : Algebra k Γ(X,U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
  have hZ := Scheme.IdealSheafData.mem_support_iff.mp (center_generic I).mem U
  rw [hgen] at hZ
  constructor
  · intro hl
    obtain ⟨Q,hQ,_⟩ := (U.2.fromSpec_image_zeroLocus _).symm.subset
      (show i I (genericPoint (Z I)) ∈ _ from ⟨hZ,hU⟩)
    obtain ⟨P,hP⟩ := liftCoordinatePrime (k := k) t het j Q fun a =>
      (PrimeSpectrum.mem_zeroLocus Q _).mp hQ (Ideal.subset_span (Set.mem_range_self a))
    have hmem : U.2.fromSpec P ∈ I.support := by
      apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U)
        (U.2.range_fromSpec.le (Set.mem_range_self P))).mpr
      rw [hgen]
      change P ∈ U.2.fromSpec ⁻¹' X.zeroLocus _
      rw [U.2.fromSpec_preimage_zeroLocus]
      apply (PrimeSpectrum.mem_zeroLocus P _).mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact (hP _).mpr (Set.mem_range_self a)
    have hm : U.2.fromSpec P ∈ X.zeroLocus {t l} :=
      ((center_generic I).specializes hmem).mem_closed (X.zeroLocus_isClosed _) hl
    change P ∈ U.2.fromSpec ⁻¹' X.zeroLocus {t l} at hm
    rw [U.2.fromSpec_preimage_zeroLocus] at hm
    have hm := (PrimeSpectrum.mem_zeroLocus P _).mp hm
    exact (hP l).mp (hm rfl)
  · rintro ⟨a,rfl⟩
    rw [Scheme.mem_zeroLocus_iff] at hZ ⊢
    rintro _ rfl
    exact hZ _ (Ideal.subset_span (Set.mem_range_self a))

end Lift

open private etaleChart_topWedge from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

section Chart
variable {k : Type u} [Field k] {n c : ℕ}

theorem chartWedge {A : Type u} [CommRing A] [Algebra k A] (v : Fin n → A)
    (j : Fin c ↪ Fin n) (a : Fin c) :
    exteriorPower.ιMulti A n (fun l => KaehlerDifferential.D k A
      (if l ∈ Set.range j ∧ l ≠ j a then v (j a) * v l else v l)) =
      v (j a) ^ (c - 1) •
        exteriorPower.ιMulti A n (fun l => KaehlerDifferential.D k A (v l)) := by
  classical
  let f := MvPolynomial.aeval (R := k) v
  let : Algebra (MvPolynomial (Fin n) k) A := f.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let S := Finset.univ.map j
  have hs (l) : l ∈ S ↔ l ∈ Set.range j := by simp [S, Set.mem_range]
  have h := etaleChart_topWedge (k := k) A S (j a) ((hs _).mpr (Set.mem_range_self a))
  have hf (l) : algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X l) = v l :=
    MvPolynomial.aeval_X v l
  have hc : S.card = c := by simp [S]
  simpa only [chartSubstitution, MvPolynomial.aeval_X, apply_ite (algebraMap _ A),
    map_mul, hf, hc, Finset.mem_erase, hs, and_comm] using h

variable [IsIntegral Y] [IsLocallyNoetherian Y]

theorem ord_power (x : Y) (v : Y.functionField) (hv : v ≠ 0) (m : ℕ) :
    Scheme.ord (v ^ m) x = (m : ℤ) * Scheme.ord v x := by
  induction m with
  | zero =>
    have h := Scheme.ord_mul (x := x) (one_ne_zero (α := Y.functionField)) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (add_left_cancel (show Scheme.ord (1 : Y.functionField) x +
      Scheme.ord (1 : Y.functionField) x = Scheme.ord (1 : Y.functionField) x + 0 by
      rw [add_zero, ← h]))
  | succ m ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero m hv) hv, ih, Nat.cast_succ, add_mul, one_mul]

theorem chartOrder (x : Y) (v : Fin n → Y.functionField)
    (j : Fin c ↪ Fin n) (a : Fin c) (hv : ∀ l, v l ≠ 0)
    (ho : ∀ l, Scheme.ord (v l) x = if l = j a then 1 else 0) (l : Fin n) :
    Scheme.ord (if l ∈ Set.range j ∧ l ≠ j a then v (j a) * v l else v l) x =
      if l ∈ Set.range j then 1 else 0 := by
  by_cases he : l = j a
  · subst l
    simp [ho]
  by_cases h : l ∈ Set.range j
  · simp [h, he, Scheme.ord_mul (hv (j a)) (hv l), ho]
  · simp [h, he, ho]

end Chart

/-- In adapted coordinates the sum of the boundary orders is the intrinsic
weight of the centre. The ambient function field can belong to the relevant
integral component of the blowup. -/
theorem boundaryOrders {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) [IrreducibleSpace (Z I)] (D : QDiv X)
    {n c : ℕ} (U : X.affineOpens) (hU : i I (genericPoint (Z I)) ∈ U.1)
    (t : Fin n → Γ(X,U.1)) (j : Fin c ↪ Fin n)
    (het : EtaleFrame s U t)
    (hgen : I.ideal U = Ideal.span (Set.range fun a => t (j a)))
    (b : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n)
    (hb : ∀ y, ∀ x ∈ U.1, x ∈ closure ({y.val} : Set X) ↔ x ∈ X.zeroLocus {t (b y)})
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (x : Y) (v : Fin n → Y.functionField) (a : Fin c) (hv : ∀ l, v l ≠ 0)
    (ho : ∀ l, Scheme.ord (v l) x = if l = j a then 1 else 0) :
    letI := Fintype.ofInjective b b.injective
    let w := fun l => if l ∈ Set.range j ∧ l ≠ j a then v (j a) * v l else v l
    ∑ y, D.val y.val * (Scheme.ord (w (b y)) x : ℚ) = boundaryWeight I D := by
  let := Fintype.ofInjective b b.injective
  rw [weight_on_chart I hU b hb]
  apply Finset.sum_congr rfl
  intro y _
  rw [coordinate_at_generic s I U hU t j het hgen]
  simp only [chartOrder x v j a hv ho]
  split <;> simp

/-- The coefficient of a rational top form after the coordinate substitution,
computed in the new frame. -/
theorem canonicalOrder {k : Type u} [Field k] [IsIntegral Y] [IsLocallyNoetherian Y]
    [Algebra k Y.functionField] {n c : ℕ} (x : Y) (v : Fin n → Y.functionField)
    (j : Fin c ↪ Fin n) (a : Fin c) (hc : 2 ≤ c)
    (ho : Scheme.ord (v (j a)) x = 1)
    (r q : Y.functionField) (hr : r ≠ 0)
    (hframe : exteriorPower.ιMulti Y.functionField n
      (fun l => KaehlerDifferential.D k Y.functionField (v l)) ≠ 0)
    (hform : r • exteriorPower.ιMulti Y.functionField n
      (fun l => KaehlerDifferential.D k Y.functionField
        (if l ∈ Set.range j ∧ l ≠ j a then v (j a) * v l else v l)) =
      q • exteriorPower.ιMulti Y.functionField n
        (fun l => KaehlerDifferential.D k Y.functionField (v l))) :
    (Scheme.ord q x : ℚ) = Scheme.ord r x + ((c : ℚ) - 1) := by
  have hv : v (j a) ≠ 0 := by
    intro he
    simp [he] at ho
  rw [chartWedge (k := k) v j a, smul_smul] at hform
  have he := smul_left_injective Y.functionField hframe hform
  rw [← he, Scheme.ord_mul hr (pow_ne_zero _ hv), ord_power x _ hv, ho, mul_one]
  simp [Nat.cast_sub (show 1 ≤ c by omega)]

open private ord_eq_one_of_maximal_generator from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts

section Orders
variable [IsIntegral X] [IsLocallyNoetherian X]

theorem order_zero_outside_prime (U : X.affineOpens) [Nonempty U.1] (x : U.1)
    (hx : coheight x.val = 1) (r : Γ(X,U.1)) (hr : r ∉ (U.2.primeIdealOf x).asIdeal) :
    Scheme.ord (X.germToFunctionField U.1 r) x.val = 0 := by
  let R := X.presheaf.stalk x.val
  let p := (U.2.primeIdealOf x).asIdeal
  let := (X.presheaf.germ U.1 x.val x.property).hom.toAlgebra
  have : IsLocalization.AtPrime R p := U.2.isLocalization_stalk x
  have hu : IsUnit (X.presheaf.germ U.1 x.val x.property r) :=
    IsLocalization.map_units R (⟨r, hr⟩ : p.primeCompl)
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  have hn : r ≠ 0 := fun h => hr (h.symm ▸ Ideal.zero_mem _)
  rw [Scheme.ord_eq_iff hx ((map_ne_zero_iff _ (X.germToFunctionField_injective U.1)).mpr hn),
    ← X.algebraMap_germ_eq_germToFunctionField x.property]
  exact Ring.ordFrac_of_isUnit hu

/-- Orders in a chart on which the exceptional prime has the single
coordinate equation vᵢ. Flatness rules out any other coordinate in that prime. -/
theorem frameOrders {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (U : X.affineOpens) [Nonempty U.1] (x : U.1) (hx : coheight x.val = 1)
    {n : ℕ} (v : Fin n → Γ(X,U.1)) (het : EtaleFrame s U v)
    (d : Fin n) (hp : (U.2.primeIdealOf x).asIdeal = Ideal.span {v d}) :
    (∀ l, X.germToFunctionField U.1 (v l) ≠ 0) ∧
    ∀ l, Scheme.ord (X.germToFunctionField U.1 (v l)) x.val = if l = d then 1 else 0 := by
  let : Algebra k Γ(X,U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
  let A := MvPolynomial (Fin n) k
  let f : A →+* Γ(X,U.1) := (MvPolynomial.aeval (R := k) v).toRingHom
  let : Algebra A Γ(X,U.1) := f.toAlgebra
  have : Algebra.Etale A Γ(X,U.1) := het
  have hn (l) : v l ≠ 0 := by
    intro he
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X,U.1))
      (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero (R := k) l))
    apply one_ne_zero (α := Γ(X,U.1))
    apply hreg
    change f (MvPolynomial.X l) * 1 = f (MvPolynomial.X l) * 0
    rw [show f (MvPolynomial.X l) = v l from MvPolynomial.aeval_X v l, he, zero_mul, zero_mul]
  refine ⟨fun l => (map_ne_zero_iff _ (X.germToFunctionField_injective U.1)).mpr (hn l), ?_⟩
  intro l
  split
  · rename_i h
    subst l
    exact ord_eq_one_of_maximal_generator x (v d) (hn d) U.2 hp
  · rename_i h
    apply order_zero_outside_prime U x hx
    let j : Fin 1 ↪ Fin n := ⟨fun _ => d, fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨P,hP⟩ := liftCoordinatePrime (k := k) v het j (U.2.primeIdealOf x)
      (fun _ => hp.symm ▸ Ideal.mem_span_singleton_self (v d))
    have hd : v d ∈ P.asIdeal := (hP d).mpr ⟨0,rfl⟩
    rw [hp]
    intro hl
    obtain ⟨a, ha⟩ := (hP l).mp ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)) hl)
    exact h ha.symm

end Orders

section Multiple
variable [IsIntegral Y] [IsLocallyNoetherian Y]

def orderHom (x : Y) : Y.functionFieldˣ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (Scheme.ord f.val x)
  map_one' := by
    change Multiplicative.ofAdd (Scheme.ord (1 : Y.functionField) x) = 1
    have h := ord_power x (1 : Y.functionField) one_ne_zero 0
    simp only [pow_zero,Nat.cast_zero,zero_mul] at h
    rw [h]
    rfl
  map_mul' f g := congrArg Multiplicative.ofAdd (Scheme.ord_mul f.ne_zero g.ne_zero)

/-- Clearing denominators in one local equation commutes with summing
orders, including when some of the boundary coefficients are negative. -/
theorem multipleOrder {ι : Type u} [Fintype ι] (x : Y)
    (r u : Y.functionFieldˣ) (hu : Scheme.ord u.val x = 0)
    (w : ι → Y.functionFieldˣ) (m : ℕ) (hm : 0 < m)
    (b : ι → ℚ) (e : ι → ℤ) (he : ∀ l, (e l : ℚ) = m * b l) :
    (Scheme.ord ((u * r ^ m * ∏ l, w l ^ e l : Y.functionFieldˣ).val) x : ℚ) / m =
      (Scheme.ord r.val x : ℚ) + ∑ l, b l * Scheme.ord (w l).val x := by
  have h : Scheme.ord ((u * r ^ m * ∏ l, w l ^ e l : Y.functionFieldˣ).val) x =
      Scheme.ord u.val x + m * Scheme.ord r.val x + ∑ l, e l * Scheme.ord (w l).val x := by
    change (orderHom x (u * r ^ m * ∏ l, w l ^ e l)).toAdd = _
    simp only [map_mul, map_pow, map_prod, map_zpow, toAdd_mul, toAdd_pow, toAdd_prod, toAdd_zpow,
      nsmul_eq_mul, zsmul_eq_mul]
    rfl
  rw [h, hu, zero_add, div_eq_iff (by exact_mod_cast hm.ne')]
  push_cast
  rw [mul_comm _ (m : ℚ), mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [he, mul_assoc]

end Multiple

/-- Coefficient comparison on a pair of adapted charts. The inputs are the
local equations for the cleared Cartier multiple and the common rational form.
Here Y is the integral component upstairs. -/
theorem exceptionalChart {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) [IrreducibleSpace (Z I)] (D : QDiv X)
    {n c : ℕ} (hc : 2 ≤ c) (U : X.affineOpens) (hU : i I (genericPoint (Z I)) ∈ U.1)
    (t : Fin n → Γ(X,U.1)) (j : Fin c ↪ Fin n)
    (het : EtaleFrame s U t)
    (hgen : I.ideal U = Ideal.span (Set.range fun a => t (j a)))
    (b : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n)
    (hb : ∀ y, ∀ z ∈ U.1, z ∈ closure ({y.val} : Set X) ↔ z ∈ X.zeroLocus {t (b y)})
    [IsIntegral Y] [IsLocallyNoetherian Y] [Algebra k Y.functionField]
    (p : Y ⟶ Spec (.of k)) (V : Y.affineOpens) [Nonempty V.1] (x : V.1)
    (hx : coheight x.val = 1) (v : Fin n → Γ(Y,V.1)) (hv : EtaleFrame p V v)
    (a : Fin c) (hp : (V.2.primeIdealOf x).asIdeal = Ideal.span {v (j a)})
    (r u : Y.functionFieldˣ) (hu : Scheme.ord u.val x.val = 0) (q : Y.functionField)
    (m : ℕ) (hm : 0 < m) :
    letI := Fintype.ofInjective b b.injective
    let z := fun l => Y.germToFunctionField V.1 (v l)
    let w := fun l => if l ∈ Set.range j ∧ l ≠ j a then z (j a) * z l else z l
    let wedge := fun (f : Fin n → Y.functionField) =>
      exteriorPower.ιMulti Y.functionField n (fun l => KaehlerDifferential.D k Y.functionField (f l))
    ∀ (e : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} → ℤ)
      (g : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} → Y.functionFieldˣ),
      (∀ y, (e y : ℚ) = m * D.val y.val) → (∀ y, (g y).val = w (b y)) →
      wedge z ≠ 0 → r.val • wedge w = q • wedge z →
      (Scheme.ord q x.val : ℚ) =
        (Scheme.ord ((u * r ^ m * ∏ y, g y ^ e y : Y.functionFieldˣ).val) x.val : ℚ) / m +
          ((c : ℚ) - 1 - boundaryWeight I D) := by
  let := Fintype.ofInjective b b.injective
  intro z w wedge e g he hg hn hf
  obtain ⟨hne,ho⟩ := frameOrders p V x hx v hv (j a) hp
  have ho' : Scheme.ord (z (j a)) x.val = 1 := (ho (j a)).trans (ite_eq_left rfl)
  have hq := canonicalOrder (k := k) x.val z j a hc ho' r.val q r.ne_zero hn hf
  have hw := boundaryOrders s I D U hU t j het hgen b hb x.val z a hne ho
  rw [hq, multipleOrder x.val r u hu g m hm (fun y => D.val y.val) e he]
  simp only [hg]
  change ∑ y, D.val y.val * (Scheme.ord (w (b y)) x.val : ℚ) = boundaryWeight I D at hw
  rw [hw]
  ring


open private exists_adaptedAffineChart chartEquation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical

set_option backward.isDefEq.respectTransparency false in
theorem adaptedChart {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) {n c : ℕ} (U : X.affineOpens) (t : Fin n → Γ(X,U.1))
    (j : Fin c ↪ Fin n) (het : EtaleFrame s U t)
    (hgen : I.ideal U = Ideal.span (Set.range fun a => t (j a)))
    (W : (B I).Opens) (x : B I) (hx : x ∈ W) (hu : π I x ∈ U.1) :
    ∃ (V : (B I).affineOpens) (_ : x ∈ V.1) (_ : V.1 ≤ W)
      (h : V.1 ≤ π I ⁻¹ᵁ U.1) (a : Fin c) (v : Fin n → Γ(B I,V.1)),
      EtaleFrame (π I ≫ s) V v ∧ (exceptionalIdeal I).ideal V = Ideal.span {v (j a)} ∧
      ∀ l, (π I).appLE U.1 V.1 h (t l) =
        if l ∈ Set.range j ∧ l ≠ j a then v (j a) * v l else v l := by
  let S := Finset.univ.map j
  have hs : (S : Set (Fin n)) = Set.range j := by ext; simp [S, Set.mem_range]
  have hI : I.ideal U = Ideal.span (t '' (S : Set (Fin n))) := by
    rw [hs, ← Set.range_comp]
    exact hgen
  obtain ⟨V,hxV,hW,h,d,r,he,hr⟩ := exists_adaptedAffineChart s I U t S hI W x hx hu het
  obtain ⟨a,ha⟩ := hs.subset d.property
  let v (l : Fin n) := r (MvPolynomial.X l)
  refine ⟨V,hxV,hW,h,a,v,?_,?_,?_⟩
  · let A := (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top
    let C := (Scheme.ΓSpecIso (.of k)).inv ≫ (π I ≫ s).appLE ⊤ V.1 le_top
    let : Algebra k Γ(X,U.1) := A.hom.toAlgebra
    let : Algebra k Γ(B I,V.1) := C.hom.toAlgebra
    have hAC : A ≫ (π I).appLE U.1 V.1 h = C := by
      unfold A C
      rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
    have er : (MvPolynomial.aeval (R := k) v).toRingHom = r := by
      apply MvPolynomial.ringHom_ext
      · intro z
        have hz := hr (MvPolynomial.C z)
        simp only [MvPolynomial.aeval_C, chartSubstitution] at hz
        change MvPolynomial.aeval (R := k) v (MvPolynomial.C z) = _
        rw [MvPolynomial.aeval_C]
        exact (congrArg (fun g : CommRingCat.of k ⟶ Γ(B I,V.1) => g z) hAC).symm.trans hz
      · intro l
        exact MvPolynomial.aeval_X v l
    change (MvPolynomial.aeval (R := k) v).toRingHom.Etale
    rwa [er]
  · rw [ha]
    exact (chartEquation s I U V h t S d r he hI hr).2
  · intro l
    have hsl : l ∈ S ↔ l ∈ Set.range j := Set.ext_iff.mp hs l
    simpa only [MvPolynomial.aeval_X, chartSubstitution, apply_ite r, map_mul,
      Finset.mem_erase, hsl, and_comm, ha, v] using hr (MvPolynomial.X l)

section Exterior
variable {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

theorem alt_det (b : Module.Basis (Fin n) R M) (f : M [⋀^Fin n]→ₗ[R] N)
    (w : Fin n → M) : f w = b.det w • f b := by
  have h : f = b.det.smulRight (f b) := by
    refine b.ext_alternating fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (b ∘ σ) = (b.det.smulRight (f b)) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [Module.Basis.det_self]
  exact congrArg (fun g : M [⋀^Fin n]→ₗ[R] N => g w) h

theorem wedge_ne [Nontrivial R] (b : Module.Basis (Fin n) R M) :
    exteriorPower.ιMulti R n b ≠ 0 := by
  intro h
  have e := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, map_zero] at e
  exact one_ne_zero e

variable [Module S N] [IsScalarTower R S N]

def wedgeOver (S : Type u) [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) (n : ℕ) :=
  let w := exteriorPower.ιMulti (M := N) S n
  let g : N [⋀^Fin n]→ₗ[R] (⋀[S]^n N) :=
    { w.toMultilinearMap.restrictScalars R with
      map_eq_zero_of_eq' := fun v _ _ h h' => w.map_eq_zero_of_eq v h h' }
  g.compLinearMap f

theorem wedge_baseChange (f : M →ₗ[R] N) (a : R) (w v : Fin n → M)
    (h : exteriorPower.ιMulti R n w = a • exteriorPower.ιMulti R n v) :
    exteriorPower.ιMulti S n (f ∘ w) = algebraMap R S a • exteriorPower.ιMulti S n (f ∘ v) := by
  have e := congrArg (exteriorPower.alternatingMapLinearEquiv (wedgeOver S f n)) h
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at e
  rw [IsScalarTower.algebraMap_smul]
  exact e
end Exterior

open private etaleCoordinateBasis etaleCoordinateBasis_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCanonical
section Frames
variable {k : Type u} [Field k] {n : ℕ}

def baseOn (s : X ⟶ Spec (.of k)) (U : X.Opens) : CommRingCat.of k ⟶ Γ(X,U) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U le_top

def baseAt (s : X ⟶ Spec (.of k)) (x : X) : CommRingCat.of k ⟶ X.presheaf.stalk x :=
  baseOn s ⊤ ≫ X.presheaf.germ ⊤ x trivial

theorem baseAt_eq (s : X ⟶ Spec (.of k)) (x : X) {U : X.Opens} (hx : x ∈ U) :
    baseAt s x = baseOn s U ≫ X.presheaf.germ U x hx := by
  unfold baseAt baseOn
  rw [← s.appLE_map (U := ⊤) (V := ⊤) le_top (homOfLE (show U ≤ ⊤ from le_top)).op,
    Category.assoc, Category.assoc, Category.assoc, X.presheaf.germ_res]

theorem frameBasis (s : X ⟶ Spec (.of k)) (x : X)
    (U : X.affineOpens) (hx : x ∈ U.1) (v : Fin n → Γ(X,U.1)) (hv : EtaleFrame s U v) :
    letI := (baseAt s x).hom.toAlgebra
    ∃ b : Module.Basis (Fin n) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k],
      ∀ l, b l = KaehlerDifferential.D k _ (X.presheaf.germ U.1 x hx (v l)) := by
  let := (baseAt s x).hom.toAlgebra
  let := (baseOn s U.1).hom.toAlgebra
  let A := Γ(X,U.1)
  let R := X.presheaf.stalk x
  let P := MvPolynomial (Fin n) k
  let f : P →+* A := (MvPolynomial.aeval (R := k) v).toRingHom
  let g := (X.presheaf.germ U.1 x hx).hom
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k P R := IsScalarTower.of_algebraMap_eq fun r => by
    have e := congrArg (fun a : CommRingCat.of k ⟶ R => a r) (baseAt_eq s x hx)
    exact e.trans (congrArg g ((MvPolynomial.aeval (R := k) v).commutes r).symm)
  have : Algebra.Etale P A := hv
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization.AtPrime R p := U.2.isLocalization_stalk ⟨x,hx⟩
  have : Algebra.FormallyEtale A R := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  have : Algebra.FormallyEtale P R := Algebra.FormallyEtale.comp P A R
  refine ⟨etaleCoordinateBasis (k := k) (d := n) R, fun l => ?_⟩
  rw [etaleCoordinateBasis_apply]
  exact congrArg (KaehlerDifferential.D k R) (congrArg g (MvPolynomial.aeval_X (R := k) v l))

def volume (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] (t : Fin n → R) :=
  exteriorPower.ιMulti R n (fun l => KaehlerDifferential.D k R (t l))

theorem volume_map {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] (a : R) (w v : Fin n → R)
    (h : volume k w = a • volume k v) :
    volume k (algebraMap R S ∘ w) = algebraMap R S a • volume k (algebraMap R S ∘ v) := by
  have e := wedge_baseChange (S := S) (KaehlerDifferential.map k k R S) a
    (fun l => KaehlerDifferential.D k R (w l)) (fun l => KaehlerDifferential.D k R (v l)) h
  simpa only [volume, Function.comp_def, KaehlerDifferential.map_D] using e

variable [IsIntegral X]
abbrev rationalBase (s : X ⟶ Spec (.of k)) : Algebra k X.functionField :=
  (baseAt s (genericPoint X)).hom.toAlgebra

def frameFunctions (U : X.affineOpens) [Nonempty U.1] (v : Fin n → Γ(X,U.1)) :
    Fin n → X.functionField := fun l => X.germToFunctionField U.1 (v l)

theorem genericBasis (s : X ⟶ Spec (.of k)) (U : X.affineOpens) [Nonempty U.1]
    (v : Fin n → Γ(X,U.1)) (hv : EtaleFrame s U v) :
    letI := rationalBase s
    ∃ b : Module.Basis (Fin n) X.functionField Ω[X.functionField⁄k],
      ∀ l, b l = KaehlerDifferential.D k _ (frameFunctions U v l) := by
  have h : genericPoint X ∈ U.1 := ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U.1))
  exact frameBasis s _ U h v hv

theorem frameVolume (s : X ⟶ Spec (.of k)) (U : X.affineOpens) [Nonempty U.1]
    (v : Fin n → Γ(X,U.1)) (hv : EtaleFrame s U v) :
    letI := rationalBase s
    volume k (frameFunctions U v) ≠ 0 ∧
    ∀ t : Fin n → X.functionField, ∃ a : X.functionField,
      volume k t = a • volume k (frameFunctions U v) := by
  let := rationalBase s
  obtain ⟨b,hb⟩ := genericBasis s U v hv
  unfold volume
  rw [← (show ⇑b = _ from funext hb)]
  exact ⟨wedge_ne b, fun t => ⟨_, alt_det b (exteriorPower.ιMulti X.functionField n)
    (fun l => KaehlerDifferential.D k _ (t l))⟩⟩

variable [IsLocallyNoetherian X]

theorem frameTransition (s : X ⟶ Spec (.of k)) (x : X) (hx : coheight x = 1)
    (U V : X.affineOpens) [Nonempty U.1] [Nonempty V.1] (hu : x ∈ U.1) (hv : x ∈ V.1)
    (u : Fin n → Γ(X,U.1)) (v : Fin n → Γ(X,V.1)) (eu : EtaleFrame s U u) (ev : EtaleFrame s V v) :
    letI := rationalBase s
    ∃ a : X.functionField, a ≠ 0 ∧ Scheme.ord a x = 0 ∧
      volume k (frameFunctions U u) = a • volume k (frameFunctions V v) := by
  let := rationalBase s
  let := (baseAt s x).hom.toAlgebra
  let R := X.presheaf.stalk x
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x,trivial⟩⟩
  have : IsScalarTower k R X.functionField := IsScalarTower.of_algebraMap_eq fun r =>
    (X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial (baseOn s ⊤ r)).symm
  obtain ⟨b,hb⟩ := frameBasis s x U hu u eu
  obtain ⟨d,hd⟩ := frameBasis s x V hv v ev
  have h := alt_det d (exteriorPower.ιMulti R n) b
  let a := d.det b
  have ha : IsUnit a := d.isUnit_det b
  have hn := (ha.map (algebraMap R X.functionField)).ne_zero
  refine ⟨_,hn,?_,?_⟩
  · have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
    rw [Scheme.ord_eq_iff hx hn]
    exact Ring.ordFrac_of_isUnit ha
  · change _ = a • _ at h
    rw [show ⇑b = _ from funext hb, show ⇑d = _ from funext hd] at h
    have e := volume_map (k := k) (S := X.functionField) a
      (fun l => X.presheaf.germ U.1 x hu (u l)) (fun l => X.presheaf.germ V.1 x hv (v l)) h
    simp only [Function.comp_def, Scheme.algebraMap_germ_eq_germToFunctionField] at e
    exact e

theorem formOrder (s : X ⟶ Spec (.of k)) (a : X.functionField)
    (t : Fin n → X.functionField) (D : QDiv X) (h : FormDivisor s n a t D)
    (U : X.affineOpens) [Nonempty U.1] (u : Fin n → Γ(X,U.1)) (eu : EtaleFrame s U u)
    (r : X.functionField) :
    letI := rationalBase s
    a • volume k t = r • volume k (frameFunctions U u) →
    ∀ x ∈ U.1, coheight x = 1 → D.val x = Scheme.ord r x := by
  let := rationalBase s
  intro hr x hx h1
  obtain ⟨V,hv,v,ev,b,hb,hform,hD⟩ := h.2.2 x h1
  have : Nonempty V.1 := ⟨⟨x,hv⟩⟩
  obtain ⟨c,hc,hord,he⟩ := frameTransition s x h1 V U hv hx v u ev eu
  change a • volume k t = b • volume k (frameFunctions V v) at hform
  rw [he,smul_smul] at hform
  have e : r = b * c := smul_left_injective _ (frameVolume s U u eu).1 (hr.symm.trans hform)
  rw [hD,e,Scheme.ord_mul hb hc,hord,add_zero]

theorem formOnChart (s : X ⟶ Spec (.of k)) (a : X.functionField)
    (t : Fin n → X.functionField) (D : QDiv X) (h : FormDivisor s n a t D)
    (U : X.affineOpens) [Nonempty U.1] (u : Fin n → Γ(X,U.1)) (eu : EtaleFrame s U u) :
    letI := rationalBase s
    ∃ r : X.functionFieldˣ, a • volume k t = r.val • volume k (frameFunctions U u) ∧
      ∀ x ∈ U.1, coheight x = 1 → D.val x = Scheme.ord r.val x := by
  let := rationalBase s
  obtain ⟨b,hb⟩ := (frameVolume s U u eu).2 t
  have he : a • volume k t = (a*b) • volume k (frameFunctions U u) := by rw [hb,smul_smul]
  have hn : a*b ≠ 0 := by
    intro hz
    apply h.2.1
    rw [hz,zero_smul] at he
    exact he
  exact ⟨Units.mk0 (a*b) hn, he, formOrder s a t D h U u eu _ he⟩

theorem frameSize (s : X ⟶ Spec (.of k)) (a : X.functionField)
    (t : Fin n → X.functionField) (D : QDiv X) (h : FormDivisor s n a t D)
    {m : ℕ} (U : X.affineOpens) (u : Fin m → Γ(X,U.1)) (eu : EtaleFrame s U u)
    (x : X) (hx : coheight x = 1) [Nonempty U.1] : n = m := by
  obtain ⟨V,hv,v,ev,_⟩ := h.2.2 x hx
  have : Nonempty V.1 := ⟨⟨x,hv⟩⟩
  let := rationalBase s
  obtain ⟨b,_⟩ := genericBasis s U u eu
  obtain ⟨d,_⟩ := genericBasis s V v ev
  simpa only [Fintype.card_fin] using
    (Module.finrank_eq_card_basis d).symm.trans (Module.finrank_eq_card_basis b)
end Frames

open SchemeFoundations.DivisorSpecs (functionFieldPullback)
open private functionFieldPullback_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private stalkFractionOrder ord_ringEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

section Transport
variable {k : Type u} [Field k] [IsIntegral X] [IsIntegral Y]
    (s : X ⟶ Spec (.of k)) (f : Y ⟶ X) [IsDominant f]

omit [IsIntegral X] [IsIntegral Y] [IsDominant f] in
theorem baseAt_map (x : Y) :
    baseAt s (f x) ≫ f.stalkMap x = baseAt (f ≫ s) x := by
  unfold baseAt baseOn
  simp only [Category.assoc]
  rw [f.germ_stalkMap ⊤ x trivial, f.app_eq_appLE]
  erw [Scheme.Hom.appLE_comp_appLE_assoc f s ⊤ ⊤ (f ⁻¹ᵁ ⊤) le_top le_rfl]
  rfl

theorem fieldTower :
    letI := rationalBase s
    letI := rationalBase (f ≫ s)
    letI := (functionFieldPullback f).toAlgebra
    IsScalarTower k X.functionField Y.functionField := by
  let := rationalBase s
  let := rationalBase (f ≫ s)
  let := (functionFieldPullback f).toAlgebra
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y,trivial⟩⟩
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  let y := genericPoint Y
  change Y.germToFunctionField ⊤ (baseOn (f ≫ s) ⊤ r) =
    functionFieldPullback f (X.germToFunctionField ⊤ (baseOn s ⊤ r))
  rw [← X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := f y) trivial,
    ← Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial, functionFieldPullback_stalk]
  have h := congrArg (fun g : CommRingCat.of k ⟶ Y.presheaf.stalk y => g r) (baseAt_map s f y).symm
  congr 1

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

theorem ord_iso (x : Y) (hx : coheight x = 1) (hy : coheight (f x) = 1)
    [IsIso (f.stalkMap x)] (r : X.functionField) (hr : r ≠ 0) :
    Scheme.ord (functionFieldPullback f r) x = Scheme.ord r (f x) := by
  let R := X.presheaf.stalk (f x)
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := R) r
  have ha : a ≠ 0 := by
    intro h
    simp [h] at e
    exact hr e.symm
  let i := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [← e, map_div₀, functionFieldPullback_stalk, functionFieldPullback_stalk,
    stalkFractionOrder (f x) hy ha hb']
  exact (stalkFractionOrder x hx ((map_ne_zero_iff i i.injective).mpr ha)
    ((map_ne_zero_iff i i.injective).mpr hb')).trans (by rw [ord_ringEquiv, ord_ringEquiv])

theorem qPullback_iso (x : Y) (hx : coheight x = 1) (hy : coheight (f x) = 1)
    [IsIso (f.stalkMap x)] {A : QDiv X} {P : QDiv Y} (hp : IsQPullback f A P) :
    P.val x = A.val (f x) := by
  obtain ⟨m,C,⟨hm,hC⟩,hP⟩ := hp
  obtain ⟨U,hU,r,hr⟩ := SchemeFoundations.CartierAndWeilDivisors.exists_equation C (f x)
  rw [hP U r hr x hU hx, ord_iso f x hx hy _ r.ne_zero, ← hC U r hr ⟨_,hU⟩ hy]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')

omit [IsIntegral X] [IsIntegral Y] [IsDominant f] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
theorem transportBasis (x : Y) [IsIso (f.stalkMap x)] {n : ℕ}
    (U : X.affineOpens) (hx : f x ∈ U.1) (v : Fin n → Γ(X,U.1)) (hv : EtaleFrame s U v) :
    letI := (baseAt (f ≫ s) x).hom.toAlgebra
    ∃ b : Module.Basis (Fin n) (Y.presheaf.stalk x) Ω[Y.presheaf.stalk x⁄k],
      ∀ l, b l = KaehlerDifferential.D k _ (f.stalkMap x (X.presheaf.germ U.1 (f x) hx (v l))) := by
  let := (baseAt s (f x)).hom.toAlgebra
  let := (baseAt (f ≫ s) x).hom.toAlgebra
  let R := X.presheaf.stalk (f x)
  let S := Y.presheaf.stalk x
  let := (f.stalkMap x).hom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r =>
    congrArg (fun a : CommRingCat.of k ⟶ S => a r) (baseAt_map s f x).symm
  have : Algebra.Etale R S := RingHom.Etale.of_bijective (f := (f.stalkMap x).hom)
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.bijective
  obtain ⟨b,hb⟩ := frameBasis s _ U hx v hv
  refine ⟨(b.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R S),
    fun l => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

omit [IsLocallyNoetherian X] in
theorem transportFrame (x : Y) (hx : coheight x = 1) [IsIso (f.stalkMap x)] {n : ℕ}
    (U : X.affineOpens) [Nonempty U.1] (hu : f x ∈ U.1)
    (u : Fin n → Γ(X,U.1)) (eu : EtaleFrame s U u)
    (V : Y.affineOpens) [Nonempty V.1] (hv : x ∈ V.1)
    (v : Fin n → Γ(Y,V.1)) (ev : EtaleFrame (f ≫ s) V v) :
    letI := rationalBase (f ≫ s)
    ∃ a : Y.functionField, a ≠ 0 ∧ Scheme.ord a x = 0 ∧
      volume k (functionFieldPullback f ∘ frameFunctions U u) =
        a • volume k (frameFunctions V v) := by
  let := rationalBase (f ≫ s)
  let := (baseAt (f ≫ s) x).hom.toAlgebra
  let R := Y.presheaf.stalk x
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨x,trivial⟩⟩
  have : IsScalarTower k R Y.functionField := IsScalarTower.of_algebraMap_eq fun r =>
    (Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial (baseOn (f ≫ s) ⊤ r)).symm
  obtain ⟨b,hb⟩ := transportBasis s f x U hu u eu
  obtain ⟨d,hd⟩ := frameBasis (f ≫ s) x V hv v ev
  have h := alt_det d (exteriorPower.ιMulti R n) b
  let a := d.det b
  have ha : IsUnit a := d.isUnit_det b
  have hn := (ha.map (algebraMap R Y.functionField)).ne_zero
  refine ⟨_,hn,?_,?_⟩
  · have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
    rw [Scheme.ord_eq_iff hx hn]
    exact Ring.ordFrac_of_isUnit ha
  · change _ = a • _ at h
    rw [show ⇑b = _ from funext hb, show ⇑d = _ from funext hd] at h
    have e := volume_map (k := k) (S := Y.functionField) a
      (fun l => f.stalkMap x (X.presheaf.germ U.1 (f x) hu (u l)))
      (fun l => Y.presheaf.germ V.1 x hv (v l)) h
    simp only [Function.comp_def, ← functionFieldPullback_stalk,
      Scheme.algebraMap_germ_eq_germToFunctionField] at e
    exact e

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
theorem map_form {n : ℕ} (a r : X.functionField) (t w : Fin n → X.functionField) :
    letI := rationalBase s
    letI := rationalBase (f ≫ s)
    let F := functionFieldPullback f
    a • volume k t = r • volume k w → a ≠ 0 →
    F a • volume k (F ∘ t) = F r • volume k (F ∘ w) := by
  let := rationalBase s
  let := rationalBase (f ≫ s)
  let := (functionFieldPullback f).toAlgebra
  have : IsScalarTower k X.functionField Y.functionField := fieldTower s f
  intro F h ha
  have e : volume k t = (a⁻¹*r) • volume k w := by
    rw [mul_smul, ← h, inv_smul_smul₀ ha]
  have he : volume k (F ∘ t) = F (a⁻¹*r) • volume k (F ∘ w) :=
    volume_map (k := k) (S := Y.functionField) _ t w e
  rw [he,smul_smul,← map_mul,mul_inv_cancel_left₀ ha]

theorem canonical_iso (x : Y) (hx : coheight x = 1) (hy : coheight (f x) = 1)
    [IsIso (f.stalkMap x)] {D : QDiv X} {L : QDiv Y} (h : CompatibleCanonical s f D L) :
    L.val x = D.val (f x) := by
  obtain ⟨n,a,t,hD,hL⟩ := h
  let := rationalBase s
  let := rationalBase (f ≫ s)
  let F := functionFieldPullback f
  obtain ⟨U,hu,u,eu,r,hr,hform,hd⟩ := hD.2.2 _ hy
  obtain ⟨V,hv,v,ev,_⟩ := hL.2.2 _ hx
  have : Nonempty U.1 := ⟨⟨_,hu⟩⟩
  have : Nonempty V.1 := ⟨⟨_,hv⟩⟩
  obtain ⟨c,hc,hord,he⟩ := transportFrame s f x hx U hu u eu V hv v ev
  have ha : a ≠ 0 := by
    intro hz
    apply hD.2.1
    rw [hz, zero_smul]
  have hm := map_form s f a r t (frameFunctions U u) hform ha
  change F a • volume k (F ∘ t) = F r • volume k (functionFieldPullback f ∘ frameFunctions U u) at hm
  rw [he,smul_smul] at hm
  rw [formOrder (f ≫ s) _ _ L hL V v ev _ hm x hv hx,hd,
    Scheme.ord_mul ((map_ne_zero_iff F F.injective).mpr hr) hc,hord,add_zero,
    ord_iso f x hx hy r hr]

end Transport

section Unchanged
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (f : Y ⟶ X)

theorem stalk_iso_of_restrict (W : X.Opens) [IsIso (f ∣_ W)] (x : Y) (h : f x ∈ W) :
    IsIso (f.stalkMap x) := by
  let y : (f ⁻¹ᵁ W).toScheme := ⟨x,h⟩
  have : IsIso (((f ⁻¹ᵁ W).ι ≫ f).stalkMap y) := by
    rw [← morphismRestrict_ι]
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at this
  exact IsIso.of_isIso_comp_right (f.stalkMap ((f ⁻¹ᵁ W).ι y)) ((f ⁻¹ᵁ W).ι.stalkMap y)

theorem restrict_stalk_iso (x : Y) [IsIso (f.stalkMap x)] (U : X.Opens) (h : f x ∈ U) :
    IsIso ((f ∣_ U).stalkMap (⟨x,h⟩ : (f ⁻¹ᵁ U).toScheme)) := by
  let y : (f ⁻¹ᵁ U).toScheme := ⟨x,h⟩
  have : IsIso (((f ∣_ U) ≫ U.ι).stalkMap y) := by
    rw [morphismRestrict_ι, Scheme.Hom.stalkMap_comp]
    change IsIso (f.stalkMap x ≫ (f ⁻¹ᵁ U).ι.stalkMap y)
    infer_instance
  rw [Scheme.Hom.stalkMap_comp] at this
  exact IsIso.of_isIso_comp_left (U.ι.stalkMap ((f ∣_ U) y)) ((f ∣_ U).stalkMap y)

theorem coheight_restrict (x : Y) (U : X.Opens) (h : f x ∈ U) :
    coheight ((f ∣_ U) (⟨x,h⟩ : (f ⁻¹ᵁ U).toScheme)) = coheight (f x) := by
  rw [← coheight_eq_of_isOpenImmersion U.ι]
  exact congrArg (fun z : X => coheight z) (morphismRestrict_base_coe f U ⟨x,h⟩)

theorem coheight_on_iso (W : X.Opens) [IsIso (f ∣_ W)] (x : Y) (h : f x ∈ W) :
    coheight (f x) = coheight x := by
  rw [← coheight_restrict f x W h]
  exact (coheight_eq_of_isOpenImmersion (f ∣_ W)).trans
    (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ W).ι).symm

theorem unchanged {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) (W : X.Opens)
    (D K : QDiv X) (T L P : QDiv Y) (ht : IsStrictTransform f W D T)
    (hl : ComponentCompatible s f K L) (hp : ComponentPullback f (K + D) P)
    (x : Y) (hx : coheight x = 1) (h : f x ∈ W) :
    L.val x + T.val x = P.val x := by
  have := ht.2.2.1
  have := stalk_iso_of_restrict f W x h
  have hy := (coheight_on_iso f W x h).trans hx
  have hL : L.val x = K.val (f x) := by
    obtain ⟨U,hu,_,i₁,n₁,i₂,n₂,dom,A,B,hA,hB,hC⟩ := hl (f x)
    let y : (f ⁻¹ᵁ U).toScheme := ⟨x,hu⟩
    have := restrict_stalk_iso f x U hu
    have hx' : coheight y = 1 :=
      (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι).symm.trans hx
    have e := canonical_iso (U.ι ≫ s) (f ∣_ U) y hx' ((coheight_restrict f x U hu).trans hy) hC
    rw [hB, hA, show U.ι ((f ∣_ U) y) = f x from morphismRestrict_base_coe f U y] at e
    exact e
  obtain ⟨U,hu,_,i₁,n₁,i₂,n₂,dom,A,B,hA,hB,hP⟩ := hp (f x)
  let y : (f ⁻¹ᵁ U).toScheme := ⟨x,hu⟩
  have := restrict_stalk_iso f x U hu
  have hx' : coheight y = 1 :=
    (coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι).symm.trans hx
  have e := qPullback_iso (f ∣_ U) y hx' ((coheight_restrict f x U hu).trans hy) hP
  rw [hB, hA, show U.ι ((f ∣_ U) y) = f x from morphismRestrict_base_coe f U y] at e
  rw [hL, strict_outside ht x h]
  exact e.symm
end Unchanged

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private equationClass_eq_of_ord_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open SchemeFoundations.DivisorSpecs (HasEquation CartierDiv)
section Equations
variable [IsIntegral X] [IsLocallyNoetherian X]

theorem smoothNormal {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [Smooth s] :
    X.IsNormal := by
  intro x
  let R := X.presheaf.stalk x
  have : IsRegularLocalRing R := regularStalks_of_smooth s x
  refine ⟨inferInstance, (AdvCommAlg.Normality.isNormal_iff_isIntegrallyClosed R).mp ?_⟩
  exact AdvCommAlg.Normality.isNormal_of_regular_at_every_prime R fun p =>
    AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime R p.asIdeal

theorem equation_of_orders (hN : X.IsNormal) {D : QDiv X} {m : ℕ} {C : CartierDiv X}
    (hC : CartierMultiple D m C) (U : X.Opens) (a : X.functionFieldˣ)
    (ha : ∀ x ∈ U, coheight x = 1 → (Scheme.ord a.val x : ℚ) = m * D.val x) :
    HasEquation C U a := by
  intro x
  obtain ⟨V,hV,b,hb⟩ := SchemeFoundations.CartierAndWeilDivisors.exists_equation C x.val
  refine (hb ⟨_,hV⟩).trans (equationClass_eq_of_ord_eq hN
    (show x.val ∈ V ⊓ U from ⟨hV,x.property⟩) ?_)
  intro y
  by_cases h : coheight y.val = 1
  · have e := (hC.2 V b hb ⟨_,y.property.1⟩ h).symm.trans (ha y.val y.property.2 h).symm
    exact_mod_cast e
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one h, Scheme.ord_eq_zero_of_coheight_neq_one h]

variable [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsDominant f]

theorem qPullback_order (hN : X.IsNormal) {D : QDiv X} {P : QDiv Y}
    (hp : IsQPullback f D P) (U : X.Opens)
    (x : Y) (hx : coheight x = 1) (hu : f x ∈ U)
    (r : X.functionFieldˣ) {ι : Type u} [Fintype ι] (w : ι → X.functionFieldˣ)
    (b : ι → ℚ)
    (hD : ∀ y ∈ U, coheight y = 1 → D.val y = Scheme.ord r.val y +
      ∑ i, b i * Scheme.ord (w i).val y)
    (hi : ∀ m C, CartierMultiple D m C → ∀ i, ∃ e : ℤ, (e : ℚ) = m * b i) :
    P.val x = Scheme.ord (functionFieldPullback f r.val) x +
      ∑ i, b i * Scheme.ord (functionFieldPullback f (w i).val) x := by
  obtain ⟨m,C,hC,hP⟩ := hp
  choose e he using hi m C hC
  let a := (1 : X.functionFieldˣ) * r ^ m * ∏ i, w i ^ e i
  have ha : HasEquation C U a := by
    apply equation_of_orders hN hC
    intro y hy hy1
    have h1 : Scheme.ord (1 : X.functionFieldˣ).val y = 0 :=
      congrArg Multiplicative.toAdd (map_one (orderHom y))
    have h := multipleOrder y r 1 h1 w m hC.1 b e he
    rw [hD y hy hy1,mul_comm (m : ℚ)]
    exact (div_eq_iff (by exact_mod_cast hC.1.ne')).mp h
  rw [hP U a ha x hu hx]
  let F := Units.map (functionFieldPullback f).toMonoidHom
  change (Scheme.ord (F a).val x : ℚ) / m = _
  unfold a
  rw [map_mul,map_mul,map_pow,map_prod]
  simp only [map_zpow]
  apply multipleOrder x (F r) (F 1) _ (fun i => F (w i)) m hC.1 b e he
  rw [map_one]
  exact congrArg Multiplicative.toAdd (map_one (orderHom x))
end Equations

section Parameters
open IsLocalRing
variable {k : Type u} [Field k] {n : ℕ}

theorem coordinate_contraction {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra k A] (v : Fin n → A)
    (het : (MvPolynomial.aeval (R := k) v).toRingHom.Etale)
    (q : Ideal A) [q.IsPrime] (hq : q.height = 1) (d : Fin n) (hd : v d ∈ q) :
    letI := (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra
    q.under (MvPolynomial (Fin n) k) = Ideal.span {MvPolynomial.X d} := by
  let R := MvPolynomial (Fin n) k
  let f : R →+* A := (MvPolynomial.aeval (R := k) v).toRingHom
  let := f.toAlgebra
  have : Algebra.Etale R A := het
  let p : Ideal R := Ideal.span {MvPolynomial.X d}
  let j : Fin 1 ↪ Fin n := ⟨fun _ => d, fun _ _ _ => Subsingleton.elim _ _⟩
  have hp : p.IsPrime := by
    have h := (coordinatePrime (k := k) j).1
    change (Ideal.span (Set.range fun _ : Fin 1 => MvPolynomial.X d) : Ideal R).IsPrime at h
    rwa [Set.range_const] at h
  have hf : algebraMap R A (MvPolynomial.X d) = v d := MvPolynomial.aeval_X (R := k) v d
  have hle : p ≤ q.under R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (show algebraMap R A (MvPolynomial.X d) ∈ q by rwa [hf]))
  obtain ⟨P,hP,hP',hover⟩ := q.exists_ideal_le_liesOver_of_le (p := p)
    (q := q.under R) hle
  have hbot : (⊥ : Ideal A) < P := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hm : MvPolynomial.X d ∈ P.under R := hover.over ▸ Ideal.mem_span_singleton_self _
    change algebraMap R A (MvPolynomial.X d) ∈ P at hm
    rw [he, Ideal.mem_bot] at hm
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A)
      (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero (R := k) d))
    apply one_ne_zero (α := A)
    apply hreg
    change algebraMap R A (MvPolynomial.X d) * 1 = algebraMap R A (MvPolynomial.X d) * 0
    rw [hm,zero_mul,zero_mul]
  have hheight := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  rw [Ideal.height_bot,zero_add] at hheight
  have he := Ideal.eq_of_le_of_height_le P hP (hq.le.trans hheight)
  exact (congrArg (Ideal.under R) he.symm).trans hover.over.symm

theorem maximal_of_etale {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime]
    [Algebra A S] [IsLocalization.AtPrime S q] [IsLocalRing S]
    (d : R) (hd : q.under R = Ideal.span {d}) :
    Ideal.span {algebraMap A S (algebraMap R A d)} = maximalIdeal S := by
  let p := q.under R
  let T := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  have e := IsLocalization.algEquiv q.primeCompl T S
  have h' := congrArg (Ideal.map e.toRingEquiv.toRingHom) h
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q T, Ideal.map_map,
    Ideal.map_map] at h'
  have eA : e.toRingEquiv.toRingHom.comp (algebraMap A T) = algebraMap A S :=
    RingHom.ext fun a => e.commutes a
  rw [eA,IsLocalization.AtPrime.map_eq_maximalIdeal] at h'
  unfold p at h'
  rw [hd,Ideal.map_span,Set.image_singleton] at h'
  rw [← h', RingHom.comp_apply, IsScalarTower.algebraMap_apply R A T,
    show ∀ a : A, e.toRingEquiv.toRingHom (algebraMap A T a) = algebraMap A S a from e.commutes]

theorem order_parameter {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    (hx : coheight x = 1) (r : X.presheaf.stalk x)
    (hr : r ≠ 0) (h : Ideal.span {r} = maximalIdeal (X.presheaf.stalk x)) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField r) x = 1 := by
  let R := X.presheaf.stalk x
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  rw [Scheme.ord_eq_iff hx ((map_ne_zero_iff _ (IsFractionRing.injective R X.functionField)).mpr hr)]
  change Ring.ordFrac R (algebraMap R X.functionField r) = _
  rw [Ring.ordFrac_eq_ord R hr]
  apply Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_of_ne_zero hr) (n := 1)
  rw [Ring.ord,h,Nat.cast_one,Module.length_eq_one_iff]
  let := Ideal.Quotient.field (maximalIdeal R)
  rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (S := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective]
  infer_instance

theorem order_coordinate [IsIntegral X] [IsLocallyNoetherian X]
    (s : X ⟶ Spec (.of k)) (U : X.affineOpens) [Nonempty U.1] (x : U.1) (hx : coheight x.val = 1)
    (v : Fin n → Γ(X,U.1)) (het : EtaleFrame s U v)
    (d : Fin n) (hd : x.val ∈ X.zeroLocus {v d}) :
    Scheme.ord (X.germToFunctionField U.1 (v d)) x.val = 1 := by
  let := (baseOn s U.1).hom.toAlgebra
  let R := MvPolynomial (Fin n) k
  let A := Γ(X,U.1)
  let q := U.2.primeIdealOf x
  let S := X.presheaf.stalk x.val
  let := (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra
  have : Algebra.Etale R A := het
  let := (X.presheaf.germ U.1 x.val x.property).hom.toAlgebra
  have : IsLocalization.AtPrime S q.asIdeal := U.2.isLocalization_stalk x
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian U
  have hq : q.asIdeal.height = 1 := by
    have h := (idealHeight_eq_coheight A q).trans
      (coheight_eq_of_isOpenImmersion (x := (show Spec A from q)) U.2.fromSpec).symm
    rw [h, show U.2.fromSpec q = x.val from U.2.fromSpec_primeIdealOf x]
    exact hx
  have hmem : v d ∈ q.asIdeal := by
    have he : q ∈ U.2.fromSpec ⁻¹' X.zeroLocus {v d} := by
      change U.2.fromSpec q ∈ X.zeroLocus {v d}
      rw [show U.2.fromSpec q = x.val from U.2.fromSpec_primeIdealOf x]
      exact hd
    rw [U.2.fromSpec_preimage_zeroLocus] at he
    exact (PrimeSpectrum.mem_zeroLocus q _).mp he rfl
  have hs := maximal_of_etale (S := S) q.asIdeal (MvPolynomial.X (R := k) d)
    (coordinate_contraction (k := k) v het q.asIdeal hq d hmem)
  rw [show algebraMap R A (MvPolynomial.X d) = v d from MvPolynomial.aeval_X (R := k) v d] at hs
  rw [← X.algebraMap_germ_eq_germToFunctionField x.property]
  apply order_parameter x.val hx _ _ hs
  intro he
  change algebraMap A S (v d) = 0 at he
  rw [he,Ideal.span_singleton_zero] at hs
  have hh := congrArg Ideal.height hs
  rw [Ideal.height_bot] at hh
  have hdim := ringKrullDim_stalk_eq_coheight (X := X) x.val
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hx, ← hh] at hdim
  exact zero_ne_one (α := WithBot ℕ∞) hdim
end Parameters

open Classical
section CoordinatesOrders
variable {k : Type u} [Field k] {n : ℕ} [IsIntegral X] [IsLocallyNoetherian X]
  (s : X ⟶ Spec (.of k)) (U : X.affineOpens) [Nonempty U.1] (v : Fin n → Γ(X,U.1))
  (het : EtaleFrame s U v)

include het in
omit [IsLocallyNoetherian X] in
theorem frame_nonzero (l : Fin n) : frameFunctions U v l ≠ 0 := by
  let := rationalBase s
  obtain ⟨b,hb⟩ := genericBasis s U v het
  intro h
  apply b.ne_zero l
  rw [hb,h,map_zero]

include het in
theorem coordinateOrd (x : X) (hu : x ∈ U.1) (hx : coheight x = 1) (l : Fin n) :
    Scheme.ord (frameFunctions U v l) x = if x ∈ X.zeroLocus {v l} then 1 else 0 := by
  split
  · exact order_coordinate s U ⟨x,hu⟩ hx v het l ‹_›
  · rename_i h
    apply order_zero_outside_prime U ⟨x,hu⟩ hx
    intro he
    apply h
    let q := U.2.primeIdealOf ⟨x,hu⟩
    have hm : q ∈ U.2.fromSpec ⁻¹' X.zeroLocus {v l} := by
      rw [U.2.fromSpec_preimage_zeroLocus]
      exact (PrimeSpectrum.mem_zeroLocus q _).mpr (Set.singleton_subset_iff.mpr he)
    change U.2.fromSpec q ∈ X.zeroLocus {v l} at hm
    rwa [show U.2.fromSpec q = x from U.2.fromSpec_primeIdealOf ⟨x,hu⟩] at hm

include het in
theorem ordersAtParameter (x : X) (hu : x ∈ U.1) (hx : coheight x = 1) (d : Fin n)
    (hd : x ∈ X.zeroLocus {v d}) :
    ∀ l, Scheme.ord (frameFunctions U v l) x = if l = d then 1 else 0 := by
  let := (baseOn s U.1).hom.toAlgebra
  let q := U.2.primeIdealOf ⟨x,hu⟩
  have : IsNoetherianRing Γ(X,U.1) := IsLocallyNoetherian.component_noetherian U
  have hq : q.asIdeal.height = 1 := by
    have h := (idealHeight_eq_coheight Γ(X,U.1) q).trans
      (coheight_eq_of_isOpenImmersion (x := (show Spec Γ(X,U.1) from q)) U.2.fromSpec).symm
    rw [h,show U.2.fromSpec q = x from U.2.fromSpec_primeIdealOf ⟨x,hu⟩]
    exact hx
  have hm (l) : x ∈ X.zeroLocus {v l} ↔ v l ∈ q.asIdeal := by
    have e : q ∈ U.2.fromSpec ⁻¹' X.zeroLocus {v l} ↔ x ∈ X.zeroLocus {v l} := by
      change U.2.fromSpec q ∈ X.zeroLocus {v l} ↔ _
      rw [show U.2.fromSpec q = x from U.2.fromSpec_primeIdealOf ⟨x,hu⟩]
    rw [← e,U.2.fromSpec_preimage_zeroLocus]
    exact (PrimeSpectrum.mem_zeroLocus q _).trans Set.singleton_subset_iff
  let := (MvPolynomial.aeval (R := k) v).toRingHom.toAlgebra
  have hcon := coordinate_contraction (k := k) v het q.asIdeal hq d ((hm d).mp hd)
  let j : Fin 1 ↪ Fin n := ⟨fun _ => d, fun _ _ _ => Subsingleton.elim _ _⟩
  intro l
  rw [coordinateOrd s U v het x hu hx,hm]
  have hj := (coordinatePrime (k := k) j).2 l
  change MvPolynomial.X l ∈ (Ideal.span (Set.range fun _ : Fin 1 => MvPolynomial.X d) :
    Ideal (MvPolynomial (Fin n) k)) ↔ l ∈ Set.range (fun _ : Fin 1 => d) at hj
  rw [Set.range_const,Set.range_const,Set.mem_singleton_iff,← hcon] at hj
  change MvPolynomial.aeval (R := k) v (MvPolynomial.X l) ∈ q.asIdeal ↔ _ at hj
  rw [MvPolynomial.aeval_X] at hj
  simp only [hj]
end CoordinatesOrders

section Comparison
variable {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsLocallyNoetherian Y] (s : X ⟶ Spec (.of k))
    (f : Y ⟶ X) [IsDominant f] {n c : ℕ}

theorem localDiscrepancy [Smooth s] (hc : 2 ≤ c)
    (K D : QDiv X) (L P : QDiv Y) (hKL : CompatibleCanonical s f K L)
    (hp : IsQPullback f D P)
    (x : Y) (hx : coheight x = 1)
    (U : X.affineOpens) [Nonempty U.1] (hu : f x ∈ U.1)
    (t : Fin n → Γ(X,U.1)) (ht : EtaleFrame s U t)
    (V : Y.affineOpens) [Nonempty V.1] (hv : x ∈ V.1)
    (v : Fin n → Γ(Y,V.1)) (he : EtaleFrame (f ≫ s) V v)
    (j : Fin c ↪ Fin n) (a : Fin c) (ha : x ∈ Y.zeroLocus {v (j a)})
    (hsub : ∀ l, functionFieldPullback f (frameFunctions U t l) =
      if l ∈ Set.range j ∧ l ≠ j a then frameFunctions V v (j a) * frameFunctions V v l
      else frameFunctions V v l)
    {ι : Type u} [Fintype ι] (b : ι → ℚ) (d : ι ↪ Fin n)
    (hcoeff : ∀ z ∈ U.1, coheight z = 1 → D.val z = K.val z +
      ∑ i, b i * Scheme.ord (frameFunctions U t (d i)) z)
    (hvis : ∀ i, b i ≠ 0 → ∃ z ∈ U.1, coheight z = 1 ∧ z ∈ X.zeroLocus {t (d i)}) :
    L.val x = P.val x + ((c : ℚ) - 1 - ∑ i, if d i ∈ Set.range j then b i else 0) := by
  obtain ⟨m,r,w,hK,hL⟩ := hKL
  have hmn := frameSize (f ≫ s) _ _ L hL V v he x hx
  subst m
  let := rationalBase s
  let := rationalBase (f ≫ s)
  let F := functionFieldPullback f
  obtain ⟨u,huform,huord⟩ := formOnChart s r w K hK U t ht
  obtain ⟨q,hqform,hqord⟩ := formOnChart (f ≫ s) _ _ L hL V v he
  have hr : r ≠ 0 := by
    intro hz
    apply hK.2.1
    rw [hz,zero_smul]
  have hm := map_form s f r u.val w (frameFunctions U t) huform hr
  have hf : F u.val • volume k (functionFieldPullback f ∘ frameFunctions U t) =
      q.val • volume k (frameFunctions V v) := hm.symm.trans hqform
  rw [show functionFieldPullback f ∘ frameFunctions U t = _ from funext hsub] at hf
  have ho := ordersAtParameter (f ≫ s) V v he x hv hx (j a) ha
  have hvn := frame_nonzero (f ≫ s) V v he
  have hcan := canonicalOrder (k := k) x (frameFunctions V v) j a hc
    ((ho (j a)).trans (ite_eq_left rfl)) (F u.val) q.val
    ((map_ne_zero_iff F F.injective).mpr u.ne_zero) (frameVolume (f ≫ s) V v he).1 hf
  let g (i : ι) := Units.mk0 (frameFunctions U t (d i)) (frame_nonzero s U t ht _)
  have hP := qPullback_order f (smoothNormal s) hp U x hx hu u g b
  have heq : ∀ z ∈ U.1, coheight z = 1 → D.val z = Scheme.ord u.val z +
      ∑ i, b i * Scheme.ord (g i).val z := by
    intro z hz hz1
    rw [hcoeff z hz hz1,huord z hz hz1]
    rfl
  have hi : ∀ m C, CartierMultiple D m C → ∀ i, ∃ e : ℤ, (e : ℚ) = m * b i := by
    intro m C hC i
    by_cases h : b i = 0
    · exact ⟨0,by simp [h]⟩
    obtain ⟨z,hz,hz1,hzi⟩ := hvis i h
    have hzord := ordersAtParameter s U t ht z hz hz1 (d i) hzi
    obtain ⟨W,hW,p,hw⟩ := SchemeFoundations.CartierAndWeilDivisors.exists_equation C z
    have hd := hC.2 W p hw ⟨z,hW⟩ hz1
    change (m : ℚ) * D.val z = Scheme.ord p.val z at hd
    rw [hcoeff z hz hz1,huord z hz hz1] at hd
    simp [hzord,d.injective.eq_iff] at hd
    refine ⟨Scheme.ord p.val z - m * Scheme.ord u.val z, ?_⟩
    push_cast
    rw [← hd]
    ring
  have hsum : (∑ i, b i * (Scheme.ord (functionFieldPullback f (g i).val) x : ℚ)) =
      ∑ i, if d i ∈ Set.range j then b i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    change b i * (Scheme.ord (functionFieldPullback f (frameFunctions U t (d i))) x : ℚ) = _
    rw [hsub,chartOrder x (frameFunctions V v) j a hvn ho]
    split <;> simp
  rw [hqord x hv hx,hcan,hP heq hi,hsum]
  unfold F
  ring
end Comparison

section RestrictFrame
variable {k : Type u} [Field k] {n : ℕ}

theorem etale_restrict (s : X ⟶ Spec (.of k)) (g : Y ⟶ X) [IsOpenImmersion g]
    (U : X.affineOpens) (V : Y.affineOpens) (h : V.1 ≤ g ⁻¹ᵁ U.1)
    (t : Fin n → Γ(X,U.1)) (ht : EtaleFrame s U t) :
    EtaleFrame (g ≫ s) V (fun i => g.appLE U.1 V.1 h (t i)) := by
  let := (baseOn s U.1).hom.toAlgebra
  let := (baseOn (g ≫ s) V.1).hom.toAlgebra
  let φ := g.appLE U.1 V.1 h
  have e : (MvPolynomial.aeval (R := k) (fun i => φ (t i))).toRingHom =
      φ.hom.comp (MvPolynomial.aeval (R := k) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,RingHom.comp_apply,
        MvPolynomial.aeval_C]
      have hφ : baseOn s U.1 ≫ φ = baseOn (g ≫ s) V.1 := by
        unfold baseOn φ
        rw [Category.assoc]
        exact congrArg (fun m => (Scheme.ΓSpecIso (.of k)).inv ≫ m)
          (Scheme.Hom.appLE_comp_appLE g s ⊤ U.1 V.1 le_top h)
      exact congrArg (fun a : CommRingCat.of k ⟶ Γ(Y,V.1) => a r) hφ.symm
    · intro i
      simp [MvPolynomial.aeval_X]
  change (MvPolynomial.aeval (R := k) (fun i => φ (t i))).toRingHom.Etale
  rw [e]
  exact RingHom.Etale.stableUnderComposition _ _ ht (g.etale_appLE U.2 V.2 h)

theorem zero_restrict (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U)
    (t : Γ(X,U)) (y : Y) (hy : y ∈ V) :
    y ∈ Y.zeroLocus {g.appLE U V h t} ↔ g y ∈ X.zeroLocus {t} := by
  simp only [Scheme.mem_zeroLocus_iff,Set.mem_singleton_iff,forall_eq,Scheme.basicOpen_appLE,
    TopologicalSpace.Opens.mem_inf,hy,true_and]
  rfl

theorem field_appLE [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (U : X.Opens) (V : Y.Opens) [Nonempty U] [Nonempty V] (h : V ≤ f ⁻¹ᵁ U)
    (t : Γ(X,U)) :
    functionFieldPullback f (X.germToFunctionField U t) =
      Y.germToFunctionField V (f.appLE U V h t) := by
  obtain ⟨y,hy⟩ := (inferInstance : Nonempty V).some
  rw [← X.algebraMap_germ_eq_germToFunctionField (U := U) (x := f y) (h hy),
    ← Y.algebraMap_germ_eq_germToFunctionField hy, functionFieldPullback_stalk]
  exact congrArg (algebraMap (Y.presheaf.stalk y) Y.functionField)
    ((f.germ_stalkMap_apply U y (h hy) t).trans
      (Y.presheaf.germ_res_apply (homOfLE h) y hy (f.app U t)).symm)

theorem app_square {A B : Scheme.{u}} (f : B ⟶ A) (g : A ⟶ X) (p : Y ⟶ X)
    (l : B ⟶ Y) (he : f ≫ g = l ≫ p) (U : X.Opens) (V : Y.Opens)
    (W : A.Opens) (T : B.Opens) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : T ≤ f ⁻¹ᵁ W)
    (h₃ : V ≤ p ⁻¹ᵁ U) (h₄ : T ≤ l ⁻¹ᵁ V) (t : Γ(X,U)) :
    f.appLE W T h₂ (g.appLE U W h₁ t) = l.appLE V T h₄ (p.appLE U V h₃ t) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have h (p q : B ⟶ X) (e : p = q) (i : T ≤ p ⁻¹ᵁ U) (j : T ≤ q ⁻¹ᵁ U) :
      p.appLE U T i t = q.appLE U T j t := by subst q; rfl
  exact h _ _ he _ _
end RestrictFrame

section BoundaryRestriction
variable {k : Type u} [Field k] {n : ℕ} [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : X ⟶ Spec (.of k)) (g : Y ⟶ X) [IsOpenImmersion g]
    (D : QDiv X) (U : X.affineOpens) (t : Fin n → Γ(X,U.1))
    (d : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n)
    (hd : ∀ i, ∀ z ∈ U.1, z ∈ closure ({i.val} : Set X) ↔ z ∈ X.zeroLocus {t (d i)})
    (V : Y.affineOpens) [Nonempty V.1] (h : V.1 ≤ g ⁻¹ᵁ U.1)

def localWeight (i : {y : X // y ∈ U.1 ∧ D.val y ≠ 0}) : ℚ :=
  if i.val ∈ g ''ᵁ V.1 then D.val i.val else 0

include hd in
omit [IsIntegral Y] [IsLocallyNoetherian Y] [Nonempty V.1] in
theorem visible (i : {y : X // y ∈ U.1 ∧ D.val y ≠ 0})
    (hi : localWeight g D U V i ≠ 0) :
    ∃ z ∈ V.1, coheight z = 1 ∧ z ∈ Y.zeroLocus {g.appLE U.1 V.1 h (t (d i))} := by
  have hm : i.val ∈ g ''ᵁ V.1 := by
    by_contra hn
    exact hi (ite_eq_right hn)
  obtain ⟨z,hz,he⟩ := hm
  change g z = i.val at he
  refine ⟨z,hz,?_,?_⟩
  · rw [← coheight_eq_of_isOpenImmersion g, he]
    exact D.property i.property.2
  · rw [zero_restrict g _ _ h _ _ hz,he]
    exact (hd i _ i.property.1).mp (subset_closure rfl)

include hd in
theorem boundaryLocal (ht : EtaleFrame s U t) (z : Y) (hz : z ∈ V.1) (hz1 : coheight z = 1) :
    letI := Fintype.ofInjective d d.injective
    let v := fun l => g.appLE U.1 V.1 h (t l)
    D.val (g z) = ∑ i, localWeight g D U V i * Scheme.ord (frameFunctions V v (d i)) z := by
  let := Fintype.ofInjective d d.injective
  let v := fun l => g.appLE U.1 V.1 h (t l)
  have hv := etale_restrict s g U V h t ht
  have he (i : {y : X // y ∈ U.1 ∧ D.val y ≠ 0}) :
      Scheme.ord (frameFunctions V v (d i)) z = if g z = i.val then 1 else 0 := by
    rw [coordinateOrd (g ≫ s) V v hv z hz hz1]
    have iff : z ∈ Y.zeroLocus {v (d i)} ↔ g z = i.val := by
      rw [zero_restrict g _ _ h _ _ hz, ← hd i _ (h hz)]
      refine ⟨fun hmem => ?_, fun e => e.symm ▸ subset_closure rfl⟩
      have hle : g z ≤ i.val := specializes_iff_mem_closure.mpr hmem
      have h1 : coheight i.val = 1 := D.property i.property.2
      have h2 : coheight (g z) = 1 := (coheight_eq_of_isOpenImmersion g).trans hz1
      by_contra hn
      have hh : g z < i.val := ⟨hle,fun h => hn (Specializes.antisymm h hle).eq⟩
      have hlt := coheight_strictAnti hh (by rw [h1]; simp)
      rw [h1,h2] at hlt
      exact lt_irrefl _ hlt
    simp only [iff]
  change D.val (g z) = ∑ i, localWeight g D U V i * (Scheme.ord (frameFunctions V v (d i)) z : ℚ)
  by_cases hn : D.val (g z) = 0
  · rw [hn]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : g z ≠ i.val := fun e => i.property.2 (e ▸ hn)
    simp [he,hne]
  · let i : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} := ⟨g z,h hz,hn⟩
    rw [Finset.sum_eq_single i]
    · have hm : g z ∈ g ''ᵁ V.1 := ⟨z,hz,rfl⟩
      simp [he,localWeight,i,hm]
    · intro j _ hj
      have hne : g z ≠ j.val := fun e => hj (Subtype.ext e.symm)
      simp [he,hne]
    · simp
end BoundaryRestriction

theorem weight_restrict {k : Type u} [Field k] (s : X ⟶ Spec (.of k))
    (I : X.IdealSheafData) [IrreducibleSpace (Z I)] (D : QDiv X)
    {n c : ℕ} (U : X.affineOpens) (t : Fin n → Γ(X,U.1)) (j : Fin c ↪ Fin n)
    (het : EtaleFrame s U t)
    (hgen : I.ideal U = Ideal.span (Set.range fun a => t (j a)))
    (b : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n)
    (hb : ∀ y, ∀ x ∈ U.1, x ∈ closure ({y.val} : Set X) ↔ x ∈ X.zeroLocus {t (b y)})
    (g : Y ⟶ X) [IsOpenImmersion g] (W : Y.affineOpens)
    (z : Y) (hz : z ∈ W.1) (hu : g z ∈ U.1) (hZ : g z ∈ I.support) :
    letI := Fintype.ofInjective b b.injective
    boundaryWeight I D = ∑ y, if b y ∈ Set.range j then localWeight g D U W y else 0 := by
  let := Fintype.ofInjective b b.injective
  have hU := ((center_generic I).specializes hZ).mem_open U.1.isOpen hu
  rw [weight_on_chart I hU b hb]
  apply Finset.sum_congr rfl
  intro y _
  have hco := coordinate_at_generic s I U hU t j het hgen (b y)
  rw [hco]
  split
  · rename_i h
    have hy := (contains_center I y.val).mpr ((hb y _ hU).mpr (hco.mpr h)) hZ
    have hm : y.val ∈ g ''ᵁ W.1 :=
      (specializes_iff_mem_closure.mpr hy).mem_open (g ''ᵁ W.1).isOpen ⟨z,hz,rfl⟩
    exact (ite_eq_left hm).symm
  · rfl

theorem clopen_le {U V : X.Opens} [IsIntegral U.toScheme] (hc : IsClosed (V : Set X))
    (x : X) (hu : x ∈ U) (hv : x ∈ V) : U ≤ V := by
  have h : IsClopen (U.ι ⁻¹' (V : Set X)) :=
    ⟨hc.preimage U.ι.continuous,V.isOpen.preimage U.ι.continuous⟩
  have e := h.eq_univ ⟨⟨x,hu⟩,hv⟩
  intro y hy
  exact (show (⟨y,hy⟩ : U.toScheme) ∈ U.ι ⁻¹' (V : Set X) by rw [e]; trivial)

theorem exceptional_mem (I : X.IdealSheafData) (x : B I) (h : π I x ∈ I.support)
    (V : (B I).affineOpens) (r : Γ(B I,V.1)) (he : (exceptionalIdeal I).ideal V = Ideal.span {r}) :
    x ∈ (B I).zeroLocus {r} := by
  have hx : x ∈ (exceptionalIdeal I).support := by
    change x ∈ (I.comap (π I)).support
    rw [Scheme.IdealSheafData.support_comap]
    exact h
  have hz := Scheme.IdealSheafData.mem_support_iff.mp hx V
  rw [he,Scheme.mem_zeroLocus_iff] at hz
  rw [Scheme.mem_zeroLocus_iff]
  exact fun a ha => hz a (Ideal.subset_span ha)

theorem affine_near (x : X) (U : X.Opens) (hx : x ∈ U) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ U := by
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨⟨V,hV⟩,hxV,hVU⟩

theorem restrict_substitution {A C : Scheme.{u}} [IsIntegral A] [IsIntegral C]
    (f : C ⟶ A) [IsDominant f] (g : A ⟶ X) (p : Y ⟶ X)
    (l : C ⟶ Y) (he : f ≫ g = l ≫ p) (U : X.affineOpens) (V : Y.affineOpens)
    (W : A.affineOpens) (T : C.affineOpens) [Nonempty W.1] [Nonempty T.1]
    (h₁ : W.1 ≤ g ⁻¹ᵁ U.1) (h₂ : T.1 ≤ f ⁻¹ᵁ W.1)
    (h₃ : V.1 ≤ p ⁻¹ᵁ U.1) (h₄ : T.1 ≤ l ⁻¹ᵁ V.1)
    {n c : ℕ} (t : Fin n → Γ(X,U.1)) (v : Fin n → Γ(Y,V.1))
    (j : Fin c ↪ Fin n) (a : Fin c)
    (hsub : ∀ i, p.appLE U.1 V.1 h₃ (t i) =
      if i ∈ Set.range j ∧ i ≠ j a then v (j a) * v i else v i) :
    let t' := fun i => g.appLE U.1 W.1 h₁ (t i)
    let v' := fun i => l.appLE V.1 T.1 h₄ (v i)
    ∀ i, functionFieldPullback f (frameFunctions W t' i) =
      if i ∈ Set.range j ∧ i ≠ j a then frameFunctions T v' (j a) * frameFunctions T v' i
      else frameFunctions T v' i := by
  intro t' v' i
  unfold frameFunctions t' v'
  rw [field_appLE f W.1 T.1 h₂, app_square f g p l he _ _ _ _ h₁ h₂ h₃ h₄, hsub]
  split
  · rw [map_mul,map_mul]
  · rfl

set_option maxHeartbeats 600000 in
theorem onComponent {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [Smooth s]
    (I : X.IdealSheafData) [IrreducibleSpace (Z I)] (D : QDiv X)
    (c : ℕ) (hc : 2 ≤ c) (hd : CoordinateCrossings s D I c)
    {A C : Scheme.{u}} [IsIntegral A] [IsLocallyNoetherian A]
    [IsIntegral C] [IsLocallyNoetherian C]
    (f : C ⟶ A) [IsDominant f] (g : A ⟶ X) [IsOpenImmersion g]
    (l : C ⟶ B I) [IsOpenImmersion l] (he : f ≫ g = l ≫ π I)
    (K H : QDiv A) (L P : QDiv C) (hKL : CompatibleCanonical (g ≫ s) f K L)
    (hp : IsQPullback f H P) (hH : ∀ z, H.val z = K.val z + D.val (g z))
    (x : C) (hx : coheight x = 1) (hZ : π I (l x) ∈ I.support) :
    L.val x = P.val x + ((c : ℚ) - 1 - boundaryWeight I D) := by
  obtain ⟨U,n,t,j,hu,ht,⟨d,hb⟩,hgen⟩ := hd.2 _ hZ
  obtain ⟨V,hv,_,hVU,a,v,het,hE,hsub⟩ := adaptedChart s I U t j ht hgen ⊤ (l x) trivial hu
  have hz : g (f x) = π I (l x) := congrArg (fun m : C ⟶ X => m x) he
  have hu' : g (f x) ∈ U.1 := hz.symm ▸ hu
  obtain ⟨W,hw,hW⟩ := affine_near (f x) (g ⁻¹ᵁ U.1) hu'
  obtain ⟨T,hxT,hT⟩ := affine_near x ((f ⁻¹ᵁ W.1) ⊓ (l ⁻¹ᵁ V.1)) ⟨hw,hv⟩
  have hTW := hT.trans inf_le_left
  have hTV := hT.trans inf_le_right
  have : Nonempty W.1 := ⟨⟨_,hw⟩⟩
  have : Nonempty T.1 := ⟨⟨_,hxT⟩⟩
  let := Fintype.ofInjective d d.injective
  let t' := fun i => g.appLE U.1 W.1 hW (t i)
  let v' := fun i => l.appLE V.1 T.1 hTV (v i)
  have hv' : EtaleFrame (f ≫ g ≫ s) T v' := by
    rw [← Category.assoc,he,Category.assoc]
    exact etale_restrict (π I ≫ s) l V T hTV v het
  have ha : x ∈ C.zeroLocus {v' (j a)} :=
    (zero_restrict l _ _ hTV _ x hxT).mpr (exceptional_mem I _ hZ V _ hE)
  have hZ' : g (f x) ∈ I.support := hz.symm ▸ hZ
  rw [weight_restrict s I D U t j ht hgen d hb g W (f x) hw hu' hZ']
  refine localDiscrepancy (g ≫ s) f hc K H L P hKL hp x hx W hw t'
    (etale_restrict s g U W hW t ht) T hxT v' hv' j a ha
    (restrict_substitution f g (π I) l he U V W T hW hTW hVU hTV t v j a hsub)
    (localWeight g D U W) d ?_ (visible g D U t d hb W hW)
  intro z hzw hz1
  rw [hH]
  exact congrArg (K.val z + ·) (boundaryLocal s g D U t d hb W hW ht z hzw hz1)

theorem discrepancy : Specs.GeoVolumeTwo.BIR02.discrepancy.{u} := by
  intro k _ _ _ X s _ I _ _ c hc _ D K T L P hd ht hl hp x hx
  split
  · rename_i h
    have hT := strict_over_center ht x (show π I x ∉ I.support.compl from fun hn => hn h)
    rw [hT,add_zero]
    obtain ⟨U,hu,cu,iu,nu,iv,nv,dom,A,B',hA,hB,hKL⟩ := hl (π I x)
    obtain ⟨W,hw,cw,iw,nw,ij,nj,dom',H,Q,hH,hQ,hP⟩ := hp (π I x)
    have e : U = W := le_antisymm (clopen_le cw _ hu hw) (clopen_le cu _ hw hu)
    subst W
    let y : (π I ⁻¹ᵁ U).toScheme := ⟨x,hu⟩
    have hy : coheight y = 1 := (coheight_eq_of_isOpenImmersion (π I ⁻¹ᵁ U).ι).symm.trans hx
    have hsum (z : U.toScheme) : H.val z = A.val z + D.val (U.ι z) := by
      rw [hH,hA]
      rfl
    have eq := onComponent s I D c hc hd (π I ∣_ U) U.ι (π I ⁻¹ᵁ U).ι
      (morphismRestrict_ι (π I) U) A H B' Q hKL hP hsum y hy h
    rw [hB,hQ] at eq
    exact eq
  · rename_i h
    rw [add_zero]
    exact unchanged (π I) s I.support.compl D K T L P ht hl hp x hx h

end GeoVolumeTwo.BIR02
