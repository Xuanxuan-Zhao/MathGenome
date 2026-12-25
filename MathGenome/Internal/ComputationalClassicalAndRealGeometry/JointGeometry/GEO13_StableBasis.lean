import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableBasis
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Module.ZMod

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMRing
noncomputable section

open CategoryTheory
open Specs.JointGeometry.GEO13 (AdmissibleSequence excess paddedEntry weight)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.Spectra.Specs
open JointGeometry.EM.Specs
open JointGeometry.EMRing.Specs (Generators iteratedSquare generator)
open JointGeometry.TransgressiveBasis.Specs (Grade Total)
open JointGeometry.Transgression.Specs (ordinaryToReduced)

namespace JointGeometry.StableBasis

open JointGeometry.StableBasis.Specs
open scoped DirectSum

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem exponent_in_small_degree {ι : Type} (w : ι → ℕ) {n d : ℕ}
    (hw : ∀ i, n ≤ w i) (hd : 0 < d) (hsmall : d < 2*n)
    (m : ι →₀ ℕ) (hm : m.weight w = d) :
    ∃ i, m = Finsupp.single i 1 ∧ w i = d := by
  classical
  have hnz : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hnz
  have hni := Finsupp.mem_support_iff.mp hi
  have h := Finsupp.weight_sub_single_add (w := w) hni
  have hzero : m - Finsupp.single i 1 = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hj' := Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hj)
    have := hw i
    have := hw j
    omega
  have he : m = Finsupp.single i 1 := by
    have hc := Finsupp.sub_add_single_one_cancel hni
    rwa [hzero, zero_add, eq_comm] at hc
  exact ⟨i, he, by simpa [he, Finsupp.weight_single] using hm⟩

private theorem monomial_image {ι : Type} {X : TopCat.{0}}
    (w : ι → ℕ) (x : ∀ i, Grade X (w i))
    (e : MvPolynomial ι F₂ ≃ₐ[F₂] Total X)
    (he : ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade X) (w i) (x i))
    (m : ι →₀ ℕ) (a : F₂) :
    ∃ y, e (MvPolynomial.monomial m a) = DirectSum.of (Grade X) (m.weight w) y := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [map_zero]
    exact ⟨_, (e.commutes a).trans (DirectSum.algebraMap_apply _ _ a)⟩
  | single_add i k m hi hk ih =>
    obtain ⟨z, hz⟩ := ih
    rw [add_comm, MvPolynomial.monomial_add_single, map_add, Finsupp.weight_single,
      map_mul, hz, map_pow, he]
    have hp : ∀ t : ℕ, ∃ y, (DirectSum.of (Grade X) (w i) (x i)) ^ t =
        DirectSum.of (Grade X) (t • w i) y := by
      intro t
      induction t with
      | zero =>
        rw [pow_zero, show (0 : ℕ) • w i = 0 from Nat.zero_mul _]
        exact ⟨_, (DirectSum.of_zero_one (Grade X)).symm⟩
      | succ t ht =>
        obtain ⟨b, hb⟩ := ht
        rw [pow_succ, hb, DirectSum.of_mul_of, succ_nsmul]
        exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hp k
    rw [hb, DirectSum.of_mul_of]
    exact ⟨_, rfl⟩

private def inDegree {ι : Type} {X : TopCat.{0}} (w : ι → ℕ)
    (x : ∀ i, Grade X (w i)) {d : ℕ} (i : {i // w i = d}) : Grade X d :=
  i.property ▸ x i.val

private theorem polynomial_degree_basis {ι : Type} {X : TopCat.{0}} (w : ι → ℕ)
    (x : ∀ i, Grade X (w i)) (e : MvPolynomial ι F₂ ≃ₐ[F₂] Total X)
    (he : ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade X) (w i) (x i))
    {n d : ℕ} (hw : ∀ i, n ≤ w i) (hd : 0 < d) (hsmall : d < 2*n) :
    ∃ b : Module.Basis {i // w i = d} F₂ (Grade X d), ∀ i, b i = inDegree w x i := by
  classical
  have heq (i : {i // w i = d}) :
      DirectSum.of (Grade X) d (inDegree w x i) = e (MvPolynomial.X i.val) := by
    rw [he]
    rcases i with ⟨i, hi⟩
    subst d
    rfl
  have hl : LinearIndependent F₂ (inDegree w x (d := d)) := by
    apply LinearIndependent.of_comp (DirectSum.lof F₂ ℕ (Grade X) d)
    simp only [Function.comp_def, DirectSum.lof_eq_of, heq]
    exact ((MvPolynomial.linearIndependent_X (σ := ι) (R := F₂)).map'
      e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective)).comp _ Subtype.val_injective
  let P := Submodule.span F₂ (Set.range (inDegree w x (d := d)))
  have hs : P = ⊤ := by
    apply top_unique
    intro a _
    let p := e.symm (DirectSum.of (Grade X) d a)
    let L := (DirectSum.component F₂ ℕ (Grade X) d).comp e.toLinearEquiv.toLinearMap
    have hL : L p = a := by
      change DirectSum.component F₂ ℕ (Grade X) d
        (e (e.symm (DirectSum.of (Grade X) d a))) = a
      rw [AlgEquiv.apply_symm_apply]
      exact DirectSum.of_eq_same d a
    rw [← hL, p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro m hm
    by_cases hdeg : m.weight w = d
    · obtain ⟨i, rfl, hi⟩ := exponent_in_small_degree w hw hd hsmall m hdeg
      have hh : MvPolynomial.monomial (Finsupp.single i 1)
          (p.coeff (Finsupp.single i 1)) = (p.coeff (Finsupp.single i 1)) • MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hh, map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨⟨i, hi⟩, ?_⟩
      change inDegree w x ⟨i, hi⟩ =
        DirectSum.component F₂ ℕ (Grade X) d (e (MvPolynomial.X i))
      rw [← heq ⟨i, hi⟩]
      exact (DirectSum.of_eq_same d _).symm
    · obtain ⟨y, hy⟩ := monomial_image w x e he m (p.coeff m)
      change DirectSum.component F₂ ℕ (Grade X) d (e (MvPolynomial.monomial m (p.coeff m))) ∈ P
      rw [hy]
      change DirectSum.of (Grade X) (m.weight w) y d ∈ P
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdeg)]
      exact P.zero_mem
  exact ⟨Module.Basis.mk hl (ge_of_eq hs), Module.Basis.mk_apply _ _⟩

open private absComparison_square from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan

private theorem compare_iterates {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (X : TopCat.{0}) (n : ℕ) (a : Grade X n) (I : List ℕ) :
    ordinaryToReduced X ((n + I.sum : ℕ) : ℤ) (iteratedSquare A X n a I) =
      iterate U X n (ordinaryToReduced X n a) I := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    simp only [iteratedSquare, iterate]
    let p := n + I.sum
    let k := n + (j :: I).sum
    have h : p + j = k := by simp [p, k]; omega
    have hcast (b : Grade X (p+j)) :
        ordinaryToReduced X (k : ℤ)
          (cast (congrArg (Grade X) h) b) =
        cast (congrArg (fun i : ℕ => (reducedHC F₂ X (i : ℤ) : Type)) h)
          (ordinaryToReduced X ((p+j : ℕ) : ℤ) b) := by
      generalize p+j = v at b h
      generalize k = v' at h ⊢
      subst v'
      rfl
    refine (hcast _).trans ?_
    exact congrArg (cast (congrArg (fun i : ℕ => (reducedHC F₂ X (i : ℤ) : Type)) h))
      ((absComparison_square laws X p j _).symm.trans
        (congrArg (U X p j) ih))

private def regradeReduced (X : TopCat.{0}) {v v' : ℤ} (h : v = v') :
    reducedHC F₂ X v ≃ₗ[F₂] reducedHC F₂ X v' := by
  subst v'
  exact LinearEquiv.refl _ _

private theorem regradeReduced_apply (X : TopCat.{0}) {v v' : ℤ} (h : v = v')
    (x : reducedHC F₂ X v) :
    regradeReduced X h x =
      cast (congrArg (fun k => (reducedHC F₂ X k : Type)) h) x := by
  subst v'
  rfl

private theorem excess_le_weight (I : AdmissibleSequence) : excess I ≤ weight I := by
  rcases I with ⟨_ | ⟨j, I⟩, h⟩
  · simp [excess, weight, paddedEntry]
  · change paddedEntry (j :: I) 0 - (j :: I).tail.sum ≤ (j :: I).sum
    simp only [paddedEntry, List.getD_cons_zero, List.tail_cons, List.sum_cons]
    omega

/-- The polynomial presentation supplies the stable-range basis of each stage. -/
theorem stageBasis_conditional
    (polynomial : EMRing.Specs.Expected.polynomialPresentation) : Specs.Expected.stageBasis := by
  intro D T A R U hT haw laws n q hnq
  have hn : 1 ≤ n := by omega
  obtain ⟨_, _, a, e, ha, he⟩ := polynomial D.K D.universal D.sigma D.suspensionIso
    D.homotopyGroups D.represents D.normalized
    (fun k => ⟨D.loopEquiv k, D.universalSuspension k⟩) T A R U hT haw laws n hn
  let w (I : Generators n) := n + weight I.val
  let x (I : Generators n) : Grade (D.K n).space (w I) :=
    iteratedSquare A _ n a I.val.val
  obtain ⟨b, hb⟩ := polynomial_degree_basis w x e he (d := n+q)
    (fun _ => Nat.le_add_right ..) (by omega) (by omega)
  let E : Index q ≃ {i : Generators n // w i = n+q} :=
    { toFun := fun i => ⟨⟨i.val, (excess_le_weight i.val).trans_lt (by rw [i.property]; exact hnq)⟩,
        congrArg (n + ·) i.property⟩
      invFun := fun i => ⟨i.val.val, Nat.add_left_cancel i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let v : Grade (D.K n).space (n+q) ≃ₗ[F₂] reducedHC F₂ (D.K n).space ((n+q : ℕ) : ℤ) :=
    (P202.AlexanderDuality.positiveReducedCohomologyIso F₂
    (D.K n).space (n+q) (by omega)).toLinearEquiv
  let v' : Grade (D.K n).space (n+q) ≃ₗ[F₂] Stage D n q :=
    v.trans (regradeReduced (D.K n).space (Nat.cast_add n q))
  refine ⟨(b.reindex E.symm).map v', ?_⟩
  intro I
  simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm, hb]
  have hc (k k' : ℕ) (h : k = k') (z : Grade (D.K n).space k) :
      ordinaryToReduced (D.K n).space (k' : ℤ) (h ▸ z) =
        regradeReduced (D.K n).space (congrArg Nat.cast h)
          (ordinaryToReduced (D.K n).space (k : ℤ) z) := by subst k'; rfl
  have hv (z : Grade (D.K n).space (n+q)) :
      v z = ordinaryToReduced (D.K n).space ((n+q : ℕ) : ℤ) z := rfl
  change regradeReduced _ (Nat.cast_add n q) (v (inDegree w x (E I))) = _
  rw [hv]
  refine (congrArg (regradeReduced (D.K n).space (Nat.cast_add n q))
    (hc _ _ (E I).property (x (E I).val))).trans ?_
  change regradeReduced _ _ (regradeReduced _ _
      (ordinaryToReduced (D.K n).space ((n + I.val.val.sum : ℕ) : ℤ)
        (iteratedSquare A _ n a I.val.val))) = _
  rw [compare_iterates laws, ha]
  let z := iterate U (D.K n).space n (D.universal n) I.val.val
  have hh (h₁ : ((n + I.val.val.sum : ℕ) : ℤ) = ((n + q : ℕ) : ℤ))
      (h₂ : ((n + q : ℕ) : ℤ) = (n : ℤ) + q) :
      regradeReduced (D.K n).space h₂ (regradeReduced (D.K n).space h₁ z) =
        cast (congrArg (fun k => (reducedHC F₂ (D.K n).space k : Type)) (h₁.trans h₂)) z := by
    rw [regradeReduced_apply, regradeReduced_apply, cast_cast]
  exact hh _ _

private theorem polynomial_below_generators {ι : Type} {X : TopCat.{0}} (w : ι → ℕ)
    (x : ∀ i, Grade X (w i)) (e : MvPolynomial ι F₂ ≃ₐ[F₂] Total X)
    (he : ∀ i, e (MvPolynomial.X i) = DirectSum.of (Grade X) (w i) (x i))
    {d : ℕ} (hd : 0 < d) (hw : ∀ i, d < w i) : Subsingleton (Grade X d) := by
  classical
  suffices hz : ∀ a : Grade X d, a = 0 from ⟨fun a b => (hz a).trans (hz b).symm⟩
  intro a
  let p := e.symm (DirectSum.of (Grade X) d a)
  let L := (DirectSum.component F₂ ℕ (Grade X) d).comp e.toLinearEquiv.toLinearMap
  have hL : L p = a := by
    change DirectSum.component F₂ ℕ (Grade X) d
      (e (e.symm (DirectSum.of (Grade X) d a))) = a
    rw [AlgEquiv.apply_symm_apply]
    exact DirectSum.of_eq_same d a
  rw [← hL, p.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hdeg : d ≠ m.weight w := by
    intro h
    by_cases hz : m = 0
    · subst m
      exact (Nat.ne_of_gt hd) (by simpa using h)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hle := Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)
    exact (not_lt_of_ge (h ▸ hle)) (hw i)
  obtain ⟨y, hy⟩ := monomial_image w x e he m (p.coeff m)
  change DirectSum.component F₂ ℕ (Grade X) d (e (MvPolynomial.monomial m (p.coeff m))) = 0
  rw [hy]
  exact DirectSum.of_eq_of_ne _ _ _ hdeg

private theorem reduced_zero_of_connected (D : Family.{0}) (n : ℕ) (hn : 0 < n) :
    Subsingleton (reducedHC F₂ (D.K n).space 0) := by
  let := (D.homotopyGroups n).2.2.1 hn
  obtain ⟨h, _⟩ := (D.homotopyGroups 0).2.2.2 rfl
  obtain ⟨e, _⟩ := D.represents 0 (D.K n)
  have heq (f : BasedMap (D.K n).toBasedSpace (D.K 0).toBasedSpace) :
      f = BasedMap.const _ _ := by
    apply BasedMap.ext
    intro x
    have : DiscreteTopology EMSpaces.Specs.discreteCoefficients.{0} := ⟨rfl⟩
    have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (D.K n).toBasedSpace)
      (h.continuous.comp f.hom.continuous) (x := x) (y := (D.K n).point)
    exact (h.injective hc).trans f.point_eq
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    congr 1
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g => rw [heq f, heq g]⟩

set_option maxHeartbeats 800000 in
/-- In negative operation degree, the reduced stage groups are trivial at every
positive level. This includes stage cohomology degree zero by connectedness. -/
theorem negativeStage
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (D : Family.{0}) (n : ℕ) (q : ℤ) (hn : 0 < n) (hq : q < 0) :
    Subsingleton (Stage D n q) := by
  by_cases hneg : (n : ℤ) + q < 0
  · let : Nonempty (D.K n).space := ⟨(D.K n).point⟩
    exact ModuleCat.isZero_iff_subsingleton.mp
      (P202.AlexanderDuality.reducedCohomology_negative F₂ (D.K n).space _ hneg)
  by_cases hzero : (n : ℤ) + q = 0
  · change Subsingleton (reducedHC F₂ (D.K n).space ((n : ℤ)+q))
    rw [hzero]
    exact reduced_zero_of_connected D n hn
  obtain ⟨T, A, R, U, hT, haw, laws⟩ := JointGeometry.Squares.squares.{0}
  obtain ⟨_, _, a, e, _, he⟩ := polynomial D.K D.universal D.sigma D.suspensionIso
    D.homotopyGroups D.represents D.normalized
    (fun k => ⟨D.loopEquiv k, D.universalSuspension k⟩) T A R U hT haw laws n hn
  let d := ((n : ℤ) + q).toNat
  have hd : (d : ℤ) = (n : ℤ) + q := Int.toNat_of_nonneg (by omega)
  have hdpos : 0 < d := by omega
  let w (I : Generators n) := n + weight I.val
  let x (I : Generators n) : Grade (D.K n).space (w I) :=
    iteratedSquare A _ n a I.val.val
  have hs : Subsingleton (Grade (D.K n).space d) :=
    polynomial_below_generators w x e he hdpos (fun I => by dsimp [w]; omega)
  let v : Grade (D.K n).space d ≃ₗ[F₂] reducedHC F₂ (D.K n).space (d : ℤ) :=
    (P202.AlexanderDuality.positiveReducedCohomologyIso F₂
      (D.K n).space d hdpos).toLinearEquiv
  let v' : Grade (D.K n).space d ≃ₗ[F₂] Stage D n q :=
    v.trans (regradeReduced (D.K n).space hd)
  exact v'.symm.injective.subsingleton

/-- Transport the ordinary comparison to coherent shifted morphisms, preserving
the normalization on strict representatives. -/
theorem normalizedComparison (ordinary : EM.Specs.Expected.ordinaryComparison.{u})
    (S : ShiftModel.{u}) (D : Family.{u}) :
    ∃ c : ShiftedComparison S D, Normalized c := by
  obtain ⟨e, he, _⟩ := ordinary D
  exact ⟨fun X q => (shiftedClassEquiv S D _ q).symm.trans (e X q),
    fun X n f => (congrArg (e X n) (Equiv.symm_apply_apply _ _)).trans (he X n f)⟩


theorem negativeTransition
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (D : Family.{0}) (n : ℕ) (q : ℤ) (hn : 0 < n) (hq : q < 0) :
    IsIso (transition D n q) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have := negativeStage polynomial D n q hn hq
  have := negativeStage polynomial D (n + 1) q (by omega) hq
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem transitionIso_of_preservesMonomials
    (basis : Specs.Expected.stageBasis)
    (D : Family.{0}) (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0})
    (hT : HigherDiagonals.Specs.Coherent T) (haw : HigherDiagonals.Specs.IsAlexanderWhitney (T 0))
    (laws : Laws T A R U) (n q : ℕ) (hn : q < n)
    (h : ∀ I, transition D n q (stageMonomial D U (n+1) q I) = stageMonomial D U n q I) :
    IsIso (transition D n q) := by
  obtain ⟨b, hb⟩ := basis D T A R U hT haw laws n q hn
  obtain ⟨c, hc⟩ := basis D T A R U hT haw laws (n+1) q (by omega)
  let eqv := c.repr.trans b.repr.symm
  have heq : (transition D n q).hom = eqv.toLinearMap := by
    apply c.ext
    intro I
    exact (show (transition D n q) (c I) = eqv (c I) from
      (congrArg (transition D n q) (hc I)).trans ((h I).trans
        ((hb I).symm.trans (by simp [eqv]))))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (transition D n q).hom
  rw [heq]
  exact eqv.bijective


open JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs (reducedPairSequence)
open JointGeometry.SpaceCofibers.Specs.ConeGeometry (conePair)
open JointGeometry.SpaceCofibers.Specs.Foundations
open JointGeometry.Cartan.Specs (coneBaseMap coneToSuspensionPair pointPair)
open JointGeometry.SpaceCofibers.ConeGeometry (coneBaseHomeomorph)
open private pairExact from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizedSuspension_eq {U : ReducedFamily.{u}} (D : Family.{u})
    (s : JointGeometry.Cartan.Specs.Suspension U) :
    ∃ e : ∀ (X : BasedCW.{u}) (k : ℤ),
        reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k+1),
      (∀ X k, D.suspensionIso X k = e X k) ∧
      (∀ (X : BasedCW.{u}) (n j : ℕ) (a : reducedHC F₂ X.space n),
        U (suspension X.toBasedSpace).space (n+1) j ((e X n).hom a) =
          JointGeometry.Cartan.Specs.regrade (fun k => reducedHC F₂ (suspension X.toBasedSpace).space k)
            (show (n+j)+1 = (n+1)+j by omega) ((e X (n+j : ℕ)).hom (U X.space n j a))) := by
  obtain ⟨e, _, hpair, hsquare⟩ := s
  refine ⟨e, ?_, hsquare⟩
  intro X k
  let P := conePair X.toBasedSpace
  let Q := pointPair (suspension X.toBasedSpace)
  let h := pairExact F₂ P
  obtain ⟨f, b, hf, hb, hD⟩ := D.normalized X k
  obtain ⟨q, hq, hD⟩ := hD h
  obtain ⟨c, hc, he⟩ := hpair X k h
  have hf' : f = coneToSuspensionPair X.toBasedSpace := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.ext
    exact hf
  have hb' : b = coneBaseMap X.toBasedSpace := by
    ext x
    exact hb x
  subst f
  subst b
  have hcompare : c.hom = q.hom ≫ reducedPairCohomologyMap F₂
      (coneToSuspensionPair X.toBasedSpace) (k+1) := by
    apply (cancel_epi q.inv).mp
    have hc' : q.inv ≫ c.hom =
        reducedPairCohomologyMap F₂ (coneToSuspensionPair X.toBasedSpace) (k+1) :=
      (congrArg (fun a => a ≫ c.hom) hq.symm).trans hc
    exact hc'.trans (q.inv_hom_id_assoc _).symm
  have : T2Space X.toBasedSpace := X.hausdorff
  have hbiso : IsIso (coneBaseMap X.toBasedSpace) := by
    have hbiso' : coneBaseMap X.toBasedSpace =
        (TopCat.isoOfHomeo (coneBaseHomeomorph X.toBasedSpace)).hom := by
      ext x
      rfl
    rw [hbiso']
    infer_instance
  apply Iso.ext
  apply (cancel_mono c.hom).mp
  apply (cancel_epi ((reducedCohomologyFunctor F₂ k).map (coneBaseMap X.toBasedSpace).op)).mp
  exact (congrArg (fun a =>
    (reducedCohomologyFunctor F₂ k).map (coneBaseMap X.toBasedSpace).op ≫
      (D.suspensionIso X k).hom ≫ a) hcompare).trans (hD.trans he.symm)


private abbrev Regrade (X : TopCat.{0}) {i j : ℕ} (h : i = j) :
    reducedHC F₂ X i → reducedHC F₂ X j :=
  JointGeometry.Cartan.Specs.regrade (fun k => reducedHC F₂ X k) h

private theorem regrade_natural {X Y : TopCat.{0}} {g : ℕ → ℕ}
    (f : ∀ k : ℕ, reducedHC F₂ X k → reducedHC F₂ Y (g k))
    {i j : ℕ} (h : i = j) (x : reducedHC F₂ X i) :
    f j (Regrade X h x) = Regrade Y (congrArg g h) (f i x) := by
  subst j
  rfl

private theorem regrade_trans (X : TopCat.{0}) {i j k : ℕ} (h₁ : i = j) (h₂ : j = k)
    (x : reducedHC F₂ X i) :
    Regrade X h₂ (Regrade X h₁ x) = Regrade X (h₁.trans h₂) x := by
  subst k j
  rfl

open JointGeometry.SpaceCofibers.Specs (pullback)

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_iterate {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    (k : ℕ) (x : reducedHC F₂ Y.space k) (I : List ℕ) :
    pullback F₂ ((k + I.sum : ℕ) : ℤ) f (iterate U Y.space k x I) =
      iterate U X.space k (pullback F₂ k f x) I := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    let p := k + I.sum
    let s := k + (j :: I).sum
    let h : p+j = s := by simp [p, s]; omega
    change pullback F₂ (s : ℤ) f
        (Regrade Y.space h (U Y.space p j (iterate U Y.space k x I))) =
      Regrade X.space h (U X.space p j (iterate U X.space k (pullback F₂ k f x) I))
    calc
      _ = Regrade X.space h
          (pullback F₂ ((p+j : ℕ) : ℤ) f (U Y.space p j (iterate U Y.space k x I))) :=
        regrade_natural (g := id) (fun t y => pullback F₂ t f y) h _
      _ = _ := congrArg (Regrade X.space h)
        ((laws.reduced_natural (TopCat.ofHom f.hom) p j _).symm.trans (congrArg (U X.space p j) ih))

private def suspendedClass (D : Family.{0}) (X : BasedCW.{0}) (k : ℕ)
    (x : reducedHC F₂ X.space k) : reducedHC F₂ (suspension X.toBasedSpace).space (k+1 : ℕ) :=
  regradeReduced _ (Nat.cast_add_one k).symm ((D.suspensionIso X k).hom x)

set_option backward.isDefEq.respectTransparency false in
private theorem suspend_iterate (D : Family.{0}) {U : ReducedFamily.{0}}
    (h : ∀ (X : BasedCW.{0}) (n j : ℕ) (a : reducedHC F₂ X.space n),
      U (suspension X.toBasedSpace).space (n+1) j (suspendedClass D X n a) =
        Regrade _ (show (n+j)+1 = (n+1)+j by omega)
          (suspendedClass D X (n+j) (U X.space n j a)))
    (X : BasedCW.{0}) (k : ℕ) (x : reducedHC F₂ X.space k) (I : List ℕ) :
    iterate U (suspension X.toBasedSpace).space (k+1) (suspendedClass D X k x) I =
      Regrade _ (show (k + I.sum)+1 = (k+1)+I.sum by omega)
        (suspendedClass D X (k+I.sum) (iterate U X.space k x I)) := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    let Y := (suspension X.toBasedSpace).space
    let p := k + I.sum
    let b := (k+1) + I.sum
    let s := k + (j :: I).sum
    let t := (k+1) + (j :: I).sum
    let hp : p+1 = b := by dsimp [p,b]; omega
    let hs : p+j = s := by simp [p,s]; omega
    let ht : b+j = t := by simp [b,t]; omega
    let hst : s+1 = t := by dsimp [s,t]; omega
    let z := iterate U X.space k x I
    change Regrade Y ht (U Y b j (iterate U Y (k+1) (suspendedClass D X k x) I)) =
      Regrade Y hst (suspendedClass D X s (Regrade X.space hs (U X.space p j z)))
    have hi := congrArg (fun y => Regrade Y ht (U Y b j y)) ih
    refine hi.trans ?_
    have h₁ := regrade_natural (g := fun t => t+j) (fun t y => U Y t j y) hp
      (suspendedClass D X p z)
    have h₂ := regrade_natural (g := fun t => t+1) (suspendedClass D X) hs (U X.space p j z)
    rw [h₁, h X p j z, h₂, regrade_trans, regrade_trans, regrade_trans]


set_option backward.isDefEq.respectTransparency false in
private theorem suspendedClass_square (D : Family.{0}) {U : ReducedFamily.{0}}
    (s : Cartan.Specs.Suspension U)
    (X : BasedCW.{0}) (n j : ℕ) (a : reducedHC F₂ X.space n) :
    U (suspension X.toBasedSpace).space (n+1) j (suspendedClass D X n a) =
      Regrade _ (show (n+j)+1 = (n+1)+j by omega)
        (suspendedClass D X (n+j) (U X.space n j a)) := by
  obtain ⟨e, h, hs⟩ := normalizedSuspension_eq D s
  unfold suspendedClass
  rw [h, h]
  exact hs X n j a


private theorem eqToIso_apply_regrade (X : TopCat.{0}) {i j : ℤ} (h : i = j)
    (x : reducedHC F₂ X i) :
    (eqToIso (congrArg (reducedHC F₂ X) h)).hom x = regradeReduced X h x := by
  subst j
  simp
  rfl

private theorem regradeReduced_eq_regrade (X : TopCat.{0}) {i j : ℕ} (h : i = j)
    (x : reducedHC F₂ X i) :
    regradeReduced X (congrArg Nat.cast h) x = Regrade X h x := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private def stageIterate (D : Family.{0}) (U : ReducedFamily.{0}) (n : ℕ)
    (J : List ℕ) : Stage D n J.sum :=
  iterate U (D.K n).space n (D.universal n) J

private theorem transition_preserves_iterates {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (s : Cartan.Specs.Suspension U)
    (D : Family.{0}) (n : ℕ) (J : List ℕ) :
    transition D n J.sum (stageIterate D U (n+1) J) = stageIterate D U n J := by
  let X := (D.K n).toBasedSpace
  let Y := (D.K (n+1)).toBasedSpace
  let k := n + J.sum
  let l := (n+1) + J.sum
  let p : l = k+1 := by dsimp [l,k]; omega
  let a := iterate U X.space n (D.universal n) J
  let b := iterate U Y.space (n+1) (D.universal (n+1)) J
  have ha : pullback F₂ (n+1 : ℕ) (D.sigma n) (D.universal (n+1)) =
      suspendedClass D (D.K n) n (D.universal n) := D.universalSuspension n
  have h := (pullback_iterate laws (D.sigma n) (n+1) (D.universal (n+1)) J).trans
    ((congrArg (fun x => iterate U (suspension X).space (n+1) x J) ha).trans
      (suspend_iterate D (suspendedClass_square D s) (D.K n) n (D.universal n) J))
  have h' := congrArg (Regrade (suspension X).space p) h
  rw [regrade_trans] at h'
  change Regrade _ p (pullback F₂ l (D.sigma n) b) = (D.suspensionIso (D.K n) k).hom a at h'
  have hn := regrade_natural (g := id) (fun t x => pullback F₂ (t : ℤ) (D.sigma n) x) p b
  have h'' : pullback F₂ (k+1 : ℕ) (D.sigma n) (Regrade Y.space p b) =
      (D.suspensionIso (D.K n) k).hom a := hn.trans h'
  change transition D n (J.sum : ℤ) b = a
  unfold transition
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, eqToIso_apply_regrade]
  change (D.suspensionIso (D.K n) k).inv
    (pullback F₂ (k+1 : ℕ) (D.sigma n) (regradeReduced Y.space (congrArg Nat.cast p) b)) = a
  rw [regradeReduced_eq_regrade Y.space p b, h'']
  exact ((D.suspensionIso (D.K n) k).toLinearEquiv.symm_apply_apply a)

private theorem transition_preserves_monomials {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (laws : Laws T A R U) (s : Cartan.Specs.Suspension U)
    (D : Family.{0}) (n q : ℕ) (I : Index q) :
    transition D n q (stageMonomial D U (n+1) q I) = stageMonomial D U n q I := by
  rcases I with ⟨I, hI⟩
  change I.val.sum = q at hI
  subst q
  exact transition_preserves_iterates laws s D n I.val

/-- Both cohomology rows in the Milnor sequence stabilize in the source range. -/
theorem transitionIsomorphisms_conditional
    (polynomial : EMRing.Specs.Expected.polynomialPresentation) :
    Specs.Expected.transitionIsomorphisms := by
  intro D q n hn
  obtain ⟨T, A, R, U, hT, haw, laws⟩ := JointGeometry.Squares.squares.{0}
  let s := JointGeometry.Cartan.suspensionCompatibility T A R U hT haw laws
  have hi (r : ℤ) (hr : r ≤ q) : IsIso (transition D n r) := by
    by_cases h : r < 0
    · exact negativeTransition polynomial D n r (by omega) h
    let j := r.toNat
    have hj : (j : ℤ) = r := Int.toNat_of_nonneg (by omega)
    rw [← hj]
    exact transitionIso_of_preservesMonomials (stageBasis_conditional polynomial)
      D T A R U hT haw laws n j (by omega) (transition_preserves_monomials laws s D n j)
  exact ⟨hi q le_rfl, hi (q-1) (by omega)⟩

private theorem compatible_towers_eq {A : ℕ → Type*}
    {r : ∀ n, A (n+1) → A n}
    {x y : ∀ n, A n} (hx : ∀ n, r n (x (n+1)) = x n)
    (hy : ∀ n, r n (y (n+1)) = y n)
    (N : ℕ) (hinj : ∀ n, N ≤ n → Function.Injective (r n)) (h : x N = y N) :
    ∀ n, x n = y n := by
  have down : ∀ k, x (N-k) = y (N-k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      by_cases hk : k < N
      · have he : N-k = (N-(k+1))+1 := by omega
        rw [he] at ih
        rw [← hx (N-(k+1)), ← hy (N-(k+1)), ih]
      · convert ih using 2 <;> omega
  have up : ∀ k, x (N+k) = y (N+k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      apply hinj (N+k) (Nat.le_add_right ..)
      exact (hx (N+k)).trans (ih.trans (hy (N+k)).symm)
  intro n
  by_cases hn : n ≤ N
  · have he : N - (N-n) = n := by omega
    exact Eq.ndrec (motive := fun k => x k = y k) (down (N-n)) he
  · have he : N + (n-N) = n := by omega
    exact Eq.ndrec (motive := fun k => x k = y k) (up (n-N)) he

private theorem stageIterate_singleton (D : Family.{0}) (U : ReducedFamily.{0})
    (n j : ℕ) : stageIterate D U n [j] = U (D.K n).space n j (D.universal n) := by
  rfl

/-- A stable comparison lifts each reduced square to a map with the prescribed
action on every universal class. -/
private theorem realizeSquares
    (transitions : Specs.Expected.transitionIsomorphisms)
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (laws : Laws T A R U) (s : Cartan.Specs.Suspension U)
    (S : ShiftModel.{0}) (D : Family.{0}) (c : ShiftedComparison S D)
    (htrans : ∀ (q : ℤ) (n : ℕ) (a : HClass S D q),
      transition D n q (evaluate c (n+1) q a) = evaluate c n q a)
    (hb : ∀ (q : ℤ) (n : ℕ), max q 0 < n → Function.Bijective (evaluate c n q)) :
    ∃ sq : ∀ j : ℕ, HClass S D j,
      ∀ n j : ℕ, evaluate c n j (sq j) = U (D.K n).space n j (D.universal n) := by
  let a (j : ℕ) := Classical.choose ((hb j (j+1) (by omega)).2
    (stageIterate D U (j+1) [j]))
  have ha (j : ℕ) : evaluate c (j+1) j (a j) = stageIterate D U (j+1) [j] :=
    Classical.choose_spec ((hb j (j+1) (by omega)).2 (stageIterate D U (j+1) [j]))
  refine ⟨a, fun n j => ?_⟩
  rw [← stageIterate_singleton D U n j]
  apply compatible_towers_eq (r := fun n => transition D n j)
    (x := fun n => evaluate c n j (a j)) (y := fun n => stageIterate D U n [j])
    (fun n => htrans j n (a j)) (fun n => transition_preserves_iterates laws s D n [j])
    (j+1) (fun n hn => ?_) (ha j) n
  let : IsIso (transition D n j) := (transitions D j n (by omega)).1
  exact ((ConcreteCategory.isIso_iff_bijective (transition D n j)).mp inferInstance).1

private theorem comparison_unique_nat {S : ShiftModel.{0}} {D : Family.{0}}
    {c c' : ShiftedComparison S D} (hc : Normalized c) (hc' : Normalized c')
    (X : BasedCW.{0}) (n : ℕ) (x : ShiftedClass S D (convenientSuspensionSpectrum X) n) :
    c X n x = c' X n x := by
  obtain ⟨e, he⟩ := D.represents n X
  obtain ⟨z, hz⟩ := e.surjective (c X n x)
  obtain ⟨f, rfl⟩ := Quotient.exists_rep z
  have hf := (he f).symm.trans hz
  have hx := (c X n).injective ((hc X n f).trans hf)
  rw [← hx, hc, hc']

private theorem comparison_natural_nat
    (ordinary : EM.Specs.Expected.ordinaryComparison.{0})
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D} (hc : Normalized c)
    {X Y : BasedCW.{0}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (n : ℕ)
    (y : ShiftedClass S D (convenientSuspensionSpectrum Y) n) :
    c X n (stableLocalization.map (suspensionSpectrumMap f) ≫ y) = pullback F₂ n f (c Y n y) := by
  obtain ⟨e, he₀, he, _⟩ := ordinary D
  let c' : ShiftedComparison S D := fun X q => (shiftedClassEquiv S D _ q).symm.trans (e X q)
  have hc' : Normalized c' :=
    fun X n f => (congrArg (e X n) (Equiv.symm_apply_apply _ _)).trans (he₀ X n f)
  rw [comparison_unique_nat hc hc', comparison_unique_nat hc hc']
  let i := (S.comparison n (spectrum D)).inv
  change e X n ((stableLocalization.map (suspensionSpectrumMap f) ≫ y) ≫ i) =
    pullback F₂ n f (e Y n (y ≫ i))
  exact (congrArg (e X n) (Category.assoc (stableLocalization.map (suspensionSpectrumMap f)) y i)).trans
    (he f n (y ≫ i))

private theorem comparison_universal {S : ShiftModel.{0}} {D : Family.{0}}
    {c : ShiftedComparison S D} (hc : Normalized c) (n : ℕ) :
    c (D.K n) n (universalStable S D n) = D.universal n := by
  have h := hc (D.K n) n (BasedMap.id _)
  change c (D.K n) n (universalStable S D n) = _ at h
  change c (D.K n) n (universalStable S D n) =
    (reducedCohomologyFunctor F₂ n).map (𝟙 (Opposite.op (D.K n).space)) (D.universal n) at h
  exact h.trans (congrArg (fun (f : reducedHC F₂ (D.K n).space n ⟶ _) => f (D.universal n))
    ((reducedCohomologyFunctor F₂ n).map_id _))

private theorem shifted_comp_regrade
    {C : Type*} [Category C] [HasShift C ℤ] {X Y Z : C}
    {p q r : ℤ} (h : p+q = r) (a : ShiftedHom Y Z p) (x : ShiftedHom X Y q) :
    cast (congrArg (ShiftedHom X Z) h) (x.comp a rfl) = x.comp a h := by
  subst r
  rfl

private theorem shifted_comp_precomp
    {C : Type*} [Category C] [HasShift C ℤ] {X Y Z W : C}
    {p q r : ℤ} (h : p+q = r) (f : X ⟶ Y)
    (a : ShiftedHom Z W p) (x : ShiftedHom Y Z q) :
    ShiftedHom.comp (f ≫ x) a h = f ≫ x.comp a h := by
  simp [ShiftedHom.comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem square_on_classes
    (ordinary : EM.Specs.Expected.ordinaryComparison.{0})
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (laws : Laws T A R U)
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D}
    (hc : Normalized c) (sq : ∀ j : ℕ, HClass S D j)
    (hsq : ∀ n j : ℕ, evaluate c n j (sq j) = U (D.K n).space n j (D.universal n))
    (X : BasedCW.{0}) (n j : ℕ) (x : ShiftedClass S D (convenientSuspensionSpectrum X) n) :
    let := S.shift
    c X ((n+j : ℕ) : ℤ) (ShiftedHom.comp x (sq j) (by simp [Nat.cast_add, add_comm])) =
      U X.space n j (c X n x) := by
  letI := S.shift
  obtain ⟨e, he⟩ := D.represents n X
  obtain ⟨z, hz⟩ := e.surjective (c X n x)
  obtain ⟨f, rfl⟩ := Quotient.exists_rep z
  have hfx : pullback F₂ n f (D.universal n) = c X n x := (he f).symm.trans hz
  let g := stableLocalization.map (suspensionSpectrumMap f)
  have hgu : c X n (g ≫ universalStable S D n) = c X n x := by
    rw [comparison_natural_nat ordinary hc, comparison_universal hc, hfx]
  have hgu' := (c X n).injective hgu
  have hsq' : c (D.K n) ((n+j : ℕ) : ℤ)
      ((universalStable S D n).comp (sq j) (by simp [Nat.cast_add, add_comm])) =
        U (D.K n).space n j (D.universal n) := by
    have hh := hsq n j
    change c (D.K n) ((n+j : ℕ) : ℤ)
      (cast (congrArg (ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum (D.K n)))
        (stableLocalization.obj (spectrum D))) (show (j : ℤ)+n = ((n+j : ℕ) : ℤ) by omega))
          ((universalStable S D n).comp (sq j) rfl)) = _ at hh
    exact (congrArg (c (D.K n) _) (shifted_comp_regrade _ _ _)).symm.trans hh
  change c X ((n+j : ℕ) : ℤ) (ShiftedHom.comp x (sq j) _) = _
  conv_lhs => rw [← hgu', shifted_comp_precomp, comparison_natural_nat ordinary hc f, hsq']
  exact (laws.reduced_natural (TopCat.ofHom f.hom) n j _).symm.trans
    (congrArg (U X.space n j) hfx)

set_option backward.isDefEq.respectTransparency false in
private theorem monomial_on_classes
    (ordinary : EM.Specs.Expected.ordinaryComparison.{0})
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (laws : Laws T A R U)
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D}
    (hc : Normalized c) (sq : ∀ j : ℕ, HClass S D j)
    (hsq : ∀ n j : ℕ, evaluate c n j (sq j) = U (D.K n).space n j (D.universal n))
    (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
    (x : ShiftedClass S D (convenientSuspensionSpectrum X) n) :
    c X ((n+I.sum : ℕ) : ℤ)
      (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
        (by simp [Nat.cast_add, add_comm]))
        (operationAction S D (stableMonomial sq I) x)) =
      iterate U X.space n (c X n x) I := by
  letI := S.shift
  let L := stableLocalization.obj (convenientSuspensionSpectrum X)
  let H := stableLocalization.obj (spectrum D)
  have aux (I : List ℕ) :
      c X ((n+I.sum : ℕ) : ℤ)
        (x.comp (stableMonomial sq I) (by simp [Nat.cast_add, add_comm])) =
      iterate U X.space n (c X n x) I := by
    induction I with
    | nil =>
      change c X n (x.comp (ShiftedHom.mk₀ 0 rfl (𝟙 H)) (zero_add _)) = c X n x
      rw [ShiftedHom.comp_mk₀_id]
    | cons j I ih =>
      let k := n + I.sum
      let m := n + (j :: I).sum
      let a := stableMonomial sq I
      let h₁ : (I.sum : ℤ) + n = (k : ℤ) := by dsimp [k]; omega
      let h₂ : (j : ℤ) + I.sum = ((j :: I).sum : ℤ) := by simp
      let h₃ : (j : ℤ) + I.sum + n = (m : ℤ) := by simp [m]; omega
      let hk : k+j = m := by simp [k, m]; omega
      have he : stableMonomial sq (j :: I) = a.comp (sq j) h₂ :=
        shifted_comp_regrade h₂ (sq j) a
      change c X m (x.comp (stableMonomial sq (j :: I)) _) =
        Regrade X.space hk (U X.space k j (iterate U X.space n (c X n x) I))
      rw [he, ← ShiftedHom.comp_assoc x a (sq j) h₁ h₂ h₃]
      let y := x.comp a h₁
      have hregrade (i l : ℕ) (h : i = l) (z : ShiftedHom L H (i : ℤ)) :
          c X l (cast (congrArg (fun k : ℕ => ShiftedHom L H (k : ℤ)) h) z) =
          Regrade X.space h (c X i z) := by
        subst l
        rfl
      have hh : y.comp (sq j) (by dsimp [k, m]; omega) =
          cast (congrArg (fun k : ℕ => ShiftedHom L H (k : ℤ)) hk)
            (y.comp (sq j) (by omega)) := by
        have general (i l : ℕ) (h : i = l) (p : (j : ℤ) + k = i) :
            y.comp (sq j) (p.trans (congrArg Nat.cast h)) =
            cast (congrArg (fun k : ℕ => ShiftedHom L H (k : ℤ)) h) (y.comp (sq j) p) := by
          subst l
          rfl
        exact general (k+j) m hk (by omega)
      change c X m (y.comp (sq j) _) = _
      rw [hh, hregrade, square_on_classes ordinary laws hc sq hsq X k j y]
      exact congrArg (fun z => Regrade X.space hk (U X.space k j z)) ih
  exact (congrArg (c X ((n+I.sum : ℕ) : ℤ)) (shifted_comp_regrade _ _ _)).trans (aux I)

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_add_nat
    (ordinary : EM.Specs.Expected.ordinaryComparisonAdditive.{0})
    (P : Preadditive stableCategory.{0})
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D} (hc : Normalized c)
    (X : BasedCW.{0}) (n : ℕ) :
    let := P
    ∀ x y : ShiftedClass S D (convenientSuspensionSpectrum X) n,
      c X n (x+y) = c X n x + c X n y := by
  let := P
  change ∀ x y : ShiftedClass S D (convenientSuspensionSpectrum X) n, _
  intro x y
  obtain ⟨e, he, ha⟩ := ordinary D
  let c' : ShiftedComparison S D := fun X q => (shiftedClassEquiv S D _ q).symm.trans (e X q)
  have hc' : Normalized c' :=
    fun X n f => (congrArg (e X n) (Equiv.symm_apply_apply _ _)).trans (he.1 X n f)
  rw [comparison_unique_nat hc hc', comparison_unique_nat hc hc' X n x,
    comparison_unique_nat hc hc' X n y]
  let i := (S.comparison n (spectrum D)).inv
  change e X n ((x+y) ≫ i) = e X n (x ≫ i) + e X n (y ≫ i)
  exact (congrArg (e X n) (Preadditive.add_comp _ _ _ _ _ _)).trans (ha P X n (x ≫ i) (y ≫ i))

set_option backward.isDefEq.respectTransparency false in
private def evaluationAdd
    (ordinary : EM.Specs.Expected.ordinaryComparisonAdditive.{0})
    [P : Preadditive stableCategory.{0}]
    {S : ShiftModel.{0}} {D : Family.{0}}
    (hadd : let := S.shift; ∀ i : ℤ, (shiftFunctor stableCategory i).Additive)
    {c : ShiftedComparison S D} (hc : Normalized c) (n j : ℕ) :
    HClass S D j →+ Stage D n j := by
  letI := S.shift
  letI := hadd
  let f : HClass S D j → Stage D n j := evaluate c n j
  have hf (x y : HClass S D j) : f (x+y) = f x + f y := by
    let a := universalStable S D n
    let h : (j : ℤ) + n = ((n+j : ℕ) : ℤ) := by omega
    have he (b : HClass S D j) : f b = c (D.K n) ((n+j : ℕ) : ℤ) (a.comp b h) :=
      congrArg (c (D.K n) _) (shifted_comp_regrade h b a)
    rw [he, he, he, ShiftedHom.comp_add]
    exact comparison_add_nat ordinary P hc (D.K n) (n+j) _ _
  exact AddMonoidHom.mk' f hf

set_option backward.isDefEq.respectTransparency false in
private theorem monomial_evaluation
    (ordinary : EM.Specs.Expected.ordinaryComparison.{0})
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (laws : Laws T A R U)
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D}
    (hc : Normalized c) (sq : ∀ j : ℕ, HClass S D j)
    (hsq : ∀ n j : ℕ, evaluate c n j (sq j) = U (D.K n).space n j (D.universal n))
    (n q : ℕ) (I : Index q) :
    evaluate c n q (cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
        (stableMonomial sq I.val.val)) = stageMonomial D U n q I := by
  rcases I with ⟨I, hI⟩
  change I.val.sum = q at hI
  subst q
  have h := monomial_on_classes ordinary laws hc sq hsq (D.K n) n I.val (universalStable S D n)
  rw [comparison_universal hc] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem two_nsmul_shifted
    (ordinary : EM.Specs.Expected.ordinaryComparisonAdditive.{0})
    [P : Preadditive stableCategory.{0}]
    {S : ShiftModel.{0}} {D : Family.{0}}
    (hadd : let := S.shift; ∀ i : ℤ, (shiftFunctor stableCategory i).Additive)
    {c : ShiftedComparison S D} (hc : Normalized c)
    (hb : Function.Injective (evaluate c 1 0))
    (E : ConvenientSpectrum.{0}) (q : ℤ) (x : ShiftedClass S D E q) :
    (2 : ℕ) • x = 0 := by
  letI := S.shift
  letI := hadd
  let H := stableLocalization.obj (spectrum D)
  let ev := evaluationAdd ordinary hadd hc 1 0
  have hu : operationUnit S D + operationUnit S D = 0 := by
    apply hb
    change ev (_+_) = ev 0
    rw [map_add, map_zero, ← two_nsmul]
    rw [← Nat.cast_smul_eq_nsmul F₂]
    exact (congrArg (fun z : F₂ => z • ev (operationUnit S D)) (ZMod.natCast_self 2)).trans
      (zero_smul _ _)
  let ι := (shiftFunctorZero' stableCategory (0 : ℤ) rfl).app H
  have hi : (𝟙 H) + (𝟙 H) = 0 := by
    have he : operationUnit S D ≫ ι.hom = 𝟙 H := by
      change ((𝟙 H) ≫ ι.inv) ≫ ι.hom = _
      simp
    rw [← he, ← Preadditive.add_comp, hu, Limits.zero_comp]
  have hq : (𝟙 (H⟦q⟧)) + (𝟙 (H⟦q⟧)) = 0 := by
    let F := shiftFunctor stableCategory q
    exact (congrArg₂ (· + ·) (F.map_id H).symm (F.map_id H).symm).trans
      ((F.map_add (f := 𝟙 H) (g := 𝟙 H)).symm.trans ((congrArg (fun z : H ⟶ H => F.map z) hi).trans (F.map_zero _ _)))
  change (2 : ℕ) • (x : stableLocalization.obj E ⟶ H⟦q⟧) = 0
  calc
    (2 : ℕ) • x = x + x := two_nsmul x
    _ = x ≫ ((𝟙 (H⟦q⟧)) + (𝟙 (H⟦q⟧))) := by rw [Preadditive.comp_add, Category.comp_id]
    _ = 0 := by rw [hq, Limits.comp_zero]

set_option backward.isDefEq.respectTransparency false in
private def compositionLinear
    [P : Preadditive stableCategory.{0}]
    {S : ShiftModel.{0}} {D : Family.{0}}
    (hadd : let := S.shift; ∀ i : ℤ, (shiftFunctor stableCategory i).Additive)
    (V : ∀ E q, Module F₂ (ShiftedClass S D E q))
    (E : ConvenientSpectrum.{0}) (p q : ℤ) :
    letI := V (spectrum D) p
    letI := V E q
    letI := V E (p+q)
    HClass S D p →ₗ[F₂] ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p+q) := by
  letI := S.shift
  letI := hadd
  letI := V (spectrum D) p
  letI := V E q
  letI := V E (p+q)
  let f (a : HClass S D p) : ShiftedClass S D E q →ₗ[F₂] ShiftedClass S D E (p+q) :=
    (AddMonoidHom.mk' (operationAction S D a) (fun x y => by
      change (x+y).comp a rfl = x.comp a rfl + y.comp a rfl
      exact ShiftedHom.add_comp x y a rfl)).toZModLinearMap 2
  exact (AddMonoidHom.mk' f (fun a a' => LinearMap.ext fun x => by
    change x.comp (a+a') rfl = x.comp a rfl + x.comp a' rfl
    exact ShiftedHom.comp_add x a a' rfl)).toZModLinearMap 2

set_option backward.isDefEq.respectTransparency false in
/-- The telescope comparison and stage basis imply the basis of stable compositions.
The additive comparison identifies the module structure with the stable Hom sum. -/
theorem operationBasis_of_stableValue
    (stable : Specs.Expected.stableValue)
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (ordinary : EM.Specs.Expected.ordinaryComparisonAdditive.{0})
    (S : ShiftModel.{0}) (P : Preadditive stableCategory.{0})
    (hadd : let := P; let := S.shift; ∀ i : ℤ, (shiftFunctor stableCategory i).Additive) :
    Specs.Expected.operationBasis := by
  letI := P
  have naturalComparison : EM.Specs.Expected.ordinaryComparison.{0} :=
    fun D => let ⟨e, he, _⟩ := ordinary D; ⟨e, he⟩
  intro D T A R U hT haw laws
  obtain ⟨c, hc, htrans, hb, _⟩ := stable S D
  let s := JointGeometry.Cartan.suspensionCompatibility T A R U hT haw laws
  obtain ⟨sq, hsq⟩ := realizeSquares (transitionIsomorphisms_conditional polynomial) laws s S D c htrans hb
  let G (E : ConvenientSpectrum.{0}) (q : ℤ) : AddCommGroup (ShiftedClass S D E q) :=
    inferInstance
  let V (E : ConvenientSpectrum.{0}) (q : ℤ) : Module F₂ (ShiftedClass S D E q) :=
    AddCommGroup.zmodModule (two_nsmul_shifted ordinary hadd hc (hb 0 1 (by omega)).1 E q)
  refine ⟨S, c, G, V, sq, hc, ?_, monomial_on_classes naturalComparison laws hc sq hsq, ?_⟩
  · intro E p q
    exact ⟨compositionLinear hadd V E p q, fun _ _ => rfl⟩
  · intro q
    letI := V (spectrum D) q
    let n := q + 1
    obtain ⟨b, h⟩ := stageBasis_conditional polynomial D T A R U hT haw laws n q (by omega)
    let f := (evaluationAdd ordinary hadd hc n q).toZModLinearMap 2
    let e := LinearEquiv.ofBijective f (hb q n (by dsimp [n]; omega))
    refine ⟨b.map e.symm, fun I => e.injective ?_⟩
    change e (e.symm (b I)) = _
    rw [LinearEquiv.apply_symm_apply, h I]
    exact (monomial_evaluation naturalComparison laws hc sq hsq n q I).symm

section FreeStages

open JointGeometry.Telescope.Specs

private theorem forward_backward (E : Spectrum.{u}) :
    forwardShift (backwardShift E) = E := by
  cases E
  rfl

private theorem forward_shift (q : ℤ) (E : Spectrum.{u}) :
    forwardShift (shift q E) = shift (q+1) E := by
  cases q with
  | ofNat n =>
    change forwardShift (forwardShift^[n] E) = forwardShift^[n+1] E
    rw [Function.iterate_succ_apply']
  | negSucc n =>
    cases n with
    | zero => exact forward_backward E
    | succ n =>
      have h : Int.negSucc (n+1) + 1 = Int.negSucc n := rfl
      rw [h]
      change forwardShift (backwardShift^[n+1+1] E) = backwardShift^[n+1] E
      rw [Function.iterate_succ_apply', forward_backward]

private theorem shift_forward_iterate (n : ℕ) (q : ℤ) (E : Spectrum.{u}) :
    forwardShift^[n] (shift q E) = shift (q+n) E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, forward_shift, Nat.cast_succ, add_assoc]

private theorem freeAt_forward (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    forwardShift (freeAt X hX (n+1)).obj = (freeAt X hX n).obj :=
  forward_backward _

private theorem freeAt_forward_iterate (X : BasedSpace.{u}) (hX : IsCGWH X) (n : ℕ) :
    forwardShift^[n] (freeAt X hX n).obj = suspensionSpectrum X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, freeAt_forward, ih]

theorem spectrum_hasCWStages (D : Family.{u}) : HasCWStages (spectrum D).obj :=
  fun n => ⟨D.K n, Homeomorph.refl _, rfl⟩

private def positivePower (S : ShiftModel.{u}) : ℕ → ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u}
  | 0 => 𝟭 _
  | n+1 => S.positive ⋙ positivePower S n

private theorem positivePower_obj (S : ShiftModel.{u}) (n : ℕ) (E : ConvenientSpectrum.{u}) :
    ((positivePower S n).obj E).obj = forwardShift^[n] E.obj := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    change ((positivePower S n).obj (S.positive.obj E)).obj = _
    rw [ih, S.positiveObj, Function.iterate_succ_apply]

private theorem positivePower_level (S : ShiftModel.{u}) (n k : ℕ)
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    HEq (((positivePower S n).map f).hom.level k) (f.hom.level (k+n)) := by
  induction n generalizing E F with
  | zero => rfl
  | succ n ih =>
    change HEq (((positivePower S n).map (S.positive.map f)).hom.level k) _
    exact (ih (S.positive.map f)).trans (S.positiveMap f (k+n))

private def positivePowerIso (S : ShiftModel.{u}) (n : ℕ) :
    let := S.shift
    positivePower S n ⋙ stableLocalization ≅
      stableLocalization ⋙ shiftFunctor stableCategory (n : ℤ) := by
  letI := S.shift
  change positivePower S n ⋙ stableLocalization ≅
    stableLocalization ⋙ shiftFunctor stableCategory (n : ℤ)
  induction n with
  | zero =>
    exact Functor.leftUnitor stableLocalization ≪≫ (Functor.rightUnitor stableLocalization).symm ≪≫
      Functor.isoWhiskerLeft stableLocalization (shiftFunctorZero stableCategory ℤ).symm
  | succ n ih =>
    exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S.positive ih ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.positiveIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft stableLocalization
        (shiftFunctorAdd' stableCategory 1 (n : ℤ) ((n+1 : ℕ) : ℤ) (by omega)).symm

private theorem positivePower_freeAt (S : ShiftModel.{u}) (X : BasedCW.{u}) (n : ℕ) :
    (positivePower S n).obj (freeAt X.toBasedSpace (basedCW_isCGWH X) n) =
      convenientSuspensionSpectrum X :=
  ObjectProperty.FullSubcategory.ext ((positivePower_obj S n _).trans (freeAt_forward_iterate _ _ _))

private theorem positivePower_shift (S : ShiftModel.{u}) (n : ℕ) (q : ℤ)
    (E : ConvenientSpectrum.{u}) :
    (positivePower S n).obj (convenientShift q E) = convenientShift (q+n) E :=
  ObjectProperty.FullSubcategory.ext ((positivePower_obj S n _).trans (shift_forward_iterate n q E.obj))

private def freeStageHomEquiv (S : ShiftModel.{u}) (X : BasedCW.{u}) (n : ℕ)
    (E F : ConvenientSpectrum.{u}) (hF : (positivePower S n).obj E = F) :
    stableMap (freeAt X.toBasedSpace (basedCW_isCGWH X) n) E ≃
      stableMap (convenientSuspensionSpectrum X) F := by
  letI := S.shift
  let T := shiftEquiv stableCategory (n : ℤ)
  let a := (positivePowerIso S n).app (freeAt X.toBasedSpace (basedCW_isCGWH X) n)
  let b := (positivePowerIso S n).app E
  let e := (eqToIso (congrArg stableLocalization.obj (positivePower_freeAt S X n))).symm ≪≫
    a
  let f := b.symm ≪≫ eqToIso (congrArg stableLocalization.obj hF)
  exact (T.fullyFaithfulFunctor.homEquiv.trans e.symm.homFromEquiv).trans f.homToEquiv

private theorem freeStageHomEquiv_strict (S : ShiftModel.{u}) (X : BasedCW.{u}) (n : ℕ)
    (E F : ConvenientSpectrum.{u}) (hF : (positivePower S n).obj E = F)
    (g : freeAt X.toBasedSpace (basedCW_isCGWH X) n ⟶ E) :
    freeStageHomEquiv S X n E F hF (stableLocalization.map g) =
      stableLocalization.map (eqToHom (positivePower_freeAt S X n).symm ≫
        (positivePower S n).map g ≫ eqToHom hF) := by
  letI := S.shift
  let J := positivePowerIso S n
  have hn := J.hom.naturality g
  change stableLocalization.map ((positivePower S n).map g) ≫
    (J.app E).hom = (J.app _).hom ≫
      (shiftFunctor stableCategory (n : ℤ)).map (stableLocalization.map g) at hn
  change ((eqToHom (congrArg stableLocalization.obj (positivePower_freeAt S X n).symm) ≫
      (J.app _).hom) ≫ (shiftFunctor stableCategory (n : ℤ)).map (stableLocalization.map g)) ≫
      ((J.app E).inv ≫ eqToHom (congrArg stableLocalization.obj hF)) = _
  simp only [Category.assoc, ← hn, Iso.hom_inv_id_assoc, Functor.map_comp, eqToHom_map]

private theorem level_conjugate {A B C D : ConvenientSpectrum.{u}} (hA : C = A)
    (hB : B = D) (f : A ⟶ B) (k : ℕ) :
    HEq ((eqToHom hA ≫ f ≫ eqToHom hB).hom.level k) (f.hom.level k) := by
  subst C D
  simp

private theorem freeExtension_level_start (n : ℕ) {X : BasedSpace.{u}}
    (hx : IsCGWH X) (E : ConvenientSpectrum.{u}) (f : BasedMap X (E.obj.stage n)) :
    HEq ((freeExtension n E hx f).hom.level n) f := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (convenientShift 1 E) f

private theorem freeExtension_level_next (n : ℕ) {X : BasedSpace.{u}}
    (hx : IsCGWH X) (E : ConvenientSpectrum.{u}) (f : BasedMap X (E.obj.stage n)) :
    HEq ((freeExtension n E hx f).hom.level (n+1))
      ((E.obj.structureMap n).comp (suspMap f)) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih => exact ih (convenientShift 1 E) f

private theorem freeStageHomEquiv_extension (S : ShiftModel.{u}) (X : BasedCW.{u}) (n : ℕ)
    (E F : ConvenientSpectrum.{u}) (hF : (positivePower S n).obj E = F)
    (g : BasedMap X.toBasedSpace (E.obj.stage n))
    (b : BasedMap X.toBasedSpace (F.obj.stage 0)) (hb : HEq g b) :
    freeStageHomEquiv S X n E F hF (stableLocalization.map (freeExtension n E (basedCW_isCGWH X) g)) =
      stableLocalization.map ⟨JointGeometry.StableModels.Specs.suspensionSpectrumExtension b⟩ := by
  rw [freeStageHomEquiv_strict]
  let f := freeExtension n E (basedCW_isCGWH X) g
  let fs := eqToHom (positivePower_freeAt S X n).symm ≫ (positivePower S n).map f ≫ eqToHom hF
  have h0 : HEq (((positivePower S n).map f).hom.level 0) (f.hom.level n) := by
    exact Eq.ndrec (motive := fun k => HEq (((positivePower S n).map f).hom.level 0)
      (f.hom.level k)) (positivePower_level S n 0 f) (Nat.zero_add n)
  have he : HEq (fs.hom.level 0) b :=
    (level_conjugate _ _ _ _).trans (h0.trans
      ((freeExtension_level_start n (basedCW_isCGWH X) E g).trans hb))
  have hf : fs = ⟨JointGeometry.StableModels.Specs.suspensionSpectrumExtension b⟩ := by
    apply ObjectProperty.hom_ext convenientStages
    have hlevel : fs.hom.level 0 = b := eq_of_heq he
    exact (JointGeometry.StableModels.extension_of_level_zero fs.hom).symm.trans
      (congrArg JointGeometry.StableModels.Specs.suspensionSpectrumExtension hlevel)
  exact congrArg stableLocalization.map hf

private theorem forward_iterate_stage (E : Spectrum.{u}) (n k : ℕ) :
    (forwardShift^[n] E).stage k = E.stage (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (k+1)).trans (congrArg E.stage (by omega))

private theorem forward_iterate_structure (E : Spectrum.{u}) (n k : ℕ) :
    HEq ((forwardShift^[n] E).structureMap k) (E.structureMap (k+n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h : k+1+n = k+(n+1) := by omega
    exact (ih (k+1)).trans (h ▸ HEq.rfl)

private theorem shifted_stage_nat (D : Family.{u}) (n k : ℕ) (q : ℤ)
    (h : q+n = k) :
    (convenientShift q (spectrum D)).obj.stage n = (D.K k).toBasedSpace :=
  (congrArg _ (Nat.zero_add n)).symm.trans
    ((forward_iterate_stage _ n 0).symm.trans
      ((congrArg (fun E : Spectrum.{u} => E.stage 0)
        ((shift_forward_iterate n q (spectrum D).obj).trans (congrArg (fun r => shift r _) h))).trans
        (stage_zero_shift_nat D k)))

private theorem shifted_structure_nat (D : Family.{u}) (n k : ℕ) (q : ℤ)
    (h : q+n = k) :
    HEq ((convenientShift q (spectrum D)).obj.structureMap n) (D.sigma k) := by
  let E := (convenientShift q (spectrum D)).obj
  have transport {i j : ℕ} (h : i = j) (F : Spectrum.{u}) :
      HEq (F.structureMap i) (F.structureMap j) := by subst j; rfl
  have h0 := transport (Nat.zero_add n) E
  have h1 := (forward_iterate_structure E n 0).trans h0
  have he : forwardShift^[n] E = (convenientShift (k : ℤ) (spectrum D)).obj :=
    (shift_forward_iterate n q _).trans (congrArg (fun r => shift r _) h)
  have h2 : HEq ((forwardShift^[n] E).structureMap 0)
      ((convenientShift (k : ℤ) (spectrum D)).obj.structureMap 0) := he ▸ HEq.rfl
  have h3 := forward_iterate_structure (spectrum D).obj k 0
  have h4 : HEq ((spectrum D).obj.structureMap (0+k)) (D.sigma k) :=
    transport (Nat.zero_add k) (spectrum D).obj
  exact h1.symm.trans (h2.trans (h3.trans h4))

private theorem transport_heq {α : Type*} {a b : α} (C : α → Type*) (h : a = b)
    (x : C a) : HEq (h ▸ x : C b) x := by
  subst b
  rfl

private theorem freeStageHomEquiv_class (S : ShiftModel.{u}) (D : Family.{u})
    (X : BasedCW.{u}) (n k : ℕ) (q : ℤ) (h : q+n = k)
    (f : BasedMap X.toBasedSpace (D.K k).toBasedSpace) :
    freeStageHomEquiv S X n (convenientShift q (spectrum D)) (convenientShift (k : ℤ) (spectrum D))
      ((positivePower_shift S n q (spectrum D)).trans (congrArg (fun r => convenientShift r _) h))
      (stableLocalization.map (freeExtension n _ (basedCW_isCGWH X)
        ((shifted_stage_nat D n k q h).symm ▸ f))) = classOfMap D X k f := by
  change _ = stableLocalization.map (show convenientSuspensionSpectrum X ⟶
    convenientShift (k : ℤ) (spectrum D) from ⟨JointGeometry.StableModels.Specs.suspensionSpectrumExtension
    ((stage_zero_shift_nat D k).symm ▸ f)⟩)
  apply freeStageHomEquiv_extension
  exact (transport_heq (BasedMap X.toBasedSpace) (shifted_stage_nat D n k q h).symm f).trans
    (transport_heq (BasedMap X.toBasedSpace) (stage_zero_shift_nat D k).symm f).symm

private def freeStageCoordinates (S : ShiftModel.{u}) (D : Family.{u})
    (e : Comparison D) (X : BasedCW.{u}) (n : ℕ) (q r : ℤ) (h : q+n = r) :
    stableMap (freeAt X.toBasedSpace (basedCW_isCGWH X) n) (convenientShift q (spectrum D)) ≃
      reducedHC F₂ X.space r :=
  (freeStageHomEquiv S X n (convenientShift q (spectrum D)) (convenientShift r (spectrum D))
    ((positivePower_shift S n q (spectrum D)).trans
      (congrArg (fun k => convenientShift k (spectrum D)) h))).trans (e X r)

private def freeStageComparison (S : ShiftModel.{u}) (D : Family.{u})
    (e : Comparison D) (n : ℕ) (q : ℤ) :
    stableMap (approximation (spectrum D) n) (convenientShift q (spectrum D)) ≃ Stage D n q :=
  freeStageCoordinates S D e (D.K n) n q (n+q) (add_comm _ _)

private theorem freeStageCoordinates_cast (S : ShiftModel.{u}) (D : Family.{u})
    (e : Comparison D) (X : BasedCW.{u}) (n : ℕ) (q r r' : ℤ) (h : q+n = r)
    (p : r = r') (a : stableMap (freeAt X.toBasedSpace (basedCW_isCGWH X) n)
      (convenientShift q (spectrum D))) :
    cast (congrArg (fun d : ℤ => (reducedHC F₂ X.space d : Type u)) p)
      (freeStageCoordinates S D e X n q r h a) =
      freeStageCoordinates S D e X n q r' (h.trans p) a := by
  subst r'
  rfl

open JointGeometry.RelativeExcision.SuspensionPairs (suspensionCW)
open private freeExtension_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope

private theorem based_comp_heq {X Y Z X' Y' Z' : BasedSpace.{u}}
    (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : BasedMap Y Z} {g : BasedMap X Y} {f' : BasedMap Y' Z'} {g' : BasedMap X' Y'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f.comp g) (f'.comp g') := by
  subst X' Y' Z'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem based_susp_heq {X Y Y' : BasedSpace.{u}} (h : Y = Y')
    {f : BasedMap X Y} {f' : BasedMap X Y'} (hf : HEq f f') :
    HEq (suspMap f) (suspMap f') := by
  subst Y'
  rw [eq_of_heq hf]

private def shiftedExtension (D : Family.{u}) (X : BasedCW.{u}) (n k : ℕ) (q : ℤ)
    (h : q+n = k) (f : BasedMap X.toBasedSpace (D.K k).toBasedSpace) :
    freeAt X.toBasedSpace (basedCW_isCGWH X) n ⟶ convenientShift q (spectrum D) :=
  freeExtension n _ (basedCW_isCGWH X) ((shifted_stage_nat D n k q h).symm ▸ f)

set_option backward.isDefEq.respectTransparency false in
private theorem tailInclusion_extension (D : Family.{u}) (n k : ℕ) (q : ℤ)
    (h : q+n = k) (f : BasedMap (D.K n).toBasedSpace (D.K k).toBasedSpace) :
    tailInclusion (spectrum D) n ≫ shiftedExtension D (D.K n) n k q h f =
      shiftedExtension D (suspensionCW (D.K n)) (n+1) (k+1) q (by push_cast; omega)
        ((D.sigma k).comp (suspMap f)) := by
  let E := spectrum D
  let F := convenientShift q E
  let a : BasedMap (D.K n).toBasedSpace (F.obj.stage n) :=
    (shifted_stage_nat D n k q h).symm ▸ f
  let b := shiftedExtension D (D.K n) n k q h f
  let X := suspension (D.K n).toBasedSpace
  let hX : IsCGWH X := basedCW_isCGWH (suspensionCW (D.K n))
  let hx : (approximation E n).obj.stage (n+1) = X := freeAt_stage_succ _ _ _
  let i : BasedMap X ((approximation E n).obj.stage (n+1)) :=
    cast (congrArg (BasedMap X) hx.symm) (BasedMap.id X)
  change freeExtension (n+1) (approximation E n) hX i ≫ b = _
  rw [freeExtension_natural]
  apply congrArg (freeExtension (n+1) F hX)
  apply eq_of_heq
  have he : HEq (b.hom.level (n+1)) ((D.sigma k).comp (suspMap f)) := by
    apply (freeExtension_level_next n (basedCW_isCGWH (D.K n)) F a).trans
    exact based_comp_heq rfl (congrArg suspension (shifted_stage_nat D n k q h))
      (shifted_stage_nat D (n+1) (k+1) q (by push_cast; omega))
      (shifted_structure_nat D n k q h)
      (based_susp_heq (shifted_stage_nat D n k q h)
        (transport_heq (BasedMap (D.K n).toBasedSpace) (shifted_stage_nat D n k q h).symm f))
  have hh := based_comp_heq rfl hx (shifted_stage_nat D (n+1) (k+1) q (by push_cast; omega))
    (g := i) he (cast_heq (congrArg (BasedMap X) hx.symm) (BasedMap.id X))
  have rid (Y : BasedSpace.{u}) (f : BasedMap X Y) : f.comp (BasedMap.id X) = f :=
    BasedMap.ext fun _ => rfl
  exact (hh.trans (heq_of_eq (rid _ _))).trans (transport_heq (BasedMap X)
    (shifted_stage_nat D (n+1) (k+1) q (by push_cast; omega)).symm _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem tailTransition_extension (D : Family.{u}) (n k : ℕ) (q : ℤ)
    (h : q+(n+1 : ℕ) = k) (f : BasedMap (D.K (n+1)).toBasedSpace (D.K k).toBasedSpace) :
    tailTransition (spectrum D) n ≫ shiftedExtension D (D.K (n+1)) (n+1) k q h f =
      shiftedExtension D (suspensionCW (D.K n)) (n+1) k q h (f.comp (D.sigma n)) := by
  let E := spectrum D
  let F := convenientShift q E
  let a : BasedMap (D.K (n+1)).toBasedSpace (F.obj.stage (n+1)) :=
    (shifted_stage_nat D (n+1) k q h).symm ▸ f
  let b := shiftedExtension D (D.K (n+1)) (n+1) k q h f
  let X := suspension (D.K n).toBasedSpace
  let hX : IsCGWH X := basedCW_isCGWH (suspensionCW (D.K n))
  let hx : (approximation E (n+1)).obj.stage (n+1) = (D.K (n+1)).toBasedSpace :=
    freeAt_stage _ _ _
  let i : BasedMap X ((approximation E (n+1)).obj.stage (n+1)) :=
    cast (congrArg (BasedMap X) hx.symm) (D.sigma n)
  change freeExtension (n+1) (approximation E (n+1)) hX i ≫ b = _
  rw [freeExtension_natural]
  apply congrArg (freeExtension (n+1) F hX)
  apply eq_of_heq
  have he : HEq (b.hom.level (n+1)) f :=
    (freeExtension_level_start (n+1) (basedCW_isCGWH (D.K (n+1))) F a).trans
      (transport_heq (BasedMap (D.K (n+1)).toBasedSpace) (shifted_stage_nat D (n+1) k q h).symm f)
  exact (based_comp_heq rfl hx (shifted_stage_nat D (n+1) k q h)
    he (cast_heq _ (D.sigma n))).trans
    (transport_heq (BasedMap X) (shifted_stage_nat D (n+1) k q h).symm _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem freeStageCoordinates_extension (S : ShiftModel.{u}) (D : Family.{u})
    {e : Comparison D} (he : IsOrdinaryComparison D e) (X : BasedCW.{u})
    (n k : ℕ) (q : ℤ) (h : q+n = k)
    (f : BasedMap X.toBasedSpace (D.K k).toBasedSpace) :
    freeStageCoordinates S D e X n q k h (stableLocalization.map (shiftedExtension D X n k q h f)) =
      pullback F₂ k f (D.universal k) := by
  exact (congrArg (e X k) (freeStageHomEquiv_class S D X n k q h f)).trans (he.1 X k f)

private theorem freeStageExtension_surj (S : ShiftModel.{u}) (D : Family.{u})
    {e : Comparison D} (he : IsOrdinaryComparison D e) (X : BasedCW.{u})
    (n k : ℕ) (q : ℤ) (h : q+n = k) :
    Function.Surjective (fun f => stableLocalization.map (shiftedExtension D X n k q h f)) := by
  intro x
  let coord := freeStageCoordinates S D e X n q k h
  obtain ⟨v, hv⟩ := D.represents k X
  obtain ⟨a, ha⟩ := v.surjective (coord x)
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  exact ⟨f, coord.injective ((freeStageCoordinates_extension S D he X n k q h f).trans
    ((hv f).symm.trans ha))⟩

private theorem pullback_comp_apply {X Y Z : BasedSpace.{u}}
    (f : BasedMap X Y) (g : BasedMap Y Z) (q : ℤ) (x : reducedHC F₂ Z.space q) :
    pullback F₂ q (g.comp f) x = pullback F₂ q f (pullback F₂ q g x) := by
  let F := reducedCohomologyFunctor F₂ q
  let a : X.space ⟶ Y.space := TopCat.ofHom f.hom
  let b : Y.space ⟶ Z.space := TopCat.ofHom g.hom
  change F.map (b.op ≫ a.op) x = F.map a.op (F.map b.op x)
  exact congrArg (fun (m : reducedHC F₂ Z.space q ⟶ reducedHC F₂ X.space q) => m x) (F.map_comp b.op a.op)

set_option backward.isDefEq.respectTransparency false in
private theorem telescope_restriction_nat (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e) (n k : ℕ) (q : ℤ) (h : q+n = k)
    (tail : ∀ m, convenientStableEquivalence (tailInclusion (spectrum D) m))
    (y : stableMap (approximation (spectrum D) (n+1)) (convenientShift q (spectrum D))) :
    freeStageCoordinates S D e (D.K n) n q k h (step (spectrum D) n tail ≫ y) =
      (D.suspensionIso (D.K n) k).inv
        (pullback F₂ ((k : ℤ)+1) (D.sigma n)
          (freeStageCoordinates S D e (D.K (n+1)) (n+1) q (k+1 : ℕ)
            (by push_cast; omega) y)) := by
  let E := spectrum D
  let x := step E n tail ≫ y
  have hk : q+(n+1 : ℕ) = (k+1 : ℕ) := by push_cast; omega
  obtain ⟨f, hf⟩ := freeStageExtension_surj S D he (D.K n) n k q h x
  obtain ⟨g, hg⟩ := freeStageExtension_surj S D he (D.K (n+1)) (n+1) (k+1) q hk y
  have hs : stableLocalization.map (tailInclusion E n) ≫ x =
      stableLocalization.map (tailTransition E n) ≫ y := by
    let : IsIso (stableLocalization.map (tailInclusion E n)) :=
      convenientStableEquivalence.Q_inverts _ (tail n)
    change stableLocalization.map (tailInclusion E n) ≫
      (inv (stableLocalization.map (tailInclusion E n)) ≫
        stableLocalization.map (tailTransition E n)) ≫ y = _
    simp [Category.assoc]
  rw [← hf, ← hg, ← Functor.map_comp, ← Functor.map_comp,
    tailInclusion_extension, tailTransition_extension] at hs
  let X := suspensionCW (D.K n)
  have H := congrArg (freeStageCoordinates S D e X (n+1) q (k+1 : ℕ) hk) hs
  rw [freeStageCoordinates_extension S D he, freeStageCoordinates_extension S D he,
    pullback_comp_apply, pullback_comp_apply] at H
  change pullback F₂ ((k : ℤ)+1) (suspMap f)
      (pullback F₂ ((k : ℤ)+1) (D.sigma k) (D.universal (k+1))) = _ at H
  rw [D.universalSuspension k] at H
  have Hnat := congrArg (fun (a : reducedHC F₂ (D.K k).space k ⟶
      reducedHC F₂ X.space ((k : ℤ)+1)) => a (D.universal k)) (D.natural f k)
  simp only [ModuleCat.comp_apply] at Hnat
  have H' : (D.suspensionIso (D.K n) k).hom (pullback F₂ k f (D.universal k)) =
      pullback F₂ ((k : ℤ)+1) (D.sigma n)
        (pullback F₂ (k+1 : ℕ) g (D.universal (k+1))) := Hnat.trans H
  change freeStageCoordinates S D e (D.K n) n q k h x = _
  rw [← hf, ← hg, freeStageCoordinates_extension S D he, freeStageCoordinates_extension S D he,
    ← H']
  exact ((D.suspensionIso (D.K n) k).toLinearEquiv.symm_apply_apply _).symm

private theorem transition_conjugate (D : Family.{0}) (n : ℕ)
    (r s t : ℤ) (h : s = r+1) (p : r = t)
    (x : reducedHC F₂ (D.K (n+1)).space s) :
    regradeReduced (D.K n).space p
      ((D.suspensionIso (D.K n) r).inv
        (pullback F₂ (r+1) (D.sigma n) (regradeReduced (D.K (n+1)).space h x))) =
    (D.suspensionIso (D.K n) t).inv (pullback F₂ (t+1) (D.sigma n)
      (regradeReduced (D.K (n+1)).space (h.trans (congrArg (· + 1) p)) x)) := by
  subst t
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem native_restriction (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e) (n : ℕ) (q : ℤ)
    (tail : ∀ m, convenientStableEquivalence (tailInclusion (spectrum D) m))
    (y : stableMap (approximation (spectrum D) (n+1)) (convenientShift q (spectrum D))) :
    freeStageComparison S D e n q (step (spectrum D) n tail ≫ y) =
      transition D n q (freeStageComparison S D e (n+1) q y) := by
  by_cases hr : (n : ℤ)+q < 0
  · let : Nonempty (D.K n).space := ⟨(D.K n).point⟩
    exact (ModuleCat.isZero_iff_subsingleton.mp
      (P202.AlexanderDuality.reducedCohomology_negative F₂ (D.K n).space ((n : ℤ)+q) hr)).elim _ _
  let k := ((n : ℤ)+q).toNat
  have hk : (n : ℤ)+q = k := (Int.toNat_of_nonneg (by omega)).symm
  have hk' : ((n+1 : ℕ) : ℤ)+q = ((k+1 : ℕ) : ℤ) := by push_cast; omega
  apply (regradeReduced (D.K n).space hk).injective
  have hleft := freeStageCoordinates_cast S D e (D.K n) n q (n+q) k (add_comm _ _) hk
    (step (spectrum D) n tail ≫ y)
  have hright := freeStageCoordinates_cast S D e (D.K (n+1)) (n+1) q ((n+1 : ℕ)+q)
    (k+1 : ℕ) (add_comm _ _) hk' y
  rw [← regradeReduced_apply] at hleft hright
  change regradeReduced _ hk (freeStageComparison S D e n q _) = _ at hleft
  change regradeReduced _ hk' (freeStageComparison S D e (n+1) q y) = _ at hright
  rw [hleft, telescope_restriction_nat S D he n k q _ tail y, ← hright]
  unfold transition
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, eqToIso_apply_regrade, transition_conjugate]
  · rfl
  · push_cast
    omega

private theorem native_evaluation_bijective (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e)
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (q : ℤ) (n : ℕ) (hn : max q 0 < n) :
    Function.Bijective (fun a : representedCohomology (spectrum D) (spectrum D) q =>
      freeStageComparison S D e n q (stableLocalization.map (approximationMap (spectrum D) n) ≫ a)) := by
  obtain ⟨p, hp⟩ := JointGeometry.Telescope.stableValue.{0}
  let := p
  obtain ⟨h, hc⟩ := JointGeometry.Telescope.cofiberPresentation.{0} p
  let E := spectrum D
  obtain ⟨hA, ⟨P⟩⟩ := hc E (spectrum_hasCWStages D)
  have hr (r : ℤ) (hr : r ≤ q) (m : ℕ) (hm : n ≤ m) :
      Function.Bijective (stageRestriction (fun k => step E k (h E)) E r m) := by
    have hmr : max r 0 < m := by omega
    let : IsIso (transition D m r) := (transitionIsomorphisms_conditional polynomial D r m hmr).1
    have hbij := (ConcreteCategory.isIso_iff_bijective (transition D m r)).mp inferInstance
    have heq : (freeStageComparison S D e m r) ∘ (stageRestriction (fun k => step E k (h E)) E r m) =
        (transition D m r) ∘ (freeStageComparison S D e (m+1) r) :=
      funext (native_restriction S D he m r (h E))
    exact (Function.Bijective.of_comp_iff' (freeStageComparison S D e m r).bijective _).mp
      (heq.symm ▸ hbij.comp (freeStageComparison S D e (m+1) r).bijective)
  exact (freeStageComparison S D e n q).bijective.comp
    (hp hA (fun m => step E m (h E)) (fun m => stableLocalization.map (approximationMap E m))
      P E q n (hr q le_rfl) (hr (q-1) (by omega)))

private def emptyIndex : Index 0 :=
  ⟨⟨[], by
    constructor
    · simp
    · intro k; rfl⟩, rfl⟩

private instance : Unique (Index 0) where
  default := emptyIndex
  uniq a := by
    apply Subtype.ext
    apply Subtype.ext
    change a.val.val = []
    have hp : ∀ x ∈ a.val.val, 0 < x := a.val.property.1
    have hz : a.val.val.sum = 0 := a.property
    match h : a.val.val with
    | [] => rfl
    | j :: I =>
      have hj := hp j (by rw [h]; simp)
      rw [h, List.sum_cons] at hz
      omega

set_option backward.isDefEq.respectTransparency false in
private theorem em_endomorphism_iso (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e)
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (a : stableLocalization.obj (spectrum D) ≅ stableLocalization.obj (spectrum D)) :
    a = Iso.refl _ := by
  let H := stableLocalization.obj (spectrum D)
  let E := spectrum D
  letI := (JointGeometry.Telescope.stableValue.{0}).choose
  obtain ⟨T, A, R, U, hT, haw, laws⟩ := JointGeometry.Squares.squares.{0}
  obtain ⟨b, _⟩ := stageBasis_conditional polynomial D T A R U hT haw laws 1 0 (by omega)
  let z : (H ⟶ H) → F₂ := fun x =>
    b.equivFun (freeStageComparison S D e 1 0 (stableLocalization.map (approximationMap E 1) ≫ x)) emptyIndex
  have hfun : Function.Injective (fun f : Index 0 → F₂ => f emptyIndex) :=
    fun f g h => funext fun i => (Subsingleton.elim i emptyIndex).symm ▸ h
  have hz : Function.Injective z := hfun.comp (b.equivFun.injective.comp
    (native_evaluation_bijective S D he polynomial 0 1 (by omega)).1)
  have two : ∀ v : F₂, v = 0 ∨ v = 1 := by decide
  apply Iso.ext
  by_cases hid : (𝟙 H : H ⟶ H) = 0
  · change a.hom = 𝟙 H
    calc
      a.hom = a.hom ≫ 𝟙 H := (Category.comp_id _).symm
      _ = 𝟙 H := by rw [hid, Limits.comp_zero]
  · by_cases ha : a.hom = 0
    · exfalso
      apply hid
      have := a.hom_inv_id
      rw [ha, Limits.zero_comp] at this
      exact this.symm
    · apply hz
      have hz₀ : z (𝟙 H) ≠ z 0 := fun h => hid (hz h)
      have hz₁ : z a.hom ≠ z 0 := fun h => ha (hz h)
      rcases two (z (𝟙 H)) with h | h <;> rcases two (z a.hom) with h' | h' <;>
        rcases two (z 0) with h₀ | h₀ <;>
          first
          | exact h'.trans h.symm
          | exact (hz₀ (h.trans h₀.symm)).elim
          | exact (hz₁ (h'.trans h₀.symm)).elim

private theorem shifted_iso_unique (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e)
    (polynomial : EMRing.Specs.Expected.polynomialPresentation)
    (r : ℤ) (X : stableCategory.{0})
    (a b : let := S.shift; X ≅ (stableLocalization.obj (spectrum D))⟦r⟧) :
    a = b := by
  letI := S.shift
  let F := (shiftEquiv stableCategory r).fullyFaithfulFunctor
  have hr := em_endomorphism_iso S D he polynomial (F.preimageIso (a.symm ≪≫ b))
  have hh : (a.symm ≪≫ b).hom = 𝟙 _ := by
    have hHom := congrArg Iso.hom hr
    let T := shiftFunctor stableCategory r
    exact (F.map_preimage _).symm.trans ((congrArg T.map hHom).trans (T.map_id _))
  apply Iso.ext
  exact (cancel_epi a.inv).mp ((a.inv_hom_id).trans hh.symm)

private def freeSourceIso (S : ShiftModel.{u}) (X : BasedCW.{u}) (n : ℕ) :
    let := S.shift
    stableLocalization.obj (convenientSuspensionSpectrum X) ≅
      (stableLocalization.obj (freeAt X.toBasedSpace (basedCW_isCGWH X) n))⟦(n : ℤ)⟧ :=
  (eqToIso (congrArg stableLocalization.obj (positivePower_freeAt S X n))).symm ≪≫
    (positivePowerIso S n).app _

private def coefficientPowerIso (S : ShiftModel.{u}) (D : Family.{u})
    (n : ℕ) (q r : ℤ) (h : q+n = r) :
    let := S.shift
    stableLocalization.obj (convenientShift r (spectrum D)) ≅
      (stableLocalization.obj (convenientShift q (spectrum D)))⟦(n : ℤ)⟧ :=
  (eqToIso (congrArg stableLocalization.obj
    ((positivePower_shift S n q (spectrum D)).trans (congrArg (fun r => convenientShift r _) h)))).symm ≪≫
      (positivePowerIso S n).app _

set_option backward.isDefEq.respectTransparency false in
private theorem freeStageCoordinates_apply (S : ShiftModel.{u}) (D : Family.{u})
    (e : Comparison D) (X : BasedCW.{u}) (n : ℕ) (q r : ℤ) (h : q+n = r)
    (z : stableMap (freeAt X.toBasedSpace (basedCW_isCGWH X) n) (convenientShift q (spectrum D))) :
    let := S.shift
    freeStageCoordinates S D e X n q r h z =
      e X r ((freeSourceIso S X n).hom ≫ z⟦(n : ℤ)⟧' ≫ (coefficientPowerIso S D n q r h).inv) := by
  letI := S.shift
  change e X r (((freeSourceIso S X n).hom ≫ z⟦(n : ℤ)⟧') ≫ (coefficientPowerIso S D n q r h).inv) = _
  exact congrArg (e X r) (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem universalStable_formula (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e)
    (p : EMRing.Specs.Expected.polynomialPresentation) (n : ℕ) :
    let := S.shift
    universalStable S D n = (freeSourceIso S (D.K n) n).hom ≫
      (stableLocalization.map (approximationMap (spectrum D) n))⟦(n : ℤ)⟧' := by
  letI := S.shift
  let X := D.K n
  let E := spectrum D
  let z := stableLocalization.map (approximationMap E n)
  let β := coefficientPowerIso S D n 0 n (zero_add _)
  have hf := freeStageHomEquiv_class S D X n n 0 (zero_add _) (BasedMap.id _)
  change ((freeSourceIso S X n).hom ≫ z⟦(n : ℤ)⟧') ≫ β.inv = classOfMap D X n (BasedMap.id _) at hf
  have hβ := shifted_iso_unique S D he p n _ β (S.comparison n E)
  change classOfMap D X n (BasedMap.id _) ≫ (S.comparison n E).hom = _
  rw [← hβ, ← hf, Category.assoc, β.inv_hom_id]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem evaluate_eq_native (S : ShiftModel.{0}) (D : Family.{0})
    {e : Comparison D} (he : IsOrdinaryComparison D e)
    (p : EMRing.Specs.Expected.polynomialPresentation) (n : ℕ) (q : ℤ)
    (a : HClass S D q) :
    evaluate (fun X r => (shiftedClassEquiv S D _ r).symm.trans (e X r)) n q a =
      freeStageComparison S D e n q (stableLocalization.map (approximationMap (spectrum D) n) ≫
        (shiftedClassEquiv S D (spectrum D) q).symm a) := by
  letI := S.shift
  let X := D.K n
  let E := spectrum D
  let H := stableLocalization.obj E
  let z := stableLocalization.map (approximationMap E n)
  let r := (n : ℤ)+q
  let h : q+n = r := add_comm _ _
  let β := coefficientPowerIso S D n q r h
  let δ := (S.comparison q E).inv
  let α := (shiftFunctorAdd' stableCategory q (n : ℤ) r h).app H
  let γ := β ≪≫ (shiftFunctor stableCategory (n : ℤ)).mapIso (S.comparison q E) ≪≫ α.symm
  have hγ := shifted_iso_unique S D he p r _ γ (S.comparison r E)
  have hi : (S.comparison r E).inv = α.hom ≫ δ⟦(n : ℤ)⟧' ≫ β.inv := by
    rw [← hγ]
    change (α.hom ≫ δ⟦(n : ℤ)⟧') ≫ β.inv = _
    rw [Category.assoc]
  let c : ShiftedComparison S D := fun Y k => (shiftedClassEquiv S D _ k).symm.trans (e Y k)
  have hcast : evaluate c n q a = c X r ((universalStable S D n).comp a h) :=
    congrArg (c X r) (shifted_comp_regrade h a (universalStable S D n))
  change evaluate c n q a = freeStageCoordinates S D e X n q r h (z ≫ a ≫ δ)
  rw [hcast, freeStageCoordinates_apply]
  change e X r (((universalStable S D n).comp a h) ≫ (S.comparison r E).inv) = _
  apply congrArg (e X r)
  rw [universalStable_formula S D he p, hi, ShiftedHom.comp]
  simp only [Functor.map_comp, Category.assoc]
  change (freeSourceIso S X n).hom ≫ z⟦(n : ℤ)⟧' ≫ a⟦(n : ℤ)⟧' ≫
    α.inv ≫ α.hom ≫ δ⟦(n : ℤ)⟧' ≫ β.inv =
    (freeSourceIso S X n).hom ≫ z⟦(n : ℤ)⟧' ≫ a⟦(n : ℤ)⟧' ≫ δ⟦(n : ℤ)⟧' ≫ β.inv
  rw [α.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The telescope computes stable operations, with the stage restrictions
identified with evaluation on the fundamental classes. -/
theorem stableValue_conditional
    (ordinary : EM.Specs.Expected.ordinaryComparison.{0})
    (polynomial : EMRing.Specs.Expected.polynomialPresentation) :
    Specs.Expected.stableValue := by
  intro S D
  obtain ⟨e, he⟩ := ordinary D
  let c : ShiftedComparison S D := fun X q => (shiftedClassEquiv S D _ q).symm.trans (e X q)
  have hc : Normalized c :=
    fun X n f => (congrArg (e X n) (Equiv.symm_apply_apply _ _)).trans (he.1 X n f)
  have hbij (q : ℤ) (n : ℕ) (hn : max q 0 < n) : Function.Bijective (evaluate c n q) := by
    have h := (native_evaluation_bijective S D he polynomial q n hn).comp
      (shiftedClassEquiv S D (spectrum D) q).symm.bijective
    convert h using 1
    exact funext (evaluate_eq_native S D he polynomial n q)
  refine ⟨c, hc, ?_, hbij, ?_⟩
  · intro q n a
    rw [evaluate_eq_native S D he polynomial, evaluate_eq_native S D he polynomial]
    let tail (E : ConvenientSpectrum.{0}) := JointGeometry.Telescope.tailStable.{0} E
    have h := native_restriction S D he n q (tail (spectrum D))
      (stableLocalization.map (approximationMap (spectrum D) (n+1)) ≫
        (shiftedClassEquiv S D (spectrum D) q).symm a)
    rw [← Category.assoc, JointGeometry.Telescope.approximation_compatible] at h
    exact h.symm
  · intro q hq
    have h := negativeStage polynomial D 1 q (by omega) hq
    exact ⟨fun x y => (hbij q 1 (by omega)).1 (h.elim _ _)⟩

end FreeStages

/-- In the stable category the admissible compositions give a basis in every
nonnegative degree, with action given by the iterated reduced squares. -/
theorem operationBasis_conditional
    (operations : EM.Specs.Expected.operations.{0})
    (ordinary : EM.Specs.Expected.ordinaryComparisonAdditive.{0})
    (polynomial : EMRing.Specs.Expected.polynomialPresentation) :
    Specs.Expected.operationBasis := by
  obtain ⟨S, _⟩ := operations
  obtain ⟨P, hp⟩ := JointGeometry.StableExact.Additivity.stablePreadditive.{0}
  letI := P
  letI := S.shift
  have naturalComparison : EM.Specs.Expected.ordinaryComparison.{0} :=
    fun D => let ⟨e, he, _⟩ := ordinary D; ⟨e, he⟩
  exact operationBasis_of_stableValue (stableValue_conditional naturalComparison polynomial)
    polynomial ordinary S P (fun r => hp (shiftEquiv stableCategory r))


theorem operationBasis : Specs.Expected.operationBasis :=
  operationBasis_conditional EM.operations.{0} EM.ordinaryComparisonAdditive.{0}
    EMRing.polynomialPresentation

theorem stableValue : Specs.Expected.stableValue :=
  stableValue_conditional EM.ordinaryComparison.{0} EMRing.polynomialPresentation

theorem stageBasis : Specs.Expected.stageBasis :=
  stageBasis_conditional EMRing.polynomialPresentation

theorem transitionIsomorphisms : Specs.Expected.transitionIsomorphisms :=
  transitionIsomorphisms_conditional EMRing.polynomialPresentation

end JointGeometry.StableBasis
