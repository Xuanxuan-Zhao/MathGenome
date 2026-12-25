import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveInitialCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open scoped DirectSum TensorProduct

universe u

namespace JointGeometry.TransgressiveInitialCoordinates

open ComparisonPages (Comparison Pages)
open Spectra.Specs (BasedCW)
open EMSpaces.Specs (F₂)
open Homology.Specs (cup)
open PathLayers.Specs (fiber)
open PathSerre.Specs (pathCochains SecondPage)
open FilteredPages.Specs (FilteredPairing PagePairing object)
open TransgressiveBasis.Specs (Cohomology Grade Total squarefreeProduct)
open TransgressivePageIdentification.Specs (cupUnit)
open TransgressiveActualPages.Specs (Adapter Package secondPageTotal totalMul includeGrade)
open TransgressiveComparisonModel.Koszul
open JointGeometry.TransgressiveInitialCoordinates.Specs

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
set_option maxHeartbeats 1200000

def evaluate_conditional : evaluate_type.{u} := Specs.evaluate

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {C : PageCohomology.Data F D}
    {P : FilteredPairing F F F} {M : PagePairing P D D D}
    {E : SecondPage D P M}

private theorem cup_mul (X : TopCat.{u}) (p q : ℕ) (a : Grade X p) (b : Grade X q) :
    GradedMonoid.GMul.mul a b = cup F₂ X p q a b :=
  (CohomologyRing.Specs.naturalRing.ring X).product_eq p q a b

private def cupInclusion (X : TopCat.{u}) : GradedMonoid (Grade X) →* Total X where
  toFun z := DirectSum.of (Grade X) z.1 z.2
  map_one' := rfl
  map_mul' := fun ⟨_p, a⟩ ⟨_q, b⟩ => (DirectSum.of_mul_of a b).symm

private theorem cupUnit_ne_zero (X : TopCat.{u}) (h : ∃ z : Total X, z ≠ 0) :
    cupUnit X ≠ 0 := by
  intro hz
  obtain ⟨z, hn⟩ := h
  have h1 : (1 : Total X) = 0 := by
    change DirectSum.of (Grade X) 0 (cupUnit X) = 0
    rw [hz, map_zero]
  exact hn (by rw [← one_mul z, h1, zero_mul])

private def originAt (A : Adapter D C) (r : ℕ) :
    A.pages.term 0 0 0 ≃ₗ[F₂] A.pages.term r 0 0 :=
  match r with
  | 0 => LinearEquiv.refl F₂ _
  | r+1 => (originAt A r).trans (A.originSuccessor r)

private theorem scalarLine {V : Type u} [AddCommGroup V] [Module F₂ V]
    (a : V) (ha : a ≠ 0) (e : V →ₗ[F₂] ULift.{u} F₂) (he : Function.Injective e) :
    ∃ l : F₂ ≃ₗ[F₂] V, l 1 = a := by
  let l := LinearMap.toSpanSingleton F₂ V a
  have hne : e a ≠ 0 := fun h => ha (he (h.trans (map_zero e).symm))
  have hcases : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  have h1 : e a = ULift.up 1 := by
    rcases hcases (e a).down with h0 | h1
    · exact (hne (ULift.ext h0)).elim
    · exact ULift.ext h1
  have hl : ∀ t, e (l t) = ULift.up t := by
    intro t
    rcases hcases t with h0 | ht
    · subst t
      rw [map_zero, map_zero]
      rfl
    · subst t
      simpa only [l, LinearMap.toSpanSingleton_apply_one] using h1
  refine ⟨LinearEquiv.ofBijective l ⟨?_, ?_⟩, LinearMap.toSpanSingleton_apply_one _ _ a⟩
  · intro s t h
    exact ULift.up_injective ((hl s).symm.trans ((congrArg e h).trans (hl t)))
  · intro x
    exact ⟨(e x).down, he ((hl _).trans (ULift.up_down _))⟩

private theorem leftScalarLine {V W : Type u} [AddCommGroup V] [Module F₂ V]
    [AddCommGroup W] [Module F₂ W] (e : (V ⊗[F₂] W) ≃ₗ[F₂] ULift.{u} F₂)
    (a : V) (ha : a ≠ 0) (b : W) (hb : b ≠ 0) :
    ∃ l : F₂ ≃ₗ[F₂] V, l 1 = a := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F₂ hb
  let i : V →ₗ[F₂] V ⊗[F₂] W := (TensorProduct.mk F₂ V W).flip b
  let g : V ⊗[F₂] W →ₗ[F₂] V :=
    (TensorProduct.rid F₂ V).toLinearMap.comp (TensorProduct.map LinearMap.id f)
  have hgi : Function.LeftInverse g i := fun v => by
    change TensorProduct.rid F₂ V (TensorProduct.map LinearMap.id f (v ⊗ₜ[F₂] b)) = v
    simp [hf]
  exact scalarLine a ha (e.toLinearMap.comp i) (e.injective.comp hgi.injective)

/-- The adapter's stable scalar line forces both degree-zero cup units to generate. -/
theorem degreeZeroScalarLines (E : SecondPage D P M) (A : Adapter D C) :
    (∃ a : F₂ ≃ₗ[F₂] Grade B.space 0, a 1 = cupUnit B.space) ∧
      (∃ b : F₂ ≃ₗ[F₂] Grade (fiber B) 0, b 1 = cupUnit (fiber B)) := by
  obtain ⟨r, hr⟩ := A.stable_unit
  obtain ⟨v⟩ := hr r le_rfl
  let e := (secondPageIso E A 0 0).trans ((originAt A r).trans v)
  have h : (e.symm (ULift.up 1)) ≠ 0 := by
    intro hz
    have hz' := congrArg e hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hz'
    exact one_ne_zero (congrArg ULift.down hz')
  have hn {V W : Type u} [AddCommGroup V] [Module F₂ V]
      [AddCommGroup W] [Module F₂ W] (h : ∃ z : V ⊗[F₂] W, z ≠ 0) :
      (∃ a : V, a ≠ 0) ∧ (∃ b : W, b ≠ 0) := by
    classical
    obtain ⟨z, hz⟩ := h
    constructor
    · by_contra! he
      exact hz (TensorProduct.inductionOn (motive := fun z => z = 0) z (fun a b => by simp [he a])
        (fun x y hx hy => by simp [hx, hy]))
    · by_contra! he
      exact hz (TensorProduct.inductionOn (motive := fun z => z = 0) z (fun a b => by simp [he b])
        (fun x y hx hy => by simp [hx, hy]))
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hn ⟨_, h⟩
  have ha' := cupUnit_ne_zero B.space ⟨_, fun hz =>
    ha (DirectSum.of_injective 0 (hz.trans (map_zero _).symm))⟩
  have hb' := cupUnit_ne_zero (fiber B) ⟨_, fun hz =>
    hb (DirectSum.of_injective 0 (hz.trans (map_zero _).symm))⟩
  exact ⟨leftScalarLine e _ ha' _ hb',
    leftScalarLine ((TensorProduct.comm F₂ _ _).trans e) _ hb' _ ha'⟩

private theorem includeGrade_cast (p n m : ℤ) (h : n = m) (a : object D 2 p n) :
    includeGrade D 0 (p,m) ((eqToIso (congrArg (object D 2 p) h)).toLinearEquiv a) =
    includeGrade D 0 (p,n) a := by
  subst m
  rfl

private theorem embed_secondPageIso (E : SecondPage D P M) (A : Adapter D C)
    (p q : ℕ) (z : Grade B.space p ⊗[F₂] Grade (fiber B) q) :
    A.embed 0 p q (secondPageIso E A p q z) = secondPageTotal E p q z := by
  change includeGrade D 0 (p, (p : ℤ) + q)
    (A.component 0 p q ((A.component 0 p q).symm
      ((eqToIso (congrArg (object D 2 p) (Int.natCast_add p q))).toLinearEquiv
        (E.iso p q z)))) = _
  erw [LinearEquiv.apply_symm_apply]
  exact includeGrade_cast p _ _ (Int.natCast_add p q) (E.iso p q z)

private theorem baseEdge_apply (E : SecondPage D P M) (A : Adapter D C)
    (b : F₂ ≃ₗ[F₂] Grade (fiber B) 0) (hb : b 1 = cupUnit (fiber B))
    (p : ℕ) (z : Grade B.space p) :
    secondPageBaseEdge E A b p z =
      secondPageIso E A p 0 (z ⊗ₜ[F₂] cupUnit (fiber B)) := by
  simp only [secondPageBaseEdge, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, hb]

private theorem fiberEdge_apply (E : SecondPage D P M) (A : Adapter D C)
    (a : F₂ ≃ₗ[F₂] Grade B.space 0) (ha : a 1 = cupUnit B.space)
    (q : ℕ) (z : Grade (fiber B) q) :
    secondPageFiberEdge E A a q z =
      secondPageIso E A 0 q (cupUnit B.space ⊗ₜ[F₂] z) := by
  simp only [secondPageFiberEdge, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, ha]

section Products

variable {ι : Type u} {X : TopCat.{u}} {degree : ι → ℕ}

private def gradedProduct (z : ∀ i, Grade X (degree i)) (s : Multiset ι) :
    GradedMonoid (Grade X) :=
  (s.map fun i => GradedMonoid.mk (degree i) (z i)).prod

private theorem gradedProduct_degree (z : ∀ i, Grade X (degree i)) (s : Multiset ι) :
    ((gradedProduct z s).1 : ℤ) = (s.map fun i => (degree i : ℤ)).sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons i s ih =>
    simp only [gradedProduct, Multiset.map_cons, Multiset.prod_cons, GradedMonoid.fst_mul,
      Int.natCast_add, Multiset.sum_cons, ← ih]
    rfl

private theorem gradedProduct_of (z : ∀ i, Grade X (degree i)) (s : Multiset ι) :
    cupInclusion X (gradedProduct z s) =
      (s.map fun i => DirectSum.of (Grade X) (degree i) (z i)).prod :=
  (Multiset.prod_hom' s (cupInclusion X) (fun i => GradedMonoid.mk (degree i) (z i))).symm

private def gradedClass {V : ℕ → Type u} (z : GradedMonoid V) {p : ℕ} (h : z.1 = p) :
    V p := h ▸ z.2

private theorem mk_gradedClass {V : ℕ → Type u} (z : GradedMonoid V) {p : ℕ} (h : z.1 = p) :
    GradedMonoid.mk p (gradedClass z h) = z := by
  rcases z with ⟨i, a⟩
  cases h
  rfl

private theorem multisetPowerProduct {S : Type*} [CommMonoid S] (g : ι → S) (e : ι →₀ ℕ) :
    (e.toMultiset.map g).prod = e.prod (fun i n => g i ^ n) := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  exact Finsupp.prod_mapDomain_index pow_zero pow_add

private theorem baseProduct_degree (z : ∀ i, Grade X (degree i + 1)) (e : ι →₀ ℕ) :
    ((gradedProduct z e.toMultiset).1 : ℤ) = weight degree e := by
  rw [gradedProduct_degree, Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun (a : ℤ) (n : ℕ) => n • a)
      (fun a => zero_nsmul a) (fun a m n => add_nsmul a m n)]
  simp only [weight, Int.natCast_add, nsmul_eq_mul, mul_comm]
  rfl

private theorem fiberProduct_degree (z : ∀ i, Grade X (degree i)) (s : Finset ι) :
    ((gradedProduct z s.val).1 : ℤ) = sumDegree degree s := by
  rw [gradedProduct_degree]
  rfl

private theorem polynomialProduct (z : ∀ i, Grade X (degree i)) (e : ι →₀ ℕ) :
    cupInclusion X (gradedProduct z e.toMultiset) = Specs.evaluate z (MvPolynomial.monomial e 1) := by
  rw [gradedProduct_of, multisetPowerProduct, Specs.evaluate, MvPolynomial.aeval_monomial,
    map_one, one_mul]

private theorem squarefreeProduct_eq (z : ∀ i, Grade X (degree i)) (s : Finset ι) :
    cupInclusion X (gradedProduct z s.val) = squarefreeProduct degree z s := by
  rw [gradedProduct_of]
  exact (Multiset.prod_map_toList s.val _).symm

/-- Send homogeneous cup classes to their simple tensor on the actual page. -/
private def tensorOf (E : SecondPage D P M)
    (a : GradedMonoid (Grade B.space)) (b : GradedMonoid (Grade (fiber B))) :=
  secondPageTotal E a.1 b.1 (a.2 ⊗ₜ[F₂] b.2)

private theorem tensorOf_mul (A : Package C M E)
    (a c : GradedMonoid (Grade B.space)) (b d : GradedMonoid (Grade (fiber B))) :
    totalMul M 0 (tensorOf E a b) (tensorOf E c d) = tensorOf E (a*c) (b*d) := by
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  rcases c with ⟨s, c⟩
  rcases d with ⟨t, d⟩
  exact (A.laws.initial_mul p q s t a b c d).trans (by
    unfold tensorOf
    change secondPageTotal E (p+s) (q+t)
      (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) =
      secondPageTotal E (p+s) (q+t) (GradedMonoid.GMul.mul a c ⊗ₜ[F₂] GradedMonoid.GMul.mul b d)
    rw [cup_mul B.space p s, cup_mul (fiber B) q t])

variable {d : ι → ℕ}

private theorem fold_initial (A : Package C M E)
    (x : ∀ i, Grade (fiber B) (d i)) (y : ∀ i, Grade B.space (d i+1))
    (m : ι →₀ ℕ) (s : Finset ι) :
    let _ : Std.Commutative (totalMul M 0) := ⟨A.laws.mul_comm 0⟩
    let _ : Std.Associative (totalMul M 0) := ⟨A.laws.mul_assoc 0⟩
    foldMonomial (totalMul M 0)
        (fun j => secondPageTotal E (d j+1) 0 (y j ⊗ₜ[F₂] cupUnit (fiber B)))
        (fun j => secondPageTotal E 0 (d j) (cupUnit B.space ⊗ₜ[F₂] x j))
        (secondPageTotal E 0 0 (cupUnit B.space ⊗ₜ[F₂] cupUnit (fiber B))) m s =
      tensorOf E (gradedProduct y (baseFactors m s)) (gradedProduct x s.val) := by
  let _ : Std.Commutative (totalMul M 0) := ⟨A.laws.mul_comm 0⟩
  let _ : Std.Associative (totalMul M 0) := ⟨A.laws.mul_assoc 0⟩
  let base := fun j => tensorOf E (GradedMonoid.mk (d j+1) (y j)) 1
  let fib := fun j => tensorOf E 1 (GradedMonoid.mk (d j) (x j))
  change ((s.val.map fib).fold (totalMul M 0)
    (((baseFactors m s).map base).fold (totalMul M 0) (tensorOf E 1 1))) = _
  have hbase (t : Multiset ι) :
      (t.map base).fold (totalMul M 0) (tensorOf E 1 1) =
        tensorOf E (gradedProduct y t) 1 := by
    induction t using Multiset.induction_on with
    | empty => rfl
    | cons j t ih =>
      simp only [Multiset.map_cons, Multiset.fold_cons_left, ih, base, tensorOf_mul A,
        one_mul, gradedProduct, Multiset.prod_cons]
  rw [hbase]
  generalize gradedProduct y (baseFactors m s) = a
  generalize s.val = t
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons j t ih =>
    simp only [Multiset.map_cons, Multiset.fold_cons_left, ih, fib, tensorOf_mul A,
      one_mul, gradedProduct, Multiset.prod_cons]

end Products


section Comparison

variable {ι : Type u} [DecidableEq ι] {d : ι → ℕ}
  (hd : ∀ i, 0 < d i) (K : ModelData d) (A : Package C M E)
  (x : ∀ i, Grade (fiber B) (d i)) (y : ∀ i, Grade B.space (d i + 1))
  (f : Comparison K.pages A.adapter.pages)

private theorem initial_image (hf : InitialFormula K A x y f)
    (p q : ℕ) (e : {e : ι →₀ ℕ // weight d e = (p : ℤ)})
    (s : {s : Finset ι // sumDegree d s = (q : ℤ)})
    (a : Grade B.space p) (b : Grade (fiber B) q)
    (ha : gradedProduct y e.val.toMultiset = GradedMonoid.mk p a)
    (hb : gradedProduct x s.val.val = GradedMonoid.mk q b) :
    f.app 0 p q (K.basis 0 p q ((initialIndices d hd p q).symm (e,s))) =
      secondPageIso E A.adapter p q (a ⊗ₜ[F₂] b) := by
  have h := hf p q ((initialIndices d hd p q).symm (e,s))
  rw [fold_initial A x y] at h
  change A.adapter.embed 0 p q
      (f.app 0 p q (K.basis 0 p q ((initialIndices d hd p q).symm (e,s)))) =
    tensorOf E (gradedProduct y ((e.val + fiberIndicator s.val - fiberIndicator s.val).toMultiset))
      (gradedProduct x s.val.val) at h
  rw [add_tsub_cancel_right, ha, hb] at h
  exact A.adapter.embed_injective 0 p q (h.trans (embed_secondPageIso E A.adapter p q _).symm)

private theorem baseIndex_pair (p : ℕ) (i : ModelIndex d 0 p 0) :
    initialIndices d hd p 0 i =
      (initialBaseIndices d hd p i, ⟨∅, by simp [sumDegree]⟩) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    have h := card_le_sumDegree d hd (initialIndices d hd p 0 i).2.val
    rw [(initialIndices d hd p 0 i).2.property] at h
    exact Finset.card_eq_zero.mp (by omega)

private theorem fiberIndex_pair (q : ℕ) (i : ModelIndex d 0 0 q) :
    initialIndices d hd 0 q i =
      (⟨0, by simp [weight, Finsupp.sum]⟩, initialFiberIndices d hd q i) := by
  apply Prod.ext
  · exact Subtype.ext (baseWeight_zero d _ (initialIndices d hd 0 q i).1.property)
  · rfl

private def tensorAt {V : Pages.{0,u} F₂}
    (T : ∀ p q : ℕ, (V.term 0 p 0 ⊗[F₂] V.term 0 0 q) ≃ₗ[F₂] V.term 0 p q) :
    ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
      (V.term 0 p 0 ⊗[F₂] V.term 0 0 q) ≃ₗ[F₂] V.term 0 p q
  | .ofNat p, .ofNat q, _, _ => T p q
  | .negSucc _, _, hp, _ => by omega
  | .ofNat _, .negSucc _, _, hq => by omega

private def tensorDescriptionOfBasis
    (T : ∀ p q : ℕ, (A.adapter.pages.term 0 p 0 ⊗[F₂] A.adapter.pages.term 0 0 q) ≃ₗ[F₂]
      A.adapter.pages.term 0 p q)
    (hm : ∀ (p q : ℕ) (a : ModelIndex d 0 p 0) (b : ModelIndex d 0 0 q),
      f.app 0 p q (K.basis 0 p q ((initialIndices d hd p q).symm
        (initialBaseIndices d hd p a, initialFiberIndices d hd q b))) =
      T p q (f.app 0 p 0 (K.basis 0 p 0 a) ⊗ₜ[F₂] f.app 0 0 q (K.basis 0 0 q b))) :
    f.TensorDescription where
  source p q _ _ := K.initialTensor hd p q
  target := tensorAt T
  comm p q hp hq z := by
    lift p to ℕ using hp
    lift q to ℕ using hq
    have he : (f.app 0 p q).comp (K.initialTensor hd p q).toLinearMap =
        (T p q).toLinearMap.comp (TensorProduct.map (f.app 0 p 0) (f.app 0 0 q)) := by
      apply ((K.basis 0 p 0).tensorProduct (K.basis 0 0 q)).ext
      rintro ⟨a, b⟩
      simp only [Module.Basis.tensorProduct_apply', LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.map_tmul, K.initialTensor_basis]
      exact hm p q a b
    exact LinearMap.congr_fun he z

end Comparison

theorem initialCoordinates_conditional : Specs.Expected.initialCoordinates.{u} := by
  intro ι inst d hd B F D C P M E K A x y f hf
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := degreeZeroScalarLines E A.adapter
  let base (p : ℕ) (e : {e : ι →₀ ℕ // weight d e = (p : ℤ)}) : Grade B.space p :=
    gradedClass (gradedProduct y e.val.toMultiset)
      (Int.ofNat_inj.mp ((baseProduct_degree y e.val).trans e.property))
  let fib (q : ℕ) (s : {s : Finset ι // sumDegree d s = (q : ℤ)}) : Grade (fiber B) q :=
    gradedClass (gradedProduct x s.val.val)
      (Int.ofNat_inj.mp ((fiberProduct_degree x s.val).trans s.property))
  have base_mk p e : GradedMonoid.mk p (base p e) = gradedProduct y e.val.toMultiset :=
    mk_gradedClass _ _
  have fib_mk q s : GradedMonoid.mk q (fib q s) = gradedProduct x s.val.val :=
    mk_gradedClass _ _
  have base_img (p : ℕ) (i : ModelIndex d 0 p 0) :
      f.app 0 p 0 (K.basis 0 p 0 i) =
        secondPageBaseEdge E A.adapter b p (base p (initialBaseIndices d hd p i)) := by
    have h := initial_image hd K A x y f hf p 0 (initialBaseIndices d hd p i)
      ⟨∅, by simp [sumDegree]⟩ (base p _) (cupUnit (fiber B)) (base_mk p _).symm rfl
    rw [← baseIndex_pair hd p i] at h
    erw [Equiv.symm_apply_apply] at h
    rw [baseEdge_apply E A.adapter b hb]
    exact h
  have fib_img (q : ℕ) (i : ModelIndex d 0 0 q) :
      f.app 0 0 q (K.basis 0 0 q i) =
        secondPageFiberEdge E A.adapter a q (fib q (initialFiberIndices d hd q i)) := by
    have h := initial_image hd K A x y f hf 0 q ⟨0, by simp [weight, Finsupp.sum]⟩
      (initialFiberIndices d hd q i) (cupUnit B.space) (fib q _) rfl (fib_mk q _).symm
    rw [← fiberIndex_pair hd q i] at h
    erw [Equiv.symm_apply_apply] at h
    rw [fiberEdge_apply E A.adapter a ha]
    exact h
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · intro p i
    rw [base_img, LinearEquiv.symm_apply_apply]
    exact (congrArg (cupInclusion B.space) (base_mk p _)).trans (polynomialProduct y _)
  · intro q i
    rw [fib_img, LinearEquiv.symm_apply_apply]
    exact (congrArg (cupInclusion (fiber B)) (fib_mk q _)).trans (squarefreeProduct_eq x _)
  · let T := tensorDescriptionOfBasis hd K A f (secondPageTensor E A.adapter a b) (by
      intro p q i j
      rw [base_img, fib_img]
      simp only [secondPageTensor, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        LinearEquiv.symm_apply_apply]
      exact initial_image hd K A x y f hf p q _ _ _ _ (base_mk p _).symm (fib_mk q _).symm)
    exact ⟨T, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end JointGeometry.TransgressiveInitialCoordinates

universe v8_closure_e8cc3fe000897f4c_u0
noncomputable def _root_.«JointGeometry».«TransgressiveInitialCoordinates».«evaluate» : _root_.«JointGeometry».«TransgressiveInitialCoordinates».«Specs».«evaluate_type».{v8_closure_e8cc3fe000897f4c_u0} :=
  @_root_.«JointGeometry».«TransgressiveInitialCoordinates».«evaluate_conditional».{v8_closure_e8cc3fe000897f4c_u0}
theorem _root_.«JointGeometry».«TransgressiveInitialCoordinates».«initialCoordinates» : _root_.«JointGeometry».«TransgressiveInitialCoordinates».«Specs».«Expected».«initialCoordinates».{v8_closure_e8cc3fe000897f4c_u0} :=
  @_root_.«JointGeometry».«TransgressiveInitialCoordinates».«initialCoordinates_conditional».{v8_closure_e8cc3fe000897f4c_u0}
