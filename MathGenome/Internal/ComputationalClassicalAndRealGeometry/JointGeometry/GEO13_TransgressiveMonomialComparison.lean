import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveMonomialComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TransgressiveComparisonModel

/-! Products of the chosen generators give an additive comparison on all pages. -/

noncomputable section

open CategoryTheory AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open scoped TensorProduct BigOperators

universe u

set_option maxHeartbeats 3000000

namespace JointGeometry.TransgressiveMonomialComparison

open JointGeometry.ComparisonPages (length)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (fiber)
open JointGeometry.PathSerre.Specs (pathCochains SecondPage)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object)
open JointGeometry.TransgressiveBasis.Specs (Cohomology)
open JointGeometry.TransgressiveActualPages.Specs
open JointGeometry.TransgressivePageIdentification.Specs
open JointGeometry.TransgressiveComparisonModel.Koszul
open JointGeometry.TransgressiveMonomialComparison.Specs

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
  {C : PageCohomology.Data F D} {P : FilteredPairing F F F} {M : PagePairing P D D D}
  {E : SecondPage D P M}

private theorem reindex_heq {R : Type} [CommRing R] (V : ℤ → ℤ → ModuleCat.{u} R)
    {p n s m : ℤ} (hp : p = s) (hn : n = m) (a : V p n) :
    HEq (reindex V hp hn a) a := by
  subst s
  subst m
  rfl

private theorem generatorPages_of_normalized {d : ℕ} {x : Cohomology (fiber B) d}
    {y : Cohomology B.space (d+1)} (h : NormalizedTransgression C E d x y) :
    Nonempty (GeneratorPages C E d x y) := by
  obtain ⟨b,z,c,_,_,_,_,_,a,v,ha,hv,_,_,hshort,hnext,hd⟩ := h
  refine ⟨⟨a, v, (heq_of_eq ha).trans (reindex_heq _ _ _ _), hv,
    fun r hr h => (hshort r hr h).2, hnext, ?_⟩⟩
  intro r hr he
  subst r
  exact (reindex_heq _ _ _ _).symm.trans (heq_of_eq hd)

private theorem includeGrade_heq {r : ℕ} {i j : ℤ × ℤ} (h : i = j)
    {a : Component D r i} {b : Component D r j} (hab : HEq a b) :
    includeGrade D r i a = includeGrade D r j b :=
  by
  subst j
  exact congrArg (includeGrade D r i) (eq_of_heq hab)

private def castGrade {r : ℕ} {i j : ℤ × ℤ} (h : i = j)
    (a : Component D r i) : Component D r j :=
  eqToHom (congrArg (Component D r) h) a

private theorem includeGrade_cast {r : ℕ} {i j : ℤ × ℤ} (h : i = j)
    (a : Component D r i) :
    includeGrade D r j (castGrade (D := D) (r := r) h a) = includeGrade D r i a := by
  subst j
  rfl

private theorem castGrade_rel {r t : ℕ} (R : ∀ i, Component D r i → Component D t i → Prop)
    {i j : ℤ × ℤ} (h : i = j) (v : Component D r i) (w : Component D t i)
    (hvw : R i v w) : R j (castGrade (D := D) (r := r) h v) (castGrade (D := D) (r := t) h w) := by
  subst j
  exact hvw

private def foldTotal (L : Laws C M E) {I : Type u} (r : ℕ) (f : I → Total D r)
    (a : Total D r) (s : Multiset I) : Total D r :=
  letI : Std.Commutative (totalMul M r) := ⟨L.mul_comm r⟩
  letI : Std.Associative (totalMul M r) := ⟨L.mul_assoc r⟩
  (s.map f).fold (totalMul M r) a

/-- A multiplicatively closed relation between homogeneous components is
preserved when folding matching homogeneous factors into related seeds. -/
private theorem fold_homogeneous_relation (L : Laws C M E) {I : Type u} {r t : ℕ}
    (R : ∀ i, Component D r i → Component D t i → Prop)
    (hm : ∀ i j (a : Component D r i) (a' : Component D t i)
      (b : Component D r j) (b' : Component D t j),
      R i a a' → R j b b' →
        R (i+j) (homogeneousMul M r i j a b) (homogeneousMul M t i j a' b'))
    (deg : I → ℤ × ℤ) (x : ∀ i, Component D r (deg i))
    (x' : ∀ i, Component D t (deg i)) (j : ℤ × ℤ)
    (a : Component D r j) (a' : Component D t j) (ha : R j a a')
    (s : Multiset I) (hx : ∀ i ∈ s, R (deg i) (x i) (x' i)) :
    ∃ (b : Component D r ((s.map deg).sum + j))
      (b' : Component D t ((s.map deg).sum + j)),
      R _ b b' ∧
      includeGrade D r _ b =
        foldTotal L r (fun i => includeGrade D r (deg i) (x i)) (includeGrade D r j a) s ∧
      includeGrade D t _ b' =
        foldTotal L t (fun i => includeGrade D t (deg i) (x' i)) (includeGrade D t j a') s := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : j = ((0 : Multiset I).map deg).sum + j := by simp
    exact ⟨castGrade (D := D) (r := r) h a, castGrade (D := D) (r := t) h a',
      castGrade_rel (D := D) (r := r) (t := t) R h a a' ha,
      by rw [includeGrade_cast]; rfl, by rw [includeGrade_cast]; rfl⟩
  | cons i s ih =>
    obtain ⟨v,w,hvw,hv,hw⟩ := ih (fun k hk => hx k (by simp [hk]))
    have h : deg i + ((s.map deg).sum + j) = (((i ::ₘ s).map deg).sum + j) := by
      simp [add_assoc]
    refine ⟨castGrade (D := D) (r := r) h _, castGrade (D := D) (r := t) h _,
      castGrade_rel (D := D) (r := r) (t := t) R h _ _ (hm _ _ _ _ _ _ (hx i (by simp)) hvw), ?_, ?_⟩
    · simp only [includeGrade_cast, foldTotal, Multiset.map_cons, Multiset.fold_cons_left] at hv ⊢
      rw [← hv, L.mul_homogeneous]
    · simp only [includeGrade_cast, foldTotal, Multiset.map_cons, Multiset.fold_cons_left] at hw ⊢
      rw [← hw, L.mul_homogeneous]

section Monomials

variable {ι : Type u} [DecidableEq ι] {d : ι → ℕ}
  {x : ∀ i, Cohomology (fiber B) (d i)} {y : ∀ i, Cohomology B.space (d i+1)}
  (L : Laws C M E)
  (g : ∀ i, GeneratorPages C E (d i) (x i) (y i)) (o : ∀ t : ℤ, object D t 0 0)

private abbrev baseGrade (d : ι → ℕ) (i : ι) : ℤ × ℤ :=
  (((d i + 1 : ℕ) : ℤ), ((d i + 1 : ℕ) : ℤ))

private abbrev fiberGrade (d : ι → ℕ) (i : ι) : ℤ × ℤ := (0, (d i : ℤ))

private theorem monomialGrade {r : ℕ} {p q : ℤ} (a : ModelIndex d r p q) :
    (a.2.val.val.map (fiberGrade d)).sum +
      ((baseFactors a.1 a.2.val).map (baseGrade d)).sum = (p,p+q) := by
  have h := (factorDegrees d).1 r p q a
  have base_sum (s : Multiset ι) :
      (s.map (baseGrade d)).sum =
        ((s.map (fun i => (d i : ℤ)+1)).sum, (s.map (fun i => (d i : ℤ)+1)).sum) := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons i s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      simp [Prod.mk_add_mk]
  have fiber_sum (s : Multiset ι) :
      (s.map (fiberGrade d)).sum = (0, (s.map (fun i => (d i : ℤ))).sum) := by
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons i s ih => simp [fiberGrade, ih, Prod.mk_add_mk]
  rw [base_sum, fiber_sum, h.1, h.2]
  simp [Prod.mk_add_mk, add_comm]

private theorem monomial_homogeneous_relation {r t : ℕ} {m : ι →₀ ℕ} {s : Finset ι}
    (R : ∀ i, Component D r i → Component D t i → Prop)
    (hm : ∀ i j (a : Component D r i) (a' : Component D t i)
      (b : Component D r j) (b' : Component D t j),
      R i a a' → R j b b' →
        R (i+j) (homogeneousMul M r i j a b) (homogeneousMul M t i j a' b'))
    (ho : R (0,0) (o (length r)) (o (length t)))
    (hb : ∀ i ∈ baseFactors m s, R (baseGrade d i) ((g i).baseClass (length r))
      ((g i).baseClass (length t)))
    (hf : ∀ i ∈ s, R (fiberGrade d i) ((g i).fiberClass (length r))
      ((g i).fiberClass (length t)))
    {j : ℤ × ℤ} (hj : (s.val.map (fiberGrade d)).sum +
      ((baseFactors m s).map (baseGrade d)).sum = j) :
    ∃ (a : Component D r j) (b : Component D t j), R j a b ∧
      includeGrade D r j a = monomialTotal L g o r m s ∧
      includeGrade D t j b = monomialTotal L g o t m s := by
  obtain ⟨a,b,hab,ha,hb'⟩ := fold_homogeneous_relation L (r := r) (t := t) R hm (baseGrade d)
    (fun i => (g i).baseClass (length r)) (fun i => (g i).baseClass (length t))
    (0,0) (o (length r)) (o (length t)) ho (baseFactors m s) hb
  obtain ⟨v,w,hvw,hv,hw⟩ := fold_homogeneous_relation L (r := r) (t := t) R hm (fiberGrade d)
    (fun i => (g i).fiberClass (length r)) (fun i => (g i).fiberClass (length t))
    _ a b hab s.val hf
  have h : (s.val.map (fiberGrade d)).sum +
      (((baseFactors m s).map (baseGrade d)).sum + (0,0)) = j := by
    change _ + (_ + (0 : ℤ × ℤ)) = j
    rwa [add_zero]
  refine ⟨castGrade (D := D) (r := r) h v, castGrade (D := D) (r := t) h w, ?_, ?_, ?_⟩
  · exact castGrade_rel (D := D) (r := r) (t := t) R h v w hvw
  · exact (includeGrade_cast (D := D) (r := r) h v).trans (hv.trans (congrArg
      (fun seed => foldTotal L r (fun i => (g i).fiberTotal r) seed s.val) ha))
  · exact (includeGrade_cast (D := D) (r := t) h w).trans (hw.trans (congrArg
      (fun seed => foldTotal L t (fun i => (g i).fiberTotal t) seed s.val) hb'))

private theorem monomial_homogeneous {r : ℕ} {p q : ℤ} (a : ModelIndex d r p q) :
    ∃ v : Component D r (p,p+q),
      includeGrade D r (p,p+q) v = monomialTotal L g o r a.1 a.2.val := by
  obtain ⟨v,_,_,hv,_⟩ := monomial_homogeneous_relation L g o
    (r := r) (t := r) (m := a.1) (s := a.2.val) (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ => trivial) (fun _ _ => trivial) (monomialGrade a)
  exact ⟨v,hv⟩

private theorem two_le_length (r : ℕ) : 2 ≤ length r := by unfold length; omega

private theorem length_succ (r : ℕ) : length (r+1) = length r + 1 := by
  unfold length
  omega

private theorem successor_mul_transport (laws : Laws C M E) (r : ℕ) {t : ℤ} (ht : t = length r + 1)
    (i j : ℤ × ℤ) (a : Component D r i) (b : Component D r j)
    (a' : object D t i.1 i.2) (b' : object D t j.1 j.2)
    (ha : PageSuccessor C (length r) i.1 i.2 (length_nonneg r)
      a (eqToHom (congrArg (fun l => object D l i.1 i.2) ht) a'))
    (hb : PageSuccessor C (length r) j.1 j.2 (length_nonneg r)
      b (eqToHom (congrArg (fun l => object D l j.1 j.2) ht) b')) :
    PageSuccessor C (length r) (i+j).1 (i+j).2 (length_nonneg r)
      (homogeneousMul M r i j a b)
      (eqToHom (congrArg (fun l => object D l (i+j).1 (i+j).2) ht)
        (M.mul t (by have := two_le_length r; omega) i.1 i.2 j.1 j.2 a' b')) := by
  subst t
  exact laws.successor_mul (length r) (by have := two_le_length r; omega)
    i.1 i.2 j.1 j.2 a a' b b' ha hb

private theorem successor_from_family (r : ℕ) (p n : ℤ) {t : ℤ} (ht : t = length r + 1)
    (a : ∀ k : ℤ, object D k p n)
    (h : PageSuccessor C (length r) p n (length_nonneg r) (a (length r)) (a (length r+1))) :
    PageSuccessor C (length r) p n (length_nonneg r) (a (length r))
      (eqToHom (congrArg (fun k => object D k p n) ht) (a t)) := by
  subst t
  exact h

private theorem monomial_successor
    (ho : ∀ t (ht : 2 ≤ t), o t ≠ 0 ∧ PageSuccessor C t 0 0 (by omega) (o t) (o (t+1)))
    {r : ℕ} {p q : ℤ} (a : ModelIndex d (r+1) p q) :
    ∃ (v : Component D r (p,p+q)) (w : Component D (r+1) (p,p+q)),
      PageSuccessor C (length r) p (p+q) (length_nonneg r) v
        (eqToHom (congrArg (fun k => object D k p (p+q)) (length_succ r)) w) ∧
      includeGrade D r (p,p+q) v = monomialTotal L g o r a.1 a.2.val ∧
      includeGrade D (r+1) (p,p+q) w = monomialTotal L g o (r+1) a.1 a.2.val := by
  let R (i : ℤ × ℤ) (v : Component D r i) (w : Component D (r+1) i) :=
    PageSuccessor C (length r) i.1 i.2 (length_nonneg r) v
      (eqToHom (congrArg (fun k => object D k i.1 i.2) (length_succ r)) w)
  refine monomial_homogeneous_relation L g o (r := r) (t := r+1)
    (m := a.1) (s := a.2.val) R (fun i j v v' w w' hv hw => ?_)
    (successor_from_family r 0 0 (length_succ r) o (ho _ (two_le_length r)).2)
    (fun i _ => successor_from_family r _ _ (length_succ r) (g i).baseClass
      ((g i).base_next _ (two_le_length r)))
    (fun i hi => successor_from_family r _ _ (length_succ r) (g i).fiberClass
      ((g i).fiber_next _ (two_le_length r) (by
        have h := ((factorDegrees d).2 r p q a).2 i hi
        push_cast
        exact h))) (monomialGrade a)
  exact successor_mul_transport L r (length_succ r) i j v w v' w' hv hw

private theorem differential_of_successor (laws : Laws C M E) (r : ℕ) (i : ℤ × ℤ)
    (a : Component D r i) (a' : object D (length r+1) i.1 i.2)
    (h : PageSuccessor C (length r) i.1 i.2 (length_nonneg r) a a') :
    totalDifferential D r (includeGrade D r i a) = 0 := by
  rw [laws.differential_homogeneous]
  have hz := laws.successor_closed (length r) i.1 i.2 (length_nonneg r) a a' h
  change homogeneousDifferential D r i a = 0 at hz
  rw [hz, map_zero]

private theorem monomial_derivative
    (ho : ∀ t (ht : 2 ≤ t), o t ≠ 0 ∧ PageSuccessor C t 0 0 (by omega) (o t) (o (t+1)))
    {r : ℕ} {p q : ℤ} (a : ModelIndex d r p q) :
    totalDifferential D r (monomialTotal L g o r a.1 a.2.val) =
      ∑ i ∈ active d r a.1 ∩ a.2.val, monomialTotal L g o r a.1 (a.2.val.erase i) := by
  let : Std.Commutative (totalMul M r) := ⟨L.mul_comm r⟩
  let : Std.Associative (totalMul M r) := ⟨L.mul_assoc r⟩
  change (totalDifferential D r).toAddMonoidHom _ = _
  refine foldMonomial_derivative (totalMul M r) (totalDifferential D r).toAddMonoidHom
    (L.leibniz r) (fun v => ?_) (L.mul_add r)
    (fun i => (g i).baseTotal r) (fun i => (g i).fiberTotal r)
    (includeGrade D r (0,0) (o (length r))) ?_ a.1 a.2.val (active d r a.1)
    a.2.property.2.1 (fun i => ?_) (fun i hi => ?_)
  · unfold totalMul
    let _ := grading (A := Component D r) (homogeneousMul M r)
    exact zero_mul v
  · exact differential_of_successor L r (0,0) (o (length r)) (o (length r+1))
      (ho _ (two_le_length r)).2
  · exact differential_of_successor L r (baseGrade d i)
      ((g i).baseClass (length r)) ((g i).baseClass (length r+1))
      ((g i).base_next _ (two_le_length r))
  · change totalDifferential D r ((g i).fiberTotal r) =
      if i ∈ active d r a.1 then (g i).baseTotal r else 0
    have hs := a.2.property.2.1 hi
    by_cases ha : i ∈ active d r a.1
    · rw [ite_eq_left ha]
      have ht : length r = ((d i+1 : ℕ) : ℤ) := by
        push_cast
        exact ((mem_active d r a.1 i).mp ha).2.symm
      rw [L.differential_homogeneous]
      apply includeGrade_heq (D := D) (r := r)
        (i := fiberGrade d i + (length r,1)) (j := baseGrade d i)
      · change (0 + length r, (d i : ℤ) + 1) =
          (((d i+1 : ℕ) : ℤ), ((d i+1 : ℕ) : ℤ))
        push_cast at ht ⊢
        rw [zero_add, ht]
      · exact (g i).transgresses (length r) (length_nonneg r) ht
    · rw [ite_eq_right ha]
      have hle := a.2.property.1 i hs
      have hne : (d i : ℤ) + 1 ≠ length r := fun h =>
        ha ((mem_active d r a.1 i).mpr ⟨hs,h⟩)
      have hlt : length r < ((d i+1 : ℕ) : ℤ) := by push_cast; omega
      exact differential_of_successor L r (fiberGrade d i)
        ((g i).fiberClass (length r)) ((g i).fiberClass (length r+1))
        ((g i).fiber_next _ (two_le_length r) hlt)

private theorem embed_outgoing (laws : Laws C M E) (A : Adapter D C) (r : ℕ) (p q : ℤ)
    (v : A.pages.term r p q) :
    A.embed r (p + length r) (q + 1 - length r) (A.pages.outgoing r p q v) =
      totalDifferential D r (A.embed r p q v) := by
  change includeGrade D r _ _ = totalDifferential D r (includeGrade D r _ _)
  rw [laws.differential_homogeneous]
  have hgrade : (p + length r, p + length r + (q + 1 - length r)) =
      (p,p+q) + (length r,1) :=
    Prod.ext rfl (by change p + length r + (q + 1 - length r) = p + q + 1; omega)
  have hout := A.outgoing r p q v
  change HEq _ (homogeneousDifferential D r (p,p+q) (A.component r p q v)) at hout
  exact includeGrade_heq (D := D) (r := r) hgrade hout

variable (K : ModelData d) (A : Adapter D C)

private def monomialMap (r : ℕ) (p q : ℤ) : K.pages.term r p q →ₗ[F₂] A.pages.term r p q :=
  (K.basis r p q).constr F₂ fun a =>
    (A.component r p q).symm (monomial_homogeneous L g o a).choose

private theorem monomialMap_basis (r : ℕ) (p q : ℤ) (a : ModelIndex d r p q) :
    A.embed r p q (monomialMap L g o K A r p q (K.basis r p q a)) =
      monomialTotal L g o r a.1 a.2.val := by
  rw [monomialMap, Module.Basis.constr_basis]
  change includeGrade D r (p,p+q)
    ((A.component r p q) ((A.component r p q).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (monomial_homogeneous L g o a).choose_spec

private theorem monomialMap_comm
    (ho : ∀ t (ht : 2 ≤ t), o t ≠ 0 ∧ PageSuccessor C t 0 0 (by omega) (o t) (o (t+1)))
    (r : ℕ) (p q s t : ℤ) (a : ModelIndex d r p q) :
    A.pages.d r p q s t (monomialMap L g o K A r p q (K.basis r p q a)) =
      monomialMap L g o K A r s t (K.pages.d r p q s t (K.basis r p q a)) := by
  by_cases hs : s = p+length r
  · by_cases ht : t = q+1-length r
    · subst s
      subst t
      apply A.embed_injective
      change A.embed r _ _ (A.pages.outgoing r p q _) =
        A.embed r _ _ (monomialMap L g o K A r _ _ (K.pages.outgoing r p q _))
      rw [embed_outgoing L, monomialMap_basis, monomial_derivative L g o ho, K.outgoing_basis,
        map_sum, map_sum]
      simp only [monomialMap_basis, replaceFactor]
      exact (Finset.sum_attach (active d r a.1 ∩ a.2.val)
        (fun i => monomialTotal L g o r a.1 (a.2.val.erase i))).symm
    · rw [A.pages.shape _ _ _ _ _ (Or.inr ht), K.pages.shape _ _ _ _ _ (Or.inr ht)]
      simp
  · rw [A.pages.shape _ _ _ _ _ (Or.inl hs), K.pages.shape _ _ _ _ _ (Or.inl hs)]
    simp

private theorem monomialMap_next
    (ho : ∀ t (ht : 2 ≤ t), o t ≠ 0 ∧ PageSuccessor C t 0 0 (by omega) (o t) (o (t+1)))
    (r : ℕ) (p q : ℤ) (a : ModelIndex d (r+1) p q) (z : A.pages.Cycles r p q)
    (hz : z.val = monomialMap L g o K A r p q
      (K.cycleSection r p q (K.basis (r+1) p q a)).val) :
    A.pages.next r p q z = monomialMap L g o K A (r+1) p q (K.basis (r+1) p q a) := by
  obtain ⟨v,w,hvw,hv,hw⟩ := monomial_successor L g o ho a
  let v' := (A.component r p q).symm v
  let w' := (A.component (r+1) p q).symm w
  have hv' : v' = monomialMap L g o K A r p q (K.basis r p q (previousIndex d a)) := by
    apply A.embed_injective
    rw [monomialMap_basis]
    change includeGrade D r (p,p+q) ((A.component r p q) ((A.component r p q).symm v)) = _
    rwa [LinearEquiv.apply_symm_apply]
  have hw' : w' = monomialMap L g o K A (r+1) p q (K.basis (r+1) p q a) := by
    apply A.embed_injective
    rw [monomialMap_basis]
    change includeGrade D (r+1) (p,p+q)
      ((A.component (r+1) p q) ((A.component (r+1) p q).symm w)) = _
    rwa [LinearEquiv.apply_symm_apply]
  have h : PageSuccessor C (length r) p (p+q) (length_nonneg r) (A.component r p q v')
      (eqToHom (congrArg (fun k => object D k p (p+q)) (length_succ r))
        (A.component (r+1) p q w')) := by
    dsimp only [v', w']
    simpa only [LinearEquiv.apply_symm_apply] using hvw
  obtain ⟨z', hz', hs⟩ := (A.successor r p q v' w').mp h
  rw [K.cycleSection_basis, ← hv'] at hz
  have e : z = z' := Subtype.ext (hz.trans hz'.symm)
  rw [e, hs, hw']

end Monomials

theorem monomialComparison_conditional : Expected.monomialComparison.{u} := by
  intro ι _ d B F D C P M E K A x y hn ho
  let g : ∀ i, GeneratorPages C E (d i) (x i) (y i) :=
    fun i => (generatorPages_of_normalized (hn i)).some
  obtain ⟨o, ho₀, ho⟩ := ho
  obtain ⟨f, hf⟩ := basisComparison d K A.adapter.pages (monomialMap A.laws g o K A.adapter)
    (monomialMap_comm A.laws g o K A.adapter ho) (monomialMap_next A.laws g o K A.adapter ho)
  have happ (r : ℕ) (p q : ℤ) (a : ModelIndex d r p q) :
      A.adapter.embed r p q (f.app r p q (K.basis r p q a)) =
        monomialTotal A.laws g o r a.1 a.2.val := by
    rw [hf, monomialMap_basis]
  refine ⟨g, o, f, ?_, ?_, ho₀, ho, happ, ?_⟩
  · intro i
    exact includeGrade_heq (D := D) (r := 0) (i := fiberGrade d i)
      (j := (0, ((0 + d i : ℕ) : ℤ))) (Prod.ext rfl (by simp)) (g i).fiber_initial
  · intro i
    exact includeGrade_heq (D := D) (r := 0) (i := baseGrade d i)
      (j := (((d i+1 : ℕ) : ℤ), (((d i+1)+0 : ℕ) : ℤ)))
      rfl (heq_of_eq (g i).base_initial)
  · intro r
    apply includeGrade_injective D r (0,0)
    exact (happ r 0 0 (emptyIndex d r)).trans (by
      simp [monomialTotal, foldMonomial, emptyIndex, baseFactors, fiberIndicator])

end JointGeometry.TransgressiveMonomialComparison

universe v8_closure_0c4dfbbc11ea571d_u0
theorem _root_.«JointGeometry».«TransgressiveMonomialComparison».«monomialComparison» : _root_.«JointGeometry».«TransgressiveMonomialComparison».«Specs».«Expected».«monomialComparison».{v8_closure_0c4dfbbc11ea571d_u0} :=
  @_root_.«JointGeometry».«TransgressiveMonomialComparison».«monomialComparison_conditional».{v8_closure_0c4dfbbc11ea571d_u0}
