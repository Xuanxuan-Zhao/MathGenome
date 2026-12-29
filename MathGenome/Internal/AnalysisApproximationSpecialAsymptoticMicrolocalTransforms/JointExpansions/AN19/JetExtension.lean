import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SmoothPresentation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HolomorphicJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.JetExtension
import Mathlib.RingTheory.Filtration

noncomputable section
namespace JointExpansions.AN19
open ExtensionSpec AlgebraicSpec ParameterSpec OperatorSpec

theorem orderCriterion : ExtensionSpec.orderCriterion := by
  intro S _ k
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    change (∀ a : S, orderLt k (difference a P)) ↔ ∀ a : S, (P * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * P) ∈ below k
    exact forall_congr' fun a => ih (difference a P)

namespace JetExtension
variable {R S : Type} [CommRing R] [CommRing S]

/-- Applying an operator of order strictly less than k loses at most k
powers of any ideal. The extra power simplifies the zero case. -/
lemma adic (I : Ideal S) (k : ℕ) (P : AddMonoid.End S) (hP : P ∈ below k)
    (d : ℕ) {x : S} (hx : x ∈ I ^ (k+d)) : P x ∈ I ^ d := by
  induction k generalizing d P x with
  | zero =>
    have h : P = 0 := hP
    rw [h]
    exact Ideal.zero_mem _
  | succ k ih =>
    induction d generalizing x with
    | zero => simp
    | succ d hd =>
      rw [← Nat.add_assoc, pow_succ'] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hc := ih (P * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * P)
          (hP a) (d+1) (x := b) (by rw [show k+(d+1) = k+1+d by omega]; exact hb)
        change P (a*b) - a * P b ∈ I ^ (d+1) at hc
        have H : a * P b ∈ I ^ (d+1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul ha (hd hb)
        simpa only [sub_add_cancel] using Ideal.add_mem _ hc H
      · intro u v hu hv
        rw [map_add]
        exact Ideal.add_mem _ hu hv

def Dense (φ : R →+* S) (I : Ideal S) : Prop :=
  ∀ (d : ℕ) (x : S), ∃ y, x - φ y ∈ I ^ d

lemma denseOfJets {m : ℕ} (φ : R →+* S) (I : Ideal S)
    (z : affinePolynomials m →+* R) (h : jets I (φ.comp z)) : Dense φ I := by
  intro d x
  obtain ⟨E,hE⟩ := h d
  obtain ⟨a,ha⟩ := E.surjective (Ideal.Quotient.mk _ x)
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hE] at ha
  exact ⟨z P, Ideal.Quotient.eq.mp ha.symm⟩

lemma extOfDense {φ : R →+* S} {I : Ideal S} (h : Dense φ I)
    (sep : ⨅ d : ℕ, I ^ d = ⊥) {c : ℂ →+* S} {P Q : localOperators c}
    (he : ∀ a, P.val (φ a) = Q.val (φ a)) : P = Q := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  obtain ⟨k,hk⟩ := (P-Q).property.2
  apply AddMonoidHom.ext
  intro x
  change (P-Q).val x = 0
  suffices (P-Q).val x ∈ ⨅ d : ℕ, I ^ d by rwa [sep, Ideal.mem_bot] at this
  rw [Submodule.mem_iInf]
  intro d
  obtain ⟨y,hy⟩ := h (k+d) x
  have e : (P-Q).val (φ y) = 0 := sub_eq_zero.mpr (he y)
  simpa only [map_sub,e,sub_zero] using adic I k _ hk d hy

variable (c : ℂ →+* R) (φ : R →+* S)

def Extends (P : localOperators c) (Q : localOperators (φ.comp c)) : Prop :=
  ∀ a, Q.val (φ a) = φ (P.val a)

lemma assemble {I : Ideal S} (h : Dense φ I) (sep : ⨅ d : ℕ, I ^ d = ⊥)
    (lift : ∀ P : localOperators c, ∃ Q : localOperators (φ.comp c), Extends c φ P Q ∧
      ∀ k, P ∈ localOrder c k → Q ∈ localOrder (φ.comp c) k) :
    ∃ E : localOperators c →+* localOperators (φ.comp c),
      (∀ P, Extends c φ P (E P)) ∧
      (∀ k P, P ∈ localOrder c k → E P ∈ localOrder (φ.comp c) k) ∧
      ∀ a P, E (scale c a P) = pureOp c φ E (φ a) P := by
  choose F hF hf using lift
  let E : localOperators c →+* localOperators (φ.comp c) :=
    { toFun := F
      map_zero' := extOfDense h sep fun x => (hF 0 x).trans (map_zero φ)
      map_one' := extOfDense h sep fun x => hF 1 x
      map_add' := fun P Q => extOfDense h sep fun x => by
        change (F (P+Q)).val (φ x) = (F P).val (φ x) + (F Q).val (φ x)
        rw [hF (P+Q) x, hF P x, hF Q x]
        exact map_add φ _ _
      map_mul' := fun P Q => extOfDense h sep fun x => by
        change (F (P*Q)).val (φ x) = (F P).val ((F Q).val (φ x))
        rw [hF (P*Q) x, hF Q x, hF P _]
        rfl }
  refine ⟨E,hF,fun k P => hf P k,fun a P => extOfDense h sep fun x => ?_⟩
  change (F (scale c a P)).val (φ x) = φ a * (F P).val (φ x)
  rw [hF _ x, hF P x]
  exact map_mul φ _ _

lemma pure_mul (E : localOperators c →+* localOperators (φ.comp c))
    (b : S) (P Q : localOperators c) :
    pureOp c φ E b (P*Q) = pureOp c φ E b P * E Q := by
  unfold pureOp
  rw [map_mul]
  rfl

lemma exhaust (P : localOperators c) : ∃ k : ℕ, P ∈ localOrder c k := by
  obtain ⟨k,h⟩ := P.property.2
  exact ⟨k, below_mono (show k ≤ ((k : ℤ)+1).toNat by omega) h⟩

lemma monotoneOrder : Monotone (localOrder c) := by
  intro k l h P hP
  exact below_mono (show (k+1).toNat ≤ (l+1).toNat by omega) hP

lemma scale_mem (k : ℤ) (P : localOperators c) (a : R) (h : P ∈ localOrder c k) :
    scale c a P ∈ localOrder c k := by
  have hM : AddMonoid.End.mulLeft a ∈ below 1 := by
    intro b
    change AddMonoid.End.mulLeft a * AddMonoid.End.mulLeft b -
        AddMonoid.End.mulLeft b * AddMonoid.End.mulLeft a = 0
    exact sub_eq_zero.mpr (AddMonoidHom.ext fun x => mul_left_comm a b x)
  have e := below_product 1 (k+1).toNat hM (P := AddMonoid.End.mulLeft a) (Q := P.val) h
  rw [show 1+(k+1).toNat-1 = (k+1).toNat by omega] at e
  exact e

variable (E : localOperators c →+* localOperators (φ.comp c))

/-- Finite reconstruction in each order. Different orders need not
use compatible index sets or choices of generators. -/
structure Reconstruction (k : ℕ) where
  ι : Type
  [finite : Fintype ι]
  op : ι → localOperators c
  mem : ∀ i, op i ∈ localOrder c k
  left : ι → localOperators c →+ R
  right : ι → localOperators (φ.comp c) →+ S
  alg : ∀ P ∈ localOrder c k, P = ∑ i, scale c (left i P) (op i)
  an : ∀ T ∈ localOrder (φ.comp c) k, T = ∑ i, pureOp c φ E (right i T) (op i)
  compat : ∀ b P i, right i (pureOp c φ E b P) = b * φ (left i P)

attribute [instance] Reconstruction.finite

variable (D : ∀ k, Reconstruction c φ E k)
include D in
lemma imageOrder (he : ∀ k P, P ∈ localOrder c k → E P ∈ localOrder (φ.comp c) k)
    (k : ℤ) : localOrder (φ.comp c) k =
    AddSubgroup.closure {T | ∃ b P, P ∈ localOrder c k ∧ T = pureOp c φ E b P} := by
  apply le_antisymm
  · intro T hT
    by_cases h : k < 0
    · change T.val ∈ below (k+1).toNat at hT
      rw [show (k+1).toNat = 0 by omega] at hT
      rw [show T = 0 from Subtype.ext hT]
      exact AddSubgroup.zero_mem _
    lift k to ℕ using le_of_not_gt h
    rw [(D k).an T hT]
    apply AddSubgroup.sum_mem
    intro i _
    exact AddSubgroup.subset_closure ⟨_,_,(D k).mem i,rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro T ⟨b,P,hP,rfl⟩
    exact scale_mem _ _ _ b (he k P hP)

section
variable {N : Type} [AddCommGroup N] (f : S →+ localOperators c →+ N)
  (bal : ∀ b a P, f (b * φ a) P = f b (scale c a P))

def truncate (k : ℕ) : localOperators (φ.comp c) →+ N where
  toFun T := ∑ i, f ((D k).right i T) ((D k).op i)
  map_zero' := by simp
  map_add' T U := by simp [Finset.sum_add_distrib]

include bal in
lemma truncate_pure (k : ℕ) (b : S) (P : localOperators c) (hP : P ∈ localOrder c k) :
    truncate c φ E D f k (pureOp c φ E b P) = f b P := by
  change ∑ i, f ((D k).right i (pureOp c φ E b P)) ((D k).op i) = _
  simp only [(D k).compat,bal,← map_sum]
  exact congrArg (f b) ((D k).alg P hP).symm

include bal in
lemma truncate_stable {k l : ℕ} (h : k ≤ l) (T : localOperators (φ.comp c))
    (hT : T ∈ localOrder (φ.comp c) k) :
    truncate c φ E D f l T = truncate c φ E D f k T := by
  rw [(D k).an T hT, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [truncate_pure c φ E D f bal l _ _ (monotoneOrder c (Int.ofNat_le.mpr h) ((D k).mem i)),
    truncate_pure c φ E D f bal k _ _ ((D k).mem i)]
end

include D in
theorem tensorOfReconstruction
    (he : ∀ k P, P ∈ localOrder c k → E P ∈ localOrder (φ.comp c) k) :
    filteredTensor c φ E := by
  refine ⟨?_,pure_mul c φ E,imageOrder c φ E D he⟩
  intro N _ f bal
  choose ord hord using exhaust (φ.comp c)
  let F := fun T => truncate c φ E D f (ord T) T
  have stable (k : ℕ) (T) (hT : T ∈ localOrder (φ.comp c) k) :
      F T = truncate c φ E D f k T := by
    rcases le_total k (ord T) with h|h
    · exact truncate_stable c φ E D f bal h T hT
    · exact (truncate_stable c φ E D f bal h T (hord T)).symm
  let L : localOperators (φ.comp c) →+ N :=
    { toFun := F
      map_zero' := map_zero (truncate c φ E D f (ord 0))
      map_add' := fun T U => by
        let k := max (ord T) (ord U)
        have ht := monotoneOrder (φ.comp c) (Int.ofNat_le.mpr (le_max_left (ord T) (ord U))) (hord T)
        have hu := monotoneOrder (φ.comp c) (Int.ofNat_le.mpr (le_max_right (ord T) (ord U))) (hord U)
        rw [stable k T ht,stable k U hu,stable k _ ((localOrder _ _).add_mem ht hu),map_add] }
  have hL : ∀ b P, L (pureOp c φ E b P) = f b P := by
    intro b P
    obtain ⟨k,hk⟩ := exhaust c P
    exact (stable k _ (scale_mem _ _ _ b (he k P hk))).trans
      (truncate_pure c φ E D f bal k b P hk)
  refine ⟨L,hL,?_⟩
  intro G hG
  apply AddMonoidHom.ext
  intro T
  rw [(D (ord T)).an T (hord T),map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hG _ _).trans (hL _ _).symm


open FourVolumes.AN05 JetSpec
variable {m : ℕ} (z : Fin m → R)

lemma fold_natural {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →+ N) (hf : ∀ a x, f (a • x) = φ a • f x)
    (P : R →+ M) (Q : S →+ N) (h : ∀ a, Q (φ a) = f (P a))
    (l : List (Fin m)) (x : R) :
    (l.foldr (fun i => difference (φ (z i))) Q) (φ x) =
      f ((l.foldr (fun i => difference (z i)) P) x) := by
  induction l generalizing x with
  | nil => exact h x
  | cons i l ih =>
    simp only [List.foldr_cons,difference,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      ← map_mul,ih,map_sub,hf]

lemma moment_natural {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →+ N) (hf : ∀ a x, f (a • x) = φ a • f x)
    (P : R →+ M) (Q : S →+ N) (h : ∀ a, Q (φ a) = f (P a))
    (α : MultiIndex m) : moment (φ ∘ z) Q α = f (moment z P α) := by
  simpa only [map_one,moment,Function.comp_apply] using fold_natural φ z f hf P Q h (word α) 1

def evalMoment (α : MultiIndex m) : localOperators c →+ R where
  toFun P := moment z P.val α
  map_zero' := by
    have H (l : List (Fin m)) : l.foldr (fun i => difference (z i)) (0 : R →+ R) = 0 := by
      induction l with
      | nil => rfl
      | cons j l h =>
        rw [List.foldr_cons,h]
        exact AddMonoidHom.ext fun x => by simp [difference]
    exact DFunLike.congr_fun (H (word α)) 1
  map_add' P Q := by
    have H (A B : R →+ R) (l : List (Fin m)) :
        l.foldr (fun i => difference (z i)) (A + B) =
        l.foldr (fun i => difference (z i)) A +
        l.foldr (fun i => difference (z i)) B := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.foldr_cons,ih]
        apply AddMonoidHom.ext
        intro x
        simp [difference, mul_add,add_sub_add_comm]
    exact DFunLike.congr_fun (H P.val Q.val (word α)) 1

lemma evalMoment_scale (α : MultiIndex m) (a : R) (P : localOperators c) :
    evalMoment c z α (scale c a P) = a * evalMoment c z α P :=
  moment_natural (RingHom.id R) z (AddMonoid.End.mulLeft a)
    (fun b x => mul_left_comm a b x) P.val (scale c a P).val (fun _ => rfl) α

lemma evalMoment_pure (h : ∀ P, Extends c φ P (E P)) (α : MultiIndex m)
    (b : S) (P : localOperators c) :
    evalMoment (φ.comp c) (φ ∘ z) α (pureOp c φ E b P) = b * φ (evalMoment c z α P) := by
  rw [pureOp,evalMoment_scale]
  exact congrArg (b * ·) (moment_natural φ z φ.toAddMonoidHom (fun a x => map_mul φ a x)
    P.val (E P).val (h P) α)

def Detect : Prop :=
  ∀ (k : ℕ) (P Q : localOperators c), P ∈ localOrder c k → Q ∈ localOrder c k →
    (∀ α : Indices m k, evalMoment c z α.val P = evalMoment c z α.val Q) → P = Q

lemma bounded_iff (k : ℕ) (P : localOperators c) :
    ExtensionSpec.bounded c k P.val ↔ P ∈ localOrder c k := by
  have h : ∀ u, difference (c u) P.val = 0 :=
    fun u => AddMonoidHom.ext fun x => sub_eq_zero.mpr (P.property.1 u x)
  change _ ↔ P.val ∈ below ((k : ℤ)+1).toNat
  rw [show ((k : ℤ)+1).toNat = k+1 by omega, ← orderCriterion]
  exact and_iff_right h

lemma detectOfFree (h : freeParts c z) : Detect c z := by
  intro k P Q hP hQ he
  apply Subtype.ext
  exact (h k R (fun α => evalMoment c z α.val Q)).unique
    ⟨(bounded_iff c k P).mpr hP, he⟩ ⟨(bounded_iff c k Q).mpr hQ, fun _ => rfl⟩

lemma unitFrame (h : freeParts c z) (k : ℕ) :
    ∃ op : Indices m k → localOperators c, ∀ i, op i ∈ localOrder c k ∧
      ∀ j : Indices m k, evalMoment c z j.val (op i) = if i = j then 1 else 0 := by
  suffices H : ∀ i : Indices m k, ∃ P : localOperators c, P ∈ localOrder c k ∧
      ∀ j : Indices m k, evalMoment c z j.val P = if i = j then 1 else 0 by
    choose op hop using H
    exact ⟨op,hop⟩
  intro i
  obtain ⟨P,⟨hb,hP⟩,_⟩ := h k R (fun j => if i = j then 1 else 0)
  let Q : localOperators c := ⟨P,fun u x => sub_eq_zero.mp
    (DFunLike.congr_fun (hb.1 u) x),k+1,(orderCriterion _ _).mp hb.2⟩
  exact ⟨Q,(bounded_iff c k Q).mp hb,hP⟩

lemma expand (h : Detect c z) (k : ℕ) (op : Indices m k → localOperators c)
    (hm : ∀ i, op i ∈ localOrder c k)
    (hd : ∀ i j : Indices m k, evalMoment c z j.val (op i) = if i = j then 1 else 0)
    (P : localOperators c) (hp : P ∈ localOrder c k) :
    P = ∑ i, scale c (evalMoment c z i.val P) (op i) := by
  apply h k P _ hp
  · exact AddSubgroup.sum_mem _ fun i _ => scale_mem c _ _ _ (hm i)
  intro j
  rw [map_sum]
  simp [evalMoment_scale,hd]

lemma tensorOfMoments (hf : freeParts c z) (ha : Detect (φ.comp c) (φ ∘ z))
    (h : ∀ P, Extends c φ P (E P))
    (he : ∀ k P, P ∈ localOrder c k → E P ∈ localOrder (φ.comp c) k)
    :
    filteredTensor c φ E := by
  choose op hop using unitFrame c z hf
  refine tensorOfReconstruction c φ E (fun k => ?_) he
  refine { ι := Indices m k
           op := op k
           mem := fun i => (hop k i).1
           left := fun i => evalMoment c z i.val
           right := fun i => evalMoment (φ.comp c) (φ ∘ z) i.val
           alg := expand c z (detectOfFree c z hf) k (op k) (fun i => (hop k i).1)
             (fun i => (hop k i).2)
           an := ?_
           compat := fun b P i => evalMoment_pure c φ E z h i.val b P }
  apply expand _ _ ha k (fun i => E (op k i)) (fun i => he k _ (hop k i).1)
  intro i j
  have e := evalMoment_pure c φ E z h j.val 1 (op k i)
  have one : pureOp c φ E 1 (op k i) = E (op k i) :=
    Subtype.ext (AddMonoidHom.ext fun x => one_mul _)
  rw [one,one_mul,(hop k i).2] at e
  simpa using e

section Restriction
variable {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N] [Module S N]
  (f : M →+ N) (hf : ∀ a x, f (a • x) = φ a • f x)
  (P : R →+ M) (Q : S →+ N) (h : ∀ a, Q (φ a) = f (P a))

include hf h in
lemma diff_natural (b a : R) :
    difference (φ b) Q (φ a) = f (difference b P a) := by
  change Q (φ b * φ a) - φ b • Q (φ a) = f (P (b*a) - b • P a)
  rw [← map_mul,h,h,map_sub,hf]

include hf h in
lemma restrict_order (inj : Function.Injective f) (k : ℕ) (hk : orderLt k Q) :
    orderLt k P := by
  induction k generalizing P Q with
  | zero =>
    change Q = 0 at hk
    apply AddMonoidHom.ext
    intro x
    apply inj
    rw [← h,hk]
    exact (map_zero f).symm
  | succ k ih =>
    intro b
    exact ih _ _ (diff_natural φ f hf P Q h b) (hk (φ b))

include hf h in
lemma restrict_bound (inj : Function.Injective f) (k : ℕ) (hk : ExtensionSpec.bounded (φ.comp c) k Q) :
    ExtensionSpec.bounded c k P := by
  refine ⟨fun u => ?_,restrict_order φ f hf P Q h inj _ hk.2⟩
  exact restrict_order φ f hf _ _ (diff_natural φ f hf P Q h (c u)) inj 0 (hk.1 u)
end Restriction

section Tests
variable [Module R S] (sm : ∀ (a : R) (x : S), a • x = φ a * x)
include sm

lemma restrictMoments (Q : localOperators (φ.comp c)) (α : MultiIndex m) :
    moment z (Q.val.comp φ.toAddMonoidHom) α = evalMoment (φ.comp c) (φ ∘ z) α Q :=
  (moment_natural φ z (AddMonoidHom.id S) sm _ Q.val (fun _ => rfl) α).symm

lemma restrictBounded (Q : localOperators (φ.comp c)) (k : ℕ)
    (hQ : Q ∈ localOrder (φ.comp c) k) :
    ExtensionSpec.bounded c k (Q.val.comp φ.toAddMonoidHom) :=
  restrict_bound c φ (AddMonoidHom.id S) sm _ Q.val (fun _ => rfl)
    Function.injective_id k ((bounded_iff _ _ Q).mpr hQ)

lemma detectAnalytic (hf : freeParts c z) {I : Ideal S} (hd : Dense φ I)
    (sep : ⨅ d : ℕ, I ^ d = ⊥) : Detect (φ.comp c) (φ ∘ z) := by
  intro k P Q hP hQ he
  have eq := (hf k S (fun α => evalMoment (φ.comp c) (φ ∘ z) α.val Q)).unique
    ⟨restrictBounded c φ sm P k hP, fun α =>
      (restrictMoments c φ z sm P α.val).trans (he α)⟩
    ⟨restrictBounded c φ sm Q k hQ, fun α => restrictMoments c φ z sm Q α.val⟩
  exact extOfDense hd sep fun a => DFunLike.congr_fun eq a
end Tests

lemma liftOrder (hf : freeParts c z)
    (d : Fin m → localOperators c) (a : Fin m → localOperators (φ.comp c))
    (hd : dualFrame c z d) (ha : dualFrame (φ.comp c) (φ ∘ z) a)
    (he : ∀ i, Extends c φ (d i) (a i)) (k : ℕ)
    (P : localOperators c) (hP : P ∈ localOrder c k) :
    ∃ Q : localOperators (φ.comp c), Extends c φ P Q ∧ Q ∈ localOrder (φ.comp c) k := by
  let fac (i : Indices m k) := (multiFactorial i.val : ℂ)
  let D (i : Indices m k) := ((word i.val).map d).prod
  let A (i : Indices m k) := ((word i.val).map a).prod
  let op (i : Indices m k) := scale c (c (fac i)⁻¹) (D i)
  have hm (i) : op i ∈ localOrder c k := scale_mem _ _ _ _ (hd.2 k i).1
  have hu (i j : Indices m k) : evalMoment c z j.val (op i) = if i = j then 1 else 0 := by
    unfold op
    rw [evalMoment_scale]
    change c (fac i)⁻¹ * moment z (D i).val j.val = _
    rw [(hd.2 k i).2 j]
    split
    · have hn : multiFactorial i.val ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
      have hne : fac i ≠ 0 := by unfold fac; exact_mod_cast hn
      rw [← map_natCast c,← map_mul]
      exact (congrArg c (inv_mul_cancel₀ hne)).trans (map_one c)
    · exact mul_zero _
  have ex := expand c z (detectOfFree c z hf) k op hm hu P hP
  let b (i : Indices m k) := evalMoment c z i.val P * c (fac i)⁻¹
  have ex' : P = ∑ i, scale c (b i) (D i) := by
    refine ex.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact Subtype.ext (AddMonoidHom.ext fun x => (mul_assoc _ _ _).symm)
  have hw (l : List (Fin m)) : Extends c φ (l.map d).prod (l.map a).prod := by
    induction l with
    | nil => intro x; rfl
    | cons i l ih =>
      intro x
      simp only [List.map_cons,List.prod_cons]
      change (a i).val ((l.map a).prod.val (φ x)) = φ ((d i).val ((l.map d).prod.val x))
      rw [ih x,he i _]
  refine ⟨∑ i, scale (φ.comp c) (φ (b i)) (A i), ?_,
    AddSubgroup.sum_mem _ fun i _ => scale_mem _ _ _ _ (ha.2 k i).1⟩
  intro x
  have ev {T : Type} [CommRing T] (u : ℂ →+* T) (v : Indices m k → localOperators u)
      (y : T) : (∑ i, v i).val y = ∑ i, (v i).val y := by
    let L : localOperators u →+ T :=
      { toFun W := W.val y
        map_zero' := rfl
        map_add' _ _ := rfl }
    exact map_sum L _ _
  conv_rhs => rw [ex']
  rw [ev,ev,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change φ (b i) * (A i).val (φ x) = φ (b i * (D i).val x)
  rw [map_mul φ (b i) ((D i).val x)]
  exact congrArg (φ (b i) * ·) (hw (word i.val) x)

theorem compareFrames (hf : freeParts c z) {I : Ideal S} (hd : Dense φ I)
    (sep : ⨅ d : ℕ, I ^ d = ⊥)
    (d : Fin m → localOperators c) (a : Fin m → localOperators (φ.comp c))
    (hD : dualFrame c z d) (ha : dualFrame (φ.comp c) (φ ∘ z) a)
    (he : ∀ i, Extends c φ (d i) (a i)) :
    ∃ E : localOperators c →+* localOperators (φ.comp c),
      (∀ P, Extends c φ P (E P)) ∧
      (∀ k P, P ∈ localOrder c k → E P ∈ localOrder (φ.comp c) k) ∧
      comparison c φ E z := by
  have lift (P : localOperators c) : ∃ Q : localOperators (φ.comp c), Extends c φ P Q ∧
      ∀ k, P ∈ localOrder c k → Q ∈ localOrder (φ.comp c) k := by
    obtain ⟨l,hl⟩ := exhaust c P
    obtain ⟨Q,hQ,_⟩ := liftOrder c φ z hf d a hD ha he l P hl
    refine ⟨Q,hQ,?_⟩
    intro k hk
    by_cases h : k < 0
    · change P.val ∈ below (k+1).toNat at hk
      rw [show (k+1).toNat = 0 by omega] at hk
      have hp : P = 0 := Subtype.ext hk
      have hq : Q = 0 := extOfDense hd sep fun x => by
        rw [hQ x,hp]
        exact map_zero φ
      rw [hq]
      exact AddSubgroup.zero_mem _
    lift k to ℕ using le_of_not_gt h
    obtain ⟨T,hT,ht⟩ := liftOrder c φ z hf d a hD ha he k P hk
    rwa [show Q = T from extOfDense hd sep fun x => (hQ x).trans (hT x).symm]
  obtain ⟨F,hF,hk,hs⟩ := assemble c φ hd sep lift
  have eq : F ∘ d = a := funext fun i => extOfDense hd sep fun x =>
    (hF (d i) x).trans (he i x).symm
  let : Module R S := Module.compHom S φ
  exact ⟨F,hF,hk,d,hD,eq.symm ▸ ha,hs,tensorOfMoments c φ F z hf
    (detectAnalytic c φ z (fun _ _ => rfl) hf hd sep) hF hk⟩


/-- No relative tangent vectors over the coordinate polynomial ring. -/
def rigid : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (P : R →+ M),
    (∀ u, P (c u) = 0) → (∀ i, P (z i) = 0) →
    (∀ x y, P (x*y) = x • P y + y • P x) → P = 0

section
variable {M : Type} [AddCommGroup M] [Module R M]

lemma commute (a b : R) (P : R →+ M) :
    difference a (difference b P) = difference b (difference a P) := by
  apply AddMonoidHom.ext
  intro x
  simp only [difference, AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_sub,smul_smul,
    mul_left_comm b a x,mul_comm b a]
  abel

lemma order_sub (k : ℕ) {P Q : R →+ M} (hp : orderLt k P) (hq : orderLt k Q) :
    orderLt k (P-Q) := by
  induction k generalizing P Q with
  | zero => change P = 0 at hp; change Q = 0 at hq; rw [hp,hq,sub_zero]; rfl
  | succ k ih =>
    intro a
    have e : difference a (P-Q) = difference a P - difference a Q := by
      ext x
      simp [difference,smul_sub,sub_sub_sub_comm]
    rw [e]
    exact ih (hp a) (hq a)

def mult (w : M) : R →+ M where
  toFun x := x • w
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

lemma diff_mult (a : R) (w : M) : difference a (mult w) = 0 :=
  AddMonoidHom.ext fun x => sub_eq_zero.mpr (mul_smul a x w)

lemma order_zero (k : ℕ) : orderLt k (0 : R →+ M) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    intro a
    rw [show difference a (0 : R →+ M) = 0 from AddMonoidHom.ext fun x => by simp [difference]]
    exact ih

lemma relativeZero (hr : rigid c z) (k : ℕ) (P : R →+ M) (hp : orderLt k P)
    (hc : ∀ u, difference (c u) P = 0) (hz : ∀ i, difference (z i) P = 0)
    (h1 : P 1 = 0) : P = 0 := by
  induction k generalizing P with
  | zero => exact hp
  | succ k ih =>
    have value (a : R) : difference a P 1 = P a := by simp [difference,h1]
    apply hr M P
    · intro u; rw [← value,hc]; rfl
    · intro i; rw [← value,hz]; rfl
    intro x y
    have h : difference x P = mult (P x) := by
      cases k with
      | zero =>
        have h0 : difference x P = 0 := hp x
        rw [← value x,h0]
        exact AddMonoidHom.ext fun t => (smul_zero t).symm
      | succ l =>
        apply sub_eq_zero.mp
        apply ih
        · apply order_sub _ (hp x)
          intro a
          rw [diff_mult]
          exact order_zero _
        · intro u
          have hh := commute (c u) x P
          rw [hc] at hh
          ext t
          have H := DFunLike.congr_fun hh t
          simp [difference] at H
          simp [difference,mult,smul_sub,smul_smul]
          simpa only [smul_sub,smul_smul] using H
        · intro i
          have hh := commute (z i) x P
          rw [hz] at hh
          ext t
          have H := DFunLike.congr_fun hh t
          simp [difference] at H
          simp [difference,mult,smul_sub,smul_smul]
          simpa only [smul_sub,smul_smul] using H
        · simp [value,mult]
    have H : P (x*y) - x • P y = y • P x := DFunLike.congr_fun h y
    exact (sub_eq_iff_eq_add'.mp H)

lemma wordCount (α : MultiIndex m) (i : Fin m) : (word α).count i = α i := by
  rw [word,List.count_flatMap,← List.sum_toFinset _ (List.nodup_finRange m)]
  simp [List.count_replicate]

lemma permFold (P : R →+ M) {l t : List (Fin m)} (h : l.Perm t) :
    l.foldr (fun i => difference (z i)) P = t.foldr (fun i => difference (z i)) P := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [List.foldr_cons,List.foldr_cons,ih]
  | swap => exact commute _ _ _
  | trans _ _ ih jh => exact ih.trans jh

lemma moments_zero (hr : rigid c z) (k : ℕ) (P : R →+ M) (h : ExtensionSpec.bounded c k P)
    (hm : ∀ i : Indices m k, moment z P i.val = 0) : P = 0 := by
  have hw (l : List (Fin m)) (hl : l.length < k+1) :
      (l.foldr (fun i => difference (z i)) P) 1 = 0 := by
    let α : MultiIndex m := fun i => l.count i
    have e : l.Perm (word α) := List.perm_iff_count.mpr fun i => (wordCount α i).symm
    have hh : ∑ j, α j < k+1 := by
      rw [e.length_eq] at hl
      simp only [word,List.length_flatMap,List.length_replicate] at hl
      rw [← List.sum_toFinset _ (List.nodup_finRange m)] at hl
      simpa using hl
    have H : α ∈ GermSpec.below m (k+1) := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,hh⟩
      exact lt_of_le_of_lt (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) hh
    rw [permFold z P e]
    exact hm ⟨α,H⟩
  clear hm
  induction k generalizing P with
  | zero => exact relativeZero c z hr 1 P h.2 h.1 (fun i => h.2 (z i)) (hw [] (by simp))
  | succ k ih =>
    refine relativeZero c z hr _ P h.2 h.1 (fun i => ?_) (hw [] (by simp))
    apply ih
    · refine ⟨fun u => ?_,h.2 (z i)⟩
      rw [commute,h.1]
      ext x
      simp [difference]
    · intro l hl
      have e := hw (l ++ [i]) (by simp; omega)
      simpa [List.foldr_append] using e

def diffMap (a : R) : (R →+ M) →+ (R →+ M) where
  toFun := difference a
  map_zero' := AddMonoidHom.ext fun _ => by simp [difference]
  map_add' P Q := AddMonoidHom.ext fun _ => by simp [difference,smul_add,add_sub_add_comm]

def momentMap (α : MultiIndex m) : (R →+ M) →+ M where
  toFun P := moment z P α
  map_zero' := by
    have h (l : List (Fin m)) : l.foldr (fun i => difference (z i)) (0 : R →+ M) = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.foldr_cons,ih]; exact map_zero (diffMap _)
    exact DFunLike.congr_fun (h (word α)) 1
  map_add' P Q := by
    have h (l : List (Fin m)) : l.foldr (fun i => difference (z i)) (P+Q) =
        l.foldr (fun i => difference (z i)) P + l.foldr (fun i => difference (z i)) Q := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldr_cons,ih,List.foldr_cons,List.foldr_cons]
        exact map_add (diffMap _) _ _
    exact DFunLike.congr_fun (h (word α)) 1

lemma sum_order {ι : Type} (s : Finset ι) (P : ι → R →+ M) (k : ℕ)
    (hp : ∀ i, orderLt k (P i)) : orderLt k (∑ i ∈ s, P i) := by
  induction k generalizing P with
  | zero =>
    change ∑ i ∈ s, P i = 0
    exact Finset.sum_eq_zero fun i _ => hp i
  | succ k ih =>
    intro a
    change orderLt k (diffMap a (∑ i ∈ s, P i))
    rw [map_sum]
    exact ih _ fun i => hp i a

lemma post_order (w : M) (P : R →+ R) (k : ℕ) (hp : orderLt k P) :
    orderLt k ((mult w).comp P) := by
  induction k generalizing P with
  | zero => change P = 0 at hp; rw [hp]; exact AddMonoidHom.ext fun _ => zero_smul _ _
  | succ k ih =>
    intro a
    have e : difference a ((mult w).comp P) = (mult w).comp (difference a P) := by
      ext x
      simp [mult,difference,sub_smul,mul_smul]
    rw [e]
    exact ih _ (hp a)

lemma freeOfFrame (hr : rigid c z) (d : Fin m → localOperators c) (hd : dualFrame c z d) :
    freeParts c z := by
  intro k N _ _ b
  let D (i : Indices m k) := ((word i.val).map d).prod
  let w (i : Indices m k) := c (multiFactorial i.val : ℂ)⁻¹ • b i
  let F (i : Indices m k) := (mult (w i)).comp (D i).val
  have hf (i) := (bounded_iff c k (D i)).mpr (hd.2 k i).1
  have hb : ExtensionSpec.bounded c k (∑ i, F i) := by
    refine ⟨fun u => ?_,sum_order _ _ _ fun i => post_order _ _ _ (hf i).2⟩
    change diffMap (c u) (∑ i, F i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    ext x
    change (D i).val (c u * x) • w i - c u • ((D i).val x • w i) = 0
    rw [(D i).property.1,mul_smul,sub_self]
  have hm (j : Indices m k) : momentMap z j.val (∑ i, F i) = b j := by
    rw [map_sum,Finset.sum_eq_single j]
    · have H := moment_natural (RingHom.id R) z (mult (w j))
        (fun a x => mul_smul a x _) (D j).val (F j) (fun _ => rfl) j.val
      change momentMap z j.val (F j) = moment z (D j).val j.val • w j at H
      rw [H,(hd.2 k j).2 j,ite_eq_left rfl]
      have hn : multiFactorial j.val ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
      unfold w
      rw [smul_smul,← map_natCast c,← map_mul,mul_inv_cancel₀ (by exact_mod_cast hn),map_one,one_smul]
    · intro i _ h
      have H := moment_natural (RingHom.id R) z (mult (w i))
        (fun a x => mul_smul a x _) (D i).val (F i) (fun _ => rfl) j.val
      change momentMap z j.val (F i) = moment z (D i).val j.val • w i at H
      rw [H,(hd.2 k i).2 j,ite_eq_right h,zero_smul]
    · simp
  refine ⟨_,⟨hb,hm⟩,?_⟩
  rintro P ⟨hp,he⟩
  apply sub_eq_zero.mp
  apply moments_zero c z hr k
  · refine ⟨fun u => ?_,order_sub _ hp.2 hb.2⟩
    exact (map_sub (diffMap (c u)) P (∑ i, F i)).trans
      (sub_eq_zero.mpr ((hp.1 u).trans (hb.1 u).symm))
  · intro i
    exact (map_sub (momentMap z i.val) P (∑ j, F j)).trans
      (sub_eq_zero.mpr ((he i).trans (hm i).symm))
end

def iter (l : List (Fin m)) (P : AddMonoid.End R) :=
  l.foldr (fun i => difference (z i)) P

lemma iter_cons (i : Fin m) (l : List (Fin m)) (P : AddMonoid.End R) (x : R) :
    iter z (i::l) P x = iter z l P (z i * x) - z i * iter z l P x := rfl

def Frame (d : Fin m → localOperators c) : Prop :=
  ∀ i, (∀ x y, (d i).val (x*y) = x * (d i).val y + y * (d i).val x) ∧
    ∀ j, (d i).val (z j) = if i = j then 1 else 0

variable (d : Fin m → localOperators c) (H : Frame c z d)
include H

lemma iter_step (i : Fin m) (P : localOperators c) (l : List (Fin m)) (x : R) :
    iter z l (d i * P).val x = (d i).val (iter z l P.val x) +
      (l.count i : R) * iter z (l.erase i) P.val x := by
  induction l generalizing x with
  | nil => simp only [List.count_nil,Nat.cast_zero,zero_mul,add_zero]; rfl
  | cons j l ih =>
    rw [iter_cons,ih,ih,iter_cons,map_sub,(H i).1,(H i).2]
    by_cases h : j = i
    · subst j
      simp only [List.count_cons_self,List.erase_cons_head,Nat.cast_add,Nat.cast_one,
        ↓reduceIte]
      by_cases hmem : i ∈ l
      · have E : iter z l P.val = iter z (i :: l.erase i) P.val :=
          permFold z P.val (List.perm_cons_erase hmem)
        rw [E,iter_cons,iter_cons]
        ring
      · rw [List.count_eq_zero_of_not_mem hmem]
        ring
    · simp only [List.count_cons,beq_iff_eq,h,ite_false,add_zero,ite_eq_right (Ne.symm h)]
      rw [List.erase_cons_tail (by simpa using h),iter_cons]
      ring

lemma deriv_one (i : Fin m) : (d i).val 1 = 0 := by
  have h := (H i).1 1 1
  simpa using h

lemma word_value (l t : List (Fin m)) :
    iter z t (l.map d).prod.val 1 =
      if (∀ i, l.count i = t.count i) then
        (multiFactorial (fun i => l.count i) : R) else 0 := by
  classical
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => simp [iter,multiFactorial]; rfl
    | cons i t =>
      have h : ¬ ∀ j, ([] : List (Fin m)).count j = (i::t).count j := by
        intro h
        simpa using h i
      rw [ite_eq_right h]
      have hz (s : List (Fin m)) (x : R) :
          iter z s (1 : AddMonoid.End R) x = if s = [] then x else 0 := by
        induction s generalizing x with
        | nil => rfl
        | cons j s ih =>
          rw [iter_cons,ih,ih]
          split <;> simp
      exact (hz (i::t) 1).trans (ite_eq_right (by simp))
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,iter_step c z d H,ih,ih]
    have hd (n : ℕ) : (d i).val (n : R) = 0 := by
      have h := (d i).property.1 (n : ℂ) 1
      simpa [deriv_one c z d H] using h
    have zero (b : Prop) [Decidable b] (n : ℕ) :
        (d i).val (if b then (n : R) else 0) = 0 := by split <;> simp [hd]
    rw [zero,zero_add]
    by_cases ht : i ∈ t
    · have eq : (∀ j, (i::l).count j = t.count j) ↔ ∀ j, l.count j = (t.erase i).count j := by
        rw [← List.perm_iff_count,← List.perm_iff_count]
        exact ⟨fun h => (h.trans (List.perm_cons_erase ht)).cons_inv,
          fun h => (h.cons i).trans (List.perm_cons_erase ht).symm⟩
      simp only [eq]
      split
      · next h =>
        have hc := (List.perm_iff_count.mp (List.perm_cons_erase ht)) i
        rw [List.count_cons_self,← h i] at hc
        have e : (fun j => (i::l).count j) =
            (fun j => l.count j) + GermSeries.step i := by
          funext j
          by_cases q : j = i
          · subst j; simp [GermSeries.step]
          · simp [GermSeries.step,q,Ne.symm q]
        rw [e,Jets.facStep,hc,Nat.cast_mul]
      · rw [mul_zero]
    · have h : ¬ ∀ j, (i::l).count j = t.count j := by
        intro h
        have := h i
        simp [List.count_eq_zero_of_not_mem ht] at this
      simp [h,List.count_eq_zero_of_not_mem ht]

lemma frame_order (l : List (Fin m)) : (l.map d).prod.val ∈ below (l.length+1) := by
  induction l with
  | nil =>
    intro x
    change (1 : AddMonoid.End R) * AddMonoid.End.mulLeft x - AddMonoid.End.mulLeft x * 1 = 0
    rw [one_mul,mul_one,sub_self]
  | cons i l ih =>
    have h : (d i).val ∈ below 2 := by
      intro a
      have e : (d i).val * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * (d i).val =
          AddMonoid.End.mulLeft ((d i).val a) := by
        apply AddMonoidHom.ext
        intro x
        change (d i).val (a*x) - a * (d i).val x = (d i).val a * x
        rw [(H i).1,add_sub_cancel_left,mul_comm]
      rw [e]
      intro b
      change AddMonoid.End.mulLeft ((d i).val a) * AddMonoid.End.mulLeft b -
        AddMonoid.End.mulLeft b * AddMonoid.End.mulLeft ((d i).val a) = 0
      exact sub_eq_zero.mpr (AddMonoidHom.ext fun x => mul_left_comm _ _ x)
    have h' := below_product _ _ h ih
    rw [show 2 + (l.length+1) - 1 = l.length+1+1 by omega] at h'
    exact h'

theorem dualOfFrame : dualFrame c z d := by
  refine ⟨H,?_⟩
  intro k α
  constructor
  · have h := (Finset.mem_filter.mp α.property).2
    have he : (word α.val).length = ∑ j, α.val j := by
      simp only [word,List.length_flatMap,List.length_replicate]
      rw [← List.sum_toFinset _ (List.nodup_finRange m)]
      simp
    exact below_mono (show (word α.val).length+1 ≤ ((k : ℤ)+1).toNat by omega)
      (frame_order c z d H _)
  · intro β
    have h := word_value c z d H (word α.val) (word β.val)
    simpa only [wordCount,← funext_iff,Subtype.val_inj] using! h

end JetExtension
end JointExpansions.AN19

open FourVolumes.AN05 MvPolynomial
namespace JointExpansions.AN19.JetExtension
open ParameterSpec Parameters ExtensionSpec
variable {n m r : ℕ} (p : affinePoint n) (e : Fin n ≃ Fin m ⊕ Fin r)
  (g : Fin r → affinePolynomials n)

section
def chartPoly (i : Fin n) : affinePolynomials n :=
  Sum.elim (fun j => X (e.symm (.inl j))) g (e i)

def jac : Matrix (Fin n) (Fin n) (affinePolynomials n) :=
  Matrix.of fun i j => pderiv j (chartPoly e g i)

lemma line (x v : Cn n) (P : affinePolynomials n) :
    HasDerivAt (fun t : ℂ => eval (fun i => x i + t * v i) P)
      (∑ i, eval x (pderiv i P) * v i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp; exact hasDerivAt_const _ _
  | add a b ha hb =>
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    exact ha.add hb
  | mul_X a i ha =>
    have H := ha.mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (x i))
    simp only [pderiv_mul,map_mul,map_add,eval_X,add_mul,Finset.sum_add_distrib]
    have he : (∑ j, eval x (pderiv j (X i)) * v j) = v i := by
      simp [Pi.single_apply]
    simp only [one_mul,zero_mul,add_zero] at H
    simp_rw [mul_right_comm (eval x (pderiv _ a)) (x i),mul_assoc (eval x a)]
    rw [← Finset.sum_mul,← Finset.mul_sum,he]
    exact H
end

section
lemma jacUnit {R : Type} [CommRing R] (φ : affinePolynomials n →+* R)
    (huφ : ∀ P, eval p.1 P ≠ 0 → IsUnit (φ P)) (hj : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) :
    IsUnit ((jac e g).map φ) := by
  have hu : IsUnit ((jac e g).map (eval p.1)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply (injective_iff_map_eq_zero (Matrix.mulVecLin _)).mpr
    intro v hv
    have h (i : Fin n) : ∑ j, eval p.1 (pderiv j (chartPoly e g i)) * v j = 0 := congrFun hv i
    have hl (j : Fin m) : v (e.symm (.inl j)) = 0 := by
      simpa [chartPoly,Pi.single_apply] using h (e.symm (.inl j))
    let w : Cn r := fun j => v (e.symm (.inr j))
    let F := fun w => system p e g (0,w)
    have D : Differentiable ℂ F :=
      (system_diff p e g).comp (differentiable_const _ |>.prodMk differentiable_id)
    have H : HasDerivAt (fun t : ℂ => F (t • w)) 0 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      have E (t : ℂ) (i : Fin n) :
          Sum.elim (0 : Cn m) (t • w) (e i) = t * v i := by
        obtain ⟨a,rfl⟩ := e.symm.surjective i
        cases a <;> simp [w,hl]
      have he := h (e.symm (.inr j))
      simp only [chartPoly,Equiv.apply_symm_apply,Sum.elim_inr] at he
      simpa only [F,system,E,he,Pi.zero_apply] using line p.1 v (g j)
    have T : HasDerivAt (fun t : ℂ => t • w) w 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).smul_const w
    have hw : w = 0 := by
      apply hj.1
      rw [map_zero]
      simpa using (((D _).hasFDerivAt.comp_hasDerivAt 0 T).unique H)
    funext i
    obtain ⟨a,rfl⟩ := e.symm.surjective i
    cases a with
    | inl j => exact hl j
    | inr j => exact congrFun hw j
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  have h : eval p.1 (jac e g).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hu.ne_zero
  exact (congrArg IsUnit (φ.map_det (jac e g))).mp (huφ _ h)
end

section
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

lemma chain (φ : affinePolynomials n →+* R) (D : affinePolynomials n →+ M)
    (hc : ∀ u, D (C u) = 0)
    (hm : ∀ a b, D (a*b) = φ a • D b + φ b • D a) (P : affinePolynomials n) :
    D P = ∑ i, φ (pderiv i P) • D (X i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add a b ha hb => simp only [map_add,add_smul,Finset.sum_add_distrib,ha,hb]
  | mul_X a j ih =>
    rw [hm,ih]
    simp only [pderiv_mul,map_add,map_mul,add_smul,Finset.sum_add_distrib]
    have E : (∑ i, (φ a * φ (pderiv i (X j))) • D (X i)) = φ a • D (X j) := by
      simp [Pi.single_apply]
    rw [E,add_comm,Finset.smul_sum]
    simp_rw [mul_comm (φ (pderiv _ a)),mul_smul]

lemma invertRows (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A) (v : Fin n → M)
    (h : ∀ i, ∑ j, A i j • v j = 0) (k : Fin n) : v k = 0 := by
  obtain ⟨B,hB⟩ := hA.exists_left_inv
  have eq : (∑ i, B k i • ∑ j, A i j • v j) = v k := by
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply,hB]
    simp [Matrix.one_apply]
  simpa [h] using eq.symm

lemma rigidCriterion (c : ℂ →+* R) (φ : affinePolynomials n →+* R)
    (hC : ∀ u, φ (C u) = c u) (z : Fin m → R)
    (hz : ∀ i, z i = φ (X (e.symm (.inl i))) - c (p.1 (e.symm (.inl i))))
    (hg : ∀ i, φ (g i) = 0)
    (hu : IsUnit ((jac e g).map φ))
    (hs : ∀ a : R, ∃ P Q, IsUnit (φ Q) ∧ a * φ Q = φ P) :
    rigid c z := by
  intro N _ _ D hc hZ hm
  let L := D.comp φ.toAddMonoidHom
  have hL (P) : L P = ∑ i, φ (pderiv i P) • L (X i) := by
    apply chain
    · intro u; change D (φ (C u)) = 0; rw [hC,hc]
    · intro a b; change D (φ (a*b)) = _; rw [map_mul,hm]; rfl
  have hzero (i) : L (chartPoly e g i) = 0 := by
    obtain ⟨b,rfl⟩ := e.symm.surjective i
    cases b with
    | inl j =>
      have a := hZ j
      rw [hz,map_sub,hc,sub_zero] at a
      simp only [chartPoly,Equiv.apply_symm_apply,Sum.elim_inl]
      exact a
    | inr j =>
      simp only [chartPoly,Equiv.apply_symm_apply,Sum.elim_inr]
      change D (φ (g j)) = 0
      rw [hg,map_zero]
  have hx : ∀ i, L (X i) = 0 :=
    invertRows _ hu (fun i => L (X i)) fun i => (hL _).symm.trans (hzero i)
  have hp (P) : D (φ P) = 0 := (hL P).trans (by simp [hx])
  apply AddMonoidHom.ext
  intro a
  obtain ⟨P,Q,u,h⟩ := hs a
  have H := congrArg D h
  rw [hm,hp,hp,smul_zero,zero_add] at H
  exact (u.smul_eq_zero.mp H)
end

section
open Filter Topology
abbrev G (n : ℕ) := Filter.Germ (𝓝 (0 : Cn n)) ℂ

lemma upd (i : Fin n) (x : Cn n) : Differentiable ℂ (fun w => Function.update x i w) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

lemma existsPartial (i : Fin n) (u : Rn n) :
    ∃ v : Rn n, ∀ f : Cn n → ℂ, (f : G n) = u.val →
      v.val = (coordinateDeriv i f : G n) := by
  obtain ⟨f,⟨U,o,h,F⟩,he⟩ := u.property
  obtain ⟨r,_,a,ha⟩ := F 0 h
  have H := (powerMixed ha (GermSeries.step i)).2.2.2.1
  rw [Jets.oneStep] at H
  refine ⟨⟨_,_,⟨_,SpaceCharts.discOpen _ r,fun j => by simpa using r.property j,H⟩,rfl⟩,?_⟩
  intro g hg
  have E := Germ.coe_eq.mp (he.trans hg.symm)
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_eventually_nhds.mpr E] with x hx
  have ht : Tendsto (fun w => Function.update x i w) (𝓝 (x i)) (𝓝 x) := by
    simpa using (upd i x).continuous.continuousAt (x := x i) |>.tendsto
  change f =ᶠ[𝓝 x] g at hx
  exact (hx.comp_tendsto ht).deriv_eq

def partialG (i : Fin n) : Rn n →+ Rn n where
  toFun u := (existsPartial i u).choose
  map_zero' := by
    apply Subtype.ext
    rw [(existsPartial i 0).choose_spec (fun _ => 0) rfl]
    change _ = ((fun _ : Cn n => (0 : ℂ)) : G n)
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by simp [coordinateDeriv]
  map_add' u v := by
    obtain ⟨f,⟨U,o,h,F⟩,he⟩ := u.property
    obtain ⟨g,⟨V,p,k,B⟩,hg⟩ := v.property
    apply Subtype.ext
    rw [(existsPartial i (u+v)).choose_spec (fun x => f x + g x)
      (show (f : G n) + (g : G n) = u.val + v.val by rw [he,hg]),Subring.coe_add,
      (existsPartial i u).choose_spec f he,(existsPartial i v).choose_spec g hg]
    change _ = (fun x => coordinateDeriv i f x + coordinateDeriv i g x : G n)
    apply Germ.coe_eq.mpr
    filter_upwards [o.mem_nhds h,p.mem_nhds k] with x hx hy
    have hu := (powerDifferentiable F).differentiableAt (o.mem_nhds hx)
    have hv := (powerDifferentiable B).differentiableAt (p.mem_nhds hy)
    have hu' : DifferentiableAt ℂ f (Function.update x i (x i)) := by simpa
    have hv' : DifferentiableAt ℂ g (Function.update x i (x i)) := by simpa
    exact deriv_add (hu'.comp _ (upd i x (x i))) (hv'.comp _ (upd i x (x i)))

lemma partial_mul (i : Fin n) (u v : Rn n) :
    partialG i (u*v) = u * partialG i v + v * partialG i u := by
  obtain ⟨f,⟨U,o,h,F⟩,he⟩ := u.property
  obtain ⟨g,⟨V,p,k,B⟩,hg⟩ := v.property
  apply Subtype.ext
  simp only [partialG,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Subring.coe_add,Subring.coe_mul]
  rw [(existsPartial i (u*v)).choose_spec (fun x => f x * g x)
    (show (f : G n) * (g : G n) = u.val * v.val by rw [he,hg]),
    (existsPartial i u).choose_spec f he,(existsPartial i v).choose_spec g hg,← he,← hg]
  change _ = (fun x => f x * coordinateDeriv i g x + g x * coordinateDeriv i f x : G n)
  apply Germ.coe_eq.mpr
  filter_upwards [o.mem_nhds h,p.mem_nhds k] with x hx hy
  have hu : DifferentiableAt ℂ f (Function.update x i (x i)) := by
    simpa using (powerDifferentiable F).differentiableAt (o.mem_nhds hx)
  have hv : DifferentiableAt ℂ g (Function.update x i (x i)) := by
    simpa using (powerDifferentiable B).differentiableAt (p.mem_nhds hy)
  simpa [coordinateDeriv, Function.comp_def,mul_comm,add_comm] using!
    deriv_mul (hu.comp _ (upd i x (x i))) (hv.comp _ (upd i x (x i)))

lemma partial_const (i : Fin n) (u : ℂ) : partialG i (complexGerm n u) = 0 := by
  apply Subtype.ext
  refine ((existsPartial i _).choose_spec (fun _ => u) rfl).trans ?_
  change _ = ((fun _ : Cn n => (0 : ℂ)) : G n)
  exact Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp [coordinateDeriv])

lemma partial_coord (i j : Fin n) :
    partialG i (coordinateGerm j) = if i = j then 1 else 0 := by
  apply Subtype.ext
  refine ((existsPartial i _).choose_spec (fun x => x j) rfl).trans ?_
  split
  · subst j
    change _ = ((fun _ : Cn n => (1 : ℂ)) : G n)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => by simp [coordinateDeriv])
  · next h =>
    change _ = ((fun _ : Cn n => (0 : ℂ)) : G n)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun x => by
      simp [coordinateDeriv,Function.update_of_ne (Ne.symm h)])
end

section
variable {R S : Type} [CommRing R] [CommRing S]

def toOp (c : ℂ →+* S) (P : S →+ S) (hc : ∀ u, P (c u) = 0)
    (hm : ∀ x y, P (x*y) = x * P y + y * P x) : localOperators c :=
  ⟨P,by
    refine ⟨fun u x => by change P (c u * x) = c u * P x; rw [hm,hc,mul_zero,add_zero],2,?_⟩
    intro a b
    change difference b (difference a P) = 0
    ext x
    simp [difference,hm]
    ring⟩

lemma descend (q : R →+* S) (hq : Function.Surjective q) (f : Fin r → R)
    (hk : RingHom.ker q = Ideal.span (Set.range f))
    (D : R →+ S) (hm : ∀ x y, D (x*y) = q x * D y + q y * D x)
    (h : ∀ j, D (f j) = 0) :
    ∃ P : S →+ S, (∀ x, P (q x) = D x) ∧ ∀ x y, P (x*y) = x * P y + y * P x := by
  have he (x y : R) (e : q x = q y) : D x = D y := by
    have H : x-y ∈ Ideal.span (Set.range f) := by rw [← hk,RingHom.mem_ker,map_sub,e,sub_self]
    rw [← sub_eq_zero,← map_sub]
    generalize x-y = a at H ⊢
    induction H using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; apply h
    | zero => exact map_zero D
    | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | smul a b hb ih =>
      have hz : q b = 0 := by change b ∈ Ideal.span (Set.range f) at hb; rw [← hk] at hb; exact hb
      rw [smul_eq_mul,hm,hz,ih,zero_mul,mul_zero,add_zero]
  choose w hw using (show ∀ x, ∃ a, q a = x from hq)
  let P : S →+ S :=
    { toFun := fun a => D (w a)
      map_zero' := (he _ 0 ((hw _).trans (map_zero q).symm)).trans (map_zero D)
      map_add' := fun a b => (he _ (w a + w b) (by rw [hw,map_add,hw,hw])).trans (map_add D _ _) }
  have hp (x) : P (q x) = D x := he _ _ (hw _)
  refine ⟨P,hp,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := hq x
  obtain ⟨b,rfl⟩ := hq y
  rw [← map_mul,hp,hp,hp,hm]

lemma adjusted (ψ : affinePolynomials n →+* R) (q : R →+* S)
    (hq : Function.Surjective q) (hk : RingHom.ker q = Ideal.span (Set.range (ψ ∘ g)))
    (L : Fin n → R →+ S)
    (hm : ∀ i x y, L i (x*y) = q x * L i y + q y * L i x)
    (hc : ∀ i u, L i (ψ (C u)) = 0)
    (hx : ∀ i j, L i (ψ (X j)) = if i = j then 1 else 0)
    (hu : IsUnit ((jac e g).map (q.comp ψ)))
    (c : ℂ →+* S) (hC : ∀ u, q (ψ (C u)) = c u)
    (z : Fin m → S) (hz : ∀ j, z j = q (ψ (X (e.symm (.inl j)))) - c (p.1 (e.symm (.inl j)))) :
    ∃ a : Fin m → localOperators c, Frame c z a := by
  have build (i : Fin m) : ∃ A : localOperators c,
      (∀ x y, A.val (x*y) = x * A.val y + y * A.val x) ∧
      ∀ j, A.val (z j) = if i = j then 1 else 0 := by
    let J := (jac e g).map (q.comp ψ)
    obtain ⟨B,hB⟩ := hu.exists_right_inv
    let t := e.symm (.inl i)
    let D : R →+ S := ∑ j, B j t • L j
    have app (x) : D x = ∑ j, B j t * L j x := by simp [D]
    have dc (u) : D (ψ (C u)) = 0 := by simp [app,hc]
    have dm (x y) : D (x*y) = q x * D y + q y * D x := by
      simp only [app,hm,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have H (l : Fin n) : D (ψ (chartPoly e g l)) = if l = t then 1 else 0 := by
      have h := chain (q.comp ψ) (D.comp ψ.toAddMonoidHom) dc
        (fun x y => by change D (ψ (x*y)) = _; rw [map_mul,dm]; rfl) (chartPoly e g l)
      have Xval (j) : D (ψ (X j)) = B j t := by simp [app,hx]
      change D (ψ (chartPoly e g l)) = ∑ j, q (ψ (pderiv j (chartPoly e g l))) • D (ψ (X j)) at h
      simp only [Xval,smul_eq_mul] at h
      refine h.trans ?_
      change (J * B) l t = _
      rw [show J * B = 1 from hB,Matrix.one_apply]
    have dg (j) : D ((ψ ∘ g) j) = 0 := by
      simpa [t,chartPoly] using H (e.symm (.inr j))
    obtain ⟨P,hP,hM⟩ := descend q hq _ hk D dm dg
    have pc (u) : P (c u) = 0 := by rw [← hC,hP,dc]
    refine ⟨toOp c P pc hM,hM,?_⟩
    intro j
    change P (z j) = _
    rw [hz,map_sub,hP,pc,sub_zero]
    simpa [t,chartPoly,eq_comm] using H (e.symm (.inl j))
  choose a ha using build
  exact ⟨a,ha⟩
end

section
variable {R S : Type} [CommRing R] [CommRing S] (c : ℂ →+* R) (φ : R →+* S)
  (z : Fin m → R)

lemma pullFrame (hr : rigid c z) (inj : Function.Injective φ)
    (a : Fin m → localOperators (φ.comp c)) (ha : Frame (φ.comp c) (φ ∘ z) a) :
    ∃ d : Fin m → localOperators c, Frame c z d ∧ ∀ i, Extends c φ (d i) (a i) := by
  let : Module R S := Module.compHom S φ
  let L : R →ₗ[R] S :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun x y => map_mul φ x y }
  let q := LinearMap.range L
  let π := q.mkQ
  have sm (x : R) (y : S) : x • π y = π (φ x * y) := (map_smul π x y).symm
  have build (i : Fin m) : ∃ P : localOperators c, Extends c φ P (a i) ∧
      (∀ x y, P.val (x*y) = x * P.val y + y * P.val x) ∧
      ∀ j, P.val (z j) = if i = j then 1 else 0 := by
    let D := (a i).val
    have dm := (ha i).1
    have one : D 1 = 0 := deriv_one _ _ a ha i
    have dc (u) : D (φ (c u)) = 0 := by
      have h : D (φ (c u) * 1) = φ (c u) * D 1 := (a i).property.1 u 1
      simpa [one] using h
    let T := π.toAddMonoidHom.comp (D.comp φ.toAddMonoidHom)
    have hT (x : R) : T x = π (D (φ x)) := rfl
    have zero : T = 0 := by
      apply hr
      · intro u; rw [hT,dc,map_zero]
      · intro j
        have h : D (φ (z j)) = if i = j then 1 else 0 := (ha i).2 j
        rw [hT,h]
        split
        · exact (Submodule.Quotient.mk_eq_zero q).mpr ⟨1,map_one φ⟩
        · exact map_zero π
      · intro x y
        rw [hT,hT,hT,map_mul,sm,sm,← map_add]
        exact congrArg π (dm _ _)
    have ex (x : R) : ∃ y, φ y = D (φ x) := by
      have h : π (D (φ x)) = 0 := (hT x).symm.trans (DFunLike.congr_fun zero x)
      exact (Submodule.Quotient.mk_eq_zero q).mp h
    choose f hf using ex
    let P : R →+ R :=
      { toFun := f
        map_zero' := inj (by rw [hf,map_zero,map_zero])
        map_add' := fun x y => inj (by rw [hf,map_add,map_add,map_add,hf,hf]) }
    have hp (x) : φ (P x) = D (φ x) := hf x
    have hc (u) : P (c u) = 0 := inj (by rw [hp,dc,map_zero])
    have hm (x y) : P (x*y) = x * P y + y * P x := by
      apply inj
      rw [hp,map_add,map_mul φ,map_mul φ,map_mul φ,hp,hp]
      exact dm _ _
    refine ⟨toOp c P hc hm,fun x => (hp x).symm,hm,?_⟩
    intro j
    change P (z j) = _
    apply inj
    rw [hp,apply_ite φ,map_one,map_zero]
    exact (ha i).2 j
  choose d hd using build
  exact ⟨d,fun i => (hd i).2,fun i => (hd i).1⟩

theorem ofFrame (hr : rigid c z) (inj : Function.Injective φ)
    {I : Ideal S} (hd : Dense φ I) (sep : ⨅ k : ℕ, I ^ k = ⊥)
    (H : ∃ a, Frame (φ.comp c) (φ ∘ z) a) :
    freeParts c z ∧ ∃ E : {F : localOperators c →+* localOperators (φ.comp c) //
      (∀ P x, (F P).val (φ x) = φ (P.val x)) ∧
      ∀ k P, P ∈ localOrder c k → F P ∈ localOrder (φ.comp c) k}, comparison c φ E.val z := by
  obtain ⟨a,ha⟩ := H
  obtain ⟨d,hD,he⟩ := pullFrame c φ z hr inj a ha
  have h := dualOfFrame c z d hD
  have hf := freeOfFrame c z hr d h
  obtain ⟨E,hE,hk,hc⟩ := compareFrames c φ z hf hd sep d a h (dualOfFrame _ _ a ha) he
  exact ⟨hf,⟨E,hE,hk⟩,hc⟩
end

section
variable {R S : Type} [CommRing R] [CommRing S]

lemma injectJets (φ : R →+* S) (I : Ideal R) (J : Ideal S)
    (t : affinePolynomials m →+* R) (hr : jets I t) (hs : jets J (φ.comp t))
    (hj : I.map φ = J) (sep : ⨅ k : ℕ, I ^ k = ⊥) :
    Function.Injective φ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  suffices x ∈ ⨅ k : ℕ, I ^ k by rwa [sep,Ideal.mem_bot] at this
  rw [Submodule.mem_iInf]
  intro k
  obtain ⟨A,hA⟩ := hr k
  obtain ⟨B,hB⟩ := hs k
  obtain ⟨y,hy⟩ := A.surjective (Ideal.Quotient.mk _ x)
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hA] at hy
  have h := Ideal.mem_map_of_mem φ (Ideal.Quotient.eq.mp hy)
  rw [Ideal.map_pow,hj,map_sub,hx,sub_zero] at h
  have hb : B (Ideal.Quotient.mk _ P) = 0 := (hB P).trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hp := B.injective (hb.trans (map_zero B).symm)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← hy,← hA,hp,map_zero]

lemma presented {t : affinePolynomials m →+* R} {I : Ideal R} (hr : jets I t)
    {φ : R →+* S} {J : Ideal S} (hs : jets J (φ.comp t))
    (hj : I.map φ = J) (sep : ⨅ k : ℕ, I ^ k = ⊥) (sep' : ⨅ k : ℕ, J ^ k = ⊥)
    (c : ℂ →+* R) (ρ : affinePolynomials n →+* R)
    (hC : ∀ u, ρ (C u) = c u)
    (hz : ∀ i, t (X i) = ρ (X (e.symm (.inl i))) - c (p.1 (e.symm (.inl i))))
    (hg : ∀ i, ρ (g i) = 0)
    (hu : ∀ P, eval p.1 P ≠ 0 → IsUnit (ρ P))
    (hfrac : ∀ a : R, ∃ P Q, IsUnit (ρ Q) ∧ a * ρ Q = ρ P)
    (q : Rn n →+* S) (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.span (Set.range (polynomialGerm p.1 ∘ g)))
    (hcomm : ∀ P, q (polynomialGerm p.1 P) = φ (ρ P))
    (jacob : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) :
    let z := fun i => t (X i)
    freeParts c z ∧ ∃ E : {F : localOperators c →+* localOperators (φ.comp c) //
      (∀ P x, (F P).val (φ x) = φ (P.val x)) ∧
      ∀ k P, P ∈ localOrder c k → F P ∈ localOrder (φ.comp c) k}, comparison c φ E.val z := by
  let z := fun i => t (X i)
  have hrig := rigidCriterion p e g c ρ hC z hz hg (jacUnit p e g ρ hu jacob) hfrac
  apply ofFrame c φ z hrig (injectJets φ I J t hr hs hj sep) (denseOfJets φ J t hs) sep'
  let ψ := polynomialGerm p.1
  have unit : ∀ P, eval p.1 P ≠ 0 → IsUnit (q.comp ψ P) :=
    fun P h => (hcomm P).symm ▸ (hu _ h).map φ
  refine adjusted p e g ψ q hq hk (fun i => q.toAddMonoidHom.comp (partialG i))
    ?_ ?_ ?_ (jacUnit p e g _ unit jacob) _ ?_ _ ?_
  · intro i x y
    change q (partialG i (x*y)) = q x * q (partialG i y) + q y * q (partialG i x)
    rw [partial_mul,map_add,map_mul,map_mul]
  · intro i u
    change q (partialG i (ψ (C u))) = 0
    rw [show ψ (C u) = complexGerm n u from eval₂Hom_C _ _ _,partial_const,map_zero]
  · intro i j
    change q (partialG i (ψ (X j))) = _
    rw [show ψ (X j) = complexGerm n (p.1 j) + coordinateGerm j from eval₂Hom_X' _ _ _,
      map_add,partial_const,zero_add,partial_coord,apply_ite q,map_one,map_zero]
  · intro u
    exact (hcomm _).trans (congrArg φ (hC u))
  · intro j
    change φ (t (X j)) = _
    rw [hz,map_sub,hcomm]
    rfl
end

lemma localUnit (P : affinePolynomials n) (h : eval p.1 P ≠ 0) : IsUnit (polyMap p P) := by
  let s : (RingHom.ker (pointValue p.1)).primeCompl :=
    ⟨P,by rw [Ideal.mem_primeCompl_iff,RingHom.mem_ker,pointValue_eq_eval]; exact h⟩
  exact (IsLocalization.map_units (ambientLocal p.1) s).map (Ideal.Quotient.mk (localEquations p))

lemma fractions (a : algebraicLocal p) : ∃ P Q, IsUnit (polyMap p Q) ∧
    a * polyMap p Q = polyMap p P := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨⟨P,Q⟩,h⟩ := IsLocalization.surj (RingHom.ker (pointValue p.1)).primeCompl x
  let q := Ideal.Quotient.mk (localEquations p)
  refine ⟨P,Q.val,(IsLocalization.map_units (ambientLocal p.1) Q).map q,?_⟩
  exact (map_mul q _ _).symm.trans (congrArg q h)

lemma sepAnalytic (h : (anIdeal p).IsMaximal) :
    ⨅ k : ℕ, (anIdeal p) ^ k = ⊥ := by
  let := (localGerms n).1
  let := (localGerms n).2
  let I := (localEquations p).map (ambientComparison p.1)
  have : Nontrivial (analyticLocal p) := (Ideal.Quotient.mk (anIdeal p)).domain_nontrivial
  let := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing (R := analyticLocal p) (anIdeal p) h.ne_top

lemma kernel (he : localEquations p =
    (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1))) :
    RingHom.ker (Ideal.Quotient.mk ((localEquations p).map (ambientComparison p.1))) =
      Ideal.span (Set.range (polynomialGerm p.1 ∘ g)) := by
  rw [Ideal.mk_ker,he,Ideal.map_map,Ideal.map_span,← Set.range_comp]
  have eq : (ambientComparison p.1).comp (algebraMap (affinePolynomials n) (ambientLocal p.1)) =
      polynomialGerm p.1 := RingHom.ext (ambient_polynomial p)
  rw [eq]

end JointExpansions.AN19.JetExtension

namespace JointExpansions.AN19
open JetExtension ParameterSpec Parameters

set_option maxHeartbeats 800000 in
theorem jetExtension : ExtensionSpec.jetExtension := by
  intro n p h
  obtain ⟨m,r,e,g,he,hz,hj⟩ := smoothPresentation p h
  obtain ⟨_,ia,ib,ha,hb⟩ := formalParameters p e g he hz hj
  have : IsRegularLocalRing (algebraicLocal p) := h
  have : IsLocalRing (algebraicLocal p) := @IsRegularLocalRing.toIsLocalRing _ _ h
  have sep := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := algebraicLocal p) (algIdeal p) ia.ne_top
  refine ⟨m,r,e,g,he,hz,hj,?_⟩
  refine @presented n m r p e g _ _ _ _ _ _ ha _ _ hb (map_max p) sep (sepAnalytic p ib)
    (algebraicConstants p) (polyMap p) (fun _ => rfl) ?_ ?_ (localUnit p) (fractions p)
    (Ideal.Quotient.mk ((localEquations p).map (ambientComparison p.1))) Ideal.Quotient.mk_surjective (kernel p g he) ?_ hj
  · intro i
    rw [params,eval₂Hom_X',map_sub]
    rfl
  · intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [he]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
  · intro P
    rw [← ambient_polynomial p P]
    rfl

end JointExpansions.AN19
