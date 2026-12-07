import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowIntersectionRing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraCore.P103.Ch07.RegularDomain
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.RegularAcyclicity

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowMovingLemma
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalInvarianceOfProperProducts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum TensorProduct BigOperators

universe u

namespace SchemeFoundations.ChowIntersectionRing

open ChowCycleSpecs
open Specs.SchemeFoundations.ChowIntersectionRing
open Specs.SchemeFoundations.ChowMovingLemma
open Specs.SchemeFoundations.RationalInvarianceOfProperProducts
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (CyclesMeetProperly ProperIn cycleProduct)
open Specs.SchemeFoundations.MovingByProjectiveTranslation (TestSubvariety)
open SchemeFoundations.ProperIntersectionTorCycle (cycleProductAddLeft cycleProductAddRight cycleProductSymm)
open private properIn_iff_dim properIn_iff_pointwise properIn_mono genericPointsIn_subset
  pointDim_le_of_mem_closure range_reducedClosureι exists_generic_specializing cycleSupport_closed closure_subset_cycleSupport
  pointDim_lt_of_mem_closure_of_ne
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections

noncomputable section

set_option linter.style.haveILetI false

variable {X : Scheme.{u}} {n : ℕ} {r s : ℤ}

private theorem projective_proper {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (hp : ClassicallyProjective p) : IsProper p := by
  obtain ⟨N, i, hi, rfl⟩ := hp
  letI := hi
  letI := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) N
  infer_instance

private theorem moveAgainstTests (moving : movingLemmaType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {ι : Type u} [Finite ι] (T : ι → TestSubvariety X) (a : Cycles X r) :
    ∃ b : Cycles X r, MeetsTests n T b ∧ cycleClass r b = cycleClass r a := by
  obtain ⟨N, i, hi, hcomp⟩ := hp
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.fieldModel k N
  let j := i ≫ e.hom.left
  letI := hi
  haveI : IsClosedImmersion j := by dsimp only [j]; infer_instance
  have hj : j ≫ (Specs.SchemeFoundations.MovingProjectionResidualCycle.projectiveSpace k N).hom = p := by
    change (i ≫ e.hom.left) ≫ _ = p
    rw [Category.assoc, Over.w, hcomp]
  haveI : Smooth (j ≫ (Specs.SchemeFoundations.MovingProjectionResidualCycle.projectiveSpace k N).hom) :=
    hj.symm ▸ ‹Smooth p›
  exact moving k N n j hn T r a

private def pointTest (x : CyclePoint X s) : TestSubvariety X :=
  { scheme := reducedClosure x.1
    ι := reducedClosureι x.1
    closed := inferInstance
    integral := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x.1
    dim := s.toNat
    dimension := (SchemeFoundations.ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2 }

private theorem meetsPointTest {d : ℤ} {a : Cycles X d} {x : CyclePoint X s}
    (h : ∀ y ∈ a.support, topologicalKrullDim
      ↥(closure ({y.1} : Set X) ∩ Set.range (pointTest x).ι) ≤ dimBound (d + (pointTest x).dim - n)) :
    ∀ y ∈ a.support,
      ProperIn (closure ({y.1} : Set X) ∩ closure ({x.1} : Set X)) (d + s - n) := by
  intro y hy
  apply (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mpr
  have hx : (s.toNat : ℤ) = s := Int.toNat_of_nonneg x.2.1
  have h' := h y hy
  change topologicalKrullDim ↥(closure ({y.1} : Set X) ∩ Set.range (reducedClosureι x.1)) ≤
    dimBound (d + (s.toNat : ℤ) - n) at h'
  rwa [range_reducedClosureι, hx] at h'

private theorem meets_symm {a : Cycles X r} {b : Cycles X s}
    (h : CyclesMeetProperly n a b) : CyclesMeetProperly n b a := by
  intro y hy x hx
  simpa only [Set.inter_comm, add_comm s r] using h x hx y hy

private theorem moveAgainstTwo (moving : movingLemmaType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (a : Cycles X r) (b b' : Cycles X s) :
    ∃ c, CyclesMeetProperly n c b ∧ CyclesMeetProperly n c b' ∧ cycleClass r c = cycleClass r a := by
  classical
  let ι := (↥b.support) ⊕ (↥b'.support)
  let tests : ι → TestSubvariety X := Sum.elim (fun x => pointTest x.1) (fun x => pointTest x.1)
  obtain ⟨c, hc, hcl⟩ := moveAgainstTests moving p hp hn tests a
  refine ⟨c, ?_, ?_, hcl⟩
  · intro y hy x hx
    exact meetsPointTest (fun z hz => hc z hz (.inl ⟨x, hx⟩)) y hy
  · intro y hy x hx
    exact meetsPointTest (fun z hz => hc z hz (.inr ⟨x, hx⟩)) y hy

private def productWith [IsNoetherian X] (n : ℕ) (b : Cycles X s) :
    Cycles X r →+ Cycles X (r + s - n) where
  toFun a := cycleProduct n a b
  map_add' a a' := cycleProductAddLeft n a a' b
  map_zero' := by
    have h := cycleProductAddLeft n (0 : Cycles X r) 0 b
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem quotient_eq_iff [IsNoetherian X] {a b : Cycles X r} :
    cycleClass r a = cycleClass r b ↔ a - b ∈ RationalEquivalence X r :=
  QuotientAddGroup.eq_iff_sub_mem

private theorem subtract_meets {a a' : Cycles X r} {b : Cycles X s}
    (hab : CyclesMeetProperly n a b) (ha'b : CyclesMeetProperly n a' b) :
    CyclesMeetProperly n (a - a') b := by
  intro x hx
  by_cases ha : x ∈ a.support
  · exact hab x ha
  · by_cases ha' : x ∈ a'.support
    · exact ha'b x ha'
    · exact False.elim (Finsupp.mem_support_iff.mp hx (by
        simp [Finsupp.notMem_support_iff.mp ha, Finsupp.notMem_support_iff.mp ha']))

private theorem left_independent [IsNoetherian X]
    (invariance : ∀ {d e : ℤ} (a : Cycles X d) (b : Cycles X e),
      a ∈ RationalEquivalence X d → CyclesMeetProperly n a b →
      cycleProduct n a b ∈ RationalEquivalence X (d + e - n))
    {a a' : Cycles X r} {b : Cycles X s}
    (hab : CyclesMeetProperly n a b) (ha'b : CyclesMeetProperly n a' b)
    (ha : cycleClass r a = cycleClass r a') :
    cycleClass _ (cycleProduct n a b) = cycleClass _ (cycleProduct n a' b) := by
  apply quotient_eq_iff.mpr
  rw [← show cycleProduct n (a - a') b = cycleProduct n a b - cycleProduct n a' b
    from map_sub (productWith n b) a a']
  exact invariance _ _ (quotient_eq_iff.mp ha) (subtract_meets hab ha'b)

private theorem regrade_toCycle {d e : ℤ} (h : d = e) (a : Cycles X d) :
    toCycle (cast (congrArg (Cycles X) h) a) = toCycle a := by
  subst e
  rfl

private theorem toCycle_injective {d : ℤ} : Function.Injective (@toCycle X d) := by
  intro a b h
  ext x
  simpa using congrArg (fun c : AlgebraicCycle X ℤ => c x.1) h

private theorem cast_cycleClass [IsNoetherian X] {d e : ℤ} (h : d = e) (a : Cycles X d) :
    cycleClass e (cast (congrArg (Cycles X) h) a) =
      cast (congrArg (Chow X) h) (cycleClass d a) := by
  subst e
  rfl

private theorem graded_left_independent [IsNoetherian X]
    (invariance : ∀ {d e : ℤ} (a : Cycles X d) (b : Cycles X e),
      a ∈ RationalEquivalence X d → CyclesMeetProperly n a b →
      cycleProduct n a b ∈ RationalEquivalence X (d + e - n))
    {i j : ℤ} {a a' : Cycles X ((n : ℤ) - i)} {b : Cycles X ((n : ℤ) - j)}
    (hab : CyclesMeetProperly n a b) (ha'b : CyclesMeetProperly n a' b)
    (ha : cycleClass _ a = cycleClass _ a') :
    cycleClass _ (gradedCycleProduct n a b) = cycleClass _ (gradedCycleProduct n a' b) := by
  unfold gradedCycleProduct
  rw [cast_cycleClass, cast_cycleClass, left_independent invariance hab ha'b ha] <;> omega

private theorem graded_comm [IsNoetherian X]
    {i j : ℤ} (a : Cycles X ((n : ℤ) - i)) (b : Cycles X ((n : ℤ) - j)) :
    gradedCycleProduct n a b =
      cast (congrArg (fun t : ℤ => Cycles X ((n : ℤ) - t)) (add_comm j i))
        (gradedCycleProduct n b a) := by
  apply toCycle_injective
  unfold gradedCycleProduct
  rw [regrade_toCycle, regrade_toCycle, regrade_toCycle] <;> try omega
  ext x
  exact cycleProductSymm n a b x

private theorem graded_right_independent [IsNoetherian X]
    (invariance : ∀ {d e : ℤ} (a : Cycles X d) (b : Cycles X e),
      a ∈ RationalEquivalence X d → CyclesMeetProperly n a b →
      cycleProduct n a b ∈ RationalEquivalence X (d + e - n))
    {i j : ℤ} {a : Cycles X ((n : ℤ) - i)} {b b' : Cycles X ((n : ℤ) - j)}
    (hab : CyclesMeetProperly n a b) (hab' : CyclesMeetProperly n a b')
    (hb : cycleClass _ b = cycleClass _ b') :
    cycleClass _ (gradedCycleProduct n a b) = cycleClass _ (gradedCycleProduct n a b') := by
  rw [graded_comm a b, graded_comm a b']
  rw [cast_cycleClass, cast_cycleClass] <;> try omega
  exact congrArg _ (graded_left_independent invariance (meets_symm hab) (meets_symm hab') hb)

private theorem class_surj [IsNoetherian X] (d : ℤ) :
    Function.Surjective (cycleClass (X := X) d) :=
  QuotientAddGroup.mk'_surjective _

/-- Rational equivalence of the two factors preserves the value of a proper
product. An intermediate representative meets both right-hand cycles. -/
private theorem proper_pair_independent (moving : movingLemmaType.{u})
    (invariance : rationalInvarianceType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {i j : ℤ} {a a' : Cycles X ((n : ℤ) - i)} {b b' : Cycles X ((n : ℤ) - j)}
    (hab : CyclesMeetProperly n a b) (ha'b' : CyclesMeetProperly n a' b')
    (ha : cycleClass _ a = cycleClass _ a') (hb : cycleClass _ b = cycleClass _ b') :
    cycleClass _ (gradedCycleProduct n a b) = cycleClass _ (gradedCycleProduct n a' b') := by
  obtain ⟨_, hInv⟩ := invariance p hp n hn
  obtain ⟨c, hcb, hcb', hc⟩ := moveAgainstTwo moving p hp hn a b b'
  exact (graded_left_independent hInv hab hcb hc.symm).trans
    ((graded_right_independent hInv hcb hcb' hb).trans
      (graded_left_independent hInv hcb' ha'b' (hc.trans ha)))

theorem productExists_conditional (moving : movingLemmaType.{u})
    (invariance : rationalInvarianceType.{u}) : productExistsType.{u} := by
  intro k _ _ X _ p _ hp n hn
  letI := projective_proper p hp
  letI := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  refine ⟨inferInstance, fun i j => ?_⟩
  have H (A : GradedChow X n i) (B : GradedChow X n j) :
      ∃ a : Cycles X ((n : ℤ) - i), ∃ b : Cycles X ((n : ℤ) - j),
      cycleClass _ a = A ∧ cycleClass _ b = B ∧ CyclesMeetProperly n a b := by
    obtain ⟨a, ha⟩ := class_surj _ A
    obtain ⟨b, hb⟩ := class_surj _ B
    obtain ⟨c, hc, _, hcl⟩ := moveAgainstTwo moving p hp hn a b b
    exact ⟨c, b, hcl.trans ha, hb, hc⟩
  let m (A : GradedChow X n i) (B : GradedChow X n j) :=
    cycleClass _ (gradedCycleProduct n (H A B).choose (H A B).choose_spec.choose)
  have hm : IsChowProduct n m := by
    intro a b hab
    let ex := H (cycleClass _ a) (cycleClass _ b)
    exact proper_pair_independent moving invariance p hp hn ex.choose_spec.choose_spec.2.2 hab
      ex.choose_spec.choose_spec.1 ex.choose_spec.choose_spec.2.1
  refine ⟨m, hm, ?_⟩
  intro m' hm'
  funext A B
  obtain ⟨a, b, rfl, rfl, hab⟩ := H A B
  exact (hm' a b hab).trans (hm a b hab).symm

private theorem graded_pi_eq {ι : Type u} {A : ι → ℤ → Type u} {d e : ℤ}
    {a : ∀ i, A i d} {b : ∀ i, A i e} (hde : d = e)
    (h : ∀ i, GradedMonoid.mk d (a i) = GradedMonoid.mk e (b i)) :
    GradedMonoid.mk (A := fun d => ∀ i, A i d) d a = GradedMonoid.mk e b := by
  subst e
  exact congrArg (GradedMonoid.mk d) (funext fun i => Sigma.mk.inj_iff.mp (h i) |>.2 |> eq_of_heq)

/-- A finite component presentation carries the grade-by-grade product
of its component rings, including the empty presentation. -/
theorem componentwiseRing_conditional : componentwiseRingType.{u} := by
  intro k _ _ X p ι _ E
  letI (i : ι) := E.noetherian i
  letI (i : ι) := E.integral i
  intro R hR
  let S : DirectSum.GCommRing (fun j : ℤ => ∀ i, ComponentChow E i j) :=
    { one := fun i => (R i).one
      mul := fun a b i => (R i).mul (a i) (b i)
      mul_zero := fun a => funext fun i => (R i).mul_zero (a i)
      zero_mul := fun b => funext fun i => (R i).zero_mul (b i)
      mul_add := fun a b c => funext fun i => (R i).mul_add (a i) (b i) (c i)
      add_mul := fun a b c => funext fun i => (R i).add_mul (a i) (b i) (c i)
      one_mul := fun ⟨d, a⟩ => graded_pi_eq (zero_add d) (fun i => (R i).one_mul ⟨d, a i⟩)
      mul_one := fun ⟨d, a⟩ => graded_pi_eq (add_zero d) (fun i => (R i).mul_one ⟨d, a i⟩)
      mul_assoc := fun ⟨d, a⟩ ⟨e, b⟩ ⟨f, c⟩ =>
        graded_pi_eq (add_assoc d e f) (fun i => (R i).mul_assoc ⟨d, a i⟩ ⟨e, b i⟩ ⟨f, c i⟩)
      mul_comm := fun ⟨d, a⟩ ⟨e, b⟩ =>
        graded_pi_eq (add_comm d e) (fun i => (R i).mul_comm ⟨d, a i⟩ ⟨e, b i⟩)
      gnpow := fun m {_} a i => (R i).gnpow m (a i)
      gnpow_zero' := fun ⟨d, a⟩ =>
        graded_pi_eq (zero_nsmul d) (fun i => (R i).gnpow_zero' ⟨d, a i⟩)
      gnpow_succ' := fun m ⟨d, a⟩ =>
        graded_pi_eq (succ_nsmul d m) (fun i => (R i).gnpow_succ' m ⟨d, a i⟩)
      natCast := fun m i => (R i).natCast m
      natCast_zero := funext fun i => (R i).natCast_zero
      natCast_succ := fun m => funext fun i => (R i).natCast_succ m
      intCast := fun m i => (R i).intCast m
      intCast_ofNat := fun m => funext fun i => (R i).intCast_ofNat m
      intCast_negSucc_ofNat := fun m => funext fun i => (R i).intCast_negSucc_ofNat m }
  exact ⟨S, fun _ _ _ _ _ => rfl, fun i => (hR i).2⟩

private theorem add_meets_left {a a' : Cycles X r} {b : Cycles X s}
    (hab : CyclesMeetProperly n a b) (ha'b : CyclesMeetProperly n a' b) :
    CyclesMeetProperly n (a + a') b := by
  classical
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
  · exact hab x h
  · exact ha'b x h

private theorem cast_add_cycles {d e : ℤ} (h : d = e) (a b : Cycles X d) :
    cast (congrArg (Cycles X) h) (a + b) =
      cast (congrArg (Cycles X) h) a + cast (congrArg (Cycles X) h) b := by
  subst e
  rfl

private theorem graded_add_left [IsNoetherian X] {i j : ℤ}
    (a a' : Cycles X ((n : ℤ) - i)) (b : Cycles X ((n : ℤ) - j)) :
    gradedCycleProduct n (a + a') b =
      gradedCycleProduct n a b + gradedCycleProduct n a' b := by
  unfold gradedCycleProduct
  rw [cycleProductAddLeft, cast_add_cycles]
  omega

private theorem graded_add_right [IsNoetherian X] {i j : ℤ}
    (a : Cycles X ((n : ℤ) - i)) (b b' : Cycles X ((n : ℤ) - j)) :
    gradedCycleProduct n a (b + b') =
      gradedCycleProduct n a b + gradedCycleProduct n a b' := by
  unfold gradedCycleProduct
  rw [cycleProductAddRight, cast_add_cycles]
  omega

private theorem dimBound_mono : Monotone dimBound := by
  intro d e h
  by_cases hd : 0 ≤ d
  · have he : 0 ≤ e := hd.trans h
    have ht : d.toNat ≤ e.toNat := Int.toNat_le_toNat h
    simpa [dimBound, hd, he] using (show (d.toNat : WithBot ℕ∞) ≤ (e.toNat : WithBot ℕ∞) by
      exact_mod_cast ht)
  · simp [dimBound, hd]

private theorem nat_le_of_le_dimBound {m : ℕ} {d : ℤ}
    (h : (m : WithBot ℕ∞) ≤ dimBound d) : (m : ℤ) ≤ d := by
  by_cases hd : 0 ≤ d
  · have ht : m ≤ d.toNat := by exact_mod_cast (show (m : WithBot ℕ∞) ≤
      (d.toNat : WithBot ℕ∞) by simpa [dimBound, hd] using h)
    omega
  · simp [dimBound, hd] at h

open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport) in
private theorem moveAgainstIntersection (moving : movingLemmaType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {t : ℤ} (a : Cycles X r) (b : Cycles X s) (c : Cycles X t)
    (hab : CyclesMeetProperly n a b) :
    ∃ z, CyclesMeetProperly n a z ∧ CyclesMeetProperly n b z ∧
      ProperIn (cycleSupport a ∩ cycleSupport b ∩ cycleSupport z) (r + s - n + t - n) ∧
      cycleClass _ z = cycleClass _ c := by
  classical
  letI := projective_proper p hp
  let S := cycleSupport a ∩ cycleSupport b
  have hS : IsClosed S :=
    (cycleSupport_closed a).inter
      (cycleSupport_closed b)
  have dimS (x : X) (hx : x ∈ S) : pointDim x ≤ dimBound (r + s - n) := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx.1
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨hv, hxv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hw, hxw⟩ := Set.mem_iUnion.mp hw
    exact (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp
      (hab v hv w hw) x ⟨hxv, hxw⟩
  let I := ↥(genericPointsIn S)
  letI : Fintype I := (finite_genericPointsIn S).fintype
  have hex (x : I) : ∃ m : ℕ, HasDimension (pointDim x.1) (m : ℤ) := by
    let e := reducedClosureι x.1
    letI : IsIntegral (reducedClosure x.1) := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x.1
    obtain ⟨m, hm, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k
      (reducedClosure x.1) (e ≫ p)
    rw [SchemeFoundations.ChowCycleGroups.reducedClosureDimension] at hm
    exact ⟨m, Int.natCast_nonneg _, by simpa using hm⟩
  let q (x : I) : CyclePoint X ((hex x).choose : ℤ) := ⟨x.1, (hex x).choose_spec⟩
  let tests : (↥a.support ⊕ ↥b.support) ⊕ I → TestSubvariety X :=
    Sum.elim (Sum.elim (fun x => pointTest x.1) (fun x => pointTest x.1))
      (fun x => pointTest (q x))
  obtain ⟨z, hz, hcl⟩ := moveAgainstTests moving p hp hn tests c
  refine ⟨z, meets_symm ?_, meets_symm ?_, ?_, hcl⟩
  · intro y hy x hx
    exact meetsPointTest (fun w hw => hz w hw (.inl (.inl ⟨x, hx⟩))) y hy
  · intro y hy x hx
    exact meetsPointTest (fun w hw => hz w hw (.inl (.inr ⟨x, hx⟩))) y hy
  · intro x hx
    obtain ⟨hxS, hxz⟩ := genericPointsIn_subset _ hx
    obtain ⟨η, hη, hxη⟩ := exists_generic_specializing hS hxS
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hxz
    obtain ⟨hy, hxy⟩ := Set.mem_iUnion.mp hy
    let η' : I := ⟨η, hη⟩
    have hProper := meetsPointTest (n := n) (x := q η')
      (fun w hw => hz w hw (.inr η')) y hy
    have hd := (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp
      hProper x ⟨hxy, hxη⟩
    have hηdim := dimS η (genericPointsIn_subset S hη)
    rw [show pointDim η = ((hex η').choose : WithBot ℕ∞) by
      simpa using (hex η').choose_spec.2] at hηdim
    have hle := nat_le_of_le_dimBound hηdim
    exact hd.trans (dimBound_mono (by omega))

private theorem graded_mk_cast {A : ℤ → Type u} {i j : ℤ}
    (h : i = j) (a : A i) :
    GradedMonoid.mk i a = GradedMonoid.mk j (cast (congrArg A h) a) := by
  subst j
  rfl

private theorem regrade_product_left [IsNoetherian X] {d e f : ℤ} (h : d = e)
    (a : Cycles X d) (b : Cycles X f) :
    toCycle (cycleProduct n (cast (congrArg (Cycles X) h) a) b) =
      toCycle (cycleProduct n a b) := by
  subst e
  rfl

private theorem regrade_product_right [IsNoetherian X] {d e f : ℤ} (h : d = e)
    (a : Cycles X f) (b : Cycles X d) :
    toCycle (cycleProduct n a (cast (congrArg (Cycles X) h) b)) =
      toCycle (cycleProduct n a b) := by
  subst e
  rfl

private theorem regrade_meets_left {d e f : ℤ} (h : d = e)
    (a : Cycles X d) (b : Cycles X f) :
    CyclesMeetProperly n (cast (congrArg (Cycles X) h) a) b ↔ CyclesMeetProperly n a b := by
  subst e
  rfl

private theorem regrade_meets_right {d e f : ℤ} (h : d = e)
    (a : Cycles X f) (b : Cycles X d) :
    CyclesMeetProperly n a (cast (congrArg (Cycles X) h) b) ↔ CyclesMeetProperly n a b := by
  subst e
  rfl

private theorem graded_associative [IsNoetherian X] {i j l : ℤ}
    (a : Cycles X ((n : ℤ) - i)) (b : Cycles X ((n : ℤ) - j))
    (c : Cycles X ((n : ℤ) - l))
    (h : toCycle (cycleProduct n (cycleProduct n a b) c) =
      toCycle (cycleProduct n a (cycleProduct n b c))) :
    cast (congrArg (fun d : ℤ => Cycles X ((n : ℤ) - d)) (add_assoc i j l))
      (gradedCycleProduct n (gradedCycleProduct n a b) c) =
        gradedCycleProduct n a (gradedCycleProduct n b c) := by
  apply toCycle_injective
  unfold gradedCycleProduct
  rw [regrade_toCycle, regrade_toCycle, regrade_toCycle, regrade_product_left,
    regrade_product_right] <;> first | exact h | omega

@[instance_reducible] private def makeGradedRing {A : ℤ → Type u} [∀ i, AddCommGroup (A i)]
    (unit : A 0) (m : ∀ {i j : ℤ}, A i → A j → A (i + j))
    (hadd : ∀ {i j} (a a' : A i) (b : A j), m (a + a') b = m a b + m a' b)
    (hmadd : ∀ {i j} (a : A i) (b b' : A j), m a (b + b') = m a b + m a b')
    (hcomm : ∀ {i j} (a : A i) (b : A j),
      GradedMonoid.mk (i + j) (m a b) = GradedMonoid.mk (j + i) (m b a))
    (hassoc : ∀ {i j l} (a : A i) (b : A j) (c : A l),
      GradedMonoid.mk ((i + j) + l) (m (m a b) c) =
        GradedMonoid.mk (i + (j + l)) (m a (m b c)))
    (hOne : ∀ {i} (a : A i), GradedMonoid.mk (0 + i) (m unit a) = GradedMonoid.mk i a) :
    DirectSum.GCommRing A := by
  letI : GradedMonoid.GMul A := ⟨m⟩
  letI : GradedMonoid.GOne A := ⟨unit⟩
  exact {
    mul := m
    one := unit
    mul_zero := fun {_ j} a => by
      have h := hmadd a (0 : A j) 0
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    zero_mul := fun {i _} b => by
      have h := hadd (0 : A i) 0 b
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    mul_add := hmadd
    add_mul := hadd
    one_mul := fun ⟨_, a⟩ => hOne a
    mul_one := fun ⟨_, a⟩ => (hcomm a unit).trans (hOne a)
    mul_assoc := fun ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩ => hassoc a b c
    mul_comm := fun ⟨_, a⟩ ⟨_, b⟩ => hcomm a b
    natCast := fun t => t • unit
    natCast_zero := zero_nsmul _
    natCast_succ := fun t => succ_nsmul unit t
    intCast := fun t => t • unit
    intCast_ofNat := fun t => ofNat_zsmul unit t
    intCast_negSucc_ofNat := fun t => negSucc_zsmul unit t }

private theorem disjoint_irreducible_components_of_domains
    [∀ x : X, IsDomain (X.presheaf.stalk x)] :
    Pairwise (fun c d : irreducibleComponents X => Disjoint c.1 d.1) := by
  intro c d hne
  refine Set.disjoint_left.mpr fun x hxc hxd => hne (Subtype.ext ?_)
  let f := X.fromSpecStalk x
  let z := f (genericPoint (Spec (X.presheaf.stalk x)))
  have closure_subset_of_component {C : Set X} (hC : C ∈ irreducibleComponents X)
      (hx : x ∈ C) : C ⊆ closure ({z} : Set X) := by
    let η := hC.1.genericPoint
    have hη := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    have hηr : η ∈ Set.range f := by
      dsimp [f]
      rw [Scheme.range_fromSpecStalk]
      exact hη.specializes hx
    obtain ⟨y, hy⟩ := hηr
    have hzη : z ⤳ η := by
      rw [← hy]
      exact (genericPoint_specializes y).map f.continuous
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hzη))
      isClosed_closure
  have hZ : IsIrreducible (closure ({z} : Set X)) := isIrreducible_singleton.closure
  have hc : c.1 = closure ({z} : Set X) :=
    (closure_subset_of_component c.2 hxc).antisymm (c.2.2 hZ (closure_subset_of_component c.2 hxc))
  have hd : d.1 = closure ({z} : Set X) :=
    (closure_subset_of_component d.2 hxd).antisymm (d.2.2 hZ (closure_subset_of_component d.2 hxd))
  exact hc.trans hd.symm

theorem smoothProjectiveComponents_conditional : smoothProjectiveComponentsType.{u} := by
  classical
  intro k _ _ X p _ hp
  letI := projective_proper p hp
  letI := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  haveI (x : X) : IsDomain (X.presheaf.stalk x) := by
    haveI := SchemeFoundations.ProperIntersectionTorCycle.smoothStalks p x
    exact P103.RegularDomain.domain _ ((IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance)
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  let I := irreducibleComponents X
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have hdis := disjoint_irreducible_components_of_domains (X := X)
  have hc (c : I) : c.1 = (⋃₀ (irreducibleComponents X \ {c.1}))ᶜ := by
    ext x
    constructor
    · intro hx h
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp h
      exact (Set.disjoint_left.mp (hdis (i := c) (j := ⟨V, hV.1⟩)
        (fun e => hV.2 ((congrArg Subtype.val e).symm ▸ Set.mem_singleton _)))) hx hxV
    · intro hx
      have hxU : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hxU
      by_cases h : V = c.1
      · exact h ▸ hxV
      · exact False.elim (hx (Set.mem_sUnion_of_mem hxV ⟨hV, h⟩))
  let U (c : I) : X.Opens := ⟨c.1, by
    rw [hc c, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact hfin.sdiff.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents _ hW.1⟩
  haveI closed (c : I) : IsClosedImmersion (U c).ι := by
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact isClosed_of_mem_irreducibleComponents _ c.2
  haveI intg (c : I) : IsIntegral (U c).toScheme := by
    haveI : IrreducibleSpace (U c) := isIrreducible_iff_irreducibleSpace.mp c.2.1
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have dims (c : I) : ∃ n : ℕ, topologicalKrullDim (U c).toScheme = (n : WithBot ℕ∞) := by
    obtain ⟨n, hn, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k
      (U c).toScheme ((U c).ι ≫ p)
    exact ⟨n, hn⟩
  have componentProjective (c : I) : ClassicallyProjective ((U c).ι ≫ p) := by
    obtain ⟨m, i, hi, he⟩ := hp
    letI := hi
    exact ⟨m, (U c).ι ≫ i, inferInstance, by rw [Category.assoc, he]⟩
  refine ⟨I, hfin, ⟨{
    scheme := fun c => (U c).toScheme
    inclusion := fun c => (U c).ι
    isOpen := fun c => inferInstance
    isClosed := closed
    integral := intg
    noetherian := fun c => SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType ((U c).ι ≫ p)
    smooth := fun c => inferInstance
    projective := componentProjective
    dim := fun c => (dims c).choose
    dimension := fun c => (dims c).choose_spec
    disjoint := ?_
    cover := ?_ }⟩⟩
  · intro c d h
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hdis h
  · ext x
    simp only [Set.mem_iUnion, Scheme.Opens.range_ι, Set.mem_univ, iff_true]
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩

open P103.Specs.Ch12.TorBaseChange (commutativeTor coefficientComplex)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (Tor torLeftEquiv)
open private leftResolutionOfEquiv homology_subsingleton_of_term
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.Intersection.IsolatedIntersectionEuler

private theorem tor_projective_left {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    [Projective M] (q : ℕ) (hq : 0 < q) : Subsingleton (Tor M N q) := by
  let P := ProjectiveResolution.self M
  let Q := leftResolutionOfEquiv M M P (LinearEquiv.refl R M)
  have hQ : Q.IsProjective := by
    intro j
    change Module.Projective R (P.complex.X j)
    infer_instance
  have hP : IsZero (P.complex.X q) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 M q (Nat.ne_of_gt hq)
  haveI : Subsingleton (Q.complex.X q) := ModuleCat.isZero_iff_subsingleton.mp hP
  haveI : Subsingleton ((coefficientComplex (S := R) Q.complex N).X q) :=
    inferInstanceAs (Subsingleton (N ⊗[R] Q.complex.X q))
  haveI : Subsingleton (commutativeTor Q N q) := homology_subsingleton_of_term _ q
  exact (torLeftEquiv M N Q hQ q).injective.subsingleton

open Specs.SchemeFoundations.ProperIntersectionTorCycle
  (intersectionCycle IntersectionSupport stalkModule torCoefficient) in
open SchemeFoundations.ProperIntersectionTorCycle
  (torCoefficient_eq_tensor_length closedModuleStalkEquiv) in
private theorem intersection_with_iso [IsNoetherian X] {U V : Scheme.{u}}
    (i : U ⟶ X) (j : V ⟶ X) [IsIso i] [IsClosedImmersion j] (d : ℤ) :
    intersectionCycle d i j = closedCycle d j := by
  classical
  have hr : Set.range i = Set.univ := Set.range_eq_univ.mpr i.surjective
  have hSupp := SchemeFoundations.ChowCycleGroups.closedModuleSupport j
  have hc : IsClosed (Set.range j) := j.isClosedEmbedding.isClosed_range
  ext x
  change (if x.1 ∈ genericPointsIn (IntersectionSupport i j) then _ else 0) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule j))) then _ else 0)
  unfold IntersectionSupport
  rw [hr, Set.univ_inter, hSupp, hc.closure_eq]
  split
  · let R := X.presheaf.stalk x.1
    let F := stalkModule (closedModule i) x.1
    let G := stalkModule (closedModule j) x.1
    have hfree : Nonempty (F ≃ₗ[R] R) := by
      obtain ⟨v, hv⟩ := i.surjective x.1
      revert F R
      generalize x.1 = w at hv ⊢
      subst w
      letI : Algebra (X.presheaf.stalk (i v)) (U.presheaf.stalk v) :=
        (i.stalkMap v).hom.toAlgebra
      obtain ⟨e⟩ := closedModuleStalkEquiv i v
      let f := Algebra.linearMap (X.presheaf.stalk (i v)) (U.presheaf.stalk v)
      let e' := LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (i.stalkMap v))
      exact ⟨e.trans e'.symm⟩
    obtain ⟨e⟩ := hfree
    letI : Module.Free R F := Module.Free.of_equiv e.symm
    letI : Projective F := inferInstance
    rw [torCoefficient_eq_tensor_length _ _ _ (tor_projective_left F G)]
    change ((Module.length R (F ⊗[R] G)).toNat : ℤ) = ((Module.length R G).toNat : ℤ)
    rw [((TensorProduct.congr e (LinearEquiv.refl R G)).trans (TensorProduct.lid R G)).length_eq]
  · rfl

private theorem fundamental_meets [IsIntegral X]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) {j : ℤ}
    (b : Cycles X ((n : ℤ) - j)) : CyclesMeetProperly n (fundamentalCycle n hn) b := by
  classical
  intro x hx y hy
  apply (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mpr
  intro z hz
  have he : (n : ℤ) - 0 + ((n : ℤ) - j) - n = (n : ℤ) - j := by omega
  rw [he]
  exact (pointDim_le_of_mem_closure hz.2).trans (by
    rw [dimBound, ite_eq_left y.2.1, y.2.2])

private theorem regrade_zero {d e : ℤ} (h : d = e) :
    cast (congrArg (Cycles X) h) 0 = 0 := by
  subst e
  rfl

private theorem fundamental_product [IsIntegral X] [IsNoetherian X]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) {j : ℤ}
    (b : Cycles X ((n : ℤ) - j)) :
    cast (congrArg (fun t : ℤ => Cycles X ((n : ℤ) - t)) (zero_add j))
      (gradedCycleProduct n (fundamentalCycle n hn) b) = b := by
  classical
  let i := reducedClosureι (genericPoint X)
  haveI : Surjective i := ⟨Set.range_eq_univ.mp (by
    dsimp [i]
    rw [range_reducedClosureι, genericPoint_closure])⟩
  haveI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  have h (a : Cycles X ((n : ℤ) - j)) :
      toCycle (cycleProduct n (fundamentalCycle n hn) a) = toCycle a := by
    generalize hgrade : (n : ℤ) - j = d at a ⊢
    have he' : (n : ℤ) - 0 + d - n = d := by omega
    suffices hcast : cast (congrArg (Cycles X) he') (cycleProduct n (fundamentalCycle n hn) a) = a by
      rw [← regrade_toCycle he', hcast]
    let a₀ := fundamentalCycle n hn
    have hc (x : CyclePoint X d) :
        cast (congrArg (Cycles X) he') (cycleProduct n a₀ (Finsupp.single x 1)) =
          Finsupp.single x 1 := by
      simp only [a₀, fundamentalCycle, cycleProduct, Finsupp.sum_single_index, zero_mul, zero_smul,
        one_mul, one_smul]
      change cast (congrArg (Cycles X) he')
        (Specs.SchemeFoundations.ProperIntersectionTorCycle.intersectionCycle _
          i (reducedClosureι x.1)) = _
      rw [intersection_with_iso]
      have hreg (D E : ℤ) (hDE : D = E) :
          cast (congrArg (Cycles X) hDE) (closedCycle D (reducedClosureι x.1)) =
            closedCycle E (reducedClosureι x.1) := by subst E; rfl
      rw [hreg _ _ he']
      exact SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_reducedClosure x
    let p : Cycles X d →+ Cycles X ((n : ℤ) - 0 + d - n) :=
      { toFun := cycleProduct n a₀
        map_add' := cycleProductAddRight n a₀
        map_zero' := by
          have e := cycleProductAddRight n a₀ (0 : Cycles X d) 0
          rw [zero_add] at e
          exact add_left_cancel (e.symm.trans (add_zero _).symm) }
    let q : Cycles X ((n : ℤ) - 0 + d - n) →+ Cycles X d :=
      { toFun := cast (congrArg (Cycles X) he')
        map_zero' := regrade_zero he'
        map_add' := cast_add_cycles he' }
    have hq : q.comp p = AddMonoidHom.id _ := by
      apply Finsupp.addHom_ext
      intro x m
      have e := hc x
      change (q.comp p) (Finsupp.single x 1) = Finsupp.single x 1 at e
      rw [← show m • Finsupp.single x (1 : ℤ) = Finsupp.single x m by simp, map_zsmul, e]
      rfl
    exact DFunLike.congr_fun hq a
  apply toCycle_injective
  unfold gradedCycleProduct
  rw [regrade_toCycle, regrade_toCycle] <;> try omega
  exact h b

theorem intersectionRing_conditional (moving : movingLemmaType.{u})
    (invariance : rationalInvarianceType.{u}) : intersectionRingType.{u} := by
  classical
  intro k _ _ X _ p _ hp n hn
  obtain ⟨hX, hex⟩ := productExists_conditional moving invariance p hp n hn
  letI := hX
  letI := projective_proper p hp
  let m {i j : ℤ} := (hex i j).exists.choose
  have hm {i j : ℤ} : IsChowProduct n (m (i := i) (j := j)) := (hex i j).exists.choose_spec
  have hadd {i j : ℤ} (A A' : GradedChow X n i) (B : GradedChow X n j) :
      m (A + A') B = m A B + m A' B := by
    obtain ⟨a, rfl⟩ := class_surj _ A
    obtain ⟨a', rfl⟩ := class_surj _ A'
    obtain ⟨b₀, hb₀⟩ := class_surj _ B
    obtain ⟨b, hba, hba', hb⟩ := moveAgainstTwo moving p hp hn b₀ a a'
    have hab := meets_symm hba
    have ha'b := meets_symm hba'
    rw [← hb₀, ← hb, ← map_add, hm _ _ (add_meets_left hab ha'b), hm _ _ hab, hm _ _ ha'b,
      graded_add_left, map_add]
  have hmadd {i j : ℤ} (A : GradedChow X n i) (B B' : GradedChow X n j) :
      m A (B + B') = m A B + m A B' := by
    obtain ⟨a₀, ha₀⟩ := class_surj _ A
    obtain ⟨b, rfl⟩ := class_surj _ B
    obtain ⟨b', rfl⟩ := class_surj _ B'
    obtain ⟨a, hab, hab', ha⟩ := moveAgainstTwo moving p hp hn a₀ b b'
    have hadd' := meets_symm (add_meets_left (meets_symm hab) (meets_symm hab'))
    rw [← ha₀, ← ha, ← map_add, hm _ _ hadd', hm _ _ hab, hm _ _ hab',
      graded_add_right, map_add]
  have hcomm {i j : ℤ} (A : GradedChow X n i) (B : GradedChow X n j) :
      GradedMonoid.mk (i + j) (m A B) = GradedMonoid.mk (j + i) (m B A) := by
    obtain ⟨a₀, ha₀⟩ := class_surj _ A
    obtain ⟨b, rfl⟩ := class_surj _ B
    obtain ⟨a, hab, _, ha⟩ := moveAgainstTwo moving p hp hn a₀ b b
    rw [← ha₀, ← ha, hm _ _ hab, hm _ _ (meets_symm hab), graded_comm a b, cast_cycleClass] <;> try omega
    exact (graded_mk_cast (add_comm j i) _).symm
  have hassoc {i j l : ℤ} (A : GradedChow X n i) (B : GradedChow X n j)
      (C : GradedChow X n l) :
      GradedMonoid.mk ((i + j) + l) (m (m A B) C) =
        GradedMonoid.mk (i + (j + l)) (m A (m B C)) := by
    obtain ⟨a, rfl⟩ := class_surj _ A
    obtain ⟨b₀, hb₀⟩ := class_surj _ B
    obtain ⟨c₀, hc₀⟩ := class_surj _ C
    obtain ⟨b, hba, _, hb⟩ := moveAgainstTwo moving p hp hn b₀ a a
    have hab := meets_symm hba
    obtain ⟨c, hac, hbc, habc, hc⟩ := moveAgainstIntersection moving p hp hn a b c₀ hab
    obtain ⟨hl, hr, hAssoc, _⟩ := SchemeFoundations.AssociativityOfProperIntersections.associativity
      p n hn a b c hab hac hbc habc
    have hl' : CyclesMeetProperly n (gradedCycleProduct n a b) c := by
      unfold gradedCycleProduct
      exact (regrade_meets_left (by omega) (cycleProduct n a b) c).mpr hl
    have hr' : CyclesMeetProperly n a (gradedCycleProduct n b c) := by
      unfold gradedCycleProduct
      exact (regrade_meets_right (by omega) a (cycleProduct n b c)).mpr hr
    rw [← hb₀, ← hb, ← hc₀, ← hc, hm _ _ hab, hm _ _ hbc, hm _ _ hl', hm _ _ hr']
    rw [graded_mk_cast (add_assoc i j l), ← cast_cycleClass, graded_associative a b c hAssoc]
    omega
  have hOne {i : ℤ} (A : GradedChow X n i) :
      GradedMonoid.mk (0 + i) (m (fundamentalClass n hn) A) = GradedMonoid.mk i A := by
    obtain ⟨a, rfl⟩ := class_surj _ A
    unfold fundamentalClass
    rw [hm _ _ (fundamental_meets hn a), graded_mk_cast (zero_add i), ← cast_cycleClass,
      fundamental_product hn a]
    omega
  exact ⟨hX, makeGradedRing (fundamentalClass n hn) m hadd hmadd hcomm hassoc hOne,
    fun _ _ => hm, rfl⟩

open Specs.SchemeFoundations.ChowFirstChernAction
  (IsChernAction chernActionExistsType tensorAdditivityType)
open LineBundleSpecs (LineBundle tensor)

private def ChernAgreesWithProduct [IsIntegral X] [IsNoetherian X]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (R : DirectSum.GCommRing (GradedChow X n)) (L : LineBundle X) : Prop :=
  ∀ (j : ℤ) (D : Chow X (n : ℤ) →+ Chow X ((n : ℤ) - 1))
    (C : GradedChow X n j →+ Chow X ((n : ℤ) - j - 1)),
    IsChernAction L (n : ℤ) D → IsChernAction L ((n : ℤ) - j) C →
    ∀ a : GradedChow X n j,
      C a = cast (congrArg (Chow X) (by omega))
        (R.mul (i := 1) (j := j)
          (D (cast (congrArg (Chow X) (by omega)) (fundamentalClass n hn))) a)

private theorem cast_add_chow [IsNoetherian X] {d e : ℤ} (h : d = e) (a b : Chow X d) :
    cast (congrArg (Chow X) h) (a + b) =
      cast (congrArg (Chow X) h) a + cast (congrArg (Chow X) h) b := by
  subst e
  rfl

/-- The equality for a twist and the twisting line implies it for the original
line bundle, using additivity of the Chern action in both grades. -/
private theorem chern_agrees_of_tensor (existsAction : chernActionExistsType.{u})
    (addAction : tensorAdditivityType.{u})
    {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (R : DirectSum.GCommRing (GradedChow X n)) (L M N : LineBundle X)
    (hIso : Nonempty (N.val ≅ tensor L.val M.val))
    (hM : ChernAgreesWithProduct hn R M) (hN : ChernAgreesWithProduct hn R N) :
    ChernAgreesWithProduct hn R L := by
  intro j D C hD hC a
  let d : ℤ := (n : ℤ) - j
  let u : Chow X (n : ℤ) :=
    cast (congrArg (Chow X) (by omega)) (fundamentalClass n hn)
  let h : (n : ℤ) - (1 + j) = d - 1 := by dsimp [d]; omega
  obtain ⟨Dₘ, hDₘ, _⟩ := existsAction p M (n : ℤ)
  obtain ⟨Dₙ, hDₙ, _⟩ := existsAction p N (n : ℤ)
  obtain ⟨Cₘ, hCₘ, _⟩ := existsAction p M d
  obtain ⟨Cₙ, hCₙ, _⟩ := existsAction p N d
  have h1 := addAction p L M N hIso (n : ℤ) D Dₘ Dₙ hD hDₘ hDₙ
  have h2 := addAction p L M N hIso d C Cₘ Cₙ hC hCₘ hCₙ
  have hM' : Cₘ a = cast (congrArg (Chow X) h) (R.mul (Dₘ u) a) :=
    hM j Dₘ Cₘ hDₘ hCₘ a
  have hN' : Cₙ a = cast (congrArg (Chow X) h) (R.mul (Dₙ u) a) :=
    hN j Dₙ Cₙ hDₙ hCₙ a
  change C a = cast (congrArg (Chow X) h) (R.mul (D u) a)
  rw [h2, AddMonoidHom.add_apply, h1, AddMonoidHom.add_apply, R.add_mul, cast_add_chow h, ← hM'] at hN'
  exact add_right_cancel hN'

/-- One Cartier equation acts injectively on the second module, so its
principal quotient has no positive Tor with that module. -/
private theorem tor_principal_left {R : Type u} [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (hR : IsSMulRegular R t) (hM : IsSMulRegular M t) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Tor (ModuleCat.of R (R ⧸ Ideal.span {t})) M q) := by
  have hreg : RingTheory.Sequence.IsRegular R [t] := by
    apply (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (M := R) (show ∀ x ∈ [t], x ∈ IsLocalRing.maximalIdeal R by simpa using ht)).mpr
    exact (RingTheory.Sequence.isWeaklyRegular_singleton_iff R t).mpr hR
  have H := AdvCommAlg.Koszul.weaklyRegular_acyclic M [t]
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff M t).mpr hM) q hq
  let E := CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.koszulHomologyTorEquiv M [t] hreg q
  have hspan : AdvCommAlg.Koszul.listIdeal [t] = Ideal.span {t} := by simp [AdvCommAlg.Koszul.listIdeal]
  rw [← hspan]
  exact E.symm.injective.subsingleton

open Specs.SchemeFoundations.ProperIntersectionTorCycle (stalkModule stalkTor)

private theorem moduleCycle_congr_stalks [IsNoetherian X] (d : ℤ) {F H : X.Modules}
    (h : ∀ x, Nonempty (ModuleStalk F x ≃ₗ[X.presheaf.stalk x] ModuleStalk H x)) :
    moduleCycle d F = moduleCycle d H := by
  classical
  have hs : moduleSupport F = moduleSupport H := by
    ext x
    obtain ⟨e⟩ := h x
    constructor
    · intro hx
      letI : Nontrivial (ModuleStalk F x) := hx
      exact e.injective.nontrivial
    · intro hx
      letI : Nontrivial (ModuleStalk H x) := hx
      exact e.symm.injective.nontrivial
  ext x
  have he := (h x.1).some.length_eq
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then
    ((Module.length (X.presheaf.stalk x.1) (ModuleStalk F x.1)).toNat : ℤ) else 0) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport H)) then
    ((Module.length (X.presheaf.stalk x.1) (ModuleStalk H x.1)).toNat : ℤ) else 0)
  rw [hs, he]

open Specs.SchemeFoundations.ProperIntersectionTorCycle (IsTorSheaf) in
private theorem moduleProduct_of_stalkTor_zero
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (F G H : X.Modules) (hF : IsCoherent F) (hG : IsCoherent G)
    (hdF : topologicalKrullDim (moduleSupport F) ≤ dimBound r)
    (hdG : topologicalKrullDim (moduleSupport G) ≤ dimBound s)
    (hdFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤ dimBound (r + s - n))
    (hzero : ∀ x, Nonempty (ModuleStalk H x ≃ₗ[X.presheaf.stalk x] stalkTor F G x 0))
    (hpos : ∀ x q, 0 < q → Subsingleton (stalkTor F G x q)) :
    CyclesMeetProperly n (moduleCycle r F) (moduleCycle s G) ∧
      cycleProduct n (moduleCycle r F) (moduleCycle s G) = moduleCycle (r + s - n) H := by
  classical
  have ex (q : ℕ) : ∃ T : X.Modules, IsTorSheaf F G T q := by
    obtain ⟨T, hT, _⟩ := SchemeFoundations.ProperIntersectionTorCycle.coherentTor F G q hF hG
    exact ⟨T, hT⟩
  let T (q : ℕ) := (ex q).choose
  have hT (q : ℕ) : IsTorSheaf F G (T q) q := (ex q).choose_spec
  have hp := SchemeFoundations.ProperIntersectionTorCycle.coherentProduct p n hn
    F G r s hF hG hdF hdG hdFG T hT
  refine ⟨hp.1, ?_⟩
  rw [hp.2]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_smul]
    apply moduleCycle_congr_stalks
    intro x
    exact ⟨((hT 0).2.2 x).some.trans (hzero x).some.symm⟩
  · intro q _ hq
    have hSupp : moduleSupport (T q) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have he := ((hT q).2.2 x).some
      have := hpos x q (Nat.pos_of_ne_zero hq)
      exact not_nontrivial_iff_subsingleton.mpr he.injective.subsingleton hx
    rw [SchemeFoundations.ChowCycleGroups.moduleCycleZero _ _ (hT q).1
      (fun x hx => by
        have hm := genericPointsIn_subset _ hx
        rw [hSupp] at hm
        exact hm)]
    exact smul_zero _
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

open Specs.SchemeFoundations.ChowFirstChernAction
  (RationalSection IsSectionDivisor IsDivisorCycle sectionDivisorExistsType divisorCycleExistsType)
open DivisorSpecs (CartierDiv WeilDiv)

open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport) in
private theorem moveAgainstClosed (moving : movingLemmaType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (a : Cycles X r) {S : Set X} (hS : IsClosed S)
    (hdS : topologicalKrullDim S ≤ dimBound s) :
    ∃ b, cycleClass _ b = cycleClass _ a ∧ ProperIn (S ∩ cycleSupport b) (s + r - n) := by
  classical
  letI := projective_proper p hp
  let I := ↥(genericPointsIn S)
  letI : Fintype I := (finite_genericPointsIn S).fintype
  have hex (x : I) : ∃ m : ℕ, HasDimension (pointDim x.1) (m : ℤ) := by
    let e := reducedClosureι x.1
    letI : IsIntegral (reducedClosure x.1) := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x.1
    obtain ⟨m, hm, _⟩ := SchemeFoundations.IntegralSchemeDimension.dimension k
      (reducedClosure x.1) (e ≫ p)
    rw [SchemeFoundations.ChowCycleGroups.reducedClosureDimension] at hm
    exact ⟨m, Int.natCast_nonneg _, by simpa using hm⟩
  let q (x : I) : CyclePoint X ((hex x).choose : ℤ) := ⟨x.1, (hex x).choose_spec⟩
  obtain ⟨b, hb, hcl⟩ := moveAgainstTests moving p hp hn (fun x : I => pointTest (q x)) a
  refine ⟨b, hcl, ?_⟩
  intro z hz
  obtain ⟨hzS, hzb⟩ := genericPointsIn_subset _ hz
  obtain ⟨η, hη, hzη⟩ := exists_generic_specializing hS hzS
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hzb
  obtain ⟨hy, hzy⟩ := Set.mem_iUnion.mp hy
  let η' : I := ⟨η, hη⟩
  have hProper := meetsPointTest (n := n) (x := q η') (fun w hw => hb w hw η') y hy
  have hzBound := (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp
    hProper z ⟨hzy, hzη⟩
  have hηdim := (properIn_iff_pointwise hS).mp ((properIn_iff_dim hS).mpr hdS)
    η (genericPointsIn_subset _ hη)
  rw [show pointDim η = ((hex η').choose : WithBot ℕ∞) by
    simpa using (hex η').choose_spec.2] at hηdim
  have hle := nat_le_of_le_dimBound hηdim
  exact hzBound.trans (dimBound_mono (by omega))

open LineBundleSpecs (Section GloballyGenerated nonvanishing germ germInFiber) in
private theorem generated_has_section [IsIntegral X] (L : LineBundle X)
    (h : GloballyGenerated L.val) :
    ∃ s : Section L.val ⊤, germ (U := ⊤) (genericPoint X) trivial s ≠ 0 := by
  have hc := (SchemeFoundations.LineBundles.generationCover X L _
    (fun s : Section L.val ⊤ => s)).mp h
  have hmem : genericPoint X ∈ (⨆ s : Section L.val ⊤, nonvanishing s) := by
    rw [hc]
    trivial
  obtain ⟨s, hs⟩ := Opens.mem_iSup.mp hmem
  refine ⟨s, fun hzero => ?_⟩
  apply ((SchemeFoundations.LineBundles.nonvanishingFiber X L.val L.property ⊤ s
    (genericPoint X) trivial).mp hs)
  unfold germInFiber
  rw [hzero]
  rfl

open private pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

attribute [local instance] specializationOrder in
private theorem divisor_point_coheight {k : Type u} [Field k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : CyclePoint X ((n : ℤ) - 1)) : Order.coheight x.1 = 1 := by
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k X p x.1
  obtain ⟨d, hd, hd'⟩ := pointDim_residue_trdeg p x.1
  have hane : a = n := by exact_mod_cast ha.symm.trans hn
  have hcd : c = d := by exact_mod_cast hc.symm.trans hd'
  have hdim : d = ((n : ℤ) - 1).toNat := by exact_mod_cast hd.symm.trans x.2.2
  have hn' := x.2.1
  have hb' : b = 1 := by omega
  have hh := (ringKrullDim_stalk_eq_coheight x.1).symm.trans hb
  rw [hb'] at hh
  exact WithBot.coe_injective hh

attribute [local instance] specializationOrder in
private theorem section_order_eq_principal_length [IsIntegral X] [IsLocallyNoetherian X]
    {U : X.Opens} (x : U) (h : Order.coheight x.1 = 1) (a : Γ(X, U)) (ha : a ≠ 0) :
    Scheme.ord (DivisorSpecs.sectionInField x a) x.1 =
      ((Module.length (X.presheaf.stalk x.1)
        ((X.presheaf.stalk x.1) ⧸ Ideal.span {X.presheaf.germ U x.1 x.2 a})).toNat : ℤ) := by
  let b : nonZeroDivisors (X.presheaf.stalk x.1) := ⟨X.presheaf.germ U x.1 x.2 a,
    mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral X x.1 x.2)).mpr ha)⟩
  have hlen := SchemeFoundations.ChowCycleGroups.principalOrderLength x.1 h b 1
  rw [IsLocalization.mk'_one] at hlen
  change Scheme.ord (DivisorSpecs.sectionInField x a) x.1 = _ at hlen
  simpa [b] using hlen

open DivisorSpecs (HasEquation sectionInField) in
/-- Compare a top-dimensional sheaf cycle with the Weil cycle by their
lengths in the actual codimension-one local rings. -/
private theorem moduleCycle_eq_divisor [IsIntegral X] [IsNoetherian X]
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (D : CartierDiv X) (W : WeilDiv X) (hW : IsDivisorCycle D W)
    (F : X.Modules) (hF : IsCoherent F)
    (hdF : topologicalKrullDim (moduleSupport F) ≤ dimBound ((n : ℤ) - 1))
    (hloc : ∀ x : CyclePoint X ((n : ℤ) - 1),
      ∃ (U : X.Opens) (hx : x.1 ∈ U) (a : Γ(X, U)) (_ : a ≠ 0) (g : X.functionFieldˣ),
        HasEquation D U g ∧ g.val = sectionInField ⟨x.1, hx⟩ a ∧
        Nonempty (ModuleStalk F x.1 ≃ₗ[X.presheaf.stalk x.1]
          ((X.presheaf.stalk x.1) ⧸ Ideal.span {X.presheaf.germ U x.1 hx a}))) :
    moduleCycle ((n : ℤ) - 1) F = cutCycle ((n : ℤ) - 1) W.val := by
  ext x
  obtain ⟨U, hx, a, ha, g, hg, hga, ⟨E⟩⟩ := hloc x
  rw [(SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_at_top F hF hdF x).2,
    cutCycle_apply, hW x.1 U hx g hg, hga,
    section_order_eq_principal_length ⟨x.1, hx⟩ (divisor_point_coheight p hn x) a ha,
    E.length_eq]

open LineBundleSpecs (Section germ sectionMap restrictSection)
open DivisorSpecs (HasEquation sectionInField)
open private isIso_sectionMap_iff frameStalkEquiv germ_restrict germ_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- The local Cartier equation of a generically nonzero global section is
the regular coefficient of that section in the frame. -/
private theorem globalSection_localEquation [IsIntegral X] {M : X.Modules}
    (s : Section M ⊤) (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D)
    (x : X) :
    ∃ (U : X.Opens) (hx : x ∈ U) (t : Section M U) (_ : IsIso (sectionMap t))
      (a : Γ(X, U)) (_ : a ≠ 0) (g : X.functionFieldˣ),
      restrictSection (homOfLE le_top) s = a • t ∧
        HasEquation D U g ∧ g.val = sectionInField ⟨x, hx⟩ a := by
  obtain ⟨U, hx, hη, t, ht, g, hvalue, heq⟩ := hD x
  obtain ⟨a, ha⟩ := ((isIso_sectionMap_iff t).mp ht U le_rfl).2
    (restrictSection (homOfLE le_top) s)
  have hA : restrictSection (homOfLE le_top) s = a • t := by
    simpa only [SchemeFoundations.LineBundles.restrictSection_self] using ha.symm
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  have hGerm : germ (U := ⊤) (genericPoint X) trivial s = X.germToFunctionField U a •
      germ (genericPoint X) hη t := by
    have h := germ_restrict s (homOfLE le_top : U ⟶ ⊤) (genericPoint X) hη
    change germ (genericPoint X) hη (restrictSection (homOfLE le_top) s) =
      germ (U := ⊤) (genericPoint X) trivial s at h
    rw [hA, germ_smul] at h
    exact h.symm
  have hGerm' : germ (U := ⊤) (genericPoint X) trivial s = g.val • germ (genericPoint X) hη t := hvalue
  let E := frameStalkEquiv t ht (genericPoint X) hη
  have ha' : g.val = X.germToFunctionField U a := E.injective (hGerm'.symm.trans hGerm)
  have hne : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha'
    exact g.ne_zero ha'
  exact ⟨U, hx, t, ht, a, hne, g, hA, heq, ha'.trans
    (X.algebraMap_germ_eq_germToFunctionField hx a).symm⟩

open Specs.SchemeFoundations.ProjectiveTwistSheaves (twist model_eq)
open LineBundleSpecs (unit IsLineBundle GloballyGenerated)
open private modelTwist_isLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private globallyGenerated_of_epi from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

private theorem twist_isLineBundle (A : CommRingCat.{u}) [IsNoetherianRing A]
    (N : ℕ) (d : ℤ) : IsLineBundle (twist A N d) := by
  obtain ⟨M⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveComparison A N
  rw [M.actual_twist]
  have h {T V : Over (Spec A)} (e : T = V) (F : T.left.Modules) :
      IsLineBundle F → IsLineBundle (cast (congrArg (fun Z : Over (Spec A) => Z.left.Modules) e) F) := by
    subst V
    exact id
  exact h (model_eq A N M.p).symm _ (modelTwist_isLineBundle M d)

private theorem tensor_twist_generated {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) (hp : ClassicallyProjective p) (L : LineBundle X) :
    ∃ M N : LineBundle X, GloballyGenerated M.val ∧ GloballyGenerated N.val ∧
      Nonempty (N.val ≅ tensor L.val M.val) := by
  letI := projective_proper p hp
  letI := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  obtain ⟨m, i, hi, _⟩ := hp
  letI := hi
  have hU := SchemeFoundations.LineBundles.unitIsLineBundle X
  have hLc := SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _ L.property
  have hUc := SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _ hU
  obtain ⟨a, ha⟩ := SchemeFoundations.SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic
    (.of k) m i L.val hLc
  obtain ⟨b, hb⟩ := SchemeFoundations.SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic
    (.of k) m i (unit X) hUc
  let d := max a b
  let M : LineBundle X := ⟨(Scheme.Modules.pullback i).obj (twist (.of k) m d),
    SchemeFoundations.LineBundles.pullbackIsLineBundle i _ (twist_isLineBundle (.of k) m d)⟩
  let N := SchemeFoundations.LineBundles.tensorLineBundle L M
  refine ⟨M, N, ?_, (ha d (le_max_left _ _)).1, ⟨Iso.refl _⟩⟩
  exact globallyGenerated_of_epi (SchemeFoundations.LineBundles.tensorUnitLeft M.val).hom
    (hb d (le_max_right _ _)).1

/-- Serre generation reduces the comparison to globally generated lines. -/
private theorem chern_agrees_of_generated (existsAction : chernActionExistsType.{u})
    (addAction : tensorAdditivityType.{u})
    {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (R : DirectSum.GCommRing (GradedChow X n))
    (h : ∀ M : LineBundle X, GloballyGenerated M.val → ChernAgreesWithProduct hn R M) :
    ∀ L : LineBundle X, ChernAgreesWithProduct hn R L := by
  intro L
  letI := projective_proper p hp
  obtain ⟨M, N, hM, hN, hIso⟩ := tensor_twist_generated p hp L
  exact chern_agrees_of_tensor existsAction addAction p hn R L M N hIso (h M hM) (h N hN)

open Specs.SchemeFoundations.AffineModuleOperations (chart sectionsOn)
open private chartSectionsIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open private unitSectionMap unitSectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- On an affine open, the sections of a cokernel of quasi-coherent sheaves
are the cokernel of the map on modules of sections. -/
private def affineCokernelSections {A B : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent]
    (f : A ⟶ B) {U : X.Opens} (hU : IsAffineOpen U) :
    (sectionsOn X U).obj (cokernel f) ≅ cokernel ((sectionsOn X U).map f) := by
  let R := Γ(X, U)
  let C := chart hU
  let G := moduleSpecΓFunctor (R := R)
  let T := tilde.functor R
  let g := G.map (C.map f)
  let eA := asIso (C.obj A).fromTildeΓ
  let eB := asIso (C.obj B).fromTildeΓ
  have h : T.map g ≫ eB.hom = eA.hom ≫ C.map f :=
    (tilde.adjunction (R := R)).counit.naturality (C.map f)
  let eC : tilde (cokernel g) ≅ C.obj (cokernel f) :=
    PreservesCokernel.iso T g ≪≫ cokernel.mapIso (T.map g) (C.map f) eA eB h ≪≫
      (PreservesCokernel.iso C f).symm
  let e := chartSectionsIso hU
  let eD : cokernel g ≅ (sectionsOn X U).obj (cokernel f) :=
    tilde.isoTop (cokernel g) ≪≫ G.mapIso eC ≪≫ e.app _
  exact eD.symm ≪≫ cokernel.mapIso g ((sectionsOn X U).map f) (e.app A) (e.app B)
    (e.hom.naturality f)

private def sectionCokernel {M : X.Modules} (s : Section M ⊤) : X.Modules :=
  cokernel (unitSectionMap M s)

private theorem sectionCokernel_coherent [IsLocallyNoetherian X] (L : LineBundle X)
    (s : Section L.val ⊤) : IsCoherent (sectionCokernel s) :=
  (SchemeFoundations.CoherentModules.coherent_kernel_cokernel (unitSectionMap L.val s)
    (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _
      (SchemeFoundations.LineBundles.unitIsLineBundle X))
    (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _ L.property)).2

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

set_option backward.isDefEq.respectTransparency false in
private theorem sectionCokernel_sections [IsLocallyNoetherian X] {M : X.Modules} [M.IsQuasicoherent]
    (s : Section M ⊤) (U : X.affineOpens) (t : Section M U.1) (ht : IsIso (sectionMap t))
    (a : Γ(X, U.1)) (h : restrictSection (homOfLE le_top) s = a • t) :
    Nonempty ((sectionsOn X U.1).obj (sectionCokernel s) ≃ₗ[Γ(X, U.1)]
      (Γ(X, U.1) ⧸ Ideal.span {a})) := by
  let R := Γ(X, U.1)
  let A := ModuleCat.of R R
  let B := (sectionsOn X U.1).obj M
  let f := unitSectionMap M s
  let g : A ⟶ A := ModuleCat.ofHom (LinearMap.lsmul R R a)
  let z : A →ₗ[R] B := LinearMap.smulRight LinearMap.id t
  have hz : Function.Bijective z := by
    change Function.Bijective (fun r : R => r • t)
    have h := (isIso_sectionMap_iff t).mp ht U.1 le_rfl
    simpa only [SchemeFoundations.LineBundles.restrictSection_self] using h
  let e := LinearEquiv.ofBijective z hz
  have HE : g ≫ e.toModuleIso.hom = (sectionsOn X U.1).map f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (a * r) • t = f.app U.1 r
    rw [unitSectionMap_app]
    change (a * r) • t = r • restrictSection (homOfLE le_top) s
    rw [h, smul_smul, mul_comm]
  let E : cokernel g ≅ cokernel ((sectionsOn X U.1).map f) :=
    cokernel.mapIso g ((sectionsOn X U.1).map f) (Iso.refl _) e.toModuleIso (HE.trans (Category.id_comp _).symm)
  have hG : g.hom.range = (Ideal.span {a} : Submodule R R) := by
    ext r
    change (∃ y : R, a * y = r) ↔ r ∈ Ideal.span {a}
    simp only [Ideal.mem_span_singleton', mul_comm a]
  haveI := coherent_isQuasicoherent (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _
    (SchemeFoundations.LineBundles.unitIsLineBundle X))
  exact ⟨((affineCokernelSections f U.2) ≪≫ E.symm ≪≫
      ModuleCat.cokernelIsoRangeQuotient g).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ hG)⟩

open private affineStalkBaseChange from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks

private theorem sectionCokernel_stalk [IsLocallyNoetherian X] (L : LineBundle X)
    (s : Section L.val ⊤) (U : X.affineOpens) (t : Section L.val U.1)
    (ht : IsIso (sectionMap t)) (a : Γ(X, U.1))
    (h : restrictSection (homOfLE le_top) s = a • t) (x : U.1) :
    Nonempty (ModuleStalk (sectionCokernel s) x.1 ≃ₗ[X.presheaf.stalk x.1]
      ((X.presheaf.stalk x.1) ⧸ Ideal.span {X.presheaf.germ U.1 x.1 x.2 a})) := by
  let R := Γ(X, U.1)
  let B := X.presheaf.stalk x.1
  letI := X.presheaf.algebra_section_stalk x
  letI := coherent_isQuasicoherent (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _
    L.property)
  letI := coherent_isQuasicoherent (sectionCokernel_coherent L s)
  obtain ⟨e⟩ := sectionCokernel_sections s U t ht a h
  let e₁ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) e
  let e₂ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (Ideal.span {a})).toLinearEquiv.symm
  have heq : (Ideal.span {a}).map (algebraMap R B) =
      Ideal.span {X.presheaf.germ U.1 x.1 x.2 a} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact ⟨(affineStalkBaseChange (sectionCokernel s) U x).symm ≪≫ₗ e₁ ≪≫ₗ e₂ ≪≫ₗ
    Submodule.quotEquivOfEq _ _ heq⟩

private theorem globalSection_affineEquation [IsIntegral X] {M : X.Modules}
    (s : Section M ⊤) (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D)
    (x : X) :
    ∃ (V : X.affineOpens) (hx : x ∈ V.1) (t : Section M V.1) (_ : IsIso (sectionMap t))
      (b : Γ(X, V.1)) (_ : b ≠ 0) (g : X.functionFieldˣ),
      restrictSection (homOfLE le_top) s = b • t ∧
        HasEquation D V.1 g ∧ g.val = sectionInField ⟨x, hx⟩ b := by
  obtain ⟨U, hxU, t, ht, a, _, g, hsEq, hg, hgEq⟩ :=
    globalSection_localEquation s hs D hD x
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
  let j : V ⟶ U := homOfLE hVU
  let t' := restrictSection j t
  let b := X.presheaf.map j.op a
  have ht' : IsIso (sectionMap t') := by
    apply (isIso_sectionMap_iff t').mpr
    intro W hWV
    have e : ∀ r : Γ(X, W), r • restrictSection (homOfLE hWV) t' =
        r • restrictSection (homOfLE (hWV.trans hVU)) t := by
      intro r
      rw [show restrictSection (homOfLE hWV) t' = restrictSection (homOfLE (hWV.trans hVU)) t
        from SchemeFoundations.LineBundles.restrictSection_comp _ _ _]
    simpa only [e] using (isIso_sectionMap_iff t).mp ht W (hWV.trans hVU)
  have hbEq : sectionInField ⟨x, hxU⟩ a = sectionInField ⟨x, hx⟩ b := by
    unfold sectionInField
    exact congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
      (X.presheaf.germ_res_apply j x hx a).symm
  have hb : b ≠ 0 := by
    intro hb
    have h := hgEq.trans hbEq
    rw [hb, map_zero] at h
    exact g.ne_zero h
  have hlocal : restrictSection (homOfLE le_top) s = b • t' := by
    have h := congrArg (restrictSection j) hsEq
    change restrictSection j (restrictSection (homOfLE le_top) s) =
      M.presheaf.map j.op (a • t) at h
    rw [M.map_smul] at h
    exact (SchemeFoundations.LineBundles.restrictSection_comp j (homOfLE le_top) s).symm.trans h
  exact ⟨⟨V, hV⟩, hx, t', ht', b, hb, g, hlocal, fun y => hg ⟨y, hVU y.2⟩, hgEq.trans hbEq⟩

private theorem sectionCokernel_generic_avoid [IsIntegral X] [IsNoetherian X]
    (L : LineBundle X) (s : Section L.val ⊤)
    (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D) :
    genericPoint X ∉ moduleSupport (sectionCokernel s) := by
  obtain ⟨U, hU, t, ht, a, ha, g, hEq, _, _⟩ :=
    globalSection_affineEquation s hs D hD (genericPoint X)
  obtain ⟨e⟩ := sectionCokernel_stalk L s U t ht a hEq ⟨_, hU⟩
  let R := X.presheaf.stalk (genericPoint X)
  letI : Nonempty U.1 := ⟨⟨genericPoint X, hU⟩⟩
  let u := X.presheaf.germ U.1 (genericPoint X) hU a
  have hu : u ≠ 0 :=
    fun h => ha ((germ_injective_of_isIntegral X _ hU) (h.trans (map_zero _).symm))
  have hunit : IsUnit u := by
    change IsUnit (X.germToFunctionField U.1 a)
    exact isUnit_iff_ne_zero.mpr hu
  have hIdeal : Ideal.span {u} = ⊤ := Ideal.span_singleton_eq_top.mpr hunit
  haveI : Subsingleton (R ⧸ Ideal.span {u}) := Ideal.Quotient.subsingleton_iff.mpr hIdeal
  exact not_nontrivial_iff_subsingleton.mpr e.injective.subsingleton

private theorem sectionCokernel_support [IsIntegral X] [IsNoetherian X]
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (L : LineBundle X)
    (s : Section L.val ⊤) (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D) :
    topologicalKrullDim (moduleSupport (sectionCokernel s)) ≤ dimBound ((n : ℤ) - 1) := by
  have hη := sectionCokernel_generic_avoid L s hs D hD
  have hgen : pointDim (genericPoint X) = (n : WithBot ℕ∞) := by
    rw [pointDim, genericPoint_closure]
    exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hn
  have hfin : pointDim (genericPoint X) < ⊤ := by
    rw [hgen]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  have hclosed := SchemeFoundations.ChowCycleGroups.moduleSupportClosed (sectionCokernel s)
    (sectionCokernel_coherent L s)
  apply (properIn_iff_dim hclosed).mp
  apply (properIn_iff_pointwise hclosed).mpr
  intro x hx
  have hne : x ≠ genericPoint X := fun h => hη (h ▸ hx)
  have hdlt := pointDim_lt_of_mem_closure_of_ne (by rw [genericPoint_closure]; trivial) hne hfin
  obtain ⟨d, hd, _⟩ := pointDim_residue_trdeg p x
  change pointDim x = (d : WithBot ℕ∞) at hd
  rw [hd, hgen] at hdlt
  have hlt : d < n := by exact_mod_cast hdlt
  have hnonneg : 0 ≤ (n : ℤ) - 1 := by omega
  rw [hd, dimBound, ite_eq_left hnonneg]
  have hnat : d ≤ ((n : ℤ) - 1).toNat := by omega
  exact_mod_cast hnat

private theorem sectionCokernel_divisor [IsIntegral X] [IsNoetherian X]
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (L : LineBundle X)
    (s : Section L.val ⊤) (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D)
    (W : WeilDiv X) (hW : IsDivisorCycle D W) :
    moduleCycle ((n : ℤ) - 1) (sectionCokernel s) = cutCycle ((n : ℤ) - 1) W.val := by
  apply moduleCycle_eq_divisor p hn D W hW _ (sectionCokernel_coherent L s)
    (sectionCokernel_support p hn L s hs D hD)
  intro x
  obtain ⟨U, hx, t, ht, a, ha, g, hsEq, hg, hga⟩ :=
    globalSection_affineEquation s hs D hD x.1
  exact ⟨U.1, hx, a, ha, g, hg, hga, sectionCokernel_stalk L s U t ht a hsEq ⟨x.1, hx⟩⟩

open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open private pullbackSection_map pullbackUnitIso_section unitHom_ext_top
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullbackSection_res pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

private def pullbackGlobalSection {Z : Scheme.{u}} (f : Z ⟶ X) {M : X.Modules}
    (s : Section M ⊤) : Section ((Scheme.Modules.pullback f).obj M) ⊤ :=
  restrictSection (homOfLE (show (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤ by simp)) (pullbackSection f s)

private theorem pullbackGlobalSection_restrict {Z : Scheme.{u}} (f : Z ⟶ X) {M : X.Modules}
    (s : Section M ⊤) {U : X.Opens} (t : Section M U) (a : Γ(X, U))
    (h : restrictSection (homOfLE le_top) s = a • t) :
    restrictSection (homOfLE le_top) (pullbackGlobalSection f s) =
      f.app U a • pullbackSection f t := by
  let j : U ⟶ ⊤ := homOfLE le_top
  have he : restrictSection (homOfLE le_top) (pullbackGlobalSection f s) =
      pullbackSection f (restrictSection j s) := by
    rw [pullbackSection_res]
    exact SchemeFoundations.LineBundles.restrictSection_comp _ _ _
  rw [he, h]
  exact (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (Opposite.op U)).hom.map_smul a t

set_option backward.isDefEq.respectTransparency false in
private def pullbackSectionCokernelIso {Z : Scheme.{u}} (f : Z ⟶ X) {M : X.Modules}
    (s : Section M ⊤) :
    (Scheme.Modules.pullback f).obj (sectionCokernel s) ≅
      sectionCokernel (pullbackGlobalSection f s) := by
  let P := Scheme.Modules.pullback f
  let e := pullbackUnitIso f
  let u := unitSectionMap M s
  let v := unitSectionMap (P.obj M) (pullbackGlobalSection f s)
  have hv : e.inv ≫ P.map u = v := by
    apply unitHom_ext_top
    let U : Z.Opens := f ⁻¹ᵁ (⊤ : X.Opens)
    have hU : U = ⊤ := by simp [U]
    have hleft : e.inv.app U (1 : Γ(Z, U)) =
        pullbackSection (M := unit X) f (U := ⊤) (1 : Γ(X, ⊤)) := by
      have h := pullbackUnitIso_section f (⊤ : X.Opens) (1 : Γ(X, ⊤))
      rw [map_one] at h
      exact (congrArg (e.inv.app U) h.symm).trans
        (ConcreteCategory.congr_hom (congrArg (fun k => k.app U) e.hom_inv_id) _)
    have he : (e.inv ≫ P.map u).app U (1 : Γ(Z, U)) = pullbackSection f s := by
      change (P.map u).app U (e.inv.app U (1 : Γ(Z, U))) = _
      rw [hleft, pullbackSection_map]
      have hu : u.app ⊤ (1 : Γ(X, ⊤)) = s := by
        rw [unitSectionMap_app, one_smul, SchemeFoundations.LineBundles.restrictSection_self]
      exact congrArg (pullbackSection f) hu
    have nat' : restrictSection (homOfLE (show (⊤ : Z.Opens) ≤ U from hU.ge))
        ((e.inv ≫ P.map u).app U (1 : Γ(Z, U))) =
        (e.inv ≫ P.map u).app ⊤ (1 : Γ(Z, ⊤)) := by
      have h := PresheafOfModules.naturality_apply (e.inv ≫ P.map u).val
        (homOfLE hU.ge : (⊤ : Z.Opens) ⟶ U).op (1 : Γ(Z, U))
      change (e.inv ≫ P.map u).app ⊤
        (Z.presheaf.map (homOfLE hU.ge : (⊤ : Z.Opens) ⟶ U).op (1 : Γ(Z, U))) =
        restrictSection (homOfLE hU.ge) ((e.inv ≫ P.map u).app U (1 : Γ(Z, U))) at h
      rw [map_one] at h
      exact h.symm
    change _ = (unitSectionMap _ _).app _ (1 : Γ(Z, ⊤))
    rw [unitSectionMap_app, one_smul, SchemeFoundations.LineBundles.restrictSection_self]
    rw [← nat', he]
    rfl
  let c : P.map u ≫ 𝟙 _ = e.hom ≫ v := by
    rw [← hv, Category.comp_id, Iso.hom_inv_id_assoc]
  exact PreservesCokernel.iso P u ≪≫ cokernel.mapIso _ _ e (Iso.refl _) c

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackGlobalSection_germ {Z : Scheme.{u}} (f : Z ⟶ X) {M : X.Modules}
    (s : Section M ⊤) {U : X.Opens} (t : Section M U) (a : Γ(X, U))
    (h : restrictSection (homOfLE le_top) s = a • t) (z : Z) (hz : f z ∈ U) :
    germ (U := ⊤) z trivial (pullbackGlobalSection f s) =
      (f.stalkMap z) (X.presheaf.germ U (f z) hz a) •
        germ z hz (pullbackSection f t) := by
  have hg := germ_restrict (pullbackGlobalSection f s)
    (homOfLE le_top : (f ⁻¹ᵁ U) ⟶ ⊤) z hz
  change germ z hz (restrictSection (homOfLE le_top) (pullbackGlobalSection f s)) =
    germ (U := ⊤) z trivial (pullbackGlobalSection f s) at hg
  rw [pullbackGlobalSection_restrict f s t a h, germ_smul] at hg
  rw [← hg, f.germ_stalkMap_apply]

private theorem pullbackGlobalSection_nonzero [IsIntegral X] [IsNoetherian X]
    {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ X) (L : LineBundle X)
    (s : Section L.val ⊤) (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D)
    (havoid : f (genericPoint Z) ∉ moduleSupport (sectionCokernel s)) :
    germ (U := ⊤) (genericPoint Z) trivial (pullbackGlobalSection f s) ≠ 0 := by
  let z := genericPoint Z
  obtain ⟨U, hU, t, ht, a, _, g, hEq, _, _⟩ := globalSection_affineEquation s hs D hD (f z)
  obtain ⟨e⟩ := sectionCokernel_stalk L s U t ht a hEq ⟨f z, hU⟩
  let α := X.presheaf.germ U.1 (f z) hU a
  haveI : Subsingleton (ModuleStalk (sectionCokernel s) (f z)) :=
    not_nontrivial_iff_subsingleton.mp havoid
  have hα : IsUnit α := Ideal.span_singleton_eq_top.mp
    (Ideal.Quotient.subsingleton_iff.mp e.surjective.subsingleton)
  let E := frameStalkEquiv (pullbackSection f t) (pullback_frame f t ht) z hU
  have hg := pullbackGlobalSection_germ f s t a hEq z hU
  change germ (U := ⊤) z trivial (pullbackGlobalSection f s) = E ((f.stalkMap z) α) at hg
  rw [hg]
  exact E.map_ne_zero_iff.mpr (hα.map (f.stalkMap z).hom).ne_zero

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_equation_nonzero {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ X) {M : X.Modules} (s : Section M ⊤) {U : X.Opens}
    (t : Section M U) (a : Γ(X, U)) (h : restrictSection (homOfLE le_top) s = a • t)
    (hs : germ (U := ⊤) (genericPoint Z) trivial (pullbackGlobalSection f s) ≠ 0)
    (z : Z) (hz : f z ∈ U) :
    (f.stalkMap z) (X.presheaf.germ U (f z) hz a) ≠ 0 := by
  intro hzero
  have hzero' : Z.presheaf.germ (f ⁻¹ᵁ U) z hz (f.app U a) = 0 :=
    (f.germ_stalkMap_apply U z hz a).symm.trans hzero
  have ha : f.app U a = 0 := (germ_injective_of_isIntegral Z z hz)
    (hzero'.trans (map_zero _).symm)
  have hη : genericPoint Z ∈ f ⁻¹ᵁ U :=
    (genericPoint_specializes z).mem_open (f ⁻¹ᵁ U).isOpen hz
  apply hs
  rw [pullbackGlobalSection_germ f s t a h (genericPoint Z) hη,
    f.germ_stalkMap_apply, ha, map_zero, zero_smul]

open private pushforwardStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open SchemeFoundations.CartierRestrictionStalks (pullbackStalkTensor)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (torZeroEquiv torSymmetryEquiv)

private theorem pushPullStalkTorZero [IsLocallyNoetherian X] {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (F : X.Modules) [F.IsQuasicoherent] (x : X) :
    Nonempty (ModuleStalk ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) x
      ≃ₗ[X.presheaf.stalk x] stalkTor F (closedModule i) x 0) := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    let R := X.presheaf.stalk (i z)
    let S := Z.presheaf.stalk z
    letI : Algebra R S := (i.stalkMap z).hom.toAlgebra
    letI : Module R S := Module.compHom S (i.stalkMap z).hom
    let P := (Scheme.Modules.pullback i).obj F
    letI : Module R (ModuleStalk P z) := Module.compHom _ (i.stalkMap z).hom
    letI : IsScalarTower R S (ModuleStalk P z) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    obtain ⟨e₁⟩ := pullbackStalkTensor i F z
    obtain ⟨e₂⟩ := SchemeFoundations.ProperIntersectionTorCycle.closedModuleStalkEquiv i z
    let A := stalkModule F (i z)
    let B := stalkModule (closedModule i) (i z)
    exact ⟨pushforwardStalkEquiv i P z ≪≫ₗ e₁.restrictScalars R ≪≫ₗ
      TensorProduct.congr e₂.symm (LinearEquiv.refl R A) ≪≫ₗ TensorProduct.comm R B A ≪≫ₗ
      (torZeroEquiv A B).symm⟩
  · let P := (Scheme.Modules.pullback i).obj F
    let H := (Scheme.Modules.pushforward i).obj P
    have hH : x ∉ moduleSupport H := by
      intro h
      rw [SchemeFoundations.CartierRestrictionOfCycles.pushforwardModuleSupport] at h
      exact hx (Set.image_subset_range _ _ h)
    have hG : x ∉ moduleSupport (closedModule i) := by
      rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport i]
      exact hx
    let R := X.presheaf.stalk x
    let A := stalkModule F x
    let B := stalkModule (closedModule i) x
    haveI : Subsingleton (ModuleStalk H x) := not_nontrivial_iff_subsingleton.mp hH
    haveI : Subsingleton B := not_nontrivial_iff_subsingleton.mp hG
    haveI : Subsingleton (A ⊗[R] B) := inferInstance
    exact ⟨LinearEquiv.ofSubsingleton _ _ ≪≫ₗ (torZeroEquiv A B).symm⟩

private theorem sectionCokernel_torVanishing [IsIntegral X] [IsNoetherian X]
    {Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (L : LineBundle X) (s : Section L.val ⊤)
    (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0)
    (D : CartierDiv X) (hD : IsSectionDivisor ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩ D)
    (hsZ : germ (U := ⊤) (genericPoint Z) trivial (pullbackGlobalSection i s) ≠ 0)
    (x : X) (q : ℕ) (hq : 0 < q) :
    Subsingleton (stalkTor (sectionCokernel s) (closedModule i) x q) := by
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨U, hU, t, ht, a, ha, g, hEq, _, _⟩ := globalSection_affineEquation s hs D hD (i z)
    obtain ⟨e⟩ := sectionCokernel_stalk L s U t ht a hEq ⟨i z, hU⟩
    let R := X.presheaf.stalk (i z)
    let B := stalkModule (closedModule i) (i z)
    let α : R := X.presheaf.germ U.1 (i z) hU a
    let F := stalkModule (sectionCokernel s) (i z)
    by_cases hα : α ∈ IsLocalRing.maximalIdeal R
    · letI : Module R (Z.presheaf.stalk z) := Module.compHom _ (i.stalkMap z).hom
      obtain ⟨eZ⟩ := SchemeFoundations.ProperIntersectionTorCycle.closedModuleStalkEquiv i z
      have hnz := pullback_equation_nonzero i s t a hEq hsZ z hU
      have hR : IsSMulRegular R α := IsSMulRegular.of_ne_zero
        (fun hz => hnz ((congrArg (i.stalkMap z).hom hz).trans (map_zero _)))
      have hB : IsSMulRegular B α := by
        intro b b' hb
        apply eZ.injective
        apply (IsSMulRegular.of_ne_zero (M := Z.presheaf.stalk z) hnz)
        exact ((eZ.map_smul α b).symm.trans
          ((congrArg eZ hb).trans (eZ.map_smul α b')))
      let E := SchemeFoundations.AssociativityOfProperIntersections.tor_congr
        (M := F) (M' := ModuleCat.of R (R ⧸ Ideal.span {α})) (N := B) (N' := B)
        e (LinearEquiv.refl _ _) q
      have := tor_principal_left B α hα hR hB q hq
      exact E.injective.subsingleton
    · have haunit : IsUnit α := IsLocalRing.notMem_maximalIdeal.mp hα
      haveI : Subsingleton (R ⧸ Ideal.span {α}) :=
        Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr haunit)
      haveI : Subsingleton F := e.injective.subsingleton
      haveI : Projective F := (ModuleCat.isZero_iff_subsingleton.mpr ‹Subsingleton F›).projective
      exact tor_projective_left F B q hq
  · have hG : x ∉ moduleSupport (closedModule i) := by
      rw [SchemeFoundations.ChowCycleGroups.closedModuleSupport i]
      exact hx
    let A := stalkModule (sectionCokernel s) x
    let B := stalkModule (closedModule i) x
    haveI : Subsingleton B := not_nontrivial_iff_subsingleton.mp hG
    haveI : Projective B := (ModuleCat.isZero_iff_subsingleton.mpr ‹Subsingleton B›).projective
    have := tor_projective_left B A q hq
    exact (torSymmetryEquiv A B q).injective.subsingleton

open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private moduleCycle_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

private theorem principalImage_eq_pushCut {k : Type u} [Field k]
    [IsNoetherian X] {Z : Scheme.{u}} [IsNoetherian Z] [IsIntegral Z]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (i : Z ⟶ X) [IsClosedImmersion i] (d : ℤ)
    (hd : HasDimension (topologicalKrullDim Z) (d + 1)) (W : WeilDiv Z) :
    principalImage d i W = properPush i d (cutCycle d W.val) := by
  have hZ := SchemeFoundations.ChowCycleGroups.principalImageFull (𝟙 Z ≫ i ≫ p) (𝟙 Z) d hd W
  rw [AlgebraicCycle.map_id] at hZ
  change toCycle (cutCycle d (AlgebraicCycle.map (𝟙 Z) pointDim pointDim W.val)) = W.val at hZ
  rw [AlgebraicCycle.map_id] at hZ
  apply toCycle_injective
  rw [SchemeFoundations.ChowCycleGroups.principalImageFull p i d hd W,
    SchemeFoundations.ChowCycleGroups.properPushMap i d, hZ]

set_option backward.isDefEq.respectTransparency false in
private theorem chern_generator_eq_cokernel
    (sectionDivisor : sectionDivisorExistsType.{u}) (divisorCycle : divisorCycleExistsType.{u})
    {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (L : LineBundle X) (s : Section L.val ⊤)
    {Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (r : ℤ) (hr : HasDimension (pointDim (i (genericPoint Z))) r)
    (hsZ : germ (U := ⊤) (genericPoint Z) trivial (pullbackGlobalSection i s) ≠ 0)
    (C : Chow X r →+ Chow X (r - 1)) (hC : IsChernAction L r C) :
    C (cycleClass r (Finsupp.single ⟨i (genericPoint Z), hr⟩ 1)) =
      cycleClass (r - 1)
        (moduleCycle (r - 1)
          ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj (sectionCokernel s)))) := by
  letI := Specs.SchemeFoundations.CartierRestrictionOfCycles.noetherianSource i
  let LZ := SchemeFoundations.LineBundles.pullbackLineBundle i L
  let sZ := pullbackGlobalSection i s
  let σ : RationalSection LZ.val := ⟨germ (U := ⊤) (genericPoint Z) trivial sZ, hsZ⟩
  obtain ⟨D, hD, _⟩ := sectionDivisor LZ σ
  obtain ⟨W, hW, _⟩ := divisorCycle D
  have hdim : topologicalKrullDim Z = (r.toNat : WithBot ℕ∞) := by
    have hpd : pointDim (i (genericPoint Z)) = pointDim (genericPoint Z) :=
      pointDim_closedImmersion i (genericPoint Z)
    rw [← hr.2, hpd, pointDim, genericPoint_closure]
    exact ((Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq _).symm
  have hcut : moduleCycle (r - 1) (sectionCokernel sZ) = cutCycle (r - 1) W.val := by
    have he := sectionCokernel_divisor (i ≫ p) hdim LZ sZ hsZ D hD W hW
    exact (congrArg (fun x : ℤ => moduleCycle (x - 1) (sectionCokernel sZ) =
      cutCycle (x - 1) W.val) (Int.toNat_of_nonneg hr.1)) ▸ he
  have hEt : HasDimension (topologicalKrullDim Z) ((r - 1) + 1) := by
    rw [sub_add_cancel]
    exact ⟨hr.1, hdim⟩
  have hEq := hC i hr σ D W hD hW
  change C (cycleClass r (Finsupp.single ⟨i (genericPoint Z), hr⟩ 1)) =
    cycleClass _ (principalImage _ i W) at hEq
  rw [hEq, principalImage_eq_pushCut p i _ hEt W, ← hcut,
    ← SchemeFoundations.CartierRestrictionOfCycles.pushforwardModuleCycle i _
      (sectionCokernel_coherent LZ sZ)]
  exact congrArg (cycleClass _) (moduleCycle_iso _ ((Scheme.Modules.pushforward i).mapIso
    (pullbackSectionCokernelIso i s)).symm)

private theorem regrade_moduleCycle [IsNoetherian X] {d e : ℤ} (h : d = e) (F : X.Modules) :
    cast (congrArg (Cycles X) h) (moduleCycle d F) = moduleCycle e F := by
  subst e
  rfl

private theorem reducedClosure_genericImage (x : X) :
    letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x
    reducedClosureι x (genericPoint (reducedClosure x)) = x := by
  letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral x
  have h := (genericPoint_spec (reducedClosure x)).image (reducedClosureι x).continuous
  rw [Set.image_univ, range_reducedClosureι, closure_closure] at h
  exact h.eq isGenericPoint_closure

private def regradeChowHom [IsNoetherian X] {d e : ℤ} (h : d = e) : Chow X d →+ Chow X e := by
  subst e
  exact AddMonoidHom.id _

private theorem regradeChowHom_apply [IsNoetherian X] {d e : ℤ} (h : d = e) (a : Chow X d) :
    regradeChowHom h a = cast (congrArg (Chow X) h) a := by
  subst e
  rfl

set_option backward.isDefEq.respectTransparency false in
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport) in
private theorem chern_agrees_of_nonzero_section (moving : movingLemmaType.{u})
    (sectionDivisor : sectionDivisorExistsType.{u}) (divisorCycle : divisorCycleExistsType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (R : DirectSum.GCommRing (GradedChow X n)) (hR : IsIntersectionRing n hn R)
    (L : LineBundle X) (s : Section L.val ⊤)
    (hs : germ (U := ⊤) (genericPoint X) trivial s ≠ 0) :
    ChernAgreesWithProduct hn R L := by
  classical
  letI := projective_proper p hp
  obtain ⟨A, hA, _⟩ := sectionDivisor L ⟨germ (U := ⊤) (genericPoint X) trivial s, hs⟩
  let F := sectionCokernel s
  have hF : IsCoherent F := sectionCokernel_coherent L s
  letI := coherent_isQuasicoherent hF
  let S := moduleSupport F
  have hS : IsClosed S := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  have hdimS := sectionCokernel_support p hn L s hs A hA
  intro j D C hD hC a
  let r := (n : ℤ) - j
  let u : Chow X (n : ℤ) := cast (congrArg (Chow X) (sub_zero (n : ℤ))) (fundamentalClass n hn)
  let d : GradedChow X n 1 := cycleClass _ (moduleCycle ((n : ℤ) - 1) F)
  have hd : D u = d := by
    have hdim : HasDimension (pointDim ((𝟙 X : X ⟶ X) (genericPoint X))) (n : ℤ) := by
      change HasDimension (pointDim (genericPoint X)) (n : ℤ)
      refine ⟨Int.natCast_nonneg _, ?_⟩
      rw [pointDim, genericPoint_closure]
      simpa using ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hn
    have hu : u = cycleClass _ (Finsupp.single ⟨(𝟙 X : X ⟶ X) (genericPoint X), hdim⟩ 1) := by
      change cast (congrArg (Chow X) (sub_zero (n : ℤ))) (cycleClass _ (fundamentalCycle n hn)) = _
      rw [← cast_cycleClass (sub_zero (n : ℤ))]
      rfl
    have hZ : germ (U := ⊤) (genericPoint X) trivial (pullbackGlobalSection (𝟙 X) s) ≠ 0 :=
      pullbackGlobalSection_nonzero (𝟙 X) L s hs A hA (sectionCokernel_generic_avoid L s hs A hA)
    have e := chern_generator_eq_cokernel sectionDivisor divisorCycle p L s (𝟙 X) _ hdim hZ D hD
    let E := (Scheme.Modules.pushforward (𝟙 X)).mapIso ((Scheme.Modules.pullbackId (X := X)).app F) ≪≫
      (Scheme.Modules.pushforwardId (X := X)).app F
    rw [moduleCycle_iso _ E] at e
    exact (congrArg D hu).trans e
  obtain ⟨a₀, ha₀⟩ := class_surj r a
  obtain ⟨b, hb, hproper⟩ := moveAgainstClosed moving p hp hn a₀ hS hdimS
  have ha : cycleClass r b = a := hb.trans ha₀
  let h : (n : ℤ) - (1 + j) = r - 1 := by dsimp [r]; omega
  let m : GradedChow X n j →+ GradedChow X n (1 + j) :=
    { toFun := fun z => R.mul d z
      map_add' := R.mul_add d
      map_zero' := R.mul_zero d }
  let J := C.comp (cycleClass r)
  let K := (regradeChowHom h).comp (m.comp (cycleClass r))
  have hgen (y : CyclePoint X r) (hy : y ∈ b.support) :
      J (Finsupp.single y 1) = K (Finsupp.single y 1) := by
    let Z := reducedClosure y.1
    let i := reducedClosureι y.1
    letI := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral y.1
    have hiη : i (genericPoint Z) = y.1 := reducedClosure_genericImage y.1
    have hgrade : HasDimension (pointDim (i (genericPoint Z))) r := hiη.symm ▸ y.2
    have hdim : topologicalKrullDim ↥(S ∩ closure ({y.1} : Set X)) ≤
        dimBound ((n : ℤ) - 1 + r - n) := by
      apply (properIn_iff_dim (hS.inter isClosed_closure)).mp
      apply properIn_mono (hS.inter (cycleSupport_closed b)) _ hproper
      intro x hx
      exact ⟨hx.1, closure_subset_cycleSupport b hy hx.2⟩
    have havoid : y.1 ∉ S := by
      intro hyS
      have he := (properIn_iff_pointwise (hS.inter isClosed_closure)).mp
        ((properIn_iff_dim (hS.inter isClosed_closure)).mpr hdim)
        y.1 ⟨hyS, subset_closure (Set.mem_singleton _)⟩
      rw [y.2.2] at he
      have he' := nat_le_of_le_dimBound he
      have hy' := y.2.1
      omega
    have hsZ := pullbackGlobalSection_nonzero i L s hs A hA
      (show i (genericPoint Z) ∉ S from hiη.symm ▸ havoid)
    let G := closedModule i
    let H := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)
    have hG : IsCoherent G := SchemeFoundations.ChowCycleGroups.closedModuleCoherent i
    have hGS : moduleSupport G = closure ({y.1} : Set X) :=
      (SchemeFoundations.ChowCycleGroups.closedModuleSupport i).trans (range_reducedClosureι y.1)
    have hdimG : topologicalKrullDim (moduleSupport G) ≤ dimBound r := by
      rw [hGS]
      change pointDim y.1 ≤ dimBound r
      rw [dimBound, ite_eq_left y.2.1, y.2.2]
    have hdimFG : topologicalKrullDim ↥(moduleSupport F ∩ moduleSupport G) ≤
        dimBound ((n : ℤ) - 1 + r - n) := by rw [hGS]; exact hdim
    obtain ⟨hm, hprod⟩ := moduleProduct_of_stalkTor_zero p hn F G H hF hG hdimS hdimG hdimFG
      (pushPullStalkTorZero i F) (sectionCokernel_torVanishing i L s hs A hA hsZ)
    rw [SchemeFoundations.AssociativityOfProperIntersections.moduleCycle_reducedClosure y] at hm hprod
    have hgenEq := chern_generator_eq_cokernel sectionDivisor divisorCycle p L s i r hgrade hsZ C hC
    have heq : (⟨i (genericPoint Z), hgrade⟩ : CyclePoint X r) = y := Subtype.ext hiη
    rw [heq] at hgenEq
    change _ = cycleClass _ (moduleCycle (r - 1) H) at hgenEq
    change C (cycleClass _ (Finsupp.single y 1)) =
      regradeChowHom h (R.mul d (cycleClass _ (Finsupp.single y 1)))
    rw [hgenEq, regradeChowHom_apply, hR.1 1 j _ _ hm, ← cast_cycleClass h]
    unfold gradedCycleProduct
    rw [hprod, regrade_moduleCycle, regrade_moduleCycle] <;> (dsimp [r]; omega)
  have hJK : J b = K b := by
    rw [← Finsupp.sum_single b]
    simp only [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← show b y • Finsupp.single y (1 : ℤ) = Finsupp.single y (b y) by simp,
      map_zsmul, map_zsmul, hgen y hy]
  change C (cycleClass r b) =
    regradeChowHom h (R.mul d (cycleClass r b)) at hJK
  change C a = cast (congrArg (Chow X) h) (R.mul (D u) a)
  rw [hd, ← ha, ← regradeChowHom_apply]
  exact hJK

theorem chernIsMultiplication_conditional (moving : movingLemmaType.{u}) :
    chernIsMultiplicationType.{u} := by
  intro k _ _ X _ p _ hp n hn
  letI := projective_proper p hp
  letI := SchemeFoundations.Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  refine ⟨inferInstance, fun R hR => ?_⟩
  exact chern_agrees_of_generated SchemeFoundations.ChowFirstChernAction.chernActionExists
    SchemeFoundations.ChowFirstChernAction.tensorAdditivity p hp hn R fun L hL => by
      obtain ⟨s, hs⟩ := generated_has_section L hL
      exact chern_agrees_of_nonzero_section moving
        SchemeFoundations.ChowFirstChernAction.sectionDivisorExists
        SchemeFoundations.ChowFirstChernAction.divisorCycleExists p hp hn R hR L s hs

open private residueDegree_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)

private theorem pointDim_closed_image {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (y : Y) : pointDim (f y) = pointDim y :=
  pointDim_closedImmersion f y

private def closedCyclePoint {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (r : ℤ) : CyclePoint Y r ↪ CyclePoint X r :=
  ⟨fun y => ⟨f y.val, by rw [pointDim_closed_image]; exact y.property⟩,
    fun _ _ h => Subtype.ext (f.isClosedEmbedding.injective (congrArg Subtype.val h))⟩

private def restrictCycles {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (r : ℤ) : Cycles X r →+ Cycles Y r :=
  Finsupp.comapDomain.addMonoidHom (closedCyclePoint f r).injective

private theorem restrictCycles_apply {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (r : ℤ) (a : Cycles X r) (y : CyclePoint Y r) :
    restrictCycles f r a y = a (closedCyclePoint f r y) := rfl

private theorem properPush_closed {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (r : ℤ) (a : Cycles Y r) :
    properPush f r a = a.embDomain (closedCyclePoint f r) := by
  have he : properPush f r = Finsupp.embDomain.addMonoidHom (closedCyclePoint f r) := by
    apply Finsupp.addHom_ext
    intro y m
    have hd : HasDimension (pointDim (f y.val)) r := (closedCyclePoint f r y).property
    simp [properPush, pushGenerator, hd, residueDegree_preimmersion]
    rfl
  exact DFunLike.congr_fun he a

private theorem algebraicCycle_map_closed_apply {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsClosedImmersion f] (a : AlgebraicCycle Y ℤ) (x : X) :
    AlgebraicCycle.map f pointDim pointDim a x = ∑ᶠ y ∈ f ⁻¹' {x}, a y := by
  classical
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  apply finsum_congr
  intro y
  have hd : pointDim y = pointDim (f.base y) := (pointDim_closed_image f y).symm
  simp [AlgebraicCycle.mapCoeff, hd, residueDegree_preimmersion]

private theorem principalImage_comp_closed {V Y : Scheme.{u}} [CompactSpace X] [CompactSpace Y]
    (g : V ⟶ Y) (f : Y ⟶ X) [IsClosedImmersion g] [IsClosedImmersion f]
    (r : ℤ) (D : WeilDiv V) :
    principalImage r (g ≫ f) D = properPush f r (principalImage r g D) := by
  classical
  rw [properPush_closed]
  ext x
  change AlgebraicCycle.map (g ≫ f) pointDim pointDim D.val x.val = _
  rw [algebraicCycle_map_closed_apply]
  by_cases hx : x.val ∈ Set.range f
  · obtain ⟨y, hy⟩ := hx
    let y' : CyclePoint Y r := ⟨y, by rw [← pointDim_closed_image f, hy]; exact x.property⟩
    have hx' : closedCyclePoint f r y' = x := Subtype.ext hy
    rw [← hx', Finsupp.embDomain_apply_self]
    change (∑ᶠ z ∈ (g ≫ f) ⁻¹' {f y}, D.val z) =
      AlgebraicCycle.map g pointDim pointDim D.val y
    rw [algebraicCycle_map_closed_apply]
    have hp : (g ≫ f) ⁻¹' {f y} = g ⁻¹' {y} := by
      ext z
      exact f.isClosedEmbedding.injective.eq_iff
    rw [hp]
  · have hn : x ∉ Set.range (closedCyclePoint f r) := fun ⟨y, hy⟩ =>
      hx ⟨y.val, congrArg Subtype.val hy⟩
    have hz : (g ≫ f) ⁻¹' {x.val} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      hx ⟨g z, hz⟩
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hn, hz]
    simp

private theorem closedPush_preserves_relations {Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : Y ⟶ X) [IsClosedImmersion f] (r : ℤ) :
    RationalEquivalence Y r ≤ (RationalEquivalence X r).comap (properPush f r) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨V, g, hg, hV, hd, D, hD, rfl⟩
  change properPush f r (principalImage r g D) ∈ RationalEquivalence X r
  rw [← principalImage_comp_closed]
  exact AddSubgroup.subset_closure ⟨V, g ≫ f, inferInstance, hV, hd, D, hD, rfl⟩

private theorem principalImage_congr_closed {V : Scheme.{u}} [CompactSpace X]
    {g h : V ⟶ X} [IsClosedImmersion g] [IsClosedImmersion h] (e : g = h)
    (r : ℤ) (D : WeilDiv V) : principalImage r g D = principalImage r h D := by
  subst h
  rfl

private theorem clopenRestrict_preserves_relations {Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (f : Y ⟶ X) [IsOpenImmersion f]
    [IsClosedImmersion f] (r : ℤ) :
    RationalEquivalence X r ≤ (RationalEquivalence Y r).comap (restrictCycles f r) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨V, g, hg, hV, hd, D, hD, rfl⟩
  have hclopen : IsClopen (g ⁻¹' Set.range f) :=
    ⟨f.isClosedEmbedding.isClosed_range.preimage g.continuous,
      f.isOpenEmbedding.isOpen_range.preimage g.continuous⟩
  change restrictCycles f r (principalImage r g D) ∈ RationalEquivalence Y r
  rcases isClopen_iff.mp hclopen with hemp | hall
  · have hz : restrictCycles f r (principalImage r g D) = 0 := by
      ext y
      rw [restrictCycles_apply]
      change AlgebraicCycle.map g pointDim pointDim D.val (f y.val) = 0
      rw [algebraicCycle_map_closed_apply]
      have hn : g ⁻¹' {f y.val} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
        have h : z ∈ g ⁻¹' Set.range f := ⟨y.val, hz.symm⟩
        simp [hemp] at h
      rw [hn]
      simp
    rw [hz]
    exact AddSubgroup.zero_mem _
  · have hr : Set.range g ⊆ Set.range f := by
      rintro _ ⟨z, rfl⟩
      change z ∈ g ⁻¹' Set.range f
      rw [hall]
      trivial
    let l := IsOpenImmersion.lift f g hr
    have hl : l ≫ f = g := IsOpenImmersion.lift_fac f g hr
    letI : IsClosedImmersion (l ≫ f) := hl.symm ▸ hg
    letI : IsClosedImmersion l := IsClosedImmersion.of_comp_isClosedImmersion l f
    rw [principalImage_congr_closed hl.symm, principalImage_comp_closed, properPush_closed]
    change Finsupp.comapDomain (closedCyclePoint f r) _ _ ∈ RationalEquivalence Y r
    rw [Finsupp.comapDomain_embDomain]
    exact AddSubgroup.subset_closure ⟨V, l, inferInstance, hV, hd, D, hD, rfl⟩

private def closedChowPush {Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : Y ⟶ X) [IsClosedImmersion f] (r : ℤ) : Chow Y r →+ Chow X r :=
  QuotientAddGroup.lift _ ((cycleClass r).comp (properPush f r)) (by
    intro a ha
    exact (QuotientAddGroup.eq_zero_iff _).mpr (closedPush_preserves_relations f r ha))

private def clopenChowRestrict {Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : Y ⟶ X) [IsOpenImmersion f] [IsClosedImmersion f] (r : ℤ) :
    Chow X r →+ Chow Y r :=
  QuotientAddGroup.lift _ ((cycleClass r).comp (restrictCycles f r)) (by
    intro a ha
    exact (QuotientAddGroup.eq_zero_iff _).mpr (clopenRestrict_preserves_relations f r ha))

private theorem closedChowPush_lifts {Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (f : Y ⟶ X) [IsClosedImmersion f] (r : ℤ) :
    LiftsProperPush f r (closedChowPush f r) := rfl

section Components

variable {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {ι : Type u}
variable (E : ComponentPresentation p ι)

attribute [local instance] ComponentPresentation.isOpen ComponentPresentation.isClosed
  ComponentPresentation.noetherian

private theorem restrict_push_same (i : ι) (r : ℤ) (a : Cycles (E.scheme i) r) :
    restrictCycles (E.inclusion i) r (properPush (E.inclusion i) r a) = a := by
  rw [properPush_closed]
  exact Finsupp.comapDomain_embDomain _ _

private theorem restrict_push_other {i j : ι} (hij : i ≠ j) (r : ℤ)
    (a : Cycles (E.scheme i) r) :
    restrictCycles (E.inclusion j) r (properPush (E.inclusion i) r a) = 0 := by
  rw [properPush_closed]
  ext y
  rw [restrictCycles_apply, Finsupp.zero_apply]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨z, hz⟩
  exact Set.disjoint_left.mp (E.disjoint hij) ⟨z.val, congrArg Subtype.val hz⟩ ⟨y.val, rfl⟩

private theorem push_restrict_sum [Fintype ι] (r : ℤ) (a : Cycles X r) :
    (∑ i, properPush (E.inclusion i) r (restrictCycles (E.inclusion i) r a)) = a := by
  classical
  ext x
  have hx : x.val ∈ ⋃ i, Set.range (E.inclusion i) := by rw [E.cover]; trivial
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
  let z : CyclePoint (E.scheme i) r := ⟨y, by
    rw [← pointDim_closed_image (E.inclusion i), hy]
    exact x.property⟩
  have hz : closedCyclePoint (E.inclusion i) r z = x := Subtype.ext hy
  rw [← hz, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [properPush_closed, Finsupp.embDomain_apply_self, restrictCycles_apply]
  · intro j _ hji
    rw [properPush_closed]
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨w, hw⟩
    exact Set.disjoint_left.mp (E.disjoint hji) ⟨w.val, congrArg Subtype.val hw⟩ ⟨z.val, rfl⟩
  · simp

theorem chowDecomposition : chowDecompositionType.{u} := by
  classical
  intro k _ X p ι _ E _
  letI := Fintype.ofFinite ι
  let P (r : ℤ) (i : ι) := closedChowPush (E.inclusion i) r
  let Q (r : ℤ) (i : ι) := clopenChowRestrict (E.inclusion i) r
  have hpq (r : ℤ) (i : ι) (b : Chow (E.scheme i) r) :
      (fun j => Q r j (P r i b)) = Pi.single i b := by
    obtain ⟨a, rfl⟩ := class_surj (X := E.scheme i) r b
    funext j
    change cycleClass r (restrictCycles (E.inclusion j) r (properPush (E.inclusion i) r a))
      = Pi.single (M := fun l => Chow (E.scheme l) r) i (cycleClass r a) j
    by_cases h : i = j
    · subst j
      rw [restrict_push_same, Pi.single_eq_same]
    · rw [restrict_push_other _ h, map_zero, Pi.single_eq_of_ne (Ne.symm h)]
  let e (r : ℤ) : Chow X r ≃+ (∀ i, Chow (E.scheme i) r) :=
    { toFun := fun a i => Q r i a
      invFun := fun b => ∑ i, P r i (b i)
      left_inv := by
        intro a
        obtain ⟨c, rfl⟩ := class_surj (X := X) r a
        change (∑ i, cycleClass r (properPush (E.inclusion i) r
          (restrictCycles (E.inclusion i) r c))) = cycleClass r c
        rw [← map_sum, push_restrict_sum]
      right_inv := by
        intro b
        change (fun j => Q r j (∑ i, P r i (b i))) = b
        funext j
        rw [map_sum]
        calc
          _ = ∑ i, Pi.single i (b i) j :=
            Finset.sum_congr rfl fun i _ => congrFun (hpq r i (b i)) j
          _ = b j := by
            simpa only [Finset.sum_apply] using congrFun (Finset.univ_sum_single b) j
      map_add' := fun a b => funext fun i => (Q r i).map_add a b }
  refine ⟨e, ?_⟩
  intro r i a
  exact hpq r i (cycleClass r a)

/-- Projection onto a component intertwines the global Chern action and the
Chern action of the restricted bundle. -/
theorem componentwiseChernIsMultiplication : componentwiseChernIsMultiplicationType.{u} := by
  classical
  intro k _ _ X p _ hp ι _ E _ e he
  letI := Fintype.ofFinite ι
  letI := projective_proper p hp
  letI (i : ι) := E.integral i
  letI (i : ι) := E.smooth i
  intro i R hR L M hM j n D C hD hC a
  let r : ℤ := n - j
  let P (d : ℤ) (l : ι) := closedChowPush (E.inclusion l) d
  have hcoord (d : ℤ) (l : ι) (b : Chow (E.scheme l) d) :
      e d (P d l b) = Pi.single l b := by
    obtain ⟨c, rfl⟩ := class_surj (X := E.scheme l) d b
    exact he d l c
  have hproj (l : ι) (N : SchemeFoundations.LineBundleSpecs.LineBundle (E.scheme l))
      (hN : Nonempty (N.val ≅ (Scheme.Modules.pullback (E.inclusion l)).obj L.val))
      (T : Chow (E.scheme l) r →+ Chow (E.scheme l) (r - 1))
      (hT : Specs.SchemeFoundations.ChowFirstChernAction.IsChernAction N r T)
      (b : Chow (E.scheme l) r) : C (P r l b) = P (r - 1) l (T b) := by
    exact (DFunLike.congr_fun (SchemeFoundations.ChowFirstChernAction.properProjection
      p (E.inclusion l) L N hN r C T (P r l) (P (r - 1) l) hC hT
      (closedChowPush_lifts _ _) (closedChowPush_lifts _ _)) b).symm
  have hsum : (∑ l, P r l (e r a l)) = a := by
    apply (e r).injective
    rw [map_sum]
    simp_rw [hcoord]
    exact Finset.univ_sum_single _
  obtain ⟨C', hC', _⟩ := SchemeFoundations.ChowFirstChernAction.chernActionExists
    (E.inclusion i ≫ p) M r
  have hc : e (r - 1) (C a) i = C' (e r a i) := by
    conv_lhs => rw [← hsum]
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hproj i M hM C' hC', hcoord, Pi.single_eq_same]
    · intro l _ hli
      let N := SchemeFoundations.LineBundles.pullbackLineBundle (E.inclusion l) L
      obtain ⟨T, hT, _⟩ := SchemeFoundations.ChowFirstChernAction.chernActionExists
        (E.inclusion l ≫ p) N r
      rw [hproj l N ⟨Iso.refl _⟩ T hT, hcoord, Pi.single_eq_of_ne hli.symm]
    · simp
  obtain ⟨_, hm⟩ := chernIsMultiplication_conditional
    SchemeFoundations.ChowMovingLemma.movingLemma (E.inclusion i ≫ p) (E.projective i)
    (E.dim i) (E.dimension i)
  exact hc.trans (hm R hR M j D C' hD hC' (e r a i))

end Components

end

end SchemeFoundations.ChowIntersectionRing

universe v8_closure_ba3ee38a2bd5934e_u0
theorem _root_.«SchemeFoundations».«ChowIntersectionRing».«chernIsMultiplication» : _root_.«Specs».«SchemeFoundations».«ChowIntersectionRing».«chernIsMultiplicationType».{v8_closure_ba3ee38a2bd5934e_u0} :=
  @_root_.«SchemeFoundations».«ChowIntersectionRing».«chernIsMultiplication_conditional».{v8_closure_ba3ee38a2bd5934e_u0} (@_root_.«SchemeFoundations».«ChowMovingLemma».«movingLemma».{v8_closure_ba3ee38a2bd5934e_u0})
theorem _root_.«SchemeFoundations».«ChowIntersectionRing».«componentwiseRing» : _root_.«Specs».«SchemeFoundations».«ChowIntersectionRing».«componentwiseRingType».{v8_closure_ba3ee38a2bd5934e_u0} :=
  @_root_.«SchemeFoundations».«ChowIntersectionRing».«componentwiseRing_conditional».{v8_closure_ba3ee38a2bd5934e_u0}
theorem _root_.«SchemeFoundations».«ChowIntersectionRing».«intersectionRing» : _root_.«Specs».«SchemeFoundations».«ChowIntersectionRing».«intersectionRingType».{v8_closure_ba3ee38a2bd5934e_u0} :=
  @_root_.«SchemeFoundations».«ChowIntersectionRing».«intersectionRing_conditional».{v8_closure_ba3ee38a2bd5934e_u0} (@_root_.«SchemeFoundations».«ChowMovingLemma».«movingLemma».{v8_closure_ba3ee38a2bd5934e_u0}) (@_root_.«SchemeFoundations».«RationalInvarianceOfProperProducts».«rationalInvariance».{v8_closure_ba3ee38a2bd5934e_u0})
theorem _root_.«SchemeFoundations».«ChowIntersectionRing».«productExists» : _root_.«Specs».«SchemeFoundations».«ChowIntersectionRing».«productExistsType».{v8_closure_ba3ee38a2bd5934e_u0} :=
  @_root_.«SchemeFoundations».«ChowIntersectionRing».«productExists_conditional».{v8_closure_ba3ee38a2bd5934e_u0} (@_root_.«SchemeFoundations».«ChowMovingLemma».«movingLemma».{v8_closure_ba3ee38a2bd5934e_u0}) (@_root_.«SchemeFoundations».«RationalInvarianceOfProperProducts».«rationalInvariance».{v8_closure_ba3ee38a2bd5934e_u0})
theorem _root_.«SchemeFoundations».«ChowIntersectionRing».«smoothProjectiveComponents» : _root_.«Specs».«SchemeFoundations».«ChowIntersectionRing».«smoothProjectiveComponentsType».{v8_closure_ba3ee38a2bd5934e_u0} :=
  @_root_.«SchemeFoundations».«ChowIntersectionRing».«smoothProjectiveComponents_conditional».{v8_closure_ba3ee38a2bd5934e_u0}
