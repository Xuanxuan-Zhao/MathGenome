import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentSmashDetection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_13
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalCyclicBase
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalSquareStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalOddStep
import Mathlib.Algebra.Module.ZMod

/-!
# Unstable and stable bases for the cohomology of K(𝔽ₚ,n)

We work relative to the basepoint. Below degree n the group vanishes, and
the fundamental class spans degree n. In degree n+1 the cyclic calculation
and the counit bound the size of the group, while the coefficient sequence
detects a nonzero class. In higher degrees we use the cyclic calculation
at level one and the two induction theorems at successive levels.

The stable basis is obtained by restricting the resulting monomial basis
to degrees n+j with j < n. In that range every monomial has one factor.
-/

noncomputable section
namespace IndexGeometry.TOP05.UniversalHomology
open UniversalHomologySpec OddPowerSpec EMRepresentSpec
open UniversalSquareStep (annihilated fundamental_bijective monomials_of_stable stable_of_free)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {p n d : ℕ}

lemma basis_singleton {α : Type} {v : α → Group p n d} (a : α) (ha : ∀ b, b = a)
    (h : Function.Bijective (fun r : ZMod p => r.val • v a)) : BasisAt v := by
  classical
  have he : Function.Bijective (fun b : α →₀ ZMod p => b a) := by
    constructor
    · intro b c hbc
      ext i
      rw [ha i]; exact hbc
    · exact fun r => ⟨Finsupp.single a r,Finsupp.single_eq_same⟩
  refine ⟨annihilated,?_⟩
  convert h.comp he using 1
  funext b
  obtain ⟨r,hr⟩ : ∃ r, Finsupp.single a r = b :=
    ⟨b a,he.1 Finsupp.single_eq_same⟩
  subst b
  simp only [Function.comp_apply,Finsupp.single_eq_same]
  rw [Finsupp.sum_single_index]
  simp

lemma zero_word (hp : 2 ≤ p) (w : StableWord p 0) : w.val = [] := by
  rcases hp.eq_or_lt with rfl|h
  · exact UniversalSquareStep.weight_zero w.property.1 w.property.2
  exact UniversalOddIndependence.zero_weight h w.property.2

lemma fundamental_basis (hp : 2 ≤ p) (A : Action p n) (x : Group p n n)
    (h : Function.Bijective (fun r : ZMod p => r.val • x)) :
    BasisAt (stableValue (d := 0) A x) := by
  exact basis_singleton (v := stableValue A x) (⟨[],trivial,rfl⟩ : StableWord p 0)
    (fun b => Subtype.ext (zero_word hp b)) h

section Low
open CategoryTheory EMSmashDetection EMLetters HomologicalComplex Opposite

/-- In degrees below n the relative chain comparison is zero. Its pullback
is injective since it is an absolute equivalence followed by projection. -/
theorem below (hd : d < n) (x : Group p n d) : x = 0 := by
  let X := K (ZMod p) n
  let F := co (ZMod p) (d : ℤ)
  obtain ⟨m⟩ := modelExists (ZMod p) n
  have h : IsIso (F.map (extN.map m.r).op) := by
    obtain ⟨e,he⟩ := m.equiv
    rw [← he]
    exact coIso _ _ (Ordinary.isoOfEquiv
      (P202.ThomClass.nonnegativeExtendHomotopyEquiv ℤ e) (ZMod p))
  apply inject_pr X d (ZMod p)
  apply (ModuleCat.mono_iff_injective (F.map (extN.map m.r).op)).mp inferInstance
  change (F.map (pr X).op ≫ F.map (extN.map m.r).op) x =
    (F.map (pr X).op ≫ F.map (extN.map m.r).op) 0
  rw [map_zero,← Functor.map_comp,← op_comp,← relπ X,← Category.assoc,← extN.map_comp,
    op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
  let C := dual (extN.obj (rc X)) (ZMod p)
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (d : ℤ))).mp
    inferInstance (F.map (relI X).hom.op x)
  refine (congrArg (F.map (extN.map m.d).op) hz.symm).trans ?_
  apply cycleZero
  apply (valueZero m.d d _).mpr
  intro y
  rw [m.below d hd]
  exact map_zero _

lemma basis_below (hd : d < n) (A : Action p n) (x : Group p n n) (c : Cups p (space p n)) :
    BasisAt (monomialValue (d := d) c A x) := by
  have empty (m : Monomial p n d) : False := by
    obtain ⟨l,hne,_,_,he⟩ := m
    cases l with
    | nil => contradiction
    | cons w l =>
      simp only [total,List.map_cons,List.sum_cons,degree] at he
      omega
  refine ⟨annihilated,fun a b _ => Finsupp.ext fun i => (empty i).elim, fun y => ⟨0,?_⟩⟩
  exact (below hd _).trans (below hd y).symm
end Low

theorem basis_through_n {ι : Family.{0}} (hr : Represents ι) (hp : 2 ≤ p) (hn : 0 < n)
    (hd : d ≤ n) (A : Action p n) (c : Cups p (space p n)) :
    BasisAt (monomialValue (d := d) c A (ι (ZMod p) n)) := by
  let : NeZero p := ⟨by omega⟩
  rcases hd.eq_or_lt with rfl|h
  · exact monomials_of_stable hp hn c A _ (fundamental_basis hp A _ (fundamental_bijective hr p _ hn))
  exact basis_below h _ _ _

section Beta
open BocksteinSpec (Sequence Formula Op)
open OrdinarySpec (red)
open UniversalCyclicBase (bockstein_injective)

variable {ι : Family.{0}} (hr : Represents ι)
include hr

theorem bockstein_nonzero (hp : 2 ≤ p) (hn : 0 < n)
    {s : Sequence (ZMod p) (ZMod (p^2)) (ZMod p)}
    {δ : Op (red (K (ZMod p) n)) (ZMod p) (ZMod p) n ((n+1 : ℕ) : ℤ)}
    (hd : Formula s _ _ _ δ) : δ (ι (ZMod p) n) ≠ 0 := by
  let : NeZero p := ⟨by omega⟩
  let : Fact (1 < p) := ⟨hp⟩
  intro hz
  have eq := (bockstein_injective hr hn hd) (hz.trans (map_zero δ).symm)
  apply (one_ne_zero : (1 : ZMod p) ≠ 0)
  apply (fundamental_bijective hr p n hn).1
  simp [eq]

theorem beta_generator (hp : 2 < p) (hn : 0 < n)
    (P : Powers.{0} p) {B : Beta.{0} p} (hb : IsBeta B) :
    act (powers P B n (by omega)) (ι (ZMod p) n) [0] ≠ 0 := by
  obtain ⟨s,_,_,hd⟩ := hb
  have h := bockstein_nonzero hr (by omega : 2 ≤ p) hn (hd (space p n) n)
  have move {i j : ℕ} (e : i = j) (x : Group p n i) (hx : x ≠ 0) :
      ProductSpec.regrade e x ≠ 0 := by subst j; exact hx
  rw [UniversalOddIndependence.eval_zero]
  exact move _ _ h

end Beta

/-- The cyclic bar comparison gives a single period detecting degree two. -/
lemma degree_two_bound (p : ℕ) [NeZero p] : Nonempty (Group p 1 2 ↪ ZMod p) := by
  obtain ⟨C⟩ := UniversalCyclicBase.Transport.comparison_exists p _ (OddPower.cups_spec p _)
  exact ⟨⟨C.coord 2, C.coord_inj 2⟩⟩

/-- The counit is injective in degree n+2, even at the endpoint n = 1. -/
lemma successor_bound [NeZero p] (hn : 0 < n) : Nonempty (Group p n (n+1) ↪ ZMod p) := by
  induction n, hn using Nat.le_induction with
  | base => exact degree_two_bound p
  | succ n hn ih =>
    obtain ⟨b⟩ := ih
    obtain ⟨e,_⟩ := EMNormalization.susp_exists (EMLetters.cells (ZMod p) n) (ZMod p) (n+1)
    have hi := ((Counit.range (ZMod p) (Linearize.spectrum (ZMod p)) n hn).2.2.2
      (ZMod p) (n+2)).2 (by omega)
    exact ⟨⟨_,b.injective.comp (e.symm.injective.comp hi)⟩⟩

lemma basis_successor {α : Type} (hp : Nat.Prime p) (hn : 0 < n)
    {v : α → Group p n (n+1)} (a : α) (ha : ∀ b, b = a) (h : v a ≠ 0) :
    BasisAt v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := successor_bound (p := p) hn
  apply basis_singleton a ha
  have inj {G : Type} [AddCommGroup G] (ht : ∀ z : G, p • z = 0) (y : G) (hy : y ≠ 0) :
      Function.Injective (fun r : ZMod p => r.val • y) := by
    let : Module (ZMod p) G := AddCommMonoid.zmodModule ht
    intro r s he
    have eq : (r.val : ZMod p) • y = (s.val : ZMod p) • y := by
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]; exact he
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at eq
    by_contra hne
    apply hy
    have hzero : (r - s) • y = 0 := by rw [sub_smul,eq,sub_self]
    calc
      y = (r-s)⁻¹ • ((r-s) • y) := (inv_smul_smul₀ (sub_ne_zero.mpr hne) y).symm
      _ = 0 := by rw [hzero,smul_zero]
  exact UniversalOddStep.finite_transfer _ e (inj annihilated (v a) h) e.injective

def firstLetter (p : ℕ) : ℕ := if p = 2 then 1 else 0

lemma weight_one (hp : 2 ≤ p) {w : Word} (ha : admissible p w) (hw : weight p w = 1) :
    w = [firstLetter p] := by
  cases w with
  | nil => simp [weight] at hw
  | cons i w =>
    rw [weight] at hw
    have h : i = firstLetter p ∧ weight p w = 0 := by
      unfold firstLetter
      unfold shift at hw
      split
      · subst p
        have hi : i ≠ 0 := by intro e; subst i; simp [admissible] at ha
        simp only [ite_true] at hw
        omega
      · rename_i he
        rw [ite_eq_right he] at hw
        split at hw
        · omega
        · have := Nat.mul_le_mul_left (2*i) (by omega : 1 ≤ p-1)
          omega
    rw [show w = [] from zero_word hp ⟨w,ha.2,h.2⟩,h.1]

def firstWord (_hp : 2 ≤ p) : StableWord p 1 :=
  ⟨[firstLetter p],by
    by_cases h : p = 2 <;> simp [firstLetter,h,admissible,follows,weight,shift]⟩

lemma first_stable (hp : Nat.Prime p) (hn : 0 < n) (A : Action p n) (x : Group p n n)
    (h : act A x [firstLetter p] ≠ 0) : BasisAt (stableValue (d := 1) A x) := by
  apply basis_successor hp hn (firstWord hp.two_le)
  · exact fun b => Subtype.ext (weight_one hp.two_le b.property.1 b.property.2)
  · have move {i j : ℕ} (e : i = j) (z : Group p n i) (hz : z ≠ 0) :
        ProductSpec.regrade e z ≠ 0 := by subst j; exact hz
    exact move _ _ h

/-- At odd primes the degree-one operation is β. When n = 1 the
fundamental class has odd degree, so its square contributes no monomial. -/
theorem odd_successor {ι : Family.{0}} (hr : Represents ι)
    (hp : Nat.Prime p) (ho : 2 < p) (hn : 0 < n)
    (P : Powers.{0} p) {B : Beta.{0} p} (hb : IsBeta B)
    (c : Cups p (space p n)) :
    BasisAt (monomialValue (d := n+1) c (powers P B n (by omega)) (ι (ZMod p) n)) := by
  have hj : 1 < n ∨ 1 = n ∧ Odd n := by
    rcases (show 1 ≤ n from hn).eq_or_lt with rfl|h
    · exact Or.inr ⟨rfl, odd_one⟩
    exact Or.inl h
  apply (UniversalOddStep.stable_iff ho hj c _ _).mp
  apply first_stable hp hn
  rw [show firstLetter p = 0 by simp [firstLetter, show p ≠ 2 by omega]]
  exact beta_generator hr ho hn P hb

section ModTwo
open FirstSquare (seq4 beta formula)
open PowerLiftSpec (k)
open JointGeometry.Spectra.Specs (BasedSpace)
open SmashSpec (pt)

/-- In degree one the top square is also the mod-four Bockstein. -/
lemma cup_one (X : BasedSpace.{0}) (x : H X k 1)
    {c : Cups 2 (pt X)} (hc : IsCup c) : c 1 1 x x = beta 1 X x := by
  exact (UniversalSquareStep.square_top Steenrod.squares hc x).symm.trans
    (FirstSquare.comparison Steenrod.squares 1 X x).symm

theorem square_successor {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n)
    (S : SteenrodSpec.Squares) {c : Cups 2 (space 2 n)} (hc : IsCup c) :
    BasisAt (monomialValue (d := n+1) c (squares S n) (ι k n)) := by
  have h := bockstein_nonzero hr (p := 2) le_rfl hn (s := seq4) (formula n (K k n))
  by_cases h1 : n = 1
  · subst n
    let m : Monomial 2 1 2 := UniversalCyclicBase.squareIndex (by decide)
    apply basis_successor Nat.prime_two (by decide : 0 < 1) m
      (fun b => (UniversalCyclicBase.unique_index 2 2).elim b m)
    change c 1 1 (ι k 1) (ι k 1) ≠ 0
    rw [cup_one _ _ hc]
    exact h
  · apply monomials_of_stable le_rfl (by omega)
    apply first_stable Nat.prime_two hn
    rw [FirstSquare.comparison S] at h
    change FirstSquare.sq S n (K k n) (ι k n) ≠ 0
    exact h
end ModTwo

/-- Complete a level with the same cochain cup product in every degree. -/
lemma free_of_high {ι : Family.{0}} (hr : Represents ι) (hp : 2 ≤ p) (hn : 0 < n)
    (A : Action p n)
    (next : ∀ c : Cups p (space p n), IsCup c →
      BasisAt (monomialValue (d := n+1) c A (ι (ZMod p) n)))
    (high : ∀ d, n+1 < d → ∀ c : Cups p (space p n), IsCup c →
      BasisAt (monomialValue (d := d) c A (ι (ZMod p) n))) :
    Free A (ι (ZMod p) n) := by
  let c := OddPower.cups p (space p n)
  have hc : IsCup c := OddPower.cups_spec p _
  refine ⟨c,hc,fun d => ?_⟩
  rcases lt_trichotomy d (n+1) with hd|rfl|hd
  · exact basis_through_n hr hp hn (Nat.le_of_lt_succ hd) A c
  · exact next c hc
  · exact high d hd c hc

/-- Induct on the level, starting with the cyclic group. At each step
the input to the higher-degree theorem is the full preceding basis. -/
theorem bases_by_induction {ι : Family.{0}} (hr : Represents ι) (hp : 2 ≤ p)
    (A : ∀ m, Action p m)
    (next : ∀ m, 0 < m → ∀ c : Cups p (space p m), IsCup c →
      BasisAt (monomialValue (d := m+1) c (A m) (ι (ZMod p) m)))
    (base : ∀ d, 2 < d → ∀ c : Cups p (space p 1), IsCup c →
      BasisAt (monomialValue (d := d) c (A 1) (ι (ZMod p) 1)))
    (step : ∀ m, 0 < m → Free (A m) (ι (ZMod p) m) →
      ∀ d, m+1+1 < d → ∀ c : Cups p (space p (m+1)), IsCup c →
      BasisAt (monomialValue (d := d) c (A (m+1)) (ι (ZMod p) (m+1))))
    (n : ℕ) (hn : 0 < n) :
    Free (A n) (ι (ZMod p) n) ∧ StableBasis (A n) (ι (ZMod p) n) := by
  suffices hf : Free (A n) (ι (ZMod p) n) from ⟨hf, stable_of_free hp hf⟩
  induction n, hn using Nat.le_induction with
  | base => exact free_of_high hr hp (by decide : 0 < 1) _ (next 1 (by decide)) base
  | succ m hm ih =>
    exact free_of_high hr hp (Nat.succ_pos m) _ (next _ (Nat.succ_pos m)) (step m hm ih)

/-- The ordered nonconstant monomials give unique mod-p expansions.
In the stable range these are precisely the admissible operation words
evaluated on the universal class, with the rightmost letter applied first. -/
theorem calculation : UniversalHomologySpec.calculation := by
  intro ι hr n hn
  obtain ⟨cyclicTwo,cyclicOdd⟩ := UniversalCyclicBase.cyclicBasis ι hr
  constructor
  · intro S
    exact bases_by_induction hr le_rfl (squares S)
      (fun _ hm _ hc => square_successor hr hm S hc)
      (cyclicTwo S) (UniversalSquareStep.squareStep ι hr S) n hn
  · intro p hp ho P B hP hB
    have h : 2 < p := by obtain ⟨k,hk⟩ := ho; have := hp.two_le; omega
    exact bases_by_induction hr hp.two_le (fun m => powers P B m (by omega))
      (fun _ hm c _ => odd_successor hr hp h hm P hB c)
      (cyclicOdd p hp ho P B hP hB) (UniversalOddStep.oddStep ι hr p hp ho P B hP hB) n hn

section Absolute
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.CohomologyPairs (relativeToAbsolute)
open OddProductTests (Star inc cupGrading cupAlgebra forgetClass)
open UniversalOddIndependence (wordProd letterStar monomial_star)
attribute [local instance] cupGrading cupAlgebra
set_option backward.defeqAttrib.useBackward true

abbrev Absolute (p n d : ℕ) :=
  P202Specs.CupProduct.H (ZMod p) (space p n).space d

/-- In ordinary cohomology the empty product gives the degree-zero
basis. Products of positive-degree generators are taken in the natural
graded singular cohomology ring with field coefficients. -/
def UnitalBasis (A : Action p n) (x : Group p n n) : Prop :=
  Function.Bijective (fun r : ZMod p => r • (GradedMonoid.GOne.one : Absolute p n 0)) ∧
    ∃ e : ScalarSpec.Comparison.{0,0} (ZMod p), ∀ d, 0 < d →
      ∃ v : Monomial p n d → Absolute p n d,
        (∀ m, inc p (space p n).space d (v m) = wordProd (letterStar e A x) m.val) ∧
        Function.Bijective (Finsupp.linearCombination (ZMod p) v)

variable [Fact p.Prime]

/-- The component formula for H₀ and the field universal coefficient
isomorphism identify H⁰ with the field. Its ring unit is nonzero. -/
lemma unit_basis (hn : 0 < n) :
    Function.Bijective (fun r : ZMod p => r • (GradedMonoid.GOne.one : Absolute p n 0)) := by
  let X := (space p n).space
  haveI : PathConnectedSpace X := (Counit.connectedK (ZMod p) n hn).1
  let e₀ := (Classical.choice (P202.SingularDegreeZero.degreeZero (ZMod p) (ZMod p) X)).trans
    (Finsupp.uniqueLinearEquiv (ZMod p) (ZMod p) (ZerothHomotopy.mk (K (ZMod p) n).point))
  let C := ordinaryComplex (ZMod p) (ZMod p) X
  let ev := P202Specs.UniversalCoefficients.evaluation (ZMod p) (ZMod p) C 0
  let e := LinearEquiv.ofBijective ev (P202.UniversalCoefficients.evaluation_bijective (ZMod p) C 0)
  let u : Absolute p n 0 ≃ₗ[ZMod p] ZMod p :=
    e.trans ((LinearEquiv.arrowCongr e₀ (LinearEquiv.refl (ZMod p) (ZMod p))).trans
      (LinearMap.ringLmapEquivSelf (ZMod p) (ZMod p) (ZMod p)))
  haveI : Nontrivial (Absolute p n 0) := u.toEquiv.nontrivial
  haveI : Nontrivial (Star p X) :=
    (DirectSum.of_injective (β := P202Specs.CupProduct.H (ZMod p) X) 0).nontrivial
  apply P202.Cohomology.RealProjectiveRing.generatorOfNonzero u
  intro hz
  apply (one_ne_zero : (1 : Star p X) ≠ 0)
  change inc p X 0 (GradedMonoid.GOne.one : Absolute p n 0) = 0
  rw [hz, map_zero]

/-- The projection off the basepoint is split, and restriction to the
basepoint lands in zero in every positive degree. -/
lemma forget_bijective (e : ScalarSpec.Comparison.{0,0} (ZMod p)) (hd : 0 < d) :
    Function.Bijective (forgetClass e (space p n) d) := by
  let P := space p n
  refine ⟨((e.abs P.space).coh d).injective.comp
    (EMLetters.inject_pr (K (ZMod p) n) d (ZMod p)), ?_⟩
  haveI : TotallyDisconnectedSpace P.sub := by
    refine ⟨fun _ _ _ a _ b _ => Subtype.ext ?_⟩
    exact (show a.val = (K (ZMod p) n).point from a.property).trans
      (show b.val = (K (ZMod p) n).point from b.property).symm
  have van (y : P202Specs.CupProduct.H (ZMod p) P.sub d) : y = 0 := by
    haveI := ModuleCat.subsingleton_of_isZero
      (P202.SingularDegreeZero.totallyDisconnectedHomology (ZMod p) (ZMod p) P.sub d (by omega))
    apply (P202.UniversalCoefficients.evaluation_bijective (ZMod p)
      (ordinaryComplex (ZMod p) (ZMod p) P.sub) (d : ℤ)).1
    exact Subsingleton.elim _ _
  have les := (P202.ChainLES.exactness _
    (P202.CohomologyPairs.short_exact (ZMod p) (ZMod p) P)).1 (d : ℤ)
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (les.exact 0 (by decide))
  intro y
  obtain ⟨z,hz⟩ := (ex y).mp (van _)
  let u := (e.rel P).coh d
  refine ⟨u.symm z, ((e.quotient P d).2.2 (u.symm z)).trans ?_⟩
  change homologyMap (relativeToAbsolute (ZMod p) (ZMod p) P) d (u (u.symm z)) = y
  rw [u.apply_symm_apply]
  exact hz

theorem unital_of_free (hn : 0 < n) {A : Action p n} {x : Group p n n}
    (hf : Free A x) : UnitalBasis A x := by
  obtain ⟨c,hc,hb⟩ := hf
  obtain ⟨e,_⟩ := ProductsCoefficients.scalarComparison.{0,0} OrdinaryProducts.comparison (ZMod p)
  refine ⟨unit_basis hn, e, fun d hd => ?_⟩
  let f := forgetClass e (space p n) d
  let v := monomialValue (d := d) c A x
  refine ⟨f ∘ v, fun m => monomial_star e hc m, ?_⟩
  convert (forget_bijective (n := n) e hd).comp (hb d).2 using 1
  funext a
  change Finsupp.linearCombination (ZMod p) (f ∘ v) a =
    f (a.sum fun i r => r.val • v i)
  simp only [Finsupp.linearCombination_apply, Function.comp_apply, Finsupp.sum, map_sum, map_nsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end Absolute

/-- Specialize to a simultaneous choice of universal classes and actual
operations. The classes have the spectrum suspension normalization. -/
theorem ordinary_calculation :
    ∃ ι : Family.{0}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧
      (∀ n, 0 < n → UnitalBasis (squares Steenrod.squares n) (ι (ZMod 2) n)) ∧
      ∀ p : ℕ, p.Prime → (ho : Odd p) →
        ∃ (P : Powers.{0} p) (B : Beta.{0} p), Laws P ∧ IsBeta B ∧
          ∀ n, 0 < n → UnitalBasis
            (powers P B n (by rintro rfl; obtain ⟨k,hk⟩ := ho; omega)) (ι (ZMod p) n) := by
  obtain ⟨ι,h₀,hr,_,hs,_⟩ := EMRepresent.classification.{0}
  refine ⟨ι,h₀,hr,hs,fun n hn => unital_of_free hn ((calculation ι hr n hn).1 Steenrod.squares).1,?_⟩
  intro p hp ho
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := OddPower.reducedPowers.{0} p hp ho
  obtain ⟨s,hi,hq,B,hb,_⟩ := OddPower.bockstein.{0} p hp ho
  have hB : IsBeta B := ⟨s,hi,hq,hb⟩
  exact ⟨P,B,hP,hB,fun n hn => unital_of_free hn ((calculation ι hr n hn).2 p hp ho P B hP hB).1⟩

end IndexGeometry.TOP05.UniversalHomology
