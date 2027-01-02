import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPowerBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismConvergence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismE2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismTransgression
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.BitIndices
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_13
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalSquareStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresentNormalization

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Bockstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Counit
import Mathlib.Algebra.Module.ZMod

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
open UniversalHomologySpec OddPowerSpec EMRepresentSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {p n d j : ℕ}

lemma strict_of_weight_lt (hp : 2 ≤ p) (w : Word) (h : weight p w < n) :
    strict p n w := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    rw [weight] at h
    refine ⟨?_,ih (by omega)⟩
    have hi : (if p = 2 then i else 2*i) ≤ shift p i := by
      unfold shift
      split
      · exact le_rfl
      split
      · subst i; decide
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

def single (hp : 2 ≤ p) (hj : j < n) (w : StableWord p j) : Monomial p n (n+j) :=
  ⟨[w.val], by simp, by
    simpa only [List.mem_singleton, forall_eq] using
      And.intro w.property.1 (strict_of_weight_lt hp w.val (by rw [w.property.2]; exact hj)),
    by simp, by simp [total, degree, w.property.2]⟩

lemma single_bijective (hp : 2 ≤ p) (hj : j < n) : Function.Bijective (single hp hj) := by
  constructor
  · intro x y h
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1
  · rintro ⟨l,hne,ha,ho,hd⟩
    cases l with
    | nil => contradiction
    | cons w l =>
      cases l with
      | nil =>
        have hw : weight p w = j := by simpa [total,degree] using hd
        exact ⟨⟨w,(ha w (by simp)).1,hw⟩,Subtype.ext rfl⟩
      | cons v l =>
        simp only [total,List.map_cons,List.sum_cons,degree] at hd
        omega

lemma regrade_trans {m k : ℕ} (a : m = k) (b : k = d) (x : Group p n m) :
    ProductSpec.regrade b (ProductSpec.regrade a x) = ProductSpec.regrade (a.trans b) x := by
  subst k d; rfl

lemma single_value (hp : 2 ≤ p) (hj : j < n) (c : Cups p (space p n))
    (A : Action p n) (x : Group p n n) (w : StableWord p j) :
    monomialValue c A x (single hp hj w) = stableValue A x w := by
  unfold monomialValue single stableValue
  dsimp only [product]
  exact regrade_trans _ _ _

theorem stable_of_free (hp : 2 ≤ p) {A : Action p n} {x : Group p n n}
    (h : Free A x) : StableBasis A x := by
  obtain ⟨c,_,hc⟩ := h
  intro j hj
  obtain ⟨ht,hb⟩ := hc (n+j)
  let e := Equiv.ofBijective _ (single_bijective hp hj)
  refine ⟨ht,?_⟩
  have hcomp := hb.comp (Finsupp.equivCongrLeft (M := ZMod p) e).bijective
  convert hcomp using 1
  funext a
  change _ = Finsupp.sum (Finsupp.equivMapDomain e a) (fun m r => r.val • monomialValue c A x m)
  rw [Finsupp.sum_equivMapDomain]
  simp only [e,Equiv.ofBijective_apply,single_value]


open CategoryTheory
lemma annihilated (x : Group p n d) : p • x = 0 := by
  let C := Chains.homCochains (Chains.integralChains (space p n)) (ZMod p)
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (d : ℤ))).mp inferInstance x
  rw [← map_nsmul]
  suffices p • a = 0 by rw [this,map_zero]
  apply (ModuleCat.mono_iff_injective (C.iCycles (d : ℤ))).mp inferInstance
  rw [map_nsmul,map_zero]
  apply LinearMap.ext
  intro t
  change p • (show _ →ₗ[ℤ] ZMod p from C.iCycles (d : ℤ) a) t = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma monomials_of_stable (hp : 2 ≤ p) (hj : j < n) (c : Cups p (space p n))
    (A : Action p n) (x : Group p n n) (h : BasisAt (stableValue (d := j) A x)) :
    BasisAt (monomialValue (d := n+j) c A x) := by
  let e := Equiv.ofBijective _ (single_bijective hp hj)
  have eq (m : Monomial p n (n+j)) :
      stableValue A x (e.symm m) = monomialValue c A x m := by
    rw [← single_value hp hj c]
    exact congrArg (monomialValue c A x) (e.apply_symm_apply m)
  refine ⟨annihilated,?_⟩
  convert h.2.comp (Finsupp.equivCongrLeft (M := ZMod p) e.symm).bijective using 1
  funext a
  change _ = Finsupp.sum (Finsupp.equivMapDomain e.symm a) (fun w r => r.val • stableValue A x w)
  rw [Finsupp.sum_equivMapDomain]
  simp only [eq]

/-- Prepend the square of top degree on the level n space. -/
def topWord (n : ℕ) (w : Word) := degree 2 n w :: w

def tower (n : ℕ) (w : Word) : ℕ → Word
  | 0 => w
  | k+1 => topWord n (tower n w k)

lemma strict_raise {w : Word} (h : strict 2 n w) : strict 2 (n+1) w := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    simp only [strict, ite_true] at h ⊢
    exact ⟨by omega,ih h.2⟩

lemma top_not_strict (w : Word) : ¬ strict 2 n (topWord n w) := by
  simp [topWord,strict,degree]

lemma top_at_next (hn : 0 < n) {w : Word} (ha : admissible 2 w)
    (hs : strict 2 (n+1) w) :
    admissible 2 (topWord n w) ∧ strict 2 (n+1) (topWord n w) := by
  have hne : degree 2 n w ≠ 0 := by unfold degree; omega
  simp only [topWord,admissible,ite_eq_right hne,strict,ite_true]
  refine ⟨⟨?_,ha⟩,by unfold degree; omega,hs⟩
  cases w with
  | nil => trivial
  | cons i w =>
    have hi : i ≠ 0 := by intro h; subst i; simp [admissible] at ha
    simp only [follows,ite_eq_right hi,degree,weight,shift,ite_true]
    simp only [strict,ite_true] at hs
    omega

lemma strict_tail {i : ℕ} {w : Word} (ha : admissible 2 (i::w))
    (hi : i < n + weight 2 w) : strict 2 n (i::w) := by
  induction w generalizing i with
  | nil => exact ⟨hi, trivial⟩
  | cons j w ih =>
    have hj : j ≠ 0 := by
      intro h; subst j; simp [admissible] at ha
    have hiz : i ≠ 0 := by intro h; subst i; simp [admissible] at ha
    rw [admissible, ite_eq_right hiz,follows, ite_eq_right hj] at ha
    simp only [weight,shift,ite_true] at hi
    exact ⟨hi,ih ha.2 (by omega)⟩

abbrev Generator (n : ℕ) := { w : Word // admissible 2 w ∧ strict 2 n w }

def nextGenerator (hn : 0 < n) (wk : Generator n × ℕ) : Generator (n+1) :=
  ⟨tower n wk.1.val wk.2, by
    obtain ⟨⟨w,ha,hs⟩,k⟩ := wk
    change admissible 2 (tower n w k) ∧ strict 2 (n+1) (tower n w k)
    induction k with
    | zero => exact ⟨ha,strict_raise hs⟩
    | succ k ih => exact top_at_next hn ih.1 ih.2⟩

lemma tower_unique {u v : Word} (hu : strict 2 n u) (hv : strict 2 n v)
    {a b : ℕ} (he : tower n u a = tower n v b) : u = v ∧ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨he,rfl⟩
    | succ b => exact (top_not_strict (n := n) (tower n v b) (he ▸ hu : strict 2 n (tower n v (b+1)))).elim
  | succ a ih =>
    cases b with
    | zero =>
      change topWord n (tower n u a) = v at he
      subst v; exact (top_not_strict _ hv).elim
    | succ b =>
      obtain ⟨h,h'⟩ := ih (List.cons.inj he).2
      exact ⟨h, congrArg Nat.succ h'⟩

theorem next_bijective (hn : 0 < n) : Function.Bijective (nextGenerator hn) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩ h
    have e := tower_unique (a := a) (b := b) u.property.2 v.property.2 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext e.1) e.2
  · rintro ⟨w,ha,hs⟩
    suffices ∃ u : Generator n, ∃ k, tower n u.val k = w by
      obtain ⟨u,k,he⟩ := this
      exact ⟨(u,k),Subtype.ext he⟩
    induction w with
    | nil => exact ⟨⟨[],ha,trivial⟩,0,rfl⟩
    | cons i w ih =>
      by_cases hi : i < n + weight 2 w
      · exact ⟨⟨_,ha,strict_tail ha hi⟩,0,rfl⟩
      rw [strict, ite_eq_left rfl] at hs
      obtain ⟨u,k,hk⟩ := ih ha.2 hs.2
      refine ⟨u,k+1,?_⟩
      rw [tower,hk,topWord,degree,show n + weight 2 w = i by omega]

lemma top_square (S : SteenrodSpec.Squares) (x : Group 2 n n) (w : Word) :
    let d := degree 2 n w
    let M := (S.M.rel (space 2 n)).coh
    let F := fun i : ℕ => UniversalSquaresSpec.forget (space 2 n) i
    let y := F d (M d (act (squares S n) x w))
    F (d+d) (M ((d+d : ℕ) : ℤ)
      (ProductSpec.regrade (show degree 2 n (topWord n w) = d+d by
        simp only [d,topWord,degree,weight,shift,ite_true]; omega)
        (act (squares S n) x (topWord n w)))) =
    JointGeometry.Homology.Specs.cup (ZMod 2) (space 2 n).space d d y y := by
  intro d M F y
  unfold topWord
  rw [act,regrade_trans]
  have e (z : Group 2 n (degree 2 n w + shift 2 (degree 2 n w)))
      (h : degree 2 n w + shift 2 (degree 2 n w) = d+d) :
      ProductSpec.regrade h z = z := rfl
  rw [e]
  unfold squares
  dsimp only [M]
  rw [AddEquiv.apply_symm_apply]
  exact (S.consistent.2.2.2.1 (space 2 n) d d _).symm.trans
    (S.laws.absolute_top _ d y)
open JointGeometry.Spectra.Specs (BasedMap mapLoop mapLoop_transAt mapLoop_homotopic)
open EMNormalization (letter letter_cube letter_eq raw desc)
open Linearize (characteristic detecting fundamental orientedCube)

section Bottom
variable {ι : Family.{0}} (hr : Represents ι)
include hr

/-- A map between representing spaces acts additively on spherical restrictions. -/
lemma spherical_action {A B : Type} [AddCommGroup A] [AddCommGroup B] (k : ℕ) (f : BasedMap (K A (k+1)) (K B (k+1))) :
    ∃ g : A →+ B, ∀ a : A,
      pullH (letter (k+1) a) B (k+1) (ev ι f) = raw hr _ (k+1) (g a) := by
  let h := (Linearize.sphere_groups B k).1
  let g := fun a : A => detecting h ⟦mapLoop f (characteristic a (k+1))⟧
  have add : ∀ a b, g (a+b) = g a + g b := by
    intro a b
    have ht := Quotient.exact (Linearize.fundamental_trans (0 : Fin (k+1)) a b)
    have he := mapLoop_homotopic f ht
    rw [mapLoop_transAt] at he
    exact (congrArg (detecting h) (Quotient.sound he)).trans
      (Linearize.detecting_pi h 0 _ _)
  refine ⟨AddMonoidHom.mk' g add,fun a => ?_⟩
  change _ = ev ι (letter (k+1) (g a))
  unfold ev
  rw [← EMNormalization.pull_comp]
  obtain ⟨e,he,_⟩ := hr B (k+1) _ (Linearize.sphere_cells (k+1))
  refine (he _).symm.trans ((congrArg e (desc ?_)).trans (he _))
  change GenLoop.Homotopic (mapLoop f (mapLoop (letter _ a) (orientedCube _))) _
  rw [letter_cube,letter_cube]
  exact Quotient.exact ((detecting h).symm_apply_apply
    ⟦mapLoop f (characteristic a (k+1))⟧).symm

theorem fundamental_bijective (p n : ℕ) [NeZero p] (hn : 0 < n) :
    Function.Bijective (fun r : ZMod p => r.val • ι (ZMod p) n) := by
  cases n with
  | zero => contradiction
  | succ k =>
    have scalar (r a : ZMod p) :
        pullH (letter (k+1) a) (ZMod p) (k+1) (r.val • ι (ZMod p) (k+1)) =
        raw hr _ (k+1) (r*a) := by
      have eq : r*a = r.val • a := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val]
      rw [map_nsmul,eq,map_nsmul]
      rfl
    constructor
    · intro r s he
      have hh := congrArg (pullH (letter (k+1) (1 : ZMod p)) (ZMod p) (k+1)) he
      dsimp only at hh
      rw [scalar,scalar,mul_one,mul_one] at hh
      exact (raw hr _ _).injective hh
    · intro x
      obtain ⟨e,he,_⟩ := hr (ZMod p) (k+1) _ (EMLetters.cells (ZMod p) (k+1))
      obtain ⟨⟨f⟩,rfl⟩ := e.surjective x
      change ∃ r : ZMod p, r.val • ι (ZMod p) (k+1) = e (CofiberSpec.cls f)
      rw [he]
      obtain ⟨g,hg⟩ := spherical_action hr k f
      refine ⟨g 1,EMLetters.detect (ZMod p) (ZMod p) (k+1) _ _ ?_⟩
      intro a j hj
      rw [letter_eq hj,scalar,hg]
      have eq : g a = g 1 * a := by
        calc
          g a = g (a.val • (1 : ZMod p)) := by rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
          _ = g 1 * a := by rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
      rw [eq]
end Bottom

open PowerLiftSpec (k)
open JointGeometry.Spectra.Specs (BasedSpace suspension)
open SmashSpec (pt pointed)
open CupSquaresSpec (localRed project)
open FirstSquare (reflection_inj loc_inj suspended_eq)
set_option backward.defeqAttrib.useBackward true

lemma fundamental_eq {ι κ : Family.{0}} (hι : Represents ι) (hκ : Represents κ)
    (hn : 0 < n) : ι k n = κ k n := by
  obtain ⟨r,hr⟩ := (fundamental_bijective hκ 2 n hn).2 (ι k n)
  have h : r = 0 ∨ r = 1 := by exact (by decide : ∀ a : k, a = 0 ∨ a = 1) r
  rcases h with h|h
  · subst r
    have e : (0 : k) = 1 := (fundamental_bijective hι 2 n hn).1 (by
      simpa [ZMod.val_one 2] using hr)
    exact (zero_ne_one e).elim
  · subst r
    simpa [ZMod.val_one 2] using hr.symm

lemma fundamental_susp {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n) :
    Suspended (ι k n) (pullH (sigma k (Linearize.spectrum k) n) k (n+1) (ι k (n+1))) := by
  obtain ⟨κ,_,hκ,_,hs,_⟩ := EMRepresent.classification.{0}
  rw [fundamental_eq hr hκ hn, fundamental_eq hr hκ (Nat.succ_pos n)]
  exact (hs k _ n).1

variable (S : SteenrodSpec.Squares) {X Y : BasedSpace.{0}}

def square (i d : ℕ) (X : BasedSpace.{0}) (x : H X k d) : H X k (d+i) :=
  ((S.M.rel (pt X)).coh ((d+i : ℕ) : ℤ)).symm
    (S.relative (pt X) d i ((S.M.rel (pt X)).coh d x))

lemma square_nat (i : ℕ) (f : BasedMap X Y) (x : H Y k d) :
    pullH f k (d+i) (square S i d Y x) = square S i d X (pullH f k d x) := by
  have nat (a : ℕ) (z : H Y k a) :
      (S.M.rel (pt X)).coh a (pullH f k a z) =
      (JointGeometry.Homology.Specs.relativeCohomologyFunctor k a).map (pointed f).op
        ((S.M.rel (pt Y)).coh a z) := (S.M.pair (pointed f) a).2.2 z
  apply ((S.M.rel (pt X)).coh ((d+i : ℕ) : ℤ)).injective
  rw [nat]
  unfold square
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,nat,S.laws.relative_natural]

lemma local_square (i : ℕ) (x : H X k d) :
    localRed S.M X ((d+i : ℕ) : ℤ) (square S i d X x) =
      S.reduced X.space d i (localRed S.M X d x) := by
  change project X _ ((S.M.rel (pt X)).coh _ (square S i d X x)) = _
  unfold square
  rw [AddEquiv.apply_symm_apply]
  exact (S.consistent.2.2.2.2 X d i _).symm

open JointGeometry.SpaceCofibers.Specs (pullback)
open JointGeometry.Homology.Specs (reducedHC)

lemma reflect_regrade {a b : ℕ} (h : a = b) (r : BasedMap X X) (x : H X k a) :
    pullback k b r (localRed S.M X b (ProductSpec.regrade h x)) =
    JointGeometry.Cartan.Specs.regrade (fun t => reducedHC k X.space t) h
      (pullback k a r (localRed S.M X a x)) := by
  subst b; rfl

lemma square_susp (i : ℕ) (hx : Nonempty (Spaces.basedCells X))
    {x : H X k d} {y : H (suspension X) k (d+1)} (hs : Suspended x y) :
    Suspended (square S i d X x)
      (ProductSpec.regrade (show (d+1)+i = (d+i)+1 by omega)
        (square S i (d+1) (suspension X) y)) := by
  obtain ⟨p,q,h,r,e,hp,hq,hr,cal,comm⟩ := S.cone X hx
  obtain ⟨u,hu⟩ := EMNormalization.susp_exists hx k (d+i)
  have ht := hu (square S i d X x)
  suffices u (square S i d X x) = ProductSpec.regrade
      (show (d+1)+i = (d+i)+1 by omega) (square S i (d+1) (suspension X) y) by
    rwa [← this]
  apply loc_inj S _ ((d+i)+1)
  apply reflection_inj r hr
  have a := (cal d).2.2 x y (suspended_eq p q h hp hq hs)
  have b := (cal ((d+i : ℕ) : ℤ)).2.2 _ _ (suspended_eq p q h hp hq ht)
  refine b.symm.trans ?_
  rw [local_square,reflect_regrade,local_square]
  have c := comm d i (localRed S.M X d x)
  rw [a] at c
  let V := fun t : ℤ => (reducedHC k (suspension X).space t : Type)
  have inv {l m : ℕ} (h : l = m) (z : V l) :
      JointGeometry.Cartan.Specs.regrade V h.symm
        (JointGeometry.Cartan.Specs.regrade V h z) = z := by subst m; rfl
  exact (inv (show (d+i)+1 = d+1+i by omega) _).symm.trans
    (congrArg (JointGeometry.Cartan.Specs.regrade V (show d+1+i = d+i+1 by omega))
      (c.symm.trans (S.laws.reduced_natural (TopCat.ofHom r.hom) (d+1) i _)))

abbrev transition (n d : ℕ) :=
  pullH (sigma k (Linearize.spectrum k) n) k d

def Related {a b : ℕ} (x : Group 2 n a) (y : Group 2 (n+1) b) : Prop :=
  ∃ h : b = a+1, Suspended x (transition n (a+1) (ProductSpec.regrade h y))

lemma Related.cast {a b a' b' : ℕ} {x : Group 2 n a} {y : Group 2 (n+1) b}
    (h : Related x y) (ha : a = a') (hb : b = b') :
    Related (ProductSpec.regrade ha x) (ProductSpec.regrade hb y) := by
  subst a' b'; exact h

lemma Related.sq {a b : ℕ} {x : Group 2 n a} {y : Group 2 (n+1) b}
    (h : Related x y) (i : ℕ) :
    Related (squares S n i a x) (squares S (n+1) i b y) := by
  obtain ⟨rfl,hs⟩ := h
  let e : a+1+i = a+i+1 := by omega
  refine ⟨e,?_⟩
  have hcast {l m : ℕ} (he : l = m) (z : Group 2 (n+1) l) :
      transition n m (ProductSpec.regrade he z) = ProductSpec.regrade he (transition n l z) := by
    subst m; rfl
  rw [hcast]
  change Suspended (square S i a _ x)
    (ProductSpec.regrade e (pullH _ k _ (square S i (a+1) _ y)))
  rw [square_nat]
  exact square_susp S i (EMLetters.cells k n) hs

theorem related_word {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n) (w : Word) :
    Related (act (squares S n) (ι k n) w)
      (act (squares S (n+1)) (ι k (n+1)) w) := by
  induction w with
  | nil => exact ⟨rfl, fundamental_susp hr hn⟩
  | cons i w ih =>
    rw [act,act]
    exact (Related.sq S ih i).cast _ _

open private relativeCocycleValue_injective from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
open JointGeometry.Cartan

lemma square_top {c : Cups 2 (pt X)} (hc : IsCup c) (x : H X k d) :
    square S d d X x = c d d x x := by
  let P := pt X
  obtain ⟨a,rfl⟩ := Bockstein.reps (OrdinarySpec.red X) k d x
  obtain ⟨b,hb,hclass⟩ := hc d d a a
  obtain ⟨a',ha',va⟩ := FirstSquare.value S P d a
  obtain ⟨b',hb',vb⟩ := FirstSquare.value S P (d+d) b
  obtain ⟨z,hz,he⟩ := S.laws.relative_top P d a'
  have eq : b' = z := by
    apply relativeCocycleValue_injective P (P202.CohomologyPairs.short_exact k k P) (d+d)
    rw [hz]
    apply (Finsupp.basisSingleOne : Module.Basis _ k
      (P202Specs.SingularChains.Chains k P.space (d+d))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,vb,P202.CupProduct.cup_single,one_mul,va,va]
    change ProductSpec.rVal P k (d+d) b = _ at hb
    rw [hb,RelativeLaws.cup_single]
    rfl
  apply ((S.M.rel P).coh ((d+d : ℕ) : ℤ)).injective
  unfold square
  rw [AddEquiv.apply_symm_apply,← hclass,hb',eq,← he,ha']

lemma tower_step {c : Cups 2 (space 2 n)} (hc : IsCup c) (x : Group 2 n n)
    (w : Word) (r : ℕ) :
    let v := tower n w r
    let a := degree 2 n v
    let y := act (squares S n) x v
    ProductSpec.regrade (show degree 2 n (tower n w (r+1)) = a+a by
      simp only [tower,topWord,a,v,degree,weight,shift,ite_true]; omega)
      (act (squares S n) x (tower n w (r+1))) = c a a y y := by
  intro v a y
  simp only [tower,topWord,act,regrade_trans]
  exact square_top S hc y


lemma weight_zero {w : Word} (ha : admissible 2 w) (h : weight 2 w = 0) : w = [] := by
  cases w with
  | nil => rfl
  | cons i w =>
    simp only [weight,shift,ite_true] at h
    have : i = 0 := by omega
    subst i; simp [admissible] at ha

lemma edge_strict (w : StableWord 2 n) (h : w.val ≠ [n]) : strict 2 n w.val := by
  obtain ⟨l,ha,hw⟩ := w
  change l ≠ [n] at h
  cases l with
  | nil => trivial
  | cons i w =>
    apply strict_tail ha
    simp only [weight,shift,ite_true] at hw
    by_contra! he
    have hi : i = n := by omega
    have ew := weight_zero ha.2 (by omega)
    exact h (by rw [hi,ew])

def edge (w : StableWord 2 n) : Monomial 2 n (n+n) :=
  if h : w.val = [n] then
    ⟨[[],[]],by simp [total,degree,weight,ordered,admissible,strict]⟩
  else
    ⟨[w.val],by simp, by
      simpa only [List.mem_singleton, forall_eq] using
        And.intro w.property.1 (edge_strict w h),
      by simp, by simp [total,degree,w.property.2]⟩

lemma edge_bijective (hn : 0 < n) : Function.Bijective (edge (n := n)) := by
  constructor
  · intro u v h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    unfold edge at e
    split at e <;> split at e <;> simp_all
  · rintro ⟨l,hnil,ha,_,hd⟩
    cases l with
    | nil => contradiction
    | cons w l =>
      cases l with
      | nil =>
        have hw : weight 2 w = n := by simpa [total,degree] using hd
        have hne : w ≠ [n] := by
          rintro rfl
          have hs := (ha [n] (by simp)).2
          simp [strict,weight] at hs
        refine ⟨⟨w,(ha w (by simp)).1,hw⟩,Subtype.ext ?_⟩
        simp [edge,hne]
      | cons v l =>
        simp only [total,List.map_cons,List.sum_cons,degree] at hd
        have hw := weight_zero (ha w (by simp)).1 (by omega)
        have hv := weight_zero (ha v (by simp)).1 (by omega)
        cases l with
        | cons u l => simp only [List.map_cons,List.sum_cons,degree] at hd; omega
        | nil =>
          subst w v
          refine ⟨⟨[n],by simp [admissible,hn.ne',follows,weight,shift]⟩,Subtype.ext ?_⟩
          simp [edge]

lemma edge_value (x : Group 2 n n) {c : Cups 2 (space 2 n)} (hc : IsCup c)
    (w : StableWord 2 n) :
    monomialValue c (squares S n) x (edge w) = stableValue (squares S n) x w := by
  unfold edge
  split
  next h =>
    obtain ⟨l,ha,hw⟩ := w
    change l = [n] at h
    subst l
    change c n n x x = _
    unfold stableValue
    dsimp only
    rw [act,regrade_trans]
    exact (square_top S hc x).symm
  next h =>
    unfold monomialValue stableValue
    dsimp only [product]
    exact regrade_trans _ _ _

lemma edge_basis (hn : 0 < n) {x : Group 2 n n} (hf : Free (squares S n) x) :
    BasisAt (stableValue (d := n) (squares S n) x) := by
  obtain ⟨c,hc,hb⟩ := hf
  let e := Equiv.ofBijective _ (edge_bijective hn)
  refine ⟨annihilated,?_⟩
  convert (hb (n+n)).2.comp (Finsupp.equivCongrLeft (M := k) e).bijective using 1
  funext a
  change _ = Finsupp.sum (Finsupp.equivMapDomain e a) (fun m r =>
    r.val • monomialValue c (squares S n) x m)
  rw [Finsupp.sum_equivMapDomain]
  simp only [e,Equiv.ofBijective_apply,edge_value S x hc]

theorem stable_step {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n)
    (hf : Free (squares S n) (ι k n)) (hj : j ≤ n) :
    BasisAt (stableValue (d := j) (squares S (n+1)) (ι k (n+1))) := by
  obtain ⟨e,he⟩ := EMNormalization.susp_exists (EMLetters.cells k n) k (n+j)
  let f := transition n (n+1+j)
  have hinj : Function.Injective f :=
    ((Counit.range k (Linearize.spectrum k) n hn).2.2.2 k (n+1+j)).2 (by omega)
  let l := stableValue (d := j) (squares S n) (ι k n)
  let u := stableValue (d := j) (squares S (n+1)) (ι k (n+1))
  let a : n+1+j = n+j+1 := by omega
  have move {b c : ℕ} (h : b = c) :
      ∃ t : H (suspension (K k n)) k b ≃+ H (suspension (K k n)) k c,
      ∀ z : Group 2 (n+1) b, t (transition n b z) =
        transition n c (ProductSpec.regrade h z) := by
    subst c
    exact ⟨AddEquiv.refl _,fun _ => rfl⟩
  obtain ⟨t,ht⟩ := move a
  have val (w : StableWord 2 j) : t (f (u w)) = e (l w) := by
    have h : Related (l w) (u w) := (related_word S hr hn w.val).cast
      (congrArg (n + ·) w.property.2) (congrArg (n+1 + ·) w.property.2)
    obtain ⟨_,hs⟩ := h
    exact (ht _).trans (EMNormalization.suspended_unique hs (he _))
  have hl : BasisAt l := by
    rcases hj.eq_or_lt with rfl|h
    · exact edge_basis S hn hf
    · exact stable_of_free le_rfl hf j h
  let g := fun b : StableWord 2 j →₀ k => b.sum fun w r => r.val • u w
  have bij : Function.Bijective ((t ∘ f) ∘ g) := by
    convert e.bijective.comp hl.2 using 1
    funext b
    change t (f (b.sum fun w r => r.val • u w)) = e (b.sum fun w r => r.val • l w)
    simp only [Finsupp.sum,map_sum,map_nsmul,val]
  refine ⟨annihilated,fun _ _ h => bij.1 (congrArg (t ∘ f) h),?_⟩
  intro y
  obtain ⟨b,hb⟩ := bij.2 (t (f y))
  exact ⟨b,hinj (t.injective hb)⟩

theorem counit_range {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n)
    (hf : Free (squares S n) (ι k n)) (hd : n+1 ≤ d) (h : d ≤ 2*n+1)
    (c : Cups 2 (space 2 (n+1))) :
    BasisAt (monomialValue (d := d) c (squares S (n+1)) (ι k (n+1))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  exact monomials_of_stable le_rfl (by omega) c _ _ (stable_step S hr hn hf (by omega))


/-- Retain the degree when comparing the two associations of a product. -/
abbrev Graded (n : ℕ) := Σ d : ℕ, Group 2 n d

def pack {a : ℕ} (x : Group 2 n a) : Graded n := ⟨a,x⟩

lemma pack_move {a b : ℕ} (e : a = b) (x : Group 2 n a) :
    pack (ProductSpec.regrade e x) = pack x := by subst b; rfl

variable {c : Cups 2 (space 2 n)}

def mul (c : Cups 2 (space 2 n)) (x y : Graded n) : Graded n :=
  pack (c x.1 y.1 x.2 y.2)

lemma mul_assoc (hc : IsCup c) (x y z : Graded n) :
    mul c (mul c x y) z = mul c x (mul c y z) := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  obtain ⟨d,z⟩ := z
  let P := space 2 n
  obtain ⟨u,rfl⟩ := Bockstein.reps (OrdinarySpec.red (K k n)) k a x
  obtain ⟨v,rfl⟩ := Bockstein.reps (OrdinarySpec.red (K k n)) k b y
  obtain ⟨w,rfl⟩ := Bockstein.reps (OrdinarySpec.red (K k n)) k d z
  obtain ⟨uv,huv,euv⟩ := hc a b u v
  obtain ⟨vw,hvw,evw⟩ := hc b d v w
  obtain ⟨l,hl,el⟩ := hc (a+b) d uv w
  obtain ⟨r,hr,er⟩ := hc a (b+d) u vw
  let m := LinearMap.mul ℤ k
  have compare {i j : ℕ} (e : i = j)
      (s : (ProductSpec.RC P k).cycles (i : ℤ)) (t : (ProductSpec.RC P k).cycles (j : ℤ))
      (h : RelativeLaws.move e (ProductSpec.rVal P k i s) = ProductSpec.rVal P k j t) :
      pack (ProductSpec.rClass P k i s) = pack (ProductSpec.rClass P k j t) := by
    subst j
    suffices s = t by subst t; rfl
    apply (ModuleCat.mono_iff_injective ((ProductSpec.RC P k).iCycles (i : ℤ))).mp inferInstance
    apply LinearMap.ext
    intro q
    obtain ⟨y,rfl⟩ := (RelativeLaws.coordinates P i).1 q
    exact DFunLike.congr_fun h y
  dsimp only [mul,pack]
  rw [← euv,← evw,← el,← er]
  refine compare (Nat.add_assoc a b d) l r ?_
  rw [hl,hr,huv,hvw]
  have aux {i j t : ℕ} (e : i+j=t) (f : ProductSpec.Co P.space i k)
      (g : ProductSpec.Co P.space j k) :
      RelativeLaws.move e (ProductSpec.cup m rfl f g) = ProductSpec.cup m e f g := by
    subst t; rfl
  rw [aux]
  exact OrdinaryProducts.cupAssoc P.space k k k k k k m m m m
    (fun a b c => _root_.mul_assoc a b c) a b d _ _ _

def block (c : Cups 2 (space 2 n)) (x : Group 2 n n) (l : List Word) : Graded n :=
  pack (UniversalHomologySpec.product c (squares S n) x l)

lemma block_single (x : Group 2 n n) (w : Word) :
    block S c x [w] = pack (act (squares S n) x w) := by
  unfold block
  rw [UniversalHomologySpec.product,pack_move]

lemma block_cons (x : Group 2 n n) (w : Word) {l : List Word} (hl : l ≠ []) :
    block S c x (w::l) = mul c (pack (act (squares S n) x w)) (block S c x l) := by
  cases l with
  | nil => contradiction
  | cons => rfl

lemma block_append (hc : IsCup c) (x : Group 2 n n) {l r : List Word}
    (hl : l ≠ []) (hr : r ≠ []) :
    block S c x (l ++ r) = mul c (block S c x l) (block S c x r) := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    rw [List.cons_append,block_cons S x w (by simp [hr])]
    by_cases h : l = []
    · subst l; rw [List.nil_append,block_single]
    rw [block_cons S x w h,ih h,mul_assoc hc]

theorem tower_value (hc : IsCup c) (x : Group 2 n n) (w : Word) (r : ℕ) :
    pack (act (squares S n) x (tower n w r)) =
      block S c x (List.replicate (2^r) w) := by
  induction r with
  | zero => exact (block_single S x w).symm
  | succ r ih =>
    have h := congrArg pack (tower_step S hc x w r)
    rw [pack_move] at h
    have hn : List.replicate (2^r) w ≠ [] := by simp
    rw [pow_succ,mul_two,List.replicate_add,block_append S hc x hn hn,← ih]
    exact h

abbrev TowerIndex (n d : ℕ) :=
  {u : Generator n × ℕ // degree 2 n (tower n u.1.val u.2) = d}

lemma tower_degree (w : Word) (r : ℕ) :
    degree 2 n (tower n w r) = total 2 n (List.replicate (2^r) w) := by
  induction r with
  | zero => simp [tower,total]
  | succ r ih =>
    rw [pow_succ,mul_two,List.replicate_add,total,List.map_append,List.sum_append]
    unfold total at ih
    rw [← ih]
    simp only [tower,topWord,degree,weight,shift,ite_true]
    omega

def fiberMonomial (u : TowerIndex n d) : Monomial 2 n d :=
  ⟨List.replicate (2^u.val.2) u.val.1.val, by simp, by
    intro w hw
    rw [(List.mem_replicate.mp hw).2]
    exact u.val.1.property,
    List.pairwise_replicate.mpr (Or.inr <| Or.inr ⟨rfl,Or.inl rfl⟩),
    (tower_degree _ _).symm.trans u.property⟩

lemma fiber_injective : Function.Injective (fiberMonomial (n := n) (d := d)) := by
  intro u v h
  have eq : List.replicate (2^u.val.2) u.val.1.val =
      List.replicate (2^v.val.2) v.val.1.val := congrArg Subtype.val h
  have hlen := congrArg List.length eq
  simp only [List.length_replicate] at hlen
  have hm : u.val.1.val ∈ List.replicate (2^v.val.2) v.val.1.val := by
    rw [← eq]; simp
  exact Subtype.ext (Prod.ext (Subtype.ext (List.mem_replicate.mp hm).2)
    (Nat.pow_right_injective (by decide : 2 ≤ 2) hlen))

def baseClass (x : Group 2 (n+1) (n+1)) (u : TowerIndex n d) : Group 2 (n+1) (d+1) :=
  ProductSpec.regrade (show degree 2 (n+1) (tower n u.val.1.val u.val.2) = d+1 by
    have h := u.property
    unfold degree at h ⊢
    omega) (act (squares S (n+1)) x (tower n u.val.1.val u.val.2))

lemma fiber_value (hc : IsCup c) (x : Group 2 n n) (u : TowerIndex n d) :
    monomialValue c (squares S n) x (fiberMonomial u) =
    ProductSpec.regrade u.property (act (squares S n) x (tower n u.val.1.val u.val.2)) := by
  have he : Function.Injective (pack (n := n) (a := d)) := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  apply he
  unfold monomialValue
  rw [pack_move,pack_move]
  exact (tower_value S hc x _ _).symm

theorem generators_independent {ι : Family.{0}} (hr : Represents ι) (hn : 0 < n)
    (hf : Free (squares S n) (ι k n)) (d : ℕ) :
    Function.Injective (fun b : TowerIndex n d →₀ k =>
      b.sum fun u r => r.val • baseClass S (ι k (n+1)) u) := by
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨e,he⟩ := EMNormalization.susp_exists (EMLetters.cells k n) k d
  let f := transition n (d+1)
  let l := monomialValue (d := d) c (squares S n) (ι k n)
  let g := baseClass (n := n) (d := d) S (ι k (n+1))
  have rel (u : TowerIndex n d) : f (g u) = e (l (fiberMonomial u)) := by
    unfold l
    rw [fiber_value S hc]
    have h : Related
        (ProductSpec.regrade u.property (act (squares S n) (ι k n) (tower n u.val.1.val u.val.2)))
        (g u) := (related_word S hr hn _).cast _ _
    obtain ⟨_,hs⟩ := h
    exact EMNormalization.suspended_unique hs (he _)
  let emb : TowerIndex n d ↪ Monomial 2 n d := ⟨_,fiber_injective⟩
  intro a b hab
  apply Finsupp.embDomain_injective emb
  apply (hf d).2.1
  apply e.injective
  change (a.sum fun u r => r.val • g u) = (b.sum fun u r => r.val • g u) at hab
  have h := congrArg f hab
  simp only [Finsupp.sum,map_sum,map_nsmul,rel] at h
  simp only [Finsupp.sum_embDomain]
  simp only [Finsupp.sum,map_sum,map_nsmul]
  exact h


namespace Binary

abbrev Letter := Word × ℕ
def before (a b : Letter) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
local instance : Std.Irrefl before := ⟨by intro a; simp [before]⟩
local instance : Std.Antisymm before := ⟨by
  intro a b h g
  rcases h with h|⟨h,h'⟩ <;> rcases g with g|⟨g,g'⟩
  · exact (lt_asymm h g).elim
  · exact (h.ne g.symm).elim
  · exact (g.ne h.symm).elim
  · exact (lt_asymm h' g').elim⟩

def copies (a : Letter) := List.replicate (2^a.2) a.1
def expand (l : List Letter) := l.flatMap copies
def digits (w : Word) (l : List Letter) :=
  (l.filter (fun a => a.1 == w)).map Prod.snd

lemma count_expand (w : Word) (l : List Letter) :
    (expand l).count w = ((digits w l).map (fun r => 2^r)).sum := by
  induction l with
  | nil => simp [expand,digits]
  | cons a l ih =>
    unfold expand digits at *
    by_cases h : a.1 = w <;> simp [copies,List.count_replicate,h] at ih ⊢ <;>
      exact ih

lemma read_digits (w : Word) {l : List Letter} (h : l.Pairwise before) :
    ((expand l).count w).bitIndices = digits w l := by
  rw [count_expand]
  apply Nat.bitIndices_sum_map_two_pow
  rw [List.sortedLT_iff_pairwise,digits,List.pairwise_map,List.pairwise_filter]
  apply h.imp
  intro a b hab ha hb
  simp only [beq_iff_eq] at ha hb
  exact (hab.resolve_left (fun he => he.ne (ha.trans hb.symm))).2

lemma mem_digits (a : Letter) (l : List Letter) :
    a.2 ∈ digits a.1 l ↔ a ∈ l := by
  simp only [digits,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨b,⟨hb,e⟩,f⟩
    rwa [← Prod.ext e f]
  · exact fun h => ⟨a,⟨h,rfl⟩,rfl⟩

lemma unique {l t : List Letter} (hl : l.Pairwise before) (ht : t.Pairwise before)
    (e : expand l = expand t) : l = t := by
  apply hl.eq_of_mem_iff ht
  intro a
  rw [← mem_digits,← mem_digits a t,← read_digits _ hl,← read_digits _ ht,e]

lemma sorted_expand {l : List Letter} (h : l.Pairwise before) :
    (expand l).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_replicate.mpr (.inr le_rfl),h.imp ?_⟩
  intro a b hab x hx y hy
  rw [List.eq_of_mem_replicate hx,List.eq_of_mem_replicate hy]
  exact hab.elim LT.lt.le (fun e => e.1.le)

def encode (l : List Word) := l.dedup.flatMap fun w =>
  (l.count w).bitIndices.map fun i => (w,i)

lemma sorted_encode {l : List Word} (h : l.Pairwise (· ≤ ·)) :
    (encode l).Pairwise before := by
  have hd := (h.sublist (List.dedup_sublist l)).and (List.nodup_dedup l)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    rw [List.pairwise_map]
    exact Nat.bitIndices_sorted.pairwise.imp (fun a => Or.inr ⟨rfl,a⟩)
  · apply hd.imp
    intro w v he x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact Or.inl (lt_of_le_of_ne he.1 he.2)

lemma count_blocks (w : Word) (l u : List Word) :
    (expand (u.flatMap fun v => (l.count v).bitIndices.map fun i => (v,i))).count w =
    u.count w * l.count w := by
  induction u with
  | nil => simp [expand]
  | cons v u ih =>
    have one : (expand ((l.count v).bitIndices.map fun i => (v,i))).count w =
        if v = w then l.count v else 0 := by
      rw [count_expand]
      by_cases h : v = w
      · simp [digits,List.filter_map,Function.comp_def,h]
      · have hn : (v == w) = false := by simp [h]
        simp [digits,List.filter_map,Function.comp_def,h,hn]
    unfold expand at *
    rw [List.flatMap_cons,List.flatMap_append,List.count_append,one,ih,List.count_cons]
    by_cases h : v = w <;> simp [h,add_mul,add_comm]

lemma expand_encode {l : List Word} (h : l.Pairwise (· ≤ ·)) : expand (encode l) = l := by
  apply List.Perm.eq_of_pairwise' (sorted_expand (sorted_encode h)) h
  apply List.perm_iff_count.mpr
  intro w
  rw [encode,count_blocks,(List.nodup_dedup l).count]
  by_cases hw : w ∈ l
  · simp [hw]
  · simp [hw,List.count_eq_zero_of_not_mem hw]


abbrev Simple (n d : ℕ) := {l : List Letter // l ≠ [] ∧
  (∀ a ∈ l, admissible 2 a.1 ∧ strict 2 n a.1) ∧ l.Pairwise before ∧
  total 2 n (expand l) = d}

lemma expand_nonempty {l : List Letter} (h : l ≠ []) : expand l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons => simp [expand,copies]

variable {n d : ℕ}

def flatten (l : Simple n d) : Monomial 2 n d :=
  ⟨expand l.val,expand_nonempty l.property.1,by
    intro w hw
    obtain ⟨a,ha,hwa⟩ := List.mem_flatMap.mp hw
    rw [List.eq_of_mem_replicate hwa]
    exact l.property.2.1 a ha,
    (sorted_expand l.property.2.2.1).imp (fun e =>
      e.lt_or_eq.imp_right (fun h => ⟨h,.inl rfl⟩)),l.property.2.2.2⟩

lemma flatten_bijective : Function.Bijective (flatten (n := n) (d := d)) := by
  constructor
  · intro x y e
    exact Subtype.ext (unique x.property.2.2.1 y.property.2.2.1 (congrArg Subtype.val e))
  · rintro ⟨l,hn,ha,hs,hd⟩
    have h : l.Pairwise (· ≤ ·) := hs.imp (fun e => e.elim LT.lt.le (fun g => g.1.le))
    have eq := expand_encode h
    refine ⟨⟨encode l,?_,?_,sorted_encode h,by rw [eq,hd]⟩,Subtype.ext eq⟩
    · intro e
      rw [e] at eq
      exact hn eq.symm
    · intro a hmem
      obtain ⟨w,hw,hwa⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hwa
      exact ha w (List.mem_dedup.mp hw)

end Binary

namespace Binary

def wordOf (n : ℕ) (a : Letter) := tower n a.1 a.2

lemma letter_degree (a : Letter) :
    degree 2 n (wordOf n a) = total 2 n (copies a) := tower_degree _ _

lemma simple_degree (l : List Letter) :
    total 2 n (l.map (wordOf n)) = total 2 n (expand l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change degree 2 n (wordOf n a) + total 2 n (l.map (wordOf n)) = _
    rw [letter_degree,ih]
    simp only [total,expand,List.flatMap_cons,List.map_append,List.sum_append]

lemma simple_product (hc : IsCup c) (x : Group 2 n n) (l : List Letter) :
    block S c x (l.map (wordOf n)) = block S c x (expand l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he : expand (a::l) = copies a ++ expand l := List.flatMap_cons
    rw [he,List.map_cons]
    by_cases hl : l = []
    · subst l
      rw [List.map_nil,block_single,show expand [] = [] from rfl,List.append_nil]
      exact tower_value S hc x _ _
    rw [block_cons S x _ (by simpa using hl),
      block_append S hc x (by simp [copies]) (expand_nonempty hl),ih]
    exact congrArg (fun z => mul c z (block S c x (expand l))) (tower_value S hc x _ _)

def simpleValue (c : Cups 2 (space 2 n)) (x : Group 2 n n) (l : Simple n d) :
    Group 2 n d :=
  ProductSpec.regrade ((simple_degree l.val).trans l.property.2.2.2)
    (UniversalHomologySpec.product c (squares S n) x (l.val.map (wordOf n)))

lemma simple_eq (hc : IsCup c) (x : Group 2 n n) (l : Simple n d) :
    simpleValue S c x l = monomialValue c (squares S n) x (flatten l) := by
  have he : Function.Injective (pack (n := n) (a := d)) := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  apply he
  unfold simpleValue monomialValue
  rw [pack_move,pack_move]
  exact simple_product S hc x l.val

theorem simple_basis (hc : IsCup c) (x : Group 2 n n)
    (h : BasisAt (monomialValue (d := d) c (squares S n) x)) :
    BasisAt (simpleValue (d := d) S c x) := by
  let e := Equiv.ofBijective _ (flatten_bijective (n := n) (d := d))
  refine ⟨h.1,?_⟩
  convert h.2.comp (Finsupp.equivCongrLeft (M := k) e).bijective using 1
  funext a
  change _ = Finsupp.sum (Finsupp.equivMapDomain e a) (fun m r =>
    r.val • monomialValue c (squares S n) x m)
  rw [Finsupp.sum_equivMapDomain]
  simp only [e,Equiv.ofBijective_apply,simple_eq S hc]

end Binary


namespace Axes
open Borel

abbrev Index (n : ℕ) := Generator n × ℕ

def letter (u : Index n) : Binary.Letter := (u.1.val,u.2)

def key (u : Index n) : Word := Binary.wordOf n (letter u)

def wt (n : ℕ) (u : Index n) : ℕ := degree 2 n (key u)

lemma pos (hn : 0 < n) (u : Index n) : 1 ≤ wt n u := by unfold wt degree; omega

lemma key_inj : Function.Injective (key (n := n)) := by
  intro x y h
  obtain ⟨e,f⟩ := tower_unique (a := x.2) (b := y.2) x.1.property.2 y.1.property.2 h
  exact Prod.ext (Subtype.ext e) f

lemma preimage {α β : Type} (f : α → β) (l : List β)
    (h : ∀ x ∈ l, ∃ a, f a = x) : ∃ m : Multiset α, m.map f = ↑l := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons x l ih =>
    obtain ⟨a,rfl⟩ := h x (by simp)
    obtain ⟨m,hm⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨a ::ₘ m,by rw [Multiset.map_cons,hm]; rfl⟩

lemma row_weight (m : Multiset (Index n)) (l : List Word) (hl : m.map key = ↑l) :
    total 2 (n+1) l = mass (wt n) m := by
  have he := congrArg (fun x : Multiset Word => (x.map (degree 2 (n+1))).sum) hl.symm
  change total 2 (n+1) l = ((m.map key).map (degree 2 (n+1))).sum at he
  rw [he,Multiset.map_map]
  unfold mass
  congr 1
  exact Multiset.map_congr rfl (by intro i _; simp [Function.comp,wt,degree]; omega)

def rowList (n : ℕ) (m : Multiset (Index n)) := (m.map key).sort (· ≤ ·)

lemma row_coe (m : Multiset (Index n)) :
    (↑(rowList n m) : Multiset Word) = m.map key := Multiset.sort_eq _ _

def rowIndex (hn : 0 < n) (hd : 0 < d) (m : Base (wt n) d) :
    Monomial 2 (n+1) d := by
  have hv : total 2 (n+1) (rowList n m.val) = d :=
    (row_weight m.val _ (row_coe _).symm).trans (Int.ofNat_inj.mp m.property.2.symm)
  refine ⟨rowList n m.val,?_,?_,?_,hv⟩
  · intro e
    rw [e] at hv
    exact hd.ne hv
  · intro x hx
    have hy : x ∈ m.val.map key := row_coe m.val ▸ (show x ∈ (↑(rowList n m.val) : Multiset Word) from hx)
    obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp hy
    exact (nextGenerator hn u).property
  · exact (Multiset.pairwise_sort _ _).imp (fun e =>
      e.lt_or_eq.imp_right (fun h => ⟨h,.inl rfl⟩))

lemma row_bijective (hn : 0 < n) (hd : 0 < d) : Function.Bijective (rowIndex hn hd) := by
  constructor
  · intro x y h
    have e : rowList n x.val = rowList n y.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Multiset.map_injective key_inj
    rw [← row_coe,← row_coe,e]
  · rintro ⟨l,_,ha,hs,ht⟩
    have hl : ∀ x ∈ l, ∃ a : Index n, key a = x := by
      intro x hx
      obtain ⟨a,e⟩ := (next_bijective hn).2 ⟨x,ha x hx⟩
      exact ⟨a,congrArg Subtype.val e⟩
    obtain ⟨m,hm⟩ := preimage key l hl
    refine ⟨⟨m,fun a _ => pos hn a,congrArg Nat.cast (ht.symm.trans (row_weight m l hm))⟩,
      Subtype.ext ?_⟩
    change rowList n m = l
    exact (Multiset.coe_eq_coe.mp ((row_coe m).trans hm)).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (hs.imp fun e => e.elim LT.lt.le (fun h => h.1.le))

def tag (u : Index n) : Word ×ₗ ℕ := toLex (letter u)

lemma tag_inj : Function.Injective (tag (n := n)) := by
  intro x y h
  have he : letter x = letter y := congrArg ofLex h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (show (letter x).2 = (letter y).2 from congrArg Prod.snd he)

def colList (n : ℕ) (s : Finset (Index n)) : List Binary.Letter :=
  ((s.val.map tag).sort (· ≤ ·)).map ofLex

lemma col_coe (s : Finset (Index n)) :
    (↑((colList n s).map toLex) : Multiset (Word ×ₗ ℕ)) = s.val.map tag := by
  simp [colList,List.map_map,Function.comp_def]

lemma col_sorted (s : Finset (Index n)) :
    ((colList n s).map toLex).Pairwise (· < ·) := by
  have hn : ((colList n s).map toLex).Nodup := by
    rw [← Multiset.coe_nodup,col_coe]
    exact (Multiset.nodup_map_iff_of_injective tag_inj).mpr s.nodup
  have hl : ((colList n s).map toLex).Pairwise (· ≤ ·) := by
    simp [colList,List.map_map,Function.comp_def]
  exact (hl.and hn).imp (fun e => lt_of_le_of_ne e.1 e.2)

lemma col_weight (s : Finset (Index n)) (l : List Binary.Letter)
    (hl : s.val.map tag = ↑(l.map toLex)) :
    total 2 n (Binary.expand l) = ∑ u ∈ s, wt n u := by
  rw [← Binary.simple_degree]
  let g : Word ×ₗ ℕ → ℕ := fun t => degree 2 n (Binary.wordOf n (ofLex t))
  have e := congrArg (fun m : Multiset (Word ×ₗ ℕ) => (m.map g).sum) hl.symm
  simp only [Multiset.map_map,Multiset.map_coe,List.map_map] at e
  unfold total
  rw [List.map_map]
  exact e

def colIndex (hd : 0 < d) (s : Fiber (wt n) d) : Binary.Simple n d := by
  have hv : total 2 n (Binary.expand (colList n s.val)) = d :=
    (col_weight s.val _ (col_coe _).symm).trans (Int.ofNat_inj.mp s.property.2.symm)
  refine ⟨colList n s.val,?_,?_,?_,hv⟩
  · intro e
    rw [e] at hv
    exact hd.ne hv
  · intro x hx
    have hy : toLex x ∈ s.val.val.map tag := by
      rw [← col_coe]
      exact List.mem_map_of_mem hx
    obtain ⟨u,_,hu⟩ := Multiset.mem_map.mp hy
    have he : letter u = x := congrArg ofLex hu
    rw [← he]
    exact u.1.property
  · exact (List.pairwise_map.mp (col_sorted s.val)).imp (fun e => Prod.Lex.toLex_lt_toLex.mp e)

lemma col_bijective (hn : 0 < n) (hd : 0 < d) :
    Function.Bijective (colIndex (n := n) hd) := by
  constructor
  · intro x y h
    have e : colList n x.val = colList n y.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Finset.val_injective
    apply Multiset.map_injective tag_inj
    rw [← col_coe,← col_coe,e]
  · rintro ⟨l,_,ha,hs,ht⟩
    have hl : ∀ x ∈ l.map toLex, ∃ a : Index n, tag a = x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨(⟨y.1,ha y hy⟩,y.2),rfl⟩
    obtain ⟨m,hm⟩ := preimage tag _ hl
    have hsort : (l.map toLex).Pairwise (· < ·) :=
      List.pairwise_map.mpr (hs.imp (fun e => Prod.Lex.toLex_lt_toLex.mpr e))
    have hnodup : m.Nodup := by
      rw [← Multiset.nodup_map_iff_of_injective tag_inj,hm]
      exact Multiset.coe_nodup.mpr hsort.nodup
    let s : Finset (Index n) := ⟨m,hnodup⟩
    refine ⟨⟨s,fun a _ => pos hn a,congrArg Nat.cast (ht.symm.trans (col_weight s l hm))⟩,
      Subtype.ext ?_⟩
    change colList n s = l
    have eq := (Multiset.coe_eq_coe.mp ((col_coe s).trans hm)).eq_of_pairwise'
      (col_sorted s) hsort
    simpa [List.map_map,Function.comp_def] using congrArg (List.map ofLex) eq

lemma basis_iff {A J T : Type} [AddCommGroup T] {m : ℕ}
    (f : (A →₀ K₂) →+ T) (t : T ≃+ Group 2 m d) (a : A ≃ J)
    (y : J → Group 2 m d) (h : ∀ i, t (f (Finsupp.single i 1)) = y (a i)) :
    Function.Bijective f ↔ BasisAt y := by
  let g := fun b : J →₀ K₂ => b.sum fun j r => r.val • y j
  let u := Finsupp.equivCongrLeft (M := K₂) a
  have he : t ∘ f = g ∘ u := by
    funext b
    change t (f b) = Finsupp.sum (Finsupp.equivMapDomain a b) (fun j r => r.val • y j)
    rw [Finsupp.sum_equivMapDomain]
    have hsum : b = b.sum (fun i r => Finsupp.single i r) := by simp
    conv => lhs; rw [hsum]
    simp only [Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show ∀ t : K₂, t = 0 ∨ t = 1 by decide) (b i) with hi|hi
    · simp [hi]
    · simp [hi,h,ZMod.val_one 2,K₂]
  rw [← Function.Bijective.of_comp_iff' t.bijective,he,
    Function.Bijective.of_comp_iff _ u.bijective]
  exact ⟨fun hg => ⟨annihilated,hg⟩,fun hb => hb.2⟩

open Comparison
attribute [local instance] Comparison.Pages.addE Comparison.Pages.addZ

variable {B : Pages} (e : Evaluation (wt n) B)

theorem fiber_criterion (hn : 0 < n) (hd : 0 < d)
    (t : B.E 0 0 d ≃+ Group 2 n d) (y : Binary.Simple n d → Group 2 n d)
    (h : ∀ s : Fiber (wt n) d, t (e.f 0 0 d (v s.val.val s.val)) = y (colIndex hd s)) :
    Function.Bijective (e.column d) ↔ BasisAt y := by
  apply basis_iff _ t (Equiv.ofBijective _ (col_bijective hn hd)) y
  intro i
  rw [e.column_one]
  exact h i

theorem base_criterion (hn : 0 < n) (hd : 0 < d)
    (t : B.E 0 d 0 ≃+ Group 2 (n+1) d) (y : Monomial 2 (n+1) d → Group 2 (n+1) d)
    (h : ∀ m : Base (wt n) d, t (e.f 0 d 0 (v m.val ∅)) = y (rowIndex hn hd m)) :
    Function.Bijective (e.row d) ↔ BasisAt y := by
  apply basis_iff _ t (Equiv.ofBijective _ (row_bijective hn hd)) y
  intro i
  rw [e.row_one]
  exact h i

lemma origin_bijective (t : B.E 0 0 0 ≃+ K₂)
    (h : t (e.f 0 0 0 (v 0 ∅)) = 1) :
    Function.Bijective (e.column 0) := by
  let u := emptyFiber (wt n)
  have hv : ∀ b : Fiber (wt n) 0 →₀ K₂, t (e.column 0 b) = b u := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,Finsupp.add_apply]
    | single i r =>
      rw [fiber_zero i]
      rcases (show ∀ t : K₂, t = 0 ∨ t = 1 by decide) r with hr|hr
      · simp [hr]
      · rw [hr,e.column_one]
        simpa [emptyFiber,u] using h
  constructor
  · intro a b hab
    ext i
    rw [fiber_zero i]
    exact (hv a).symm.trans ((congrArg t hab).trans (hv b))
  · intro y
    exact ⟨Finsupp.single u (t y),t.injective (by rw [hv,Finsupp.single_eq_same])⟩

lemma column_negative (q : ℤ) (hq : q < 0) : Function.Bijective (e.column q) := by
  have hi : IsEmpty (Fiber (wt n) q) :=
    ⟨fun s => by have := s.property.2; omega⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,(B.outside _ _ _ (.inr hq)).elim _ _⟩⟩

/-- The remaining geometric inputs are convergence, the E₂ product identification,
and evaluation of the transgressive generators on the two axes. -/
theorem basis_from_pages (hn : 0 < n) (hc : Evaluation.Converges B)
    (hs : ∀ p, 0 < p → ∀ q, e.Splits p q)
    (unitIso : B.E 0 0 0 ≃+ K₂) (hu : unitIso (e.f 0 0 0 (v 0 ∅)) = 1)
    (x : ∀ j : ℕ, Binary.Simple n j → Group 2 n j)
    (hx : ∀ j, BasisAt (x j))
    (fiberIso : ∀ j : ℕ, 0 < j → B.E 0 0 j ≃+ Group 2 n j)
    (hfi : ∀ (j : ℕ) (hj : 0 < j) (s : Fiber (wt n) j),
      fiberIso j hj (e.f 0 0 j (v s.val.val s.val)) = x j (colIndex hj s))
    (hd : 0 < d) (y : Monomial 2 (n+1) d → Group 2 (n+1) d)
    (baseIso : B.E 0 d 0 ≃+ Group 2 (n+1) d)
    (hba : ∀ m : Base (wt n) d, baseIso (e.f 0 d 0 (v m.val ∅)) = y (rowIndex hn hd m)) :
    BasisAt y := by
  apply (base_criterion e hn hd baseIso y hba).mp
  apply e.polynomial hc _ hs
  intro q
  rcases lt_trichotomy q 0 with hq|hq|hq
  · exact column_negative e q hq
  · subst q; exact origin_bijective e unitIso hu
  · lift q to ℕ using hq.le
    have hj : 0 < q := by omega
    exact (fiber_criterion e hn hj (fiberIso q hj) (x q) (hfi q hj)).mpr (hx q)

end Axes

namespace Finiteness

lemma words (d : ℕ) : {w : Word | admissible 2 w ∧ weight 2 w ≤ d}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton ([] : Word)).subset
    rintro (_ | ⟨i,w⟩) ⟨ha,hw⟩
    · exact rfl
    have hi : i ≠ 0 := by
      intro h
      simp [admissible,h] at ha
    simp only [weight, shift, ite_true] at hw
    omega
  | succ d ih =>
    apply ((Set.finite_singleton ([] : Word)).union
      (((Set.finite_Iic (d+1)).prod ih).image fun t => t.1 :: t.2)).subset
    rintro (_ | ⟨i,w⟩) ⟨ha,hw⟩
    · exact Or.inl rfl
    have hi : i ≠ 0 := by
      intro h
      simp [admissible,h] at ha
    simp only [weight, shift, ite_true] at hw
    exact Or.inr ⟨(i,w),⟨show i ≤ d+1 by omega,ha.2,show weight 2 w ≤ d by omega⟩,rfl⟩

lemma lists (hn : 0 < n) (d : ℕ) :
    {l : List Word | (∀ w ∈ l, admissible 2 w) ∧ total 2 n l ≤ d}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton ([] : List Word)).subset
    rintro (_ | ⟨w,l⟩) ⟨_,hw⟩
    · exact rfl
    simp only [total,List.map_cons,List.sum_cons,degree] at hw
    omega
  | succ d ih =>
    apply ((Set.finite_singleton ([] : List Word)).union
      (((words (d+1)).prod ih).image fun t => t.1 :: t.2)).subset
    rintro (_ | ⟨w,l⟩) ⟨ha,hw⟩
    · exact Or.inl rfl
    change degree 2 n w + total 2 n l ≤ d+1 at hw
    unfold degree at hw
    exact Or.inr ⟨(w,l),⟨⟨ha w (by simp),show weight 2 w ≤ d+1 by omega⟩,
      fun a h => ha a (List.mem_cons_of_mem _ h),show total 2 n l ≤ d by omega⟩,rfl⟩

lemma monomials (hn : 0 < n) (d : ℕ) : Finite (Monomial 2 n d) := by
  apply Set.Finite.to_subtype
  apply (lists hn d).subset
  exact fun _ h => ⟨fun w hw => (h.2.1 w hw).1,h.2.2.2.le⟩

lemma finite_group (hn : 0 < n) {A : Action 2 n} {x : Group 2 n n}
    (h : Free A x) (d : ℕ) : Finite (Group 2 n d) := by
  obtain ⟨c,_,hc⟩ := h
  let _ := monomials hn d
  have : Finite (Monomial 2 n d →₀ ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Finite.of_surjective _ (hc d).2.2

end Finiteness
end IndexGeometry.TOP05.UniversalSquareStep

namespace IndexGeometry.TOP05.UniversalSquareStep.Assembly
open UniversalHomologySpec EMRepresentSpec OddPowerSpec
open Borel Prisms
open Prisms.E2 (base Identification)
open scoped Classical
attribute [local instance] Comparison.Pages.addE Comparison.Pages.addZ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n m d j : ℕ}

section Formula
variable {I : Type} [DecidableEq I] {w : I → ℕ} {Y : I → Co (base n)}
  {e : Evaluation w (Prisms.total (base n) false).pages}

lemma graded_inj {p q : ℤ} {x y : Page (base n) p q}
    (h : (⟨p,q,x⟩ : Prisms.Graded (base n)) = ⟨p,q,y⟩) : x = y := by
  cases h
  rfl

lemma col_formula (f : Formula w Y e) {q : ℤ} (s : Fiber w q) (l : List I)
    (hl : (l : Multiset I) = s.val.val) :
    (⟨0,q,e.f 0 0 q (v s.val.val s.val)⟩ : Prisms.Graded (base n)) =
      (l.map (fun a => letters w Y (.inl a))).foldr mul₂ (unit₂ (base n)) := by
  have h := f 0 q s (emptyBase w) (l.map Sum.inl) (by
    simp [emptyBase,← hl])
  simpa only [emptyBase,add_zero,List.map_map,Function.comp_def] using h

lemma row_formula (f : Formula w Y e) {p : ℤ} (m : Base w p) (l : List I)
    (hl : (l : Multiset I) = m.val) :
    (⟨p,0,e.f 0 p 0 (v m.val ∅)⟩ : Prisms.Graded (base n)) =
      (l.map (fun a => letters w Y (.inr a))).foldr mul₂ (unit₂ (base n)) := by
  have h := f p 0 (emptyFiber w) m (l.map Sum.inr) (by
    simp [emptyFiber,← hl])
  simpa [emptyFiber,List.map_map,Function.comp_def] using h

lemma unit_value (f : Formula w Y e) :
    e.f 0 0 0 (v 0 ∅) = one₂ (base n) :=
  graded_inj (row_formula f (emptyBase w) [] rfl)

lemma fold_append (L : Laws (base n)) (x y : List (Prisms.Graded (base n))) :
    (x ++ y).foldr mul₂ (unit₂ (base n)) =
      mul₂ (x.foldr mul₂ (unit₂ (base n))) (y.foldr mul₂ (unit₂ (base n))) := by
  induction x with
  | nil => exact (L.units _).1.symm
  | cons a l ih => simp only [List.cons_append,List.foldr_cons,ih,L.assoc]

lemma joined (L : Laws (base n)) (f : Formula w Y e) {p q : ℤ}
    (s : Fiber w q) (m : Base w p) :
    (⟨p,q,e.f 0 p q (v (s.val.val + m.val) s.val)⟩ : Prisms.Graded (base n)) =
      mul₂ ⟨0,q,e.f 0 0 q (v s.val.val s.val)⟩ ⟨p,0,e.f 0 p 0 (v m.val ∅)⟩ := by
  rw [col_formula f s s.val.val.toList (Multiset.coe_toList _),
    row_formula f m m.val.toList (Multiset.coe_toList _)]
  have h := f p q s m (s.val.val.toList.map Sum.inl ++ m.val.toList.map Sum.inr) (by
    rw [← Multiset.coe_add,← Multiset.map_coe,← Multiset.map_coe,Multiset.coe_toList,Multiset.coe_toList])
  simpa only [List.map_append,List.map_map,Function.comp_def,fold_append L] using h

lemma basis_of_map {J T : Type} [AddCommGroup T] (g : (J →₀ ZMod 2) →+ T)
    (hg : Function.Bijective g) (z : J → T) (he : ∀ j, g (Finsupp.single j 1) = z j) :
    E2.Basis z := by
  suffices (fun a : J →₀ ZMod 2 => a.sum fun i r => r.val • z i) = g by
    unfold E2.Basis
    rw [this]
    exact hg
  funext a
  have hsum : a = a.sum (fun i r => Finsupp.single i r) := by simp
  conv => rhs; rw [hsum]
  simp only [Finsupp.sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (a i) with hi|hi
  · simp [hi]
  · simp [hi,ZMod.val_one 2,he]

lemma splits (L : Laws (base n)) (f : Formula w Y e) (T : Identification n)
    (p : ℤ) (hp : 0 < p) (q : ℤ) (hq : Function.Bijective (e.column q)) : e.Splits p q := by
  let z : Fiber w q → Page (base n) 0 q := fun s => e.f 0 0 q (v s.val.val s.val)
  have hz : E2.Basis z := basis_of_map (e.column q) hq z (fun s => e.column_one s)
  obtain ⟨t,ht⟩ := T.mixed p hp q z hz
  refine ⟨t,fun s m => ?_⟩
  apply t.eq_symm_apply.mp
  exact graded_inj ((joined L f s m).trans (ht s _))
end Formula

open Axes
abbrev Send (n m : ℕ) := ∀ i : ℕ, 0 < i → Group 2 m i → Prisms.Graded (base n)

lemma send_move (g : Send n m) {a d : ℕ} (e : a = d) (hd : 0 < d) (x : Group 2 m a) :
    g d hd (ProductSpec.regrade e x) = g a (by omega) x := by subst d; rfl

lemma total_pos (hm : 0 < m) {l : List Word} (h : l ≠ []) : 0 < UniversalHomologySpec.total 2 m l := by
  cases l with
  | nil => contradiction
  | cons w l => simp only [UniversalHomologySpec.total,List.map_cons,List.sum_cons,degree]; omega

lemma deg_pos (hm : 0 < m) (w : Word) : 0 < degree 2 m w := by unfold degree; omega

lemma product_formula (L : Laws (base n)) (hm : 0 < m)
    (A : Action 2 m) (x : Group 2 m m) (c : Cups 2 (space 2 m)) (g : Send n m)
    (h : ∀ i j hi hj u v, mul₂ (g i hi u) (g j hj v) = g (i+j) (by omega) (c i j u v))
    (l : List Word) (hl : l ≠ []) :
    (l.map (fun w => g _ (deg_pos hm w) (act A x w))).foldr mul₂ (unit₂ (base n)) =
      g _ (total_pos hm hl) (UniversalHomologySpec.product c A x l) := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    cases l with
    | nil =>
      rw [UniversalHomologySpec.product,send_move g]
      exact (L.units _).2
    | cons t l =>
      rw [List.map_cons,List.foldr_cons,ih (by simp),h,UniversalHomologySpec.product]
      rfl

lemma enumerate {α β : Type} (k : α → β) (hk : Function.Injective k) (m : Multiset α)
    (l : List β) (hl : (l : Multiset β) = m.map k) :
    ∃ a : List α, (a : Multiset α) = m ∧ a.map k = l := by
  have h : ∀ b ∈ l, ∃ a, k a = b := by
    intro b hb
    have hm : b ∈ m.map k := hl ▸ (show b ∈ (l : Multiset β) from hb)
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hm
    exact ⟨a,rfl⟩
  suffices ∃ a : List α, a.map k = l by
    obtain ⟨a,ha⟩ := this
    exact ⟨a,Multiset.map_injective hk (by rw [Multiset.map_coe,ha,hl]),ha⟩
  clear hl
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons b l ih =>
    obtain ⟨a,rfl⟩ := h b (by simp)
    obtain ⟨t,ht⟩ := ih fun c hc => h c (by simp [hc])
    exact ⟨a::t,by rw [List.map_cons,ht]⟩

lemma fold_axis (L : Laws (base n)) (hm : 0 < m)
    (A : Action 2 m) (x : Group 2 m m) (c : Cups 2 (space 2 m)) (g : Send n m)
    (h : ∀ i j hi hj u v, mul₂ (g i hi u) (g j hj v) = g (i+j) (by omega) (c i j u v))
    (f : Index n → Prisms.Graded (base n)) (hf : ∀ a, f a = g _ (deg_pos hm (key a)) (act A x (key a)))
    (l : List (Index n)) (t : List Word) (ht : l.map key = t)
    (hd : 0 < d) (he : UniversalHomologySpec.total 2 m t = d) :
    (l.map f).foldr mul₂ (unit₂ (base n)) =
      g d hd (ProductSpec.regrade he (UniversalHomologySpec.product c A x t)) := by
  have hn : t ≠ [] := by intro ht0; rw [ht0] at he; exact hd.ne he
  rw [send_move g,← product_formula L hm A x c g h t hn,← ht,List.map_map]
  rw [show f = (fun a => g _ (deg_pos hm (key a)) (act A x (key a))) from funext hf]
  rfl

def onRow (T : Identification n) : Send n (n+1) :=
  fun j hj x => ⟨j,0,(T.row j hj).symm x⟩

def onColumn (T : Identification n) : Send n n :=
  fun j hj x => ⟨0,j,(T.column j hj).symm x⟩

section
variable (L : Laws (base n)) (T : Identification n) {Y : Index n → Co (base n)}
  {e : Evaluation (wt n) (Prisms.total (base n) false).pages} (f : Formula (wt n) Y e)
  (hn : 0 < n)
include L f in
lemma row_eq (hd : 0 < d) (A : Action 2 (n+1)) (x : Group 2 (n+1) (n+1))
    {c : Cups 2 (space 2 (n+1))} (hc : IsCup c)
    (hv : ∀ a, letters (wt n) Y (.inr a) =
      onRow T _ (deg_pos (Nat.succ_pos n) (key a)) (act A x (key a)))
    (m : Base (wt n) d) :
    T.row d hd (e.f 0 d 0 (v m.val ∅)) = monomialValue c A x (rowIndex hn hd m) := by
  let t := rowIndex hn hd m
  obtain ⟨l,hl,ht⟩ := enumerate key key_inj m.val t.val (row_coe m.val)
  apply (T.row d hd).eq_symm_apply.mp
  apply graded_inj
  rw [row_formula f m l hl]
  exact fold_axis L (Nat.succ_pos n) A x c (onRow T) (T.row_mul c hc)
    _ hv l t.val ht hd t.property.2.2.2

lemma col_words (s : Finset (Index n)) :
    (↑((colList n s).map (Binary.wordOf n)) : Multiset Word) = s.val.map key := by
  have h := congrArg (Multiset.map (fun t => Binary.wordOf n (ofLex t))) (col_coe s)
  simp only [Multiset.map_coe,List.map_map,Multiset.map_map,Function.comp_def] at h
  exact h

include L f in
lemma col_eq (hd : 0 < d) (S : SteenrodSpec.Squares) (x : Group 2 n n)
    {c : Cups 2 (space 2 n)} (hc : IsCup c)
    (hv : ∀ a, letters (wt n) Y (.inl a) =
      onColumn T _ (deg_pos hn (key a)) (act (squares S n) x (key a)))
    (s : Fiber (wt n) d) :
    T.column d hd (e.f 0 0 d (v s.val.val s.val)) = Binary.simpleValue S c x (colIndex hd s) := by
  let t := colIndex hd s
  obtain ⟨l,hl,ht⟩ := enumerate key key_inj s.val.val (t.val.map (Binary.wordOf n)) (col_words s.val)
  apply (T.column d hd).eq_symm_apply.mp
  apply graded_inj
  rw [col_formula f s l hl]
  exact fold_axis L hn (squares S n) x c (onColumn T) (T.column_mul c hc)
    _ hv l _ ht hd ((Binary.simple_degree t.val).trans t.property.2.2.2)
end

section Edge
open CategoryTheory HomologicalComplex
open JointGeometry.Spectra.Specs (BasedSpace)
open P202Specs.RelativeSingularChains (projection)
open ProductSpec (rVal rClass hPull RC)
open OrdinarySpec (sing)
open E2.Singular (forget)

lemma forget_injective (X : BasedSpace.{0}) (i : ℕ) :
    Function.Injective (hPull (forget X) (ZMod 2) (i+1)) := by
  intro a c e
  have h := congrArg (E2.Singular.toClass (absPair X.space) i) e
  rw [E2.Singular.toClass_pull,E2.Singular.toClass_pull] at h
  change E2.Singular.pull (ContinuousMap.id X.space) (ZMod 2) (i+1)
      (E2.Singular.toClass (SmashSpec.pt X) i a) =
    E2.Singular.pull (ContinuousMap.id X.space) (ZMod 2) (i+1)
      (E2.Singular.toClass (SmashSpec.pt X) i c) at h
  rw [E2.Singular.pull_id,E2.Singular.pull_id] at h
  exact (E2.Singular.toClass_bij X i).1 h

lemma abs_back_injective (X : TopCat.{0}) (i : ℕ) :
    Function.Injective (BocksteinSpec.back (projection sing (absPair X)) (ZMod 2) i) := by
  let π := projection sing (absPair X)
  have : IsIso π := OddBoundary.absIso X
  apply Function.LeftInverse.injective (g := BocksteinSpec.back (inv π) (ZMod 2) i)
  intro x
  change (BocksteinSpec.back π (ZMod 2) i ≫ BocksteinSpec.back (inv π) (ZMod 2) i) x = x
  unfold BocksteinSpec.back
  rw [← homologyMap_comp,← Functor.map_comp,← op_comp,IsIso.inv_hom_id]
  simp

lemma vertical_eq {i : ℕ} {h : E2.SpectrumProof} {Y : Co (base n)}
    {y : Group 2 n (i+1)} (hr : E2.Restricted h Y y)
    (a : E2.Rel n (i+1)) (w : ProductSpec.Co (K (ZMod 2) n).space i (ZMod 2))
    (hw : ∀ s : P202Specs.SingularChains.Simplex (K (ZMod 2) n).space (i+1),
      Y 0 (i+1) (E2.vertical h s) =
        (rVal _ _ (i+1) a + ProductSpec.d w) (Finsupp.single s 1)) :
    y = rClass _ _ (i+1) a := by
  let X := K (ZMod 2) n
  obtain ⟨b,hb,hv⟩ := hr
  rw [← E2.Singular.forget_back X] at hb
  apply forget_injective X i
  rw [← abs_back_injective X.space (i+1) hb,RelativeLaws.rClass_pull]
  apply sub_eq_zero.mp
  refine (map_sub (rClass (absPair X.space) (ZMod 2) (i+1)) b
    (cyclesMap (ProductSpec.relPull (forget X) (ZMod 2)) ((i+1 : ℕ) : ℤ) a)).symm.trans ?_
  apply RelativeLaws.relative_primitive _ _ w (E2.Singular.empty_restrict _)
  rw [map_sub,RelativeLaws.rVal_pull]
  have hid : ProductSpec.pull (forget X).map (rVal _ _ (i+1) a) = rVal _ _ (i+1) a := by
    rw [show (forget X).map = 𝟙 X.space from rfl]
    rw [ProductSpec.pull,P202.SingularChains.chainMap_id]
    rfl
  rw [hid]
  apply eq_sub_iff_add_eq.mpr
  refine (add_comm (ProductSpec.d w) _).trans ?_
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ
    (P202Specs.SingularChains.Chains ℤ X.space (i+1))).ext
  intro s
  rw [Finsupp.coe_basisSingleOne]
  exact ((hv s).trans (hw s)).symm
end Edge

lemma pure_horizontal {j : ℕ} (X : Co (base n)) (c : E2.Rel (n+1) j)
    (hx : X ∈ pieces (base n) false j j)
    (he : ∀ u, X j 0 u = ProductSpec.rVal _ _ j c
      (Finsupp.single (Transgression.endpoint (B := (K (ZMod 2) (n+1)).space) u) 1)) :
    X = E2.horizontal c := by
  funext p q u
  by_cases h : p ≠ j ∨ q ≠ 0
  · rw [E2.horizontal,Prisms.at_else _ h,Pi.zero_apply]
    by_contra hn
    have hp := hx p q u hn
    simp at hp
    omega
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  rw [E2.horizontal,Prisms.at_same]
  exact he _

lemma primitive (ht : Transgression.Expected) (T : Identification n)
    (h : E2.SpectrumProof) (hn : 0 < n) (hj : 0 < j) {t : ℕ} (ht' : 0 < t)
    (x : Group 2 n j) (z : Group 2 (n+1) t)
    (hs : ∃ e : t = j+1, Suspended x
      (pullH (sigma (ZMod 2) h n) (ZMod 2) (j+1) (ProductSpec.regrade e z))) :
    ∃ Y : Co (base n), Y ∈ pieces (base n) false 0 j ∧
      Prisms.D _ Y ∈ pieces (base n) false (↑j+1) (↑j+1) ∧
      Prisms.pack 0 j Y = onColumn T j hj x ∧
      Prisms.pack (↑j+1) 0 (Prisms.D _ Y) = onRow T t ht' z := by
  obtain ⟨rfl,hs⟩ := hs
  obtain ⟨c,a,Y,X,w,hc,ha,hy,hd,hx,he,hw⟩ := ht h n j hn hj x z hs
  change Y ∈ pieces (base n) false 0 j at hy
  change Prisms.D (base n) Y = X at hd
  change X ∈ pieces (base n) false (↑j+1) (↑j+1) at hx
  have hz : Y ∈ (Prisms.total (base n) false).Z j 0 2 := by
    refine ⟨hy,?_⟩
    change Prisms.D (base n) Y ∈ pieces (base n) false 2 (↑j+1)
    rw [hd]
    exact (Prisms.total (base n) false).anti (by omega : (2 : ℤ) ≤ ↑j+1) hx
  refine ⟨Y,hy,hd.symm ▸ hx,?_,?_⟩
  · have hr := T.column_edge j hj Y hz h
    change (⟨0,j,class₂ 0 j Y⟩ : Prisms.Graded (base n)) = ⟨0,j,(T.column j hj).symm x⟩
    apply congrArg (Prisms.Graded.mk 0 j)
    apply (T.column j hj).eq_symm_apply.mpr
    cases j with
    | zero => omega
    | succ i => exact (vertical_eq hr a w hw).trans ha
  · rw [hd,pure_horizontal X c hx he,← Nat.cast_one (R := ℤ),← Nat.cast_add]
    exact congrArg (Prisms.Graded.mk _ _) ((T.row (j+1) ht').eq_symm_apply.mpr
      (((T.row_edge _ ht' c).2).trans hc))

lemma assemble (ht : Transgression.Expected) (L : Laws (base n)) (T : Identification n)
    (h : E2.SpectrumProof) (hn : 0 < n)
    (S : SteenrodSpec.Squares) (x : Group 2 n n) (z : Group 2 (n+1) (n+1))
    (hs : ∀ w, ∃ e : degree 2 (n+1) w = degree 2 n w + 1,
      Suspended (act (squares S n) x w)
        (pullH (sigma (ZMod 2) h n) (ZMod 2) (degree 2 n w+1)
          (ProductSpec.regrade e (act (squares S (n+1)) z w))))
    {c : Cups 2 (space 2 n)} (hc : IsCup c)
    (hb : ∀ d, BasisAt (Binary.simpleValue (d := d) S c x))
    {C : Cups 2 (space 2 (n+1))} (hC : IsCup C) (hd : 0 < d) :
    BasisAt (monomialValue (d := d) C (squares S (n+1)) z) := by
  choose Y hy hx Hcol Hrow using (fun a : Index n =>
    primitive ht T h hn (deg_pos hn (key a)) (deg_pos (Nat.succ_pos n) (key a))
      _ _ (hs (key a)))
  obtain ⟨e,f⟩ := Prisms.evaluation (wt n) (pos hn) Y hy hx T.comm
  have hu : T.origin (e.f 0 0 0 (v 0 ∅)) = 1 := by rw [unit_value f,T.unit]
  have hcol (i : ℕ) (hi : 0 < i) :=
    col_eq L T f hn hi S x hc Hcol
  have hq (q : ℤ) : Function.Bijective (e.column q) := by
    rcases lt_trichotomy q 0 with hq|rfl|hq
    · exact column_negative e q hq
    · exact origin_bijective e T.origin hu
    · lift q to ℕ using hq.le
      have hj : 0 < q := by omega
      exact (fiber_criterion e hn hj (T.column q hj) _ (hcol q hj)).mpr (hb q)
  exact basis_from_pages e hn (Prisms.convergence (base n))
    (fun p hp q => splits L f T p hp q (hq q)) T.origin hu
    (fun i => Binary.simpleValue (d := i) S c x) hb T.column hcol hd _
    (T.row d hd) (row_eq L T f hn hd _ z hC Hrow)

end IndexGeometry.TOP05.UniversalSquareStep.Assembly

namespace IndexGeometry.TOP05.UniversalSquareStep
open UniversalHomologySpec EMRepresentSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The lower polynomial basis gives a simple system on the fiber. Each
letter transgresses to its suspension-related word on the base. -/
theorem squareStep : UniversalSquareStepSpec.squareStep := by
  intro ι hr S n hn hf d hd C hC
  obtain ⟨T⟩ := Prisms.E2.identify n hn (fun j _ => Finiteness.finite_group hn hf j)
  obtain ⟨c,hc,hb⟩ := hf
  exact Assembly.assemble transgression (Prisms.laws _) T (Linearize.spectrum (ZMod 2)) hn
    S (ι (ZMod 2) n) (ι (ZMod 2) (n+1)) (related_word S hr hn)
    hc (fun j => Binary.simple_basis S hc _ (hb j)) hC (by omega : 0 < d)

end IndexGeometry.TOP05.UniversalSquareStep
