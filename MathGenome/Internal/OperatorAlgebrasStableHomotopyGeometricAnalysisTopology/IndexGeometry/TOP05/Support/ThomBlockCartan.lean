import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomBlockCartan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomShufflePairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomWordAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorProduct

noncomputable section
namespace IndexGeometry.TOP05.ThomBlockCartan
open ThomBlockCartanSpec ThomShufflePairingSpec
open JointGeometry.Spectra.Specs ThomLevels ThomComoduleSpec ThomWordActionSpec
open OddPowerSpec UniversalHomologySpec SmashSpec ProductSpec EMRepresentSpec ModOperationsSpec
open MilnorConvolutionSpec P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {p : ℕ}
open Cohomology MilnorProduct MilnorProduct.Detection MilnorDetectionSpec
section Exterior
set_option maxHeartbeats 2400000
open JointGeometry.Spectra.Specs MilnorProduct MilnorProduct.Detection
open MilnorDetectionSpec
variable [Fact p.Prime]

/-- The iterated Cartan formula against an arbitrary additive test in each degree.
This works directly with the coefficient group ZMod p on the original spaces. -/
lemma cartan_external {T : WordAction p} (hi : WordId T) (hc : WordCons T)
    (ha : WordAdd T) (base : BaseCartan T)
    {X Y : BasedSpace.{0}} (hx : Nonempty (Spaces.basedCells X))
    (hy : Nonempty (Spaces.basedCells Y)) {n l : ℕ}
    (x : H X (ZMod p) n) (y : H Y (ZMod p) l)
    (L : ∀ d, H (smash X Y) (ZMod p) d →+ ZMod p)
    (w : Word) (hw : p = 2 → 0 ∉ w) :
    L _ (T (exteriorZ hx hy x y) w) =
      splitSum p w (fun u v => signRight p n v *
        L _ (exteriorZ hx hy (T x u) (T y v))) := by
  let test (r : Word) (d : ℕ) : H (smash X Y) (ZMod p) d →+ ZMod p :=
    AddMonoidHom.mk' (fun z => L _ (T z r)) (fun a b =>
      (congrArg (L _) (ha a b r)).trans (map_add _ _ _))
  let f := fun r u v => test r _ (exteriorZ hx hy (T x u) (T y v))
  have act {Z : BasedSpace.{0}} {k : ℕ} (z : H Z (ZMod p) k) (u : Word) (j : ℕ)
      (g : ∀ d, H Z (ZMod p) d → ZMod p) :
      g _ (T (T z u) (takePower j [])) = g _ (T z (takePower j u)) := by
    cases j with
    | zero => exact (chainWord hi hc z [] u g).symm
    | succ j => exact (chainWord hi hc z [j+1] u g).symm
  have step : LetterCartan p n f := by
    have shift (r u v : Word) (i : ℕ) : f (r ++ [i]) u v =
        test r _ (T (exteriorZ hx hy (T x u) (T y v)) [i]) :=
      chainWord hi hc (exteriorZ hx hy (T x u) (T y v)) r [i] (fun d => L d)
    constructor
    · intro r u v hp
      rw [shift,(base hx hy _ _ (test r)).1 hp]
      exact congrArg₂ (· + ·)
        (chainWord hi hc x [0] u (fun _ a => test r _ (exteriorZ hx hy a (T y v)))).symm
        (congrArg ((-1 : ZMod p)^(n+weight p u) * ·)
          (chainWord hi hc y [0] v (fun _ b => test r _ (exteriorZ hx hy (T x u) b))).symm)
    intro r u v i
    rw [shift,(base hx hy _ _ (test r)).2 i]
    apply Finset.sum_congr rfl
    intro t _
    exact (act x u t.1 (fun _ a =>
      test r _ (exteriorZ hx hy a (T (T y v) (takePower t.2 []))))).trans
        (act y v t.2 (fun _ b => test r _ (exteriorZ hx hy (T x (takePower t.1 u)) b)))
  have e := iterateCartan step w hw []
  unfold WordId at hi
  simpa only [f,test,AddMonoidHom.mk'_apply,List.nil_append,hi] using! e

end Exterior

open UniversalOddIndependence UniversalSquareStep

def Agrees (a : ∀ X : Pair.{0}, Letters p X) (T : WordAction p) : Prop :=
  ∀ {X : BasedSpace.{0}} {n : ℕ} (x : H X (ZMod p) n) w, run (a (pt X)) x w = T x w

def Pulls (T : WordAction p) : Prop :=
  ∀ {X Y : BasedSpace.{0}} {n : ℕ} (f : BasedMap X Y) (x : H Y (ZMod p) n) w,
    T (pullH f (ZMod p) n x) w = pullH f (ZMod p) _ (T x w)

lemma sqAgree (S : SteenrodSpec.Squares) : Agrees (squareLetters S) (@sqWord S) := by
  intro X n x w
  induction w with
  | nil => rfl
  | cons i w ih => rw [run,sqWord,ih]; rfl

lemma oddAgree (hp : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p) :
    Agrees (powerLetters hp P B) (oddWord P B hp) := by
  intro X n x w
  dsimp only [oddWord]
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [run,testAct,ih,powerLetters]
    split <;> rw [ThomWordAction.regrade_twice]

lemma sqPull (S : SteenrodSpec.Squares) : Pulls (@sqWord S) := by
  intro X Y n f x w
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [sqWord,sqWord,ih,← square_nat,OddPower.pull_grade]

lemma oddPull (hp : p ≠ 2) {P : Powers.{0} p} {B : Beta.{0} p}
    (hP : Laws P) (hB : IsBeta B) : Pulls (oddWord P B hp) := by
  intro X Y n f x w
  dsimp only [oddWord,pullH]
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [testAct,testAct,ih]
    split
    · rw [(betaBoundary_of_formula hB).1,OddPower.pull_grade]
    · rw [hP.1,OddPower.pull_grade]

variable {a : ∀ X : Pair.{0}, Letters p X} {T : WordAction p}
  {A : Utower} {r k l : ℕ}

lemma paired_eval (ag : Agrees a T) {i m : ℕ}
    {x : ThomHomologySpec.B A r k} {X : ThomHomologySpec.B A r i} {u : Word}
    (e : degree p (td r i) u = td r k) (h : Paired a x u X) (v : Inputs p A r m) :
    gradedEval (T (X := A.level r) (n := td r m) v u) x =
      gradedEval (X := A.level r) (d := td r m) v X := by
  unfold gradedEval
  by_cases hm : m = i
  · subst m
    rw [dite_eq_left e,dite_eq_left rfl]
    exact (congrArg (fun z => lineEval (regrade e z) x) (ag (X := A.level r) (n := td r i) v u).symm).trans (h e v)
  · rw [dite_eq_right,dite_eq_right] <;> unfold degree td ThomHomologySpec.deg at * <;> omega

lemma missed {x : ThomHomologySpec.B A r k} {u : Word} (h : ¬ Fits p r k u)
    {m : ℕ} (v : Inputs p A r m) :
    gradedEval (T (X := A.level r) (n := td r m) v u) x = 0 := by
  exact dite_eq_right (fun e => h ⟨m,e⟩)

abbrev Tests (p : ℕ) (A : Utower) (r : ℕ) :=
  ∀ d, H (smash (A.level r) (A.level 1)) (ZMod p) d →+ ZMod p

def Factors (x : ThomHomologySpec.B A r k) (y : ThomHomologySpec.B A 1 l)
    (L : Tests p A r) : Prop :=
  ∀ i j (v : H (A.level r) (ZMod p) i) (w : H (A.level 1) (ZMod p) j)
    (z : H (smash (A.level r) (A.level 1)) (ZMod p) (i+j)),
    Exterior (LinearMap.mul ℤ (ZMod p)) v w z →
    L _ z = gradedEval v x * gradedEval w y

def Formula (a : ∀ X : Pair.{0}, Letters p X) (T : WordAction p)
    (x : ThomHomologySpec.B A r k) (y : ThomHomologySpec.B A 1 l)
    (L : Tests p A r) (w : Word) (d : ℕ)
    (v : H (smash (A.level r) (A.level 1)) (ZMod p) d) (F : Word → Word → ZMod p) : Prop :=
  L _ (T v w) = splitSum p w F ∧
  ∀ u b, ((¬ Fits p r k u ∨ ¬ Fits p 1 l b) → F u b = 0) ∧
    ∀ i n, degree p (td r i) u = td r k → degree p (td 1 n) b = td 1 l →
    ∀ (X : ThomHomologySpec.B A r i) (Y : ThomHomologySpec.B A 1 n) (M : Tests p A r),
    Paired a x u X → Paired a y b Y → Factors X Y M → F u b = M d v

variable [Fact p.Prime]

lemma expand (ag : Agrees a T) (hi : WordId T) (hc : WordCons T)
    (ha : WordAdd T) (base : BaseCartan T)
    (hx : Nonempty (Spaces.basedCells (A.level r)))
    (hy : Nonempty (Spaces.basedCells (A.level 1)))
    (ex : ThomBlockCartanSpec.Expansion p A r)
    {x : ThomHomologySpec.B A r k} {y : ThomHomologySpec.B A 1 l}
    {L : Tests p A r} (fac : Factors x y L)
    (w : Word) (hw : p = 2 → 0 ∉ w) :
    ∀ d v, ∃ F, Formula a T x y L w d v F := by
  apply ex (fun d v => ∃ F, Formula a T x y L w d v F)
  · intro d
    refine ⟨fun _ _ => 0, ?_, fun u b => ⟨fun _ => rfl, ?_⟩⟩
    · let g := AddMonoidHom.mk' (fun v : H (smash (A.level r) (A.level 1)) (ZMod p) d =>
        T v w) (fun v z => ha v z w)
      rw [MilnorConvolution.cz]
      exact map_zero ((L _).comp g)
    · intro i n e g X Y M hX hY hM
      exact (map_zero _).symm
  · rintro d v z ⟨F,hF,qF⟩ ⟨G,hG,qG⟩
    refine ⟨fun u b => F u b + G u b, ?_, ?_⟩
    · rw [ha,map_add,hF,hG,splitAdd]
    intro u b
    dsimp only
    constructor
    · intro h
      rw [(qF u b).1 h,(qG u b).1 h,add_zero]
    intro i n e g X Y M hX hY hM
    rw [(qF u b).2 i n e g X Y M hX hY hM,(qG u b).2 i n e g X Y M hX hY hM,map_add]
  intro i j v z c h
  have eq := EMExternal.unique_ext hx hy h (exteriorZ_spec hx hy v z)
  subst c
  let F := fun u b => gradedEval (T (X := A.level r) (n := td r i) v u) x *
    gradedEval (T (X := A.level 1) (n := td 1 j) z b) y
  refine ⟨F,?_,?_⟩
  · rw [cartan_external hi hc ha base hx hy v z L w hw]
    apply congrArg (splitSum p w)
    funext u b
    rw [fac _ _ _ _ _ (exteriorZ_spec hx hy _ _)]
    have hs : signRight p (td r i) b = 1 := by
      unfold signRight td ThomHomologySpec.deg
      rw [Nat.mul_assoc,pow_mul]
      simp
    rw [hs,one_mul]
  intro u b
  unfold F
  constructor
  · rintro (h|h)
    · rw [missed (T := T) h v,zero_mul]
    · rw [missed (T := T) h z,mul_zero]
  intro m n e g X Y M hX hY hM
  rw [paired_eval ag e hX v,paired_eval ag g hY z,hM _ _ _ _ _ (exteriorZ_spec hx hy v z)]

lemma ofAction (ag : Agrees a T) (nat : Pulls T) (hi : WordId T) (hc : WordCons T)
    (ha : WordAdd T) (base : BaseCartan T) : CartanPairing a := by
  intro A R c hf hb hcR hs t ht r hr
  dsimp only
  intro hx hy fx fy f hf' ex k l x y z prod j w hw h
  have pair := ThomShufflePairing.pairing p Fact.out A R r hr hx hy fx fy f hf'
  obtain ⟨L,pull,fac⟩ := pair k l x y z prod
  have each (v : Inputs p A (r+1) j) :=
    expand (x := x) (y := y) (L := L) ag hi hc ha base hx hy ex fac w hw
      (td (r+1) j) (pullH f (ZMod p) _ v)
  choose F hF using each
  refine ⟨fun u b v => F v u b,?_,?_⟩
  · intro v
    have eq := (hF v).1
    rw [nat f v w,pull,gradedEval,dite_eq_left h] at eq
    rw [ag (X := A.level (r+1)) (n := td (r+1) j) v w]
    exact eq
  intro u b hu hb' wt
  refine ⟨fun no v => ((hF v).2 u b).1 no,?_⟩
  intro i n e g d X Y Z hX hY pr v
  subst j
  obtain ⟨M,back,facM⟩ := pair i n X Y Z pr
  exact (((hF v).2 u b).2 i n e g X Y M hX hY facM).trans
    ((back _ v).trans (by rw [gradedEval,dite_eq_left rfl]; rfl))

theorem cartan : ThomBlockCartanSpec.cartan := by
  constructor
  · intro S
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ofAction (sqAgree S) (sqPull S) (fun _ => rfl) (sqCons S) (sqAdd S) (baseTwo S)
  intro p hp ho hn P B hP hB
  letI : Fact p.Prime := ⟨hp⟩
  exact ofAction (oddAgree hn P B) (oddPull hn hP hB) (fun _ => rfl)
    (oddCons P B hn) (fun x y w => testAct_add hn x y w) (baseOdd hn hP hB)

end IndexGeometry.TOP05.ThomBlockCartan
