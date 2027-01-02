import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SteenrodBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModOperations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalHomology

noncomputable section
namespace IndexGeometry.TOP05.SteenrodBasis
open SteenrodBasisSpec UniversalHomologySpec OddPowerSpec EMRepresentSpec ModOperationsSpec
open CategoryTheory JointGeometry.Spectra.Specs ProductSpec
open UniversalOddIndependence (restriction transport)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {p j n : ℕ} {ι : Family.{0}}

abbrev arrow (p n : ℕ) := sigma (ZMod p) (Linearize.spectrum (ZMod p)) n

def Transition (ι : Family.{0}) (A : ∀ n, Action p n) : Prop :=
  ∀ n j (E : Group p n (n+j) ≃+ H (suspension (K (ZMod p) n)) (ZMod p) (n+j+1)),
    (∀ x, Suspended x (E x)) → ∀ w : StableWord p j,
      E (stableValue (A n) (ι (ZMod p) n) w) =
        (-1 : ℤ)^j • restriction (show n+1+j = n+j+1 by omega) (arrow p n)
          (stableValue (A (n+1)) (ι (ZMod p) (n+1)) w)

open UniversalOddIndependence in
lemma odd_transition (hs : SuspensionLaw ι) (hp : p ≠ 2)
    {P : Powers.{0} p} {B : Beta.{0} p} (hP : Laws P) (hB : IsBeta B) :
    Transition ι (fun n => powers P B n hp) := by
  intro n j E hE w
  have hx := EMLetters.cells (ZMod p) n
  obtain ⟨g,φ,ha,hb⟩ := cone_maps _ hx
  let q := Ordinary.collapseMap (.id (K (ZMod p) n))
  have fund : Boundary _ (hPull g (ZMod p) n (ι (ZMod p) n))
      (hPull (q ≫ SmashSpec.pointed (arrow p n))
        (ZMod p) (n+1) (ι (ZMod p) (n+1))) := by
    rw [pull_pair_comp]
    exact OddPower.boundary_iff.mpr (cone_delta φ ha hb ((hs (ZMod p) _ n).1))
  apply restrict_eq _ hx g (arrow p n)
  · exact OddPower.boundary_iff.mpr (cone_delta φ ha hb (hE _))
  · have h := word_boundary hp hP hB ι g
      (q ≫ SmashSpec.pointed (arrow p n)) fund w.val
    rw [sign_weight hp,w.property.2] at h
    exact Trans.cast (congrArg (n + ·) w.property.2) (congrArg (n+1 + ·) w.property.2) h

lemma neg_scalar {G : Type} [AddCommGroup G] (x : G) : (-1 : ℤ) • x = -x := by simp

lemma scalar_sum {G I : Type} [AddCommGroup G] (z : ℤ) (s : Finset I) (f : I → ℕ) (g : I → G) :
    z • (∑ i ∈ s, f i • g i) = ∑ i ∈ s, f i • z • g i := by
  simp only [Finset.smul_sum, smul_comm z (_ : ℕ)]

open UniversalSquareStep in
lemma square_transition (hs : SuspensionLaw ι) (S : SteenrodSpec.Squares) :
    Transition ι (squares S) := by
  intro n j E hE w
  have hw (u : Word) : Related (act (squares S n) (ι (ZMod 2) n) u)
      (act (squares S (n+1)) (ι (ZMod 2) (n+1)) u) := by
    induction u with
    | nil => exact ⟨rfl,(hs (ZMod 2) _ n).1⟩
    | cons i u ih =>
      rw [act,act]
      exact (Related.sq S ih i).cast _ _
  obtain ⟨h,hh⟩ := (hw w.val).cast (congrArg (n + ·) w.property.2)
    (congrArg (n+1 + ·) w.property.2)
  have move {b c : ℕ} (e : b = c) (y : Group 2 (n+1) b) :
      restriction e (arrow 2 n) y = transition n c (regrade e y) := by subst c; rfl
  have signs (x : Group 2 (n+1) (n+1+j)) (i : ℕ) : (-1 : ℤ)^i • x = x := by
    have neg : -x = x := neg_eq_of_add_eq_zero_right (by
      simpa only [two_smul] using annihilated x)
    induction i with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,ih,neg_scalar,neg]
  rw [← map_zsmul,signs,move]
  exact EMNormalization.suspended_unique (hE _) hh

lemma orient_step {d b : ℕ} (e : b = d+1) (hd : d = n+j)
    {x : Group p n d} {y : Group p (n+1) b}
    (h : Suspended x ((-1 : ℤ)^j • restriction e (arrow p n) y)) :
    RightSuspended (orient n • x)
      (pullH (arrow p n) (ZMod p) (d+1) (orient (n+1) • regrade e y)) := by
  subst b
  unfold RightSuspended
  rw [map_zsmul,← mul_smul,orient,← mul_assoc,show (-1 : ℤ)^d * (-1 : ℤ)^n = (-1 : ℤ)^j by
    rw [hd,pow_add,mul_right_comm,ModOperations.twiceSign,one_mul],mul_comm,mul_smul]
  exact ModOperations.suspendScalar h _

lemma coord_step {A : ∀ n, Action p n} (ht : Transition ι A) (a : CoefficientsAt p j)
    {d : ℕ} (hd : n+j = d) :
    RightSuspended (orient n • regrade hd
      (a.sum fun w r => r.val • stableValue (A n) (ι (ZMod p) n) w))
      (pullH (arrow p n) (ZMod p) (d+1) (orient (n+1) •
        regrade (show n+1+j = d+1 by omega)
          (a.sum fun w r => r.val • stableValue (A (n+1)) (ι (ZMod p) (n+1)) w))) := by
  subst d
  apply orient_step (j := j) _ rfl
  obtain ⟨E,hE⟩ := EMNormalization.susp_exists (EMLetters.cells (ZMod p) n) (ZMod p) (n+j)
  have he := hE (a.sum fun w r => r.val • stableValue (A n) (ι (ZMod p) n) w)
  simp only [Finsupp.sum,map_sum,map_nsmul,ht n j E hE] at he ⊢
  erw [scalar_sum _ _ (fun w => (a w).val) (fun w => restriction (show n+1+j = n+j+1 by omega)
    (arrow p n) (stableValue (A (n+1)) (ι (ZMod p) (n+1)) w))]
  exact he

abbrev sequenceOf (ι : Family.{0}) (A : ∀ n, Action p n) (a : CoefficientsAt p j) :
    Universal (ZMod p) (ZMod p) 0 j :=
  fun n => regrade (show j+(0+n) = j+n by omega) (coordinates ι A a (0+n))

lemma coord_compat {A : ∀ n, Action p n} (ht : Transition ι A) (a : CoefficientsAt p j) :
    RightCompatible _ _ 0 j (Linearize.spectrum (ZMod p)) (sequenceOf ι A a) := by
  intro m
  have aux (n : ℕ) (e : n=m) :
      RightSuspended (regrade (show j+n=j+m by omega) (coordinates ι A a n))
        (pullH (arrow p n) (ZMod p) (j+m+1)
          (regrade (show j+(n+1)=j+(m+1) by omega) (coordinates ι A a (n+1)))) := by
    subst m
    exact coord_step ht a (Nat.add_comm n j)
  exact aux (0+m) (Nat.zero_add m)

lemma coord_bij {A : ∀ n, Action p n}
    (hb : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n)) (hj : j < n) :
    Function.Bijective (fun a : CoefficientsAt p j => sequenceOf ι A a n) := by
  have h := (hb (0+n) (by omega) j (by omega)).2
  let G := Group p (0+n) (j+(0+n))
  have ho : Function.Bijective (fun x : G => orient (0+n) • x) :=
    Function.Involutive.bijective (fun x => ModOperations.orient_cancel _ x)
  exact (transport (U := space p (0+n)) p
    (show j+(0+n) = j+n by omega)).bijective.comp
      (ho.comp ((transport (U := space p (0+n)) p (Nat.add_comm (0+n) j)).bijective.comp h))

abbrev compatible {p j : ℕ} (v : Universal (ZMod p) (ZMod p) 0 j) :=
  RightCompatible _ _ 0 j (Linearize.spectrum (ZMod p)) v

/-- Equality descends by suspension injectivity. Above the chosen stage it
ascends by injectivity of the counit in the stable range. -/
lemma detected {v u : Universal (ZMod p) (ZMod p) 0 j} (hv : compatible v) (hu : compatible u)
    (hn : j < n) (he : v n = u n) : v = u := by
  have step (m : ℕ) : v m = u m ↔
      pullH (arrow p (0+m)) (ZMod p) (j+m+1) (v (m+1)) =
      pullH (arrow p (0+m)) (ZMod p) (j+m+1) (u (m+1)) := by
    obtain ⟨E,hE⟩ := EMNormalization.susp_exists (EMLetters.cells (ZMod p) (0+m)) (ZMod p) (j+m)
    have h₁ := EMNormalization.suspended_unique (hE _) (hv m)
    have h₂ := EMNormalization.suspended_unique (hE _) (hu m)
    rw [← E.injective.eq_iff,h₁,h₂]
    exact (show Function.Involutive (fun x : H (suspension (K (ZMod p) (0+m)))
      (ZMod p) (j+m+1) => (-1 : ℤ)^(j+m) • x) from fun x => by
        dsimp; rw [← mul_smul,ModOperations.twiceSign,one_smul]).injective.eq_iff
  funext m
  rcases le_total n m with h|h
  · induction m,h using Nat.le_induction with
    | base => exact he
    | succ m hm ih =>
      exact ((Counit.range (ZMod p) (Linearize.spectrum _) (0+m) (by omega)).2.2.2
        (ZMod p) (j+m+1)).2 (by omega) ((step m).mp ih)
  · induction h using Nat.decreasingInduction with
    | self => exact he
    | of_succ m hm ih => exact (step m).mpr (congrArg _ ih)

lemma finite_two (j : ℕ) : Finite (StableWord 2 j) := by
  have fin (k : ℕ) : {w : Word | admissible 2 w ∧ weight 2 w < k}.Finite := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (((Set.finite_Iic k).image2 List.cons ih).insert []).subset ?_
      rintro (_|⟨i,w⟩) hw
      · exact Or.inl rfl
      obtain ⟨ha,ht⟩ := hw
      change weight 2 (i::w) < k+1 at ht
      rw [weight,UniversalHomologySpec.shift,ite_eq_left rfl] at ht
      have hi : i ≠ 0 := by intro h; subst i; simp [admissible] at ha
      exact Or.inr ⟨i,show i ≤ k by omega,w,⟨ha.2,by omega⟩,rfl⟩
  exact (fin (j+1)).subset (fun w h => ⟨h.1,Nat.lt_succ_of_le (le_of_eq h.2)⟩)

lemma assemble (hr : Represents ι) (hs : SuspensionLaw ι) (hp : Nat.Prime p)
    (hf : ∀ j, Finite (StableWord p j)) {A : ∀ n, Action p n} (ht : Transition ι A)
    (hb : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n)) : Basis ι A := by
  intro j
  let c := EMLetters.cells (ZMod p)
  let evl := fun t : Values (ZMod p) (ZMod p) 0 j =>
    fun n => t n _ (c _) (orient (0+n) • ι (ZMod p) (0+n))
  obtain ⟨nec,suf⟩ := ModOperations.transfer.2.2 ι hr hs (ZMod p) (ZMod p)
    0 j (Linearize.spectrum _) c
  have ex (a : CoefficientsAt p j) := suf _ (coord_compat ht a)
  choose t h using fun a => (ex a).exists
  let f : CoefficientsAt p j → Ops p j := fun a => ⟨t a,(h a).1⟩
  have eq (a) : evl (f a).val = sequenceOf ι A a := (h a).2
  have bij := coord_bij hb (Nat.lt_succ_self j)
  have inj : Function.Injective f := by
    intro a b e
    apply bij.1
    exact congrFun (show sequenceOf ι A a = sequenceOf ι A b by rw [← eq,← eq,e]) _
  have sur : Function.Surjective f := by
    intro u
    obtain ⟨a,ha⟩ := bij.2 (evl u.val (j+1))
    have hu := detected (coord_compat ht a) (nec u.val u.property) (Nat.lt_succ_self j) ha
    exact ⟨a,Subtype.ext ((ex a).unique (h a) ⟨u.property,hu.symm⟩)⟩
  let := hf j
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite (CoefficientsAt p j) :=
    Finite.of_injective (fun a : CoefficientsAt p j => ⇑a) (by intro a b e; ext w; exact congrFun e w)
  exact ⟨hf j,Finite.of_surjective f sur,Equiv.ofBijective f ⟨inj,sur⟩,
    fun a n _ => congrFun (eq a) n⟩

theorem result : SteenrodBasisSpec.result := by
  intro ι hr hs
  constructor
  · intro S
    exact assemble hr hs Nat.prime_two finite_two (square_transition hs S)
      (fun n hn => ((UniversalHomology.calculation ι hr n hn).1 S).2)
  · intro p hp ho h P B hP hB
    have gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
    exact assemble hr hs hp (UniversalOddStep.finite_words gt) (odd_transition hs h hP hB)
      (fun n hn => ((UniversalHomology.calculation ι hr n hn).2 p hp ho P B hP hB).2)

lemma low_words {w : Word} (ha : admissible 2 w) (hw : weight 2 w ≤ 3) :
    w = [] ∨ w = [1] ∨ w = [2] ∨ w = [3] ∨ w = [2,1] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons i w =>
    have hi : i ≠ 0 := by intro e; subst i; simp [admissible] at ha
    simp only [weight,UniversalHomologySpec.shift,ite_true] at hw
    cases w with
    | nil =>
      simp only [weight] at hw
      have hi3 : i ≤ 3 := by omega
      interval_cases i <;> simp_all
    | cons j w =>
      have hj : j ≠ 0 := by intro e; subst j; simp [admissible] at ha
      have h : 2*j ≤ i := by simpa [hi,hj,follows] using ha.1
      simp only [weight,UniversalHomologySpec.shift,ite_true] at hw
      have e := UniversalSquareStep.weight_zero ha.2.2 (by omega)
      rw [e,show i=2 by omega,show j=1 by omega]
      simp

theorem low : SteenrodBasisSpec.low := by
  have one (w : StableWord 2 1) : w.val = [1] :=
    UniversalHomology.weight_one le_rfl w.property.1 w.property.2
  have two (w : StableWord 2 2) : w.val = [2] := by
    have h := w.property.2
    rcases low_words w.property.1 (by omega) with e|e|e|e|e <;>
      simp [e,weight,UniversalHomologySpec.shift] at h ⊢
  have three (w : StableWord 2 3) : w.val = [3] ∨ w.val = [2,1] := by
    have h := w.property.2
    rcases low_words w.property.1 (by omega) with e|e|e|e|e <;>
      simp [e,weight,UniversalHomologySpec.shift] at h ⊢
  let a : StableWord 2 1 := ⟨[1],by simp [admissible,follows,weight,UniversalHomologySpec.shift]⟩
  let b : StableWord 2 2 := ⟨[2],by simp [admissible,follows,weight,UniversalHomologySpec.shift]⟩
  let c : StableWord 2 3 := ⟨[3],by simp [admissible,follows,weight,UniversalHomologySpec.shift]⟩
  let d : StableWord 2 3 := ⟨[2,1],by simp [admissible,follows,weight,UniversalHomologySpec.shift]⟩
  refine ⟨one,two,three,?_,?_,?_⟩
  · let : Unique (StableWord 2 1) := ⟨⟨a⟩,fun w => Subtype.ext (one w)⟩
    exact Nat.card_unique
  · let : Unique (StableWord 2 2) := ⟨⟨b⟩,fun w => Subtype.ext (two w)⟩
    exact Nat.card_unique
  · let f : Bool → StableWord 2 3 := fun x => if x then c else d
    have bij : Function.Bijective f := by
      constructor
      · intro x y h
        cases x <;> cases y <;> simp [f,c,d] at h ⊢
      · intro w
        rcases three w with e|e
        · exact ⟨true,Subtype.ext e.symm⟩
        · exact ⟨false,Subtype.ext e.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]
    simp
end IndexGeometry.TOP05.SteenrodBasis
