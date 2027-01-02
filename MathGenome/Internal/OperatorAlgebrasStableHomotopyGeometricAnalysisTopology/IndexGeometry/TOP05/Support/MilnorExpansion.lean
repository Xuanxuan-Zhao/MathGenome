import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorExpansion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SteenrodBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_14

noncomputable section
namespace IndexGeometry.TOP05.MilnorExpansion
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ModOperationsSpec MilnorSpec
open SteenrodBasisSpec SteenrodBasis MilnorExpansionSpec
open CategoryTheory JointGeometry.Spectra.Specs ProductSpec
open UniversalOddIndependence (restriction transport)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
variable {p j n : ℕ} {ι : Family.{0}} {A : ∀ n, Action p n}

abbrev evalW (ι : Family.{0}) (A : ∀ n, Action p n) (w : Word) (n : ℕ) :=
  act (A n) (ι (ZMod p) n) w

def CompatibleWord (ι : Family.{0}) (A : ∀ n, Action p n) (w : Word) : Prop :=
  ∀ n, Suspended (evalW ι A w n)
    ((-1 : ℤ)^weight p w • restriction (show degree p (n+1) w = degree p n w+1 by
      unfold degree; omega) (arrow p n) (evalW ι A w (n+1)))

open UniversalOddIndependence in
lemma oddWord (hs : SuspensionLaw ι) (hp : p ≠ 2)
    {P : Powers.{0} p} {B : Beta.{0} p} (hP : Laws P) (hB : IsBeta B) (w : Word) :
    CompatibleWord ι (fun n => powers P B n hp) w := by
  intro n
  have hx := EMLetters.cells (ZMod p) n
  obtain ⟨g,φ,ha,hb⟩ := cone_maps _ hx
  let q := Ordinary.collapseMap (.id (K (ZMod p) n))
  have fund : Boundary _ (hPull g (ZMod p) n (ι (ZMod p) n))
      (hPull (q ≫ SmashSpec.pointed (arrow p n)) (ZMod p) (n+1) (ι (ZMod p) (n+1))) := by
    rw [pull_pair_comp]
    exact OddPower.boundary_iff.mpr (cone_delta φ ha hb ((hs (ZMod p) _ n).1))
  obtain ⟨E,hE⟩ := EMNormalization.susp_exists hx (ZMod p) (degree p n w)
  refine Eq.mp (congrArg (Suspended (evalW ι _ w n)) ?_) (hE _)
  apply restrict_eq _ hx g (arrow p n)
  · exact OddPower.boundary_iff.mpr (cone_delta φ ha hb (hE _))
  · have h := word_boundary hp hP hB ι g (q ≫ SmashSpec.pointed (arrow p n)) fund w
    rw [sign_weight hp] at h
    exact h

open UniversalSquareStep in
lemma twoWord (hs : SuspensionLaw ι) (S : SteenrodSpec.Squares) (w : Word) :
    CompatibleWord ι (squares S) w := by
  intro n
  have rel : Related (evalW ι (squares S) w n) (evalW ι (squares S) w (n+1)) := by
    unfold evalW
    induction w with
    | nil => exact ⟨rfl,(hs (ZMod 2) _ n).1⟩
    | cons i w ih =>
      rw [act,act]
      exact (Related.sq S ih i).cast _ _
  obtain ⟨e,h⟩ := rel
  have signs (x : Group 2 (n+1) (degree 2 (n+1) w)) (i : ℕ) : (-1 : ℤ)^i • x = x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_smul,ih,neg_scalar]
      exact neg_eq_of_add_eq_zero_right (by simpa only [two_smul] using annihilated x)
  rw [← map_zsmul,signs]
  have move {b c : ℕ} (e : b = c) (y : Group 2 (n+1) b) :
      restriction e (arrow 2 n) y = transition n c (regrade e y) := by subst c; rfl
  rw [move]
  exact h

lemma expandWord (ht : Transition ι A)
    (hb : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (w : Word) (hw : CompatibleWord ι A w) :
    ∃ a : CoefficientsAt p (weight p w), ∀ n, evalW ι A w n =
      a.sum fun v r => r.val • stableValue (A n) (ι (ZMod p) n) v := by
  let j := weight p w
  let F (n : ℕ) := orient n • regrade (Nat.add_comm n j) (evalW ι A w n)
  let u : Universal (ZMod p) (ZMod p) 0 j :=
    fun n => regrade (show j+(0+n) = j+n by omega) (F (0+n))
  have hu : compatible u := by
    intro m
    have aux (n : ℕ) (e : n=m) :
        RightSuspended (regrade (show j+n=j+m by omega) (F n))
          (pullH (arrow p n) (ZMod p) (j+m+1)
            (regrade (show j+(n+1)=j+(m+1) by omega) (F (n+1)))) := by
      subst m
      have step {d : ℕ} (hd : n+j = d) :
          RightSuspended (orient n • regrade hd (evalW ι A w n))
            (pullH (arrow p n) (ZMod p) (d+1) (orient (n+1) •
              regrade (show n+1+j=d+1 by omega) (evalW ι A w (n+1)))) := by
        subst d
        exact orient_step (j := j) _ rfl (hw n)
      exact step (Nat.add_comm n j)
    exact aux (0+m) (Nat.zero_add m)
  obtain ⟨a,ha⟩ := (coord_bij hb (Nat.lt_succ_self j)).2 (u (j+1))
  have eq := detected hu (coord_compat ht a) (Nat.lt_succ_self j) ha.symm
  refine ⟨a,fun n => ?_⟩
  have aux (m : ℕ) (e : m=n) (h : regrade (show j+m=j+n by omega) (F m) =
      regrade (show j+m=j+n by omega) (coordinates ι A a m)) : F n = coordinates ι A a n := by
    subst n; exact h
  have h := aux (0+n) (Nat.zero_add n) (congrFun eq n)
  apply (transport (U := space p n) p (Nat.add_comm n j)).injective
  exact (show Function.Involutive (fun x : Group p n (j+n) => orient n • x)
    from fun x => ModOperations.orient_cancel _ x).injective h

section Odd
open UniversalOddIndependence OddProductTestsSpec SmashSpec

lemma singletonTest (hp : p.Prime) (b : Word) (u : ℕ)
    (h : (b = [] ∧ u = 1) ∨ (b = [0] ∧ u = 0)) (w : Word) :
    (∀ f : Tuple → ZMod p, runTest p w f [u] = 0) ∨
    (w = [] ∧ u = 0) ∨
    ∃ k : ℕ, w = MilnorSpec.tower p k ++ b ∧ ∀ f : Tuple → ZMod p, runTest p w f [u] = f [p^k] := by
  induction w with
  | nil =>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inr ⟨0,rfl,by simp [runTest]⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  | cons i w ih =>
    rcases ih with z|⟨rfl,rfl⟩|⟨k,rfl,e⟩
    · left; intro f; rw [runTest,z]
    · have hb := (h.resolve_left (by simp)).1
      subst b
      by_cases hi : i = 0
      · subst i; exact Or.inr (Or.inr ⟨0,rfl,by simp [runTest,betaTest]⟩)
      · left; intro f; simp [runTest,hi,powerTest]
    · have pos := pow_pos hp.pos k
      by_cases hi : i = p^k
      · subst i
        right; right; refine ⟨k+1,rfl,fun f => ?_⟩
        rw [runTest,e]
        simp [hp.ne_zero,pos,powerTest,pow_succ']
      · left; intro f
        rw [runTest,e]
        by_cases hz : i = 0
        · simp [hz,betaTest,hp.ne_zero]
        · by_cases le : p^k ≤ i
          · simp [hz,powerTest,show i-p^k ≠ 0 by omega]
          · simp [hz,powerTest,le]

lemma oddDetector [Fact p.Prime] (hr : Represents ι) (hp : 2 < p)
    {P : Powers.{0} p} {B : Beta.{0} p} (hP : Laws P) (hB : IsBeta B)
    (b : Word) (u : ℕ) (h : (b = [] ∧ u = 1) ∨ (b = [0] ∧ u = 0)) (k : ℕ) :
    let n := tupleDegree [u]
    let A := fun n => powers P B n (by omega)
    ∃ f : ∀ d, Group p n d →+ ZMod p,
      (∀ d d' (e : d=d') x, f d' (regrade e x) = f d x) ∧
      ∀ w, f _ (evalW ι A w n) = if w = MilnorSpec.tower p k ++ b then 1 else 0 := by
  intro n A
  have pr : p.Prime := Fact.out
  have hn : 0 < n := by simp [n,tupleDegree,coordDeg]; split <;> omega
  have ha : ValidTuple p [u] := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Or.inr ⟨0,by simp⟩
    · exact Or.inl rfl
  have ht : ValidTuple p [p^k] := by
    intro i hi; exact Or.inr ⟨k,List.mem_singleton.mp hi⟩
  obtain ⟨W,hW,y,v,φ,hy,hs,hφ⟩ := realize_tuples hp hP hB hn [u] [p^k] ha ht rfl rfl
  obtain ⟨e,hf,_⟩ := hr (ZMod p) n W hW
  obtain ⟨z,hz⟩ := e.surjective y
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective z
  have hg : hPull (pointed g) (ZMod p) n (ι (ZMod p) n) = y := (hf g).symm.trans hz
  let F := fun d => φ.comp ((enter p (pt W) d).comp
    (hPull (pointed g) (ZMod p) d).toAddMonoidHom)
  refine ⟨F,by intro d d' e x; subst d'; rfl,fun w => ?_⟩
  change φ (enter p _ _ (hPull (pointed g) (ZMod p) _ (act (powers P B n _) _ w))) = _
  erw [← testAct_pull (by omega) hP hB,hg,coordOp_act,← hy,run_realized _ v ha hs φ _ hφ]
  have pos := pow_pos pr.pos k
  have towerRun (l : ℕ) (f : Tuple → ZMod p) :
      runTest p (MilnorSpec.tower p l ++ b) f [u] = f [p^l] := by
    induction l generalizing f with
    | zero => rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [MilnorSpec.tower,runTest,betaTest]
    | succ l ih =>
      have hl := pow_pos pr.pos l
      rw [MilnorSpec.tower,List.cons_append,runTest,ih]
      simp [pr.ne_zero,hl,powerTest,pow_succ']
  split
  · rename_i hw; rw [hw,towerRun]; simp [hit]
  · rename_i hw
    rcases singletonTest pr b u h w with z|⟨rfl,rfl⟩|⟨l,rfl,hl⟩
    · exact z _
    · simp [runTest,hit,Ne.symm pos.ne']
    · rw [hl]
      have ne : l ≠ k := by rintro rfl; exact hw rfl
      simp [hit,(Nat.pow_right_injective pr.two_le).ne ne]
end Odd

section Two
open JointGeometry.Homology.Specs (reducedHC)
open UniversalSquareStep (square local_square)
open CupSquaresSpec (localRed)
variable (S : SteenrodSpec.Squares) {Y : TopCat.{0}} {d : ℕ}

def Sparse (x : reducedHC (ZMod 2) Y d) : Prop :=
  ∀ i : ℕ, 0 < i → i ≠ d → S.reduced Y d i x = 0

lemma sparseTop {x : reducedHC (ZMod 2) Y d} (h : Sparse S (d := d) x) :
    Sparse S (d := d+d) (S.reduced Y d d x) := by
  intro i hi hne
  rcases lt_or_gt_of_ne hne with lt|gt
  · have eq := Adem.reducedRelations S Y d x i d hi (by omega)
    have castZero {a b : ℕ} (e : a=b) :
        JointGeometry.Cartan.Specs.regrade (fun j => reducedHC (ZMod 2) Y j) e 0 = 0 := by
      subst b; rfl
    have zero : AdemSpec.reducedCompose S Y d i d x = 0 := by
      rw [eq]
      apply Finset.sum_eq_zero
      intro r _
      unfold AdemSpec.reducedComponent AdemSpec.reducedCompose
      by_cases hr : r.val = 0
      · rw [S.laws.reduced_unstable Y (d+r.val) (i+d-r.val) (by omega),
          LinearMap.zero_apply,castZero,castZero,smul_zero]
      · rw [h r.val (by omega) (by omega),map_zero,castZero,castZero,smul_zero]
    have uncast {a b : ℕ} (e : a=b) (z : reducedHC (ZMod 2) Y a)
        (hz : JointGeometry.Cartan.Specs.regrade (fun j => reducedHC (ZMod 2) Y j) e z = 0) :
        z = 0 := by subst b; exact hz
    exact uncast (show d+d+i=d+(i+d) by omega) _ zero
  · rw [S.laws.reduced_unstable Y (d+d) i gt,LinearMap.zero_apply]

abbrev X₂ := K (ZMod 2) 1

def sparseClass (x : Group 2 1 d) :=
  Sparse S (Y := X₂.space) (d := d) (localRed S.M X₂ d x)

lemma sparseCast {a : ℕ} (e : a=d) {x : Group 2 1 a} (h : sparseClass S x) :
    sparseClass S (regrade e x) := by subst d; exact h

lemma castNe {p n a d : ℕ} (e : a=d) {x : Group p n a} :
    regrade e x ≠ 0 ↔ x ≠ 0 := by subst d; rfl

lemma squareNe {x : Group 2 1 d} {i : ℕ} (h : squares S 1 i d x ≠ 0) :
    S.reduced X₂.space d i (localRed S.M X₂ d x) ≠ 0 ∧ x ≠ 0 := by
  have ne : S.reduced X₂.space d i (localRed S.M X₂ d x) ≠ 0 := by
    rw [← local_square]
    intro hz
    apply h
    apply FirstSquare.loc_inj S X₂ (d+i)
    exact hz.trans (by simp only [localRed,map_zero])
  refine ⟨ne,?_⟩
  rintro rfl
  exact ne (by simp only [localRed,map_zero])

lemma towerDegree (k : ℕ) : degree 2 1 (tower 2 k) = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold degree at *
    rw [tower,weight,UniversalHomologySpec.shift,ite_eq_left rfl,pow_succ]; omega

lemma onlyTower (w : Word) (hw : 0 ∉ w) (hne : evalW ι (squares S) w 1 ≠ 0) :
    (∃ k, w = tower 2 k) ∧ sparseClass S (evalW ι (squares S) w 1) := by
  unfold evalW at *
  induction w with
  | nil =>
    refine ⟨⟨0,rfl⟩,?_⟩
    change sparseClass S (d := 1) (ι (ZMod 2) 1)
    intro i hi hne
    rw [S.laws.reduced_unstable X₂.space 1 i (by omega),LinearMap.zero_apply]
  | cons i w ih =>
    rw [act] at hne ⊢
    obtain ⟨h1,h2⟩ := squareNe S ((castNe _).mp hne)
    obtain ⟨⟨k,rfl⟩,hs⟩ := ih (by simp_all only [List.mem_cons,not_or]; tauto) h2
    have hi : i = degree 2 1 (tower 2 k) := by
      by_contra h
      exact h1 (hs i (Nat.pos_of_ne_zero (by rintro rfl; simp at hw)) h)
    subst i
    refine ⟨⟨k+1,by rw [towerDegree,tower]⟩,sparseCast S _ ?_⟩
    unfold sparseClass
    change Sparse S (Y := X₂.space) (d := degree 2 1 (tower 2 k) + degree 2 1 (tower 2 k))
      (localRed S.M X₂ _ (square S _ _ X₂ _))
    rw [local_square]
    exact sparseTop S hs

lemma towerNe (hr : Represents ι) (k : ℕ) :
    evalW ι (squares S) (tower 2 k) 1 ≠ 0 := by
  obtain ⟨c,hc,hb⟩ := ((UniversalHomology.calculation ι hr 1 (by decide)).1 S).1
  have eq (r : ℕ) : UniversalSquareStep.tower 1 [] r = tower 2 r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [UniversalSquareStep.tower,UniversalSquareStep.topWord,ih,towerDegree,tower]
  let D := degree 2 1 (UniversalSquareStep.tower 1 [] k)
  let t : UniversalSquareStep.TowerIndex 1 D := ⟨(⟨[],trivial,trivial⟩,k),rfl⟩
  let m := UniversalSquareStep.fiberMonomial t
  have nz : monomialValue c (squares S 1) (ι (ZMod 2) 1) m ≠ 0 := by
    intro h
    have e : Finsupp.single m (1 : ZMod 2) = 0 := by
      apply (hb D).2.1
      dsimp only
      rw [Finsupp.sum_single_index]
      · simp [h]
      · simp
    simp at e
  rw [UniversalSquareStep.fiber_value S hc _ t] at nz
  have hn := (castNe _).mp nz
  change act (squares S 1) (ι (ZMod 2) 1) (UniversalSquareStep.tower 1 [] k) ≠ 0 at hn
  rw [eq] at hn
  exact hn
end Two

def Evaluates (ι : Family.{0}) (A : ∀ n, Action p n) (w : Word)
    (a : CoefficientsAt p (weight p w)) : Prop :=
  ∀ n, evalW ι A w n = a.sum fun v r => r.val • stableValue (A n) (ι (ZMod p) n) v

lemma delta [Fact p.Prime] (hb : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    {w : Word} {a : CoefficientsAt p (weight p w)} (ha : Evaluates ι A w a)
    (v : StableWord p (weight p w)) (hw : admissible p w) :
    a v = if v.val = w then 1 else 0 := by
  classical
  let u : StableWord p (weight p w) := ⟨w,hw,rfl⟩
  let n := weight p w + 1
  have e : a = Finsupp.single u 1 := by
    apply (hb n (Nat.succ_pos _) _ (Nat.lt_succ_self _)).2.1
    dsimp only
    rw [← ha n,Finsupp.sum_single_index]
    · haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
      rw [ZMod.val_one,one_smul]; rfl
    · simp
  rw [e,Finsupp.single_apply]
  split
  · rename_i h; subst v; simp [u]
  · rename_i h
    exact (ite_eq_right (show v.val ≠ w from fun eq => h (Subtype.ext eq.symm))).symm

lemma oddCoeff [Fact p.Prime] (hr : Represents ι) (hp : 2 < p)
    {P : Powers.{0} p} {B : Beta.{0} p} (hP : Laws P) (hB : IsBeta B)
    {w : Word} {a : CoefficientsAt p (weight p w)}
    (ha : Evaluates ι (fun n => powers P B n (by omega)) w a)
    (b : Word) (u : ℕ) (h : (b = [] ∧ u = 1) ∨ (b = [0] ∧ u = 0))
    (k : ℕ) (v : StableWord p (weight p w)) (hv : v.val = tower p k ++ b) :
    a v = if w = tower p k ++ b then 1 else 0 := by
  obtain ⟨f,hf,he⟩ := oddDetector hr hp hP hB b u h k
  rw [← he w,ha, Finsupp.sum,map_sum]
  rw [Finset.sum_eq_single v]
  · rw [map_nsmul,stableValue,hf]
    erw [he v.val,ite_eq_left hv,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
  · intro z _ hz
    rw [map_nsmul,stableValue,hf]
    erw [he z.val,ite_eq_right (show z.val ≠ tower p k ++ b from fun e =>
      hz (Subtype.ext (e.trans hv.symm))),smul_zero]
  · intro hz
    rw [Finsupp.notMem_support_iff.mp hz, ZMod.val_zero,zero_smul,map_zero]

lemma validTwo {w : Word} (ha : admissible 2 w) : 0 ∉ w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [admissible] at ha
    have hi : i ≠ 0 := by rintro rfl; simp at ha
    simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hi,ih ha.2⟩

lemma miss (S : SteenrodSpec.Squares) (ι : Family.{0}) (k : ℕ) (w : Word)
    (hw : 0 ∉ w) (e : weight 2 w = weight 2 (tower 2 k)) (ne : w ≠ tower 2 k) :
    evalW ι (squares S) w 1 = 0 := by
  by_contra h
  obtain ⟨⟨l,rfl⟩,_⟩ := onlyTower S w hw h
  have eq : 2^l = (2:ℕ)^k := by
    rw [← towerDegree,← towerDegree,degree,degree,e]
  exact ne (congrArg _ (Nat.pow_right_injective (by decide : 2 ≤ 2) eq))

lemma twoCoeff (S : SteenrodSpec.Squares) (hr : Represents ι)
    {w : Word} (hw : 0 ∉ w) {a : CoefficientsAt 2 (weight 2 w)}
    (ha : Evaluates ι (squares S) w a)
    (k : ℕ) (v : StableWord 2 (weight 2 w)) (hv : v.val = tower 2 k) :
    a v = if w = tower 2 k then 1 else 0 := by
  have e := v.property.2
  rw [hv] at e
  by_cases he : w = tower 2 k
  · have adm : admissible 2 w := (hv.trans he.symm) ▸ v.property.1
    rw [delta (fun n hn => ((UniversalHomology.calculation ι hr n hn).1 S).2) ha v adm,
      ite_eq_left (hv.trans he.symm),ite_eq_left he]
  rw [ite_eq_right he]
  have eq := ha 1
  rw [miss S ι k w hw e.symm he,Finsupp.sum_eq_single v] at eq
  · rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (a v) with h|h
    · exact h
    rw [h,ZMod.val_one,one_smul,stableValue] at eq
    have hn := (castNe (congrArg (1 + ·) v.property.2)).mpr (show evalW ι (squares S) v.val 1 ≠ 0 by
      rw [hv]; exact towerNe S hr k)
    exact (hn eq.symm).elim
  · intro z _ hz
    have zero := miss S ι k z.val (validTwo z.property.1) (z.property.2.trans e.symm)
      (fun h => hz (Subtype.ext (h.trans hv.symm)))
    unfold evalW at zero
    rw [stableValue,zero]
    exact (by rw [show regrade (congrArg (1 + ·) z.property.2)
        (0 : Group 2 1 (degree 2 1 z.val)) = 0 from map_zero (transport 2 _),smul_zero])
  · simp

theorem result : MilnorExpansionSpec.result := by
  intro ι _ hr hs _
  constructor
  · intro S w hw
    have hb := fun n hn => ((UniversalHomology.calculation ι hr n hn).1 S).2
    obtain ⟨a,ha⟩ := expandWord (square_transition hs S) hb w (twoWord hs S w)
    exact ⟨a,ha,delta hb ha,twoCoeff S hr (hw rfl) ha,fun h => (h rfl).elim⟩
  · intro p pr ho hp P B hP hB w _
    haveI : Fact p.Prime := ⟨pr⟩
    have gt := lt_of_le_of_ne pr.two_le (Ne.symm hp)
    have hb := fun n hn => ((UniversalHomology.calculation ι hr n hn).2 p pr ho P B hP hB).2
    obtain ⟨a,ha⟩ := expandWord (odd_transition hs hp hP hB) hb w (oddWord hs hp hP hB w)
    refine ⟨a,ha,delta hb ha,?_,fun _ => oddCoeff hr gt hP hB ha [0] 0 (.inr ⟨rfl,rfl⟩)⟩
    simpa only [List.append_nil] using oddCoeff hr gt hP hB ha [] 1 (.inl ⟨rfl,rfl⟩)

end IndexGeometry.TOP05.MilnorExpansion
