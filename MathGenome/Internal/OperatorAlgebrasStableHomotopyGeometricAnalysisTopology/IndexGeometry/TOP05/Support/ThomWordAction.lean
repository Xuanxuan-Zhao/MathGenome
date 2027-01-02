import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomWordAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity

noncomputable section
namespace IndexGeometry.TOP05.ThomWordAction
open ThomWordActionSpec UniversalHomologySpec MilnorConvolutionSpec
open Finset.HasAntidiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {p : ℕ}

def bin (p n i : ℕ) : ℕ :=
  if p = 2 then if i % 2 = 0 then n.choose (i/2) else 0 else n.choose i

lemma vand (p n m i : ℕ) : bin p (n+m) i =
    ∑ t ∈ antidiagonal i, bin p n t.1 * bin p m t.2 := by
  by_cases h : p = 2
  · subst p
    by_cases hi : i % 2 = 0
    · rw [bin,ite_eq_left rfl,ite_eq_left hi,Nat.add_choose_eq]
      let f := fun t : ℕ × ℕ => (2*t.1,2*t.2)
      have inj : Function.Injective f := by
        rintro ⟨a,b⟩ ⟨c,d⟩ e
        simp [f] at e
        exact Prod.ext e.1 e.2
      let s := antidiagonal (i/2)
      have sub : s.image f ⊆ antidiagonal i := by
        intro t ht
        obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp ht
        have : a+b=i/2 := mem_antidiagonal.mp hab
        apply mem_antidiagonal.mpr
        simp only [f]; omega
      rw [← Finset.sum_subset sub,Finset.sum_image inj.injOn]
      · simp [bin,f,s]
      · rintro ⟨a,b⟩ hab hn
        have : a+b=i := mem_antidiagonal.mp hab
        by_cases ha : a%2=0
        · exfalso
          apply hn
          exact Finset.mem_image.mpr ⟨(a/2,b/2),mem_antidiagonal.mpr (by dsimp; omega),
            Prod.ext (by simp only [f]; omega) (by simp only [f]; omega)⟩
        · simp [bin,ha]
    · rw [bin,ite_eq_left rfl,ite_eq_right hi,eq_comm]
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      have : a+b=i := mem_antidiagonal.mp hab
      by_cases ha : a%2=0
      · simp [bin,show b%2 ≠ 0 by omega]
      · simp [bin,ha]
  · simp [bin,h,Nat.add_choose_eq]

def count (p n : ℕ) : Word → ℕ
  | [] => 1
  | 0 :: _ => 0
  | (i+1) :: w => bin p (n + weight p w / 2) (i+1) * count p n w

def scalar (p n : ℕ) : Fn p := fun w => count p n w

lemma step (p n i : ℕ) (w : Word) : scalar p n (takePower i w) =
    (bin p (n + weight p w / 2) i : ZMod p) * scalar p n w := by
  cases i with
  | zero => simp [scalar,bin,takePower]
  | succ i => simp [scalar,count,takePower]

lemma parity {n : ℕ} {w : Word} (h : scalar p n w ≠ 0) :
    weight p w % 2 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i with
    | zero => simp [scalar,count] at h
    | succ i =>
      rw [← show takePower (i+1) w = (i+1)::w by rfl,step] at h
      have he := ih (right_ne_zero_of_mul h)
      rw [weight,shift,ite_eq_right (Nat.succ_ne_zero i)]
      split
      · rename_i hp
        have := left_ne_zero_of_mul h
        by_cases e : (i+1)%2=0
        · omega
        · simp [bin,hp,e] at this
      · rw [mul_assoc,Nat.add_mod]; simp [he]

lemma congrSplit [Fact p.Prime] (w : Word) (f g : Word → Word → ZMod p)
    (h : ∀ a b, weight p a + weight p b = weight p w → f a b = g a b) :
    splitSum p w f = splitSum p w g := by
  have hz := MilnorConvolution.homogeneous (p := p) w
    (fun a b => f a b + (-1) * g a b) (fun a b e => by simp [h a b e])
  rw [MilnorProduct.splitAdd,MilnorProduct.splitScale,neg_one_mul,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

lemma cartan (p n m : ℕ) [Fact p.Prime] (w : Word) :
    convolution p (scalar p n) (scalar p m) w = scalar p (n+m) w := by
  induction w with
  | nil => simp [convolution,splitSum,scalar,count]
  | cons i w ih =>
    cases i with
    | zero =>
      change MilnorConvolution.B (convolution p _ _) w = _
      have z (n : ℕ) : MilnorConvolution.B (scalar p n) = 0 := by
        funext a; simp [MilnorConvolution.B,scalar,count]
      rw [MilnorConvolution.BC,z,z]
      simp [scalar,count]
    | succ i =>
      rw [← show takePower (i+1) w = (i+1)::w by rfl,step p (n+m),← ih]
      rw [show takePower (i+1) w = (i+1)::w by rfl]; simp only [convolution,splitSum]
      rw [← MilnorProduct.splitFinite,← MilnorProduct.splitScale]
      apply congrSplit
      intro a b e
      simp only [step]
      by_cases ha : scalar p n a = 0
      · simp [ha]
      by_cases hb : scalar p m b = 0
      · simp [hb]
      have ea := parity ha
      have eb := parity hb
      rw [show n+m+weight p w/2 = (n+weight p a/2)+(m+weight p b/2) by omega,
        vand,Nat.cast_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.cast_mul]
      ring

open ThomComoduleSpec MilnorSpec
def headIdx (p j : ℕ) := if p = 2 then 2*p^j else p^j

lemma lineNext (p j : ℕ) : lineWord p (j+1) = headIdx p j :: lineWord p j := by
  by_cases hp : p = 2 <;> simp [lineWord,headIdx,hp,tower]

lemma headPos (hp : p.Prime) (j : ℕ) : 0 < headIdx p j := by
  have := hp.pos
  unfold headIdx; split <;> positivity

lemma lineWeight (hp : p.Prime) (j : ℕ) :
    2 + weight p (lineWord p j) = 2*p^j := by
  induction j with
  | zero => simp [lineWord,tower,weight]
  | succ j ih =>
    rw [lineNext,weight,shift,ite_eq_right (headPos hp j).ne',pow_succ]
    by_cases h : p = 2
    · subst p; simp only [headIdx,ite_true]; omega
    · simp only [headIdx,h,ite_false]
      have e : p^j*p = p^j*(p-1)+p^j := by
        conv_lhs => rhs; rw [← Nat.sub_add_cancel hp.one_le]
        ring
      rw [e,mul_assoc]; omega

lemma topBin (hp : p.Prime) (j i : ℕ) (hi : i ≠ 0) :
    (bin p (p^j) i : ZMod p) = if i = headIdx p j then 1 else 0 := by
  by_cases h : p = 2
  · simp only [bin,headIdx,h,ite_true]
    split_ifs with a b b
    · rw [show i/2 = 2^j by omega,Nat.choose_self,Nat.cast_one]
    · subst p
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow (by omega) (by omega : i/2 ≠ 2^j))
    · omega
    · simp
  · simp only [bin,headIdx,h,ite_false]
    split
    · subst i; simp
    · exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow hi (by assumption))
lemma onTower (hp : p.Prime) (w : Word) :
    scalar p 1 w = delta p (lineWord p w.length) w := by
  induction w with
  | nil => simp [scalar,count,delta,lineWord,tower]
  | cons i w ih =>
    rw [List.length_cons,lineNext]
    cases i with
    | zero =>
      simp [scalar,count,delta,(headPos hp w.length).ne]
    | succ i =>
      rw [← show takePower (i+1) w = (i+1)::w by rfl,step,ih]
      by_cases h : w = lineWord p w.length
      · have e := lineWeight hp w.length
        rw [← h] at e
        rw [show 1 + weight p w / 2 = p^w.length by omega,topBin hp _ _ (Nat.succ_ne_zero _)]
        simp only [delta,takePower,ite_eq_right (Nat.succ_ne_zero i),List.cons.injEq,
          ite_eq_left h,and_iff_left h,mul_one]
      · simp [delta,h,takePower]

def sliced (p n m : ℕ) : Fn p := fun w =>
  if 2*n + weight p w = 2*m then scalar p n w else 0

lemma firstSlice (hp : p.Prime) (m : ℕ) : entry p m = sliced p 1 m := by
  classical
  have powTest (j : ℕ) :
      power p (delta p (tower p j)) (if p = 2 then 2 else 1) = delta p (lineWord p j) := by
    by_cases h : p = 2
    · subst p
      simpa [lineWord] using MilnorConvolution.frobeniusTower 2 hp j 1
    · simpa [lineWord,h] using MilnorConvolution.frobeniusTower p hp j 0
  funext w
  unfold entry sliced
  rw [onTower hp]
  split <;> rename_i h
  · rw [powTest]
    have e := h.choose_spec
    by_cases a : w = lineWord p h.choose
    · subst w
      have l : ∀ j, (lineWord p j).length = j := by
        intro j; induction j with
        | zero => simp [lineWord,tower]
        | succ j ih => rw [lineNext,List.length_cons,ih]
      rw [l,ite_eq_left (show 2*1 + weight p (lineWord p h.choose) = 2*m by have := lineWeight hp h.choose; omega)]
    · rw [show delta p (lineWord p h.choose) w = 0 from ite_eq_right a]
      split
      · rename_i hw
        by_cases b : w = lineWord p w.length
        · have eq := lineWeight hp w.length
          rw [← b] at eq
          have ej : w.length = h.choose := Nat.pow_right_injective hp.one_lt (show p^w.length = p^h.choose by omega)
          exact (a (b.trans (congrArg (lineWord p) ej))).elim
        · exact (ite_eq_right b).symm
      · rfl
  · split
    · rename_i hw
      by_cases b : w = lineWord p w.length
      · have eq := lineWeight hp w.length
        rw [← b] at eq
        exact (h ⟨w.length,by omega⟩).elim
      · exact (ite_eq_right b).symm
    · rfl
theorem coeffScalar (hp : p.Prime) (k m : ℕ) :
    coefficient p k m = sliced p (k+1) m := by
  have : Fact p.Prime := ⟨hp⟩
  induction k generalizing m with
  | zero => exact firstSlice hp m
  | succ k ih =>
    funext w
    simp only [coefficient,ih,firstSlice hp,Finset.sum_apply,convolution]
    rw [← MilnorProduct.splitFinite]
    change _ = if 2*(k+1+1) + weight p w = 2*m then scalar p (k+1+1) w else 0
    rw [← cartan]
    split
    · rename_i h
      apply congrSplit
      intro a b e
      by_cases ha : scalar p (k+1) a = 0
      · simp [sliced,ha]
      by_cases hb : scalar p 1 b = 0
      · simp [sliced,hb]
      have ea := parity ha
      have eb := parity hb
      rw [Finset.sum_eq_single_of_mem (k+1+weight p a/2,1+weight p b/2)
        (mem_antidiagonal.mpr (by dsimp; omega))]
      · simp only [sliced,ite_eq_left (show 2*(k+1)+weight p a = 2*(k+1+weight p a/2) by omega),
          ite_eq_left (show 2*1+weight p b = 2*(1+weight p b/2) by omega)]
      · rintro ⟨i,j⟩ _ ne
        simp only [sliced,ne_eq,Prod.mk.injEq] at *
        split_ifs <;> first | omega | simp
    · rename_i h
      apply MilnorConvolution.homogeneous
      intro a b e
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ ht
      have : i+j=m := mem_antidiagonal.mp ht
      simp only [sliced]
      split_ifs <;> first | omega | simp
open OddPowerSpec ProductSpec ThomLevels SmashSpec EMRepresentSpec
open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains

variable {X : Pair.{0}} {n m l : ℕ}

lemma regrade_twice (e : n=m) (f : m=l) (x : Coh p X n) :
    regrade f (regrade e x) = regrade (e.trans f) x := by subst m l; rfl


lemma regrade_nsmul (e : n=m) (c : ℕ) (x : Coh p X n) :
    regrade e (c • x) = c • regrade e x := by subst m; rfl

lemma natOf {a : ∀ X : Pair.{0}, Letters p X} {L : ∀ n, Action p n}
    (h : ∀ {Y : BasedSpace.{0}} {n : ℕ} (f : BasedMap Y (K (ZMod p) n))
      (x : UniversalHomologySpec.Group p n n) w,
      run (a (pt Y)) (pullH f (ZMod p) n x) w = pullH f (ZMod p) _ (act (L n) x w)) :
    natural a L := by
  intro Y n f x
  refine ⟨h f x,?_⟩
  intro j v
  rw [h,stableValue]
  exact (OddPower.pull_grade (pointed f) _ _).symm

lemma natSq (S : SteenrodSpec.Squares) : natural (squareLetters S) (squares S) := by
  apply natOf
  intro Y n f x w
  rw [← MilnorProduct.pullsTwo S f x w]
  induction w with
  | nil => rfl
  | cons i w ih => rw [run,MilnorProduct.sqWord,ih]; rfl

lemma natOdd (hp : p ≠ 2) {P : Powers.{0} p} {B : Beta.{0} p}
    (hP : Laws P) (hB : IsBeta B) :
    natural (powerLetters hp P B) (fun n => powers P B n hp) := by
  apply natOf
  intro Y n f x w
  refine Eq.trans ?_ (UniversalOddIndependence.testAct_pull hp hP hB (pointed f) x w)
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [run,UniversalOddIndependence.testAct,ih,powerLetters]
    split <;> rw [regrade_twice]

open ThomHomologySpec OrdinarySpec P202Specs.UniversalCoefficientsCohomology in
lemma descent (A : Utower) (i : ℕ) (b : Tables A)
    (e : BP p A 1 i ≃ₗ[ℤ] (ThomHomologySpec.Mono 1 i →₀ ZMod p))
    (he : ∀ x, e (red p A 1 i x) = Finsupp.mapRange (modMap p) (map_zero _) ((b 1 i (by decide)).repr x)) :
    ∃ ev : Coh p (pt (A.level 1)) (dim i) →ₗ[ℤ] BP p A 1 i →ₗ[ℤ] ZMod p,
      (∀ v z, ev v (red p A 1 i z) = lineEval v z) ∧
      ∀ v, (∀ t, ev v (red p A 1 i (b 1 i (by decide) t)) = 1) → Function.Injective (ev v) := by
  let F : Coh p (pt (A.level 1)) (dim i) →ₗ[ℤ] B A 1 i →ₗ[ℤ] ZMod p :=
    (evaluation ℤ (ZMod p) (sing.obj (T A 1)) (dim i)).comp
      (BocksteinSpec.back (projection sing (pt (A.level 1))) (ZMod p) (dim i)).hom
  let t := ThomHomology.oneWord i
  let g := (Finsupp.lapply t : (_ →₀ ZMod p) →ₗ[ℤ] ZMod p).comp e.toLinearMap
  let v0 := b 1 i (by decide) t
  let ev := ((LinearMap.mul ℤ (ZMod p)).comp (F.flip v0)).compl₂ g
  have E (v z) : ev v z = F v v0 * e z t := rfl
  have H (v z) : ev v (red p A 1 i z) = lineEval v z := by
    suffices (ev v).comp (red p A 1 i) = F v from DFunLike.congr_fun this z
    apply (b 1 i (by decide)).ext
    intro j
    rw [ThomHomology.oneWord_unique i j,LinearMap.comp_apply,E,he]
    simp [t,v0,modMap]
  refine ⟨ev,H,?_⟩
  intro v hv z y h
  have one : F v v0 = 1 := (H v v0).symm.trans (hv t)
  rw [E,E,one,one_mul,one_mul] at h
  apply e.injective
  ext j
  rw [ThomHomology.oneWord_unique i j]
  exact h
def Matches (d : Cups p X) (u : Coh p X 2) {n : ℕ} (v : Coh p X n) (c : ℕ) : Prop :=
  (c = 0 ∧ v = 0) ∨ ∃ (k : ℕ) (e : (k+1)*2 = n), v = c • regrade e (iterateCup d u k)

lemma transport {d : Cups p X} {u : Coh p X 2} {v : Coh p X n} {c : ℕ}
    (h : Matches d u v c) (e : n=m) : Matches d u (regrade e v) c := by subst m; exact h

lemma scaleMatch {d : Cups p X} {u : Coh p X 2} {v : Coh p X n} {c : ℕ}
    (h : Matches d u v c) (b : ℕ) : Matches d u (b • v) (c*b) := by
  rcases h with ⟨rfl,rfl⟩|⟨k,e,rfl⟩
  · exact Or.inl ⟨zero_mul _,smul_zero _⟩
  · exact Or.inr ⟨k,e,by rw [smul_smul,mul_comm]⟩

def Rule (a : Letters p X) (d : Cups p X) (u : Coh p X 2) : Prop :=
  (∀ i n c (v : Coh p X n), a i n ((c : ℕ) • v) = c • a i n v) ∧
  ∀ i k, (p = 2 → i ≠ 0) →
    Matches d u (a i _ (iterateCup d u k)) (if i = 0 then 0 else bin p (k+1) i)

lemma advance {a : Letters p X} {d : Cups p X} {u : Coh p X 2}
    (h : Rule a d u) {v : Coh p X n} {c : ℕ} (hv : Matches d u v c)
    (i : ℕ) (hi : p = 2 → i ≠ 0) :
    Matches d u (a i n v) ((if i = 0 then 0 else bin p (n/2) i)*c) := by
  rcases hv with ⟨rfl,rfl⟩|⟨k,e,rfl⟩
  · exact Or.inl ⟨mul_zero _,by simpa using h.1 i n 0 (0 : Coh p X n)⟩
  · subst n
    rw [h.1,show (k+1)*2/2 = k+1 by omega]
    exact scaleMatch (h.2 i k hi) c

lemma words {a : Letters p X} {d : Cups p X} {u : Coh p X 2}
    (h : Rule a d u) (k : ℕ) (w : Word) (hw : p = 2 → 0 ∉ w) :
    Matches d u (run a (iterateCup d u k) w) (count p (k+1) w) := by
  induction w with
  | nil => exact Or.inr ⟨k,rfl,(one_smul ℕ _).symm⟩
  | cons i w ih =>
    have H := advance h (ih fun e h0 => hw e (List.mem_cons_of_mem _ h0)) i
      (fun e hi => hw e (by simp [hi]))
    rw [show degree p ((k+1)*2) w / 2 = k+1 + weight p w/2 by unfold degree; omega] at H
    rw [run]
    apply transport
    cases i <;> simpa only [count,ite_true,Nat.succ_ne_zero,ite_false,zero_mul] using H
variable {A : Utower}
def Normal (b : ThomHomologySpec.Tables A) (u : Coh p (pt (A.level 1)) 2)
    (ev : Pairing p A) : Prop :=
  ∀ d : Cups p (pt (A.level 1)), IsCup d → ∀ i t,
    ev i (regrade (show (i+1)*2 = dim i by unfold dim ThomHomologySpec.deg; omega)
      (iterateCup d u i)) (red p A 1 i (b 1 i (by decide) t)) = 1

lemma evaluate (hp : p.Prime) {b : ThomHomologySpec.Tables A}
    {u : Coh p (pt (A.level 1)) 2} {ev : Pairing p A}
    (H : Normal b u ev) {a : Letters p (pt (A.level 1))}
    (ha : ∀ d, IsCup d → Rule a d u) : computes b u ev a := by
  intro d hd k i t w hw
  rw [coeffScalar hp]
  unfold sliced
  by_cases e : degree p ((k+1)*2) w = dim i
  · rw [dite_eq_left e,ite_eq_left (by unfold degree dim ThomHomologySpec.deg at e; omega)]
    have h := transport (words (ha d hd) k w hw) e
    unfold scalar
    rcases h with ⟨hc,hv⟩|⟨j,hj,hv⟩
    · rw [hv,hc,map_zero,LinearMap.zero_apply,Nat.cast_zero]
    · have : j = i := by unfold dim ThomHomologySpec.deg at hj; omega
      subst j
      rw [hv,map_nsmul,LinearMap.smul_apply,H d hd i t,nsmul_eq_mul,mul_one]
  · rw [dite_eq_right e,ite_eq_right (by unfold degree dim ThomHomologySpec.deg at e; omega)]

/-- Admissible basis tests always satisfy the word restriction in computes. -/
lemma validOfAdmissible {w : Word} (hw : admissible p w) : p = 2 → 0 ∉ w := by
  rintro rfl
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [admissible] at hw
    intro h
    rcases List.mem_cons.mp h with h|h
    · subst i
      simp at hw
    · exact ih hw.2 h

theorem matrix : ThomWordActionSpec.matrix := by
  intro powerH lineH modH
  refine ⟨natSq,fun _ _ h _ _ hP hB => natOdd h hP hB,modH,?_⟩
  intro p hp A R hf hb hc hs c x b hg hr
  obtain ⟨u,hu⟩ := lineH p hp A R c x b hg
  choose ev hev using fun i => descent A i b (hr.1 1 i (by decide)).choose
    (hr.1 1 i (by decide)).choose_spec.1
  have hn : Normal b u ev := by
    intro d hd i t
    rw [(hev i).1]
    exact (hu i t).1 d hd
  refine ⟨u,ev,fun i => (hev i).1,⟨_,OddPower.cups_spec p _⟩,
    fun d hd i => ⟨hn d hd i,(hev i).2 _ (hn d hd i)⟩,?_,?_⟩
  · intro h S
    subst p
    apply evaluate hp hn
    intro d hd
    have H := (powerH A R hf hb hc hs c).1 S d hd u
    constructor
    · intro i n r v
      simp only [squareLetters,map_nsmul]
    · intro i k hi
      rw [ite_eq_right (hi rfl)]
      by_cases e : i % 2 = 0
      · obtain ⟨j,rfl⟩ : ∃ j, i = 2*j := ⟨i/2,by omega⟩
        refine Or.inr ⟨k+j,by simp [UniversalHomologySpec.shift]; omega,?_⟩
        simpa [bin] using (H k j).1
      · obtain ⟨j,rfl⟩ : ∃ j, i = 2*j+1 := ⟨i/2,by omega⟩
        exact Or.inl ⟨by simp [bin],(H k j).2⟩
  · intro h P B hP
    apply evaluate hp hn
    intro d hd
    have H := (powerH A R hf hb hc hs c).2 p hp P hP d hd u
    constructor
    · intro i n r v
      unfold powerLetters
      split <;> rw [map_nsmul,regrade_nsmul]
    · intro i k _
      unfold powerLetters
      by_cases hi : i = 0
      · rw [dite_eq_left hi,ite_eq_left hi]
        exact transport (Or.inl ⟨rfl,(H k i).2 B⟩) _
      · rw [dite_eq_right hi,ite_eq_right hi]
        apply transport
        refine Or.inr ⟨k+i*(p-1),by unfold OddPowerSpec.deg; ring,?_⟩
        simpa [bin,h] using (H k i).1

end IndexGeometry.TOP05.ThomWordAction
