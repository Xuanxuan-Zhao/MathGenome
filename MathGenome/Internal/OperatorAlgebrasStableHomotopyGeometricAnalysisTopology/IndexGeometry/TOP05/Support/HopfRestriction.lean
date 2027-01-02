import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverTransgression
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.HopfCoverColumns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfRestriction

/-! Restriction to an exterior primitive in a finite connected Hopf algebra.

Use the finite lattice of graded dual coordinate algebras. In each cover
the base chain condition bounds the filtration needed to kill boundaries.
This turns high transgressions into permanent classes. An even power
shifts the leading ideals, giving the chain condition in the larger algebra.
At the first cover detecting the primitive, use the unsquared classes,
whose lengths can be taken to be the requested powers of the prime. -/

noncomputable section
namespace IndexGeometry.TOP05.HopfRestriction
open HopfRestrictionSpec HopfSeries
open HopfSeries.Transgression (leibniz diff_diff cup_assoc)

variable {p : ℕ} {I : Type} [Fintype I] {A : Tables p I} {q : I} {s t : ℕ}

theorem differential_replicate (hq : Exterior A q) (x : List I → ZMod p) (n : ℕ) :
    differential A x (List.replicate n q) = 0 := by
  induction n generalizing x with
  | zero => simp [differential]
  | succ n ih =>
    cases n with
    | zero => simp [List.replicate_succ, differential]
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ, differential,
        ← List.replicate_succ, ih]
      simp [hq.2.1]

variable [DecidableEq I]

def projected (A : Tables p I) (q : I) (s : ℕ) (x : List I → ZMod p) (w : List I) :=
  if w.length = s ∧ (w.map A.deg).sum = s*A.deg q ∧ A.e ∉ w then x w else 0

lemma diff_project (ha : Hopf A) (q : I) (s : ℕ) (x : List I → ZMod p)
    (w : List I) (hn : A.e ∉ w) :
    differential A (projected A q s x) w =
    if w.length = s+1 ∧ (w.map A.deg).sum = s*A.deg q then differential A x w else 0 := by
  suffices h : ∀ (v u : List I), A.e ∉ u ++ v →
      differential A (fun l => projected A q s x (u ++ l)) v =
      if (u ++ v).length = s+1 ∧ ((u ++ v).map A.deg).sum = s*A.deg q then
        differential A (fun l => x (u ++ l)) v else 0 by
    simpa using h w [] (by simpa)
  intro v
  induction v with
  | nil => simp [differential]
  | cons i l ih =>
    cases l with
    | nil => simp [differential]
    | cons j l =>
      intro u hu
      have hh := ih (u ++ [i]) (by simpa using hu)
      simp only [List.append_assoc,List.singleton_append] at hh
      rw [differential,hh,differential]
      simp only [List.mem_append,List.mem_cons,not_or] at hu
      split
      · rename_i ht
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        by_cases hm : A.m i j k = 0
        · simp [hm]
        have hk : A.e ≠ k := by
          rintro rfl; exact hm (prod_unit ha _ _ (.inl (Ne.symm hu.2.1)))
        have hd := ha.mul_deg _ _ _ hm
        rw [projected,ite_eq_left_of_eq_true]
        apply eq_true
        simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
          List.sum_append,List.sum_cons] at ht ⊢
        exact ⟨by omega,by omega,by simp [hu.1,hk,hu.2.2.2]⟩
      · rename_i ht
        rw [sub_zero]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hm : A.m i j k = 0
        · simp [hm]
        have hd := ha.mul_deg _ _ _ hm
        rw [projected,ite_eq_right_of_eq_false,mul_zero]
        apply eq_false
        simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
          List.sum_append,List.sum_cons] at ht ⊢
        omega

/-! Ascending chains in a filtered cobar extension. We work with homogeneous
pieces and retain all functions vanishing on normalized inputs, so that
membership is independent of the choice of degenerate components. -/
namespace Cobar
variable (A)

def closed : Space p I := (Invisible A).comap (diffEnd A)

def cycles (C : Pieces p I) (s : ℕ) := C s ⊓ closed A

structure IsIdeal (C J : Pieces p I) : Prop where
  sub : J ≤ cycles A C
  degenerate : ∀ s, Invisible A ≤ J s
  exacts : ∀ s x, x ∈ C s → differential A x ∈ J (s+1)
  left : ∀ s t x y, x ∈ cycles A C s → y ∈ J t → cup s x y ∈ J (s+t)

def ACC (C : Pieces p I) : Prop :=
  ∀ J : ℕ → Pieces p I, Monotone J → (∀ r, IsIdeal A C (J r)) →
    ∃ b, ∀ r ≥ b, J r ≤ J b

variable {A} {B C J : Pieces p I} {x y : Co p I} {n i j k : ℕ}

lemma closed_cup (hx : x ∈ closed A) (hy : y ∈ closed A) (s : ℕ) :
    cup s x y ∈ closed A := by
  change differential A x ∈ Invisible A at hx
  change differential A y ∈ Invisible A at hy
  change differential A (cup s x y) ∈ Invisible A
  intro w hw
  rw [leibniz,inv_cup_left hx _ y w hw,inv_cup_right hy _ x w hw,mul_zero,add_zero]

lemma diff_closed (ha : Hopf A) (x : Co p I) : differential A x ∈ closed A :=
  show differential A (differential A x) ∈ Invisible A from fun w _ => diff_diff ha x w

omit [Fintype I] [DecidableEq I] in
def timesRight (s : ℕ) (y : Co p I) : Module.End (ZMod p) (Co p I) where
  toFun x := cup s x y
  map_add' x z := by funext w; simp [cup,add_mul]
  map_smul' a x := by funext w; simp [cup,mul_assoc]

lemma cup_diff_right (hx : x ∈ closed A) (y : Co p I) (s : ℕ) :
    cup s x (differential A y) - differential A ((-1 : ZMod p)^s • cup s x y) ∈
      Invisible A := by
  change differential A x ∈ Invisible A at hx
  intro w hw
  change cup s x (differential A y) w -
    differential A (fun v => (-1)^s * cup s x y v) w = 0
  rw [differential_scalar,leibniz,inv_cup_left hx _ y w hw,zero_add,← mul_assoc,← mul_pow]
  simp

omit [Fintype I] [DecidableEq I] in
lemma in_of_sub {V : Space p I} (h : x-y ∈ V) (hy : y ∈ V) : x ∈ V := by
  simpa using V.add_mem h hy

omit [Fintype I] [DecidableEq I] in
lemma sub_of_in {V : Space p I} (h : x-y ∈ V) (hx : x ∈ V) : y ∈ V := by
  simpa using V.sub_mem hx h

/-- F 0 is the zero piece, F (i+1) contains terms up to index i.
The index counts vertical cohomological degree. -/
structure Filtered (A : Tables p I) (B C : Pieces p I) where
  F : ℕ → Pieces p I
  base : F 1 = B
  bottom : ∀ s, F 0 s = Invisible A
  mono : Monotone F
  sub : ∀ i, F i ≤ C
  exhaustive : ∀ n x, x ∈ C n → ∃ i, x ∈ F i n
  diff : ∀ i s x, x ∈ F i s → differential A x ∈ F i (s+1)
  mul : ∀ i j s t x y, x ∈ F (i+1) s → y ∈ F (j+1) t → cup s x y ∈ F (i+j+1) (s+t)

namespace Filtered
variable (P : Filtered A B C)
omit [DecidableEq I] in
lemma degenerate (i s : ℕ) : Invisible A ≤ P.F i s := by
  rw [← P.bottom s]
  exact P.mono (Nat.zero_le i) s

omit [DecidableEq I] in
include P in
lemma base_sub : B ≤ C := by rw [← P.base]; exact P.sub 1

omit [DecidableEq I] in
lemma mul_base (hx : x ∈ B s) (hy : y ∈ P.F i t) :
    cup s x y ∈ P.F i (s+t) := by
  cases i with
  | zero => rw [P.bottom] at hy ⊢; exact inv_cup_right hy s x
  | succ i =>
    have h := P.mul 0 i s t x y (by rw [P.base]; exact hx) hy
    simpa using h

/-- Filtered exact cochains, including arbitrary values on degenerate inputs. -/
def bounds (i : ℕ) : Pieces p I
  | 0 => Invisible A
  | n+1 => Invisible A ⊔ (P.F i n).map (diffEnd A)

lemma bounds_inv (i n : ℕ) : Invisible A ≤ P.bounds i n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_left

lemma bounds_in (hx : x ∈ P.F i s) : differential A x ∈ P.bounds i (s+1) :=
  Submodule.mem_sup_right ⟨x,hx,rfl⟩

lemma bounds_mono (h : i ≤ j) : P.bounds i ≤ P.bounds j := by
  rintro (_|n)
  · exact le_rfl
  · exact sup_le_sup le_rfl (Submodule.map_mono (P.mono h n))

lemma bounds_sub (i : ℕ) : P.bounds i ≤ P.F i := by
  rintro (_|n)
  · exact P.degenerate i 0
  · refine sup_le (P.degenerate i _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact P.diff i n z hz

lemma bounds_ideal (hJ : IsIdeal A C J) (i : ℕ) : P.bounds i ≤ J := by
  rintro (_|n)
  · exact hJ.degenerate _
  · refine sup_le (hJ.degenerate _) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hJ.exacts _ z (P.sub i _ hz)

lemma mul_bound (hx : x ∈ cycles A B s) (hy : y ∈ P.bounds i t) :
    cup s x y ∈ P.bounds i (s+t) := by
  cases t with
  | zero => exact P.bounds_inv _ _ (inv_cup_right hy s x)
  | succ t =>
    obtain ⟨a,ha,b,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    change cup s x (a+differential A z) ∈ P.bounds i (s+t+1)
    have e : cup s x (a+differential A z) = cup s x a + cup s x (differential A z) := by
      funext w; simp [cup,mul_add]
    rw [e]
    refine Submodule.add_mem _ (P.bounds_inv _ _ (inv_cup_right ha s x)) ?_
    exact in_of_sub (P.bounds_inv _ _ (cup_diff_right hx.2 z s))
      (P.bounds_in ((P.F i (s+t)).smul_mem _ (P.mul_base hx.1 hz)))

def kernelRow (i : ℕ) : Pieces p I := fun n => cycles A B n ⊓ P.bounds (i+1) n

lemma kernelRow_ideal (ha : Hopf A) (hB : HopfSeries.Algebra A B) (i : ℕ) :
    IsIdeal A B (P.kernelRow i) := by
  constructor
  · exact fun _ _ h => h.1
  · intro s x hx
    exact ⟨⟨hB.degenerate _ hx, inv_diff ha hx⟩,P.bounds_inv _ _ hx⟩
  · intro s x hx
    exact ⟨⟨hB.diff _ _ hx,diff_closed ha _⟩,
      P.bounds_mono (Nat.le_add_left 1 i) _ (P.bounds_in (i := 1) (by rw [P.base]; exact hx))⟩
  · intro s t x y hx hy
    exact ⟨⟨hB.mul _ _ _ _ hx.1 hy.1.1,closed_cup hx.2 hy.1.2 _⟩,P.mul_bound hx hy.2⟩

/-- Noetherianity of the base bounds the filtration needed to make
any base class exact if it becomes exact in the larger algebra. -/
lemma uniform_primitive (ha : Hopf A) (hB : HopfSeries.Algebra A B) (acc : ACC A B) :
    ∃ b, ∀ k ≥ b, ∀ z ∈ P.F (k+1) k, differential A z ∈ B (k+1) →
      ∃ v ∈ P.F k k, z - v ∈ closed A := by
  have hm : Monotone P.kernelRow := fun _ _ h _ _ hx =>
    ⟨hx.1,P.bounds_mono (Nat.succ_le_succ h) _ hx.2⟩
  obtain ⟨b,hb⟩ := acc P.kernelRow hm (P.kernelRow_ideal ha hB)
  refine ⟨b+1,?_⟩
  intro k hk z hz hd
  have dz : differential A z ∈ P.kernelRow k (k+1) :=
    ⟨⟨hd,diff_closed ha _⟩,P.bounds_in hz⟩
  obtain ⟨a,ha',_,⟨v,hv,rfl⟩,he⟩ := Submodule.mem_sup.mp (hb k (by omega) _ dz).2
  refine ⟨v,P.mono hk _ hv,?_⟩
  change differential A (z-v) ∈ Invisible A
  have e : differential A (z-v) = a := by
    change a + differential A v = differential A z at he
    rw [show differential A (z-v) = differential A z - differential A v from funext (diff_sub _ _ _),
      ← he,add_sub_cancel_right]
  rw [e]
  exact ha'

def remainder (i : ℕ) : Pieces p I := fun n => P.bounds (i+1) n ⊔ P.F i n

lemma rem_le (hJ : IsIdeal A C J) (i n : ℕ) : P.remainder i n ≤ J n ⊔ P.F i n :=
  sup_le_sup (P.bounds_ideal hJ _ _) le_rfl

omit [DecidableEq I] in
lemma mul_lower_right (hx : x ∈ P.F (i+1) s) (hy : y ∈ P.F j t) :
    cup s x y ∈ P.F (i+j) (s+t) := by
  cases j with
  | zero =>
    rw [P.bottom] at hy
    exact P.degenerate _ _ (inv_cup_right hy _ x)
  | succ j => exact P.mul i j s t x y hx hy

/-- Data for one polynomial column in the associated graded cohomology.
In column i, representatives are products of base cocycles and v i.
A single permanent class of positive degree shifts all the columns. -/
structure Column : Type where
  v : ℕ → Co p I
  mem : ∀ i, v i ∈ P.F (i+1) i
  lower : ∀ i, differential A (v i) ∈ P.F i (i+1)
  span : ∀ i n z, z ∈ P.F (i+1) n → z ∈ closed A →
    z ∈ P.remainder i n ∨
      ∃ s x, n = s+i ∧ x ∈ cycles A B s ∧ z - cup s x (v i) ∈ P.remainder i n
  shifts : ∃ k > 0, ∃ z ∈ P.F (k+1) k, z ∈ closed A ∧
    ∀ i s x, x ∈ cycles A B s →
      cup k z (cup s x (v i)) - cup s x (v (k+i)) ∈ P.remainder (k+i) (s+(k+i))

variable {P} (V : Column P)

def leading (J : Pieces p I) (i : ℕ) : Pieces p I :=
  fun s => cycles A B s ⊓ (J (s+i) ⊔ P.F i (s+i)).comap (timesRight s (V.v i))

lemma leading_mem {i : ℕ} : x ∈ leading V J i s ↔ x ∈ cycles A B s ∧
    cup s x (V.v i) ∈ J (s+i) ⊔ P.F i (s+i) := Iff.rfl

lemma leading_mono {K : Pieces p I} (h : J ≤ K) (i : ℕ) :
    leading V J i ≤ leading V K i := by
  intro s x hx
  exact ⟨hx.1,(show J (s+i) ⊔ P.F i (s+i) ≤ K (s+i) ⊔ P.F i (s+i)
    from sup_le_sup (h _) le_rfl) hx.2⟩

lemma leading_ideal (ha : Hopf A) (hB : HopfSeries.Algebra A B)
    (hJ : IsIdeal A C J) (i : ℕ) : IsIdeal A B (leading V J i) := by
  constructor
  · exact fun _ _ hx => hx.1
  · intro s x hx
    rw [leading_mem]
    exact ⟨⟨hB.degenerate _ hx,inv_diff ha hx⟩,
      Submodule.mem_sup_left (hJ.degenerate _ (inv_cup_left hx s _))⟩
  · intro s x hx
    rw [leading_mem]
    refine ⟨⟨hB.diff _ _ hx,diff_closed ha x⟩,?_⟩
    have he : differential A (cup s x (V.v i)) =
        cup (s+1) (differential A x) (V.v i) + (-1 : ZMod p)^s • cup s x (differential A (V.v i)) :=
      funext (leibniz _ _ _ _)
    have hd := hJ.exacts _ _ (P.sub _ _ (P.mul_base hx (V.mem i)))
    rw [he] at hd
    have hl := (P.F i _).smul_mem ((-1 : ZMod p)^s) (P.mul_base hx (V.lower i))
    rw [show s+(i+1)=s+i+1 by omega] at hl
    rw [Nat.succ_add]
    simpa using (J (s+i+1) ⊔ P.F i (s+i+1)).sub_mem (Submodule.mem_sup_left hd)
      (Submodule.mem_sup_right hl)
  · intro s t x y hx hy
    rw [leading_mem] at hy ⊢
    refine ⟨⟨hB.mul _ _ _ _ hx.1 hy.1.1,closed_cup hx.2 hy.1.2 _⟩,?_⟩
    rw [cup_assoc, Nat.add_assoc]
    obtain ⟨a,h₁,b,h₂,e⟩ := Submodule.mem_sup.mp hy.2
    rw [← e]
    have h₃ := hJ.left s (t+i) x a ⟨P.base_sub _ hx.1,hx.2⟩ h₁
    exact Submodule.mem_sup.mpr ⟨_,h₃,_,P.mul_base hx.1 h₂, by funext w; simp [cup,mul_add]⟩

/-- The same class gives a periodic inclusion for every leading ideal. -/
lemma leading_period :
    ∃ k > 0, ∀ J, IsIdeal A C J → ∀ i, leading V J i ≤ leading V J (k+i) := by
  obtain ⟨k,hk,z,hZ,hc,shift⟩ := V.shifts
  refine ⟨k,hk,?_⟩
  intro J hJ i s x hx
  rw [leading_mem] at hx ⊢
  refine ⟨hx.1,?_⟩
  apply sub_of_in (P.rem_le hJ (k+i) _ (shift i s x hx.1))
  rw [show s+(k+i) = k+(s+i) by omega]
  obtain ⟨a,ha',b,hb',e⟩ := Submodule.mem_sup.mp hx.2
  rw [← e]
  exact Submodule.mem_sup.mpr ⟨_,hJ.left k _ _ _ ⟨P.sub _ _ hZ,hc⟩ ha',_,
    P.mul_lower_right hZ hb', by funext w; simp [cup,mul_add]⟩

/-- Equality of leading ideals forces equality by finite descent,
without requiring a bound on the filtration across different lengths. -/
lemma leading_reflect {K : Pieces p I} (hJ : IsIdeal A C J) (hK : IsIdeal A C K)
    (hkj : K ≤ J) (h : ∀ i, leading V J i ≤ leading V K i) : J ≤ K := by
  intro n z hz
  obtain ⟨i,hi⟩ := P.exhaustive n z (hJ.sub n hz).1
  induction i generalizing z with
  | zero =>
    rw [P.bottom] at hi
    exact hK.degenerate _ hi
  | succ i ih =>
    have test : z ∈ K n ⊔ P.F i n := by
      rcases V.span i n z hi (hJ.sub n hz).2 with h₀ | ⟨s,x,e,hx,he⟩
      · exact P.rem_le hK i n h₀
      subst n
      have hl : x ∈ leading V J i s := by
        rw [leading_mem]
        exact ⟨hx,sub_of_in (P.rem_le hJ _ _ he) (Submodule.mem_sup_left hz)⟩
      exact in_of_sub (P.rem_le hK _ _ he) ((leading_mem V).mp (h i s hl)).2
    obtain ⟨a,h₁,b,h₂,rfl⟩ := Submodule.mem_sup.mp test
    have h₃ : b ∈ J n := by simpa using (J n).sub_mem hz (hkj _ h₁)
    exact (K n).add_mem h₁ (ih h₃ h₂)

end Filtered

lemma diagonal (acc : ACC A B) (D : ℕ → ℕ → Pieces p I)
    (hD : ∀ r i, IsIdeal A B (D r i))
    (h₁ : ∀ r t, r ≤ t → ∀ i, D r i ≤ D t i)
    (h₂ : ∀ r, Monotone (D r)) :
    ∃ b, ∀ r ≥ b, ∀ i, D r i ≤ D b i := by
  have hm : Monotone (fun n => D n n) :=
    fun _ _ h => (h₁ _ _ h _).trans (h₂ _ h)
  obtain ⟨b,hb⟩ := acc _ hm (fun i => hD i i)
  have hs (i : ℕ) : ∃ n, ∀ r ≥ n, D r i ≤ D n i :=
    acc _ (fun _ _ h => h₁ _ _ h i) (fun r => hD r i)
  choose N hN using hs
  let M := max b ((Finset.range b).sup N)
  refine ⟨M,?_⟩
  intro r hr i
  by_cases h : b ≤ i
  · have e := hb (max r i) (h.trans (le_max_right _ _))
    exact (h₁ _ _ (le_max_left r i) i).trans ((h₂ _ (le_max_right r i)).trans
      (e.trans ((h₁ _ _ (le_max_left b _) b).trans (h₂ M h))))
  · have he : N i ≤ M := (Finset.le_sup (f := N)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge h))).trans (le_max_right _ _)
    exact (hN i r (he.trans hr)).trans (h₁ _ _ he i)

lemma periodic_diagonal (acc : ACC A B) (D : ℕ → ℕ → Pieces p I)
    (hD : ∀ r i, IsIdeal A B (D r i))
    (h₁ : ∀ r t, r ≤ t → ∀ i, D r i ≤ D t i)
    (hk : 0 < k) (h₂ : ∀ r i, D r i ≤ D r (k+i)) :
    ∃ b, ∀ r ≥ b, ∀ i, D r i ≤ D b i := by
  have hs (j : ℕ) : ∃ b, ∀ r ≥ b, ∀ i, D r (j+k*i) ≤ D b (j+k*i) := by
    apply diagonal acc (fun r i => D r (j+k*i)) (fun r _ => hD r _)
      (fun r t h _ => h₁ r t h _)
    intro r
    apply monotone_nat_of_le_succ
    intro i
    rw [Nat.mul_succ,show j+(k*i+k) = k+(j+k*i) by omega]
    exact h₂ r _
  choose N hN using hs
  let M := (Finset.range k).sup N
  refine ⟨M,?_⟩
  intro r hr i
  have he : N (i%k) ≤ M := Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.mod_lt i hk))
  have e := hN (i%k) r (he.trans hr) (i/k)
  rw [Nat.mod_add_div] at e
  exact e.trans (h₁ _ _ he i)

theorem Filtered.Column.acc {P : Filtered A B C} (V : P.Column)
    (ha : Hopf A) (hB : HopfSeries.Algebra A B) (acc : ACC A B) : ACC A C := by
  intro J mono hJ
  obtain ⟨k,hk,hk'⟩ := Filtered.leading_period V
  obtain ⟨b,hb⟩ := periodic_diagonal acc (fun r i => Filtered.leading V (J r) i)
    (fun r i => Filtered.leading_ideal V ha hB (hJ r) i)
    (fun _ _ h i => Filtered.leading_mono V (mono h) i) hk (fun r => hk' _ (hJ r))
  exact ⟨b,fun r hr => Filtered.leading_reflect V (hJ r) (hJ b) (mono hr) (hb r hr)⟩

/-- With just the counit available, there are no positive-length
normalized words, so every chain stabilizes already in degree zero. -/
theorem acc_unit [Fact p.Prime] {V : SpaceLetter p I}
    (hv : ∀ f ∈ V, ∀ i, i ≠ A.e → f i = 0) : ACC A (Forms A V) := by
  intro J hm hJ
  by_cases h : ∃ b x, x ∈ J b 0 ∧ x [] ≠ 0
  · obtain ⟨b,x,hx,he⟩ := h
    refine ⟨b,?_⟩
    intro r _ s y hy
    have hh := ((hJ r).sub s hy).1
    have h₁ : y - (y [] / x []) • x ∈ Invisible A := by
      intro w hn
      cases w with
      | nil => simp [div_mul_cancel₀ _ he]
      | cons i l =>
        simp only [List.mem_cons,not_or] at hn
        have h0 (z : Co p I) (j : ℕ) (hz : z ∈ Forms A V j) : z (i :: l) = 0 := by
          have hs := hz.1 [] l (by simp) hn.2
          simpa [strip,Ne.symm hn.1] using hv _ hs i (Ne.symm hn.1)
        simp [h0 y s hh,h0 x 0 ((hJ b).sub _ hx).1]
    by_cases hs : s = 0
    · subst s
      exact in_of_sub ((hJ b).degenerate _ h₁) ((J b _).smul_mem _ hx)
    have he' : y [] = 0 := by
      by_contra hh'
      exact hs (hh.2 [] (by simp) hh').symm
    exact (hJ b).degenerate _ (by simpa [he'] using h₁)
  · refine ⟨0,?_⟩
    intro r _ s y hy
    have hh := ((hJ r).sub s hy).1
    apply (hJ 0).degenerate
    intro w hn
    cases w with
    | nil =>
      by_contra he
      have hs := (hh.2 [] hn he).symm
      change s = 0 at hs
      subst s
      exact h ⟨r,y,hy,he⟩
    | cons i l =>
      simp only [List.mem_cons,not_or] at hn
      have hs := hh.1 [] l (by simp) hn.2
      simpa [strip,Ne.symm hn.1] using hv _ hs i (Ne.symm hn.1)


variable {U V : SpaceLetter p I}

def scalars (A : Tables p I) : SpaceLetter p I where
  carrier := {f | ∀ i, i ≠ A.e → f i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg i h => by simp [hf i h,hg i h]
  smul_mem' := fun a f hf i h => by simp [hf i h]

lemma scalar_coordinates (ha : Hopf A) : Coordinates A (scalars A) where
  unit i hi := by simp [pick,hi]
  graded _ _ hf i hi := by simp [component,hf i hi]
  mul f g hf hg i hi := by
    unfold dualProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = A.e
    · simp [hj,ha.counit,hg i hi]
    rw [hf _ hj,zero_mul]
  left j f hf i hi := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = A.e
    · rw [hk,prod_unit ha _ _ (.inr hi),zero_mul]
    rw [hf _ hk,mul_zero]
  right j f hf i hi := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = A.e
    · rw [hk,prod_unit ha _ _ (.inl hi),zero_mul]
    rw [hf _ hk,mul_zero]

lemma scalars_le (hv : Coordinates A V) : scalars A ≤ V := by
  intro f hf
  convert V.smul_mem (f A.e) hv.unit using 1
  ext i
  by_cases e : i = A.e
  · simp [e,pick]
  simp [pick,e,hf i e]

/-- Induction along covers. Finite dimensionality over the prime field
makes the entire lattice finite. -/
theorem series_induction [Fact p.Prime] (ha : Hopf A)
    (H : SpaceLetter p I → Prop) (base : H (scalars A))
    (step : ∀ U V, Extension A U V → H U → H V)
    (hv : Coordinates A V) : H V := by
  classical
  let : Finite (SpaceLetter p I) :=
    Finite.of_injective (fun U : SpaceLetter p I => (U : Set (I → ZMod p))) SetLike.coe_injective
  by_contra bad
  let S := {W : SpaceLetter p I | Coordinates A W ∧ ¬ H W}
  obtain ⟨W,⟨hw,hbad⟩,hmin⟩ := S.toFinite.exists_minimal ⟨V,hv,bad⟩
  have hlt : scalars A < W := by
    apply lt_of_le_of_ne (scalars_le hw)
    rintro rfl
    exact hbad base
  let T := {U : SpaceLetter p I | Coordinates A U ∧ U < W}
  obtain ⟨U,⟨hu,hl⟩,hmax⟩ := T.toFinite.exists_maximal ⟨_,scalar_coordinates ha,hlt⟩
  apply hbad
  apply step U W ⟨hu,hw,hl,fun _ h h₁ h₂ => hmax ⟨h,h₂⟩ h₁⟩
  by_contra h
  exact hl.not_ge (hmin ⟨hu,h⟩ hl.le)


section Permanent
open HopfSeries.Transgression (period ord_multiple powers_mem principal_of_error)
variable {G : Generator A U V}

/-- Forget the raw exponent grading to apply the chain condition argument. -/
def filtered (P : HopfSeries.Filtration G) :
    Filtered A (Forms A U) (Forms A V) :=
  ⟨F G, P.base, P.bottom, P.mono, P.sub, P.exhaustive, P.diff, P.mul⟩

lemma remainder_of_column (P : HopfSeries.Filtration G) {z : Co p I}
    (hz : ColumnRem G i n z) : z ∈ (filtered P).remainder i n := by
  have small (m : ℕ) : F G i m ⊔ Invisible A ≤ (filtered P).remainder i m :=
    sup_le le_sup_right (le_trans ((filtered P).bounds_inv _ _) le_sup_left)
  rcases hz with h | ⟨t,b,rfl,hb,h⟩
  · exact small _ h
  exact in_of_sub (small _ h) (Submodule.mem_sup_left ((filtered P).bounds_in hb))

/-- Once the kernel ideals stabilize, subtract a primitive strictly below
the leading exponent. Also remove a filtered exact term from the principal
part, so that the remaining error has strictly smaller raw exponent. -/
lemma permanent (ha : Hopf A) (hp : p.Prime) (P : HopfSeries.Filtration G)
    (hU : HopfSeries.Algebra A (Forms A U)) (acc : ACC A (Forms A U)) :
    ∃ b, ∀ k ≥ b, 0 < k → ∀ z, Principal G z k → differential A z ∈ Forms A U (k+1) →
      ∃ w ∈ closed A, w - cupPower (l G) (Seed G) (k/l G) ∈ E G (ord G k - 1) k := by
  obtain ⟨b,hb⟩ := (filtered P).uniform_primitive ha hU acc
  refine ⟨b,?_⟩
  intro k hk pos z hz dz
  obtain ⟨v,hv,hc⟩ := hb k hk z hz.2.1 dz
  obtain ⟨y,_,hy⟩ := hz.2.2 pos
  have hv' : v ∈ E G (ord G k - 1) k := by
    cases k with
    | zero => omega
    | succ k =>
      have h := Columns.ord_succ (height_ge ha G hp) k
      exact P.rawMono (show ord G k ≤ ord G (k+1)-1 by omega) _ hv
  refine ⟨_, (closed A).sub_mem hc (diff_closed ha y), ?_⟩
  rw [sub_right_comm z v, sub_right_comm _ v, sub_right_comm z (differential A y)]
  exact Submodule.sub_mem _ hy hv'

omit [Fintype I] [DecidableEq I] in
lemma cupPower_add (d : ℕ) (z : Co p I) (m n : ℕ) :
    cup (d*m) (cupPower d z m) (cupPower d z n) = cupPower d z (m+n) := by
  induction m with
  | zero => funext u; simp [cupPower,cup,emptyWord]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*m),Nat.succ_add,cupPower,cupPower,cup_assoc,ih]

lemma principal_square (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    {w : Co p I} (hk : l G ∣ k)
    (hw : w - cupPower (l G) (Seed G) (k/l G) ∈ E G (ord G k-1) k) :
    Principal G (cup k w w) (k+k) := by
  obtain ⟨m,rfl⟩ := hk
  rw [Nat.mul_div_cancel_left _ (period G),ord_multiple] at hw
  have hy := powers_mem ha hp ex G m
  have hx := in_of_sub (E_mono G (Nat.sub_le _ 1) _ hw) hy
  rw [← Nat.mul_add]
  apply principal_of_error ha hp ex
  rw [← cupPower_add, Nat.mul_add, Nat.mul_add]
  let r := ord G (l G)*m
  let d := l G*m
  let y := cupPower (l G) (Seed G) m
  have he : cup d w w - cup d y y = cup d (w-y) w + cup d y (w-y) := by
    funext u
    simp only [cup,Pi.sub_apply,Pi.add_apply,sub_mul,mul_sub]
    abel
  rw [he]
  apply Submodule.add_mem
  · exact E_mono G (show r-1+r ≤ r+r-1 by omega) _ (raw_mul hw hx)
  · exact E_mono G (show r+(r-1) ≤ r+r-1 by omega) _ (raw_mul hy hw)

/-- The even square of a corrected transgression acts without a sign
on every base class. Thus all the leading ideals have a common shift. -/
lemma acc_extension (ha : Hopf A) (hp : p.Prime) (ex : Extension A U V)
    (G : Generator A U V) (acc : ACC A (Forms A U)) : ACC A (Forms A V) := by
  obtain ⟨hU,_,P⟩ := coverFiltration p hp I A ha U V ex G
  obtain ⟨⟨z,hz,dz⟩,ht⟩ := coverTransgression p hp I A ha U V ex G
  obtain ⟨v,hv⟩ := coverColumns p hp I A ha U V ex G z hz dz
  obtain ⟨b,hb⟩ := permanent ha hp P hU acc
  obtain ⟨k,hk,pos,dvd,y,hy,dy⟩ := ht b
  obtain ⟨w,hw,he⟩ := hb k hk pos y hy dy
  have hs := principal_square ha hp ex dvd he
  have hc := closed_cup hw hw k
  have hpos := Nat.add_pos_left pos k
  have shift := hv.shifts _ ⟨k,rfl⟩ hpos _ hs hc
  refine Filtered.Column.acc (P := filtered P) ⟨v,hv.mem,hv.lower,?_,?_⟩ ha hU acc
  · intro i n a h₁ h₂
    rcases hv.span i n a h₁ h₂ with e | ⟨s,x,h,hx,dx,hrem⟩
    · exact Or.inl (remainder_of_column P e)
    exact Or.inr ⟨s,x,h,⟨hx,dx⟩,remainder_of_column P hrem⟩
  · exact ⟨k+k,hpos,_,hs.2.1,hc,fun i s x hx =>
      remainder_of_column P (shift i s x hx.1 hx.2)⟩

end Permanent

section Detection
variable {G : Generator A U V}

lemma ne_unit (ha : Hopf A) (hq : Exterior A q) : q ≠ A.e := by
  intro e
  obtain ⟨m,h⟩ := hq.1
  have := (ha.connected q).mpr e
  omega

/-- The kernel of evaluation at a primitive is closed under dual
multiplication. -/
lemma product_at_primitive (ha : Hopf A) (hq : Exterior A q)
    {f g : I → ZMod p} (hf : f q = 0) (hg : g q = 0) :
    dualProduct A f g q = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = A.e
  · simp [hj,ha.counit,hg]
  by_cases e : q = j
  · rw [← e,hf,zero_mul]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = A.e
  · simp [hk,HopfSeries.rc ha,e]
  rw [hq.2.2 j k hj hk,zero_mul]

def Vanishes (U : SpaceLetter p I) (q : I) := ∀ f ∈ U, f q = 0

lemma generator_detects (ha : Hopf A) (hq : Exterior A q) (G : Generator A U V)
    (hu : Vanishes U q) (hv : ¬ Vanishes V q) : G.a q ≠ 0 := by
  intro e
  have h (m : ℕ) : power A G.a m q = 0 := by
    induction m with
    | zero => simp [power,pick,ne_unit ha hq]
    | succ m ih => exact product_at_primitive ha hq ih e
  apply hv
  intro f hf
  obtain ⟨b,hb,_⟩ := G.basis _ hf
  rw [← hb,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => product_at_primitive ha hq (hu _ (b j).property) (h _)

/-- On a word of n copies of q, each of the n factors must contribute at
least one generator. Hence every term of raw exponent less than n vanishes. -/
lemma raw_vanishes (ha : Hopf A) (hq : Exterior A q) (hu : Vanishes U q)
    {r : ℕ} (hx : x ∈ E G r n) (hr : r < n) : x (List.replicate n q) = 0 := by
  refine E_ind (P := fun x => x (List.replicate n q) = 0) hx ?_ ?_ ?_ ?_
  · intro y hy
    exact hy _ (by simp [Ne.symm (ne_unit ha hq)])
  · intro y hy
    clear hx
    induction hy with
    | nil => omega
    | @cons r n j t z b hb hj ht hz ih =>
      rw [List.replicate_succ,prepend]
      by_cases he : j = 0
      · subst j
        rw [power,show dualProduct A b (pick A.e) = b from HopfSeries.rp ha b]
        simp [strip,hu b hb]
      rw [ih (by omega),mul_zero]
  · intro f g hf hg
    simp [hf,hg]
  · intro c f hf
    simp [hf]

lemma seed_evaluation (ha : Hopf A) (G : Generator A U V) (h : G.h = 2)
    (q : I) (n : ℕ) :
    cupPower 1 (Seed G) n (List.replicate n q) = G.a q ^ n := by
  induction n with
  | zero => simp [cupPower,emptyWord]
  | succ n ih =>
    rw [cupPower,List.replicate_succ,cup,List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero,Transgression.seed_letter h _ _ ha,ih,pow_succ']
    simp [emptyWord]

/-- Project the cocycle to its desired bidegree and normalize its restriction. -/
lemma lift_of_value [Fact p.Prime] (ha : Hopf A) (hq : Exterior A q)
    (hx : x ∈ closed A) (h : x (List.replicate n q) ≠ 0) : Lift A q n := by
  let c := (x (List.replicate n q))⁻¹
  have hc : differential A (c • x) ∈ Invisible A := (closed A).smul_mem _ hx
  refine ⟨projected A q n (c • x),?_,?_,?_⟩
  · intro w hw
    unfold projected at hw
    split at hw
    · assumption
    · contradiction
  · intro w hn
    rw [diff_project ha _ _ _ _ hn,hc w hn]
    simp
  · simp [projected,Ne.symm (ne_unit ha hq),c,inv_mul_cancel₀ h]

open HopfSeries.Transgression

/-- We need the actual lengths of the transgressions in the cover
where q is first detected. For height two the iterated bracket is
multiplication by a base cochain of the indicated bidegree. -/
lemma iterated_bracket [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (h : G.h = 2) (n : ℕ) :
    ∃ y ∈ E G 0 (n+1+1), homogeneousBar A (n+1+1) ((n+1)*G.D) y ∧
      (bracket G (advance G) ^ (n+1)) (diffEnd A) = leftCup (n+1+1) y := by
  induction n with
  | zero =>
    rw [pow_one,first_bracket G ha h]
    refine ⟨_,?_,?_,rfl⟩
    · rw [E_base ha G ex]
      simpa [l,h] using (seed_two ha hp.out ex h).2
    · simpa using first_weight ha h
  | succ n ih =>
    obtain ⟨y,hy,hw,e⟩ := ih
    have he : parity G y = -y := by simpa using parity_weight hp.out h hw
    rw [pow_succ',Module.End.mul_apply,e,bracket_cup ha G h _ y he]
    refine ⟨_,residual_mem ha ex h hy,?_,rfl⟩
    rw [Nat.succ_mul (n+1)]
    exact residual_weight ha h hw

/-- The characteristic-p bracket identity gives a transgression at
every p-power, with no parity adjustment to its length. -/
lemma prime_power_transgression [hp : Fact p.Prime] (ha : Hopf A) (ex : Extension A U V)
    (h : G.h = 2) (t : ℕ) :
    ∃ z, Principal G z (p^t) ∧ differential A z ∈ Forms A U (p^t+1) := by
  let z := (advance G ^ (p^t)) emptyWord
  refine ⟨z,?_,?_⟩
  · have hz := principal_of_error ha hp.out ex
      (iterate_leading ha hp.out (advance_leading ha ex h) (p^t))
    simpa only [show l G = 1 by simp [l,h],one_mul] using hz
  · have he : p^t - 1 + 1 = p^t := Nat.sub_add_cancel (pow_pos hp.out.pos t)
    have hb := iterated_bracket ha ex h (p^t-1)
    rw [he] at hb
    obtain ⟨y,hy,_,e⟩ := hb
    unfold z
    rw [← bracket_empty G (advance G) t,e,← E_base ha G ex]
    change cup (p^t+1) y emptyWord ∈ _
    simpa using raw_mul hy (pure_mem (Pure.nil (G := G) 0))

lemma lifts_at_cover [hp : Fact p.Prime] (ha : Hopf A) (hq : Exterior A q)
    (ex : Extension A U V) (G : Generator A U V) (hu : Vanishes U q)
    (hv : ¬ Vanishes V q) (acc : ACC A (Forms A U)) :
    ∃ r : ℕ, ∀ t ≥ r, Lift A q (p^t) := by
  have hq' := generator_detects ha hq G hu hv
  have ho : Odd G.D := G.homogeneous q hq' ▸ hq.1
  have h : G.h = 2 := by rw [G.height,ite_eq_left (Or.inl (Nat.odd_iff.mp ho))]
  obtain ⟨hU,_,P⟩ := coverFiltration p hp.out I A ha U V ex G
  obtain ⟨b,hb⟩ := permanent ha hp.out P hU acc
  refine ⟨b,?_⟩
  intro t ht
  have hk := pow_pos hp.out.pos t
  obtain ⟨z,hz,dz⟩ := prime_power_transgression ha ex h t
  obtain ⟨w,hw,he⟩ := hb (p^t) (ht.trans (Nat.lt_pow_self hp.out.one_lt).le) hk z hz dz
  have ord_eq : ord G (p^t) = p^t := by rw [ord,h]; omega
  rw [ord_eq,show l G = 1 by simp [l,h],Nat.div_one] at he
  have eval := raw_vanishes ha hq hu he (by omega)
  rw [Pi.sub_apply,seed_evaluation ha G h] at eval
  apply lift_of_value ha hq hw
  rw [sub_eq_zero.mp eval]
  exact pow_ne_zero _ hq'

end Detection

/-- Induct on the dual coordinate algebra. Before it detects q, only
the chain condition is needed. A lift at an intermediate stage is already
a cocycle on the original bar complex, since all forms use its tables. -/
theorem acc_and_lifts [hp : Fact p.Prime] (ha : Hopf A) (hq : Exterior A q)
    (hv : Coordinates A V) :
    ACC A (Forms A V) ∧ (Vanishes V q ∨ ∃ r : ℕ, ∀ t ≥ r, Lift A q (p^t)) := by
  apply series_induction ha
    (fun W => ACC A (Forms A W) ∧ (Vanishes W q ∨ ∃ r : ℕ, ∀ t ≥ r, Lift A q (p^t))) _ _ hv
  · exact ⟨acc_unit (fun _ h => h),Or.inl (fun _ hf => hf q (ne_unit ha hq))⟩
  · rintro U W ex ⟨acc,ih⟩
    obtain ⟨G⟩ := coverBasis p hp.out I A ha U W ex
    refine ⟨acc_extension ha hp.out ex G acc,?_⟩
    rcases ih with hu | h
    · by_cases hw : Vanishes W q
      · exact Or.inl hw
      exact Or.inr (lifts_at_cover ha hq ex G hu hw acc)
    exact Or.inr h

end Cobar

/-- Restriction from a finite connected graded cocommutative Hopf algebra
to the exterior algebra on q hits all sufficiently high p-powers of the
polynomial generator. The value on the repeated q word is normalized to one. -/
theorem restriction :
    ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (A : Tables p I), Hopf A → ∀ q, Exterior A q →
        ∃ r : ℕ, ∀ t ≥ r, Lift A q (p^t) := by
  intro p hp I _ _ A ha q hq
  let : Fact p.Prime := ⟨hp⟩
  have top : Coordinates A ⊤ := by
    constructor <;> intros <;> exact Submodule.mem_top
  rcases (Cobar.acc_and_lifts ha hq top).2 with h | h
  · have hq' := h (pick q) Submodule.mem_top
    simp [pick] at hq'
  exact h

end IndexGeometry.TOP05.HopfRestriction
