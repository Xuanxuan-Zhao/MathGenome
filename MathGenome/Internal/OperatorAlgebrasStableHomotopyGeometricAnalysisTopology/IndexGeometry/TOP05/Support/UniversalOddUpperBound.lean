import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddUpperBound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddCobarBound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddBarComparison

/-!
For each total degree the normalized bar filtration has finitely many columns.
The comparison sends each leading term to a cobar cycle. Its class modulo
boundaries suffices to advance the filtration. We encode the resulting
coordinates by strict admissible monomials at the next level.
-/

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}

/-- In the odd prime case, once the leftmost positive power is strictly
below the top, admissibility forces all remaining powers below the top. -/
lemma odd_tail (hp : 2 < p) (hn : 0 < n) {i : ℕ} {w : Word}
    (hi : i ≠ 0) (ha : admissible p (i::w)) (hs : 2*i < n + weight p w) :
    strict p n (i::w) := by
  induction w using WellFounded.induction (measure (fun u : Word => u.length)).wf generalizing i with
  | h w ih =>
    have hp' : p ≠ 2 := by omega
    rw [strict,ite_eq_right hp']
    refine ⟨hs,?_⟩
    rw [admissible,ite_eq_right hi] at ha
    have aux (j : ℕ) : 2*j*(p-1) + 2*j = 2*(p*j) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_assoc,Nat.mul_comm j]
    cases w with
    | nil => trivial
    | cons j v =>
      by_cases hj : j = 0
      · subst j
        rw [strict,ite_eq_right hp']
        refine ⟨by omega,?_⟩
        cases v with
        | nil => trivial
        | cons k t =>
          simp only [follows,ite_true,List.headD_cons] at ha
          obtain ⟨hb,hk⟩ := ha
          rw [admissible,ite_eq_left rfl,List.headD_cons] at hk
          simp only [weight,shift,ite_eq_right hp',ite_true,ite_eq_right hk.1.2] at hs
          exact ih t (by change t.length < (0::k::t).length; simp) hk.1.2 hk.2 (by have := aux k; omega)
      · rw [follows,ite_eq_right hj] at ha
        rw [weight,shift,ite_eq_right hp',ite_eq_right hj] at hs
        exact ih v (by change v.length < (j::v).length; simp) hj ha.2 (by have := aux j; omega)

/-- A new generator at an odd prime is either a top power on the old
fiber or that power preceded by the Bockstein. -/
lemma odd_new (hp : 2 < p) (hn : 0 < n) {w : Word}
    (ha : admissible p w) (hs : strict p (n+1) w) (h : ¬strict p n w) :
    ∃ (i : ℕ) (v : Word), i ≠ 0 ∧ 2*i = degree p n v ∧
      admissible p v ∧ strict p (n+1) v ∧ (w = i::v ∨ w = 0::i::v) := by
  have hp' : p ≠ 2 := by omega
  have step {i : ℕ} {v : Word} (hi : i ≠ 0) (a : admissible p (i::v))
      (s : strict p (n+1) (i::v)) (t : ¬strict p n (i::v)) :
      2*i = degree p n v := by
    rw [strict,ite_eq_right hp'] at s
    have := mt (odd_tail hp hn hi a) t
    unfold degree; omega
  cases w with
  | nil => exact (h trivial).elim
  | cons i v =>
    by_cases hi : i = 0
    · subst i
      cases v with
      | nil => exact (h ⟨by simp [hp',hn],trivial⟩).elim
      | cons j v =>
        rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
        have ht : ¬strict p n (j::v) := fun e => h ⟨by simp [hp']; omega,e⟩
        exact ⟨j,v,ha.1.2,step ha.1.2 ha.2 hs.2 ht,ha.2.2,hs.2.2,Or.inr rfl⟩
    exact ⟨i,v,hi,step hi ha hs h,ha.2,hs.2,Or.inl rfl⟩
/-- The converse to odd_new. A top power in degree n yields two new
generators at n+1, one with and one without the leading Bockstein. -/
lemma odd_pair (hp : 2 < p) (hn : 0 < n) {w : Word}
    (ha : admissible p w) (hs : strict p (n+1) w) {i : ℕ} (he : 2*i = degree p n w) :
    (admissible p (i::w) ∧ strict p (n+1) (i::w) ∧ ¬strict p n (i::w)) ∧
    (admissible p (0::i::w) ∧ strict p (n+1) (0::i::w) ∧ ¬strict p n (0::i::w)) := by
  have hp' : p ≠ 2 := by omega
  unfold degree at he
  have hi : i ≠ 0 := by omega
  have aux (j : ℕ) : 2*j*(p-1) + 2*j = 2*(p*j) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.mul_assoc,Nat.mul_comm j]
  have hf : follows p i w := by
    cases w with
    | nil => trivial
    | cons j v =>
      by_cases hj : j = 0
      · subst j
        cases v with
        | nil => simp [follows]; omega
        | cons k t =>
          rw [admissible,ite_eq_left rfl,List.headD_cons] at ha
          have h := hs.2.1
          rw [ite_eq_right hp'] at h
          simp only [weight,shift,ite_eq_right hp',ite_true,ite_eq_right ha.1.2] at he
          simp only [follows,ite_true,List.headD_cons]
          have := aux k
          omega
      · rw [follows,ite_eq_right hj]
        rw [weight,shift,ite_eq_right hp',ite_eq_right hj] at he
        rw [strict,ite_eq_right hp'] at hs
        have := aux j
        omega
  have hi' : admissible p (i::w) := by
    rw [admissible,ite_eq_right hi]; exact ⟨hf,ha⟩
  have h1 : strict p (n+1) (i::w) := by
    rw [strict,ite_eq_right hp']; exact ⟨by omega,hs⟩
  have h2 : ¬strict p n (i::w) := by rw [strict,ite_eq_right hp']; omega
  refine ⟨⟨hi',h1,h2⟩,?_,?_,fun h => h2 h.2⟩
  · rw [admissible,ite_eq_left rfl,List.headD_cons]
    exact ⟨⟨hp',hi⟩,hi'⟩
  · rw [strict,ite_eq_right hp']
    exact ⟨by omega,h1⟩

def tower (p n : ℕ) (w : Word) : ℕ → Word
  | 0 => w
  | k+1 => let v := tower p n w k
           (degree p n v / 2) :: v

lemma strict_next (w : Word) (h : strict p n w) : strict p (n+1) w := by
  induction w with
  | nil => trivial
  | cons i w ih => exact ⟨by have := h.1; omega, ih h.2⟩

lemma top_degree (hp : 2 < p) (hn : 0 < n) {w : Word} {i : ℕ}
    (e : 2*i = degree p n w) : degree p n (i::w) = p * degree p n w := by
  have hi : i ≠ 0 := by unfold degree at e; omega
  have t : 2*i*(p-1) + 2*i = p * (2*i) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_comm p]
  rw [← e]
  unfold degree at *
  rw [weight,shift,ite_eq_right (by omega : p ≠ 2),ite_eq_right hi]
  omega

lemma tower_info (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let v := tower p n w.val.val k
    admissible p v ∧ strict p (n+1) v ∧ Even (degree p n v) ∧
    degree p n v = p^k * degree p n w.val.val := by
  induction k with
  | zero => exact ⟨w.val.property.1, strict_next _ w.val.property.2, w.property, by simp [tower]⟩
  | succ k ih =>
    obtain ⟨a,s,e,h⟩ := ih
    have t := Nat.two_mul_div_two_of_even e
    obtain ⟨⟨a',s',_⟩,_⟩ := odd_pair hp hn a s t
    refine ⟨a',s',?_,?_⟩
    · rw [tower, top_degree hp hn t]
      exact e.mul_left _
    · rw [tower, top_degree hp hn t,h,pow_succ',mul_assoc]

lemma tower_not_strict (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    ¬ strict p n (tower p n w.val.val (k+1)) := by
  obtain ⟨a,s,e,_⟩ := tower_info hp hn w k
  exact (odd_pair hp hn a s (Nat.two_mul_div_two_of_even e)).1.2.2

lemma tower_unique (hp : 2 < p) (hn : 0 < n) {v w : EvenGen p n} {j k : ℕ}
    (h : tower p n v.val.val j = tower p n w.val.val k) : v = w ∧ j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨Subtype.ext (Subtype.ext h),rfl⟩
    | succ k => exact (tower_not_strict hp hn w k (h ▸ (show strict p n
        (tower p n v.val.val 0) from v.val.property.2))).elim
  | succ j ih =>
    cases k with
    | zero => exact (tower_not_strict hp hn v j (by rw [h]; exact w.val.property.2)).elim
    | succ k =>
      rw [tower,tower] at h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

lemma even_decompose (hp : 2 < p) (hn : 0 < n) {u : Word}
    (ha : admissible p u) (hs : strict p (n+1) u) (he : Even (degree p n u)) :
    ∃ w : EvenGen p n, ∃ k, u = tower p n w.val.val k := by
  induction u using WellFounded.induction (measure (fun u : Word => u.length)).wf with
  | h u ih =>
    by_cases t : strict p n u
    · exact ⟨⟨⟨u,ha,t⟩,he⟩,0,rfl⟩
    obtain ⟨i,v,hi,e,a,s,rfl|rfl⟩ := odd_new hp hn ha hs t
    · obtain ⟨w,k,rfl⟩ := ih v (by change v.length < (i::v).length; simp) a s
        ⟨i,by omega⟩
      refine ⟨w,k+1,?_⟩
      rw [tower, ← e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · have hd := top_degree hp hn e
      have ev : Even (degree p n (i::v)) := hd.symm ▸
        (show Even (p * degree p n v) from Even.mul_left ⟨i,by omega⟩ p)
      obtain ⟨k,hk⟩ := ev
      obtain ⟨l,hl⟩ := he
      unfold degree at hk hl
      rw [weight,shift,ite_eq_right (by omega : p ≠ 2),ite_eq_left rfl] at hl
      omega

def encode : Index p n → Word
  | .old w => w.val
  | .trans w k => tower p n w.val.val (k+1)
  | .secondary w k => 0 :: tower p n w.val.val (k+1)

lemma new_info (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let v := tower p n w.val.val (k+1)
    admissible p (0::v) ∧ strict p (n+1) (0::v) ∧ ¬strict p n (0::v) := by
  obtain ⟨a,s,e,_⟩ := tower_info hp hn w k
  exact (odd_pair hp hn a s (Nat.two_mul_div_two_of_even e)).2

def generator (hp : 2 < p) (hn : 0 < n) (x : Index p n) : Gen p (n+1) :=
  ⟨encode x, by
    cases x with
    | old w => exact ⟨w.property.1, strict_next _ w.property.2⟩
    | trans w k =>
      obtain ⟨a,s,_⟩ := tower_info hp hn w (k+1)
      exact ⟨a,s⟩
    | secondary w k =>
      obtain ⟨a,s,_⟩ := new_info hp hn w k
      exact ⟨a,s⟩⟩

lemma distinct_species (hp : 2 < p) (hn : 0 < n) (v w : EvenGen p n) (j k : ℕ) :
    tower p n v.val.val (j+1) ≠ 0 :: tower p n w.val.val (k+1) := by
  intro h
  rw [tower] at h
  have h0 := (List.cons.inj h).1
  have he := Nat.two_mul_div_two_of_even (tower_info hp hn v j).2.2.1
  unfold degree at he h0
  omega

theorem generator_bijective (hp : 2 < p) (hn : 0 < n) :
    Function.Bijective (generator hp hn) := by
  constructor
  · intro x y h
    have e : encode x = encode y := congrArg Subtype.val h
    cases x <;> cases y <;> simp only [encode] at e
    · exact congrArg Index.old (Subtype.ext e)
    · rename_i v w k
      exact (tower_not_strict hp hn w k (e ▸ v.property.2)).elim
    · rename_i v w k
      exact ((new_info hp hn w k).2.2 (e ▸ v.property.2)).elim
    · rename_i v j w
      exact (tower_not_strict hp hn v j (e.symm ▸ w.property.2)).elim
    · obtain ⟨rfl,hk⟩ := tower_unique hp hn e
      rw [Nat.succ.inj hk]
    · exact (distinct_species hp hn _ _ _ _ e).elim
    · rename_i v j w
      exact ((new_info hp hn v j).2.2 (e.symm ▸ w.property.2)).elim
    · exact (distinct_species hp hn _ _ _ _ e.symm).elim
    · obtain ⟨rfl,hk⟩ := tower_unique hp hn (List.cons.inj e).2
      rw [Nat.succ.inj hk]
  · rintro ⟨u,a,s⟩
    by_cases h : strict p n u
    · exact ⟨.old ⟨u,a,h⟩,rfl⟩
    obtain ⟨i,v,hi,e,av,sv,hv⟩ := odd_new hp hn a s h
    obtain ⟨w,k,rfl⟩ := even_decompose hp hn av sv ⟨i,by omega⟩
    have he : tower p n w.val.val (k+1) = i :: tower p n w.val.val k := by
      rw [tower, ← e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases hv with rfl|rfl
    · exact ⟨.trans w k,Subtype.ext he⟩
    · exact ⟨.secondary w k,Subtype.ext (congrArg (List.cons 0) he)⟩

theorem species_degrees (hp : 2 < p) (hn : 0 < n) (w : EvenGen p n) (k : ℕ) :
    let D := p^(k+1) * degree p n w.val.val
    degree p (n+1) (encode (.trans w k)) = D+1 ∧
    degree p (n+1) (encode (.secondary w k)) = D+2 := by
  intro D
  have h : degree p n (tower p n w.val.val (k+1)) = D :=
    (tower_info hp hn w (k+1)).2.2.2
  unfold degree at h ⊢
  simp only [encode,weight,shift,ite_eq_right (by omega : p ≠ 2),ite_true]
  omega

lemma finite_weights (hp : 2 < p) : ∀ k : ℕ, {w : Word | weight p w < k}.Finite := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine (((Set.finite_Iic k).image2 List.cons ih).insert []).subset ?_
    rintro (_|⟨i,w⟩) hw
    · exact Or.inl rfl
    change weight p (i::w) < k+1 at hw
    rw [weight,shift,ite_eq_right (by omega : p ≠ 2)] at hw
    refine Or.inr ⟨i,?_,w,?_,rfl⟩
    · change i ≤ k
      split at hw
      · omega
      · have := Nat.le_mul_of_pos_right (2*i) (show 0 < p-1 by omega)
        omega
    · change weight p w < k
      split at hw
      · omega
      · have := Nat.le_mul_of_pos_right (2*i) (show 0 < p-1 by omega)
        omega

lemma finite_totals (hp : 2 < p) (hn : 0 < n) :
    ∀ k : ℕ, {l : List Word | total p n l < k}.Finite := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine (((finite_weights hp (k+1)).image2 List.cons ih).insert []).subset ?_
    rintro (_|⟨w,l⟩) hl
    · exact Or.inl rfl
    change n + weight p w + total p n l < k+1 at hl
    exact Or.inr ⟨w,show weight p w < k+1 by omega,l,show total p n l < k by omega,rfl⟩

theorem finite_monomials (hp : 2 < p) (hn : 0 < n) (d : ℕ) :
    Finite (Monomial p n d) :=
  (finite_totals hp hn (d+1)).subset (by
    intro l hl
    exact Nat.lt_succ_of_le (le_of_eq hl.2.2.2))

theorem finite_coordinates (hp : 2 < p) (hn : 0 < n) (d : ℕ) :
    Finite (Monomial p n d →₀ ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  have := finite_monomials hp hn d
  exact Finite.of_injective (fun f : Monomial p n d →₀ ZMod p => (⇑f))
    (by intro f g h; ext w; exact congrFun h w)

open CategoryTheory

theorem annihilate (p n d : ℕ) (y : Group p n d) : p • y = 0 :=
  RowProduct.annihilate (X := K (ZMod p) n) y

theorem degree_encode (hp : 2 < p) (hn : 0 < n) (i : Index p n) :
    degree p (n+1) (encode i) = barDegree i := by
  cases i with
  | old w => simp only [barDegree,internal,lengthDeg,encode,degree]; omega
  | trans w k => exact (species_degrees hp hn w k).1
  | secondary w k => exact (species_degrees hp hn w k).2

theorem parity (i : Index p n) : Even (barDegree i) ↔ repeatable i := by
  cases i with
  | old w => exact Nat.even_add_one
  | trans w k =>
    have e := w.property.mul_left (p^(k+1))
    exact Nat.even_add_one.trans (iff_false_intro (not_not.mpr e))
  | secondary w k =>
    exact iff_true_intro ((w.property.mul_left (p^(k+1))).add (by decide : Even 2))

theorem encode_inj (hp : 2 < p) (hn : 0 < n) :
    Function.Injective (encode (p := p) (n := n)) := by
  intro i j e
  exact (generator_bijective hp hn).1 (Subtype.ext e)

def barMonomial (hp : 2 < p) (hn : 0 < n) (hd : 0 < d)
    (x : BarTerm p n d) : Monomial p (n+1) d := by
  let s := x.val.map encode
  let l := s.sort (· ≤ ·)
  have hl : (l : Multiset Word) = s := Multiset.sort_eq _ _
  have ht : total p (n+1) l = d := by
    rw [total, ← Multiset.sum_coe, ← Multiset.map_coe, hl]
    unfold s
    rw [Multiset.map_map, show degree p (n+1) ∘ encode (p := p) (n := n) = barDegree
      from funext (degree_encode hp hn)]
    exact x.property.2
  refine ⟨l,?_,?_,?_,ht⟩
  · intro h
    simp [h,total] at ht
    omega
  · intro w hw
    have hw' : w ∈ s := by rw [← hl]; exact hw
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hw'
    exact (generator hp hn i).property
  · let R := fun u v : Word => u = v → Even (degree p (n+1) u)
    have hs : s.Pairwise R := by
      obtain ⟨a,ha,h⟩ := x.property.1
      refine ⟨a.map encode,by simp [s,ha],List.pairwise_map.mpr ?_⟩
      apply h.imp
      intro i j hij e
      rw [degree_encode hp hn]
      exact (parity i).mpr (hij (encode_inj hp hn e))
    have : Std.Symm R := ⟨by rintro a b h rfl; exact h rfl⟩
    have hr : l.Pairwise R := Multiset.pairwise_coe_iff_pairwise.mp (hl.symm ▸ hs)
    apply ((Multiset.pairwise_sort s (· ≤ ·)).and hr).imp
    intro u v h
    rcases h.1.eq_or_lt with e|h'
    · exact Or.inr ⟨e,Or.inr (h.2 e)⟩
    · exact Or.inl h'

def barEmbedding (hp : 2 < p) (hn : 0 < n) (hd : 0 < d) :
    BarTerm p n d ↪ Monomial p (n+1) d where
  toFun := barMonomial hp hn hd
  inj' := by
    intro x y h
    apply Subtype.ext
    apply Multiset.map_injective (encode_inj hp hn)
    have e := congrArg (fun m : Monomial p (n+1) d => (m.val : Multiset Word)) h
    simpa only [barMonomial,Multiset.sort_eq] using e

/-- Finite type of the input of the bar calculation follows directly
from the old basis in each degree. -/
theorem finite_fiber (hp : 2 < p) (hn : 0 < n) {A : Action p n} {x : Group p n n}
    (h : Free A x) (d : ℕ) : Finite (Group p n d) := by
  obtain ⟨c,_,hc⟩ := h
  have := finite_coordinates hp hn d
  exact Finite.of_surjective _ (hc d).2.2

theorem vanishing_fiber {A : Action p n} {x : Group p n n}
    (h : Free A x) (hd : d < n) (a : Group p n d) : a = 0 := by
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨f,rfl⟩ := (hc d).2.2 a
  have hf : f = 0 := by
    ext m
    obtain ⟨_|⟨w,l⟩,hne,_,_,ht⟩ := m
    · exact (hne rfl).elim
    · change n + weight p w + total p n l = d at ht
      omega
  simp only [hf,Finsupp.sum_zero_index]

def expansion [NeZero p] {I : Type} (v : I → Group p n d) (hv : BasisAt v) :
    (I →₀ ZMod p) ≃+ Group p n d where
  toEquiv := Equiv.ofBijective _ hv.2
  map_add' := by
    intro a b
    let w := fun i (r : ZMod p) => r.val • v i
    change (a+b).sum w = a.sum w + b.sum w
    unfold w
    apply Finsupp.sum_add_index'
    · intro i; simp
    · intro i r s
      rw [ZMod.val_add,← add_smul]
      have e := congrArg (fun k : ℕ => k • v i) (Nat.mod_add_div (r.val+s.val) p)
      simpa only [add_smul,Nat.mul_comm p,mul_smul,hv.1,smul_zero,add_zero] using e

lemma expansion_single [Fact p.Prime] {I : Type} (v : I → Group p n d) (hv : BasisAt v)
    (i : I) : expansion v hv (Finsupp.single i 1) = v i := by
  have : 1 < p := (Fact.out : p.Prime).one_lt
  change (Finsupp.single i (1 : ZMod p)).sum (fun j r => r.val • v j) = v i
  rw [Finsupp.sum_single_index (by simp),ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt this,one_smul]

/-- The coordinates dual to the old basis, viewed as
functionals on cohomology. -/
def coordinate [NeZero p] {I : Type} (v : I → Group p n d) (hv : BasisAt v)
    (i : I) : Group p n d →+ ZMod p where
  toFun a := (expansion v hv).symm a i
  map_zero' := by simp
  map_add' := by intros; rw [map_add,Finsupp.add_apply]

lemma coordinate_pair [Fact p.Prime] {I : Type} [DecidableEq I]
    (v : I → Group p n d) (hv : BasisAt v) (i j : I) :
    coordinate v hv i (v j) = if j = i then 1 else 0 := by
  change (expansion v hv).symm (v j) i = _
  have h := (expansion v hv).symm_apply_apply (Finsupp.single j 1)
  rw [expansion_single] at h
  rw [h,Finsupp.single_apply]

theorem dual_equiv [Fact p.Prime] {I : Type} (v : I → Group p n d) (hv : BasisAt v) :
    Function.Bijective (fun f : Group p n d →+ ZMod p => fun i => f (v i)) := by
  constructor
  · intro f g h
    ext a
    obtain ⟨z,rfl⟩ := hv.2.2 a
    have e (i) := congrFun h i
    change ∀ i, f (v i) = g (v i) at e
    simp only [Finsupp.sum,map_sum,map_nsmul,e]
  · intro w
    refine ⟨(Finsupp.linearCombination (ZMod p) w).toAddMonoidHom.comp
      (expansion v hv).symm.toAddMonoidHom,?_⟩
    funext i
    change Finsupp.linearCombination (ZMod p) w ((expansion v hv).symm (v i)) = w i
    have h := (expansion v hv).symm_apply_apply (Finsupp.single i 1)
    rw [expansion_single] at h
    rw [h,Finsupp.linearCombination_single,one_smul]

section Filtration
variable {I G : Type} [AddCommGroup G]

/-- For a bounded decreasing filtration on representatives, record each
successive leading term relative to a fixed representative with that term.
No splitting of the filtration by group homomorphisms is needed. -/
theorem filtered_detection (col : I → ℕ) (Z : ℕ → Type) (v : ∀ i, Z i → G)
    (N : ℕ) (top : ∀ z : Z N, v N z = 0)
    (lead : ∀ i, i < N → Z i → {u : I // col u = i} → ZMod p)
    (step : ∀ i (hi : i < N) (x y : Z i), lead i hi x = lead i hi y →
      ∃ z : Z (i+1), v (i+1) z = v i x - v i y) :
    ∀ i, i ≤ N → ∃ f : Z i → I → ZMod p,
      ∀ x y, (∀ u, i ≤ col u → f x u = f y u) → v i x = v i y := by
  classical
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨fun _ _ => 0,fun x y _ => (top x).trans (top y).symm⟩
  | of_succ i hi ih =>
    obtain ⟨f,hf⟩ := ih
    let L := lead i hi
    let r (x : Z i) := Function.surjInv (Set.rangeFactorization_surjective (f := L))
      (Set.rangeFactorization L x)
    have hr (x : Z i) : L x = L (r x) := by
      exact (congrArg Subtype.val (Function.rightInverse_surjInv
        (Set.rangeFactorization_surjective (f := L)) (Set.rangeFactorization L x))).symm
    choose g hg using fun x => step i hi x (r x) (hr x)
    refine ⟨fun x u => if h : col u = i then L x ⟨u,h⟩ else f (g x) u,?_⟩
    intro x y h
    have e : L x = L y := by
      funext u
      simpa only [dite_eq_left u.property] using h u.val u.property.ge
    have er : r x = r y := congrArg (Function.surjInv (Set.rangeFactorization_surjective (f := L)))
      (Subtype.ext e)
    have eq := hf (g x) (g y) (by
      intro u hu
      simpa only [dite_eq_right (show col u ≠ i by omega)] using h u (by omega))
    rw [hg,hg,er] at eq
    exact sub_left_inj.mp eq

end Filtration

/-- Reduce the desired inequality to the successive leading coefficients
in a filtered model of the reduced cohomology. -/
theorem bound_of_filtration (hp : 2 < p) (hn : 0 < n) (hd : 0 < d)
    (Z : ℕ → Type) (v : ∀ i, Z i → Group p (n+1) d)
    (h0 : Function.Surjective (v 0)) (top : ∀ z : Z (d+1), v (d+1) z = 0)
    (lead : ∀ i, i < d+1 → Z i → {u : BarTerm p n d // column u = i} → ZMod p)
    (step : ∀ i (hi : i < d+1) (x y : Z i), lead i hi x = lead i hi y →
      ∃ z : Z (i+1), v (i+1) z = v i x - v i y) :
    (∀ y : Group p (n+1) d, p • y = 0) ∧ Finite (Monomial p (n+1) d →₀ ZMod p) ∧
      Nonempty (Group p (n+1) d ↪ (Monomial p (n+1) d →₀ ZMod p)) := by
  classical
  obtain ⟨f,hf⟩ := filtered_detection column Z v (d+1) top lead step 0 (Nat.zero_le _)
  let e := barEmbedding hp hn hd
  have := finite_monomials hp (Nat.succ_pos n) d
  have : Finite (BarTerm p n d) := Finite.of_injective e e.injective
  let := Fintype.ofFinite (BarTerm p n d)
  refine ⟨annihilate _ _ _,finite_coordinates hp (Nat.succ_pos n) d,⟨⟨fun a =>
    Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm (f (Function.surjInv h0 a))),?_⟩⟩⟩
  intro a b h
  have eq := Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective e h)
  have hh := hf (Function.surjInv h0 a) (Function.surjInv h0 b) (fun u _ => congrFun eq u)
  rwa [Function.rightInverse_surjInv h0 a,Function.rightInverse_surjInv h0 b] at hh

section Simplicial
open CategoryTheory.Limits
open EMRepresent.MooreClassification HomologicalComplex Opposite
open Linearize.Chains (underlying)
open EMRealization (Sing)
open scoped Simplicial
set_option backward.defeqAttrib.useBackward true

lemma finite_cocycles (T : SSet.{0}) (k : ℕ) [Finite (T.obj (op ⦋k⦌))] [NeZero p] :
    Finite (MooreCocycle T k (ZMod p)) := by
  let f : MooreCocycle T k (ZMod p) → T.obj (op ⦋k⦌) → ZMod p :=
    fun a x => ((proj T).f k ≫ a.val) (Finsupp.single x 1)
  refine Finite.of_injective f ?_
  intro a b h
  have e : (proj T).f k ≫ a.val = (proj T).f k ≫ b.val := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x r
    have eq : Finsupp.single x r = r • (Finsupp.single x 1 : T.obj (op ⦋k⦌) →₀ ℤ) := by
      rw [Finsupp.smul_single]; simp
    rw [eq,map_zsmul,map_zsmul]
    exact congrArg (fun z : ZMod p => r • z) (congrFun h x)
  have eq := congrArg ((inc T).f k ≫ ·) e
  rw [← Category.assoc,← comp_f,split,id_f,Category.id_comp,
    ← Category.assoc,← comp_f,split,id_f,Category.id_comp] at eq
  exact Subtype.ext eq

theorem finite_simplices [NeZero p] {V : SingularMoore.SM.{0}}
    (E : Concentrated V n (ZMod p)) (k : ℕ) :
    Finite ((underlying V).obj (op ⦋k⦌)) := by
  have : Finite ((Δ[k] : SSet.{0}).obj (op ⦋n⦌)) :=
    Finite.of_injective SSet.stdSimplex.objEquiv SSet.stdSimplex.objEquiv.injective
  have := finite_cocycles (p := p) Δ[k] n
  exact Finite.of_injective ((classify E Δ[k]) ∘ SSet.yonedaEquiv.symm)
    ((classify E Δ[k]).injective.comp SSet.yonedaEquiv.symm.injective)

open JointGeometry.Spectra.Specs

/-- Transfer positive-degree reduced singular classes to normalized cocycles
on any given simplicial model, retaining detection modulo coboundaries. -/
theorem model_detection (X : BasedSpace.{0}) (T : SSet.{0})
    (e : SSet.toTop.obj T ≃ₜ X) (k : ℕ) (p : ℕ) :
    ∃ f : H X (ZMod p) (k+1) → MooreCocycle T (k+1) (ZMod p),
      ∀ a b, (∃ t : (MC.obj T).X k ⟶ ModuleCat.of ℤ (ZMod p),
        (f a).val = (MC.obj T).d (k+1) k ≫ t + (f b).val) → a = b := by
  let i : SSet.toTop.obj T ≅ X.space :=
    ⟨TopCat.ofHom ⟨e,e.continuous⟩,TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,
      by ext x; exact e.symm_apply_apply x, by ext x; exact e.apply_symm_apply x⟩
  let j : T ⟶ Sing X := sSetTopAdj.unit.app T ≫ TopCat.toSSet.map i.hom
  have hj : QuasiIso (MC.map j) := by
    have hu : QuasiIso (MC.map (sSetTopAdj.unit.app T)) :=
      KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral T
    unfold j; rw [Functor.map_comp]
    have hIso : IsIso (MC.map (TopCat.toSSet.map i.hom)) :=
      (MC.mapIso (TopCat.toSSet.mapIso i)).isIso_hom
    exact (quasiIso_iff_comp_right _ (MC.map (TopCat.toSSet.map i.hom))).mpr hu
  have := mooreProjective T
  have := mooreProjective (Sing X)
  obtain ⟨q,hq⟩ := (ChainComplex.quasiIso_iff_of_projective _).mp hj
  let z := Function.surjInv (ordinary_surjective X (ZMod p) k)
  have hz : ∀ a, ordinaryClass (z a) = a :=
    Function.rightInverse_surjInv (ordinary_surjective X (ZMod p) k)
  let f : H X (ZMod p) (k+1) → MooreCocycle T (k+1) (ZMod p) :=
    fun a => ⟨q.hom.f (k+1) ≫ (z a).val,by
      rw [← Category.assoc,← Hom.comm,Category.assoc,(z a).property,comp_zero]⟩
  let back (c : MooreCocycle T (k+1) (ZMod p)) : MooreCocycle (Sing X) (k+1) (ZMod p) :=
    ⟨q.inv.f (k+1) ≫ c.val,by rw [← Category.assoc,← Hom.comm,Category.assoc,c.property,comp_zero]⟩
  have hb (a) : ordinaryClass (back (f a)) = a := by
    refine Eq.trans ((ordinary_eq _ (z a)).mpr ?_) (hz a)
    let L := q.homotopyInvHomId
    refine ⟨L.hom k (k+1) ≫ (z a).val,?_⟩
    have eq := L.comm (k+1)
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at eq
    have h := congrArg (· ≫ (z a).val) eq
    simp only [comp_f,Preadditive.add_comp,Category.assoc,(z a).property,comp_zero,add_zero,
      id_f,Category.id_comp] at h
    exact h
  refine ⟨f,?_⟩
  rintro a b ⟨t,ht⟩
  refine (hb a).symm.trans (Eq.trans ((ordinary_eq _ (back (f b))).mpr ?_) (hb b))
  refine ⟨q.inv.f k ≫ t,?_⟩
  change q.inv.f (k+1) ≫ (f a).val = _
  rw [ht,Preadditive.comp_add,← Category.assoc,Hom.comm,Category.assoc]

theorem finite_group [NeZero p] (n k : ℕ) :
    Finite (Group p (n+1) (k+1)) := by
  obtain ⟨T,b,E,e,_⟩ := positive_model (ZMod p) n
  let V := Linearize.Real.moduleSums (ZMod p) b
  have : Finite ((underlying V).obj (op ⦋k+1⦌)) := finite_simplices E _
  have := finite_cocycles (p := p) (underlying V) (k+1)
  obtain ⟨f,hf⟩ := model_detection (K (ZMod p) (n+1)) (underlying V) e k p
  apply Finite.of_injective f
  intro a b h
  exact hf a b ⟨0,by rw [h,comp_zero,zero_add]⟩

end Simplicial

section Diagonal
open CategoryTheory KTheoryFoundations
open TopologyModelSpec SimplicialHomologySpec
open SimplicialHomology.DiagonalAssembly
open private doubleDiagonalEquivalence evaluateBoth normalizedDiagonalCurryingIso
  normalizedDiagonalEvaluationIso normalizedTotalEvaluationIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def diagonalEquiv (X : BisimplicialSet.{0}) :
    HomotopyEquiv (((totalNormalized ℤ).obj (ModuleCat.of ℤ ℤ)).obj X)
      (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)) := by
  let M := ModuleCat.of ℤ ℤ
  let e := (evaluateBoth ℤ M X).mapHomotopyEquiv (doubleDiagonalEquivalence ℤ)
  let t := ((normalizedTotalEvaluationIso ℤ).app M).app X
  let a := ((normalizedDiagonalEvaluationIso ℤ ≪≫ normalizedDiagonalCurryingIso ℤ).app M).app X
  exact ((HomotopyEquiv.ofIso t.symm).trans e).trans (HomotopyEquiv.ofIso a)

open HomologicalComplex CategoryTheory.Limits

def restrictCocycle {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {d : ℕ} {A : Type} [AddCommGroup A]
    (f : C ⟶ D) (z : Cocycles D d A) : Cocycles C d A :=
  ⟨f.f d ≫ z.val, by rw [← Category.assoc,← Hom.comm,Category.assoc,z.property,comp_zero]⟩

/-- A coboundary in the normalized total suffices for equality on the diagonal. -/
lemma total_detects (X : BisimplicialSet.{0}) {k : ℕ} {A : Type} [AddCommGroup A]
    (z w : Cocycles (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)) (k+1) A)
    (h : ∃ t : (totalChains X).X k ⟶ ModuleCat.of ℤ A,
        (restrictCocycle (diagonalEquiv X).hom z).val =
        (totalChains X).d (k+1) k ≫ t + (restrictCocycle (diagonalEquiv X).hom w).val) :
    ∃ t, z.val = (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)).d (k+1) k ≫ t + w.val := by
  let D := normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)
  let q := diagonalEquiv X
  let L := q.homotopyInvHomId
  have eq (a : Cocycles (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)) (k+1) A) :
      q.inv.f (k+1) ≫ q.hom.f (k+1) ≫ a.val =
      D.d (k+1) k ≫ L.hom k (k+1) ≫ a.val + a.val := by
    have e := L.comm (k+1)
    rw [Homotopy.dNext_succ_chainComplex,Homotopy.prevD_chainComplex] at e
    have r := congrArg (· ≫ a.val) e
    simp only [comp_f,Preadditive.add_comp,Category.assoc,a.property,comp_zero,add_zero,
      id_f,Category.id_comp] at r
    exact r
  obtain ⟨t,ht⟩ := h
  change q.hom.f (k+1) ≫ z.val = (totalChains X).d (k+1) k ≫ t + q.hom.f (k+1) ≫ w.val at ht
  have e := eq z
  rw [ht,Preadditive.comp_add,eq w,← Category.assoc,Hom.comm,Category.assoc] at e
  refine ⟨q.inv.f k ≫ t + L.hom k (k+1) ≫ w.val - L.hom k (k+1) ≫ z.val,?_⟩
  rw [Preadditive.comp_sub,Preadditive.comp_add]
  change _ = (D.d _ _ ≫ _ + D.d _ _ ≫ _ - D.d _ _ ≫ _) + _
  rw [← add_sub_right_comm,add_assoc _ _ w.val, e,add_sub_cancel_left]

def boundaries (X : BisimplicialSet.{0}) (p k : ℕ) :
    AddSubgroup ((totalChains X).X (k+1) ⟶ ModuleCat.of ℤ (ZMod p)) where
  carrier := {a | ∃ t, a = (totalChains X).d (k+1) k ≫ t}
  zero_mem' := ⟨0,(comp_zero).symm⟩
  add_mem' := by
    rintro _ _ ⟨t,rfl⟩ ⟨s,rfl⟩
    exact ⟨t+s,(Preadditive.comp_add ..).symm⟩
  neg_mem' := by
    rintro _ ⟨t,rfl⟩
    exact ⟨-t,(Preadditive.comp_neg ..).symm⟩

variable {X : BisimplicialSet.{0}} {p k : ℕ}

def modBoundaries (i : ℕ) (z : Filtered X p (k+1) i) :=
  QuotientAddGroup.mk' (boundaries X p k) z.val.val

lemma filtration_end (z : Filtered X p (k+1) (k+2)) : modBoundaries (k+2) z = 0 := by
  have h : z.val.val = 0 := by
    apply HomologicalComplex₂.total.hom_ext (K := bic X) (c₁₂ := .down ℕ)
    intro i j e
    change i+j=k+1 at e
    rw [comp_zero,z.property i j e (by omega)]
  unfold modBoundaries
  rw [h,map_zero]

lemma filtration_step {i : ℕ} (x y : Filtered X p (k+1) i)
    (z : Filtered X p (k+1) (i+1)) (t : (totalChains X).X k ⟶ ModuleCat.of ℤ (ZMod p))
    (h : x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val) :
    modBoundaries (i+1) z = modBoundaries i x - modBoundaries i y := by
  unfold modBoundaries
  rw [← map_sub,h,map_add]
  have e : QuotientAddGroup.mk' (boundaries X p k) ((totalChains X).d (k+1) k ≫ t) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨t,rfl⟩
  rw [e,zero_add]

def asTotal (z : Cocycles (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X))
    (k+1) (ZMod p)) : Filtered X p (k+1) 0 :=
  ⟨restrictCocycle (diagonalEquiv X).hom z,by intros; omega⟩

/-- In a bisimplicial model, it suffices to detect a single column
modulo the leading components of total coboundaries. -/
theorem diagonal_bound {n : ℕ} (hp : 2 < p) (hn : 0 < n)
    (f : Group p (n+1) (k+1) → Cocycles
      (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)) (k+1) (ZMod p))
    (hf : ∀ a b, (∃ t, (f a).val =
      (normalizedIntegralChains.obj (bisimplicialDiagonal.obj X)).d (k+1) k ≫ t +
        (f b).val) → a = b)
    (lead : ∀ i, i < k+2 → Filtered X p (k+1) i →
      {u : BarTerm p n (k+1) // column u = i} → ZMod p)
    (step : ∀ i (hi : i < k+2) (x y : Filtered X p (k+1) i), lead i hi x = lead i hi y →
      ∃ (z : Filtered X p (k+1) (i+1)), ∃ t,
        x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val) :
    Nonempty (Group p (n+1) (k+1) ↪ (Monomial p (n+1) (k+1) →₀ ZMod p)) := by
  classical
  obtain ⟨g,hg⟩ := filtered_detection column (Filtered X p (k+1)) modBoundaries (k+2)
    filtration_end lead (by
      intro i hi x y e
      obtain ⟨z,t,h⟩ := step i hi x y e
      exact ⟨z,filtration_step x y z t h⟩) 0 (Nat.zero_le _)
  let e := barEmbedding hp hn (Nat.succ_pos k)
  have := finite_monomials hp (Nat.succ_pos n) (k+1)
  have : Finite (BarTerm p n (k+1)) := Finite.of_injective e e.injective
  let := Fintype.ofFinite (BarTerm p n (k+1))
  refine ⟨⟨fun a => Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm (g (asTotal (f a)))),?_⟩⟩
  intro a b h
  have eq := Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective e h)
  have hh := hg (asTotal (f a)) (asTotal (f b)) (fun u _ => congrFun eq u)
  apply hf a b
  apply total_detects X
  unfold modBoundaries at hh
  rw [← sub_eq_zero,← map_sub] at hh
  obtain ⟨t,ht⟩ := (QuotientAddGroup.eq_zero_iff _).mp hh
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

/-- A diagonal model and the one-column reduction suffice on the original
reduced singular cohomology group, with no degeneration hypothesis. -/
theorem bound_via_bisimplicial (hp : 2 < p) (hn : 0 < n)
    (e : SSet.toTop.obj (bisimplicialDiagonal.obj X) ≃ₜ EMRepresentSpec.K (ZMod p) (n+1))
    (lead : ∀ i, i < k+2 → Filtered X p (k+1) i →
      {u : BarTerm p n (k+1) // column u = i} → ZMod p)
    (step : ∀ i (hi : i < k+2) (x y : Filtered X p (k+1) i), lead i hi x = lead i hi y →
      ∃ z : Filtered X p (k+1) (i+1), ∃ t,
        x.val.val - y.val.val = (totalChains X).d (k+1) k ≫ t + z.val.val) :
    (∀ y : Group p (n+1) (k+1), p • y = 0) ∧
    Finite (Monomial p (n+1) (k+1) →₀ ZMod p) ∧
    Nonempty (Group p (n+1) (k+1) ↪ (Monomial p (n+1) (k+1) →₀ ZMod p)) := by
  obtain ⟨f,hf⟩ := model_detection (EMRepresentSpec.K (ZMod p) (n+1))
    (bisimplicialDiagonal.obj X) e k p
  exact ⟨annihilate _ _ _,finite_coordinates hp (Nat.succ_pos n) _,
    diagonal_bound (X := X) hp hn f hf lead step⟩
end Diagonal

/-- Express the column bound in the common total degree used by the filtration. -/
lemma detect_column {i j : ℕ} (prime : Nat.Prime p) (odd : Odd p)
    (hn : 0 < n) (hd : 2*n+1 < d) (e : i+j = d) :
    ∃ g : Cobar.Cycles p n i j → ({u : BarTerm p n d // column u = i} → ZMod p),
      ∀ x y, g x = g y → Cobar.Boundary (x.val - y.val) := by
  subst d
  exact Cobar.detect p prime odd n hn i j hd

/-- The bar filtration bounds the next reduced singular cohomology group
by the monomial count in every degree above the counit range. -/
theorem upperBound : UniversalOddUpperBoundSpec.upperBound := by
  intro ι hr p prime odd P B hP hB n hn A hfree d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hp : 2 < p := by
    have := prime.two_le
    obtain ⟨a, ha⟩ := odd
    omega
  obtain ⟨M⟩ := Bar.bar_model (ZMod p) n hn
  choose f hcomp using compare_column ι hr p prime odd P B hP hB n hn hfree M k hd
  choose g hdet using fun i (hi : i < k+2) =>
    detect_column (i := i) (j := k+1-i) prime odd hn hd (by omega)
  refine bound_via_bisimplicial (X := Bar.rows M.D) (k := k) hp hn M.e
    (fun i hi => g i hi ∘ f i hi) ?_
  intro i hi x y h
  exact hcomp i hi x y (hdet i hi (f i hi x) (f i hi y) h)

end IndexGeometry.TOP05.UniversalOddUpperBound
