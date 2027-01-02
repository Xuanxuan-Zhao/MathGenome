import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisQuotient

noncomputable section
namespace IndexGeometry.TOP05.MargolisLine
open MargolisLineSpec Cartan Resolution Exterior Periodic Restriction
open MilnorSpec (xiDeg tauDeg)
open scoped Classical
set_option linter.unusedSectionVars false
variable {p : ℕ} {A : Steenrod p} {C : Set (Op p)} {x : Op p} {r : ℕ}
  {M : Representation A} {D : ℕ}

namespace Split

theorem xi_le {i : Op p} {u : ℕ} (hu : u ∈ i.2.val.1) : xiDeg p u ≤ i.1 := by
  rw [← i.2.property.2.2.2.2]
  exact le_trans (by simpa using Profile.sum_mono ((List.singleton_sublist.mpr hu).map (xiDeg p)))
    (Nat.le_add_right _ _)

theorem tau_le {i : Op p} {u : ℕ} (hu : u ∈ i.2.val.2) : tauDeg p u ≤ i.1 := by
  rw [← i.2.property.2.2.2.2]
  exact le_trans (by simpa using Profile.sum_mono ((List.singleton_sublist.mpr hu).map (tauDeg p)))
    (Nat.le_add_left _ _)

theorem small_tau {i : Op p} {j : ℕ} (h : ∀ k ∈ i.2.val.2, k = j) :
    i.2.val.2 = [] ∨ i.2.val.2 = [j] := by
  have hn := i.2.property.2.2.1.nodup
  cases e : i.2.val.2 with
  | nil => exact Or.inl rfl
  | cons k l =>
    rw [e] at h hn
    have ek := h k (by simp)
    exact .inr (by rw [List.eq_nil_iff_forall_not_mem.mpr (show ∀ a ∈ l, False from
      fun a ha => (List.nodup_cons.mp hn).1 (by rwa [ek,← h a (by simp [ha])])),ek])

theorem exterior (hp : p.Prime) (hc : FiniteHopf A C) (hx : x ∈ C)
    {j : ℕ} (h2 : p ≠ 2) (he : x.2.val = ([],[j]))
    (lo : ∀ i ∈ C, (∀ t ∈ i.2.val.1, j < t) ∧ (∀ k ∈ i.2.val.2, j ≤ k))
    (hm : Finite M.I) (ht : Tests M D) (hd : x.1 < D) (R : Minimal M) :
    Line (red R C) (2*x.1+1) := by
  have : Fact p.Prime := ⟨hp⟩
  have deg := x.2.property.2.2.2.2
  rw [he] at deg
  simp [tauDeg] at deg
  have pos := pow_pos hp.pos j
  have xp : 0 < x.1 := by omega
  have gap (i) (hi : i ∈ C) (hs : i.1 ≤ 2*x.1) : i ∈ ({oneOp p,x} : Set (Op p)) := by
    have bound (u : ℕ) (hu : j < u) : 3*p^j ≤ p^u := by
      apply le_trans _ (Nat.pow_le_pow_right hp.pos hu)
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by have := hp.two_le; omega)
    have nil : i.2.val.1 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      have := xi_le (i := i) hu
      simp [xiDeg,h2] at this
      have := bound u ((lo i hi).1 u hu)
      omega
    have htau : ∀ u ∈ i.2.val.2, u = j := by
      intro u hu
      have := tau_le (i := i) hu
      unfold tauDeg at this
      exact le_antisymm (le_of_not_gt fun h => by have := bound u h; omega) ((lo i hi).2 u hu)
    rcases small_tau (i := i) htau with h|h
    · exact .inl (Profile.op_ext _ _ (Prod.ext nil h))
    · exact .inr (Profile.op_ext _ _ ((Prod.ext nil h).trans he.symm))
  have sub : ({oneOp p,x} : Set (Op p)) ⊆ C := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact hc.2.1
    · exact hx
  have le (i) (hi : i ∈ ({oneOp p,x} : Set (Op p))) : i.1 ≤ x.1 := by
    simp at hi
    rcases hi with rfl|rfl <;> simp [oneOp]
  have hop : FiniteHopf A {oneOp p,x} := by
    refine ⟨by simp,by simp,?_,?_⟩
    · intro i hi k hk b hb
      apply gap b (hc.2.2.1 i (sub hi) k (sub hk) b hb)
      rw [A.graded _ _ _ hb]
      have := le i hi
      have := le k hk
      omega
    · intro i hi k h g
      apply gap k (hc.2.2.2 i (sub hi) k h g)
      exact (Profile.degree_mono (i := k) (j := i) ⟨h,g⟩).trans ((le i hi).trans (by omega))
  apply Relative.line hp hc sub
  · intro i hi hn
    have := mt (gap i hi) hn
    omega
  apply acyclic_line hm
  apply exterior_acyclic hp R xp hop
  simpa using ht x 2 (.inr ⟨hd,h2,⟨j,he⟩,rfl⟩)

def period (x : Op p) (r : ℕ) := shift x 1 + shift x (r-1)

theorem period_eq (x : Op p) {r : ℕ} (hr : 1 < r) :
    period x r = (r:ℤ)*x.1 := by
  unfold period shift
  rw [← add_mul,← Nat.cast_add,show 1+(r-1) = r by omega]

/-- A family of truncated generators with a cyclic extension in each direction. -/
structure Cube (A : Steenrod p) (S : Set (Op p)) (order : Op p → ℕ) : Prop where
  fin : S.Finite
  step : ∀ T ⊆ S, ∀ i ∈ T, Cyclic A (T \ {i}) T i (order i - 1)
  distinct : Set.InjOn (fun i => period i (order i)) S

variable {S : Set (Op p)} {order : Op p → ℕ}

theorem Cube.sub (H : Cube A S order) {T} (h : T ⊆ S) : Cube A T order :=
  ⟨H.fin.subset h,fun _ h' => H.step _ (h'.trans h),H.distinct.mono h⟩

theorem smaller (hf : S.Finite) {i : Op p} (hi : i ∈ S) :
    (S \ {i}).ncard < S.ncard :=
  Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hi) hf

/-- Two different periods suffice. Removing the larger yields a line that
forces conilpotence for the smaller, hence acyclicity. -/
theorem Cube.free (H : Cube A S order) (hm : Finite M.I)
    (test : ∀ i ∈ S, LinearMap.ker (M.act (basis p i)) =
      LinearMap.range ((M.act (basis p i)) ^ (order i-1))) (R : Minimal M) :
    Acyclic (red R S) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have prev (i) (hi : i ∈ S) : Acyclic (red R (S \ {i})) :=
      ih _ (hn ▸ smaller H.fin hi) (H.sub Set.sdiff_subset)
        (fun j hj => test j hj.1) rfl
    have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S)
        (lt : period i (order i) < period j (order j)) : Acyclic (red R S) := by
      let E := cyclicExtension R (H.step S le_rfl i hi)
      apply E.acyclic (prev i hi)
      apply E.conilpotent_of_line _ lt
      exact (cyclicExtension R (H.step S le_rfl j hj)).high
        (acyclic_line hm (prev j hj) _) le_rfl
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact base R (by simp)
    by_cases he : ∃ j ∈ S, j ≠ i
    · obtain ⟨j,hj,ne⟩ := he
      rcases lt_or_gt_of_ne (mt (H.distinct hj hi) ne) with h|h
      · exact pair j hj i hi h
      · exact pair i hi j hj h
    have h := H.step S le_rfl i hi
    rw [Set.sdiff_eq_empty.mpr (show S ⊆ {i} from fun j hj =>
      show j = i from Classical.byContradiction fun hn => he ⟨j,hj,hn⟩)] at h
    exact single_acyclic R h (test i hi)

/-- Above the test threshold use the full period, even at odd primes. -/
theorem Cube.line (H : Cube A S order) (hm : Finite M.I) (L : ℤ)
    (test : ∀ i ∈ S, period i (order i) < L →
      LinearMap.ker (M.act (basis p i)) =
      LinearMap.range ((M.act (basis p i)) ^ (order i-1))) (R : Minimal M) :
    Line (red R S) L := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases he : ∃ i ∈ S, L ≤ period i (order i)
    · obtain ⟨i,hi,hle⟩ := he
      apply (cyclicExtension R (H.step S le_rfl i hi)).high _ hle
      exact ih _ (hn ▸ smaller H.fin hi) (H.sub Set.sdiff_subset)
        (fun j hj => test j hj.1) rfl
    exact acyclic_line hm (H.free hm (fun i hi => test i hi
      (lt_of_not_ge fun h => he ⟨i,hi,h⟩)) R) _

def gen (i : Op p) (r : ℕ) : Prop :=
  (∃ a b : ℕ, a < b ∧ i.2.val = (List.replicate (p^a) b,[]) ∧ r = p) ∨
  (p ≠ 2 ∧ (∃ j, i.2.val = ([],[j])) ∧ r = 2)

def height (i : Op p) : ℕ := if i.2.val.2 = [] then p else 2

theorem gen.height_eq {i : Op p} (g : gen i r) : height i = r := by
  rcases g with ⟨a,b,_,e,rfl⟩|⟨_,⟨j,e⟩,rfl⟩ <;> simp [height,e]

theorem gen.test {i : Op p} (hp : p.Prime) (g : gen i r) (ht : Tests M D)
    (h : period i r < 2*(D:ℤ)) :
    LinearMap.ker (M.act (basis p i)) = LinearMap.range ((M.act (basis p i)) ^ (r-1)) := by
  apply ht
  rcases g with ⟨a,b,ha,e,rfl⟩|⟨h2,he,rfl⟩
  · rw [period_eq i hp.one_lt,← Nat.cast_mul] at h
    exact .inl ⟨by omega,a,b,ha,e,rfl⟩
  · rw [period_eq i (by decide : 1 < 2)] at h
    norm_num at h
    exact .inr ⟨by omega,h2,he,rfl⟩

def gens (S : Set (Op p)) := {i ∈ S | gen i (height i)}

def Short (S : Set (Op p)) (t : ℕ) : Prop :=
  ∀ i ∈ S, (∀ u ∈ i.2.val.1, t ≤ u) ∧ (∀ u ∈ i.2.val.2, t ≤ u) ∧
    (∀ u, i.2.val.1.count u < p^t)

theorem short_gen (hp : p.Prime) {t : ℕ} (hs : Short S t) (h : Selected A S x r) :
    gen x r := by
  rcases h.2 with ⟨j,h2,e,hr,_⟩|⟨b,a,hb,e,hr,_⟩
  · exact .inr ⟨h2,⟨j,e⟩,hr⟩
  have lo := (hs x h.1).1 b (by rw [e]; simp [hp.ne_zero])
  have lt := (hs x h.1).2.2 b
  simp [e] at lt
  exact .inl ⟨a,b,lt_of_not_ge fun he => lt.not_ge (Nat.pow_le_pow_right hp.pos (lo.trans he)),e,hr⟩

theorem pos_mono {T : Set (Op p)} (sub : S ⊆ T) :
    Tor.pos M S ≤ Tor.pos M T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hd,v,rfl⟩
  exact Submodule.subset_span ⟨i,sub hi,hd,v,rfl⟩

theorem generated (hp : p.Prime) {t : ℕ} (hs : Short S t) (hc : FiniteHopf A S) :
    Tor.pos (regular A) S = Tor.pos (regular A) (gens S) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    apply le_antisymm _ (pos_mono fun _ hi => hi.1)
    by_cases he : ∃ i ∈ S, 0 < i.1
    · obtain ⟨i,r,h⟩ := exists_selected hp hc he
      obtain ⟨hi,sub,hop,cy⟩ := Selected.quotient hp hc h
      have eq := ih _ (hn ▸ Set.ncard_lt_ncard sub hc.1)
        (fun j hj => hs j hj.1) hop rfl
      rw [cy.generated,augmented,eq,op,pow_one]
      apply sup_le (pos_mono (T := gens S) fun j hj => ⟨hj.1.1,hj.2⟩)
      have g := short_gen hp hs h
      rintro _ ⟨v,rfl⟩
      exact Submodule.subset_span ⟨i,⟨h.1,by rw [g.height_eq]; exact g⟩,hi,v,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,hd,_⟩
      exact (he ⟨i,hi,hd⟩).elim

theorem red_gens (hp : p.Prime) {t : ℕ} (hs : Short S t) (hc : FiniteHopf A S)
    (R : Minimal M) : red R S = red R (gens S) := by
  have eq := generated hp hs hc
  funext s u
  ext v
  rw [mem_red,mem_red]
  exact ⟨fun h => lift_le (natPos S) (natPos (gens S)) eq.le (R.P s) h,
    fun h => pos_mono (fun _ hi => hi.1) h⟩

open UniversalHomologySpec (weight Word)
open MilnorSpec (tower)
local notation "wt" => UniversalHomologySpec.shift

theorem lower_weight (hp : p.Prime) {s t u : ℕ} (hs : s < t) (hu : t ≤ u+1)
    (he : x.2.val = (List.replicate (p^s) t,[])) :
    p*x.1 < 2*wt p (p^t*p^u) := by
  have deg := x.2.property.2.2.2.2
  simp [he] at deg
  have e : p^s * (p^t-1) < p^t*p^u := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (show p^t-1 < p^t by have := pow_pos hp.pos t; omega) (pow_pos hp.pos s))
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (by omega))
  have h := Nat.mul_lt_mul_of_pos_left e hp.pos
  rw [← deg,UniversalHomologySpec.shift,MilnorSpec.xiDeg]
  by_cases h2 : p = 2
  · subst p
    simpa using h
  rw [ite_eq_right h2,ite_eq_right h2,ite_eq_right (mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hp.ne_zero))]
  have ub := Nat.mul_le_mul_right (p^t*p^u) (show p ≤ 2*(p-1) by have := hp.two_le; omega)
  nlinarith only [h,ub]

theorem high_head {a k : ℕ} {w : Word} (h : Profile.high p 0 (a::w))
    (hk : k ≤ wt p a) : Profile.high p k (a::w) := by
  refine ⟨hk.trans (Nat.le_add_right _ _),?_⟩
  intro b c e ne
  obtain ⟨i,hi,_⟩ := h.2 b c e ne
  refine ⟨i,hi,?_⟩
  cases b with
  | nil => contradiction
  | cons d l =>
    simp only [List.cons_append,List.cons.injEq] at e
    rw [← e.1,UniversalHomologySpec.weight]
    exact hk.trans (Nat.le_add_right _ _)

theorem cut (hp : p.Prime) (hc : FiniteHopf A C) {s t : ℕ} (hs : s < t)
    (he : x.2.val = (List.replicate (p^s) t,[]))
    (lo : ∀ i ∈ C, (∀ u ∈ i.2.val.1, t ≤ u) ∧ (∀ k ∈ i.2.val.2, t ≤ k) ∧
      i.2.val.1.count t < p^(s+1)) :
    ∃ S ⊆ C, FiniteHopf A S ∧ Short S t ∧ ∀ i ∈ C, i ∉ S → p*x.1 < 2*i.1 := by
  have : Fact p.Prime := ⟨hp⟩
  let k := p*x.1/2+1
  refine ⟨C ∩ Profile.stage p k,Set.inter_subset_left,?_,?_,?_⟩
  · refine ⟨hc.1.inter_of_left _,⟨hc.2.1,Profile.covers p k _ (Nat.zero_lt_succ _)⟩,
      fun i hi j hj b hb => ⟨hc.2.2.1 i hi.1 j hj.1 b hb,
        Profile.closed A hi.2 hj.2 b hb⟩,fun i hi j h g =>
        ⟨hc.2.2.2 i hi.1 j h g,Profile.lower hi.2 ⟨h,g⟩⟩⟩
  · intro i hi
    refine ⟨(lo i hi.1).1,(lo i hi.1).2.1,?_⟩
    intro u
    by_contra! h
    have hu := (lo i hi.1).1 u (List.count_pos_iff.mp ((pow_pos hp.pos t).trans_le h))
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    obtain ⟨j,hj,ev⟩ := Profile.repr_power (p := p) (u+1) t (by omega)
    have dd : divides j i := by
      unfold divides
      rw [hj]
      exact ⟨List.replicate_sublist_iff.mpr h,List.nil_sublist _⟩
    apply hi.2 j dd _ _ ev
    have hw := Profile.high_power (p := p) t (u+1) 0 (by omega) (by omega)
    rw [tower,List.map_cons] at hw ⊢
    apply high_head hw
    have := lower_weight hp hs hu he
    unfold k
    omega
  · intro i hi hn
    have : ¬ i.1 < k := fun h => hn ⟨hi,Profile.covers p k i h⟩
    unfold k at this
    omega

theorem pdigit (hp : p.Prime) {a b c d : ℕ} (_hb : 0 < b)
    (e : p^a * (p^b-1) = p^c * (p^d-1)) : a ≤ c ∨ d = 0 := by
  by_cases hd : d = 0
  · exact .inr hd
  left
  by_contra! h
  have hdv : p^c * p ∣ p^c * (p^d-1) := by
    rw [← e,← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  have hx := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos c) hdv
  have hy := dvd_pow_self p hd
  have hz := Nat.dvd_sub hy hx
  rw [show p^d - (p^d-1) = 1 by have := pow_pos hp.pos d; omega] at hz
  exact hp.not_dvd_one hz

theorem powers_eq (hp : p.Prime) {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (e : p^a * xiDeg p b = p^c * xiDeg p d) : a = c ∧ b = d := by
  have eq : p^a * (p^b-1) = p^c * (p^d-1) := by
    unfold xiDeg at e
    split at e
    · subst p; exact e
    · rw [mul_left_comm,mul_left_comm (p^c)] at e
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e
  have h := le_antisymm ((pdigit hp hb eq).resolve_right hd.ne')
    ((pdigit hp hd eq.symm).resolve_right hb.ne')
  subst c
  have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) eq
  exact ⟨rfl,(pow_right_strictMono₀ hp.one_lt).injective (by
    have := pow_pos hp.pos b; have := pow_pos hp.pos d; omega)⟩

theorem mixed_ne (hp : p.Prime) {i j : Op p} {b : ℕ}
    (hj : j.2.val = ([],[b])) (h : p ≠ 2) :
    period i p ≠ period j 2 := by
  intro e
  have deg := j.2.property.2.2.2.2
  simp [hj,tauDeg] at deg
  rw [period_eq i hp.one_lt,period_eq j (by decide : 1 < 2)] at e
  have eq : p*i.1 = 2*j.1 := by exact_mod_cast e
  have hv : p ∣ j.1 := (hp.dvd_mul.mp (show p ∣ 2*j.1 from ⟨_,eq.symm⟩)).resolve_left
    (fun h' => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'))
  rw [← deg] at hv
  cases b with
  | zero => simp [hp.not_dvd_one] at hv
  | succ b =>
    have h' := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero b)) 2) hv
    rw [show 2*p^(b+1)-(2*p^(b+1)-1) = 1 by have := pow_pos hp.pos (b+1);omega] at h'
    exact hp.not_dvd_one h'

theorem distinct (hp : p.Prime) (S : Set (Op p)) :
    Set.InjOn (fun i => period i (height i)) (gens S) := by
  have : Fact p.Prime := ⟨hp⟩
  intro i hi j hj e
  change period i (height i) = period j (height j) at e
  have di := i.2.property.2.2.2.2
  have dj := j.2.property.2.2.2.2
  rcases hi.2 with ⟨a,b,hab,ei,hi⟩|⟨h2,⟨b,ei⟩,hi⟩ <;>
    rcases hj.2 with ⟨c,d,hcd,ej,hj⟩|⟨h2',⟨d,ej⟩,hj⟩ <;> rw [hi,hj] at e
  · rw [period_eq _ hp.one_lt,period_eq _ hp.one_lt] at e
    have eq : i.1 = j.1 := by exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) e
    simp [ei] at di
    simp [ej] at dj
    obtain ⟨rfl,rfl⟩ := powers_eq hp (by omega : 0 < b) (by omega : 0 < d)
      (di.trans (eq.trans dj.symm))
    exact Profile.op_ext _ _ (ei.trans ej.symm)
  · exact (mixed_ne hp ej h2' e).elim
  · exact (mixed_ne hp ei h2 e.symm).elim
  · rw [period_eq _ (by decide : 1 < 2),period_eq _ (by decide : 1 < 2)] at e
    simp [ei,tauDeg] at di
    simp [ej,tauDeg] at dj
    norm_num at e
    have eq : b = d := (pow_right_strictMono₀ hp.one_lt).injective (by
      have := pow_pos hp.pos b; have := pow_pos hp.pos d; omega)
    subst d
    exact Profile.op_ext _ _ (ei.trans ej.symm)

def Elementary (A : Steenrod p) := ∀ {S : Set (Op p)} {t : ℕ}, Short S t →
  FiniteHopf A S → ∀ T ⊆ gens S, ∀ i ∈ T, Cyclic A (T \ {i}) T i (height i - 1)

theorem polynomial (hp : p.Prime) (hel : Elementary A) (hc : FiniteHopf A C)
    {s t : ℕ} (hs : s < t) (he : x.2.val = (List.replicate (p^s) t,[]))
    (lo : ∀ i ∈ C, (∀ u ∈ i.2.val.1, t ≤ u) ∧ (∀ k ∈ i.2.val.2, t ≤ k) ∧
      i.2.val.1.count t < p^(s+1))
    (hm : Finite M.I) (ht : Tests M D) (hd : p*x.1 < 2*D) (R : Minimal M) :
    Line (red R C) ((p:ℤ)*x.1+1) := by
  obtain ⟨S,hsub,hop,short,gap⟩ := cut hp hc hs he lo
  apply Relative.line hp hc hsub
  · intro i hi hn
    rw [← Nat.cast_mul]
    have := gap i hi hn
    omega
  rw [red_gens hp short hop]
  have cube : Cube A (gens S) height :=
    ⟨hop.1.subset (fun _ hi => hi.1),hel short hop,distinct hp S⟩
  apply cube.line hm
  intro i hi h
  apply gen.test hp hi.2 ht
  rw [← Nat.cast_mul] at h
  omega

theorem reduction (hp : p.Prime) (hel : Elementary A)
    (hc : FiniteHopf A C) (hx : Selected A C x r)
    (hm : Finite M.I) (ht : Tests M D) (hd : r*x.1 < 2*D) (R : Minimal M)
    (hcase : (∃ j, x.2.val = ([],[j])) ∨
      (∃ s t : ℕ, s < t ∧ x.2.val = (List.replicate (p^s) t,[]))) :
    ∃ L : ℤ, (r:ℤ)*x.1 < L ∧ Line (red R C) L := by
  refine ⟨(r:ℤ)*x.1+1,by omega,?_⟩
  rcases hx.2 with ⟨j,h2,e,hr,lo⟩|⟨t,s,_,e,hr,lo⟩
  · rw [hr] at hd ⊢
    norm_num
    exact exterior hp hc hx.1 h2 e lo hm ht (by omega) R
  rw [hr] at hd ⊢
  rcases hcase with ⟨j,hj⟩|⟨a,b,hab,he⟩
  · simp [e] at hj
  have eq : List.replicate (p^s) t = List.replicate (p^a) b := congrArg Prod.fst (e.symm.trans he)
  have len := congrArg List.length eq
  simp only [List.length_replicate] at len
  have es : s = a := (pow_right_strictMono₀ hp.one_lt).injective len
  have et : t = b := (List.mem_replicate.mp (show t ∈ List.replicate (p^a) b by
    rw [← eq]; simp [hp.ne_zero])).2
  exact polynomial hp hel hc (by omega : s < t) e lo hm ht hd R

open Selected (P L)
open LinearMap (range)
abbrev Endo (p : ℕ) := Module.End (ZMod p) (Alg p)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (Alg p)

def Exact (X : Endo p) (l : ℕ) (U : Sub p) :=
  ∀ v, X v ∈ U ↔ v ∈ U ⊔ range (X ^ l)

def StableUnder (X : Endo p) (U : Sub p) := ∀ v ∈ U, X v ∈ U
def Skew (X Y : Endo p) := ∃ c : ZMod p, c ≠ 0 ∧ ∀ v, X (Y v) = c • Y (X v)
variable {X Y : Endo p} {U : Sub p} {k l : ℕ}

theorem StableUnder.pow (h : StableUnder X U) (n : ℕ) : StableUnder (X^n) U := by
  induction n with
  | zero => exact fun _ hv => hv
  | succ n ih =>
    intro v hv
    rw [pow_succ',Module.End.mul_apply]
    exact h _ (ih _ hv)

theorem Skew.symm [Fact p.Prime] (h : Skew X Y) : Skew Y X := by
  obtain ⟨c,hc,e⟩ := h
  exact ⟨c⁻¹,inv_ne_zero hc,fun v => by rw [e,inv_smul_smul₀ hc]⟩

theorem Skew.pow (h : Skew X Y) (n : ℕ) [Fact p.Prime] : Skew X (Y^n) := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨c^n,pow_ne_zero n hc,fun v => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,e,ih,map_smul,smul_smul,pow_succ']

theorem Skew.stable (h : Skew X Y) (hx : StableUnder X U) :
    StableUnder X (U ⊔ range Y) := by
  obtain ⟨c,_,e⟩ := h
  rintro _ hv
  obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,e]
  exact Submodule.add_mem_sup (hx _ ha) ((range Y).smul_mem _ ⟨_,rfl⟩)

theorem Exact.stable (h : Exact X k U) : StableUnder X U :=
  fun v hv => (h v).mpr (Submodule.mem_sup_left hv)

theorem Exact.nil (h : Exact X k U) (v : Alg p) : X ((X^k) v) ∈ U :=
  (h _).mpr (Submodule.mem_sup_right ⟨_,rfl⟩)

theorem Exact.all (h : Exact X k U) (n : ℕ) (hn : n ≤ k) (v : Alg p)
    (hv : (X^n) v ∈ U) : v ∈ U ⊔ range X := by
  induction n generalizing v with
  | zero => exact Submodule.mem_sup_left hv
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply] at hv
    obtain ⟨a,ha,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp ((h _).mp hv)
    have he' : (X^n) (v - X ((X^(k-(n+1))) b)) ∈ U := by
      rw [map_sub,← Module.End.mul_apply,← Module.End.mul_apply,← pow_succ,
        ← pow_add,show n+1+(k-(n+1)) = k by omega,← he,add_sub_cancel_right]
      exact ha
    simpa using (U ⊔ range X).add_mem (ih (by omega) _ he')
      (Submodule.mem_sup_right (show X ((X^(k-(n+1))) b) ∈ range X from ⟨_,rfl⟩))

variable [Fact p.Prime]
theorem descend (e : Exact Y l U) (f : Exact X k (U ⊔ range Y))
    (sk : Skew X Y) (st : StableUnder X U) (nil : ∀ v, X ((X^k) v) = 0) :
    Exact X k U := by
  let V := U ⊔ range (X^k)
  have vs : StableUnder Y V := (sk.symm.pow k).stable e.stable
  intro v
  constructor
  · intro hv
    have aux (n : ℕ) (hn : n ≤ l+1) : v ∈ V ⊔ range (Y^n) := by
      induction n with
      | zero => exact Submodule.mem_sup_right ⟨v,rfl⟩
      | succ n ih =>
        obtain ⟨a,ha,_,⟨b,rfl⟩,eq⟩ := Submodule.mem_sup.mp (ih (by omega))
        have xa : X a ∈ U := by
          obtain ⟨w,hw,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
          rw [map_add,nil,add_zero]
          exact st _ hw
        have xb : X ((Y^n) b) ∈ U := by
          rw [← eq,map_add] at hv
          simpa using U.sub_mem hv xa
        obtain ⟨c,hc,ce⟩ := sk.pow n
        rw [ce] at xb
        have yx : (Y^n) (X b) ∈ U := by
          simpa [inv_smul_smul₀ hc] using U.smul_mem c⁻¹ xb
        have hb := (f b).mp (e.all n (by omega) _ yx)
        rw [sup_right_comm] at hb
        obtain ⟨w,hw,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hb
        rw [← eq,map_add,← add_assoc,← Module.End.mul_apply,← pow_succ]
        exact Submodule.add_mem_sup (V.add_mem ha (vs.pow n _ hw)) ⟨_,rfl⟩
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (aux _ le_rfl)
    rw [pow_succ',Module.End.mul_apply]
    exact V.add_mem ha (Submodule.mem_sup_left (e.nil b))
  · intro hv
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,nil,add_zero]
    exact st _ ha

theorem ascend (e : Exact Y l U) (f : Exact X k (U ⊔ range Y))
    (sk : Skew X Y) (st : StableUnder X U) (nil : ∀ v, X ((X^k) v) = 0) :
    Exact Y l (U ⊔ range X) := by
  intro v
  constructor
  · intro hv
    obtain ⟨a,ha,_,⟨b,rfl⟩,eq⟩ := Submodule.mem_sup.mp hv
    have xb : X b ∈ U ⊔ range Y := by
      rw [eq_sub_iff_add_eq'.mpr eq]
      exact sub_mem (Submodule.mem_sup_right ⟨_,rfl⟩) (Submodule.mem_sup_left ha)
    obtain ⟨w,hw,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ((f b).mp xb)
    obtain ⟨m,hm,_,⟨u,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c,_,ce⟩ := sk
    have h : Y (v - c • X u) ∈ U := by
      rw [map_add,nil,add_zero,map_add,ce] at eq
      rw [map_sub,map_smul,← eq,← add_assoc,add_sub_cancel_right]
      exact U.add_mem ha (st _ hm)
    rw [sup_right_comm]
    simpa using ((U ⊔ range (Y^l)) ⊔ range X).add_mem
      (Submodule.mem_sup_left ((e _).mp h))
      (Submodule.mem_sup_right ((range X).smul_mem c ⟨u,rfl⟩))
  · intro hv
    obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact add_mem (sk.symm.stable e.stable _ ha) (Submodule.mem_sup_left (e.nil b))

theorem gen.pos {i : Op p} (h : gen i r) : 0 < i.1 := by
  have hp : p.Prime := Fact.out
  by_contra! he
  have ee : i.2.val = ([],[]) := congrArg (fun j : Op p => j.2.val)
    (op_zero hp i (by omega))
  rcases h with ⟨a,b,_,e,_⟩|⟨_,⟨b,e⟩,_⟩
  · have := congrArg (fun z : List ℕ × List ℕ => z.1.length) (ee.symm.trans e)
    simp at this
    exact (pow_ne_zero a hp.ne_zero) this.symm
  · simp [ee] at e

theorem remove 
    (h : Selected A S x r) : gens (rest S x) = gens S \ {x} := by
  have hp : p.Prime := Fact.out
  ext i
  constructor
  · exact fun hi => ⟨⟨hi.1.1,hi.2⟩,fun (e : i = x) =>
      hi.1.2 (by rw [e];exact ⟨.refl _,.refl _⟩)⟩
  rintro ⟨⟨hi,g⟩,ne⟩
  refine ⟨⟨hi,fun d => ne (show i = x from ?_)⟩,g⟩
  obtain ⟨u,v⟩ := d
  rcases h.2 with ⟨j,_,e,_,_⟩|⟨b,a,_,e,_,lo⟩ <;>
    rcases g with ⟨m,n,_,f,_⟩|⟨_,⟨n,f⟩,_⟩ <;>
    rw [e,f] at u v
  · simp at v
  · have eq : j = n := by simpa using v
    exact Profile.op_ext _ _ (by rw [e,f,eq])
  · have len := u.length_le
    simp only [List.length_replicate] at len
    have hn : b = n := (List.mem_replicate.mp
      (show b ∈ List.replicate (p^m) n from u.subset (by simp [hp.ne_zero]))).2
    subst n
    have ub := (lo i hi).2.2
    simp [f] at ub
    have hm : m ≤ a := le_of_not_gt fun h' => ub.not_ge (Nat.pow_le_pow_right hp.pos h')
    exact Profile.op_ext _ _ (by rw [e,f,le_antisymm len (Nat.pow_le_pow_right hp.pos hm)])
  · have len := u.length_le
    simp [hp.ne_zero] at len

theorem add_gen {i : Op p} (hi : 0 < i.1) (T : Set (Op p)) :
    P A (insert i T) = P A T ⊔ range (L A i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,hp,v,rfl⟩
    rcases hj with rfl|hj
    · exact Submodule.mem_sup_right ⟨v,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,hj,hp,v,rfl⟩)
  · refine sup_le (pos_mono (Set.subset_insert _ _)) ?_
    rintro _ ⟨v,rfl⟩
    exact Submodule.subset_span ⟨i,Set.mem_insert _ _,hi,v,rfl⟩

def Relations (A : Steenrod p) (S : Set (Op p)) :=
  (∀ i ∈ S, ∀ j ∈ S, Skew (L A i) (L A j)) ∧
  (∀ i ∈ S, ∀ v, L A i ((L A i ^ (height i - 1)) v) = 0)

def Independent (A : Steenrod p) (S : Set (Op p)) :=
  ∀ U ⊆ S, ∀ i ∈ S, i ∉ U → Exact (L A i) (height i - 1) (P A U)

theorem keep {T : Set (Op p)} (h : ∀ j ∈ T, Skew (L A x) (L A j)) :
    StableUnder (L A x) (P A T) := by
  suffices P A T ≤ (P A T).comap (L A x) from fun _ hv => this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,hd,v,rfl⟩
  obtain ⟨c,_,e⟩ := h j hj
  change L A x (L A j v) ∈ P A T
  rw [e]
  exact (P A T).smul_mem c (Submodule.subset_span ⟨j,hj,hd,_,rfl⟩)

theorem extend_indep {T : Set (Op p)} (fin : T.Finite)
    (pos : ∀ j ∈ T, 0 < j.1) (hx : 0 < x.1) (prev : Independent A T)
    (sk : ∀ j ∈ T, Skew (L A x) (L A j))
    (nil : ∀ v, L A x ((L A x ^ (height x - 1)) v) = 0)
    (f : Exact (L A x) (height x - 1) (P A T)) : Independent A (insert x T) := by
  have get (V : Set (Op p)) (hv : V ⊆ T) : Exact (L A x) (height x - 1) (P A V) := by
    induction hn : (T \ V).ncard using Nat.strong_induction_on generalizing V with
    | h n ih =>
      by_cases eq : T ⊆ V
      · rwa [Set.Subset.antisymm hv eq]
      obtain ⟨j,hj,ne⟩ := Set.not_subset.mp eq
      have sub : T \ insert j V ⊂ T \ V := by
        exact ⟨fun _ h => ⟨h.1,fun h' => h.2 (.inr h')⟩,
          fun h => (h (show j ∈ T \ V from ⟨hj,ne⟩)).2 (Set.mem_insert _ _)⟩
      have next := ih _ (hn ▸ Set.ncard_lt_ncard sub (fin.sdiff)) _ (Set.insert_subset hj hv) rfl
      rw [add_gen (pos j hj)] at next
      exact descend (prev V hv j hj ne) next (sk j hj) (keep fun _ h => sk _ (hv h)) nil
  intro U hu i hi hn
  have sub : U \ {x} ⊆ T := fun j hj => (hu hj.1).resolve_left hj.2
  rcases hi with rfl|hi
  · exact get _ (by simpa [Set.sdiff_singleton_eq_self hn] using sub)
  by_cases he : x ∈ U
  · have hh : U = insert x (U \ {x}) := by ext j; simp; grind
    rw [hh,add_gen hx]
    have next := get _ (Set.insert_subset hi sub)
    rw [add_gen (pos i hi)] at next
    exact ascend (prev _ sub i hi fun h => hn h.1) next (sk i hi)
      (keep fun _ h => sk _ (sub h)) nil
  · exact prev U (by simpa [Set.sdiff_singleton_eq_self he] using sub) i hi hn

theorem independent (hp : p.Prime) (hc : FiniteHopf A S) {t : ℕ}
    (hs : Short S t) (rel : Relations A (gens S)) : Independent A (gens S) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases he : ∃ i ∈ S, 0 < i.1
    · obtain ⟨i,r,h⟩ := exists_selected hp hc he
      obtain ⟨hi,sub,hop,cy⟩ := Selected.quotient hp hc h
      have shr : Short (rest S i) t := fun j hj => hs j hj.1
      have g := short_gen hp hs h
      have gi : i ∈ gens S := ⟨h.1,by rw [g.height_eq];exact g⟩
      have inc : gens (rest S i) ⊆ gens S := fun j hj => ⟨hj.1.1,hj.2⟩
      have prev := ih _ (hn ▸ Set.ncard_lt_ncard sub hc.1) hop shr
        ⟨fun j hj k hk => rel.1 j (inc hj) k (inc hk),fun j hj => rel.2 j (inc hj)⟩ rfl
      have eq : gens S = insert i (gens (rest S i)) := by
        rw [remove h]
        ext j; simp; grind
      rw [eq]
      apply extend_indep (hop.1.subset fun _ hj => hj.1) (fun j hj => hj.2.pos)
        hi prev (fun j hj => rel.1 i gi j (inc hj)) (rel.2 i gi)
      rw [g.height_eq,P,← generated hp shr hop]
      intro v
      simpa only [op,augmented,pow_one] using cy.left v
    · exact fun _ _ i hi => (he ⟨i,hi.1,hi.2.pos⟩).elim

theorem elementary_of_relations (hp : p.Prime)
    (rel : ∀ {S : Set (Op p)} {t}, Short S t → FiniteHopf A S → Relations A (gens S)) :
    Elementary A := by
  intro S t hs hc T ht i hi
  have h := independent hp hc hs (rel hs hc) (T \ {i}) (Set.sdiff_subset.trans ht)
    i (ht hi) (by simp)
  have e : ExactPair (regular A) (T \ {i}) i 1 (height i-1) := by
    intro v
    simp only [op,augmented,pow_one]
    exact h v
  refine ⟨?_,e,reverse_pair e⟩
  rw [augmented,op,pow_one]
  have eq : insert i (T \ {i}) = T := by ext j; simp; grind
  have hh := add_gen (A := A) (ht hi).2.pos (T \ {i})
  rw [eq] at hh
  exact hh

open MilnorConvolutionSpec MilnorConvolution
open Selected (D sign space basic L_mem D_mem)
set_option maxHeartbeats 900000
variable {i j z : Op p} {t : ℕ}

def Atom (z : Op p) := (∃ u, z.2.val = ([u],[])) ∨ (∃ u, z.2.val = ([],[u]))

theorem word_zero {w : Word} (hw : ev z = delta p w)
    (cut : ∀ a b, w = a ++ b → ∃ l m : Op p, ev l = delta p a ∧ ev m = delta p b ∧
      (l ≠ i ∨ m ≠ j)) :
    A.mul (basis p i) (basis p j) z = 0 := by
  let F := (Finsupp.lapply z : Alg p →ₗ[ZMod p] ZMod p).comp (A.mul (basis p i))
  have aux (b : Word) (hb : valid p b) :
      F (A.word b) = if ∃ a, w = a ++ b ∧ ev i = delta p a then 1 else 0 := by
    let G := (Finsupp.lapply z : Alg p →ₗ[ZMod p] ZMod p).comp (A.mul.flip (A.word b))
    have eq (a) (ha : valid p a) : G (A.word a) = delta p w (a++b) := by
      change A.mul (A.word a) (A.word b) z = _
      have h : valid p (a++b) := fun e => by simp [ha e,hb e]
      rw [A.composite _ _ h,A.pairing _ h]
      exact congrFun hw _
    change G (basis p i) = _
    by_cases he : ∃ a, w = a ++ b
    · obtain ⟨a,e⟩ := he
      obtain ⟨l,m,hl,_,_⟩ := cut a b e
      have val : G (basis p i) = basis p i l := by
        apply by_words A G (Finsupp.lapply l) _ _
        intro u hu
        rw [eq _ hu,Finsupp.lapply_apply,A.pairing _ hu]
        change _ = ev l u
        rw [hl,e]; simp [delta]
      rw [val]
      split
      · next h =>
        obtain ⟨a',ea,hi⟩ := h
        have := List.append_cancel_right (e.symm.trans ea)
        subst a'
        have il : basis p i l = basis p i i := by
          refine by_words A (Finsupp.lapply l) (Finsupp.lapply i) ?_ (basis p i)
          intro u hu
          simp only [Finsupp.lapply_apply,A.pairing _ hu]
          exact congrFun (hl.trans hi.symm) _
        rw [il];simp [basis]
      · next h =>
        have ne : l ≠ i := fun h' => h ⟨a,e,h' ▸ hl⟩
        simp [basis,ne]
    · rw [ite_eq_right (show ¬ ∃ a, w = a ++ b ∧ ev i = delta p a from
        fun ⟨a,h,_⟩ => he ⟨a,h⟩)]
      apply by_words A G 0 _ _
      intro a ha
      rw [eq _ ha]
      exact ite_eq_right (fun e => he ⟨_,e.symm⟩)
  change F (basis p j) = 0
  by_cases he : ∃ a b, w = a ++ b ∧ ev i = delta p a
  · obtain ⟨a,b,e,hi⟩ := he
    obtain ⟨l,m,hl,hm,ne⟩ := cut a b e
    have li : l = i := by
      by_contra hn
      have il : basis p i l = basis p i i := by
        refine by_words A (Finsupp.lapply l) (Finsupp.lapply i) ?_ (basis p i)
        intro u hu
        simp only [Finsupp.lapply_apply,A.pairing _ hu]
        exact congrFun (hl.trans hi.symm) _
      simp [basis,hn] at il
    have mj := ne.resolve_left (not_not.mpr li)
    have val : F (basis p j) = basis p j m := by
      apply by_words A F (Finsupp.lapply m) _ _
      intro u hu
      rw [aux _ hu,Finsupp.lapply_apply,A.pairing _ hu]
      change _ = ev m u
      rw [hm]
      unfold delta
      congr 1
      apply propext
      constructor
      · rintro ⟨a',ea,h'⟩
        have ha : a = a' := by
          by_contra hn
          have := congrFun (hi.symm.trans h') a
          simp [delta,hn] at this
        subst a'
        exact List.append_cancel_left (ea.symm.trans e)
      · rintro rfl; exact ⟨_,e,hi⟩
    rw [val]; simp [basis,mj]
  apply by_words A F 0 _ _
  intro b hb
  rw [aux _ hb]
  exact ite_eq_right (fun ⟨a,h,k⟩ => he ⟨a,b,h,k⟩)

theorem tau_repr (h2 : p ≠ 2) (u : ℕ) :
    ∃ m : Op p, m.2.val = ([],[u]) ∧ ev m = delta p (tower p u ++ [0]) := by
  refine ⟨⟨_,([],[u]),by simp,by simp,by simp,fun e => (h2 e).elim,rfl⟩,rfl,?_⟩
  change Cartan.C p (U p) (Cartan.C p (T p u) (U p)) = T p u
  rw [right_unit _ (fun e => (h2 e).elim),left_unit _ (fun e => (h2 e).elim)]

theorem tower_cut {u : ℕ} {a b : Word} (e : tower p u = a ++ b) (ha : a ≠ []) :
    ∃ l : Op p, ev l = delta p a ∧ l.2.val = (List.replicate (p^b.length) (u-b.length),[]) ∧
      b = tower p b.length := by
  have len := congrArg List.length e
  simp [Milnor.Pair.tower_len] at len
  have := List.length_pos_iff.mpr ha
  have cut := Milnor.Pair.cut p u b.length (by omega)
  have eq := List.append_inj (e.symm.trans cut.symm) (by
    simp [Milnor.Pair.high,Milnor.Pair.tower_len]; omega)
  obtain ⟨l,hl,ev⟩ := Profile.repr_power (p := p) (u-b.length) b.length (by omega)
  exact ⟨l,by rw [eq.1]; exact ev,hl,eq.2⟩

theorem atom_mul (hs : Short S t) (hi : i ∈ S) (hj : j ∈ S)
    (ni : i ≠ oneOp p) (nj : j ≠ oneOp p) (hz : Atom z) :
    A.mul (basis p i) (basis p j) z = 0 := by
  have hp : p.Prime := Fact.out
  have key {u n : ℕ} {l : Op p} (hl : l.2.val = (List.replicate (p^n) u,[]))
      (h : t ≤ n) : l ≠ i := by
    rintro rfl
    have := (hs l hi).2.2 u
    simp [hl] at this
    exact this.not_ge (Nat.pow_le_pow_right hp.pos h)
  rcases hz with ⟨u,e⟩|⟨u,e⟩
  · have hu := z.2.property.1 u (by simp [e])
    obtain ⟨l,hl,el⟩ := Profile.repr_power (p := p) u 0 hu
    have eq : l = z := Profile.op_ext _ _ (by simpa [e] using hl)
    subst l
    simp at el
    apply word_zero el
    intro a b he
    by_cases ha : a = []
    · subst a; simp at he; subst b
      exact ⟨oneOp p,z,one_ev,el,.inl ni.symm⟩
    by_cases hb : b = []
    · subst b; simp at he; subst a
      exact ⟨z,oneOp p,el,one_ev,.inr nj.symm⟩
    obtain ⟨l,hl,fl,eb⟩ := tower_cut (p := p) he ha
    obtain ⟨m,hm,em⟩ := Profile.repr_power (p := p) b.length 0 (List.length_pos_iff.mpr hb)
    simp only [pow_zero,one_mul,List.map_id_fun',List.replicate_one] at hm em
    refine ⟨l,m,hl,em.trans (by rw [← eb]; rfl),?_⟩
    by_cases h : m = j
    · subst m; exact .inl (key fl ((hs j hj).1 _ (by simp [hm])))
    exact .inr h
  · have h2 : p ≠ 2 := fun h => by have := z.2.property.2.2.2.1 h; simp [e] at this
    obtain ⟨l,hl,el⟩ := tau_repr h2 u
    have eq := Profile.op_ext l z (hl.trans e.symm)
    subst l
    apply word_zero el
    intro a b he
    by_cases ha : a = []
    · subst a; simp at he; subst b
      exact ⟨oneOp p,z,one_ev,el,.inl ni.symm⟩
    cases b using List.reverseRecOn with
    | nil =>
      simp at he; subst a
      exact ⟨z,oneOp p,el,one_ev,.inr nj.symm⟩
    | append_singleton b k =>
      rw [← List.append_assoc] at he
      have hk : k = 0 := by simpa using (List.append_inj_right' he rfl).symm
      subst k
      obtain ⟨l,hl,fl,eb⟩ := tower_cut (p := p) (List.append_inj_left' he rfl) ha
      obtain ⟨m,hm,em⟩ := tau_repr h2 b.length
      refine ⟨l,m,hl,em.trans (by rw [← eb]),?_⟩
      by_cases h : m = j
      · subst m; exact .inl (key fl ((hs j hj).2.1 _ (by simp [hm])))
      exact .inr h

def proj (z : Op p) : Square p →ₗ[ZMod p] Alg p :=
  Finsupp.lcomapDomain (Prod.mk z) (fun _ _ e => congrArg Prod.snd e)

theorem proj_basis (z i j : Op p) :
    proj z (basis p (i,j)) = basis p i z • basis p j := by
  ext k
  change basis p (i,j) (z,k) = _
  rw [Finsupp.smul_apply]
  simp [basis,Finsupp.single_apply,ite_and]; split_ifs <;> rfl

theorem proj_one (v : Alg p) : proj (oneOp p) (diag A v) = v := by
  ext k; exact (counit A k v).2

theorem atom_ne (hz : Atom z) : z ≠ oneOp p := by
  rintro rfl
  rcases hz with ⟨u,h⟩|⟨u,h⟩ <;> simp [oneOp] at h

theorem deriv (hs : Short S t) (hc : FiniteHopf A S) (hi : i ∈ S) (hj : j ∈ S)
    (hz : Atom z) :
    Selected.D A z (L A i (basis p j)) =
      A.mul (Selected.D A z (basis p i)) (basis p j) +
      sign z i • L A i (Selected.D A z (basis p j)) := by
  let e := oneOp p
  have aux (u v : Square p) (hu : u = diag A (basis p i)) (hv : v = diag A (basis p j)) :
      proj z (box A u v) = A.mul (proj z u) (proj e v) +
        sign z i • A.mul (proj e u) (proj z v) := by
    refine Cartan.agree ((proj z).comp ((box A).flip v))
      (((A.mul.flip (proj e v)).comp (proj z)) +
       sign z i • ((A.mul.flip (proj z v)).comp (proj e))) u ?_
    rintro ⟨a,b⟩ ha
    rw [hu] at ha
    refine Cartan.agree ((proj z).comp (box A (basis p (a,b))))
      (((A.mul (proj z (basis p (a,b)))).comp (proj e)) +
       sign z i • ((A.mul (proj e (basis p (a,b)))).comp (proj z))) v ?_
    rintro ⟨c,d⟩ hd
    rw [hv] at hd
    have mem {x y w : Op p} (h : w ∈ S) (ne : diag A (basis p w) (x,y) ≠ 0) : x ∈ S :=
      have h' := Profile.support_left A w (x,y) ne
      hc.2.2.2 w h x h'.1 h'.2
    have hn := atom_ne hz
    ext k
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,proj_basis,
      box,lin_basis,cross,map_smul]
    simp only [Finsupp.add_apply,Finsupp.smul_apply]
    change ((-1:ZMod p)^(b.1*c.1)) • tensor (L A a (basis p c)) (L A b (basis p d)) (z,k) = _ + _
    rw [tensor_apply]
    unfold L
    by_cases na : a = oneOp p
    · subst a
      have eq : b = i := by
        rw [(counit A b _).2] at ha
        by_contra he; simp [basis,he] at ha
      subst b
      rw [(A.unit _).1]
      by_cases eq : z = c
      · subst c; simp [basis,e,hn,sign]
      · simp [basis,e,hn,eq]
    by_cases nc : c = oneOp p
    · subst c
      rw [(A.unit _).2]
      simp [basis,e,show (oneOp p).1 = 0 from rfl,hn,Ne.symm na]
    rw [atom_mul hs (mem hi ha) (mem hj hd) na nc hz]
    simp [basis,e,Ne.symm na,Ne.symm nc]
  have eq := aux _ _ rfl rfl
  rw [← diag_mul,show e = oneOp p from rfl,proj_one,proj_one] at eq
  exact eq

theorem detect (A : Steenrod p) (v : Alg p) (h : v (oneOp p) = 0)
    (hd : ∀ z, Atom z → Selected.D A z v = 0) : v = 0 := by
  ext i
  suffices ∀ z, Atom z → divides z i → v i = 0 by
    by_cases he : i.2.val.1 = []
    · by_cases hf : i.2.val.2 = []
      · rw [Profile.op_ext i (oneOp p) (Prod.ext he hf)]
        exact h
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hf
      have h2 : p ≠ 2 := fun e => by rw [i.2.property.2.2.2.1 e] at hj; contradiction
      obtain ⟨z,hz,_⟩ := tau_repr h2 j
      exact this z (.inr ⟨j,hz⟩) (by unfold divides;rw [hz];simp [hj])
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨z,hz,_⟩ := Profile.repr_power (p := p) j 0 (i.2.property.1 j hj)
    simp at hz
    exact this z (.inl ⟨j,hz⟩) (by unfold divides;rw [hz];simp [hj])
  intro z hz hi
  obtain ⟨k,c,hc⟩ := Profile.detach z i hi
  rw [Profile.factor_coord A hc,← Selected.D_apply,hd _ hz]
  simp

theorem sign_symm (i j : Op p) : sign i j = sign j i := by simp [sign,mul_comm]
theorem sign_sq (i j : Op p) : sign i j * sign i j = 1 := by
  unfold sign
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem commute (hs : Short S t) (hc : FiniteHopf A S) (hi : i ∈ S) (hj : j ∈ S) :
    L A i (basis p j) = sign i j • L A j (basis p i) := by
  induction hn : i.1 + j.1 using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases ni : i = oneOp p
    · subst i; rw [L,L,(A.unit _).1,(A.unit _).2];simp [sign,oneOp]
    by_cases nj : j = oneOp p
    · subst j; rw [L,L,(A.unit _).2,(A.unit _).1];simp [sign,oneOp]
    have pos (k : Op p) (ne : k ≠ oneOp p) : 0 < k.1 :=
      Nat.pos_of_ne_zero fun e => ne (op_zero Fact.out k e)
    apply sub_eq_zero.mp
    apply detect A
    · simp [Selected.L_zero (pos i ni),Selected.L_zero (pos j nj)]
    intro z hz
    have aux (x y : Op p) (hx : x ∈ S) (hy : y ∈ S) (he : x.1+y.1 = n) :
        A.mul (Selected.D A z (basis p x)) (basis p y) =
        (sign x y * sign z y) • L A y (Selected.D A z (basis p x)) := by
      apply Cartan.agree (A.mul.flip (basis p y)) ((sign x y * sign z y) • L A y)
      intro b hb
      have deg := diag_degree A (show diag A (basis p x) (z,b) ≠ 0 from hb)
      have hm : b ∈ S := (D_mem hc z (basic hx)) b hb
      have eq := ih (b.1+y.1) (by have := pos z (atom_ne hz);omega) hm hy rfl
      have e : sign x y * sign z y = sign b y := by
        have sx : sign x y = sign z y * sign b y := by rw [sign,deg,mul_add,pow_add];rfl
        rw [sx,mul_right_comm,sign_sq,one_mul]
      rw [e];exact eq
    rw [map_sub,map_smul,deriv hs hc hi hj hz,deriv hs hc hj hi hz,
      aux i j hi hj hn,aux j i hj hi (by omega),sign_symm j i,smul_add,smul_smul,
      smul_smul,← mul_assoc,sign_sq,one_mul,add_comm,sub_self]

theorem gen.numbers {i : Op p} (g : gen i r) (A : Steenrod p) :
    1 < r ∧ Selected.coeff (sign i i) r = 0 := by
  have hp : p.Prime := Fact.out
  have sel : Selected A {i} i r := by
    refine ⟨by simp,?_⟩
    rcases g with ⟨a,b,h,e,hr⟩|⟨h2,⟨b,e⟩,hr⟩
    · refine .inr ⟨b,a,by omega,e,hr,?_⟩
      intro j hj
      obtain rfl := Set.mem_singleton_iff.mp hj
      simp [e,hp.ne_zero,pow_lt_pow_right₀ hp.one_lt]
    · exact .inl ⟨b,h2,e,hr,by simp [e]⟩
  exact ⟨sel.numbers.1,sel.numbers.2.1⟩

set_option maxHeartbeats 200000
theorem nil (hs : Short S t) (hc : FiniteHopf A S) (hi : i ∈ S) (g : gen i r)
    (v : Alg p) : L A i ((L A i ^ (r-1)) v) = 0 := by
  let e := basis p (oneOp p)
  let w := fun n : ℕ => (L A i ^ n) e
  have succ (n : ℕ) : w (n+1) = L A i (w n) := by
    unfold w; rw [pow_succ',Module.End.mul_apply]
  have mem (n : ℕ) : w n ∈ space S := by
    induction n with
    | zero => exact basic hc.2.1
    | succ n ih => rw [succ]; exact L_mem hc hi ih
  have mul (n : ℕ) : (L A i ^ n) v = A.mul (w n) v := by
    induction n with
    | zero => exact (A.unit v).1.symm
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,succ]
      exact (A.assoc _ _ _).symm
  obtain ⟨hr,hc0⟩ := g.numbers A
  rw [← Module.End.mul_apply,← pow_succ',show r-1+1 = r by omega,mul]
  suffices w r = 0 by rw [this,map_zero,LinearMap.zero_apply]
  apply detect A
  · rw [← show r-1+1 = r by omega,succ,Selected.L_zero g.pos]
  intro z hz
  let d := Selected.D A z
  have rule (n : ℕ) : d (w (n+1)) =
      A.mul (d (basis p i)) (w n) + sign z i • L A i (d (w n)) := by
    rw [succ]
    refine Cartan.agree (d.comp (L A i))
      (A.mul (d (basis p i)) + sign z i • ((L A i).comp d)) (w n) ?_
    intro j hj
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,d]
    exact deriv hs hc hi (mem n j hj) hz
  have comm : sign z i • L A i (d (basis p i)) =
      sign i i • A.mul (d (basis p i)) (basis p i) := by
    refine Cartan.agree (sign z i • L A i) (sign i i • A.mul.flip (basis p i)) (d (basis p i)) ?_
    intro j hj
    have deg := diag_degree A (show diag A (basis p i) (z,j) ≠ 0 from hj)
    have hj' := D_mem hc z (basic hi) j hj
    change sign z i • L A i (basis p j) = sign i i • L A j (basis p i)
    rw [commute hs hc hi hj',smul_smul,sign_symm i j]
    have eq : sign z i * sign j i = sign i i := by
      unfold sign
      rw [← pow_add,← mul_add,← deg]
    rw [eq]
  have formula (n : ℕ) : d (w (n+1)) =
      Selected.coeff (sign i i) (n+1) • A.mul (d (basis p i)) (w n) := by
    induction n with
    | zero =>
      have de : d (w 0) = 0 := Selected.D_rest (A := A) (x := z) (i := oneOp p) fun h =>
        atom_ne hz (op_zero Fact.out _ (Nat.eq_zero_of_le_zero (Profile.degree_mono h)))
      rw [rule,de,map_zero,smul_zero,add_zero]
      simp [Selected.coeff]
    | succ n ih =>
      rw [rule,ih,map_smul,smul_comm (sign z i)]
      have eq : sign z i • L A i (A.mul (d (basis p i)) (w n)) =
          sign i i • A.mul (d (basis p i)) (w (n+1)) := by
        rw [succ,L,← A.assoc,← A.assoc]
        simpa only [map_smul,LinearMap.smul_apply] using congrArg (fun a => A.mul a (w n)) comm
      rw [eq,smul_smul,mul_comm (Selected.coeff _ _),show Selected.coeff (sign i i) (n+1+1) = 1 + sign i i * Selected.coeff (sign i i) (n+1) from rfl,
        add_smul,one_smul]
  have eq := formula (r-1)
  rw [show r-1+1 = r by omega,hc0,zero_smul] at eq
  exact eq

theorem relations (hs : Short S t) (hc : FiniteHopf A S) : Relations A (gens S) := by
  refine ⟨?_,fun i hi => nil hs hc hi.1 hi.2⟩
  intro i hi j hj
  refine ⟨sign i j,by simp [sign],fun v => ?_⟩
  change A.mul (basis p i) (L A j v) = _
  have e := congrArg (fun a => A.mul a v) (commute hs hc hi.1 hj.1)
  simpa only [L,A.assoc,map_smul,LinearMap.smul_apply] using e

end Split

theorem split_line {p : ℕ} (hp : p.Prime) {A : Steenrod p} {C : Set (Op p)}
    {x : Op p} {r : ℕ} (hc : FiniteHopf A C) (hx : Selected A C x r)
    {M : Representation A} (hm : Finite M.I) {D : ℕ} (_hd : 0 < D) (ht : Tests M D)
    (hd : r*x.1 < 2*D) (R : Minimal M)
    (hcase : (∃ j, x.2.val = ([],[j])) ∨
      (∃ s t : ℕ, s < t ∧ x.2.val = (List.replicate (p^s) t,[]))) :
    ∃ L : ℤ, (r:ℤ)*x.1 < L ∧ Line (red R C) L := by
  have : Fact p.Prime := ⟨hp⟩
  exact Split.reduction hp (Split.elementary_of_relations hp Split.relations)
    hc hx hm ht hd R hcase

end IndexGeometry.TOP05.MargolisLine
