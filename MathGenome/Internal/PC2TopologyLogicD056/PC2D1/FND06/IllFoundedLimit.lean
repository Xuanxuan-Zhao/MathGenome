import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.IllFoundedLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.IllFoundedLimit
open BranchLimit
noncomputable section
/- Use the order of small ordinals as a set in the next universe. The only
bounding principle used below is that small families of small ordinals
have a small supremum. The codes are built from finite sets by products
and powersets at finite depth. In ordinary set theory the same argument
works on ω₁ with countable bounds. -/
abbrev O := Ordinal.{0}

def Code (m : ℕ) : ℕ → ℕ → Type
  | 0, n => (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop
  | d+1, n => Code m d n × Code m d (n+1) × Set (Code m d (n+1))

variable {m n : ℕ}

/-- Record comparisons at depth zero. A successor records the previous
profile, the extension by a dummy zero and all possible one-point extensions. -/
def profile (s : Fin m → O) : (d n : ℕ) → (Fin n → O) → Code m d n
  | 0, _, v => fun i j => Sum.elim s v i < Sum.elim s v j
  | d+1, n, v => (profile s d n v, profile s d _ (Fin.snoc v 0),
      Set.range fun x : O => profile s d _ (Fin.snoc v x))

def pick (s : Fin m → O) (v : Fin n → O) (d : ℕ) (c : Code m d (n+1)) : O :=
  Classical.epsilon fun x => profile s d _ (Fin.snoc v x) = c

def Closed (a : O) := ∀ {m n} (s : Fin m → O) (v : Fin n → O),
  (∀ i, s i < a) → (∀ i, v i < a) → ∀ d c, pick s v d c < a

def step (a : O) : O :=
  max (a+1) (⨆ (m : ℕ) (n : ℕ) (d : ℕ) (s : Fin m → Set.Iio a) (v : Fin n → Set.Iio a)
    (c : Code m d (n+1)), pick (fun i => (s i).val) (fun i => (v i).val) d c + 1)

theorem above (a : O) : a < step a :=
  lt_of_lt_of_le (lt_add_one a) (le_max_left _ _)

/-- Close under a representative of every realizable extension profile.
Every finite tuple below the supremum occurs by some common round. -/
theorem closedAbove (b : O) : ∃ a : O, b < a ∧ Closed a := by
  let f := fun n : ℕ => step^[n] b
  have eq (n) : f (n+1) = step (f n) := Function.iterate_succ_apply' step n b
  have mono : Monotone f := monotone_nat_of_le_succ fun n => by rw [eq]; exact (above _).le
  refine ⟨⨆ n, f n, (above b).trans_le (Ordinal.le_iSup f 1), ?_⟩
  intro m n s v hs hv d c
  choose i hi using fun j => Ordinal.lt_iSup_iff.mp (hs j)
  choose k hk using fun j => Ordinal.lt_iSup_iff.mp (hv j)
  obtain ⟨l,hl⟩ := Finite.bddAbove_range (Sum.elim i k)
  have s' : ∀ j, s j < f l := fun j =>
    (hi j).trans_le (mono (hl ⟨.inl j,rfl⟩))
  have v' : ∀ j, v j < f l := fun j =>
    (hk j).trans_le (mono (hl ⟨.inr j,rfl⟩))
  apply lt_of_lt_of_le _ (Ordinal.le_iSup f (l+1))
  rw [eq]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ m)
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ n)
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ d)
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ (fun j => (⟨s j,s' j⟩ : Set.Iio (f l))))
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ (fun j => (⟨v j,v' j⟩ : Set.Iio (f l))))
  exact (lt_add_one _).trans_le (Ordinal.le_iSup _ c)

def low (a x : O) := if x < a then x else 0
def high (a x : O) := if x < a then none else some (x - a)
def shift (a b x : O) := if x < a then x else b + (x - a)

/-- Tail entries agree in their offsets from the two cuts. Below the cuts
we compare profiles after padding tail positions with zero. -/
structure MatchAt (a b : O) (d : ℕ) (s t : Fin m → O) (v w : Fin n → O) : Prop where
  left : high a ∘ s = high b ∘ t
  right : high a ∘ v = high b ∘ w
  same : profile (low a ∘ s) d n (low a ∘ v) = profile (low b ∘ t) d n (low b ∘ w)

variable {a b : O} {d : ℕ} {s t : Fin m → O} {v w : Fin n → O}

theorem MatchAt.rev (h : MatchAt a b d s t v w) : MatchAt b a d t s w v :=
  ⟨h.left.symm,h.right.symm,h.same.symm⟩

theorem MatchAt.down (h : MatchAt a b d s t v w) {k} (e : k ≤ d) :
    MatchAt a b k s t v w := by
  induction e with
  | refl => exact h
  | step _ ih =>
    apply ih
    have eq := h.same
    rw [profile,profile] at eq
    exact ⟨h.left,h.right,(Prod.mk.inj eq).1⟩


/-- A low witness is matched by closure on the target side. A high
witness is copied at the same offset and pads both profiles with zero. -/
theorem MatchAt.extend (h : MatchAt a b (d+1) s t v w) (pos : 0 < b) (cl : Closed b)
    (x : O) : ∃ y : O, MatchAt a b d s t (Fin.snoc v x) (Fin.snoc w y) := by
  have eq := h.same
  rw [profile,profile] at eq
  by_cases hx : x < a
  · let c := profile (low a ∘ s) d _ (Fin.snoc (low a ∘ v) x)
    have ex : ∃ y : O, profile (low b ∘ t) d _ (Fin.snoc (low b ∘ w) y) = c := by
      change c ∈ Set.range _
      rw [← (Prod.mk.inj (Prod.mk.inj eq).2).2]
      exact ⟨x,rfl⟩
    let y := pick (low b ∘ t) (low b ∘ w) d c
    have ey : profile (low b ∘ t) d _ (Fin.snoc (low b ∘ w) y) = c :=
      Classical.epsilon_spec ex
    have l (z : O) : low b z < b := by unfold low; split <;> assumption
    have hy : y < b := cl _ _ (fun i => l (t i)) (fun i => l (w i)) d c
    refine ⟨y,h.left,?_,?_⟩
    · rw [Fin.comp_snoc,Fin.comp_snoc,h.right]
      simp only [high,ite_eq_left hx,ite_eq_left hy]
    · rw [Fin.comp_snoc,Fin.comp_snoc,show low a x = x from ite_eq_left hx,
        show low b y = y from ite_eq_left hy]
      exact ey.symm
  · let y := b + (x - a)
    have hy : ¬ y < b := not_lt.mpr le_self_add
    refine ⟨y,h.left,?_,?_⟩
    · rw [Fin.comp_snoc,Fin.comp_snoc,h.right]
      simp only [high,ite_eq_right hx,ite_eq_right hy,show y - b = x - a from Ordinal.add_sub_cancel _ _]
    · rw [Fin.comp_snoc,Fin.comp_snoc,show low a x = 0 from ite_eq_right hx,
        show low b y = 0 from ite_eq_right hy]
      exact (Prod.mk.inj (Prod.mk.inj eq).2).1

theorem cmp {x y z u : O} (e : high a x = high b y) (f : high a z = high b u)
    (l : low a x < low a z ↔ low b y < low b u) : x < z ↔ y < u := by
  unfold high at e f
  unfold low at l
  split at e <;> split at e <;> try contradiction
  all_goals split at f <;> split at f <;> try contradiction
  · rename_i hx hy hz hu
    simpa only [ite_eq_left hx,ite_eq_left hy,ite_eq_left hz,ite_eq_left hu] using l
  · rename_i hx hy hz hu
    exact iff_of_true (hx.trans_le (le_of_not_gt hz)) (hy.trans_le (le_of_not_gt hu))
  · rename_i hx hy hz hu
    exact iff_of_false (not_lt.mpr (hz.le.trans (le_of_not_gt hx)))
      (not_lt.mpr (hu.le.trans (le_of_not_gt hy)))
  · rename_i hx hy hz hu
    rw [← Ordinal.add_sub_cancel_of_le (le_of_not_gt hx),
        ← Ordinal.add_sub_cancel_of_le (le_of_not_gt hy),
        ← Ordinal.add_sub_cancel_of_le (le_of_not_gt hz),
        ← Ordinal.add_sub_cancel_of_le (le_of_not_gt hu),
        add_lt_add_iff_left,add_lt_add_iff_left,Option.some.inj e,Option.some.inj f]


section
variable {M : Type 2} (E : M → M → Prop) (e : M ≃ O)
  (r : ∀ x y, E x y ↔ e x < e y)
  (pa : 0 < a) (pb : 0 < b) (ca : Closed a) (cb : Closed b)


theorem terms [L.Structure M] {s t : Fin m → M} {v w : Fin n → M}
    (h : MatchAt a b 0 (e ∘ s) (e ∘ t) (e ∘ v) (e ∘ w))
    (x y : L.Term (Fin m ⊕ Fin n)) :
    e (x.realize (Sum.elim s v)) < e (y.realize (Sum.elim s v)) ↔
    e (x.realize (Sum.elim t w)) < e (y.realize (Sum.elim t w)) := by
  cases x with
  | func f => exact nomatch f
  | var i =>
    cases y with
    | func f => exact nomatch f
    | var j =>
      have H (k) : high a (e (Sum.elim s v k)) = high b (e (Sum.elim t w k)) := by
        cases k with
        | inl z => exact congrFun h.left z
        | inr z => exact congrFun h.right z
      apply cmp (H i) (H j)
      have l := h.same
      rw [profile,profile] at l
      have g := iff_of_eq (congrFun (congrFun l i) j)
      cases i <;> cases j <;> exact g

include r pa pb ca cb in
theorem transfer (p : L.BoundedFormula (Fin m) n) :
    letI := Core.interpret E
    ∃ d, ∀ (s t : Fin m → M) (v w : Fin n → M),
      MatchAt a b d (e ∘ s) (e ∘ t) (e ∘ v) (e ∘ w) →
      (p.Realize s v ↔ p.Realize t w) := by
  let := Core.interpret E
  induction p with
  | falsum => exact ⟨0,fun _ _ _ _ _ => Iff.rfl⟩
  | equal x y =>
    refine ⟨0,fun s t v w h => ?_⟩
    rw [BoundedFormula.Realize, BoundedFormula.Realize, ← e.injective.eq_iff, ← e.injective.eq_iff (a := x.realize (Sum.elim t w))]
    simp only [le_antisymm_iff,
      ← not_lt,terms e h]
  | rel g ts =>
    refine ⟨0,fun s t v w h => ?_⟩
    obtain ⟨rfl⟩ := g
    exact (r _ _).trans ((terms e h (ts 0) (ts 1)).trans (r _ _).symm)
  | imp _ _ ih ik =>
    obtain ⟨d,f⟩ := ih
    obtain ⟨k,g⟩ := ik
    refine ⟨max d k,fun s t v w h => ?_⟩
    exact imp_congr (f s t v w (h.down (le_max_left _ _))) (g s t v w (h.down (le_max_right _ _)))
  | all p ih =>
    obtain ⟨d,f⟩ := ih
    refine ⟨d+1,fun s t v w h => ?_⟩
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    constructor
    · intro g y
      obtain ⟨x,hx⟩ := h.rev.extend pa ca (e y)
      apply (f s t (Fin.snoc v (e.symm x)) (Fin.snoc w y) ?_).mp (g _)
      rw [Fin.comp_snoc,Fin.comp_snoc,e.apply_symm_apply]
      exact hx.rev
    · intro g x
      obtain ⟨y,hy⟩ := h.extend pb cb (e x)
      apply (f s t (Fin.snoc v x) (Fin.snoc w (e.symm y)) ?_).mpr (g _)
      rw [Fin.comp_snoc,Fin.comp_snoc,e.apply_symm_apply]
      exact hy
end


def enc (x : O) : Z := (Ordinal.lift.{1} x).toZFSet
theorem inj : Function.Injective enc :=
  fun _ _ h => Ordinal.lift_inj.mp (Ordinal.toZFSet_injective h)

theorem two (x y z : Z) : twoSet R x y z ↔ z = {x,y} := by
  simp only [twoSet,R,ZFSet.ext_iff,ZFSet.mem_insert_iff,ZFSet.mem_singleton]

theorem kur (x y z : Z) : kuratowski R x y z ↔ z = ZFSet.pair x y := by
  simp [kuratowski,two,ZFSet.pair]

def pairs (p : {p : O × O // p.1 < p.2}) := ZFSet.pair (enc p.val.1) (enc p.val.2)

def stage : SetTheory.SetStructure R where
  domain := ZFSet.range enc
  edges := ZFSet.range pairs
  valid := by
    refine ⟨fun h => h (enc 0) (ZFSet.mem_range_self (f := enc) 0),?_,by simp⟩
    intro p hp
    obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨_,ZFSet.mem_range_self (f := enc) q.val.1,_,ZFSet.mem_range_self (f := enc) q.val.2,(kur _ _ _).mpr rfl⟩

def iso : O ≃ Dom stage := Equiv.ofBijective (fun x => ⟨enc x,ZFSet.mem_range_self (f := enc) x⟩)
  ⟨fun _ _ h => inj (congrArg Subtype.val h),fun x => by
    obtain ⟨i,hi⟩ := (ZFSet.mem_range (f := enc)).mp x.property
    exact ⟨i,Subtype.ext hi⟩⟩

theorem rel (x y : Dom stage) : Rel stage x y ↔ iso.symm x < iso.symm y := by
  obtain ⟨x,rfl⟩ := iso.surjective x
  obtain ⟨y,rfl⟩ := iso.surjective y
  rw [iso.symm_apply_apply,iso.symm_apply_apply]
  change graphValue R (ZFSet.range pairs) (enc x) (enc y) ↔ _
  constructor
  · rintro ⟨z,h,g⟩
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp h
    obtain ⟨e,f⟩ := ZFSet.pair_inj.mp ((kur _ _ _).mp g)
    rw [← inj e,← inj f]
    exact p.property
  · intro h
    exact ⟨_,ZFSet.mem_range_self (f := pairs) ⟨(x,y),h⟩,(kur _ _ _).mpr rfl⟩


instance : Nonempty (Dom stage) := ⟨iso 0⟩

def jump (a b : O) (x : Dom stage) := iso (shift a b (iso.symm x))

theorem elementarity (pa : 0 < a) (ab : a < b) (ca : Closed a) (cb : Closed b) :
    SetTheory.elementary (Rel stage) (Rel stage) (jump a b) := by
  intro m p s
  obtain ⟨d,h⟩ := transfer (Rel stage) iso.symm rel pa (pa.trans ab) ca cb p
  apply h s (jump a b ∘ s) default default
  have same (x : Dom stage) :
      high a (iso.symm x) = high b (iso.symm (jump a b x)) ∧
      low a (iso.symm x) = low b (iso.symm (jump a b x)) := by
    rw [jump,iso.symm_apply_apply]
    unfold shift
    split
    · rename_i hx
      simp only [high,low,ite_eq_left hx,ite_eq_left (hx.trans ab),and_self]
    · rename_i hx
      have g : ¬ b + (iso.symm x - a) < b := not_lt.mpr le_self_add
      simp only [high,low,ite_eq_right hx,ite_eq_right g,Ordinal.add_sub_cancel,and_self]
  refine ⟨funext fun i => (same (s i)).1,Subsingleton.elim _ _,?_⟩
  congr 1
  · exact funext fun i => (same (s i)).2
  · exact Subsingleton.elim _ _


def system (a b : O) (el : SetTheory.elementary (Rel stage) (Rel stage) (jump a b)) :
    Chain.{2} where
  M _ := Dom stage
  inhabitedStage _ := inferInstance
  E _ := Rel stage
  j {i k} _ := (jump a b)^[k-i]
  refl i x := by simp
  comp {i k l} h g x := by
    rw [← Function.iterate_add_apply,show l-k+(k-i) = l-i by omega]
  elem {i k} _ := by
    generalize k-i = n
    induction n with
    | zero => exact fun _ _ => Iff.rfl
    | succ n ih =>
      intro m p s
      rw [Function.iterate_succ']
      exact (ih p s).trans (el p _)

/-- In the tagged limit the copy of a at the next stage lies below
the present copy, since the transition moves a to b. -/
theorem exampleLimit : Expected.exampleLimit := by
  obtain ⟨a,pa,ca⟩ := closedAbove 0
  obtain ⟨b,ab,cb⟩ := closedAbove a
  let C := system a b (elementarity pa ab ca cb)
  refine ⟨stage,C,fun _ => rfl,fun i => ?_,⟨fun _ => Equiv.refl _,fun _ _ _ => Iff.rfl,
    fun {_ _} h {_} p s => C.elem h p s⟩,?_⟩
  · change WellFounded (Rel stage) ∧ IsStrictTotalOrder _ (Rel stage)
    have eq : Rel stage = InvImage (· < ·) iso.symm :=
      funext fun x => funext fun y => propext (rel x y)
    rw [eq]
    exact ⟨InvImage.wf _ wellFounded_lt,
      { trichotomous := fun x y h g => iso.symm.injective (le_antisymm (le_of_not_gt g) (le_of_not_gt h))
        irrefl := fun x => lt_irrefl (iso.symm x)
        trans := fun _ _ _ h g => lt_trans h g }⟩
  · intro wf
    apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    refine ⟨fun i => C.ι i (iso a),fun i => ?_⟩
    have h : C.E (i+1) (iso a) (C.j (Nat.le_succ i) (iso a)) := by
      change Rel stage (iso a) ((jump a b)^[(i+1)-i] (iso a))
      rw [rel,Nat.add_sub_cancel_left,Function.iterate_one,jump,iso.symm_apply_apply,
        iso.symm_apply_apply,shift,ite_eq_right (lt_irrefl _),Ordinal.sub_self,add_zero]
      exact ab
    have g := (C.edge_ι _ _ _).mpr h
    rw [C.move (Nat.le_succ i) (iso a)] at g
    exact g
end
end PC2D1.FND06.IllFoundedLimit

