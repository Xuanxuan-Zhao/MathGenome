import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PACollect
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase

namespace PC2D1.FND04.PACollect
open Arithmetic HilbertSyntax PABase Function FirstOrder.Language
set_option maxHeartbeats 800000
variable {M : Type} [(lang []).Structure M] [Nonempty M]

theorem equivSat (ρ : Nat → M) (a d : F) :
    sat ρ (equivalent a d) ↔ (sat ρ a ↔ sat ρ d) := by
  rw [equivalent, conjn, impn, impn]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem termFresh (ρ : Nat → M) (t : T) {x : Nat} (hx : x ∉ t.varFinset) (m : M) :
    t.realize (update ρ x m) = t.realize ρ := by
  apply FOL.SubProof.termDep
  intro i hi
  exact update_of_ne (by rintro rfl; exact hx hi) _ _

theorem allSat (ρ : Nat → M) (t : T) {i : Nat} (hi : i ∉ t.varFinset)
    (a : F) (s : Bool) :
    sat ρ (boundedAll s i t a) ↔
    ∀ m, (if s then R m (t.realize ρ) else D m (t.realize ρ)) →
      sat (update ρ i m) a := by
  cases s <;> simp [boundedAll,comparison,alln,impn,len,ltn,termFresh ρ t hi]

def witnesses (u : M) (a : F) : List Nat → (Nat → M) → Prop
  | [], ρ => sat ρ a
  | x :: xs, ρ => ∃ w, D w u ∧ witnesses u a xs (update ρ x w)

theorem blockSat (a : F) (xs : List Nat) (b : Nat) (ha : b ∉ a.fv)
    (hx : b ∉ xs) (ρ : Nat → M) (u : M) :
    sat (update ρ b u) (boundedBlock b xs a) ↔ witnesses u a xs ρ := by
  induction xs generalizing ρ with
  | nil => exact ignoreFresh a ρ ha u
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hx
    change sat _ (boundedEx false x (v b) (boundedBlock b xs a)) ↔ _
    simp only [boundedEx,comparison,Bool.false_eq_true,ite_false,exn,conjn,len,ev,
      Term.realize_var,update_self,update_of_ne hx.1,witnesses]
    apply exists_congr
    intro w
    rw [update_comm hx.1, ih hx.2]

theorem forget {a : F} {xs : List Nat} {ρ : Nat → M} {u : M}
    (h : witnesses u a xs ρ) : sat ρ (exBlock xs a) := by
  induction xs generalizing ρ with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨w,_,hw⟩ := h
    exact (exn ρ (exBlock xs a) x).mpr ⟨w,ih hw⟩

theorem fresh (s : Finset Nat) : ∃ i, i ∉ s :=
  ⟨s.sup id + 1,fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩

variable [hm : Fact (Hilbert.Models PA M)]
include hm

theorem enlarge {a : F} {xs : List Nat} {ρ : Nat → M} {u z : M}
    (h : witnesses u a xs ρ) (k : D u z) : witnesses z a xs ρ := by
  induction xs generalizing ρ with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,transD hw k,ih e⟩

theorem upper (u w : M) : ∃ z, D u z ∧ D w z :=
  (totalD u w).elim (fun h => ⟨w,h,reflD _⟩) (fun h => ⟨u,reflD _,h⟩)

theorem bound {a : F} {xs : List Nat} {ρ : Nat → M}
    (h : sat ρ (exBlock xs a)) : ∃ u, witnesses u a xs ρ := by
  induction xs generalizing ρ with
  | nil => exact ⟨Z,h⟩
  | cons x xs ih =>
    obtain ⟨w,hw⟩ := (exn ρ (exBlock xs a) x).mp h
    obtain ⟨u,hu⟩ := ih hw
    obtain ⟨z,hz,k⟩ := upper u w
    exact ⟨z,w,k,enlarge hu hz⟩

theorem uniform (a : F) (xs : List Nat) (i b : Nat) (hne : b ≠ i)
    (ha : b ∉ a.fv) (hx : b ∉ xs) (ρ : Nat → M) :
    ∀ n : M, (∀ m, R m n → sat (update ρ i m) (exBlock xs a)) →
      ∃ u, ∀ m, R m n → witnesses u a xs (update ρ i m) := by
  let p := exBlock xs a
  let q := boundedBlock b xs a
  obtain ⟨j,hj⟩ := fresh (insert i (insert b (p.fv ∪ q.fv)))
  simp only [Finset.mem_insert,Finset.mem_union,not_or] at hj
  have ij := Ne.symm hj.1
  have hjv : i ∉ (v j).varFinset := by simp [v,ij]
  refine ind ((boundedAll true i (v j) p).imp (.ex b (boundedAll true i (v j) q)))
    j ρ (fun n => (∀ m, R m n → sat (update ρ i m) p) →
      ∃ u, ∀ m, R m n → witnesses u a xs (update ρ i m)) ?_ ?_ ?_
  · intro n
    have ep (m : M) : sat (update (update ρ j n) i m) p ↔ sat (update ρ i m) p := by
      rw [update_comm hj.1,ignoreFresh _ _ hj.2.2.1]
    have eq (u m : M) : sat (update (update (update ρ j n) b u) i m) q ↔
        witnesses u a xs (update ρ i m) := by
      rw [update_comm hj.2.1,update_comm hj.1,ignoreFresh _ _ hj.2.2.2,
        update_comm hne]
      exact blockSat a xs b ha hx _ _
    simp only [impn,exn,allSat _ _ hjv,ev,update_self,update_of_ne hj.2.1,
      ite_true,ep,eq]
  · exact fun _ => ⟨Z,fun m h => (excl h (botD m)).elim⟩
  · intro n ih h
    obtain ⟨u,hu⟩ := ih (fun m lt => h m (succD.mpr (weakR lt)))
    obtain ⟨w,hw⟩ := bound (h n (reflD _))
    obtain ⟨z,hz,k⟩ := upper u w
    refine ⟨z,fun m lt => ?_⟩
    rcases splitD (succD.mp lt) with l|rfl
    · exact enlarge (hu m l) hz
    · exact enlarge hw k

theorem cross (ρ : Nat → M) (i b : Nat) (n : T) (xs : List Nat) (a : F)
    (hi : i ∉ n.varFinset) (hne : b ≠ i) (hn : b ∉ n.varFinset)
    (hx : b ∉ xs) (ha : b ∉ a.fv) (s : Bool) :
    sat ρ (boundedAll s i n (exBlock xs a)) ↔
      sat ρ (.ex b (boundedAll s i n (boundedBlock b xs a))) := by
  have e (u m : M) : sat (update (update ρ b u) i m) (boundedBlock b xs a) ↔
      witnesses u a xs (update ρ i m) := by
    rw [update_comm hne,blockSat _ _ _ ha hx]
  simp only [exn,allSat _ _ hi,termFresh ρ n hn,e]
  constructor
  · cases s
    · intro h
      obtain ⟨u,k⟩ := uniform a xs i b hne ha hx ρ (S (n.realize ρ))
        (fun m l => h m (succD.mp l))
      exact ⟨u,fun m l => k m (succD.mpr l)⟩
    · exact uniform a xs i b hne ha hx ρ _
  · rintro ⟨u,h⟩ m l
    exact forget (h m l)

omit hm

theorem blockDelta {a : F} (ha : Delta0 a) (xs : List Nat) (b : Nat)
    (hx : b ∉ xs) : Delta0 (boundedBlock b xs a) := by
  induction xs with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hx
    exact .ex false x (v b) (by simp [v,Ne.symm hx.1]) (ih hx.2)

theorem collection : Expected.collection := by
  intro i b n xs a hi hne hn hx ha
  constructor
  · apply prove
    intro N _ _ h ρ
    exact (equivSat _ _ _).mpr (cross ρ i b n xs a hi hne hn hx ha true)
  · intro hd
    exact ⟨[b],_,.all true i n hi (blockDelta hd xs b hx),rfl⟩

@[local simp] theorem fvConj (k : Nat) (a d : F) :
    k ∈ (a.conj d).fv ↔ k ∈ a.fv ∨ k ∈ d.fv := by
  simp [Formula.conj,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]

@[local simp] theorem fvEx (k x : Nat) (a : F) :
    k ∈ (Formula.ex x a).fv ↔ k ≠ x ∧ k ∈ a.fv := by
  simp [Formula.ex,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]

@[local simp] theorem fvAll (k x : Nat) (s : Bool) (t : T) (a : F) :
    k ∈ (boundedAll s x t a).fv ↔ k ≠ x ∧
      (k ∈ (comparison s (v x) t).fv ∨ k ∈ a.fv) := by
  change k ∈ (((comparison s (v x) t).fv ∪ a.fv).erase x) ↔ _
  simp

theorem fvLe (k x b : Nat) (h : k ∈ (Arithmetic.le (v x) (v b)).fv) :
    k = x ∨ k = b := by
  unfold Arithmetic.le at h
  rw [fvEx] at h
  simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,add,v,Finset.mem_biUnion] at h
  grind

theorem fvBlock (a : F) (xs : List Nat) (b k : Nat) (hk : k ≠ b)
    (h : k ∈ (boundedBlock b xs a).fv) : k ∈ (exBlock xs a).fv := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    change k ∈ (Formula.ex x ((Arithmetic.le (v x) (v b)).conj (boundedBlock b xs a))).fv at h
    rw [fvEx,fvConj] at h
    apply (fvEx k x (exBlock xs a)).mpr
    exact ⟨h.1,ih (h.2.resolve_left fun l => hk ((fvLe k x b l).resolve_left h.1))⟩

theorem combine (ρ : Nat → M) [Fact (Hilbert.Models PA M)]
    (a d : F) (xs ys : List Nat) (b : Nat) (ha : b ∉ a.fv) (hd : b ∉ d.fv)
    (hx : b ∉ xs) (hy : b ∉ ys) :
    (sat ρ (exBlock xs a) ∧ sat ρ (exBlock ys d)) ↔
      sat ρ (.ex b ((boundedBlock b xs a).conj (boundedBlock b ys d))) := by
  simp only [exn,conjn,blockSat a xs b ha hx,blockSat d ys b hd hy]
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨u,h⟩ := bound p
    obtain ⟨w,k⟩ := bound q
    obtain ⟨z,l,r⟩ := upper u w
    exact ⟨z,enlarge h l,enlarge k r⟩
  · rintro ⟨_,h,k⟩
    exact ⟨forget h,forget k⟩

def presentation (p : F) : Prop :=
  ∃ xs a, Delta0 a ∧ (exBlock xs a).fv ⊆ p.fv ∧
    ∀ (N : Type) [(lang []).Structure N] [Nonempty N] [Fact (Hilbert.Models PA N)]
      (ρ : Nat → N), sat ρ p ↔ sat ρ (exBlock xs a)

theorem both {a d : F} (ha : Delta0 a) (hd : Delta0 d) : Delta0 (a.conj d) :=
  .neg (.imp ha (.neg hd))

theorem present {p : F} (hp : Positive p) : presentation p := by
  induction hp with
  | bounded h => exact ⟨[],_,h,fun _ h => h,fun _ _ _ _ _ => Iff.rfl⟩
  | @ex x p _ ih =>
    obtain ⟨xs,a,ha,hs,e⟩ := ih
    refine ⟨x :: xs,a,ha,?_,?_⟩
    · intro k hk
      have h := (fvEx k x (exBlock xs a)).mp hk
      exact (fvEx _ _ _).mpr ⟨h.1,hs h.2⟩
    · intro N _ _ h ρ
      change sat ρ (.ex x p) ↔ sat ρ (.ex x (exBlock xs a))
      simp only [exn,e N]
  | @conj p q _ _ ih jh =>
    obtain ⟨xs,a,ha,hs,e⟩ := ih
    obtain ⟨ys,d,hd,ht,f⟩ := jh
    obtain ⟨b,hb⟩ := fresh (a.fv ∪ d.fv ∪ xs.toFinset ∪ ys.toFinset)
    simp only [Finset.mem_union,List.mem_toFinset,not_or] at hb
    obtain ⟨⟨⟨ba,bd⟩,bx⟩,by'⟩ := hb
    let r := (boundedBlock b xs a).conj (boundedBlock b ys d)
    refine ⟨[b],r,both (blockDelta ha xs b bx) (blockDelta hd ys b by'),?_,?_⟩
    · intro k hk
      obtain ⟨ne,l⟩ := (fvEx k b r).mp hk
      exact (fvConj _ _ _).mpr (((fvConj _ _ _).mp l).imp
        (fun h => hs (fvBlock a xs b k ne h)) (fun h => ht (fvBlock d ys b k ne h)))
    · intro N _ _ h ρ
      rw [conjn,e N,f N]
      exact combine ρ a d xs ys b ba bd bx by'
  | @all s i t p hi _ ih =>
    obtain ⟨xs,a,ha,hs,e⟩ := ih
    obtain ⟨b,hb⟩ := fresh (insert i (t.varFinset ∪ xs.toFinset ∪ a.fv))
    simp only [Finset.mem_insert,Finset.mem_union,List.mem_toFinset,not_or] at hb
    obtain ⟨bi,⟨bt,bx⟩,ba⟩ := hb
    let r := boundedAll s i t (boundedBlock b xs a)
    refine ⟨[b],r,.all s i t hi (blockDelta ha xs b bx),?_,?_⟩
    · intro k hk
      obtain ⟨ne,l⟩ := (fvEx k b r).mp hk
      obtain ⟨ki,m⟩ := (fvAll k i s t _).mp l
      exact (fvAll _ _ _ _ _).mpr ⟨ki,m.imp_right fun h => hs (fvBlock a xs b k ne h)⟩
    · intro N _ _ h ρ
      refine Iff.trans ?_ (cross ρ i b t xs a hi bi bt bx ba s)
      simp only [allSat _ _ hi,e N]

theorem normalize : Expected.normalize := by
  intro p hp
  obtain ⟨xs,a,ha,hs,e⟩ := present hp
  refine ⟨_,⟨xs,a,ha,rfl⟩,hs,?_⟩
  apply prove
  intro N _ _ h ρ
  exact (equivSat _ _ _).mpr (e N ρ)

theorem ofSigma {a : F} (h : Sigma1 a) : Positive a := by
  obtain ⟨xs,d,hd,rfl⟩ := h
  induction xs with
  | nil => exact .bounded hd
  | cons x xs ih => exact .ex x ih

theorem finite : Expected.finite := by
  intro as h
  apply normalize
  induction as with
  | nil => exact .bounded (.equal _ _)
  | cons a as ih =>
    exact .conj (ofSigma (h a List.mem_cons_self))
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem graph : Expected.graph := by
  intro x y t g a hx hy hg dg sa
  refine ⟨normalize _ (.ex x (.conj (.bounded (.cmp false (v x) t))
    (.conj (.bounded dg) (ofSigma sa)))),fun da => .ex false x t hx (both dg da),?_⟩
  apply prove
  intro N _ _ h ρ
  simp only [impn,conjn,len,ev,alln,instn,eqn,update_self,update_of_ne (Ne.symm hy),
    equivSat,readGraph,boundedEx,exn,comparison,Bool.false_eq_true,ite_false,
    Term.realize_var,termFresh ρ t hx]
  rintro ⟨l,p,k⟩
  constructor
  · rintro ⟨w,_,q,r⟩
    have e : w = ρ x := k w (by
      rw [update_comm hy,ignoreFresh _ _ hg]
      exact q)
    simpa [e] using r
  · intro r
    exact ⟨ρ x,l,by simpa using p,by simpa using r⟩

end PC2D1.FND04.PACollect
