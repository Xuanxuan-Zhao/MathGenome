import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoundedCertificates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.AtomicCertificates

namespace PC2D1.FND04.BoundedCertificates
open Arithmetic HilbertSyntax ProofCheck PABase PACollect Graph PARecCodes
  PAInst C03_03 PARecordExist Function CertificateRules AtomicCertificates
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {P : List Nat} {s : Presentation} {d : Code} {N : Model} {o : Ops N}
variable (h : Verified P s d) (hs : containsPA s) (c : Constructors P d o)
local infixr:30 " ⟹ " => Formula.imp
local infix:50 " ≐ " => Formula.equal

def Both (d : Code) (o : Ops N) (ρ : Nat → N) (a : F) :=
  (sat ρ a → Cert d o ρ a) ∧ (¬ sat ρ a → Cert d o ρ a.neg)

theorem forget (ρ : Nat → N) (a : F) {i} (hi : i ∉ a.fv) (m : N) :
    Cert d o (update ρ i m) a ↔ Cert d o ρ a := by
  unfold Cert
  rw [fcDep _ (o.num ∘ ρ) a ?_]
  intro j hj
  simp [show j ≠ i by rintro rfl; exact hi hj]

include h hs c
theorem mp1 (ρ : Nat → N) (a b : F)
    (f : ∀ (M : Model) (r : Nat → M), sat r a → sat r b)
    (p : Cert d o ρ a) : Cert d o ρ b :=
  hasMP c (template h hs c (a ⟹ b) f ρ) p

theorem mp2 (ρ : Nat → N) (a b e : F)
    (f : ∀ (M : Model) (r : Nat → M), sat r a → sat r b → sat r e)
    (p : Cert d o ρ a) (q : Cert d o ρ b) : Cert d o ρ e :=
  hasMP c (mp1 h hs c ρ a (b ⟹ e) f p) q

theorem transport (ρ : Nat → N) (a b : F)
    (f : ∀ (M : Model) (r : Nat → M), sat r a ↔ sat r b)
    (p : Both d o ρ a) : Both d o ρ b := by
  constructor
  · exact fun u => mp1 h hs c ρ a b (fun M r => (f M r).mp) (p.1 ((f N ρ).mpr u))
  exact fun u => mp1 h hs c ρ a.neg b.neg (fun M r => mt (f M r).mpr) (p.2 (mt (f N ρ).mp u))

theorem negative (ρ : Nat → N) (a : F) (p : Both d o ρ a) : Both d o ρ a.neg :=
  ⟨p.2,fun u => mp1 h hs c ρ a a.neg.neg (fun _ _ => not_not_intro) (p.1 (not_not.mp u))⟩

theorem implies (ρ : Nat → N) (a b : F) (p : Both d o ρ a) (q : Both d o ρ b) :
    Both d o ρ (a ⟹ b) := by
  constructor
  · intro u
    by_cases k : sat ρ a
    · exact mp1 h hs c ρ b _ (fun _ _ y _ => y) (q.1 (u k))
    exact mp1 h hs c ρ a.neg _ (fun _ _ y z => (y z).elim) (p.2 k)
  intro u
  rw [impn,not_imp] at u
  exact mp2 h hs c ρ a b.neg _ (fun _ _ y z w => z (w y)) (p.1 u.1) (q.2 u.2)
omit h hs c

abbrev U (x : Nat) (t : T) (a : F) := boundedAll true x t a

theorem satU (ρ : Nat → N) (x : Nat) (t : T) (hx : x ∉ t.varFinset) (a : F) :
    sat ρ (U x t a) ↔ ∀ m, R m (t.realize ρ) → sat (update ρ x m) a :=
  allSat ρ t hx a true

theorem boundCode (ρ : Nat → N) (x y : Nat) (a : F) (xy : x ≠ y) (hy : y ∉ a.fv)
    (k : N) (step : o.num (S k) = PAInst.node 2 [o.num k]) :
    fc (o.num ∘ update ρ y k) (U x (succ (v y)) a) =
    fc (o.num ∘ update ρ y (S k)) (U x (v y) a) := by
  let z := ((succ (v x)).varFinset ∪ (v y).varFinset).sup id + 1
  have yz : y ≠ z := Nat.ne_of_lt (Nat.lt_succ_of_le
    (Finset.le_sup (f := id) (show y ∈ (succ (v x)).varFinset ∪ (v y).varFinset by simp [v])))
  have e : (succ (v y)).varFinset = (v y).varFinset := by simp [succ]
  have g : fc (update (o.num ∘ update ρ y k) x (varCode (lit x))) a =
      fc (update (o.num ∘ update ρ y (S k)) x (varCode (lit x))) a := by
    apply fcDep
    intro j hj
    simp [update_apply,show j ≠ y by rintro rfl; exact hy hj]
  simp only [U,boundedAll,comparison,ite_true,Arithmetic.lt,Arithmetic.le,e,Formula.ex,fc,g]
  have xz : x ≠ z := Nat.ne_of_lt (Nat.lt_succ_of_le
    (Finset.le_sup (f := id) (show x ∈ (succ (v x)).varFinset ∪ (v y).varFinset by simp [v,succ])))
  have tv' (u : Nat → N) (i) : tc u (.var i) = u i := rfl
  unfold z v at yz xz
  simp only [ta,tcSucc,v,tv',update_self,update_of_ne yz,update_of_ne xz,
    update_of_ne xy.symm,comp_apply,step]

theorem xFree (x : Nat) (t : T) (a : F) : x ∉ (U x t a).fv := by
  simp [U,boundedAll,Formula.fv,Formula.toFOL,FOL.Formula.fv]

include h hs c
theorem varYes (ρ : Nat → N) (x y : Nat) (a : F) (xy : x ≠ y) (hy : y ∉ a.fv)
    (ih : ∀ r : Nat → N, Both d o r a) :
    ∀ k : N, sat (update ρ y k) (U x (v y) a) → Cert d o (update ρ y k) (U x (v y) a) := by
  let b := U x (v y) a
  have hv : x ∉ (v y).varFinset := by simp [v,xy]
  have hw : x ∉ (succ (v y)).varFinset := by simp [succ,v,xy]
  refine ind (b ⟹ instanceAt d b.fv.toList v b) y ρ
    (fun k => sat (update ρ y k) b → Cert d o (update ρ y k) b) ?_ ?_ ?_
  · intro k
    rw [impn,atSat h c _ (Finset.nodup_toList _) _ _ _ (by simp)]
    rfl
  · intro _
    apply mp1 h hs c _ (v y ≐ zero)
    · intro M r e
      rw [eqn,ez] at e
      apply (satU r x _ hv a).mpr
      intro m hm
      rw [e] at hm
      exact (excl hm (botD m)).elim
    exact eqYes h hs c _ _ _ (by simp [ev,ez])
  intro k prev pos
  let r := update ρ y k
  have pos' : ∀ m, R m (S k) → sat (update r x m) a := by
    intro m hm
    have g := (satU _ x _ hv a).mp pos m (by simpa [ev] using hm)
    rw [update_comm xy.symm,ignoreFresh a _ hy] at g
    unfold r
    rw [update_comm xy.symm,ignoreFresh a _ hy]
    exact g
  have old : Cert d o r b := prev ((satU r x _ hv a).mpr (by
    intro m hm
    simp [ev,r] at hm
    exact pos' m (succD.mpr (weakR hm))))
  have last := (ih (update r x k)).1 (pos' k (reflD _))
  have same := eqYes h hs c (update r x k) (v x) (v y) (by simp [r,ev,xy.symm])
  unfold Cert
  rw [← boundCode ρ x y a xy hy k (numS c k)]
  apply (forget r _ (xFree x (succ (v y)) a) k).mp
  have rule := template h hs c (v x ≐ v y ⟹ b ⟹ a ⟹ U x (succ (v y)) a)
    (by
      intro M η
      simp only [impn,eqn,ev,b,satU η x _ hv,satU η x _ hw,es]
      intro e prev' last' m hm
      rcases splitD (succD.mp hm) with l|l
      · exact prev' m l
      rwa [l,← e,update_eq_self]) (update r x k)
  exact hasMP c (hasMP c (hasMP c rule same) ((forget r _ (xFree x (v y) a) k).mpr old)) last

theorem strictAll (ρ : Nat → N) (x : Nat) (t : T) (a : F) (hx : x ∉ t.varFinset)
    (ih : ∀ r : Nat → N, Both d o r a) : Both d o ρ (U x t a) := by
  constructor
  · intro pos
    obtain ⟨y,hy⟩ := PACollect.fresh (insert x (a.fv ∪ t.varFinset ∪ (U x t a).fv))
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at hy
    have xy : x ≠ y := Ne.symm hy.1
    have hv : x ∉ (v y).varFinset := by simp [v,xy]
    let k := t.realize ρ
    let r := update ρ y k
    have e : t.realize r = (v y).realize r := by
      simp [r,termFresh ρ t hy.2.1.2,ev,k]
    have u : sat r (U x (v y) a) := by
      rw [satU r x _ hv,← e,← satU r x _ hx]
      exact (ignoreFresh _ ρ hy.2.2 k).mpr pos
    apply (forget ρ _ hy.2.2 k).mp
    refine mp2 h hs c r (t ≐ v y) (U x (v y) a) _ ?_ (eqYes h hs c r _ _ e)
      (varYes h hs c ρ x y a xy hy.2.1.1 ih k u)
    intro M η
    rw [eqn,satU η x _ hv,satU η x _ hx]
    intro l
    rw [l]
    exact id
  intro neg
  rw [satU ρ x _ hx] at neg
  obtain ⟨m,hm⟩ := not_forall.mp neg
  obtain ⟨ltm,bad⟩ := not_imp.mp hm
  have cmp := leYes h hs c (update ρ x m) (succ (v x)) t (by
    rw [es,ev,update_self,termFresh ρ t hx]; exact ltm)
  have free : x ∉ (U x t a).neg.fv := by
    simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] using xFree x t a
  apply (forget ρ _ free m).mp
  refine mp2 h hs c _ (Arithmetic.lt (v x) t) a.neg _ ?_ cmp ((ih _).2 bad)
  intro M η
  rw [ltn,ev,negn,negn,satU η x _ hx]
  intro l n u
  apply n
  simpa using u (η x) l

theorem universal (ρ : Nat → N) (x : Nat) (t : T) (a : F) (hx : x ∉ t.varFinset)
    (ih : ∀ r : Nat → N, Both d o r a) (b : Bool) :
    Both d o ρ (boundedAll b x t a) := by
  cases b
  · have g : x ∉ (succ t).varFinset := by simp [succ,hx]
    refine transport h hs c ρ (U x (succ t) a) _ ?_ (strictAll h hs c ρ x _ a g ih)
    intro M η
    simp only [satU η x _ g,allSat η t hx,es,R,succD,Bool.false_eq_true,ite_false]
  exact strictAll h hs c ρ x t a hx ih

theorem build (a : F) (ha : Delta0 a) (ρ : Nat → N) : Both d o ρ a := by
  induction ha generalizing ρ with
  | equal t u => exact ⟨eqYes h hs c ρ t u,eqNo h hs c ρ t u⟩
  | cmp b t u =>
    have l (w : T) : Both d o ρ (Arithmetic.le w u) := by
      unfold Both
      rw [len]
      exact ⟨leYes h hs c ρ w u,leNo h hs c ρ w u⟩
    cases b
    · exact l t
    exact l (succ t)
  | neg _ ih => exact negative h hs c ρ _ (ih ρ)
  | imp _ _ ih jh => exact implies h hs c ρ _ _ (ih ρ) (jh ρ)
  | all b x t hx _ ih => exact universal h hs c ρ x t _ hx ih b
  | @ex b x t a hx _ ih =>
    have q := universal h hs c ρ x t a.neg hx (fun r => negative h hs c r a (ih r)) b
    refine transport h hs c ρ _ _ ?_ (negative h hs c ρ _ q)
    intro M η
    simp [boundedEx,boundedAll,negn,alln,impn,exn,conjn]
  | @alpha a b _ e ih =>
    refine transport h hs c ρ a b ?_ (ih ρ)
    intro M η
    unfold sat
    rw [← (Hilbert.truth a.toFOL η).1,← (Hilbert.truth b.toFOL η).1,Hilbert.alpha a b e]
omit h hs c

theorem certificates : expected := by
  intro P s d h hs a ha
  exact signedOf h a (fun _ _ k ρ => (build h hs k a ha ρ).1)
    (fun _ _ k ρ => (build h hs k a ha ρ).2)

end PC2D1.FND04.BoundedCertificates
