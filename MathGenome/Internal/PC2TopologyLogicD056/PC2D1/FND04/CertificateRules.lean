import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CertificateRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.CertificateRules
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph PARecCodes
  PAInst C03_03 PARecordExist Function Graphs
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {P : List Nat} {s : Presentation} {d : Code} {N : Model} {o : Ops N} {n : Nat}

def HasProof (d : Code) (a : N) := ∃ p : N, checks d p a

theorem thmSat (h : Verified P s d) (ρ : Nat → N) :
    sat ρ d.thm ↔ HasProof d (ρ 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,dec,_⟩ := h.1
  rw [Code.thm,exn,HasProof]
  apply exists_congr
  intro p
  apply FOL.SubProof.dep
  intro i hi
  obtain ⟨lo,up⟩ := dec.2.1 i hi
  change update ρ 1 p i = slots ![p,ρ 2] (lit 0) i
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl <;> simp [slots]

theorem boxSat (h : Verified P s d) (ρ : Nat → N) (a : Fm P) :
    sat ρ (box d a) ↔ HasProof d (lit (M := N) (form a)) := by
  rw [box,instn,thmSat h,update_self,literal]

theorem runSat (h : Verified P s d) (c : Constructors P d o)
    (xs : List (Nat × Fin n)) (ρ : Nat → N) :
    sat ρ (run d xs) ↔ HasProof d (o.instances (ρ 0)
      (xs.map fun z => (lit z.1,ρ (z.2.val+3)))) := by
  induction xs generalizing ρ with
  | nil =>
    rw [run,instn,thmSat h,update_self]
    rfl
  | cons z xs ih =>
    rcases z with ⟨i,j⟩
    simp only [run,exn,conjn,numSat c.represented,putSat c.represented,
      instn,ih,ev,literal,update_self,List.map_cons,Ops.instances,List.foldl_cons]
    simp [Function.update,Ops.U]

theorem bracketSat (h : Verified P s d) (c : Constructors P d o)
    (xs : List (Nat × Fin n)) (t : Fin n → T) (ρ : Nat → N) (a : Fm P) :
    sat ρ (bracket d xs t a) ↔ HasProof d (o.instances (lit (form a))
      (xs.map fun z => (lit z.1,(t z.2).realize ρ))) := by
  rw [bracket,subSat,runSat h c]
  simp [literal]

theorem kindForm (h : Verified P s d) (c : Constructors P d o) (a : Fm P) :
    o.kind (lit (form a)) = lit 2 := by
  classical
  have g := h.1.1.1
  let ρ := slots ![form a] 2
  have t : TrueInNat d.syntaxOps.kind ρ := by
    apply (g.2.2.2.1 ρ).mpr
    exact (formStd P 0 zero a).1.symm.trans (kindStandard P (form a))
  exact ((c.represented.1 _).mp (liftSigma (N := N) g.2.1 ρ t)).symm

theorem impLit (a b : Fm P) :
    lit (M := N) (form (a.imp b)) = PAInst.node 7 [lit (form a),lit (form b)] := by
  rw [form]
  simp only [Pack.payload,List.foldr_cons,List.foldr_nil,liftJoin,PAInst.node]

theorem impInstances (c : Constructors P d o) (xs : List (N × N))
    (a b : N) (ha : o.kind a = lit 2) (hb : o.kind b = lit 2) :
    o.instances (PAInst.node 7 [a,b]) xs =
      PAInst.node 7 [o.instances a xs,o.instances b xs] := by
  induction xs generalizing a b with
  | nil => rfl
  | cons z xs ih =>
    have e := (c.laws.branch ⟨7,2,2,2⟩ (by simp [PAInst.rules]) [a,b] rfl
      (by simp [ha,hb]) z.1 (o.num z.2)).2.2
    simp only [Ops.instances,List.foldl_cons,Ops.U,e,List.map_cons,List.map_nil]
    exact ih _ _ (((c.laws.preservation _ _ _ (c.laws.numerals _) (.inr ha)).1).trans ha)
      (((c.laws.preservation _ _ _ (c.laws.numerals _) (.inr hb)).1).trans hb)

theorem hasMP (c : Constructors P d o) {a b : N}
    (u : HasProof d (PAInst.node 7 [a,b])) (v : HasProof d a) : HasProof d b := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  exact ⟨_,c.mp _ _ _ _ hp hq⟩

theorem applyChain (h : Verified P s d) (c : Constructors P d o)
    (xs : List (N × N)) (as : List (Fm P)) (b : Fm P)
    (u : HasProof d (o.instances (lit (form (chain as b))) xs))
    (v : ∀ a ∈ as, HasProof d (o.instances (lit (form a)) xs)) :
    HasProof d (o.instances (lit (form b)) xs) := by
  induction as with
  | nil => exact u
  | cons a as ih =>
    change HasProof d (o.instances (lit (form (a.imp (chain as b)))) xs) at u
    rw [impLit,impInstances c xs _ _ (kindForm h c a) (kindForm h c _)] at u
    exact ih (hasMP c u (v a (by simp))) fun x hx => v x (by simp [hx])

theorem total {g : F} {f : (Fin n → Nat) → Nat} (cg : Coded g f) (x : Fin n → N) :
    ∃ y : N, sat (slots x y) g := by
  have w := (closure _).mp (Hilbert.sound cg.2.2.2.2 N N.pa.out) (slots x (lit 0))
  obtain ⟨y,hy⟩ := (exn _ _ _).mp w
  refine ⟨y,?_⟩
  apply (FOL.SubProof.dep g.toFOL _ _ ?_).mp ((conjn _ _ _).mp hy).1
  intro i hi
  have le := cg.2.2.1 i hi
  cases i with
  | zero => simp [slots]
  | succ i => simp [slots,show i < n by omega]

theorem composition (h : Verified P s d)
    (xs : List (Nat × Fin n)) (nd : (xs.map Prod.fst).Nodup)
    (as : List (Fm P)) (b : Fm P)
    (pf : Derives (certified P s.toFlags (tester s.E))
      (allBlock (xs.map Prod.fst) (chain as b))) (t : Fin n → T) :
    valid ((finiteAnd (as.map (bracket d xs t))).imp (bracket d xs t b)) := by
  obtain ⟨p,hp⟩ := (ProofCheck.decoration P s.toFlags (tester s.E) _).mpr pf
  obtain ⟨f,g,cg,ht⟩ := h.2.2.2 n xs nd _ p hp
  apply validOf
  intro M ρ
  obtain ⟨o,c,r⟩ := ht M M.pa.out
  obtain ⟨y,hy⟩ := total cg (vals t ρ)
  rw [impn,finiteSat,bracketSat h c]
  intro hall
  apply applyChain h c _ as b ⟨y,r _ _ hy⟩
  intro a ha
  exact (bracketSat h c xs t ρ a).mp (hall _ (List.mem_map_of_mem ha))

theorem includes (hs : containsPA s) :
    peano P .arithmetic ⊆ certified P s.toFlags (tester s.E) := by
  rintro a (ha|⟨x,b,hb,rfl⟩)
  · exact .inl ⟨hs.1,ha⟩
  refine .inr (.inl ⟨x,b,?_,rfl⟩)
  obtain ⟨scope,he⟩ := hs.2
  cases scope with
  | arithmetic => exact .inr ⟨he,hb.resolve_left (by intro e; cases e)⟩
  | expanded => exact .inl he

theorem derive {a : F} (h : ∀ (M : Model) (ρ : Nat → M), sat ρ a) :
    Derives PA a := by
  have d := validOf a h
  suffices ∀ xs, Derives PA (allBlock xs a) → Derives PA a from this _ d
  intro xs
  induction xs with
  | nil => exact id
  | cons x xs ih =>
    rintro ⟨t⟩
    apply ih
    refine ⟨.mp (.inst x (allBlock xs a) (.var x) _ ?_) t⟩
    unfold Formula.Alpha Formula.inst
    rw [Hilbert.toSub,FOL.single,update_eq_self,FOL.SubProof.identity]
    rfl

theorem internalize (h : Verified P s d) (a : Fm P)
    (pf : Derives (certified P s.toFlags (tester s.E)) a) :
    Derives PA (box d a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sig,free,prov⟩ := h.1
  have t := (prov (fun _ => form a)).mpr ⟨a,rfl,pf⟩
  apply derive
  intro M ρ
  rw [box,instn,literal]
  refine (FOL.SubProof.dep d.thm.toFOL _ _ ?_).mp (liftSigma (N := M) sig _ t)
  intro i hi
  rw [free i hi,update_self]
  rfl

theorem distribution (h : Verified P s d) (a b : Fm P) :
    Derives PA ((box d (a.imp b)).imp ((box d a).imp (box d b))) := by
  apply derive
  intro M ρ
  obtain ⟨o,c⟩ := h.2.1 M M.pa.out
  rw [impn,impn,boxSat h,boxSat h,boxSat h,impLit]
  exact hasMP c

theorem rules : expected := by
  intro P s d h hs
  exact ⟨fun _ xs nd as b pf => composition h xs nd as b (Hilbert.weaken pf (includes hs)),
    fun a => internalize h a.val,fun a b => distribution h a.val b.val⟩

end PC2D1.FND04.CertificateRules
