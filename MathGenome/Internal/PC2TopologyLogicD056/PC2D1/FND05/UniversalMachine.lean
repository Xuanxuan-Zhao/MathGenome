import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniversalMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees
import Mathlib.Data.ENat.Monoid

namespace PC2D1.FND05.UniversalMachine
open BinaryTrees PrefixMachine BoundedRun
open scoped ENat Classical
noncomputable section

-- A trial supplies a register index, two binary words and a time bound.
-- Decoding stages is surjective, and invalid stage codes only repeat a trial.
private abbrev Trial := ℕ × BitWord × BitWord × ℕ
private def trial (n : ℕ) := (Encodable.decode (α := Trial) n).getD default
private def tag (e : ℕ) := List.replicate e true ++ [false]
private def input (n : ℕ) := tag (trial n).1 ++ (trial n).2.1
private def output (n : ℕ) := (trial n).2.2.1
private def valid (n : ℕ) :=
  let a := trial n
  H a.1 (code a.2.1) a.2.2.2 = 1 ∧ V a.1 (code a.2.1) a.2.2.2 = code (output n)
-- Tags separate different indices, so one global list suffices.
private def clash (p q : BitWord) := List.IsPrefix p q ∨ List.IsPrefix q p
private def fresh (n : ℕ) (L : List BitWord) :=
  valid n ∧ ¬ ∃ p ∈ L, clash p (input n)
private def step (n : ℕ) (L : List BitWord) :=
  if fresh n L then input n :: L else L
private def history : ℕ → List BitWord := Nat.rec [] step
private def kept (n : ℕ) := fresh n (history n)

private theorem trial_pr : Primrec trial := Primrec.option_getD_default.comp .decode
private theorem code_pr : Primrec code := by
  have b : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (.const 1) (.const 0)).of_eq fun x => by cases x <;> rfl
  exact StringCodes.code_pr.comp (Primrec.list_map .id (b.comp .snd).to₂)
private theorem input_pr : Primrec input := by
  have t : Primrec tag := by
    refine (Primrec.nat_rec₁ (f := fun _ l => true :: l) [false]
      (Primrec.list_cons.comp (.const true) .snd).to₂).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [tag, List.replicate_succ] at ih ⊢; exact ih
  exact Primrec.list_append.comp (t.comp (.comp .fst trial_pr)) (.comp .fst (.comp .snd trial_pr))
private theorem output_pr : Primrec output :=
  by unfold output; exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp trial_pr))
private theorem valid_pr : PrimrecPred valid := by
  have a : Primrec (fun n => ((trial n).1, code (trial n).2.1, (trial n).2.2.2)) :=
    .pair (.comp .fst trial_pr) (.pair (code_pr.comp (.comp .fst (.comp .snd trial_pr)))
      (.comp .snd (.comp .snd (.comp .snd trial_pr))))
  exact .and (Primrec.eq.comp (H_pr.comp a) (.const 1))
    (Primrec.eq.comp (V_pr.comp a) (code_pr.comp output_pr))
private theorem clash_pr : PrimrecRel clash := by
  have h : PrimrecRel (@List.IsPrefix Bool) :=
    (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp .fst) .snd)
      Primrec.fst).of_eq fun x => by rw [List.prefix_iff_eq_take]; exact eq_comm
  exact PrimrecPred.or (h.comp .fst .snd) (h.comp .snd .fst)
private theorem fresh_pr : PrimrecRel fresh :=
  PrimrecPred.and (valid_pr.comp .fst)
    (clash_pr.exists_mem_list.comp .snd (input_pr.comp .fst)).not
private theorem history_pr : Primrec history :=
  Primrec.nat_rec₁ (f := step) [] (Primrec.ite (fresh_pr.comp .fst .snd)
    (Primrec.list_cons.comp (input_pr.comp .fst) .snd) .snd).to₂
private theorem kept_pr : PrimrecPred kept := fresh_pr.comp .id history_pr

private def attempt (x n : ℕ) : Option BitWord :=
  if kept n ∧ code (input n) = x then some (output n) else none

private def eval (p : BitWord) := Nat.rfindOpt (attempt (code p))

private theorem effective : PartialComputable eval := by
  have a : Primrec₂ attempt :=
    (Primrec.ite ((kept_pr.comp .snd).and (Primrec.eq.comp
      ((code_pr.comp input_pr).comp .snd) .fst))
      (Primrec.option_some.comp (output_pr.comp .snd)) (.const none)).to₂
  have b : Partrec (fun x => Part.map code (Nat.rfindOpt (attempt x))) :=
    (Partrec.rfindOpt a.to_comp).map (g := fun _ y => code y) (code_pr.comp .snd).to_comp
  obtain ⟨e,h⟩ := C01_06.acceptable.1 _ b
  exact ⟨e,fun p => congrFun h (code p)⟩

private theorem attempt_iff (p u : BitWord) (n : ℕ) :
    u ∈ attempt (code p) n ↔ kept n ∧ input n = p ∧ output n = u := by
  simp [attempt, code_injective.eq_iff, and_assoc]

private theorem domain (p : BitWord) :
    (eval p).Dom ↔ ∃ n, kept n ∧ input n = p := by
  simp only [eval, Nat.rfindOpt_dom, attempt_iff]
  simp

private theorem past (p : BitWord) (n : ℕ) :
    p ∈ history n ↔ ∃ i < n, kept i ∧ input i = p := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    change p ∈ step n (history n) ↔ _
    rw [Nat.exists_lt_succ_right]
    unfold step
    change (p ∈ if kept n then _ else _) ↔ _
    split <;> simp_all [eq_comm, or_comm]


private theorem free : PrefixFree {p | (eval p).Dom} := by
  intro p hp q hq h
  obtain ⟨i,hi,rfl⟩ := (domain p).mp hp
  obtain ⟨j,hj,rfl⟩ := (domain q).mp hq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (hj.2 ⟨_, (past _ j).mpr ⟨i,lt,hi,rfl⟩, Or.inl h⟩).elim
  · rfl
  · exact (hi.2 ⟨_, (past _ i).mpr ⟨j,gt,hj,rfl⟩, Or.inr h⟩).elim

private theorem splitTag (e d : ℕ) (p q : BitWord) :
    List.IsPrefix (tag e ++ p) (tag d ++ q) ↔ e = d ∧ List.IsPrefix p q := by
  induction e generalizing d with
  | zero => cases d <;> simp [tag, List.replicate_succ]
  | succ e ih =>
    cases d with
    | zero => simp [tag, List.replicate_succ]
    | succ d => simpa [tag, List.replicate_succ] using ih d

private theorem sound {n : ℕ} (h : valid n) :
    code (output n) ∈ Register.phi (trial n).1 (code (trial n).2.1) :=
  (EnumConversions.memPhi _ _ _).mpr ⟨_,h⟩

-- A valid trial either enters the list or has an earlier comparable witness.
private theorem complete {e : ℕ} {p u : BitWord}
    (h : code u ∈ Register.phi e (code p)) :
    ∃ n, kept n ∧ clash (input n) (tag e ++ p) := by
  obtain ⟨s,hs⟩ := (EnumConversions.memPhi _ _ _).mp h
  let n := Encodable.encode (e,p,u,s)
  have ht : trial n = (e,p,u,s) := by simp [trial, n]
  have hv : valid n := by unfold valid output; rw [ht]; exact hs
  have eq : input n = tag e ++ p := by simp [input,ht]
  by_cases a : ∃ r ∈ history n, clash r (input n)
  · obtain ⟨r,hr,cr⟩ := a
    obtain ⟨i,_,hi,rfl⟩ := (past r n).mp hr
    exact ⟨i,hi,eq ▸ cr⟩
  · exact ⟨n,⟨hv,a⟩,by rw [eq]; exact Or.inl (List.prefix_refl _)⟩

private theorem readback {p u : BitWord} (h : u ∈ eval p) :
    ∃ e q, tag e ++ q = p ∧ code u ∈ Register.phi e (code q) := by
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec h
  obtain ⟨hk,he,rfl⟩ := (attempt_iff p u n).mp hn
  exact ⟨_,_,he,sound hk.1⟩

private theorem tagged {e : ℕ} {p u : BitWord} (h : u ∈ eval (tag e ++ p)) :
    code u ∈ Register.phi e (code p) := by
  obtain ⟨d,q,eq,hq⟩ := readback h
  have a := (splitTag d e q p).mp (by rw [eq])
  obtain rfl := a.1
  obtain rfl := List.append_cancel_left eq
  exact hq

private theorem simulate (M : Machine) (e : ℕ)
    (he : ∀ p, Register.phi e (code p) = Part.map code (M.val p)) (p : BitWord) :
    eval (tag e ++ p) = M.val p := by
  have back (q v : BitWord) (h : code v ∈ Register.phi e (code q)) : v ∈ M.val q := by
    rw [he, Part.mem_map_iff] at h
    obtain ⟨w,hw,eq⟩ := h
    exact code_injective eq ▸ hw
  apply Part.ext
  intro u
  refine ⟨fun hu => back p u (tagged hu),fun hu => ?_⟩
  have h : code u ∈ Register.phi e (code p) := by
    rw [he, Part.mem_map_iff]
    exact ⟨_,hu,rfl⟩
  obtain ⟨n,hn,hc⟩ := complete h
  have a : (trial n).1 = e ∧
      (List.IsPrefix (trial n).2.1 p ∨ List.IsPrefix p (trial n).2.1) := by
    simp only [clash,input,splitTag] at hc
    grind
  have hv := sound hn.1
  rw [a.1] at hv
  have hd := (Part.dom_iff_mem.mpr ⟨_,back _ _ hv⟩)
  have hp := (Part.dom_iff_mem.mpr ⟨_,hu⟩)
  have eq : (trial n).2.1 = p := a.2.elim (M.property.2 _ hd _ hp)
    (fun hq => (M.property.2 _ hp _ hd hq).symm)
  have dom := (domain (tag e ++ p)).mpr ⟨n,hn,by rw [input,a.1,eq]⟩
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp dom
  exact Part.mem_unique (back _ _ (tagged hv)) hu ▸ hv

private def machine : Machine := ⟨eval, effective, free⟩

theorem overhead (U M : Machine) (h : Simulates U M) :
    ∃ c : ℕ, ∀ u, complexity U u ≤ complexity M u + (c : ℕ∞) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.length,fun u => tsub_le_iff_right.mp ?_⟩
  unfold complexity
  refine le_iInf fun p => le_iInf fun hp => tsub_le_iff_right.mpr ?_
  have hu : u ∈ U.val (w ++ p) := by rw [hw]; exact hp
  refine le_trans (iInf_le_of_le (w ++ p) (iInf_le _ hu)) ?_
  simp [add_comm]

-- Some input survives in each constant row. Every survivor there outputs u.
private theorem finite (u : BitWord) : complexity machine u < ⊤ := by
  obtain ⟨e,he⟩ := C01_06.acceptable.1 _ (Computable.const (code u)).partrec
  have h : code u ∈ Register.phi e (code []) := by rw [he]; exact Part.mem_some _
  obtain ⟨n,hn,hc⟩ := complete h
  have eq : (trial n).1 = e := by
    simp only [clash,input,splitTag] at hc
    grind
  have hd := (domain (input n)).mpr ⟨n,hn,rfl⟩
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
  have a := tagged (e := (trial n).1) (p := (trial n).2.1) hv
  rw [eq,he] at a
  have vu : v = u := code_injective (Part.mem_some_iff.mp a)
  subst v
  exact lt_of_le_of_lt (iInf_le_of_le (input n) (iInf_le _ hv)) (ENat.natCast_lt_top _)

theorem exists_universal : Spec := by
  have univ : Universal machine := by
    intro M
    obtain ⟨e,he⟩ := M.property.1
    exact ⟨tag e,simulate M e he⟩
  exact ⟨machine,simulate,univ,fun M => overhead _ _ (univ M),finite⟩

end
end PC2D1.FND05.UniversalMachine
