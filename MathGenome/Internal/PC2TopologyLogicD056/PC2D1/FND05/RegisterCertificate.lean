import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterCertificate
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PackedRows

namespace PC2D1.FND05.RegisterCertificate
open Register ColumnConstraints Rows
noncomputable section
variable {p : Program} {R : Finset ℕ} {b t : ℕ}

private theorem fetch (p : Program) (i : ℕ) : p[label p i]? = p[i]? := by
  unfold label
  rcases le_total i p.length with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.getElem?_eq_none h, List.getElem?_eq_none le_rfl]

private def Moves (R : Finset ℕ) (e : Edge p) (u v : ↥R → ℕ) :=
  ∀ r : ↥R, test (effect e r.val) 1 (u r) (v r)

private theorem unique (hc : Covers p R) (e d : Edge p) (hs : src e = src d)
    {u v w : ↥R → ℕ} (he : Moves R e u v) (hd : Moves R d u w) :
    dst e = dst d ∧ v = w := by
  have same : e = d := by
    apply Subtype.ext
    apply Prod.ext (Fin.ext hs)
    have a : e.val.2 = false ∨ isDec p[src e]? = true := e.property
    have c : d.val.2 = false ∨ isDec p[src d]? = true := d.property
    rw [← hs] at c
    cases h : p[src e]? with
    | none => simp [h, isDec] at a c; exact a.trans c.symm
    | some ins =>
      have mem := hc.2 ins (List.mem_of_getElem? h)
      cases ins with
      | halt | inc => simp [h, isDec] at a c; exact a.trans c.symm
      | dec r i j =>
        have A := he ⟨r, mem⟩
        have C := hd ⟨r, mem⟩
        cases h₁ : e.val.2 <;> cases h₂ : d.val.2 <;>
          simp [effect, ← hs, h, h₁, h₂, test] at A C ⊢ <;> omega
  subst d
  refine ⟨rfl, funext fun r => ?_⟩
  specialize he r
  specialize hd r
  cases h : effect e r.val <;> simp [h, test] at he hd <;> omega

private def Valid (p : Program) (c : Config) :=
  c.tag = .running ∨ p[c.pc]? = none ∨ p[c.pc]? = some .halt

private theorem advance (R : Finset ℕ) (c : Config) (h : Valid p c) :
    Valid p (step p c) ∧ ∃ e : Edge p, src e = label p c.pc ∧
      dst e = label p (step p c).pc ∧
      Moves R e (fun r => c.regs r.val) (fun r => (step p c).regs r.val) := by
  let k : Fin (p.length+1) := ⟨label p c.pc, Nat.lt_succ_of_le (min_le_right ..)⟩
  let e : Edge p := ⟨(k,false), Or.inl rfl⟩
  have f : p[src e]? = p[c.pc]? := fetch p c.pc
  have st (hh : p[c.pc]? = none ∨ p[c.pc]? = some .halt) :
      (step p c).pc = c.pc ∧ (step p c).regs = c.regs := by
    rcases hh with hh|hh <;> cases ht : c.tag <;> simp [step, ht, hh]
  rcases h with hr|hh
  · cases hi : p[c.pc]? with
    | none =>
      obtain ⟨a,d⟩ := st (.inl hi)
      refine ⟨Or.inr (Or.inl (by rw [a,hi])), e,rfl,?_,?_⟩
      · simp [dst,f,hi,a]; rfl
      · intro r; simp [effect,f,hi,test,d]
    | some ins =>
      cases ins with
      | halt =>
        obtain ⟨a,d⟩ := st (.inr hi)
        refine ⟨Or.inr (Or.inr (by rw [a,hi])), e,rfl,?_,?_⟩
        · simp [dst,f,hi,a]; rfl
        · intro r; simp [effect,f,hi,test,d]
      | inc r i =>
        refine ⟨Or.inl (by simp [step,hr,hi,start]),e,rfl,?_,?_⟩
        · simp [dst,f,hi,step,hr,start]
        · intro q
          by_cases hq : q.val = r <;>
            simp [effect,f,hi,step,hr,start,Finsupp.update_apply,hq,test]
      | dec r i j =>
        by_cases hz : c.regs r = 0
        · let d : Edge p := ⟨(k,true), Or.inr (by
            change isDec p[label p c.pc]? = true
            rw [fetch,hi]; rfl)⟩
          have fd : p[src d]? = p[c.pc]? := f
          refine ⟨Or.inl (by simp [step,hr,hi,hz,start]),d,rfl,?_,?_⟩
          · simp [dst,fd,hi,step,hr,hz,start]; rfl
          · intro q
            have ht : d.val.2 = true := rfl
            by_cases hq : q.val = r <;> simp [effect,fd,hi,ht,step,hr,hz,start,hq,test]
        · have ht : e.val.2 = false := rfl
          refine ⟨Or.inl (by simp [step,hr,hi,hz,start]),e,rfl,?_,?_⟩
          · simp [dst,f,hi,ht,step,hr,hz,start]
          · intro q
            by_cases hq : q.val = r <;>
              simp [effect,f,hi,ht,step,hr,hz,start,Finsupp.update_apply,hq,test]; omega
  · obtain ⟨a,d⟩ := st hh
    refine ⟨Or.inr (by rw [a]; exact hh),e,rfl,?_,?_⟩
    · rcases hh with hh|hh <;> simp [dst,f,hh,a] <;> rfl
    · intro r; rcases hh with hh|hh <;> simp [effect,f,hh,test,d]

private def Small (b t : ℕ) (f : ℕ → ℕ) := ∀ i ≤ t, f i < 2^b / 2
private def Bits (t : ℕ) (s : ℕ → ℕ) := ∀ i < t, s i ≤ 1

private theorem base (hb : 2 ≤ b) : 4 ≤ 2^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hb

private theorem eqSel {f g s : ℕ → ℕ} (hb : 2 ≤ b) (hs : Bits t s)
    (hf : ∀ i < t, f i < 2^b) (hg : ∀ i < t, g i < 2^b) :
    pack (2^b) t (fun i => f i * s i) = pack (2^b) t (fun i => g i * s i) ↔
    ∀ i < t, s i = 1 → f i = g i := by
  constructor
  · intro h i hi he
    have read (u : ℕ → ℕ) (hu : ∀ i < t, u i < 2^b) :=
      readDigit (2^b) t (fun j => u j * s j) (by have := base hb; omega)
        (fun j hj => lt_of_le_of_lt (mul_le_of_le_one_right (Nat.zero_le _) (hs j hj)) (hu j hj)) i hi
    have a := read f hf
    rw [h,read g hg,he,mul_one,mul_one] at a
    exact a.symm
  · intro h
    apply Finset.sum_congr rfl
    intro i hi
    have l := Finset.mem_range.mp hi
    have : s i = 0 ∨ s i = 1 := by have := hs i l; omega
    rcases this with hz|hz
    · simp [hz]
    · simp only [h i l hz]

private theorem aligned {f s : ℕ → ℕ} (hb : 2 ≤ b) (hf : Small b t f) (hs : Bits t s) :
    let B := 2^b
    let X := pack B (t+1) f
    let S := pack B t s
    before B t X S = pack B t (fun i => f i * s i) ∧
    after B X S = pack B t (fun i => f (i+1) * s i) := by
  have := base hb
  have lt : ∀ i ≤ t, f i < 2^b := fun i hi => by have := hf i hi; omega
  have a := align _ _ f (by omega : 1 < 2^b) lt
  dsimp only [before,after]
  rw [a.2.2.1,a.2.2.2]
  exact ⟨selectRows _ _ _ _ hb (fun i hi => lt i hi.le) hs,
    selectRows _ _ _ _ hb (fun i hi => lt (i+1) hi) hs⟩

private theorem packedTest {f s : ℕ → ℕ} (hb : 2 ≤ b) (hf : Small b t f) (hs : Bits t s)
    (a : Effect) :
    let B := 2^b
    let X := pack B (t+1) f
    let S := pack B t s
    test a S (before B t X S) (after B X S) ↔
      ∀ i < t, s i = 1 → test a 1 (f i) (f (i+1)) := by
  dsimp only
  rw [(aligned hb hf hs).1,(aligned hb hf hs).2]
  have h := base hb
  have l : ∀ i < t, f i < 2^b / 2 := fun i hi => hf i hi.le
  have r : ∀ i < t, f (i+1) < 2^b / 2 := fun i hi => hf (i+1) hi
  have L : ∀ i < t, f i < 2^b := fun i hi => by have := l i hi; omega
  have H : ∀ i < t, f (i+1) < 2^b := fun i hi => by have := r i hi; omega
  cases a <;> simp only [test]
  · exact eqSel hb hs L H
  · rw [(increment _ _ f s h l hs).1]
    exact eqSel hb hs H (fun i hi => by have := l i hi; omega)
  · rw [(increment _ _ (fun i => f (i+1)) s h r hs).1]
    exact eqSel hb hs L (fun i hi => by have := r i hi; omega)
  · have z : ∀ i < t, (fun _ : ℕ => 0) i < 2^b := fun _ _ => by dsimp; omega
    have A := eqSel hb hs L z
    have C := eqSel hb hs H z
    simp only [zero_mul, ← pack_const, zero_mul] at A C
    rw [A,C]
    simp only [forall_and]

private theorem pcTest {f s : ℕ → ℕ} (hb : 2 ≤ b) (hf : Small b t f) (hs : Bits t s)
    (e : Edge p) (hp : 2 * p.length < 2^b) :
    let B := 2^b
    let X := pack B (t+1) f
    let S := pack B t s
    (before B t X S = src e * S ∧ after B X S = dst e * S) ↔
      ∀ i < t, s i = 1 → f i = src e ∧ f (i+1) = dst e := by
  have h : src e ≤ p.length := Nat.le_of_lt_succ e.val.1.isLt
  have d : dst e ≤ p.length := by
    unfold dst
    split <;> first | exact h | exact min_le_right .. 
  dsimp only
  rw [(aligned hb hf hs).1,(aligned hb hf hs).2,pack_mul,pack_mul]
  rw [eqSel hb hs (fun i hi => by have := hf i hi.le; omega) (fun _ _ => by omega),
      eqSel hb hs (fun i hi => by have := hf (i+1) hi; omega) (fun _ _ => by omega)]
  simp only [forall_and]

private theorem ends {f : ℕ → ℕ} (hb : 2 ≤ b) (hf : Small b t f) :
    pack (2^b) (t+1) f % 2^b = f 0 ∧ pack (2^b) (t+1) f / (2^b)^t = f t := by
  have a := align (2^b) t f (by have := base hb; omega)
    (fun i hi => by have := hf i hi; omega)
  exact ⟨a.1,a.2.1⟩

private theorem maskEq (hb : 2 ≤ b) (t : ℕ) :
    ((2^b)^t - 1) / (2^b - 1) + (2^b)^t = units (2^b) (t+1) := by
  rw [← units_eq _ _ (by have := base hb; omega)]
  exact (Finset.sum_range_succ _ _).symm

private theorem history (p : Program) (R : Finset ℕ) (entry : ℕ) (a : Registers) (i : ℕ) :
    let c := run p (start entry a)
    ∃ e : Edge p, src e = label p (c i).pc ∧ dst e = label p (c (i+1)).pc ∧
      Moves R e (fun r => (c i).regs r.val) (fun r => (c (i+1)).regs r.val) := by
  have v : Valid p (run p (start entry a) i) := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih => exact (advance R _ ih).1
  exact (advance R _ v).2

theorem correct : expected := by
  classical
  intro p R entry t a z hc
  let c := run p (start entry a)
  constructor
  · rintro ⟨x,hx,ht,ha,hz⟩
    unfold constraints at hx
    dsimp only at hx
    rw [ht] at hx
    let b := x (.inl 0)
    let X := fun r : ↥R => x (.inr (.inr (.inr (.inl r))))
    let S := fun e : Edge p => x (.inr (.inr (.inr (.inr e))))
    obtain ⟨hb,hp,hP,h0,⟨j,hj⟩,hX,hS,hd,hs,he⟩ := hx
    rw [maskEq hb] at hP
    obtain ⟨f,ef,lf⟩ := (columnMask b (t+1) _ hb).mp hP
    have F : Small b t f := fun i hi => lf i (Nat.lt_succ_of_le hi)
    have xx (r : ↥R) : ∃ g, X r = pack (2^b) (t+1) g ∧ Small b t g := by
      have m := (hX r).1
      rw [maskEq hb] at m
      obtain ⟨g,eg,lg⟩ := (columnMask b (t+1) _ hb).mp m
      exact ⟨g,eg,fun i hi => lg i (Nat.lt_succ_of_le hi)⟩
    choose g eg G using xx
    have u := units_eq (2^b) t (lt_of_lt_of_le (by decide : 1 < 4) (base hb))
    have ss (e : Edge p) : ∃ s, S e = pack (2^b) t s ∧ Bits t s := by
      apply (selectorMask b t _ hb).mp
      rw [u]; exact hS e
    choose s es L using ss
    have part := (Rows.partition b t s hb L).mp (by
      constructor
      · intro e d h
        simp only [← es]; exact hd ⟨(e,d),h⟩
      · simp_rw [← es]; rw [u]; exact hs)
    rw [ef,(ends hb F).1] at h0
    rw [ef,(ends hb F).2] at hj
    have rows (i : ℕ) (hi : i ≤ t) :
        f i = label p (c i).pc ∧ (fun r => g r i) = (fun r : ↥R => (c i).regs r.val) := by
      induction i with
      | zero =>
        refine ⟨h0,funext fun r => ?_⟩
        change g r 0 = a r.val
        rw [← (ends hb (G r)).1,← eg]
        exact (hX r).2.1.trans (ha r)
      | succ i ih =>
        obtain ⟨A,C⟩ := ih (by omega)
        obtain ⟨e,se,_⟩ := part i hi
        obtain ⟨l,r,m⟩ := he e
        change before (2^b) t _ (S e) = _ at l
        change after (2^b) _ (S e) = _ at r
        have q := (pcTest hb F (L e) e hp).mp (by rw [← ef,← es]; exact ⟨l,r⟩) i hi se
        have H : Moves R e (fun r => g r i) (fun r => g r (i+1)) := by
          intro k
          apply (packedTest hb (G k) (L e) _).mp _ i hi se
          rw [← eg,← es]; exact m k
        rw [C] at H
        obtain ⟨d,D,E,W⟩ := history p R entry a i
        obtain ⟨T,U⟩ := unique hc e d (q.1.symm.trans (A.trans D.symm)) H W
        exact ⟨q.2.trans (T.trans E),U⟩
    obtain ⟨A,C⟩ := rows t le_rfl
    constructor
    · change p[(c t).pc]? = _
      rw [← fetch,← A,hj]; exact j.property
    · intro r
      change (c t).regs r.val = z r
      calc
        _ = g r t := (congrFun C r).symm
        _ = _ := by rw [← (ends hb (G r)).2,← eg]; exact (hX r).2.2.trans (hz r)
  · rintro ⟨halt,fin⟩
    change p[(c t).pc]? = some .halt at halt
    have hj : (c t).pc < p.length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at halt
      contradiction
    let f := fun i => label p (c i).pc
    let g := fun (r : ↥R) i => (c i).regs r.val
    let m := ∑ r : ↥R, ∑ i ∈ Finset.range (t+1), g r i
    let b := 2 * (p.length + m + 1)
    have hb : 2 ≤ b := by unfold b; omega
    have big : 2 * (p.length + m + 1) < 2^b := Nat.lt_two_pow_self
    have hp : 2 * p.length < 2^b := by omega
    have F : Small b t f := by
      intro i _
      have : f i ≤ p.length := min_le_right ..
      omega
    have G (r : ↥R) : Small b t (g r) := by
      intro i hi
      have h : g r i ≤ m := calc
        _ ≤ ∑ j ∈ Finset.range (t+1), g r j :=
          Finset.single_le_sum (f := g r) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        _ ≤ m := Finset.single_le_sum (f := fun q => ∑ j ∈ Finset.range (t+1), g q j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      omega
    choose d hd using (fun i => history p R entry a i)
    let s := fun (e : Edge p) (i : ℕ) => if e = d i then 1 else 0
    have L (e : Edge p) : Bits t (s e) := by intro i _; unfold s; split <;> decide
    have sel (e : Edge p) (i : ℕ) : s e i = 1 ↔ e = d i := by simp [s]
    have part := (Rows.partition b t s hb L).mpr (by
      intro i _
      exact ⟨d i,(sel _ _).mpr rfl,fun e h => (sel e i).mp h⟩)
    let B := 2^b
    let x : Coord p R → ℕ := Sum.elim
      (fun i => if i = 0 then b else if i = 1 then t else pack B (t+1) f)
      (Sum.elim (fun r => a r.val) (Sum.elim z
        (Sum.elim (fun r => pack B (t+1) (g r)) (fun e => pack B t (s e)))))
    refine ⟨x,?_,rfl,fun _ => rfl,fun _ => rfl⟩
    have mask (u : ℕ → ℕ) (hu : Small b t u) :
        BitIncluded (pack B (t+1) u) ((B/2-1)*(((B^t-1)/(B-1))+B^t)) := by
      unfold B
      rw [maskEq hb]
      exact (columnMask b (t+1) _ hb).mpr ⟨u,rfl,fun i hi => hu i (Nat.le_of_lt_succ hi)⟩
    have unitsB := units_eq B t (lt_of_lt_of_le (by decide : 1 < 4) (base hb))
    refine ⟨hb,hp,mask f F,(ends hb F).1,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨⟨⟨(c t).pc,hj⟩,halt⟩,(ends hb F).2.trans (min_eq_left hj.le)⟩
    · intro r
      exact ⟨mask _ (G r),(ends hb (G r)).1,(ends hb (G r)).2.trans (fin r)⟩
    · intro e
      have h := (selectorMask b t (pack B t (s e)) hb).mpr ⟨s e,rfl,L e⟩
      change BitIncluded (pack B t (s e)) (units B t) at h
      rw [unitsB] at h
      exact h
    · intro q
      exact part.1 q.property
    · exact part.2.trans unitsB
    · intro e
      have q := (pcTest hb F (L e) e hp).mpr (by
        intro i _ hi
        rw [(sel e i).mp hi]
        exact ⟨(hd i).1.symm,(hd i).2.1.symm⟩)
      refine ⟨q.1,q.2,fun r => (packedTest hb (G r) (L e) (effect e r.val)).mpr ?_⟩
      intro i _ hi
      rw [(sel e i).mp hi]
      exact (hd i).2.2 r

end
end PC2D1.FND05.RegisterCertificate
