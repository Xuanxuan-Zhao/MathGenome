import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_15
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OmegaDegree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_14
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_15
open BinaryTrees PrefixMachine WordWeight OmegaDegree BoundedRun
open SequenceTrees (Cantor initial)
open RationalCodes (grid Q rat_code dyadicTheorem)
open Filter Topology
open scoped Classical ENat ENNReal
noncomputable section
open private code_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.UniversalMachine
open private level_pr level_nodup from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CylinderWeight

private def short : ℕ → List BitWord
  | 0 => [[]]
  | n+1 => short n ++ level (n+1)

private lemma levelLen (n : ℕ) : (level n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [level,ih,pow_succ,mul_two]

private lemma shortLen (n : ℕ) : (short n).length + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [short,List.length_append,levelLen,pow_succ _ (n+1)]; omega

private lemma shortMem (p : BitWord) (n : ℕ) : p ∈ short n ↔ p.length ≤ n := by
  induction n with
  | zero => simp [short]
  | succ n ih => rw [short,List.mem_append,ih,mem_level]; omega

private def num (w : BitWord) := w.foldl (fun k b => 2*k + b.toNat) 0

private lemma numEq (a : Cantor) (n : ℕ) : num (initial a n) = numerator a n := by
  induction n with
  | zero => simp [initial,num,numerator]
  | succ n ih =>
    have h : initial a (n+1) = initial a n ++ [a n] := by
      unfold initial; rw [List.ofFn_succ']; rw [List.concat_eq_append]; rfl
    rw [h,numerator,← ih]
    simp [num]

private lemma shortPR : Primrec short := by
  apply (Primrec.nat_rec₁ (f := fun n l => l ++ level (n+1)) [[]]
    (Primrec.list_append.comp .snd (level_pr.comp (Primrec.succ.comp .fst))).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [short,← ih]

private lemma numPR : Primrec num := by
  have b : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (.const 1) (.const 0)).of_eq fun x => by cases x <;> rfl
  exact Primrec.list_foldl (h := fun (_ : BitWord) (p : ℕ × Bool) => 2*p.1+p.2.toNat)
    Primrec.id (.const 0) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const 2) (.comp .fst .snd)) (b.comp (.comp .snd .snd)))

private def outputs (e n s : ℕ) := (short n).map fun p => V e (code p) s

private lemma missing (e n s : ℕ) : ∃ v : BitWord, v.length = n+1 ∧
    code v ∉ outputs e n s := by
  by_contra! h
  have sub : ((level (n+1)).map code).toFinset ⊆ (outputs e n s).toFinset := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (h v ((mem_level _ _).mp hv))
  have c := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup ((level_nodup _).map code_injective),
    List.length_map,levelLen,outputs,List.length_map] at c
  have := shortLen n
  omega

private abbrev Trial := BitWord × ℕ × BitWord
private def trial (i : ℕ) : Trial := (Encodable.decode i).getD default
private def valid (q : ℕ → ℚ) (e x : ℕ) (t : Trial) :=
  code t.1 = x ∧ grid t.1.length (num t.1) < q t.2.1 ∧
  t.2.2.length = t.1.length + 1 ∧ code t.2.2 ∉ outputs e t.1.length t.2.1
private def attempt (q : ℕ → ℚ) (e x i : ℕ) : Option BitWord :=
  if valid q e x (trial i) then some (trial i).2.2 else none

private lemma effective {q : ℕ → ℚ} (hq : Primrec (fun s => RationalCodes.code (q s)))
    (e : ℕ) : Primrec₂ (attempt q e) := by
  have u : Primrec (fun t : Trial => t.1) := .fst
  have s : Primrec (fun t : Trial => t.2.1) := .comp .fst .snd
  have v : Primrec (fun t : Trial => t.2.2) := .comp .snd .snd
  have n := Primrec.list_length.comp u
  have o : Primrec (fun t : Trial => outputs e t.1.length t.2.1) :=
    Primrec.list_map (shortPR.comp n)
      (V_pr.comp (.pair (.const e) (.pair (code_pr.comp .snd) (s.comp .fst)))).to₂
  have cmp : PrimrecPred (fun t : Trial => grid t.1.length (num t.1) < q t.2.1) := by
    have a := Q.read (hq.comp s)
    have b := Q.read (dyadicTheorem.2.2.2.1.comp n (numPR.comp u))
    simpa only [rat_code,not_le] using (a.le b).not
  have mem : PrimrecRel (fun (L : List ℕ) x => x ∈ L) := by
    simpa using (Primrec.eq (α := ℕ)).exists_mem_list
  have ok : PrimrecRel (valid q e) :=
    .and (Primrec.eq.comp ((code_pr.comp u).comp .snd) .fst)
      (.and (cmp.comp .snd) (.and
        ((Primrec.eq.comp (Primrec.list_length.comp v) (Primrec.succ.comp n)).comp .snd)
        ((mem.comp o (code_pr.comp v)).not.comp .snd)))
  have t : Primrec trial := Primrec.option_getD_default.comp .decode
  exact (Primrec.ite (ok.comp .fst (t.comp .snd))
    (Primrec.option_some.comp (v.comp (t.comp .snd))) (.const none)).to₂

theorem unrestricted : Expected.unrestricted := by
  have h (n : ℕ) : ∑ p ∈ (level n).toFinset, wordWeight p = 1 := by
    calc
      _ = ∑ _p ∈ (level n).toFinset, lengthWeight n := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [wordWeight,(mem_level p n).mp (List.mem_toFinset.mp hp)]
      _ = 1 := by
        rw [Finset.sum_const,List.toFinset_card_of_nodup (level_nodup n),levelLen,
          nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,lengthWeight,← mul_pow,
          ENNReal.mul_inv_cancel (by simp) (by simp),one_pow]
  refine ⟨h,?_⟩
  rw [← ENNReal.tsum_fiberwise wordWeight List.length,
    ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)]
  apply tsum_congr
  intro n
  have eq : List.length ⁻¹' ({n} : Set ℕ) = (↑(level n).toFinset : Set BitWord) := by
    ext p
    simp [mem_level]
  rw [eq]
  exact (Finset.tsum_subtype (level n).toFinset wordWeight).trans (h n)

private def search (q : ℕ → ℚ) (e x : ℕ) := Nat.rfindOpt (attempt q e x)

private lemma composite (U : Machine) {q : ℕ → ℚ}
    (hq : Primrec (fun s => RationalCodes.code (q s))) (e : ℕ) :
    IsPrefixMachine (fun p => (U.val p).bind fun u => search q e (code u)) := by
  have sub (p : BitWord) (h : ((U.val p).bind fun u => search q e (code u)).Dom) :
      (U.val p).Dom := Part.Dom.of_bind h
  refine ⟨?_,fun p hp r hr => U.property.2 p (sub p hp) r (sub r hr)⟩
  obtain ⟨d,hd⟩ := U.property.1
  have b : Partrec (fun x => Part.map code (search q e x)) :=
    (Partrec.rfindOpt (effective hq e).to_comp).map (g := fun _ y => code y)
      (code_pr.comp .snd).to_comp
  have c : Partrec (fun x => (Register.phi d x).bind fun y => Part.map code (search q e y)) :=
    (C01_06.universal.comp (.const d) Computable.id).bind
      (g := fun _ y => Part.map code (search q e y)) (b.comp Computable.snd)
  obtain ⟨i,hi⟩ := C01_06.acceptable.1 _ c
  exact ⟨i,fun p => by simp only [hi,hd,Part.bind_map,Part.map_bind]⟩

private lemma succeeds {q : ℕ → ℚ} (e : ℕ) (u : BitWord) (s : ℕ)
    (hs : grid u.length (num u) < q s) : (search q e (code u)).Dom := by
  obtain ⟨v,hv,hm⟩ := missing e u.length s
  rw [search,Nat.rfindOpt_dom]
  refine ⟨Encodable.encode ((u,s,v) : Trial),v,?_⟩
  simp [attempt,trial,valid,hs,hv,hm]

private lemma sound {q : ℕ → ℚ} {e : ℕ} {u v : BitWord}
    (hv : v ∈ search q e (code u)) :
    ∃ s, grid u.length (num u) < q s ∧ code v ∉ outputs e u.length s := by
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec hv
  unfold attempt at hi
  split at hi
  · rename_i h
    obtain ⟨hu,hs,_,hm⟩ := h
    rw [← code_injective hu]
    have eq : (trial i).2.2 = v := by simpa using hi
    exact ⟨_,hs,eq ▸ hm⟩
  · simp at hi

theorem omegaRandom : Expected.omegaRandom := by
  intro U hu
  obtain ⟨_,_,_,_,ce,_,q,e,a,hq,_,conv,he,ex,settle,_,deg⟩ := haltingProbability U hu
  refine ⟨ce,a,ex,deg,(D02_14.levinSchnorr U hu a).mpr ?_⟩
  obtain ⟨w,hw⟩ := hu ⟨_,composite U hq e⟩
  refine ⟨w.length,fun n => tsub_le_iff_right.mp ?_⟩
  unfold complexity
  refine le_iInf fun p => le_iInf fun hp => tsub_le_iff_right.mpr ?_
  have eq (s : ℕ) : grid (initial a n).length (num (initial a n)) < q s ↔
      grid n (numerator a n) < q s := by rw [numEq]; simp [initial]
  obtain ⟨s,hs⟩ := (conv.eventually (lt_mem_nhds (ex n).1)).exists
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (succeeds e (initial a n) s
    ((eq s).mpr ((Rat.cast_lt (K := ℝ)).mp hs)))
  have out : v ∈ U.val (w ++ p) := by
    rw [hw]
    exact Part.mem_bind hp hv
  obtain ⟨t,ht,miss⟩ := sound hv
  rw [show (initial a n).length = n by simp [initial]] at miss
  have long : n < (w ++ p).length := by
    by_contra! h
    have halt := (settle n t ((eq t).mp ht) _ h).mp (Part.dom_iff_mem.mpr ⟨v,out⟩)
    have val : V e (code (w ++ p)) t ∈ Register.phi e (code (w ++ p)) :=
      (EnumConversions.memPhi _ _ _).mpr ⟨t,halt,rfl⟩
    rw [he] at val
    exact miss (List.mem_map.mpr ⟨_,(shortMem _ _).mpr h,Part.mem_unique val (Part.mem_map code out)⟩)
  rw [List.length_append] at long
  exact_mod_cast (show n ≤ p.length + w.length by omega)

end
end PC2D1.FND05.D02_15
