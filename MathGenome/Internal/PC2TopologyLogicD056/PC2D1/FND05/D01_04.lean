import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.MartinDegree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D01_04
open Oracle OracleBlocks FND04 PairData Pair BoundedRun C03_05 EnumConversions
open private comp joinF pr boundedAll complement liftF from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure
open private emptyEval charOne from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
open private searchDom from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_04
noncomputable section
variable {A : Set ℕ}

private theorem test {f : ℕ → ℕ} {P : ℕ → Prop} (hp : PrimrecPred P)
    (hf : functionReducible f A) : turingLE {x | P (f x)} A := by
  classical
  have h : Primrec (fun x => if P x then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite hp (.const 1) (.const 0)
  obtain ⟨e,he⟩ := comp (pr h) hf
  refine ⟨e, fun x => ?_⟩
  by_cases a : P (f x) <;> simpa [characteristic,bit,a] using he x

private theorem allTest {L : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (hl : Primrec L) (h : turingLE {z | P (fstT z) (sndT z)} A) :
    turingLE {x | ∀ i < L x, P x i} A := by
  simpa only [Set.mem_ofPred_eq, Machine.left, Machine.right] using boundedAll (pr hl) h

private theorem findStage {P : ℕ → ℕ → Prop}
    (h : turingLE {z | P (fstT z) (sndT z)} A) (hex : ∀ x, ∃ i, P x i) :
    ∃ f, functionReducible f A ∧ ∀ x, P x (f x) := by
  let D := {z : ℕ | P (fstT z) (sndT z)}
  obtain ⟨p,hp,he⟩ := liftF (complement h)
  obtain ⟨e,he'⟩ := minimization p hp
  have ok (x : ℕ) : ∃ i, i ∈ phi e A x ∧ P x i := by
    rw [he']
    have hd : (search p A x).Dom := by
      apply (searchDom (p := p) (X := A) (x := x)
        (v := fun j => characteristic Dᶜ (pairT x j)) (fun j => he _)).mpr
      simpa [characteristic,bit,D] using hex x
    obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp hd
    refine ⟨i,hi,?_⟩
    have ht : true ∈ (p A (pairT x i)).map (fun n => decide (n = 0)) := Nat.rfind_spec hi
    rw [he] at ht
    simpa [characteristic,bit] using ht
  choose f hf using ok
  exact ⟨f,⟨e,fun x => (hf x).1⟩,fun x => (hf x).2⟩

private theorem together {P : ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ i < n, ∃ N, ∀ s ≥ N, P i s) :
    ∃ N, ∀ s ≥ N, ∀ i < n, P i s := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih fun i hi => h i (by omega)
    obtain ⟨k,hk⟩ := h n (by omega)
    refine ⟨max m k,fun s hs i hi => ?_⟩
    by_cases a : i = n
    · subst i
      exact hk s (le_of_max_le_right hs)
    exact hm s (le_of_max_le_left hs) i (by omega)

private theorem total (e : ℕ) : e ∈ TOT ↔ ∀ i, ∃ t, H e i t = 1 := by
  simp only [TOT,Set.mem_ofPred_eq,Set.eq_univ_iff_forall,memW]

private def check (b : ℕ → ℕ → ℕ) (n j : ℕ) :=
  ∀ e < n+1, b e (n+j) ≠ 1 ∨
    H e n (n+j) = 1 ∧ V e n (n+j) < n+j

private theorem checkDec {b : ℕ → ℕ → ℕ} {d : ℕ} (hb : C03_04.computesTwo d A b) :
    turingLE {z | check b (fstT z) (sndT z)} A := by
  have hb' : functionReducible (fun z => b (fstT z) (sndT z)) A := by
    refine ⟨d,fun z => ?_⟩
    simpa only [(reconstruction z).1] using hb (fstT z) (sndT z)
  let n := fun z => fstT (fstT z)
  let s := fun z => n z + sndT (fstT z)
  have hn : Primrec n := fstT_pr.comp fstT_pr
  have hs : Primrec s := Primrec.nat_add.comp hn (sndT_pr.comp fstT_pr)
  have hr : functionReducible (fun z => b (sndT z) (s z)) A := by
    simpa using comp hb' (pr (pairT_pr.comp sndT_pr hs))
  have a := (sndT_pr.comp sndT_pr).pair ((hn.comp sndT_pr).pair (hs.comp sndT_pr))
  have hv := Primrec.nat_lt.comp (V_pr.comp a) (hs.comp sndT_pr)
  have hh := Primrec.eq.comp (H_pr.comp a) (Primrec.const 1)
  have hp := (Primrec.eq.comp fstT_pr (Primrec.const 1)).not.or (hh.and hv)
  unfold check
  refine allTest (P := fun z e => b e (fstT z + sndT z) ≠ 1 ∨ H e (fstT z) (fstT z + sndT z) = 1 ∧ V e (fstT z) (fstT z + sndT z) < fstT z + sndT z) (Primrec.nat_add.comp fstT_pr (.const 1)) ?_
  simpa only [Machine.left,Machine.right,id_eq,s,n] using
    test hp (joinF pairT_pr hr (pr Primrec.id))

private def runs (e n t : ℕ) := ∀ i < n+1, H e i t = 1

private theorem runsDec {e n t : ℕ → ℕ} (he : Primrec e) (hn : Primrec n)
    (ht : functionReducible t A) : turingLE {z | runs (e z) (n z) (t z)} A := by
  refine allTest (P := fun z i => H (e z) i (t z) = 1)
    (Primrec.nat_add.comp hn (.const 1)) ?_
  have hp := Primrec.eq.comp (H_pr.comp ((he.comp (fstT_pr.comp fstT_pr)).pair ((sndT_pr.comp fstT_pr).pair sndT_pr))) (Primrec.const 1)
  simpa only [Machine.left,Machine.right,id_eq] using
    test hp (joinF pairT_pr (pr Primrec.id) (comp ht (pr fstT_pr)))

private theorem runtime {e : ℕ} (h : e ∈ TOT) :
    ∃ f, Computable f ∧ ∀ n, runs e n (f n) := by
  have hex (n : ℕ) : ∃ t, runs e n t := by
    have aux (i : ℕ) (_ : i < n+1) : ∃ N, ∀ s ≥ N, H e i s = 1 := by
      obtain ⟨t,ht⟩ := (total e).mp h i
      exact ⟨t,fun s hs => (stable e i t s hs ht).1⟩
    obtain ⟨t,ht⟩ := together (P := fun i s => H e i s = 1) (n+1) aux
    exact ⟨t,ht t le_rfl⟩
  obtain ⟨f,⟨k,hk⟩,hf⟩ := findStage (P := runs e)
    (runsDec (.const e) fstT_pr (pr (X := ∅) sndT_pr)) hex
  exact ⟨f,(emptyEval.comp (.const k) .id).of_eq_tot hk,hf⟩

private theorem checkExists {b : ℕ → ℕ → ℕ}
    (hb : C03_04.converges b (characteristic TOT)) (n : ℕ) : ∃ j, check b n j := by
  have aux (e : ℕ) (_ : e < n+1) : ∃ N, ∀ s ≥ N,
      b e s ≠ 1 ∨ H e n s = 1 ∧ V e n s < s := by
    obtain ⟨k,hk⟩ := hb e
    by_cases h : e ∈ TOT
    · obtain ⟨t,ht⟩ := (total e).mp h n
      refine ⟨max t (V e n t + 1),fun s hs => Or.inr ?_⟩
      obtain ⟨u,v⟩ := stable e n t s (le_of_max_le_left hs) ht
      exact ⟨u,by rw [v]; exact le_of_max_le_right hs⟩
    · exact ⟨k,fun s hs => Or.inl fun a => h ((charOne TOT e).mp ((hk s hs).symm.trans a))⟩
  obtain ⟨m,hm⟩ := together (P := fun e s =>
    b e s ≠ 1 ∨ H e n s = 1 ∧ V e n s < s) (n+1) aux
  exact ⟨m,hm (n+m) (by omega)⟩

theorem martinDomination : Expected.martinDomination := by
  intro A
  obtain ⟨forward,back⟩ := MartinDegree.totalityDegree
  constructor
  · intro high
    obtain ⟨b,⟨d,hb⟩,lim⟩ := (C03_04.limitLemma.1 A (characteristic TOT)).mp
      (forward.trans high)
    obtain ⟨j,hj,ok⟩ := findStage (P := check b) (checkDec hb) (checkExists lim)
    refine ⟨fun n => n + j n,joinF Primrec.nat_add (pr Primrec.id) hj,?_⟩
    intro f hf
    obtain ⟨e,he⟩ := C01_06.acceptable.1 _ hf.partrec
    have ht : e ∈ TOT := by
      change Enumeration.W e = Set.univ
      rw [Set.eq_univ_iff_forall]
      intro x
      change (Register.phi e x).Dom
      rw [he]
      exact trivial
    obtain ⟨k,hk⟩ := lim e
    refine ⟨max e k,fun n hn => ?_⟩
    have one := (hk (n+j n) (by omega)).trans ((charOne TOT e).mpr ht)
    obtain ⟨hh,hv⟩ := (ok n e (by omega)).resolve_left (not_not.mpr one)
    have val := (memPhi e n _).mpr ⟨n+j n,hh,rfl⟩
    rw [he] at val
    exact (Part.mem_some_iff.mp val) ▸ hv
  · rintro ⟨d,hd,dom⟩
    apply back.trans
    apply (C03_04.limitLemma.1 A (characteristic TOT)).mpr
    let D := {z | runs (fstT z) (sndT z) (d (sndT z))}
    obtain ⟨k,hk⟩ := runsDec fstT_pr sndT_pr (comp hd (pr sndT_pr))
    refine ⟨fun e n => characteristic D (pairT e n),⟨k,fun e n => hk _⟩,?_⟩
    intro e
    by_cases h : e ∈ TOT
    · obtain ⟨f,hf,hr⟩ := runtime h
      obtain ⟨N,hN⟩ := dom f hf
      refine ⟨N,fun n hn => ?_⟩
      have a : pairT e n ∈ D := by
        simp only [D,Set.mem_ofPred_eq,Machine.left,Machine.right]
        exact fun i hi => (stable e i _ _ (hN n hn).le (hr n i hi)).1
      simp [characteristic,bit,h,a]
    · have bad := h
      rw [total] at h
      simp only [not_forall, not_exists] at h
      obtain ⟨i,hi⟩ := h
      refine ⟨i,fun n hn => ?_⟩
      have a : pairT e n ∉ D := by
        simp only [D,Set.mem_ofPred_eq,Machine.left,Machine.right]
        exact fun r => hi (d n) (r i (by omega))
      simp [characteristic,bit,bad,a]

end
end PC2D1.FND05.D01_04
