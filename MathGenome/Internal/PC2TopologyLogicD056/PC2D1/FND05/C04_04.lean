import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C04_04
open FND04 PairData Pair StringCodes OracleBlocks FirstOrder Language
open private pre post withInput from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBIteration
noncomputable section
attribute [local simp] Machine.left Machine.right

private def entry (j y : ℕ) :=
  if j % 2 = 0 then pairT (j/2) y else pairT y (j/2)

private theorem entryPR : Primrec₂ entry := by
  have d : Primrec (fun p : ℕ × ℕ => p.1 / 2) := Primrec.nat_div.comp .fst (.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0))
    (pairT_pr.comp d .snd) (pairT_pr.comp .snd d)

-- z encodes ((e, initial tuple), (stage, current tuple)).
private def extend (z k : ℕ) :=
  cons (entry (fstT (sndT z)) (sndT k)) (sndT (sndT z))

private theorem extendPR : Primrec₂ extend :=
  cons_pr.comp (entryPR.comp (fstT_pr.comp (sndT_pr.comp .fst)) (sndT_pr.comp .snd))
    (sndT_pr.comp (sndT_pr.comp .fst))

private def check (w a : ℕ) := if a = extend (fstT w) (sndT w) + 1 then 0 else 1

private def trial : Family := fun X w =>
  (Oracle.phi (fstT (fstT (fstT w))) X (fstT (sndT w))).map (check w)

private def step : Family := fun X z => (OracleBlocks.search trial X z).map (extend z)
private def start : Family := fun _ z => Part.some (sndT z)

private theorem stepGen : Generated step := by
  have h : Primrec₂ check := Primrec.ite (Primrec.eq.comp .snd
    (Primrec.succ.comp (extendPR.comp (fstT_pr.comp .fst) (sndT_pr.comp .fst))))
    (.const 0) (.const 1)
  have ht : Generated trial := by
    have r := pre generatedInterpreter (pairT_pr.comp
      (fstT_pr.comp (fstT_pr.comp fstT_pr)) (fstT_pr.comp sndT_pr))
    simpa only [trial, Machine.left, Machine.right] using! withInput r h
  exact withInput (generatedSearch _ ht) extendPR

private def output : Family := fun X w =>
  (iteration start step X (fstT w) (2 * sndT w + 1)).map fun v => sndT (head v)

private theorem outputGen : Generated output := by
  have r := generatedIteration start step (.pr _ sndT_pr) stepGen
  have t := pre r (pairT_pr.comp fstT_pr (Primrec.succ.comp
    (Primrec.nat_mul.comp (.const 2) sndT_pr)))
  simpa only [output, Machine.left, Machine.right] using! post t (sndT_pr.comp head_pr)

universe u v
variable {L : Language.{u,v}} {B A : L.Structure ℕ} {D : Set (List ℕ)}
  {X : Set ℕ} {e : ℕ} {p : List ℕ}

private theorem advance (he : Oracle.enumerates e X (code '' D)) (hs : system B A D)
    (hp : p ∈ D) (b j : ℕ) :
    ∃ y, entry j y :: p ∈ D ∧
      step X (pairT (pairT e b) (pairT j (code p))) = Part.some (code (entry j y :: p)) := by
  obtain ⟨f,hf,hr⟩ := he
  let z := pairT (pairT e b) (pairT j (code p))
  have test (k : ℕ) : trial X (pairT z k) =
      Part.some (if f (fstT k) = code (entry j (sndT k) :: p) + 1 then 0 else 1) := by
    simp [trial,check,extend,z,code,Part.eq_some_iff.mpr (hf (fstT k))]
    split <;> simp_all only [↓reduceIte, ne_eq]
  have ex : ∃ y, entry j y :: p ∈ D := by
    unfold entry
    split_ifs
    · exact (hs p hp).2.1 _
    · exact (hs p hp).2.2 _
  obtain ⟨y,hy⟩ := ex
  obtain ⟨s,hs'⟩ := (hr _).mp ⟨_,hy,rfl⟩
  have dom : (OracleBlocks.search trial X z).Dom := by
    apply Nat.rfind_dom.mpr
    refine ⟨pairT s y, ?_, ?_⟩
    · simp [test,hs']
    · intro m _
      simp [test]
  obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp dom
  have h := Nat.rfind_spec hk
  rw [test] at h
  have eq : f (fstT k) = code (entry j (sndT k) :: p) + 1 := by
    by_contra ne
    simp [ne] at h
  obtain ⟨q,hq,hcode⟩ := (hr _).mpr ⟨_,eq⟩
  have heq := congrArg decode hcode
  simp only [decode_code] at heq
  refine ⟨sndT k, heq ▸ hq, ?_⟩
  change (OracleBlocks.search trial X z).map (extend z) = _
  rw [Part.eq_some_iff.mpr hk,Part.map_some]
  simp [extend,z,code]


private theorem build (he : Oracle.enumerates e X (code '' D)) (hs : system B A D)
    (hp : p ∈ D) :
    ∃ (q : ℕ → List ℕ) (y : ℕ → ℕ), q 0 = p ∧ (∀ j, q j ∈ D) ∧
      (∀ j, q (j+1) = entry j (y j) :: q j) ∧
      ∀ i, y (2*i) ∈ output X (pairT (pairT e (code p)) i) := by
  let a := pairT e (code p)
  have avail (j : ℕ) : ∃ l ∈ D, iteration start step X a j = Part.some (code l) := by
    induction j with
    | zero => exact ⟨p,hp,by simp [iteration,start,a]⟩
    | succ j ih =>
      obtain ⟨l,hl,eq⟩ := ih
      obtain ⟨y,hy,hy'⟩ := advance he hs hl (code p) j
      exact ⟨_,hy,by rw [iteration,eq,Part.bind_some]; exact hy'⟩
  choose q hq hiter using avail
  have next (j : ℕ) : ∃ y, q (j+1) = entry j y :: q j := by
    obtain ⟨y,_,hy⟩ := advance he hs (hq j) (code p) j
    have h := hiter (j+1)
    rw [iteration,hiter,Part.bind_some,show a = pairT e (code p) from rfl,hy] at h
    exact ⟨y,by simpa using congrArg decode (Part.some_injective h.symm)⟩
  choose y hy using next
  refine ⟨q,y,?_,hq,hy,?_⟩
  · have h := hiter 0
    simp [iteration,start,a] at h
    simpa using congrArg decode h.symm
  · intro i
    simp only [output,Machine.left,Machine.right]
    change y (2*i) ∈ (iteration start step X a (2*i+1)).map _
    rw [hiter,hy]
    simp [code,entry]


private theorem consistent (h : agrees B A p) {z w : ℕ} (hz : z ∈ p) (hw : w ∈ p) :
    fstT z = fstT w ↔ sndT z = sndT w := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  exact h _ (.equal (.var (.inl i)) (.var (.inl j)))

private theorem preserveFun {n : ℕ} (h : agrees B A p) (f : L.Functions n)
    (x : Fin n → ℕ) (g : ℕ → ℕ)
    (hx : ∀ i, pairT (x i) (g (x i)) ∈ p)
    (hv : pairT (B.funMap f x) (g (B.funMap f x)) ∈ p) :
    g (B.funMap f x) = A.funMap f (g ∘ x) := by
  choose k hk using fun i => List.mem_iff_get.mp (hx i)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
  have ht := h _ (.equal (.var (.inl j)) (.func f (fun i => .var (.inl (k i)))))
  change fstT (p.get j) = B.funMap f (fun i => fstT (p.get (k i))) ↔
    sndT (p.get j) = A.funMap f (fun i => sndT (p.get (k i))) at ht
  simp only [hj,hk,Machine.left,Machine.right] at ht
  exact ht.mp trivial

private theorem preserveRel {n : ℕ} (h : agrees B A p) (r : L.Relations n)
    (x : Fin n → ℕ) (g : ℕ → ℕ)
    (hx : ∀ i, pairT (x i) (g (x i)) ∈ p) :
    A.RelMap r (g ∘ x) ↔ B.RelMap r x := by
  choose k hk using fun i => List.mem_iff_get.mp (hx i)
  have ht := h _ (.rel r (fun i => .var (.inl (k i))))
  change B.RelMap r (fun i => fstT (p.get (k i))) ↔
    A.RelMap r (fun i => sndT (p.get (k i))) at ht
  simp only [hk,Machine.left,Machine.right] at ht
  exact ht.symm


theorem search : Expected.search.{u,v} := by
  obtain ⟨program,hprogram⟩ := outputGen.uniform
  refine ⟨program, ?_⟩
  intro L B A D e X p he hs hp
  obtain ⟨q,y,hzero,hq,hnext,hout⟩ := build he hs hp
  have ha (j : ℕ) := (hs _ (hq j)).1
  have keep {j k z : ℕ} (h : j ≤ k) (hz : z ∈ q j) : z ∈ q k := by
    induction h with
    | refl => exact hz
    | step _ ih => rw [hnext]; exact List.mem_cons_of_mem _ ih
  have same {j k z w : ℕ} (hz : z ∈ q j) (hw : w ∈ q k) :
      fstT z = fstT w ↔ sndT z = sndT w :=
    consistent (ha (max j k)) (keep (le_max_left _ _) hz) (keep (le_max_right _ _) hw)
  let g := fun i => y (2*i)
  let b := fun i => y (2*i+1)
  have forth (i : ℕ) : pairT i (g i) ∈ q (2*i+1) := by
    rw [hnext]
    apply List.mem_cons.mpr
    left
    simp [entry,g]
  have back (i : ℕ) : pairT (b i) i ∈ q (2*i+1+1) := by
    rw [hnext]
    apply List.mem_cons.mpr
    left
    unfold entry b
    rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]
  have graph {j z : ℕ} (hz : z ∈ q j) : g (fstT z) = sndT z := by
    simpa using same (forth (fstT z)) hz
  have left (i : ℕ) : b (g i) = i := by
    simpa using same (back (g i)) (forth i)
  have right (i : ℕ) : g (b i) = i := by
    simpa using graph (back i)
  let t : ℕ ≃ ℕ := ⟨g,b,left,right⟩
  have finite {n : ℕ} (x : Fin n → ℕ) (v : ℕ) :
      ∃ j, pairT v (g v) ∈ q j ∧ ∀ i, pairT (x i) (g (x i)) ∈ q j := by
    let bound := Finset.univ.sup (fun i => 2*x i+1)
    refine ⟨max (2*v+1) bound, keep (le_max_left _ _) (forth v), fun i =>
      keep (le_trans ?_ (le_max_right _ _)) (forth (x i))⟩
    exact Finset.le_sup (f := fun i => 2*x i+1) (Finset.mem_univ i)
  refine ⟨@Language.Equiv.mk L ℕ ℕ B A t ?_ ?_, ?_, ?_⟩
  · intro n f x
    obtain ⟨j,hv,hx⟩ := finite x (B.funMap f x)
    exact preserveFun (ha j) f x g hx hv
  · intro n r x
    obtain ⟨j,_,hx⟩ := finite x 0
    exact preserveRel (ha j) r x g hx
  · intro z hz
    exact graph (j := 0) (hzero.symm ▸ hz)
  · intro i
    rw [hprogram]
    exact hout i

end
end PC2D1.FND05.C04_04

