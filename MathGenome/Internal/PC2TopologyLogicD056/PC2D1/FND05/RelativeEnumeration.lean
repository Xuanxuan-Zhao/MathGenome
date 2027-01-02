import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RelativeEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RelativeEnumeration
open Oracle OracleBlocks FND04 PairData Pair
open private checkGen checkRun complete sound from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OraclePrograms
noncomputable section

private theorem charOne (A : Set ℕ) (x : ℕ) : characteristic A x = 1 ↔ x ∈ A := by
  simp [characteristic,bit]

private theorem charZero (A : Set ℕ) (x : ℕ) : characteristic A x = 0 ↔ x ∉ A := by
  simp [characteristic,bit]

private theorem toRelation :
    ∃ k : ℕ → ℕ, Computable k ∧ ∀ e X, ∃ R,
      computes (k e) X (characteristic R) ∧ projection R = domain e X := by
  obtain ⟨d,hpr,hd⟩ := ((Generated.pr _ (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))).bind
    generatedInterpreter).uniform.parameters
  have pre (e X x i) : phi (d e) X (pairT x i) = phi e X x := by simp [hd]
  have pack := pairT_pr.comp (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))
    (sndT_pr.comp sndT_pr)
  have inv : Primrec (fun n : ℕ => if n = 0 then 1 else 0 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1) (.const 0)
  obtain ⟨k,hk,h⟩ := (((Generated.pr _ pack).bind checkGen).bind (.pr _ inv)).uniform.parameters
  refine ⟨fun e => k (d e), ?_, ?_⟩
  · exact (hk.comp hpr).to_comp
  intro e X
  let R : Set ℕ := {z | checkRun X (pairT (pairT (d e) (fstT z)) (sndT z)) = 0}
  refine ⟨R,?_,?_⟩
  · intro z
    rw [h]
    by_cases hz : z ∈ R
    · rw [(charOne _ _).mpr hz]
      simp [show checkRun X (pairT (pairT (d e) (fstT z)) (sndT z)) = 0 from hz]
    · rw [(charZero _ _).mpr hz]
      simp [show checkRun X (pairT (pairT (d e) (fstT z)) (sndT z)) ≠ 0 from hz]
  · ext x
    change (∃ j, pairT x j ∈ R) ↔ (phi e X x).Dom
    simp only [R,Set.mem_ofPred_eq,Machine.left,Machine.right]
    constructor
    · rintro ⟨j,hj⟩
      have hy := sound _ _ _ _ hj
      rw [pre] at hy
      exact Part.dom_iff_mem.mpr ⟨_,hy⟩
    · intro hx
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hx
      exact complete X (d e) x 0 y (by rw [pre]; exact hy)

private theorem filterIndex (v : ℕ) {p : ℕ → ℕ} (hp : Primrec p) :
    ∃ k : ℕ → ℕ, Computable k ∧ ∀ e X R, computes e X (characteristic R) →
      enumerates (k e) X {x | ∃ z, characteristic R z = v ∧ p z = x} := by
  have test : Primrec (fun u => if sndT u = v then p (fstT u) + 1 else 0) :=
    Primrec.ite (Primrec.eq.comp sndT_pr (.const v)) (Primrec.succ.comp (hp.comp fstT_pr)) (.const 0)
  obtain ⟨k,hk,h⟩ := (((Generated.pr _ sndT_pr).pair generatedInterpreter).bind
    (.pr _ test)).uniform.parameters
  refine ⟨k,hk.to_comp,?_⟩
  intro e X R hr
  refine ⟨fun z => if characteristic R z = v then p z + 1 else 0,?_,?_⟩
  · intro z
    simp [h,Part.eq_some_iff.mpr (hr z)]
  · intro x
    simp [ite_eq_iff]

private theorem fromRelation : ∃ k : ℕ → ℕ, Computable k ∧ ∀ e X R,
    computes e X (characteristic R) → enumerates (k e) X (projection R) := by
  obtain ⟨k,hk,h⟩ := filterIndex 1 fstT_pr
  refine ⟨k,hk,fun e X R hr => ?_⟩
  have eq : projection R = {x | ∃ z, characteristic R z = 1 ∧ fstT z = x} := by
    ext x
    simp only [projection,Set.mem_ofPred_eq,charOne]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨_,hj,Machine.left _ _⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨sndT z,by rw [(reconstruction z).1]; exact hz⟩
  rw [eq]
  exact h e X R hr

private def pick (e d n : ℕ) := if fstT n = 0 then e else d
private def answer (n : ℕ) : ℕ := if fstT n = 0 then 1 else 0
private def trial (e d : ℕ) (X : Set ℕ) (x n : ℕ) :=
  x + 1 ∈ phi (pick e d n) X (sndT n)

private theorem race :
    ∃ k : ℕ → ℕ → ℕ, Computable₂ k ∧ ∀ e d X f g,
    computes e X f → computes d X g → ∀ x,
    ((phi (k e d) X x).Dom ↔ ∃ n, trial e d X x n) ∧
    ∀ y ∈ phi (k e d) X x, ∃ n, trial e d X x n ∧ y = answer n := by
  -- Input to a trial is (((e,d),x),n).
  have ed := fstT_pr.comp fstT_pr
  have sel := Primrec.ite (Primrec.eq.comp (fstT_pr.comp sndT_pr) (.const 0))
    (fstT_pr.comp ed) (sndT_pr.comp ed)
  have read := (Generated.pr _ (pairT_pr.comp sel (sndT_pr.comp sndT_pr))).bind generatedInterpreter
  have cmp : Primrec (fun u => if fstT u + 1 = sndT u then (0 : ℕ) else 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.succ.comp fstT_pr) sndT_pr) (.const 0) (.const 1)
  have step := ((Generated.pr _ (sndT_pr.comp fstT_pr)).pair read).bind (.pr _ cmp)
  have out : Primrec answer :=
    Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) (.const 1) (.const 0)
  obtain ⟨k,hk,h⟩ := ((generatedSearch _ step).bind (.pr _ out)).uniform.parameters
  refine ⟨fun e d => k (pairT e d), (hk.comp₂ pairT_pr).to_comp,?_⟩
  intro e d X f g hf hg x
  let v := fun n => if fstT n = 0 then f (sndT n) else g (sndT n)
  have val (n) : phi (pick e d n) X (sndT n) = Part.some (v n) := by
    unfold pick v
    split
    · exact Part.eq_some_iff.mpr (hf _)
    · exact Part.eq_some_iff.mpr (hg _)
  have tr (n) : trial e d X x n ↔ x+1 = v n := by simp [trial,val]
  let p := fun n => Part.some (decide (x + 1 = v n))
  have eq : phi (k (pairT e d)) X x =
      (Nat.rfind p).bind (fun n => Part.some (answer n)) := by
    rw [h]
    unfold search
    congr 2
    funext n
    simp only [Machine.left,Machine.right,Part.bind_some]
    simp only [pick] at val
    rw [val]
    simp [p]
  rw [eq]
  have good {n} (hn : n ∈ Nat.rfind p) : trial e d X x n := by
    rw [tr]
    simpa [p] using (Nat.mem_rfind.mp hn).1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hd
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨n,hn,_⟩ := Part.mem_bind_iff.mp hy
    exact ⟨n,good hn⟩
  · rintro ⟨n,hn⟩
    have hd : (Nat.rfind p).Dom := Nat.rfind_dom.mpr
      ⟨n,by simp [p,(tr n).mp hn],fun {_} _ => trivial⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp hd
    exact Part.dom_iff_mem.mpr ⟨_,Part.mem_bind_iff.mpr ⟨m,hm,Part.mem_some _⟩⟩
  · intro y hy
    obtain ⟨m,hm,he⟩ := Part.mem_bind_iff.mp hy
    exact ⟨m,good hm,by simpa using he⟩

theorem conversions : Spec.conversions := by
  obtain ⟨k,hk,h⟩ := race
  refine ⟨⟨fun e => k e e,hk.comp .id .id,?_⟩,toRelation,fromRelation⟩
  rintro e X A ⟨f,hf,ha⟩
  ext x
  change (phi _ _ _).Dom ↔ _
  rw [(h e e X f f hf hf x).1,ha]
  simp only [trial,pick,ite_self,Part.eq_some_iff.mpr (hf _),Part.mem_some_iff]
  exact ⟨fun ⟨n,hn⟩ => ⟨_,hn.symm⟩,fun ⟨n,hn⟩ => ⟨pairT 0 n,by simp [hn]⟩⟩

theorem presentations : Spec.presentations := by
  obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩,⟨c,_,hc⟩⟩ := conversions
  intro A X
  have ab : enumerable A X → ∃ e, domain e X = A := by
    rintro ⟨e,he⟩
    exact ⟨_,ha e X A he⟩
  have bc : (∃ e, domain e X = A) → ∃ R, turingLE R X ∧ projection R = A := by
    rintro ⟨e,rfl⟩
    obtain ⟨R,hr,eq⟩ := hb e X
    exact ⟨R,⟨_,hr⟩,eq⟩
  have ca : (∃ R, turingLE R X ∧ projection R = A) → enumerable A X := by
    rintro ⟨R,⟨e,he⟩,rfl⟩
    exact ⟨_,hc e X R he⟩
  exact ⟨⟨ab,ca ∘ bc⟩,⟨bc ∘ ab,ca⟩⟩

theorem decisions : Spec.decisions := by
  obtain ⟨a,ca,ha⟩ := filterIndex 1 Primrec.id
  obtain ⟨b,cb,hb⟩ := filterIndex 0 Primrec.id
  have forward : ∀ e X A, computes e X (characteristic A) →
      enumerates (a e) X A ∧ enumerates (b e) X Aᶜ := by
    intro e X A he
    exact ⟨by simpa [charOne] using ha e X A he,
      by simpa [charZero,Set.compl_def] using hb e X A he⟩
  obtain ⟨k,hk,h⟩ := race
  have backward : ∀ e d X A, enumerates e X A → enumerates d X Aᶜ →
      computes (k e d) X (characteristic A) := by
    rintro e d X A ⟨f,hf,ha'⟩ ⟨g,hg,hb'⟩ x
    obtain ⟨dom,valid⟩ := h e d X f g hf hg x
    have hd : (phi (k e d) X x).Dom := by
      apply dom.mpr
      by_cases hx : x ∈ A
      · obtain ⟨s,hs⟩ := (ha' x).mp hx
        exact ⟨pairT 0 s,by simp [trial,pick,← hs,hf s]⟩
      · obtain ⟨s,hs⟩ := (hb' x).mp hx
        exact ⟨pairT 1 s,by simp [trial,pick,← hs,hg s]⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨n,hn,rfl⟩ := valid y hy
    have eq : characteristic A x = answer n := by
      unfold trial pick at hn
      unfold answer
      split
      · rename_i h0
        rw [ite_eq_left h0] at hn
        exact (charOne A x).mpr ((ha' x).mpr ⟨_,Part.mem_unique (hf _) hn⟩)
      · rename_i h0
        rw [ite_eq_right h0] at hn
        exact (charZero A x).mpr ((hb' x).mpr ⟨_,Part.mem_unique (hg _) hn⟩)
    rw [eq]
    exact hy
  refine ⟨⟨a,b,ca,cb,forward⟩,⟨k,hk,backward⟩,?_⟩
  intro A X
  constructor
  · rintro ⟨e,he⟩
    exact ⟨⟨_,(forward e X A he).1⟩,⟨_,(forward e X A he).2⟩⟩
  · rintro ⟨⟨e,he⟩,⟨d,hd⟩⟩
    exact ⟨_,backward e d X A he hd⟩

private theorem emptyEval : Partrec₂ (fun e x => phi e ∅ x) := by
  have neg : Primrec₂ (fun (_ : ℕ) => full ∅) := by
    have eq : full ∅ = fun _ => some false := by funext i; simp [full,bit]
    rw [eq]
    exact Primrec.const _
  let test := fun (p : ℕ × ℕ) (s : ℕ) => output (simulate p.1 (full ∅) p.2 s)
  have ht : Primrec₂ test := output_pr.comp
    ((Oracle.uniform _ neg).2.comp ((Primrec.fst.comp .fst).pair
      ((Primrec.const 0).pair ((Primrec.snd.comp .fst).pair .snd))))
  apply (Partrec.rfindOpt ht.to_comp).of_eq
  rintro ⟨e,x⟩
  apply Part.ext
  intro y
  have eq (s) : test (e,x) s = bounded e (full ∅) x s := (correspondence _ _ _ _).2
  have mono : ∀ {a m n}, m ≤ n → a ∈ test (e,x) m → a ∈ test (e,x) n := by
    intro a m n hmn hm
    rw [eq] at hm ⊢
    have hh := ((bounded_iff _ _ _ _ _).mp hm).1
    unfold bounded
    rw [frozen _ _ _ _ hh _ hmn]
    exact hm
  rw [Nat.rfindOpt_mono mono]
  simp only [eq,Option.mem_def,phi,mem_eval_iff]

theorem diagonal : Spec.diagonal := by
  obtain ⟨embedIndex,he,hemb⟩ := OraclePrograms.ordinary
  obtain ⟨k,hk,h⟩ := ((Generated.pr _ fstT_pr).bind generatedInterpreter).uniform.parameters
  let a := fun e x => k (pairT (embedIndex e) x)
  have ca : Computable₂ a := (hk.comp (pairT_pr.comp (he.comp .fst) .snd)).to_comp
  have ha (e x X z) : phi (a e x) X z = Register.phi e x := by
    simp only [a,h,Part.bind_some,Machine.left,Machine.right]
    exact (hemb e).2 _ _
  obtain ⟨b,cb,hb⟩ := EnumConversions.uniformIndex
    (f := fun p _ => phi (fstT p) ∅ (sndT p))
    (emptyEval.comp (fstT_pr.to_comp.comp .fst) (sndT_pr.to_comp.comp .fst))
  let c := fun e x => b (pairT e x)
  have cc : Computable₂ c := cb.comp₂ pairT_pr.to_comp
  have hc (e x z) : Register.phi (c e x) z = phi e ∅ x := by simp [c,hb]
  refine ⟨⟨a,ca,ha⟩,⟨c,cc,hc⟩,⟨fun e => a e e,ca.comp .id .id,?_⟩,
    ⟨fun e => c e e,cc.comp .id .id,?_⟩⟩
  · intro e
    change (Register.phi e e).Dom ↔ (phi (a e e) ∅ (a e e)).Dom
    rw [ha]
  · intro e
    change (phi e ∅ e).Dom ↔ (Register.phi (c e e) (c e e)).Dom
    rw [hc]

end
end PC2D1.FND05.RelativeEnumeration
