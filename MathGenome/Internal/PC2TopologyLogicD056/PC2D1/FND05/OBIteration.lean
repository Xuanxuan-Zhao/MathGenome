import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBIteration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

namespace PC2D1.FND05.OracleBlocks
open FND04 PairData Pair
noncomputable section

private theorem leftCode (a b : ℕ) : fstT (pairT a b) = a := (projections a b).1
private theorem rightCode (a b : ℕ) : sndT (pairT a b) = b := (projections a b).2
attribute [local simp] leftCode rightCode

private theorem pre {f : Family} (hf : Generated f) {u : ℕ → ℕ} (hu : Primrec u) :
    Generated (fun X x => f X (u x)) := by
  simpa only [Part.bind_some] using (Generated.pr u hu).bind hf

private theorem post {f : Family} (hf : Generated f) {u : ℕ → ℕ} (hu : Primrec u) :
    Generated (fun X x => (f X x).map u) := by
  simpa only [Part.bind_some_eq_map] using hf.bind (.pr u hu)

private theorem withInput {f : Family} (hf : Generated f) {u : ℕ → ℕ → ℕ}
    (hu : Primrec₂ u) : Generated (fun X x => (f X x).map (u x)) := by
  simpa only [id_eq, Part.bind_some, Part.map_map, Function.comp_def, leftCode, rightCode] using
    post ((Generated.pr id Primrec.id).pair hf) (hu.comp fstT_pr sndT_pr)

private def decode (z : ℕ) : ℕ ⊕ ℕ :=
  if fstT z = 0 then .inl (sndT z) else .inr (sndT z)

private theorem simulate (f g : ℕ → Part (ℕ ⊕ ℕ))
    (e : ∀ x, g (x+1) = (f x).map (Sum.map Nat.succ Nat.succ)) (x : ℕ) :
    PFun.fix g (x+1) = (PFun.fix f x).map Nat.succ := by
  apply Part.ext
  intro y
  rw [Part.mem_map_iff]
  constructor
  · intro h
    refine PFun.fixInduction' (C := fun a => ∀ t, a = t+1 →
      ∃ b ∈ PFun.fix f t, b.succ = y) h ?_ ?_ x rfl
    · rintro a ha t rfl
      rw [e, Part.mem_map_iff] at ha
      obtain ⟨b,hb,eq⟩ := ha
      cases b with
      | inl b => exact ⟨b,PFun.fix_stop hb, Sum.inl.inj eq⟩
      | inr b => cases eq
    · rintro a c _ ha ih t rfl
      rw [e, Part.mem_map_iff] at ha
      obtain ⟨b,hb,eq⟩ := ha
      cases b with
      | inl b => cases eq
      | inr b =>
        rw [PFun.fix_fwd_eq hb]
        exact ih b (Sum.inr.inj eq).symm
  · rintro ⟨b,hb,rfl⟩
    refine PFun.fixInduction' (C := fun a => b.succ ∈ PFun.fix g (a+1)) hb ?_ ?_
    · intro a ha
      apply PFun.fix_stop
      rw [e]
      exact Part.mem_map _ ha
    · intro a c _ ha ih
      apply PFun.mem_fix_iff.mpr
      exact .inr ⟨c+1, by rw [e]; exact Part.mem_map _ ha, ih⟩


-- Zero bypasses the computation. Successors carry both inputs and outputs.
private theorem guarded {f : Family} (hf : Generated f) :
    ∃ k : Family, Generated k ∧ (∀ X, k X 0 = Part.some 0) ∧
      ∀ X x, k X (x+1) = (f X x).map Nat.succ := by
  induction hf with
  | pr f hf =>
    exact ⟨_, Generated.pr (fun x => if x = 0 then 0 else (f x.pred).succ)
      (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 0)
        (.comp Primrec.succ (hf.comp .pred))), fun _ => rfl, by simp⟩
  | ask =>
    have hp : Primrec₂ (fun x y : ℕ => if x = 0 then 0 else y.succ) :=
      (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const 0) (Primrec.succ.comp .snd)).to₂
    exact ⟨_, withInput (pre .ask Primrec.pred) hp, fun _ => rfl, by simp⟩
  | bind _ _ ih ik =>
    obtain ⟨f,hf,f0,fs⟩ := ih
    obtain ⟨g,hg,g0,gs⟩ := ik
    exact ⟨_, hf.bind hg, by simp [f0,g0], by simp [fs,Part.bind_map,gs,Part.map_bind]⟩
  | pair _ _ ih ik =>
    obtain ⟨f,hf,f0,fs⟩ := ih
    obtain ⟨g,hg,g0,gs⟩ := ik
    have hp : Primrec (fun z => if fstT z = 0 then 0 else
        (pairT (fstT z).pred (sndT z).pred).succ) :=
      Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) (.const 0)
        (Primrec.succ.comp (pairT_pr.comp (Primrec.pred.comp fstT_pr) (Primrec.pred.comp sndT_pr)))
    exact ⟨_, post (hf.pair hg) hp, by simp [f0,g0],
      by simp [fs,gs,Part.bind_map,Part.map_bind,Part.map_map,Function.comp_def]⟩
  | @loop f _ ih =>
    obtain ⟨k,hk,k0,ks⟩ := ih
    let u := fun z : ℕ => if z = 0 then pairT 0 0 else
      pairT (fstT z.pred) (sndT z.pred).succ
    have hu : Primrec u := Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const _)
      (pairT_pr.comp (fstT_pr.comp .pred) (Primrec.succ.comp (sndT_pr.comp .pred)))
    refine ⟨_, (post hk hu).loop, ?_, ?_⟩
    · intro X
      apply Part.eq_some_iff.mpr
      apply PFun.fix_stop
      simp [k0,u]
    · intro X x
      apply simulate (fun a => (f X a).map decode)
        (fun a => ((k X a).map u).map decode) _ x
      intro a
      rw [ks]
      simp only [Part.map_map,Function.comp_def]
      congr 1
      funext z
      simp [u,decode]
      split <;> rfl


private theorem loopEq (f : Family) (X : Set ℕ) (a : ℕ) :
    loopF f X a = (f X a).bind fun z =>
      if fstT z = 0 then Part.some (sndT z) else loopF f X (sndT z) := by
  apply Part.ext
  intro y
  unfold loopF
  erw [PFun.mem_fix_iff, Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro (⟨z,h,e⟩ | ⟨b,h,hb⟩)
    · refine ⟨z,h,?_⟩
      split at e <;> simp_all
    · obtain ⟨z,hz,e⟩ := Part.mem_map_iff _ |>.mp h
      refine ⟨z,hz,?_⟩
      split at e <;> simp_all
  · rintro ⟨z,h,hz⟩
    split at hz
    next he => exact .inl ⟨z,h,by simp_all⟩
    next he => exact .inr ⟨_,(Part.mem_map_iff _).mpr ⟨z,h,by simp [he]⟩,hz⟩

private def state (n x i v : ℕ) := pairT n (pairT x (pairT i v))

private def input (a : ℕ) := if fstT a = 0 then 0 else (sndT a).succ

private def update (a w : ℕ) :=
  if fstT a = 0 then pairT 0 (sndT (sndT (sndT a))) else
    pairT 1 (state (fstT a).pred (fstT (sndT a)) (fstT (sndT (sndT a))).succ w.pred)

private theorem inputPR : Primrec input :=
  Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) (.const 0) (Primrec.succ.comp sndT_pr)

private theorem updatePR : Primrec₂ update := by
  have a := fstT_pr.comp (@Primrec.fst ℕ ℕ _ _)
  have b := sndT_pr.comp (@Primrec.fst ℕ ℕ _ _)
  have c := sndT_pr.comp b
  exact (Primrec.ite (Primrec.eq.comp a (.const 0))
    (pairT_pr.comp (.const 0) (sndT_pr.comp c))
    (pairT_pr.comp (.const 1) (pairT_pr.comp (Primrec.pred.comp a)
      (pairT_pr.comp (fstT_pr.comp b) (pairT_pr.comp
        (Primrec.succ.comp (fstT_pr.comp c)) (Primrec.pred.comp .snd)))))).to₂

theorem generatedIteration : IterationSpec.recursion := by
  intro g h hg hh
  obtain ⟨k,hk,k0,ks⟩ := guarded hh
  let body : Family := fun X a => (k X (input a)).map (update a)
  have hb : Generated body := withInput (pre hk inputPR) updatePR
  have inv (X x n i) :
      (iteration g h X x i).bind (fun v => loopF body X (state n x i v)) =
        iteration g h X x (i+n) := by
    induction n generalizing i with
    | zero =>
      have stop (v) : loopF body X (state 0 x i v) = Part.some v := by
        rw [loopEq]
        simp [body,input,state,update,k0]
      simp [stop]
    | succ n ih =>
      have step (v) : loopF body X (state (n+1) x i v) =
          (h X (pairT x (pairT i v))).bind fun w =>
            loopF body X (state n x (i+1) w) := by
        rw [loopEq]
        simp [body,input,state,update,ks,Part.bind_map]
      rw [show i+n.succ = i.succ+n by omega, ← ih i.succ, iteration, Part.bind_assoc]
      simp only [step]
  have initPR : Primrec₂ (fun z v => state (sndT z) (fstT z) 0 v) :=
    (pairT_pr.comp (sndT_pr.comp .fst) (pairT_pr.comp (fstT_pr.comp .fst)
      (pairT_pr.comp (.const 0) .snd))).to₂
  have hi := (withInput (pre hg fstT_pr) initPR).bind hb.loop
  convert hi using 1
  funext X z
  simpa only [iteration, Nat.zero_add, Part.bind_map] using
    (inv X (fstT z) (sndT z) 0).symm


private def testStep (a v : ℕ) :=
  if v = 0 then pairT 0 (sndT a) else pairT 1 (pairT (fstT a) (sndT a).succ)

private theorem testPR : Primrec₂ testStep :=
  (Primrec.ite (Primrec.eq.comp .snd (.const 0))
    (pairT_pr.comp (.const 0) (sndT_pr.comp .fst))
    (pairT_pr.comp (.const 1) (pairT_pr.comp (fstT_pr.comp .fst)
      (Primrec.succ.comp (sndT_pr.comp .fst))))).to₂

private theorem findEq (g : Family) (X : Set ℕ) (x : ℕ) :
    loopF (fun Y a => (g Y a).map (testStep a)) X (pairT x 0) = search g X x := by
  let f := fun a => ((g X a).map (testStep a)).map decode
  let p := fun i => (g X (pairT x i)).map (fun v => decide (v = 0))
  have ret (i y : ℕ) : Sum.inl y ∈ f (pairT x i) ↔
      i = y ∧ true ∈ p i := by
    simp only [f,p,Part.map_map,Part.mem_map_iff,Function.comp_apply]
    constructor
    · rintro ⟨v,hv,e⟩
      by_cases h : v = 0
      · exact ⟨by simpa [decode,testStep,h] using e, v,hv,by simp [h]⟩
      · simp [decode,testStep,h] at e
    · rintro ⟨rfl,v,hv,e⟩
      simp at e
      exact ⟨v,hv,by simp [decode,testStep,e]⟩
  have nextStep (i a : ℕ) : Sum.inr a ∈ f (pairT x i) ↔
      pairT x (i+1) = a ∧ false ∈ p i := by
    simp only [f,p,Part.map_map,Part.mem_map_iff,Function.comp_apply]
    constructor
    · rintro ⟨v,hv,e⟩
      by_cases h : v = 0
      · simp [decode,testStep,h] at e
      · exact ⟨by simpa [decode,testStep,h] using e, v,hv,by simp [h]⟩
    · rintro ⟨rfl,v,hv,e⟩
      simp at e
      exact ⟨v,hv,by simp [decode,testStep,e]⟩
  change PFun.fix f (pairT x 0) = Nat.rfind p
  apply Part.ext
  intro y
  constructor
  · intro hy
    refine PFun.fixInduction' (C := fun a => ∀ i, a = pairT x i →
      (∀ m < i, false ∈ p m) → y ∈ Nat.rfind p) hy ?_ ?_ 0 rfl (by simp)
    · rintro a ha i rfl prev
      obtain ⟨rfl,h⟩ := (ret _ _).mp ha
      exact Nat.mem_rfind.mpr ⟨h,fun {m} => prev m⟩
    · rintro a b _ ha ih i rfl prev
      obtain ⟨e,h⟩ := (nextStep _ _).mp ha
      apply ih (i+1) e.symm
      intro m hm
      by_cases he : m = i
      · exact he.symm ▸ h
      · exact prev m (by omega)
  · intro hy
    have back (i : ℕ) (hi : i ≤ y) : y ∈ PFun.fix f (pairT x i) := by
      induction hi using Nat.decreasingInduction with
      | self => exact PFun.fix_stop ((ret _ _).mpr ⟨rfl,Nat.rfind_spec hy⟩)
      | of_succ i hi ih =>
        exact PFun.mem_fix_iff.mpr (.inr ⟨_, (nextStep _ _).mpr
          ⟨rfl, Nat.rfind_min hy hi⟩, ih⟩)
    exact back 0 (Nat.zero_le _)

theorem generatedSearch : IterationSpec.minimization := by
  intro g hg
  have h := pre (withInput hg testPR).loop (pairT_pr.comp Primrec.id (.const 0))
  convert h using 1
  funext X x
  exact (findEq g X x).symm

end
end PC2D1.FND05.OracleBlocks
