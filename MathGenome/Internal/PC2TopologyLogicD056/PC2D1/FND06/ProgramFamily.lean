import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProgramFamily
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.ProgramFamily
open FND05 Lightface SequenceTrees TreeNormalForm C05_01 FND04.PairData FND04.Pair
open OracleBlocks
open private synced packWitness push from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section

variable {m r : ℕ}

theorem treeTest (z : Base) (e : ℕ) (a : Numbers m) (x : Reals r) :
    U z e a x ↔ ∃ w, ∀ s, SequenceTrees.initial (inputs (oracle z) x w) s ∈
      synchronized r e (num a) := by
  unfold U
  simp only [TreeNormalForm.projection e]
  constructor
  · rintro ⟨y,W,C,h⟩
    exact ⟨packWitness y W C,(synced _ _ _ _ _ _ _).mpr h⟩
  · rintro ⟨w,h⟩
    let y := fun i => fstT (w i)
    let W := fun i => fstT (sndT (w i))
    let c := fun i => sndT (sndT (w i))
    have eq : packWitness y W c = w := by
      funext i
      unfold packWitness y W c
      rw [(reconstruction (sndT (w i))).1,(reconstruction (w i)).1]
    refine ⟨y,W,c,(synced _ _ _ _ _ _ _).mp ?_⟩
    rwa [eq]

theorem analyticSection (z : Base) (e : ℕ) : Sigma11 z (U (m := m) (r := r) z e) := by
  have eq : U (m := m) (r := r) z e =
      projects (C05_01.family z r (fun _ => e) num) := by
    funext a x
    exact propext ((treeTest z e a x).trans (projectEq z r (fun _ => e) num a x).symm)
  rw [eq]
  exact fromTree _ (recursive z r (.const e) (numPR m))

theorem universalFamily : Expected.universalFamily := by
  intro m r z
  obtain ⟨h,hp⟩ := universality.1 m r z
  have eq : family (m := m) (r := r) z = universal z := by
    funext a x
    exact propext (treeTest z (a 0) (Fin.tail a) x)
  rw [← eq] at h
  refine ⟨h,by simpa [Pi11] using h,?_⟩
  have repr (P : Lightface.Relation m r) :
      Sigma11 z P ↔ ∃ e, ∀ a x, P a x ↔ U z e a x := by
    constructor
    · intro hP
      obtain ⟨e,he⟩ := hp P hP
      exact ⟨e,by simpa [← eq,family] using he⟩
    · rintro ⟨e,he⟩
      rw [show P = U z e from funext fun a => funext fun x => propext (he a x)]
      exact analyticSection z e
  intro P
  refine ⟨repr P,?_⟩
  rw [Pi11,repr]
  exact exists_congr fun e => forall_congr' fun a => forall_congr' fun x =>
    (by tauto)

theorem presented : Expected.presented := by
  intro X t z D A
  have repr (B : Set X) : Presented.Sigma11 z D B ↔ ∃ e, B = sectionSet z D e := by
    constructor
    · rintro ⟨P,h,hP⟩
      obtain ⟨e,he⟩ := ((universalFamily 0 1 z).2.2 P).1.mp h
      exact ⟨e,Set.ext fun x => (hP x).trans (he _ _)⟩
    · rintro ⟨e,rfl⟩
      exact ⟨_,analyticSection z e,fun _ => Iff.rfl⟩
  refine ⟨repr A,(repr Aᶜ).trans ?_⟩
  exact exists_congr fun e => compl_eq_comm.trans eq_comm

theorem invariant : Expected.invariant := by
  intro m r z e d a x h
  unfold U accepts
  exact exists_congr fun y => exists_congr fun W => forall_congr' fun i => by
    rw [h y W i]

/-- Rebuild the numeric header, keeping the challenge separate. A singleton
header is represented by its only entry. -/
private def rearrange (q : ℕ) :=
  let p := fstT q
  let b := sndT (sndT p)
  let a := fstT (sndT q)
  pairT (fstT (sndT p)) (pairT (if fstT p = 0 then b else pairT b a) (sndT (sndT q)))

theorem specialization : Expected.specialization := by
  have b := sndT_pr.comp (sndT_pr.comp fstT_pr)
  have pr : Primrec rearrange :=
    pairT_pr.comp (fstT_pr.comp (sndT_pr.comp fstT_pr))
      (pairT_pr.comp (Primrec.ite (Primrec.eq.comp (fstT_pr.comp fstT_pr) (.const 0))
        b (pairT_pr.comp b (fstT_pr.comp sndT_pr))) (sndT_pr.comp sndT_pr))
  obtain ⟨k,hk,h⟩ := ((Generated.pr _ pr).bind generatedInterpreter).uniform.parameters
  let f := fun m e b => k (pairT m (pairT e b))
  refine ⟨f,hk.comp (pairT_pr.comp .fst (pairT_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))),?_⟩
  intro m e b
  have run (X : Set ℕ) (a : Numbers m) (i : ℕ) :
      Oracle.phi (f m e b) X (pairT (num a) i) =
      Oracle.phi e X (pairT (num (m := m+1) (Fin.cons b a)) i) := by
    unfold f
    rw [h]
    have header : num (m := m+1) (Fin.cons b a) = if m = 0 then b else pairT b (num a) := push a b
    rw [header]
    simp [rearrange]
  refine ⟨run,?_⟩
  intro r z a x
  unfold U accepts
  exact exists_congr fun y => exists_congr fun W => forall_congr' fun i => by
    rw [run]

end
end PC2D1.FND06.ProgramFamily
