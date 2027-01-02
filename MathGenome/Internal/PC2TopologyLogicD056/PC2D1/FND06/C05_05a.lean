import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_05a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_11a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_05

namespace PC2D1.FND06.C05_05a
open FND05 SequenceTrees FND04.PairData FND04.Pair MetricNames
open Lightface C05_01 C05_02 FastCodes
open private small positive from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u
set_option maxHeartbeats 900000
variable {Y : Type u} [TopologicalSpace Y] (D : Presented.Data Y)
  {z : Base} {m r : ℕ}

theorem compact : Expected.compact.{u} := by
  rintro Y t ⟨M,rfl,H,a,ha⟩ c
  let _ := M
  let _ := H
  let D : Presented.Data Y := ⟨M,rfl,H,a,ha⟩
  apply isCompact_iff_totallyBounded_isComplete.mpr
  constructor
  · apply Metric.totallyBounded_iff.mpr
    intro ε he
    obtain ⟨n,hn⟩ := small he
    let l := StringCodes.decode (fstT (c n))
    refine ⟨a '' {i | i ∈ l}, l.finite_toSet.image a, ?_⟩
    intro y hy
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (show y ∈ net D n (fstT (c n)) from
      Set.mem_iInter.mp hy.1 n)
    exact Set.mem_iUnion₂.mpr ⟨a i,⟨i,hi,rfl⟩,Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp h).trans_lt hn)⟩
  · apply IsClosed.isComplete
    apply IsClosed.sdiff
    · apply isClosed_iInter
      intro n
      exact (StringCodes.decode (fstT (c n))).finite_toSet.isClosed_biUnion
        (fun _ _ => Metric.isClosed_closedBall)
    · exact isOpen_iUnion fun i => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem existsNet {Q : Set Y} (hc : IsCompact (closure Q)) (n : ℕ) :
    ∃ l, Q ⊆ net D n l := by
  rcases D with ⟨M,rfl,H,a,ha⟩
  let _ := M
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun i => Metric.ball (a i) (error n))
    (fun _ => Metric.isOpen_ball) (fun y _ => by
      obtain ⟨i,h⟩ := ha.exists_dist_lt y (positive n)
      exact Set.mem_iUnion.mpr ⟨i,h⟩)
  refine ⟨StringCodes.code s.toList,?_⟩
  intro y hy
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs (subset_closure hy))
  unfold net
  rw [StringCodes.decode_code]
  exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_toList.mpr hi,Metric.ball_subset_closedBall h⟩

def inNet (p : Baire) (n l : ℕ) :=
  ∃ i, i < StringCodes.length l ∧ ∀ k, close D (StringCodes.read l i) (p k) n k

theorem inNet_iff (x : Y) (n l : ℕ) :
    inNet D (Presented.canonical D x) n l ↔ x ∈ net D n l := by
  let _ := D.metric
  let p := Presented.canonical D x
  have h (k) : dist (D.centers (p k)) x < error k := (Presented.least D x).1 k
  have e (i) : (∀ k, close D i (p k) n k) ↔ x ∈ Metric.closedBall (D.centers i) (error n) := by
    rw [Metric.mem_closedBall,dist_comm]
    unfold close
    constructor
    · intro g
      by_contra! bad
      obtain ⟨k,hk⟩ := small (half_pos (sub_pos.mpr bad))
      linarith [g k,h k,dist_triangle (D.centers i) (D.centers (p k)) x]
    · intro g k
      linarith [h k,dist_triangle (D.centers i) x (D.centers (p k)),dist_comm x (D.centers (p k))]
  change (∃ i, i < StringCodes.length l ∧ ∀ k, close D (StringCodes.read l i) (p k) n k) ↔ _
  simp only [e,net,Set.mem_iUnion,StringCodes.decode,List.mem_map,List.mem_range]
  grind

theorem inNetA (h : Available z D) (j : Fin r) {f g : Args m r → ℕ}
    (u : N z f) (v : N z g) : A z (fun a => inNet D (a.2 j) (f a) (g a)) := by
  unfold inNet
  apply exA
  refine (relA Primrec.nat_lt hdHead ((up v).map StringCodes.length_pr)).and ?_
  apply allA
  exact closeA D h (up ((up v).bin hdHead StringCodes.read_pr))
    ((parts z _ _ j).atIndex hdHead) (up (up u)) hdHead

theorem hit (x : Y) (i : ℕ) :
    hitBall D .canon (Presented.canonical D x) i ↔ x ∈ @basic Y D.metric D.centers i := by
  have hx : Names D .canon (Presented.canonical D x) x := rfl
  exact hit_iff D (total hx) (fun _ _ s => (sound hx s).le) i

theorem membership : Expected.membership.{u} := by
  intro Y t z D h
  let P : Lightface.Relation 0 2 := fun _ x =>
    (∀ n, inNet D (x 1) n (fstT (x 0 n))) ∧
    ¬ ∃ i, sndT (x 0 i) = 1 ∧ hitBall D .canon (x 1) i
  refine ⟨P,?_,?_⟩
  · change A (m := 0) (r := 2) z (fun a => P a.1 a.2)
    unfold P
    have hc := (parts z 1 2 0).atIndex hdHead
    apply A.and
    · apply allA
      exact inNetA D h 1 hdHead hc.left
    · apply A.not
      apply exA
      exact (relA Primrec.eq hc.right (C.const _ 1)).and (hitA D h .canon 1 hdHead)
  · intro c y
    simp [P,K,inNet_iff,hit]

/-- Existential point quantification with the valid-name restriction built in. -/
theorem witness {Q : Set Y} (h : Available z D) (hq : Presented.Sigma11 z D Q)
    {P : Lightface.Relation m 1} (hp : Arithmetic z P) :
    Sigma11 (m := m) (r := 0) z (fun a _ => ∃ y ∈ Q, P a (one (Presented.canonical D y))) := by
  have t := mapSigma (m := m) (r := 1) ((sigmaImage h .canon Q).mp hq)
    (fun _ _ => Fin.elim0) (fun _ x => x) (C.const _ _)
    (combine (x := Prod.snd) (parts z m 1))
  apply FastCodes.sigmaEq (C05_01.projection z _ (C05_01.finite z _ _ t (sigmaArith hp)).1)
  intro a x
  have e (p : Baire) : Fin.cons p x = one p := by
    funext i
    fin_cases i <;> rfl
  simp only [e]
  constructor
  · rintro ⟨p,⟨y,hy,hp'⟩,g⟩
    refine ⟨y,hy,?_⟩
    rwa [show Presented.canonical D y = p from hp']
  · rintro ⟨y,hy,g⟩
    exact ⟨_,⟨y,hy,rfl⟩,g⟩

def listRel (f : Baire) : Lightface.Relation 2 0 := fun a _ => f (a 1) = a 0

theorem lists {Q : Set Y} (h : Available z D) (hq : Presented.Sigma11 z D Q)
    (hc : IsCompact (closure Q)) :
    ∃ f, Delta11 z (listRel f) ∧ ∀ n, Q ⊆ net D n (f n) := by
  let P := fun n l => Q ⊆ net D n l
  have p : D03_05.PiOn z (fun n => one n) (fun _ => (Fin.elim0 : Reals 0)) P := by
    have t : A (m := 2) (r := 1) z (fun a => ¬ inNet D (a.2 0) (a.1 1) (a.1 0)) :=
      (inNetA D h 0 (up hdHead) hdHead).not
    refine ⟨_,witness D h hq (P := fun a x => ¬ inNet D (x 0) (a 1) (a 0)) t,?_⟩
    intro n l
    change (¬ Q ⊆ net D n l) ↔ ∃ y ∈ Q, ¬ inNet D (Presented.canonical D y) n l
    simp only [inNet_iff,Set.not_subset]
  obtain ⟨G,hneg,sub,uniq,pos⟩ := D03_05.selection z _ _ P p
  have tot : ∀ n, ∃ l, P n l := existsNet D hc
  choose f hf using fun n => (uniq n (tot n)).exists
  have eq (n l) : G n l ↔ f n = l :=
    ⟨fun g => (uniq n (tot n)).unique (hf n) g, fun e => e ▸ hf n⟩
  obtain ⟨S,hs,s⟩ := pos tot
  obtain ⟨T,ht,t⟩ := hneg
  have e (a : Numbers 2) : Fin.cons (a 0) (one (a 1)) = a := by
    funext i
    fin_cases i <;> rfl
  refine ⟨f,⟨FastCodes.sigmaEq hs ?_,FastCodes.sigmaEq ht ?_⟩,fun n => sub n _ (hf n)⟩
  · intro a x
    simpa only [listRel,e,show Fin.elim0 = x from funext fun i => Fin.elim0 i] using
      ((s (a 1) (a 0)).symm.trans (eq _ _))
  · intro a x
    simpa only [listRel,e,show Fin.elim0 = x from funext fun i => Fin.elim0 i] using
      ((t (a 1) (a 0)).symm.trans (not_congr (eq _ _)))

def single : Presented.Data Unit :=
  ⟨inferInstance,rfl,inferInstance,fun _ => (),fun x => subset_closure ⟨0,by cases x; rfl⟩⟩

theorem singleAvailable : Available z single := by
  right
  refine ⟨single.dense,fun _ => RationalCodes.code 0,Computable.const _,?_⟩
  intro i j n
  change |(RationalCodes.rat (RationalCodes.code 0) : ℝ) - dist () ()| ≤ error n
  simpa [RationalCodes.rat_code] using (positive n).le

theorem singleName : Presented.canonical single () = fun _ => 0 := by
  funext n
  apply Nat.eq_zero_of_le_zero
  apply (Presented.least single ()).2
  change dist () () < error n
  simpa using positive n

theorem singleIndex {J : Set (Unit × ℕ)}
    (h : D03_11a.IndexSigma z (Presented.canonical single) J) :
    Sigma11 z (integers {i | ((),i) ∈ J}) := by
  obtain ⟨T,ht,t⟩ := h
  have u := mapSigma (m := 1) (r := 0) ht (fun a _ => one (a 0))
    (fun _ _ => one (fun _ => 0)) (by simp only [oneNum]; exact hdHead)
    (by apply combine; intro j; exact C.const _ 0)
  apply FastCodes.sigmaEq u
  intro a x
  have e := (t () (a 0)).symm
  rw [singleName] at e
  exact e

theorem holes {Q B : Set Y} (h : Available z D) (hq : Presented.Sigma11 z D Q)
    (hb : Presented.Pi11 z D B) (hs : closure Q ⊆ B) :
    ∃ J : Set ℕ, Delta11 z (integers J) ∧
      (∀ i ∈ J, ∀ y ∈ Q, y ∉ @basic Y D.metric D.centers i) ∧
      ∀ y ∉ B, ∃ i ∈ J, y ∈ @basic Y D.metric D.centers i := by
  classical
  let V := @basic Y D.metric D.centers
  let U : Set (Unit × Y) := {p | p.2 ∉ B}
  let L : Set (Unit × ℕ) := {p | ∀ y ∈ Q, y ∉ V p.2}
  let R : Set (Unit × ℕ × Y) := {p | p.2.2 ∉ V p.2.1}
  obtain ⟨T,ht,t⟩ := hb
  have hu := mapSigma (m := 0) (r := 2) ht (fun _ _ => Fin.elim0) (fun _ x => one (x 1))
    (C.const _ _) (by apply combine; intro j; exact parts z 0 2 1)
  have hl : D03_11a.IndexSigma z (Presented.canonical single) Lᶜ := by
    have g := witness D h hq (m := 1) (P := fun a x => hitBall D .canon (x 0) (a 0))
      (hitA D h .canon 0 hdHead)
    refine ⟨_,mapSigma (m := 1) (r := 1) g (fun a _ => a) (fun _ _ => Fin.elim0)
      (C.input _) (combine fun i => Fin.elim0 i),?_⟩
    intro x e
    change (¬ ∀ y ∈ Q, y ∉ V e) ↔ ∃ y ∈ Q, hitBall D .canon (Presented.canonical D y) e
    simp [hit,V]
  have hr : Sigma11 (m := 1) (r := 2) z (fun a x => ¬ hitBall D .canon (x 1) (a 0)) :=
    sigmaArith (hitA D h .canon 1 hdHead).not
  have cov : D03_11a.Covers U L R := by
    intro x y hy
    have hn : y ∈ (closure Q)ᶜ := fun mem => hy (hs mem)
    have b : ∃ i, y ∈ V i ∧ V i ⊆ (closure Q)ᶜ := by
      unfold V
      rcases D with ⟨M,rfl,H,a,ha⟩
      let _ := M
      exact D02_01.basic_inside ha isClosed_closure.isOpen_compl hn
    obtain ⟨i,hi,sub⟩ := b
    exact ⟨i,fun w hw hwi => sub hwi (subset_closure hw),fun no => no hi⟩
  obtain ⟨J,sub,hj,hjc,cov'⟩ := D03_11a.effectiveShrink z single D singleAvailable h U L R
    ⟨_,hu,fun _ y => t y⟩ hl ⟨_,hr,fun _ i y => (not_congr (hit D y i)).symm⟩ cov
  refine ⟨{i | ((),i) ∈ J},⟨singleIndex hj,singleIndex hjc⟩,fun i hi => sub hi,?_⟩
  intro y hy
  obtain ⟨i,hi,g⟩ := cov' () y hy
  exact ⟨i,hi,not_not.mp g⟩

theorem graphHyper {c : Baire}
    (h : Sigma11 (m := 2) (r := 0) z (fun a _ => c (a 0) = a 1)) : Hyper z c := by
  refine ⟨h,?_⟩
  have t := mapSigma (m := 3) (r := 0) h
    (fun a _ => Fin.cons (a 1) (one (a 0))) (fun _ _ => Fin.elim0)
    (C.cons (a := fun a : Args 3 0 => one (a.1 0)) (up hdHead)
      (by simp only [oneNum]; exact hdHead)) (combine fun i => Fin.elim0 i)
  have ne : Sigma11 (m := 3) (r := 0) z (fun a _ => ¬ a 0 = a 2) :=
    sigmaArith (relA Primrec.eq hdHead (up (up hdHead))).not
  apply FastCodes.sigmaEq (sigmaNum (C05_01.finite z _ _ t ne).1).1
  intro a x
  change (∃ i, c (a 0) = i ∧ ¬ i = a 1) ↔ ¬ c (a 0) = a 1
  simp

open Classical in
theorem pack {f : Baire} {J : Set ℕ} (hf : Delta11 z (listRel f))
    (hj : Delta11 z (integers J)) :
    Hyper z (fun n => pairT (f n) (if n ∈ J then 1 else 0)) := by
  have l := mapSigma (m := 2) (r := 0) hf.1
    (fun a _ => Fin.cons (fstT (a 1)) (one (a 0))) (fun _ _ => Fin.elim0)
    (C.cons (a := fun a : Args 2 0 => one (a.1 0)) (up hdHead).left
      (by simp only [oneNum]; exact hdHead)) (combine fun i => Fin.elim0 i)
  have j := mapSigma (m := 2) (r := 0) hj.1 (fun a _ => one (a 0)) (fun _ _ => Fin.elim0)
    (by simp only [oneNum]; exact hdHead) (combine fun i => Fin.elim0 i)
  have k := mapSigma (m := 2) (r := 0) hj.2 (fun a _ => one (a 0)) (fun _ _ => Fin.elim0)
    (by simp only [oneNum]; exact hdHead) (combine fun i => Fin.elim0 i)
  have bit (i : ℕ) : Sigma11 (m := 2) (r := 0) z (fun a _ => sndT (a 1) = i) :=
    sigmaArith (relA Primrec.eq (up hdHead).right (C.const _ i))
  have b := (C05_01.finite z _ _ (C05_01.finite z _ _ j (bit 1)).1
    (C05_01.finite z _ _ k (bit 0)).1).2
  apply graphHyper
  apply FastCodes.sigmaEq (C05_01.finite z _ _ l b).1
  intro a x
  change f (a 0) = fstT (a 1) ∧ ((a 0 ∈ J ∧ sndT (a 1) = 1) ∨
    (a 0 ∉ J ∧ sndT (a 1) = 0)) ↔ pairT (f (a 0)) (if a 0 ∈ J then 1 else 0) = a 1
  generalize a 1 = v
  by_cases h : a 0 ∈ J
  · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨e,g⟩
      rw [e,← g,(reconstruction _).1]
    · rintro rfl
      simp
  · simp only [h, ite_false, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨e,g⟩
      rw [e,← g,(reconstruction _).1]
    · rintro rfl
      simp

theorem hull : Expected.hull.{u} := by
  classical
  intro Y t z D h Q B hq hb hc hs
  obtain ⟨f,hf,netQ⟩ := lists D h hq hc
  obtain ⟨J,hj,avoid,cover⟩ := holes D h hq hb.2 hs
  refine ⟨_,pack hf hj,?_,?_⟩
  · intro y hy
    simp only [K,(projections _ _).1,(projections _ _).2,Set.mem_sdiff,Set.mem_iInter,
      Set.mem_iUnion,Set.mem_ofPred_eq]
    refine ⟨fun n => netQ n hy,?_⟩
    rintro ⟨i,hi,g⟩
    exact avoid i (by simpa using hi) y hy g
  · intro y hy
    by_contra hn
    obtain ⟨i,hi,g⟩ := cover y hn
    exact hy.2 (Set.mem_iUnion₂.mpr ⟨i,by simp [hi,(projections _ _).2],g⟩)

end
end PC2D1.FND06.C05_05a
