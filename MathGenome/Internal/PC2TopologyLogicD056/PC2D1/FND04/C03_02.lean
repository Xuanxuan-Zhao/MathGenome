import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LeastGraph
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Graph
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_02
open Arithmetic HilbertSyntax PABase PACollect Graph Function FirstOrder.Language
open LeastGraph (E matrix instanceAt)
set_option maxHeartbeats 1500000

theorem partialGraph : Expected.partialGraph := LeastGraph.represent

variable {b : F} {ws : List Nat} {y t : Nat}
private def FreeBound (b : F) (ws : List Nat) (y t : Nat) :=
  y ≠ t ∧ t ∉ b.fv ∧ t ∉ ws

private theorem free (j : Nat) (hj : LeastGraph.fresh b ws y ≤ j) :
    FreeBound b ws y j := by
  have a (i : Nat) (h : i ∈ insert y (b.fv ∪ ws.toFinset)) : i < j :=
    Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (Finset.le_sup (f := id) h)) hj)
  exact ⟨(a y (by simp)).ne,fun h => (a j (by simp [h])).false,
    fun h => (a j (by simp [h])).false⟩

variable {M : Type} [(lang []).Structure M] [Nonempty M]

private theorem success (h : FreeBound b ws y t) (ρ : Nat → M) (u : M) :
    sat (update ρ t u) (E b ws y t) ↔ D (ρ y) u ∧ witnesses u b ws ρ := by
  change sat _ ((Arithmetic.le (v y) (v t)).conj (boundedBlock t ws b)) ↔ _
  rw [conjn,len,ev,ev,update_self,update_of_ne h.1,blockSat b ws t h.2.1 h.2.2]

private theorem independent (b : F) (ws : List Nat) (ρ : Nat → M) (u z : M)
    (h : t ∉ b.fv) (k : t ∉ ws) :
    witnesses u b ws (update ρ t z) ↔ witnesses u b ws ρ := by
  induction ws generalizing ρ with
  | nil => exact ignoreFresh b ρ h z
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at k
    simp only [witnesses,update_comm k.1,ih _ k.2]

theorem bridge : Expected.bridge := by
  intro b ws y _ hu
  apply validOf
  intro N ρ
  rw [equivSat]
  let t := LeastGraph.fresh b ws y
  have ht : FreeBound b ws y t := free t le_rfl
  have hn : FreeBound b ws y (t+1) := free _ (Nat.le_succ t)
  change sat ρ (.ex t (matrix b ws y t)) ↔ _
  rw [exn]
  constructor
  · rintro ⟨m,hm⟩
    exact forget ((success ht ρ m).mp ((conjn _ _ _).mp hm).1).2
  intro hg
  obtain ⟨u,hw⟩ := bound hg
  obtain ⟨z,hz,hy⟩ := upper u (ρ y)
  obtain ⟨i,hi⟩ := PACollect.fresh (insert t (E b ws y t).fv)
  simp only [Finset.mem_insert,not_or] at hi
  obtain ⟨m,hm,minimal⟩ := minimumWitness (E b ws y t) t i hi.2 (Ne.symm hi.1) ρ
    (fun u => D (ρ y) u ∧ witnesses u b ws ρ) (success ht ρ) z ⟨hy,enlarge hw hz⟩
  refine ⟨m,(conjn _ _ _).mpr ⟨(success ht ρ m).mpr hm,?_⟩⟩
  rw [allSat _ _ (by simp),Term.realize_var,update_self]
  intro a ha
  rw [allSat _ _ (by simp [hn.1]),Term.realize_var,update_self]
  intro d _ he
  change sat (update (update (update ρ t m) (t+1) a) y d) (E b ws y (t+1)) at he
  rw [update_comm hn.1.symm,success hn,update_self,update_comm ht.1.symm,
    independent b ws _ _ _ ht.2.1 ht.2.2] at he
  have hρ : sat (update ρ y (ρ y)) (exBlock ws b) := by simpa
  have eq := hu N N.pa.out ρ d (ρ y) (forget he.2) hρ
  rw [eq,update_eq_self] at he
  exact minimal a ha he

private theorem fvStrict (k x z : Nat) (h : k ∈ (lt (v x) (v z)).fv) :
    k = x ∨ k = z := by
  unfold lt Arithmetic.le at h
  rw [fvEx] at h
  simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,add,succ,v,Finset.mem_biUnion] at h
  grind

private theorem support (k : Nat) (h : k ∈ (LeastGraph.F b ws y).fv) (hy : k ≠ y) :
    k ∈ (exBlock ws b).fv := by
  have e (j : Nat) (hj : k ≠ j) (he : k ∈ (E b ws y j).fv) : k ∈ (exBlock ws b).fv := by
    rw [E,fvConj] at he
    exact fvBlock b ws j k hj (he.resolve_left fun l => hj ((fvLe k y j l).resolve_left hy))
  let t := LeastGraph.fresh b ws y
  change k ∈ (Formula.ex t (matrix b ws y t)).fv at h
  rw [fvEx,matrix,fvConj,fvAll,fvAll] at h
  rcases h with ⟨ht,h | ⟨hu,h | ⟨_,h | h⟩⟩⟩
  · exact e t ht h
  · exact False.elim (ht ((fvStrict k (t+1) t h).resolve_left hu))
  · exact False.elim (hu ((fvLe k y (t+1) h).resolve_left hy))
  · exact e (t+1) hu (by simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] using h)

variable {n k : Nat}
private theorem argsUpdate {α : Type} (a : Nat → α) (c : α) :
    args n (update a 0 c) = args n a := by
  funext i
  simp [args]

private theorem liftGraph (p : (Fin n → Nat) → Nat → Prop)
    (hd : Delta0 b) (hv : ∀ i ∈ (exBlock ws b).fv, i ≤ n)
    (hp : ∀ a, TrueInNat (exBlock ws b) a ↔ p (args n a) (a 0))
    (hu : ∀ x y z, p x y → p x z → y = z) :
    Represents n p (LeastGraph.F b ws 0) := by
  have e (a : Nat → Nat) (c : Nat) :
      TrueInNat (exBlock ws b) (update a 0 c) ↔ p (args n a) c := by
    rw [hp,argsUpdate,update_self]
  obtain ⟨hs,hg,hq⟩ := partialGraph b ws 0 hd
    (fun a c d hc hd => hu _ _ _ ((e a c).mp hc) ((e a d).mp hd))
  refine ⟨hs,?_,fun a => (hg a).trans (hp a),fun a c h => hq a c ((e a c).mpr h)⟩
  intro i hi
  by_cases h : i = 0
  · omega
  exact hv i (support i hi h)

private def bit (b : F) (ws : List Nat) : F :=
  let t := LeastGraph.fresh b ws 0
  .ex 0 (.ex t ((matrix b ws 0 t).conj (.equal (v 0) (numeral 1))))

private theorem bitSat (ρ : Nat → M) :
    sat ρ (bit b ws) ↔ sat (update ρ 0 ((numeral 1 : T).realize ρ)) (LeastGraph.F b ws 0) := by
  have h := (free (b := b) (ws := ws) (y := 0) _ le_rfl).1
  simp only [bit,LeastGraph.F,exn,conjn,eqn,ev,update_of_ne h,update_self,numeral,es,ez]
  constructor
  · rintro ⟨_,m,hm,rfl⟩
    exact ⟨m,hm⟩
  · rintro ⟨m,hm⟩
    exact ⟨_,m,hm,rfl⟩

open private N laws injN en prove stdN from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite
open private dm newFresh substAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LeastGraph

private theorem bitClosed (s : PRScheme n)
    (hg : Represents n (fun x y => y = s.eval x) (LeastGraph.F b ws 0))
    (a : Nat → Nat) (H : Hilbert.Models (Q []) M) (ρ : Nat → M) :
    sat ρ ((bit b ws).subst (numeral ∘ a)) ↔ s.eval (args n a) = 1 := by
  let c := s.eval (args n a)
  let g := LeastGraph.F b ws 0
  have h := Hilbert.sound (hg.2.2.2 a c rfl) M H ρ
  change ∀ x, sat (update ρ 0 x) (equivalent (g.subst (update (numeral ∘ a) 0 (v 0)))
    (.equal (v 0) (numeral c))) at h
  have e := (equivSat _ _ _).mp (h (N M 1))
  rw [eqn,ev,update_self,en] at e
  unfold sat
  rw [Hilbert.toSub,FOL.SubProof.sat]
  simp only [comp_apply,en]
  change sat (N M ∘ a) (bit b ws) ↔ _
  rw [bitSat,en,← show sat (update ρ 0 (N M 1)) (g.subst (update (numeral ∘ a) 0 (v 0))) ↔
      sat (update (N M ∘ a) 0 (N M 1)) g from by
        have hsub := substAt g (update ρ 0 (N M 1)) a 0
        rw [update_self] at hsub
        exact hsub,e]
  exact (injN (laws H)).eq_iff.trans eq_comm

private theorem bitDecides (s : PRScheme n) (hd : Delta0 b)
    (hg : Represents n (fun x y => y = s.eval x) (LeastGraph.F b ws 0)) :
    Decides n (fun x => s.eval x = 1) (bit b ws) := by
  let t := LeastGraph.fresh b ws 0
  refine ⟨⟨[0,t],_,both (dm hd (newFresh (ws := ws) (y := 0))) (.equal (v 0) (numeral 1)),rfl⟩,?_,?_,?_⟩
  · intro i hi
    unfold bit at hi
    dsimp only at hi
    rw [fvEx,fvEx,fvConj] at hi
    refine ⟨Nat.pos_of_ne_zero hi.1,hg.2.1 i ((fvEx _ _ _).mpr ⟨hi.2.1,?_⟩)⟩
    exact hi.2.2.resolve_right (by simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,v,numeral,
      succ,zero,hi.1])
  · intro a
    let := standard
    change sat a (bit b ws) ↔ _
    rw [bitSat,en,stdN]
    exact (hg.2.2.1 _).trans (by rw [argsUpdate,update_self]; exact eq_comm)
  · intro a
    constructor
    · intro h
      exact prove fun _ _ _ H ρ => (bitClosed s hg a H ρ).mpr h
    · intro h
      exact prove fun _ _ _ H ρ e => h ((bitClosed s hg a H ρ).mp e)

theorem primitive : Expected.primitive := by
  obtain ⟨G,c,h⟩ := familyExists
  refine ⟨G,equations c,eliminates c,?_⟩
  intro n s
  refine ⟨(h s).1,functional c s,?_⟩
  obtain ⟨ws,b,hd,e⟩ := (h s).1
  have hg := liftGraph (ws := ws) (fun x y => y = s.eval x) hd (e ▸ (h s).2)
    (by rw [← e]; exact standardCorrect c s) (fun _ _ _ a d => a.trans d.symm)
  have hb : valid (equivalent (LeastGraph.F b ws 0) (G s)) := by
    rw [e]
    apply bridge b ws 0 hd
    intro M st ne H ρ u w hu hw
    let L : Model := ⟨M,st,ne,⟨H⟩⟩
    have rel (a : L) (ha : sat (update ρ 0 a) (exBlock ws b)) :
        Rel L s (args n ρ) a := by
      rw [← e] at ha
      have r := (c s L (update ρ 0 a)).mp ha
      change Rel L s (args n (update ρ 0 a)) (update ρ 0 a 0) at r
      rwa [argsUpdate,update_self] at r
    exact (unique (N := L) s _).unique (rel u hu) (rel w hw)
  refine ⟨_,_,hg,hb,bitDecides s hd hg,?_⟩
  apply validOf
  intro L ρ
  rw [equivSat,bitSat,instn]
  exact (equivSat _ _ _).mp ((closure _).mp (Hilbert.sound hb L L.pa.out) _)

omit [Nonempty M] in
private theorem appendVals (x : Fin n → T) (w : Fin k → T) (ρ : Nat → M) :
    vals (Fin.append x w) ρ = Fin.append (vals x ρ) (vals w ρ) := by
  funext i
  cases i using Fin.addCases <;> simp [vals]

theorem certificates : Expected.certificates := by
  intro n k s hu
  let P := fun (L : Model) (ρ : Nat → L) (w : Fin k → L) =>
    Rel L s (Fin.append (Fin.snoc (args n ρ) (ρ 0)) w) ((numeral 1 : T).realize ρ)
  have dep (L : Model) (ρ : Nat → L) (i : Nat) (hi : i ∉ Finset.range (n+1))
      (u : L) (w : Fin k → L) : P L (update ρ i u) w ↔ P L ρ w := by
    rw [Finset.mem_range] at hi
    have a : args n (update ρ i u) = args n ρ := by
      funext j
      exact update_of_ne (by omega : j.val+1 ≠ i) _ _
    simp only [P,a,update_of_ne (by omega : 0 ≠ i),numeral,es,ez]
  have rep : Rep (fun L ρ => ∃ w, P L ρ w) := by
    apply bindVec (P := P) (Finset.range (n+1)) dep
    intro w
    have r := builds s (Fin.append (Fin.snoc (inputs n) (v 0)) w) (numeral 1)
    apply r.iff
    intro L ρ
    rw [appendVals,snocVals]
    rfl
  obtain ⟨g,⟨ws,b,hd,rfl⟩,hv,hg⟩ := normalRep (s := Finset.range (n+1))
    (fun L ρ i hi u => exists_congr (dep L ρ i hi u)) rep
  refine ⟨_,liftGraph _ hd (fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp (hv hi))) ?_ hu⟩
  intro a
  apply (hg std a).trans
  apply exists_congr
  intro w
  let x := Fin.append (Fin.snoc (args n a) (a 0)) w
  change Rel std s x (1 : Nat) ↔ s.eval x = 1
  exact ⟨fun h => (unique (N := std) s x).unique (standardRel s x) h,
    fun e => (congrArg (fun y : Nat => Rel std s x y) e).mp (standardRel s x)⟩

end PC2D1.FND04.C03_02
