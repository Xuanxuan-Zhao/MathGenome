import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PresentationDependence
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_08
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.PresentationDependence
open Arithmetic HilbertSyntax SyntaxCodes PABase PACollect PARecordExist Graph PARecCodes
  PAInst Function C03_03 C03_03.Uniform CertificateRules Graphs
open ProofCheck hiding node
open private mp from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
local instance : (lang []).Structure Nat := standard

private theorem common :
    ∃ (G : Family) (c : Parts), Graph.Correct G ∧ ProofCheck.Correct [] flags c ∧
      ∀ e, ∃ d, fixedChecker G c e d := by
  obtain ⟨G,gc,gs⟩ := familyExists
  obtain ⟨L⟩ := leavesExist [] flags
  obtain ⟨c,hc,cc⟩ := componentsExist L
  refine ⟨G,c,gc,cc,?_⟩
  intro e
  obtain ⟨ws,t,ht,eq⟩ := (gs (V c e)).1
  let data : ProofRep.Data := ⟨G,fun _ _ => c,fun _ _ => ws,fun _ _ => t⟩
  have cg {n} (v : PRScheme n) : Coded (G v) v.eval :=
    ⟨PRScheme.evalPR _,(gs v).1,(gs v).2,standardCorrect gc v,functional gc v⟩
  obtain ⟨d,h,_,extra,eg,_⟩ := verifiedData data gc cg [] (pres e) L hc cc ht eq
  exact ⟨d,h,eg,extra⟩

private theorem oneAxiom (k : Nat) :
    ∃ u, ∀ a e, tester u a e = 1 ↔ a = k ∧ e = 0 := by
  classical
  have h : Uniform.Real (fun M x =>
      if x 0 = lit k then (if x 1 = lit 0 then lit 1 else lit 0) else lit 0 : Fn 2) :=
    .cond (.proj 0) (.const k) (.cond (.proj 1) (.const 0) (.const 1) (.const 0)) (.const 0)
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun a e => ?_⟩
  unfold tester
  rw [Uniform.Real.stdEq hu]
  simp [pairArgs,litStd]
  grind

private def gateFn (v : PRScheme 2) : Fn 2 := by
  classical
  exact fun M x => if x 0 = lit b then meaning M v ![x 1,lit b] else lit 0

private theorem gateReal (v : PRScheme 2) : Uniform.Real (gateFn v) := by
  have r : Uniform.Real (fun M x => meaning M v ![x 1,lit b] : Fn 2) := by
    apply Uniform.Real.bin (fun M a b => meaning M v ![a,b]) _ (.proj 1) (.const b)
    refine ⟨v,fun M x => ?_⟩
    apply congrArg (meaning M v)
    funext i
    fin_cases i <;> rfl
  exact .cond (.proj 0) (.const b) r (.const 0)

private theorem stdGate (a k z : Nat) [Decidable ((a : std.carrier) = lit (M := std) k)] :
    (if (a : std.carrier) = lit (M := std) k then z else 0) = if a = k then z else 0 := by
  have eq : (lit (M := std) k : Nat) = k := litStd k
  by_cases h : a = k
  · rw [ite_eq_left (show (a : std.carrier) = lit (M := std) k from h.trans eq.symm),ite_eq_left h]
  · rw [ite_eq_right (show (a : std.carrier) ≠ lit (M := std) k from fun f => h (f.trans eq)),ite_eq_right h]

private theorem gateStd {v s : PRScheme 2}
    (hs : ∀ M : Model, ∀ x, meaning M s x = gateFn v M x) (a e : Nat) :
    tester s a e = if a = b then tester v e b else 0 := by
  unfold tester
  rw [Uniform.Real.stdEq hs]
  have h := (relMeaning std v (pairArgs e b) _).mp (standardRel v (pairArgs e b))
  simp only [gateFn,pairArgs,Matrix.cons_val_zero,Matrix.cons_val_one,litStd] at h ⊢
  rw [h]
  classical
  exact stdGate a b _

private theorem baseIncl (e) : PA ⊆ axioms e := includes (s := pres e) ⟨rfl,_,rfl⟩

private theorem separate {e a} (h : a ∈ axioms e) :
    a ∈ PA ∨ ∃ w, tester e (form a.val) w = 1 := by
  rcases h with ⟨_,hq⟩|⟨x,t,ht,rfl⟩|h
  · exact .inl (.inl hq)
  · exact .inl (.inr ⟨x,t,.inr (ht.resolve_left (by intro he; cases he)).2,rfl⟩)
  · exact .inr h

private theorem ordinary : axioms .zero = PA := by
  apply Set.Subset.antisymm _ (baseIncl _)
  intro a h
  exact (separate h).resolve_right (by rintro ⟨w,hw⟩; cases hw)

private def bad : Sentence (lang []) := ⟨absurdity,by
  ext i
  simp [absurdity,Formula.fv,Formula.toFOL,FOL.Formula.fv,zero,succ]⟩

private theorem badFalse {T : Theory (lang [])} (h : Hilbert.Models T Nat) :
    ¬ Derives T absurdity := by
  intro p
  have eq : (0 : Nat) = 1 := Hilbert.sound p Nat h (fun _ => 0)
  contradiction

variable {G : Family} {c : Parts} {p du ds : Code} {u s : PRScheme 2}

private theorem conTrue (hp : Verified [] (pres .zero) p) (ρ : Nat → Nat) :
    sat ρ (consistency p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,prov⟩ := hp.1
  rw [consistency,negn,box,instn]
  intro h
  obtain ⟨a,ea,ha⟩ := (prov _).mp h
  have en : (numeral (form absurdity) : T).realize ρ = form absurdity :=
    (Graphs.literal (N := std) ρ _).trans (litStd _)
  rw [update_self,en] at ea
  have eq := form_injective ea
  change Derives (axioms .zero) a at ha
  rw [ordinary,eq] at ha
  exact badFalse standardPA ha

private theorem modelU (hp : Verified [] (pres .zero) p)
    (hu : ∀ a e, tester u a e = 1 ↔ a = form (consistency p) ∧ e = 0) :
    Hilbert.Models (axioms u) Nat := by
  intro a ha ρ
  rcases separate ha with h|⟨e,he⟩
  · exact standardPA a h ρ
  rw [form_injective ((hu _ _).mp he).1]
  exact conTrue hp ρ

private theorem noExtra (cc : ProofCheck.Correct [] flags c)
    (m : Hilbert.Models (axioms u) Nat)
    (hs : ∀ a e, tester s a e = if a = b then tester (V c u) e b else 0) :
    axioms s = PA := by
  apply Set.Subset.antisymm _ (baseIncl _)
  intro a ha
  rcases separate ha with h|⟨e,he⟩
  · exact h
  rw [hs] at he
  split at he
  · obtain ⟨t,eq,tr⟩ := ((checking [] (pres u) c cc).2 e b).2.mp he
    have d : Derives (axioms u) t := (decoration [] flags (tester u) t).mp ⟨e,tr⟩
    exact (badFalse m (form_injective (show form t = form absurdity from eq) ▸ d)).elim
  contradiction

private theorem bitMeaning (gc : Graph.Correct G) (hd : fixedChecker G c u du)
    (M : Model) (w a : M) :
    checks du w a ↔ lit (M := M) 1 = meaning M (V c u) ![w,a] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,bridge,_⟩ := hd.1.1
  let ρ := slots ![w,a] (lit (M := M) 0)
  have h := (equivSat ρ _ _).mp ((closure _).mp (Hilbert.sound bridge M M.pa.out) ρ)
  apply h.trans
  rw [instn,literal,hd.2.1,gc _ M,relMeaning,update_self]
  have e : (fun i : Fin 2 => update ρ 0 (lit (M := M) 1) (i.val+1)) = ![w,a] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

private theorem leafStep (gc : Graph.Correct G) (hd : fixedChecker G c u du)
    (hs : fixedChecker G c s ds)
    (test : ∀ M : Model, ∀ x, meaning M s x = gateFn (V c u) M x)
    (M : Model) (w : M) :
    let a := lit (M := M) b
    checks du w a → checks ds (join a (node 7 [w])) a := by
  intro a hw
  apply (hs.2.2 M M.pa.out bad w).mpr
  apply (meaningCorrect gc M s ![a,w] (lit 1)).mpr
  change lit (M := M) 1 = meaning M s ![a,w]
  rw [test]
  simp only [gateFn,Matrix.cons_val_zero,Matrix.cons_val_one,a,ite_true]
  exact (bitMeaning gc hd M w a).mp hw

private theorem transferBox (gc : Graph.Correct G) (hd : fixedChecker G c u du)
    (hs : fixedChecker G c s ds)
    (test : ∀ M : Model, ∀ x, meaning M s x = gateFn (V c u) M x) :
    Derives PA ((box du absurdity).imp (box ds absurdity)) := by
  apply derive
  intro M ρ
  rw [impn,boxSat hd.1,boxSat hs.1]
  rintro ⟨w,hw⟩
  exact ⟨_,leafStep gc hd hs test M w hw⟩

private theorem forbidden (hp : Verified [] (pres .zero) p)
    (hu : ∀ a e, tester u a e = 1 ↔ a = form (consistency p) ∧ e = 0)
    (hd : Verified [] (pres u) du)
    (link : Derives PA ((box du absurdity).imp (box ds absurdity))) :
    ¬ Derives PA ((box ds absurdity).imp (box p absurdity)) := by
  intro hyp
  have m := modelU hp hu
  have impossible := (C03_08.loeb [] (pres u) du hd ⟨rfl,_,rfl⟩).2
  have nc : ¬ Derives (axioms u) (consistency du) := by
    unfold C03_08.boxed at impossible
    rw [parseF] at impossible
    apply impossible
    intro a pos neg
    exact Hilbert.sound neg Nat m (fun _ => 0) (Hilbert.sound pos Nat m (fun _ => 0))
  have closed : (consistency p).fv = ∅ := by
    change (box p absurdity).fv ∪ ∅ = ∅
    rw [C03_07.boxClosed hp,Finset.empty_union]
  let con : Sentence (lang []) := ⟨consistency p,closed⟩
  have ax : Derives (axioms u) (consistency p) :=
    ⟨.premise con (.inr (.inr ⟨0,(hu _ _).mpr ⟨rfl,rfl⟩⟩))⟩
  have step : Derives PA ((consistency p).imp (consistency du)) := by
    apply derive
    intro M ρ h t
    exact h (Hilbert.sound hyp M M.pa.out ρ (Hilbert.sound link M M.pa.out ρ t))
  exact nc (mp (Hilbert.weaken step (baseIncl u)) ax)

private theorem blockTranslation (hp : Verified [] (pres .zero) p)
    (noBox : ¬ Derives PA ((box ds absurdity).imp (box p absurdity))) :
    obstruction ds p PA := by
  have restricted : ¬ Derives PA ((translation ds p).inst 2 (numeral b)) := by
    intro pf
    apply noBox
    apply derive
    intro M ρ
    have h : sat ρ ((translation ds p).inst 2 (numeral b)) :=
      Hilbert.sound pf M M.pa.out ρ
    rw [instn,translation,alln] at h
    rw [impn,box,box,instn,instn,Code.thm,exn]
    rintro ⟨w,hw⟩
    have q : sat (update (update ρ 2 ((numeral b : T).realize ρ)) 1 w) p.thm := h w hw
    rw [thmSat hp,update_of_ne (by decide : (2 : Nat) ≠ 1)] at q
    rw [thmSat hp]
    exact q
  refine ⟨noBox,restricted,fun h => restricted (mp ?_ h)⟩
  exact ⟨.inst 2 (translation ds p) (numeral b) _ (by unfold Formula.Alpha; rfl)⟩

theorem dependence : expected := by
  obtain ⟨G,c,gc,cc,build⟩ := common
  obtain ⟨p,hp⟩ := build .zero
  obtain ⟨u,hu⟩ := oneAxiom (form (consistency p))
  obtain ⟨du,hd⟩ := build u
  obtain ⟨s,test⟩ := gateReal (V c u)
  obtain ⟨ds,hs⟩ := build s
  have ext := noExtra cc (modelU hp.1 hu) (gateStd test)
  have link := transferBox gc hd hs test
  have block := blockTranslation hp.1 (forbidden hp.1 hu hd.1 link)
  refine ⟨G,c,p,u,du,s,ds,equations gc,eliminates gc,cc,hp,hd,hs,hu,
    gateStd test,ordinary,?_,link,?_,?_⟩
  · rw [ext,ordinary]
    exact fun _ => Iff.rfl
  · rwa [ordinary]
  · rwa [ext]

end
end PC2D1.FND04.PresentationDependence
