import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.ImplicitTruth
open FND04 FND04.Arithmetic FND04.HilbertSyntax FND04.SyntaxCodes FND04.Pack Function
open FND04.Diagonal
open private numClosed closedInstance evalEmbed from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
attribute [local instance] standard
set_option maxHeartbeats 800000
abbrev Pred := ℕ → Prop
abbrev Env := ℕ → ℕ
def Definable (A : Pred → Env → Prop) :=
  ∃ a : Fm [1], ∀ P ρ, holds P ρ a ↔ A P ρ

namespace Definable
variable {A B : Pred → Env → Prop}

theorem imp (a : Definable A) (b : Definable B) :
    Definable (fun P ρ => A P ρ → B P ρ) := by
  obtain ⟨a,h⟩ := a
  obtain ⟨b,g⟩ := b
  exact ⟨a.imp b, fun P ρ => imp_congr (h P ρ) (g P ρ)⟩

theorem neg (a : Definable A) : Definable (fun P ρ => ¬ A P ρ) := by
  obtain ⟨a,h⟩ := a
  exact ⟨a.neg, fun P ρ => not_congr (h P ρ)⟩

theorem and (a : Definable A) (b : Definable B) :
    Definable (fun P ρ => A P ρ ∧ B P ρ) := by
  simpa [not_imp] using (a.imp b.neg).neg

theorem iff (a : Definable A) (b : Definable B) :
    Definable (fun P ρ => A P ρ ↔ B P ρ) := by
  simpa only [← iff_def] using (a.imp b).and (b.imp a)

theorem pred (i : ℕ) : Definable (fun P ρ => P (ρ i)) :=
  ⟨X (.var i), fun _ _ => Iff.rfl⟩

theorem graph {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    Definable (fun _ ρ => ρ 0 = f (ρ 1) (ρ 2)) := by
  obtain ⟨s,hs⟩ := (PRScheme.tuple_iff (fun x : Fin 2 → ℕ => f (x 0) (x 1))).mpr
    (hf.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)))
  obtain ⟨G,hG,_⟩ := Graph.representation
  refine ⟨embed [1] (G s), fun P ρ => ?_⟩
  let _ := expansion P
  apply (evalEmbed (P := [1]) ρ (G s)).trans
  have h := (hG s).2.2.1 ρ
  rw [hs] at h
  exact h

theorem applyGraph {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) {R : Pred → ℕ → Prop}
    (hr : Definable (fun P ρ => R P (ρ 0))) :
    Definable (fun P ρ => R P (f (ρ 1) (ρ 2))) := by
  obtain ⟨a,h⟩ := (graph hf).imp hr
  refine ⟨.all 0 a, fun P ρ => ?_⟩
  change (∀ n, holds P (update ρ 0 n) a) ↔ _
  simp [h]

theorem test {p : ℕ → Prop} (hp : PrimrecPred p) :
    Definable (fun _ ρ => p (ρ 1)) := by
  classical
  have h : Primrec₂ (fun c (_ : ℕ) => if p c then 1 else (0 : ℕ)) :=
    Primrec.to₂ ((Primrec.ite hp (.const 1) (.const 0)).comp .fst)
  have g : Definable (fun _ ρ => ρ 0 = 1) :=
    ⟨.equal (.var 0) (succ zero), fun _ _ => Iff.rfl⟩
  simpa using applyGraph h (R := fun _ n => n = 1) g

theorem sub {f : ℕ → ℕ} (hf : Primrec f) :
    Definable (fun P ρ => P (f (ρ 1))) :=
  applyGraph (f := fun x _ => f x) (Primrec.to₂ (hf.comp .fst))
    (R := fun P n => P n) (pred 0)

theorem universal {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    Definable (fun P ρ => ∀ n, P (f (ρ 1) n)) := by
  obtain ⟨a,h⟩ := applyGraph hf (R := fun P n => P n) (pred 0)
  refine ⟨.all 2 a, fun P ρ => ?_⟩
  change (∀ n, holds P (update ρ 2 n) a) ↔ _
  simp [h]
end Definable

def sent (k : ℕ) := validF [] k ∧ (parse [] k).2.fv = ∅

theorem sentPR : PrimrecPred sent := by
  refine ((recognition []).2.1.and (Primrec.eq.comp (Primrec.snd.comp (fvPR []))
    (.const []))).of_eq ?_
  intro k
  change validF [] k ∧ fvList (parse [] k).2 = [] ↔ _
  unfold sent
  apply and_congr_right
  intro _
  simp only [Finset.ext_iff, ← mem_fvList, Finset.notMem_empty, iff_false]
  cases fvList (parse [] k).2 <;> simp
  exact ⟨_, fun h => False.elim (h rfl)⟩

def firstArg (k : ℕ) := left (right k)
def secondArg (k : ℕ) := left (right (right k))
def instanceCode (k n : ℕ) :=
  SyntaxCodes.subst [] (firstArg k, term (numeral (P := []) n)) (secondArg k)

def clauses (P : Pred) (k : ℕ) :=
  (left k = 5 → BoundedTruth.ev [] k = 1) ∧
  (left k = 6 → ¬ P (firstArg k)) ∧
  (left k = 7 → P (firstArg k) → P (secondArg k)) ∧
  (left k = 8 → ∀ n, P (instanceCode k n))

def rule (P : Pred) (k : ℕ) := P k ↔ sent k ∧ clauses P k

theorem definableRule : Definable (fun P ρ => rule P (ρ 1)) := by
  have tag (i : ℕ) := Definable.test (Primrec.eq.comp decodePR.1 (.const i))
  have a : Primrec firstArg := decodePR.1.comp decodePR.2
  have b : Primrec secondArg := a.comp decodePR.2
  have ins : Primrec₂ instanceCode :=
    Primrec.to₂ ((operations []).2.2.2.2.2.2.comp
      ((a.comp .fst).pair ((numeralPR []).comp .snd)) (b.comp .fst))
  have e := Definable.test (Primrec.eq.comp
    (BoundedTruth.evPR.comp (.const []) .id) (.const 1))
  exact (Definable.pred 1).iff ((Definable.test sentPR).and (((tag 5).imp e).and
    (((tag 6).imp (Definable.sub a).neg).and
      (((tag 7).imp ((Definable.sub a).imp (Definable.sub b))).and
        ((tag 8).imp (Definable.universal ins))))))

theorem sentence : ∃ s : Sentence (lang [1]), ∀ P, (∀ ρ, holds P ρ s.val) ↔ ∀ k, rule P k := by
  obtain ⟨a,h⟩ := definableRule
  refine ⟨close a, fun P => ?_⟩
  have e (xs : List ℕ) : (∀ ρ, holds P ρ (allBlock xs a)) ↔ ∀ ρ, holds P ρ a := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [← ih]
      change (∀ ρ n, holds P (update ρ i n) (allBlock xs a)) ↔ _
      exact ⟨fun g ρ => by simpa using g ρ (ρ i), fun g _ _ => g _⟩
  apply (e _).trans
  exact ⟨fun g k => (h P (fun _ => k)).mp (g _), fun g ρ => (h P ρ).mpr (g _)⟩

def depth : Fm [] → ℕ
  | .neg a | .all _ a => depth a + 1
  | .imp a b => depth a + depth b + 1
  | _ => 0

theorem depthInst (x n : ℕ) (a : Fm []) :
    depth (a.inst x (numeral n)) = depth a := by
  rw [← replace_eq x _ (numClosed n)]
  induction a with
  | all y a ih => by_cases h : y = x <;> simp [replace,h,depth,ih]
  | _ => simp_all [replace,depth]

theorem onForm (a : Fm []) (ha : a.fv = ∅) (ρ : Env) :
    truth (form a) ↔ TrueInNat a ρ := by
  have e : TrueInNat a (fun _ => 0) ↔ TrueInNat a ρ :=
    FOL.SubProof.dep a.toFOL _ _ (fun i hi => by change i ∈ a.fv at hi; simp [ha] at hi)
  refine Iff.trans ?_ e
  constructor
  · rintro ⟨b,h,hb⟩
    rwa [← form_injective h]
  · exact fun h => ⟨⟨a,ha⟩,rfl,h⟩

open BoundedTruth (lp rp lookup)

theorem stepTruth (P : Pred) (a : Fm []) (ha : a.fv = ∅)
    (ih : ∀ b : Fm [], depth b < depth a → b.fv = ∅ →
      (P (form b) ↔ TrueInNat b (lookup []))) :
    clauses P (form a) ↔ TrueInNat a (lookup []) := by
  cases a with
  | atom r => exact Fin.elim0 r.val
  | equal s t =>
    have tag : left (form (Formula.equal s t)) = 5 := lp _ _
    simp [clauses,tag,BoundedTruth.ev,parseF,BoundedTruth.valF,
      BoundedTruth.valT,TrueInNat,Formula.toFOL,FOL.Formula.Realize]
    have bit (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) = 1 ↔ p := by
      by_cases hp : p <;> simp [hp]
    exact bit _
  | neg a =>
    have h : a.fv = ∅ := by
      simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] using ha
    change _ ↔ ¬ TrueInNat a (lookup [])
    simpa [clauses,firstArg,form,payload,lp,rp] using
      not_congr (ih a (by simp [depth]) h)
  | imp a b =>
    change a.fv ∪ b.fv = ∅ at ha
    obtain ⟨ha,hb⟩ := Finset.union_eq_empty.mp ha
    change _ ↔ (TrueInNat a (lookup []) → TrueInNat b (lookup []))
    simpa [clauses,firstArg,secondArg,form,payload,lp,rp] using
      imp_congr (ih a (by simp [depth]) ha) (ih b (by simp [depth]) hb)
  | all i a =>
    have hv (j : ℕ) (hj : j ∈ a.fv) : j = i := by
      change a.fv.erase i = ∅ at ha
      by_contra h
      have : j ∈ a.fv.erase i := Finset.mem_erase.mpr ⟨h,hj⟩
      simp [ha] at this
    change _ ↔ ∀ n, TrueInNat a (update (lookup []) i n)
    have e : clauses P (form (Formula.all i a)) ↔
        ∀ n, P (SyntaxCodes.subst [] (i,term (numeral (P := []) n)) (form a)) := by
      simp [clauses,instanceCode,firstArg,secondArg,form,payload,lp,rp]
    apply e.trans
    apply forall_congr'
    intro n
    rw [((agreement [] i _ (numClosed n)).2 a).2]
    apply (ih _ (by rw [depthInst,depth]; omega) (closedInstance a i hv n)).trans
    have h := PABase.instn (lookup []) a (numeral n) i
    rw [numeral_realize] at h
    exact h

theorem sentForm (a : Fm []) (ha : a.fv = ∅) : sent (form a) := by
  simp [sent,validF,parseF,ha]

theorem truthRule (k : ℕ) : rule truth k := by
  constructor
  · intro h
    obtain ⟨⟨a,ha⟩,rfl,ht⟩ := h
    exact ⟨sentForm a ha,(stepTruth truth a ha (fun b _ hb => onForm b hb _)).mpr ht⟩
  · rintro ⟨⟨h,ha⟩,hc⟩
    let a := (parse [] k).2
    change form a = k at h
    rw [← h] at hc ⊢
    exact (onForm a ha _).mpr ((stepTruth truth a ha (fun b _ hb => onForm b hb _)).mp hc)

theorem unique (P : Pred) (h : ∀ k, rule P k) : P = truth := by
  have good (a : Fm []) (ha : a.fv = ∅) : P (form a) ↔ TrueInNat a (lookup []) := by
    induction a using (measure depth).wf.induction with
    | h a ih =>
      exact (h _).trans ((and_iff_right (sentForm a ha)).trans (stepTruth P a ha ih))
  funext k
  apply propext
  by_cases hs : sent k
  · obtain ⟨hk,ha⟩ := hs
    unfold validF at hk
    rw [← hk]
    exact (good _ ha).trans (onForm _ ha _).symm
  · exact (h k).trans ((and_congr_right (fun g => (hs g).elim)).trans (truthRule k).symm)

theorem result : Expected.result := by
  constructor
  · obtain ⟨s,h⟩ := sentence
    refine ⟨s,fun P => (h P).trans ⟨unique P,?_⟩⟩
    rintro rfl
    exact truthRule
  · rintro ⟨a,v,ρ,h⟩
    let σ : ℕ → Tm [] := update (numeral ∘ ρ) v (.var v)
    have free (i : ℕ) (hi : i ∈ (a.subst σ).fv) : i = v := by
      unfold Formula.fv at hi
      rw [Hilbert.toSub,FOL.SubProof.free] at hi
      obtain ⟨x,_,hx⟩ := hi
      by_cases he : x = v
      · simpa [σ,he] using hx
      · simp [σ,he,numClosed] at hx
    apply C03_04.undefinable v (a.subst σ) free ρ
    intro L
    let k := form L.val
    have e : (fun x => (σ x).realize (update ρ v k)) = update ρ v k := by
      funext x
      by_cases he : x = v
      · simp [σ,he]
      · simp [σ,he,numeral_realize]
    refine Iff.trans ?_ ((h k).trans (onForm L.val L.property ρ))
    unfold TrueInNat
    rw [Hilbert.toSub,FOL.SubProof.sat]
    change a.toFOL.Realize (fun x => (σ x).realize (update ρ v k)) ↔ _
    rw [e]

end PC2D1.FND05.ImplicitTruth
