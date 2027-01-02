import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionRealizers
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.InductionRealizers
open FirstOrder Function Arithmetic FOL SubProof Deductions
open Realizability PairData Programs Kleene
open private slot sn nf from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_02

local notation "F" => HA.Form []
local notation "Ctx" => Context (lang []) true
local notation "N" => (numeral (P := []))
local notation "V" => Language.Term.var

theorem reflexivity : Expected.reflexivity := by
  intro t p ρ
  rw [realizes]
  exact ⟨fun _ => ⟨[],by simp,⟨⟨_,by simp [Distinct],.refl rfl _⟩⟩⟩,rfl⟩

private def Der (Γ : Ctx) (B : F) := ∃ q, Checks false Γ q B

variable {Γ : Ctx} {B : F} {ρ : Nat → Nat} {x : Nat}

private theorem Der.specialize (h : Der Γ (instanceAt ρ (.all x B))) (n : Nat) :
    Der Γ (instanceAt (update ρ x n) B) := by
  let σ := fun i => N (ρ i)
  have hb : B.binderName x σ = x := by
    simp [Formula.binderName,σ,nf]
  obtain ⟨q,hq⟩ := h
  unfold instanceAt at hq
  rw [Formula.subst,show B.binderName x (fun i => N (ρ i)) = x from hb] at hq
  have he : (fun i => N (update ρ x n i)) = update σ x (N n) := by
    funext i
    by_cases e : i = x <;> simp [e,σ]
  unfold instanceAt
  rw [he]
  exact ⟨_,.alpha (.spec (N n) hq) (slot B σ (fun i => sn (ρ i)) x _)⟩

private theorem Der.closed (h : Der Γ B) (hc : B.fv = ∅) (η : Nat → Nat) :
    Der Γ (instanceAt η B) := by
  obtain ⟨q,hq⟩ := h
  have he := congruence B B V (fun i => N (η i)) rfl (by simp [hc])
  rw [identity] at he
  exact ⟨q,.alpha hq he⟩

private theorem closureClosed (B : F) : (HA.universalClosure B).fv = ∅ := by
  have aux (l : List Nat) : (l.foldr Formula.all B).fv = B.fv \ l.toFinset := by
    induction l with
    | nil => simp
    | cons a l ih =>
      ext i
      simp [Formula.fv,ih]
      tauto
  unfold HA.universalClosure
  rw [aux]
  ext i
  simp

private theorem Der.openClosure (h : Der Γ (HA.universalClosure B)) (η : Nat → Nat) :
    Der Γ (instanceAt η B) := by
  have aux (l : List Nat) (u : Der Γ (instanceAt η (l.foldr Formula.all B))) :
      Der Γ (instanceAt η B) := by
    induction l with
    | nil => exact u
    | cons a l ih =>
      have v := Der.specialize (x := a) (B := l.foldr Formula.all B) u (η a)
      rw [update_eq_self] at v
      exact ih v
  exact aux _ (h.closed (closureClosed B) η)

private theorem withAxiom {C : F} (hb : B ∈ HA.axioms [])
    (use : ∀ Δ, Der Δ B → Der Δ C) : HA.HA ∅ C := by
  obtain ⟨q,hq⟩ := use [(0,B)] ⟨_,.hyp (i := 0) (by simp)⟩
  refine ⟨[(0,B)],?_,⟨⟨q,by simp [Distinct],hq⟩⟩⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact Or.inl hb

private theorem inductionMP (A : F) (i : Nat) (η : Nat → Nat)
    (h : HA.HA ∅ (instanceAt η (premise i A))) :
    HA.HA ∅ (instanceAt η (.all i A)) := by
  obtain ⟨Δ,v,⟨⟨q,hq⟩⟩⟩ := h
  let j := (Δ.map Prod.fst).toFinset.sup id + 1
  let D := HA.inductionAxiom i A
  let Θ := (j,D)::Δ
  have hj : j ∉ Δ.map Prod.fst := fun u =>
    Nat.not_succ_le_self _ (Finset.le_sup (f := id) (List.mem_toFinset.mpr u))
  have hd : Distinct Θ := List.nodup_cons.mpr ⟨hj,hq.1⟩
  obtain ⟨_,_,_,hp⟩ := Insertion.weakening hq hd (fun _ u => .tail _ u) 0
  have ax : Der Θ (HA.universalClosure (.imp (premise i A) (.all i A))) :=
    ⟨_,.hyp (i := j) (.head _)⟩
  obtain ⟨r,hr⟩ := ax.openClosure η
  refine ⟨Θ,?_,⟨⟨_,hd,.app (A := instanceAt η (premise i A)) hr hp⟩⟩⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl | u
  · exact Or.inl (Or.inr ⟨i,A,rfl⟩)
  exact v k u

private theorem stages {p : Bool} {d : Nat} (h : realizes p ρ d (premise x B)) (n : Nat) :
    ∃ v ∈ run (sndT d) (fstT d) n, realizes p (update ρ x n) v B := by
  unfold premise at h
  rw [realizes] at h
  obtain ⟨_,base,step⟩ := h
  rw [realizes] at step
  induction n with
  | zero =>
    exact ⟨_,Part.mem_some _,(substitution p ρ _ B x zero).mp base⟩
  | succ i ih =>
    obtain ⟨v,hv,rv⟩ := ih
    obtain ⟨e,he,re⟩ := step.2 i
    rw [realizes] at re
    obtain ⟨w,hw,rw'⟩ := re.2 v rv
    refine ⟨w,Part.mem_bind hv (Part.mem_bind he hw),?_⟩
    have u := (substitution p (update ρ x i) w B x (succ (.var x))).mp rw'
    change realizes p (update (update ρ x i) x (update ρ x i x + 1)) w B at u
    simpa using u

theorem inductionProgram : Expected.inductionProgram := by
  obtain ⟨it,hit,evalIt,_⟩ := iteration
  obtain ⟨e,he⟩ := totalCode (hit.comp Pair.sndT_pr.to_comp Pair.fstT_pr.to_comp)
  refine ⟨e,fun x A p η => ?_⟩
  have out (d : Nat) (h : realizes p η d (premise x A)) :
      realizes p η (it (sndT d) (fstT d)) (.all x A) := by
    rw [realizes]
    refine ⟨fun hp => inductionMP A x η ?_,fun n => ?_⟩
    · unfold premise at h
      rw [realizes] at h
      exact h.1 hp
    · rw [evalIt]
      exact stages h n
  constructor
  · rw [realizes]
    refine ⟨fun _ => ?_,fun d h => ⟨_,by rw [he]; exact Part.mem_some _,out d h⟩⟩
    exact withAxiom (B := HA.inductionAxiom x A) (Or.inr ⟨x,A,rfl⟩)
      (fun _ u => Der.openClosure (B := .imp (premise x A) (.all x A)) u η)
  · intro d h
    exact ⟨_,by rw [he]; exact Part.mem_some _,out d h,fun n => ⟨evalIt _ _ n,stages h n⟩⟩

private def Supported (A : F) :=
  ∃ e, ∀ p η, (p = true → HA.HA ∅ (instanceAt η A)) → realizes p η e A

private theorem Supported.all (i : Nat) (h : Supported B) : Supported (.all i B) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨k,hk⟩ := totalCode (Computable.const e)
  refine ⟨k,fun p η hp => ?_⟩
  rw [realizes]
  refine ⟨hp,fun n => ⟨e,by rw [hk]; exact Part.mem_some _,he p _ ?_⟩⟩
  intro ht
  obtain ⟨Δ,v,⟨⟨q,d,u⟩⟩⟩ := hp ht
  obtain ⟨r,hr⟩ := Der.specialize (Γ := Δ) (B := B) (ρ := η) (x := i) ⟨q,u⟩ n
  exact ⟨Δ,v,⟨⟨r,d,hr⟩⟩⟩

private theorem Supported.eqn {s t : Tm []} (h : ∀ η, value η s = value η t) :
    Supported (.equal rfl s t) := by
  refine ⟨0,fun p η hp => ?_⟩
  rw [realizes]
  exact ⟨hp,h η⟩

private theorem basicSupport (hb : B ∈ HA.basic []) : Supported B := by
  obtain ⟨z,hz⟩ := totalCode (Computable.const (0 : Nat))
  simp only [HA.basic,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · apply Supported.all
    refine ⟨z,fun p η hp => ?_⟩
    unfold Formula.neg
    rw [realizes]
    refine ⟨hp,fun d hd => ?_⟩
    rw [realizes] at hd
    exact (Nat.succ_ne_zero (η 0) hd.2).elim
  · apply Supported.all
    apply Supported.all
    refine ⟨z,fun p η hp => ?_⟩
    rw [realizes]
    refine ⟨hp,fun d hd => ⟨0,by rw [hz]; exact Part.mem_some _,?_⟩⟩
    rw [realizes] at hd
    have eq : η 0 = η 1 := Nat.succ.inj hd.2
    rw [realizes]
    refine ⟨fun _ => ?_,eq⟩
    change HA.HA ∅ (.equal rfl (N (η 0)) (N (η 1)))
    rw [eq]
    exact ⟨[],by simp,⟨⟨_,by simp [Distinct],.refl rfl _⟩⟩⟩
  all_goals
    repeat apply Supported.all
    exact Supported.eqn (fun _ => rfl)

private theorem basicClosed (hb : B ∈ HA.basic []) : B.fv = ∅ := by
  simp only [HA.basic,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    ext i <;> simp [Formula.neg,Formula.fv,zero,succ,add,mul,Fin.exists_fin_two] <;> tauto

theorem axioms : Expected.axioms := by
  intro A h
  have hc : A.fv = ∅ := by
    rcases h with hb | ⟨i,B,rfl⟩
    · exact basicClosed hb
    exact closureClosed _
  have hs : Supported A := by
    rcases h with hb | ⟨i,B,rfl⟩
    · exact basicSupport hb
    obtain ⟨e,he⟩ := inductionProgram
    let C : F := .imp (premise i B) (.all i B)
    have aux (l : List Nat) : Supported (l.foldr Formula.all C) := by
      induction l with
      | nil => exact ⟨e,fun p η _ => (he i B p η).1⟩
      | cons j l ih => exact Supported.all j ih
    exact aux (C.fv.sort (· ≤ ·))
  obtain ⟨e,he⟩ := hs
  exact ⟨e,fun p η => he p η (fun _ => withAxiom h fun _ u => u.closed hc η)⟩

end PC2D1.FND04.InductionRealizers
