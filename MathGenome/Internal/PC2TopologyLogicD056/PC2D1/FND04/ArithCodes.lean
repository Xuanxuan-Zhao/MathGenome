import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithLeafCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithSubAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithTraversalBound

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes HilbertSyntax Pack
variable {P : List ℕ}

abbrev Program := List (ℕ × ℕ)
abbrev State := List ℕ × List ℕ

def compile : Fm P → Program
  | .atom r ts => [(0,form (.atom r ts : Fm P))]
  | .equal s t => [(0,form (.equal s t : Fm P))]
  | .neg a => compile a ++ [(1,0)]
  | .imp a b => compile a ++ compile b ++ [(2,0)]
  | .all i a => (3,i) :: (compile a ++ [(4,0)])

theorem compilePR (P : List ℕ) : Primrec (fun k => compile (parse P k).2) := by
  let T := fun (_ : ℕ) (t : Tm P) => (term t, ([] : Program))
  let F := fun (_ : ℕ) (a : Fm P) => (0,compile a)
  suffices h : Primrec₂ (fun q k => (T q (parse P k).1,F q (parse P k).2)) from
    Primrec.snd.comp (Primrec.snd.comp (h.comp (.const 0) .id))
  apply liftPR T F
  · intro X Y _ e q i _ h
    simp only [T,term]
    exact ((Tracks.const 0).bin h packPR).pair (.const [])
  · intro X Y _ e q n o s _ h
    simp only [T,term]
    exact (Tracks.node _ (fun j => (h j).map Primrec.fst)).pair (.const [])
  · intro X Y _ e q n r s _ h
    simp only [F,compile,form]
    exact (Tracks.const 0).pair (((Tracks.const 0).pair
      (Tracks.node _ (fun j => (h j).map Primrec.fst))).bin (.const []) Primrec.list_cons)
  · intro X Y _ e q s t h k
    simp only [F,compile,form]
    exact (Tracks.const 0).pair (((Tracks.const 0).pair (Tracks.binary _
      (h.map Primrec.fst) (k.map Primrec.fst))).bin (.const []) Primrec.list_cons)
  · intro X Y _ e q a h
    simp only [F,compile]
    exact (Tracks.const 0).pair ((h.map Primrec.snd).bin (.const _) Primrec.list_append)
  · intro X Y _ e q a b h k
    simp only [F,compile]
    exact (Tracks.const 0).pair (((h.map Primrec.snd).bin (k.map Primrec.snd)
      Primrec.list_append).bin (.const _) Primrec.list_append)
  · intro X Y _ e q a i _ h k
    simp only [F,compile]
    exact (Tracks.const 0).pair (((Tracks.const 3).pair h).bin
      ((k.map Primrec.snd).bin (.const _) Primrec.list_append) Primrec.list_cons)

variable {Q : Type} [Primcodable Q]
def atomic (σ : ℕ → Tm P) : Fm P → ℕ
  | .atom r ts => form (.atom r (fun i => (ts i).subst σ) : Fm P)
  | .equal s t => form (.equal (s.subst σ) (t.subst σ) : Fm P)
  | _ => 0

theorem atomicPR (σ : Q → ℕ → Tm P) (hs : Primrec₂ fun q i => term (σ q i)) :
    Primrec₂ (fun q k => atomic (σ q) (parse P k).2) := by
  let T := fun q (t : Tm P) => term (t.subst (σ q))
  let F := fun q => atomic (σ q)
  suffices h : Primrec₂ (fun q k => (T q (parse P k).1,F q (parse P k).2)) from
    Primrec.snd.comp (h.comp .fst .snd)
  apply liftPR T F
  · intro X Y _ e q i p h
    simp only [T,FirstOrder.Language.Term.subst]
    exact p.bin h hs
  · intro X Y _ e q n o s _ h
    simp only [T,FirstOrder.Language.Term.subst,term]
    exact Tracks.node _ h
  · intro X Y _ e q n r s _ h
    simp only [F,atomic,form]
    exact Tracks.node _ h
  · intro X Y _ e q s t h k
    simp only [F,atomic,form]
    exact Tracks.binary _ h k
  · intros; exact Tracks.const 0
  · intros; exact Tracks.const 0
  · intros; exact Tracks.const 0

def tick (σ : List ℕ → ℕ → Tm P) (name : List ℕ → ℕ) (s : State) (i : ℕ × ℕ) : State :=
  let g := s.1
  let v := s.2
  if i.1 = 0 then (g, atomic (σ g) (parse P i.2).2 :: v)
  else if i.1 = 1 then (g, pack 6 (payload [v.headI]) :: v.tail)
  else if i.1 = 2 then (g, pack 7 (payload [v.tail.headI,v.headI]) :: v.tail.tail)
  else if i.1 = 3 then (i.2 :: g,v)
  else (g.tail,pack 8 (payload [name g.tail,v.headI]) :: v.tail)

theorem execute (σ : List ℕ → ℕ → Tm P) (name : List ℕ → ℕ) (a : Fm P) (g v : List ℕ) :
    (compile a).foldl (tick σ name) (g,v) = (g,form (walk σ name a g) :: v) := by
  induction a generalizing g v with
  | atom | equal => simp only [compile,List.foldl_cons,List.foldl_nil,tick,if_true,parseF,atomic,walk]
  | neg a ih => rw [compile,List.foldl_append,ih,walk,form]; rfl
  | imp a b ia ib => rw [compile,List.foldl_append,List.foldl_append,ia,ib,walk,form]; rfl
  | all i a ih =>
    rw [compile,List.foldl_cons,List.foldl_append]
    change ([(4,0)] : Program).foldl _ ((compile a).foldl _ (i::g,v)) = _
    rw [ih,walk,form]
    rfl

/-- Atomic instructions transform their terms by recursion on smaller codes.
The binder instructions push an old name and pop it on return. -/
theorem tickPR (σ : Q → List ℕ → ℕ → Tm P) (name : Q → List ℕ → ℕ)
    (hs : Primrec₂ (fun (u : Q × List ℕ) i => term (σ u.1 u.2 i)))
    (hn : Primrec₂ name) :
    Primrec₂ (fun q (z : State × ℕ × ℕ) => tick (σ q) (name q) z.1 z.2) := by
  let X := Q × State × ℕ × ℕ
  have g : Primrec (fun u : X => u.2.1.1) := Primrec.fst.comp (Primrec.fst.comp .snd)
  have v : Primrec (fun u : X => u.2.1.2) := Primrec.snd.comp (Primrec.fst.comp .snd)
  have op : Primrec (fun u : X => u.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have arg : Primrec (fun u : X => u.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have atom := (atomicPR (fun u : Q × List ℕ => σ u.1 u.2) hs).comp
    (Primrec.fst.pair g) arg
  have top := Primrec.list_headI.comp v
  have tail := Primrec.list_tail.comp v
  have one := Primrec.list_cons.comp top (.const [])
  have neg := packPR.comp (.const 6) (payloadPR.comp one)
  have imp := packPR.comp (.const 7) (payloadPR.comp
    (Primrec.list_cons.comp (Primrec.list_headI.comp tail) one))
  have pop := Primrec.list_tail.comp g
  have quant := packPR.comp (.const 8) (payloadPR.comp
    (Primrec.list_cons.comp (hn.comp .fst pop) one))
  exact Primrec.ite (Primrec.eq.comp op (.const 0)) (g.pair (Primrec.list_cons.comp atom v))
    (Primrec.ite (Primrec.eq.comp op (.const 1)) (g.pair (Primrec.list_cons.comp neg tail))
      (Primrec.ite (Primrec.eq.comp op (.const 2))
        (g.pair (Primrec.list_cons.comp imp (Primrec.list_tail.comp tail)))
        (Primrec.ite (Primrec.eq.comp op (.const 3)) ((Primrec.list_cons.comp arg g).pair v)
          (pop.pair (Primrec.list_cons.comp quant tail)))))

/-- Primitive recursion with a varying binder stack, uniform in external parameters. -/
theorem walkPR (σ : Q → List ℕ → ℕ → Tm P) (name : Q → List ℕ → ℕ)
    (hs : Primrec₂ (fun (u : Q × List ℕ) i => term (σ u.1 u.2 i)))
    (hn : Primrec₂ name) :
    Primrec₂ (fun q c => form (walk (σ q) (name q) (parse P c).2 [])) := by
  have step := tickPR σ name hs hn
  have run := Primrec.list_foldl
    (h := fun (u : Q × ℕ) (z : State × ℕ × ℕ) => tick (σ u.1) (name u.1) z.1 z.2)
    ((compilePR P).comp .snd) (.const ([],[]))
    (step.comp (Primrec.fst.comp .fst) .snd)
  refine (Primrec.list_headI.comp (Primrec.snd.comp run)).to₂.of_eq ?_
  intro q c
  rw [execute]
  rfl

theorem distanceCodePR (P : List ℕ) :
    Primrec (fun c => form (walk (fun g i => .var (FOL.Formula.leafCode g i))
      (fun _ => 0) (parse P c).2 [])) := by
  let σ := fun (_ : ℕ) (g : List ℕ) i => (FirstOrder.Language.Term.var
    (FOL.Formula.leafCode g i) : Tm P)
  have hs : Primrec₂ (fun (u : ℕ × List ℕ) i => term (σ u.1 u.2 i)) := by
    simp only [σ,term]
    exact packPR.comp (.const 0) (distancePR.comp (Primrec.snd.comp .fst) .snd)
  exact (walkPR σ (fun _ _ => 0) hs (.const 0)).comp (.const 0) .id

theorem comparison : Spec.comparison := by
  intro P
  constructor
  · have hf := (recognition P).2.1
    have hd := distanceCodePR P
    unfold PrimrecRel alpha
    refine (hf.comp .fst).and ((hf.comp .snd).and ?_)
    exact (Primrec.eq.comp (hd.comp .fst) (hd.comp .snd)).of_eq
      (fun p => (distanceTest P (parse P p.1).2 (parse P p.2).2).symm)
  · intro a b
    simp only [alpha, validF, parseF, true_and]

theorem insertCodePR (P : List ℕ) : Primrec₂ (insertCode P) := by
  let σ := fun u : (ℕ × ℕ) × ℕ => env u.1.1 (parse P u.1.2).1 u.2
  have hw := walkPR σ (fun u => fresh u.2) (envPR P)
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.list_length.comp .snd))
  obtain ⟨ht,hf,_⟩ := recognition P
  obtain ⟨_,_,_,hm,_,hc,hs⟩ := operations P
  have base : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      max (maximum P p.1.2) (maximum P p.2) + 1) :=
    Primrec.succ.comp (Primrec.nat_max.comp (hm.comp (Primrec.snd.comp .fst)) (hm.comp .snd))
  have openForm := hw.comp (Primrec.fst.pair base) .snd
  have change := (changePR P).comp Primrec.fst Primrec.snd
  exact Primrec.ite (hc.comp (Primrec.snd.comp .fst)) (hs.comp .fst .snd)
    (Primrec.ite (ht.comp (Primrec.snd.comp .fst))
      (Primrec.ite (ht.comp .snd) (Primrec.snd.comp (Primrec.fst.comp change))
        (Primrec.ite (hf.comp .snd) openForm (.const 0))) (.const 0))

theorem substitution : Spec.substitution := fun P => ⟨insertCodePR P, insertAgreement P⟩

theorem bound : Spec.bound := traversalBound

/-- The program has one instruction for an atomic formula or connective
and two for a quantifier. Its fold fits in the enter/exit budget. -/
theorem compileLength (a : Fm P) : (compile a).length ≤ 2 * countF a := by
  induction a <;> simp only [compile, countF, List.length_append, List.length_cons,
    List.length_nil] <;> omega

theorem instructionBound (a : Fm P) {k : ℕ} (hk : 2 ≤ k) (hp : ∀ n ∈ P, n ≤ k) :
    (compile a).length ≤ 2 * geom k (form a) :=
  (compileLength a).trans ((bound.2 P k hk hp).2 a)

end PC2D1.FND04.ArithCodes
