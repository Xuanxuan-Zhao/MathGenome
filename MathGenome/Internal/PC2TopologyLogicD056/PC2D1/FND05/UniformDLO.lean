import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniformDLO
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.UniformDLO
open FirstOrder JointFoundations.FND03.StrictOrder FND04 PairData Pair OracleBlocks EffectiveSyntax
open private pre post withInput from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBIteration
noncomputable section
attribute [local simp] Machine.left Machine.right

private abbrev Dense (B : L.Structure ℕ) := @Language.Theory.Model L ℕ B dlo

private theorem sys (B A : L.Structure ℕ) (hb : Dense B) (ha : Dense A) :
    C04_04.system B A (patterns B A) := by
  intro p hp
  let u := fun i : Fin p.length => fstT (p.get i)
  let v := fun i : Fin p.length => sndT (p.get i)
  have h : @Match ℕ ℕ B A _ u v :=
    fun i j => hp _ (List.get_mem p i) _ (List.get_mem p j)
  have add (x y : ℕ) (e : ∀ i, (@lt ℕ B (u i) x ↔ @lt ℕ A (v i) y) ∧
      (@lt ℕ B x (u i) ↔ @lt ℕ A y (v i))) : pairT x y :: p ∈ patterns B A := by
    intro z hz w hw
    rcases List.mem_cons.mp hz with rfl | hz <;>
      rcases List.mem_cons.mp hw with rfl | hw <;> try simp only [Machine.left, Machine.right]
    · exact iff_of_false (((@linear_iff ℕ B).mp ((@dlo_iff ℕ B).mp hb).1).irrefl x)
        (((@linear_iff ℕ A).mp ((@dlo_iff ℕ A).mp ha).1).irrefl y)
    · obtain ⟨i,rfl⟩ := List.get_of_mem hw
      exact (e i).2
    · obtain ⟨i,rfl⟩ := List.get_of_mem hz
      exact (e i).1
    · exact hp z hz w hw
  refine ⟨?_, ?_, ?_⟩
  · intro φ _
    unfold Language.Formula.Realize
    refine @agree ℕ ℕ B A _ _ _ hb ha _ 0 φ u v _ _ ?_
    rintro (i|i) (j|j)
    · exact h i j
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  · intro x
    obtain ⟨y,e⟩ := @extend ℕ ℕ B A _ _ hb ha _ u v h x
    exact ⟨y,add x y e⟩
  · intro y
    obtain ⟨x,e⟩ := @extend ℕ ℕ A B _ _ ha hb _ v u (fun i j => (h i j).symm) y
    exact ⟨x,add x y fun i => ⟨(e i).1.symm,(e i).2.symm⟩⟩

private def query (S : Signature L) (x y : ℕ) :=
  node 6 (S.rel.num R) (node 0 (free x) (node 0 (free y) 0))

private theorem query_mem (S : Signature L) (B : L.Structure ℕ) (x y : ℕ) :
    query S x y ∈ Presentation.fullAtomic S B ↔ @lt ℕ B x y := by
  let ts : Fin 2 → L.Term (ℕ ⊕ Fin 0) :=
    ![.var (.inl x), .var (.inl y)]
  let φ : L.Formula ℕ := .rel R ts
  have eq : fc S id φ = query S x y := by
    simp [φ, ts, fc, tc, vc, List.ofFn_succ, query, pack]
  have re : @Language.Formula.Realize L ℕ B _ φ id ↔ @lt ℕ B x y := by
    simp only [φ, Language.Formula.Realize, Language.BoundedFormula.Realize]
    exact @vector ℕ B _
  constructor
  · rintro ⟨ψ,h,_,hr⟩
    have he : ψ = φ := fc_inj S Function.injective_id (h.trans eq.symm)
    subst ψ
    exact re.mp hr
  · exact fun h => ⟨φ,eq,fun _ => .rel R ts,re.mpr h⟩


open Classical in
private def flag (P : Prop) : ℕ := if P then 1 else 0

private def Test (P : Set ℕ → ℕ → Prop) :=
  Generated (fun X n => Part.some (flag (P X n)))

private theorem bounded {P : Set ℕ → ℕ → Prop} (hp : Test P)
    {b : ℕ → ℕ} (hb : Primrec b) :
    Test (fun X n => ∀ i < b n, P X (pairT n i)) := by
  let g : Family := fun _ _ => Part.some 1
  let t : Family := fun X z => Part.some (sndT (sndT z) *
    flag (P X (pairT (fstT z) (fstT (sndT z)))))
  have ht : Generated t := by
    unfold Test at hp
    have r := pre hp (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))
    have m : Primrec₂ (fun z a => sndT (sndT z) * a) :=
      Primrec.nat_mul.comp (sndT_pr.comp (sndT_pr.comp .fst)) .snd
    simpa only [t, Part.map_some] using withInput r m
  have eq (X : Set ℕ) (n j : ℕ) :
      iteration g t X n j = Part.some (flag (∀ i < j, P X (pairT n i))) := by
    induction j with
    | zero => simp [iteration,g,flag]
    | succ j ih =>
      rw [iteration, ih, Part.bind_some]
      simp only [t, Machine.left, Machine.right, Nat.forall_lt_succ_right]
      unfold flag
      split_ifs <;> first | rfl | simp_all
  have r := pre (generatedIteration g t (.pr _ (.const 1)) ht)
    (pairT_pr.comp Primrec.id hb)
  simpa only [Test, Machine.left, Machine.right, id_eq, eq] using r


private theorem same {a b : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Test (fun X z => a z ∈ X ↔ b z ∈ X) := by
  let eq := fun z => if fstT z = sndT z then 1 else (0 : ℕ)
  have he : Primrec eq := Primrec.ite (Primrec.eq.comp fstT_pr sndT_pr) (.const 1) (.const 0)
  have r := post ((pre Generated.ask ha).pair (pre Generated.ask hb)) he
  have aux (X : Set ℕ) (z : ℕ) :
      eq (pairT (Oracle.characteristic X (a z)) (Oracle.characteristic X (b z))) =
        flag (a z ∈ X ↔ b z ∈ X) := by
    by_cases h : a z ∈ X <;> by_cases k : b z ∈ X <;>
      simp [eq, Oracle.characteristic, Oracle.bit, flag, h, k]
  simpa only [Test, Part.bind_some, Part.map_some, aux] using r

private theorem queryPR (S : Signature L) : Primrec₂ (query S) := by
  have nd {f g : ℕ × ℕ → ℕ} (k : ℕ) (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun z => node k (f z) (g z)) :=
    node_pr.comp ((Primrec.const k).pair (hf.pair hg))
  exact nd 6 (.const _) (nd 0 (nd 1 .fst (.const 0)) (nd 0 (nd 1 .snd (.const 0)) (.const 0)))

open StringCodes

private def good (S : Signature L) (X : Set ℕ) (n : ℕ) :=
  ∀ i < length n, ∀ j < length n,
    2 * query S (fstT (read n i)) (fstT (read n j)) ∈ X ↔
    2 * query S (sndT (read n i)) (sndT (read n j)) + 1 ∈ X

private theorem goodTest (S : Signature L) : Test (good S) := by
  have i := read_pr.comp (fstT_pr.comp fstT_pr) (sndT_pr.comp fstT_pr)
  have j := read_pr.comp (fstT_pr.comp fstT_pr) sndT_pr
  have test := same (Primrec.nat_mul.comp (.const 2)
    ((queryPR S).comp (fstT_pr.comp i) (fstT_pr.comp j)))
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2)
    ((queryPR S).comp (sndT_pr.comp i) (sndT_pr.comp j))))
  simpa only [good, Machine.left, Machine.right, Nat.succ_eq_add_one] using!
    bounded (bounded test (length_pr.comp fstT_pr)) length_pr

private theorem good_iff (S : Signature L) (B A : L.Structure ℕ) (p : List ℕ) :
    good S (diagrams S B A) (code p) ↔ p ∈ patterns B A := by
  have even (U V : Set ℕ) (x : ℕ) : 2*x ∈ Oracle.join U V ↔ x ∈ U := by
    simp only [Oracle.join, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨y,h,e⟩|⟨y,h,e⟩)
      · rwa [show x = y by omega]
      · omega
    · exact fun h => .inl ⟨x,h,rfl⟩
  have odd (U V : Set ℕ) (x : ℕ) : 2*x+1 ∈ Oracle.join U V ↔ x ∈ V := by
    simp only [Oracle.join, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨y,h,e⟩|⟨y,h,e⟩)
      · omega
      · rwa [show x = y by omega]
    · exact fun h => .inr ⟨x,h,rfl⟩
  have rd (i : Fin p.length) : read (code p) i.val = p.get i := by
    simp [read_code, List.getD_eq_getElem?_getD, i.isLt]
  simp only [good, length_code, diagrams, even, odd, query_mem]
  constructor
  · intro h z hz w hw
    obtain ⟨i,rfl⟩ := List.get_of_mem hz
    obtain ⟨j,rfl⟩ := List.get_of_mem hw
    rw [← rd i, ← rd j]
    exact h i i.isLt j j.isLt
  · intro h i hi j hj
    rw [rd ⟨i,hi⟩, rd ⟨j,hj⟩]
    exact h _ (List.get_mem _ _) _ (List.get_mem _ _)


theorem backAndForth : Expected.backAndForth := by
  intro S
  have gen := goodTest S
  unfold Test at gen
  have m : Primrec₂ (fun n a : ℕ => (n+1)*a) :=
    Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd
  obtain ⟨e,he⟩ := (withInput gen m).uniform
  refine ⟨e,fun B A hb ha => ⟨?_,sys B A hb ha⟩⟩
  let X := diagrams S B A
  refine ⟨fun n => (n+1)*flag (good S X n), ?_, ?_⟩
  · intro n
    simp [he,X]
  · intro x
    constructor
    · rintro ⟨p,h,rfl⟩
      have ok : good S X (code p) := (good_iff S B A p).mpr h
      exact ⟨code p,by simp [flag,ok]⟩
    · rintro ⟨s,h⟩
      by_cases ok : good S X s
      · simp [flag,ok] at h
        subst x
        obtain ⟨p,rfl⟩ := code_surjective s
        exact ⟨p,(good_iff S B A p).mp ok,rfl⟩
      · simp [flag,ok] at h

theorem uniform : Expected.uniform := by
  intro S
  obtain ⟨e,he⟩ := backAndForth S
  obtain ⟨prog,hprog⟩ := C04_04.search.{0,0}
  have gen := pre generatedInterpreter (pairT_pr.comp (.const prog)
    (pairT_pr.comp (.const (pairT e (code []))) Primrec.id))
  obtain ⟨d,hd⟩ := gen.uniform
  refine ⟨d,?_⟩
  intro B A hb ha
  obtain ⟨en,hs⟩ := he B A hb ha
  obtain ⟨f,_,hf⟩ := hprog B A _ e _ [] en hs (by simp [patterns])
  refine ⟨f,fun n => ?_⟩
  simp only [hd, Machine.left, Machine.right]
  exact hf n

end
end PC2D1.FND05.UniformDLO
