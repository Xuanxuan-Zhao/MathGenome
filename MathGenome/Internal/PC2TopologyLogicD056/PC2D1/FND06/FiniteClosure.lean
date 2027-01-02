import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a3

/-!
# Closure at a finite stage of a nice tree (FND06-D01-09b1)

The tree induction uses the one-step theorem via `inductionOfStep`. The
one-step proof separates external completeness, closure from rank agreement,
and the proof of rank agreement. The latter uses the two directions of
`tracesAtSupport` and transports small enumerations by their membership
relations. The local recursion argument works on a subset of the available
index set, so it applies in the regular rank segments as well.
-/

open JointFoundations.FND02
open PC2D1.FND06.Iteration PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u
namespace PC2D1.FND06.FiniteClosure
noncomputable section

private theorem succUnique {X : Type u} {r : X → X → Prop} (e : ℕ → X)
    (zero : ∀ x, ¬r x (e 0))
    (next : ∀ n x, r x (e (n+1)) ↔ r x (e n) ∨ x = e n)
    (n : ℕ) (j : X) (hj : ∀ x, r x (e n) ↔ r x j ∨ x = j) :
    ∃ m, n = m+1 ∧ j = e m := by
  have lt := (hj j).mpr (.inr rfl)
  cases n with
  | zero => exact (zero _ lt).elim
  | succ n =>
    refine ⟨n,rfl,?_⟩
    rcases (next n j).mp lt with h|h
    · rcases (hj (e n)).mp ((next n _).mpr (.inr rfl)) with k|k
      · have no (m : ℕ) : ∀ x, r x (e m) → ¬r (e m) x := by
          induction m with
          | zero => exact fun x hx => (zero x hx).elim
          | succ m ih =>
            intro x hx hy
            have sub (i : ℕ) : ∀ z, r z (e i) → ∀ y, r y z → r y (e i) := by
              induction i with
              | zero => exact fun z hz => (zero z hz).elim
              | succ i hi =>
                intro z hz y h
                apply (next i y).mpr
                rcases (next i z).mp hz with a|rfl
                · exact .inl (hi _ a _ h)
                · exact .inl h
            have self := sub _ _ hx _ hy
            rcases (next m _).mp self with a|a
            · exact ih _ a ((next m _).mpr (.inr rfl))
            · have z := (next m (e m)).mpr (.inr rfl)
              rw [a] at z
              exact ih _ z z
        exact (no n j h k).elim
      · exact k.symm
    · exact h

private theorem internalToExternal {M : Type u} {B : Base M M}
    (E : Extender B) (closed : CountablyClosed ⟨M,⟨B.κ⟩,B.r⟩) :
    ExternalComplete E.toShort := by
  intro A h
  obtain ⟨b,hb⟩ := h
  obtain ⟨w,hw,H⟩ := E.complete
  obtain ⟨e,ran,z,s,lists⟩ := closed w hw
  have ew (n) : B.r (e n) w := (ran _).mpr ⟨n,rfl⟩
  choose a d ha hd _ using fun n => E.codes.1 (A n)
  obtain ⟨g,hg,ga⟩ := lists a
  let c := fun n => tuple B.large.pair n (fun i => b i.val)
  obtain ⟨u,hu,gu⟩ := lists (fun n => (b n).val)
  obtain ⟨v,hv,gv⟩ := lists (fun n => (c n).val)
  have inp : ∀ i, B.r i w → ∃ x, Core.graphValue B.r g i x ∧ ∃ X : B.Input, Names x X.val := by
    intro i hi
    obtain ⟨n,rfl⟩ := (ran i).mp hi
    exact ⟨_,ga n,_,ha n⟩
  have br := H g hg inp (by
    refine ⟨u,v,hu,hv,?_⟩
    intro i hi
    obtain ⟨n,rfl⟩ := (ran i).mp hi
    refine ⟨b n,c n,gu n,gv n,⟨_,ga n,A n,ha n,hb n⟩,?_,?_⟩
    · intro h0
      cases n with
      | zero => rfl
      | succ n => exact (h0 _ ((s n _).mpr (.inr rfl))).elim
    · intro j hj
      obtain ⟨m,rfl,rfl⟩ := succUnique e z s n j hj
      exact ⟨c m,gv m,rfl⟩)
  obtain ⟨l,k,_,hk,t⟩ := br
  choose x y hx hy ht hz hs using fun n => t _ (ew n)
  have eq (n) : tuple B.small.pair n (fun i => x i.val) = y n := by
    induction n with
    | zero => exact (hz 0 z).symm
    | succ n ih =>
      obtain ⟨p,hp,he⟩ := hs (n+1) _ (s n)
      have ep : p = y n := Subtype.ext ((hk.1.2 _ (ew n)).unique hp (hy n))
      rw [he,ep,← ih]
      rfl
  refine ⟨x,fun n => ?_⟩
  obtain ⟨q,hq,f⟩ := ht n
  have hqa := (hg.1.2 _ (ew n)).unique hq (ga n)
  rw [eq]
  exact ((ha n).2 _).mp (hqa ▸ f)

theorem complete : Expected.complete.{u} := by
  intro S P T A _ closed
  have cl : CountablyClosed ⟨S.X,⟨A.B.κ⟩,A.B.r⟩ := by
    rw [A.supply]
    exact closed
  have C := internalToExternal A.E cl
  intro X h
  choose Y hY using fun n => (show ∃ Y : (ChangeBase.supplier A.B).Input,
    (X n).val = Y.val from ⟨⟨_,(A.agree _).mp (X n).property⟩,rfl⟩)
  obtain ⟨b,hb⟩ := h
  obtain ⟨x,hx⟩ := C Y ⟨b,fun n => by
    have hh := hb n
    rw [A.uses _ _ (hY n)] at hh
    exact hh⟩
  exact ⟨x,fun n => by rw [hY]; exact hx n⟩

theorem founded : Expected.founded.{u} := by
  intro S P T A ext cl wf
  have W := (D01_09a1.ultrapowerTheorem A.fragment A.F A.rank).2
    (A.parent.symm ▸ wf) (complete A ext cl)
  rw [wellFounded_iff_isEmpty_descending_chain] at W ⊢
  constructor
  rintro ⟨f,hf⟩
  apply W.false
  refine ⟨A.repr.symm ∘ f,fun n => ?_⟩
  apply (A.iso (Core.mem (0 : Fin 2) 1) ![A.repr.symm (f (n+1)), A.repr.symm (f n)]).mpr
  change T.r (A.repr (A.repr.symm _)) (A.repr (A.repr.symm _))
  simpa using hf n

variable {S P T : Stage.{u}}

theorem localOfZFC (H : SetTheory.models S.r Core.ZFC) (a : S.X) :
    LocalTheory S a := by
  have Z : Core.modelsZF S.r := fun p hp => H p (.inr hp)
  have ac := H Core.choiceAx (.inl rfl)
  constructor
  · intro p hp
    rcases hp with h|h
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h
      all_goals subst p
      all_goals first | exact ac | apply Z; left; left; simp
    · exact Z _ (.inl (.inr h))
  · intro n p v
    refine ⟨collectionScheme S.r Z p v a,fun tot => ?_⟩
    obtain ⟨f,hf,w⟩ := Los.chooseGraph Z ac p v tot
    refine ⟨f,hf,fun i hi => ?_⟩
    obtain ⟨y,hy⟩ := (hf.1.2 i hi).exists
    exact ⟨y,hy,w i hi y hy⟩

theorem modelsStep {n k} {Z : L.Theory} (A : Step n k S P T)
    (H : SetTheory.models P.r Z) : SetTheory.models T.r Z := by
  intro p hp
  let q : TupleForm 0 := FirstOrder.Language.Formula.relabel (fun x => nomatch x) p
  have e := Iteration.elementary A q default
  have r (X : Stage.{u}) (v : Fin 0 → X.X) :
      Core.satisfies X.r q v ↔ Core.satisfies X.r p default := by
    let _ := Core.interpret X.r
    refine FirstOrder.Language.Formula.realize_relabel.trans ?_
    rw [Subsingleton.elim (v ∘ (fun x : Empty => nomatch x)) (default : Empty → X.X)]
    rfl
  exact (r T _).mp (e.mp ((r P _).mpr (H _ hp)))

theorem rankSmaller {a : S.X} {b : T.X} (oa : IsOrdinal S.r a)
    (h : Smaller (S := S) (T := T) a b) {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}}
    (hc : Mostowski.Images S.r c) (hd : Mostowski.Images T.r d) :
    (c a).rank < (d b).rank := by
  obtain ⟨t,ht,e,he⟩ := h
  have tr := ((ordinalRealize S.r (fun _ => a) ()).2.1.mp oa).1
  suffices (c a).rank ≤ (d t).rank from
    this.trans_lt (ZFSet.rank_lt_of_mem ((hd _ _).mpr ⟨_,ht,rfl⟩))
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (hc _ _).mp hz
  have aux (y : Below S.r a) : (c y.val).rank ≤ (d (e y).val).rank := by
    induction y using (InvImage.wf (fun i : Below S.r a => (c i.val).rank) wellFounded_lt).induction with
    | h y ih =>
      apply ZFSet.rank_le_iff.mpr
      intro w hw
      obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hw
      let j : Below S.r a := ⟨i,tr _ y.property _ hi⟩
      have hlt : (c i).rank < (c y.val).rank := ZFSet.rank_lt_of_mem hw
      exact (ih j hlt).trans_lt (ZFSet.rank_lt_of_mem
        ((hd _ _).mpr ⟨_,(he j y).mp hi,rfl⟩))
  exact (aux ⟨x,hx⟩).trans_lt (ZFSet.rank_lt_of_mem
    ((hd _ _).mpr ⟨_,(e ⟨x,hx⟩).property,rfl⟩))

theorem room {a : S.X} (ha : Inaccessible S a) (cl : CountablyClosed S)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c)
    {β : Ordinal.{u}} (h : β < (c a).rank) : β + Ordinal.omega0 ≤ (c a).rank := by
  obtain ⟨w,hw,lt⟩ := ha.2.1
  obtain ⟨e,ran,_,_,lists⟩ := cl w ((UP.omegaReal _).mpr hw)
  have next (α : Ordinal.{u}) (hα : α < (c a).rank) : α + 1 < (c a).rank := by
    obtain ⟨z,hz,hb⟩ := ZFSet.lt_rank_iff.mp hα
    obtain ⟨x,hx,rfl⟩ := (hc _ _).mp hz
    obtain ⟨g,hg,v⟩ := lists (fun _ => x)
    obtain ⟨b,hb',bound⟩ := ha.2.2.1 w lt g hg (by
      intro i y hi hy
      obtain ⟨n,rfl⟩ := (ran _).mp hi
      rwa [(hg.1.2 _ hi).unique hy (v n)])
    have xb := bound _ _ ((ran _).mpr ⟨0,rfl⟩) (v 0)
    have q : α < (c b).rank :=
      hb.trans_lt (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,xb,rfl⟩))
    exact (Order.succ_le_of_lt q).trans_lt
      (ZFSet.rank_lt_of_mem ((hc _ _).mpr ⟨_,hb',rfl⟩))
  apply (Ordinal.add_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mpr
  intro d hd
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hd
  apply le_of_lt
  induction n with
  | zero => simpa
  | succ n ih => simpa [Nat.cast_succ,← add_assoc] using next _ (ih (Ordinal.natCast_lt_omega0 n))

theorem commonSelf (g : Good S) (a : S.X) (δ) : Common S S a δ := by
  intro c d hc hd z _
  have eq : d = c := funext (Mostowski.restriction S.r S.r g.1 id
    (fun _ _ => by simp) c d hc hd)
  rw [eq]

theorem commonTrans {a : S.X} {b : P.X} (g : Good P) (oa : IsOrdinal S.r a)
    (sm : Smaller (S := S) (T := P) a b)
    (x : Common S P a 0) (y : Common P T b 0) : Common S T a 0 := by
  obtain ⟨_,p,_,hp,_⟩ := Mostowski.externalCollapse P.r g.1 g.2.1
  intro c d hc hd z hz
  refine (x c p hc hp z hz).trans (y p d hp hd z ?_)
  rw [add_zero] at hz ⊢
  exact hz.trans (rankSmaller oa sm hc hp)

section Trees
variable {D : ℕ → Prop} (t : Tree.{u} D)
def Past (n : ℕ) := ∀ i, i < n → ∀ a : t.Act i, t.At i a →
  Common (t.M i) (t.M n) a.B.support 0

private theorem padEq {n k} (s : Step n k S P T) (h : s.data = none) : S = T := by
  cases s with
  | pad => rfl
  | use => contradiction

theorem pads {k i} (ki : k ≤ i) (dom : ∀ j, j < i → D j)
    (none : ∀ l, k ≤ l → l < i → ∀ c, ¬t.At l c) : t.M k = t.M i := by
  induction i,ki using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have di := dom i (by omega)
    refine (ih (fun j hj => dom j (by omega))
      (fun l hl li => none l hl (by omega))).trans (padEq (t.step i di) ?_)
    cases e : (t.step i di).data with
    | none => rfl
    | some a => exact (none i hi (by omega) a ⟨di,e⟩).elim

theorem sharedAtJump (nice : t.Nice) (marked : t.Marked) {n} (past : Past t n)
    (dom : ∀ i, i < n → D i) (good : ∀ i, i ≤ n → Good (t.M i))
    (a : t.Act n) (ha : t.At n a) (le : t.parent n ≤ n) :
    Common (t.M n) (t.M (t.parent n)) a.B.κ Ordinal.omega0 := by
  let crit : (t.M n).X := a.B.κ
  change Common _ _ crit _
  rcases le.eq_or_lt with h|h
  · rw [h]
    exact commonSelf (good n le_rfl) _ _
  obtain ⟨i,hi,lt,b,hb,empty,sm⟩ := marked n a ha h
  rw [pads t hi (fun j hj => dom j (hj.trans lt)) empty]
  intro c d hc hd z hz
  have oa : IsOrdinal (t.M n).r a.B.κ := by rw [← a.supply]; exact a.B.small.ord
  have bound := room (nice.1 i b hb).1 (good i lt.le).2.2 hd (rankSmaller oa sm hc hd)
  exact (past i lt b hb d c hd hc z (by rw [add_zero]; exact hz.trans_le bound)).symm

private theorem alternatives {n k} (s : Step n k S P T) :
    S = T ∧ s.data = none ∨ k ≤ n ∧ ∃ a, s.data = some a := by
  cases s with
  | pad => exact .inl ⟨rfl,rfl⟩
  | use h a => exact .inr ⟨h,a,rfl⟩

/-- Reduce the full finite induction to the single active successor theorem.
The invariant records agreement with every earlier active supplier. -/
theorem inductionOfStep (active : Expected.step.{u}) : Expected.stages.{u} := by
  intro D t nice marked Z g C n dom
  let R := fun i => SetTheory.models (t.M i).r Core.ZFC ∧
    Good (t.M i) ∧ ThroughContinuum (t.M i)
  suffices R n ∧ Past t n from this.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨⟨Z,g,C⟩,fun i hi => by omega⟩
    | succ n =>
      have prev (i) (hi : i ≤ n) := ih i (by omega) (fun j hj => dom j (by omega))
      obtain ⟨⟨Zn,gn,Cn⟩,past⟩ := prev n le_rfl
      have dn := dom n (by omega)
      rcases alternatives (t.step n dn) with ⟨eq,no⟩|⟨le,a,e⟩
      · constructor
        · unfold R
          rw [← eq]
          exact ⟨Zn,gn,Cn⟩
        · intro i hi b hb
          rw [← eq]
          rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
          · obtain ⟨_,h⟩ := hb
            rw [no] at h
            contradiction
          exact past i lt b hb
      · have ha : t.At n a := ⟨dn,e⟩
        obtain ⟨Zk,gk,Ck⟩ := (prev _ le).1
        have com := sharedAtJump t nice marked past (fun i hi => dom i (by omega))
          (fun i hi => (prev i hi).1.2.1) a ha le
        obtain ⟨gt,ct,clos⟩ := active a (nice.1 _ _ ha) gn gk
          (localOfZFC Zn _) (localOfZFC Zk _) com
        refine ⟨⟨modelsStep (t.step n dn) Zk,gt,clos Cn Ck⟩,?_⟩
        intro i hi b hb
        rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|lt
        · obtain ⟨_,h⟩ := hb
          have ab := Option.some.inj (e.symm.trans h)
          subst b
          exact ct
        exact commonTrans gn (nice.1 _ _ hb).1.1 (nice.2 _ _ lt _ _ hb ha)
          (past i lt b hb) ct

end Trees
section Evaluation
open FirstOrder.Language
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private def lookup {α : Type} (f b i y : α) : Form α :=
  Core.exist (Core.exist (Core.eval (some (some f)) (some (some i)) (some none) ⊓
    Core.eval (some (some b)) (some (some i)) none ⊓
    Core.eval (some none) none (some (some y))))

private def Read (S : Stage) (f b i y : S.X) :=
  ∃ a x, Core.graphValue S.r f i a ∧ Core.graphValue S.r b i x ∧ Core.graphValue S.r a x y

private theorem readReal {α : Type} (S : Stage) (f b i y : α) (v : α → S.X) :
    @Formula.Realize L S.X (Core.interpret S.r) α (lookup f b i y) v ↔
      Read S (v f) (v b) (v i) (v y) := by
  simp only [lookup,Read,existClause,Formula.realize_inf,evalReal,Option.elim,and_assoc]

private def valid {α : Type} (f b i y : α) : Form α :=
  (Core.exist (lookup (some f) (some b) (some i) none)).imp (lookup f b i y)

private def Batch (S : Stage) (k : S.X) :=
  ∀ f b : S.X, ∃ g, Core.graphOn S.r g k ∧
    ∀ i, S.r i k → ∃ y, Core.graphValue S.r g i y ∧ ((∃ z, Read S f b i z) → Read S f b i y)

private theorem batchBase {k : S.X} (h : LocalTheory S k) : Batch S k := by
  intro f b
  let p : BinaryForm (Fin 2) := valid (some (some 0)) (some (some 1)) (some none) none
  have eq (i y : S.X) : Core.satisfies S.r p
      (fun j => j.elim y (fun l => l.elim i ![f,b])) ↔
      ((∃ z, Read S f b i z) → Read S f b i y) := by
    simp only [Core.satisfies,p,valid,Formula.realize_imp,existClause,readReal,Option.elim]
    rfl
  obtain ⟨g,hg,v⟩ := (h.2 2 p ![f,b]).2 (by
    intro i _
    by_cases a : ∃ z, Read S f b i z
    · obtain ⟨z,hz⟩ := a
      exact ⟨z,(eq i z).mpr (fun _ => hz)⟩
    · exact ⟨k,(eq i k).mpr (fun e => (a e).elim)⟩)
  refine ⟨g,hg,fun i hi => ?_⟩
  obtain ⟨y,hy,q⟩ := v i hi
  exact ⟨y,hy,(eq i y).mp q⟩

local notation "z0" => none
local notation "z1" => some none
local notation "z2" => some (some none)
local notation "z3" => some (some (some none))
local notation "z4" => some (some (some (some none)))

private def batchFormula : TupleForm 1 :=
  Core.univ (Core.univ (Core.exist (Core.functionGraph z0 (some (some (some 0))) ⊓
    Core.ball (some (some (some 0))) (Core.exist (Core.eval z2 z1 z0 ⊓
      valid z4 z3 z1 z0)))))

private theorem batchReal (S : Stage) (v : Fin 1 → S.X) :
    Core.satisfies S.r batchFormula v ↔ Batch S (v 0) := by
  simp only [Core.satisfies,batchFormula,Batch,valid,Core.ball,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,realGraph,memReal,evalReal,readReal,Option.elim]

private theorem batchTarget (A : Active S P T) (h : LocalTheory P A.B.cut) :
    Batch T (A.map A.B.cut) := by
  have el : SetTheory.elementary P.r T.r A.map := Iteration.elementary (Step.use (n := 0) le_rfl A)
  exact (batchReal T (A.map ∘ (fun _ => A.B.cut))).mp
    ((el batchFormula _).mp ((batchReal P _).mpr (batchBase h)))

private theorem fstUnique {x y a b z : S.X} (h : Core.kuratowski S.r x y z)
    (k : Core.kuratowski S.r a b z) : x = a := by
  obtain ⟨s,hs,p,_,hp⟩ := h
  obtain ⟨t,ht,q,hq,hz⟩ := k
  have hsa : S.r a s := by
    rcases (hz s).mp ((hp _).mpr (.inl rfl)) with rfl|rfl
    · exact (ht _).mpr (.inl rfl)
    · exact (hq _).mpr (.inl rfl)
  exact ((hs _).mp hsa).elim Eq.symm Eq.symm

private theorem shrink (A : Active S P T) (h : LocalTheory P A.B.cut)
    {g : T.X} (hg : Core.graphOn T.r g (A.map A.B.cut)) (a : T.X)
    (sub : ∀ i, T.r i a → T.r i (A.map A.B.cut)) :
    ∃ f, Core.graphOn T.r f a ∧ ∀ i y, T.r i a → Core.graphValue T.r g i y →
      Core.graphValue T.r f i y := by
  have th := modelsStep (Step.use (n := 0) le_rfl A) h.1
  let p : Form (Option (Fin 2)) := Core.restrictedEntry (some 0) (some 1) none
  obtain ⟨f,hf⟩ := (separationSemantics T.r p).mp
    (th _ (.inr ⟨2,p,rfl⟩)) g ![g,a]
  have pair (z) : T.r z f ↔ T.r z g ∧ ∃ i, T.r i a ∧ ∃ y, Core.kuratowski T.r i y z := by
    have r : Core.satisfies T.r p (fun i => i.elim z ![g,a]) ↔
        T.r z g ∧ ∃ i, T.r i a ∧ ∃ y, Core.kuratowski T.r i y z :=
      (graphFormulas T.r (fun i => i.elim z ![g,a]) (some 0) (some 1) none).2.2.2.2.2.2.2.1
    exact (hf z).trans ⟨fun u => r.mp u.2,fun u => ⟨u.1,r.mpr u⟩⟩
  have back {i y} (hy : Core.graphValue T.r f i y) :
      T.r i a ∧ Core.graphValue T.r g i y := by
    obtain ⟨z,hz,k⟩ := hy
    obtain ⟨m,j,hj,w,kw⟩ := (pair _).mp hz
    exact ⟨(fstUnique (S := T) k kw).symm ▸ hj,z,m,k⟩
  have forth (i y) (hi : T.r i a) (hy : Core.graphValue T.r g i y) :
      Core.graphValue T.r f i y := by
    obtain ⟨z,hz,k⟩ := hy
    exact ⟨z,(pair z).mpr ⟨hz,i,hi,y,k⟩,k⟩
  have total (i) (hi : T.r i a) : ∃! y, Core.graphValue T.r f i y := by
    obtain ⟨y,hy,un⟩ := hg.1.2 i (sub i hi)
    exact ⟨y,forth i y hi hy,fun z hz => un z (back hz).2⟩
  exact ⟨f,⟨⟨fun i => ⟨fun hi => (total i hi).exists,fun ⟨_,hy⟩ => (back hy).1⟩,total⟩,
    fun z hz => ((pair z).mp hz).2⟩,forth⟩

def Lists (S : Stage) (a : S.X) := ∀ f : Below S.r a → S.X,
  ∃ g, Core.graphOn S.r g a ∧ ∀ i, Core.graphValue S.r g i.val (f i)

theorem activeElementary (A : Active S P T) : SetTheory.elementary P.r T.r A.map :=
  Iteration.elementary (Step.use (n := 0) le_rfl A)

theorem activeExt (A : Active S P T) (h : LocalTheory P A.B.cut) : Ext T := by
  have th := modelsStep (Step.use (n := 0) le_rfl A) h.1
  exact (extensionalitySemantics T.r).mp (th _ (.inl (by simp)))

theorem activeGenerators (A : Active S P T) :
    ∃ seed : A.B.Lg → T.X,
      (∀ b y, T.r y (seed b) ↔ ∃ a : A.B.Lg, A.B.r a.val b.val ∧ y = seed a) ∧
      (∀ i : A.B.K, A.map (ground (B := A.B) i) = seed (A.B.lift i)) ∧
      ∀ y, ∃ (f : Fn A.B) (b : A.B.Lg), Core.graphValue T.r (A.map f.val) (seed b) y ∧
        ∀ z, Core.graphValue T.r (A.map f.val) (seed b) z → z = y := by
  obtain ⟨c,j',hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨I',H'⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j' hc hj
  have eq (x) : A.map x = A.repr (j' x) := by
    unfold Active.map
    rw [hj x ⟨A.B.κ,A.B.lt⟩]
    apply congrArg A.repr
    apply (same A.fragment A.F A.rank _ _).mpr
    apply (eqIff A.fragment A.F _ _).mpr
    exact (bigTrue A.F).mono fun w _ => (A.constant x _).trans (hc x _).symm
  let seed := fun b => name A.F A.rank (I',b)
  refine ⟨A.repr ∘ seed,?_,fun i => (eq _).trans (congrArg A.repr (H'.fixed i)),?_⟩
  · intro b y
    obtain ⟨x,rfl⟩ := A.repr.surjective y
    have m : edge A.F A.rank x (seed b) ↔ T.r (A.repr x) (A.repr (seed b)) :=
      A.iso (Core.mem (0 : Fin 2) 1) ![x,seed b]
    simp only [Function.comp_apply,← m,A.repr.injective.eq_iff]
    exact H'.initial b x
  · intro y
    obtain ⟨x,rfl⟩ := A.repr.surjective y
    obtain ⟨f,b,hx⟩ := H'.generated x
    let : Nonempty (Ult A.F A.rank) := ⟨x⟩
    have ev (w) : Core.graphValue (edge A.F A.rank) (j' f.val) (seed b) w ↔
        Core.graphValue T.r (A.map f.val) (A.repr (seed b)) (A.repr w) := by
      rw [eq]
      have q := A.iso (Core.eval (0 : Fin 3) 1 2) ![j' f.val,seed b,w]
      simp only [Core.truth,evalReal] at q
      exact q
    refine ⟨f,b,(ev _).mp hx,?_⟩
    intro z hz
    obtain ⟨w,rfl⟩ := A.repr.surjective z
    exact congrArg A.repr (((H'.evaluation _ _ _).mp ((ev _).mpr hz)).trans
      ((H'.evaluation _ _ _).mp hx).symm)

def SeedData (A : Active S P T) (seed : A.B.Lg → T.X) :=
  (∀ b y, T.r y (seed b) ↔ ∃ a : A.B.Lg, A.B.r a.val b.val ∧ y = seed a) ∧
  (∀ i : A.B.K, A.map (ground (B := A.B) i) = seed (A.B.lift i)) ∧
  ∀ y, ∃ (f : Fn A.B) (b : A.B.Lg), Core.graphValue T.r (A.map f.val) (seed b) y ∧
    ∀ z, Core.graphValue T.r (A.map f.val) (seed b) z → z = y

theorem assemble (A : Active S P T) (h : LocalTheory P A.B.cut)
    (seed : A.B.Lg → T.X) (H : SeedData A seed) (a : A.B.K)
    (L : Lists P (ground (B := A.B) a))
    (seeds : ∀ b : Below T.r (seed (A.B.lift a)) → A.B.Lg,
      ∃ g, Core.graphOn T.r g (seed (A.B.lift a)) ∧
        ∀ i, Core.graphValue T.r g i.val (seed (b i))) :
    Lists T (seed (A.B.lift a)) := by
  let p := ground (B := A.B) a
  let t := seed (A.B.lift a)
  have e : SetTheory.elementary P.r T.r A.map := activeElementary A
  have mem (x y) : P.r x y ↔ T.r (A.map x) (A.map y) :=
    e (Core.mem (0 : Fin 2) 1) ![x,y]
  have eq : A.map p = t := H.2.1 a
  let J : Below P.r p → Below T.r t := fun i => ⟨A.map i.val,eq ▸ (mem _ _).mp i.property⟩
  have onto : Function.Surjective J := by
    intro y
    obtain ⟨b,hb,hy⟩ := (H.1 (A.B.lift a) _).mp y.property
    let i : A.B.K := ⟨b.val,SeedOrdinal.transitive A.B.small.ord _ a.property _ hb⟩
    have sub : P.r (ground (B := A.B) i) p := by
      rw [← A.parent]
      exact (A.B.sameOrder _ _).mpr hb
    exact ⟨⟨_,sub⟩,Subtype.ext ((H.2.1 i).trans hy.symm)⟩
  intro xs
  choose f b hf uniq using fun i => H.2.2 (xs i)
  obtain ⟨B,gB,vB⟩ := seeds b
  obtain ⟨F,gF,vF⟩ := L (fun i => (f (J i)).val)
  have gf : Core.graphOn T.r (A.map F) t := by
    rw [← eq]
    have q := e (Core.functionGraph (0 : Fin 2) 1) ![F,p]
    simp only [Core.satisfies,realGraph] at q
    exact q.mp gF
  have vf (i : Below T.r t) : Core.graphValue T.r (A.map F) i.val (A.map (f i).val) := by
    obtain ⟨j,rfl⟩ := onto i
    have q := e (Core.eval (0 : Fin 3) 1 2) ![F,j.val,(f (J j)).val]
    simp only [Core.satisfies,evalReal] at q
    exact q.mp (vF j)
  have sub (x) (hx : T.r x t) : T.r x (A.map A.B.cut) := by
    obtain ⟨j,hj⟩ := onto ⟨x,hx⟩
    have hp : A.map j.val = x := congrArg Subtype.val hj
    rw [← hp]
    apply (mem _ _).mp
    have r : Core.transSet P.r A.B.cut := A.parent ▸ SeedOrdinal.transitive A.B.ground.ord
    exact r p (by rw [← A.parent]; exact (A.B.identify a).property) _ j.property
  obtain ⟨g,hg,vg⟩ := batchTarget A h (A.map F) B
  obtain ⟨u,hu,vu⟩ := shrink A h hg t sub
  refine ⟨u,hu,fun i => vu _ _ i.property ?_⟩
  obtain ⟨y,hy,vy⟩ := vg _ (sub i.val i.property)
  obtain ⟨m,n,hm,hn,w⟩ := vy ⟨_,_,_,vf i,vB i,hf i⟩
  rw [(gf.1.2 _ i.property).unique hm (vf i),(gB.1.2 _ i.property).unique hn (vB i)] at w
  exact (uniq i y w) ▸ hy

end Evaluation

section Collapse
variable {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c)
include hc ic

theorem memCollapse {x y : S.X} : c x ∈ c y ↔ S.r x y := by
  rw [hc]
  exact ⟨fun ⟨z,hz,e⟩ => ic e ▸ hz,fun h => ⟨_,h,rfl⟩⟩

theorem twoCollapse {x y z : S.X} : Core.twoSet S.r x y z ↔ c z = {c x,c y} := by
  constructor
  · intro h
    ext w
    rw [hc,ZFSet.mem_pair]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((h v).mp hv).imp (congrArg c) (congrArg c)
    · rintro (rfl|rfl)
      · exact ⟨_,(h _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(h _).mpr (.inr rfl),rfl⟩
  · intro e v
    rw [← memCollapse hc ic,e,ZFSet.mem_pair,ic.eq_iff,ic.eq_iff]

theorem pairCollapse {x y z : S.X} :
    Core.kuratowski S.r x y z ↔ c z = ZFSet.pair (c x) (c y) := by
  unfold Core.kuratowski ZFSet.pair
  simp only [twoCollapse hc ic,ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨s,hs,p,hp,h⟩
    rw [h,hs,hp]
  · intro h
    obtain ⟨s,_,hs⟩ := (hc z _).mp (h.symm ▸ (ZFSet.mem_pair.mpr (.inl rfl) :
      ({c x} : ZFSet) ∈ ({{c x},{c x,c y}} : ZFSet)))
    obtain ⟨p,_,hp⟩ := (hc z _).mp (h.symm ▸ (ZFSet.mem_pair.mpr (.inr rfl) :
      ({c x,c y} : ZFSet) ∈ ({{c x},{c x,c y}} : ZFSet)))
    exact ⟨s,hs,p,hp,by rw [hs,hp,h]⟩

theorem graphCollapse {a g : S.X} {f : Below S.r a → S.X} :
    (Core.graphOn S.r g a ∧ ∀ i, Core.graphValue S.r g i.val (f i)) ↔
    ∀ z, z ∈ c g ↔ ∃ i, z = ZFSet.pair (c i.val) (c (f i)) := by
  constructor
  · rintro ⟨G,V⟩ z
    rw [hc]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨x,hx,y,h⟩ := G.2 _ hw
      let i : Below S.r a := ⟨x,hx⟩
      have e := (G.1.2 _ hx).unique (show Core.graphValue S.r g x y from ⟨w,hw,h⟩) (V i)
      exact ⟨i,by rw [← e]; exact (pairCollapse hc ic).mp h⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨w,hw,h⟩ := V i
      exact ⟨w,hw,(pairCollapse hc ic).mp h⟩
  · intro q
    have val (i : Below S.r a) : Core.graphValue S.r g i.val (f i) := by
      obtain ⟨w,hw,h⟩ := (hc g _).mp ((q _).mpr ⟨i,rfl⟩)
      exact ⟨_,hw,(pairCollapse hc ic).mpr h⟩
    have back (x y) (h : Core.graphValue S.r g x y) :
        ∃ i, x = i.val ∧ y = f i := by
      obtain ⟨w,hw,h⟩ := h
      obtain ⟨i,hi⟩ := (q _).mp ((memCollapse hc ic).mpr hw)
      obtain ⟨u,v⟩ := ZFSet.pair_inj.mp (((pairCollapse hc ic).mp h).symm.trans hi)
      exact ⟨i,ic u,ic v⟩
    refine ⟨⟨⟨fun x => ⟨fun hx => ⟨_,val ⟨x,hx⟩⟩,?_⟩,?_⟩,?_⟩,val⟩
    · rintro ⟨y,hy⟩
      obtain ⟨i,rfl,_⟩ := back _ _ hy
      exact i.property
    · intro x hx
      refine ⟨_,val ⟨x,hx⟩,fun y hy => ?_⟩
      obtain ⟨i,rfl,rfl⟩ := back _ _ hy
      rfl
    · intro w hw
      obtain ⟨i,hi⟩ := (q _).mp ((memCollapse hc ic).mpr hw)
      exact ⟨_,i.property,_,(pairCollapse hc ic).mpr hi⟩
end Collapse

theorem seedCollapse (A : Active S P T) (seed : A.B.Lg → T.X) (H : ∀ b y, T.r y (seed b) ↔ ∃ a : A.B.Lg, A.B.r a.val b.val ∧ y = seed a)
    (wf : WellFounded S.r) {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}}
    (hc : Mostowski.Images S.r c) (hd : Mostowski.Images T.r d) (b : A.B.Lg) :
    d (seed b) = c b.val := by
  have w : WellFounded A.B.r := A.supply.symm ▸ wf
  induction b using (InvImage.wf (fun x : A.B.Lg => x.val) w).induction with
  | h b ih =>
    ext z
    rw [hd,hc,← A.supply]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (H b y).mp hy
      exact ⟨_,ha,(ih a ha).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let a : A.B.Lg := ⟨x,SeedOrdinal.transitive A.B.large.ord _ b.property _ hx⟩
      exact ⟨_,(H b _).mpr ⟨a,hx,rfl⟩,ih a hx⟩

theorem seedListBound {a ρ g : S.X} (ha : S.r a ρ) (hρ : Inaccessible S ρ)
    (cl : CountablyClosed S) (f : Below S.r a → Below S.r ρ)
    (hg : Core.graphOn S.r g a) (v : ∀ i, Core.graphValue S.r g i.val (f i).val)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c) :
    (c g).rank < (c ρ).rank := by
  obtain ⟨b,hb,bd⟩ := hρ.2.2.1 a ha g hg (by
    intro x y hx hy
    rw [(hg.1.2 _ hx).unique hy (v ⟨x,hx⟩)]
    exact (f _).property)
  let β := max (c a).rank (c b).rank
  have lt : β < (c ρ).rank := max_lt (ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr ha))
    (ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr hb))
  have gr : (c g).rank ≤ β + 1 + 1 := by
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨i,rfl⟩ := (graphCollapse hc ic (f := fun i => (f i).val)).mp ⟨hg,v⟩ z |>.mp hz
    have l : (c i.val).rank < β :=
      (ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr i.property)).trans_le (le_max_left _ _)
    have r : (c (f i).val).rank < β :=
      (ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr (bd _ _ i.property (v i)))).trans_le
        (le_max_right _ _)
    simp only [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,max_lt_iff]
    have ll := Order.succ_le_of_lt l
    have rr := Order.succ_le_of_lt r
    exact ⟨(Order.succ_le_succ ll).trans_lt (Order.lt_succ _),
      (Order.succ_le_succ (max_le ll rr)).trans_lt (Order.lt_succ _)⟩
  apply gr.trans_lt
  apply lt_of_lt_of_le _ (room hρ cl hc lt)
  rw [add_assoc]
  exact add_lt_add_right (by simpa [one_add_one_eq_two] using Ordinal.natCast_lt_omega0.{u} 2) _

theorem transferSeedList (A : Active S P T) (nice : A.Nice)
    (seed : A.B.Lg → T.X) (H : SeedData A seed)
    (gs : Good S) (wt : WellFounded T.r) (et : Ext T)
    (com : Common S T A.B.support 0) (a : A.B.K) (L : Lists S a.val)
    (b : Below T.r (seed (A.B.lift a)) → A.B.Lg) :
    ∃ g, Core.graphOn T.r g (seed (A.B.lift a)) ∧
      ∀ i, Core.graphValue T.r g i.val (seed (b i)) := by
  obtain ⟨_,c,cs,hc,_⟩ := Mostowski.externalCollapse S.r gs.1 gs.2.1
  obtain ⟨_,d,ct,hd,_⟩ := Mostowski.externalCollapse T.r wt et
  have eq := seedCollapse A seed H.1 gs.1 hc hd
  have ex (x : Below S.r a.val) : ∃ y : Below T.r (seed (A.B.lift a)), d y.val = c x.val := by
    have m : c x.val ∈ d (seed (A.B.lift a)) := by rw [eq]; exact (memCollapse hc cs.2.2.1).mpr x.property
    obtain ⟨y,hy,ey⟩ := (hd _ _).mp m
    exact ⟨⟨_,hy⟩,ey⟩
  choose j hj using ex
  have onto : Function.Surjective j := by
    intro y
    have m := (memCollapse hd ct.2.2.1).mpr y.property
    rw [eq] at m
    obtain ⟨x,hx,ex⟩ := (hc _ _).mp m
    exact ⟨⟨x,hx⟩,Subtype.ext (ct.2.2.1 ((hj _).trans ex))⟩
  let f : Below S.r a.val → Below S.r A.B.support :=
    fun i => ⟨(b (j i)).val,by rw [← A.supply]; exact (b (j i)).property⟩
  obtain ⟨g,hg,v⟩ := L (fun i => (f i).val)
  have m : S.r a.val A.B.support := by rw [← A.supply]; exact (A.B.lift a).property
  have bound := seedListBound m nice.1 gs.2.2 f hg v hc cs.2.2.1
  obtain ⟨u,hu⟩ := (com c d hc hd _ (by rw [add_zero]; exact bound)).mp ⟨g,rfl⟩
  refine ⟨u,(graphCollapse hd ct.2.2.1 (f := fun i => seed (b i))).mpr ?_⟩
  intro z
  rw [hu,(graphCollapse hc cs.2.2.1 (f := fun i => (f i).val)).mp ⟨hg,v⟩ z]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨j i,by rw [hj,eq]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨i,rfl⟩ := onto y
    exact ⟨i,by rw [hj,eq]⟩

section Critical
variable (A : Active S P T)
def LargeAt (U : A.B.K → Prop) :=
  ∃ D, A.B.Maps A.F.image 1 (fun t => U (t 0)) D ∧ D (fun _ => ⟨A.B.κ,A.B.lt⟩)

theorem simultaneous (C : ExternalComplete A.F) (U : ℕ → A.B.K → Prop)
    (h : ∀ n, LargeAt A (U n)) : ∃ i, ∀ n, U n i := by
  let b : ℕ → A.B.Lg := fun _ => ⟨A.B.κ,A.B.lt⟩
  have ex (n : ℕ) : ∃ X : A.B.Input,
      tuple A.B.large.pair n (fun j => b j.val) ∈ A.F.image X ∧
      ∀ t, tuple A.B.small.pair n t ∈ X.val → U n (t 0) := by
    obtain ⟨D,m,d⟩ := h n
    obtain ⟨X,hx,hd⟩ := A.F.laws.subst m (fun _ => (0 : Fin (n+1)))
    exact ⟨X,(hd _).mp d,fun t => (hx t).mpr⟩
  choose X hX using ex
  obtain ⟨v,hv⟩ := C X ⟨b,fun n => (hX n).1⟩
  exact ⟨v 0,fun n => (hX n).2 _ (hv n)⟩

theorem avoidPoint (gs : Good S) (i : A.B.K) : LargeAt A (fun x => x ≠ i) := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨I,H⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j hc hj
  let z : A.B.Lg := ⟨A.B.κ,A.B.lt⟩
  let q := ground (B := A.B) i
  obtain ⟨D,m⟩ := mapsFormula A.fragment A.F (n := 0) (fun _ => 0)
    (Core.eq (0 : Fin 2) 1) ![I,c q]
  change A.B.Maps _ 1 (fun t => value I (t 0) = value (c q) (t 0)) D at m
  have e : (fun t : Fin 1 → A.B.K => value I (t 0) = value (c q) (t 0)) =
      (fun t => t 0 = i) := by
    funext t
    rw [H.identity,hc]
    exact propext ⟨fun p => A.B.identify.injective (Subtype.ext p),fun p => by rw [p]⟩
  rw [e] at m
  refine ⟨_,A.F.laws.neg m,fun d => ?_⟩
  have big := (SeedOrdinal.transferTest A.F m (fun _ => z)).mpr d
  have eq : name A.F A.rank (I,z) = name A.F A.rank (c q,z) := by
    rw [same A.fragment,eqIff A.fragment]
    apply big.mono
    intro w hw
    change w z = i at hw
    change value I (w z) = value (c q) (w z)
    rw [H.identity,hc,hw]
  have k := H.injective (eq.trans ((hj q z).symm.trans (H.fixed i)))
  have x : A.B.κ = i.val := congrArg Subtype.val k
  have hh := i.property
  rw [← x,A.supply] at hh
  exact gs.1.irrefl.irrefl _ hh

theorem uncountable (gs : Good S) : ¬ Countable A.B.K := by
  intro h
  obtain ⟨i,_⟩ := (bigTrue A.F).point
  let : Nonempty A.B.K := ⟨i ⟨A.B.κ,A.B.lt⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat A.B.K
  obtain ⟨x,hx⟩ := simultaneous A (complete A gs.2.1 gs.2.2)
    (fun n i => i ≠ f n) (fun n => avoidPoint A gs _)
  obtain ⟨n,hn⟩ := hf x
  exact hx n hn.symm

theorem allTests (L : Lists P A.B.cut) (U : A.B.K → Prop) :
    LargeAt A U ∨ LargeAt A (fun i => ¬ U i) := by
  classical
  obtain ⟨i,_⟩ := (bigTrue A.F).point
  let a := i ⟨A.B.κ,A.B.lt⟩
  let z := ground (B := A.B) a
  have ne : z ≠ A.B.cut := by
    intro eq
    have ha := (A.B.identify a).property
    change A.B.s z A.B.cut at ha
    rw [eq] at ha
    exact ((ordinalRealize A.B.s (fun _ => A.B.cut) ()).2.1.mp A.B.ground.ord).2.2.1 _ ha ha
  have l : ∀ f : Below A.B.s A.B.cut → P.X,
      ∃ g, Core.graphOn A.B.s g A.B.cut ∧ ∀ i, Core.graphValue A.B.s g i.val (f i) := by
    rw [A.parent]
    exact L
  obtain ⟨g,hg,v⟩ := l (fun j => if U (A.B.identify.symm j) then z else A.B.cut)
  let f : Fn A.B := ⟨g,hg⟩
  obtain ⟨D,m⟩ := mapsFormula A.fragment A.F (n := 0) (fun _ => 0)
    (Core.eq (0 : Fin 2) 1) ![f,A.const z]
  change A.B.Maps _ 1 (fun t => value f (t 0) = value (A.const z) (t 0)) D at m
  have e : (fun t : Fin 1 → A.B.K => value f (t 0) = value (A.const z) (t 0)) =
      (fun t => U (t 0)) := by
    funext t
    rw [A.constant,(hg.1.2 _ (A.B.identify (t 0)).property).unique (readVal f _) (v _)]
    simp [ne.symm]
  rw [e] at m
  by_cases d : D (fun _ => ⟨A.B.κ,A.B.lt⟩)
  · exact .inl ⟨_,m,d⟩
  · exact .inr ⟨_,A.F.laws.neg m,d⟩

/-- If the domain enumerates every external bit test on κ, then a real
assigned to each index cannot separate the indices. Decide each bit at
the κ seed, realize the decisions, and repeat excluding that realization. -/
theorem aboveReals (gs : Good S) (L : Lists P A.B.cut) (f : A.B.K → Set ℕ) :
    ¬ Function.Injective f := by
  intro inj
  have C := complete A gs.2.1 gs.2.2
  have ex (n : ℕ) : ∃ U, LargeAt A U ∧ ∀ i j, U i → U j → (n ∈ f i ↔ n ∈ f j) := by
    rcases allTests A L (fun i => n ∈ f i) with h|h
    · exact ⟨_,h,fun _ _ p q => iff_of_true p q⟩
    · exact ⟨_,h,fun _ _ p q => iff_of_false p q⟩
  choose U hu eq using ex
  obtain ⟨i,hi⟩ := simultaneous A C U hu
  obtain ⟨j,hj⟩ := simultaneous A C (fun n => Nat.casesOn n (fun x => x ≠ i) U)
    (by intro n; cases n with
        | zero => exact avoidPoint A gs i
        | succ n => exact hu n)
  exact hj 0 (inj (Set.ext fun n => eq n j i (hj (n+1)) (hi n)))
end Critical

open Cardinal
section Ordinals
theorem ordinalCollapse {a : S.X} (oa : IsOrdinal S.r a)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) : (c a).IsOrdinal := by
  obtain ⟨tr,_,_,_,lt⟩ := (ordinalRealize S.r (fun _ => a) ()).2.1.mp oa
  constructor
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hx
    obtain ⟨j,hj,rfl⟩ := (hc _ _).mp hy
    exact (hc _ _).mpr ⟨_,tr _ hi _ hj,rfl⟩
  · intro y z w hy hz hw
    obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hw
    obtain ⟨j,hj,rfl⟩ := (hc _ _).mp hz
    obtain ⟨k,hk,rfl⟩ := (hc _ _).mp hy
    have u := tr _ hi _ hj
    exact (hc _ _).mpr ⟨_,lt _ (tr _ u _ hk) _ u _ hi ⟨hk,hj⟩,rfl⟩

theorem groundCollapse (A : Active S P T) (gs : Good S)
    {c : S.X → ZFSet.{u}} {p : P.X → ZFSet.{u}}
    (hc : Mostowski.Images S.r c) (hp : Mostowski.Images P.r p) :
    p A.B.cut = c A.B.κ ∧ ∀ i : A.B.K, p (ground (B := A.B) i) = c i.val := by
  rw [← A.supply] at hc
  rw [← A.parent] at hp
  have tr := SeedOrdinal.transitive A.B.small.ord
  have tq := SeedOrdinal.transitive A.B.ground.ord
  have w : WellFounded A.B.r := A.supply.symm ▸ gs.1
  have e (i : A.B.K) : p (ground (B := A.B) i) = c i.val := by
    induction i using (InvImage.wf (fun x : A.B.K => x.val) w).induction with
    | h i ih =>
      ext z
      rw [hp,hc]
      constructor
      · rintro ⟨x,hx,rfl⟩
        let j := A.B.identify.symm ⟨x,tq _ (A.B.identify i).property _ hx⟩
        have ej : ground (B := A.B) j = x := congrArg Subtype.val (A.B.identify.apply_symm_apply _)
        have lt := (A.B.sameOrder j i).mp (show A.B.s (ground j) (ground i) by rw [ej]; exact hx)
        exact ⟨_,lt,(ih j lt).symm.trans (congrArg p ej)⟩
      · rintro ⟨x,hx,rfl⟩
        let j : A.B.K := ⟨x,tr _ i.property _ hx⟩
        exact ⟨_,(A.B.sameOrder j i).mpr hx,ih j hx⟩
  refine ⟨?_,e⟩
  ext z
  rw [hp,hc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := A.B.identify.surjective ⟨x,hx⟩
    exact ⟨_,i.property,(e i).symm.trans (congrArg p (congrArg Subtype.val hi))⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(A.B.identify ⟨x,hx⟩).property,e ⟨x,hx⟩⟩

theorem sizeBound {a : S.X} (oa : IsOrdinal S.r a)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c) :
    #(Below S.r a) ≤ (c a).rank.card := by
  let f : Below S.r a → Set.Iio (c a).rank := fun i =>
    ⟨(c i.val).rank,ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr i.property)⟩
  have inj : Function.Injective f := by
    intro i j h
    have ord (x : Below S.r a) := (ordinalCollapse oa hc).mem ((memCollapse hc ic).mpr x.property)
    exact Subtype.ext (ic (((ord i).rank_inj (ord j)).mp (congrArg Subtype.val h)))
  rw [← mk_toType]
  exact mk_le_of_injective (Ordinal.ToType.mk.injective.comp inj)

def ClosedAt (S : Stage.{u}) (α : Ordinal.{u}) :=
  ∀ c : S.X → ZFSet.{u}, Mostowski.Images S.r c →
    ∃ a, c a = α.toZFSet ∧ Lists S a

theorem criticalBound (A : Active S P T) (gs : Good S) (gp : Good P)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c)
    (cont : ThroughContinuum P) : (𝔠 : Cardinal.{u}).ord < (c A.B.κ).rank := by
  have oa : IsOrdinal S.r A.B.κ := by rw [← A.supply]; exact A.B.small.ord
  by_contra! le
  obtain ⟨_,p,ip,hp,_⟩ := Mostowski.externalCollapse P.r gp.1 gp.2.1
  obtain ⟨a,ha,L⟩ := cont p hp _ le
  rw [(ordinalCollapse oa hc).toZFSet_rank_eq,← (groundCollapse A gs hc hp).1] at ha
  obtain rfl := ip.2.2.1 ha
  have bound : #(A.B.K) ≤ 𝔠 := by
    change #(Below A.B.r A.B.κ) ≤ _
    rw [A.supply]
    exact (sizeBound oa hc ic).trans ((Ordinal.card_le_card le).trans_eq (card_ord _))
  have emb : Nonempty (A.B.K ↪ Set ℕ) := by
    rw [← lift_mk_le']
    simpa using bound
  obtain ⟨f⟩ := emb
  exact aboveReals A gs L f f.injective
end Ordinals

section Omega
open Core.Omega
variable {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c)
include hc ic
theorem standardOmega {a : S.X} (ha : c a = Ordinal.omega0.toZFSet) (ext : Ext S) :
    leastInductive S.r a ∧ ∃ e : ℕ → S.X,
      (∀ x, S.r x a ↔ ∃ n, x = e n) ∧ (∀ x, ¬S.r x (e 0)) ∧
      (∀ n x, S.r x (e (n+1)) ↔ S.r x (e n) ∨ x = e n) ∧
      ∀ n, c (e n) = (n : Ordinal.{u}).toZFSet := by
  have ex (n : ℕ) : ∃ x, S.r x a ∧ c x = (n : Ordinal.{u}).toZFSet :=
    (hc a _).mp (by rw [ha,Ordinal.toZFSet_mem_toZFSet_iff]; exact Ordinal.natCast_lt_omega0 n)
  choose e he eq using ex
  have ran (x) : S.r x a ↔ ∃ n, x = e n := by
    constructor
    · intro h
      have m := (memCollapse hc ic).mpr h
      rw [ha,Ordinal.mem_toZFSet_iff] at m
      obtain ⟨o,ho,eo⟩ := m
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
      exact ⟨n,ic (eo.symm.trans (eq _).symm)⟩
    · rintro ⟨n,rfl⟩
      exact he n
  have zero (x) : ¬S.r x (e 0) := by simp [← memCollapse hc ic,eq]
  have next (n : ℕ) (x) : S.r x (e (n+1)) ↔ S.r x (e n) ∨ x = e n := by
    rw [← memCollapse hc ic,← memCollapse hc ic,← ic.eq_iff,eq,eq,Nat.cast_succ,
      Ordinal.toZFSet_add_one,ZFSet.mem_insert_iff,or_comm]
  refine ⟨⟨⟨⟨_,he 0,zero⟩,?_⟩,?_⟩,e,ran,zero,next,eq⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := (ran x).mp hx
    exact ⟨_,he _,next n⟩
  · intro b hb x hx
    obtain ⟨n,rfl⟩ := (ran x).mp hx
    induction n with
    | zero =>
      obtain ⟨z,hz,vz⟩ := hb.1
      rwa [ext (e 0) z (fun y => iff_of_false (zero y) (vz y))]
    | succ n ih =>
      obtain ⟨y,hy,vy⟩ := hb.2 _ (ih (he n))
      rwa [ext (e (n+1)) y (fun x => (next n x).trans (vy x).symm)]

theorem listsOmega (g : Good S) {a : S.X} (ha : c a = Ordinal.omega0.toZFSet) :
    Lists S a := by
  obtain ⟨w,e,ran,z,s,eq⟩ := standardOmega hc ic ha g.2.1
  obtain ⟨f,_,z',s',lists⟩ := g.2.2 a ((UP.omegaReal _).mpr w)
  have ef : f = e := by
    funext n
    induction n with
    | zero => exact g.2.1 _ _ fun x => iff_of_false (z' x) (z x)
    | succ n ih => exact g.2.1 _ _ fun x => by rw [s',s,ih]
  subst f
  intro v
  obtain ⟨u,gu,hu⟩ := lists (fun n => v ⟨e n,(ran _).mpr ⟨n,rfl⟩⟩)
  refine ⟨u,gu,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨n,rfl⟩ := (ran x).mp hx
  exact hu n

theorem countableAtOmega (ext : Ext S) {a : S.X} (ha : c a = Ordinal.omega0.toZFSet)
    (l : Lists S a) : CountablyClosed S := by
  obtain ⟨w,e,ran,z,s,eq⟩ := standardOmega hc ic ha ext
  intro b hb
  have v := (UP.omegaReal b).mp hb
  have ba := ext b a fun x => ⟨v.2 _ w.1 x,w.2 _ v.1 x⟩
  subst b
  refine ⟨e,ran,z,s,fun f => ?_⟩
  have ex (i : Below S.r a) : ∃ n, i.val = e n := (ran _).mp i.property
  choose m hm using ex
  obtain ⟨u,gu,hu⟩ := l (f ∘ m)
  refine ⟨u,gu,fun n => ?_⟩
  let i : Below S.r a := ⟨e n,(ran _).mpr ⟨n,rfl⟩⟩
  have em : m i = n := by
    have q : c (e n) = c (e (m i)) := congrArg c (hm i)
    rw [eq,eq,Ordinal.toZFSet_injective.eq_iff] at q
    exact_mod_cast q.symm
  simpa only [Function.comp_apply,em] using hu i
end Omega

theorem preserveLists (A : Active S P T) (nice : A.Nice) (gs : Good S) (gp : Good P)
    (h : LocalTheory P A.B.cut) (com : Common S T A.B.support 0)
    {α : Ordinal.{u}} (small : α = Ordinal.omega0 ∨
      (α ≤ (𝔠 : Cardinal.{u}).ord ∧ ThroughContinuum S ∧ ThroughContinuum P)) :
    ClosedAt T α := by
  intro d hd
  obtain ⟨_,c,ic,hc,_⟩ := Mostowski.externalCollapse S.r gs.1 gs.2.1
  obtain ⟨_,p,ip,hp,_⟩ := Mostowski.externalCollapse P.r gp.1 gp.2.1
  have oa : IsOrdinal S.r A.B.κ := by rw [← A.supply]; exact A.B.small.ord
  have lt : α < (c A.B.κ).rank := by
    rcases small with rfl|⟨le,_,C⟩
    · by_contra! le
      apply uncountable A gs
      apply mk_le_aleph0_iff.mp
      change #(Below A.B.r A.B.κ) ≤ _
      rw [A.supply]
      exact (sizeBound oa hc ic.2.2.1).trans ((Ordinal.card_le_card le).trans_eq (by simp))
    · exact le.trans_lt (criticalBound A gs gp hc ic.2.2.1 C)
  have m : α.toZFSet ∈ c A.B.κ := by
    exact (ordinalCollapse oa hc).toZFSet_rank_eq ▸ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨x,hx,ex⟩ := (hc _ _).mp m
  let a : A.B.K := ⟨x,by rw [A.supply]; exact hx⟩
  have ep : p (ground (B := A.B) a) = α.toZFSet :=
    ((groundCollapse A gs hc hp).2 a).trans ex
  have lists : Lists S x ∧ Lists P (ground (B := A.B) a) := by
    rcases small with rfl|⟨le,C,D⟩
    · exact ⟨listsOmega hc ic.2.2.1 gs ex,listsOmega hp ip.2.2.1 gp ep⟩
    · obtain ⟨b,hb,l⟩ := C c hc _ le
      obtain ⟨k,hk,q⟩ := D p hp _ le
      rw [ic.2.2.1 (hb.trans ex.symm)] at l
      rw [ip.2.2.1 (hk.trans ep.symm)] at q
      exact ⟨l,q⟩
  obtain ⟨seed,H⟩ := activeGenerators A
  exact ⟨_,(seedCollapse A seed H.1 gs.1 hc hd (A.B.lift a)).trans ex,
    assemble A h seed H a lists.2 (transferSeedList A nice seed H gs
      (founded A gs.2.1 gs.2.2 gp.1) (activeExt A h) com a lists.1)⟩

def Agreement : Prop := ∀ {S P T : Stage.{u}} (A : Active S P T), A.Nice →
  Good S → Good P → LocalTheory S A.B.support → LocalTheory P A.B.cut →
  Common S P A.B.κ Ordinal.omega0 → Common S T A.B.support 0

theorem stepOfAgreement (agr : Agreement.{u}) : Expected.step.{u} := by
  intro S P T A nice gs gp hs hp common
  have eq := agr A nice gs gp hs hp common
  have wf := founded A gs.2.1 gs.2.2 gp.1
  have ext := activeExt A hp
  obtain ⟨_,d,id',hd,_⟩ := Mostowski.externalCollapse T.r wf ext
  obtain ⟨a,ha,la⟩ := preserveLists A nice gs gp hp eq (.inl rfl) d hd
  exact ⟨⟨wf,ext,countableAtOmega hd id'.2.2.1 ext ha la⟩,eq,
    fun C D c hc α le => preserveLists A nice gs gp hp eq (.inr ⟨le,C,D⟩) c hc⟩

section Traces
open FirstOrder.Language ChangeBase ChangeBase.OrdCode
variable {M Q : Type u} {B : Base M Q}

private theorem testResult {E : Short B} {n : ℕ} {U D}
    (h : B.Maps E.image n U D) (a : Fin n → B.Lg) : Test E U a ↔ D a :=
  ⟨fun ⟨_,m,v⟩ => h.unique m ▸ v,fun v => ⟨_,h,v⟩⟩

private def query (q : SyntaxOfTuples) {α : Type} (k x i j : α) : Form α :=
  Formula.relabel (fun a => a.elim k (fun b => b.elim x ![i,j])) (q 1)

private theorem queryReal {q : SyntaxOfTuples} {r : M → M → Prop} {k : M}
    {K : Type u} {p : K → K → K} {e : K → M} (R : Reads r k p e q)
    {α : Type} (c x i j : α) (s : α → M) (hc : s c = k)
    (a b : K) (hi : s i = e a) (hj : s j = e b) :
    Core.truth r (query q c x i j) s ↔ r (e (p a b)) (s x) := by
  let _ := Core.interpret r
  unfold Core.truth query
  refine Formula.realize_relabel.trans (Iff.trans ?_ (R 1 ![a,b] (s x)))
  unfold Core.truth
  apply iff_of_eq
  congr 1
  funext m
  rcases m with _|(_|m)
  · exact hc
  · rfl
  · refine Fin.cases hi (fun l => ?_) m
    have : l = 0 := Subsingleton.elim _ _
    subst l
    exact hj

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem columns (H : Fragment B) (X : B.Input) :
    ∃ f : Fn B, ∀ i j, B.s (ground i) (value f j) ↔ B.small.pair i j ∈ X.val := by
  obtain ⟨x,_,hx⟩ := X.property
  let q := testF projections
  let R := groundReads H
  let p : Form (Option (Fin 1 ⊕ Fin 2)) :=
    Core.ball (some (.inr 0)) ((Core.mem none (some none)).iff
      (query q (some (some (.inr 0))) (some (some (.inr 1))) none (some (some (.inl 0)))))
  let v := ![B.cut,x]
  let W := fun (j : B.K) (y : Q) => Core.truth B.s p
    (fun a => a.elim y (Sum.elim (fun _ => ground (B := B) j) v))
  have spec (j : B.K) (y : Q) : W j y ↔
      ∀ i : B.K, B.s (ground (B := B) i) y ↔ B.small.pair i j ∈ X.val := by
    let _ := Core.interpret B.s
    unfold W Core.truth p Core.ball
    rw [univClause]
    let s := fun z => fun a : Option (Option (Fin 1 ⊕ Fin 2)) =>
      a.elim z (fun b => b.elim y (Sum.elim (fun _ => ground (B := B) j) v))
    have read (i : B.K) := queryReal R (some (some (.inr 0))) (some (some (.inr 1)))
      none (some (some (.inl 0))) (s (ground i)) rfl i j rfl rfl
    constructor
    · intro h i
      have w := Formula.realize_iff.mp
        (Formula.realize_imp.mp (h (ground i)) (B.identify i).property)
      exact w.trans ((read i).trans (hx _).symm)
    · intro h z
      apply Formula.realize_imp.mpr
      intro hz
      obtain ⟨i,hi⟩ := B.identify.surjective ⟨z,hz⟩
      have ez : ground (B := B) i = z := congrArg Subtype.val hi
      subst z
      exact Formula.realize_iff.mpr ((h i).trans ((hx _).trans (read i).symm))
  have ex (j : B.K) : ∃ y, W j y := by
    let u : Form (Option (Fin 3)) := query q (some 0) (some 1) none (some 2)
    obtain ⟨y,hy⟩ := groundSep H 3 u ![B.cut,x,ground j]
    refine ⟨y,(spec j y).mpr (fun i => ?_)⟩
    rw [hy,and_iff_right (show B.s (ground i) B.cut from (B.identify i).property), hx]
    exact queryReal R (some 0) (some 1) none (some 2)
      (fun m => m.elim (ground i) ![B.cut,x,ground j]) rfl i j rfl rfl
  obtain ⟨_,f,gf,sel⟩ := H.select (n := 0) p v (by
    intro t
    have et : t = fun _ => t 0 := funext fun i => congrArg t (Fin.ext (by omega))
    rw [et]
    exact ex (t 0))
  refine ⟨⟨f,gf⟩,fun i j => ?_⟩
  obtain ⟨y,_,hy,w⟩ := sel (fun _ => j)
  have eq : value (B := B) ⟨f,gf⟩ j = y :=
    (gf.1.2 _ (B.identify j).property).unique (readVal (B := B) ⟨f,gf⟩ j) hy
  rw [eq]
  exact (spec j y).mp w i

private theorem seedTest (E : Short B) (I f : Fn B) (hi : ∀ i, value I i = ground i)
    (X : B.Input) (hx : ∀ i j, B.s (ground i) (value f j) ↔ B.small.pair i j ∈ X.val)
    (a b : B.Lg) : atom E B.s (I,a) (f,b) ↔ B.large.pair a b ∈ E.image X := by
  have m : B.Maps E.image 2 (fun t => B.s (value I (t 0)) (value f (t 1)))
      (fun t => B.large.pair (t 0) (t 1) ∈ E.image X) :=
    ⟨X,fun t => by dsimp only; rw [hi]; exact hx _ _,fun _ => Iff.rfl⟩
  exact testResult m ![a,b]

variable (A : Active S P T)

private theorem supplierColumn (x : S.X) (pres : Present A.E.toShort x)
    (mem : ∃ a : A.B.Lg, A.B.r a.val x) :
    ∃ (X : A.B.Input) (b : A.B.Lg), ∀ a : A.B.Lg,
      A.B.r a.val x ↔ A.B.large.pair a b ∈ A.F.image X := by
  obtain ⟨I,⟨f,b⟩,hi,h⟩ := pres
  have eq (a d : A.B.Lg) : atom A.E.toShort Eq (I,a) (I,d) ↔ a = d := by
    have m : (supplier A.B).Maps A.E.image 2
        (fun t => value I (t 0) = value I (t 1)) (fun t => t 0 = t 1) := by
      have p : (fun t : Fin 2 → (supplier A.B).K => value I (t 0) = value I (t 1)) =
          (fun t => t 0 = t 1) := by
        funext t
        rw [hi,hi]
        exact propext Subtype.val_inj
      rw [p]
      exact A.E.laws.equality
    exact testResult m ![a,d]
  have iff (a : A.B.Lg) : A.B.r a.val x ↔ atom A.E.toShort A.B.r (I,a) (f,b) := by
    refine Iff.trans ?_ (h (I,a)).symm
    exact ⟨fun u => ⟨_,u,(eq a a).mpr rfl⟩,fun ⟨d,u,v⟩ => (eq a d).mp v ▸ u⟩
  obtain ⟨a,ha⟩ := mem
  obtain ⟨D,m,_⟩ := (iff a).mp ha
  obtain ⟨Y,hy,hd⟩ := m
  let X : A.B.Input := ⟨Y.val,(A.agree _).mpr Y.property⟩
  have col (i j : (supplier A.B).K) :
      A.B.r (ground (B := supplier A.B) i) (value f j) ↔ A.B.small.pair i j ∈ Y.val := by
    rw [← hi]
    exact hy ![i,j]
  refine ⟨X,b,fun l => ?_⟩
  rw [A.uses X Y rfl]
  exact (iff l).trans (seedTest A.E.toShort I f hi Y col l b)

private theorem targetColumns :
    ∃ seed : A.B.Lg → T.X,
      (∀ b y, T.r y (seed b) ↔ ∃ a : A.B.Lg, A.B.r a.val b.val ∧ y = seed a) ∧
      (∀ y, ∃ (X : A.B.Input) (b : A.B.Lg), ∀ a, T.r (seed a) y ↔
        A.B.large.pair a b ∈ A.F.image X) ∧
      ∀ (X : A.B.Input) (b : A.B.Lg), ∃ y, ∀ a, T.r (seed a) y ↔
        A.B.large.pair a b ∈ A.F.image X := by
  obtain ⟨I,hi⟩ := SeedOrdinal.identityFn A.fragment
  let n := fun x => A.repr (name A.F A.rank x)
  let s := fun b => n (I,b)
  have m (x y) : T.r (n x) (n y) ↔ atom A.F A.B.s x y :=
    (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank x,name A.F A.rank y]).symm.trans
      (member A.fragment A.F A.rank x y)
  refine ⟨s,?_,?_,?_⟩
  · intro b y
    obtain ⟨w,rfl⟩ := A.repr.surjective y
    have r : edge A.F A.rank w (name A.F A.rank (I,b)) ↔ T.r (A.repr w) (s b) :=
      A.iso (Core.mem (0 : Fin 2) 1) ![w,name A.F A.rank (I,b)]
    rw [← r,SeedOrdinal.predecessors A.fragment A.F A.rank I hi]
    simp only [s,n,A.repr.injective.eq_iff]
    rfl
  · intro y
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := A.repr.surjective y
    obtain ⟨D,X,hx,_⟩ := mapsAll A.fragment A.F (Core.mem (0 : Fin 2) 1) ![I,f]
    have col (i j : A.B.K) : A.B.s (ground i) (value f j) ↔ A.B.small.pair i j ∈ X.val := by
      rw [← hi]
      exact hx ![i,j]
    exact ⟨X,b,fun a => (m _ (f,b)).trans (seedTest A.F I f hi X col a b)⟩
  · intro X b
    obtain ⟨f,col⟩ := columns A.fragment X
    exact ⟨n (f,b),fun a => (m _ _).trans (seedTest A.F I f hi X col a b)⟩

private theorem extractColumn (h : LocalTheory S A.B.support) (X : A.B.Input) (b : A.B.Lg) :
    ∃ x, (∀ y, S.r y x → S.r y A.B.support) ∧ ∀ a : A.B.Lg,
      S.r a.val x ↔ A.B.large.pair a b ∈ A.F.image X := by
  have Z : SupportFragment A.B := by
    apply supportOfAxioms
    · rw [A.supply]
      exact h.1 _ (.inl (by simp))
    · intro n p
      rw [A.supply]
      exact h.1 _ (.inr ⟨_,_,rfl⟩)
  let Y : (supplier A.B).Input := ⟨X.val,(A.agree _).mp X.property⟩
  obtain ⟨_,u,_,hu,_⟩ := A.E.codes.1 Y
  let p : Form (Option (Fin 3)) := query (testF forward) (some 0) (some 1) none (some 2)
  obtain ⟨d,hd⟩ := Z.2 3 p ![A.B.support,u,b.val]
  refine ⟨d,?_,?_⟩
  · rw [← A.supply]
    exact fun y hy => ((hd y).mp hy).1
  · intro a
    rw [← A.supply,hd,and_iff_right a.property,A.uses X Y rfl]
    refine Iff.trans ?_ (hu.2 (A.B.large.pair a b))
    exact queryReal (supportReads Z) (some 0) (some 1) none (some 2)
      (fun m => m.elim a.val ![A.B.support,u,b.val]) rfl a b rfl rfl

/-- The target has every bounded supplier subset and all target traces
on the support (even unbounded traces) belong to the supplier. -/
theorem tracesAtSupport (nice : A.Nice) (gs : Good S)
    (hs : LocalTheory S A.B.support) (hp : LocalTheory P A.B.cut)
    {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}} (hc : Mostowski.Images S.r c)
    (hd : Mostowski.Images T.r d) (ic : Function.Injective c) (id' : Function.Injective d) :
    (∀ x a, S.r a A.B.support → (∀ i, S.r i x → S.r i a) → ∃ y, d y = c x) ∧
    ∀ y, ∃ x, ∀ z, z ∈ c x ↔ z ∈ c A.B.support ∧ z ∈ d y := by
  obtain ⟨seed,H,out,inn⟩ := targetColumns A
  have eq := seedCollapse A seed H gs.1 hc hd
  have th := modelsStep (Step.use (n := 0) le_rfl A) hp.1
  constructor
  · intro x a ha sub
    let b : A.B.Lg := ⟨a,by rw [A.supply]; exact ha⟩
    by_cases empty : ¬∃ i, S.r i x
    · obtain ⟨y,hy⟩ := (emptySetSemantics T.r).mp (th _ (.inl (by simp)))
      refine ⟨y,?_⟩
      ext z
      rw [hd,hc]
      exact iff_of_false (fun ⟨i,h,_⟩ => hy i h) (fun ⟨i,h,_⟩ => empty ⟨i,h⟩)
    have pre : Present A.E.toShort x := by
      by_contra no
      exact nice.2.2 a ha ⟨x,by change ∀ i, A.B.r i x → A.B.r i a; rw [A.supply]; exact sub,no⟩
    obtain ⟨i,hi⟩ := Classical.not_not.mp empty
    have tr := SeedOrdinal.transitive nice.1.1
    have sm (j) (hj : S.r j x) : A.B.r j A.B.support := by
      rw [A.supply]; exact tr _ ha _ (sub j hj)
    obtain ⟨X,l,col⟩ := supplierColumn A x pre ⟨⟨_,sm i hi⟩,by change A.B.r i x; rw [A.supply];exact hi⟩
    obtain ⟨v,hv⟩ := inn X l
    have transfer (j : A.B.Lg) : T.r (seed j) v ↔ S.r j.val x := by
      rw [hv,← col]; exact iff_of_eq (congrFun (congrFun A.supply j.val) x)
    obtain ⟨y,hy⟩ := (separationSemantics T.r (Core.mem none (some (0 : Fin 1)))).mp
      (th _ (.inr ⟨_,_,rfl⟩)) (seed b) (fun _ => v)
    have h (k) : T.r k y ↔ T.r k (seed b) ∧ T.r k v := hy k
    refine ⟨y,?_⟩
    ext z
    rw [hd,hc]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨u,w⟩ := (h k).mp hk
      obtain ⟨j,_,rfl⟩ := (H b k).mp u
      exact ⟨_,(transfer j).mp w,(eq j).symm⟩
    · rintro ⟨j,hj,rfl⟩
      let m : A.B.Lg := ⟨j,sm j hj⟩
      have mb : A.B.r m.val b.val := by change A.B.r j a; rw [A.supply]; exact sub _ hj
      exact ⟨_,(h _).mpr ⟨(H b _).mpr ⟨m,mb,rfl⟩,(transfer m).mpr hj⟩,eq m⟩
  · intro y
    obtain ⟨X,b,hy⟩ := out y
    obtain ⟨x,sub,hx⟩ := extractColumn A hs X b
    have e (i : A.B.Lg) : c i.val ∈ d y ↔ S.r i.val x := by
      rw [← eq,memCollapse hd id',hy,hx]
    refine ⟨x,fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := (hc x _).mp hz
      have u := sub i hi
      exact ⟨(memCollapse hc ic).mpr u,(e ⟨i,by rw [A.supply];exact u⟩).mpr hi⟩
    · rintro ⟨hz,h⟩
      obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hz
      exact (memCollapse hc ic).mpr ((e ⟨i,by rw [A.supply];exact hi⟩).mp h)
end Traces

section Ranges
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open FirstOrder.Language
def Basic (S : Stage) :=
  Core.satisfies S.r Core.unionAx default ∧
    ∀ n (p : Form (Option (Fin n))), Core.satisfies S.r (Core.separation p) default

theorem basicOfLocal {a : S.X} (h : LocalTheory S a) : Basic S :=
  ⟨h.1 _ (.inl (by simp)),fun n p => h.1 _ (.inr ⟨n,p,rfl⟩)⟩

theorem basicTarget (A : Active S P T) (h : LocalTheory P A.B.cut) : Basic T := by
  have th := modelsStep (Step.use (n := 0) le_rfl A) h.1
  exact ⟨th _ (.inl (by simp)),fun n p => th _ (.inr ⟨n,p,rfl⟩)⟩

variable {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c)
    (h : Basic S)
include hc ic h

omit h in
private theorem evalCollapse {g i y : S.X} :
    Core.graphValue S.r g i y ↔ ZFSet.pair (c i) (c y) ∈ c g := by
  constructor
  · rintro ⟨z,hz,p⟩
    exact (hc _ _).mpr ⟨_,hz,(pairCollapse hc ic).mp p⟩
  · intro hy
    obtain ⟨z,hz,ez⟩ := (hc _ _).mp hy
    exact ⟨z,hz,(pairCollapse hc ic).mpr ez⟩

/-- Code the preimage of a set by a relation on ordinals. -/
theorem preimageCode (a g x : S.X) :
    ∃ b, ∀ i, i ∈ c b ↔ i ∈ c a ∧ ∃ z ∈ c x, ZFSet.pair i z ∈ c g := by
  let p : Form (Option (Fin 2)) :=
    Core.bex (some 0) (Core.eval (some (some 1)) (some none) none)
  obtain ⟨b,hb⟩ := (separationSemantics S.r p).mp (h.2 _ p) a ![x,g]
  have q (i) : S.r i b ↔ S.r i a ∧ ∃ z, S.r z x ∧ Core.graphValue S.r g i z := by
    have v := hb i
    simp only [satisfies,Core.satisfies,p,Core.bex,existClause,Formula.realize_inf,
      evalReal,memReal,Option.elim] at v
    exact v
  refine ⟨b,fun i => ?_⟩
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := (hc _ _).mp hi
    obtain ⟨ha,z,hz,hg⟩ := (q _).mp hj
    exact ⟨(memCollapse hc ic).mpr ha,_,(memCollapse hc ic).mpr hz,
      (evalCollapse hc ic).mp hg⟩
  · rintro ⟨ha,z,hz,hg⟩
    obtain ⟨j,hj,rfl⟩ := (hc _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (hc _ _).mp hz
    exact (memCollapse hc ic).mpr ((q _).mpr ⟨hj,y,hy,(evalCollapse hc ic).mpr hg⟩)

theorem imageCode (g b : S.X) :
    ∃ x, ∀ z, z ∈ c x ↔ ∃ i ∈ c b, ZFSet.pair i z ∈ c g := by
  obtain ⟨v,hv⟩ := (unionSemantics S.r).mp h.1 g
  obtain ⟨u,hu⟩ := (unionSemantics S.r).mp h.1 v
  let p : Form (Option (Fin 2)) :=
    Core.bex (some 0) (Core.eval (some (some 1)) none (some none))
  obtain ⟨x,hx⟩ := (separationSemantics S.r p).mp (h.2 _ p) u ![b,g]
  have q (z) : S.r z x ↔ S.r z u ∧ ∃ i, S.r i b ∧ Core.graphValue S.r g i z := by
    have v := hx z
    simp only [satisfies,Core.satisfies,p,Core.bex,existClause,Formula.realize_inf,
      evalReal,memReal,Option.elim] at v
    exact v
  refine ⟨x,fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := (hc _ _).mp hz
    obtain ⟨_,i,hi,hg⟩ := (q _).mp hy
    exact ⟨_,(memCollapse hc ic).mpr hi,(evalCollapse hc ic).mp hg⟩
  · rintro ⟨i,hi,hg⟩
    obtain ⟨j,hj,rfl⟩ := (hc _ _).mp hi
    obtain ⟨p,hp,ep⟩ := (hc _ _).mp hg
    have m : ({c j,z} : ZFSet) ∈ c p := by rw [ep]; exact ZFSet.mem_pair.mpr (.inr rfl)
    obtain ⟨w,hw,ew⟩ := (hc _ _).mp m
    have n : z ∈ c w := by rw [ew]; exact ZFSet.mem_pair.mpr (.inr rfl)
    obtain ⟨y,hy,rfl⟩ := (hc _ _).mp n
    exact (memCollapse hc ic).mpr ((q _).mpr
      ⟨(hu _).mpr ⟨w,(hv _).mpr ⟨p,hp,hw⟩,hy⟩,j,hj,(evalCollapse hc ic).mpr hg⟩)
end Ranges

/-- A shared graph on a small ordinal with range covering the supplier rank.
Only functionality and coverage are needed, so repetitions are harmless. -/
def Covers (c : S.X → ZFSet.{u}) (d : T.X → ZFSet.{u}) (ρ : S.X) :=
  ∀ β < (c ρ).rank, ∃ (a g : S.X) (b f : T.X),
    S.r a ρ ∧ c a = d b ∧ c g = d f ∧
    (∀ i ∈ c a, ∀ z w, ZFSet.pair i z ∈ c g → ZFSet.pair i w ∈ c g → z = w) ∧
    ∀ x, (c x).rank < β → ∃ i ∈ c a, ZFSet.pair i (c x) ∈ c g

theorem upgrade (A : Active S P T) (nice : A.Nice) (gs : Good S)
    (hs : LocalTheory S A.B.support) (hp : LocalTheory P A.B.cut)
    {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}} (hc : Mostowski.Images S.r c)
    (hd : Mostowski.Images T.r d) (ic : Function.Injective c) (id' : Function.Injective d)
    (cov : Covers c d A.B.support) (z : ZFSet.{u}) (hz : z.rank < (c A.B.support).rank) :
    (∃ x, c x = z) ↔ ∃ y, d y = z := by
  obtain ⟨forth,back⟩ := tracesAtSupport A nice gs hs hp hc hd ic id'
  have bs := basicOfLocal hs
  have bt := basicTarget A hp
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h z ih =>
    obtain ⟨a,g,b,f,ha,e,r,un,cover⟩ := cov _ hz
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨s,hs⟩ := preimageCode hc ic bs a g x
      obtain ⟨t,ht⟩ := forth s a ha (fun i hi =>
        (memCollapse hc ic).mp (((hs _).mp ((memCollapse hc ic).mpr hi)).1))
      obtain ⟨y,hy⟩ := imageCode hd id' bt f t
      refine ⟨y,?_⟩
      ext w
      rw [hy,ht,← r]
      constructor
      · rintro ⟨i,hi,p⟩
        obtain ⟨m,v,hv,q⟩ := (hs _).mp hi
        rwa [un i m w v p q]
      · intro hw
        obtain ⟨v,hv,rfl⟩ := (hc x _).mp hw
        obtain ⟨i,hi,p⟩ := cover v (ZFSet.rank_lt_of_mem hw)
        exact ⟨i,(hs _).mpr ⟨hi,_,hw,p⟩,p⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨t,ht⟩ := preimageCode hd id' bt b f y
      obtain ⟨s,hs⟩ := back t
      obtain ⟨x,hx⟩ := imageCode hc ic bs g s
      refine ⟨x,?_⟩
      ext w
      rw [hx]
      constructor
      · rintro ⟨i,hi,p⟩
        obtain ⟨m,v,hv,q⟩ := (ht _).mp ((hs _).mp hi).2
        rw [← e] at m
        rw [← r] at q
        rwa [un i m w v p q]
      · intro hw
        have lt := ZFSet.rank_lt_of_mem hw
        obtain ⟨l,_,el⟩ := (hd _ _).mp hw
        obtain ⟨v,rfl⟩ := (ih w lt (lt.trans hz)).mpr ⟨l,el⟩
        obtain ⟨i,hi,p⟩ := cover v lt
        have sub := (ordinalCollapse nice.1.1 hc).mem_trans hi ((memCollapse hc ic).mpr ha)
        exact ⟨i,(hs _).mpr ⟨sub,(ht _).mpr ⟨e ▸ hi,_,hw,r ▸ p⟩⟩,p⟩

def SmallCovers : Prop :=
  ∀ {S P T : Stage.{u}} (A : Active S P T), A.Nice →
    Good S → Good P → LocalTheory S A.B.support → LocalTheory P A.B.cut →
    Common S P A.B.κ Ordinal.omega0 →
    ∀ (c : S.X → ZFSet.{u}) (d : T.X → ZFSet.{u}),
    Mostowski.Images S.r c → Mostowski.Images T.r d →
    Function.Injective c → Function.Injective d → Covers c d A.B.support

theorem agreementOfCovers (covers : SmallCovers.{u}) : Agreement.{u} := by
  intro S P T A nice gs gp hs hp common c d hc hd z hz
  have wf := founded A gs.2.1 gs.2.2 gp.1
  have inj {M : Stage.{u}} (w : WellFounded M.r) (e : Ext M)
      {p : M.X → ZFSet.{u}} (h : Mostowski.Images M.r p) : Function.Injective p := by
    obtain ⟨_,q,iq,hq,_⟩ := Mostowski.externalCollapse M.r w e
    have eq : p = q := funext (Mostowski.restriction _ _ w id
      (fun _ _ => by simp) q p hq h)
    exact eq.symm ▸ iq.2.2.1
  have ic := inj gs.1 gs.2.1 hc
  have id' := inj wf (activeExt A hp) hd
  rw [add_zero] at hz
  exact upgrade A nice gs hs hp hc hd ic id'
    (covers A nice gs gp hs hp common c d hc hd ic id') z hz

section RelationCoding
open ChangeBase.OrdCode Reflection ExtenderTruth.Codes
variable (A : Active S P T)

/-- The transferred projection functions decode the supplier pairing on all seeds. -/
theorem seedProjections :
    ∃ (s : A.B.Lg → T.X) (f : Fin 2 → T.X),
      (∀ b y, T.r y (s b) ↔ ∃ a : A.B.Lg, A.B.r a.val b.val ∧ y = s a) ∧
      (∀ b, T.r (s b) (A.map A.B.cut)) ∧
      ∀ (t : Fin 2 → A.B.Lg) m y,
        Core.graphValue T.r (f m) (s (A.B.large.pair (t 0) (t 1))) y ↔ y = s (t m) := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨I,H⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j hc hj
  choose g hg using proj A.fragment
  let s := fun b => A.repr (name A.F A.rank (I,b))
  refine ⟨s,fun m => A.repr (j (g m).val),?_,?_,?_⟩
  · intro b y
    obtain ⟨w,rfl⟩ := A.repr.surjective y
    have r : edge A.F A.rank w (name A.F A.rank (I,b)) ↔ T.r (A.repr w) (s b) :=
      A.iso (Core.mem (0 : Fin 2) 1) ![w,name A.F A.rank (I,b)]
    rw [← r,H.initial]
    simp only [s,A.repr.injective.eq_iff]
    rfl
  · intro b
    have e : A.map A.B.cut = A.repr (j A.B.cut) := by
      unfold Active.map
      rw [hj _ ⟨A.B.κ,A.B.lt⟩]
      apply congrArg A.repr
      rw [same A.fragment,eqIff A.fragment]
      exact (bigTrue A.F).mono fun w _ => (A.constant _ _).trans (hc _ _).symm
    rw [e]
    exact (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (I,b),j A.B.cut]).mp (H.height.2 b)
  · intro t m y
    let b := A.B.large.pair (t 0) (t 1)
    have e : name A.F A.rank (g m,b) = name A.F A.rank (I,t m) := by
      rw [same A.fragment,eqIff A.fragment]
      let v : Fin 3 → A.B.Lg := ![t 0,t 1,b]
      have h : codeGraph A.B.large.pair 1 v := rfl
      apply ((SeedOrdinal.transferTest A.F (A.F.laws.coding 1) v).mpr h).mono
      intro w hw
      change A.B.small.pair (w (t 0)) (w (t 1)) = w b at hw
      change value (g m) (w b) = value I (w (t m))
      rw [← hw,H.identity]
      exact hg m (w ∘ t)
    obtain ⟨w,rfl⟩ := A.repr.surjective y
    let : Nonempty (Ult A.F A.rank) := ⟨w⟩
    have r := A.iso (Core.eval (0 : Fin 3) 1 2) ![j (g m).val,name A.F A.rank (I,b),w]
    simp only [Core.truth,evalReal] at r
    refine r.symm.trans ((H.evaluation (g m) b w).trans ?_)
    rw [e]
    exact A.repr.injective.eq_iff.symm

theorem separateD (S : Stage.{u}) (h : Basic S) (a : S.X) {R : S.X → Prop}
    (d : Reflection.D S.r (fun v : Unit → S.X => R (v ()))) :
    ∃ b, ∀ x, S.r x b ↔ S.r x a ∧ R x := by
  obtain ⟨n,p,v,e⟩ := one (P := R) d
  obtain ⟨b,hb⟩ := (separationSemantics S.r p).mp (h.2 n p) a v
  exact ⟨b,fun x => (hb _).trans (and_congr_right fun _ => e x)⟩

theorem codedRelation (hs : LocalTheory S A.B.support)
    (a : A.B.Lg) (R : S.X → S.X → Prop) (dr : Def₂ A.B.r R) :
    ∃ x, (∀ z, S.r z x → S.r z (A.B.large.pair a a).val) ∧
      ∀ i j : A.B.Lg, S.r (A.B.large.pair i j).val x ↔
        S.r i.val a.val ∧ S.r j.val a.val ∧ R i.val j.val := by
  obtain ⟨g,hg⟩ := A.B.ambientCode
  have mk (i j : S.X) : ∃ p, Core.kuratowski A.B.r i j p := by
    have ax := (pairingSemantics S.r).mp (hs.1 _ (.inl (by simp)))
    obtain ⟨u,hu⟩ := ax i i
    obtain ⟨v,hv⟩ := ax i j
    obtain ⟨p,hp⟩ := ax u v
    rw [A.supply]
    exact ⟨p,u,hu,v,hv,hp⟩
  let F := fun z => ∃ i j, A.B.r i a.val ∧ A.B.r j a.val ∧ R i j ∧ join A.B.r g i j z
  have df : Reflection.D A.B.r (fun v : Unit → S.X => F (v ())) := by
    unfold F
    repeat' first | apply memC | apply dr | apply joinD | apply D.and | apply D.ex
  obtain ⟨x,hx⟩ := separateD S (basicOfLocal hs) (A.B.large.pair a a).val
    (R := F) (by exact A.supply ▸ df)
  refine ⟨x,fun z h => ((hx z).mp h).1,fun i j => ?_⟩
  rw [hx]
  have same (i j : S.X) : S.r i j ↔ A.B.r i j := by rw [A.supply]
  simp only [same]
  constructor
  · rintro ⟨_,u,v,hu,hv,h,p,hp,k⟩
    obtain ⟨l,m,hq,e⟩ := (hg _ _).mp k
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hp hq
    obtain ⟨rfl,rfl⟩ := A.B.large.inj _ _ _ _ (Subtype.ext e)
    exact ⟨hu,hv,h⟩
  · rintro ⟨hi,hj,h⟩
    obtain ⟨p,hp⟩ := mk i.val j.val
    refine ⟨(A.B.large.order _ _ _ _).mpr ?_,_,_,hi,hj,h,p,hp,
      (hg _ _).mpr ⟨i,j,hp,rfl⟩⟩
    have ax : IsOrdinal A.B.r A.B.support := A.B.large.ord
    have cmp := ((ordinalRealize A.B.r (fun _ => A.B.support) ()).2.1.mp ax).2.2.2.1
    have am : Maximum A.B.r a.val a.val a.val := .inl ⟨rfl,.inl rfl⟩
    rcases cmp _ j.property _ i.property with e|l|l
    · exact ⟨_,_,.inl ⟨rfl,.inl e⟩,am,.inl hi⟩
    · exact ⟨_,_,.inl ⟨rfl,.inr l⟩,am,.inl hi⟩
    · exact ⟨_,_,.inr ⟨rfl,l⟩,am,.inl hj⟩

theorem liftRelation (nice : A.Nice) (gs : Good S) (hs : LocalTheory S A.B.support)
    (hp : LocalTheory P A.B.cut)
    {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}}
    (hc : Mostowski.Images S.r c) (hd : Mostowski.Images T.r d)
    (ic : Function.Injective c) (id' : Function.Injective d)
    (a : S.X) (ha : S.r a A.B.support) (R : S.X → S.X → Prop) (dr : Def₂ S.r R) :
    ∃ (b : T.X) (U : T.X → T.X → Prop), d b = c a ∧ Core.setIncl T.r b (A.map A.B.cut) ∧ Def₂ T.r U ∧
      ∀ i j, S.r i a → S.r j a → ∀ v w, d v = c i → d w = c j → (U v w ↔ R i j) := by
  have same (i j : S.X) : S.r i j ↔ A.B.r i j := by rw [A.supply]
  let k : A.B.Lg := ⟨a,(same _ _).mp ha⟩
  obtain ⟨s,f,H,height,decode⟩ := seedProjections A
  have eq := seedCollapse A s H gs.1 hc hd
  obtain ⟨x,sub,col⟩ := codedRelation A hs k R (by rw [A.supply]; exact dr)
  obtain ⟨y,ey⟩ := (tracesAtSupport A nice gs hs hp hc hd ic id').1 x _
    ((same _ _).mpr (A.B.large.pair k k).property) sub
  let U := fun v w => ∃ z, T.r z y ∧ Core.graphValue T.r (f 0) z v ∧ Core.graphValue T.r (f 1) z w
  refine ⟨s k,U,eq k,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := (H k i).mp hi
    exact height j
  · intro α i j
    unfold U
    repeat' first | apply memC | apply graphC | apply Reflection.D.and | apply Reflection.D.ex
  intro i j hi hj v w ev ew
  have tr := SeedOrdinal.transitive nice.1.1
  let l : A.B.Lg := ⟨i,(same _ _).mp (tr _ ha _ hi)⟩
  let m : A.B.Lg := ⟨j,(same _ _).mp (tr _ ha _ hj)⟩
  have sv : s l = v := id' ((eq l).trans ev.symm)
  have sw : s m = w := id' ((eq m).trans ew.symm)
  have mem (t : A.B.Lg) : T.r (s t) y ↔ S.r t.val x := by
    rw [← memCollapse hd id',eq,ey,memCollapse hc ic]
  have inj : Function.Injective s := fun u v e => Subtype.ext
    (ic (((eq u).symm.trans (congrArg d e)).trans (eq v)))
  constructor
  · rintro ⟨z,hz,g,h⟩
    have sub' : d z ∈ c x := ey ▸ (memCollapse hd id').mpr hz
    obtain ⟨u,hu,eu⟩ := (hc _ _).mp sub'
    let b : A.B.Lg := ⟨u,(same _ _).mp (tr _ ((same _ _).mpr
      (A.B.large.pair k k).property) _ (sub u hu))⟩
    obtain ⟨p,q,e⟩ := A.B.large.onto b
    have eb : z = s (A.B.large.pair p q) := by
      rw [e]; exact id' (eu.symm.trans (eq b).symm)
    subst z
    have ep : l = p := inj (sv.trans ((decode ![p,q] 0 _).mp g))
    have em : m = q := inj (sw.trans ((decode ![p,q] 1 _).mp h))
    subst p q
    exact ((col _ _).mp ((mem _).mp hz)).2.2
  · intro h
    exact ⟨_,(mem _).mpr ((col l m).mpr ⟨hi,hj,h⟩),
      (decode ![l,m] 0 _).mpr sv.symm,(decode ![l,m] 1 _).mpr sw.symm⟩
end RelationCoding

namespace Local
open FirstOrder.Language Reflection Core ExtenderTruth.Codes ExtenderTruth.Ambient
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def Selection (S : Stage) (k : S.X) :=
  ∀ n (p : BinaryForm (Fin n)) v, SetTheory.choosesAt S.r p v k

private def chooseFormula {n : ℕ} (p : BinaryForm (Fin n)) : Form Unit :=
  Formula.iAlls (Fin n)
    ((Core.ball (.inl ()) (Core.exist
      (Formula.relabel (fun i => i.elim none (fun j => j.elim (some none)
        (fun l => some (some (.inr l))))) p))).imp
    (Core.exist (Core.functionGraph none (some (.inl ())) ⊓
      Core.ball (some (.inl ())) (Core.exist (Core.eval (some (some none)) (some none) none ⊓
        Formula.relabel (fun i => i.elim none (fun j => j.elim (some none)
          (fun l => some (some (some (.inr l)))))) p)))))

private theorem chooseFormulaReal (S : Stage.{u}) (v : Unit → S.X) {n : ℕ}
    (p : BinaryForm (Fin n)) :
    Core.truth S.r (chooseFormula p) v ↔ ∀ x, SetTheory.choosesAt S.r p x (v ()) := by
  let _ := Core.interpret S.r
  simp only [Core.truth,chooseFormula,Formula.realize_iAlls,Formula.realize_imp,
    Core.ball,univClause,existClause,Formula.realize_inf,memReal,realGraph,realEval,
    Formula.realize_relabel,Option.elim,Sum.elim_inl,SetTheory.choosesAt,Core.satisfies]
  have eq (x : Fin n → S.X) (i y : S.X) :
      (fun l : Option (Option (Unit ⊕ Fin n)) => l.elim y
        (fun m => m.elim i (Sum.elim v x))) ∘
        (fun l : Option (Option (Fin n)) => l.elim none
          (fun m => m.elim (some none) (fun a => some (some (.inr a))))) =
      (fun l => l.elim y (fun m => m.elim i x)) := by
    funext l; rcases l with _|(_|l) <;> rfl
  have eq' (x : Fin n → S.X) (f i y : S.X) :
      (fun l : Option (Option (Option (Unit ⊕ Fin n))) => l.elim y
        (fun m => m.elim i (fun j => j.elim f (Sum.elim v x)))) ∘
        (fun l : Option (Option (Fin n)) => l.elim none
          (fun m => m.elim (some none) (fun a => some (some (some (.inr a)))))) =
      (fun l => l.elim y (fun m => m.elim i x)) := by
    funext l; rcases l with _|(_|l) <;> rfl
  simp only [Option.elim] at eq eq'
  simp only [eq,eq']

theorem targetSelection (A : Active S P T) (h : LocalTheory P A.B.cut) :
    Selection T (A.map A.B.cut) := by
  intro n p
  exact (chooseFormulaReal T (A.map ∘ fun _ => A.B.cut) p).mp
    ((ChangeBase.elementaryFinite (activeElementary A) (chooseFormula p)
      (fun _ => A.B.cut)).mp ((chooseFormulaReal P _ p).mpr (fun v => (h.2 n p v).2)))

structure Ops (S : Stage) (k : S.X) : Prop where
  ext : Ext S
  basic : Basic S
  pair : Core.satisfies S.r Core.pairingAx default
  select : Selection S k

variable {k : S.X} (o : Ops S k)
include o

theorem cut (a : S.X) {R : S.X → Prop}
    (h : Reflection.D S.r (fun v : Unit → S.X => R (v ()))) :
    ∃ b, ∀ x, S.r x b ↔ S.r x a ∧ R x := separateD S o.basic a h

theorem choose {R : S.X → S.X → Prop} (d : Def₂ S.r R)
    (ex : ∀ i, S.r i k → ∃ y, R i y) :
    ∃ f, graphOn S.r f k ∧ ∀ i, S.r i k → ∃ y, graphValue S.r f i y ∧ R i y := by
  obtain ⟨n,p,v,e⟩ := Reflection.D.binary (R := R) (d true false)
  obtain ⟨f,hf,w⟩ := o.select n p v (fun i hi => by
    obtain ⟨y,hy⟩ := ex i hi
    exact ⟨y,(e _ _).mpr hy⟩)
  exact ⟨f,hf,fun i hi => by
    obtain ⟨y,hy,r⟩ := w i hi
    exact ⟨y,hy,(e _ _).mp r⟩⟩

theorem restrict {a f : S.X} (sub : setIncl S.r a k) (g : graphOn S.r f k) :
    ∃ u, graphOn S.r u a ∧ ∀ i y, graphValue S.r u i y ↔ S.r i a ∧ graphValue S.r f i y := by
  let R := fun p => ∃ i y, S.r i a ∧ kuratowski S.r i y p
  obtain ⟨u,hu⟩ := cut o f (R := R) (by
    unfold R; repeat' first | apply pairD | apply memC | apply Reflection.D.ex | apply Reflection.D.and)
  have e (i y) : graphValue S.r u i y ↔ S.r i a ∧ graphValue S.r f i y := by
    constructor
    · rintro ⟨p,hp,v⟩
      obtain ⟨l,j,z,hj,w⟩ := (hu _).mp hp
      exact ⟨(ChangeBase.pairUnique v w).1.symm ▸ hj,p,l,v⟩
    · rintro ⟨hi,p,hp,v⟩
      exact ⟨p,(hu p).mpr ⟨hp,i,y,hi,v⟩,v⟩
  refine ⟨u,⟨⟨fun i => ?_,fun i hi => ?_⟩,fun p hp => ?_⟩,e⟩
  · constructor
    · intro hi; obtain ⟨y,hy⟩ := (g.1.1 i).mp (sub i hi); exact ⟨y,(e i y).mpr ⟨hi,hy⟩⟩
    · rintro ⟨y,hy⟩; exact ((e i y).mp hy).1
  · simp only [e,hi,true_and]
    exact g.1.2 i (sub i hi)
  · obtain ⟨_,i,y,hi,v⟩ := (hu _).mp hp
    exact ⟨i,hi,y,v⟩

theorem selectOn {a : S.X} (sub : setIncl S.r a k) {R : S.X → S.X → Prop}
    (d : Def₂ S.r R) (ex : ∀ i, S.r i a → ∃ y, R i y) :
    ∃ f, graphOn S.r f a ∧ ∀ i y, graphValue S.r f i y → R i y := by
  obtain ⟨f,g,v⟩ := choose o (R := fun i y => S.r i a → R i y)
    (fun x y => (memC _ x a).imp (d x y)) (by
      intro i _
      by_cases hi : S.r i a
      · obtain ⟨y,hy⟩ := ex i hi
        exact ⟨y,fun _ => hy⟩
      · exact ⟨a,fun h => (hi h).elim⟩)
  obtain ⟨u,hu,e⟩ := restrict o sub g
  refine ⟨u,hu,fun i y hy => ?_⟩
  obtain ⟨hi,q⟩ := (e i y).mp hy
  obtain ⟨z,hz,w⟩ := v i (sub i hi)
  exact (g.1.2 _ (sub _ hi)).unique hz q ▸ w hi
end Local

namespace Local
open Core Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
def Def₃ (S : Stage) (F : S.X → S.X → S.X → Prop) :=
  ∀ {α : Type} (x y z : α), D S.r (fun s => F (s x) (s y) (s z))

def Partial (S : Stage) (a : S.X) (R : S.X → S.X → Prop)
    (F : S.X → S.X → S.X → Prop) (u g : S.X) :=
  graphOn S.r g u ∧ ∀ i, S.r i u →
    S.r i a ∧ (∀ j, S.r j a → R j i → S.r j u) ∧
    ∀ y, graphValue S.r g i y → F i g y

def Done (S : Stage) (a : S.X) (R : S.X → S.X → Prop)
    (F : S.X → S.X → S.X → Prop) (i y : S.X) :=
  ∃ u g, Partial S a R F u g ∧ graphValue S.r g i y

theorem graphOnD {α : Type} (S : Stage) (f a : α) :
    D S.r (fun s => graphOn S.r (s f) (s a)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,fun x => .inl (if x then f else a),
    fun _ => (graphFormulas S.r _ true false true).2.2.1⟩

theorem doneD {a : S.X} {R : S.X → S.X → Prop} {F : S.X → S.X → S.X → Prop}
    (r : Def₂ S.r R) (d : Def₃ S F) : Def₂ S.r (Done S a R F) := by
  intro α i y
  unfold Done Partial
  repeat' first | apply graphOnD | apply graphD | apply D.mem | apply memC | apply r | apply d
                | apply D.and | apply D.ex | apply D.all | apply D.imp

variable {k a : S.X} {R : S.X → S.X → Prop} {F : S.X → S.X → S.X → Prop}

structure Rule (S : Stage) (a : S.X) (R : S.X → S.X → Prop)
    (F : S.X → S.X → S.X → Prop) : Prop where
  rel : Def₂ S.r R
  defn : Def₃ S F
  wf : WellFounded (fun x y : Below S.r a => R x.val y.val)
  localize : ∀ i, S.r i a → ∀ f g,
    (∀ j, S.r j a → R j i → ∀ y, graphValue S.r f j y ↔ graphValue S.r g j y) →
      ∀ y, F i f y ↔ F i g y
  total : ∀ i, S.r i a → ∀ u g, graphOn S.r g u →
    (∀ j, S.r j a → R j i → S.r j u) → ∃! y, F i g y

variable (o : Ops S k) (sub : setIncl S.r a k) (r : Rule S a R F)

include r in
theorem uniqueDone (i : Below S.r a) :
    ∀ y z, Done S a R F i.val y → Done S a R F i.val z → y = z := by
  induction i using r.wf.induction with
  | h i ih =>
    rintro y z ⟨u,f,hf,hy⟩ ⟨v,g,hg,hz⟩
    have p := hf.2 _ ((hf.1.1.1 _).mpr ⟨_,hy⟩)
    have q := hg.2 _ ((hg.1.1.1 _).mpr ⟨_,hz⟩)
    have same (j) (hj : S.r j a) (lt : R j i.val) (b) :
        graphValue S.r f j b ↔ graphValue S.r g j b := by
      obtain ⟨x,hx⟩ := (hf.1.1.1 j).mp (p.2.1 j hj lt)
      obtain ⟨w,hw⟩ := (hg.1.1.1 j).mp (q.2.1 j hj lt)
      have eq := ih ⟨j,hj⟩ lt x w ⟨u,f,hf,hx⟩ ⟨v,g,hg,hw⟩
      subst w
      exact ⟨fun h => (hf.1.1.2 _ (p.2.1 j hj lt)).unique hx h ▸ hw,
        fun h => (hg.1.1.2 _ (q.2.1 j hj lt)).unique hw h ▸ hx⟩
    exact (r.total _ i.property v g hg.1 q.2.1).unique
      ((r.localize _ i.property f g same y).mp (p.2.2 y hy)) (q.2.2 z hz)

include o sub r in
/-- Glue the unique values attained by partial solutions. If an index
is missing, a minimal such index extends the glued solution by one row,
contradicting the definition of the domain. -/
theorem recursion : ∃ f, graphOn S.r f a ∧ ∀ i y, graphValue S.r f i y → F i f y := by
  have d : Def₂ S.r (Done S a R F) := doneD r.rel r.defn
  obtain ⟨u,hu⟩ := cut o a (R := fun i => ∃ y, Done S a R F i y)
    (D.ex (d (some ()) none))
  have ua : setIncl S.r u a := fun i hi => ((hu i).mp hi).1
  obtain ⟨g,hg,done⟩ := selectOn o (a := u) (fun i hi => sub i (ua i hi)) d
    (fun i hi => ((hu i).mp hi).2)
  have ok : Partial S a R F u g := by
    refine ⟨hg,fun i hi => ?_⟩
    have key (y) (hy : graphValue S.r g i y) :
        (∀ j, S.r j a → R j i → S.r j u) ∧ F i g y := by
      obtain ⟨v,f,p,q⟩ := done i y hy
      have h := p.2 _ ((p.1.1.1 _).mpr ⟨_,q⟩)
      have pre (j) (hj : S.r j a) (lt : R j i) : S.r j u := by
        obtain ⟨z,hz⟩ := (p.1.1.1 _).mp (h.2.1 _ hj lt)
        exact (hu _).mpr ⟨hj,z,v,f,p,hz⟩
      refine ⟨pre,(r.localize i (ua i hi) f g ?_ y).mp (h.2.2 y q)⟩
      intro j hj lt b
      obtain ⟨z,hz⟩ := (p.1.1.1 _).mp (h.2.1 _ hj lt)
      obtain ⟨w,hw⟩ := (hg.1.1 _).mp (pre _ hj lt)
      have eq := uniqueDone r ⟨j,hj⟩ z w ⟨v,f,p,hz⟩ (done j w hw)
      subst w
      exact ⟨fun k => (p.1.1.2 _ (h.2.1 _ hj lt)).unique hz k ▸ hw,
        fun k => (hg.1.2 _ (pre _ hj lt)).unique hw k ▸ hz⟩
    obtain ⟨y,hy⟩ := (hg.1.1 _).mp hi
    exact ⟨ua i hi,(key _ hy).1,fun z hz => (key z hz).2⟩
  have allDone (i : Below S.r a) : S.r i.val u := by
    induction i using r.wf.induction with
    | h i ih =>
      by_contra no
      have pre (j) (hj : S.r j a) (lt : R j i.val) := ih ⟨j,hj⟩ lt
      obtain ⟨y,hy,_⟩ := r.total _ i.property u g hg pre
      obtain ⟨v,hv⟩ := cut o a (R := fun x => S.r x u ∨ x = i.val)
        (orD (memC S.r () u) ((eqD S.r true false).sub
          (fun b => if b then .inl () else .inr i.val)))
      have uv (j) (hj : S.r j u) := (hv j).mpr ⟨ua _ hj,.inl hj⟩
      have iv := (hv _).mpr ⟨i.property,.inr rfl⟩
      let B := fun j z => graphValue S.r g j z ∨ (j = i.val ∧ z = y)
      have bd : Def₂ S.r B := by
        intro α j z
        unfold B
        apply orD (graphC _ _ _ _)
        exact ((eqD S.r true false).sub (fun b => if b then .inl j else .inr i.val)).and
          ((eqD S.r true false).sub (fun b => if b then .inl z else .inr y))
      obtain ⟨f,hf,kf⟩ := selectOn o (a := v) (fun j hj => sub j ((hv j).mp hj).1) bd (by
        intro j hj
        rcases ((hv _).mp hj).2 with h|e
        · obtain ⟨z,hz⟩ := (hg.1.1 _).mp h
          exact ⟨_,.inl hz⟩
        · exact ⟨y,.inr ⟨e,rfl⟩⟩)
      have old (j) (hj : S.r j u) (z) : graphValue S.r g j z ↔ graphValue S.r f j z := by
        have k (b) (h : graphValue S.r f j b) : graphValue S.r g j b :=
          (kf j b h).resolve_right fun e => no (e.1 ▸ hj)
        obtain ⟨b,hb⟩ := (hf.1.1 _).mp (uv j hj)
        exact ⟨fun h => (hg.1.2 _ hj).unique (k _ hb) h ▸ hb,k _⟩
      have fresh (z) (h : graphValue S.r f i.val z) : z = y :=
        ((kf _ z h).resolve_left fun e => no ((hg.1.1 _).mpr ⟨_,e⟩)).2
      obtain ⟨b,hb⟩ := (hf.1.1 _).mp iv
      apply no
      refine (hu _).mpr ⟨i.property,b,v,f,⟨hf,?_⟩,hb⟩
      intro j hj
      obtain ⟨ja,ju⟩ := (hv _).mp hj
      rcases ju with h|e
      · have p := (ok.2 j h).2
        exact ⟨ja,fun l hl lt => uv l (p.1 l hl lt),fun z hz =>
          (r.localize j ja g f (fun l hl lt => old l (p.1 l hl lt)) z).mp
            (p.2 z ((old j h z).mpr hz))⟩
      · subst j
        refine ⟨ja,fun l hl lt => uv l (pre _ hl lt),fun z hz => ?_⟩
        rw [fresh _ hz]
        exact (r.localize _ ja g f (fun l hl lt => old l (pre l hl lt)) y).mp hy
  have eq := o.ext u a (fun x => ⟨ua _,fun h => allDone ⟨x,h⟩⟩)
  exact ⟨g,eq ▸ hg,fun i y hy => (ok.2 _ ((hg.1.1 _).mpr ⟨_,hy⟩)).2.2 _ hy⟩
end Local

namespace Local
open Core Reflection ExtenderTruth.Codes
variable {k a : S.X} (o : Ops S k)
include o
theorem union (x : S.X) : ∃ y, ∀ z, S.r z y ↔ ∃ t, S.r t x ∧ S.r z t :=
  (unionSemantics S.r).mp o.basic.1 x

theorem rangeBound (g : S.X) : ∃ y, ∀ i z, graphValue S.r g i z → S.r z y := by
  obtain ⟨v,hv⟩ := union o g
  obtain ⟨u,hu⟩ := union o v
  refine ⟨u,?_⟩
  rintro i z ⟨p,hp,s,_,q,hq,h⟩
  exact (hu _).mpr ⟨q,(hv _).mpr ⟨p,hp,(h _).mpr (.inr rfl)⟩,(hq _).mpr (.inr rfl)⟩

theorem uniqueSet {R : S.X → Prop} (ex : ∃ y, ∀ z, S.r z y ↔ R z) :
    ∃! y, ∀ z, S.r z y ↔ R z := by
  obtain ⟨y,hy⟩ := ex
  exact ⟨y,hy,fun x hx => o.ext x y fun z => (hx z).trans (hy z).symm⟩

theorem collapse {U : S.X → S.X → Prop} (du : Def₂ S.r U)
    (sub : setIncl S.r a k) (wf : WellFounded fun i j : Below S.r a => U i.val j.val) :
    ∃ g, graphOn S.r g a ∧ ∀ i y, graphValue S.r g i y →
      ∀ z, S.r z y ↔ ∃ j, S.r j a ∧ U j i ∧ graphValue S.r g j z := by
  let F := fun i g y => ∀ z, S.r z y ↔ ∃ j, S.r j a ∧ U j i ∧ graphValue S.r g j z
  apply recursion o sub (R := U) (F := F)
  refine ⟨du,?_,wf,?_,?_⟩
  · intro α i g y
    unfold F
    repeat' first | apply graphD | apply D.mem | apply memC | apply du | apply iffD |
      apply D.all | apply D.ex | apply D.and
  · intro i _ f g h y
    unfold F
    exact forall_congr' fun z => iff_congr Iff.rfl $
      exists_congr fun j => and_congr_right fun hj => and_congr_right fun lt => h j hj lt z
  · intro i _ u g _ _
    apply uniqueSet o
    obtain ⟨v,hv⟩ := rangeBound o g
    let R := fun z => ∃ j, S.r j a ∧ U j i ∧ graphValue S.r g j z
    have di {α : Type} (x : α) : D S.r (fun s => U (s x) i) :=
      (du true false).sub (fun b => if b then .inl x else .inr i)
    obtain ⟨b,hb⟩ := cut o v (R := R) (by
      unfold R; repeat' first | apply graphC | apply memC | apply di | apply D.ex | apply D.and)
    exact ⟨b,fun z => (hb z).trans ⟨And.right,fun q =>
      ⟨by obtain ⟨j,_,_,w⟩ := q; exact hv j z w,q⟩⟩⟩
end Local

/-- Internal enumerations need not be injective. Transitivity of the
range makes the membership relation on indices sufficient for decoding. -/
def SmallRanks (S : Stage.{u}) (ρ : S.X) (c : S.X → ZFSet.{u}) :=
  ∀ β < (c ρ).rank, ∃ a g, S.r a ρ ∧ Core.graphOn S.r g a ∧
    (∀ i x, Core.graphValue S.r g i x → ∀ y, S.r y x →
      ∃ j, Core.graphValue S.r g j y) ∧
    ∀ x, (c x).rank < β → ∃ i, Core.graphValue S.r g i x

open Core Reflection ExtenderTruth.Codes in
theorem copySmallRanks (A : Active S P T) (nice : A.Nice) (gs : Good S)
    (hs : LocalTheory S A.B.support) (hp : LocalTheory P A.B.cut)
    {c : S.X → ZFSet.{u}} {d : T.X → ZFSet.{u}}
    (hc : Mostowski.Images S.r c) (hd : Mostowski.Images T.r d)
    (ic : Function.Injective c) (id' : Function.Injective d)
    (small : SmallRanks S A.B.support c) : Covers c d A.B.support := by
  have th := modelsStep (Step.use (n := 0) le_rfl A) hp.1
  have ot : Local.Ops T (A.map A.B.cut) := ⟨activeExt A hp,basicTarget A hp,
    th _ (.inl (by simp)),Local.targetSelection A hp⟩
  intro β lt
  obtain ⟨a,g,ha,hg,tr,cov⟩ := small β lt
  let R := fun i j => ∃ x y, graphValue S.r g i x ∧ graphValue S.r g j y ∧ S.r x y
  have dr : Def₂ S.r R := by
    intro α i j
    unfold R
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and
  obtain ⟨b,U,e,sub,du,eq⟩ := liftRelation A nice gs hs hp hc hd ic id' a ha R dr
  let X := Below S.r a
  let Y := Below T.r b
  choose x hx using fun i : X => (hg.1.1 _).mp i.property
  have ex (v : Y) : ∃ i : X, d v.val = c i.val := by
    have m := (memCollapse hd id').mpr v.property
    rw [e] at m
    obtain ⟨i,hi,h⟩ := (hc _ _).mp m
    exact ⟨⟨i,hi⟩,h.symm⟩
  choose j hj using ex
  have onto : Function.Surjective j := by
    intro i
    have m := (memCollapse hc ic).mpr i.property
    rw [← e] at m
    obtain ⟨v,hv,h⟩ := (hd _ _).mp m
    exact ⟨⟨v,hv⟩,Subtype.ext (ic ((hj _).symm.trans h))⟩
  have order (v w : Y) : U v.val w.val ↔ S.r (x (j v)) (x (j w)) := by
    rw [eq _ _ (j v).property (j w).property _ _ (hj v) (hj w)]
    constructor
    · rintro ⟨l,m,hl,hm,h⟩
      rwa [← (hg.1.2 _ (j v).property).unique hl (hx (j v)),
        ← (hg.1.2 _ (j w).property).unique hm (hx (j w))]
    · exact fun h => ⟨_,_,hx _,hx _,h⟩
  have wf : WellFounded (fun v w : Y => U v.val w.val) :=
    Subrelation.wf (fun {v w} => (order v w).mp) (InvImage.wf (fun v => x (j v)) gs.1)
  obtain ⟨f,hf,read⟩ := Local.collapse ot du sub wf
  choose y hy using fun v : Y => (hf.1.1 _).mp v.property
  have values (v : Y) : d (y v) = c (x (j v)) := by
    induction v using wf.induction with
    | h v ih =>
      ext z
      rw [hd,hc]
      constructor
      · rintro ⟨l,hl,rfl⟩
        obtain ⟨w,hw,p,q⟩ := (read _ _ (hy v) _).mp hl
        let t : Y := ⟨w,hw⟩
        have lq := (hf.1.2 _ hw).unique q (hy t)
        exact ⟨_,(order t v).mp p,((ih t p).symm.trans (congrArg d lq.symm))⟩
      · rintro ⟨l,hl,rfl⟩
        obtain ⟨i,hi⟩ := tr _ _ (hx (j v)) _ hl
        obtain ⟨w,hw⟩ := onto ⟨i,(hg.1.1 _).mpr ⟨_,hi⟩⟩
        have q : x (j w) = l := by
          rw [hw]; exact (hg.1.2 i ((hg.1.1 _).mpr ⟨_,hi⟩)).unique (hx ⟨i,(hg.1.1 _).mpr ⟨_,hi⟩⟩) hi
        have p := (order w v).mpr (by rwa [q])
        exact ⟨_,(read _ _ (hy v) _).mpr ⟨_,w.property,p,hy w⟩,
          (ih w p).trans (congrArg c q)⟩
  have q := (graphCollapse hc ic (f := x)).mp ⟨hg,hx⟩
  have r := (graphCollapse hd id' (f := y)).mp ⟨hf,hy⟩
  refine ⟨a,g,b,f,ha,e.symm,?_,?_,?_⟩
  · ext z
    rw [q,r]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨v,rfl⟩ := onto i
      exact ⟨v,by rw [hj,values]⟩
    · rintro ⟨v,rfl⟩
      exact ⟨j v,by rw [hj,values]⟩
  · intro i _ z w p u
    obtain ⟨j,hj⟩ := (q _).mp p
    obtain ⟨l,hl⟩ := (q _).mp u
    obtain ⟨ij,ez⟩ := ZFSet.pair_inj.mp hj
    obtain ⟨il,ew⟩ := ZFSet.pair_inj.mp hl
    have jl : j = l := Subtype.ext (ic (ij.symm.trans il))
    rw [ez,ew,jl]
  · intro z hz
    obtain ⟨i,hi⟩ := cov z hz
    exact ⟨_,(memCollapse hc ic).mpr ((hg.1.1 _).mpr ⟨_,hi⟩),
      (evalCollapse hc ic).mp hi⟩

namespace Local
open Core Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
variable {k : S.X} (o : Ops S k) (h : LocalTheory S k)

theorem opsOf (ext : Ext S) (z : LocalTheory S k) : Ops S k :=
  ⟨ext,basicOfLocal z,z.1 _ (.inl (by simp)),fun n p v => (z.2 n p v).2⟩

include h in
theorem power (a : S.X) : ∃ b, ∀ t, S.r t b ↔ setIncl S.r t a :=
  (powerSetSemantics S.r).mp (h.1 _ (.inl (by simp))) a

include o in
theorem pair (x y : S.X) : ∃ z, twoSet S.r x y z :=
  (pairingSemantics S.r).mp o.pair x y

include o h in
theorem identity (a : S.X) : ∃ f, graphOn S.r f a ∧ ∀ i, S.r i a → graphValue S.r f i i := by
  obtain ⟨b,hb⟩ := power h a
  obtain ⟨c,hc⟩ := power h b
  let R := fun z => ∃ i, S.r i a ∧ kuratowski S.r i i z
  obtain ⟨f,hf⟩ := cut o c (R := R) (by
    unfold R; repeat' first | apply pairD | apply memC | apply D.ex | apply D.and)
  have val (i) (hi : S.r i a) : graphValue S.r f i i := by
    obtain ⟨u,hu⟩ := pair o i i
    obtain ⟨v,hv⟩ := pair o u u
    have m : S.r u b := (hb _).mpr (fun x hx => by
      rcases (hu x).mp hx with rfl|rfl <;> exact hi)
    have n : S.r v c := (hc _).mpr (fun x hx => by
      rcases (hv x).mp hx with rfl|rfl <;> exact m)
    have p : kuratowski S.r i i v := ⟨_,hu,_,hu,hv⟩
    exact ⟨_,(hf _).mpr ⟨n,_,hi,p⟩,p⟩
  have back (i y) (hy : graphValue S.r f i y) : S.r i a ∧ y = i := by
    obtain ⟨z,hz,p⟩ := hy
    obtain ⟨_,j,hj,q⟩ := (hf _).mp hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact ⟨hj,rfl⟩
  refine ⟨f,⟨⟨fun i => ⟨fun hi => ⟨i,val i hi⟩,fun ⟨y,hy⟩ => (back i y hy).1⟩,
    fun i hi => ⟨i,val i hi,fun y hy => (back i y hy).2⟩⟩,?_⟩,val⟩
  intro z hz
  obtain ⟨_,i,hi,hp⟩ := (hf z).mp hz
  exact ⟨i,hi,i,hp⟩

def Nonvoid (S : Stage) (x : S.X) := ∃ z, S.r z x
def Residual (S : Stage) (a i f u : S.X) :=
  ∀ z, S.r z u ↔ S.r z a ∧ ¬∃ j, S.r j i ∧ graphValue S.r f j z

include o h in
theorem pick (a : S.X) :
    ∃ f, ∀ u, setIncl S.r u a → Nonvoid S u →
      (∃! y, graphValue S.r f u y) ∧ ∀ y, graphValue S.r f u y → S.r y u := by
  obtain ⟨p,hp⟩ := power h a
  obtain ⟨I,hI⟩ := cut o p (R := Nonvoid S) (by unfold Nonvoid; apply D.ex; apply D.mem)
  obtain ⟨g,hg,v⟩ := identity o h I
  obtain ⟨f,hf,w⟩ := (choiceSemantics S.r).mp (h.1 _ (.inl (by simp))) I g
    ⟨hg,fun i hi y hy => by
      rw [(hg.1.2 i hi).unique hy (v i hi)]
      exact ((hI _).mp hi).2⟩
  refine ⟨f,fun u hu hn => ?_⟩
  have m := (hI _).mpr ⟨(hp u).mpr hu,hn⟩
  obtain ⟨x,hx,fx⟩ := w u m u (v u m)
  exact ⟨hf.1.2 u m,fun y hy => (hf.1.2 _ m).unique fx hy ▸ hx⟩

theorem eqC {α : Type} (r : S.X → S.X → Prop) (x : α) (a : S.X) :
    D r (fun s => s x = a) :=
  (eqD r true false).sub (fun b => if b then .inl x else .inr a)

def ListsSet (S : Stage) (a d f : S.X) :=
  graphOn S.r f d ∧ ∀ x, S.r x a ↔ ∃ i, graphValue S.r f i x

def LongInjection (S : Stage) (a k : S.X) :=
  ∃ f, graphOn S.r f k ∧ (∀ i y, graphValue S.r f i y → S.r y a) ∧
    ∀ i j y, graphValue S.r f i y → graphValue S.r f j y → i = j

include o h in
theorem enumerate (wf : WellFounded S.r) (ord : IsOrdinal S.r k)
    (a : S.X) (no : ¬LongInjection S a k) :
    ∃ d f, S.r d k ∧ ListsSet S a d f := by
  obtain ⟨p,hp⟩ := pick o h a
  let F := fun i f y => ∃ u, Residual S a i f u ∧
    (Nonvoid S u → graphValue S.r p u y) ∧ (¬Nonvoid S u → y = k)
  have ok := (ordinalRealize S.r (fun _ => k) ()).2.1.mp ord
  have rule : Rule S k S.r F := by
    refine ⟨D.mem _,?_,InvImage.wf Subtype.val wf,?_,?_⟩
    · intro α i f y
      unfold F Residual Nonvoid
      repeat' first | apply graphD | apply graphC | apply D.mem | apply memC | apply eqC (S := S)
                    | apply iffD | apply D.neg | apply D.imp | apply D.and | apply D.ex | apply D.all
    · intro i hi f g eq y
      have e (u) : Residual S a i f u ↔ Residual S a i g u := by
        unfold Residual
        exact forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun _ =>
          not_congr (exists_congr fun j => and_congr_right fun hj => eq j (ok.1 _ hi _ hj) hj z))
      exact exists_congr fun u => and_congr (e u) Iff.rfl
    · intro i hi u g hg _
      obtain ⟨v,hv,_⟩ := uniqueSet o (cut o a
        (R := fun z => ¬∃ j, S.r j i ∧ graphValue S.r g j z) (by
          repeat' first | apply graphC | apply memC | apply D.neg | apply D.ex | apply D.and))
      by_cases e : Nonvoid S v
      · obtain ⟨y,hy,un⟩ := (hp v (fun z hz => ((hv _).mp hz).1) e).1
        refine ⟨y,⟨v,hv,fun _ => hy,fun ne => (ne e).elim⟩,?_⟩
        rintro z ⟨b,hb,w,_⟩
        obtain rfl := o.ext b v (fun x => (hb x).trans (hv x).symm)
        exact un _ (w e)
      · refine ⟨k,⟨v,hv,fun t => (e t).elim,fun _ => rfl⟩,?_⟩
        rintro z ⟨b,hb,_,w⟩
        obtain rfl := o.ext b v (fun x => (hb x).trans (hv x).symm)
        exact w e
  obtain ⟨g,hg,read⟩ := recursion o (fun _ => id) rule
  let exhausted := fun i => ∀ z, S.r z a → ∃ j, S.r j i ∧ graphValue S.r g j z
  have fresh (i y) (hi : ¬exhausted i) (hy : graphValue S.r g i y) :
      S.r y a ∧ ¬∃ j, S.r j i ∧ graphValue S.r g j y := by
    obtain ⟨v,hv,w,_⟩ := read _ _ hy
    have ne : Nonvoid S v := by
      by_contra empty
      exact hi fun z hz => Classical.byContradiction fun h =>
        empty ⟨z,(hv z).mpr ⟨hz,h⟩⟩
    exact (hv _).mp ((hp v (fun z hz => ((hv _).mp hz).1) ne).2 _ (w ne))
  have ex : ∃ i, S.r i k ∧ exhausted i := by
    by_contra hn
    have q (i y) (hy : graphValue S.r g i y) :=
      fresh i y (fun e => hn ⟨_,(hg.1.1 _).mpr ⟨_,hy⟩,e⟩) hy
    refine no ⟨g,hg,fun i y hy => (q i y hy).1,fun i j y v w => ?_⟩
    rcases ok.2.2.2.1 _ ((hg.1.1 _).mpr ⟨_,v⟩) _ ((hg.1.1 _).mpr ⟨_,w⟩) with e|e|e
    · exact e
    · exact ((q j y w).2 ⟨i,e,v⟩).elim
    · exact ((q i y v).2 ⟨j,e,w⟩).elim
  obtain ⟨i,hi,min⟩ := wf.has_min {i | S.r i k ∧ exhausted i} ex
  obtain ⟨f,hf,v⟩ := restrict o (ok.1 _ hi.1) hg
  refine ⟨i,f,hi.1,hf,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨j,hj,w⟩ := hi.2 x hx
    exact ⟨j,(v _ _).mpr ⟨hj,w⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨m,w⟩ := (v _ _).mp hj
    exact (fresh j x (fun e => min j ⟨ok.1 _ hi.1 _ m,e⟩ m) w).1

def Hierarchy (S : Stage) (k V : S.X) :=
  graphOn S.r V k ∧ ∀ i y, graphValue S.r V i y →
    ∀ z, S.r z y ↔ ∃ j x, S.r j i ∧ graphValue S.r V j x ∧ setIncl S.r z x

theorem inclD {α : Type} (S : Stage) (i j : α) :
    D S.r (fun s => setIncl S.r (s i) (s j)) :=
  D.all ((D.mem S.r none (some i)).imp (D.mem S.r none (some j)))

include o h in
theorem hierarchy (wf : WellFounded S.r) (ord : IsOrdinal S.r k) :
    ∃ V, Hierarchy S k V := by
  let F := fun i g y => ∀ z, S.r z y ↔ ∃ j x, S.r j i ∧ graphValue S.r g j x ∧ setIncl S.r z x
  apply recursion o (a := k) (fun _ => id) (R := S.r) (F := F)
  refine ⟨D.mem _,?_,InvImage.wf Subtype.val wf,?_,?_⟩
  · intro α i g y
    unfold F
    repeat' first | apply inclD | apply graphD | apply D.mem | apply iffD | apply D.ex |
      apply D.and | apply D.all
  · intro i hi f g eq y
    unfold F
    refine forall_congr' fun z => iff_congr Iff.rfl (exists_congr fun j =>
      exists_congr fun x => and_congr_right fun hj => ?_)
    exact and_congr (eq _ (SeedOrdinal.transitive ord _ hi _ hj) hj _) Iff.rfl
  · intro i _ u g _ _
    apply uniqueSet o
    obtain ⟨b,hb⟩ := rangeBound o g
    obtain ⟨w,hw⟩ := union o b
    obtain ⟨p,hp⟩ := power h w
    let R := fun z => ∃ j x, S.r j i ∧ graphValue S.r g j x ∧ setIncl S.r z x
    obtain ⟨y,hy⟩ := cut o p (R := R) (by
      unfold R
      repeat' first | apply inclD | apply graphC | apply memC | apply D.ex | apply D.and)
    refine ⟨y,fun z => (hy z).trans ⟨And.right,fun q => ⟨?_,q⟩⟩⟩
    obtain ⟨j,x,_,hg,sub⟩ := q
    exact (hp z).mpr fun t ht => (hw t).mpr ⟨_,hb _ _ hg,sub t ht⟩

theorem levelRank (wf : WellFounded S.r) (ord : IsOrdinal S.r k) {V : S.X} (H : Hierarchy S k V)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c)
    (i : S.X) : ∀ y, graphValue S.r V i y → ∀ z, S.r z y ↔ (c z).rank < (c i).rank := by
  induction i using wf.induction with
  | h i ih =>
    intro y hy z
    rw [H.2 i y hy,ZFSet.lt_rank_iff]
    constructor
    · rintro ⟨j,x,hj,hx,sub⟩
      refine ⟨_,(memCollapse hc ic).mpr hj,ZFSet.rank_le_iff.mpr ?_⟩
      intro t ht
      obtain ⟨w,hw,rfl⟩ := (hc _ _).mp ht
      exact (ih j hj x hx w).mp (sub _ hw)
    · rintro ⟨t,ht,le⟩
      obtain ⟨j,hj,rfl⟩ := (hc _ _).mp ht
      have hi := (H.1.1.1 i).mpr ⟨y,hy⟩
      have hjk : S.r j k := SeedOrdinal.transitive ord _ hi _ hj
      obtain ⟨x,hx⟩ := (H.1.1.1 _).mp hjk
      exact ⟨j,x,hj,hx,fun w hw => (ih j hj x hx w).mpr
        ((ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr hw)).trans_le le)⟩

def Indexed (S : Stage) (k a : S.X) :=
  ∃ d, S.r d k ∧ ∃ R : S.X → S.X → Prop, Def₂ S.r R ∧
    (∀ i x y, R i x → R i y → x = y) ∧
    ∀ x, S.r x a → ∀ y, S.r y x → ∃ i, S.r i d ∧ R i y

include o in
theorem noInjection (inacc : Inaccessible S k) {a : S.X} (index : Indexed S k a) :
    ¬ LongInjection S a k := by
  obtain ⟨d,hd,R,dr,un,cover⟩ := index
  rintro ⟨f,hf,into,inj⟩
  let B := fun i z => ∃ x y, graphValue S.r f i x ∧ S.r y x ∧ R z y
  let F := fun i u => ∀ z, S.r z u ↔ S.r z d ∧ B i z
  have db : Def₂ S.r B := by
    intro α i z
    unfold B
    repeat' first | apply graphC | apply D.mem | apply dr | apply D.and | apply D.ex
  have df : Def₂ S.r F := by
    intro α i u
    unfold F
    repeat' first | apply D.mem | apply memC | apply db | apply iffD | apply D.and | apply D.all
  obtain ⟨g,hg,hval⟩ := selectOn o (a := k) (fun _ => id) df (fun i _ =>
    cut o d (R := B i) ((db true false).sub (fun b => if b then .inr i else .inl ())))
  refine inacc.2.2.2 d hd ⟨g,hg,fun i y _ hy z hz => ((hval i y hy z).mp hz).1,?_⟩
  have read (i x u) (hx : graphValue S.r f i x) (v : graphValue S.r g i u)
      (z y) (hz : S.r z d) (r : R z y) : S.r z u ↔ S.r y x := by
    rw [hval i u v z,and_iff_right hz]
    constructor
    · rintro ⟨b,w,p,q,e⟩
      rwa [← (hf.1.2 _ ((hf.1.1 _).mpr ⟨_,hx⟩)).unique p hx,← un z w y e r]
    · exact fun h => ⟨_,_,hx,h,r⟩
  intro i j u hi hj gi gj
  obtain ⟨x,hx⟩ := (hf.1.1 i).mp hi
  obtain ⟨y,hy⟩ := (hf.1.1 j).mp hj
  have eq : x = y := by
    apply o.ext
    intro t
    constructor
    · intro ht
      obtain ⟨z,hz,r⟩ := cover x (into _ _ hx) _ ht
      exact (read _ _ _ hy gj _ _ hz r).mp ((read _ _ _ hx gi _ _ hz r).mpr ht)
    · intro ht
      obtain ⟨z,hz,r⟩ := cover y (into _ _ hy) _ ht
      exact (read _ _ _ hx gi _ _ hz r).mp ((read _ _ _ hy gj _ _ hz r).mpr ht)
  exact inj i j x hx (eq.symm ▸ hy)

/-- A definable pairing with bounded rectangles. -/
def Packing (S : Stage) (k : S.X) :=
  ∃ p : S.X → S.X → S.X → Prop, Def₃ S p ∧
    (∀ i j z u v, p i j z → p u v z → i = u ∧ j = v) ∧
    ∀ a b, S.r a k → S.r b k → ∃ d, S.r d k ∧
      ∀ i j, S.r i a → S.r j b → ∃ z, S.r z d ∧ p i j z

include o in
theorem packing (C : Coding S.r k) (cg : C.coded) : Packing S k := by
  obtain ⟨g,hg⟩ := cg
  have read (i j z : S.X) : join S.r g i j z ↔
      ∃ a b : Below S.r k, a.val = i ∧ b.val = j ∧ (C.pair a b).val = z := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨a,b,hq,e⟩ := (hg _ _).mp h
      obtain ⟨u,v⟩ := ChangeBase.pairUnique hq hp
      exact ⟨_,_,u,v,e⟩
    · rintro ⟨a,b,rfl,rfl,rfl⟩
      obtain ⟨s,hs⟩ := pair o a.val a.val
      obtain ⟨t,ht⟩ := pair o a.val b.val
      obtain ⟨p,hp⟩ := pair o s t
      have q : kuratowski S.r a.val b.val p := ⟨_,hs,_,ht,hp⟩
      exact ⟨_,q,(hg _ _).mpr ⟨a,b,q,rfl⟩⟩
  refine ⟨join S.r g,fun i j z => joinD _ _ _ _ _,?_,?_⟩
  · intro i j z u v h l
    obtain ⟨a,b,rfl,rfl,rfl⟩ := (read _ _ _).mp h
    obtain ⟨x,y,rfl,rfl,e⟩ := (read _ _ _).mp l
    obtain ⟨rfl,rfl⟩ := C.inj _ _ _ _ (Subtype.ext e)
    exact ⟨rfl,rfl⟩
  · intro a b ha hb
    have ord := (ordinalRealize S.r (fun _ => k) ()).2.1.mp C.ord
    have cmp := ord.2.2.2.1
    have tr := ord.2.2.2.2
    have ex : ∃ m, S.r m k ∧ setIncl S.r a m ∧ setIncl S.r b m := by
      rcases cmp a ha b hb with e|e|e
      · subst b; exact ⟨a,ha,fun _ => id,fun _ => id⟩
      · exact ⟨b,hb,fun i hi => tr i (ord.1 _ ha _ hi) a ha b hb ⟨hi,e⟩,fun _ => id⟩
      · exact ⟨a,ha,fun _ => id,fun j hj => tr j (ord.1 _ hb _ hj) b hb a ha ⟨hj,e⟩⟩
    obtain ⟨m,hm,am,bm⟩ := ex
    let l : Below S.r k := ⟨m,hm⟩
    refine ⟨_,(C.pair l l).property,fun i j hi hj => ?_⟩
    let x : Below S.r k := ⟨i,ord.1 _ ha _ hi⟩
    let y : Below S.r k := ⟨j,ord.1 _ hb _ hj⟩
    refine ⟨_,(C.order x y l l).mpr ?_,(read _ _ _).mpr ⟨x,y,rfl,rfl,rfl⟩⟩
    have mm : Maximum S.r m m m := .inl ⟨rfl,.inl rfl⟩
    rcases cmp j y.property i x.property with e|e|e
    · exact ⟨_,_,.inl ⟨rfl,.inl e⟩,mm,.inl (am i hi)⟩
    · exact ⟨_,_,.inl ⟨rfl,.inr e⟩,mm,.inl (am i hi)⟩
    · exact ⟨_,_,.inr ⟨rfl,e⟩,mm,.inl (bm j hj)⟩

theorem listsSetD (S : Stage) : Def₃ S (ListsSet S) := by
  intro α a d f
  unfold ListsSet
  repeat' first | apply graphOnD | apply graphD | apply D.mem | apply iffD | apply D.and |
    apply D.all | apply D.ex

theorem domainUnique (ext : Ext S) {f a b : S.X}
    (g : graphOn S.r f a) (q : graphOn S.r f b) : a = b :=
  ext a b fun i => (g.1.1 i).trans (q.1.1 i).symm

include o in
/-- Enumerate earlier levels simultaneously, bound the domains by
regularity, and pack the row and column indices below one ordinal.
An element of this level is determined by its bits on the packed indices. -/
theorem levelIndex (pack : Packing S k) (inacc : Inaccessible S k)
    {V : S.X} (H : Hierarchy S k V) (i : S.X) (hi : S.r i k)
    (l : S.X) (hl : graphValue S.r V i l)
    (ih : ∀ j, S.r j i → ∀ x, graphValue S.r V j x → ∃ d f, S.r d k ∧ ListsSet S x d f) :
    Indexed S k l := by
  have sub := SeedOrdinal.transitive inacc.1 _ hi
  let row := fun j f => ∃ x d, graphValue S.r V j x ∧ S.r d k ∧ ListsSet S x d f
  have rd : Def₂ S.r row := by
    intro α j f
    unfold row
    repeat' first | apply listsSetD | apply graphC | apply memC | apply D.ex | apply D.and
  obtain ⟨F,gF,hF⟩ := selectOn o sub rd (by
    intro j hj
    obtain ⟨x,hx⟩ := (H.1.1.1 j).mp (sub j hj)
    obtain ⟨d,f,hd,m⟩ := ih j hj x hx
    exact ⟨f,x,d,hx,hd,m⟩)
  let dom := fun j d => ∃ f, graphValue S.r F j f ∧ graphOn S.r f d
  have dd : Def₂ S.r dom := by
    intro α j d
    unfold dom
    repeat' first | apply graphOnD | apply graphC | apply D.ex | apply D.and
  obtain ⟨G,gG,hG⟩ := selectOn o sub dd (by
    intro j hj
    obtain ⟨f,hf⟩ := (gF.1.1 _).mp hj
    obtain ⟨_,d,_,_,m⟩ := hF _ _ hf
    exact ⟨d,_,hf,m.1⟩)
  have domains (j d f) (hd : graphValue S.r G j d) (hf : graphValue S.r F j f) :
      graphOn S.r f d := by
    obtain ⟨g,hg,v⟩ := hG j d hd
    rwa [(gF.1.2 _ ((gF.1.1 _).mpr ⟨_,hf⟩)).unique hf hg]
  obtain ⟨b,hb,bd⟩ := inacc.2.2.1 i hi G gG (by
    intro j d hj hd
    obtain ⟨f,hf⟩ := (gF.1.1 _).mp hj
    obtain ⟨_,_,_,m,w⟩ := hF j f hf
    rwa [domainUnique o.ext (domains j d f hd hf) w.1])
  obtain ⟨p,pd,pinj,bound⟩ := pack
  obtain ⟨a,ha,code⟩ := bound i b hi hb
  let R := fun z y => ∃ j t f, p j t z ∧ graphValue S.r F j f ∧ graphValue S.r f t y
  refine ⟨a,ha,R,?_,?_,?_⟩
  · intro α z y
    unfold R
    repeat' first | apply graphC | apply graphD | apply pd | apply D.ex | apply D.and
  · rintro z x y ⟨j,t,f,e,v,w⟩ ⟨u,s,g,e',v',w'⟩
    obtain ⟨rfl,rfl⟩ := pinj _ _ _ _ _ e e'
    obtain rfl := (gF.1.2 _ ((gF.1.1 _).mpr ⟨_,v⟩)).unique v v'
    obtain ⟨_,_,_,_,m⟩ := hF _ _ v
    exact (m.1.1.2 _ ((m.1.1.1 _).mpr ⟨_,w⟩)).unique w w'
  · intro x hx y hy
    obtain ⟨j,v,hj,hv,inc⟩ := (H.2 _ _ hl x).mp hx
    obtain ⟨f,hf⟩ := (gF.1.1 _).mp hj
    obtain ⟨u,d,hu,_,m⟩ := hF _ _ hf
    obtain rfl := (H.1.1.2 _ (sub _ hj)).unique hu hv
    obtain ⟨t,ht⟩ := (m.2 y).mp (inc y hy)
    obtain ⟨q,hq⟩ := (gG.1.1 _).mp hj
    have tq := ((domains j q f hq hf).1.1 _).mpr ⟨_,ht⟩
    have qb := bd j q hj hq
    have ord := (ordinalRealize S.r (fun _ => k) ()).2.1.mp inacc.1
    have qk := ord.1 _ hb _ qb
    have tb := ord.2.2.2.2 t (ord.1 _ qk _ tq) q qk b hb ⟨tq,qb⟩
    obtain ⟨z,hz,e⟩ := code j t hj tb
    exact ⟨z,hz,j,t,f,e,hf,ht⟩

include o h in
theorem smallLevels (wf : WellFounded S.r) (pack : Packing S k)
    (inacc : Inaccessible S k) {V : S.X} (H : Hierarchy S k V) (i : S.X) :
    ∀ l, graphValue S.r V i l → ∃ d f, S.r d k ∧ ListsSet S l d f := by
  induction i using wf.induction with
  | h i ih =>
    intro l hl
    exact enumerate o h wf inacc.1 l (noInjection o inacc
      (levelIndex o pack inacc H i ((H.1.1.1 _).mpr ⟨_,hl⟩) l hl ih))

theorem smallRanks (wf : WellFounded S.r) (ext : Ext S) (h : LocalTheory S k)
    (inacc : Inaccessible S k) (C : Coding S.r k) (cg : C.coded)
    {c : S.X → ZFSet.{u}} (hc : Mostowski.Images S.r c) (ic : Function.Injective c) :
    SmallRanks S k c := by
  have op := opsOf ext h
  obtain ⟨V,H⟩ := hierarchy op h wf inacc.1
  intro β lt
  obtain ⟨w,hw,le⟩ := ZFSet.lt_rank_iff.mp lt
  obtain ⟨i,hi,rfl⟩ := (hc _ _).mp hw
  obtain ⟨l,hl⟩ := (H.1.1.1 _).mp hi
  obtain ⟨d,f,hd,gf,e⟩ := smallLevels op h wf (packing op C cg) inacc H i l hl
  have eq (x) := (levelRank wf inacc.1 H hc ic i l hl x).symm.trans (e x)
  refine ⟨d,f,hd,gf,?_,fun x hx => (eq _).mp (hx.trans_le le)⟩
  intro j x hx y hy
  exact (eq _).mp ((ZFSet.rank_lt_of_mem ((memCollapse hc ic).mpr hy)).trans
    ((eq _).mpr ⟨_,hx⟩))
end Local

theorem covers : SmallCovers.{u} := by
  intro S P T A nice gs _ hs hp _ c d hc hd ic id'
  apply copySmallRanks A nice gs hs hp hc hd ic id'
  have coded : ∃ C : Coding S.r A.B.support, C.coded := by
    rw [← A.supply]
    exact ⟨_,A.B.ambientCode⟩
  obtain ⟨C,cg⟩ := coded
  exact Local.smallRanks gs.1 gs.2.1 hs nice.1 C cg hc ic

/-- The graph of a restriction in the external universe of the collapses.
This also applies to composites of the elementary step maps. -/
theorem restrictionCode (f : P.X → T.X)
    (c : P.X → ZFSet.{u}) (d : T.X → ZFSet.{u}) (ic : Function.Injective c)
    (B : Set P.X) :
    ∃ g : ZFSet.{u}, (∀ z, z ∈ g ↔ ∃ x ∈ B, ZFSet.pair (c x) (d (f x)) = z) ∧
      ∀ x y, ZFSet.pair (c x) y ∈ g ↔ x ∈ B ∧ y = d (f x) := by
  refine ⟨ZFSet.range (fun i : B => ZFSet.pair (c i.val) (d (f i.val))),?_,?_⟩
  · intro z
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,e⟩ => ⟨_,i.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  · intro x y
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨e,l⟩ := ZFSet.pair_inj.mp h
      obtain rfl := ic e
      exact ⟨i.property,l.symm⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩

theorem agreement : Agreement.{u} := agreementOfCovers covers
theorem step : Expected.step.{u} := stepOfAgreement agreement
theorem stages : Expected.stages.{u} := inductionOfStep step

end
end PC2D1.FND06.FiniteClosure
