import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchHistoryFormula
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchHistoryRecovery
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PadCompression
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOperations

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.BranchTables
open Iteration PadCompression BranchLimit
open JointFoundations.FND02.Iteration
universe u
noncomputable section

variable (C : Chain.{u})

theorem mapOrd {i k : ℕ} (h : i ≤ k) {x : C.M i} (hx : isOrdSet (C.E i) x) :
    isOrdSet (C.E k) (C.j h x) :=
  (ordinalRealize (C.E k) (fun _ => C.j h x) (0 : Fin 1)).2.1.mp
    ((C.elem h (Core.ordinal (0 : Fin 1)) (fun _ => x)).mp
      ((ordinalRealize (C.E i) (fun _ => x) (0 : Fin 1)).2.1.mpr hx))

theorem mapVal {i k : ℕ} (h : i ≤ k) (q : ClassRec.Rel 1) (a b y : C.M i)
    (r : val (C.E i) q a b y) : val (C.E k) q (C.j h a) (C.j h b) (C.j h y) := by
  let _ : L.Structure (C.M i) := Core.interpret (C.E i)
  let _ : L.Structure (C.M k) := Core.interpret (C.E k)
  let s : Option (Option (Fin 1)) → C.M i := fun e => e.elim y fun d => d.elim b fun _ => a
  have eq : C.j h ∘ s = fun e => e.elim (C.j h y) fun d => d.elim (C.j h b) fun _ => C.j h a := by
    funext e
    rcases e with _|(_|_) <;> rfl
  have t : q.Realize (C.j h ∘ s) := ((C.emb h).map_formula q s).mpr r
  rw [eq] at t
  exact t

structure BlocksOp where
  op : ∀ i, C.M i → ℕ → C.M i
  ord : ∀ i x, isOrdSet (C.E i) x → ∀ n, isOrdSet (C.E i) (op i x n)
  move : ∀ {i j} (h : i ≤ j) x, isOrdSet (C.E i) x → ∀ n,
    C.j h (op i x n) = op j (C.j h x) n
  less : ∀ i x y, isOrdSet (C.E i) y → ∀ m n,
    (C.E i x y ∨ x = y ∧ m < n) → C.E i (op i x m) (op i y n)

theorem blocksOp (H : ∀ i, modelsZF (C.E i)) : Nonempty (BlocksOp C) := by
  obtain ⟨A,hA⟩ := sums.{u}
  obtain ⟨B,hB⟩ := products.{u} A
  choose add ha using fun i => hA _ (H i)
  choose mul z d using fun i => hB _ (H i) _ (ha i)
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists _ (H 0)
  obtain ⟨tr,mem⟩ := omegaOrder _ (H 0) o ho
  have oo := ordOfTransitiveMembers (H 0) tr (fun i hi => (mem i hi).1)
  obtain ⟨e,he,_⟩ := ho.1.1
  let next (a : {x // C.E 0 x o}) : {x // C.E 0 x o} :=
    ⟨_,(ho.1.2 a.val a.property).choose_spec.1⟩
  let num : ℕ → {x // C.E 0 x o} := Nat.rec ⟨e,he⟩ fun _ a => next a
  have inc (m n : ℕ) (lt : m < n) : C.E 0 (num m).val (num n).val := by
    induction n with
    | zero => omega
    | succ n ih =>
      have step : Omega.nextSet (C.E 0) (num n).val (num (n+1)).val :=
        (ho.1.2 _ (num n).property).choose_spec.2
      apply (step _).mpr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact .inl (ih l)
      · exact .inr rfl
  let w := fun i => C.j (Nat.zero_le i) o
  let N := fun i n => C.j (Nat.zero_le i) (num n).val
  have ow (i) : isOrdSet (C.E i) (w i) := mapOrd C _ oo
  have nw (i n) : C.E i (N i n) (w i) := (C.mem_j _ _ _).mpr (num n).property
  have on (i n) := ordMember (ow i) (nw i n)
  refine ⟨⟨fun i x n => add i (mul i (w i) x) (N i n),
    fun i x hx n => (ha i).ord ((d i).ord (ow i) hx) (on i n),?_,?_⟩⟩
  · intro i j h x hx n
    have mulEq := mapVal C h B (w i) x _ (((d i).closed _ (ow i) _ hx).2 _ |>.mpr rfl)
    have addEq := mapVal C h A (mul i (w i) x) (N i n) _
      (((ha i).closed _ ((d i).ord (ow i) hx) _ (on i n)).2 _ |>.mpr rfl)
    have we : C.j h (w i) = w j := C.comp _ _ _
    have ne : C.j h (N i n) = N j n := C.comp _ _ _
    rw [we] at mulEq
    rw [(((d j).closed _ (ow j) _ (mapOrd C h hx)).2 _).mp mulEq,ne] at addEq
    exact (((ha j).closed _ ((d j).ord (ow j) (mapOrd C h hx)) _ (on j n)).2 _).mp addEq
  · intro i x y hy m n l
    rcases l with l|⟨rfl,l⟩
    · exact (ha i).left (H i) ((d i).ord (ow i) hy) (on i n) _
        ((d i).point (H i) (ow i) hy l (nw i m))
    · exact (ha i).strict (H i) ((d i).ord (ow i) hy) _ (on i n) _
        ((C.mem_j _ _ _).mpr (inc m n l))

/-- A representative at the next vertex is below a bounded number of
membership steps from the image of a set at the preceding vertex. -/
theorem linkBound {t : OmegaTree.{u}} {i j f} (l : t.Link i j f)
    (H : modelsZF (t.M i).r) (y : (t.M j).X) :
    ∃ x z w, (t.M j).r y z ∧ (t.M j).r z w ∧ (t.M j).r w (f x) := by
  have aux {S P T : Stage.{u}} {n k} (a : Step n k S P T) (h : modelsZF P.r) (v : T.X) :
      ∃ x z w, T.r v z ∧ T.r z w ∧ T.r w (a.map x) := by
    cases a with
    | pad M =>
      obtain ⟨z,hz,_⟩ := successorOf h v
      obtain ⟨w,hw,_⟩ := successorOf h z
      obtain ⟨x,hx,_⟩ := successorOf h w
      exact ⟨x,z,w,prev hz,prev hw,prev hx⟩
    | use _ A =>
      obtain ⟨_,_,_,gen⟩ := FiniteClosure.activeGenerators A
      obtain ⟨f,_,⟨w,hw,_,_,z,hz,p⟩,_⟩ := gen v
      exact ⟨f.val,z,w,(hz _).mpr (.inr rfl),(p _).mpr (.inr rfl),hw⟩
  cases l with
  | step n h => exact aux (t.step n h) H y

theorem rankSelf {M : Type u} [Nonempty M] {E : M → M → Prop}
    (H : modelsZF E) (wf : WellFounded E) {F : M → M → Prop} (r : Rank.ranks E F)
    (x : M) (hx : isOrdSet E x) : F x x := by
  induction x using wf.induction with
  | h x ih =>
    obtain ⟨y,hy,_⟩ := r.1 x
    have eq : y = x := by
      apply (extensionalitySemantics E).mp (H _ (.inl (.inl (by simp))))
      intro t
      rw [(r.2 _ _ hy).2.1]
      constructor
      · rintro ⟨i,hi,z,hz,l⟩
        obtain rfl := (r.1 i).unique hz (ih i hi (ordMember hx hi))
        exact l.elim (hx.1 _ hi t) (fun e => e.symm ▸ hi)
      · exact fun h => ⟨_,h,_,ih _ h (ordMember hx h),.inr rfl⟩
    exact eq ▸ hy

theorem rootBound (H : ∀ i, modelsZF (C.E i)) (wf : ∀ i, WellFounded (C.E i))
    (step : ∀ i (y : C.M (i+1)), ∃ x z w, C.E (i+1) y z ∧ C.E (i+1) z w ∧
      C.E (i+1) w (C.j (Nat.le_succ i) x))
    (i : ℕ) (y : C.M i) (hy : isOrdSet (C.E i) y) :
    ∃ x, isOrdSet (C.E 0) x ∧ C.E i y (C.j (Nat.zero_le i) x) := by
  induction i with
  | zero =>
    obtain ⟨x,hx,_⟩ := successorOf (H 0) y
    exact ⟨x,succOrd (H 0) hy hx,by rw [C.refl]; exact prev hx⟩
  | succ i ih =>
    obtain ⟨a,z,w,yz,zw,wa⟩ := step i y
    obtain ⟨_,q,hq⟩ := rankRecursion.{u}
    have r (k) := (hq _ (H k) default).2.2.1
    obtain ⟨b,hb,_⟩ := (r i).1 a
    obtain ⟨x,hx,bx⟩ := ih b ((r i).2 _ _ hb).1
    obtain ⟨c,hc,_⟩ := (r (i+1)).1 w
    obtain ⟨d,hd,_⟩ := (r (i+1)).1 z
    have l := Nat.le_succ i
    have ab := C.transport l q _ _ hb
    have cb := (((r _).2 _ _ ab).2.1 c).mpr ⟨_,wa,_,hc,.inr rfl⟩
    have dc := (((r _).2 _ _ hc).2.1 d).mpr ⟨_,zw,_,hd,.inr rfl⟩
    have yd := (((r _).2 _ _ hd).2.1 y).mpr
      ⟨_,yz,_,rankSelf (H _) (wf _) (r _) _ hy,.inr rfl⟩
    have up := (C.mem_j l _ _).mpr bx
    rw [C.comp] at up
    exact ⟨x,hx,(mapOrd C (Nat.zero_le (i+1)) hx).1 _ up _
      (((r _).2 _ _ ab).1.1 _ cb _ (((r _).2 _ _ hc).1.1 _ dc _ yd))⟩

def Full :=
  ∃ x : ∀ i, C.M i, (∀ i, isOrdSet (C.E i) (x i)) ∧
    ∀ i j (h : i < j), C.E j (x j) (C.j h.le (x i))

theorem fill (D : BlocksOp C) (m : ℕ → ℕ) (hm : StrictMono m) (zero : m 0 = 0)
    (a : ∀ i, C.M (m i)) (oa : ∀ i, isOrdSet (C.E (m i)) (a i))
    (drop : ∀ i, C.E (m (i+1)) (a (i+1)) (C.j (hm (Nat.lt_succ_self i)).le (a i))) :
    Full C := by
  have ex (n : ℕ) : ∃ i, m i ≤ n ∧ n < m (i+1) := by
    induction n with
    | zero => exact ⟨0,zero.le,hm.id_le 1⟩
    | succ n ih =>
      obtain ⟨i,l,r⟩ := ih
      by_cases e : n+1 = m (i+1)
      · exact ⟨i+1,e.ge,e.symm ▸ hm (Nat.lt_succ_self (i+1))⟩
      · exact ⟨i,by omega,by omega⟩
  choose b hb using ex
  let v (n) := C.j (hb n).1 (a (b n))
  have ov (n) := mapOrd C (hb n).1 (oa (b n))
  let rem (n) := m (b n + 1) - n
  let x (n) := D.op n (v n) (rem n)
  have ox (n) : isOrdSet (C.E n) (x n) := D.ord n _ (ov n) _
  have same {i j k} (e : i = j) (h : m i ≤ k) (g : m j ≤ k) :
      C.j h (a i) = C.j g (a j) := by subst j; rfl
  have next (n : ℕ) : C.E (n+1) (x (n+1)) (C.j (Nat.le_succ n) (x n)) := by
    unfold x
    rw [D.move _ _ (ov n)]
    apply D.less _ _ _ (mapOrd C _ (ov n))
    have l := hb n
    have r := hb (n+1)
    have le : b n ≤ b (n+1) := by
      by_contra! e
      have : m (b (n+1) + 1) ≤ m (b n) := hm.monotone (Nat.succ_le_of_lt e)
      omega
    have up : b (n+1) ≤ b n + 1 := by
      by_contra! e
      have := hm e
      omega
    rcases Nat.eq_or_lt_of_le le with e|e
    · right
      refine ⟨?_,?_⟩
      · unfold v
        rw [C.comp]
        exact same e.symm _ _
      · unfold rem
        rw [e]
        omega
    · left
      have eq : b (n+1) = b n + 1 := by omega
      have h : m (b n + 1) ≤ n+1 := by rw [← eq]; exact r.1
      have d := (C.mem_j h _ _).mpr (drop (b n))
      rw [C.comp] at d
      unfold v
      rw [C.comp]
      rw [same eq (hb (n+1)).1 h]
      exact d
  refine ⟨x,ox,?_⟩
  intro i j h
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · exact next i
    · have d := (C.mem_j (Nat.le_succ j) _ _).mpr (ih l)
      rw [C.comp] at d
      exact (mapOrd C h.le (ox i)).1 _ d _ (next j)

theorem complete (H : ∀ i, modelsZF (C.E i)) (wf : ∀ i, WellFounded (C.E i))
    (step : ∀ i (y : C.M (i+1)), ∃ x z w, C.E (i+1) y z ∧ C.E (i+1) z w ∧
      C.E (i+1) w (C.j (Nat.le_succ i) x)) (bad : ¬ WellFounded C.edge) : Full C := by
  obtain ⟨m,hm,_,a,oa,drop⟩ := (BranchLimit.descent C H).mp bad
  obtain ⟨x,hx,lt⟩ := rootBound C H wf step _ _ (oa 1)
  obtain ⟨D⟩ := blocksOp C H
  let s : ℕ → ℕ | 0 => 0 | i+1 => m (i+1)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun i => by
    cases i with
    | zero => exact hm.id_le 1
    | succ i => exact hm (Nat.lt_succ_self (i+1))
  let y : ∀ i, C.M (s i) | 0 => x | i+1 => a (i+1)
  apply fill C D s hs rfl y
  · intro i
    cases i with
    | zero => exact hx
    | succ i => exact oa (i+1)
  · intro i
    cases i with
    | zero => exact lt
    | succ i => exact drop (i+1)

variable {t : OmegaTree.{u}}

theorem oneLimit (p : Branch t) (H : ∀ n, modelsZF (t.M n).r)
    (wf : ∀ n, WellFounded (t.M n).r) (bad : ¬ WellFounded (diagram p (laws p)).edge) : ∃ x, Decreasing p x := by
  apply complete (diagram p (laws p)) (fun i => H _) (fun i => wf _) _ bad
  intro i y
  have eq : p.move (Nat.le_succ i) = p.f i := by
    rw [p.move_next (le_refl i),p.move_self]
    rfl
  change ∃ x z w, (p.stage (i+1)).r y z ∧ (p.stage (i+1)).r z w ∧
    (p.stage (i+1)).r w (p.move (Nat.le_succ i) x)
  rw [eq]
  exact linkBound (p.link i) (H _) y

theorem oneBranch (p : Branch t) (H : ∀ n, modelsZF (t.M n).r)
    (wf : ∀ n, WellFounded (t.M n).r) (bad : Bad t) : ∃ x, Decreasing p x := by
  exact oneLimit p H wf (bad p _)

def graph (c : Collapse t) (p : Branch t) (i j : ℕ) (h : i ≤ j)
    (β : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : {x : (p.stage i).X // (c (p.b i) x).rank < β} =>
    ZFSet.pair (c (p.b i) x.val) (c (p.b j) (p.move h x.val))

theorem graph_spec (c : Collapse t) (p : Branch t) (i j : ℕ) (h : i ≤ j)
    (β : Ordinal.{u}) : Segment c p h β (graph c p i j h β) := by
  intro z
  rw [graph,ZFSet.mem_range]
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e.symm⟩,fun ⟨x,l,e⟩ => ⟨⟨x,l⟩,e.symm⟩⟩

theorem pack (c : Collapse t) (p : Branch t) (β : Ordinal.{u}) :
    ∃ G, Packed c p β G := by
  let I := Σ i : ℕ, Σ j : ℕ, Σ h : PLift (i ≤ j), ↥(graph c p i j h.down β)
  let entry (v : I) := ZFSet.pair (index v.1 v.2.1) v.2.2.2.val
  refine ⟨ZFSet.range entry,?_⟩
  intro i j h x y
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨k,l,⟨g⟩,z,hz⟩,e⟩
    change ZFSet.pair (index k l) z = _ at e
    obtain ⟨idx,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨ki,lj⟩ := ZFSet.pair_inj.mp idx
    have eq : k = i := Nat.cast_injective (Ordinal.toZFSet_injective ki)
    have eq' : l = j := Nat.cast_injective (Ordinal.toZFSet_injective lj)
    subst k l
    obtain ⟨a,lt,ea⟩ := (graph_spec c p i j h β _).mp hz
    exact ⟨a,lt,ZFSet.pair_inj.mp ea⟩
  · rintro ⟨a,lt,rfl,rfl⟩
    exact ⟨⟨i,j,⟨h⟩,_,(graph_spec c p i j h β _).mpr ⟨a,lt,rfl⟩⟩,rfl⟩

theorem test : testExpected.{u} := by
  intro t c H hc p β
  obtain ⟨G,g⟩ := pack c p β
  have mem (n) {x y} : c n x ∈ c n y ↔ (t.M n).r x y :=
    FiniteClosure.memCollapse (hc n).1 (hc n).2
  refine ⟨G,g,fun x => ?_⟩
  constructor
  · rintro ⟨ox,diag,less⟩
    choose a ha using fun i => (g i i le_rfl _ _).mp (diag i)
    refine ⟨a,⟨?_,?_⟩,fun i => (ha i).1,fun i => (ha i).2.1⟩
    · intro i
      have o := ox i
      rw [(ha i).2.1] at o
      have tr (z : (p.stage i).X) (oz : (c (p.b i) z).IsOrdinal) :
          transSet (p.stage i).r z := fun _ l _ r =>
        (mem _).mp (oz.subset_of_mem ((mem _).mpr l) ((mem _).mpr r))
      exact ordOfTransitiveMembers (H _) (tr _ o) fun y hy => tr y (o.mem ((mem _).mpr hy))
    · intro i j l
      obtain ⟨y,e,h⟩ := less i j l
      obtain ⟨b,_,eq,rfl⟩ := (g i j l.le _ _).mp e
      have ab := (hc (p.b i)).2 ((ha i).2.1.symm.trans eq)
      rw [(ha j).2.1,← ab] at h
      exact (mem _).mp h
  · rintro ⟨a,⟨oa,lt⟩,fit,eq⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [eq]
      exact FiniteClosure.ordinalCollapse
        ((ordinalRealize (p.stage i).r (fun _ => a i) ()).2.1.mpr (oa i)) (hc _).1
    · intro i
      exact (g i i le_rfl _ _).mpr ⟨a i,fit i,eq i,by rw [p.move_self]; exact eq i⟩
    · intro i j h
      exact ⟨_,(g i j h.le _ _).mpr ⟨a i,fit i,eq i,rfl⟩,by rw [eq]; exact (mem _).mpr (lt i j h)⟩

theorem tables : expected.{u} := by
  intro t nice marked Z wf small bad
  have st (n) := D01_09b1.stages t nice marked Z wf small n (fun _ _ => trivial)
  have H (n) : modelsZF (t.M n).r := fun σ h => (st n).1 σ (.inr h)
  have well (n) := (st n).2.1.1
  have collapse (n) : ∃ c : (t.M n).X → ZFSet.{u},
      Mostowski.Images (t.M n).r c ∧ Function.Injective c := by
    obtain ⟨_,c,iso,hc,_⟩ := Mostowski.externalCollapse _ (well n) (st n).2.1.2.1
    exact ⟨c,hc,iso.2.2.1⟩
  choose c hc using collapse
  choose G spec using test c H hc
  let possible (p : Branch t) : Set Ordinal.{u} := {β | ∃ x, Reads (G p β) x}
  have iffPossible (p : Branch t) (β) :
      β ∈ possible p ↔ ∃ a, Decreasing p a ∧ Fits c p a β := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨a,d,f,_⟩ := ((spec p β).2 x).mp hx
      exact ⟨a,d,f⟩
    · rintro ⟨a,d,f⟩
      exact ⟨_,((spec p β).2 (fun i => c (p.b i) (a i))).mpr ⟨a,d,f,fun _ => rfl⟩⟩
  have inhabited (p) : (possible p).Nonempty := by
    obtain ⟨x,hx⟩ := oneBranch p H well bad
    let f (i) := (c (p.b i) (x i)).rank
    exact ⟨_,(iffPossible p _).mpr ⟨x,hx,Ordinal.lt_iSup_add_one f⟩⟩
  choose β hβ using fun p => wellFounded_lt.has_min (possible p) (inhabited p)
  choose a ha using fun p => (iffPossible p _).mp (hβ p).1
  refine ⟨c,⨆ p, β p + 1,a,hc,?_,graph c,graph_spec c⟩
  intro p
  exact ⟨(ha p).1,fun i => ((ha p).2 i).trans (Ordinal.lt_iSup_add_one β p),
    β p,(ha p).2,fun y hy γ hγ => le_of_not_gt ((hβ p).2 γ ((iffPossible p γ).mpr ⟨y,hy,hγ⟩))⟩

end
end PC2D1.FND06.BranchTables

open JointFoundations.FND02
namespace PC2D1.FND06.BranchTables.Ambient
open JointFoundations.FND02.Iteration
open Iteration PadCompression PreExtender ExtenderTruth
universe u
noncomputable section
variable {S P T : Stage.{u+1}} {s : S.X → ZFSet.{u}} {q : P.X → ZFSet.{u}}
  {r : T.X → ZFSet.{u}} {t : OmegaTree.{u+1}}

theorem Realizes.mem (h : Realizes (S := S) s) {x y} : s x ∈ s y ↔ S.r x y := by
  rw [h.1]
  exact ⟨fun ⟨z,hz,e⟩ => h.2 e ▸ hz,fun a => ⟨_,a,rfl⟩⟩

theorem Realizes.below (h : Realizes (S := S) s) (x) : Small.{u} (Below S.r x) :=
  small_of_injective (f := fun i : Below S.r x => (⟨s i.val,h.mem.mpr i.property⟩ : ↥(s x)))
    (fun _ _ e => Subtype.ext (h.2 (congrArg Subtype.val e)))

theorem Realizes.two (h : Realizes (S := S) s) {x y z} (p : Core.twoSet S.r x y z) :
    s z = {s x,s y} := by
  ext w
  rw [h.1,ZFSet.mem_pair]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ((p v).mp hv).imp (congrArg s) (congrArg s)
  · rintro (rfl|rfl)
    · exact ⟨_,(p _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(p _).mpr (.inr rfl),rfl⟩

theorem Realizes.pair (h : Realizes (S := S) s) {x y z} (p : Core.kuratowski S.r x y z) :
    s z = ZFSet.pair (s x) (s y) := by
  obtain ⟨_,a,_,b,c⟩ := p
  rw [h.two c,h.two a,h.two b,ZFSet.pair_eq_singleton]
  rfl

variable (A : Active S P T)

theorem functions (hq : Realizes (S := P) q) (f : Fn A.B) (z) :
    z ∈ q f.val ↔ ∃ i, z = ZFSet.pair (q (ground i)) (q (value f i)) := by
  rw [hq.1]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [← A.parent] at hw
    obtain ⟨x,hx,y,h⟩ := f.property.2 _ hw
    obtain ⟨i,e⟩ := A.B.identify.surjective ⟨x,hx⟩
    have eq : ground i = x := congrArg Subtype.val e
    have v := readVal f i
    rw [eq] at v
    have ey := (f.property.1.2 x hx).unique (show Core.graphValue A.B.s f.val x y from ⟨w,hw,h⟩) v
    rw [A.parent] at h
    exact ⟨i,by rw [eq,← ey,hq.pair h]⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨w,hw,h⟩ := readVal f i
    simp only [A.parent] at hw h
    exact ⟨w,hw,hq.pair h⟩

theorem indices (hs : Realizes (S := S) s) : Small.{u} A.B.K ∧ Small.{u} A.B.Lg := by
  unfold Base.K Base.Lg
  rw [A.supply]
  exact ⟨hs.below _,hs.below _⟩

theorem rawSmall (hs : Realizes (S := S) s) (hq : Realizes (S := P) q) (β) :
    Small.{u} (Raw A q β) := by
  obtain ⟨hk,hl⟩ := indices A hs
  let f (x : Raw A q β) (i : A.B.K) : ↥(ZFSet.vonNeumann β) :=
    ⟨_,ZFSet.mem_vonNeumann.mpr (x.property i)⟩
  apply small_of_injective (f := fun x => (f x,x.val.2))
  intro x y e
  obtain ⟨eq,b⟩ := Prod.mk.inj e
  apply Subtype.ext
  apply Prod.ext _ b
  apply Subtype.ext
  apply hq.2
  ext z
  rw [functions A hq,functions A hq]
  exact exists_congr fun i => by rw [show q (value x.val.1 i) = q (value y.val.1 i) from
    congrArg Subtype.val (congrFun eq i)]

def out {β} (x : Raw A q β) := A.repr (name A.F A.rank x.val)

theorem closedRaw (hq : Realizes (S := P) q) {β} (x : Raw A q β) (y : T.X)
    (hy : T.r y (out A x)) : ∃ z : Raw A q β, out A z = y := by
  obtain ⟨v,rfl⟩ := A.repr.surjective y
  have m : edge A.F A.rank v (name A.F A.rank x.val) ↔ T.r (A.repr v) (out A x) :=
    A.iso (Core.mem (0 : Fin 2) 1) ![v,name A.F A.rank x.val]
  obtain ⟨_,⟨g,b⟩,rfl⟩ := v
  have h := (memIff A.fragment A.F (g,b) x.val).mp
    ((member A.fragment A.F A.rank _ _).mp (m.mpr hy))
  obtain ⟨w,_⟩ := h.point
  obtain ⟨k,a,e,hk⟩ := SeedOrdinal.restrictRep A.fragment A.F A.rank A.const A.constant
    x.val.1 x.val.2 _ (m.mpr hy) (value x.val.1 (w b))
  refine ⟨⟨(k,a),?_⟩,congrArg A.repr e.symm⟩
  intro i
  change (q (value k i)).rank < β
  rcases hk i with eq|⟨j,l⟩
  · rw [eq]; exact x.property _
  · rw [A.parent] at l
    exact (ZFSet.rank_lt_of_mem (hq.mem.mpr l)).trans (x.property j)

include A in
theorem membersSmall (hs : Realizes (S := S) s) (hq : Realizes (S := P) q) (y : T.X) :
    Small.{u} (Below T.r y) := by
  obtain ⟨hk,_⟩ := indices A hs
  obtain ⟨⟨_,v,rfl⟩,rfl⟩ := A.repr.surjective y
  let f := fun i => (q (value v.1 i)).rank
  let β := ⨆ i, f i + 1
  let x : Raw A q β := ⟨v,Ordinal.lt_iSup_add_one f⟩
  have := rawSmall A hs hq β
  choose g hg using fun z : Below T.r (out A x) => closedRaw A hq x z.val z.property
  apply small_of_injective (f := g)
  intro z w e
  exact Subtype.ext ((hg z).symm.trans ((congrArg (out A) e).trans (hg w)))

theorem collapseSmall (g : FiniteClosure.Good T)
    (b : ∀ x, Small.{u} (Below T.r x)) : ∃ r, Realizes (S := T) r := by
  let op (x : T.X) (f : ∀ y, T.r y x → ZFSet.{u}) :=
    letI := b x
    ZFSet.range fun y : Below T.r x => f y.val y.property
  let d := g.1.fix op
  have h : Mostowski.Images T.r d := by
    intro x z
    letI := b x
    rw [show d x = op x (fun y _ => d y) from g.1.fix_eq op x]
    unfold op
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,e⟩ => ⟨_,i.property,e⟩,fun ⟨i,l,e⟩ => ⟨⟨i,l⟩,e⟩⟩
  refine ⟨d,h,?_⟩
  intro x y
  induction x using g.1.induction generalizing y with
  | h x ih =>
    intro e
    apply g.2.1
    intro z
    constructor
    · intro l
      have m := (h x _).mpr ⟨_,l,rfl⟩
      rw [e,h] at m
      obtain ⟨v,hv,a⟩ := m
      rwa [ih z l a.symm]
    · intro l
      have m := (h y _).mpr ⟨_,l,rfl⟩
      rw [← e,h] at m
      obtain ⟨v,hv,a⟩ := m
      rwa [← ih v hv a]

theorem nextChart {n k} (e : Step n k S P T) (g : FiniteClosure.Good T)
    (hs : ∃ s, Realizes (S := S) s) (hp : k ≤ n → ∃ q, Realizes (S := P) q) :
    ∃ r, Realizes (S := T) r := by
  cases e with
  | pad => exact hs
  | use le a =>
    obtain ⟨_,h⟩ := hs
    obtain ⟨_,l⟩ := hp le
    exact collapseSmall g (membersSmall a h l)

theorem charts (root : t.M 0 = D01_09b1.V.{u}) (g : ∀ i, FiniteClosure.Good (t.M i)) :
    ∃ c : Charts t, ∀ n, Realizes (S := t.M n) (c n) := by
  apply Classical.axiomOfChoice
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [root]
      exact ⟨id,fun x y => ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩,Function.injective_id⟩
    | succ n =>
      exact nextChart (t.step n trivial) (g _) (ih n n.lt_succ_self)
        (fun i => ih _ (Nat.lt_succ_of_le i))

theorem relSet (hs : Realizes (S := S) s) (q : P.X → ZFSet.{u})
    (R : A.B.K → A.B.K → Prop) : ∃ X : ZFSet.{u},
    ∀ z, z ∈ X ↔ ∃ i j, R i j ∧ z = ZFSet.pair (q (ground i)) (q (ground j)) := by
  have := (indices A hs).1
  refine ⟨ZFSet.range (fun x : {x : A.B.K × A.B.K // R x.1 x.2} =>
    ZFSet.pair (q (ground x.val.1)) (q (ground x.val.2))),fun z => ?_⟩
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨x,e⟩ => ⟨_,_,x.property,e.symm⟩,fun ⟨i,j,h,e⟩ => ⟨⟨(i,j),h⟩,e.symm⟩⟩

theorem binary (hs : Realizes (S := S) s) (hq : Realizes (S := P) q) :
    ∃ E, BinaryCode A s q E := by
  obtain ⟨hk,hl⟩ := indices A hs
  choose X hx using relSet A hs q
  have inj : Function.Injective (fun i : A.B.K => q (ground i)) :=
    fun _ _ e => A.B.identify.injective (Subtype.ext (hq.2 e))
  have read (R : A.B.K → A.B.K → Prop) (i j : A.B.K) :
      ZFSet.pair (q (ground i)) (q (ground j)) ∈ X R ↔ R i j := by
    rw [hx]
    constructor
    · rintro ⟨k,l,h,e⟩
      obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
      rwa [inj a,inj b]
    · exact fun h => ⟨_,_,h,rfl⟩
  let I := {v : (A.B.K → A.B.K → Prop) × A.B.Lg × A.B.Lg //
    Test A.F (fun w : Fin 2 → A.B.K => v.1 (w 0) (w 1)) ![v.2.1,v.2.2]}
  let entry (v : I) := ZFSet.pair (X v.val.1) (ZFSet.pair (s v.val.2.1.val) (s v.val.2.2.val))
  refine ⟨ZFSet.range entry,?_⟩
  intro R Y h a b
  have eq : Y = X R := ZFSet.ext fun z => (h z).trans (hx R z).symm
  rw [eq,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨U,i,j⟩,p⟩,e⟩
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp e
    obtain ⟨ei,ej⟩ := ZFSet.pair_inj.mp e₂
    have eu : U = R := by
      change X U = X R at e₁
      funext m n
      rw [← read U,← read R,e₁]
    have ia : i = a := Subtype.ext (hs.2 ei)
    have jb : j = b := Subtype.ext (hs.2 ej)
    subst U i j
    exact p
  · exact fun p => ⟨⟨(R,a,b),p⟩,rfl⟩

theorem earlier (hs : Realizes (S := S) s) (hq : Realizes (S := P) q)
    {E} (he : BinaryCode A s q E) {β} (x y : Raw A q β) :
    Earlier E (q x.val.1.val) (s x.val.2.val) (q y.val.1.val) (s y.val.2.val) ↔
      T.r (out A x) (out A y) := by
  let R := fun i j => A.B.s (value x.val.1 i) (value y.val.1 j)
  have eq (z) : (∃ i j a b, ZFSet.pair i a ∈ q x.val.1.val ∧
      ZFSet.pair j b ∈ q y.val.1.val ∧ a ∈ b ∧ z = ZFSet.pair i j) ↔
      ∃ i j, R i j ∧ z = ZFSet.pair (q (ground i)) (q (ground j)) := by
    simp only [functions A hq,ZFSet.pair_inj]
    constructor
    · rintro ⟨_,_,_,_,⟨i,rfl,rfl⟩,⟨j,rfl,rfl⟩,h,e⟩
      exact ⟨i,j,by unfold R; simp only [A.parent]; exact hq.mem.mp h,e⟩
    · rintro ⟨i,j,h,rfl⟩
      unfold R at h
      simp only [A.parent] at h
      exact ⟨_,_,_,_,⟨i,rfl,rfl⟩,⟨j,rfl,rfl⟩,hq.mem.mpr h,rfl⟩
  have m : edge A.F A.rank (name A.F A.rank x.val) (name A.F A.rank y.val) ↔
      T.r (out A x) (out A y) :=
    A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank x.val,name A.F A.rank y.val]
  rw [← m,member A.fragment]
  constructor
  · rintro ⟨X,h,d⟩
    exact (he R X (fun z => (d z).trans (eq z)) _ _).mp h
  · intro h
    obtain ⟨X,d⟩ := relSet A hs q R
    exact ⟨X,(he R X d _ _).mpr h,fun z => (d z).trans (eq z).symm⟩

theorem calculation (hs : Realizes (S := S) s) (hq : Realizes (S := P) q)
    (hr : Realizes (S := T) r) (wf : WellFounded T.r) :
    ∃ E, Calculation A s q r E := by
  obtain ⟨E,he⟩ := binary A hs hq
  refine ⟨E,he,fun β => ?_⟩
  have := rawSmall A hs hq β
  let I := Raw A q β
  let key : I → ZFSet.{u} := tag A s q
  let v (x : I) := r (out A x)
  let D := ZFSet.range key
  have dom (x : I) : key x ∈ D := ZFSet.mem_range_self x
  have inj : Function.Injective key := by
    intro x y e
    obtain ⟨f,a⟩ := ZFSet.pair_inj.mp e
    exact Subtype.ext (Prod.ext (Subtype.ext (hq.2 f)) (Subtype.ext (hs.2 a)))
  have convert (G : ZFSet.{u}) (x : I) (z : ZFSet.{u}) :
      (∃ g b, ZFSet.pair g b ∈ D ∧ Earlier E g b (q x.val.1.val) (s x.val.2.val) ∧
        ZFSet.pair (ZFSet.pair g b) z ∈ G) ↔
      ∃ y : I, T.r (out A y) (out A x) ∧ ZFSet.pair (key y) z ∈ G := by
    constructor
    · rintro ⟨g,b,d,l,m⟩
      obtain ⟨y,e⟩ := ZFSet.mem_range.mp d
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨y,(earlier A hs hq he y x).mp l,m⟩
    · rintro ⟨y,l,m⟩
      exact ⟨_,_,dom y,(earlier A hs hq he y x).mpr l,m⟩
  have val (x : I) (z) : z ∈ v x ↔ ∃ y : I, T.r (out A y) (out A x) ∧ v y = z := by
    rw [show v x = r (out A x) from rfl,hr.1]
    constructor
    · rintro ⟨a,l,rfl⟩
      obtain ⟨y,rfl⟩ := closedRaw A hq x a l
      exact ⟨y,l,rfl⟩
    · exact fun ⟨y,l,e⟩ => ⟨_,l,e⟩
  refine ⟨D,fun _ => ZFSet.mem_range,?_,?_⟩
  · let G := ZFSet.range fun x : I => ZFSet.pair (key x) (v x)
    have get (x : I) (z) : ZFSet.pair (key x) z ∈ G ↔ v x = z := by
      rw [show G = _ from rfl,ZFSet.mem_range]
      constructor
      · rintro ⟨y,e⟩
        obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
        exact inj a ▸ b
      · exact fun e => ⟨x,by rw [e]⟩
    refine ⟨G,?_,?_⟩
    · intro d hd
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hd
      exact ⟨_,(get x _).mpr rfl,fun _ h => ((get x _).mp h).symm⟩
    · intro f a w hd hw z
      obtain ⟨x,e⟩ := ZFSet.mem_range.mp hd
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      rw [← (get x w).mp hw,val,convert G x z]
      exact exists_congr fun y => and_congr_right fun _ => (get y z).symm
  · intro G hG
    have get (x : I) : ZFSet.pair (key x) (v x) ∈ G := by
      induction x using (InvImage.wf (fun x : I => out A x) wf).induction with
      | h x ih =>
        obtain ⟨w,hw,_⟩ := hG.1 _ (dom x)
        suffices w = v x by rwa [← this]
        ext z
        rw [hG.2 _ _ _ (dom x) hw,convert G x z,val]
        apply exists_congr
        intro y
        apply and_congr_right
        intro l
        exact ⟨fun hz => (hG.1 _ (dom y)).unique (ih y l) hz,fun e => e ▸ ih y l⟩
    exact ⟨get,fun x l => get ⟨(A.const x,⟨A.B.κ,A.B.lt⟩),fun i => by
      change (q (value (A.const x) i)).rank < β
      rwa [A.constant]⟩⟩

theorem segmentSmall (hs : Realizes (S := S) s) (β : Ordinal.{u}) :
    Small.{u} {x // (s x).rank < β} :=
  small_of_injective (f := fun i : {x // (s x).rank < β} =>
    (⟨s i.val,ZFSet.mem_vonNeumann.mpr i.property⟩ : ↥(ZFSet.vonNeumann β)))
    (fun _ _ e => Subtype.ext (hs.2 (congrArg Subtype.val e)))

theorem ordinal (hs : Realizes (S := S) s) (h : Core.modelsZF S.r) (x) :
    (s x).IsOrdinal ↔ Core.isOrdSet S.r x := by
  constructor
  · intro o
    have tr (z) (oz : (s z).IsOrdinal) : Core.transSet S.r z :=
      fun _ l _ m => hs.mem.mp (oz.subset_of_mem (hs.mem.mpr l) (hs.mem.mpr m))
    exact ordOfTransitiveMembers h (tr x o) fun y hy => tr y (o.mem (hs.mem.mpr hy))
  · rintro ⟨tr,_,_,_,lt⟩
    constructor
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := (hs.1 _ _).mp ha
      obtain ⟨j,hj,rfl⟩ := (hs.1 _ _).mp hb
      exact hs.mem.mpr (tr _ hi _ hj)
    · intro a b d ha hb hd
      obtain ⟨i,hi,rfl⟩ := (hs.1 _ _).mp hd
      obtain ⟨j,hj,rfl⟩ := (hs.1 _ _).mp hb
      obtain ⟨k,hk,rfl⟩ := (hs.1 _ _).mp ha
      have l := tr _ hi _ hj
      exact hs.mem.mpr (lt _ (tr _ l _ hk) _ l _ hi ⟨hk,hj⟩)

variable {c : Charts t}

theorem bounded (hc : ∀ n, Realizes (S := t.M n) (c n)) (p : Branch t) (β) :
    ∃ G, Bounded c p β G := by
  let X (i) := {x : (p.stage i).X // (c (p.b i) x).rank < β}
  have aux : ∀ i, Small.{u} (X i) := fun i => segmentSmall (hc _) β
  let I := Σ i : ℕ, Σ j : ℕ, PLift (i ≤ j) × X i
  let entry (v : I) := ZFSet.pair (index v.1 v.2.1)
    (ZFSet.pair (c (p.b v.1) v.2.2.2.val)
      (c (p.b v.2.1) (p.move v.2.2.1.down v.2.2.2.val)))
  refine ⟨ZFSet.range entry,?_⟩
  intro i j h x y
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨k,l,⟨g⟩,a,ha⟩,e⟩
    obtain ⟨idx,eq⟩ := ZFSet.pair_inj.mp e
    obtain ⟨ki,lj⟩ := ZFSet.pair_inj.mp idx
    have eq₁ : k = i := Nat.cast_injective (Ordinal.toZFSet_injective ki)
    have eq₂ : l = j := Nat.cast_injective (Ordinal.toZFSet_injective lj)
    subst k l
    exact ⟨a,ha,ZFSet.pair_inj.mp eq.symm⟩
  · rintro ⟨a,lt,rfl,rfl⟩
    exact ⟨⟨i,j,⟨h⟩,a,lt⟩,rfl⟩

theorem read (hc : ∀ n, Realizes (S := t.M n) (c n)) (H : ∀ n, Core.modelsZF (t.M n).r)
    (p : Branch t) (β) {G} (g : Bounded c p β G) (x) : Reads G x ↔
    ∃ a, Decreasing p a ∧ (∀ i, (c (p.b i) (a i)).rank < β) ∧ ∀ i, x i = c (p.b i) (a i) := by
  constructor
  · rintro ⟨ox,diag,less⟩
    choose a ha using fun i => (g i i le_rfl _ _).mp (diag i)
    refine ⟨a,⟨?_,?_⟩,fun i => (ha i).1,fun i => (ha i).2.1⟩
    · intro i
      apply (ordinal (hc _) (H _) _).mp
      rw [← (ha i).2.1]
      exact ox i
    · intro i j l
      obtain ⟨y,e,h⟩ := less i j l
      obtain ⟨b,_,eq,rfl⟩ := (g i j l.le _ _).mp e
      have ab := (hc (p.b i)).2 ((ha i).2.1.symm.trans eq)
      rw [(ha j).2.1,← ab] at h
      exact (hc _).mem.mp h
  · rintro ⟨a,⟨oa,lt⟩,fit,eq⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      rw [eq]
      exact (ordinal (hc _) (H _) _).mpr (oa i)
    · intro i
      exact (g i i le_rfl _ _).mpr ⟨a i,fit i,eq i,by rw [p.move_self]; exact eq i⟩
    · intro i j h
      exact ⟨_,(g i j h.le _ _).mpr ⟨a i,fit i,eq i,rfl⟩,by rw [eq]; exact (hc _).mem.mpr (lt i j h)⟩

theorem uniqueLink {i j f g} (a : t.Link i j f) (b : t.Link i j g) : f = g := by
  have info {k l m} (d : t.Link k l m) : HEq m (t.step (l-1) trivial).map := by
    cases d
    rfl
  exact eq_of_heq ((info a).trans (info b).symm)

theorem realInj : Function.Injective (real (t := t)) := by
  intro p q e
  have eq : p.b = q.b := by
    funext i
    have h : ZFSet.pair (i : Ordinal.{u}).toZFSet (p.b i : Ordinal.{u}).toZFSet ∈ real p :=
      ZFSet.mem_range_self (f := fun j : ℕ => ZFSet.pair (j : Ordinal.{u}).toZFSet
        (p.b j : Ordinal.{u}).toZFSet) i
    rw [e] at h
    obtain ⟨j,hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨k,l⟩ := ZFSet.pair_inj.mp hj
    have a : j = i := Nat.cast_injective (Ordinal.toZFSet_injective k)
    subst j
    exact Nat.cast_injective (Ordinal.toZFSet_injective l.symm)
  cases p with
  | mk b _ _ _ f lf =>
    cases q with
    | mk d _ _ _ g lg =>
      change b = d at eq
      subst d
      have : f = g := funext fun i => uniqueLink (lf i) (lg i)
      subst g
      rfl

theorem whole (S : Stage.{u+1}) (h : S = D01_09b1.V.{u}) :
    ∀ s, Realizes (S := S) s → Function.Surjective s := by
  subst S
  intro s hs z
  change ZFSet.{u} → ZFSet.{u} at s
  suffices ∀ x, s x = x from ⟨z,this z⟩
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    ext w
    refine (hs.1 x w).trans ?_
    change (∃ i, i ∈ x ∧ s i = w) ↔ w ∈ x
    exact ⟨fun ⟨i,l,e⟩ => (e.symm.trans (ih i l)).symm ▸ l,
      fun l => ⟨w,l,ih w l⟩⟩

theorem chooseRows (hc : ∀ n, Realizes (S := t.M n) (c n))
    (H : ∀ n, Core.modelsZF (t.M n).r) (wf : ∀ n, WellFounded (t.M n).r)
    (root : t.M 0 = D01_09b1.V.{u}) (bad : Bad t) : Chosen c := by
  have sm : Small.{u} (Branch t) := small_of_injective (f := fun p : Branch t => p.b)
    (fun _ _ e => realInj (by unfold real; dsimp only at e; rw [e]))
  let possible (p : Branch t) : Set Ordinal.{u} :=
    {β | ∃ a, Decreasing p a ∧ ∀ i, (c (p.b i) (a i)).rank < β}
  have ex (p) : (possible p).Nonempty := by
    obtain ⟨a,d⟩ := oneBranch p H wf bad
    exact ⟨_,a,d,Ordinal.lt_iSup_add_one (fun i => (c (p.b i) (a i)).rank)⟩
  choose β hb using fun p => wellFounded_lt.has_min (possible p) (ex p)
  choose a ha using fun p => (show ∃ a, Decreasing p a ∧ ∀ i, (c (p.b i) (a i)).rank < β p
    from (hb p).1)
  let θ := ⨆ p, β p + 1
  obtain ⟨x,hx⟩ := whole _ root _ (hc 0) θ.toZFSet
  let row (p : Branch t) := ZFSet.pair (real p) (ZFSet.pair (β p).toZFSet
    (seqCode fun i => c (p.b i) (a p i)))
  refine ⟨θ,x,ZFSet.range (real (t := t)),ZFSet.range row,a,β,hx,
    (ordinal (hc 0) (H 0) x).mp (by rw [hx]; exact ZFSet.isOrdinal_toZFSet θ),realInj,
    fun _ => ZFSet.mem_range,?_,?_⟩
  · intro z
    rw [ZFSet.mem_range]
    exact exists_congr fun p => eq_comm
  · intro p
    exact ⟨(ha p).1,Ordinal.lt_iSup_add_one β p,(ha p).2,fun y d γ l =>
      le_of_not_gt ((hb p).2 γ ⟨y,d,l⟩)⟩

theorem tables : expected.{u} := by
  intro t nice marked root
  have st (n) := D01_09b1.ambient t nice marked root n (fun _ _ => trivial)
  have H (n) : Core.modelsZF (t.M n).r := fun σ h => (st n).1 σ (.inr h)
  have wf (n) := (st n).2.1.1
  obtain ⟨c,hc⟩ := charts root (fun n => (st n).2.1)
  refine ⟨c,⟨hc,?_,?_,?_⟩,chooseRows hc H wf root⟩
  · intro n β
    have := segmentSmall (hc n) β
    refine ⟨ZFSet.range (fun x : {x // (c n x).rank < β} => c n x.val),fun z => ?_⟩
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨x,e⟩ => ⟨_,x.property,e⟩,fun ⟨x,l,e⟩ => ⟨⟨x,l⟩,e⟩⟩
  · let I := Σ n, {a // t.At n a}
    have unique {n} {a b} (ha : t.At n a) (hb : t.At n b) : a = b := by
      obtain ⟨_,e⟩ := ha
      obtain ⟨_,f⟩ := hb
      exact Option.some.inj (e.symm.trans f)
    have inj : Function.Injective (fun i : I => i.1) := by
      rintro ⟨n,a,h⟩ ⟨m,b,l⟩ e
      change n = m at e
      subst m
      obtain rfl := unique h l
      rfl
    have := small_of_injective.{u} inj
    choose E he using fun i : I => calculation i.2.val (hc i.1) (hc _) (hc _) (wf _)
    refine ⟨ZFSet.range (fun i : I => ZFSet.pair (i.1 : Ordinal.{u}).toZFSet (E i)),?_⟩
    intro n a h
    let i : I := ⟨n,a,h⟩
    refine ⟨E i,he i,fun F => ?_⟩
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨k,l⟩ := ZFSet.pair_inj.mp e
      have ji : j = i := inj (Nat.cast_injective (Ordinal.toZFSet_injective k))
      exact l.symm.trans (congrArg E ji)
    · rintro rfl
      exact ⟨i,rfl⟩
  · intro p β
    obtain ⟨G,g⟩ := bounded hc p β
    exact ⟨G,g,read hc H p β g⟩
end
end PC2D1.FND06.BranchTables.Ambient

namespace PC2D1.FND06.BranchTables.Ambient
open Iteration PreExtender ExtenderTruth
universe u
noncomputable section
variable {S P T : Stage.{u+1}} {s : S.X → ZFSet.{u}} {q : P.X → ZFSet.{u}}

theorem Realizes.decodeTwo (h : Realizes (S := S) s) {w} {x y : ZFSet.{u}}
    (e : s w = {x,y}) : ∃ a b, s a = x ∧ s b = y ∧ Core.twoSet S.r a b w := by
  obtain ⟨a,_,rfl⟩ := (h.1 w x).mp (by rw [e]; simp)
  obtain ⟨b,_,rfl⟩ := (h.1 w y).mp (by rw [e]; simp)
  exact ⟨a,b,rfl,rfl,fun z => by rw [← h.mem,e,ZFSet.mem_pair,h.2.eq_iff,h.2.eq_iff]⟩

theorem Realizes.decode (h : Realizes (S := S) s) {w} {x y : ZFSet.{u}}
    (e : s w = ZFSet.pair x y) : ∃ a b, s a = x ∧ s b = y ∧ Core.kuratowski S.r a b w := by
  unfold ZFSet.pair at e
  obtain ⟨i,j,hi,hj,hij⟩ := h.decodeTwo e
  obtain ⟨a,b,rfl,rfl,hb⟩ := h.decodeTwo hj
  refine ⟨a,b,rfl,rfl,i,?_,j,hb,hij⟩
  intro z
  rw [← h.mem,hi,ZFSet.mem_singleton,h.2.eq_iff,or_self]

theorem Realizes.graph (h : Realizes (S := S) s) {k f} {Y}
    (g : ZFSet.IsFunc (s k) Y (s f)) : Core.graphOn S.r f k := by
  have up (a b) (l : Core.graphValue S.r f a b) : ZFSet.pair (s a) (s b) ∈ s f := by
    obtain ⟨w,m,p⟩ := l
    exact (h.pair p) ▸ h.mem.mpr m
  have ex (a) (ha : S.r a k) : ∃! b, Core.graphValue S.r f a b := by
    have u := g.2 (s a) (h.mem.mpr ha)
    obtain ⟨y,hy⟩ := u.exists
    obtain ⟨w,hw,e⟩ := (h.1 _ _).mp hy
    obtain ⟨i,b,hi,rfl,p⟩ := h.decode e
    obtain rfl := h.2 hi
    exact ⟨b,⟨_,hw,p⟩,fun z hz => h.2 (u.unique (up _ _ hz) hy)⟩
  refine ⟨⟨fun a => ⟨fun l => (ex a l).exists,?_⟩,ex⟩,?_⟩
  · rintro ⟨b,p⟩
    exact h.mem.mp (ZFSet.pair_mem_prod.mp (g.1 (up a b p))).1
  · intro w hw
    obtain ⟨x,hx,y,_,e⟩ := ZFSet.mem_prod.mp (g.1 (h.mem.mpr hw))
    obtain ⟨a,b,rfl,rfl,p⟩ := h.decode e
    exact ⟨_,h.mem.mp hx,_,p⟩

variable (A : Active S P T)

theorem coords (hq : Realizes (S := P) q) (z) :
    z ∈ q A.B.cut ↔ ∃ i : A.B.K, q (ground i) = z := by
  rw [hq.1]
  constructor
  · rintro ⟨x,l,rfl⟩
    rw [← A.parent] at l
    exact ⟨A.B.identify.symm ⟨x,l⟩,by simp [ground]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,by simp only [← A.parent]; exact (A.B.identify i).property,rfl⟩

theorem functionSet (hq : Realizes (S := P) q) (f : Fn A.B) (β) :
    q f.val ∈ ZFSet.funs (q A.B.cut) (ZFSet.vonNeumann β) ↔
      ∀ i, (q (value f i)).rank < β := by
  rw [ZFSet.mem_funs]
  constructor
  · intro h i
    have m := (functions A hq f _).mpr ⟨i,rfl⟩
    exact ZFSet.mem_vonNeumann.mp (ZFSet.pair_mem_prod.mp (h.1 m)).2
  · intro h
    constructor
    · intro z hz
      obtain ⟨i,rfl⟩ := (functions A hq f _).mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨(coords A hq _).mpr ⟨i,rfl⟩,ZFSet.mem_vonNeumann.mpr (h i)⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := (coords A hq x).mp hx
      refine ⟨_,(functions A hq f _).mpr ⟨i,rfl⟩,?_⟩
      intro y hy
      obtain ⟨j,e⟩ := (functions A hq f _).mp hy
      obtain ⟨a,b⟩ := ZFSet.pair_inj.mp e
      have ij := A.B.identify.injective (show A.B.identify i = A.B.identify j from
        Subtype.ext (hq.2 a))
      rwa [ij]

theorem domains : domainsExpected.{u} := by
  intro S P T A s q hs hq
  refine ⟨?_,?_,?_⟩
  · intro β F U hu d
    constructor
    · rintro ⟨x,rfl⟩
      have h : q x.val.1.val ∈ F := (functionSet A hq _ _).mpr x.property
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_inter.mpr
        ⟨(hu _).mpr ⟨_,ZFSet.rank_lt_of_mem h,rfl⟩,h⟩,
        hs.mem.mpr (by simp only [← A.supply]; exact x.val.2.property)⟩
    · intro m
      obtain ⟨f,hf,a,ha,rfl⟩ := ZFSet.mem_prod.mp m
      obtain ⟨l,g⟩ := ZFSet.mem_inter.mp hf
      obtain ⟨v,_,rfl⟩ := (hu f).mp l
      obtain ⟨b,hb,rfl⟩ := (hs.1 _ _).mp ha
      have fn := hq.graph (ZFSet.mem_funs.mp g)
      rw [← A.parent] at fn
      rw [← A.supply] at hb
      let k : Fn A.B := ⟨v,fn⟩
      exact ⟨⟨(k,⟨b,hb⟩),(functionSet A hq k β).mp g⟩,rfl⟩
  · intro x z
    rw [functions A hq]
    simp only [A.constant]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(coords A hq _).mpr ⟨i,rfl⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,rfl⟩ := (coords A hq _).mp ha
      exact ⟨i,rfl⟩
  · intro y
    have := (indices A hs).1
    obtain ⟨⟨_,v,rfl⟩,rfl⟩ := A.repr.surjective y
    exact ⟨_,⟨v,Ordinal.lt_iSup_add_one (fun i => (q (value v.1 i)).rank)⟩,rfl⟩
end
end PC2D1.FND06.BranchTables.Ambient

namespace PC2D1.FND06.BranchTables.Ambient
open Iteration PadCompression PreExtender ExtenderTruth ChangeBase
universe u

theorem supplierTest {S P T : Stage.{u+1}} (A : Active S P T)
    (R : (Fin 2 → A.B.K) → Prop) (w : Fin 2 → A.B.Lg) :
    Test A.F R w ↔ Test A.E.toShort R w := by
  constructor
  · rintro ⟨D,⟨X,h,l⟩,d⟩
    let Y : (supplier A.B).Input := ⟨_,(A.agree _).mp X.property⟩
    refine ⟨D,⟨Y,h,?_⟩,d⟩
    intro v
    exact (l v).trans (by rw [A.uses X Y rfl]; rfl)
  · rintro ⟨D,⟨Y,h,l⟩,d⟩
    let X : A.B.Input := ⟨_,(A.agree _).mpr Y.property⟩
    refine ⟨D,⟨X,h,?_⟩,d⟩
    intro v
    exact (l v).trans (by rw [A.uses X Y rfl]; rfl)

theorem codedDescent {t : OmegaTree.{u+1}} {c : Charts t}
    (hc : Uniform c) (H : ∀ i, Core.modelsZF (t.M i).r)
    (wf : ∀ i, WellFounded (t.M i).r) (p : Branch t) :
    ¬ WellFounded (diagram p (laws p)).edge ↔
    ∃ β G row, Bounded c p β G ∧ ∃ x, seqCode x = row ∧ Reads G x := by
  constructor
  · intro h
    obtain ⟨a,d⟩ := oneLimit p H wf h
    let f (i) := (c (p.b i) (a i)).rank
    let β := ⨆ i, f i + 1
    obtain ⟨G,g,v⟩ := hc.2.2.2 p β
    exact ⟨β,G,_,g,(fun i => c (p.b i) (a i)),rfl,
      (v _).mpr ⟨a,d,Ordinal.lt_iSup_add_one f,fun _ => rfl⟩⟩
  · rintro ⟨β,G,_,g,x,rfl,l⟩
    obtain ⟨a,d,_⟩ := (read hc.1 H p β g x).mp l
    exact BranchLimit.obstruction _ ⟨id,strictMono_id,fun k => ⟨k,le_rfl⟩,a,d.1,
      fun i => d.2 i (i+1) (Nat.lt_succ_self i)⟩
end PC2D1.FND06.BranchTables.Ambient

namespace PC2D1.FND06.BranchTables.Internal
open Reflection ExtenderTruth.Codes ExtenderTruth.Ambient FiniteClosure BranchLimit
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop}
  {J : U → U → U → U → U → Prop}

theorem onD {α : Type} (E : U → U → Prop) (o : U) (r : α) :
    D E (fun s => graphOn E (s r) o) :=
  (Local.graphOnD (⟨U,inferInstance,E⟩ : Iteration.Stage) true false).sub
    (fun b => if b then .inl r else .inr o)

theorem rowD (d : Uniform E J) (o : U) {α : Type} (b a r : α) :
    D E (fun s => RowAt E o J (s b) (s a) (s r)) := by
  unfold RowAt
  repeat' first | apply onD | apply d | apply graphD | apply D.ord | apply D.mem
                | apply D.and | apply D.all | apply D.ex | apply D.imp

theorem selection : selectionExpected.{u} := by
  intro U inst E Z o B J d ex
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  let F := fun b β => ∃ s, RowAt E o J b β s
  have df : Def₂ E F := by
    intro α b a
    unfold F
    apply D.ex
    apply rowD d
  have tot (b) (hb : E b B) : ∃ β, isOrdSet E β ∧ F b β := by
    obtain ⟨β,r,h,t⟩ := ex b hb
    exact ⟨β,h,r,t⟩
  have mn (b) (hb : E b B) : ∃! β, Least E (F b) β :=
    Reflection.least H (P := F b) ((df true false).sub
      (fun i => if i then .inr b else .inl ())) (tot b hb)
  obtain ⟨bounds,hg,v⟩ := restriction H (S := fun b => Least E (F b))
    (leastDef (R := F) @df) B mn
  let R := fun b r => ∃ β, graphValue E bounds b β ∧ RowAt E o J b β r
  have dr : Def₂ E R := by
    intro α b r
    unfold R
    apply D.ex
    exact (graphC E bounds (some b) none).and (rowD d o (some b) none (some r))
  obtain ⟨rows,hr,w⟩ := D01_09b1.Internal.selectGraph Z B R dr (by
    intro b hb
    obtain ⟨β,l⟩ := (mn b hb).exists
    obtain ⟨r,h⟩ := l.2.1
    exact ⟨r,β,(v b β).mpr ⟨hb,l⟩,h⟩)
  obtain ⟨a,ha,all⟩ := Reflection.collect H B (R := F) @df tot (by
    rintro b _ c e _ he lt ⟨r,h,p,q⟩
    refine ⟨r,h,?_,q⟩
    intro i x hx
    obtain ⟨ox,mx,t⟩ := p i x hx
    exact ⟨ox,he.1 c lt x mx,t⟩)
  obtain ⟨θ,hθ,lt⟩ := Reflection.bigger H ha
  refine ⟨θ,bounds,rows,hθ,hg,hr,?_⟩
  intro b hb
  obtain ⟨r,vr,β,vb,h⟩ := w b hb
  have l := ((v b β).mp vb).2
  refine ⟨β,r,vb,vr,?_,l,h⟩
  rcases (ordinalComparison E H β a l.1 ha).1 with t|e|t
  · exact hθ.1 _ lt _ t
  · exact e.symm ▸ lt
  · exact (l.2.2 _ t (all b hb)).elim
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection ExtenderTruth.Codes ExtenderTruth.Ambient FiniteClosure BranchLimit
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop}
  {J : U → U → U → U → U → Prop}

theorem separate (H : modelsZF E) (a : U) (P : U → Prop)
    (d : D E (fun s : Unit → U => P (s ()))) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  obtain ⟨n,p,v,h⟩ := one (P := P) d
  obtain ⟨b,hb,_⟩ := exactSubset E H p v a
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => h x)⟩

set_option maxHeartbeats 800000 in
theorem paths (H : modelsZF E) (o parent : U) :
    ∃ B, ∀ b, E b B ↔ Path E o parent b := by
  obtain ⟨A,hA,_⟩ := existsMaps E H o o
  obtain ⟨B,hB⟩ := separate H A (Path E o parent) (by
    unfold Path Omega.nextSet
    repeat' first | apply onD | apply graphD | apply graphC | apply D.mem | apply memC
                  | apply eqD | apply D.and | apply D.neg | apply D.imp | apply iffD
                  | apply orD | apply D.all | apply D.ex)
  refine ⟨B,fun b => (hB b).trans (and_iff_right_of_imp ?_)⟩
  intro p
  refine (hA b).mpr ⟨p.1,?_⟩
  intro z hz
  obtain ⟨x,hx,y,k⟩ := p.1.2 z hz
  exact ⟨x,hx,y,(p.2.1 x y ⟨z,hz,k⟩).1,k⟩

variable {W : Clock E} {b : U} {C : BranchLimit.Branch W}

def Correct (C : BranchLimit.Branch W) (J : U → U → U → U → U → Prop) (b : U) :=
  ∀ i j (l : i ≤ j) x y, J b (W.num i) (W.num j) x y ↔
    ∃ a : C.M i, a.val = x ∧ (C.j l a).val = y

theorem segment (H : modelsZF E) (d : Uniform E J) (c : Correct C J b)
    (i j : W.I) (l : i ≤ j) (a : U) :
    ∃ s g, (∀ x, E x s ↔ E x a ∧ x ∈ C.S i) ∧ graphOn E g s ∧
      ∀ x y, graphValue E g x y ↔ E x s ∧ J b (W.num i) (W.num j) x y := by
  have dd (k : W.I) : Def₂ E (J b (W.num i) (W.num k)) := by
    intro α x y
    exact (d (0 : Fin 5) 1 2 3 4).sub ![.inr b,.inr (W.num i),.inr (W.num k),.inl x,.inl y]
  obtain ⟨s,hs⟩ := separate H a (fun x => J b (W.num i) (W.num i) x x) (dd i () ())
  have e (x) : E x s ↔ E x a ∧ x ∈ C.S i := by
    rw [hs,c i i le_rfl]
    exact and_congr_right fun _ => ⟨by rintro ⟨w,rfl,_⟩; exact w.property,
      fun h => ⟨⟨x,h⟩,rfl,congrArg Subtype.val (C.refl _ _)⟩⟩
  obtain ⟨g,hg,v⟩ := restriction H (S := J b (W.num i) (W.num j)) (dd j) s (by
    intro x hx
    let w : C.M i := ⟨x,((e x).mp hx).2⟩
    refine ⟨_,(c i j l x _).mpr ⟨w,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (c i j l x y).mp hy
    rw [show z = w from Subtype.ext hz])
  exact ⟨s,g,e,hg,v⟩

theorem boundRow (H : modelsZF E) (c : Correct C J b)
    (r : U) (hr : graphOn E r W.o)
    (a : ∀ i, C.M i) (v : ∀ i, graphValue E r (W.num i) (a i).val)
    (ord : ∀ i, isOrdSet E (a i).val)
    (dec : ∀ i j (l : i < j), C.E j (a j) (C.j l.le (a i))) :
    ∃ β, isOrdSet E β ∧ RowAt E W.o J b β r := by
  let R := fun i β => ∃ x, graphValue E r i x ∧ E x β
  have d : Def₂ E R := by
    intro α i y
    unfold R
    apply D.ex
    exact (graphC E r (some i) none).and (D.mem E none (some y))
  obtain ⟨β,hβ,t⟩ := Reflection.collect H W.o (R := R) @d (by
    intro k hk
    obtain ⟨i,rfl⟩ := W.cover hk
    obtain ⟨γ,hγ,h⟩ := Reflection.bigger H (ord i)
    exact ⟨γ,hγ,_,v i,h⟩) (by
      rintro _ _ _ _ _ h l ⟨x,hx,m⟩
      exact ⟨x,hx,h.1 _ l _ m⟩)
  have read (k x) (h : graphValue E r k x) : ∃ i, W.num i = k ∧ (a i).val = x := by
    have hk := (hr.1.1 _).mpr ⟨x,h⟩
    obtain ⟨i,rfl⟩ := W.cover hk
    exact ⟨i,rfl,(hr.1.2 _ hk).unique (v i) h⟩
  refine ⟨β,hβ,hr,?_,?_⟩
  · intro k x hx
    obtain ⟨i,rfl,rfl⟩ := read _ _ hx
    obtain ⟨y,hy,m⟩ := t _ (W.val i).property
    rw [(hr.1.2 _ (W.val i).property).unique hy hx] at m
    exact ⟨ord i,m,(c i i le_rfl _ _).mpr ⟨a i,rfl,congrArg Subtype.val (C.refl _ _)⟩⟩
  intro k l x y hx hy h
  obtain ⟨i,rfl,rfl⟩ := read _ _ hx
  obtain ⟨j,rfl,rfl⟩ := read _ _ hy
  have lt := (W.lt i j).mpr h
  exact ⟨_,(c i j lt.le _ _).mpr ⟨a i,rfl,rfl⟩,dec i j lt⟩

end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit
universe u

def Interpolates : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, modelsZF E →
    ∀ {W : Clock E} (C : BranchLimit.Branch W), (∀ i, modelsZF (C.E i)) →
      (∀ i, (∀ z, ¬ E z (W.num i)) → ∀ x, x ∈ C.S i) →
      C.Labels → ∃ a : ∀ i, C.M i, W.Coded (fun i => (a i).val) ∧
        (∀ i, isOrdSet (C.E i) (a i)) ∧
        ∀ i j (l : i < j), C.E j (a j) (C.j l.le (a i))

def ComputesLinks (φ : TupleForm 8) : Prop :=
  ∀ {U : Type u} [Nonempty U] {E : U → U → Prop}, SetTheory.models E Core.ZFC →
    ∀ {W : Clock E} (C : BranchLimit.Branch W) (parent b cuts supports actions : U),
    Path E W.o parent b → Iterates C b cuts supports actions →
    Correct C (fun r i j x y => Core.satisfies E φ ![cuts,supports,actions,r,i,j,x,y]) b

variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}

theorem ordinalUp (H : modelsZF E) (C : BranchLimit.Branch W) (i) (x : C.M i)
    (h : isOrdSet (C.E i) x) : isOrdSet E x.val := by
  have tr (a : C.M i) (t : Core.transSet (C.E i) a) : Core.transSet E a.val := by
    intro y hy z hz
    have m := C.trans i _ a.property y hy
    exact t ⟨y,m⟩ hy ⟨z,C.trans i y m z hz⟩ hz
  exact ordOfTransitiveMembers H (tr x h.1) fun y hy =>
    tr ⟨y,C.trans i _ x.property y hy⟩ (ordMember h hy).1

theorem uniformFormula (E : U → U → Prop) (φ : TupleForm 8) (k l e : U) :
    Uniform E (fun r i j x y => Core.satisfies E φ ![k,l,e,r,i,j,x,y]) := by
  intro α b i j x y
  refine ⟨Fin 8,inferInstance,φ,![.inr k,.inr l,.inr e,.inl b,.inl i,.inl j,.inl x,.inl y],?_⟩
  intro s
  apply iff_of_eq
  congr 1
  funext t
  fin_cases t <;> rfl

theorem assemble (maps : ∃ φ, ComputesLinks.{u} φ) (fill : Interpolates.{u}) :
    expected.{u} := by
  obtain ⟨φ,hφ⟩ := maps
  refine ⟨φ,?_⟩
  intro U inst E Z W parent cuts supports actions C follows J
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  have d : Uniform E J := uniformFormula E φ cuts supports actions
  have c (b) (h) : Correct (C b h) J b :=
    hφ Z (C b h) parent b cuts supports actions h (follows b h)
  obtain ⟨B,hB⟩ := paths H W.o parent
  refine ⟨fun b h => c b h,fun b h => segment H d (c b h),B,hB,?_⟩
  intro bad
  apply selection Z W.o B J d
  intro b hb
  have h := (hB b).mp hb
  have z := (follows b h).basic.1
  have labels := (branchDescent H (C b h) z).mp (bad b h)
  obtain ⟨a,⟨r,hr,v⟩,o,l⟩ := fill H (C b h) z (follows b h).basic.2.1 labels
  obtain ⟨β,hβ,t⟩ := boundRow H (c b h) r hr a v (fun i => ordinalUp H _ i _ (o i)) l
  exact ⟨β,r,hβ,t⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection ExtenderTruth.Codes ExtenderTruth.Ambient BranchLimit
open private indBy closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}

theorem clockInd (H : modelsZF E) (W : Clock E) (P : U → Prop)
    (d : D E (fun s : Unit → U => P (s ())))
    (base : ∀ z, Omega.voidSet E z → P z)
    (step : ∀ i j, W.Next i j → P (W.num i) → P (W.num j)) :
    ∀ i, P (W.num i) := by
  obtain ⟨_,p,v,e⟩ := one (P := P) d
  intro i
  refine indBy H W.omega P p v e base ?_ _ (W.val i).property
  intro x y hx hxy
  obtain ⟨j,rfl⟩ := W.cover hx
  obtain ⟨k,rfl⟩ := W.cover (closeNext H W.omega.1 hx hxy)
  exact step j k hxy

def MoveFrom (C : BranchLimit.Branch W) (i x k y : U) :=
  Core.satisfies E C.maps (fun a => a.elim y fun b => b.elim x fun c =>
    c.elim k fun d => d.elim i C.params)

theorem moveFromD (C : BranchLimit.Branch W) (i x : U) :
    Def₂ E (MoveFrom C i x) := by
  intro α k y
  refine ⟨_,inferInstance,C.maps,fun a => a.elim (.inl y) fun b => b.elim (.inr x)
    fun c => c.elim (.inl k) fun d => d.elim (.inr i) (fun n => .inr (C.params n)),?_⟩
  intro s
  unfold MoveFrom
  apply iff_of_eq
  congr 1
  funext a
  rcases a with _|(_|(_|(_|a))) <;> rfl

theorem longComparison (H : modelsZF E) (C : BranchLimit.Branch W)
    (m : W.I → W.I) (hm : StrictMono m) (a : ∀ i, C.M (m i))
    (mc : W.Coded (W.num ∘ m)) (ac : W.Coded (fun i => (a i).val))
    (ord : ∀ i, isOrdSet (C.E (m i)) (a i))
    (step : ∀ i j, W.Next i j → ∀ g : m i ≤ m j, C.E (m j) (a j) (C.j g (a i))) :
    ∀ i j (h : i < j), C.E (m j) (a j) (C.j (hm h).le (a i)) := by
  obtain ⟨f,hf,v⟩ := mc
  obtain ⟨g,hg,w⟩ := ac
  intro i
  let F := MoveFrom C (W.num (m i)) (a i).val
  let P := fun t => E (W.num i) t → ∃ k x y, graphValue E f t k ∧
    graphValue E g t x ∧ F k y ∧ E x y
  have d : D E (fun s : Unit → U => P (s ())) := by
    have df : Def₂ E F := moveFromD C _ _
    have de : D E (fun s : Unit → U => E (W.num i) (s ())) :=
      (D.mem E true false).sub (fun t => if t then .inr (W.num i) else .inl ())
    unfold P
    apply D.imp de
    repeat' first | apply graphC | apply df | apply D.mem | apply D.ex | apply D.and
  have read (j) (h : i < j) (p : P (W.num j)) :
      C.E (m j) (a j) (C.j (hm h).le (a i)) := by
    obtain ⟨k,x,y,hk,hx,hy,r⟩ := p ((W.lt _ _).mp h)
    rw [(hf.1.2 _ (W.val j).property).unique hk (v j)] at hy
    rw [(hg.1.2 _ (W.val j).property).unique hx (w j),
      (C.mapDef (hm h).le (a i) y).mp hy] at r
    exact r
  have all := clockInd H W P d (fun _ hz h => (hz _ h).elim) (by
    intro j k n ih lt
    have l := (W.lt i k).mpr lt
    have jk := (W.lt j k).mpr ((n _).mpr (.inr rfl))
    have st := step j k n (hm jk).le
    refine ⟨_,_,_,v k,w k,(C.mapDef (hm l).le (a i) _).mpr rfl,?_⟩
    rcases (n _).mp lt with ij|eq
    · have h := (W.lt i j).mpr ij
      have u := (C.mem_j (hm jk).le _ _).mpr (read j h ih)
      rw [C.comp] at u
      have o := (ordinalRealize (C.E (m k)) (fun _ => C.j (hm l).le (a i)) (0 : Fin 1)).2.1.mp
        ((C.elem (hm l).le (Core.ordinal (0 : Fin 1)) (fun _ => a i)).mp
          ((ordinalRealize (C.E (m i)) (fun _ => a i) (0 : Fin 1)).2.1.mpr (ord i)))
      exact o.1 _ u _ st
    · obtain rfl := W.inject eq
      exact st)
  exact fun j h => read j h (all j)
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit JointFoundations.FND02.Iteration
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
    {A : ClassRec.Rel 1} {add : U → U → U}

theorem omegaOrd (H : modelsZF E) (W : Clock E) : isOrdSet E W.o := by
  obtain ⟨tr,m⟩ := omegaOrder _ H W.o W.omega
  exact ordOfTransitiveMembers H tr (fun x hx => (m x hx).1)

theorem numOrd (H : modelsZF E) (W : Clock E) (i) : isOrdSet E (W.num i) :=
  ordMember (omegaOrd H W) (W.val i).property

theorem plusD (E : U → U → Prop) (A : ClassRec.Rel 1) (x : U) :
    Def₂ E (val E A x) := by
  intro α i y
  refine ⟨_,inferInstance,A,fun a => a.elim (.inl y) fun b => b.elim (.inl i)
    (fun _ => .inr x),?_⟩
  intro s
  unfold val instanceRel
  apply iff_of_eq
  congr 1
  funext a
  rcases a with _|(_|a) <;> rfl

theorem finiteStrict (H : modelsZF E) (d : SumLaws E A add)
    {i j : W.I} (l : i < j) (k : W.I) :
    E (add (W.num i) (W.num k)) (add (W.num j) (W.num k)) := by
  have hi := numOrd H W i
  have hj := numOrd H W j
  let P := fun t => ∃ x y, val E A (W.num i) t x ∧ val E A (W.num j) t y ∧ E x y
  have e (u) (hu : isOrdSet E u) : P u ↔ E (add (W.num i) u) (add (W.num j) u) := by
    unfold P val
    simp only [(d.closed _ hi u hu).2,(d.closed _ hj u hu).2]
    constructor
    · rintro ⟨_,_,rfl,rfl,h⟩; exact h
    · exact fun h => ⟨_,_,rfl,rfl,h⟩
  apply (e _ (numOrd H W k)).mp
  refine clockInd H W P ?_ ?_ ?_ k
  · unfold P
    repeat' first | apply plusD | apply D.mem | apply D.ex | apply D.and
  · intro z hz
    have oz := emptyOrd H hz
    rw [e z oz,(d.run _ hi).zero z oz hz,(d.run _ hj).zero z oz hz]
    exact (W.lt i j).mp l
  intro a b n h
  rw [e _ (numOrd H W a)] at h
  rw [e _ (numOrd H W b)]
  apply ((ordinalComparison E H _ _ (d.ord hi (numOrd H W b))
    (d.ord hj (numOrd H W a))).2.2.2.1.mp (by
      intro x hx
      rcases (d.succ hi (numOrd H W b) n x).mp hx with hx|rfl
      · exact (d.ord hj (numOrd H W a)).1 _ h _ hx
      · exact h)).elim
  · exact fun lt => (d.ord hj (numOrd H W b)).1 _
      (prev (d.succ hj (numOrd H W b) n)) _ lt
  · intro eq
    rw [eq]
    exact prev (d.succ hj (numOrd H W b) n)

/-- Finite distances including those between nonstandard indices. -/
theorem distance (H : modelsZF E) (d : SumLaws E A add)
    {i k : W.I} (h : i < k) :
    ∃! t : W.I, add (W.num i) (W.num t) = W.num k := by
  have hi := numOrd H W i
  have ho := omegaOrd H W
  have inc := d.strict H hi
  have sub := (d.run _ hi).inflate H (fun _ hv => d.ord hi hv) inc W.o ho
  rcases (d.range H hi ho _).mp (sub _ (W.val k).property) with lt|⟨t,ht,eq⟩
  · exact ((not_lt_of_ge h.le) ((W.lt k i).mpr lt)).elim
  obtain ⟨j,rfl⟩ := W.cover ht
  refine ⟨j,eq.symm,?_⟩
  intro u hu
  have no := ho.2.2.1 _ (W.val k).property
  rcases lt_trichotomy u j with l|e|l
  · have q := inc _ (numOrd H W j) _ ((W.lt _ _).mp l)
    rw [hu,← eq] at q
    exact (no q).elim
  · exact e
  · have q := inc _ (numOrd H W u) _ ((W.lt _ _).mp l)
    rw [hu,← eq] at q
    exact (no q).elim

theorem distance_lt (H : modelsZF E) (d : SumLaws E A add)
    {i j k x y : W.I} (l : i < j)
    (a : add (W.num i) (W.num x) = W.num k)
    (b : add (W.num j) (W.num y) = W.num k) : y < x := by
  have q := finiteStrict H d l x
  rw [a] at q
  by_contra! h
  have no := (omegaOrd H W).2.2.1 _ (W.val k).property
  rcases h.eq_or_lt with rfl|lt
  · rw [b] at q
    exact no q
  · have r := d.strict H (numOrd H W j) _ (numOrd H W y) _ ((W.lt _ _).mp lt)
    rw [b] at r
    exact no ((numOrd H W k).1 _ r _ q)
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
open JointFoundations.FND02.Iteration
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}

def Stop (E : U → U → Prop) (f n k : U) :=
  (∃ y, graphValue E f k y ∧ E n y) ∧
    ∀ l y, E l k → graphValue E f l y → ¬ E n y

theorem stopD (E : U → U → Prop) (f : U) : Def₂ E (Stop E f) := by
  intro α n k
  unfold Stop
  repeat' first | apply graphC | apply D.mem | apply D.and | apply D.all | apply D.ex
                | apply D.neg | apply D.imp

theorem stops (H : modelsZF E) (m : W.I → W.I) (cof : ∀ k, ∃ i, k ≤ m i)
    {f : U} (hf : graphOn E f W.o) (v : ∀ i, graphValue E f (W.num i) (W.num (m i)))
    (n : W.I) :
    ∃! k, Stop E f (W.num n) k := by
  let Q := fun k => ∃ y, graphValue E f k y ∧ E (W.num n) y
  have d : D E (fun s : Unit → U => Q (s ())) := by
    have p : Def₂ E (fun t k => ∃ y, graphValue E f k y ∧ E t y) := by
      intro α t k
      apply D.ex
      exact (graphC E f (some k) none).and (D.mem E (some t) none)
    exact (p true false).sub (fun b => if b then .inr (W.num n) else .inl ())
  obtain ⟨z,hz,nz⟩ := W.omega.1.2 _ (W.val n).property
  obtain ⟨l,rfl⟩ := W.cover hz
  obtain ⟨j,hj⟩ := cof l
  have nj := lt_of_lt_of_le ((W.lt n l).mpr ((nz _).mpr (.inr rfl))) hj
  have e (k) : Stop E f (W.num n) k ↔ Least E Q k := by
    constructor
    · rintro ⟨q,t⟩
      obtain ⟨y,hy,hyq⟩ := q
      exact ⟨ordMember (omegaOrd H W) ((hf.1.1 _).mpr ⟨y,hy⟩),⟨y,hy,hyq⟩,by
        rintro a ha ⟨b,hb,l'⟩
        exact t a b ha hb l'⟩
    · exact fun h => ⟨h.2.1,fun a b ha hb l' => h.2.2 a ha ⟨b,hb,l'⟩⟩
  simp_rw [e]
  exact Reflection.least H d ⟨_,numOrd H W j,_,v j,(W.lt _ _).mp nj⟩

theorem locate (H : modelsZF E) (m : W.I → W.I) (cof : ∀ k, ∃ i, k ≤ m i)
    {f : U} (hf : graphOn E f W.o) (v : ∀ i, graphValue E f (W.num i) (W.num (m i))) :
    ∃ k : W.I → W.I, W.Coded (W.num ∘ k) ∧ Monotone k ∧
      ∀ n, n < m (k n) ∧ ∀ j, j < k n → m j ≤ n := by
  have tot (x) (hx : E x W.o) : ∃! y, Stop E f x y := by
    obtain ⟨i,rfl⟩ := W.cover hx
    exact stops H m cof hf v i
  obtain ⟨g,hg,t⟩ := restriction H (S := Stop E f) (stopD E f) W.o tot
  have each (n) : ∃ k, Stop E f (W.num n) (W.num k) := by
    obtain ⟨x,hx,_⟩ := tot _ (W.val n).property
    obtain ⟨y,hy,_⟩ := hx.1
    obtain ⟨i,rfl⟩ := W.cover ((hf.1.1 _).mpr ⟨y,hy⟩)
    exact ⟨i,hx⟩
  choose k hk using each
  have bounds (n) : n < m (k n) ∧ ∀ j, j < k n → m j ≤ n := by
    obtain ⟨y,hy,l⟩ := (hk n).1
    rw [(hf.1.2 _ (W.val (k n)).property).unique hy (v _)] at l
    exact ⟨(W.lt _ _).mpr l,fun j h => le_of_not_gt fun e =>
      (hk n).2 _ _ ((W.lt _ _).mp h) (v j) ((W.lt _ _).mp e)⟩
  refine ⟨k,⟨g,hg,fun n => (t _ _).mpr ⟨(W.val n).property,hk n⟩⟩,?_,bounds⟩
  intro i j h
  exact le_of_not_gt fun e => (not_lt_of_ge ((bounds i).2 _ e)) (h.trans_lt (bounds j).1)

theorem clockCases (H : modelsZF E) (W : Clock E) (i) :
    Omega.voidSet E (W.num i) ∨ ∃ j, W.Next j i := by
  let P := fun y => Omega.voidSet E y ∨ ∃ x, E x W.o ∧ Omega.nextSet E x y
  have h : P (W.num i) := by
    refine clockInd H W P ?_ (fun _ hz => .inl hz)
      (fun j _ n _ => .inr ⟨_,(W.val j).property,n⟩) i
    unfold P Omega.voidSet Omega.nextSet
    repeat' first | apply eqD | apply D.mem | apply memC | apply iffD | apply orD
                  | apply D.and | apply D.all | apply D.neg | apply D.ex
  rcases h with h|⟨x,hx,h⟩
  · exact .inl h
  obtain ⟨j,rfl⟩ := W.cover hx
  exact .inr ⟨j,h⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
open JointFoundations.FND02.Iteration
open private BranchLimit.Branch.guardF BranchLimit.Branch.guardReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BranchLimit
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}

theorem codeBy (H : modelsZF E) {R : U → U → Prop} (d : Def₂ E R)
    {f : W.I → U} (e : ∀ i y, R (W.num i) y ↔ y = f i) : W.Coded f := by
  obtain ⟨g,hg,v⟩ := restriction H (S := R) d W.o (by
    intro x hx
    obtain ⟨i,rfl⟩ := W.cover hx
    exact ⟨_,(e i _).mpr rfl,fun _ => (e i _).mp⟩)
  exact ⟨g,hg,fun i => (v _ _).mpr ⟨(W.val i).property,(e i _).mpr rfl⟩⟩

theorem codedBinary (H : modelsZF E) {R : U → U → U → U → Prop}
    (d : ∀ {α : Type} (i a b y : α), D E (fun s => R (s i) (s a) (s b) (s y)))
    {a b f : W.I → U} (ha : W.Coded a) (hb : W.Coded b)
    (e : ∀ i y, R (W.num i) (a i) (b i) y ↔ y = f i) : W.Coded f := by
  obtain ⟨p,hp,v⟩ := ha
  obtain ⟨q,hq,w⟩ := hb
  let S := fun i y => ∃ x z, graphValue E p i x ∧ graphValue E q i z ∧ R i x z y
  refine codeBy H (R := S) ?_ ?_
  · intro α i y
    unfold S
    repeat' first | apply graphC | apply d | apply D.ex | apply D.and
  intro i y
  constructor
  · rintro ⟨x,z,hx,hz,h⟩
    rw [(hp.1.2 _ (W.val i).property).unique hx (v i),
      (hq.1.2 _ (W.val i).property).unique hz (w i)] at h
    exact (e i y).mp h
  exact fun h => ⟨_,_,v i,w i,(e i y).mpr h⟩

variable (C : BranchLimit.Branch W)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))

def stageOp (q : ClassRec.Rel 1) (i a b y : U) :=
  Core.satisfies E (BranchLimit.Branch.guardF C (fun j => u4 j) v3 v0 ⊓
    Core.translate (BranchLimit.Branch.guardF C (fun j => u5 j) (some v3) v0)
      (fun x => x.elim v0 (fun t => t.elim v1 (fun _ => v2))) q)
    (fun x => x.elim y fun t => t.elim b fun z => z.elim a fun w => w.elim i C.params)

theorem stageOpD (q : ClassRec.Rel 1) {α : Type} (i a b y : α) :
    D E (fun s => stageOp C q (s i) (s a) (s b) (s y)) := by
  unfold stageOp
  refine ⟨Option (Option (Option (Option (Fin C.n)))),inferInstance,
    BranchLimit.Branch.guardF C (fun j => u4 j) v3 v0 ⊓
    Core.translate (BranchLimit.Branch.guardF C (fun j => u5 j) (some v3) v0)
      (fun x => x.elim v0 (fun t => t.elim v1 (fun _ => v2))) q,
    fun x => x.elim (.inl y) fun t => t.elim (.inl b) fun z => z.elim (.inl a)
      fun w => w.elim (.inl i) (fun j => .inr (C.params j)),?_⟩
  intro s
  apply iff_of_eq
  congr 1
  funext x
  rcases x with _|(_|(_|(_|x))) <;> rfl

theorem stageOpReal (q : ClassRec.Rel 1) (i : W.I) (a b : C.M i) (y : U) :
    stageOp C q (W.num i) a.val b.val y ↔
      ∃ hy : y ∈ C.S i, val (C.E i) q a b ⟨y,hy⟩ := by
  let _ := Core.interpret E
  let s : Option (Option (Option (Option (Fin C.n)))) → U :=
    fun x => x.elim y fun t => t.elim b.val fun z => z.elim a.val fun w => w.elim (W.num i) C.params
  have g := BranchLimit.Branch.guardReal C (fun j => u4 j) v3 v0 s (fun _ => rfl) i rfl
  have e (hy : y ∈ C.S i) := interpretation E (C.S i)
    (BranchLimit.Branch.guardF C (fun j => u5 j) (some v3) v0)
    (fun x => x.elim v0 (fun t => t.elim v1 (fun _ => v2))) q
    (fun x => x.elim ⟨y,hy⟩ (fun t => t.elim b (fun _ => a))) s
    (by rintro (_|(_|j)) <;> rfl)
    (fun t => BranchLimit.Branch.guardReal C (fun j => u5 j) (some v3) v0 (fun x => x.elim t s) (fun _ => rfl) i rfl)
  unfold stageOp Core.satisfies
  rw [FirstOrder.Language.Formula.realize_inf]
  exact ⟨fun h => ⟨g.mp h.1,(e _).mpr h.2⟩,fun ⟨hy,h⟩ => ⟨g.mpr hy,(e hy).mp h⟩⟩

theorem codedOp (H : modelsZF E) (q : ClassRec.Rel 1)
    (op : ∀ i, C.M i → C.M i → C.M i) (cl : ∀ i, JointFoundations.FND02.Iteration.Closed (C.E i) q (op i))
    (a b : ∀ i, C.M i) (oa : ∀ i, isOrdSet (C.E i) (a i))
    (ob : ∀ i, isOrdSet (C.E i) (b i)) (ha : W.Coded (fun i => (a i).val))
    (hb : W.Coded (fun i => (b i).val)) :
    W.Coded (fun i => (op i (a i) (b i)).val) := by
  refine codedBinary H (R := stageOp C q) (stageOpD C q) ha hb ?_
  intro i y
  rw [stageOpReal]
  constructor
  · rintro ⟨hy,h⟩
    exact congrArg Subtype.val (((cl i _ (oa i) _ (ob i)).2 ⟨y,hy⟩).mp h)
  · rintro rfl
    exact ⟨_,((cl i _ (oa i) _ (ob i)).2 _).mpr rfl⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
open JointFoundations.FND02.Iteration
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
variable (C : BranchLimit.Branch W)

theorem moveD {α : Type} (i x k y : α) :
    D E (fun s => MoveFrom C (s i) (s x) (s k) (s y)) := by
  refine ⟨_,inferInstance,C.maps,fun a => a.elim (.inl y) fun b => b.elim (.inl x)
    fun c => c.elim (.inl k) fun d => d.elim (.inl i) (fun n => .inr (C.params n)),?_⟩
  intro s
  unfold MoveFrom
  apply iff_of_eq
  congr 1
  funext a
  rcases a with _|(_|(_|(_|a))) <;> rfl

theorem moveOrd {i j : W.I} (l : i ≤ j) {a : C.M i} (h : isOrdSet (C.E i) a) :
    isOrdSet (C.E j) (C.j l a) :=
  (ordinalRealize (C.E j) (fun _ => C.j l a) (0 : Fin 1)).2.1.mp
    ((C.elem l (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize (C.E i) (fun _ => a) (0 : Fin 1)).2.1.mpr h))

theorem moveOp {i j : W.I} (l : i ≤ j) (q : ClassRec.Rel 1)
    (op : ∀ i, C.M i → C.M i → C.M i)
    (cl : ∀ i, JointFoundations.FND02.Iteration.Closed (C.E i) q (op i))
    {a b : C.M i} (ha : isOrdSet (C.E i) a) (hb : isOrdSet (C.E i) b) :
    C.j l (op i a b) = op j (C.j l a) (C.j l b) := by
  let _ : L.Structure (C.M i) := Core.interpret (C.E i)
  let _ : L.Structure (C.M j) := Core.interpret (C.E j)
  let s : Option (Option (Fin 1)) → C.M i := fun x => x.elim (op i a b) fun t => t.elim b fun _ => a
  have r : q.Realize s := ((cl i a ha b hb).2 _).mpr rfl
  have t := ((C.emb l).map_formula q s).mpr r
  change q.Realize (C.j l ∘ s) at t
  rw [show C.j l ∘ s = fun x => x.elim (C.j l (op i a b)) fun t => t.elim (C.j l b)
      fun _ => C.j l a by funext x; rcases x with _|(_|_) <;> rfl] at t
  exact ((cl j _ (moveOrd C l ha) _ (moveOrd C l hb)).2 _).mp t

theorem belowImage (H : modelsZF E) {i j : W.I} (l : i ≤ j) (root : ∀ x, x ∈ C.S i)
    {a : C.M i} (ha : isOrdSet (C.E i) a) :
    setIncl E a.val (C.j l a).val := by
  let R := fun t u => MoveFrom C (W.num i) t (W.num j) u
  have dr : Def₂ E R := by
    intro α t u
    exact (moveD C (0 : Fin 4) 1 2 3).sub ![.inr (W.num i),.inl t,.inr (W.num j),.inl u]
  let P := fun t => ∃ u, R t u ∧ E u t
  have dp : D E (fun s : Unit → U => P (s ())) := by
    unfold P
    apply D.ex
    exact (dr (some ()) none).and (D.mem E none (some ()))
  have no (x) (hx : E x a.val) : ¬ P x := by
    intro p
    obtain ⟨t,ht,_⟩ := Reflection.least H dp ⟨x,ordMember (ordinalUp H C _ _ ha) hx,p⟩
    obtain ⟨y,hy,h⟩ := ht.2.1
    rw [(C.mapDef l ⟨t,root t⟩ y).mp hy] at h
    exact ht.2.2 _ h ⟨_,(C.mapDef l (⟨_,root _⟩ : C.M i) _).mpr rfl,
      (C.mem_j l ⟨_,root _⟩ ⟨t,root t⟩).mpr h⟩
  intro x hx
  let b : C.M i := ⟨x,root x⟩
  have h := (C.mem_j l b a).mpr hx
  have o := ordinalUp H C _ _ (moveOrd C l ha)
  rcases (ordinalComparison E H x _ (ordMember (ordinalUp H C _ _ ha) hx)
      (ordMember o h)).1 with lt|eq|lt
  · exact o.1 _ h _ lt
  · exact eq.symm ▸ h
  · exact (no x hx ⟨_,(C.mapDef l b _).mpr rfl,lt⟩).elim

theorem rootOrd (_H : modelsZF E) {i : W.I} (root : ∀ x, x ∈ C.S i)
    (Z : modelsZF (C.E i)) {x} (h : isOrdSet E x) :
    isOrdSet (C.E i) ⟨x,root x⟩ := by
  have tr (y : C.M i) (o : isOrdSet E y.val) : Core.transSet (C.E i) y :=
    fun z hz t ht => o.1 _ hz _ ht
  exact ordOfTransitiveMembers Z (tr _ h) fun y hy => tr y (ordMember h hy)

theorem codedDistance (H : modelsZF E) {A : ClassRec.Rel 1} {add : U → U → U}
    (d : SumLaws E A add) {m k t : W.I → W.I}
    {f : U} (hf : graphOn E f W.o) (v : ∀ i, graphValue E f (W.num i) (W.num (m i)))
    (kc : W.Coded (W.num ∘ k)) (lt : ∀ i, i < m (k i))
    (ht : ∀ i, add (W.num i) (W.num (t i)) = W.num (m (k i))) :
    W.Coded (W.num ∘ t) := by
  let R := fun i x (_ : U) y => E y W.o ∧ ∃ z, graphValue E f x z ∧ val E A i y z
  refine codedBinary H (R := R) ?_ kc kc ?_
  · intro α i x _ y
    unfold R
    apply D.and (memC E y W.o)
    apply D.ex
    apply D.and (graphC E f (some x) none)
    exact ⟨Fin 3,inferInstance,app A 0 1 2,![.inl (some i),.inl (some y),.inl none],
      fun s => appReal (E := E) A (0 : Fin 3) 1 2 (Sum.elim s id ∘ ![.inl (some i),.inl (some y),.inl none])⟩
  intro i y
  constructor
  · rintro ⟨hy,z,hz,p⟩
    obtain ⟨j,rfl⟩ := W.cover hy
    rw [(hf.1.2 _ (W.val (k i)).property).unique hz (v _)] at p
    have e := ((d.closed _ (numOrd H W i) _ (numOrd H W j)).2 _).mp p
    exact congrArg W.num ((distance H d (lt i)).unique e.symm (ht i))
  · rintro rfl
    exact ⟨(W.val (t i)).property,_,v (k i),
      ((d.closed _ (numOrd H W i) _ (numOrd H W (t i))).2 _).mpr (ht i).symm⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
open JointFoundations.FND02.Iteration
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
variable (C : BranchLimit.Branch W)

omit [Nonempty U] in
theorem before {i j : W.I} (n : W.Next i j) : i < j :=
  (W.lt i j).mpr ((n _).mpr (.inr rfl))

theorem predUnique {i k j : W.I} (n : W.Next i j) (p : W.Next k j) : i = k := by
  rcases lt_trichotomy i k with l|e|l
  · rcases (n _).mp ((W.lt _ _).mp (before p)) with h|h
    · exact (not_lt_of_ge l.le ((W.lt _ _).mpr h)).elim
    · exact (l.ne (W.inject h).symm).elim
  · exact e
  · rcases (p _).mp ((W.lt _ _).mp (before n)) with h|h
    · exact (not_lt_of_ge l.le ((W.lt _ _).mpr h)).elim
    · exact (l.ne (W.inject h).symm).elim

def Anchor (f g z b i t y : U) :=
  (Omega.voidSet E t ∧ MoveFrom C z b i y) ∨
    ∃ p x a, Omega.nextSet E p t ∧ graphValue E f p x ∧ graphValue E g p a ∧
      MoveFrom C x a i y

theorem anchorD (f g z b : U) {α : Type} (i t y : α) :
    D E (fun s => Anchor C f g z b (s i) (s t) (s y)) := by
  unfold Anchor Omega.voidSet Omega.nextSet
  repeat' first | apply moveFromD | apply moveD | apply graphC | apply eqD | apply D.mem
                | apply D.and | apply iffD | apply orD | apply D.neg | apply D.all | apply D.ex

theorem anchors (H : modelsZF E)
    {z : W.I} (zero : ∀ i, z ≤ i) (b : C.M z) (ob : isOrdSet (C.E z) b)
    (m k : W.I → W.I) (hm : StrictMono m) (hk : Monotone k)
    (a : ∀ i, C.M (m i)) (oa : ∀ i, isOrdSet (C.E (m i)) (a i))
    (first : C.E (m z) (a z) (C.j (zero _) b))
    (dec : ∀ i j (l : i < j), C.E (m j) (a j) (C.j (hm l).le (a i)))
    (lo : ∀ n j, j < k n → m j ≤ n)
    (mc : W.Coded (W.num ∘ m)) (ac : W.Coded (fun i => (a i).val))
    (kc : W.Coded (W.num ∘ k)) :
    ∃ x : ∀ i, C.M i, W.Coded (fun i => (x i).val) ∧
      (∀ i, isOrdSet (C.E i) (x i)) ∧
      ∀ i j (l : i < j), C.E j (x j) (C.j l.le (x i)) ∨
        x j = C.j l.le (x i) ∧ k i = k j := by
  obtain ⟨f,hf,v⟩ := mc
  obtain ⟨g,hg,w⟩ := ac
  let R := Anchor C f g (W.num z) b.val
  have init (i) (h : Omega.voidSet E (W.num (k i))) (y) :
      R (W.num i) (W.num (k i)) y ↔ y = (C.j (zero i) b).val := by
    constructor
    · rintro (⟨_,p⟩|⟨j,_,_,n,_⟩)
      · exact (C.mapDef (zero i) b y).mp p
      · exact (h j ((n _).mpr (.inr rfl))).elim
    · exact fun p => .inl ⟨h,(C.mapDef (zero i) b y).mpr p⟩
  have pos (i p) (n : W.Next p (k i)) (y) :
      R (W.num i) (W.num (k i)) y ↔ y = (C.j (lo i p (before n)) (a p)).val := by
    constructor
    · rintro (⟨h,_⟩|⟨j,x,u,n',hx,hu,e⟩)
      · exact (h _ ((n _).mpr (.inr rfl))).elim
      obtain ⟨q,rfl⟩ := W.cover ((hf.1.1 j).mpr ⟨x,hx⟩)
      obtain rfl := predUnique n (show W.Next q (k i) from n')
      rw [(hf.1.2 _ (W.val _).property).unique hx (v _),
        (hg.1.2 _ (W.val _).property).unique hu (w _)] at e
      exact (C.mapDef _ _ _).mp e
    · exact fun e => .inr ⟨_,_,_,n,v p,w p,(C.mapDef _ _ _).mpr e⟩
  have each (i) : ∃ x : C.M i, isOrdSet (C.E i) x ∧
      ∀ y, R (W.num i) (W.num (k i)) y ↔ y = x.val := by
    rcases clockCases H W (k i) with h|⟨p,n⟩
    · exact ⟨_,moveOrd C (zero i) ob,init i h⟩
    · exact ⟨_,moveOrd C (lo i p (before n)) (oa p),pos i p n⟩
  choose x ox ex using each
  have left (i) (h : Omega.voidSet E (W.num (k i))) : x i = C.j (zero i) b :=
    Subtype.ext ((init i h _).mp ((ex i _).mpr rfl))
  have right (i p) (n : W.Next p (k i)) : x i = C.j (lo i p (before n)) (a p) :=
    Subtype.ext ((pos i p n _).mp ((ex i _).mpr rfl))
  refine ⟨x,codedBinary H (R := fun i t _ y => R i t y)
    (fun i t _ y => anchorD C _ _ _ _ i t y) kc kc ex,ox,?_⟩
  intro i j l
  rcases (hk l.le).eq_or_lt with e|lt
  · refine .inr ⟨?_,e⟩
    rcases clockCases H W (k i) with h|⟨p,n⟩
    · rw [left i h,left j (e ▸ h),C.comp]
    · rw [right i p n,right j p (e ▸ n),C.comp]
  apply Or.inl
  obtain ⟨q,nq⟩ := (clockCases H W (k j)).resolve_left (fun h => h _ ((W.lt _ _).mp lt))
  rw [right j q nq]
  have le : k i ≤ q := by
    rcases (nq _).mp ((W.lt _ _).mp lt) with h|h
    · exact ((W.lt _ _).mpr h).le
    · exact (W.inject h).le
  rcases clockCases H W (k i) with h|⟨p,np⟩
  · rw [left i h,C.comp]
    have up : C.E (m q) (a q) (C.j (zero _) b) := by
      rcases (zero q).eq_or_lt with rfl|zq
      · exact first
      have u := (C.mem_j (hm zq).le _ _).mpr first
      rw [C.comp] at u
      exact (moveOrd C (zero _) ob).1 _ u _ (dec _ _ zq)
    have u := (C.mem_j (lo j q (before nq)) _ _).mpr up
    rw [C.comp] at u
    exact u
  · rw [right i p np,C.comp]
    have u := (C.mem_j (lo j q (before nq)) _ _).mpr (dec _ _ ((before np).trans_le le))
    rw [C.comp] at u
    exact u
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
open JointFoundations.FND02.Iteration
universe u

set_option maxHeartbeats 1200000 in
theorem interpolate : Interpolates.{u} := by
  intro U inst E H W C Z root labels
  obtain ⟨m,hm,a,cof,mc,ac,oa,step⟩ := labels
  have dec := longComparison H C m hm a mc ac oa step
  obtain ⟨f,hf,v⟩ := mc
  obtain ⟨k,kc,hk,bounds⟩ := locate H m cof hf v
  obtain ⟨e,he,empty⟩ := W.omega.1.1
  obtain ⟨z,rfl⟩ := W.cover he
  have zero (i) : z ≤ i := le_of_not_gt fun h => empty _ ((W.lt _ _).mp h)
  have all := root z empty
  let atRoot (x) : C.M z := ⟨x,all x⟩
  obtain ⟨β,hβ,lt⟩ := Reflection.bigger H (ordinalUp H C _ _ (oa z))
  have oβ := rootOrd C H all (Z z) hβ
  have first : C.E (m z) (a z) (C.j (zero _) (atRoot β)) :=
    belowImage C H (zero _) all oβ _ lt
  obtain ⟨x,xc,ox,drop⟩ := anchors C H zero (atRoot β) oβ m k hm hk a oa first dec
    (fun n => (bounds n).2) ⟨f,hf,v⟩ ac kc
  obtain ⟨A,hA⟩ := sums.{u}
  obtain ⟨B,hB⟩ := products.{u} A
  obtain ⟨add,d⟩ := hA E H
  choose t ht using fun i => (distance H d (bounds i).1).exists
  have tc := codedDistance H d hf v kc (fun i => (bounds i).1) ht
  choose plus hp using fun i => hA _ (Z i)
  choose times u hu using fun i => hB _ (Z i) _ (hp i)
  let w (i) := C.j (zero i) (atRoot W.o)
  let r (i) := C.j (zero i) (atRoot (W.num (t i)))
  have ow (i) : isOrdSet (C.E i) (w i) :=
    moveOrd C _ (rootOrd C H all (Z z) (omegaOrd H W))
  have rw' (i) : C.E i (r i) (w i) := (C.mem_j _ _ _).mpr (W.val (t i)).property
  have or' (i) := ordMember (ow i) (rw' i)
  have wc : W.Coded (fun i => (w i).val) :=
    codeBy H (R := MoveFrom C (W.num z) W.o) (moveFromD C _ _)
      (fun i => C.mapDef (zero i) (atRoot W.o))
  have rc : W.Coded (fun i => (r i).val) := by
    refine codedBinary H (R := fun i x _ y => MoveFrom C (W.num z) x i y) ?_ tc tc
      (fun i => C.mapDef (zero i) (atRoot (W.num (t i))))
    intro α i x _ y
    exact (moveD C (0 : Fin 4) 1 2 3).sub ![.inr (W.num z),.inl x,.inl i,.inl y]
  let q (i) := times i (w i) (x i)
  have oq (i) : isOrdSet (C.E i) (q i) := (hu i).ord (ow i) (ox i)
  have qc := codedOp C H B times (fun i => (hu i).closed) w x ow ox wc xc
  refine ⟨fun i => plus i (q i) (r i),
    codedOp C H A plus (fun i => (hp i).closed) q r oq or' qc rc,
    fun i => (hp i).ord (oq i) (or' i),?_⟩
  intro i j l
  have we : C.j l.le (w i) = w j := C.comp _ _ _
  have re : C.j l.le (r i) = C.j (zero j) (atRoot (W.num (t i))) := C.comp _ _ _
  have qe : C.j l.le (q i) = times j (w j) (C.j l.le (x i)) := by
    unfold q
    rw [moveOp C l.le B times (fun n => (hu n).closed) (ow i) (ox i),we]
  rw [moveOp C l.le A plus (fun n => (hp n).closed) (oq i) (or' i),qe]
  rcases drop i j l with smaller|⟨same,eq⟩
  · exact (hp j).left (Z j) ((hu j).ord (ow j) (moveOrd C l.le (ox i)))
      (moveOrd C l.le (or' i)) _
      ((hu j).point (Z j) (ow j) (moveOrd C l.le (ox i)) smaller (rw' j))
  · have h : t j < t i := distance_lt H d l (ht i) (by rw [eq]; exact ht j)
    have rlt : C.E j (r j) (C.j l.le (r i)) := by
      rw [re]
      exact (C.mem_j _ _ _).mpr ((W.lt _ _).mp h)
    rw [← same]
    exact (hp j).strict (Z j) (oq j) _ (moveOrd C l.le (or' i)) _ rlt
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}

variable {P Q : Set U} {k l e : U} {N : U → U → Prop}

theorem Names.same (n : Names E P Q k l e N) (H : modelsZF E)
    {p q x y} (h : N p x) (g : N q y) : Same E P k l e p q ↔ x = y := by
  constructor
  · intro s
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro z
    have m (hz : z ∈ Q) : E z x ↔ E z y := by
      obtain ⟨r,t⟩ := (n.image _).mp hz
      rw [n.edge _ _ _ _ t h,n.edge _ _ _ _ t g]
      exact s _ ((n.dom _).mpr ⟨_,t⟩)
    exact ⟨fun lt => (m (n.down _ ((n.image _).mpr ⟨_,h⟩) _ lt)).mp lt,
      fun lt => (m (n.down _ ((n.image _).mpr ⟨_,g⟩) _ lt)).mpr lt⟩
  · rintro rfl t ht
    obtain ⟨z,v⟩ := (n.dom _).mp ht
    exact (n.edge _ _ _ _ v h).symm.trans (n.edge _ _ _ _ v g)

theorem Names.compute (n : Names E P Q k l e N) (Z : SetTheory.models E Core.ZFC)
    (a : U) : ∃ d g, Calculation E P k l e d g ∧
      (∀ y, E y a → y ∈ Q → E y d) ∧ ∀ y p, graphValue E g y p → N p y := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨_,_,h,_⟩ := hierarchyExists (r := E) H
  obtain ⟨i,b,hb,ha⟩ := h.2.2.2.2 a
  have tr := (h.2.2.2.1 _ _ hb).1
  obtain ⟨d,hd⟩ := separate H b (fun y => ∃ p, N p y) (by
    apply D.ex
    exact n.definable none (some ()))
  have inside (x) : E x d ↔ E x b ∧ x ∈ Q :=
    (hd x).trans (and_congr_right fun _ => (n.image _).symm)
  have td : Core.transSet E d := by
    intro x hx y hy
    obtain ⟨u,v⟩ := (inside x).mp hx
    exact (inside y).mpr ⟨tr _ u _ hy,n.down _ v _ hy⟩
  obtain ⟨g,hg,s⟩ := D01_09b1.Internal.selectGraph Z d (fun x p => N p x)
    (fun x p => n.definable p x) (fun x hx => ((hd x).mp hx).2)
  have read (x p) (v : graphValue E g x p) : N p x := by
    have hx := (hg.1.1 x).mpr ⟨_,v⟩
    obtain ⟨q,w,u⟩ := s x hx
    exact (hg.1.2 _ hx).unique w v ▸ u
  refine ⟨d,g,⟨td,hg,?_⟩,fun y hy m => (inside y).mpr ⟨tr _ ha _ hy,m⟩,read⟩
  intro x p v
  have np := read _ _ v
  refine ⟨(n.dom _).mpr ⟨_,np⟩,?_⟩
  intro q hq
  obtain ⟨z,nq⟩ := (n.dom _).mp hq
  rw [← n.edge _ _ _ _ nq np]
  constructor
  · intro lt
    obtain ⟨r,w,nr⟩ := s z (td _ ((hg.1.1 x).mpr ⟨_,v⟩) _ lt)
    exact ⟨z,r,lt,w,(n.same H nq nr).mpr rfl⟩
  · rintro ⟨y,r,lt,w,t⟩
    exact ((n.same H nq (read y r w)).mp t).symm ▸ lt

theorem Names.read (n : Names E P Q k l e N) (H : modelsZF E)
    {d g} (h : Calculation E P k l e d g) :
    ∀ x p, graphValue E g x p → N p x := by
  let Bad := fun x => ∃ p, graphValue E g x p ∧ ¬ N p x
  have db : D E (fun s : Unit → U => Bad (s ())) := by
    unfold Bad
    apply D.ex
    exact (graphC E g (some ()) none).and (n.definable none (some ())).neg
  intro x p v
  by_contra no
  obtain ⟨a,ha⟩ := separate H d Bad db
  obtain ⟨y,hy,mn⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) a
    ⟨x,(ha x).mpr ⟨(h.2.1.1.1 _).mpr ⟨_,v⟩,p,v,no⟩⟩
  obtain ⟨yd,q,w,f⟩ := (ha y).mp hy
  have ok (z r) (l : E z y) (u : graphValue E g z r) : N r z := by
    by_contra fail
    exact mn z l ((ha z).mpr ⟨h.1 _ yd _ l,r,u,fail⟩)
  obtain ⟨t,nt⟩ := (n.dom _).mp (h.2.2 _ _ w).1
  suffices t = y by exact f (this ▸ nt)
  apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
  intro z
  constructor
  · intro lt
    obtain ⟨r,nr⟩ := (n.image z).mp (n.down _ ((n.image _).mpr ⟨_,nt⟩) _ lt)
    obtain ⟨u,s,l,us,eq⟩ := ((h.2.2 _ _ w).2 r ((n.dom _).mpr ⟨_,nr⟩)).mp
      ((n.edge _ _ _ _ nr nt).mp lt)
    exact ((n.same H nr (ok _ _ l us)).mp eq).symm ▸ l
  · intro lt
    obtain ⟨r,vr⟩ := (h.2.1.1.1 z).mp (h.1 _ yd _ lt)
    have nr := ok z r lt vr
    exact (n.edge _ _ _ _ nr nt).mpr (((h.2.2 _ _ w).2 r ((n.dom _).mpr ⟨_,nr⟩)).mpr
      ⟨z,r,lt,vr,(n.same H nr nr).mpr rfl⟩)

theorem Names.evaluate (n : Names E P Q k l e N) (Z : SetTheory.models E Core.ZFC)
    (p x) : Eval E P k l e p x ↔ N p x := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  constructor
  · rintro ⟨hp,d,g,q,h,v,eq⟩
    obtain ⟨y,t⟩ := (n.dom _).mp hp
    exact (n.same H t (n.read H h _ _ v)).mp eq ▸ t
  · intro t
    obtain ⟨a,ha,_⟩ := JointFoundations.FND02.Iteration.successorOf H x
    obtain ⟨d,g,h,s,v⟩ := n.compute Z a
    obtain ⟨q,w⟩ := (h.2.1.1.1 _).mp (s x ((ha _).mpr (.inr rfl)) ((n.image _).mpr ⟨_,t⟩))
    exact ⟨(n.dom _).mpr ⟨_,t⟩,d,g,q,h,w,(n.same H t (v _ _ w)).mpr rfl⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient ChangeBase
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
  {C : BranchLimit.Branch W} {i j : W.I} {h : i ≤ j} {k l e : U}

theorem constantUnique (H : modelsZF E) {f g x : U} (hf : graphOn E f k)
    (hg : graphOn E g k) (a : ∀ t, E t k → graphValue E f t x)
    (b : ∀ t, E t k → graphValue E g t x) : f = g := by
  have inc {r s} (hr : graphOn E r k) (u : ∀ t, E t k → graphValue E r t x)
      (v : ∀ t, E t k → graphValue E s t x) : setIncl E r s := by
    intro z hz
    obtain ⟨t,ht,y,p⟩ := hr.2 _ hz
    obtain rfl := (hr.1.2 _ ht).unique (show graphValue E r t y from ⟨_,hz,p⟩) (u _ ht)
    obtain ⟨w,hw,q⟩ := v t ht
    exact ((pairEquality E H _ _ _ _ _ _ p q).mpr ⟨rfl,rfl⟩).symm ▸ hw
  exact (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    _ _ fun z => ⟨inc hf a b z,inc hg b a z⟩

theorem Active.compute (A : Active C h k l e) (Z : SetTheory.models E Core.ZFC) :
    (∀ y, y ∈ C.S j ↔ ∃ p, Eval E (C.S i) k l e p y) ∧
    (∀ a, ∃ d g, Calculation E (C.S i) k l e d g ∧
      (∀ y, E y a → y ∈ C.S j → E y d) ∧
      ∀ y p, graphValue E g y p → Eval E (C.S i) k l e p y) ∧
    ∀ (x : C.M i) y, ConstantImage E (C.S i) k l e x.val y ↔ (C.j h x).val = y := by
  have H : modelsZF E := fun φ p => Z φ (.inr p)
  obtain ⟨_,N,d,dom,un,im,lt,cn⟩ := A
  let F := fun p x => ∃ f a, kuratowski E f a p ∧ N f a x
  have n : Names E (C.S i) (C.S j) k l e F := by
    constructor
    · intro α p x
      unfold F
      repeat' first | apply pairD | apply d | apply D.ex | apply D.and
    · intro p
      constructor
      · rintro ⟨f,a,t,u⟩
        obtain ⟨x,v⟩ := (dom _ _).mp u
        exact ⟨x,f,a,t,v⟩
      · rintro ⟨x,f,a,t,v⟩
        exact ⟨f,a,t,(dom _ _).mpr ⟨x,v⟩⟩
    · rintro p x y ⟨f,a,t,v⟩ ⟨g,b,u,w⟩
      obtain ⟨rfl,rfl⟩ := pairUnique t u
      exact un _ _ _ _ v w
    · intro y
      rw [im]
      constructor
      · rintro ⟨f,a,v⟩
        obtain ⟨p,t,_⟩ := pairExists E H f a
        exact ⟨p,f,a,t,v⟩
      · rintro ⟨_,f,a,_,v⟩
        exact ⟨f,a,v⟩
    · exact C.trans j
    · rintro p q x y ⟨f,a,t,v⟩ ⟨g,b,u,w⟩
      rw [lt _ _ _ _ _ _ v w]
      constructor
      · exact fun s => ⟨f,a,g,b,t,u,s⟩
      · rintro ⟨_,_,_,_,t',u',s⟩
        obtain ⟨rfl,rfl⟩ := pairUnique t t'
        obtain ⟨rfl,rfl⟩ := pairUnique u u'
        exact s
  simp_rw [n.evaluate Z]
  refine ⟨n.image,n.compute Z,?_⟩
  intro x y
  obtain ⟨f,a,v⟩ := cn x
  obtain ⟨p,t,_⟩ := pairExists E H f k
  unfold ConstantImage
  simp_rw [n.evaluate Z]
  constructor
  · rintro ⟨g,q,s,b,r,w,u,rw'⟩
    obtain ⟨rfl,rfl⟩ := pairUnique s u
    obtain rfl := constantUnique H ((dom _ _).mpr ⟨_,v⟩).2.1
      ((dom _ _).mpr ⟨_,rw'⟩).2.1 a b
    exact un _ _ _ _ v rw'
  · rintro rfl
    exact ⟨f,p,t,a,f,k,t,v⟩

theorem simultaneous (Z : SetTheory.models E Core.ZFC) (W : Clock E)
    (parent : U) (C : ∀ b, Path E W.o parent b → BranchLimit.Branch W)
    {J : U → U → U → U → U → Prop} (d : Uniform E J)
    (c : ∀ b h, Correct (C b h) J b)
    (models : ∀ b h i, modelsZF ((C b h).E i))
    (root : ∀ b h i, (∀ z, ¬ E z (W.num i)) → ∀ x, x ∈ (C b h).S i) :
    ∃ B, (∀ b, E b B ↔ Path E W.o parent b) ∧
      ((∀ b h, (C b h).Bad) → Selected E W.o B J) := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨B,hB⟩ := paths H W.o parent
  refine ⟨B,hB,fun bad => selection Z W.o B J d ?_⟩
  intro b hb
  have h := (hB b).mp hb
  have labels := (branchDescent H (C b h) (models b h)).mp (bad b h)
  obtain ⟨a,⟨r,hr,v⟩,o,l⟩ := interpolate H (C b h) (models b h) (root b h) labels
  obtain ⟨β,hβ,t⟩ := boundRow H (c b h) r hr a v (fun i => ordinalUp H _ i _ (o i)) l
  exact ⟨β,r,hβ,t⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient FiniteClosure
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
  {P : U → U → Set U}

def Domains (E : U → U → Prop) (P : U → U → Set U) :=
  ∀ {α : Type} (b i x : α), D E (fun s => s x ∈ P (s b) (s i))

theorem graphOnD (E : U → U → Prop) {α : Type} (x y : α) :
    D E (fun s => graphOn E (s x) (s y)) :=
  Local.graphOnD (⟨U,inferInstance,E⟩ : Iteration.Stage) x y

theorem rawD (d : Domains E P) {α : Type} (b i k l p : α) :
    D E (fun s => Raw E (P (s b) (s i)) (s k) (s l) (s p)) := by
  unfold Raw
  repeat' first | apply pairD | apply graphOnD | apply d | apply D.mem | apply D.and | apply D.ex

theorem rawLtD (E : U → U → Prop) {α : Type} (e p q : α) :
    D E (fun s => RawLt E (s e) (s p) (s q)) := by
  unfold RawLt Earlier
  repeat' first | apply pairD | apply graphD | apply D.mem | apply iffD
                | apply D.and | apply D.all | apply D.ex

theorem sameD (d : Domains E P) {α : Type} (b i k l e p q : α) :
    D E (fun s => Same E (P (s b) (s i)) (s k) (s l) (s e) (s p) (s q)) := by
  unfold Same
  repeat' first | apply rawD d | apply rawLtD | apply iffD | apply D.all | apply D.imp

theorem calcD (d : Domains E P) {α : Type} (b i k l e t g : α) :
    D E (fun s => Calculation E (P (s b) (s i)) (s k) (s l) (s e) (s t) (s g)) := by
  unfold Calculation Core.transSet setIncl
  repeat' first | apply rawD d | apply rawLtD | apply sameD d | apply graphOnD | apply graphD
                | apply D.mem | apply iffD | apply D.and | apply D.all | apply D.ex | apply D.imp

theorem imageD (d : Domains E P) {α : Type} (b i k l e x y : α) :
    D E (fun s => ConstantImage E (P (s b) (s i)) (s k) (s l) (s e) (s x) (s y)) := by
  unfold ConstantImage Eval
  repeat' first | apply rawD d | apply sameD d | apply calcD d | apply pairD | apply graphD
                | apply D.mem | apply D.and | apply D.all | apply D.ex | apply D.imp

theorem edgeD (d : Domains E P) (cuts supports actions : U) :
    Uniform E (Edge E P cuts supports actions) := by
  intro α b i j x y
  unfold Edge
  repeat' first | apply imageD d | apply graphC | apply graphD | apply eqD | apply orD
                | apply D.neg | apply D.and | apply D.ex

variable {b cuts supports actions parent : U} {C : BranchLimit.Branch W}
theorem edgeCorrect (Z : SetTheory.models E Core.ZFC)
    (pb : Path E W.o parent b) (f : Follows C b cuts supports actions)
    (agree : ∀ i, P b (W.num i) = C.S i)
    {i j} (n : W.Next i j) (x : C.M i) (y) :
    Edge E P cuts supports actions b (W.num i) (W.num j) x.val y ↔
      (C.j (before n).le x).val = y := by
  obtain ⟨t,v,un⟩ := pb.1.1.2 _ (W.val j).property
  unfold Edge
  rw [agree]
  rcases f.2.2 i j n (before n).le t v with ⟨no,_,eq⟩|⟨k,l,e,hk,hl,he,a⟩
  · rw [eq]
    constructor
    · rintro ⟨s,w,h⟩
      obtain rfl := un _ w
      exact (h.resolve_right (by rintro ⟨_,_,u,_,_,p,_⟩; exact no ⟨u,p⟩)).2
    · exact fun h => ⟨_,v,.inl ⟨no,h⟩⟩
  rw [← (a.compute Z).2.2]
  constructor
  · rintro ⟨s,w,h⟩
    obtain rfl := un _ w
    obtain ⟨k',l',e',u,r,t',p⟩ := h.resolve_left (fun g => g.1 ⟨e,(he _).mpr rfl⟩)
    rwa [(hk _).mp u,(hl _).mp r,(he _).mp t'] at p
  · exact fun h => ⟨_,v,.inr ⟨k,l,e,(hk _).mpr rfl,(hl _).mpr rfl,(he _).mpr rfl,h⟩⟩

theorem alongD (d : Domains E P) {G} (e : Uniform E G) (o : U) :
    Uniform E (Along E o P G) := by
  intro α b i j x y
  unfold Along Omega.nextSet
  repeat' first | apply d | apply e | apply onD | apply graphD | apply D.mem | apply eqD
                | apply iffD | apply orD | apply D.and | apply D.all | apply D.ex | apply D.imp

end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit ExtenderTruth.Codes ExtenderTruth.Ambient FiniteClosure
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
  {P : U → U → Set U} {C : BranchLimit.Branch W}
  {b : U} {G : U → U → U → U → U → Prop}

theorem alongCorrect (H : modelsZF E) (agree : ∀ i, P b (W.num i) = C.S i)
    (edge : ∀ i j (n : W.Next i j) (x : C.M i) y,
      G b (W.num i) (W.num j) x.val y ↔ (C.j (before n).le x).val = y) :
    Correct C (Along E W.o P G) b := by
  intro i j l x y
  unfold Along
  rw [agree]
  have up (a c) (n : W.Next a c) : a ≤ c := (before n).le
  have comp (a c) (n : W.Next a c) (ia : i ≤ a) (z : C.M i) (v) :
      G b (W.num a) (W.num c) (C.j ia z).val v ↔
        (C.j (ia.trans (up a c n)) z).val = v := by rw [edge a c n,C.comp]
  constructor
  · rintro ⟨hx,g,hg,vi,vj,step⟩
    let z : C.M i := ⟨x,hx⟩
    let R := MoveFrom C (W.num i) x
    let T := fun t => E (W.num i) t → ∀ u, graphValue E g t u → R t u
    have d : D E (fun s : Unit → U => T (s ())) := by
      unfold T
      apply D.imp ((D.mem E true false).sub (fun a => if a then .inr (W.num i) else .inl ()))
      apply D.all
      exact (graphC E g (some ()) none).imp (moveFromD C _ _ (some ()) none)
    have read (a) (ia : i ≤ a) (ih : T (W.num a)) (u) (v : graphValue E g (W.num a) u) :
        u = (C.j ia z).val := by
      rcases ia.eq_or_lt with rfl|lt
      · rw [C.refl]
        exact (hg.1.2 _ (W.val _).property).unique v vi
      · exact (C.mapDef ia z _).mp (ih ((W.lt _ _).mp lt) u v)
    have all := clockInd H W T d (fun _ hz h => (hz _ h).elim) (by
      intro a c n ih lt u vu
      have ia : i ≤ a := by
        rcases (n _).mp lt with h|h
        · exact ((W.lt _ _).mpr h).le
        · exact (W.inject h).le
      obtain ⟨w,hw⟩ := (hg.1.1 _).mp (W.val a).property
      have s := step _ _ _ _ hw vu n ((n _).mp lt |>.symm)
      rw [read a ia ih _ hw] at s
      exact (C.mapDef (ia.trans (up a c n)) z u).mpr ((comp _ _ n ia z u).mp s).symm)
    exact ⟨z,rfl,(read j l (all j) _ vj).symm⟩
  · rintro ⟨z,rfl,rfl⟩
    let R := fun t u => (E t (W.num i) ∧ u = z.val) ∨
      (¬ E t (W.num i) ∧ MoveFrom C (W.num i) z.val t u)
    have d : Def₂ E R := by
      intro α t u
      exact orD ((memC E t _).and (Local.eqC (S := (⟨U,inferInstance,E⟩ : Iteration.Stage)) E u _))
        ((memC E t _).neg.and (moveFromD C _ _ t u))
    have eval (a) (ia : i ≤ a) (u) : R (W.num a) u ↔ u = (C.j ia z).val := by
      have no : ¬ E (W.num a) (W.num i) := fun p => not_lt_of_ge ia ((W.lt _ _).mpr p)
      unfold R
      simp only [no,false_and,not_false_eq_true,true_and,false_or]
      exact C.mapDef ia z u
    obtain ⟨g,hg,v⟩ := restriction H (S := R) d W.o (by
      intro t ht
      obtain ⟨a,rfl⟩ := W.cover ht
      rcases lt_or_ge a i with lt|ia
      · unfold R
        simp only [(W.lt _ _).mp lt,true_and,not_true_eq_false,false_and,or_false]
        exact ⟨_,rfl,fun _ => id⟩
      · exact ⟨_,(eval _ ia _).mpr rfl,fun _ => (eval _ ia _).mp⟩)
    have val (a) (ia : i ≤ a) (u) :
        graphValue E g (W.num a) u ↔ u = (C.j ia z).val := by
      rw [v,eval a ia,and_iff_right (W.val a).property]
    refine ⟨z.property,g,hg,(val _ le_rfl _).mpr (by rw [C.refl]),(val j l _).mpr rfl,?_⟩
    intro a c u w hu hw n le
    obtain ⟨a,rfl⟩ := W.cover ((hg.1.1 _).mpr ⟨_,hu⟩)
    obtain ⟨c,rfl⟩ := W.cover ((hg.1.1 _).mpr ⟨_,hw⟩)
    have ia := le.elim (fun e => (W.inject e).le) (fun h => ((W.lt _ _).mpr h).le)
    rw [(val a ia u).mp hu]
    exact (comp a c n ia z w).mpr ((val c (ia.trans (up a c n)) _).mp hw).symm

theorem withDomains (Z : SetTheory.models E Core.ZFC) (W : Clock E)
    (parent cuts supports actions : U)
    (C : ∀ b, Path E W.o parent b → BranchLimit.Branch W)
    (f : ∀ b h, Follows (C b h) b cuts supports actions)
    (d : Domains E P) (agree : ∀ b h i, P b (W.num i) = (C b h).S i) :
    ∃ J, Uniform E J ∧ (∀ b h, Correct (C b h) J b) ∧
      (∀ b h i j (_ : i ≤ j) a, ∃ s g, (∀ x, E x s ↔ E x a ∧ x ∈ (C b h).S i) ∧
        graphOn E g s ∧ ∀ x y, graphValue E g x y ↔ E x s ∧ J b (W.num i) (W.num j) x y) ∧
      ∃ B, (∀ b, E b B ↔ Path E W.o parent b) ∧
        ((∀ b h, (C b h).Bad) → Selected E W.o B J) := by
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  let J := Along E W.o P (Edge E P cuts supports actions)
  have u : Uniform E J := alongD d (edgeD d cuts supports actions) W.o
  have c (b h) : Correct (C b h) J b :=
    alongCorrect H (agree b h) (fun _ _ => edgeCorrect Z h (f b h) (agree b h))
  exact ⟨J,u,c,fun b h => segment H u (c b h),
    simultaneous Z W parent C u c (fun b h => (f b h).1) (fun b h => (f b h).2.1)⟩
end PC2D1.FND06.BranchTables.Internal

namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit
universe u

theorem indexed : indexedExpected.{u} := by
  intro U inst E Z W parent cuts supports actions M p d C agree f
  let P := fun b i => {x | ∃ n, graphValue E b i n ∧ D01_09b1.Internal.InStage p n x}
  have dp : Domains E P := by
    intro α b i x
    change D E (fun s => ∃ n, graphValue E (s b) (s i) n ∧ D01_09b1.Internal.InStage p n (s x))
    apply D.ex
    exact (graphD E (some b) (some i) none).and (d.dom none (some x))
  refine withDomains Z W parent cuts supports actions C f dp ?_
  intro b h i
  ext x
  constructor
  · rintro ⟨n,v,t⟩
    exact (agree b h i n v x).mpr t
  intro t
  obtain ⟨n,v⟩ := (h.1.1.1 _).mp (W.val i).property
  exact ⟨n,v,(agree b h i n v x).mp t⟩

/-- The formula for transport uses the same three lists on every path.
The history calculation recovers the domains needed to read each edge. -/
theorem computesLinks : ∃ φ, ComputesLinks.{u} φ := by
  obtain ⟨φ,hφ⟩ := (historyFormulas.{u}).2
  refine ⟨φ,?_⟩
  intro U inst E Z W C parent b cuts supports actions path it
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  have evaluation : EvaluationLaw E := by
    intro P Q k l e N n
    exact n.evaluate Z
  have recovered := historyRecovery Z evaluation C parent b cuts supports actions path it
  have correct : Correct C
      (Along E W.o (Recovered E W.o cuts supports actions)
        (Edge E (Recovered E W.o cuts supports actions) cuts supports actions)) b :=
    alongCorrect H recovered (fun _ _ => edgeCorrect Z path it.basic recovered)
  intro i j l x y
  exact (hφ E H W cuts supports actions b (W.num i) (W.num j) x y).trans
    (correct i j l x y)

theorem tables : expected.{u} :=
  assemble computesLinks interpolate

end PC2D1.FND06.BranchTables.Internal
