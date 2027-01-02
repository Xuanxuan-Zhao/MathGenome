import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForestGames

namespace PC2D1.FND06.D02_09
open ForestLabels Set

variable {d n : ℕ}

private theorem baseAcyclic (d : ℕ) : Acyclic (graph d) := by
  intro k hk f per adj
  by_contra! nr
  have h : ∀ i, ∃ j, step j (f i).val = (f (i+1)).val := adj
  choose g hg using h
  have diff (i : ℕ) : g i ≠ g (i+1) := by
    intro e
    apply nr i
    apply Subtype.ext
    rw [← hg (i+1), ← hg i, e, twice]
  have path (l i : ℕ) : ∃ w : Letters d, Reduced (g i :: w) ∧
      walk (f i).val (g i :: w) = (f (i+(l+1))).val := by
    induction l generalizing i with
    | zero => exact ⟨[], by simp [Reduced], hg i⟩
    | succ l ih =>
      obtain ⟨w,r,e⟩ := ih (i+1)
      refine ⟨g (i+1)::w, List.isChain_cons_cons.mpr ⟨diff i,r⟩, ?_⟩
      rw [wc, hg, e, show i+1+(l+1) = i+(l+1+1) by omega]
  obtain ⟨w,r,e⟩ := path (k-1) 0
  rw [Nat.sub_add_cancel hk, per] at e
  exact (f 0).property ⟨_, List.cons_ne_nil _ _,r,e⟩

private abbrev Branch (n d : ℕ) := Fin (n-d) × List (Fin (n-1))
private abbrev Node (n d : ℕ) := Option (Branch n d)
private abbrev V (n d : ℕ) := free d × Node n d
private def parent : Branch n d → Node n d
  | (_,[]) => none
  | (a,_::w) => some (a,w)
private def depth : Node n d → ℕ
  | none => 0
  | some (_,w) => w.length+1

private theorem height (b : Branch n d) :
    depth (some b) = depth (parent b) + 1 := by
  rcases b with ⟨a,_|⟨j,w⟩⟩ <;> rfl

private def down (u v : Node n d) := ∃ b, u = parent b ∧ v = some b
private def edges (n d : ℕ) : Set (V n d × V n d) :=
  {p | (p.1.2 = none ∧ p.2.2 = none ∧ (p.1.1,p.2.1) ∈ graph d) ∨
    (p.1.1 = p.2.1 ∧ (down p.1.2 p.2.2 ∨ down p.2.2 p.1.2))}

private theorem flipEdge (sym : ∀ x y, (x,y) ∈ graph d → (y,x) ∈ graph d)
    (x y : V n d) (h : (x,y) ∈ edges n d) : (y,x) ∈ edges n d := by
  rcases h with ⟨a,b,h⟩|⟨e,h⟩
  · exact .inl ⟨b,a,sym _ _ h⟩
  · exact .inr ⟨e.symm,h.symm⟩

private theorem lower {x y : V n d} {b : Branch n d} (hx : x.2 = some b)
    (h : (x,y) ∈ edges n d) (le : depth y.2 ≤ depth x.2) :
    y = (x.1,parent b) := by
  rcases h with ⟨a,_⟩|⟨e,⟨c,u,v⟩|⟨c,u,v⟩⟩
  · simp [hx] at a
  · rw [u,v,height] at le
    omega
  · rw [hx] at v
    exact Prod.ext e.symm (by rw [Option.some.inj v]; exact u)

private theorem acyclic (sym : ∀ x y, (x,y) ∈ graph d → (y,x) ∈ graph d) :
    Acyclic (edges n d) := by
  intro k hk f per adj
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.range k) (fun j => depth (f j).2)
    ⟨0,Finset.mem_range.mpr hk⟩
  have bound (j : ℕ) : depth (f j).2 ≤ depth (f i).2 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases e : j < k
      · exact hi j (Finset.mem_range.mpr e)
      · rw [← show f (j-k) = f j by simpa [Nat.sub_add_cancel (Nat.le_of_not_lt e)] using
            (per (j-k)).symm]
        exact ih (j-k) (by omega)
  cases e : (f i).2 with
  | some b =>
    let t := i+k-1
    have he : (f (t+1)).2 = some b := by rw [show t+1=i+k by unfold t; omega, per,e]
    have hm (j) : depth (f j).2 ≤ depth (f (t+1)).2 := by
      rw [show t+1=i+k by unfold t; omega,per]
      exact bound j
    exact ⟨t,(lower he (flipEdge sym _ _ (adj t)) (hm t)).trans
      (lower he (adj (t+1)) (hm (t+2))).symm⟩
  | none =>
    have root (j) : (f j).2 = none := by
      have h := bound j
      rw [e] at h
      cases a : (f j).2 with
      | none => rfl
      | some b => simp [a,depth] at h
    have h (j) : ((f j).1,(f (j+1)).1) ∈ graph d := by
      have r := adj j
      simpa [edges,root,down] using r
    obtain ⟨j,hj⟩ := baseAcyclic d k hk (fun j => (f j).1) (by simp [per]) h
    exact ⟨j,Prod.ext hj ((root j).trans (root _).symm)⟩

private theorem degree (hd : 1 ≤ d) (hn : d ≤ n) (x : V n d) :
    (Spaces.sectionAt (edges n d) x).Finite ∧
    (Spaces.sectionAt (edges n d) x).ncard = n := by
  rcases x with ⟨x,_|⟨a,w⟩⟩
  · let f : free d → V n d := fun y => (y,none)
    let g : Fin (n-d) → V n d := fun i => (x,some (i,[]))
    let S := Spaces.sectionAt (graph d) x
    have h : S.Finite ∧ S.ncard = d := (forest d hd).2.2.2.2.2.1 x
    have e : Spaces.sectionAt (edges n d) (x,none) = f '' S ∪ range g := by
      ext ⟨y,v⟩
      constructor
      · rintro (⟨_,r,hy⟩|⟨r,⟨⟨i,_|⟨j,t⟩⟩,p,q⟩|⟨b,_,q⟩⟩)
        · exact .inl ⟨y,hy,Prod.ext rfl r.symm⟩
        · exact .inr ⟨i,Prod.ext r q.symm⟩
        · contradiction
        · contradiction
      · rintro (⟨z,hz,hz'⟩|⟨i,hi⟩)
        · change (f z) = (y,v) at hz'
          rw [← hz']
          exact .inl ⟨rfl,rfl,hz⟩
        · rw [← hi]
          exact .inr ⟨rfl,.inl ⟨(i,[]),rfl,rfl⟩⟩
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have hg : Function.Injective g := by intro i j e; simpa [g] using e
    have dis : Disjoint (f '' S) (range g) := by
      rw [disjoint_left]
      rintro _ ⟨y,_,rfl⟩ ⟨i,hi⟩
      simp [f,g] at hi
    rw [e, ncard_union_eq dis (h.1.image f) (finite_range g), hf.injOn.ncard_image,
      h.2,ncard_range_of_injective hg]
    exact ⟨(h.1.image f).union (finite_range g), by simp; omega⟩
  · let p : V n d := (x,parent (a,w))
    let g : Fin (n-1) → V n d := fun j => (x,some (a,j::w))
    have e : Spaces.sectionAt (edges n d) (x,some (a,w)) = insert p (range g) := by
      ext ⟨y,v⟩
      constructor
      · rintro (⟨r,_⟩|⟨r,⟨⟨i,_|⟨j,t⟩⟩,u,q⟩|⟨b,u,q⟩⟩)
        · contradiction
        · contradiction
        · change some (a,w) = some (i,t) at u
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
          exact .inr ⟨j,Prod.ext r q.symm⟩
        · change some (a,w) = some b at q
          subst_vars
          exact .inl (Prod.ext r.symm (congrArg parent (Option.some.inj q).symm))
      · rintro (h|⟨j,h⟩)
        · change (y,v) = p at h
          rw [h]
          exact .inr ⟨rfl,.inr ⟨(a,w),rfl,rfl⟩⟩
        · rw [← h]
          exact .inr ⟨rfl,.inl ⟨(a,j::w),rfl,rfl⟩⟩
    have hg : Function.Injective g := by intro i j e; simpa [g] using e
    have hp : p ∉ range g := by
      rintro ⟨i,h⟩
      have eq := congrArg (fun v : V n d => depth v.2) h
      change depth (some (a,i::w)) = depth (parent (a,w)) at eq
      rw [height] at eq
      change depth (some (a,w)) + 1 = _ at eq
      rw [height] at eq
      omega
    rw [e,ncard_insert_of_notMem hp (finite_range g),ncard_range_of_injective hg]
    exact ⟨(finite_range g).insert p, by simp; omega⟩

local instance nodeSpace : MeasurableSpace (Node n d) := ⊤
local instance nodeDiscrete : DiscreteMeasurableSpace (Node n d) := ⟨fun _ => trivial⟩

private theorem borelEdges (hd : 1 ≤ d) : MeasurableSet (edges n d) := by
  have := (mf d).standardBorel
  let R : Set (Node n d × Node n d) := {p | down p.1 p.2 ∨ down p.2 p.1}
  have hR : MeasurableSet R := MeasurableSet.of_discrete
  have m₁ : Measurable (fun z : V n d × V n d => z.1.1) := measurable_fst.comp measurable_fst
  have m₂ : Measurable (fun z : V n d × V n d => z.2.1) := measurable_fst.comp measurable_snd
  have m₃ : Measurable (fun z : V n d × V n d => z.1.2) := measurable_snd.comp measurable_fst
  have m₄ : Measurable (fun z : V n d × V n d => z.2.2) := measurable_snd.comp measurable_snd
  exact ((measurableSet_eq_fun m₃ (measurable_const (a := none))).inter
    ((measurableSet_eq_fun m₄ (measurable_const (a := none))).inter
      ((m₁.prodMk m₂) (forest d hd).2.1))).union
        ((measurableSet_eq_fun m₁ m₂).inter ((m₃.prodMk m₄) hR))

private theorem upper (hd : 1 ≤ d) : Colorable (edges n d) (d+1) := by
  obtain ⟨c,mc,hc⟩ := (forest d hd).2.2.2.2.2.2.2
  let alt : Fin (d+1) → Fin (d+1) := fun i =>
    if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have dif (i) : i ≠ alt i := by
    intro h
    have e := congrArg Fin.val h
    unfold alt at e
    split at e
    · change i.val = 1 at e; omega
    · change i.val = 0 at e; omega
  let col : Fin (d+1) × Node n d → Fin (d+1) := fun p =>
    if depth p.2 % 2 = 0 then p.1 else alt p.1
  have sep (i) (u v : Node n d) (h : down u v) : col (i,u) ≠ col (i,v) := by
    obtain ⟨b,rfl,rfl⟩ := h
    simp only [col,height]
    split <;> split <;> first | exact dif i | exact (dif i).symm | omega
  refine ⟨fun x => col (c x.1,x.2),
    (measurable_of_countable col).comp ((mc.comp measurable_fst).prodMk measurable_snd), ?_⟩
  intro x y h
  rcases h with ⟨a,b,r⟩|⟨e,h⟩
  · change x.2 = none at a
    change y.2 = none at b
    simpa [col,a,b,depth] using hc x.1 y.1 r
  · change x.1 = y.1 at e
    change col (c x.1,x.2) ≠ col (c y.1,y.2)
    rw [e]
    exact h.elim (sep _ _ _) (fun t => (sep _ _ _ t).symm)

private theorem lowerBound (hd : 1 ≤ d) (r : ℕ) (hr : r < d+1) :
    ¬ Colorable (edges n d) r := by
  rintro ⟨c,mc,hc⟩
  let f : free d → V n d := fun x => (x,none)
  have m : Measurable f := measurable_id.prodMk measurable_const
  have le : r ≤ d := by omega
  have p : Proper (fun x => Fin.castLE le (c (f x))) :=
    ⟨(measurable_of_countable (Fin.castLE le)).comp (mc.comp m),
      fun x y h e => hc (f x) (f y) (.inl ⟨rfl,rfl,h⟩) (Fin.castLE_injective le e)⟩
  obtain ⟨g,hg,_⟩ := extension d hd _ p
  exact ForestGames.noLabel d hd g hg

theorem realize : Expected.realize := by
  intro n m hn hm hmn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hd : 1 ≤ d := by omega
  have := (mf d).standardBorel
  have sym := (forest d hd).2.2.2.1
  refine ⟨V n d, inferInstance, inferInstance, edges n d, borelEdges hd, ?_,
    flipEdge sym, degree hd (by omega), acyclic sym, upper hd, lowerBound hd⟩
  intro x h
  rcases h with ⟨_,_,e⟩|⟨_,h⟩
  · exact (forest d hd).2.2.1 x.1 e
  · obtain ⟨b,u,v⟩ : down x.2 x.2 := h.elim id id
    have eq := congrArg depth (v.symm.trans u)
    rw [height] at eq
    omega

end PC2D1.FND06.D02_09
