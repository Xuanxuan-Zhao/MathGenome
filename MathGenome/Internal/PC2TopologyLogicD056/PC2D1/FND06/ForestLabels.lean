import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForestLabels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteColors
namespace PC2D1.FND06.ForestLabels
open Set
variable {d : ℕ} {x y : Shift d} {w : Letters d}

@[simp] theorem twice (i : Fin d) (x : Shift d) : step i (step i x) = x := by
  funext u
  change x (toggle i (toggle i u)) = x u
  congr 1
  rcases u with ⟨_|⟨j,t⟩,h⟩
  · simp [toggle]
  by_cases e : i = j
  · subst j
    cases t with
    | nil => simp [toggle]
    | cons k t => simp [toggle, (List.isChain_cons_cons.mp h).1]
  · simp [toggle,e]

@[simp] theorem wn (x : Shift d) : walk x [] = x := rfl
@[simp] theorem wc (x : Shift d) (i : Fin d) (w) :
    walk x (i::w) = walk (step i x) w := rfl
@[simp] theorem wa (x : Shift d) (u v) :
    walk x (u ++ v) = walk (walk x u) v := List.foldl_append
@[simp] theorem wr (x : Shift d) (u) : walk (walk x u) u.reverse = x := by
  induction u generalizing x <;> simp_all

theorem ms (i : Fin d) : Measurable (step i) :=
  Measurable.of_eval fun u => measurable_pi_apply (toggle i u)
theorem mw (w : Letters d) : Measurable (fun x => walk x w) := by
  induction w with
  | nil => exact measurable_id
  | cons i w ih => exact ih.comp (ms i)


private theorem back (i : Fin d) (hx : x ∈ free d) (r : Reduced w)
    (h : walk x w = step i x) : w = [i] := by
  by_cases e : w.getLast? = some i
  · have hn : w ≠ [] := by rintro rfl; simp at e
    have E := List.dropLast_append_getLast hn
    rw [Option.some.inj ((List.getLast?_eq_some_getLast hn).symm.trans e)] at E
    have t : walk x w.dropLast = x := by
      have hh := congrArg (step i) h
      rw [← E] at hh
      simpa using hh
    have z : w.dropLast = [] := by
      by_contra hn
      exact hx ⟨_,hn,List.IsChain.dropLast r,t⟩
    rw [← E,z]
    rfl
  · exfalso
    refine hx ⟨w ++ [i], by simp, List.isChain_append.mpr ⟨r, by simp, ?_⟩, by simp [h]⟩
    simpa [Option.mem_def, Ne] using fun a (ha : w.getLast? = some a) (he : a = i) =>
      e (he ▸ ha)

theorem stable (i : Fin d) (hx : x ∈ free d) : step i x ∈ free d := by
  rintro ⟨_|⟨j,t⟩,hn,r,h⟩
  · exact hn rfl
  by_cases e : i = j
  · subst j
    simp only [wc,twice] at h
    have E := back i hx (List.IsChain.tail r) h
    change t = [i] at E
    subst t
    simp [Reduced] at r
  · have E := back i hx (w := i::j::t) (List.isChain_cons_cons.mpr ⟨e,r⟩) h
    simp at E

section
variable {A B : Type} [MeasurableSpace A] {P Q : A → Prop}
private theorem exM [Countable B] {R : A → B → Prop}
    (h : ∀ b, MeasurableSet {x | R x b}) : MeasurableSet {x | ∃ b, R x b} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h
private theorem andM (h : MeasurableSet {x | P x}) (g : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ∧ Q x} := h.inter g
private theorem notM (h : MeasurableSet {x | P x}) : MeasurableSet {x | ¬ P x} := h.compl
private theorem constM {p : Prop} : MeasurableSet {_x : A | p} := by
  by_cases e : p <;> simp [e]
end

theorem mc (w : Letters d) : MeasurableSet {x | Closed x w} :=
  andM constM (andM constM (measurableSet_eq_fun (mw w) measurable_id))
theorem mf (d : ℕ) : MeasurableSet (free d) := notM (exM mc)

theorem forest : Expected.forest := by
  intro d _
  have := (mf d).standardBorel
  have g : MeasurableSet (graph d) := by
    apply exM
    intro i
    exact measurableSet_eq_fun ((ms i).comp (measurable_subtype_coe.comp measurable_fst))
      (measurable_subtype_coe.comp measurable_snd)
  have l : ∀ x, (x,x) ∉ graph d := by
    rintro x ⟨i,h⟩
    exact x.property ⟨[i],by simp,by simp [Reduced],h⟩
  have s : ∀ x y, (x,y) ∈ graph d → (y,x) ∈ graph d := by
    rintro x y ⟨i,h⟩
    change step i x.val = y.val at h
    exact ⟨i,by change step i y.val = x.val; rw [← h,twice]⟩
  have n : ∀ x, (Spaces.sectionAt (graph d) x).Finite ∧
      (Spaces.sectionAt (graph d) x).ncard = d := by
    intro x
    let f : Fin d → free d := fun i => ⟨step i x.val,stable i x.property⟩
    have e : Spaces.sectionAt (graph d) x = range f := by
      ext y
      exact ⟨fun ⟨i,h⟩ => ⟨i,Subtype.ext h⟩, fun ⟨i,h⟩ => ⟨i,congrArg Subtype.val h⟩⟩
    rw [e]
    have inj : Function.Injective f := by
      intro i j h
      have a := back j x.property (w := [i]) (by simp [Reduced]) (congrArg Subtype.val h)
      simpa using a
    exact ⟨finite_range _, by simp [ncard_range_of_injective inj]⟩
  exact ⟨mf d,g,l,s,fun x i => stable i x.property,n,
    fun x w h r e => x.property ⟨w,h,r,e⟩,
    FiniteColors.coloring _ d g l s fun x => ⟨(n x).1,(n x).2.le⟩⟩


private def conflict (w : Letters d) : Set (Shift d × Shift d) :=
  {p | p.1 ≠ p.2 ∧ ∃ a b : {v // v ∈ w.inits}, walk p.1 a.val = walk p.2 b.val}

private theorem colors (w : Letters d) :
    ∃ f : Shift d → ℕ, Measurable f ∧ ∀ x y, (x,y) ∈ conflict w → f x ≠ f y := by
  classical
  let A := {v // v ∈ w.inits}
  let : Fintype A := (w.inits.finite_toSet).fintype
  have m : MeasurableSet (conflict w) := by
    apply andM (notM (measurableSet_eq_fun measurable_fst measurable_snd))
    apply exM
    intro a
    apply exM
    intro b
    exact measurableSet_eq_fun ((mw a.val).comp measurable_fst) ((mw b.val).comp measurable_snd)
  have n (x : Shift d) : (Spaces.sectionAt (conflict w) x).Finite ∧
      (Spaces.sectionAt (conflict w) x).ncard ≤ Nat.card (A × A) := by
    let f : A × A → Shift d := fun p => walk (walk x p.1.val) p.2.val.reverse
    have sub : Spaces.sectionAt (conflict w) x ⊆ range f := by
      rintro y ⟨_,a,b,h⟩
      change walk x a.val = walk y b.val at h
      exact ⟨(a,b),by change walk (walk x a.val) b.val.reverse = y; rw [h,wr]⟩
    exact ⟨(finite_range f).subset sub,(ncard_le_ncard sub).trans (by rw [← image_univ, ← ncard_univ]; exact ncard_image_le)⟩
  obtain ⟨f,h,g⟩ := FiniteColors.coloring _ _ m (fun _ e => e.1 rfl)
    (fun _ _ ⟨e,a,b,t⟩ => ⟨Ne.symm e,b,a,t.symm⟩) n
  exact ⟨fun x => (f x).val, (measurable_of_countable Fin.val).comp h,
    fun x y e t => g x y e (Fin.ext t)⟩

private theorem simplePath (h : Shortest x w)
    (a b : Letters d) (i j : Fin d) (u v : Letters d)
    (e : w = a ++ i::u) (f : w = b ++ j::v)
    (g : walk x a = walk x b) : a = b := by
  have aux (p t q : Letters d) (k : Fin d) (hw : w = p ++ t ++ k::q)
      (ht : walk x p = walk x (p ++ t)) : t = [] := by
    by_contra hn
    have r : Reduced t := by
      have hr := h.1.2.1
      rw [hw] at hr
      exact (List.isChain_append.mp (List.isChain_append.mp hr).1).2.1
    have le := h.2 p t ⟨hn,r,by simpa using ht.symm⟩
    simp [hw] at le
    omega
  rcases List.append_eq_append_iff.mp (e.symm.trans f) with ⟨t,rfl,_⟩ | ⟨t,rfl,_⟩
  · rw [aux a t v j f g,List.append_nil]
  · rw [aux b t u i e g.symm,List.append_nil]


private theorem allM {A B : Type} [MeasurableSpace A] [Countable B] {R : A → B → Prop}
    (h : ∀ b, MeasurableSet {x | R x b}) : MeasurableSet {x | ∀ b, R x b} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

private theorem impM {A : Type} [MeasurableSpace A] {P Q : A → Prop}
    (h : MeasurableSet {x | P x}) (g : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact h.compl.union g

private theorem best {A : Type} (P : A → Prop) (f : A → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have t : ∃ n, ∃ a, P a ∧ f a = n := h.elim (fun a ha => ⟨f a,a,ha,rfl⟩)
  obtain ⟨a,ha,e⟩ := Nat.find_spec t
  exact ⟨a,ha,fun b hb => e.le.trans (Nat.find_min' t ⟨b,hb,rfl⟩)⟩

open Encodable in
theorem selectCycles (d : ℕ) : ∃ S : Letters d → Set (Shift d), Selection S := by
  classical
  choose F mF pF using (colors (d := d))
  let S := fun w : Letters d => {x : Shift d | Closed x w ∧
    (∀ u v, Closed (walk x u) v → w.length ≤ v.length ∧
      (w.length = v.length → encode w ≤ encode v)) ∧
    ∀ u, Closed (walk x u) w → F w x ≤ F w (walk x u)}
  refine ⟨S,?_,?_,?_,?_⟩
  · intro w
    apply andM (mc w)
    apply andM
    · exact allM fun u => allM fun v => impM ((mc v).preimage (mw u)) constM
    · exact allM fun u => impM ((mc w).preimage (mw u))
        (measurableSet_le (mF w) ((mF w).comp (mw u)))
  · intro w x h
    have sh : Shortest x w := ⟨h.1,fun u v e => (h.2.1 u v e).1⟩
    exact ⟨sh,simplePath sh⟩
  · rintro w x v y z hx hy ⟨i,a,b,e,g⟩ ⟨j,p,q,f,h⟩
    have xy : walk x (a ++ p.reverse) = y := by rw [wa,g,← h,wr]
    have yx : walk y (p ++ a.reverse) = x := by rw [wa,h,← g,wr]
    have l := hx.2.1 _ v (xy.symm ▸ hy.1 : Closed (walk x (a ++ p.reverse)) v)
    have r := hy.2.1 _ w (yx.symm ▸ hx.1 : Closed (walk y (p ++ a.reverse)) w)
    have eq := le_antisymm l.1 r.1
    have ew : w = v := encode_injective (le_antisymm (l.2 eq) (r.2 eq.symm))
    cases ew
    refine ⟨?_,rfl⟩
    by_contra ne
    have L := hx.2.2 (a ++ p.reverse) (by rw [xy]; exact hy.1)
    have R := hy.2.2 (p ++ a.reverse) (by rw [yx]; exact hx.1)
    rw [xy] at L
    rw [yx] at R
    exact pF w x y ⟨ne,⟨a,(List.mem_inits _ _).mpr ⟨_,e.symm⟩⟩,
      ⟨p,(List.mem_inits _ _).mpr ⟨_,f.symm⟩⟩,g.trans h.symm⟩ (le_antisymm L R)
  · intro x hx
    let P := fun w : Letters d => ∃ u, Closed (walk x u) w
    have h : ∃ w, P w := by
      obtain ⟨w,hw⟩ := not_not.mp hx
      exact ⟨w,[],hw⟩
    obtain ⟨b,hb,lb⟩ := best P List.length h
    obtain ⟨w,⟨hw,ew⟩,lw⟩ := best (fun v => P v ∧ b.length = v.length) encode ⟨b,hb,rfl⟩
    obtain ⟨a,ha,la⟩ := best (fun u => Closed (walk x u) w) (fun u => F w (walk x u)) hw
    refine ⟨a,walk x a,w,⟨ha,?_,?_⟩,?_⟩
    · intro u v hv
      have pv : P v := ⟨a ++ u,by rw [wa]; exact hv⟩
      exact ⟨ew ▸ lb v pv,fun e => lw v ⟨pv,ew.trans e⟩⟩
    · intro u hu
      simpa only [wa] using la (a ++ u) (by rw [wa]; exact hu)
    · cases w with
      | nil => exact (ha.1 rfl).elim
      | cons i w => exact ⟨i,[],w,rfl,rfl⟩

variable {S : Letters d → Set (Shift d)} {i j : Fin d}
private def Out (S : Letters d → Set (Shift d)) (y : Shift d) (i : Fin d) :=
  ∃ x w, x ∈ S w ∧ EdgeAt x w y i

private theorem marked_iff : Marked S y ↔ ∃ i, Out S y i :=
  ⟨fun ⟨x,w,h,i,e⟩ => ⟨i,x,w,h,e⟩,fun ⟨i,x,w,h,e⟩ => ⟨x,w,h,i,e⟩⟩

private theorem uniqueOut (s : Selection S) (h : Out S y i) (g : Out S y j) : i = j := by
  obtain ⟨x,w,hx,e⟩ := h
  obtain ⟨z,v,hz,f⟩ := g
  obtain ⟨rfl,rfl⟩ := s.2.2.1 w x v z y hx hz ⟨i,e⟩ ⟨j,f⟩
  obtain ⟨a,b,ea,ga⟩ := e
  obtain ⟨p,q,ep,gp⟩ := f
  have E := (s.2.1 w x hx).2 a p i j b q ea ep (ga.trans gp.symm)
  subst p
  exact (List.cons.inj (List.append_cancel_left (ea.symm.trans ep))).1

private theorem nextOut (s : Selection S) (h : Out S y i) (ne : y ≠ step i y) :
    ∃ j, Out S (step i y) j ∧ j ≠ i := by
  obtain ⟨x,w,hx,a,b,e,rfl⟩ := h
  have sh := (s.2.1 w x hx).1
  have r := sh.1.2.1
  have cl := sh.1.2.2
  rw [e] at r cl
  cases b with
  | cons j t =>
    exact ⟨j,⟨x,w,hx,a ++ [i],t,by simp [e],by simp⟩,
      Ne.symm (List.isChain_cons_cons.mp (List.isChain_append.mp r).2.1).1⟩
  | nil =>
    simp only [wa,wc,wn] at cl
    cases a with
    | nil => exact (ne cl.symm).elim
    | cons j t =>
      refine ⟨j,⟨x,w,hx,[],t ++ [i],e,cl.symm⟩,?_⟩
      rintro rfl
      have nt : t ≠ [] := by
        rintro rfl
        simp [Reduced] at r
      have rt : Reduced t := List.IsChain.tail (List.isChain_append.mp r).1
      have ht : walk (walk x [j]) t = walk x [j] := by
        simpa using congrArg (step j) cl
      have le := sh.2 [j] t ⟨nt,rt,ht⟩
      simp [e] at le

private theorem mo (s : Selection S) (i : Fin d) : MeasurableSet {y | Out S y i} := by
  have E : {y | Out S y i} =
      {y | ∃ w a b : Letters d, w = a ++ i :: b ∧ walk y a.reverse ∈ S w} := by
    ext y
    constructor
    · rintro ⟨x,w,h,a,b,e,rfl⟩
      exact ⟨w,a,b,e,by rwa [wr]⟩
    · rintro ⟨w,a,b,e,h⟩
      exact ⟨_,w,h,a,b,e,by simpa using wr y a.reverse⟩
  rw [E]
  exact exM fun w => exM fun a => exM fun _ => andM constM ((s.1 w).preimage (mw a.reverse))

private theorem mm (s : Selection S) : MeasurableSet {y | Marked S y} := by
  simp only [marked_iff]
  exact exM (mo s)

private theorem mn (s : Selection S) (n : ℕ) : MeasurableSet {y | Near S y n} :=
  exM fun a => andM constM ((mm s).preimage (mw a))

private theorem reachable (s : Selection S) (h : y ∉ free d) : ∃ n, Near S y n := by
  obtain ⟨a,ha⟩ := s.2.2.2 y h
  exact ⟨a.length,a,le_rfl,ha⟩

private theorem noZero (h : ¬ Marked S y) : ¬ Near S y 0 := by
  rintro ⟨_|⟨i,t⟩,l,g⟩
  · exact h g
  · simp at l


private theorem orient (s : Selection S) (hd : 1 ≤ d) :
    ∃ c : Shift d → Fin d, Measurable c ∧ Orients S c := by
  classical
  let z : Fin d := ⟨0,hd⟩
  have : Nonempty (Fin d) := ⟨z⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Fin d)
  let P := fun (n : ℕ) (y : Shift d) =>
    (∀ j, Out S y j → f n = j) ∧
    (y ∉ free d → ¬ Marked S y → ∀ k, Near S y (k+1) → Near S (step (f n) y) k)
  have m (n) : MeasurableSet {y | P n y} := by
    apply andM
    · exact allM fun j => impM (mo s j) constM
    · exact impM (mf d).compl (impM (mm s).compl (allM fun k =>
        impM (mn s (k+1)) ((mn s k).preimage (ms (f n)))))
  have H (y) : ∃ n, P n y := by
    by_cases h : Marked S y
    · obtain ⟨j,hj⟩ := marked_iff.mp h
      obtain ⟨n,hn⟩ := hf j
      exact ⟨n,fun _ e => hn.trans (uniqueOut s hj e),fun _ e => (e h).elim⟩
    have no (j) (e : Out S y j) : False := h (marked_iff.mpr ⟨j,e⟩)
    by_cases hy : y ∈ free d
    · exact ⟨0,fun j e => (no j e).elim,fun e => (e hy).elim⟩
    obtain ⟨a,ha,la⟩ := best (fun a => Marked S (walk y a)) List.length (s.2.2.2 y hy)
    cases a with
    | nil => exact (h ha).elim
    | cons i t =>
      obtain ⟨n,hn⟩ := hf i
      refine ⟨n,fun j e => (no j e).elim,?_⟩
      rintro _ _ k ⟨b,hb,eb⟩
      rw [hn]
      exact ⟨t,Nat.le_of_succ_le_succ ((la b eb).trans hb),ha⟩
  let c := fun y => f (Nat.find (H y))
  have hc (y) : P (Nat.find (H y)) y := Nat.find_spec (H y)
  exact ⟨c,Measurable.find (f := fun n (_ : Shift d) => f n) (fun _ => measurable_const) m H,
    fun w x y i h e => (hc y).1 i ⟨x,w,h,e⟩,fun y => (hc y).2⟩

theorem offStable (i : Fin d) (h : y ∉ free d) : step i y ∉ free d := by
  intro g
  exact h (by simpa using stable i g)

private theorem safe (s : Selection S) {c : Shift d → Fin d} (o : Orients S c)
    (hy : y ∉ free d) (ne : y ≠ step i y) (e : c y = i) : c (step i y) ≠ i := by
  intro f
  have kill (x : Shift d) (t : x ≠ step i x) (a : c x = i) (b : c (step i x) = i) :
      ¬ Marked S x := by
    intro h
    obtain ⟨j,z,w,hz,hj⟩ := marked_iff.mp h
    have eq := (o.1 w z x j hz hj).symm.trans a
    subst j
    obtain ⟨k,⟨u,v,hu,hk⟩,nk⟩ := nextOut s ⟨z,w,hz,hj⟩ t
    exact nk ((o.1 v u _ k hu hk).symm.trans b)
  have h := kill y ne e f
  have g := kill (step i y) (by rw [twice]; exact ne.symm) f (by rw [twice]; exact e)
  obtain ⟨n,hn,ln⟩ := best (Near S y) id (reachable s hy)
  cases n with
  | zero => exact noZero h hn
  | succ n =>
    have t := o.2 y hy h n hn
    rw [e] at t
    cases n with
    | zero => exact noZero g t
    | succ n =>
      have u := o.2 _ (offStable i hy) g n t
      rw [f,twice] at u
      exact (Nat.not_succ_le_self (n+1)) ((ln n u).trans (Nat.le_succ n))

theorem cycles : Expected.cycles := by
  intro d hd
  obtain ⟨S,s⟩ := selectCycles d
  obtain ⟨c,m,o⟩ := orient s hd
  exact ⟨S,s,c,m,o,fun _ h _ => safe s o h⟩

private theorem walkFree (h : x ∈ free d) (a) : walk x a ∈ free d := by
  induction a generalizing x with
  | nil => exact h
  | cons i t ih => exact ih (stable i h)

theorem extension : Expected.extension := by
  intro d hd c hc
  obtain ⟨S,s,g,m,o,hg⟩ := cycles d hd
  let f := Function.extend (@Subtype.val _ (· ∈ free d)) c g
  have onF (x : free d) : f x.val = c x :=
    Subtype.val_injective.extend_apply c g x
  have offF (x : Shift d) (h : x ∉ free d) : f x = g x := by
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    exact h a.property
  refine ⟨f,⟨(MeasurableEmbedding.subtype_coe (mf d)).measurable_extend hc.1 m,?_⟩,
    onF,S,s,?_,?_⟩
  · intro x i ne e t
    by_cases h : x ∈ free d
    · exact hc.2 ⟨x,h⟩ ⟨_,stable i h⟩ ⟨i,rfl⟩
        ((onF ⟨x,h⟩).symm.trans ((e.trans t.symm).trans (onF ⟨_,stable i h⟩)))
    · rw [offF x h] at e
      rw [offF _ (offStable i h)] at t
      exact hg x h i ne e t
  · rintro w x y i hx ⟨a,b,e,rfl⟩
    have hn : walk x a ∉ free d := by
      intro h
      have h' := walkFree h a.reverse
      rw [wr] at h'
      exact h' ⟨w,(s.2.1 w x hx).1.1⟩
    rw [offF _ hn]
    exact o.1 w x _ i hx ⟨a,b,e,rfl⟩
  · intro y h
    rw [offF y h]
    exact o.2 y h

end PC2D1.FND06.ForestLabels
