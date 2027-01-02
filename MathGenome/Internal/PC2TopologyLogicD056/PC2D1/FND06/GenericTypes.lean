import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericTypes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LocalValues
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Infinitary

namespace PC2D1.FND06.GenericTypes
open Filter Set Infinitary Turbulent Ordinal Order TopologicalSpace
noncomputable section
open scoped Classical
universe u v w z
variable {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ}
  {X : Type w} {G : Type z}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

private instance earlier (i : Stage) : Countable (Iio i) := by
  have := (Cardinal.countable_Iio_of_lt_omega_one i.property).to_subtype
  exact Function.Injective.countable (f := fun j : Iio i => (⟨j.val.val,j.property⟩ : Iio i.val))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun j : Iio i.val => j.val) h))

private def number {n : ℕ} (e : (Fin n ⊕ (Σ f, Fin (b f) → ℕ)) → ℕ) :
    Term b n → ℕ
  | .var i => e (.inl i)
  | .app f t => e (.inr ⟨f, fun i => number e (t i)⟩)

private instance terms [Countable F] (n : ℕ) : Countable (Term b n) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Fin n ⊕ (Σ f, Fin (b f) → ℕ))
  apply Function.Injective.countable (f := number (b := b) e)
  intro t
  induction t with
  | var i =>
    intro u h
    cases u <;> simp only [number,he.eq_iff, Sum.inl.injEq, reduceCtorEq] at h
    · rw [h]
  | app f t ih =>
    intro u h
    cases u with
    | var => simp [number,he.eq_iff] at h
    | app g s =>
      simp only [number,he.eq_iff, Sum.inr.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl,h⟩ := h
      exact congrArg (Term.app f) (funext fun i => ih i (congrFun (eq_of_heq h) i))

private lemma eval_iso {M N : Model a b ℕ} {g : Equiv.Perm ℕ} (h : Iso g M N)
    {n} (s : Fin n → ℕ) (t : Term b n) : g (eval M s t) = eval N (g ∘ s) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [eval, h.2, Function.comp_def, ih]

private lemma atom_iso {M N : Model a b ℕ} {g : Equiv.Perm ℕ} (h : Iso g M N)
    {n} (s : Fin n → ℕ) (p : Atom a b n) :
    Sat M (test p) s ↔ Sat N (test p) (g ∘ s) := by
  rcases p with ⟨t,u⟩ | ⟨r,t⟩
  · simp only [test,Sat,← eval_iso h,g.injective.eq_iff]
  · simp only [test,Sat,h.1,Function.comp_def,eval_iso h]

private lemma rename_add (g : Equiv.Perm ℕ) (s : Tup) (k : ℕ) :
    rename g (add s k) = add (rename g s) (g k) := by
  exact congrArg (Sigma.mk (s.1+1)) (Fin.comp_cons g k s.2)

private lemma raw_iso (M : X → Model a b ℕ) (i : Stage) (c : Iio i → Code X)
    {x y : X} {g} (h : Iso g (M x) (M y))
    (hc : ∀ j t, c j t x = c j (rename g t) y) (t : Tup) :
    raw M i c t x = raw M i c (rename g t) y := by
  refine Prod.ext rfl (Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_)))
  · rintro ⟨n,p⟩
    rcases t with ⟨m,s⟩
    by_cases e : n = m
    · subst n
      simp [raw,rename,atom_iso h]
    · simp [raw,rename,e]
  · intro j
    simp [raw,hc]
  · intro j
    funext m
    have eq : (∃ k, c j (add t k) x = m) ↔ ∃ k, c j (add (rename g t) k) y = m := by
      simp only [hc,rename_add]
      exact ⟨fun ⟨k,hk⟩ => ⟨g k,hk⟩, fun ⟨k,hk⟩ => ⟨g.symm k,by simpa using hk⟩⟩
    simp only [raw,eq]

variable [Countable R] [Countable F]
variable [TopologicalSpace X]

private lemma raw_meas (M : X → Model a b ℕ) (hm : @Measurable X _ (borel X) _ M)
    (i : Stage) (c : Iio i → Code X) (hc : ∀ j t, @Measurable X ℕ (borel X) _ (c j t))
    (t : Tup) : @Measurable X _ (borel X) _ (raw M i c t) := by
  borelize X
  unfold raw
  refine measurable_const.prodMk ((measurable_pi_iff.mpr ?_).prodMk
    ((measurable_pi_iff.mpr ?_).prodMk (measurable_pi_iff.mpr ?_)))
  · intro p
    apply measurable_to_bool
    simp only [preimage,mem_singleton_iff,decide_eq_true_eq]
    rw [measurableSet_setOfPred]
    exact Measurable.and measurable_const (Measurable.exists fun h =>
      measurableSet_setOfPred.mp (hm (truthBorel a b (test p.2) (h.symm ▸ t.2))))
  · intro j
    split_ifs
    · exact hc j t
    · exact measurable_const
  · intro j
    refine measurable_pi_iff.mpr fun m => measurable_to_bool ?_
    simp only [preimage,mem_singleton_iff,decide_eq_true_eq]
    rw [measurableSet_setOfPred]
    exact Measurable.and measurable_const (Measurable.exists fun k =>
      (hc j (add t k)).eq_const m)

-- Off the common countable range all values receive the same reserved zero.
private lemma recode {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {S : Set Y} (hs : S.Countable) :
    ∃ r : Y → ℕ, Measurable r ∧ (∀ d e, r d ≠ 0 → r d = r e → d = e) ∧
      ∀ d ∈ S, r d ≠ 0 := by
  have := hs.to_subtype
  obtain ⟨e,he⟩ := Countable.exists_injective_nat S
  let r (d : Y) := if h : d ∈ S then (e ⟨d,h⟩).succ else 0
  refine ⟨r,Measurable.measurable_of_countable_ne (measurable_const (a := (0 : ℕ)))
    (hs.mono ?_),?_,fun d hd => by simp [r,hd]⟩
  · intro d h
    by_contra hn
    exact h (by simp [r,hn])
  · intro d f hd h
    by_cases a : d ∈ S <;> by_cases b : f ∈ S <;> simp [r,a,b,he.eq_iff] at hd h
    exact h

private def Good (M : X → Model a b ℕ) (c : Code X) :=
  (∀ t, @Measurable X ℕ (borel X) _ (c t)) ∧
  (∀ x y g, Iso g (M x) (M y) → ∀ t, c t x = c (rename g t) y)

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [PolishSpace X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
variable (H : IsTurbulent G X) (M : X → Model a b ℕ)
  (hm : @Measurable X _ (borel X) _ M)
  (hh : ∀ x (g : G), ∃ e, Iso e (M x) (M (g • x)))
include H hm hh in
private theorem build : ∃ C, Valid M C := by
  borelize X
  let B := {c : Code X // Good M c}
  have make (i : Stage) (d : ∀ j : Stage, j < i → B) :
      ∃ c : B, (∀ᶠ x in residual X, ∀ t, c.val t x ≠ 0) ∧
      ∃ r : Data a b i → ℕ, Measurable r ∧ (∀ u v, r u ≠ 0 → r u = r v → u = v) ∧
      ∀ t x, c.val t x = r (raw M i (fun j => (d j.val j.property).val) t x) := by
    let e := raw M i (fun j => (d j.val j.property).val)
    have me : ∀ t, Measurable (e t) :=
      raw_meas M hm i _ fun j => (d j.val j.property).property.1
    have ei (x y : X) (g) (h : Iso g (M x) (M y)) (t) :
        e t x = e (rename g t) y :=
      raw_iso M i _ h (fun j => (d j.val j.property).property.2 x y g h) t
    have : Countable (Σ n, Atom a b n) := inferInstance
    have : PolishSpace Bool := inferInstance
    have : PolishSpace (ℕ → Bool) := inferInstance
    have : PolishSpace ((Σ n, Atom a b n) → Bool) := inferInstance
    have : PolishSpace (Iio i → ℕ → Bool) := inferInstance
    have : PolishSpace (Data a b i) := inferInstance
    have mb : ∀ t, @Measurable X _ (borel X) (borel (Data a b i)) (e t) := by
      rw [← (BorelSpace.measurable_eq : (inferInstance : MeasurableSpace (Data a b i)) = _)]
      exact me
    obtain ⟨D,hD,hc⟩ := localValues H e mb (fun t => Eventually.of_forall fun p => by
      obtain ⟨g,hg⟩ := hh p.1 p.2
      exact ⟨_,ei _ _ g hg t⟩)
    obtain ⟨r,mr,inj,nz⟩ := recode (countable_iUnion hc)
    refine ⟨⟨fun t => r ∘ e t,fun t => mr.comp (me t),
      fun x y g h t => congrArg r (ei x y g h t)⟩,?_,r,mr,inj,fun _ _ => rfl⟩
    exact (eventually_mem_set.mpr hD).mono fun x hx t => nz _ (mem_iUnion.mpr ⟨t,x,hx,rfl⟩)
  choose f hf using make
  let C : Stage → B := wellFounded_lt.fix f
  refine ⟨fun i => (C i).val,fun i => ⟨(C i).property.1,(C i).property.2,?_⟩⟩
  have eq : C i = f i (fun j _ => C j) := WellFounded.fix_eq _ _ _
  have h := hf i (fun j _ => C j)
  rw [← eq] at h
  exact h

variable {M} {C : Stage → Code X}

private lemma lt_step (i : Stage) : i < step i := lt_succ i.val

private lemma decode (h : Valid M C) (i : Stage) {p : X × X}
    (nz : ∀ t, C i t p.1 ≠ 0) {s t} (e : Matches C i p s t) :
    raw M i (fun j => C j.val) s p.1 = raw M i (fun j => C j.val) t p.2 := by
  obtain ⟨r,_,inj,eq⟩ := (h i).2.2.2
  apply inj
  · rw [← eq]; exact nz s
  · rw [← eq, ← eq]; exact e

private lemma nonzero (h : Valid M C) (i : Stage) :
    ∀ᶠ p in residual (X × X), ∀ t, C i t p.1 ≠ 0 :=
  tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst (h i).2.2.1

private lemma decrease (h : Valid M C) (i j : Stage) (le : i ≤ j) :
    ∀ᶠ p in residual (X × X), ∀ s t, Matches C j p s t → Matches C i p s t := by
  induction j using (show WellFounded ((· < ·) : Stage → Stage → Prop) from wellFounded_lt).induction with
  | h j ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact Eventually.of_forall fun _ _ _ => id
    obtain ⟨k,hk,hik,ok⟩ : ∃ k, k < j ∧ i ≤ k ∧ (j = step k ∨ ¬ ∃ l, j = step l) := by
      by_cases ex : ∃ l, j = step l
      · obtain ⟨l,rfl⟩ := ex
        exact ⟨l,lt_step l,(show i.val ≤ l.val from lt_succ_iff.mp lt),Or.inl rfl⟩
      · exact ⟨i,lt,le_rfl,Or.inr ex⟩
    filter_upwards [nonzero h j,ih k hk hik] with p nz hyp
    intro s t e
    apply hyp s t
    have eq := congrArg (fun d : Data a b j => d.2.2.1 ⟨k,hk⟩) (decode h j nz e)
    simpa only [Matches,raw,if_pos ok] using eq

private lemma bound {S : Set Stage} (hs : S.Countable) : ∃ i : Stage, ∀ j ∈ S, j ≤ i := by
  by_contra! hn
  have hc : (univ : Set Stage).Countable := by
    apply (hs.biUnion (fun j _ => (countable_coe_iff.mp (earlier j)))).mono
    intro i _
    obtain ⟨j,hj,hij⟩ := hn i
    exact mem_iUnion₂.mpr ⟨j,hj,hij⟩
  have cc : Countable (ω₁ : Ordinal.{0}).ToType :=
    ToType.mk.toEquiv.countable_iff.mp (countable_univ_iff.mp hc)
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, card_omega] at cc
  exact Cardinal.aleph0_lt_aleph_one.not_ge cc

-- Approximate failures by opens. For each tuple pair a countable subfamily
-- already covers their union. Bound all selected indices simultaneously.
private lemma stabilize (h : Valid M C) :
    ∃ i, ∀ j, i ≤ j → ∀ᶠ p in residual (X × X),
    ∀ s t, Matches C i p s t ↔ Matches C j p s t := by
  borelize X
  have op (s t : Tup) (j : Stage) :
      ∃ U : Set (X × X), IsOpen U ∧ ∀ᶠ p in residual (X × X),
        (¬ Matches C j p s t) ↔ p ∈ U := by
    have m := (measurableSet_eq_fun (((h j).1 s).comp measurable_fst)
      (((h j).1 t).comp measurable_snd)).compl
    obtain ⟨U,ho,he⟩ := m.residualEq_isOpen
    exact ⟨U,ho,he.mono fun _ hp => iff_of_eq hp⟩
  choose U ho he using op
  choose S hs eq using fun s t => isOpen_iUnion_countable (U s t) (ho s t)
  obtain ⟨i,hi⟩ := bound (countable_iUnion fun s => countable_iUnion (hs s))
  refine ⟨i,fun j hij => ?_⟩
  refine eventually_countable_forall.mpr fun s => eventually_countable_forall.mpr fun t => ?_
  have aux : ∀ᶠ p in residual (X × X), ∀ k ∈ S s t, p ∈ U s t k → ¬ Matches C i p s t := by
    refine (eventually_countable_ball (hs s t)).mpr fun k hk => ?_
    filter_upwards [he s t k,decrease h k i (hi k (mem_iUnion₂.mpr ⟨s,t,hk⟩))] with p ep dp
    exact fun hp em => ep.mpr hp (dp s t em)
  filter_upwards [aux,he s t j,decrease h i j hij] with p ap ep dp
  refine ⟨fun em => ?_,dp s t⟩
  by_contra hn
  have hu : p ∈ ⋃ k, U s t k := mem_iUnion.mpr ⟨j,ep.mp hn⟩
  rw [← eq s t] at hu
  obtain ⟨k,hk,hp⟩ := mem_iUnion₂.mp hu
  exact ap k hk hp em

include H hh in
private lemma empty_match (h : Valid M C) (i : Stage) :
    ∀ᶠ p in residual (X × X), Matches C i p emptyTuple emptyTuple := by
  borelize X
  let f := C i emptyTuple
  have mf : Measurable f := (h i).1 _
  have op (n : ℕ) : ∃ U : Set X, IsOpen U ∧ ∀ᶠ x in residual X, f x = n ↔ x ∈ U := by
    obtain ⟨U,ho,he⟩ := (mf (measurableSet_singleton n)).residualEq_isOpen
    exact ⟨U,ho,he.mono fun _ hx => iff_of_eq hx⟩
  choose U ho he using op
  obtain ⟨x,hx⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr he)).nonempty
  let V (g : G) := (fun y : X => g • y) ⁻¹' U (f x)
  obtain ⟨S,hs,eq⟩ := isOpen_iUnion_countable V
    (fun g => (ho _).preimage (continuous_const_smul g))
  have good : ∀ᶠ y in residual X, f y = f x := by
    have all : ∀ᶠ y in residual X, ∀ g ∈ S, f (g • y) = f x ↔ g • y ∈ U (f x) := by
      apply (eventually_countable_ball hs).mpr
      intro g _
      let e : X ≃ₜ X := Homeomorph.smul g
      exact tendsto_residual_of_isOpenMap e.continuous e.isOpenMap (he (f x))
    filter_upwards [all] with y hy
    obtain ⟨_,hu,g,rfl⟩ := (H.1 y).1.inter_open_nonempty _ (ho (f x)) ⟨x,(hx _).mp rfl⟩
    have hv : y ∈ ⋃ k, V k := mem_iUnion.mpr ⟨g,hu⟩
    rw [← eq] at hv
    obtain ⟨k,hk,hv⟩ := mem_iUnion₂.mp hv
    obtain ⟨e,hi⟩ := hh y k
    have re : rename e emptyTuple = emptyTuple := by
      exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
    have ef := (h i).2.1 _ _ _ hi emptyTuple
    rw [re] at ef
    exact ef.trans ((hy k hk).mpr hv)
  have left : ∀ᶠ p in residual (X × X), f p.1 = f x :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst good
  have right : ∀ᶠ p in residual (X × X), f p.2 = f x :=
    tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd good
  exact (left.and right).mono fun _ hp => hp.1.trans hp.2.symm

private abbrev Pairing := Σ n : ℕ, (Fin n → ℕ) × (Fin n → ℕ)
private def links (q : Pairing) (x y : ℕ) : Prop :=
  ∃ i, q.2.1 i = x ∧ q.2.2 i = y

-- Each round adds n on both sides, allowing repetitions. Eventual membership
-- in the paired tuples describes the graph of the resulting permutation.
private theorem backForth (A B : Model a b ℕ)
    (P : ∀ n, (Fin n → ℕ) → (Fin n → ℕ) → Prop)
    (init : P 0 Fin.elim0 Fin.elim0)
    (atom : ∀ {n s t}, P n s t → ∀ u : Atom a b n, Sat A (test u) s ↔ Sat B (test u) t)
    (forth : ∀ {n s t}, P n s t → ∀ x, ∃ y, P (n+1) (Fin.cons x s) (Fin.cons y t))
    (back : ∀ {n s t}, P n s t → ∀ y, ∃ x, P (n+1) (Fin.cons x s) (Fin.cons y t)) :
    ∃ g, Iso g A B := by
  let Q := {q : Pairing // P q.1 q.2.1 q.2.2}
  have grow (n : ℕ) (q : Q) : ∃ r : Q,
      (∀ x y, links q.val x y → links r.val x y) ∧
      (∃ y, links r.val n y) ∧ (∃ x, links r.val x n) := by
    obtain ⟨y,hy⟩ := forth q.property n
    obtain ⟨x,hx⟩ := back hy n
    refine ⟨⟨⟨q.val.1+2,Fin.cons x (Fin.cons n q.val.2.1),
      Fin.cons n (Fin.cons y q.val.2.2)⟩,hx⟩,?_,⟨y,Fin.succ 0,?_⟩,⟨x,0,?_⟩⟩
    · rintro _ _ ⟨i,rfl,rfl⟩
      exact ⟨i.succ.succ,by simp⟩
    · simp
    · simp
  choose f hf using grow
  let seq : ℕ → Q := Nat.rec ⟨⟨0,Fin.elim0,Fin.elim0⟩,init⟩ f
  let L (x y n : ℕ) := links (seq n).val x y
  have persist {x y n} (h : L x y n) : ∀ᶠ k in atTop, L x y k := by
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact (hf k (seq k)).1 _ _ ih
  have total (x : ℕ) : ∃ y, ∀ᶠ n in atTop, L x y n := by
    obtain ⟨y,hy⟩ := (hf x (seq x)).2.1
    exact ⟨y,persist (n := x+1) hy⟩
  choose g hg using total
  have uniq {x y u v : ℕ} (h : ∀ᶠ n in atTop, L x y n) (k : ∀ᶠ n in atTop, L u v n) :
      x = u ↔ y = v := by
    obtain ⟨n,⟨i,rfl,rfl⟩,j,rfl,rfl⟩ := (h.and k).exists
    exact atom (seq n).property (.inl (.var i,.var j))
  have bij : Function.Bijective g := by
    refine ⟨fun x u => (uniq (hg x) (hg u)).mpr,fun y => ?_⟩
    obtain ⟨x,hx⟩ := (hf y (seq y)).2.2
    exact ⟨x,(uniq (hg x) (persist (n := y+1) hx)).mp rfl⟩
  refine ⟨Equiv.ofBijective g bij,?_,?_⟩
  · intro r t
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => hg (t i)).exists
    unfold L links at hn
    choose j hj kj using hn
    have e := atom (seq n).property (.inr ⟨r,fun i => .var (j i)⟩)
    simp only [test,Sat,eval,hj,kj] at e
    exact Bool.eq_iff_iff.mpr e
  · intro r t
    obtain ⟨n,hn,k,hk,ek⟩ := ((eventually_all.mpr fun i => hg (t i)).and (hg (A.2 r t))).exists
    unfold L links at hn
    choose j hj kj using hn
    have e := atom (seq n).property (.inl (.var k,.app r (fun i => .var (j i))))
    simp only [test,Sat,eval,hj,kj,hk,ek] at e
    exact e.mp trivial

-- Only the first, stable and next comparisons are needed on a single pair.
private lemma pairIso (h : Valid M C) (st : Stable C) :
    ∀ᶠ p in residual (X × X), ∃ e, Iso e (M p.1) (M p.2) := by
  obtain ⟨i,hi⟩ := st.2
  have lo : first ≤ i := show (0 : Ordinal) ≤ i.val from zero_le
  filter_upwards [hi (step i) (lt_step i).le,st.1 first i lo,nonzero h first,
    nonzero h (step i)] with p hp down nz ns
  have ext (s t : Tup) (e : Matches C i p s t) (m : ℕ) :
      (∃ k, C i (add s k) p.1 = m) ↔ ∃ k, C i (add t k) p.2 = m := by
    have eq := decode h (step i) ns ((hp.2 s t).mp e)
    have bit := congrArg (fun d : Data a b (step i) => d.2.2.2 ⟨i,lt_step i⟩ m) eq
    simpa [raw] using bit
  apply backForth (M p.1) (M p.2) (fun n s t => Matches C i p ⟨n,s⟩ ⟨n,t⟩) hp.1
  · intro n s t e u
    have eq := decode h first nz (down ⟨n,s⟩ ⟨n,t⟩ e)
    have bit := congrArg (fun d : Data a b first => d.2.1 ⟨n,u⟩) eq
    simpa [raw] using bit
  · intro n s t e x
    obtain ⟨y,hy⟩ := (ext ⟨n,s⟩ ⟨n,t⟩ e (C i (add ⟨n,s⟩ x) p.1)).mp ⟨x,rfl⟩
    exact ⟨y,hy.symm⟩
  · intro n s t e y
    exact (ext ⟨n,s⟩ ⟨n,t⟩ e (C i (add ⟨n,t⟩ y) p.2)).mpr ⟨y,rfl⟩

theorem genericTypes :
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ∀ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M →
    (∀ x (g : G), ∃ e, Iso e (M x) (M (g • x))) →
    (∃ C, Valid M C ∧ Stable C) ∧
    ∀ᶠ p in residual (X × X), ∃ e, Iso e (M p.1) (M p.2) := by
  intro R F a b _ _ X G _ _ _ _ _ _ _ _ _ H M hm hh
  obtain ⟨C,h⟩ := build H M hm hh
  obtain ⟨i,hi⟩ := stabilize h
  have st : Stable C := ⟨decrease h,i,fun j le => (empty_match H hh h i).and (hi j le)⟩
  exact ⟨⟨C,h,st⟩,pairIso h st⟩

end
end PC2D1.FND06.GenericTypes
