import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Barratt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open scoped unitInterval Topology
open TopologicalSpace
namespace IndexGeometry.TOP05.Barratt

variable {A B D S T : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem Plot.pull {f : S → Time → A} (h : Plot f) (g : C(T,S)) :
    Plot (fun t => f (g t)) := by
  induction h with
  | last => exact .last _
  | cons a c _ ih => exact .cons a (c.comp g) ih

theorem Plot.splice {f g : S → Time → A} (h : Plot f) (k : Plot g) (c : C(S,I)) :
    Plot (fun s t => if t.val < c s then f s t else g s t) := by
  induction h with
  | last a => exact .cons a c k
  | cons a d h ih =>
    convert Plot.cons a (⟨fun s => min (c s) (d s), c.continuous.min d.continuous⟩ : C(S,I)) ih using 1
    funext s t
    simp only [ContinuousMap.coe_mk, lt_min_iff]
    split_ifs <;> simp_all

theorem Plot.map (m : A → B) {f : S → Time → A} (h : Plot f) :
    Plot (fun s t => m (f s t)) := by
  induction h with
  | last => exact .last _
  | cons a c _ ih => simp only [apply_ite m]; exact .cons _ c ih

theorem Plot.map₂ (m : A → B → D) {f : S → Time → A} {g : S → Time → B}
    (h : Plot f) (k : Plot g) : Plot (fun s t => m (f s t) (g s t)) := by
  induction h with
  | last a => exact k.map (m a)
  | cons a c _ ih =>
    convert (k.map (m a)).splice ih c using 1
    funext s t
    dsimp only
    split_ifs <;> rfl

def combine (m : A → B → D) (x : Realization A) (y : Realization B) : Realization D :=
  ⟨_, x.finite.map₂ m y.finite⟩

def liftMap (m : A → B) (x : Realization A) : Realization B :=
  ⟨_, x.finite.map m⟩

theorem Plot.cont [CompactSpace S] [T2Space S] {f : S → Realization A}
    (h : Plot (fun s => (f s).atTime)) : Continuous f :=
  ⟨fun _U hU => hU (CompHaus.of S) f h⟩

theorem test (f : Realization A → S)
    (h : ∀ (K : CompHaus.{0}) (x : K → Realization A),
      Plot (fun k => (x k).atTime) → Continuous (fun k => f (x k))) : Continuous f :=
  ⟨fun U hU K x p => h K x p |>.isOpen_preimage U hU⟩

theorem continuous_liftMap (m : A → B) : Continuous (liftMap m) :=
  test _ fun _ _ p => Plot.cont (p.map m)

instance : UCompactlyGeneratedSpace.{0} (Realization A) :=
  uCompactlyGeneratedSpace_of_isOpen fun _ h K x p => h K ⟨x, Plot.cont p⟩

theorem testParam [CompactSpace S] [T2Space S] (f : Realization A → S → T)
    (h : ∀ (K : CompHaus.{0}) (x : K → Realization A),
      Plot (fun k => (x k).atTime) → Continuous (fun z : K × S => f (x z.1) z.2)) :
    Continuous (fun z : Realization A × S => f z.1 z.2) := by
  have hc (x : Realization A) : Continuous (f x) :=
    (h (CompHaus.of Unit) (fun _ => x) x.finite).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)
  let g : Realization A → C(S,T) := fun x => ⟨_, hc x⟩
  have hg : Continuous g := test _ fun K x p =>
    ContinuousMap.continuous_of_continuous_uncurry _ (h K x p)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨g,hg⟩

theorem continuous_combine [CompactSpace S] [T2Space S] (m : A → B → D)
    {x : S → Realization A} {y : S → Realization B} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun s => combine m (x s) (y s)) := by
  suffices h : Continuous (fun z : Realization A × S => combine m z.1 (y z.2)) from
    h.comp (hx.prodMk continuous_id)
  apply testParam (fun a s => combine m a (y s))
  intro K u p
  have h := testParam (fun b k => combine m (u k) b) (S := K) (by
    intro L v q
    exact Plot.cont ((p.pull (ContinuousMap.snd : C(L × K,K))).map₂ m
      (q.pull (ContinuousMap.fst : C(L × K,L)))))
  exact h.comp ((hy.comp continuous_snd).prodMk continuous_fst)

def cut (x : Realization A) (a : A) (c : I) : Realization A :=
  ⟨fun t => if t.val < c then a else x.atTime t, .cons a (ContinuousMap.const Unit c) x.finite⟩

theorem contract (a : A) : ContractibleSpace (Realization A) := by
  have h := testParam (fun x c => cut x a c) (by
    intro K x p
    exact Plot.cont (Plot.cons a (ContinuousMap.snd : C(K × I,I))
      (p.pull ContinuousMap.fst)))
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨vertex a, ⟨{ toFun := fun z => cut z.2 a z.1
                       continuous_toFun := h.comp continuous_swap
                       map_zero_left := ?_
                       map_one_left := ?_ }⟩⟩
  · intro x
    ext t
    simp [cut]
  · intro x
    ext t
    simp [cut, t.property, vertex]

section
variable {ι : Type} [Finite ι] {F : ι → Type}

theorem gather_exists [CompactSpace S] [T2Space S] (x : ∀ i, S → Realization (F i))
    (hx : ∀ i, Continuous (x i)) :
    ∃ y : S → Realization (∀ i, F i), Continuous y ∧
      ∀ s t i, (y s).atTime t i = (x i s).atTime t := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : Nonempty S
  · obtain ⟨s₀⟩ := h
    suffices ∀ u : Finset ι, ∃ y : S → Realization (∀ i, F i), Continuous y ∧
        ∀ s t i, i ∈ u → (y s).atTime t i = (x i s).atTime t by
      obtain ⟨y,hy,H⟩ := this Finset.univ
      exact ⟨y,hy,fun s t i => H s t i (Finset.mem_univ _)⟩
    intro u
    induction u using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => vertex (fun i => (x i s₀).atTime ⟨0,zero_lt_one⟩),
        continuous_const, by simp⟩
    | @insert i u _ ih =>
      obtain ⟨y,hy,H⟩ := ih
      refine ⟨_,continuous_combine (fun f a => Function.update f i a) hy (hx i),?_⟩
      intro s t j hj
      change Function.update ((y s).atTime t) i ((x i s).atTime t) j = _
      by_cases e : j = i
      · subst j; simp
      · rw [Function.update_of_ne e, H s t j ((Finset.mem_insert.mp hj).resolve_left e)]
  · let : IsEmpty S := not_nonempty_iff.mp h
    exact ⟨isEmptyElim,(continuous_iff_continuousAt.mpr fun s => isEmptyElim s),fun s => isEmptyElim s⟩

def gather (x : ∀ i, Realization (F i)) : Realization (∀ i, F i) :=
  ⟨fun t i => (x i).atTime t, by
    obtain ⟨y,_,H⟩ := gather_exists (fun i (_ : Unit) => x i) (fun _ => continuous_const)
    rw [show (fun t i => (x i).atTime t) = (y ()).atTime from
      funext fun t => funext fun i => (H () t i).symm]
    exact (y ()).finite⟩

theorem continuous_gather [CompactSpace S] [T2Space S] (x : ∀ i, S → Realization (F i))
    (hx : ∀ i, Continuous (x i)) :
    Continuous (fun s => gather (fun i => x i s)) := by
  obtain ⟨y,hy,H⟩ := gather_exists x hx
  exact hy.congr fun s => Realization.ext (funext fun t => funext fun i => H s t i)
end

def Word.rename (e : A ≃ B) (x : Word A) : Word B :=
  ⟨x.labels.map e, x.once.map e.injective, fun b =>
    List.mem_map.mpr ⟨_, x.full (e.symm b), e.apply_symm_apply b⟩⟩

def Word.sub {F : A → Type} (x : Word A) (y : ∀ a, Word (F a)) : Word (Sigma F) where
  labels := x.labels.flatMap fun a => (y a).labels.map (Sigma.mk a)
  once := List.nodup_flatMap.mpr
    ⟨fun a _ => (y a).once.map (by intro b c h; cases h; rfl),
      x.once.imp fun {a b} hab z ha hb => by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,_,h⟩ := List.mem_map.mp hb
        exact hab (congrArg Sigma.fst h.symm)⟩
  full := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,x.full a,List.mem_map.mpr ⟨b,(y a).full b,rfl⟩⟩

def operad : Operations where
  rename e := liftMap (Word.rename e)
  sub x y := combine Word.sub x (gather y)

theorem relabel (e : A ≃ B) (x : E A) (t : Time) :
    ((operad.rename e x).atTime t).labels = (x.atTime t).labels.map e := rfl

theorem blocks [Finite A] {F : A → Type} (x : E A) (y : ∀ a, E (F a)) (t : Time) :
    ((operad.sub x y).atTime t).labels =
      (x.atTime t).labels.flatMap fun a => ((y a).atTime t).labels.map (Sigma.mk a) := rfl

theorem laws : Laws operad where
  relabel := relabel
  blocks := blocks
  continuousRename e := continuous_liftMap _
  continuousSub := by
    intro A _ F
    apply continuous_from_compactlyGenerated
    intro K g
    exact continuous_combine Word.sub g.continuous.fst
      (continuous_gather (fun a k => (g k).2 a)
        (fun a => (continuous_apply a).comp g.continuous.snd))
  identity x := by
    ext t
    simp [relabel]
  compose e f x := by
    ext t
    simp [relabel, Function.comp_def]
  free x g h := by
    let w := x.atTime ⟨0,zero_lt_one⟩
    have he : w.labels.map g.symm = w.labels.map id := by
      rw [List.map_id]
      exact congrArg (fun y => (y.atTime ⟨0,zero_lt_one⟩).labels) h
    ext a
    exact (g.symm_apply_eq.mp (List.map_inj_left.mp he a (w.full a))).symm
  equivariant e f x y z hz := by
    apply Realization.ext; funext t; apply Word.ext
    simp only [relabel, blocks, List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro a _
    rw [← hz a, relabel, List.map_map, List.map_map]
    rfl
  leftUnit x := by
    ext t
    rw [relabel, blocks]
    simp [unit, vertex, Function.comp_def, left]
  rightUnit x := by
    ext t
    rw [relabel, blocks, List.map_flatMap]
    simp [unit, vertex, right]
  assoc x y z := by
    ext t
    simp only [relabel, blocks, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

def fromPerm {r : ℕ} (g : Equiv.Perm (Fin r)) : Word (Fin r) :=
  ⟨List.ofFn g.symm, List.nodup_ofFn.mpr g.symm.injective,
    fun a => List.mem_ofFn.mpr (g.symm.surjective a)⟩

theorem permEquiv (r : ℕ) : Nonempty (Word (Fin r) ≃ Equiv.Perm (Fin r)) := by
  refine ⟨(Equiv.ofBijective fromPerm ⟨?_,?_⟩).symm⟩
  · intro g h e
    have eq : (g.symm : Fin r → Fin r) = h.symm :=
      List.ofFn_injective (congrArg Word.labels e)
    exact congrArg Equiv.symm (show g.symm = h.symm from Equiv.ext (congrFun eq))
  · intro w
    let e := List.Nodup.getEquivOfForallMemList w.labels w.once w.full
    have len : w.labels.length = r := by simpa using Fintype.card_congr e
    refine ⟨((finCongr len.symm).trans e).symm, Word.ext ?_⟩
    exact (List.ofFn_congr len w.labels.get).symm.trans (List.ofFn_get _)

theorem nullary : Nonempty (Unique (E (Fin 0))) := by
  let w := fromPerm (r := 0) 1
  refine ⟨⟨⟨vertex w⟩,fun x => ?_⟩⟩
  ext t
  exact Fin.elim0 ‹Fin 0›

/-- An antiderivative on the intervals of constancy, specified up to a constant. -/
def Primitive (w : A → ℝ) (x : Time → A) (F : I → ℝ) (l r : I) : Prop :=
  ∀ u v : I, l ≤ u → u ≤ v → v ≤ r → ∀ a,
    (∀ t : Time, u ≤ t.val → t.val < v → x t = a) →
      F v - F u = ((v : ℝ) - u) * w a

theorem primitive_plot (w : A → ℝ) {x : S → Time → A} (p : Plot x) :
    ∃ F : S → I → ℝ, (∀ b : C(S,I), Continuous (fun s => F s (b s))) ∧
      ∀ s, Primitive w (x s) (F s) 0 1 := by
  induction p with
  | last a =>
    refine ⟨fun _ b => b.val * w a,fun b => b.continuous.subtype_val.mul continuous_const,?_⟩
    intro s u v _ huv hv b hb
    rcases huv.eq_or_lt with rfl|hlt
    · ring
    · have e : a = b := hb ⟨u,hlt.trans_le hv⟩ le_rfl hlt
      rw [e]; ring
  | @cons a c x p ih =>
    obtain ⟨F,hc,H⟩ := ih
    refine ⟨fun s b => (min b (c s)).val * w a + F s (max b (c s)),?_,?_⟩
    · intro b
      exact ((b.continuous.min c.continuous).subtype_val.mul continuous_const).add
        (hc ⟨_,b.continuous.max c.continuous⟩)
    intro s u v hu huv hv b hb
    dsimp only at hb ⊢
    by_cases h : u < c s
    · rcases huv.eq_or_lt with rfl|hlt
      · ring
      have e : a = b := (ite_eq_left h).symm.trans (hb ⟨u,hlt.trans_le hv⟩ le_rfl hlt)
      subst b
      rw [min_eq_left h.le, max_eq_right h.le]
      rcases le_total v (c s) with h'|h'
      · rw [min_eq_left h', max_eq_right h']; ring
      · rw [min_eq_right h', max_eq_left h']
        have he := H s (c s) v (hu.trans h.le) h' hv a (by
          intro t ht hv'
          simpa only [ite_eq_right (not_lt.mpr ht)] using hb t (h.le.trans ht) hv')
        linarith
    · have hu' := not_lt.mp h
      rw [min_eq_right hu', max_eq_left hu', min_eq_right (hu'.trans huv),
        max_eq_left (hu'.trans huv)]
      have he := H s u v hu huv hv b (by
        intro t ht hv'
        simpa only [ite_eq_right (not_lt.mpr (hu'.trans ht))] using hb t ht hv')
      linarith

theorem primitive_diff {x : S → Time → A} (p : Plot x) (s : S) (w : A → ℝ)
    (F G : I → ℝ) (l r : I) (hlr : l ≤ r)
    (hf : Primitive w (x s) F l r) (hg : Primitive w (x s) G l r) :
    F r - F l = G r - G l := by
  induction p generalizing l with
  | last a =>
    exact (hf l r le_rfl hlr le_rfl a (fun _ _ _ => rfl)).trans
      (hg l r le_rfl hlr le_rfl a (fun _ _ _ => rfl)).symm
  | @cons a c x p ih =>
    dsimp only at hf hg
    by_cases h : r ≤ c s
    · exact (hf l r le_rfl hlr le_rfl a (fun _ _ ht => ite_eq_left (ht.trans_le h))).trans
        (hg l r le_rfl hlr le_rfl a (fun _ _ ht => ite_eq_left (ht.trans_le h))).symm
    let m := max l (c s)
    have hm : l ≤ m := le_max_left _ _
    have hm' : c s ≤ m := le_max_right _ _
    have hr : m ≤ r := max_le hlr (not_le.mp h).le
    have he := ih m hr
      (fun u v hu huv hv b hb => hf u v (hm.trans hu) huv hv b fun t ht ht' =>
        (ite_eq_right (not_lt.mpr (hm'.trans (hu.trans ht)))).trans (hb t ht ht'))
      (fun u v hu huv hv b hb => hg u v (hm.trans hu) huv hv b fun t ht ht' =>
        (ite_eq_right (not_lt.mpr (hm'.trans (hu.trans ht)))).trans (hb t ht ht'))
    have hconst (t : Time) (ht : l ≤ t.val) (ht' : t.val < m) :
        (if t.val < c s then a else x s t) = a :=
      ite_eq_left ((lt_max_iff.mp ht').resolve_left (not_lt.mpr ht))
    have h₁ := hf l m le_rfl hm hr a hconst
    have h₂ := hg l m le_rfl hm hr a hconst
    linarith

theorem existsPrimitive (w : A → ℝ) (x : Realization A) :
    ∃ F, Primitive w x.atTime F 0 1 := by
  obtain ⟨F,_,h⟩ := primitive_plot w x.finite
  exact ⟨F (),h ()⟩

def mass (w : A → ℝ) (l r : I) (x : Realization A) : ℝ :=
  (existsPrimitive w x).choose r - (existsPrimitive w x).choose l

theorem continuous_mass (w : A → ℝ) (l r : I) (hlr : l ≤ r) :
    Continuous (mass w l r) := by
  apply test
  intro K x p
  obtain ⟨F,hc,h⟩ := primitive_plot w p
  apply ((hc (ContinuousMap.const K r)).sub (hc (ContinuousMap.const K l))).congr
  intro k
  exact primitive_diff p k w (F k) (existsPrimitive w (x k)).choose l r hlr
    (fun u v _ huv _ => h k u v bot_le huv le_top)
    (fun u v _ huv _ => (existsPrimitive w (x k)).choose_spec u v bot_le huv le_top)

theorem Plot.locallyConstant {x : S → Time → A} (p : Plot x) (s : S) (t : Time) :
    ∃ b : I, t.val < b ∧ ∀ u : Time, t.val ≤ u.val → u.val < b → x s u = x s t := by
  induction p with
  | last => exact ⟨1,t.property,fun _ _ _ => rfl⟩
  | cons a c _ ih =>
    by_cases h : t.val < c s
    · exact ⟨c s,h,fun u _ hu => (ite_eq_left hu).trans (ite_eq_left h).symm⟩
    obtain ⟨b,hb,H⟩ := ih
    exact ⟨b,hb,fun u hu hu' => by
      simp only [ite_eq_right h, ite_eq_right (not_lt.mpr ((not_lt.mp h).trans hu)), H u hu hu']⟩

instance : T2Space (Realization A) := by
  classical
  rw [t2Space_iff]
  intro x y h
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (mt Realization.ext h)
  obtain ⟨b,hb,H⟩ := x.finite.locallyConstant () t
  obtain ⟨c,hc,G⟩ := y.finite.locallyConstant () t
  let w : A → ℝ := fun a => if a = x.atTime t then 1 else 0
  have lt : t.val < min b c := lt_min hb hc
  apply separated_by_continuous (continuous_mass w _ _ lt.le)
  have e := (existsPrimitive w x).choose_spec t.val (min b c) bot_le lt.le le_top
    (x.atTime t) (fun u hu hu' => H u hu (lt_min_iff.mp hu').1)
  have d := (existsPrimitive w y).choose_spec t.val (min b c) bot_le lt.le le_top
    (y.atTime t) (fun u hu hu' => G u hu (lt_min_iff.mp hu').2)
  unfold mass
  rw [e,d]
  simpa [w,ht.symm] using (sub_pos.mpr (show t.val.val < (min b c).val from lt)).ne'

theorem barrattEccles : Expected := by
  refine ⟨⟨operad,laws⟩,fun _ => ⟨inferInstance,inferInstance⟩,?_,nullary,permEquiv⟩
  intro A h
  let := Fintype.ofFinite A
  exact contract ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩


/-- Simultaneous right translation in permutation coordinates. -/
theorem rightTranslation {r : ℕ} (x : E (Fin r)) (t : Time)
    (p g : Equiv.Perm (Fin r)) (h : x.atTime t = fromPerm p) :
    (act operad x g).atTime t = fromPerm (p * g) := by
  apply Word.ext
  rw [act, relabel, h]
  simp only [fromPerm, List.map_ofFn]
  rfl

theorem act_mul (x : E A) (g h : Equiv.Perm A) :
    act operad (act operad x g) h = act operad x (g * h) :=
  laws.compose _ _ _

/-- Parametric simplices in cumulative barycentric coordinates.
The lower bound is the preceding cut, initially zero. -/
inductive SimplexPlot {S : Type} [TopologicalSpace S] {A : Type} :
    C(S,I) → (S → Time → A) → Prop
  | last (l : C(S,I)) (a : A) : SimplexPlot l (fun _ _ => a)
  | cons {l c : C(S,I)} (a : A) (le : ∀ s, l s ≤ c s)
      {f : S → Time → A} (h : SimplexPlot c f) :
      SimplexPlot l (fun s t => if t.val < c s then a else f s t)

theorem Plot.ordered {x : S → Time → A} (p : Plot x) (l : C(S,I)) :
    ∃ y, SimplexPlot l y ∧ ∀ s (t : Time), l s ≤ t.val → x s t = y s t := by
  induction p generalizing l with
  | last a => exact ⟨_,.last l a,fun _ _ _ => rfl⟩
  | cons a c _ ih =>
    let m : C(S,I) := ⟨fun s => max (l s) (c s), l.continuous.max c.continuous⟩
    obtain ⟨y,hy,H⟩ := ih m
    refine ⟨_,.cons a (fun s => le_max_left _ _) hy,?_⟩
    intro s t ht
    by_cases h : t.val < c s
    · exact (ite_eq_left h).trans (ite_eq_left (h.trans_le (le_max_right _ _))).symm
    · have hm : m s ≤ t.val := max_le ht (not_lt.mp h)
      exact (ite_eq_right h).trans ((H s t hm).trans (ite_eq_right (not_lt.mpr hm)).symm)

theorem plot_iff_simplexPlot (x : S → Time → A) :
    Plot x ↔ SimplexPlot (ContinuousMap.const S 0) x := by
  constructor
  · intro p
    obtain ⟨y,hy,H⟩ := p.ordered (ContinuousMap.const S 0)
    rwa [show x = y from funext fun s => funext fun t => H s t bot_le]
  · generalize ContinuousMap.const S (0 : I) = l
    intro p
    induction p with
    | last => exact .last _
    | cons a _ _ ih => exact .cons a _ ih

end IndexGeometry.TOP05.Barratt
