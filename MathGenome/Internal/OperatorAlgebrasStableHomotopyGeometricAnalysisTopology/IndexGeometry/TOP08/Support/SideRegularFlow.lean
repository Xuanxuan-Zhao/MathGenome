import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideRegularFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7

noncomputable section
namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds
universe u

namespace Transport
variable {d : ℕ} {C : Region.{u} d} {f : C.W.X → ℝ}
  {m : C.W.X → ℝ → C.W.X} {a b δ : ℝ}

def near (δ x y : ℝ) := x - y < δ ∧ y - x < δ

def valid {X : Type u} (f : X → ℝ) (a b δ : ℝ) (x : X) (t : ℝ) :=
  f x ∈ Icc a b ∧ t ∈ Icc a b ∧ near δ (f x) t

structure Short (C : Region.{u} d) (f : C.W.X → ℝ) (a b δ : ℝ)
    (m : C.W.X → ℝ → C.W.X) : Prop where
  pos : 0 < δ
  stay : ∀ x, m x (f x) = x
  time : ∀ x t, valid f a b δ x t → f (m x t) = t
  comp : ∀ x t s, valid f a b δ x t → valid f a b δ x s → near δ t s →
    m (m x t) s = m x s
  cont : ∀ {Y : Type u} [TopologicalSpace Y] (g : Y → C.W.X) (t : Y → ℝ) (z : Y),
    ContinuousAt g z → ContinuousAt t z → (∀ᶠ y in 𝓝 z, valid f a b δ (g y) (t y)) →
      ContinuousAt (fun y => m (g y) (t y)) z
  plot : ∀ {n : ℕ} {s : Set (ModelData.Euclidean n)} (g : s → C.W.X) (t : s → ℝ) (z : s),
    charts C.W.smooth s g z → ambient id s t z →
    (∀ᶠ y in 𝓝 z, valid f a b δ (g y) (t y)) →
      charts C.W.smooth s (fun y => m (g y) (t y)) z

def half (x y : ℝ) := (x+y)/2
def double {X : Type u} (f : X → ℝ) (m : X → ℝ → X) (x : X) (t : ℝ) :=
  m (m x (half (f x) t)) t

lemma split (H : Short C f a b δ m) {x t} (v : valid f a b (2*δ) x t) :
    valid f a b δ x (half (f x) t) ∧ valid f a b δ (m x (half (f x) t)) t := by
  rcases v with ⟨⟨l,h⟩,⟨i,j⟩,u,w⟩
  have V : valid f a b δ x (half (f x) t) := by
    refine ⟨⟨l,h⟩,?_,?_⟩ <;> unfold half <;> constructor <;> linarith
  refine ⟨V,?_⟩
  unfold valid
  rw [H.time _ _ V]
  exact ⟨V.2.1,⟨i,j⟩,by unfold half; constructor <;> linarith⟩

lemma via (H : Short C f a b δ m) {x t c} (v : valid f a b (2*δ) x t)
    (w : valid f a b δ x c) (k : near δ c t) :
    double f m x t = m (m x c) t := by
  obtain ⟨i,j⟩ := split H v
  have n : near δ (half (f x) t) c := by
    unfold half
    constructor <;> linarith [w.2.2.1,w.2.2.2,k.1,k.2]
  have V : valid f a b δ (m x (half (f x) t)) c := by
    unfold valid
    rw [H.time _ _ i]
    exact ⟨i.2.1,w.2.1,n⟩
  rw [← H.comp x _ c i w n,H.comp _ _ _ V j k]
  rfl

lemma Short.agree (H : Short C f a b δ m) {x t} (v : valid f a b δ x t) :
    double f m x t = m x t := by
  have p := H.pos
  have V : valid f a b (2*δ) x t :=
    ⟨v.1,v.2.1,by constructor <;> linarith [v.2.2.1,v.2.2.2]⟩
  rw [via H V ⟨v.1,v.1,by constructor <;> linarith⟩ v.2.2,H.stay]

lemma center {x t s : ℝ} (p : 0 < δ) (hx : x ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs : s ∈ Icc a b) (i : near (2*δ) x t) (j : near (2*δ) x s) (k : near (2*δ) t s) :
    ∃ c ∈ Icc a b, near δ x c ∧ near δ c t ∧ near δ c s := by
  refine ⟨half (min x (min t s)) (max x (max t s)),?_⟩
  simp only [near,half,mem_Icc] at *
  rcases hx with ⟨_,_⟩
  rcases ht with ⟨_,_⟩
  rcases hs with ⟨_,_⟩
  rcases i with ⟨_,_⟩
  rcases j with ⟨_,_⟩
  rcases k with ⟨_,_⟩
  grind (splits := 30)

lemma doubledComp (H : Short C f a b δ m) (x t s)
    (i : valid f a b (2*δ) x t) (j : valid f a b (2*δ) x s) (k : near (2*δ) t s) :
    double f m (double f m x t) s = double f m x s := by
  obtain ⟨c,hc,l,r,q⟩ := center H.pos i.1 i.2.1 j.2.1 i.2.2 j.2.2 k
  have V : valid f a b δ x c := ⟨i.1,hc,l⟩
  rw [via H i V r,via H j V q]
  have A : valid f a b δ (m x c) t := by
    unfold valid
    rw [H.time _ _ V]
    exact ⟨hc,i.2.1,r⟩
  have B : valid f a b δ (m x c) c := by
    unfold valid
    rw [H.time _ _ V]
    exact ⟨hc,hc,by constructor <;> linarith [H.pos]⟩
  have D : valid f a b (2*δ) (m (m x c) t) s := by
    unfold valid
    rw [H.time _ _ A]
    exact ⟨i.2.1,j.2.1,k⟩
  have E : valid f a b δ (m (m x c) t) c := by
    unfold valid
    rw [H.time _ _ A]
    exact ⟨i.2.1,hc,r.2,r.1⟩
  have eq := H.stay (m x c)
  rw [H.time _ _ V] at eq
  rw [via H D E q,H.comp _ _ _ A B ⟨r.2,r.1⟩,eq]

lemma Short.expand (H : Short C f a b δ m) (sm : IsSmoothReal C.W.smooth f) :
    Short C f a b (2*δ) (double f m) := by
  refine ⟨mul_pos two_pos H.pos,fun x => ?_,fun x t v => H.time _ _ (split H v).2,
    doubledComp H,?_,?_⟩
  · simp [double,show half (f x) (f x) = f x by unfold half; ring,H.stay]
  · intro Y _ g t z hg ht hv
    have h : ContinuousAt (fun y => half (f (g y)) (t y)) z :=
      (((RegularSlab.scalarContinuous sm).continuousAt.comp hg).add ht).div_const _
    exact H.cont _ _ z (H.cont g _ z hg h (hv.mono fun _ h => (split H h).1)) ht
      (hv.mono fun _ h => (split H h).2)
  · intro n s g t z hg ht hv
    have h : ambient id s (fun y => half (f (g y)) (t y)) z := by
      obtain ⟨U,o,u,G,hG,eG⟩ := RegularSlab.scalarPlot sm hg
      obtain ⟨V,p,v,T,hT,eT⟩ := ht
      refine ⟨U ∩ V,o.inter p,⟨u,v⟩,fun w => (G w + T w)/2,
        ((hG.mono inter_subset_left).add (hT.mono inter_subset_right)).div_const _,?_⟩
      filter_upwards [eG,eT] with y eq et
      exact congrArg₂ half eq et
    exact H.plot _ _ z (H.plot g _ z hg h (hv.mono fun _ h => (split H h).1)) ht
      (hv.mono fun _ h => (split H h).2)

def repeatMove {X : Type u} (f : X → ℝ) (m : X → ℝ → X) : ℕ → X → ℝ → X
  | 0 => m
  | n+1 => double f (repeatMove f m n)

def limitMove {X : Type u} (f : X → ℝ) (m : X → ℝ → X) (x : X) (t : ℝ) : X := by
  classical
  exact if h : ∃ y, ∀ᶠ n in atTop, repeatMove f m n x t = y then h.choose else x

lemma limit_eq {X : Type u} {f : X → ℝ} {m : X → ℝ → X} {x y : X} {t : ℝ}
    (h : ∀ᶠ n in atTop, repeatMove f m n x t = y) : limitMove f m x t = y := by
  have e : ∃ y, ∀ᶠ n in atTop, repeatMove f m n x t = y := ⟨y,h⟩
  rw [limitMove,dite_eq_left e]
  obtain ⟨_,i,j⟩ := (e.choose_spec.and h).exists
  exact i.symm.trans j

lemma Short.expandN (H : Short C f a b δ m) (sm : IsSmoothReal C.W.smooth f) (n : ℕ) :
    Short C f a b (2^n*δ) (repeatMove f m n) := by
  induction n with
  | zero => simpa [repeatMove]
  | succ n ih => rw [pow_succ',mul_assoc]; exact ih.expand sm

lemma Short.stable (H : Short C f a b δ m) (sm : IsSmoothReal C.W.smooth f)
    (n : ℕ) (hn : b-a < 2^n*δ) (x : C.W.X) (hx : f x ∈ Icc a b) (t) (ht : t ∈ Icc a b) :
    limitMove f m x t = repeatMove f m n x t := by
  apply limit_eq
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h := hn.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) H.pos.le)
    exact ((H.expandN sm k).agree (x := x) (t := t)
      ⟨hx,ht,by constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]⟩).trans ih

lemma Short.product (H : Short C f a b δ m) (sm : IsSmoothReal C.W.smooth f)
    (big : b-a < δ) (t : ℝ) (ht : t ∈ Icc a b) :
    let j := fun p : level f t × Icc a b => m p.1.val p.2.val
    IsEmbedding j ∧ range j = slab f a b ∧
      ∀ z, matchesAt (pair (plotsOn C (level f t)) (ambient Subtype.val))
        (charts C.W.smooth) j z := by
  intro j
  have close (s r : ℝ) (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) : near δ s r := by
    constructor <;> linarith [hs.1,hs.2,hr.1,hr.2]
  have ok (x : C.W.X) (hx : f x ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b) :
      valid f a b δ x s := ⟨hx,hs,close _ _ hx hs⟩
  have base (p : level f t × Icc a b) : f p.1.val ∈ Icc a b := by
    rw [show f p.1.val = t from p.1.property]
    exact ht
  have time (p : level f t × Icc a b) : f (j p) = p.2.val :=
    H.time _ _ (ok _ (base p) _ p.2.property)
  have back (p : level f t × Icc a b) : m (j p) t = p.1.val := by
    unfold j
    rw [H.comp _ _ _ (ok _ (base p) _ p.2.property) (ok _ (base p) _ ht)
      (close _ _ p.2.property ht)]
    exact (congrArg (m p.1.val) (show f p.1.val = t from p.1.property).symm).trans (H.stay _)
  let e : (level f t × Icc a b) ≃ₜ slab f a b := {
    toFun := fun p => ⟨j p,show f (j p) ∈ Icc a b by rw [time]; exact p.2.property⟩
    invFun := fun x => (⟨m x.val t,H.time _ _ (ok _ x.property _ ht)⟩,⟨f x.val,x.property⟩)
    left_inv := fun p => Prod.ext (Subtype.ext (back p)) (Subtype.ext (time p))
    right_inv := fun x => Subtype.ext ((H.comp _ _ _ (ok _ x.property _ ht)
      (ok _ x.property _ x.property) (close _ _ ht x.property)).trans (H.stay _))
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun p =>
        H.cont (fun q : level f t × Icc a b => q.1.val) (fun q => q.2.val) p
          (by fun_prop) (by fun_prop) (Eventually.of_forall fun q => ok _ (base q) _ q.2.property)
    continuous_invFun := by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact continuous_iff_continuousAt.mpr fun p =>
          H.cont (fun x : slab f a b => x.val) (fun _ => t) p continuous_subtype_val.continuousAt
            continuousAt_const (Eventually.of_forall fun x => ok _ x.property _ ht)
      · exact ((RegularSlab.scalarContinuous sm).comp continuous_subtype_val).subtype_mk _
  }
  refine ⟨IsEmbedding.subtypeVal.comp e.isEmbedding,?_,?_⟩
  · change range (Subtype.val ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ,Subtype.range_val]
  intro z n s g x _
  constructor
  · rintro ⟨hg,hu⟩
    exact H.plot (fun y => (g y).1.val) (fun y => (g y).2.val) x hg hu
      (Eventually.of_forall fun y => ok _ (base (g y)) _ (g y).2.property)
  intro hg
  have ht' := RegularSlab.scalarPlot sm hg
  simp only [Function.comp_def,time] at ht'
  refine ⟨?_,ht'⟩
  change charts C.W.smooth s (fun y => (g y).1.val) x
  have h := H.plot (j ∘ g) (fun _ => t) x hg
    ⟨univ,isOpen_univ,mem_univ _,fun _ => t,contDiffOn_const,EventuallyEq.rfl⟩
    (Eventually.of_forall fun y => ok _ (by rw [Function.comp_apply,time]; exact (g y).2.property) _ ht)
  simpa only [Function.comp_apply,back] using h

lemma limit_stay {X : Type u} {f : X → ℝ} {m : X → ℝ → X}
    (stay : ∀ x, m x (f x) = x) (x : X) : limitMove f m x (f x) = x := by
  apply limit_eq
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact stay x
  | succ n ih => simp [repeatMove,double,show half (f x) (f x) = f x by unfold half; ring,ih]

def assemble (sm : IsSmoothReal C.W.smooth f) (stay : ∀ x, m x (f x) = x)
    (steps : ∀ a b, 0 ≤ a → b ≤ 1 → regular C f a b → ∃ δ, Short C f a b δ m) :
    Flow C f where
  move := limitMove f m
  stay := limit_stay stay
  travel := by
    intro a b ha hb reg
    obtain ⟨δ,H⟩ := steps a b ha hb reg
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
    have big := (div_lt_iff₀ H.pos).mp hn
    have A := H.expandN sm n
    have eq := H.stable sm n big
    have close (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : near (2^n*δ) x y := by
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    constructor
    · intro x hx t ht
      have v : valid f a b (2^n*δ) x t := ⟨hx,ht,close _ _ hx ht⟩
      rw [eq x hx t ht]
      refine ⟨A.time _ _ v,?_⟩
      intro s hs
      rw [eq _ (by rw [A.time _ _ v]; exact ht) s hs,eq x hx s hs]
      exact A.comp _ _ _ v ⟨hx,hs,close _ _ hx hs⟩ (close _ _ ht hs)
    intro t ht
    have h : (fun p : level f t × Icc a b => limitMove f m p.1.val p.2.val) =
        (fun p => repeatMove f m n p.1.val p.2.val) := by
      funext p
      exact eq _ (by rw [show f p.1.val = t from p.1.property]; exact ht) _ p.2.property
    rw [h]
    exact A.product sm big t ht

/-- A uniform time window at one starting point. Smoothness tests only require
the target time to stay in the unit interval near the test point. -/
structure Window (C : Region.{u} d) (f : C.W.X → ℝ) (m : C.W.X → ℝ → C.W.X)
    (δ : ℝ) (x : C.W.X) : Prop where
  time : ∀ t ∈ Icc (0:ℝ) 1, near δ (f x) t → f (m x t) = t
  comp : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, near δ (f x) t →
    near δ (f x) s → near δ t s → m (m x t) s = m x s
  cont : ∀ {Y : Type u} [TopologicalSpace Y] (g : Y → C.W.X) (t : Y → ℝ) (z : Y),
    g z = x → ContinuousAt g z → ContinuousAt t z → (∀ᶠ y in 𝓝 z, t y ∈ Icc (0:ℝ) 1) →
      near δ (f x) (t z) → ContinuousAt (fun y => m (g y) (t y)) z
  plot : ∀ {n : ℕ} {s : Set (ModelData.Euclidean n)} (g : s → C.W.X) (t : s → ℝ) (z : s),
    g z = x → charts C.W.smooth s g z → ambient id s t z →
    (∀ᶠ y in 𝓝 z, t y ∈ Icc (0:ℝ) 1) → near δ (f x) (t z) →
      charts C.W.smooth s (fun y => m (g y) (t y)) z

lemma near.mono {x y ε : ℝ} (h : near δ x y) (le : δ ≤ ε) : near ε x y :=
  ⟨h.1.trans_le le,h.2.trans_le le⟩

lemma Window.shrink {x : C.W.X} {ε : ℝ} (w : Window C f m δ x) (le : ε ≤ δ) :
    Window C f m ε x where
  time t ht i := w.time t ht (i.mono le)
  comp t ht s hs i j k := w.comp t ht s hs (i.mono le) (j.mono le) (k.mono le)
  cont g t z eq hg ht hv h := w.cont g t z eq hg ht hv (h.mono le)
  plot g t z eq hg ht hv h := w.plot g t z eq hg ht hv (h.mono le)

lemma uniform (sm : IsSmoothReal C.W.smooth f) (stay : ∀ x, m x (f x) = x)
    (r : Radius)
    (side : ∀ p, p.1.2.val < r.val → Window C f m 1 (C.side p))
    (loc : ∀ x, ¬ IsCritical C.W.smooth f x →
      ∃ ε : Radius, ∀ᶠ y in 𝓝 x, Window C f m ε.val y)
    (ha : 0 ≤ a) (hb : b ≤ 1) (reg : regular C f a b) : ∃ δ, Short C f a b δ m := by
  let K := (C.side '' {p | p.1.2.val < r.val})ᶜ ∩ slab f a b
  have ck : IsCompact K := (C.compact r).inter_right
    (isClosed_Icc.preimage (RegularSlab.scalarContinuous sm))
  let U := fun ε : Radius => interior {x | Window C f m ε.val x}
  let : Nonempty Radius := ⟨r⟩
  have cov : K ⊆ ⋃ ε, U ε := by
    intro x hx
    obtain ⟨ε,hε⟩ := loc x (reg x hx.2)
    exact mem_iUnion.mpr ⟨ε,mem_interior_iff_mem_nhds.mpr hε⟩
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨min i j,interior_mono ?_,interior_mono ?_⟩
    · exact fun _ h => Window.shrink h (show min i j ≤ i from min_le_left _ _)
    · exact fun _ h => Window.shrink h (show min i j ≤ j from min_le_right _ _)
  obtain ⟨ε,hε⟩ := ck.elim_directed_cover U (fun _ => isOpen_interior) cov dir
  have w (x) (hx : f x ∈ Icc a b) : Window C f m ε.val x := by
    by_cases h : x ∈ C.side '' {p | p.1.2.val < r.val}
    · obtain ⟨p,hp,rfl⟩ := h
      exact (side p hp).shrink ε.property.2.le
    exact interior_subset (hε ⟨h,hx⟩)
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  refine ⟨ε.val,ε.property.1,stay,fun x t h => (w x h.1).time t (sub h.2.1) h.2.2,
    fun x t s i j k => (w x i.1).comp t (sub i.2.1) s (sub j.2.1) i.2.2 j.2.2 k,?_,?_⟩
  · intro Y _ g t z hg ht hv
    exact (w _ hv.self_of_nhds.1).cont g t z rfl hg ht
      (hv.mono fun _ h => sub h.2.1) hv.self_of_nhds.2.2
  · intro n s g t z hg ht hv
    exact (w _ hv.self_of_nhds.1).plot g t z rfl hg ht
      (hv.mono fun _ h => sub h.2.1) hv.self_of_nhds.2.2

lemma plot_congr {n : ℕ} {s : Set (ModelData.Euclidean n)} {g h : s → C.W.X} {z : s}
    (hg : charts C.W.smooth s g z) (e : g =ᶠ[𝓝 z] h) : charts C.W.smooth s h z := by
  refine ⟨hg.1.congr e,?_⟩
  intro c hc hz
  obtain ⟨U,o,u,G,dG,eq⟩ := hg.2 c hc (e.eq_of_nhds.symm ▸ hz)
  exact ⟨U,o,u,G,dG,eq.trans (e.mono fun _ h => congrArg (fun w => (c w).val) h)⟩

variable {r : Radius}

lemma liftSide
    (move : ∀ p, p.1.2.val < r.val → ∀ t : unitInterval,
      m (C.side p) t.val = C.side (p.1,t))
    (p) (hp : p.1.2.val < r.val) [Nonempty ((C.S.X × Radius) × unitInterval)]
    {T : ℝ → unitInterval} (te : ∀ t ∈ Icc (0:ℝ) 1, (T t).val = t)
    {Y : Type*} [TopologicalSpace Y] {g : Y → C.W.X} {z}
    (hg : ContinuousAt g z) (ez : g z = C.side p) :
    let L := Function.invFun C.side
    g =ᶠ[𝓝 z] C.side ∘ L ∘ g ∧ ContinuousAt (L ∘ g) z ∧
    ∀ t : Y → ℝ, (∀ᶠ y in 𝓝 z, t y ∈ Icc (0:ℝ) 1) →
      (fun y => C.side ((L (g y)).1,T (t y))) =ᶠ[𝓝 z] fun y => m (g y) (t y) := by
  intro L
  have atp : L (C.side p) = p := Function.leftInverse_invFun C.chart.1.injective p
  have left : g =ᶠ[𝓝 z] C.side ∘ L ∘ g := by
    have hz : g z ∈ range C.side := ⟨p,ez.symm⟩
    exact (hg.eventually (C.chart.1.isOpen_range.mem_nhds hz)).mono fun _ h =>
      (Function.invFun_eq h).symm
  have lift : ContinuousAt (L ∘ g) z :=
    C.chart.1.isInducing.continuousAt_iff.mpr (hg.congr left)
  refine ⟨left,lift,?_⟩
  intro t hv
  have low : (L (g z)).1.2.val < r.val := by rwa [ez,atp]
  have c : ContinuousAt (fun y => (L (g y)).1.2.val) z :=
    continuous_subtype_val.continuousAt.comp lift.fst.snd
  filter_upwards [left,hv,c.eventually (gt_mem_nhds low)] with y hy h h'
  have E := move (L (g y)) h' (T (t y))
  rw [te _ h,← show g y = C.side (L (g y)) from hy] at E
  exact E.symm

lemma sideWindow
    (height : ∀ p, p.1.2.val < r.val → f (C.side p) = p.2.val)
    (move : ∀ p, p.1.2.val < r.val → ∀ t : unitInterval,
      m (C.side p) t.val = C.side (p.1,t))
    (p) (hp : p.1.2.val < r.val) : Window C f m 1 (C.side p) := by
  classical
  let : Nonempty ((C.S.X × Radius) × unitInterval) := ⟨p⟩
  let L := Function.invFun C.side
  let T : ℝ → unitInterval := fun t => if h : t ∈ Icc (0:ℝ) 1 then ⟨t,h⟩ else 0
  have te (t) (ht : t ∈ Icc (0:ℝ) 1) : (T t).val = t := by simp only [T,dite_eq_left ht]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht _
    rw [← te _ ht,move p hp]
    exact height _ hp
  · intro t ht s hs _ _ _
    rw [← te _ ht,← te _ hs,move p hp,move p hp,move (p.1,T t) hp]
  · intro Y _ g t z ez hg ht hv _
    have hc : ContinuousAt (T ∘ t) z := tendsto_subtype_rng.mpr
      (ht.congr (hv.mono fun y h => (te _ h).symm))
    obtain ⟨_,lift,repr⟩ := liftSide move p hp te hg ez
    exact (C.chart.1.continuous.continuousAt.comp
      (lift.fst.prodMk_nhds hc)).congr (repr t hv)
  · intro n s g t z ez hg ht hv _
    obtain ⟨e,_,repr⟩ := liftSide move p hp te hg.1 ez
    have h := (C.chart.2 _ n s (L ∘ g) z rfl).mpr (plot_congr (C := C) hg e)
    apply plot_congr (C := C) _ (repr t hv)
    apply (C.chart.2 _ n s (fun y => ((L (g y)).1,T (t y))) z rfl).mp
    obtain ⟨U,o,u,G,dG,eq⟩ := ht
    exact ⟨h.1,U,o,u,G,dG,eq.trans (hv.mono fun y h => (te _ h).symm)⟩

lemma alongLine {X : Type u} {f : X → ℝ} {m : X → ℝ → X} {I : Type*}
    (l : I → X) (t : I → ℝ) (mid : ∀ i j, ∃ k, t k = half (t i) (t j))
    (height : ∀ i, f (l i) = t i) (move : ∀ i j, m (l i) (t j) = l j) (i j : I) :
    limitMove f m (l i) (t j) = l j := by
  apply limit_eq
  apply Eventually.of_forall
  intro n
  induction n generalizing i j with
  | zero => exact move i j
  | succ n ih =>
    obtain ⟨k,hk⟩ := mid i j
    rw [repeatMove,double,height,← hk,ih,ih]

structure LocalMotion (C : Region.{u} d) (f : C.W.X → ℝ) (r : Radius) where
  m : C.W.X → ℝ → C.W.X
  stay : ∀ x, m x (f x) = x
  loc : ∀ x, ¬ IsCritical C.W.smooth f x →
    ∃ ε : Radius, ∀ᶠ y in 𝓝 x, Window C f m ε.val y
  w : Radius
  small : w ≤ r
  side : ∀ p, p.1.2.val < w.val → ∀ t : unitInterval, m (C.side p) t.val = C.side (p.1,t)
  left : ∀ x (i j : Ico (0:ℝ) C.left.width), i.val < w.val → j.val < w.val →
    m (C.left.j (x,i)) j.val = C.left.j (x,j)
  right : ∀ x (i j : Ico (0:ℝ) C.right.width), i.val < w.val → j.val < w.val →
    m (C.right.j (x,i)) (1-j.val) = C.right.j (x,j)

lemma collarMid {b w : ℝ} (i j : {s : Ico (0:ℝ) b // s.val < w}) :
    ∃ k : {s : Ico (0:ℝ) b // s.val < w}, k.val.val = half i.val.val j.val.val := by
  exact ⟨⟨⟨_,by constructor <;>
    linarith [i.val.property.1,i.val.property.2,j.val.property.1,j.val.property.2]⟩,
    by dsimp only; linarith [i.property,j.property]⟩,rfl⟩

lemma LocalMotion.height (D : LocalMotion C f r)
    (hm : IsMorse C.W.smooth f)
    (fin : {x | IsCritical C.W.smooth f x}.Finite)
    (inside : ∀ x, IsCritical C.W.smooth f x → x ∉ boundary C.W.smooth)
    (inj : InjOn f {x | IsCritical C.W.smooth f x})
    (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (l : ∀ p, p.2.val < r.val → f (C.left.j p) = p.2.val)
    (u : ∀ p, p.2.val < r.val → f (C.right.j p) = 1 - p.2.val)
    (s : ∀ p, p.1.2.val < r.val →
      f (C.side p) = p.2.val ∧ ¬ IsCritical C.W.smooth f (C.side p)) :
    ∃ H : Height C, H.h = f := by
  have le : D.w.val ≤ r.val := D.small
  have sh (p) (hp : p.1.2.val < D.w.val) := (s p (hp.trans_le le)).1
  let F : Flow C f := assemble hm.1 D.stay
    (fun _ _ => uniform hm.1 D.stay D.w (sideWindow sh D.side) D.loc)
  refine ⟨⟨f,hm,bounds,bot,top,fin,inj,inside,F,D.w,?_,?_⟩,rfl⟩
  · intro t ht
    constructor
    · intro x j hj
      have hj' := hj.trans_lt ht
      refine ⟨l _ (hj'.trans_le le),?_⟩
      rw [← C.left.base x]
      exact alongLine (m := D.m) (f := f)
        (fun i : {s : Ico (0:ℝ) C.left.width // s.val < D.w.val} => C.left.j (x,i.val))
        (fun i => i.val.val) collarMid (fun i => l _ (i.property.trans_le le))
        (fun i j => D.left x _ _ i.property j.property)
        ⟨⟨0,le_rfl,C.left.pos⟩,D.w.property.1⟩ ⟨j,hj'⟩
    · intro x j hj
      have hj' := hj.trans_lt ht
      refine ⟨u _ (hj'.trans_le le),?_⟩
      rw [← C.right.base x]
      refine alongLine (m := D.m) (f := f)
        (fun i : {s : Ico (0:ℝ) C.right.width // s.val < D.w.val} => C.right.j (x,i.val))
        (fun i => 1-i.val.val) ?_ (fun i => u _ (i.property.trans_le le))
        (fun i j => D.right x _ _ i.property j.property)
        ⟨⟨0,le_rfl,C.right.pos⟩,D.w.property.1⟩ ⟨j,hj'⟩
      intro i j
      obtain ⟨k,hk⟩ := collarMid i j
      exact ⟨k,by rw [hk]; unfold half; ring⟩
  · intro p hp t
    refine ⟨sh _ hp,(s _ (hp.trans_le le)).2,fun v => ?_⟩
    refine alongLine (m := D.m) (f := f) (fun t : unitInterval => C.side (p,t))
      Subtype.val ?_ (fun i => sh _ hp) (fun i j => D.side _ hp j) t v
    intro i j
    exact ⟨⟨_,by constructor <;>
      linarith [i.property.1,i.property.2,j.property.1,j.property.2]⟩,rfl⟩

open MaximalFlowData VectorFieldData TangentBundleData
section Interior
variable {U : Set C.W.X} {E : Manifold (d+1) .euclidean U}
  {B : TangentBundleStructure E} {X : SmoothField B} {F : CurveFamily U}

lemma rise (H : IsMaximalFamily X F)
    (speed : ∀ x t, t ∈ (F.interval x).carrier →
      HasDerivAt (fun s => f (F.curve x s).val) 1 t)
    (x : U) (t : ℝ) (ht : t ∈ (F.interval x).carrier) :
    f (F.curve x t).val = f x.val + t := by
  let q := fun s => f (F.curve x s).val - s
  have dq (s) (hs : s ∈ (F.interval x).carrier) : HasDerivAt q 0 s := by
    have h := (speed x s hs).sub (hasDerivAt_id' s)
    rw [sub_self] at h
    exact h
  have k := (F.interval x).ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := q) (fun s h => (dq s h).differentiableAt.differentiableWithinAt)
    (fun s h => by
      rw [fderivWithin_of_isOpen (F.interval x).isOpen h,(dq s h).hasFDerivAt.fderiv]
      simp) ht (H x).1
  simpa [q,(H x).2.1,sub_eq_iff_eq_add] using k

lemma timePlot {n : ℕ} {s : Set (ModelData.Euclidean n)} {g : s → C.W.X} {z : s}
    {t : s → ℝ} (sm : IsSmoothReal C.W.smooth f) (hg : charts C.W.smooth s g z)
    (ht : ambient id s t z) : ambient id s (fun y => t y - f (g y)) z := by
  obtain ⟨V,v,hv,T,st,et⟩ := ht
  obtain ⟨W,w,hw,G,sg,eg⟩ := RegularSlab.scalarPlot sm hg
  refine ⟨V ∩ W,v.inter w,⟨hv,hw⟩,fun z => T z - G z,
    (st.mono inter_subset_left).sub (sg.mono inter_subset_right),?_⟩
  filter_upwards [et,eg] with y i j
  exact congrArg₂ (· - ·) i j

def Follows (f : C.W.X → ℝ) (m : C.W.X → ℝ → C.W.X) (F : CurveFamily U) :=
  ∀ (x : U) (t : ℝ), t - f x.val ∈ (F.interval x).carrier →
    m x.val t = (F.curve x (t - f x.val)).val

lemma repInterior (H : IsMaximalFamily X F) (o : IsOpen U)
    (sm : IsSmoothReal C.W.smooth f) (move : Follows f m F)
    {Y : Type*} [TopologicalSpace Y] {g : Y → C.W.X} {t : Y → ℝ} {z : Y}
    (hg : ContinuousAt g z) (ht : ContinuousAt t z) {p : U} (ez : g z = p.val)
    (dom : t z - f p.val ∈ (F.interval p).carrier) :
    ∃ l : Y → U, l z = p ∧ ContinuousAt l z ∧ g =ᶠ[𝓝 z] Subtype.val ∘ l ∧
      (fun y => (F.curve (l y) (t y - f (g y))).val) =ᶠ[𝓝 z] fun y => m (g y) (t y) := by
  classical
  let l : Y → U := fun y => if h : g y ∈ U then ⟨g y,h⟩ else p
  have el : g =ᶠ[𝓝 z] Subtype.val ∘ l := by
    filter_upwards [hg.eventually (o.mem_nhds (ez.symm ▸ p.property))] with y hy
    change g y ∈ U at hy
    simp only [Function.comp_apply,l,dite_eq_left hy]
  have lp : l z = p := Subtype.ext (el.eq_of_nhds.symm.trans ez)
  have cl : ContinuousAt l z := tendsto_subtype_rng.mpr (hg.congr el)
  refine ⟨l,lp,cl,el,?_⟩
  have c : ContinuousAt (fun y => (t y - f (g y),l y)) z :=
    (ht.sub ((RegularSlab.scalarContinuous sm).continuousAt.comp hg)).prodMk_nhds cl
  have hd : (t z - f (g z),l z) ∈ flowDomain F := by rw [ez,lp]; exact dom
  filter_upwards [el,c.eventually ((JointTopology.Flow.flow.2.1 E B X F H).1.mem_nhds hd)]
    with y hy h
  change g y = (l y).val at hy
  change t y - f (g y) ∈ (F.interval (l y)).carrier at h
  rw [hy] at h ⊢
  exact (move _ _ h).symm

lemma interiorWindow (H : IsMaximalFamily X F) (o : IsOpen U)
    (sm : IsSmoothReal C.W.smooth f) (move : Follows f m F)
    (speed : ∀ x t, t ∈ (F.interval x).carrier →
      HasDerivAt (fun s => f (F.curve x s).val) 1 t)
    (plots : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (g : s → U) (x : s),
      charts E s g x ↔ RegularSlab.restricted C.W.smooth U s g x)
    (p : U) : ∃ ε : Radius, ∀ᶠ y in 𝓝 p.val, Window C f m ε.val y := by
  obtain ⟨op,sp⟩ := JointTopology.Flow.flow.2.1 E B X F H
  obtain ⟨I,i,V,v,sub⟩ := mem_nhds_prod_iff.mp (op.mem_nhds
    (show ((0:ℝ),p) ∈ flowDomain F from (H p).1))
  obtain ⟨ρ,hρ,bρ⟩ := Metric.mem_nhds_iff.mp i
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hρ zero_lt_one)
  refine ⟨⟨ε,hε,(lt_min_iff.mp he).2⟩,?_⟩
  rw [← o.isOpenEmbedding_subtypeVal.map_nhds_eq p,eventually_map]
  filter_upwards [v] with x hx
  have dom (t) (ht : near ε (f x.val) t) : t - f x.val ∈ (F.interval x).carrier := by
    apply sub (a := (t-f x.val,x))
    refine ⟨bρ ?_,hx⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2,(lt_min_iff.mp he).1]
  have time (t) (ht : near ε (f x.val) t) :
      f (F.curve x (t-f x.val)).val = t := by
    rw [rise H speed _ _ (dom t ht)]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro t _ h
    rw [move x t (dom t h),time t h]
  · intro t _ s _ h k _
    have add : t-f x.val + (s-t) = s-f x.val := by ring
    obtain ⟨tr,law⟩ := JointTopology.Flow.flow.2.2.1 E B X F H x _ (dom t h)
    have ok : s-t ∈ (F.interval (F.curve x (t-f x.val))).carrier := by
      rw [tr,mem_ofPred_eq,add]
      exact dom s k
    rw [move x t (dom t h),move x s (dom s k),move _ s (by rw [time t h]; exact ok),
      time t h,law _ (by rw [add]; exact dom s k),add]
  · intro Y _ g t z ez hg ht _ h
    obtain ⟨l,lp,cl,_,eq⟩ := repInterior H o sm move hg ht ez (dom _ h)
    have hs := sp (t z - f (g z),l z) (by rw [ez,lp]; exact dom _ h)
    have c : ContinuousAt (fun y => (t y - f (g y),l y)) z :=
      (ht.sub ((RegularSlab.scalarContinuous sm).continuousAt.comp hg)).prodMk_nhds cl
    have cc := hs.1.comp (f := fun y => (t y - f (g y),l y)) c
    exact (continuous_subtype_val.continuousAt.comp cc).congr eq
  · intro n s g t z ez hg ht _ h
    have ct : ContinuousAt t z := by
      obtain ⟨W,w,hw,T,st,et⟩ := ht
      exact ((st.continuousOn.continuousAt (w.mem_nhds hw)).comp
        continuous_subtype_val.continuousAt).congr et
    obtain ⟨l,lp,_,el,eq⟩ := repInterior H o sm move hg.1 ct ez (dom _ h)
    have hl := (plots s l z).mpr (plot_congr (C := C) hg el)
    have hs := sp (t z - f (g z),l z) (by rw [ez,lp]; exact dom _ h)
    exact plot_congr (C := C) ((plots s _ z).mp
      (RegularSlab.flowPlot (timePlot sm hg ht) hl hs)) eq

end Interior

section Ends
variable {bdy : Body.{u} d} {i : bdy.X → C.W.X}
  (L : Collar bdy.smooth C.W i)

lemma liftEnd
    (move : ∀ x (i j : Ico (0:ℝ) L.width), i.val < r.val → j.val < r.val →
      m (L.j (x,i)) j.val = L.j (x,j))
    (p) (hp : p.2.val < r.val) [Nonempty (bdy.X × Ico (0:ℝ) L.width)]
    {T : ℝ → Ico (0:ℝ) L.width} (te : ∀ t ∈ Ico (0:ℝ) L.width, (T t).val = t)
    {Y : Type*} [TopologicalSpace Y] {g : Y → C.W.X} {z : Y}
    (hg : ContinuousAt g z) (ez : g z = L.j p) :
    let R := Function.invFun L.j
    g =ᶠ[𝓝 z] L.j ∘ R ∘ g ∧ ContinuousAt (R ∘ g) z ∧
    ∀ t : Y → ℝ, (∀ᶠ y in 𝓝 z, t y ∈ Ico (0:ℝ) L.width ∧ t y < r.val) →
      (fun y => L.j ((R (g y)).1,T (t y))) =ᶠ[𝓝 z] fun y => m (g y) (t y) := by
  intro R
  have atp : R (L.j p) = p := Function.leftInverse_invFun L.product.1.injective p
  have left : g =ᶠ[𝓝 z] L.j ∘ R ∘ g := by
    have hz : g z ∈ range L.j := ⟨p,ez.symm⟩
    exact (hg.eventually (L.product.1.isOpen_range.mem_nhds hz)).mono fun _ h =>
      (Function.invFun_eq h).symm
  have lift : ContinuousAt (R ∘ g) z :=
    L.product.1.isInducing.continuousAt_iff.mpr (hg.congr left)
  refine ⟨left,lift,?_⟩
  intro t hv
  have low : (R (g z)).2.val < r.val := by rwa [ez,atp]
  have c : ContinuousAt (fun y => (R (g y)).2.val) z :=
    continuous_subtype_val.continuousAt.comp lift.snd
  filter_upwards [left,hv,c.eventually (gt_mem_nhds low)] with y hy h h'
  have E := move (R (g y)).1 (R (g y)).2 (T (t y)) h' (by rw [te _ h.1]; exact h.2)
  rw [te _ h.1,← show g y = L.j ((R (g y)).1,(R (g y)).2) from hy] at E
  exact E.symm

lemma endWindow
    (height : ∀ p, p.2.val < r.val → f (L.j p) = p.2.val)
    (move : ∀ x (i j : Ico (0:ℝ) L.width), i.val < r.val → j.val < r.val →
      m (L.j (x,i)) j.val = L.j (x,j))
    (p) (hδ : δ > 0) (hp : p.2.val + δ < min L.width r.val) :
    Window C f m δ (L.j p) := by
  classical
  let : Nonempty (bdy.X × Ico (0:ℝ) L.width) := ⟨p⟩
  let R := Function.invFun L.j
  let T : ℝ → Ico (0:ℝ) L.width := fun t =>
    if h : t ∈ Ico (0:ℝ) L.width then ⟨t,h⟩ else ⟨0,le_rfl,L.pos⟩
  have te (t) (ht : t ∈ Ico (0:ℝ) L.width) : (T t).val = t := by simp only [T,dite_eq_left ht]
  have low := (lt_add_of_pos_right p.2.val hδ).trans (lt_min_iff.mp hp).2
  have ok (t) (ht : t ∈ Icc (0:ℝ) 1) (h : near δ (f (L.j p)) t) :
      t ∈ Ico (0:ℝ) L.width ∧ t < r.val := by
    rw [height p low] at h
    exact ⟨⟨ht.1,by linarith [h.2,(lt_min_iff.mp hp).1]⟩,
      by linarith [h.2,(lt_min_iff.mp hp).2]⟩
  have val (t) (ht : t ∈ Icc (0:ℝ) 1) (h : near δ (f (L.j p)) t) :
      m (L.j p) t = L.j (p.1,T t) ∧ (T t).val = t ∧ (T t).val < r.val := by
    obtain ⟨u,v⟩ := ok t ht h
    have l : (T t).val < r.val := by rw [te _ u]; exact v
    exact ⟨by simpa only [te _ u] using move p.1 p.2 (T t) low l,te _ u,l⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht h
    obtain ⟨e,u,v⟩ := val t ht h
    rw [e,height _ v,u]
  · intro t ht s hs h k _
    obtain ⟨e,u,v⟩ := val t ht h
    obtain ⟨a,b,c⟩ := val s hs k
    rw [e,a]
    simpa only [b] using move p.1 (T t) (T s) v c
  · intro Y _ g t z ez hg ht hv h
    have h0 := ok _ hv.self_of_nhds h
    have hv' := hv.and ((ht.eventually (gt_mem_nhds h0.1.2)).and (ht.eventually (gt_mem_nhds h0.2)))
    have hV : ∀ᶠ y in 𝓝 z, t y ∈ Ico (0:ℝ) L.width ∧ t y < r.val :=
      hv'.mono fun _ a => ⟨⟨a.1.1,a.2.1⟩,a.2.2⟩
    have hc : ContinuousAt (T ∘ t) z := tendsto_subtype_rng.mpr
      (ht.congr (hV.mono fun y h => (te _ h.1).symm))
    obtain ⟨_,lift,repr⟩ := liftEnd L move p low te hg ez
    exact (L.product.1.continuous.continuousAt.comp
      (lift.fst.prodMk_nhds hc)).congr (repr t hV)
  · intro n s g t z ez hg ht hv h
    obtain ⟨e,_,repr⟩ := liftEnd L move p low te hg.1 ez
    have hg' := (L.product.2 _ n s (R ∘ g) z rfl).mpr (plot_congr (C := C) hg e)
    obtain ⟨U,o,u,G,dG,eq⟩ := ht
    have ct : ContinuousAt t z := ((dG.continuousOn.continuousAt (o.mem_nhds u)).comp
      continuous_subtype_val.continuousAt).congr eq
    have h0 := ok _ hv.self_of_nhds h
    have hv' := hv.and ((ct.eventually (gt_mem_nhds h0.1.2)).and (ct.eventually (gt_mem_nhds h0.2)))
    have hV : ∀ᶠ y in 𝓝 z, t y ∈ Ico (0:ℝ) L.width ∧ t y < r.val :=
      hv'.mono fun _ a => ⟨⟨a.1.1,a.2.1⟩,a.2.2⟩
    apply plot_congr (C := C) _ (repr t hV)
    apply (L.product.2 _ n s (fun y => ((R (g y)).1,T (t y))) z rfl).mp
    exact ⟨hg'.1,U,o,u,G,dG,eq.trans (hV.mono fun y h => (te _ h.1).symm)⟩

lemma endLocal
    (height : ∀ p, p.2.val < r.val → f (L.j p) = p.2.val)
    (move : ∀ x (i j : Ico (0:ℝ) L.width), i.val < r.val → j.val < r.val →
      m (L.j (x,i)) j.val = L.j (x,j))
    (x : bdy.X) : ∃ ε : Radius, ∀ᶠ y in 𝓝 (i x), Window C f m ε.val y := by
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min L.pos r.property.1)
  refine ⟨⟨ε,hε,(lt_min_iff.mp he).2.trans r.property.2⟩,?_⟩
  rw [← L.base x,← L.product.1.map_nhds_eq,eventually_map]
  have c : Continuous (fun p : bdy.X × Ico (0:ℝ) L.width => p.2.val + ε) := by fun_prop
  exact (c.continuousAt.eventually (gt_mem_nhds (by simpa using he :
    (0:ℝ) + ε < min L.width r.val))).mono fun p => endWindow L height move p hε
end Ends

lemma reflectWindow {x : C.W.X}
    (h : Window C (fun x => 1-f x) (fun x t => m x (1-t)) δ x) :
    Window C f m δ x := by
  have refl (s t : ℝ) (h : near δ s t) : near δ (1-s) (1-t) := by
    constructor <;> linarith [h.1,h.2]
  have mem (s) (hs : s ∈ Icc (0:ℝ) 1) : 1-s ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [hs.1,hs.2]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht k
    have e := h.time _ (mem _ ht) (refl _ _ k)
    simp only [sub_sub_cancel] at e
    linarith
  · intro t ht s hs i j k
    simpa only [sub_sub_cancel] using h.comp _ (mem _ ht) _ (mem _ hs)
      (refl _ _ i) (refl _ _ j) (refl _ _ k)
  · intro Y _ g t z ez hg ht hv k
    simpa only [sub_sub_cancel] using h.cont g (fun y => 1-t y) z ez hg
      (continuousAt_const.sub ht) (hv.mono fun _ h => mem _ h) (refl _ _ k)
  · intro n s g t z ez hg ht hv k
    obtain ⟨U,o,u,T,dT,eT⟩ := ht
    have rt : ambient id s (fun y => 1-t y) z :=
      ⟨U,o,u,fun w => 1-T w,contDiffOn_const.sub dT,eT.mono fun _ e => congrArg (1-·) e⟩
    simpa only [sub_sub_cancel] using h.plot g _ z ez hg rt
      (hv.mono fun _ h => mem _ h) (refl _ _ k)

def core (C : Region.{u} d) (f : C.W.X → ℝ) :=
  {x | ¬ IsCritical C.W.smooth f x} \ boundary C.W.smooth

lemma localMotionOfField
    (sm : IsSmoothReal C.W.smooth f)
    (l : ∀ p, p.2.val < r.val → f (C.left.j p) = p.2.val)
    (u : ∀ p, p.2.val < r.val → f (C.right.j p) = 1 - p.2.val)
    (o : IsOpen (core C f))
    {E : Manifold (d+1) .euclidean (core C f)}
    (plots : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (g : s → core C f) (x : s),
      charts E s g x ↔ RegularSlab.restricted C.W.smooth (core C f) s g x)
    {B : TangentBundleStructure E} {X : SmoothField B} {F : CurveFamily (core C f)}
    (H : IsMaximalFamily X F)
    (speed : ∀ x t, t ∈ (F.interval x).carrier →
      HasDerivAt (fun s => f (F.curve x s).val) 1 t)
    (move : Follows f m F) (stay : ∀ x, m x (f x) = x)
    (w : Radius) (small : w ≤ r)
    (side : ∀ p, p.1.2.val < w.val → ∀ t : unitInterval, m (C.side p) t.val = C.side (p.1,t))
    (left : ∀ x (i j : Ico (0:ℝ) C.left.width), i.val < w.val → j.val < w.val →
      m (C.left.j (x,i)) j.val = C.left.j (x,j))
    (right : ∀ x (i j : Ico (0:ℝ) C.right.width), i.val < w.val → j.val < w.val →
      m (C.right.j (x,i)) (1-j.val) = C.right.j (x,j)) :
    Nonempty (LocalMotion C f r) := by
  refine ⟨⟨m,stay,?_,w,small,side,left,right⟩⟩
  intro x reg
  by_cases bd : x ∈ boundary C.W.smooth
  · rw [← C.ends] at bd
    rcases bd with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact endLocal (C := C) C.left (fun p h => l p (h.trans_le small)) left y
    obtain ⟨ε,hε⟩ := endLocal (C := C) (f := fun x => 1-f x) (m := fun x t => m x (1-t))
      C.right (fun p h => by rw [u p (h.trans_le small),sub_sub_cancel]) right y
    exact ⟨ε,hε.mono fun _ h => reflectWindow h⟩
  exact interiorWindow H o sm move speed plots ⟨x,reg,bd⟩


/-- The three coordinate prescriptions, with both ends of a move in the
same strip. The source point need not be on a boundary face. -/
inductive Marked (C : Region.{u} d) (w : Radius) : C.W.X → ℝ → C.W.X → Prop
  | low (x) (i j : Ico (0:ℝ) C.left.width) (hi : i.val < w.val) (hj : j.val < w.val) :
    Marked C w (C.left.j (x,i)) j.val (C.left.j (x,j))
  | high (x) (i j : Ico (0:ℝ) C.right.width) (hi : i.val < w.val) (hj : j.val < w.val) :
    Marked C w (C.right.j (x,i)) (1-j.val) (C.right.j (x,j))
  | vertical (p : C.S.X × Radius) (hp : p.2.val < w.val) (i j : unitInterval) :
    Marked C w (C.side (p,i)) j.val (C.side (p,j))

structure Strips (C : Region.{u} d) (f : C.W.X → ℝ) (w : Radius) : Prop where
  sep : w.val + w.val ≤ 1
  low : ∀ p, p.2.val < w.val → f (C.left.j p) = p.2.val
  high : ∀ p, p.2.val < w.val → f (C.right.j p) = 1 - p.2.val
  side : ∀ p, p.1.2.val < w.val → f (C.side p) = p.2.val
  bottom : ∀ p : C.S.X × Radius, p.2.val < w.val →
    ∀ (s : Ico (0:ℝ) C.left.width) (t : unitInterval), s.val < w.val → t.val = s.val →
      C.left.j (C.bottom p,s) = C.side (p,t)
  top : ∀ p : C.S.X × Radius, p.2.val < w.val →
    ∀ (s : Ico (0:ℝ) C.right.width) (t : unitInterval), s.val < w.val → t.val = 1-s.val →
      C.right.j (C.top p,s) = C.side (p,t)

variable {w : Radius}

lemma stripsExist
    (l : ∀ p, p.2.val < r.val → f (C.left.j p) = p.2.val)
    (u : ∀ p, p.2.val < r.val → f (C.right.j p) = 1 - p.2.val)
    (s : ∀ p, p.1.2.val < r.val → f (C.side p) = p.2.val) :
    ∃ w ≤ r, Strips C f w := by
  obtain ⟨q,hq⟩ := C.corners
  obtain ⟨b,p,h⟩ := exists_between (lt_min (lt_min q.property.1 r.property.1)
    (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨hq',hr⟩ := lt_min_iff.mp h₁
  exact ⟨⟨b,p,hr.trans r.property.2⟩,hr.le,by change b+b ≤ 1; linarith,
    fun x h => l x (h.trans hr),fun x h => u x (h.trans hr),fun x h => s x (h.trans hr),
    fun x h i j hi => (hq x (h.trans hq')).1 i j (hi.trans hq'),
    fun x h i j hi => (hq x (h.trans hq')).2 i j (hi.trans hq')⟩

lemma Strips.stationary (D : Strips C f w) {x t y} (h : Marked C w x t y)
    (ht : t = f x) : y = x := by
  cases h with
  | low x i j hi hj =>
    rw [D.low _ hi] at ht
    rw [show j = i from Subtype.ext ht]
  | high x i j hi hj =>
    rw [D.high _ hi] at ht
    rw [show j = i from Subtype.ext (by linarith)]
  | vertical p hp i j =>
    rw [D.side _ hp] at ht
    rw [show j = i from Subtype.ext ht]

lemma Strips.uniqueLow (D : Strips C f w) (x) (i j : Ico (0:ℝ) C.left.width)
    (hi : i.val < w.val) (hj : j.val < w.val) {a t b}
    (h : Marked C w a t b) (ha : C.left.j (x,i) = a) (ht : j.val = t) :
    C.left.j (x,j) = b := by
  cases h with
  | low y u v hu hv =>
    have e := congrArg Prod.fst (C.left.product.1.injective ha)
    exact congrArg C.left.j (Prod.ext e (Subtype.ext ht))
  | high y u v hu hv =>
    have e := congrArg f ha
    rw [D.low _ hi,D.high _ hu] at e
    linarith [D.sep]
  | vertical p hp u v =>
    have e := congrArg f ha
    rw [D.low _ hi,D.side _ hp] at e
    have ex : x = C.bottom p := congrArg Prod.fst
      (C.left.product.1.injective (ha.trans (D.bottom p hp i u hi e.symm).symm))
    rw [ex]
    exact D.bottom p hp j v hj ht.symm

lemma Strips.uniqueHigh (D : Strips C f w) (x) (i j : Ico (0:ℝ) C.right.width)
    (hi : i.val < w.val) (hj : j.val < w.val) {a t b}
    (h : Marked C w a t b) (ha : C.right.j (x,i) = a) (ht : 1-j.val = t) :
    C.right.j (x,j) = b := by
  cases h with
  | high y u v hu hv =>
    have e := congrArg Prod.fst (C.right.product.1.injective ha)
    exact congrArg C.right.j (Prod.ext e (Subtype.ext (by linarith)))
  | low y u v hu hv =>
    have e := congrArg f ha
    rw [D.high _ hi,D.low _ hu] at e
    linarith [D.sep]
  | vertical p hp u v =>
    have e := congrArg f ha
    rw [D.high _ hi,D.side _ hp] at e
    have ex : x = C.top p := congrArg Prod.fst
      (C.right.product.1.injective (ha.trans (D.top p hp i u hi e.symm).symm))
    rw [ex]
    exact D.top p hp j v hj ht.symm

lemma Strips.unique (D : Strips C f w) {x t y z} (h : Marked C w x t y)
    (k : Marked C w x t z) : y = z := by
  suffices ∀ a b, Marked C w a b z → x = a → t = b → y = z from this x t k rfl rfl
  intro a b g ha ht
  cases h with
  | low x i j hi hj => exact D.uniqueLow x i j hi hj g ha ht
  | high x i j hi hj => exact D.uniqueHigh x i j hi hj g ha ht
  | vertical p hp i j =>
    cases g with
    | low x u v hu hv => exact (D.uniqueLow x u v hu hv (.vertical p hp i j) ha.symm ht.symm).symm
    | high x u v hu hv => exact (D.uniqueHigh x u v hu hv (.vertical p hp i j) ha.symm ht.symm).symm
    | vertical q hq u v =>
      have e : p = q := congrArg Prod.fst (C.chart.1.injective ha)
      exact congrArg C.side (Prod.ext e (Subtype.ext ht))

section
variable {E : Manifold (d+1) .euclidean (core C f)}
  {B : TangentBundleStructure E} {X : SmoothField B} {F : CurveFamily (core C f)}

def Tracks (C : Region.{u} d) (f : C.W.X → ℝ) (w : Radius)
    (F : CurveFamily (core C f)) : Prop :=
  ∀ (x : core C f) (t : ℝ), t - f x.val ∈ (F.interval x).carrier →
    ∀ y, Marked C w x.val t y → (F.curve x (t - f x.val)).val = y

lemma mergePrescriptions (D : Strips C f w) (H : IsMaximalFamily X F)
    (tr : Tracks C f w F) :
    ∃ m : C.W.X → ℝ → C.W.X, Follows f m F ∧ (∀ x, m x (f x) = x) ∧
      ∀ x t y, Marked C w x t y → m x t = y := by
  classical
  let raw := fun (x : C.W.X) t =>
    if hx : x ∈ core C f then (F.curve ⟨x,hx⟩ (t-f x)).val else x
  let m := fun (x : C.W.X) t =>
    if h : ∃ y, Marked C w x t y then h.choose else raw x t
  refine ⟨m,?_,?_,?_⟩
  · intro x t ht
    unfold m
    split
    · next h => exact (tr x t ht _ h.choose_spec).symm
    · simp only [raw,dite_eq_left x.property]
  · intro x
    unfold m
    split
    · next h => exact D.stationary h.choose_spec rfl
    · unfold raw
      split
      · next hx => rw [sub_self,(H ⟨x,hx⟩).2.1]
      · rfl
  intro x t y hy
  have e : ∃ y, Marked C w x t y := ⟨y,hy⟩
  rw [show m x t = e.choose from dite_eq_left e]
  exact D.unique e.choose_spec hy

lemma motionOfTracks (D : Strips C f w) (sm : IsSmoothReal C.W.smooth f)
    (o : IsOpen (core C f))
    (plots : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (g : s → core C f) (x : s),
      charts E s g x ↔ RegularSlab.restricted C.W.smooth (core C f) s g x)
    (H : IsMaximalFamily X F)
    (speed : ∀ x t, t ∈ (F.interval x).carrier →
      HasDerivAt (fun s => f (F.curve x s).val) 1 t)
    (tr : Tracks C f w F) : Nonempty (LocalMotion C f w) := by
  obtain ⟨m,move,stay,marked⟩ := mergePrescriptions D H tr
  exact localMotionOfField sm D.low D.high o plots H speed move stay w le_rfl
    (fun p hp t => marked _ _ _ (.vertical p.1 hp p.2 t))
    (fun x i j hi hj => marked _ _ _ (.low x i j hi hj))
    (fun x i j hi hj => marked _ _ _ (.high x i j hi hj))
end

open VectorFields Collars IntegralCurveData

/-- A unit field on the open regular interior, before prescribing the
three collar germs. -/
structure InteriorField (C : Region.{u} d) (f : C.W.X → ℝ) where
  E : Manifold (d+1) .euclidean (core C f)
  plots : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (g : s → core C f) (x : s),
    charts E s g x ↔ RegularSlab.restricted C.W.smooth (core C f) s g x
  B : TangentBundleStructure E
  u : GlobalSmooth E
  scalar : u.val = f ∘ Subtype.val
  X : SmoothField B
  unit : ∀ x, RegularSlab.action u x (X.val x) = 1

lemma coreOpen (sm : IsSmoothReal C.W.smooth f) : IsOpen (core C f) :=
  (RegularSlab.regularOpen sm).inter (isClosed_intrinsicBoundary C.W.smooth).isOpen_compl

lemma interiorField (sm : IsSmoothReal C.W.smooth f) : Nonempty (InteriorField C f) := by
  obtain ⟨E,s,h,p⟩ := RegularSlab.regularDomain sm (core C f) (coreOpen sm)
    (disjoint_left.mpr fun _ hx => hx.2) (fun _ hx => hx.1)
  obtain ⟨B⟩ := TangentBundle.exists_bundle E
  let u : GlobalSmooth E := ⟨_,(mem_globalSmoothAlgebra_iff E _).mpr s⟩
  obtain ⟨X,hu⟩ := RegularSlab.unitField B u h
  exact ⟨E,p,B,u,rfl,X,hu⟩

/-- Only marked pairs in the open regular interior need an integral curve.
The maximal flow never reaches an endpoint at an interior time. -/
def InteriorField.Adapted (A : InteriorField C f) (w : Radius) : Prop :=
  ∀ (x : core C f) (t : ℝ) (y : C.W.X), Marked C w x.val t y → t ∈ Ioo (0:ℝ) 1 →
    ∃ (I : D13Unified.OpenTimeInterval) (γ : ℝ → core C f), 0 ∈ I.carrier ∧ γ 0 = x ∧
      IsIntegralCurveOn A.X I.carrier γ ∧ t - f x.val ∈ I.carrier ∧
      (γ (t - f x.val)).val = y

lemma InteriorField.motion (A : InteriorField C f) (sm : IsSmoothReal C.W.smooth f)
    (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (D : Strips C f w) (adapted : A.Adapted w) : Nonempty (LocalMotion C f w) := by
  obtain ⟨F,H⟩ := JointTopology.Flow.flow.1 A.E A.B A.X
  have speed := RegularSlab.speedOfUnit H A.u A.unit
  rw [A.scalar] at speed
  apply motionOfTracks D sm (coreOpen sm) A.plots H speed
  intro x t ht y h
  have e : f (F.curve x (t-f x.val)).val = t := by
    rw [rise H speed _ _ ht]
    ring
  have strict : t ∈ Ioo (0:ℝ) 1 := by
    let z := F.curve x (t-f x.val)
    have hz := z.property.2
    rw [← C.ends,← bot,← top] at hz
    rw [← e]
    exact ⟨lt_of_le_of_ne (bounds z.val).1 (fun a => hz (.inl a.symm)),
      lt_of_le_of_ne (bounds z.val).2 (fun a => hz (.inr a))⟩
  obtain ⟨I,γ,h0,hx,hγ,hd,hy⟩ := adapted x t y h strict
  exact (congrArg Subtype.val (((H x).2.2.2 I γ h0 hx hγ).2 hd)).trans hy

end Transport
end IndexGeometry.TOP08.SideMorse
end
noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Transport
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds
open VectorFields VectorFieldData TangentBundleData
open scoped ContDiff
universe u

section Displacement
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {E : Manifold n .euclidean M}

/-- A displacement based at the identity, smooth jointly near elapsed time zero. -/
structure Shift (E : Manifold n .euclidean M) where
  q : M → ℝ → M
  zero : ∀ x, q x 0 = x
  plot : ∀ {k : ℕ} {s : Set (ModelData.Euclidean k)} (g : s → M) (t : s → ℝ) (z : s),
    charts E s g z → ambient id s t z → t z = 0 → charts E s (fun y => q (g y) (t y)) z

local notation "V" => ModelData.Euclidean
private def pack (x : V n) (t : ℝ) : V (n+1) := Fin.cons t x
private lemma smoothPack : ContDiff ℝ ∞ (fun p : V n × ℝ => pack p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiff_snd
  | succ i => exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst

/-- Test the displacement on an inverse chart with an extra coordinate for time. -/
lemma Shift.localForm (Q : Shift E) (g : GlobalSmooth E) (p : M)
    (e : ModelData.ModelChart n .euclidean M) (he : e ∈ E.smoothStructure.val)
    (hp : p ∈ e.source) :
    ∃ G : V (n+1) → ℝ, ∃ U, IsOpen U ∧ pack (e p).val 0 ∈ U ∧ ContDiffOn ℝ ∞ G U ∧
      ∀ᶠ x in 𝓝 p, (fun t => G (pack (e x).val t)) =ᶠ[𝓝 0] fun t => g.val (Q.q x t) := by
  let s : Set (V (n+1)) := univ
  let z : s := ⟨pack (e p).val 0,mem_univ _⟩
  let b : s → ModelData.ModelSpace n .euclidean := fun y => ⟨fun i => y.val i.succ,mem_univ _⟩
  have bz : b z = e p := by ext i; rfl
  have bt : b z ∈ e.target := bz.symm ▸ e.map_source hp
  have cb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  have ch : charts E s (e.symm ∘ b) z := by
    apply (DGlue.testChart E he s _ z (e.map_target bt)).mpr
    refine ⟨(e.symm.continuousAt bt).comp cb.continuousAt,univ,isOpen_univ,mem_univ _,
      fun y i => y i.succ,(contDiff_pi.mpr fun i : Fin n =>
        contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.succ).contDiffOn,?_⟩
    filter_upwards [cb.continuousAt.eventually (e.open_target.mem_nhds bt)] with y hy
    exact congrArg Subtype.val (e.right_inv hy).symm
  have h := Q.plot _ (fun y => y.val 0) z ch
    ⟨univ,isOpen_univ,mem_univ _,fun y => y 0,
      (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) 0).contDiffOn,EventuallyEq.rfl⟩ rfl
  obtain ⟨U,o,u,G,sG,eq⟩ := RegularSlab.scalarPlot
    (S := E) ((mem_globalSmoothAlgebra_iff E _).mp g.property) h
  refine ⟨G,U,o,u,sG,?_⟩
  let l := fun a : M × ℝ => (⟨pack (e a.1).val a.2,mem_univ _⟩ : s)
  have cl : ContinuousAt l (p,0) := by
    apply tendsto_subtype_rng.mpr
    exact smoothPack.continuous.continuousAt.comp
      ((continuous_subtype_val.continuousAt.comp ((e.continuousAt hp).comp
        continuous_fst.continuousAt)).prodMk_nhds continuous_snd.continuousAt)
  have hl : ∀ᶠ a in 𝓝 (p,(0:ℝ)), G (pack (e a.1).val a.2) = g.val (Q.q a.1 a.2) := by
    filter_upwards [cl.eventually eq,continuous_fst.continuousAt.eventually
      (e.open_source.mem_nhds hp)] with a ha hs
    change G (pack (e a.1).val a.2) = g.val (Q.q (e.symm (e a.1)) a.2) at ha
    rwa [e.left_inv hs] at ha
  obtain ⟨I,hi,J,hj,sub⟩ := mem_nhds_prod_iff.mp hl
  filter_upwards [hi] with x hx
  exact Eventually.mono hj fun t ht => sub (show (x,t) ∈ I ×ˢ J from ⟨hx,ht⟩)


private lemma packDeriv (x : V n) : HasDerivAt (pack x) (pack (0 : V n) 1) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hasDerivAt_id' _
  | succ i => exact hasDerivAt_const _ (x i)

lemma Shift.rate (Q : Shift E) (g : GlobalSmooth E) :
    IsSmoothReal E (fun p => deriv (fun t => g.val (Q.q p t)) 0) ∧
    ∀ p, ContDiffAt ℝ ∞ (fun t => g.val (Q.q p t)) 0 := by
  suffices ∀ p, ScalarContDiffAt (⊤ : ℕ∞) E.smoothStructure.val
      (fun y => deriv (fun t => g.val (Q.q y t)) 0) p ∧
      ContDiffAt ℝ ∞ (fun t => g.val (Q.q p t)) 0 from
    ⟨fun p => (this p).1,fun p => (this p).2⟩
  intro p
  obtain ⟨e,he,hp⟩ := E.smoothStructure.property.1.1 p
  obtain ⟨G,U,o,u,sG,eq⟩ := Q.localForm g p e he hp
  let b := fun x : V n => pack x 0
  have sb : ContDiff ℝ ∞ b := smoothPack.comp (contDiff_id.prodMk contDiff_const)
  constructor
  · apply scalarContDiffAt_of_chart E.smoothStructure.property.1 he hp
    have s : ContDiffOn ℝ ∞ (fderiv ℝ G) U := sG.fderiv_of_isOpen o (by simp)
    refine ⟨b ⁻¹' U,o.preimage sb.continuous,u,
      fun x => fderiv ℝ G (b x) (pack (0 : V n) 1),
      (s.comp sb.contDiffOn (mapsTo_preimage _ _)).clm_apply contDiffOn_const,?_⟩
    have c : ContinuousAt (fun y => b (e y).val) p := sb.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hp))
    filter_upwards [eq,c.eventually (o.mem_nhds u)] with y hy h
    have hd := (sG.contDiffAt (o.mem_nhds h)).differentiableAt (by simp)
    exact ((hd.hasFDerivAt.comp_hasDerivAt 0 (packDeriv (e y).val)).deriv.symm).trans hy.deriv_eq
  · have sp : ContDiff ℝ ∞ (pack (e p).val) := smoothPack.comp (contDiff_const.prodMk contDiff_id)
    exact ((sG.contDiffAt (o.mem_nhds u)).comp 0 sp.contDiffAt).congr_of_eventuallyEq
      eq.self_of_nhds.symm

/-- The derivative of pullback at time zero acts on the global smooth algebra. -/
def Shift.D (Q : Shift E) : RealDerivation E where
  toFun g := ⟨_,(mem_globalSmoothAlgebra_iff E _).mpr (Q.rate g).1⟩
  map_add' g h := by
    apply Subtype.ext
    funext x
    exact deriv_add (((Q.rate g).2 x).differentiableAt (by simp))
      (((Q.rate h).2 x).differentiableAt (by simp))
  map_smul' c g := by
    apply Subtype.ext
    funext x
    exact deriv_const_mul c (((Q.rate g).2 x).differentiableAt (by simp))
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    exact deriv_const (0:ℝ) (1:ℝ)
  leibniz' g h := by
    apply Subtype.ext
    funext x
    have k := deriv_mul (((Q.rate g).2 x).differentiableAt (by simp))
      (((Q.rate h).2 x).differentiableAt (by simp))
    rw [Q.zero,add_comm,mul_comm (deriv _ _)] at k
    exact k

lemma Shift.integral (Q : Shift E) {B : TangentBundleStructure E} {D : RealDerivation E}
    {I : Set ℝ} {γ : ℝ → M} (o : IsOpen I) (c : ContinuousOn γ I)
    (eq : ∀ t ∈ I, (fun s => γ (t+s)) =ᶠ[𝓝 0] Q.q (γ t))
    (same : ∀ t ∈ I, ∀ g, (D g).val (γ t) = (Q.D g).val (γ t)) :
    IntegralCurveData.IsIntegralCurveOn (fieldOfDerivation E B D) I γ := by
  refine ⟨c,?_⟩
  intro t ht e he hp
  obtain ⟨U,op,u,sub,g,hg,coeff⟩ := coefficients_of_represents E B _ D
    (fieldOfDerivation_represents E B D) e he (γ t) hp
  have aux (i : Fin n) :
      ContDiffAt ℝ ∞ (fun s => (e (γ s)).val i) t ∧
      HasDerivAt (fun s => (e (γ s)).val i) ((D (g i)).val (γ t)) t := by
    let a := fun s => (g i).val (Q.q (γ t) s)
    have sa : ContDiffAt ℝ ∞ a 0 := (Q.rate (g i)).2 _
    have z : t-t = 0 := sub_self _
    have st : ContDiffAt ℝ ∞ a (t-t) := z.symm ▸ sa
    have h : (fun s => (e (γ s)).val i) =ᶠ[𝓝 t] (a ∘ fun s => s-t) := by
      have ct : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
        rw [← z]
        exact (continuousAt_id.sub continuousAt_const : ContinuousAt (fun s : ℝ => s-t) t)
      filter_upwards [ct.eventually (eq t ht),(c.continuousAt (o.mem_nhds ht)).eventually
        (op.mem_nhds u)] with y hy hu
      change (e (γ y)).val i = (g i).val (Q.q (γ t) (y-t))
      rw [← hy,add_sub_cancel,hg i hu]
    refine ⟨(st.comp (f := fun s => s-t) t (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq h,?_⟩
    have hd := (st.differentiableAt (by simp)).hasDerivAt.comp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
    rw [mul_one,z] at hd
    rw [same t ht]
    exact hd.congr_of_eventuallyEq h
  refine ⟨contDiffAt_pi.mpr fun i => (aux i).1,hasDerivAt_pi.mpr fun i => ?_⟩
  rw [coeff _ u i]
  exact (aux i).2
end Displacement

variable {d : ℕ} {C : Region.{u} d} {f : C.W.X → ℝ} {w r : Radius}
  {m : C.W.X → ℝ → C.W.X}

def zone (C : Region.{u} d) (w : Radius) : Set C.W.X :=
  C.left.j '' {p | p.2.val < w.val} ∪ C.right.j '' {p | p.2.val < w.val} ∪
    C.side '' {p | p.1.2.val < w.val}

lemma zoneCompact (C : Region.{u} d) (w : Radius) : IsCompact (zone C w)ᶜ := by
  have o : IsOpen (zone C w) :=
    ((C.left.product.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).union
      (C.right.product.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))).union
      (C.chart.1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))
  exact (C.compact w).of_isClosed_subset o.isClosed_compl
    (compl_subset_compl.mpr subset_union_right)

lemma endsZone (C : Region.{u} d) (w : Radius) : boundary C.W.smooth ⊆ zone C w := by
  rw [← C.ends]
  rintro x (⟨y,rfl⟩ | ⟨y,rfl⟩)
  · exact .inl (.inl ⟨_,w.property.1,C.left.base y⟩)
  · exact .inl (.inr ⟨_,w.property.1,C.right.base y⟩)

lemma gap (sm : IsSmoothReal C.W.smooth f) (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    {K : Set C.W.X} (ck : IsCompact K) (off : K ⊆ (boundary C.W.smooth)ᶜ) :
    ∃ r : Radius, ∀ x ∈ K, r.val ≤ f x ∧ r.val ≤ 1-f x := by
  let g := fun x => min (f x) (1-f x)
  have c := RegularSlab.scalarContinuous sm
  have cg : Continuous g := c.min (continuous_const.sub c)
  rcases K.eq_empty_or_nonempty with e|h
  · exact ⟨⟨1/2,by constructor <;> norm_num⟩,by simp [e]⟩
  obtain ⟨x,hx,low⟩ := ck.exists_isMinOn h cg.continuousOn
  have notbd : x ∉ boundary C.W.smooth := off hx
  rw [← C.ends,← bot,← top] at notbd
  have pos : 0 < g x := lt_min
    (lt_of_le_of_ne (bounds x).1 (fun e => notbd (.inl e.symm)))
    (sub_pos.mpr (lt_of_le_of_ne (bounds x).2 (fun e => notbd (.inr e))))
  exact ⟨⟨g x,pos,(min_le_left _ _).trans_lt
    (lt_of_le_of_ne (bounds x).2 (fun e => notbd (.inr e)))⟩,
    fun y hy => le_min_iff.mp (low hy)⟩

lemma Strips.shrink (S : Strips C f w) (h : r ≤ w) : Strips C f r where
  sep := (add_le_add (show r.val ≤ w.val from h) (show r.val ≤ w.val from h)).trans S.sep
  low p hp := S.low p (hp.trans_le h)
  high p hp := S.high p (hp.trans_le h)
  side p hp := S.side p (hp.trans_le h)
  bottom p hp i j hi := S.bottom p (hp.trans_le h) i j (hi.trans_le h)
  top p hp i j hi := S.top p (hp.trans_le h) i j (hi.trans_le h)

/-- The complement of the three open strips is compact. A cutoff equal to one
near it has compact support off the ends. Escape and the height gaps protect
smaller uniform strips, including the corners. -/
lemma cutoff (S : Strips C f w) (sm : IsSmoothReal C.W.smooth f)
    (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (fin : {x | IsCritical C.W.smooth f x}.Finite)
    (inside : ∀ x, IsCritical C.W.smooth f x → x ∉ boundary C.W.smooth) :
    ∃ (r : Radius) (χ : C.W.X → ℝ), r ≤ w ∧ IsSmoothReal C.W.smooth χ ∧
      (∀ x ∉ zone C w, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      (∀ x ∈ zone C r, χ x = 0) ∧
      (∀ x, f x < r.val ∨ 1-f x < r.val → ¬ IsCritical C.W.smooth f x) := by
  obtain ⟨χ,⟨s,_,⟨V,o,v,one⟩,sub⟩,k⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth _ _ (zoneCompact C w)
      (isClosed_intrinsicBoundary C.W.smooth).isOpen_compl (compl_subset_compl.mpr (endsZone C w))
  obtain ⟨a,ha⟩ := gap sm bounds bot top k sub
  obtain ⟨b,hb⟩ := gap sm bounds bot top fin.isCompact (fun x => inside x)
  obtain ⟨q,hq⟩ := C.escape _ k
  let r := min (min w a) (min b q)
  have rw' : r.val ≤ w.val := (min_le_left _ _ : r ≤ min w a).trans (min_le_left _ _)
  have ra : r.val ≤ a.val := (min_le_left _ _ : r ≤ min w a).trans (min_le_right _ _)
  have rb : r.val ≤ b.val := (min_le_right _ _ : r ≤ min b q).trans (min_le_left _ _)
  have rq : r.val ≤ q.val := (min_le_right _ _ : r ≤ min b q).trans (min_le_right _ _)
  refine ⟨r,χ,rw',s,fun x hx => Eventually.mono (o.mem_nhds (v hx)) fun y hy => one hy,?_,?_⟩
  · intro x hx
    by_contra ne
    have h : x ∈ ModelData.sectionSupport χ := subset_closure ne
    obtain ⟨l,u⟩ := ha x h
    rcases hx with ((⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)
    · rw [S.low _ (lt_of_lt_of_le hp rw')] at l
      exact (not_lt.mpr (ra.trans l)) hp
    · rw [S.high _ (lt_of_lt_of_le hp rw'),sub_sub_cancel] at u
      exact (not_lt.mpr (ra.trans u)) hp
    · exact hq p (lt_of_lt_of_le hp rq) h
  · intro x hx hc
    exact hx.elim (not_lt.mpr (rb.trans (hb x hc).1)) (not_lt.mpr (rb.trans (hb x hc).2))

lemma Strips.raw (S : Strips C f w) :
    ∃ m : C.W.X → ℝ → C.W.X, (∀ x, m x (f x) = x) ∧
      (∀ x t y, Marked C w x t y → m x t = y) ∧
      (∀ x ∈ zone C w, ∃ δ : ℝ, 0 < δ ∧ Window C f m δ x) := by
  classical
  let m := fun x t => if h : ∃ y, Marked C w x t y then h.choose else x
  have move (x t y) (h : Marked C w x t y) : m x t = y := by
    have e : ∃ y, Marked C w x t y := ⟨y,h⟩
    rw [show m x t = e.choose from dite_eq_left e]
    exact S.unique e.choose_spec h
  refine ⟨m,?_,move,?_⟩
  · intro x
    unfold m
    split
    · next h => exact S.stationary h.choose_spec rfl
    · rfl
  intro x hx
  rcases hx with ((⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)|⟨p,hp,rfl⟩)
  · obtain ⟨δ,hδ,h⟩ := exists_between (lt_min p.2.property.2 hp)
    exact ⟨δ-p.2.val,sub_pos.mpr hδ,endWindow (C := C) C.left S.low
      (fun a i j hi hj => move _ _ _ (.low a i j hi hj)) p (sub_pos.mpr hδ)
      (by rwa [add_sub_cancel])⟩
  · obtain ⟨δ,hδ,h⟩ := exists_between (lt_min p.2.property.2 hp)
    exact ⟨δ-p.2.val,sub_pos.mpr hδ,reflectWindow (endWindow (C := C) (r := w) (f := fun x => 1-f x) (m := fun x t => m x (1-t))
      C.right (fun p hp => by rw [S.high p hp,sub_sub_cancel])
      (fun a i j hi hj => move _ _ _ (.high a i j hi hj)) p (sub_pos.mpr hδ)
      (by rwa [add_sub_cancel]))⟩
  · exact ⟨1,one_pos,sideWindow S.side
      (fun p hp t => move _ _ _ (.vertical p.1 hp p.2 t)) p hp⟩

lemma coreBounds (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (x : core C f) : f x.val ∈ Ioo (0:ℝ) 1 := by
  have hz := x.property.2
  rw [← C.ends,← bot,← top] at hz
  exact ⟨lt_of_le_of_ne (bounds x.val).1 (fun e => hz (.inl e.symm)),
    lt_of_le_of_ne (bounds x.val).2 (fun e => hz (.inr e))⟩

lemma displacedTime {n : ℕ} {s : Set (ModelData.Euclidean n)}
    {g : s → C.W.X} {z : s} {t : s → ℝ} {χ : C.W.X → ℝ}
    (sm : IsSmoothReal C.W.smooth f) (sc : IsSmoothReal C.W.smooth χ)
    (hg : charts C.W.smooth s g z) (ht : ambient id s t z) :
    ambient id s (fun y => f (g y) + (1-χ (g y))*t y) z := by
  obtain ⟨U,o,u,G,dG,eG⟩ := RegularSlab.scalarPlot sm hg
  obtain ⟨V,p,v,J,dJ,eJ⟩ := RegularSlab.scalarPlot sc hg
  obtain ⟨W,q,w,T,dT,eT⟩ := ht
  refine ⟨U ∩ (V ∩ W),o.inter (p.inter q),⟨u,v,w⟩,fun y => G y + (1-J y)*T y,
    (dG.mono inter_subset_left).add
      ((contDiffOn_const.sub (dJ.mono (inter_subset_right.trans inter_subset_left))).mul
        (dT.mono (inter_subset_right.trans inter_subset_right))),?_⟩
  filter_upwards [eG,eJ,eT] with y i j k
  exact congrArg₂ (· + ·) i (congrArg₂ (· * ·) (congrArg (1-·) j) k)

def Respects (A : InteriorField C f) (Q : Shift A.E) (r : Radius) :=
  ∀ (x y : core C f) (t : ℝ), Marked C r x.val t y.val →
    Q.q x (t-f x.val) = y

/-- Use the marked motion with elapsed time scaled by one minus the cutoff.
Outside the marked charts this is locally the identity. -/
lemma shiftExists (A : InteriorField C f) (S : Strips C f w)
    (sm : IsSmoothReal C.W.smooth f)
    (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (hr : r ≤ w) {χ : C.W.X → ℝ} (sc : IsSmoothReal C.W.smooth χ)
    (one : ∀ x ∉ zone C w, ∀ᶠ y in 𝓝 x, χ y = 1)
    (zero : ∀ x ∈ zone C r, χ x = 0) : ∃ Q : Shift A.E, Respects A Q r := by
  classical
  obtain ⟨m,stay,move,win⟩ := S.raw
  let h := fun (x : core C f) (t : ℝ) => f x.val + (1-χ x.val)*t
  let q := fun (x : core C f) t => if u : m x.val (h x t) ∈ core C f then
    (⟨_,u⟩ : core C f) else x
  have lift (x : core C f) t (u : m x.val (h x t) ∈ core C f) :
      (q x t).val = m x.val (h x t) := by simp only [q,dite_eq_left u]
  have same (x : core C f) t (e : h x t = f x.val) : (q x t).val = x.val := by
    rw [lift x t (by rw [e,stay]; exact x.property),e,stay]
  refine ⟨⟨q,fun x => Subtype.ext (same x 0 (by simp [h])),?_⟩,?_⟩
  swap
  · intro x y t k
    have z : x.val ∈ zone C r ∧ Marked C w x.val t y.val := by
      generalize x.val = a, y.val = b at *
      cases k with
      | low a i j hi hj => exact ⟨.inl (.inl ⟨_,hi,rfl⟩),.low a i j (hi.trans_le hr) (hj.trans_le hr)⟩
      | high a i j hi hj => exact ⟨.inl (.inr ⟨_,hi,rfl⟩),.high a i j (hi.trans_le hr) (hj.trans_le hr)⟩
      | vertical p hp i j => exact ⟨.inr ⟨_,hp,rfl⟩,.vertical p (hp.trans_le hr) i j⟩
    have e : m x.val (h x (t-f x.val)) = y.val := by
      simp only [h,zero _ z.1,sub_zero,one_mul,add_sub_cancel,move _ _ _ z.2]
    exact Subtype.ext ((lift x _ (by rw [e]; exact y.property)).trans e)
  · intro n s g t z hg ht tz
    have cg := (A.plots s g z).mp hg
    apply (A.plots s _ z).mpr
    by_cases hz : (g z).val ∈ zone C w
    · obtain ⟨δ,p,H⟩ := win _ hz
      have th : ambient id s (fun y => h (g y) (t y)) z :=
        displacedTime (C := C) sm sc cg ht
      have eq : h (g z) (t z) = f (g z).val := by simp [h,tz]
      have tc : ContinuousAt (fun y => h (g y) (t y)) z := by
        obtain ⟨U,o,u,G,dG,eG⟩ := th
        exact ((dG.continuousOn.continuousAt (o.mem_nhds u)).comp
          continuous_subtype_val.continuousAt).congr eG
      have mem : h (g z) (t z) ∈ Ioo (0:ℝ) 1 := eq.symm ▸ coreBounds bounds bot top (g z)
      have pt := H.plot (fun y => (g y).val) (fun y => h (g y) (t y)) z rfl cg th
        ((tc.eventually (isOpen_Ioo.mem_nhds mem)).mono fun _ h => Ioo_subset_Icc_self h)
        (by rw [eq]; constructor <;> simpa using p)
      have zc : m (g z).val (h (g z) (t z)) ∈ core C f := by rw [eq,stay]; exact (g z).property
      apply plot_congr (C := C) pt
      filter_upwards [pt.1.eventually ((coreOpen sm).mem_nhds zc)] with y hy
      exact (lift _ _ hy).symm
    · apply plot_congr (C := C) cg
      filter_upwards [cg.1.eventually (one _ hz)] with y hy
      exact (same (g y) (t y) (by change χ (g y).val = 1 at hy; simp [h,hy])).symm

/-- Correct the height derivative by adding a multiple of the original unit field.
This correction vanishes wherever the marked motion has speed one. -/
def adjusted (A : InteriorField C f) (Q : Shift A.E) : RealDerivation A.E :=
  Q.D + (1 - Q.D A.u) • derivationOfField A.E A.B A.X

lemma adjusted_apply (A : InteriorField C f) (Q : Shift A.E) (x : core C f)
    (g : GlobalSmooth A.E) :
    (adjusted A Q g).val x = (Q.D g).val x +
      (1 - (Q.D A.u).val x) * (derivationOfField A.E A.B A.X g).val x := rfl

def corrected (A : InteriorField C f) (Q : Shift A.E) : InteriorField C f :=
  { A with
    X := fieldOfDerivation A.E A.B (adjusted A Q)
    unit := by
      intro x
      have h := fieldOfDerivation_represents A.E A.B (adjusted A Q)
        x A.u (globalToGerm A.E x A.u) rfl
      refine h.symm.trans ?_
      rw [adjusted_apply]
      have hu : (derivationOfField A.E A.B A.X A.u).val x = 1 := A.unit x
      rw [hu,mul_one,add_sub_cancel] }

lemma corrected_line (A : InteriorField C f) (Q : Shift A.E) (resp : Respects A Q r)
    {I : Set ℝ} (o : IsOpen I) {γ : ℝ → core C f} (c : ContinuousOn γ I)
    (a : ℝ) (time : ∀ t ∈ I, f (γ t).val = a+t)
    (mark : ∀ t ∈ I, ∀ s ∈ I, Marked C r (γ t).val (a+s) (γ s).val) :
    IntegralCurveData.IsIntegralCurveOn (corrected A Q).X I γ := by
  have eq (t) (ht : t ∈ I) : (fun s => γ (t+s)) =ᶠ[𝓝 0] Q.q (γ t) := by
    have h : ∀ᶠ s in 𝓝 (0:ℝ), t+s ∈ I :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (o.mem_nhds (show t+0 ∈ I by simpa))
    filter_upwards [h] with s hs
    have e := resp _ _ _ (mark t ht _ hs)
    rw [time t ht,← add_assoc,add_sub_cancel_left] at e
    exact e.symm
  apply Q.integral (B := A.B) (D := adjusted A Q) o c eq
  intro t ht g
  have h : (Q.D A.u).val (γ t) = 1 := by
    change deriv (fun s => A.u.val (Q.q (γ t) s)) 0 = 1
    have e : (fun s => A.u.val (Q.q (γ t) s)) =ᶠ[𝓝 0] fun s => a + (t+s) := by
      have h : ∀ᶠ s in 𝓝 (0:ℝ), t+s ∈ I :=
        (continuous_const.add continuous_id).continuousAt.eventually
          (o.mem_nhds (show t+0 ∈ I by simpa))
      filter_upwards [eq t ht,h] with s es hs
      rw [← es,A.scalar]
      exact time _ hs
    exact e.deriv_eq.trans (((hasDerivAt_id' (0:ℝ)).const_add t).const_add a).deriv
  rw [adjusted_apply,h,sub_self,zero_mul,add_zero]

structure Segment (C : Region.{u} d) (f : C.W.X → ℝ) (r : Radius)
    (x : C.W.X) (t : ℝ) (y : C.W.X) where
  a : ℝ
  b : ℝ
  i : f x ∈ Ioo a b
  j : t ∈ Ioo a b
  path : Ioo a b → C.W.X
  cont : Continuous path
  first : path ⟨f x,i⟩ = x
  last : path ⟨t,j⟩ = y
  mem : ∀ z, path z ∈ core C f
  height : ∀ z, f (path z) = z.val
  mark : ∀ s u, Marked C r (path s) u.val (path u)

lemma segmentExists (S : Strips C f r) (bot : level f 0 = range C.lo)
    (top : level f 1 = range C.hi)
    (reg : ∀ x, f x < r.val ∨ 1-f x < r.val → ¬ IsCritical C.W.smooth f x)
    (side : ∀ p, p.1.2.val < r.val → ¬ IsCritical C.W.smooth f (C.side p))
    {x t y} (h : Marked C r x t y) (hx : f x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    Nonempty (Segment C f r x t y) := by
  have mem {z : C.W.X} (hz : f z ∈ Ioo (0:ℝ) 1) (nc : ¬ IsCritical C.W.smooth f z) :
      z ∈ core C f := by
    refine ⟨nc,?_⟩
    rw [← C.ends,← bot,← top]
    exact fun h => h.elim (ne_of_gt hz.1) (ne_of_lt hz.2)
  cases h with
  | low x i j hi hj =>
    have e := S.low (x,i) hi
    let b := min C.left.width r.val
    let g : Ioo (0:ℝ) b → Ico (0:ℝ) C.left.width :=
      fun z => ⟨z.val,z.property.1.le,(lt_min_iff.mp z.property.2).1⟩
    have small (z) : (g z).val < r.val := (lt_min_iff.mp z.property.2).2
    have h₁ : f (C.left.j (x,i)) ∈ Ioo 0 b := ⟨hx.1,e.trans_lt (lt_min i.property.2 hi)⟩
    have h₂ : j.val ∈ Ioo 0 b := ⟨ht.1,lt_min j.property.2 hj⟩
    refine ⟨⟨0,b,h₁,h₂,fun z => C.left.j (x,g z),
      C.left.product.1.continuous.comp (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)),
      congrArg (fun v => C.left.j (x,v)) (Subtype.ext e),rfl,?_,
      fun z => S.low _ (small z),fun s u => .low _ _ _ (small s) (small u)⟩⟩
    intro z
    have eq := S.low (x,g z) (small z)
    exact mem ⟨z.property.1.trans_eq eq.symm,eq.trans_lt ((small z).trans r.property.2)⟩
      (reg _ (.inl (eq.trans_lt (small z))))
  | high x i j hi hj =>
    have e := S.high (x,i) hi
    let b := min C.right.width r.val
    let g : Ioo (1-b) (1:ℝ) → Ico (0:ℝ) C.right.width :=
      fun z => ⟨1-z.val,sub_nonneg.mpr z.property.2.le,
        (lt_min_iff.mp (show 1-z.val < b by linarith [z.property.1])).1⟩
    have small (z) : (g z).val < r.val :=
      (lt_min_iff.mp (show 1-z.val < b by linarith [z.property.1])).2
    have h₁ : f (C.right.j (x,i)) ∈ Ioo (1-b) 1 :=
      ⟨(sub_lt_sub_left (lt_min i.property.2 hi) 1).trans_eq e.symm,hx.2⟩
    have h₂ : 1-j.val ∈ Ioo (1-b) 1 := ⟨sub_lt_sub_left (lt_min j.property.2 hj) 1,ht.2⟩
    have key (z) : f (C.right.j (x,g z)) = z.val :=
      (S.high _ (small z)).trans (sub_sub_cancel _ _)
    refine ⟨⟨1-b,1,h₁,h₂,fun z => C.right.j (x,g z),
      C.right.product.1.continuous.comp (continuous_const.prodMk
        ((continuous_const.sub continuous_subtype_val).subtype_mk _)),
      congrArg (fun v => C.right.j (x,v)) (Subtype.ext (by
        change 1-f (C.right.j (x,i)) = i.val; rw [e,sub_sub_cancel])),
      congrArg (fun v => C.right.j (x,v)) (Subtype.ext (sub_sub_cancel _ _)),?_,key,?_⟩⟩
    · intro z
      have sz : 1-z.val < r.val := small z
      apply mem _ (reg _ (.inr (by rw [key]; exact sz)))
      rw [key]
      exact ⟨by linarith [r.property.2],z.property.2⟩
    intro s u
    have k := Marked.high (C := C) x _ _ (small s) (small u)
    rwa [show 1-(g u).val = u.val from sub_sub_cancel _ _] at k
  | vertical p hp i j =>
    have e := S.side (p,i) hp
    let g : Ioo (0:ℝ) 1 → unitInterval :=
      fun z => ⟨z.val,z.property.1.le,z.property.2.le⟩
    refine ⟨⟨0,1,hx,ht,fun z => C.side (p,g z),
      C.chart.1.continuous.comp (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)),
      congrArg (fun v => C.side (p,v)) (Subtype.ext e),rfl,?_,
      fun z => S.side _ hp,fun s u => .vertical p hp (g s) (g u)⟩⟩
    intro z
    exact mem (by rw [S.side _ hp]; exact z.property) (side _ hp)

/-- Translate each open marked segment to elapsed time and check the integral
curve equation for the corrected field. -/
lemma adapted (A : InteriorField C f) (Q : Shift A.E) (resp : Respects A Q r)
    (S : Strips C f r) (bounds : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (bot : level f 0 = range C.lo) (top : level f 1 = range C.hi)
    (reg : ∀ x, f x < r.val ∨ 1-f x < r.val → ¬ IsCritical C.W.smooth f x)
    (side : ∀ p, p.1.2.val < r.val → ¬ IsCritical C.W.smooth f (C.side p)) :
    (corrected A Q).Adapted r := by
  classical
  intro x t y h ht
  obtain ⟨P⟩ := segmentExists S bot top reg side h (coreBounds bounds bot top x) ht
  let a := f x.val
  let I := Ioo (P.a-a) (P.b-a)
  have iz : (0:ℝ) ∈ I := ⟨sub_neg.mpr P.i.1,sub_pos.mpr P.i.2⟩
  have it : t-a ∈ I := ⟨sub_lt_sub_right P.j.1 _,sub_lt_sub_right P.j.2 _⟩
  have inside (s : ℝ) (hs : s ∈ I) : a+s ∈ Ioo P.a P.b := by
    change s ∈ Ioo (P.a-a) (P.b-a) at hs
    constructor <;> linarith [hs.1,hs.2]
  let l := fun s : I => (⟨a+s.val,inside _ s.property⟩ : Ioo P.a P.b)
  let γ := fun s : ℝ => if hs : s ∈ I then
    (⟨P.path (l ⟨s,hs⟩),P.mem _⟩ : core C f) else x
  have val (s : ℝ) (hs : s ∈ I) : (γ s).val = P.path (l ⟨s,hs⟩) := by
    simp only [γ,dite_eq_left hs]
  have c : ContinuousOn γ I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have cl : Continuous l := (continuous_const.add continuous_subtype_val).subtype_mk _
    exact IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
      ((P.cont.comp cl).congr fun s => (val s.val s.property).symm)
  let J : D13Unified.OpenTimeInterval := ⟨⟨I,⟨0,iz⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩
  refine ⟨J,γ,iz,?_,?_,it,?_⟩
  · apply Subtype.ext
    exact (val 0 iz).trans ((congrArg P.path (Subtype.ext (add_zero a))).trans P.first)
  · apply corrected_line A Q resp (I := I) isOpen_Ioo c a
    · intro s hs
      rw [val _ hs]
      exact P.height _
    · intro s hs u hu
      rw [val _ hs,val _ hu]
      exact P.mark (l ⟨s,hs⟩) (l ⟨u,hu⟩)
  · exact (val _ it).trans ((congrArg P.path (Subtype.ext (add_sub_cancel a t))).trans P.last)

end IndexGeometry.TOP08.SideMorse.Transport

namespace IndexGeometry.TOP08.SideMorse
open Transport

theorem regularFlow : regularFlowType.{u} := by
  intro d C f r hm fin inside inj bounds bot top left right side
  obtain ⟨w,hw,S⟩ := stripsExist left right (fun p hp => (side p hp).1)
  obtain ⟨b,χ,hb,sc,one,zero,reg⟩ := cutoff S hm.1 bounds bot top fin inside
  obtain ⟨A⟩ := interiorField hm.1
  obtain ⟨Q,resp⟩ := shiftExists A S hm.1 bounds bot top hb sc one zero
  have le : b.val ≤ r.val := le_trans hb hw
  have D := S.shrink hb
  have h := adapted A Q resp D bounds bot top reg (fun p hp => (side p (hp.trans_le le)).2)
  obtain ⟨M⟩ := (corrected A Q).motion hm.1 bounds bot top D h
  exact M.height hm fin inside inj bounds bot top D.low D.high
    (fun p hp => side p (hp.trans_le le))

end IndexGeometry.TOP08.SideMorse

end
