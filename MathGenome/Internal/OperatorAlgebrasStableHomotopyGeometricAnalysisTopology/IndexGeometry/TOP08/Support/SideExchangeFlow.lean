import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_7

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange.Relative
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C} {a c : ℝ} {g : C.W.X → ℝ}

/-- Absolute-time action on a single interval. Only forward smoothness is needed. -/
structure Action (C : Region.{u} d) (g : C.W.X → ℝ) (m : C.W.X → ℝ → C.W.X)
    (l r : ℝ) : Prop where
  stay : ∀ x ∈ slab g l r, m x (g x) = x
  hit : ∀ x ∈ slab g l r, ∀ t ∈ Icc l r, g (m x t) = t
  add : ∀ x ∈ slab g l r, ∀ t ∈ Icc l r, ∀ s ∈ Icc l r, m (m x t) s = m x s
  cont : Continuous (fun p : slab g l r × Icc l r => m p.1.val p.2.val)
  plot : ∀ {n} {s : Set (ModelData.Euclidean n)} {x : s} (f : s → C.W.X) (t : s → ℝ),
    (∀ y, f y ∈ slab g l r) → (∀ y, t y ∈ Icc l r) →
    charts C.W.smooth s f x → ambient id s t x →
    charts C.W.smooth s (fun y => m (f y) (t y)) x

variable {m : C.W.X → ℝ → C.W.X} {l r : ℝ}

theorem Action.product (A : Action C g m l r) (sm : IsSmoothReal C.W.smooth g)
    (t : ℝ) (ht : t ∈ Icc l r) :
    let j := fun p : level g t × Icc l r => m p.1.val p.2.val
    IsEmbedding j ∧ range j = slab g l r ∧
    ∀ z, matchesAt (pair (plotsOn C (level g t)) (ambient Subtype.val))
      (charts C.W.smooth) j z := by
  intro j
  have mem (p : level g t) : p.val ∈ slab g l r := by
    change g p.val ∈ Icc l r
    rw [show g p.val = t from p.property]
    exact ht
  have hit (p : level g t × Icc l r) : g (j p) = p.2.val :=
    A.hit _ (mem _) _ p.2.property
  have sub (p : level g t × Icc l r) : j p ∈ slab g l r := by
    change g (j p) ∈ Icc l r
    rw [hit]
    exact p.2.property
  have back (p : level g t × Icc l r) : m (j p) t = p.1.val := by
    refine (A.add _ (mem p.1) _ p.2.property _ ht).trans ?_
    exact (congrArg (m p.1.val) (show g p.1.val = t from p.1.property).symm).trans
      (A.stay _ (mem _))
  let E : (level g t × Icc l r) ≃ₜ slab g l r := {
    toFun := fun p => ⟨j p,sub p⟩
    invFun := fun q => (⟨m q.val t,A.hit _ q.property _ ht⟩,⟨g q.val,q.property⟩)
    left_inv := fun p => Prod.ext (Subtype.ext (back p)) (Subtype.ext (hit p))
    right_inv := fun q => Subtype.ext ((A.add _ q.property _ ht _ q.property).trans
      (A.stay _ q.property))
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact A.cont.comp (f := fun p : level g t × Icc l r =>
        ((⟨p.1.val,mem _⟩ : slab g l r),p.2)) (by fun_prop)
    continuous_invFun := by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact A.cont.comp (continuous_id.prodMk (continuous_const (y := (⟨t,ht⟩ : Icc l r))))
      · exact ((RegularSlab.scalarContinuous sm).comp continuous_subtype_val).subtype_mk _
  }
  refine ⟨IsEmbedding.subtypeVal.comp E.isEmbedding, subset_antisymm (range_subset_iff.mpr sub)
    (fun q hq => ⟨E.symm ⟨q,hq⟩,congrArg Subtype.val (E.apply_symm_apply ⟨q,hq⟩)⟩),?_⟩
  intro z n s f x _
  constructor
  · rintro ⟨h₁,h₂⟩
    exact A.plot (fun y => (f y).1.val) (fun y => (f y).2.val) (fun _ => mem _)
      (fun y => (f y).2.property) h₁ h₂
  intro h
  have b := A.plot (j ∘ f) (fun _ => t) (fun _ => sub _) (fun _ => ht) h
    ⟨univ,isOpen_univ,mem_univ _,fun _ => t,contDiffOn_const,EventuallyEq.rfl⟩
  have v := RegularSlab.scalarPlot sm h
  rw [show (fun y => m ((j ∘ f) y) t) = (fun y => (f y).1.val) from funext fun y => back _] at b
  rw [show g ∘ (j ∘ f) = (fun y => (f y).2.val) from funext fun y => hit _] at v
  exact ⟨b,v⟩

def reachable (C : Region.{u} d) (g : C.W.X → ℝ) (x : C.W.X) (t : ℝ) :=
  ∃ l r, 0 ≤ l ∧ r ≤ 1 ∧ regular C g l r ∧ x ∈ slab g l r ∧ t ∈ Icc l r

/- Use the old total function off the regular pairs, except that stationary
transport at a changed critical value takes precedence. -/
open Classical in
def extend (H : Height C) (g : C.W.X → ℝ) (m : C.W.X → ℝ → C.W.X)
    (x : C.W.X) (t : ℝ) :=
  if reachable C g x t then m x t else if t = g x then x else H.flow.move x t

theorem extend_regular (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C g l r)
    (A : Action C g m l r) : Action C g (extend H g m) l r := by
  have e (x) (hx : x ∈ slab g l r) (t) (ht : t ∈ Icc l r) :
      extend H g m x t = m x t := ite_eq_left (show reachable C g x t from ⟨l,r,hl,hr,reg,hx,ht⟩)
  constructor
  · exact fun x h => (e x h _ h).trans (A.stay x h)
  · intro x hx t ht
    rw [e x hx t ht,A.hit x hx t ht]
  · intro x hx t ht s hs
    have hy : m x t ∈ slab g l r := by
      change g (m x t) ∈ Icc l r
      rw [A.hit x hx t ht]
      exact ht
    rw [e x hx t ht,e _ hy _ hs,e x hx s hs,A.add x hx t ht s hs]
  · exact A.cont.congr fun p => (e _ p.1.property _ p.2.property).symm
  · intro n s x f t hf ht cf ct
    rw [show (fun y => extend H g m (f y) (t y)) = (fun y => m (f y) (t y)) from
      funext fun y => e _ (hf y) _ (ht y)]
    exact A.plot f t hf ht cf ct

def transport (H : Height C) (sm : IsSmoothReal C.W.smooth g)
    (act : ∀ l r, 0 ≤ l → r ≤ 1 → regular C g l r → Action C g m l r) : Flow C g where
  move := extend H g m
  stay := by
    intro x
    unfold extend
    split
    · next h =>
      obtain ⟨l,r,hl,hr,reg,hx,_⟩ := h
      exact (act _ _ hl hr reg).stay x hx
    · exact ite_eq_left rfl
  travel := by
    intro l r hl hr reg
    have A := extend_regular (H := H) hl hr reg (act _ _ hl hr reg)
    exact ⟨fun x hx t ht => ⟨A.hit x hx t ht,A.add x hx t ht⟩,A.product sm⟩

theorem extend_eq {x : C.W.X} {t : ℝ} (hx : g x = H.h x)
    (e : reachable C g x t → m x t = H.flow.move x t) :
    extend H g m x t = H.flow.move x t := by
  unfold extend
  split
  · exact e ‹_›
  split
  · subst t
    rw [hx,H.flow.stay]
  · rfl

structure Data (H : Height C) (a c : ℝ) (g : C.W.X → ℝ) where
  lo : 0 ≤ a
  lt : a < c
  hi : c ≤ 1
  left : regular C H.h a a
  right : regular C H.h c c
  morse : IsMorse C.W.smooth g
  bounds : ∀ x, g x ∈ Icc (0:ℝ) 1
  critical : ∀ x, IsCritical C.W.smooth g x ↔ IsCritical C.W.smooth H.h x
  distinct : InjOn g {x | IsCritical C.W.smooth g x}
  outsideLevel : ∀ t ∉ Ioo a c, level g t = level H.h t
  inactive : Set ℝ
  op : IsOpen inactive
  outside : (Ioo a c)ᶜ ⊆ inactive
  eq : EqOn g H.h (H.h ⁻¹' inactive)
  strip : ∃ r : Radius, ∀ p, p.1.2.val < r.val → g (C.side p) = p.2.val

structure Motion (D : Data H a c g) where
  run : C.W.X → ℝ → C.W.X
  act : ∀ l r, 0 ≤ l → r ≤ 1 → regular C g l r → Action C g run l r
  times : Set (ℝ × ℝ)
  op : IsOpen times
  diag : ∀ t ∉ Ioo a c, (t,t) ∈ times
  eq : ∀ x t, (H.h x,t) ∈ times → reachable C g x t → run x t = H.flow.move x t
  side : ∃ w : Radius, ∀ p, p.1.2.val < w.val → ∀ t, reachable C g (C.side p) t →
    run (C.side p) t = H.flow.move (C.side p) t

variable (D : Data H a c g)

theorem Data.outsideTime (t : ℝ) (ht : t ∉ Ioo a c) : t ∈ D.inactive := D.outside ht

theorem Data.read {x} (hx : H.h x ∈ D.inactive) : g x = H.h x := D.eq hx

theorem assemble (A : Motion D) : ∃ K : Height C, K.h = g ∧ Fixed H K a c := by
  have zero : (0:ℝ) ∉ Ioo a c := fun h => h.1.not_ge D.lo
  have one : (1:ℝ) ∉ Ioo a c := fun h => h.2.not_ge D.hi
  have endGerm : ∀ᶠ s : ℝ in 𝓝 0, s ∈ D.inactive ∧ 1-s ∈ D.inactive ∧
      (0,s) ∈ A.times ∧ (1,1-s) ∈ A.times := by
    have cs : Tendsto (fun s : ℝ => 1-s) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous (fun s : ℝ => 1-s) by fun_prop).continuousAt (x := 0)
        |>.tendsto
    exact (D.op.eventually_mem (D.outsideTime 0 zero)).and
      ((cs.eventually (D.op.eventually_mem (D.outsideTime 1 one))).and
        (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
          (A.op.eventually_mem (A.diag 0 zero))).and
          ((tendsto_const_nhds.prodMk_nhds cs).eventually
            (A.op.eventually_mem (A.diag 1 one)))))
  obtain ⟨δ,hδ,dδ⟩ := Metric.eventually_nhds_iff.mp endGerm
  obtain ⟨w,sw⟩ := D.strip
  obtain ⟨u,su⟩ := A.side
  let R := min (min w u) H.width
  obtain ⟨ε,hε,bε⟩ := exists_between (lt_min hδ R.property.1)
  obtain ⟨δε,rε⟩ := lt_min_iff.mp bε
  let ρ : Radius := ⟨ε,hε,rε.trans R.property.2⟩
  have sub (s : ℝ) (h : s < ρ.val) :
      s < w.val ∧ s < u.val ∧ s < H.width.val := by
    have h' : s < min (min w.val u.val) H.width.val := h.trans rε
    simpa only [lt_min_iff,and_assoc] using h'
  let K : Height C := {
    h := g
    morse := D.morse
    bounds := D.bounds
    bottom := (D.outsideLevel _ zero).trans H.bottom
    top := (D.outsideLevel _ one).trans H.top
    finite := H.finite.subset (fun x h => (D.critical x).mp h)
    distinct := D.distinct
    interior := fun x hx => H.interior x ((D.critical x).mp hx)
    flow := transport H D.morse.1 A.act
    width := ρ
    ends := by
      intro t ht
      obtain ⟨h₁,h₂,h₃,h₄⟩ := dδ (y := t.val)
        (by rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]; exact ht.trans δε)
      obtain ⟨b₁,b₂⟩ := H.ends t (sub _ ht).2.2
      constructor
      · intro x s e
        obtain ⟨v,m⟩ := b₁ x s e
        have m₀ : H.h (C.lo x) = 0 := by
          change C.lo x ∈ level H.h 0
          rw [H.bottom]; exact mem_range_self _
        exact ⟨(D.read (by rw [v,e]; exact h₁)).trans v,
          (extend_eq (D.read (by rw [m₀]; exact D.outsideTime _ zero)) (A.eq _ _ (by rw [m₀,e]; exact h₃))).trans m⟩
      intro x s e
      obtain ⟨v,m⟩ := b₂ x s e
      have m₁ : H.h (C.hi x) = 1 := by
        change C.hi x ∈ level H.h 1
        rw [H.top]; exact mem_range_self _
      exact ⟨(D.read (by rw [v,e]; exact h₂)).trans v,
        (extend_eq (D.read (by rw [m₁]; exact D.outsideTime _ one)) (A.eq _ _ (by rw [m₁,e]; exact h₄))).trans m⟩
    side := by
      intro p hp t
      obtain ⟨a₁,a₂,a₃⟩ := sub _ hp
      have h := H.side p a₃ t
      exact ⟨sw (p,t) a₁,fun m => h.2.1 ((D.critical _).mp m),
        fun s => (extend_eq ((sw (p,t) a₁).trans h.1.symm) (su (p,t) a₂ _)).trans (h.2.2 s)⟩ }
  let U := {x | H.h x ∈ D.inactive ∧ (H.h x,H.h x) ∈ A.times}
  let V := C.side '' {p | p.1.2.val < ρ.val}
  have ou : IsOpen U := (D.op.preimage (RegularSlab.scalarContinuous H.morse.1)).inter
    (A.op.preimage ((RegularSlab.scalarContinuous H.morse.1).prodMk (RegularSlab.scalarContinuous H.morse.1)))
  have ov : IsOpen V := C.chart.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const)
  refine ⟨K,rfl,U ∪ V,ou.union ov,fun x h => .inl ⟨D.outsideTime _ h,A.diag _ h⟩,
    ⟨ρ,fun p hp => .inr ⟨p,hp,rfl⟩⟩,?_,?_⟩
  · rintro x (hx|⟨p,hp,rfl⟩)
    · exact D.read hx.1
    exact (sw p (sub _ hp).1).trans (H.side p.1 (sub _ hp).2.2 p.2).1.symm
  rintro x (hx|⟨p,hp,rfl⟩)
  · have ev := (A.op.preimage (continuous_const.prodMk continuous_id)).eventually_mem
      (show H.h x ∈ (fun t => (H.h x,t)) ⁻¹' A.times from hx.2)
    exact ev.mono fun t ht => extend_eq (D.read hx.1) (A.eq _ t ht)
  exact Eventually.of_forall fun t => extend_eq ((sw p (sub _ hp).1).trans (H.side p.1 (sub _ hp).2.2 p.2).1.symm) (su p (sub _ hp).2.1 t)

section Fields
open RegularSlab TangentBundleData VectorFieldData VectorFields Collars MaximalFlowData
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
  {B : TangentBundleStructure S}

/-- Patch local representatives of unit fields while preserving prescribed
velocities wherever all representatives in the cover agree. -/
theorem patchUnit (u : GlobalSmooth S) (U : M → Set M) (o : ∀ i, IsOpen (U i))
    (cover : ∀ i, i ∈ U i) (X : M → SmoothField B)
    (unit : ∀ i p, p ∈ U i → action u p ((X i).val p) = 1) :
    ∃ Y : SmoothField B, (∀ p, action u p (Y.val p) = 1) ∧
      ∀ p v, (∀ i, p ∈ U i → (X i).val p = v) → Y.val p = v := by
  classical
  obtain ⟨ρ,hρ,hs⟩ := exists_smooth_partition S U o (fun p => ⟨p,cover p⟩)
  let V := fun i (p : M) => ρ i p • (X i).val p
  let Y : SmoothField B := ⟨fun p => ∑ᶠ i, V i p,
    section_finsum_smooth B V (fun i => ModelData.sectionSupport (ρ i)) hρ.2.2.1
      (fun i p hp => by
        have hz : ρ i p = 0 := by by_contra hn; exact hp (subset_closure hn)
        simp [V,hz])
      (fun i => (TangentBundle.operations_smooth S B S id (X i).val (X i).val (ρ i)).2
        (X i).smooth (hρ.1 i))⟩
  have fin (p : M) : Function.HasFiniteSupport (fun i => ρ i p) :=
    (hρ.2.2.1.point_finite p).subset fun _ h => subset_closure h
  have formula (p : M) : Y.val p = ∑ i ∈ (fin p).toFinset, ρ i p • (X i).val p := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply (fin p).mem_toFinset.mpr
    intro hz
    exact hi (by simp [V,show ρ i p = 0 from hz])
  have total (p : M) : ∑ i ∈ (fin p).toFinset, ρ i p = 1 := by
    have h := hρ.2.2.2 p
    rw [finsum_eq_sum_of_support_subset _ (s := (fin p).toFinset)
      (fun i hi => (fin p).mem_toFinset.mpr hi)] at h
    exact h
  have mem (p i : M) (hi : i ∈ (fin p).toFinset) : p ∈ U i :=
    hs i (subset_closure ((fin p).mem_toFinset.mp hi))
  refine ⟨Y,fun p => ?_,fun p v hv => ?_⟩
  · rw [formula,map_sum,← total p]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,unit i p (mem p i hi),smul_eq_mul,mul_one]
  · rw [formula]
    calc
      _ = ∑ i ∈ (fin p).toFinset, ρ i p • v :=
        Finset.sum_congr rfl fun i hi => by rw [hv i (mem p i hi)]
      _ = v := by rw [← Finset.sum_smul,total,one_smul]

/-- Absolute time on the open domain of a maximal interior flow. -/
structure InteriorAction (S : Manifold n .euclidean M) (g : M → ℝ) where
  run : M → ℝ → M
  dom : Set (M × ℝ)
  op : IsOpen dom
  diag : ∀ x, (x,g x) ∈ dom
  stay : ∀ x, run x (g x) = x
  hit : ∀ x t, (x,t) ∈ dom → g (run x t) = t
  link : ∀ x t, (x,t) ∈ dom → ∀ s, ((run x t,s) ∈ dom ↔ (x,s) ∈ dom) ∧
      ((x,s) ∈ dom → run (run x t) s = run x s)
  cont : ∀ p ∈ dom, ContinuousAt (fun p : M × ℝ => run p.1 p.2) p
  plot : ∀ {k} {s : Set (ModelData.Euclidean k)} {x : s} (f : s → M) (t : s → ℝ),
    (f x,t x) ∈ dom → charts S s f x → ambient id s t x →
    charts S s (fun y => run (f y) (t y)) x

variable {X : SmoothField B} {F : CurveFamily M}

theorem elapsed (hf : IsMaximalFamily X F) (u : GlobalSmooth S)
    (one : ∀ p, action u p (X.val p) = 1)
    (p : M) (t : ℝ) (ht : t ∈ (F.interval p).carrier) :
    u.val (F.curve p t) = t + u.val p := by
  have hd : ∀ s ∈ (F.interval p).carrier,
      HasDerivAt (fun r => u.val (F.curve p r) - r) 0 s := by
    intro s hs
    have h := (speedOfUnit hf u one p s hs).sub (hasDerivAt_id' s)
    rw [sub_self] at h
    exact h
  have e := (F.interval p).ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := fun r => u.val (F.curve p r) - r)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen (F.interval p).isOpen hs, (hd s hs).hasFDerivAt.fderiv]
      simp) ht (hf p).1
  simpa [(hf p).2.1,sub_eq_iff_eq_add',sub_zero] using e

def absolute (hf : IsMaximalFamily X F) (u : GlobalSmooth S)
    (one : ∀ p, action u p (X.val p) = 1) : InteriorAction S u.val := by
  have hsm := (mem_globalSmoothAlgebra_iff S _).mp u.property
  have cg := scalarContinuous hsm
  let j : M × ℝ → ℝ × M := fun p => (p.2 - u.val p.1,p.1)
  have cj : Continuous j := by unfold j; fun_prop
  obtain ⟨op,smooth⟩ := JointTopology.Flow.flow.2.1 S B X F hf
  have hit (x : M) (t : ℝ) (ht : (x,t) ∈ j ⁻¹' flowDomain F) :
      u.val (F.curve x (t - u.val x)) = t := (elapsed hf u one x _ ht).trans (sub_add_cancel _ _)
  refine {
    run := fun x t => F.curve x (t - u.val x)
    dom := j ⁻¹' flowDomain F
    op := op.preimage cj
    diag := ?_
    stay := ?_
    hit := hit
    link := ?_
    cont := fun p hp => (smooth (j p) hp).1.comp cj.continuousAt
    plot := ?_ }
  · intro x
    change u.val x - u.val x ∈ (F.interval x).carrier
    rw [sub_self]
    exact (hf x).1
  · intro x
    rw [sub_self,(hf x).2.1]
  · intro x t h s
    obtain ⟨eq,law⟩ := JointTopology.Flow.flow.2.2.1 S B X F hf x (t-u.val x) h
    have add : t - u.val x + (s - t) = s - u.val x := by ring
    change (s - u.val (F.curve x (t-u.val x)) ∈ (F.interval (F.curve x (t-u.val x))).carrier ↔
      s - u.val x ∈ (F.interval x).carrier) ∧ _
    rw [hit x t h,eq,mem_ofPred_eq,add]
    refine ⟨Iff.rfl,fun hs => ?_⟩
    exact (law (s-t) (by rw [add]; exact hs)).trans (congrArg (F.curve x) add)
  · intro k s x f t h cf ct
    apply flowPlot (t := fun y => t y - u.val (f y)) _ cf (smooth _ h)
    obtain ⟨U,ou,mu,A,sa,ea⟩ := ct
    obtain ⟨V,ov,mv,G,sg,eg⟩ := scalarPlot hsm cf
    refine ⟨U ∩ V,ou.inter ov,⟨mu,mv⟩,fun z => A z - G z,
      (sa.mono inter_subset_left).sub (sg.mono inter_subset_right),?_⟩
    filter_upwards [ea,eg] with y a b
    exact congrArg₂ (· - ·) a b

end Fields

variable (D : Data H a c g)
include D in
theorem regular_open : IsOpen {t | regular C g t t} := by
  have fin : {x | IsCritical C.W.smooth g x}.Finite :=
    H.finite.subset fun x hx => (D.critical _).mp hx
  have eq : {t | regular C g t t} = (g '' {x | IsCritical C.W.smooth g x})ᶜ := by
    ext t
    constructor
    · rintro reg ⟨x,hx,rfl⟩
      exact reg x ⟨le_rfl,le_rfl⟩ hx
    · intro h x hx hc
      exact h ⟨x,hc,le_antisymm hx.2 hx.1⟩
  rw [eq]
  exact (fin.image g).isClosed.isOpen_compl

def core (C : Region.{u} d) (g : C.W.X → ℝ) : Set C.W.X :=
  g ⁻¹' (Ioo 0 1 ∩ {t | regular C g t t})

open RegularSlab TangentBundleData VectorFieldData MaximalFlowData

include D in
theorem coreDomain :
    ∃ S : Manifold (d+1) .euclidean (core C g), IsSmoothReal S (g ∘ Subtype.val) ∧
      (∀ p, ¬ IsCritical S (g ∘ Subtype.val) p) ∧
      ∀ {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → core C g) (x : s),
        charts S s f x ↔ plotsOn C (core C g) s f x := by
  have op : IsOpen (core C g) :=
    (isOpen_Ioo.inter (regular_open (D := D))).preimage (scalarContinuous D.morse.1)
  have dis : Disjoint (core C g) (boundary C.W.smooth) := by
    rw [← C.ends,← H.bottom,← H.top,← D.outsideLevel 0 (fun h => h.1.not_ge D.lo),
      ← D.outsideLevel 1 (fun h => h.2.not_ge D.hi)]
    exact disjoint_left.mpr fun x hx h => h.elim hx.1.1.ne' hx.1.2.ne
  exact regularDomain D.morse.1 _ op dis fun p hp => hp.2 p ⟨le_rfl,le_rfl⟩

/-- Compactness away from the side separates the changed region from
the unchanged levels, even on slightly larger time bands. -/
theorem Data.buffers (D : Data H a c g) :
    ∃ b e, a < b ∧ b < e ∧ e < c ∧
      (∀ t ∉ Ioo b e, t ∈ D.inactive ∧ level g t = level H.h t) ∧
      regular C g a b ∧ regular C g e c := by
  have gm := scalarContinuous D.morse.1
  have hm := scalarContinuous H.morse.1
  obtain ⟨w,hw⟩ := D.strip
  let K := (C.side '' {p | p.1.2.val < (min w H.width).val})ᶜ ∩ (H.h ⁻¹' D.inactive)ᶜ
  have ck : IsCompact K := (C.compact _).inter_right (D.op.preimage hm).isClosed_compl
  have safe (t) (ht : t ∉ Ioo a c) : t ∉ g '' K := by
    rintro ⟨x,hx,h⟩
    have m : x ∈ level g t := h
    rw [D.outsideLevel t ht] at m
    exact hx.2 (show H.h x ∈ D.inactive from (show H.h x = t from m).symm ▸ D.outside ht)
  let V := D.inactive ∩ (g '' K)ᶜ
  have ov : IsOpen V := D.op.inter (ck.image gm).isClosed.isOpen_compl
  have out (t) (ht : t ∉ Ioo a c) : t ∈ V := ⟨D.outside ht,safe t ht⟩
  have valid (t) (h : t ∈ V) : t ∈ D.inactive ∧ level g t = level H.h t := by
    refine ⟨h.1,?_⟩
    ext x
    change g x = t ↔ H.h x = t
    constructor
    · intro hx
      by_cases v : H.h x ∈ D.inactive
      · exact (D.read v).symm.trans hx
      by_cases i : x ∈ C.side '' {p | p.1.2.val < (min w H.width).val}
      · obtain ⟨p,hp,rfl⟩ := i
        have m : p.1.2.val < min w.val H.width.val := hp
        exact (H.side p.1 (lt_min_iff.mp m).2 p.2).1.trans
          ((hw p (lt_min_iff.mp m).1).symm.trans hx)
      exact False.elim (h.2 ⟨x,⟨i,v⟩,hx⟩)
    · intro hx
      exact (D.read (hx.symm ▸ h.1)).trans hx
  have transfer (t) (ht : t ∉ Ioo a c) (reg : regular C H.h t t) : regular C g t t := by
    intro x hx hc
    have m : x ∈ level g t := le_antisymm hx.2 hx.1
    rw [D.outsideLevel t ht] at m
    have e : H.h x = t := m
    exact reg x ⟨e.ge,e.le⟩ ((D.critical x).mp hc)
  have oa : a ∉ Ioo a c := fun h => lt_irrefl _ h.1
  have oc : c ∉ Ioo a c := fun h => lt_irrefl _ h.2
  have op := ov.inter (regular_open (D := D))
  obtain ⟨u,hu,subu⟩ := Metric.isOpen_iff.mp op a ⟨out a oa,transfer a oa D.left⟩
  obtain ⟨v,hv,subv⟩ := Metric.isOpen_iff.mp op c ⟨out c oc,transfer c oc D.right⟩
  obtain ⟨b,ab,hb⟩ := exists_between (lt_min D.lt (show a < a + u by linarith))
  obtain ⟨e,he,ec⟩ := exists_between (max_lt (lt_min_iff.mp hb).1 (show c - v < c by linarith))
  have L (t) (h : t ∈ Icc a b) := subu (show t ∈ Metric.ball a u by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2,(lt_min_iff.mp hb).2])
  have R (t) (h : t ∈ Icc e c) := subv (show t ∈ Metric.ball c v by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2,(max_lt_iff.mp he).2])
  refine ⟨b,e,ab,(max_lt_iff.mp he).1,ec,?_,fun x hx => (L _ hx).2 x ⟨le_rfl,le_rfl⟩,
    fun x hx => (R _ hx).2 x ⟨le_rfl,le_rfl⟩⟩
  intro t ht
  apply valid
  by_cases m : t ∈ Ioo a c
  · rcases le_or_gt t b with h|h
    · exact (L _ ⟨m.1.le,h⟩).1
    exact (R _ ⟨le_of_not_gt fun h' => ht ⟨h,h'⟩,m.2.le⟩).1
  exact out _ m


/-- A closed subset of a given open side strip containing a thinner
strip. Compactness of the complement and escape suffice. -/
theorem sideBuffer (C : Region.{u} d) (w : Radius) :
    ∃ (A : Set C.W.X) (r : Radius), IsClosed A ∧
      A ⊆ C.side '' {p | p.1.2.val < w.val} ∧
      ∀ p, p.1.2.val < r.val → C.side p ∈ A := by
  obtain ⟨χ,⟨_,_,⟨V,ov,sub,eq⟩,_⟩,compact⟩ :=
    exists_compactly_supported_smooth_cutoff C.W.smooth _ univ (C.compact w)
      isOpen_univ (subset_univ _)
  obtain ⟨r,hr⟩ := C.escape _ compact
  refine ⟨Vᶜ,r,ov.isClosed_compl,fun x hx => Classical.byContradiction fun h => hx (sub h),?_⟩
  intro p hp hv
  exact hr p hp (subset_closure (show χ (C.side p) ≠ 0 by
    have e := eq hv
    exact e.trans_ne one_ne_zero))

section
open VectorFields
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
  (B : TangentBundleStructure S)

/-- It suffices to extend each prescribed velocity germ to some smooth
field. There is no speed condition on that extension away from the germ. -/
theorem relativeUnit (u : GlobalSmooth S) (reg : ∀ x, ¬ IsCritical S u.val x)
    (A : Set M) (closed : IsClosed A) (v : ∀ x, TangentSpace S x)
    (localRep : ∀ x ∈ A, ∃ X : SmoothField B, ∀ᶠ y in 𝓝 x,
      action u y (X.val y) = 1 ∧ (y ∈ A → X.val y = v y)) :
    ∃ Y : SmoothField B, (∀ p, action u p (Y.val p) = 1) ∧ ∀ p ∈ A, Y.val p = v p := by
  classical
  obtain ⟨Z,hZ⟩ := unitField B u reg
  have cover (x : M) : ∃ (X : SmoothField B) (U : Set M), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, action u y (X.val y) = 1 ∧ (y ∈ A → X.val y = v y) := by
    by_cases h : x ∈ A
    · obtain ⟨X,hX⟩ := localRep x h
      obtain ⟨U,sub,o,m⟩ := mem_nhds_iff.mp hX
      exact ⟨X,U,o,m,fun _ hy => sub hy⟩
    exact ⟨Z,Aᶜ,closed.isOpen_compl,h,fun y hy => ⟨hZ y,fun m => (hy m).elim⟩⟩
  choose X U o m e using cover
  obtain ⟨Y,one,agree⟩ := patchUnit u U o m X (fun i p h => (e i p h).1)
  exact ⟨Y,one,fun p hp => agree p (v p) fun i hi => (e i p hi).2 hp⟩
end

end IndexGeometry.TOP08.SideMorse.Exchange.Relative

end

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange.Relative
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds
open VectorFields TangentBundleData VectorFieldData RegularSlab IntegralCurves
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : Manifold n .euclidean M}
  {B : TangentBundleStructure S}

def SmoothStep (S : Manifold n .euclidean M) (R : M → ℝ → M) (x : M) : Prop :=
  ∀ {k} {s : Set (ModelData.Euclidean k)} {z : s} (f : s → M) (t : s → ℝ),
    f z = x → t z = 0 → charts S s f z → ambient id s t z →
    charts S s (fun y => R (f y) (t y)) z

variable {R : M → ℝ → M}

theorem smoothVelocity {x : M} (h : SmoothStep S R x) (u : GlobalSmooth S) :
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val
      (fun y => deriv (fun t => u.val (R y t)) 0) x ∧
    DifferentiableAt ℝ (fun t => u.val (R x t)) 0 := by
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨L⟩ : Nonempty ((ModelData.Euclidean n × ℝ) ≃L[ℝ] ModelData.Euclidean (n+1)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp [ModelData.Euclidean,Module.finrank_prod])
  let s := (univ : Set (ModelData.Euclidean (n+1)))
  let z : s := ⟨L ((e x).val,0),mem_univ _⟩
  let y := fun p : s => modelPoint (L.symm p.val).1
  let f := fun p => e.symm (y p)
  let t := fun p : s => (L.symm p.val).2
  have yz : y z = e x := by simp [y,z,modelPoint]
  have fz : f z = x := by rw [show f z = e.symm (y z) from rfl,yz,e.left_inv hx]
  have cy : Continuous y := modelPoint_continuous.comp
    (L.symm.continuous.comp continuous_subtype_val).fst
  have mz : y z ∈ e.target := yz.symm ▸ e.map_source hx
  have cf : charts S s f z := by
    apply (DGlue.testChart S he s f z (fz.symm ▸ hx)).mpr
    refine ⟨(e.symm.continuousAt mz).comp cy.continuousAt,univ,isOpen_univ,mem_univ _,
      fun w => (L.symm w).1,(contDiff_fst.comp L.symm.contDiff).contDiffOn,?_⟩
    filter_upwards [cy.continuousAt.eventually (e.open_target.eventually_mem mz)] with p hp
    exact congrArg Subtype.val (e.right_inv hp).symm
  have ct : ambient id s t z := ⟨univ,isOpen_univ,mem_univ _,fun w => (L.symm w).2,
    (contDiff_snd.comp L.symm.contDiff).contDiffOn,EventuallyEq.rfl⟩
  obtain ⟨U,o,m,G,sg,eg⟩ := scalarPlot ((mem_globalSmoothAlgebra_iff S _).mp u.property)
    (h f t fz (by simp [t,z]) cf ct)
  let j := fun p : M × ℝ => (⟨L ((e p.1).val,p.2),mem_univ _⟩ : s)
  have ce : ContinuousAt (fun q => (e q).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
  have cj : Tendsto j (𝓝 (x,(0:ℝ))) (𝓝 z) := by
    apply ContinuousAt.tendsto (f := j)
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have ca : ContinuousAt (fun p : M × ℝ => (e p.1).val) (x,0) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun y => (e y).val) (x := (x,(0:ℝ))) ce continuousAt_fst
    exact L.continuous.continuousAt.comp (ca.prodMk continuousAt_snd)
  have eq : ∀ᶠ p : M × ℝ in 𝓝 (x,0), G (j p).val = u.val (R p.1 p.2) := by
    filter_upwards [cj.eventually eg,continuousAt_fst.eventually
      (e.open_source.eventually_mem hx)] with p hp hs
    simpa [Function.comp_def,f,y,t,j,modelPoint,e.left_inv hs] using hp
  let b := fun v : ModelData.Euclidean n => L (v,0)
  have cb : ContDiff ℝ (⊤ : ℕ∞) b := L.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have near : ∀ᶠ q in 𝓝 x, HasDerivAt (fun t => u.val (R q t))
      (fderiv ℝ G (b (e q).val) (L (0,1))) 0 := by
    obtain ⟨A,ha,B,hb,ab⟩ := mem_prod_iff.mp (show _ ∈ 𝓝 x ×ˢ 𝓝 (0:ℝ) by
      rw [← nhds_prod_eq]; exact eq)
    filter_upwards [ha,(cb.continuous.continuousAt.comp ce).eventually
      (o.eventually_mem m)] with q hq hq'
    have dv : HasDerivAt (fun t : ℝ => ((e q).val,t)) ((0 : ModelData.Euclidean n),1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have dl := L.hasFDerivAt.comp_hasDerivAt 0 dv
    apply (((sg.contDiffAt (o.mem_nhds hq')).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 dl).congr_of_eventuallyEq
    filter_upwards [hb] with t ht
    exact (show G (j (q,t)).val = _ from ab (show (q,t) ∈ A ×ˢ B from ⟨hq,ht⟩)).symm
  refine ⟨scalarContDiffAt_of_chart S.smoothStructure.property.1 he hx
    ⟨b ⁻¹' U,o.preimage cb.continuous,m,fun v => fderiv ℝ G (b v) (L (0,1)),?_,
      near.mono fun _ hd => hd.deriv.symm⟩,near.self_of_nhds.differentiableAt⟩
  exact ((sg.fderiv_of_isOpen o (m := (⊤ : ℕ∞)) (by simp)).comp cb.contDiffOn
    (fun _ h => h)).clm_apply contDiffOn_const

def stepDerivation (h : ∀ x, SmoothStep S R x) (zero : ∀ x, R x 0 = x) :
    RealDerivation S where
  toFun f := ⟨fun x => deriv (fun t => f.val (R x t)) 0,
    (mem_globalSmoothAlgebra_iff S _).mpr fun x => (smoothVelocity (h x) f).1⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact ((smoothVelocity (h p) f).2.hasDerivAt.add
      (smoothVelocity (h p) g).2.hasDerivAt).deriv
  map_smul' c f := by
    apply Subtype.ext
    funext p
    exact ((smoothVelocity (h p) f).2.hasDerivAt.const_mul c).deriv
  map_one_eq_zero' := by
    apply Subtype.ext
    funext p
    exact (hasDerivAt_const (0:ℝ) (1:ℝ)).deriv
  leibniz' f g := by
    apply Subtype.ext
    funext p
    change deriv (fun t => f.val (R p t) * g.val (R p t)) 0 =
      f.val p * deriv (fun t => g.val (R p t)) 0 + g.val p * deriv (fun t => f.val (R p t)) 0
    refine ((smoothVelocity (h p) f).2.hasDerivAt.mul
      (smoothVelocity (h p) g).2.hasDerivAt).deriv.trans ?_
    rw [zero]
    ring

def Velocity (_B : TangentBundleStructure S) (x : M) (v : TangentSpace S x)
    (γ : ℝ → M) : Prop :=
  ∀ f : GlobalSmooth S, HasDerivAt (fun t => f.val (γ t)) (action f x v) 0

theorem stepField (B : TangentBundleStructure S) (h : ∀ x, SmoothStep S R x)
    (zero : ∀ x, R x 0 = x) :
    ∃ X : SmoothField B, ∀ x, Velocity B x (X.val x) (R x) := by
  let D := stepDerivation h zero
  refine ⟨fieldOfDerivation S B D,fun x f => ?_⟩
  have e : (D f).val x = action f x ((fieldOfDerivation S B D).val x) :=
    fieldOfDerivation_represents S B D x f _ rfl
  rw [← e]
  exact (smoothVelocity (h x) f).2.hasDerivAt

theorem Velocity.coord {x : M} {v : TangentSpace S x} {γ : ℝ → M}
    (hv : Velocity B x v γ) (hγ : Tendsto γ (𝓝 0) (𝓝 x))
    (e : ModelData.ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hx : x ∈ e.source) :
    HasDerivAt (fun t => (e (γ t)).val) (B.fiberCoordinates.equiv e he x hx v) 0 := by
  obtain ⟨U,o,m,_,g,eq⟩ := chart_global_extensions S e he x hx
  obtain ⟨coords,hc,hv'⟩ := B.fiberCoordinates.isCoordinates e he x hx
  apply hasDerivAt_pi.mpr
  intro i
  have ge : globalToGerm S x (g i) = coords i := by
    apply Subtype.ext
    rw [hc]
    exact Germ.coe_eq.mpr ((o.eventually_mem m).mono fun _ h => eq i h)
  rw [hv',← ge]
  exact (hv (g i)).congr_of_eventuallyEq
    ((hγ.eventually (o.eventually_mem m)).mono fun _ h => (eq i h).symm)

theorem integralOfVelocity {X : SmoothField B} {γ : ℝ → M} {I : Set ℝ} (o : IsOpen I)
    (c : ContinuousOn γ I) (h : ∀ t ∈ I, Velocity B (γ t) (X.val (γ t)) (fun s => γ (t+s))) :
    IntegralCurveData.IsIntegralCurveOn X I γ := by
  refine ⟨c,?_⟩
  intro t ht e he hx
  let z := fun s => (e (γ s)).val
  have vel (s) (hs : s ∈ I) (m : γ s ∈ e.source) :
      HasDerivAt z (B.fiberCoordinates.equiv e he (γ s) m (X.val (γ s))) s := by
    have lim : Tendsto (fun t => γ (s+t)) (𝓝 0) (𝓝 (γ s)) := by
      have l : Tendsto (fun t => s+t) (𝓝 0) (𝓝 s) := by
        simpa using (show Continuous (fun t : ℝ => s+t) by fun_prop).tendsto 0
      exact (c.continuousAt (o.mem_nhds hs)).tendsto.comp l
    have d := (h s hs).coord lim e he m
    have w := d.scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    simpa [Function.comp_def, z] using w
  refine ⟨?_,vel _ ht hx⟩
  obtain ⟨U,ou,mu,F,sf,eq⟩ := field_local_coordinates S B X (γ t) e he hx
  have near : ∀ᶠ s in 𝓝 t, s ∈ I ∧ z s ∈ U ∧ HasDerivAt z (F (z s)) s := by
    filter_upwards [o.eventually_mem ht,(vel _ ht hx).continuousAt.eventually (ou.eventually_mem mu),
      (c.continuousAt (o.mem_nhds ht)).eventually eq] with s hs hU hs'
    obtain ⟨mem,ef⟩ := hs'
    exact ⟨hs,hU,ef.symm ▸ vel s hs mem⟩
  obtain ⟨V,hv,ov,mv⟩ := eventually_nhds_iff.mp near
  exact (smooth_of_autonomous ov sf (fun s hs => (hv s hs).2.2.continuousAt.continuousWithinAt)
    (fun s hs => (hv s hs).2.1) (fun s hs => (hv s hs).2.2)).contDiffAt (ov.mem_nhds mv)

theorem prescribedField (B : TangentBundleStructure S) (u : GlobalSmooth S)
    (reg : ∀ x, ¬ IsCritical S u.val x)
    {A U : Set M} (cl : IsClosed A) (op : IsOpen U) (sub : A ⊆ U)
    (zero : ∀ x, R x 0 = x) (h : ∀ x ∈ U, SmoothStep S R x)
    (clock : ∀ x ∈ U, ∀ᶠ t in 𝓝 (0:ℝ), u.val (R x t) = u.val x + t) :
    ∃ X : SmoothField B, (∀ x, action u x (X.val x) = 1) ∧
      ∀ x ∈ A, Velocity B x (X.val x) (R x) := by
  obtain ⟨χ,sm,_,⟨V,ov,av,one⟩,supp⟩ := exists_smooth_cutoff S A U cl op sub
  let G := fun x t => R x (χ x * t)
  have step (x) : SmoothStep S G x := by
    intro k s z f t fx tz cf ct
    by_cases hx : x ∈ U
    · apply h x hx f (fun y => χ (f y) * t y) fx (by simp [tz]) cf
      obtain ⟨W,o,m,F,hF,e⟩ := scalarPlot sm cf
      obtain ⟨T,o',m',T',hT,e'⟩ := ct
      refine ⟨W ∩ T,o.inter o',⟨m,m'⟩,fun y => F y * T' y,
        (hF.mono inter_subset_left).mul (hT.mono inter_subset_right),?_⟩
      filter_upwards [e,e'] with y ey ey'
      exact congrArg₂ (· * ·) ey ey'
    · refine (DGlue.chartsCongr S ?_).mp cf
      have hn : f z ∉ ModelData.sectionSupport χ := fun b => hx (fx ▸ supp b)
      filter_upwards [cf.1.eventually (isClosed_closure.isOpen_compl.eventually_mem hn)] with y hy
      have hz : χ (f y) = 0 := not_not.mp fun b => hy (subset_closure b)
      simp [G,hz,zero]
  obtain ⟨Y,hy⟩ := stepField B step (by simp [G,zero])
  have vel (x) (hx : x ∈ V) : Velocity B x (Y.val x) (R x) := by
    simpa [G,show χ x = 1 from one hx] using hy x
  obtain ⟨X,unit,agree⟩ := relativeUnit B u reg A cl Y.val (by
    intro x hx
    refine ⟨Y,?_⟩
    filter_upwards [ov.eventually_mem (av hx),op.eventually_mem (sub hx)] with y yv yu
    refine ⟨(vel _ yv u).unique ?_,fun _ => rfl⟩
    exact ((hasDerivAt_id' (0:ℝ)).const_add (u.val y)).congr_of_eventuallyEq (clock y yu))
  exact ⟨X,unit,fun x hx => by rw [agree x hx]; exact vel x (av hx)⟩

open MaximalFlowData
/-- Agreement with any prescribed local trajectory on an open interval. -/
theorem follows {X : SmoothField B} {F : CurveFamily M} {A : Set M}
    (hf : IsMaximalFamily X F) (u : GlobalSmooth S) (one : ∀ p, action u p (X.val p) = 1)
    (vel : ∀ x ∈ A, Velocity B x (X.val x) (R x))
    (x : M) {l r : ℝ} (hx : u.val x ∈ Ioo l r) (γ : ℝ → M)
    (start : γ (u.val x) = x) (cont : ContinuousOn γ (Ioo l r))
    (inside : ∀ t ∈ Ioo l r, γ t ∈ A)
    (step : ∀ t ∈ Ioo l r, ∀ᶠ s in 𝓝 (0:ℝ), γ (t+s) = R (γ t) s)
    (t : ℝ) (ht : t ∈ Ioo l r) :
    (x,t) ∈ (absolute hf u one).dom ∧ (absolute hf u one).run x t = γ t := by
  let J := Ioo (l - u.val x) (r - u.val x)
  have tr (s : ℝ) : s ∈ J ↔ u.val x + s ∈ Ioo l r := by
    simp only [J,mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have z : (0:ℝ) ∈ J := (tr _).mpr (by simpa)
  let I : D13Unified.OpenTimeInterval := ⟨⟨J,⟨_,z⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩
  let η := fun s => γ (u.val x + s)
  have ic : IntegralCurveData.IsIntegralCurveOn X J η := by
    refine integralOfVelocity isOpen_Ioo (cont.comp
      (show Continuous (fun s : ℝ => u.val x + s) by fun_prop).continuousOn
      (fun s hs => (tr s).mp hs)) ?_
    intro s hs f
    have b := (tr s).mp hs
    apply (vel _ (inside _ b) f).congr_of_eventuallyEq
    filter_upwards [step _ b] with v hv
    simp only [η,← add_assoc,hv]
  obtain ⟨sub,eq⟩ := (hf x).2.2.2 I η z (by simpa [η]) ic
  have m : t - u.val x ∈ J := (tr _).mpr (by simpa)
  exact ⟨sub m,(eq m).trans (by simp [η])⟩

section Old
variable {d : ℕ} {C : Region.{u} d} {H : Height C} {a c l r : ℝ} {g : C.W.X → ℝ}

/-- Extend a locally valid family by the value at its base point. -/
theorem liftNear {α : Type*} [TopologicalSpace α] {z : α} {Y : Type*}
    {s : Set Y} (f : α → Y) (h : ∀ᶠ y in 𝓝 z, f y ∈ s) :
    ∃ u : α → s, (fun y => (u y).val) =ᶠ[𝓝 z] f := by
  classical
  refine ⟨fun y => if m : f y ∈ s then ⟨f y,m⟩ else ⟨f z,h.self_of_nhds⟩,?_⟩
  filter_upwards [h] with y hy
  simp [hy]

theorem oldPlot (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C H.h l r)
    {k} {s : Set (ModelData.Euclidean k)} {z : s} (f : s → C.W.X) (t : s → ℝ)
    (hf : ∀ᶠ y in 𝓝 z, f y ∈ slab H.h l r) (ht : ∀ᶠ y in 𝓝 z, t y ∈ Icc l r)
    (cf : charts C.W.smooth s f z) (ct : ambient id s t z) :
    charts C.W.smooth s (fun y => H.flow.move (f y) (t y)) z := by
  let b := t z
  let j := fun p : level H.h b × Icc l r => H.flow.move p.1.val p.2.val
  obtain ⟨tr,pr⟩ := H.flow.travel l r hl hr reg
  obtain ⟨_,rangej,mat⟩ := pr b ht.self_of_nhds
  have mem : ∀ᶠ y in 𝓝 z, f y ∈ range j := by rw [show range j = _ from rangej]; exact hf
  obtain ⟨u,eu⟩ := liftNear f mem
  let q := fun y => (u y).property.choose
  have eq : j ∘ q =ᶠ[𝓝 z] f := eu.mono fun y hy => (u y).property.choose_spec.trans hy
  have cq := (mat _ k s q z rfl).mpr ((DGlue.chartsCongr _ eq).mpr cf)
  obtain ⟨v,ev⟩ := liftNear t ht
  have cv : ambient Subtype.val s v z := by
    obtain ⟨U,o,m,T,hT,e⟩ := ct
    exact ⟨U,o,m,T,hT,e.trans ev.symm⟩
  apply (DGlue.chartsCongr _ _).mp
    ((mat _ k s (fun y => ((q y).1,v y)) z rfl).mp ⟨cq.1,cv⟩)
  filter_upwards [eq,ev] with y ey hy
  have a : (q y).1.val ∈ slab H.h l r := by
    change H.h _ ∈ Icc l r
    rw [show H.h _ = b from (q y).1.property]
    exact ht.self_of_nhds
  rw [← ey,← hy]
  exact (tr _ a _ (q y).2.property).2 _ (v y).property |>.symm

def strip (C : Region.{u} d) (w : Radius) := C.side '' {p | p.1.2.val < w.val}

theorem openStrip (w : Radius) : IsOpen (strip C w) :=
  C.chart.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const)

theorem sidePlot {k} {s : Set (ModelData.Euclidean k)} {z : s} (f : s → C.W.X) (t : s → ℝ)
    (hf : f z ∈ strip C H.width) (ht : ∀ᶠ y in 𝓝 z, t y ∈ Icc 0 1)
    (cf : charts C.W.smooth s f z) (ct : ambient id s t z) :
    charts C.W.smooth s (fun y => H.flow.move (f y) (t y)) z := by
  obtain ⟨u,eu⟩ := liftNear f (cf.1.eventually ((openStrip H.width).eventually_mem hf))
  let q := fun y => (u y).property.choose
  have eq : C.side ∘ q =ᶠ[𝓝 z] f :=
    eu.mono fun y hy => (u y).property.choose_spec.2.trans hy
  have cq := (C.chart.2 _ k s q z rfl).mpr ((DGlue.chartsCongr _ eq).mpr cf)
  obtain ⟨v,ev⟩ := liftNear t ht
  have cv : ambient Subtype.val s v z := by
    obtain ⟨U,o,m,T,hT,e⟩ := ct
    exact ⟨U,o,m,T,hT,e.trans ev.symm⟩
  apply (DGlue.chartsCongr _ _).mp
    ((C.chart.2 _ k s (fun y => ((q y).1,v y)) z rfl).mp ⟨cq.1,cv⟩)
  filter_upwards [eq,ev] with y ey hy
  rw [← ey,← hy]
  exact (H.side _ (u y).property.choose_spec.1 (q y).2).2.2 (v y) |>.symm

variable (D : Data H a c g)

theorem openCore (D : Data H a c g) : IsOpen (core C g) :=
  (isOpen_Ioo.inter (regular_open (D := D))).preimage (scalarContinuous D.morse.1)

theorem oldCont (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C H.h l r)
    {x : C.W.X} (hx : x ∈ slab H.h l r) :
    ContinuousOn (H.flow.move x) (Icc l r) := by
  have e := ((H.flow.travel _ _ hl hr reg).2 (H.h x) hx).1
  rw [continuousOn_iff_continuous_domRestrict]
  exact e.continuous.comp ((continuous_const (y := (⟨x,rfl⟩ : level H.h (H.h x)))).prodMk (continuous_id (X := Icc l r)))

theorem oldOpen (H : Height C) : IsOpen {t | regular C H.h t t} := by
  have eq : {t | regular C H.h t t} =
      (H.h '' {x | IsCritical C.W.smooth H.h x})ᶜ := by
    ext t
    constructor
    · rintro reg ⟨x,hx,rfl⟩
      exact reg x ⟨le_rfl,le_rfl⟩ hx
    · intro h x hx hc
      exact h ⟨x,hc,le_antisymm hx.2 hx.1⟩
  rw [eq]
  exact (H.finite.image H.h).isClosed.isOpen_compl

def usable (H : Height C) (x : C.W.X) :=
  regular C H.h (H.h x) (H.h x) ∨ x ∈ strip C H.width

theorem oldBand {x : C.W.X} (hx : H.h x ∈ Ioo 0 1)
    (reg : regular C H.h (H.h x) (H.h x)) :
    ∃ l r, 0 ≤ l ∧ r ≤ 1 ∧ regular C H.h l r ∧ H.h x ∈ Ioo l r := by
  obtain ⟨l,r,m,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_Ioo.inter (oldOpen H)).mem_nhds (show H.h x ∈ Ioo 0 1 ∩ _ from ⟨hx,reg⟩))
  obtain ⟨u,lu,ux⟩ := exists_between m.1
  obtain ⟨v,xv,vr⟩ := exists_between m.2
  have s := Icc_subset_Ioo lu vr
  exact ⟨u,v,(sub ⟨lu,ux.trans m.2⟩).1.1.le,(sub ⟨m.1.trans xv,vr⟩).1.2.le,
    fun y hy => (sub (s hy)).2 y ⟨le_rfl,le_rfl⟩,ux,xv⟩

theorem oldGerm {x : C.W.X} (hx : H.h x ∈ Ioo 0 1) (h : usable H x) :
    ContinuousAt (H.flow.move x) (H.h x) ∧
      ∀ᶠ t in 𝓝 (H.h x), H.h (H.flow.move x t) = t := by
  rcases h with reg|⟨p,hp,rfl⟩
  · obtain ⟨l,r,hl,hr,rh,hx⟩ := oldBand hx reg
    have m := Icc_mem_nhds hx.1 hx.2
    exact ⟨(oldCont hl hr rh (x := x) (show H.h x ∈ Icc l r from mem_of_mem_nhds m)).continuousAt m,
      eventually_of_mem m fun t ht =>
        ((H.flow.travel _ _ hl hr rh).1 x (show H.h x ∈ Icc l r from mem_of_mem_nhds m) t ht).1⟩
  · let t : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
    have ct : Continuous t := continuous_projIcc
    have eq : ∀ᶠ s in 𝓝 (H.h (C.side p)),
        H.flow.move (C.side p) s = C.side (p.1,t s) ∧ (t s).val = s := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
      have e : (t s).val = s := congrArg Subtype.val (Set.projIcc_of_mem _ hs)
      exact ⟨(congrArg (H.flow.move (C.side p)) e.symm).trans ((H.side _ hp p.2).2.2 (t s)),e⟩
    exact ⟨(C.chart.1.continuous.comp (continuous_const.prodMk ct)).continuousAt.congr
      (eq.mono fun _ h => h.1.symm),eq.mono fun s h => by
        rw [h.1,(H.side _ hp (t s)).1,h.2]⟩

open Classical in
def step (H : Height C) (g : C.W.X → ℝ) (x : core C g) (s : ℝ) : core C g :=
  if m : H.flow.move x.val (H.h x.val + s) ∈ core C g then
    ⟨_,m⟩ else x

theorem step_zero (x : core C g) : step H g x 0 = x := by
  apply Subtype.ext
  unfold step
  split
  · exact (congrArg (H.flow.move x.val) (add_zero _)).trans (H.flow.stay _)
  · rfl

theorem step_val (x : core C g) (s : ℝ) (h : H.flow.move x.val (H.h x.val + s) ∈ core C g) :
    (step H g x s).val = H.flow.move x.val (H.h x.val + s) := by
  simp [step,h]

abbrev CoreCharts (C : Region.{u} d) (g : C.W.X → ℝ)
    (S : Manifold (d+1) .euclidean (core C g)) :=
  ∀ {k : ℕ} (s : Set (ModelData.Euclidean k)) (f : s → core C g) (x : s),
    charts S s f x ↔ plotsOn C (core C g) s f x

include D in
theorem step_smooth {T : Manifold (d+1) .euclidean (core C g)} (plots : CoreCharts C g T)
    {x : core C g} (u : usable H x.val) (e : g x.val = H.h x.val) :
    SmoothStep T (step H g) x := by
  intro k s z f t fx tz cf ct
  let w := fun y => (f y).val
  let b := fun y => H.h (w y) + t y
  have fz : w z = x.val := congrArg Subtype.val fx
  have bz : b z = H.h x.val := by simp [b,fz,tz]
  have cw : charts C.W.smooth s w z := (plots _ _ _).mp cf
  obtain ⟨U,o,m,T',hT,et⟩ := ct
  have cont : ContinuousAt t z := ((hT.continuousOn.continuousAt (o.mem_nhds m)).comp
    continuousAt_subtype_val).congr et
  have cb : ContinuousAt b z :=
    ((scalarContinuous H.morse.1).continuousAt.comp cw.1).add cont
  have sb : ambient id s b z := by
    obtain ⟨V,ov,mv,F,hF,ef⟩ := scalarPlot H.morse.1 cw
    refine ⟨V ∩ U,ov.inter o,⟨mv,m⟩,fun p => F p + T' p,
      (hF.mono inter_subset_left).add (hT.mono inter_subset_right),?_⟩
    filter_upwards [ef,et] with y a b
    exact congrArg₂ (· + ·) a b
  have hi : H.h x.val ∈ Ioo 0 1 := e ▸ x.property.1
  have hr : charts C.W.smooth s (fun y => H.flow.move (w y) (b y)) z := by
    rcases u with reg|side
    · obtain ⟨l,r,hl,hr,h,hx⟩ := oldBand hi reg
      apply oldPlot hl hr h w b _ _ cw sb
      · exact ((scalarContinuous H.morse.1).continuousAt.comp cw.1).eventually
          (show ∀ᶠ y in 𝓝 (H.h (w z)), y ∈ Icc l r by rw [fz]; exact Icc_mem_nhds hx.1 hx.2)
      · exact cb.eventually (by rw [bz]; exact Icc_mem_nhds hx.1 hx.2)
    · exact sidePlot w b (fz.symm ▸ side)
        (cb.eventually (by rw [bz]; exact Icc_mem_nhds hi.1 hi.2)) cw sb
  have hm : H.flow.move (w z) (b z) ∈ core C g := by rw [fz,bz,H.flow.stay]; exact x.property
  apply (plots _ _ _).mpr
  apply (DGlue.chartsCongr _ _).mp hr
  exact (hr.1.eventually ((openCore D).eventually_mem hm)).mono
    fun y h => (step_val (f y) (t y) h).symm

structure Zone (D : Data H a c g) where
  b : ℝ
  e : ℝ
  ab : a < b
  be : b < e
  ec : e < c
  same : ∀ t ∈ Iio b ∪ Ioi e, level g t = level H.h t
  w : Radius
  small : w ≤ H.width
  vertical : ∀ p, p.1.2.val < w.val → g (C.side p) = p.2.val
  A : Set C.W.X
  U : Set C.W.X
  closed : IsClosed A
  op : IsOpen U
  sub : A ⊆ U
  keep : ∀ x, g x ∈ Iio b ∪ Ioi e → x ∈ A
  side : strip C w ⊆ A
  good : ∀ x ∈ U, g x = H.h x ∧ (x ∈ core C g → usable H x)

theorem zone (D : Data H a c g) : Nonempty (Zone D) := by
  obtain ⟨b,e,ab,be,ec,same,_⟩ := D.buffers
  obtain ⟨b',ab',bb⟩ := exists_between ab
  obtain ⟨e',ee,ec'⟩ := exists_between ec
  obtain ⟨w,hw⟩ := D.strip
  obtain ⟨A,r,cl,sub,nar⟩ := sideBuffer C (min w H.width)
  have out {t : ℝ} (h : t ∈ Iio b ∪ Ioi e) : t ∉ Ioo b e :=
    fun m => h.elim (fun h => m.1.not_ge (le_of_lt h)) (fun h => m.2.not_ge (le_of_lt h))
  have cg := scalarContinuous D.morse.1
  refine ⟨⟨b',e',ab',bb.trans (be.trans ee),ec',fun t ht => (same t (out
    (ht.imp (fun h => lt_trans h bb) (fun h => lt_trans ee h)))).2,
    min r (min w H.width), (min_le_right _ _).trans (min_le_right _ _),
    fun p hp => hw p (lt_of_lt_of_le hp (le_trans (min_le_right _ _) (min_le_left _ _))),
    (g ⁻¹' (Ioo b' e')ᶜ) ∪ A, (g ⁻¹' (Iio b ∪ Ioi e)) ∪ strip C (min w H.width),
    ?_,?_,?_,?_,?_,?_⟩⟩
  · exact (isOpen_Ioo.isClosed_compl.preimage cg).union cl
  · exact ((isOpen_Iio.union isOpen_Ioi).preimage cg).union (openStrip _)
  · rintro x (h|h)
    · left
      by_cases i : g x < b
      · exact Or.inl i
      exact Or.inr (lt_of_not_ge fun he => h ⟨bb.trans_le (le_of_not_gt i),he.trans_lt ee⟩)
    · exact .inr (sub h)
  · intro x hx
    exact .inl (fun h => hx.elim (fun i => h.1.not_ge (le_of_lt i)) (fun i => h.2.not_ge (le_of_lt i)))
  · rintro _ ⟨p,hp,rfl⟩
    exact .inr (nar _ (lt_of_lt_of_le hp (min_le_left _ _)))
  · rintro x (h|⟨p,hp,rfl⟩)
    · have eq := (same _ (out h)).2
      have m : H.h x = g x := (show x ∈ level H.h (g x) by rw [← eq]; rfl)
      refine ⟨m.symm,fun hx => .inl ?_⟩
      rw [m]
      intro y hy hc
      have v : y ∈ level g (g x) := by rw [eq]; exact le_antisymm hy.2 hy.1
      have z : g y = g x := v
      exact hx.2 y ⟨z.ge,z.le⟩ ((D.critical _).mpr hc)
    · have m := lt_min_iff.mp (show p.1.2.val < min w.val H.width.val from hp)
      exact ⟨(hw p m.1).trans (H.side _ m.2 p.2).1.symm,fun _ => .inr ⟨p,m.2,rfl⟩⟩

variable {D} (Z : Zone D)

theorem Zone.clock (x : core C g) (hx : x.val ∈ Z.U) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (step H g x t).val = g x.val + t := by
  obtain ⟨eq,u⟩ := Z.good _ hx
  obtain ⟨co,m⟩ := oldGerm (eq ▸ x.property.1) (u x.property)
  have lim : Tendsto (fun t => H.h x.val + t) (𝓝 (0:ℝ)) (𝓝 (H.h x.val)) := by
    simpa using (show Continuous (fun t => H.h x.val + t) by fun_prop).tendsto 0
  have c := co.tendsto.comp lim
  rw [H.flow.stay] at c
  filter_upwards [lim.eventually m,c.eventually ((openCore D).eventually_mem x.property),
    c.eventually (Z.op.eventually_mem hx)] with t ht hcore hu
  dsimp only [Function.comp_apply] at hu
  rw [step_val x t hcore,(Z.good _ hu).1,ht,eq]

def times (C : Region.{u} d) (g : C.W.X → ℝ) := Ioo (0:ℝ) 1 ∩ {t | regular C g t t}

structure Inside (Z : Zone D) where
  T : Manifold (d+1) .euclidean (core C g)
  plots : CoreCharts C g T
  J : InteriorAction T (g ∘ Subtype.val)
  agrees : ∀ (x : core C g) (l r : ℝ), g x.val = H.h x.val → g x.val ∈ Ioo l r → Ioo l r ⊆ times C g →
    ContinuousOn (H.flow.move x.val) (Ioo l r) →
    (∀ t ∈ Ioo l r, g (H.flow.move x.val t) = t ∧ H.flow.move x.val t ∈ Z.A ∧
      ∀ s ∈ Ioo l r, H.flow.move (H.flow.move x.val t) s = H.flow.move x.val s) →
    ∀ t ∈ Ioo l r, (x,t) ∈ J.dom ∧ (J.run x t).val = H.flow.move x.val t

theorem inside (Z : Zone D) : Nonempty (Inside Z) := by
  obtain ⟨T,sm,reg,plots⟩ := coreDomain (D := D)
  obtain ⟨B⟩ := TangentBundle.exists_bundle T
  let u : GlobalSmooth T := ⟨g ∘ Subtype.val,(mem_globalSmoothAlgebra_iff T _).mpr sm⟩
  obtain ⟨X,one,vel⟩ := prescribedField B u reg
    (Z.closed.preimage continuous_subtype_val) (Z.op.preimage continuous_subtype_val)
    (preimage_mono Z.sub) (step_zero (H := H) (g := g))
    (fun x hx => step_smooth D plots ((Z.good _ hx).2 x.property) (Z.good _ hx).1)
    Z.clock
  obtain ⟨F,hf⟩ := JointTopology.Flow.flow.1 T B X
  refine ⟨⟨T,plots,absolute hf u one,?_⟩⟩
  intro x l r same hx I co h t ht
  classical
  let γ := fun s => if hs : s ∈ Ioo l r then
    (⟨H.flow.move x.val s,show g (H.flow.move x.val s) ∈ times C g from
      (h s hs).1.symm ▸ I hs⟩ : core C g) else x
  have eq (s) (hs : s ∈ Ioo l r) : (γ s).val = H.flow.move x.val s := by simp only [γ,dite_eq_left hs]
  have m (s) (hs : s ∈ Ioo l r) : (γ s).val ∈ Z.A := (eq s hs).symm ▸ (h s hs).2.1
  have clock (s) (hs : s ∈ Ioo l r) : H.h (γ s).val = s :=
    (Z.good _ (Z.sub (m s hs))).1.symm.trans (by rw [eq s hs,(h s hs).1])
  have start : γ (g x.val) = x := by
    apply Subtype.ext
    rw [eq _ hx]
    rw [same,H.flow.stay]
  have cγ : ContinuousOn γ (Ioo l r) :=
    fun s hs => IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      ((co.congr eq) s hs)
  obtain ⟨mem,v⟩ := follows hf u one vel x hx γ start cγ m (by
    intro s hs
    filter_upwards [(show Continuous (fun b : ℝ => s+b) by fun_prop).continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show s + 0 ∈ Ioo l r by simpa))] with b hb
    have link : H.flow.move (γ s).val (H.h (γ s).val + b) = (γ (s+b)).val := by
      rw [clock _ hs,eq _ hs,eq _ hb,(h _ hs).2.2 _ hb]
    exact Subtype.ext (link.symm.trans (step_val _ _ (link.symm ▸ (γ (s+b)).property)).symm))
    t ht
  exact ⟨mem,(congrArg Subtype.val v).trans (eq t ht)⟩

theorem enlarge {U : Set ℝ} (o : IsOpen U) (lr : l ≤ r) (sub : Icc l r ⊆ U) :
    ∃ a b, a < l ∧ r < b ∧ Icc a b ⊆ U := by
  obtain ⟨a,_,ma,sa⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (o.mem_nhds (sub (left_mem_Icc.mpr lr)))
  obtain ⟨_,b,mb,sb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (o.mem_nhds (sub (right_mem_Icc.mpr lr)))
  obtain ⟨a',aa,al⟩ := exists_between ma.1
  obtain ⟨b',rb,bb⟩ := exists_between mb.2
  refine ⟨a',b',al,rb,fun s hs => ?_⟩
  rcases lt_or_ge s l with h|h
  · exact sa ⟨aa.trans_le hs.1,h.trans ma.2⟩
  rcases le_or_gt s r with i|i
  · exact sub ⟨h,i⟩
  exact sb ⟨mb.1.trans i,hs.2.trans_lt bb⟩

theorem times_open (D : Data H a c g) : IsOpen (times C g) :=
  isOpen_Ioo.inter (regular_open (D := D))

theorem Zone.old (Z : Zone D) {x} (hx : g x ∈ Iio Z.b ∪ Ioi Z.e) :
    g x = H.h x := (Z.good _ (Z.sub (Z.keep _ hx))).1

theorem Zone.reg (Z : Zone D) (reg : regular C g l r)
    (sub : Icc l r ⊆ Iio Z.b ∪ Ioi Z.e) : regular C H.h l r := by
  intro x hx hc
  have e : g x = H.h x := show x ∈ level g (H.h x) by rw [Z.same _ (sub hx)]; rfl
  exact reg _ (show g x ∈ Icc l r from e.symm ▸ (show H.h x ∈ Icc l r from hx))
    ((D.critical x).mpr hc)

variable {Z} (B : Inside Z)

theorem Inside.band (x : core C g) (hx : g x.val ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r)
    (I : Icc l r ⊆ times C g) (keep : Icc l r ⊆ Iio Z.b ∪ Ioi Z.e) :
    (x,t) ∈ B.J.dom ∧ (B.J.run x t).val = H.flow.move x.val t := by
  obtain ⟨a,b,al,rb,sub⟩ := enlarge ((times_open D).inter (isOpen_Iio.union isOpen_Ioi))
    (hx.1.trans hx.2) (subset_inter I keep)
  have ab := al.le.trans ((hx.1.trans hx.2).trans rb.le)
  have lo := (sub (left_mem_Icc.mpr ab)).1.1.1.le
  have hi := (sub (right_mem_Icc.mpr ab)).1.1.2.le
  have reg := Z.reg (l := a) (r := b) (fun y hy => (sub hy).1.2 y ⟨le_rfl,le_rfl⟩)
    (fun _ h => (sub h).2)
  have old := Z.old (keep hx)
  have xm : x.val ∈ slab H.h a b := show H.h x.val ∈ Icc a b by
    rw [← old]; exact Icc_subset_Icc al.le rb.le hx
  refine B.agrees x a b old (Icc_subset_Ioo al rb hx) (fun _ h => (sub (Ioo_subset_Icc_self h)).1)
    ((oldCont lo hi reg xm).mono Ioo_subset_Icc_self) ?_ t (Icc_subset_Ioo al rb ht)
  intro s hs
  obtain ⟨e,add⟩ := (H.flow.travel _ _ lo hi reg).1 x.val xm s (Ioo_subset_Icc_self hs)
  have k := (sub (Ioo_subset_Icc_self hs)).2
  have v : g (H.flow.move x.val s) = s := show _ ∈ level g s by rw [Z.same _ k]; exact e
  exact ⟨v,Z.keep _ (v.symm ▸ k),fun u hu => add u (Ioo_subset_Icc_self hu)⟩

theorem Inside.side (x : core C g) (h : x.val ∈ strip C Z.w)
    (hx : g x.val ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r) (I : Icc l r ⊆ times C g) :
    (x,t) ∈ B.J.dom ∧ (B.J.run x t).val = H.flow.move x.val t := by
  obtain ⟨a,b,al,rb,sub⟩ := enlarge (times_open D) (hx.1.trans hx.2) I
  have unit (s) (hs : s ∈ Ioo a b) := Ioo_subset_Icc_self (sub (Ioo_subset_Icc_self hs)).1
  have e := (Z.good _ (Z.sub (Z.side h))).1
  obtain ⟨p,hp,px⟩ := h
  have old := H.side p.1 (lt_of_lt_of_le hp Z.small)
  have move (s) (hs : s ∈ Ioo a b) :
      H.flow.move x.val s = C.side (p.1,⟨s,unit _ hs⟩) := by
    rw [← px]; exact (old p.2).2.2 ⟨s,unit _ hs⟩
  refine B.agrees x a b e (Icc_subset_Ioo al rb hx) (Ioo_subset_Icc_self.trans sub) ?_ ?_
    t (Icc_subset_Ioo al rb ht)
  · have co : Continuous (fun s : Ioo a b => C.side (p.1,⟨s.val,unit _ s.property⟩)) :=
      C.chart.1.continuous.comp (by fun_prop)
    rw [continuousOn_iff_continuous_domRestrict]
    exact co.congr fun s => (move _ s.property).symm
  intro s hs
  rw [move s hs]
  refine ⟨Z.vertical (p.1,⟨s,unit _ hs⟩) hp,Z.side ⟨(p.1,⟨s,unit _ hs⟩),hp,rfl⟩,fun v hv => ?_⟩
  rw [move v hv]
  exact (old ⟨s,unit _ hs⟩).2.2 ⟨v,unit _ hv⟩

theorem Inside.uniformTime (I : Icc l r ⊆ times C g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : core C g, g x.val ∈ Icc l r → ∀ t ∈ Icc l r,
      dist t (g x.val) < ε → (x,t) ∈ B.J.dom := by
  let K := (strip C Z.w)ᶜ ∩ slab g l r
  have cg := scalarContinuous D.morse.1
  have ck : IsCompact K := (C.compact Z.w).inter_right (isClosed_Icc.preimage cg)
  have sub : K ⊆ core C g := fun _ m => I m.2
  let L := (Subtype.val : core C g → C.W.X) ⁻¹' K
  have cl : IsCompact L := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact sub)]
    exact ck
  let F : core C g × ℝ → core C g × ℝ := fun p => (p.1,g p.1.val + p.2)
  have cf : Continuous F := by unfold F; fun_prop
  have m : L ×ˢ {(0:ℝ)} ⊆ F ⁻¹' B.J.dom := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    change (x,g x.val + t) ∈ B.J.dom
    rw [ht,add_zero]
    exact B.J.diag x
  obtain ⟨U,V,_,ov,ku,zv,h⟩ := generalized_tube_lemma cl isCompact_singleton
    (B.J.op.preimage cf) m
  obtain ⟨ε,pos,he⟩ := Metric.isOpen_iff.mp ov 0 (zv (mem_singleton _))
  refine ⟨ε,pos,?_⟩
  intro x hx t ht near
  by_cases b : x.val ∈ strip C Z.w
  · exact (B.side x b hx t ht I).1
  have v : t - g x.val ∈ V := he (by simpa [Metric.mem_ball,Real.dist_eq] using near)
  have a := h (show (x,t - g x.val) ∈ U ×ˢ V from ⟨ku ⟨b,hx⟩,v⟩)
  change (x,g x.val + (t - g x.val)) ∈ B.J.dom at a
  rwa [add_sub_cancel] at a

theorem Inside.full (I : Icc l r ⊆ times C g)
    (x : core C g) (hx : g x.val ∈ Icc l r) (t : ℝ) (ht : t ∈ Icc l r) :
    (x,t) ∈ B.J.dom := by
  obtain ⟨ε,pos,h⟩ := B.uniformTime I
  let P := fun u v : ℝ => ∀ y : core C g, g y.val = u → (y,v) ∈ B.J.dom
  have all : P (g x.val) t := by
    refine isPreconnected_Icc.induction₂' P ?_ ?_ hx ht
    · intro u hu
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds u pos)] with v hv hvu
      constructor
      · rintro y rfl
        exact h y hu v hv hvu
      · rintro y rfl
        exact h y hv u hu (by rw [dist_comm]; exact hvu)
    · intro u v w _ _ _ uv vw y hy
      have m := uv y hy
      exact (B.J.link _ _ m _).1.mp (vw _ (B.J.hit _ _ m))
  exact all x rfl

end Old
end IndexGeometry.TOP08.SideMorse.Exchange.Relative

end

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange.Relative
open JointTopology HandleData MorseData Set Filter Topology SmoothManifolds RegularSlab
universe u
variable {d : ℕ} {C : Region.{u} d} {H : Height C} {a c l r : ℝ} {g : C.W.X → ℝ}
  {D : Data H a c g} {Z : Zone D}

def PathIn (U : Set ℝ) (t s : ℝ) := uIcc t s ⊆ U

variable {U V : Set ℝ} {t s v : ℝ}

theorem PathIn.symm (h : PathIn U t s) : PathIn U s t := by
  unfold PathIn; rw [uIcc_comm]; exact h

theorem PathIn.trans (h : PathIn U t s) (h' : PathIn U s v) : PathIn U t v :=
  uIcc_subset_uIcc_union_uIcc.trans (union_subset h h')

theorem PathIn.left (h : PathIn U t s) : t ∈ U := h left_mem_uIcc
theorem PathIn.right (h : PathIn U t s) : s ∈ U := h right_mem_uIcc

abbrev regularTimes (C : Region.{u} d) (g : C.W.X → ℝ) :=
  Icc (0:ℝ) 1 ∩ {t | regular C g t t}

abbrev Zone.safe (Z : Zone D) := Iio Z.b ∪ Ioi Z.e
abbrev Zone.fixed (Z : Zone D) := regularTimes C g ∩ Z.safe

theorem regularPath (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C g l r)
    (ht : t ∈ Icc l r) (hs : s ∈ Icc l r) : PathIn (regularTimes C g) t s := by
  intro y hy
  have m := uIcc_subset_Icc ht hs hy
  exact ⟨Icc_subset_Icc hl hr m,fun p hp => reg p (Icc_subset_Icc m.1 m.2 hp)⟩

theorem PathIn.interiorTimes (h : PathIn (regularTimes C g) t s)
    (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) : PathIn (times C g) t s := by
  intro y hy
  exact ⟨ordConnected_Ioo.uIcc_subset ht hs hy,(h hy).2⟩

structure Fold (Z : Zone D) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  maps : MapsTo f (Icc 0 1) (Ioo 0 1)
  localForm : ∀ t ∈ Icc 0 1, (f =ᶠ[𝓝 t] id) ∨ ∃ l r, Icc l r ⊆ Z.fixed ∧
    ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, s ∈ Icc l r ∧ f s ∈ Icc l r

theorem endIntervals (Z : Zone D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ Icc 0 (2*δ) ⊆ Z.fixed ∧ Icc (1-2*δ) 1 ⊆ Z.fixed := by
  let V := {t | regular C g t t} ∩ Z.safe
  have o : IsOpen V := (regular_open (D := D)).inter (isOpen_Iio.union isOpen_Ioi)
  have zero : (0:ℝ) ∈ Z.safe := .inl (D.lo.trans_lt Z.ab)
  have one : (1:ℝ) ∈ Z.safe := .inr (Z.ec.trans_le D.hi)
  have z : (0:ℝ) ∈ V := by
    refine ⟨fun x hx hc => H.interior x ((D.critical x).mp hc) ?_,zero⟩
    rw [← C.ends,← H.bottom,← Z.same _ zero]
    exact .inl (le_antisymm hx.2 hx.1)
  have w : (1:ℝ) ∈ V := by
    refine ⟨fun x hx hc => H.interior x ((D.critical x).mp hc) ?_,one⟩
    rw [← C.ends,← H.top,← Z.same _ one]
    exact .inr (le_antisymm hx.2 hx.1)
  obtain ⟨p,hp,cp⟩ := Metric.isOpen_iff.mp o 0 z
  obtain ⟨q,hq,cq⟩ := Metric.isOpen_iff.mp o 1 w
  obtain ⟨δ,pos,hδ⟩ := exists_between (lt_min (show (0:ℝ) < 1/4 by norm_num)
    (lt_min (half_pos hp) (half_pos hq)))
  obtain ⟨small,h₁,h₂⟩ := (show δ < 1/4 ∧ δ < p/2 ∧ δ < q/2 by simpa only [lt_min_iff] using hδ)
  refine ⟨δ,pos,small,fun x hx => ?_,fun x hx => ?_⟩
  · have m := cp (show x ∈ Metric.ball (0:ℝ) p by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
    exact ⟨⟨⟨hx.1,by linarith [hx.2]⟩,m.1⟩,m.2⟩
  · have m := cq (show x ∈ Metric.ball (1:ℝ) q by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])
    exact ⟨⟨⟨by linarith [hx.1],hx.2⟩,m.1⟩,m.2⟩

open Real in
theorem foldExists (Z : Zone D) : Nonempty (Fold Z) := by
  obtain ⟨δ,pos,small,lo,hi⟩ := endIntervals Z
  let f := fun t => t + δ * smoothTransition (δ-t) - δ * smoothTransition (t-(1-δ))
  have L (t) (ht : t ∈ Icc (0:ℝ) 1) (m : t ≤ δ) : f t ∈ Ioo 0 1 ∧ f t ≤ 2*δ := by
    unfold f
    rw [smoothTransition.zero_of_nonpos (show t-(1-δ) ≤ 0 by linarith),mul_zero,sub_zero]
    have h := mul_le_of_le_one_right pos.le (smoothTransition.le_one (δ-t))
    refine ⟨⟨?_,by linarith⟩,by linarith⟩
    rcases eq_or_lt_of_le m with e|e
    · rw [e,sub_self,smoothTransition.zero]; linarith
    exact add_pos_of_nonneg_of_pos ht.1 (mul_pos pos (smoothTransition.pos_of_pos (sub_pos.mpr e)))
  have R (t) (ht : t ∈ Icc (0:ℝ) 1) (m : 1-δ ≤ t) : f t ∈ Ioo 0 1 ∧ 1-2*δ ≤ f t := by
    unfold f
    rw [smoothTransition.zero_of_nonpos (show δ-t ≤ 0 by linarith),mul_zero,add_zero]
    have h := mul_le_of_le_one_right pos.le (smoothTransition.le_one (t-(1-δ)))
    refine ⟨⟨by linarith,?_⟩,by linarith⟩
    rcases eq_or_lt_of_le m with e|e
    · rw [← e,sub_self,smoothTransition.zero]; linarith
    exact (sub_lt_self _ (mul_pos pos (smoothTransition.pos_of_pos (sub_pos.mpr e)))).trans_le ht.2
  have mid (t) (a : δ ≤ t) (b : t ≤ 1-δ) : f t = t := by
    simp [f,smoothTransition.zero_of_nonpos (sub_nonpos.mpr a),
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr b)]
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · exact (contDiff_id.add (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id)))).sub (contDiff_const.mul
        (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  · intro t ht
    by_cases h : t ≤ δ
    · exact (L t ht h).1
    by_cases k : 1-δ ≤ t
    · exact (R t ht k).1
    rw [mid t (by linarith) (by linarith)]
    constructor <;> linarith
  intro t ht
  by_cases h : t ≤ δ
  · refine .inr ⟨_,_,lo,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show t < 2*δ by linarith))] with s hs m
    have a : s ∈ Icc 0 (2*δ) := ⟨hs.1,m.le⟩
    refine ⟨a,?_⟩
    by_cases e : s ≤ δ
    · exact ⟨(L s hs e).1.1.le,(L s hs e).2⟩
    rwa [mid s (by linarith) (by linarith [a.2])]
  by_cases k : 1-δ ≤ t
  · refine .inr ⟨_,_,hi,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show 1-2*δ < t by linarith))] with s hs m
    have a : s ∈ Icc (1-2*δ) 1 := ⟨m.le,hs.2⟩
    refine ⟨a,?_⟩
    by_cases e : 1-δ ≤ s
    · exact ⟨(R s hs e).2,(R s hs e).1.2.le⟩
    rwa [mid s (by linarith [a.1]) (by linarith)]
  left
  filter_upwards [lt_mem_nhds (lt_of_not_ge h),gt_mem_nhds (lt_of_not_ge k)] with s a b
  exact mid _ a.le b.le

def Hop (Z : Zone D) (s t : ℝ) := s = t ∨ PathIn Z.fixed s t

theorem Hop.symm (h : Hop Z s t) : Hop Z t s :=
  h.imp Eq.symm PathIn.symm

theorem Hop.path (h : Hop Z s t) (hs : s ∈ regularTimes C g) :
    PathIn (regularTimes C g) s t := by
  rcases h with rfl|h
  · simpa [PathIn] using hs
  exact fun _ h' => (h h').1

theorem Hop.chain (h : Hop Z s t) (p : PathIn Z.fixed t v) : PathIn Z.fixed s v :=
  h.elim (fun e => e.symm ▸ p) (fun h => h.trans p)

theorem Fold.hop (F : Fold Z) (m : t ∈ Icc 0 1) : Hop Z t (F.f t) := by
  rcases F.localForm _ m with e|⟨l,r,h,k⟩
  · exact .inl e.eq_of_nhds.symm
  have n := k.self_of_nhdsWithin m
  exact .inr ((uIcc_subset_Icc n.1 n.2).trans h)

theorem Fold.path (F : Fold Z) (h : PathIn (regularTimes C g) s t) :
    PathIn (times C g) (F.f s) (F.f t) :=
  (((F.hop h.left.1).path h.left).symm.trans (h.trans ((F.hop h.right.1).path h.right))).interiorTimes
    (F.maps h.left.1) (F.maps h.right.1)

def Zone.go (_Z : Zone D) (x : C.W.X) (t : ℝ) :=
  if t = g x then x else H.flow.move x t

variable {x : C.W.X}

theorem Zone.go_old (Z : Zone D) (h : g x ∈ Z.safe) (t : ℝ) :
    Z.go x t = H.flow.move x t := by
  unfold Zone.go
  split
  · subst t; rw [Z.old h,H.flow.stay]
  · rfl

@[simp] theorem Zone.go_self (Z : Zone D) (x : C.W.X) : Z.go x (g x) = x :=
  ite_eq_left rfl

theorem Zone.travel (Z : Zone D) (h : Icc l r ⊆ Z.fixed) (hx : g x ∈ Icc l r) :
    ∀ t ∈ Icc l r, g (Z.go x t) = t ∧ ∀ s ∈ Icc l r, Z.go (Z.go x t) s = Z.go x s := by
  have lr := hx.1.trans hx.2
  have reg := Z.reg (l := l) (r := r) (fun y hy => (h hy).1.2 y ⟨le_rfl,le_rfl⟩)
    (fun _ m => (h m).2)
  have m := (H.flow.travel _ _ (h (left_mem_Icc.mpr lr)).1.1.1
    (h (right_mem_Icc.mpr lr)).1.1.2 reg).1 x
    (show H.h x ∈ Icc l r by rw [← Z.old (h hx).2]; exact hx)
  intro t ht
  obtain ⟨e,k⟩ := m _ ht
  have v : g (Z.go x t) = t := show _ ∈ level g t by
    rw [Z.same _ (h ht).2,Z.go_old (h hx).2]; exact e
  refine ⟨v,fun s hs => ?_⟩
  rw [Z.go_old (show g (Z.go x t) ∈ Z.safe by rw [v]; exact (h ht).2),
    Z.go_old (h hx).2,Z.go_old (h hx).2,k s hs]

theorem Hop.hit (h : Hop Z (g x) t) : g (Z.go x t) = t := by
  rcases h with e|h
  · rw [← e,Z.go_self]
  exact (Z.travel h (x := x) left_mem_uIcc _ right_mem_uIcc).1

theorem Hop.back (h : Hop Z (g x) t) : Z.go (Z.go x t) (g x) = x := by
  rcases h with e|h
  · rw [← e,Z.go_self,Z.go_self]
  exact ((Z.travel h (x := x) left_mem_uIcc _ right_mem_uIcc).2 _ left_mem_uIcc).trans
    (Z.go_self _)

theorem go_comp (h : PathIn Z.fixed (g x) t) (k : PathIn Z.fixed t s) :
    Z.go (Z.go x t) s = Z.go x s := by
  let l := min (g x) (min t s)
  let r := max (g x) (max t s)
  have sub : Icc l r ⊆ uIcc (g x) t ∪ uIcc t s := by
    intro y hy
    simp only [mem_union,mem_uIcc]
    simp only [l,r,mem_Icc] at hy
    grind
  have m := Z.travel (sub.trans (union_subset h k)) (x := x)
    (by simp [l,r])
  exact (m t (by simp [l,r])).2 s (by simp [l,r])

variable (F : Fold Z)

def Fold.enter (F : Fold Z) (x : C.W.X) := Z.go x (F.f (g x))

theorem Fold.height (x : C.W.X) : g (F.enter x) = F.f (g x) :=
  (F.hop (D.bounds x)).hit

theorem Fold.mem (h : g x ∈ regularTimes C g) : F.enter x ∈ core C g := by
  change g (F.enter x) ∈ times C g
  rw [F.height]
  exact ⟨F.maps h.1,((F.hop h.1).path h).right.2⟩

theorem Fold.exit (x : C.W.X) : Z.go (F.enter x) (g x) = x :=
  (F.hop (D.bounds x)).back

theorem Fold.out {y : C.W.X} (ht : t ∈ Icc 0 1) (h : g y = F.f t) :
    g (Z.go y t) = t ∧ F.enter (Z.go y t) = y := by
  have m : Hop Z (g y) t := by rw [h]; exact (F.hop ht).symm
  refine ⟨m.hit,?_⟩
  unfold Fold.enter
  rw [m.hit,← h,m.back]

section Test
variable {Y : Type*} [TopologicalSpace Y] {z : Y} {p : Y → C.W.X} {b : Y → ℝ}

def Route (Z : Zone D) (p : Y → C.W.X) (b : Y → ℝ) (z : Y) :=
  (∀ᶠ y in 𝓝 z, g (p y) = b y) ∨
  ∃ l r, Icc l r ⊆ Z.fixed ∧ ∀ᶠ y in 𝓝 z, g (p y) ∈ Icc l r ∧ b y ∈ Icc l r

theorem Fold.route {t : Y → ℝ} (ct : ContinuousAt t z) (m : ∀ y, t y ∈ Icc 0 1)
    (h : ∀ y, (g (p y) = t y ∧ b y = F.f (t y)) ∨ (g (p y) = F.f (t y) ∧ b y = t y)) :
    Route Z p b z := by
  rcases F.localForm _ (m z) with e|⟨l,r,sub,k⟩
  · left
    filter_upwards [ct.eventually e] with y hy
    have eq : F.f (t y) = t y := hy
    rcases h y with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v,eq]
  · refine .inr ⟨l,r,sub,?_⟩
    have ht : Tendsto t (𝓝 z) (𝓝[Icc 0 1] t z) :=
      tendsto_nhdsWithin_iff.mpr ⟨ct,Eventually.of_forall m⟩
    filter_upwards [ht.eventually k] with y hy
    rcases h y with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]; exact hy
    · rw [u,v]; exact hy.symm

theorem oldJoint (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C H.h l r)
    (hf : ∀ᶠ y in 𝓝 z, p y ∈ slab H.h l r) (ht : ∀ᶠ y in 𝓝 z, b y ∈ Icc l r)
    (cf : ContinuousAt p z) (ct : ContinuousAt b z) :
    ContinuousAt (fun y => H.flow.move (p y) (b y)) z := by
  let j := fun q : level H.h (b z) × Icc l r => H.flow.move q.1.val q.2.val
  obtain ⟨tr,pr⟩ := H.flow.travel l r hl hr reg
  obtain ⟨emb,rangej,_⟩ := pr (b z) ht.self_of_nhds
  have mem : ∀ᶠ y in 𝓝 z, p y ∈ range j := by rw [show range j = _ from rangej]; exact hf
  obtain ⟨u,eu⟩ := liftNear p mem
  let q := fun y => (u y).property.choose
  have eq : j ∘ q =ᶠ[𝓝 z] p := eu.mono fun y hy => (u y).property.choose_spec.trans hy
  have cq : ContinuousAt q z := emb.isInducing.continuousAt_iff.mpr (cf.congr eq.symm)
  obtain ⟨v,ev⟩ := liftNear b ht
  have cv : ContinuousAt v z := IsInducing.subtypeVal.continuousAt_iff.mpr (ct.congr ev.symm)
  apply (emb.continuous.continuousAt.comp (cq.fst.prodMk cv)).congr
  filter_upwards [eq,ev] with y ey hy
  have a : (q y).1.val ∈ slab H.h l r := by
    change H.h _ ∈ Icc l r
    rw [show H.h _ = b z from (q y).1.property]
    exact ht.self_of_nhds
  rw [← ey,← hy]
  exact ((tr _ a _ (q y).2.property).2 _ (v y).property).symm

theorem routeCases (h : Route Z p b z) :
    (fun y => Z.go (p y) (b y)) =ᶠ[𝓝 z] p ∨
    ∃ l r, 0 ≤ l ∧ r ≤ 1 ∧ regular C H.h l r ∧
      (∀ᶠ y in 𝓝 z, p y ∈ slab H.h l r) ∧ (∀ᶠ y in 𝓝 z, b y ∈ Icc l r) ∧
      (fun y => Z.go (p y) (b y)) =ᶠ[𝓝 z] fun y => H.flow.move (p y) (b y) := by
  rcases h with e|⟨l,r,sub,ev⟩
  · exact .inl (e.mono fun y hy => by dsimp only; rw [← hy,Z.go_self])
  have lr := ev.self_of_nhds.1.1.trans ev.self_of_nhds.1.2
  exact .inr ⟨l,r,(sub (left_mem_Icc.mpr lr)).1.1.1,(sub (right_mem_Icc.mpr lr)).1.1.2,
    Z.reg (fun y hy => (sub hy).1.2 y ⟨le_rfl,le_rfl⟩) (fun _ m => (sub m).2),
    ev.mono fun y hy => show H.h (p y) ∈ Icc l r by rw [← Z.old (sub hy.1).2]; exact hy.1,
    ev.mono fun _ hy => hy.2,ev.mono fun y hy => Z.go_old (sub hy.1).2 _⟩

theorem Route.cont (h : Route Z p b z) (cp : ContinuousAt p z) (cb : ContinuousAt b z) :
    ContinuousAt (fun y => Z.go (p y) (b y)) z := by
  rcases routeCases h with e|⟨l,r,hl,hr,reg,hf,ht,e⟩
  · exact cp.congr e.symm
  exact (oldJoint hl hr reg hf ht cp cb).congr e.symm
end Test

section Plot
variable {k : ℕ} {s : Set (ModelData.Euclidean k)} {z : s} {p : s → C.W.X} {b : s → ℝ}

theorem Route.plot (h : Route Z p b z) (cp : charts C.W.smooth s p z) (cb : ambient id s b z) :
    charts C.W.smooth s (fun y => Z.go (p y) (b y)) z := by
  rcases routeCases h with e|⟨l,r,hl,hr,reg,hf,ht,e⟩
  · exact (DGlue.chartsCongr _ e).mpr cp
  exact (DGlue.chartsCongr _ e).mpr (oldPlot hl hr reg p b hf ht cp cb)

theorem realCont (cb : ambient id s b z) : ContinuousAt b z := by
  obtain ⟨U,o,m,T,hT,e⟩ := cb
  exact ((hT.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr e

theorem Fold.plot (cb : ambient id s b z) : ambient id s (F.f ∘ b) z := by
  obtain ⟨U,o,m,T,hT,e⟩ := cb
  exact ⟨U,o,m,F.f ∘ T,F.smooth.comp_contDiffOn hT,e.mono fun _ eq => congrArg F.f eq⟩
end Plot

theorem Fold.enterCont : Continuous F.enter := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have cg := (scalarContinuous D.morse.1).continuousAt (x := x)
  exact (F.route (p := id) (b := F.f ∘ g) cg D.bounds
    (fun _ => .inl ⟨rfl,rfl⟩)).cont continuousAt_id (F.smooth.continuous.continuousAt.comp cg)

theorem Fold.enterPlot {k} {s : Set (ModelData.Euclidean k)} {p : s → C.W.X} {z}
    (cp : charts C.W.smooth s p z) : charts C.W.smooth s (F.enter ∘ p) z := by
  have c := scalarPlot D.morse.1 cp
  exact (F.route (p := p) (b := F.f ∘ (g ∘ p)) (realCont c) (fun _ => D.bounds _)
    (fun _ => .inl ⟨rfl,rfl⟩)).plot cp (F.plot c)

def Fold.lift (hx : g x ∈ regularTimes C g) : core C g := ⟨F.enter x,F.mem hx⟩

namespace Inside
variable (B : Inside Z)
open Classical in
def mid (x : C.W.X) (t : ℝ) : C.W.X :=
  if h : g x ∈ regularTimes C g then (B.J.run (F.lift h) (F.f t)).val else x

def run (x : C.W.X) (t : ℝ) := Z.go (B.mid F x t) t

theorem mid_eq (hx : g x ∈ regularTimes C g) (t : ℝ) :
    B.mid F x t = (B.J.run (F.lift hx) (F.f t)).val := by
  unfold mid; rw [dite_eq_left hx]

theorem domain (h : PathIn (regularTimes C g) (g x) t) :
    (F.lift h.left,F.f t) ∈ B.J.dom :=
  B.full (F.path h) _ (by change g (F.enter x) ∈ _; rw [F.height]; exact left_mem_uIcc)
    _ right_mem_uIcc

theorem midHeight (h : PathIn (regularTimes C g) (g x) t) :
    g (B.mid F x t) = F.f t := by
  rw [B.mid_eq F h.left]
  exact B.J.hit _ _ (B.domain F h)

theorem hit (h : PathIn (regularTimes C g) (g x) t) :
    g (B.run F x t) = t ∧ F.enter (B.run F x t) = B.mid F x t :=
  F.out h.right.1 (B.midHeight F h)

theorem self (hx : g x ∈ regularTimes C g) : B.run F x (g x) = x := by
  have e : B.J.run (F.lift hx) (F.f (g x)) = F.lift hx := by
    have hi : (g ∘ Subtype.val) (F.lift hx) = F.f (g x) := F.height x
    rw [← hi,B.J.stay]
  unfold run
  rw [B.mid_eq F hx,e]
  exact F.exit x

theorem compose (h : PathIn (regularTimes C g) (g x) t)
    (k : PathIn (regularTimes C g) (g x) s) :
    B.run F (B.run F x t) s = B.run F x s := by
  obtain ⟨e,v⟩ := B.hit F h
  have m : g (B.run F x t) ∈ regularTimes C g := e.symm ▸ h.right
  have eq : F.lift m = B.J.run (F.lift h.left) (F.f t) :=
    Subtype.ext (v.trans (B.mid_eq F h.left _))
  apply congrArg (fun y => Z.go y s)
  rw [B.mid_eq F m,B.mid_eq F h.left,eq,
    (B.J.link _ _ (B.domain F h) _).2 (B.domain F k)]

theorem joint {Y : Type*} [TopologicalSpace Y] {p : Y → C.W.X} {b : Y → ℝ} {z : Y}
    (h : ∀ y, PathIn (regularTimes C g) (g (p y)) (b y))
    (cp : ContinuousAt p z) (cb : ContinuousAt b z) :
    ContinuousAt (fun y => B.run F (p y) (b y)) z := by
  let q := fun y => F.lift (h y).left
  have cq : ContinuousAt q z := IsInducing.subtypeVal.continuousAt_iff.mpr
    (F.enterCont.continuousAt.comp cp)
  have ct := F.smooth.continuous.continuousAt.comp cb
  apply (F.route (p := fun y => B.mid F (p y) (b y)) (b := b) cb (fun y => (h y).right.1)
    (fun y => .inr ⟨B.midHeight F (h y),rfl⟩)).cont _ cb
  have cm := (B.J.cont _ (B.domain F (h z))).comp (f := fun y => (q y,F.f (b y)))
    (cq.prodMk ct)
  exact (continuousAt_subtype_val.comp cm).congr
    (Eventually.of_forall fun y => (B.mid_eq F (h y).left _).symm)

theorem jointPlot {k : ℕ} {s : Set (ModelData.Euclidean k)} {z : s}
    {p : s → C.W.X} {b : s → ℝ}
    (h : ∀ y, PathIn (regularTimes C g) (g (p y)) (b y))
    (cp : charts C.W.smooth s p z) (cb : ambient id s b z) :
    charts C.W.smooth s (fun y => B.run F (p y) (b y)) z := by
  let q := fun y => F.lift (h y).left
  have cq : charts B.T s q z := (B.plots _ _ _).mpr (F.enterPlot cp)
  apply (F.route (p := fun y => B.mid F (p y) (b y)) (b := b) (realCont cb)
    (fun y => (h y).right.1) (fun y => .inr ⟨B.midHeight F (h y),rfl⟩)).plot _ cb
  have cm := B.J.plot q (F.f ∘ b) (B.domain F (h z)) cq (F.plot cb)
  exact (DGlue.chartsCongr _ (Eventually.of_forall fun y => (B.mid_eq F (h y).left _).symm)).mp
    ((B.plots _ _ _).mp cm)

theorem actionOn (hl : 0 ≤ l) (hr : r ≤ 1) (reg : regular C g l r) :
    Action C g (B.run F) l r := by
  have path {s t : ℝ} (u : s ∈ Icc l r) (v : t ∈ Icc l r) := regularPath hl hr reg u v
  refine ⟨fun x hx => B.self F (path hx hx).left,
    fun x hx t ht => (B.hit F (path hx ht)).1,
    fun x hx t ht s hs => B.compose F (path hx ht) (path hx hs),?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact B.joint F (p := fun y : slab g l r × Icc l r => y.1.val) (b := fun y => y.2.val)
      (fun y => path y.1.property y.2.property) (by fun_prop) (by fun_prop)
  · intro k s z p b hp hb
    exact B.jointPlot F (fun y => path (hp y) (hb y))

theorem fixedRun (h : PathIn Z.fixed (g x) t) : B.run F x t = H.flow.move x t := by
  have p : PathIn (regularTimes C g) (g x) t := fun _ hy => (h hy).1
  have k := (F.hop p.left.1).symm.chain h
  have q := ((F.hop p.right.1).symm.chain k.symm).symm
  have R := F.path p
  let y := F.lift p.left
  have m : g y.val ∈ uIcc (F.f (g x)) (F.f t) := by
    rw [show g y.val = _ from F.height x]; exact left_mem_uIcc
  have eq : B.mid F x t = Z.go y.val (F.f t) := by
    rw [B.mid_eq F p.left,Z.go_old (q m).2]
    exact (B.band y m _ right_mem_uIcc R (fun _ a => (q a).2)).2
  have one : PathIn Z.fixed (g x) (F.f (g x)) := h.trans k.symm
  have two : PathIn Z.fixed (g x) (F.f t) := one.trans q
  have e : B.mid F x t = Z.go x (F.f t) := eq.trans (go_comp one q)
  unfold run
  rw [e,go_comp two (q.symm.trans k),Z.go_old h.left.2]

theorem sideRun {p : (C.S.X × Radius) × unitInterval} (hp : p.1.2.val < Z.w.val)
    (h : PathIn (regularTimes C g) (g (C.side p)) t) :
    B.run F (C.side p) t = H.flow.move (C.side p) t := by
  have old := H.side p.1 (lt_of_lt_of_le hp Z.small)
  have go (v w : unitInterval) : Z.go (C.side (p.1,v)) w.val = C.side (p.1,w) := by
    unfold Zone.go
    split
    · next e =>
      have eq : w = v := Subtype.ext (e.trans (Z.vertical (p.1,v) hp))
      rw [eq]
    exact (old v).2.2 w
  let i : unitInterval := ⟨F.f (g (C.side p)),Ioo_subset_Icc_self (F.maps h.left.1)⟩
  let j : unitInterval := ⟨F.f t,Ioo_subset_Icc_self (F.maps h.right.1)⟩
  let v : unitInterval := ⟨t,h.right.1⟩
  let y := F.lift h.left
  have ey : y.val = C.side (p.1,i) := go p.2 i
  have m : g y.val ∈ uIcc i.val j.val := by
    rw [ey,Z.vertical (p.1,i) hp]; exact left_mem_uIcc
  have side : y.val ∈ strip C Z.w := ⟨(p.1,i),hp,ey.symm⟩
  have e : B.mid F (C.side p) t = C.side (p.1,j) := by
    rw [B.mid_eq F h.left]
    exact (B.side y side m _ right_mem_uIcc (F.path h)).2.trans
      ((congrArg (fun z => H.flow.move z j.val) ey).trans ((old i).2.2 j))
  unfold run
  rw [e]
  exact (go j v).trans ((old p.2).2.2 v).symm

def motion : Motion D where
  run := B.run F
  act := fun _ _ => B.actionOn F
  times := (Iio Z.b ×ˢ Iio Z.b) ∪ (Ioi Z.e ×ˢ Ioi Z.e)
  op := (isOpen_Iio.prod isOpen_Iio).union (isOpen_Ioi.prod isOpen_Ioi)
  diag := by
    intro t out
    rcases le_or_gt t a with h|h
    · exact .inl ⟨h.trans_lt Z.ab,h.trans_lt Z.ab⟩
    have m := Z.ec.trans_le (le_of_not_gt fun k => out ⟨h,k⟩)
    exact .inr ⟨m,m⟩
  eq := by
    rintro x t h ⟨l,r,hl,hr,reg,hx,ht⟩
    have p : PathIn (regularTimes C g) (g x) t := regularPath hl hr reg hx ht
    have k : uIcc (H.h x) t ⊆ Z.safe := by
      rcases h with h|h
      · exact (ordConnected_Iio.uIcc_subset h.1 h.2).trans subset_union_left
      exact (ordConnected_Ioi.uIcc_subset h.1 h.2).trans subset_union_right
    have e : g x = H.h x := show x ∈ level g (H.h x) by
      rw [Z.same _ (k left_mem_uIcc)]; rfl
    rw [← e] at k
    exact B.fixedRun F (subset_inter p k)
  side := by
    refine ⟨Z.w,?_⟩
    rintro p hp t ⟨l,r,hl,hr,reg,hx,ht⟩
    exact B.sideRun F hp (regularPath hl hr reg hx ht)

end Inside
end IndexGeometry.TOP08.SideMorse.Exchange.Relative

namespace IndexGeometry.TOP08.SideMorse.Exchange
open Relative

theorem relativeHeight : relativeHeightType.{u} := by
  rintro d C H a c g lo lt hi left right morse bounds critical distinct outside
    ⟨V,op,sub,eq⟩ strip
  let D : Data H a c g := ⟨lo,lt,hi,left,right,morse,bounds,critical,distinct,outside,
    V,op,sub,eq,strip⟩
  obtain ⟨Z⟩ := zone D
  obtain ⟨B⟩ := inside Z
  obtain ⟨F⟩ := foldExists Z
  exact assemble D (B.motion F)

end IndexGeometry.TOP08.SideMorse.Exchange

end
