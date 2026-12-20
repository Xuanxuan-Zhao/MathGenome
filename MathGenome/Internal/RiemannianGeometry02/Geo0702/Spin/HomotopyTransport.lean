import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.HomotopyTransport
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Data.Finset.Sort

/-! A finite chart subdivision gives transport on a neighborhood of each
parameter. A subordinate partition of unity then gives an endpoint
isomorphism by a locally finite composition of these transports. -/

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.HomotopyTransport

open Set Filter Function unitInterval
open scoped Topology BigOperators
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.HomotopyTransport

universe u
variable {G B P Y : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Y]
variable (E : PrincipalBundle G B P)

private abbrev Fiber (b : B) := {p : P // E.proj p = b}

private def act {b : B} (p : Fiber E b) (g : G) : Fiber E b :=
  ⟨E.action.act p.val g, (E.proj_act _ _).trans p.property⟩

private structure FiberIso (a b : B) extends Fiber E a ≃ Fiber E b where
  equivariant : ∀ p g, toEquiv (act E p g) = act E (toEquiv p) g

private def FiberIso.refl (a : B) : FiberIso E a a :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

private def FiberIso.cast {a b : B} (h : a = b) : FiberIso E a b :=
  h ▸ FiberIso.refl E a

private theorem FiberIso.cast_val {a b : B} (h : a = b) (p : Fiber E a) :
    ((FiberIso.cast E h).toEquiv p).val = p.val := by
  subst b
  rfl

private theorem FiberIso.cast_symm_val {a b : B} (h : a = b) (p : Fiber E b) :
    ((FiberIso.cast E h).toEquiv.symm p).val = p.val := by
  subst b
  rfl

private def FiberIso.trans {a b c : B} (T : FiberIso E a b) (S : FiberIso E b c) :
    FiberIso E a c :=
  ⟨T.toEquiv.trans S.toEquiv, fun p g => by
    change S.toEquiv (T.toEquiv (act E p g)) = _
    rw [T.equivariant, S.equivariant]
    rfl⟩

private def chartFiberEquiv (c : PrincipalChart E.proj E.action)
    {b : B} (hb : b ∈ c.baseSet) : Fiber E b ≃ G where
  toFun p := (c.trivialization ⟨p.val, by change E.proj p.val ∈ c.baseSet; rwa [p.property]⟩).2
  invFun g :=
    ⟨(c.trivialization.symm (⟨b, hb⟩, g)).val, by
      rw [← c.over_base, c.trivialization.apply_symm_apply]⟩
  left_inv p := by
    let q : E.proj ⁻¹' c.baseSet := ⟨p.val, by change E.proj p.val ∈ c.baseSet; rwa [p.property]⟩
    have hv : b = (c.trivialization q).1.val := p.property.symm.trans (c.over_base q).symm
    apply Subtype.ext
    change (c.trivialization.symm (⟨b, hb⟩, (c.trivialization q).2)).val = q.val
    rw [show (⟨b, hb⟩ : c.baseSet) = (c.trivialization q).1 from Subtype.ext hv,
      Prod.eta, c.trivialization.symm_apply_apply]
  right_inv g := congrArg Prod.snd (c.trivialization.apply_symm_apply (⟨b, hb⟩, g))

private theorem chartFiberEquiv_act (c : PrincipalChart E.proj E.action)
    {b : B} (hb : b ∈ c.baseSet) (p : Fiber E b) (g : G) :
    chartFiberEquiv E c hb (act E p g) = chartFiberEquiv E c hb p * g :=
  c.equivariant ⟨p.val, by change E.proj p.val ∈ c.baseSet; rwa [p.property]⟩ g _

private def chartFiberIso (c : PrincipalChart E.proj E.action)
    {a b : B} (ha : a ∈ c.baseSet) (hb : b ∈ c.baseSet) : FiberIso E a b where
  toEquiv := (chartFiberEquiv E c ha).trans (chartFiberEquiv E c hb).symm
  equivariant p g := by
    apply (chartFiberEquiv E c hb).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, chartFiberEquiv_act]

private def lift {f g : Y → B} (T : ∀ y, FiberIso E (f y) (g y)) :
    PullbackTotal E f → PullbackTotal E g :=
  fun z =>
    let p := (T z.val.1).toEquiv ⟨z.val.2, z.property.symm⟩
    ⟨(z.val.1, p.val), p.property.symm⟩

private def unlift {f g : Y → B} (T : ∀ y, FiberIso E (f y) (g y)) :
    PullbackTotal E g → PullbackTotal E f :=
  fun z =>
    let p := (T z.val.1).toEquiv.symm ⟨z.val.2, z.property.symm⟩
    ⟨(z.val.1, p.val), p.property.symm⟩

private structure ContinuousTransport (f g : Y → B) where
  fiber : ∀ y, FiberIso E (f y) (g y)
  forward : Continuous (lift E fiber)
  backward : Continuous (unlift E fiber)

private def ContinuousTransport.refl (f : Y → B) : ContinuousTransport E f f :=
  ⟨fun y => FiberIso.refl E (f y), continuous_id, continuous_id⟩

private def ContinuousTransport.trans {f g h : Y → B}
    (T : ContinuousTransport E f g) (S : ContinuousTransport E g h) :
    ContinuousTransport E f h :=
  ⟨fun y => (T.fiber y).trans E (S.fiber y), S.forward.comp T.forward,
    T.backward.comp S.backward⟩

private def chartRegion (c : PrincipalChart E.proj E.action) (f g : Y → B) : Set Y :=
  f ⁻¹' c.baseSet ∩ g ⁻¹' c.baseSet

private theorem chartRegion_open (c : PrincipalChart E.proj E.action)
    {f g : Y → B} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (chartRegion E c f g) :=
  (c.isOpen_baseSet.preimage hf).inter (c.isOpen_baseSet.preimage hg)

private def spliceFiber (c : PrincipalChart E.proj E.action) {f g : Y → B}
    (heq : ∀ y ∉ chartRegion E c f g, f y = g y) (y : Y) :
    FiberIso E (f y) (g y) := by
  classical
  exact if h : y ∈ chartRegion E c f g then chartFiberIso E c h.1 h.2
    else FiberIso.cast E (heq y h)

omit [TopologicalSpace Y] in
private theorem spliceFiber_eq_val (c : PrincipalChart E.proj E.action) {f g : Y → B}
    (heq : ∀ y ∉ chartRegion E c f g, f y = g y) {y : Y} (h : f y = g y)
    (p : Fiber E (f y)) :
    ((spliceFiber E c heq y).toEquiv p).val = p.val := by
  classical
  unfold spliceFiber
  split
  · rename_i hm
    obtain ⟨ha, hb⟩ := hm
    change (((chartFiberEquiv E c hb).symm) (chartFiberEquiv E c ha p)).val = p.val
    have aux {b : B} (eq : f y = b) (hb : b ∈ c.baseSet) :
        ((chartFiberEquiv E c hb).symm (chartFiberEquiv E c ha p)).val = p.val := by
      subst b
      exact congrArg Subtype.val ((chartFiberEquiv E c ha).symm_apply_apply p)
    exact aux h hb
  · exact FiberIso.cast_val E _ _

/-- On the open chart region the lift keeps the group coordinate fixed.
Outside the closed active set it agrees with the identity on the bundle coordinate. -/
private theorem spliceLift_continuous (c : PrincipalChart E.proj E.action)
    {f g : Y → B} (hf : Continuous f) (hg : Continuous g)
    {K : Set Y} (hK : IsClosed K) (hsub : K ⊆ chartRegion E c f g)
    (heq : ∀ y ∉ K, f y = g y) :
    Continuous (lift E (spliceFiber E c (fun y hy => heq y (fun hk => hy (hsub hk))))) := by
  let T := spliceFiber E c (fun y hy => heq y (fun hk => hy (hsub hk)))
  let py : PullbackTotal E f → Y := fun z => z.val.1
  have hy : Continuous py := continuous_fst.comp continuous_subtype_val
  have hp : Continuous (fun z : PullbackTotal E f => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  refine (hy.prodMk ?_).subtype_mk _
  change Continuous (fun z : PullbackTotal E f =>
    ((T (py z)).toEquiv ⟨z.val.2, z.property.symm⟩).val)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : py z ∈ chartRegion E c f g
  · let U := py ⁻¹' chartRegion E c f g
    have hu : IsOpen U := (chartRegion_open E c hf hg).preimage hy
    apply ContinuousWithinAt.continuousAt _ (hu.mem_nhds h)
    refine ((continuousOn_iff_continuous_domRestrict.mpr ?_) :
      ContinuousOn (fun w : PullbackTotal E f =>
        ((T (py w)).toEquiv ⟨w.val.2, w.property.symm⟩).val) U) z h
    let input : U → E.proj ⁻¹' c.baseSet := fun w =>
      ⟨w.val.val.2, by change E.proj w.val.val.2 ∈ c.baseSet; rw [← w.val.property]; exact w.property.1⟩
    let base : U → c.baseSet := fun w => ⟨g (py w.val), w.property.2⟩
    have hi : Continuous input := (hp.comp continuous_subtype_val).subtype_mk _
    have hb : Continuous base := (hg.comp (hy.comp continuous_subtype_val)).subtype_mk _
    have hc := continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (hb.prodMk (continuous_snd.comp (c.trivialization.continuous.comp hi))))
    refine hc.congr fun w => ?_
    symm
    change ((T (py w.val)).toEquiv ⟨w.val.val.2, w.val.property.symm⟩).val =
      (c.trivialization.symm (base w, (c.trivialization (input w)).2)).val
    unfold T spliceFiber
    rw [dite_eq_left (show py w.val ∈ chartRegion E c f g from w.property)]
    rfl
  · apply (hp.continuousAt (x := z)).congr
    filter_upwards [(hK.isOpen_compl.preimage hy).mem_nhds (show py z ∉ K from fun hk => h (hsub hk))]
      with w hw
    exact (spliceFiber_eq_val E c (fun y hy => heq y (fun hk => hy (hsub hk)))
      (heq (py w) hw) ⟨w.val.2, w.property.symm⟩).symm

private def splice (c : PrincipalChart E.proj E.action)
    {f g : Y → B} (hf : Continuous f) (hg : Continuous g)
    {K : Set Y} (hK : IsClosed K) (hsub : K ⊆ chartRegion E c f g)
    (heq : ∀ y ∉ K, f y = g y) : ContinuousTransport E f g where
  fiber := spliceFiber E c (fun y hy => heq y (fun hk => hy (hsub hk)))
  forward := spliceLift_continuous E c hf hg hK hsub heq
  backward := by
    have hsub' : K ⊆ chartRegion E c g f := fun _ h => ⟨(hsub h).2, (hsub h).1⟩
    have hrev := spliceLift_continuous E c hg hf hK hsub' (fun y h => (heq y h).symm)
    apply hrev.congr
    intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    symm
    change ((spliceFiber E c _ z.val.1).toEquiv.symm ⟨z.val.2, z.property.symm⟩).val =
      ((spliceFiber E c _ z.val.1).toEquiv ⟨z.val.2, z.property.symm⟩).val
    unfold spliceFiber
    by_cases h : z.val.1 ∈ chartRegion E c f g
    · have h' : z.val.1 ∈ chartRegion E c g f := ⟨h.2, h.1⟩
      rw [dite_eq_left h, dite_eq_left h']
      rfl
    · have h' : z.val.1 ∉ chartRegion E c g f := fun hm => h ⟨hm.2, hm.1⟩
      rw [dite_eq_right h, dite_eq_right h', FiberIso.cast_symm_val, FiberIso.cast_val]


private structure LocalGrid (H : C(I × Y, B)) where
  U : Set Y
  open_U : IsOpen U
  n : ℕ
  node : ℕ → I
  start : node 0 = 0
  finish : node n = 1
  mono : Monotone node
  chart : Fin n → PrincipalChart E.proj E.action
  valid : ∀ (k : Fin n) (t : I) (y : Y),
    t ∈ Icc (node k) (node (k + 1)) → y ∈ U → H (t, y) ∈ (chart k).baseSet

private theorem exists_grid (H : C(I × Y, B)) (y : Y) :
    ∃ d : LocalGrid E H, y ∈ d.U := by
  let charts := E.charts
  let W (c : charts) : Set I := (fun t => H (t, y)) ⁻¹' c.val.baseSet
  have hW (c : charts) : IsOpen (W c) :=
    c.val.isOpen_baseSet.preimage (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hcov : univ ⊆ ⋃ c, W c := by
    intro t _
    obtain ⟨c, hc, ht⟩ := E.covers (H (t, y))
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, ht⟩
  obtain ⟨node, h0, hm, ⟨n, hn⟩, hchart⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hW hcov
  choose c hc using hchart
  have tube (k : Fin n) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      Icc (node k) (node (k + 1)) ×ˢ V ⊆ H ⁻¹' (c k).val.baseSet := by
    obtain ⟨U, V, _, hVo, hu, hv, hUV⟩ := generalized_tube_lemma
      (s := Icc (node k) (node (k + 1))) (t := {y}) isCompact_Icc isCompact_singleton
      ((c k).val.isOpen_baseSet.preimage H.continuous) (by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        change z = y at hz
        subst z
        exact hc k ht)
    exact ⟨V, hVo, hv (mem_singleton y), fun _ hz => hUV ⟨hu hz.1, hz.2⟩⟩
  choose V hVo hyV hV using tube
  exact ⟨⟨⋂ k, V k, isOpen_iInter_of_finite hVo, n, node, h0, hn n le_rfl, hm,
    fun k => (c k).val, fun k t z ht hz => hV k ⟨ht, mem_iInter.mp hz k⟩⟩,
    mem_iInter.mpr hyV⟩

section Subdivision

variable {X : Type u} [TopologicalSpace X]
variable {H : C(I × Y, B)} (d : LocalGrid E H) (q : C(X, Y))
variable (s t : C(X, I))

private def gridTime (k : ℕ) (x : X) : I := max (s x) (min (t x) (d.node k))

private theorem continuous_gridTime (k : ℕ) : Continuous (gridTime E d s t k) :=
  s.continuous.max (t.continuous.min continuous_const)

private def gridMap (k : ℕ) (x : X) : B := H (gridTime E d s t k x, q x)

private theorem continuous_gridMap (k : ℕ) : Continuous (gridMap E d q s t k) :=
  H.continuous.comp ((continuous_gridTime E d s t k).prodMk q.continuous)

private def gridStep {K : Set X} (hK : IsClosed K) (hU : K ⊆ q ⁻¹' d.U)
    (hz : ∀ x ∉ K, s x = t x) {k : ℕ} (hk : k < d.n) :
    ContinuousTransport E (gridMap E d q s t k) (gridMap E d q s t (k + 1)) := by
  let S : Set X := K ∩ ({x | s x ≤ d.node (k + 1)} ∩ {x | d.node k ≤ t x})
  have hS : IsClosed S := hK.inter
    ((isClosed_le s.continuous continuous_const).inter (isClosed_le continuous_const t.continuous))
  have hm := d.mono (Nat.le_succ k)
  refine splice E (d.chart ⟨k, hk⟩) (continuous_gridMap E d q s t k)
    (continuous_gridMap E d q s t (k + 1)) hS ?_ ?_
  · rintro x ⟨hx, hsa, hat⟩
    refine ⟨d.valid ⟨k, hk⟩ _ _ ⟨?_, ?_⟩ (hU hx),
      d.valid ⟨k, hk⟩ _ _ ⟨?_, ?_⟩ (hU hx)⟩
    · exact le_max_of_le_right (le_min hat le_rfl)
    · exact max_le hsa ((min_le_right ..).trans hm)
    · exact le_max_of_le_right (le_min hat hm)
    · exact max_le hsa (min_le_right ..)
  · intro x hx
    have eqtime : gridTime E d s t k x = gridTime E d s t (k + 1) x := by
      change max (s x) (min (t x) (d.node k)) = max (s x) (min (t x) (d.node (k + 1)))
      by_cases h : x ∈ K
      · by_cases hs : s x ≤ d.node (k + 1)
        · have ht : t x ≤ d.node k := le_of_not_ge (fun ht => hx ⟨h, hs, ht⟩)
          rw [min_eq_left ht, min_eq_left (ht.trans hm)]
        · have hu := le_of_not_ge hs
          rw [max_eq_left ((min_le_right ..).trans (hm.trans hu)),
            max_eq_left ((min_le_right ..).trans hu)]
      · rw [hz x h]
        simp
    exact congrArg (fun v => H (v, q x)) eqtime

private def gridRun {K : Set X} (hK : IsClosed K) (hU : K ⊆ q ⁻¹' d.U)
    (hz : ∀ x ∉ K, s x = t x) :
    (k : ℕ) → k ≤ d.n →
      ContinuousTransport E (gridMap E d q s t 0) (gridMap E d q s t k)
  | 0, _ => ContinuousTransport.refl E _
  | k + 1, hk =>
      (gridRun hK hU hz k (Nat.le_of_succ_le hk)).trans E
        (gridStep E d q s t hK hU hz hk)

private theorem gridRun_eq_val {K : Set X} (hK : IsClosed K) (hU : K ⊆ q ⁻¹' d.U)
    (hz : ∀ x ∉ K, s x = t x)
    {x : X} (he : s x = t x) (k : ℕ) (hk : k ≤ d.n)
    (p : Fiber E (gridMap E d q s t 0 x)) :
    (((gridRun E d q s t hK hU hz k hk).fiber x).toEquiv p).val = p.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gridRun]
    change ((spliceFiber E (d.chart ⟨k, hk⟩) _ x).toEquiv
      (((gridRun E d q s t hK hU hz k _).fiber x).toEquiv p)).val = p.val
    rw [spliceFiber_eq_val, ih]
    simp [gridMap, gridTime, he]

private def gridTransport {K : Set X} (hK : IsClosed K) (hU : K ⊆ q ⁻¹' d.U)
    (hle : ∀ x, s x ≤ t x) (hz : ∀ x ∉ K, s x = t x) :
    {T : ContinuousTransport E (fun x => H (s x, q x)) (fun x => H (t x, q x)) //
      ∀ x (p : Fiber E (H (s x, q x))), s x = t x → ((T.fiber x).toEquiv p).val = p.val} := by
  have hs : gridMap E d q s t 0 = fun x => H (s x, q x) := by
    funext x
    have h : gridTime E d s t 0 x = s x := by
      simp [gridTime, d.start, show (0 : I) = ⊥ from rfl]
    exact congrArg (fun v => H (v, q x)) h
  have ht : gridMap E d q s t d.n = fun x => H (t x, q x) := by
    funext x
    have h : gridTime E d s t d.n x = t x := by
      simp [gridTime, d.finish, show (1 : I) = ⊤ from rfl, max_eq_right (hle x)]
    exact congrArg (fun v => H (v, q x)) h
  have pack : {T : ContinuousTransport E (gridMap E d q s t 0) (gridMap E d q s t d.n) //
      ∀ x (p : Fiber E (gridMap E d q s t 0 x)), s x = t x →
        ((T.fiber x).toEquiv p).val = p.val} :=
    ⟨gridRun E d q s t hK hU hz d.n le_rfl,
      fun _ p he => gridRun_eq_val E d q s t hK hU hz he d.n le_rfl p⟩
  let transportWithZero (f g : X → B) :=
    {T : ContinuousTransport E f g // ∀ x (p : Fiber E (f x)), s x = t x →
      ((T.fiber x).toEquiv p).val = p.val}
  have er : transportWithZero (gridMap E d q s t 0) (gridMap E d q s t d.n) =
      transportWithZero (fun x => H (s x, q x)) (fun x => H (t x, q x)) :=
    congrArg₂ transportWithZero hs ht
  exact cast er pack

end Subdivision


section RealTime

variable (H : C(I × Y, B))

/-- Keep the time coordinate in the total space. This lets each partition
step be a homeomorphism, with the elapsed time recorded in its output. -/
private def timeMap (w : ℝ × Y) : B := H (projIcc 0 1 zero_le_one w.1, w.2)

private abbrev TimeTotal := PullbackTotal E (timeMap H)

private def timeY (z : TimeTotal E H) : Y := z.val.1.2
private def timeR (z : TimeTotal E H) : ℝ := z.val.1.1

private theorem continuous_timeY : Continuous (timeY E H) :=
  continuous_snd.comp (continuous_fst.comp continuous_subtype_val)

private def shift (weight : Y → ℝ) (w : ℝ × Y) : ℝ × Y :=
  (w.1 + weight w.2, w.2)

private def unshift (weight : Y → ℝ) (w : ℝ × Y) : ℝ × Y :=
  (w.1 - weight w.2, w.2)

omit [TopologicalSpace Y] in
private theorem shift_unshift (weight : Y → ℝ) (w : ℝ × Y) :
    shift weight (unshift weight w) = w := Prod.ext (sub_add_cancel ..) rfl

omit [TopologicalSpace Y] in
private theorem unshift_shift (weight : Y → ℝ) (w : ℝ × Y) :
    unshift weight (shift weight w) = w := Prod.ext (add_sub_cancel_right ..) rfl

private def shiftHomeomorph (weight : C(Y, ℝ)) :
    PullbackTotal E (timeMap H ∘ shift weight) ≃ₜ TimeTotal E H where
  toFun z := ⟨(shift weight z.val.1, z.val.2), z.property⟩
  invFun z := ⟨(unshift weight z.val.1, z.val.2), by
    change timeMap H (shift weight (unshift weight z.val.1)) = E.proj z.val.2
    rw [shift_unshift]
    exact z.property⟩
  left_inv z := Subtype.ext (Prod.ext (unshift_shift weight z.val.1) rfl)
  right_inv z := Subtype.ext (Prod.ext (shift_unshift weight z.val.1) rfl)
  continuous_toFun := by
    have hs : Continuous (shift weight) :=
      (continuous_fst.add (weight.continuous.comp continuous_snd)).prodMk continuous_snd
    exact ((hs.prodMap continuous_id).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hs : Continuous (unshift weight) :=
      (continuous_fst.sub (weight.continuous.comp continuous_snd)).prodMk continuous_snd
    exact ((hs.prodMap continuous_id).comp continuous_subtype_val).subtype_mk _

private def transportHomeomorph {f g : Y → B} (T : ContinuousTransport E f g) :
    PullbackTotal E f ≃ₜ PullbackTotal E g where
  toFun := lift E T.fiber
  invFun := unlift E T.fiber
  left_inv := fun z => Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((T.fiber z.val.1).toEquiv.symm_apply_apply
      ⟨z.val.2, z.property.symm⟩)))
  right_inv := fun z => Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((T.fiber z.val.1).toEquiv.apply_symm_apply
      ⟨z.val.2, z.property.symm⟩)))
  continuous_toFun := T.forward
  continuous_invFun := T.backward

private def weightTransport (d : LocalGrid E H) (weight : C(Y, ℝ))
    (hnonneg : ∀ y, 0 ≤ weight y) (hsub : tsupport weight ⊆ d.U) :
    {T : ContinuousTransport E (timeMap H) (timeMap H ∘ shift weight) //
      ∀ (w : ℝ × Y) (p : Fiber E (timeMap H w)), weight w.2 = 0 →
        ((T.fiber w).toEquiv p).val = p.val} := by
  let s : C(ℝ × Y, I) := ⟨fun w => projIcc 0 1 zero_le_one w.1,
    continuous_projIcc.comp continuous_fst⟩
  let t : C(ℝ × Y, I) := ⟨fun w => projIcc 0 1 zero_le_one (w.1 + weight w.2),
    continuous_projIcc.comp (continuous_fst.add (weight.continuous.comp continuous_snd))⟩
  let K : Set (ℝ × Y) := Prod.snd ⁻¹' tsupport weight
  have hst : ∀ w, s w ≤ t w := fun w =>
    monotone_projIcc zero_le_one (le_add_of_nonneg_right (hnonneg w.2))
  have hzero (w : ℝ × Y) (he : weight w.2 = 0) : s w = t w := by simp [s, t, he]
  have hz : ∀ w ∉ K, s w = t w := fun w hw =>
    hzero w (image_eq_zero_of_notMem_tsupport hw)
  let T := gridTransport E d (⟨Prod.snd, continuous_snd⟩ : C(ℝ × Y, Y)) s t
    (K := K) ((show IsClosed (tsupport weight) from isClosed_closure).preimage continuous_snd) (fun _ hw => hsub hw) hst hz
  exact ⟨T.val, fun w p h => T.property w p (hzero w h)⟩

private def weightStep (d : LocalGrid E H) (weight : C(Y, ℝ))
    (hnonneg : ∀ y, 0 ≤ weight y) (hsub : tsupport weight ⊆ d.U) :
    TimeTotal E H ≃ₜ TimeTotal E H :=
  (transportHomeomorph E (weightTransport E H d weight hnonneg hsub).val).trans
    (shiftHomeomorph E H weight)

private theorem weightStep_zero (d : LocalGrid E H) (weight : C(Y, ℝ))
    (hnonneg : ∀ y, 0 ≤ weight y) (hsub : tsupport weight ⊆ d.U)
    (z : TimeTotal E H) (hz : weight (timeY E H z) = 0) :
    weightStep E H d weight hnonneg hsub z = z := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext (add_eq_left.mpr hz) rfl)
    ((weightTransport E H d weight hnonneg hsub).property z.val.1
      ⟨z.val.2, z.property.symm⟩ hz)

private theorem weightStep_equivariant (d : LocalGrid E H) (weight : C(Y, ℝ))
    (hnonneg : ∀ y, 0 ≤ weight y) (hsub : tsupport weight ⊆ d.U)
    (z : TimeTotal E H) (g : G) :
    weightStep E H d weight hnonneg hsub ((pullbackAction E (timeMap H)).act z g) =
      (pullbackAction E (timeMap H)).act (weightStep E H d weight hnonneg hsub z) g :=
  Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((weightTransport E H d weight hnonneg hsub).val.fiber z.val.1
      |>.equivariant ⟨z.val.2, z.property.symm⟩ g)))

end RealTime


section LocallyFiniteComposition

variable {J Q : Type u} [TopologicalSpace Q] [LinearOrder J]
variable (a : J → Q ≃ₜ Q) (q : Q → Y)

private def chain : List J → Q ≃ₜ Q
  | [] => Homeomorph.refl Q
  | j :: l => (a j).trans (chain l)

omit [TopologicalSpace Y] [LinearOrder J] in
private theorem chain_preserves (ha : ∀ j z, q (a j z) = q z)
    (l : List J) (z : Q) : q (chain a l z) = q z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih => exact (ih _).trans (ha j z)

omit [TopologicalSpace Y] [LinearOrder J] in
private theorem chain_symm_preserves (ha : ∀ j z, q (a j z) = q z)
    (l : List J) (z : Q) : q ((chain a l).symm z) = q z := by
  rw [← chain_preserves a q ha l ((chain a l).symm z), Homeomorph.apply_symm_apply]

omit [TopologicalSpace Y] [LinearOrder J] in
private theorem chain_filter (ha : ∀ j z, q (a j z) = q z)
    (l : List J) (keep : J → Bool) (z : Q)
    (hz : ∀ j, keep j = false → ∀ w, q w = q z → a j w = w) :
    chain a (l.filter keep) z = chain a l z := by
  induction l generalizing z with
  | nil => rfl
  | cons j l ih =>
    rw [List.filter_cons]
    cases h : keep j with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, chain, Homeomorph.trans_apply]
      rw [hz j h z rfl]
      exact ih z hz
    | true =>
      simp only [↓reduceIte, chain, Homeomorph.trans_apply]
      exact ih (a j z) (fun i hi w hw => hz i hi w (hw.trans (ha j z)))

private theorem chain_filter_symm (ha : ∀ j z, q (a j z) = q z)
    (l : List J) (keep : J → Bool) (z : Q)
    (hz : ∀ j, keep j = false → ∀ w, q w = q z → a j w = w) :
    (chain a (l.filter keep)).symm z = (chain a l).symm z := by
  let w := (chain a l).symm z
  have hw : q w = q z := chain_symm_preserves a q ha l z
  apply (chain a (l.filter keep)).injective
  rw [Homeomorph.apply_symm_apply, chain_filter a q ha l keep w
    (fun j h v hv => hz j h v (hv.trans hw))]
  exact (chain a l).apply_symm_apply z |>.symm

private theorem sort_filter_of_subset {S F : Finset J} (h : F ⊆ S) :
    S.sort.filter (fun j => decide (j ∈ F)) = F.sort := by
  have hm (j : J) : j ∈ S.sort.filter (fun j => decide (j ∈ F)) ↔ j ∈ F.sort := by
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨And.right, fun hF => ⟨h hF, hF⟩⟩
  apply List.Perm.eq_of_pairwise' ((S.pairwise_sort _).filter _) (F.pairwise_sort _)
  exact (List.subperm_of_subset ((S.sort_nodup _).filter _) (fun _ hj => (hm _).mp hj)).antisymm
    (List.subperm_of_subset (F.sort_nodup _) (fun _ hj => (hm _).mpr hj))

private def assembled (hq : Continuous q) (ha : ∀ j z, q (a j z) = q z)
    (F : Y → Finset J) (hfinite : ∀ y, ∃ S : Finset J, ∀ᶠ w in 𝓝 y, F w ⊆ S)
    (hzero : ∀ j z, j ∉ F (q z) → a j z = z) : Q ≃ₜ Q := by
  let applyAt (z : Q) := chain a (F (q z)).sort z
  let inverseAt (z : Q) := (chain a (F (q z)).sort).symm z
  have hsame : ∀ (z : Q) (S : Finset J), F (q z) ⊆ S →
      applyAt z = chain a S.sort z ∧ inverseAt z = (chain a S.sort).symm z := by
    intro z S hS
    have hz (j : J) (hj : decide (j ∈ F (q z)) = false) (w : Q) (hw : q w = q z) :
        a j w = w := hzero j w (by rw [hw]; simpa using hj)
    have hl := sort_filter_of_subset hS
    exact ⟨(congrArg (fun l => chain a l z) hl.symm).trans
      (chain_filter a q ha S.sort (fun j => decide (j ∈ F (q z))) z hz),
      (congrArg (fun l => (chain a l).symm z) hl.symm).trans
      (chain_filter_symm a q ha S.sort (fun j => decide (j ∈ F (q z))) z hz)⟩
  refine
    { toFun := applyAt
      invFun := inverseAt
      left_inv := fun z => ?_
      right_inv := fun z => ?_
      continuous_toFun := continuous_iff_continuousAt.mpr (fun z => ?_)
      continuous_invFun := continuous_iff_continuousAt.mpr (fun z => ?_) }
  · have hq' := chain_preserves a q ha (F (q z)).sort z
    exact (by simp only [applyAt, inverseAt, hq', Homeomorph.symm_apply_apply])
  · have hq' := chain_symm_preserves a q ha (F (q z)).sort z
    exact (by simp only [applyAt, inverseAt, hq', Homeomorph.apply_symm_apply])
  · obtain ⟨S, hS⟩ := hfinite (q z)
    refine (chain a S.sort).continuous.continuousAt.congr ?_
    filter_upwards [hq.continuousAt.eventually hS] with w hw
    exact (hsame w S hw).1.symm
  · obtain ⟨S, hS⟩ := hfinite (q z)
    refine (chain a S.sort).symm.continuous.continuousAt.congr ?_
    filter_upwards [hq.continuousAt.eventually hS] with w hw
    exact (hsame w S hw).2.symm

end LocallyFiniteComposition


section Endpoints

variable {f₀ f₁ : C(Y, B)} (H : f₀.Homotopy f₁)

private def endpointInsert (r : ℝ) (f : C(Y, B))
    (he : ∀ y, timeMap H.toContinuousMap (r, y) = f y) :
    PullbackTotal E f → TimeTotal E H.toContinuousMap :=
  fun z => ⟨((r, z.val.1), z.val.2), (he _).trans z.property⟩

private theorem continuous_endpointInsert (r : ℝ) (f : C(Y, B))
    (he : ∀ y, timeMap H.toContinuousMap (r, y) = f y) :
    Continuous (endpointInsert E H r f he) :=
  (((continuous_const.prodMk continuous_fst).prodMk continuous_snd).comp
    continuous_subtype_val).subtype_mk _

private def restrictEndpoints
    (A : TimeTotal E H.toContinuousMap ≃ₜ TimeTotal E H.toContinuousMap)
    (hy : ∀ z, timeY E H.toContinuousMap (A z) = timeY E H.toContinuousMap z)
    (hr : ∀ z, timeR E H.toContinuousMap (A z) = timeR E H.toContinuousMap z + 1)
    (heq : ∀ z g, A ((pullbackAction E (timeMap H.toContinuousMap)).act z g) =
      (pullbackAction E (timeMap H.toContinuousMap)).act (A z) g) :
    PrincipalIso (pullback E f₀ f₀.continuous) (pullback E f₁ f₁.continuous) := by
  have h0 (y : Y) : timeMap H.toContinuousMap (0, y) = f₀ y := by
    simp [timeMap]
  have h1 (y : Y) : timeMap H.toContinuousMap (1, y) = f₁ y := by
    simp [timeMap]
  let u := endpointInsert E H 0 f₀ h0
  let v := endpointInsert E H 1 f₁ h1
  have hFu (z : PullbackTotal E f₀) : timeR E H.toContinuousMap (A (u z)) = 1 :=
    (hr _).trans (zero_add 1)
  have hGv (z : PullbackTotal E f₁) : timeR E H.toContinuousMap (A.symm (v z)) = 0 := by
    have hh := hr (A.symm (v z))
    rw [Homeomorph.apply_symm_apply] at hh
    change 1 = timeR E H.toContinuousMap (A.symm (v z)) + 1 at hh
    linarith
  let p : TimeTotal E H.toContinuousMap → Y × P := fun z => (timeY E H.toContinuousMap z, z.val.2)
  let F (z : PullbackTotal E f₀) : PullbackTotal E f₁ := ⟨p (A (u z)), by
    let w := A (u z)
    calc
      f₁ (timeY E H.toContinuousMap w) = timeMap H.toContinuousMap (1, w.val.1.2) :=
        (h1 _).symm
      _ = timeMap H.toContinuousMap w.val.1 := congrArg (timeMap H.toContinuousMap)
        (Prod.ext (hFu z).symm rfl)
      _ = _ := w.property⟩
  let D (z : PullbackTotal E f₁) : PullbackTotal E f₀ := ⟨p (A.symm (v z)), by
    let w := A.symm (v z)
    calc
      f₀ (timeY E H.toContinuousMap w) = timeMap H.toContinuousMap (0, w.val.1.2) :=
        (h0 _).symm
      _ = timeMap H.toContinuousMap w.val.1 := congrArg (timeMap H.toContinuousMap)
        (Prod.ext (hGv z).symm rfl)
      _ = _ := w.property⟩
  have hv (z : PullbackTotal E f₀) : v (F z) = A (u z) :=
    Subtype.ext (Prod.ext (Prod.ext (hFu z).symm rfl) rfl)
  have hu (z : PullbackTotal E f₁) : u (D z) = A.symm (v z) :=
    Subtype.ext (Prod.ext (Prod.ext (hGv z).symm rfl) rfl)
  have hp : Continuous p := (continuous_timeY E H.toContinuousMap).prodMk
    (continuous_snd.comp continuous_subtype_val)
  refine
    { toHomeomorph :=
        { toFun := F
          invFun := D
          left_inv := fun z => Subtype.ext ?_
          right_inv := fun z => Subtype.ext ?_
          continuous_toFun := (hp.comp (A.continuous.comp
            (continuous_endpointInsert E H 0 f₀ h0))).subtype_mk _
          continuous_invFun := (hp.comp (A.symm.continuous.comp
            (continuous_endpointInsert E H 1 f₁ h1))).subtype_mk _ }
      over_base := fun z => hy (u z)
      equivariant := fun z g => Subtype.ext ?_ }
  · change p (A.symm (v (F z))) = z.val
    rw [hv, Homeomorph.symm_apply_apply]
    rfl
  · change p (A (u (D z))) = z.val
    rw [hu, Homeomorph.apply_symm_apply]
    rfl
  · change p (A ((pullbackAction E (timeMap H.toContinuousMap)).act (u z) g)) =
      (timeY E H.toContinuousMap (A (u z)), E.action.act (A (u z)).val.2 g)
    rw [heq]
    rfl

end Endpoints

private theorem chain_adds {J : Type u} (H : C(I × Y, B))
    (a : J → TimeTotal E H ≃ₜ TimeTotal E H) (w : J → Y → ℝ)
    (hy : ∀ i z, timeY E H (a i z) = timeY E H z)
    (hr : ∀ i z, timeR E H (a i z) = timeR E H z + w i (timeY E H z))
    (l : List J) (z : TimeTotal E H) :
    timeR E H (chain a l z) = timeR E H z + (l.map (fun i => w i (timeY E H z))).sum := by
  induction l generalizing z with
  | nil => simp [chain]
  | cons i l ih =>
    simp only [chain, Homeomorph.trans_apply, List.map_cons, List.sum_cons, ih, hr, hy, add_assoc]

private theorem chain_equivariant {J : Type u} (H : C(I × Y, B))
    (a : J → TimeTotal E H ≃ₜ TimeTotal E H)
    (ha : ∀ i z g, a i ((pullbackAction E (timeMap H)).act z g) =
      (pullbackAction E (timeMap H)).act (a i z) g) (l : List J) (z : TimeTotal E H) (g : G) :
    chain a l ((pullbackAction E (timeMap H)).act z g) =
      (pullbackAction E (timeMap H)).act (chain a l z) g := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => simp only [chain, Homeomorph.trans_apply, ha, ih]

theorem endpointIso : endpointIsoType := by
  intro G B P Y _ _ _ _ _ _ _ E f₀ f₁ hh
  classical
  obtain ⟨H⟩ := hh
  let h := H.toContinuousMap
  choose d hd using exists_grid E h
  have hcover : (univ : Set Y) ⊆ ⋃ j, (d j).U :=
    fun y _ => mem_iUnion.mpr ⟨y, hd y⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j => (d j).U) (fun j => (d j).open_U) hcover
  let a (i : Y) := weightStep E h (d i) (ρ i) (ρ.nonneg i) (hρ i)
  have hy (i : Y) (z : TimeTotal E h) : timeY E h (a i z) = timeY E h z := rfl
  have hr (i : Y) (z : TimeTotal E h) :
      timeR E h (a i z) = timeR E h z + ρ i (timeY E h z) := rfl
  let : LinearOrder Y := linearOrderOfSTO WellOrderingRel
  let A := assembled a (timeY E h) (continuous_timeY E h) hy ρ.finsupport
    (fun y => ⟨ρ.fintsupport y, ρ.eventually_finsupport_subset y⟩)
    (fun i z hi => weightStep_zero E h (d i) (ρ i) (ρ.nonneg i) (hρ i) z
      (by simpa only [ρ.mem_finsupport, mem_support, not_not] using hi))
  refine ⟨restrictEndpoints E H A (fun z => chain_preserves a (timeY E h) hy _ z) ?_ ?_⟩
  · intro z
    let y := timeY E h z
    change timeR E h (chain a (ρ.finsupport y).sort z) = timeR E h z + 1
    rw [chain_adds E h a (fun i => ρ i) hy hr]
    congr 1
    have sum_eq : ∀ S : Finset Y, (S.sort.map (fun i => ρ i y)).sum = ∑ i ∈ S, ρ i y := by
      intro S
      change (Multiset.map (fun i => ρ i y) (S.sort : Multiset Y)).sum = _
      rw [Finset.sort_eq]
      rfl
    rw [sum_eq, ρ.sum_finsupport (mem_univ y)]
  · intro z g
    exact chain_equivariant E h a
      (fun i => weightStep_equivariant E h (d i) (ρ i) (ρ.nonneg i) (hρ i))
      (ρ.finsupport (timeY E h z)).sort z g


private def constantTrivialization {b : B} (c : PrincipalChart E.proj E.action)
    (hb : b ∈ c.baseSet) :
    PullbackTotal E (ContinuousMap.const Y b) ≃ₜ Y × G := by
  let f := ContinuousMap.const Y b
  let v := chartFiberEquiv E c hb
  let F (z : PullbackTotal E f) : Y × G := (z.val.1, v ⟨z.val.2, z.property.symm⟩)
  let D (z : Y × G) : PullbackTotal E f :=
    ⟨(z.1, (v.symm z.2).val), (v.symm z.2).property.symm⟩
  let coord (z : PullbackTotal E f) : E.proj ⁻¹' c.baseSet :=
    ⟨z.val.2, by change E.proj z.val.2 ∈ c.baseSet; rw [← z.property]; exact hb⟩
  have hc : Continuous coord :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hd : Continuous (fun z : Y × G => (v.symm z.2).val) := by
    change Continuous (fun z : Y × G => (c.trivialization.symm (⟨b, hb⟩, z.2)).val)
    exact continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      ((continuous_const (y := (⟨b, hb⟩ : c.baseSet))).prodMk continuous_snd))
  exact
    { toFun := F
      invFun := D
      left_inv := fun z => Subtype.ext (Prod.ext rfl
        (congrArg Subtype.val (v.symm_apply_apply ⟨z.val.2, z.property.symm⟩)))
      right_inv := fun z => Prod.ext rfl (v.apply_symm_apply z.2)
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (c.trivialization.continuous.comp hc))
      continuous_invFun := (continuous_fst.prodMk hd).subtype_mk _ }

theorem contractibleTrivialization : contractibleTrivializationType := by
  intro G B P Y _ _ _ _ _ _ _ _ E f
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h : f.Homotopic (ContinuousMap.const Y (f y)) := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_const] using
      ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl f) hy
  obtain ⟨D⟩ := endpointIso E f _ h
  obtain ⟨c, _, hc⟩ := E.covers (f y)
  let e := constantTrivialization (Y := Y) E c hc
  have he₁ (z : PullbackTotal E (ContinuousMap.const Y (f y))) : (e z).1 = z.val.1 := rfl
  refine ⟨D.toHomeomorph.trans e, fun z => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, he₁]
    exact D.over_base z
  · intro z g
    simp only [Homeomorph.trans_apply, he₁]
    have hD := D.equivariant z g
    change D.toHomeomorph ((pullbackAction E f).act z g) =
      (pullbackAction E (ContinuousMap.const Y (f y))).act (D.toHomeomorph z) g at hD
    rw [hD]
    exact Prod.ext rfl (chartFiberEquiv_act E c hc
      ⟨(D.toHomeomorph z).val.2, (D.toHomeomorph z).property.symm⟩ g)

end Geo0702.Spin.HomotopyTransport
