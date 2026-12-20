import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportLaws

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0702

open Set Filter Function
open scoped Topology unitInterval
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.BundleMetricData
open P202.CurveData P202.CurveConnectionData P202.ParallelData P202.ConnectionData
open P202.Geometry
open SmoothManifolds.FrameData
open P202.Geometry.ParallelTransport
open Specs.Geo0702.Core

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private def fiberEquiv {p q : M} (h : p = q) : E p ≃ₗ[ℝ] E q := by
  cases h
  exact LinearEquiv.refl ℝ _

omit [TopologicalSpace M] in
private theorem fiberEquiv_apply {p q : M} (h : p = q) (x : E p) :
    fiberEquiv h x = fiberCast h x := by cases h; rfl

omit [TopologicalSpace M] in
private theorem fiberEquiv_symm_apply {p q : M} (h : p = q) (x : E q) :
    (fiberEquiv h).symm x = fiberCast h.symm x := by cases h; rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
@[simp] private theorem fiberCast_cancel {p q : M} (h : p = q) (x : E p) :
    fiberCast h.symm (fiberCast h x) = x := by cases h; rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCast_trans {p q z : M} (h : p = q) (k : q = z) (x : E p) :
    fiberCast k (fiberCast h x) = fiberCast (h.trans k) x := by cases h; cases k; rfl

theorem parallelTransportAt_linearEquiv (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) : TransportLaws.LinearEquivType C γ s t := by
  change ∃ L : E (γ s) ≃ₗ[ℝ] E (γ t),
    (∀ x, L x = parallelTransportAt C γ s t x) ∧
    ∀ y, L.symm y = parallelTransportAt C γ t s y
  obtain ⟨L, hL, hInv⟩ := transport_equiv.{u,v,w} C γ.toPiecewiseC1Curve s t
  let hs := γ.toPiecewiseC1Curve_apply s
  let ht := γ.toPiecewiseC1Curve_apply t
  refine ⟨((fiberEquiv hs).symm.trans L).trans (fiberEquiv ht), ?_, ?_⟩
  · intro x
    simp only [parallelTransportAt, LinearEquiv.trans_apply, fiberEquiv_apply, fiberEquiv_symm_apply, hL]
  · intro y
    change fiberEquiv hs (L.symm ((fiberEquiv ht).symm y)) = _
    simp only [parallelTransportAt, fiberEquiv_apply, fiberEquiv_symm_apply, hInv]

theorem parallelTransportAt_comp (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t z : Icc a b) (x : E (γ s)) :
    parallelTransportAt C γ t z (parallelTransportAt C γ s t x) =
      parallelTransportAt C γ s z x := by
  simp only [parallelTransportAt, fiberCast_cancel, Geo0701.C0104.transport_comp.{u,v,w}]

private theorem piece_subset {a b : ℝ} (c : PiecewiseC1Curve S a b) (i : Fin c.pieces) :
    Icc (c.node i.castSucc) (c.node i.succ) ⊆ Icc a b :=
  fun _ ht => ⟨(PiecewiseCurves.node_mem c i.castSucc).1.trans ht.1,
    ht.2.trans (PiecewiseCurves.node_mem c i.succ).2⟩

theorem parallelField_iff_transport (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (f : (t : ℝ) → E (TransportData.representative γ t)) : TransportLaws.FieldIff C γ s f := by
  let c := TransportData.representative γ
  let g := selectedField C c s (f s)
  have hg : ParallelField C c g := (Geo0701.C0104.selectedField_parallel.{u,v,w} C c s (f s)).1
  have hgs : g s = f s := selectedField_initial C c s (f s)
  change ParallelField C c f ↔ ∀ t : Icc a b, f t = g t
  constructor
  · intro hf t
    exact parallel_ext C c hf hg s hgs.symm t t.property
  · intro h
    have h' : ∀ t ∈ Icc a b, f t = g t := fun t ht => h ⟨t, ht⟩
    refine ⟨hg.1.congr (fun t ht => ?_), ?_, ?_⟩
    · rw [h' t ht]
    · intro i
      exact c1FieldOn_congr (hg.2.1 i) (fun t ht => h' t (piece_subset c i ht))
    · intro i hi t ht
      exact covariantDerivative_congr ht (hg.2.2 i hi t ht)
        (fun z hz => h' z (piece_subset c i hz))

private theorem propagate_closedCover {X ιp : Type*} [TopologicalSpace X] [Finite ιp]
    {K : Set X} (hK : IsPreconnected K) (closedPiece : ιp → Set X)
    (hclosed : ∀ i, IsClosed (closedPiece i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ closedPiece i)
    (P : X → Prop) (hprop : ∀ i, ∀ s ∈ closedPiece i, P s → ∀ t ∈ closedPiece i, P t)
    {s : X} (hs : s ∈ K) (hPs : P s) : ∀ t ∈ K, P t := by
  classical
  -- Each piece lies wholly on one side of the proposed separation.
  let yes := fun i => ∃ x ∈ closedPiece i, P x
  let U := ⋃ i, if yes i then closedPiece i else ∅
  let V := ⋃ i, if yes i then ∅ else closedPiece i
  have hU : IsClosed U := isClosed_iUnion_of_finite fun i => by
    by_cases hi : yes i <;> simp [hi, hclosed]
  have hV : IsClosed V := isClosed_iUnion_of_finite fun i => by
    by_cases hi : yes i <;> simp [hi, hclosed]
  have hUP : ∀ x ∈ U, P x := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    split_ifs at hi with hy
    · obtain ⟨y, hyi, hyP⟩ := hy
      exact hprop i y hyi hyP x hi
    · exact hi.elim
  have hVP : ∀ x ∈ V, ¬ P x := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    split_ifs at hi with hy
    · exact hi.elim
    · exact fun h => hy ⟨x, hi, h⟩
  have hUV : K ⊆ U ∪ V := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    by_cases hy : yes i
    · exact Or.inl (mem_iUnion.mpr ⟨i, by simpa [hy] using hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, by simpa [hy] using hi⟩)
  have hdisj : K ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hVP x hx.2.2 (hUP x hx.2.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hK U V hU hV hUV hdisj with h | h
  · exact fun t ht => hUP t (h ht)
  · exact (hVP s (h hs) hPs).elim

private theorem exists_piece_mem {a b : ℝ} (c : PiecewiseC1Curve S a b)
    (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ i : Fin c.pieces, x ∈ Icc (c.node i.castSucc) (c.node i.succ) := by
  have hn : c.pieces ≠ 0 := by
    intro hz
    have h : (0 : Fin (c.pieces + 1)) = Fin.last c.pieces := by
      apply Fin.ext
      simpa using hz.symm
    exact hab.ne (c.first_node.symm.trans ((congrArg c.node h).trans c.last_node))
  apply propagate_on_partition c.node c.monotone_node
    (fun x => ∃ i : Fin c.pieces, x ∈ Icc (c.node i.castSucc) (c.node i.succ))
  · exact fun i _ _ _ _ ht => ⟨i, ht⟩
  · exact left_mem_Icc.mpr (c.monotone_node (Fin.zero_le _))
  · let i : Fin c.pieces := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact ⟨i, le_rfl, c.monotone_node (Fin.castSucc_le_succ i)⟩
  · simpa only [c.first_node, c.last_node] using hx


omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCast_heq {p q : M} (h : p = q) (x : E p) :
    HEq (fiberCast h x) x := by cases h; rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCast_eq_of_heq {p q z : M} (hp : p = z) (hq : q = z)
    {x : E p} {y : E q} (hxy : HEq x y) : fiberCast hp x = fiberCast hq y := by
  cases hp
  cases hq
  cases hxy
  rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] in
private theorem totalSpace_eq {p q : M} (h : p = q) {x : E p} {y : E q}
    (hxy : HEq x y) :
    (⟨p, x⟩ : Bundle.TotalSpace (Euclidean r) E) = ⟨q, y⟩ := by
  cases h
  cases hxy
  rfl

private theorem parallel_derivative_congr (C : BundleConnection B)
    {c d : ℝ → M} {K : Set ℝ} {t : ℝ} (ht : t ∈ K)
    {f : (x : ℝ) → E (c x)} {g : (x : ℝ) → E (d x)}
    (hc : EqOn c d K) (hfg : ∀ x ∈ K, HEq (f x) (g x))
    (hf : HasCovariantDerivativeWithinAt C c f K t 0) :
    HasCovariantDerivativeWithinAt C d g K t 0 := by
  obtain ⟨V, ⟨hcont, e, he, hp, hcoord⟩, U, hU, b, hpU, v', hv', hzero⟩ := hf
  have hpt : d t ∈ e.source := hc ht ▸ hp
  let W := cast (congrArg (TangentSpace S) (hc ht)) V
  have hbase : HasVelocityWithinAt S d K t W := by
    refine ⟨hcont.congr hc.symm (hc ht).symm, e, he, hpt, ?_⟩
    dsimp only [W]
    rw [PiecewiseCurves.fiberCoordinates_cast e he (c t) (d t) hp hpt (hc ht)]
    exact hcoord.congr (fun x hx => congrArg (fun p => (e p).val) (hc hx).symm) (by rw [hc ht])
  have hcoeff : EqOn (coefficientsAlong b c f) (coefficientsAlong b d g) K := by
    classical
    intro x hx
    have aux (p q : M) (hpq : p = q) (v : E p) (w : E q) (hvw : HEq v w) :
        (if hp : p ∈ U then (b.basis ⟨p, hp⟩).equivFun v else 0) =
        (if hq : q ∈ U then (b.basis ⟨q, hq⟩).equivFun w else 0) := by
      cases hpq
      cases hvw
      rfl
    exact aux (c x) (d x) (hc hx) (f x) (g x) (hfg x hx)
  have hptU : d t ∈ U := hc ht ▸ hpU
  refine ⟨W, hbase, U, hU, b, hptU, v', hv'.congr_of_mem (fun x hx => (hcoeff hx).symm) ht, ?_⟩
  have aux (p q : M) (hpq : p = q) (hp : p ∈ U) (hq : q ∈ U) (V : TangentSpace S p) :
      HEq (connectionMatrix C b ⟨p, hp⟩ V)
        (connectionMatrix C b ⟨q, hq⟩ (cast (congrArg (TangentSpace S) hpq) V)) := by
    cases hpq
    rfl
  have hbasis (p q : M) (hpq : p = q) (hp : p ∈ U) (hq : q ∈ U)
      (z : Euclidean r) (hz : (b.basis ⟨p, hp⟩).equivFun.symm z = 0) :
      (b.basis ⟨q, hq⟩).equivFun.symm z = 0 := by
    cases hpq
    exact hz
  simp only [frameDerivative] at hzero ⊢
  rw [← hcoeff ht, ← eq_of_heq (aux _ _ (hc ht) hpU hptU V)]
  exact (hbasis _ _ (hc ht) hpU hptU _ hzero.symm).symm

private theorem constant_field_derivative (C : BundleConnection B) (p : M) (x : E p)
    (K : Set ℝ) (t : ℝ) :
    HasCovariantDerivativeWithinAt C (fun _ => p) (fun _ => x) K t 0 := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hpU, ⟨b⟩⟩ := SmoothManifolds.ConstantRankBundles.exists_localFrame B p
  have hcoeff : coefficientsAlong b (fun _ => p) (fun _ => x) =
      fun _ => (b.basis ⟨p, hpU⟩).equivFun x := by
    funext s
    exact CurveCovariantDerivative.coefficientsAlong_of_mem b (fun _ => p) (fun _ => x) s hpU
  have hv : HasVelocityWithinAt S (fun _ => p) K t 0 :=
    ⟨continuousWithinAt_const, e, he, hp, by simpa using
      (hasDerivWithinAt_const (s := K) (x := t) (c := (e p).val))⟩
  refine ⟨0, hv, U, hU, b, hpU, 0, ?_, ?_⟩
  · rw [hcoeff]
    exact hasDerivWithinAt_const _ _ _
  · have hm : connectionMatrix C b ⟨p, hpU⟩ 0 = 0 := by
      ext i j
      exact map_zero (connectionForm C b ⟨p, hpU⟩ i j)
    simp only [frameDerivative, hm, Matrix.zero_mulVec, add_zero, map_zero]

private theorem constant_trace_transport (C : BundleConnection B)
    {d e l h : ℝ} (η : PiecewiseC1Curve S d e) (hsub : Icc l h ⊆ Icc d e)
    (p : M) (heq : EqOn (fun _ => p) η (Icc l h))
    (s t : Icc l h) (x : E p) :
    transport C η ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ (fiberCast (heq s.property) x) =
      fiberCast (heq t.property) x := by
  classical
  let s' : Icc d e := ⟨s, hsub s.property⟩
  let g := selectedField C η s' (fiberCast (heq s.property) x)
  have hg : ParallelField C η g := (Geo0701.C0104.selectedField_parallel.{u,v,w} C η s' _).1
  let f : (z : ℝ) → E (η z) := fun z => if hz : z ∈ Icc l h then fiberCast (heq hz) x else 0
  have hf (z : ℝ) (hz : z ∈ Icc l h) : f z = fiberCast (heq hz) x := dite_eq_left hz
  have hfs : g s = f s := (selectedField_initial C η s' _).trans (hf s s.property).symm
  change g t = fiberCast (heq t.property) x
  rw [← hf t t.property]
  rcases lt_or_ge d e with hde | hde
  · let K (i : Fin η.pieces) := Icc (max l (η.node i.castSucc)) (min h (η.node i.succ))
    have hKl (i : Fin η.pieces) : K i ⊆ Icc l h := fun _ hz =>
      ⟨(le_max_left ..).trans hz.1, hz.2.trans (min_le_left ..)⟩
    have hKi (i : Fin η.pieces) : K i ⊆ Icc (η.node i.castSucc) (η.node i.succ) :=
      fun _ hz => ⟨(le_max_right ..).trans hz.1, hz.2.trans (min_le_right ..)⟩
    apply propagate_closedCover isPreconnected_Icc K (fun _ => isClosed_Icc) _ (fun x => g x = f x) _ s.property hfs t t.property
    · intro z hz
      obtain ⟨i, hi⟩ := exists_piece_mem η hde (hsub hz)
      exact ⟨i, ⟨max_le hz.1 hi.1, le_min hz.2 hi.2⟩⟩
    · intro i y hy hyEq z hz
      have hbounds := hy.1.trans hy.2
      rcases lt_or_eq_of_le hbounds with hpos | he
      · have hipos : η.node i.castSucc < η.node i.succ :=
          (le_max_right ..).trans_lt (hpos.trans_le (min_le_right ..))
        apply parallel_unique_on_piece C hpos.le
          (PiecewiseCurves.CoordinateC1On.mono (η.regular i) (hKi i))
          (η.continuousOn.mono (fun _ hx => hsub (hKl i hx)))
          (hg.1.mono (fun _ hx => hsub (hKl i hx))) _ _ _ hy hyEq z hz
        · apply continuousOn_const.congr
          intro w hw
          exact (totalSpace_eq (heq (hKl i hw)) ((heq_of_eq (hf w (hKl i hw))).trans (fiberCast_heq _ _) |>.symm)).symm
        · exact fun w hw => covariantDerivative_mono (hg.2.2 i hipos w (hKi i hw)) (hKi i)
        · intro w hw
          exact parallel_derivative_congr C hw (fun _ hx => heq (hKl i hx))
            (fun v hv => ((heq_of_eq (hf v (hKl i hv))).trans (fiberCast_heq _ _)).symm)
            (constant_field_derivative C p x (K i) w)
      · have hyz : (y : ℝ) = z := by
          have hy' : y ∈ Icc (min h (η.node i.succ)) (min h (η.node i.succ)) := by
            simpa only [K, he] using hy
          have hz' : z ∈ Icc (min h (η.node i.succ)) (min h (η.node i.succ)) := by
            simpa only [K, he] using hz
          exact le_antisymm (hy'.2.trans hz'.1) (hz'.2.trans hy'.1)
        exact hyz ▸ hyEq
  · have hst : (s : ℝ) = t := le_antisymm
      ((hsub s.property).2.trans (hde.trans (hsub t.property).1))
      ((hsub t.property).2.trans (hde.trans (hsub s.property).1))
    exact hst ▸ hfs


theorem transport_reparam (C : BundleConnection B) {a b d e l h : ℝ}
    (γ : PiecewiseC1Curve S a b) (η : PiecewiseC1Curve S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : EqOn (γ ∘ φ) η (Icc l h))
    (hφ : TransportLaws.PiecewiseDifferentiable φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ (φ s))) : TransportLaws.Reparam C γ η φ hsub hmaps heq hφ hmono s t x := by
  classical
  let s' : Icc a b := ⟨φ s, hmaps s.property⟩
  let t' : Icc a b := ⟨φ t, hmaps t.property⟩
  let v : Icc d e := ⟨s, hsub s.property⟩
  let w : Icc d e := ⟨t, hsub t.property⟩
  change transport C η v w (fiberCast (heq s.property) x) =
    fiberCast (heq t.property) (transport C γ s' t' x)
  rcases lt_or_ge d e with hde | hde
  swap
  · have hst : s = t := Subtype.ext (le_antisymm
      ((hsub s.property).2.trans (hde.trans (hsub t.property).1))
      ((hsub t.property).2.trans (hde.trans (hsub s.property).1)))
    subst t
    simp only [v, w, s', t', transport_refl.{u,v,w}]
  rcases lt_or_ge a b with hab | hab
  swap
  · have hval (z : ℝ) (hz : z ∈ Icc l h) : φ s = φ z := le_antisymm
      ((hmaps s.property).2.trans (hab.trans (hmaps hz).1))
      ((hmaps hz).2.trans (hab.trans (hmaps s.property).1))
    have hs't' : s' = t' := Subtype.ext (hval _ t.property)
    have hp : EqOn (fun _ => γ (φ s)) η (Icc l h) := fun z hz =>
      (congrArg γ (hval z hz)).trans (heq hz)
    have htEq (z : Icc a b) (hz : s' = z) : HEq x (transport C γ s' z x) := by
      subst z
      rw [transport_refl.{u,v,w}]
    exact (constant_trace_transport C η hsub _ hp s t x).trans
      (fiberCast_eq_of_heq _ _ (htEq t' hs't'))
  obtain ⟨hcont, m, lo, hi, hparSub, hparCover, hdiff⟩ := hφ
  let f := selectedField C γ s' x
  let g := selectedField C η v (fiberCast (heq s.property) x)
  let F : (z : ℝ) → E (η z) := fun z =>
    if hz : z ∈ Icc l h then fiberCast (heq hz) (f (φ z)) else 0
  have hF (z : ℝ) (hz : z ∈ Icc l h) :
      F z = fiberCast (heq hz) (f (φ z)) := dite_eq_left hz
  have hFheq (z : ℝ) (hz : z ∈ Icc l h) : HEq (f (φ z)) (F z) :=
    ((heq_of_eq (hF z hz)).trans (fiberCast_heq _ _)).symm
  have hf := (Geo0701.C0104.selectedField_parallel.{u,v,w} C γ s' x)
  have hg := (Geo0701.C0104.selectedField_parallel.{u,v,w} C η v (fiberCast (heq s.property) x))
  have hinit : g s = F s := by rw [hF s s.property]; exact hg.2.trans (congrArg _ hf.2.symm)
  -- Intersect the pieces for η and φ with the preimages of the pieces for γ.
  -- Monotonicity makes these preimages intervals even when φ has plateaus.
  let pieceγ (i : Fin γ.pieces) := Icc (γ.node i.castSucc) (γ.node i.succ)
  let pieceη (i : Fin η.pieces) := Icc (η.node i.castSucc) (η.node i.succ)
  let baseSet (i : Fin η.pieces × Fin m) := pieceη i.1 ∩ Icc (lo i.2) (hi i.2)
  let K (i : (Fin η.pieces × Fin m) × Fin γ.pieces) :=
    baseSet i.1 ∩ φ ⁻¹' pieceγ i.2
  have hbase (i : Fin η.pieces × Fin m) : baseSet i ⊆ Icc l h :=
    fun _ hz => hparSub i.2 hz.2
  have hKl (i : (Fin η.pieces × Fin m) × Fin γ.pieces) : K i ⊆ Icc l h :=
    fun _ hz => hbase i.1 hz.1
  have hclosedBase (i : Fin η.pieces × Fin m) : IsClosed (baseSet i) :=
    isClosed_Icc.inter isClosed_Icc
  have hclosed (i : (Fin η.pieces × Fin m) × Fin γ.pieces) : IsClosed (K i) :=
    (hcont.mono (hbase i.1)).preimage_isClosed_of_isClosed (hclosedBase i.1) isClosed_Icc
  have hcover (z : ℝ) (hz : z ∈ Icc l h) : ∃ i, z ∈ K i := by
    obtain ⟨j, hj⟩ := exists_piece_mem η hde (hsub hz)
    obtain ⟨i, hi'⟩ := exists_piece_mem γ hab (hmaps hz)
    obtain ⟨k, hk⟩ := hparCover z hz
    exact ⟨((j, k), i), ⟨⟨hj, hk⟩, hi'⟩⟩
  change g t = fiberCast (heq t.property) (f (φ t))
  rw [← hF t t.property]
  apply propagate_closedCover isPreconnected_Icc K hclosed hcover (fun z => g z = F z) _ s.property hinit t t.property
  intro i y hy hyF z hz
  have hcompact := isCompact_Icc.of_isClosed_subset (hclosed i) (hKl i)
  have hord : OrdConnected (K i) := by
    constructor
    intro x hx x' hx' q hq
    have hbaseq : q ∈ baseSet i.1 :=
      ⟨⟨hx.1.1.1.trans hq.1, hq.2.trans hx'.1.1.2⟩,
        ⟨hx.1.2.1.trans hq.1, hq.2.trans hx'.1.2.2⟩⟩
    refine ⟨hbaseq, ?_⟩
    rcases hmono with hm | hm
    · exact ⟨hx.2.1.trans (hm (hKl i hx) (hbase i.1 hbaseq) hq.1),
        (hm (hbase i.1 hbaseq) (hKl i hx') hq.2).trans hx'.2.2⟩
    · exact ⟨hx'.2.1.trans (hm (hbase i.1 hbaseq) (hKl i hx') hq.2),
        (hm (hKl i hx) (hbase i.1 hbaseq) hq.1).trans hx.2.2⟩
  let A := sInf (K i)
  let Z := sSup (K i)
  have hK : K i = Icc A Z := eq_Icc_of_connected_compact ⟨⟨y, hy⟩, hord.isPreconnected⟩ hcompact
  have hy' : y ∈ Icc A Z := hK ▸ hy
  have hz' : z ∈ Icc A Z := hK ▸ hz
  rcases lt_or_eq_of_le (hy'.1.trans hy'.2) with hpos | hAZ
  · have hKA : Icc A Z ⊆ K i := hK.ge
    have hηSub : Icc A Z ⊆ pieceη i.1.1 := fun _ hv => (hKA hv).1.1
    have hmapγ : MapsTo φ (Icc A Z) (pieceγ i.2) := fun _ hv => (hKA hv).2
    have hηpos : η.node i.1.1.castSucc < η.node i.1.1.succ :=
      (hηSub (left_mem_Icc.mpr hpos.le)).1.trans_lt
        (hpos.trans_le (hηSub (right_mem_Icc.mpr hpos.le)).2)
    apply parallel_unique_on_piece C hpos.le
      (PiecewiseCurves.CoordinateC1On.mono (η.regular i.1.1) hηSub)
      (η.continuousOn.mono (hηSub.trans (piece_subset η i.1.1)))
      (hg.1.1.mono (hηSub.trans (piece_subset η i.1.1))) _ _ _ hy' hyF z hz'
    · have hfcont := hf.1.1.comp (hcont.mono (hKA.trans (hKl i)))
          (fun _ hx => hmaps (hKl i (hKA hx)))
      apply hfcont.congr
      intro p hp
      exact (totalSpace_eq (heq (hKl i (hKA hp))) (hFheq p (hKl i (hKA hp)))).symm
    · exact fun p hp => covariantDerivative_mono (hg.1.2.2 i.1.1 hηpos p (hηSub hp)) hηSub
    · intro p hp
      have hloc (q : ℝ) (hq : q ∈ Icc A Z) := hKl i (hKA hq)
      rcases lt_or_eq_of_le (γ.monotone_node (Fin.castSucc_le_succ i.2)) with hγpos | hn
      · have hd := (hdiff i.1.2 p (hKA hp).1.2).hasDerivWithinAt
        have hder := CurveCovariantDerivative.derivative_reparam C
          (hf.1.2.2 i.2 hγpos (φ p) (hmapγ hp)) (hd.mono (fun _ hq => (hKA hq).1.2)) hmapγ
        rw [smul_zero] at hder
        exact parallel_derivative_congr C hp (fun q hq => heq (hloc q hq))
          (fun q hq => hFheq q (hloc q hq)) hder
      · let a₀ := γ.node i.2.succ
        have hv (q : ℝ) (hq : q ∈ Icc A Z) : a₀ = φ q :=
          le_antisymm (by simpa only [a₀, ← hn] using (hmapγ hq).1) (hmapγ hq).2
        have hpoint : EqOn (fun _ => γ a₀) η (Icc A Z) :=
          fun q hq => (congrArg γ (hv q hq)).trans (heq (hloc q hq))
        have hfield (q : ℝ) (hq : q ∈ Icc A Z) : HEq (f a₀) (F q) :=
          (show HEq (f a₀) (f (φ q)) by rw [hv q hq]).trans (hFheq q (hloc q hq))
        exact parallel_derivative_congr C hp hpoint hfield
          (constant_field_derivative C (γ a₀) (f a₀) (Icc A Z) p)
  · have hyz : y = z := le_antisymm
      (hy'.2.trans (hAZ ▸ hz'.1)) (hz'.2.trans (hAZ ▸ hy'.1))
    exact hyz ▸ hyF


section Pairing

variable (C : BundleConnection B)
  (g : (p : M) → LinearMap.BilinForm ℝ (E p))
  (hsmooth : ∀ (i : ι) (j k : Fin r), SmoothOnBase S
    (fun p => g p ((B.trivialization i).symm p (Pi.single j 1))
      ((B.trivialization i).symm p (Pi.single k 1))) (B.baseSet i))
  (hcompat : Geo0702.BundleData.IsMetricCompatible C g)

include hsmooth in
private theorem pairing_sections_smooth (Y Z : Section B) (p : M) :
    VectorSmoothAt S.smoothStructure.val
      (fun q => g q (Y.val q) (Z.val q)) p := by
  obtain ⟨i, hi⟩ := B.covers p
  let coord (Y : Section B) (q : M) := ((B.trivialization i) ⟨q, Y.val q⟩).2
  have hcoord (Y : Section B) :
      VectorSmoothAt S.smoothStructure.val (coord Y) p :=
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i ⟨p, Y.val p⟩ hi).comp
      (g := fun q => (⟨q, Y.val q⟩ : Bundle.TotalSpace (Euclidean r) E))
      B.totalManifold.smoothStructure.property.1.1 (Y.property p)
  let gram (j k : Fin r) (q : M) := g q ((B.trivialization i).symm q (Pi.single j 1))
    ((B.trivialization i).symm q (Pi.single k 1))
  have hsum : VectorSmoothAt S.smoothStructure.val
      (fun q => ∑ j : Fin r, ∑ k : Fin r, coord Y q j * (coord Z q k * gram j k q)) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro k
    have hY := (hcoord Y).postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
    have hZ := (hcoord Z).postcomp (ContinuousLinearMap.proj (R := ℝ) k).contDiff
    exact (hY.prod ((hZ.prod (hsmooth i j k p hi)).postcomp
      (contDiff_fst.mul contDiff_snd))).postcomp (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  have hO : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [hO.mem_nhds hi] with q hq
  exact (SmoothMetrics.bilinear_coordinates
    (B.fiberCoordinates i q hq) (g q) (Y.val q) (Z.val q)).symm

include hsmooth hcompat in
private theorem pairing_section_derivative (Y Z : Section B)
    {c : ℝ → M} {K : Set ℝ} {t : ℝ} {V : TangentSpace S (c t)}
    (hV : HasVelocityWithinAt S c K t V) :
    HasDerivWithinAt (fun q => g (c q) (Y.val (c q)) (Z.val (c q)))
      (g (c t) (pointDerivative C Y.val (c t) V) (Z.val (c t)) +
        g (c t) (Y.val (c t)) (pointDerivative C Z.val (c t) V)) K t := by
  have hd := CurveCovariantDerivative.scalar_chain hV (fun q => g q (Y.val q) (Z.val q))
    (pairing_sections_smooth g hsmooth Y Z (c t))
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) V
  have heq := hcompat X Y Z (c t)
  rw [hX] at heq
  rw [heq] at hd
  simpa only [← hX, ConnectionForms.pointDerivative_global, Function.comp_def] using hd

include hsmooth hcompat in
private theorem parallel_pairing_derivative
    {c : ℝ → M} {f z : (t : ℝ) → E (c t)} {K : Set ℝ} {t : ℝ}
    (ht : t ∈ K) (hK : UniqueDiffWithinAt ℝ K t)
    (hf : HasCovariantDerivativeWithinAt C c f K t 0)
    (hz : HasCovariantDerivativeWithinAt C c z K t 0) :
    HasDerivWithinAt (fun s => g (c s) (f s) (z s)) 0 K t := by
  have hfCopy := hf
  obtain ⟨V, hV, U, hU, b, hp, v', hv, _⟩ := hfCopy
  obtain ⟨w', hw⟩ := CurveCovariantDerivative.exists_coefficients_deriv C ht hz b hp
  obtain ⟨e, he⟩ := local_frame_global_expansion b hp hV.1
  let v := coefficientsAlong b c f
  let w := coefficientsAlong b c z
  let F (s : ℝ) := ∑ j, v s j • (e j).val (c s)
  let Z (s : ℝ) := ∑ j, w s j • (e j).val (c s)
  let DF := ∑ j, (v' j • (e j).val (c t) + v t j • pointDerivative C (e j).val (c t) V)
  let DZ := ∑ j, (w' j • (e j).val (c t) + w t j • pointDerivative C (e j).val (c t) V)
  have hDF : (0 : E (c t)) = DF :=
    CurveCovariantDerivative.covariantDerivative_unique C ht hK hf
      (derivative_field_congr C ht ((he f).mono (fun _ h => h.symm)) (derivative_section_expansion C e ht hK hV hv))
  have hDZ : (0 : E (c t)) = DZ :=
    CurveCovariantDerivative.covariantDerivative_unique C ht hK hz
      (derivative_field_congr C ht ((he z).mono (fun _ h => h.symm)) (derivative_section_expansion C e ht hK hV hw))
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hasDerivWithinAt_pi.mp hv j).mul ((hasDerivWithinAt_pi.mp hw k).mul
        (pairing_section_derivative C g hsmooth hcompat (e j) (e k) hV))))
  simp only [Pi.mul_apply] at hd
  rw [pairing_expansion_algebra] at hd
  have heq : (fun s => ∑ j, ∑ k, v s j * (w s k *
      g (c s) ((e j).val (c s)) ((e k).val (c s)))) =
      (fun s => g (c s) (F s) (Z s)) := by
    funext s
    simp only [F, Z]
    simp_rw [LinearMap.map_sum₂, map_sum, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right]
  change HasDerivWithinAt (fun s => ∑ j, ∑ k, v s j * (w s k *
      g (c s) ((e j).val (c s)) ((e k).val (c s))))
      (g (c t) DF (Z t) + g (c t) (F t) DZ) K t at hd
  rw [heq, ← hDF, ← hDZ, map_zero, map_zero, LinearMap.zero_apply, zero_add] at hd
  apply hd.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [he f, he z] with s hfs hzs
  rw [hfs, hzs]

theorem parallelTransportAt_pairing {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (s t : Icc a b) (x y : E (γ s)) : TransportLaws.PairingPreserved C g hsmooth hcompat γ s t x y := by
  let c := γ.toPiecewiseC1Curve
  let xs := fiberCast (γ.toPiecewiseC1Curve_apply s).symm x
  let ys := fiberCast (γ.toPiecewiseC1Curve_apply s).symm y
  let f := selectedField C c s xs
  let z := selectedField C c s ys
  have hf := Geo0701.C0104.selectedField_parallel.{u,v,w} C c s xs
  have hz := Geo0701.C0104.selectedField_parallel.{u,v,w} C c s ys
  have h := scalar_constant_on_partition c.node c.monotone_node (fun t => g (c t) (f t) (z t))
    (fun i hi t ht => parallel_pairing_derivative C g hsmooth hcompat ht (uniqueDiffOn_Icc hi t ht)
      (hf.1.2.2 i hi t ht) (hz.1.2.2 i hi t ht)) s
    (by simpa only [c.first_node, c.last_node] using s.property) t
    (by simpa only [c.first_node, c.last_node] using t.property)
  change g (γ t) (parallelTransportAt C γ s t x) (parallelTransportAt C γ s t y) = g (γ s) x y
  have hcast (p q : M) (hpq : p = q) (x y : E p) :
      g q (fiberCast hpq x) (fiberCast hpq y) = g p x y := by cases hpq; rfl
  simp only [parallelTransportAt, hcast]
  refine h.trans ?_
  change g (c s) (selectedField C c s xs s) (selectedField C c s ys s) = g (γ s) x y
  rw [hf.2, hz.2]
  exact hcast _ _ (γ.toPiecewiseC1Curve_apply s).symm x y

end Pairing

theorem parallelTransportAt_hermitian {k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B' : SmoothVectorBundle S (k + k) ι E}
    (J : Geo0702.BundleData.ComplexStructure B') (g : Geo0702.BundleData.HermitianMetric J)
    (C : BundleConnection B') (hc : Geo0702.BundleData.IsHermitianConnection J g C)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x y : E (γ s)) :
    TransportLaws.HermitianPreserved J g C hc γ s t x y := by
  let gre (p : M) : LinearMap.BilinForm ℝ (E p) := (g.form p).compr₂ Complex.reCLM.toLinearMap
  let gim (p : M) : LinearMap.BilinForm ℝ (E p) := (g.form p).compr₂ Complex.imCLM.toLinearMap
  have hgre : Geo0702.BundleData.IsMetricCompatible C gre := by
    intro X Y Z p
    exact (hc.2 X Y Z p).1
  have hgim : Geo0702.BundleData.IsMetricCompatible C gim := by
    intro X Y Z p
    exact (hc.2 X Y Z p).2
  change g.form (γ t) (parallelTransportAt C γ s t x) (parallelTransportAt C γ s t y) = g.form (γ s) x y
  apply Complex.ext
  · exact parallelTransportAt_pairing C gre
      (fun i j l p hp => VectorSmoothAt.postcomp (g.smooth i j l p hp) Complex.reCLM.contDiff)
      hgre γ s t x y
  · exact parallelTransportAt_pairing C gim
      (fun i j l p hp => VectorSmoothAt.postcomp (g.smooth i j l p hp) Complex.imCLM.contDiff)
      hgim γ s t x y


private noncomputable def markedTransport (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) {p q : M}
    (hs : γ s = p) (ht : γ t = q) (x : E p) : E q :=
  fiberCast ht (parallelTransportAt C γ s t (fiberCast hs.symm x))

private theorem markedTransport_eq (C : BundleConnection B) {a b : ℝ} {p q : M}
    (γ : BasedPath S a b p q) (x : E p) :
    markedTransport C γ.val ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
      ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ γ.property.1 γ.property.2 x =
      γ.parallelTransport C x := rfl

private theorem affine_piecewiseDifferentiable (k m l h : ℝ) :
    TransportLaws.PiecewiseDifferentiable (fun x => k + m * x) l h := by
  have hd : Differentiable ℝ (fun x => k + m * x) := by fun_prop
  exact ⟨hd.continuous.continuousOn, 1, fun _ => l, fun _ => h,
    fun _ => subset_rfl, fun _ hx => ⟨0, hx⟩, fun _ => hd.differentiableOn⟩

private theorem markedTransport_reparam (C : BundleConnection B) {a b d e l h : ℝ}
    (γ : PiecewiseSmoothPath S a b) (η : PiecewiseSmoothPath S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : ∀ z (hz : z ∈ Icc l h), γ ⟨φ z, hmaps hz⟩ = η ⟨z, hsub hz⟩)
    (hφ : TransportLaws.PiecewiseDifferentiable φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) {p q : M} (hs : γ ⟨φ s, hmaps s.property⟩ = p)
    (ht : γ ⟨φ t, hmaps t.property⟩ = q) (x : E p) :
    markedTransport C η ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
      ((heq s s.property).symm.trans hs) ((heq t t.property).symm.trans ht) x =
    markedTransport C γ ⟨φ s, hmaps s.property⟩ ⟨φ t, hmaps t.property⟩ hs ht x := by
  have hr : EqOn (γ.toPiecewiseC1Curve ∘ φ) η.toPiecewiseC1Curve (Icc l h) := by
    intro z hz
    exact (γ.toPiecewiseC1Curve_apply ⟨φ z, hmaps hz⟩).trans
      ((heq z hz).trans (η.toPiecewiseC1Curve_apply ⟨z, hsub hz⟩).symm)
  let u : Icc a b := ⟨φ s, hmaps s.property⟩
  let v : Icc a b := ⟨φ t, hmaps t.property⟩
  have h := transport_reparam C γ.toPiecewiseC1Curve η.toPiecewiseC1Curve φ hsub hmaps hr hφ hmono s t
    (fiberCast ((γ.toPiecewiseC1Curve_apply u).trans hs).symm x)
  change transport C η.toPiecewiseC1Curve ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
      (fiberCast (hr s.property) (fiberCast ((γ.toPiecewiseC1Curve_apply u).trans hs).symm x)) =
    fiberCast (hr t.property) (transport C γ.toPiecewiseC1Curve u v
      (fiberCast ((γ.toPiecewiseC1Curve_apply u).trans hs).symm x)) at h
  dsimp only [markedTransport, parallelTransportAt]
  simp only [fiberCast_trans] at h ⊢
  rw [h, fiberCast_trans]

private theorem markedTransport_reparam_ends (C : BundleConnection B) {a b d e l h : ℝ}
    {γ : PiecewiseSmoothPath S a b} {η : PiecewiseSmoothPath S d e}
    {φ : ℝ → ℝ} {hsub : Icc l h ⊆ Icc d e} {hmaps : MapsTo φ (Icc l h) (Icc a b)}
    (heq : ∀ z (hz : z ∈ Icc l h), γ ⟨φ z, hmaps hz⟩ = η ⟨z, hsub hz⟩)
    (hφ : TransportLaws.PiecewiseDifferentiable φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (s' t' : Icc a b)
    (hes : φ s = s') (het : φ t = t')
    {p q : M} (hs : η ⟨s, hsub s.property⟩ = p) (ht : η ⟨t, hsub t.property⟩ = q)
    (hs' : γ s' = p) (ht' : γ t' = q) (x : E p) :
    markedTransport C η ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ hs ht x =
      markedTransport C γ s' t' hs' ht' x := by
  have h1 : (⟨φ s, hmaps s.property⟩ : Icc a b) = s' := Subtype.ext hes
  have h2 : (⟨φ t, hmaps t.property⟩ : Icc a b) = t' := Subtype.ext het
  subst s'
  subst t'
  exact markedTransport_reparam C γ η φ hsub hmaps heq hφ hmono s t hs' ht' x

theorem BasedPath.parallelTransport_constant (C : BundleConnection B) {a b : ℝ} {p : M}
    (γ : BasedLoop S a b p) (hγ : ∀ t, γ.val t = p) (x : E p) :
    γ.parallelTransport C x = x := by
  let c := γ.val.toPiecewiseC1Curve
  have heq : EqOn (fun _ => p) c (Icc a b) := fun z hz =>
    (hγ ⟨z, hz⟩).symm.trans (γ.val.toPiecewiseC1Curve_apply ⟨z, hz⟩).symm
  have h := constant_trace_transport C c Subset.rfl p heq
    ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ x
  rw [← markedTransport_eq C γ]
  dsimp only [markedTransport, parallelTransportAt]
  simp only [fiberCast_trans]
  rw [h, fiberCast_trans]
  exact fiberCast_eq_of_heq (E := E) _ rfl (fiberCast_heq _ _)

private theorem unitParameter_zero {a b : ℝ} (h : a ≤ b) :
    BasedPath.unitParameter h 0 = ⟨a, left_mem_Icc.mpr h⟩ :=
  Subtype.ext (by simp [BasedPath.unitParameter])

private theorem unitParameter_one {a b : ℝ} (h : a ≤ b) :
    BasedPath.unitParameter h 1 = ⟨b, right_mem_Icc.mpr h⟩ :=
  Subtype.ext (by simp [BasedPath.unitParameter])

private theorem based_apply_unit {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) (t : I) :
    γ.val (BasedPath.unitParameter γ.val.ordered t) = γ.toPath t := rfl

private theorem unitParameter_unit (t : I) : BasedPath.unitParameter zero_le_one t = t :=
  Subtype.ext (by simp [BasedPath.unitParameter])

theorem BasedPath.parallelTransport_concat_of_toPath (C : BundleConnection B)
    {a b c d : ℝ} {p q z : M} (γ : BasedPath S a b p q) (η : BasedPath S c d q z)
    (κ : BasedPath S 0 1 p z) (hκ : κ.toPath = γ.toPath.trans η.toPath) (x : E p) :
    κ.parallelTransport C x = η.parallelTransport C (γ.parallelTransport C x) := by
  have hκ' (s : I) : κ.val s = (γ.toPath.trans η.toPath) s := by
    rw [← hκ, ← based_apply_unit κ s, unitParameter_unit]
  let mid : I := ⟨1 / 2, by norm_num⟩
  let φ (s : ℝ) := a + (b - a) * (2 * s)
  let ψ (s : ℝ) := c + (d - c) * (2 * s - 1)
  have h₁ : Icc (0 : ℝ) (1 / 2) ⊆ I := Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : Icc (1 / 2 : ℝ) 1 ⊆ I := Icc_subset_Icc (by norm_num) le_rfl
  have hφI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : 2 * s ∈ I :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hψI (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) : 2 * s - 1 ∈ I :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφ : MapsTo φ (Icc 0 (1 / 2)) (Icc a b) :=
    fun s hs => (BasedPath.unitParameter γ.val.ordered ⟨2 * s, hφI s hs⟩).property
  have hψ : MapsTo ψ (Icc (1 / 2) 1) (Icc c d) :=
    fun s hs => (BasedPath.unitParameter η.val.ordered ⟨2 * s - 1, hψI s hs⟩).property
  have hl (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      γ.val ⟨φ s, hφ hs⟩ = κ.val ⟨s, h₁ hs⟩ := by
    rw [hκ', Path.trans_apply, dite_eq_left hs.2]
    rfl
  have hr (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
      η.val ⟨ψ s, hψ hs⟩ = κ.val ⟨s, h₂ hs⟩ := by
    rcases lt_or_eq_of_le hs.1 with hlt | he
    · rw [hκ', Path.trans_apply, dite_eq_right (not_le_of_gt hlt)]
      rfl
    · subst s
      rw [hκ' mid, Path.trans_apply, dite_eq_left (show (mid : ℝ) ≤ 1 / 2 from le_rfl)]
      change η.toPath ⟨2 * (1 / 2) - 1, hψI _ hs⟩ =
        γ.toPath ⟨2 * (1 / 2), hφI _ (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)⟩
      have hzero : (⟨2 * (1 / 2) - 1, hψI _ hs⟩ : I) = 0 := Subtype.ext (by norm_num)
      have hone : (⟨2 * (1 / 2), hφI _ (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)⟩ : I) = 1 :=
        Subtype.ext (by norm_num)
      rw [hzero, hone, η.toPath.source, γ.toPath.target]
  have hmid : κ.val mid = q := by
    have hm : (⟨φ (1 / 2), hφ (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)⟩ : Icc a b) =
        ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ := Subtype.ext (by dsimp [φ]; ring)
    exact (hl (1 / 2) (by norm_num)).symm.trans
      ((congrArg γ.val.toFun hm).trans γ.property.2)
  have hφa : φ = fun s => a + (2 * (b - a)) * s := by funext s; dsimp [φ]; ring
  have hψa : ψ = fun s => c - (d - c) + (2 * (d - c)) * s := by funext s; dsimp [ψ]; ring
  have hφm : MonotoneOn φ (Icc 0 (1 / 2)) := by
    rw [hφa]
    exact fun x _ y _ hxy => add_le_add_right
      (mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr γ.val.ordered))) _
  have hψm : MonotoneOn ψ (Icc (1 / 2) 1) := by
    rw [hψa]
    exact fun x _ y _ hxy => add_le_add_right
      (mul_le_mul_of_nonneg_left hxy (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr η.val.ordered))) _
  have hL := markedTransport_reparam_ends (hsub := h₁) (hmaps := hφ) C hl
    (by rw [hφa]; exact affine_piecewiseDifferentiable ..) (Or.inl hφm)
    ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩
    ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
    (by dsimp [φ]; ring) (by dsimp [φ]; ring)
    κ.property.1 hmid γ.property.1 γ.property.2 x
  have hR (y : E q) := markedTransport_reparam_ends (hsub := h₂) (hmaps := hψ) C hr
    (by rw [hψa]; exact affine_piecewiseDifferentiable ..) (Or.inl hψm)
    ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩
    ⟨c, left_mem_Icc.mpr η.val.ordered⟩ ⟨d, right_mem_Icc.mpr η.val.ordered⟩
    (by dsimp [ψ]; ring) (by dsimp [ψ]; ring)
    hmid κ.property.2 η.property.1 η.property.2 y
  rw [← markedTransport_eq C κ, ← markedTransport_eq C η, ← markedTransport_eq C γ,
    ← hR, ← hL]
  simp only [markedTransport, fiberCast_cancel]
  exact congrArg (fiberCast κ.property.2) (parallelTransportAt_comp C κ.val _ _ _ _).symm

theorem BasedPath.parallelTransport_concat (C : BundleConnection B)
    {a b c d : ℝ} {p q z : M} (γ : BasedPath S a b p q) (η : BasedPath S c d q z)
    (x : E p) :
    (γ.concat η).parallelTransport C x = η.parallelTransport C (γ.parallelTransport C x) :=
  parallelTransport_concat_of_toPath C γ η (γ.concat η) (toPath_concat γ η) x


private theorem reflect_mem {a b t : ℝ} (ht : t ∈ Icc a b) : a + b - t ∈ Icc a b :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem reflect_unitParameter {a b : ℝ} (h : a ≤ b) (u : I) :
    BasedPath.unitParameter h (unitInterval.symm u) =
      ⟨a + b - BasedPath.unitParameter h u, reflect_mem (BasedPath.unitParameter h u).property⟩ := by
  apply Subtype.ext
  change a + (b - a) * (1 - (u : ℝ)) = a + b - (a + (b - a) * (u : ℝ))
  ring

private theorem unitParameter_surjective {a b : ℝ} (hab : a ≤ b) :
    Surjective (BasedPath.unitParameter hab) := by
  intro t
  rcases eq_or_lt_of_le hab with heq | hlt
  · subst b
    refine ⟨0, Subtype.ext ?_⟩
    exact (congrArg Subtype.val (unitParameter_zero hab)).trans (le_antisymm t.property.1 t.property.2)
  · let r := ((t : ℝ) - a) / (b - a)
    have hr : r ∈ I := ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_nonneg.mpr hab),
      (div_le_iff₀ (sub_pos.mpr hlt)).mpr (by linarith [t.2.2])⟩
    refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    change a + (b - a) * (((t : ℝ) - a) / (b - a)) = (t : ℝ)
    field_simp [ne_of_gt (sub_pos.mpr hlt)]
    ring

private theorem reflect_trace {a b : ℝ} {p q : M} (γ : BasedPath S a b p q)
    (η : BasedPath S a b q p) (he : η.toPath = γ.toPath.symm) (z : Icc a b) :
    γ.val ⟨a + b - z, reflect_mem z.property⟩ = η.val z := by
  obtain ⟨u, hu⟩ := unitParameter_surjective η.val.ordered z
  subst z
  have h := congrArg (fun (f : Path q p) => f u) he
  change η.val (BasedPath.unitParameter η.val.ordered u) =
    γ.val (BasedPath.unitParameter γ.val.ordered (unitInterval.symm u)) at h
  rw [reflect_unitParameter] at h
  exact h.symm

private theorem reverse_transport_marked (C : BundleConnection B) {a b : ℝ} {p q : M}
    (γ : BasedPath S a b p q) (η : BasedPath S a b q p)
    (he : η.toPath = γ.toPath.symm) (y : E q) :
    η.parallelTransport C y =
      markedTransport C γ.val ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
        ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ γ.property.2 γ.property.1 y := by
  let φ (s : ℝ) := a + b - s
  have hφ : MapsTo φ (Icc a b) (Icc a b) := fun _ => reflect_mem
  have hdiff : TransportLaws.PiecewiseDifferentiable φ a b := by
    have hf : φ = fun s => (a + b) + (-1) * s := by funext s; dsimp [φ]; ring
    rw [hf]
    exact affine_piecewiseDifferentiable ..
  rw [← markedTransport_eq C η]
  exact markedTransport_reparam_ends (hsub := Subset.rfl) (hmaps := hφ) C
    (fun z hz => reflect_trace γ η he ⟨z, hz⟩) hdiff
    (Or.inr (fun _ _ _ _ hxy => sub_le_sub_left hxy (a + b)))
    ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
    ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
    (by dsimp [φ]; ring) (by dsimp [φ]; ring)
    η.property.1 η.property.2 γ.property.2 γ.property.1 y

private theorem markedTransport_inverse (C : BundleConnection B) {a b : ℝ}
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) {p q : M}
    (hs : γ s = p) (ht : γ t = q) (x : E p) :
    markedTransport C γ t s ht hs (markedTransport C γ s t hs ht x) = x := by
  simp only [markedTransport, fiberCast_cancel]
  have h : parallelTransportAt C γ t s (parallelTransportAt C γ s t (fiberCast hs.symm x)) =
      parallelTransportAt C γ s s (fiberCast hs.symm x) := parallelTransportAt_comp C γ s t s _
  rw [h]
  simp only [parallelTransportAt, transport_refl.{u,v,w}, fiberCast_trans]
  rfl

theorem BasedPath.parallelTransport_reverse_of_toPath (C : BundleConnection B)
    {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) (η : BasedPath S a b q p)
    (hη : η.toPath = γ.toPath.symm) :
    Function.LeftInverse (η.parallelTransport C) (γ.parallelTransport C) ∧
    Function.RightInverse (η.parallelTransport C) (γ.parallelTransport C) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [reverse_transport_marked C γ η hη, ← markedTransport_eq C γ]
    exact markedTransport_inverse C γ.val _ _ _ _ x
  · rw [reverse_transport_marked C γ η hη, ← markedTransport_eq C γ]
    exact markedTransport_inverse C γ.val _ _ _ _ y


section SmoothPaths

open SmoothManifolds.PathIntegration

private theorem reflect_piecewiseSmoothOn {a b : ℝ} {f : ℝ → M}
    (hf : PiecewiseSmoothOn S f a b) :
    PiecewiseSmoothOn S (fun t => f (a + b - t)) a b := by
  obtain ⟨s, hs⟩ := hf.2.2
  let q : Subdivision a b :=
    { count := s.count
      point := fun i => a + b - s.point (s.count - i)
      first := by simp [s.last]
      last := by simp [s.first]
      increasing := by
        intro i hi j hj hij
        have h : s.count - j < s.count - i := by have := hj.2; omega
        have hm := s.increasing
          (show s.count - j ∈ Icc 0 s.count from ⟨Nat.zero_le _, Nat.sub_le ..⟩)
          (show s.count - i ∈ Icc 0 s.count from ⟨Nat.zero_le _, Nat.sub_le ..⟩) h
        exact sub_lt_sub_left hm _ }
  apply piecewiseSmoothOn_of_smoothPieces S _ q
  intro i hi
  have hi' : i < s.count := hi
  let j := s.count - (i + 1)
  have hj : j < s.count := by dsimp [j]; omega
  have hj' : j + 1 = s.count - i := by dsimp [j]; omega
  have hφ : ScalarSmoothOnInterval (fun t => a + b - t) (q.point i) (q.point (i + 1)) :=
    ⟨(Subdivision.start_lt_end q hi).le, fun t _ =>
      ⟨univ, isOpen_univ, trivial, _, (contDiff_const.sub contDiff_id).contDiffOn, fun _ _ => rfl⟩⟩
  apply smoothOnInterval_comp S f (fun t => a + b - t) (hs j hj) hφ
  intro t ht
  change a + b - s.point (s.count - i) ≤ t ∧
    t ≤ a + b - s.point (s.count - (i + 1)) at ht
  exact ⟨by dsimp [j]; linarith [ht.2], by rw [hj']; linarith [ht.1]⟩

/-- The reversed based path, parametrized on the same closed interval. -/
noncomputable def BasedPath.reverse {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) :
    BasedPath S a b q p := by
  let f (t : Icc a b) := γ.val ⟨a + b - t, reflect_mem t.property⟩
  have hSmooth : PiecewiseSmoothOn S (IccExtend γ.val.ordered f) a b := by
    apply piecewiseSmoothOn_congr (reflect_piecewiseSmoothOn γ.val.piecewiseSmooth)
    intro t ht
    change IccExtend γ.val.ordered f t =
      IccExtend γ.val.ordered γ.val.toFun (a + b - t)
    rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ (reflect_mem ht)]
  refine ⟨⟨γ.val.ordered, f, hSmooth⟩, ?_, ?_⟩
  · change f ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ = q
    exact (congrArg γ.val.toFun (Subtype.ext (by dsimp; ring))).trans γ.property.2
  · change f ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ = p
    exact (congrArg γ.val.toFun (Subtype.ext (by dsimp; ring))).trans γ.property.1

@[simp] theorem BasedPath.toPath_reverse {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) :
    γ.reverse.toPath = γ.toPath.symm := by
  ext u
  change γ.val ⟨a + b - BasedPath.unitParameter γ.val.ordered u, _⟩ =
    γ.val (BasedPath.unitParameter γ.val.ordered (unitInterval.symm u))
  rw [reflect_unitParameter]

theorem BasedPath.parallelTransport_reverse (C : BundleConnection B)
    {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) :
    Function.LeftInverse (γ.reverse.parallelTransport C) (γ.parallelTransport C) ∧
    Function.RightInverse (γ.reverse.parallelTransport C) (γ.parallelTransport C) :=
  parallelTransport_reverse_of_toPath C γ γ.reverse (toPath_reverse γ)

theorem piecewiseDifferentiable_of_scalarPiecewiseSmooth {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ScalarPiecewiseSmoothOn φ a b) :
    TransportLaws.PiecewiseDifferentiable φ a b := by
  rcases lt_or_eq_of_le hφ.1 with hab | hab
  · obtain ⟨q, hq⟩ := hφ.2.2
    have hp : q.count ≠ 0 := by
      intro h
      exact hab.ne (q.first.symm.trans (by simpa only [h] using q.last))
    let node (i : Fin (q.count + 1)) := q.point i.val
    have hm : Monotone node := fun i j hij =>
      Subdivision.point_le_point q (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij
    let P := fun x => ∃ i : Fin q.count, x ∈ Icc (node i.castSucc) (node i.succ)
    let i₀ : Fin q.count := ⟨0, Nat.pos_of_ne_zero hp⟩
    have hP : ∀ x ∈ Icc a b, P x := by
      intro x hx
      refine propagate_on_partition node hm P ?_ (s := node 0)
        (left_mem_Icc.mpr (hm (Fin.zero_le _))) ?_ x ?_
      · exact fun i _ _ _ _ ht => ⟨i, ht⟩
      · exact ⟨i₀, le_rfl, hm (Fin.castSucc_le_succ i₀)⟩
      · simpa only [node, Fin.val_zero, Fin.val_last, q.first, q.last] using hx
    refine ⟨hφ.2.1, q.count, fun i => node i.castSucc, fun i => node i.succ, ?_, hP, ?_⟩
    · exact fun i => Icc_subset_Icc (Subdivision.point_mem q i.isLt.le).1
        (Subdivision.point_mem q i.isLt).2
    · exact fun i => (scalarSmoothOnInterval_contDiffOn φ (hq i.val i.isLt)).differentiableOn
        (by simp)
  · subst b
    refine ⟨hφ.2.1, 1, fun _ => a, fun _ => a, fun _ => subset_rfl, fun _ hx => ⟨0, hx⟩, ?_⟩
    intro _ t ht
    rw [Icc_self]
    exact (HasFDerivWithinAt.singleton (f := φ) (f' := 0)).differentiableWithinAt

/-- Transport on a segment of a piecewise smooth path commutes with any
monotone piecewise smooth change of parameter defined on that segment. -/
theorem parallelTransportAt_reparam (C : BundleConnection B) {a b d e l h : ℝ}
    (γ : PiecewiseSmoothPath S a b) (η : PiecewiseSmoothPath S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : ∀ z (hz : z ∈ Icc l h), γ ⟨φ z, hmaps hz⟩ = η ⟨z, hsub hz⟩)
    (hφ : ScalarPiecewiseSmoothOn φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ ⟨φ s, hmaps s.property⟩)) :
    parallelTransportAt C η ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
        (fiberCast (heq s s.property) x) =
      fiberCast (heq t t.property)
        (parallelTransportAt C γ ⟨φ s, hmaps s.property⟩ ⟨φ t, hmaps t.property⟩ x) := by
  have h := markedTransport_reparam C γ η φ hsub hmaps heq
    (piecewiseDifferentiable_of_scalarPiecewiseSmooth hφ) hmono s t rfl (heq t t.property) x
  exact h

end SmoothPaths


/-- Changing the C¹ subdivision or the curve outside the closed interval
leaves the transport on the interval unchanged. -/
theorem transport_subdivision_independent (C : BundleConnection B)
    {a b : ℝ} (γ η : PiecewiseC1Curve S a b) (heq : EqOn γ η (Icc a b))
    (s t : Icc a b) (x : E (γ s)) :
    transport C η s t (fiberCast (heq s.property) x) =
      fiberCast (heq t.property) (transport C γ s t x) := by
  have h : TransportLaws.PiecewiseDifferentiable id a b :=
    ⟨continuous_id.continuousOn, 1, fun _ => a, fun _ => b, fun _ => subset_rfl,
      fun _ hx => ⟨0, hx⟩, fun _ => differentiable_id.differentiableOn⟩
  exact transport_reparam C γ η id Subset.rfl (fun _ hx => hx) heq h
    (Or.inl (monotone_id.monotoneOn _)) s t x

theorem BasedPath.exists_reverse {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) :
    ∃ η : BasedPath S a b q p, η.toPath = γ.toPath.symm :=
  ⟨γ.reverse, toPath_reverse γ⟩

/-- Restricting a globally parallel smooth section to an arbitrary piecewise
smooth path gives the parallel solution with its prescribed initial value. -/
theorem parallelTransportAt_parallelSection (C : BundleConnection B) (sectionValue : Section B)
    (hparallel : IsParallelSection C sectionValue) {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (s t : Icc a b) :
    parallelTransportAt C γ s t (sectionValue.val (γ s)) = sectionValue.val (γ t) := by
  let c := TransportData.representative γ
  let f (x : ℝ) := sectionValue.val (c x)
  have hcont : ContinuousOn (fun x => (⟨c x, f x⟩ : Bundle.TotalSpace (Euclidean r) E)) (Icc a b) :=
    (continuous_iff_continuousAt.mpr (fun p => (sectionValue.property p).1)).comp_continuousOn c.continuousOn
  have hd (i : Fin c.pieces) (hi : c.node i.castSucc < c.node i.succ)
      (z : ℝ) (hz : z ∈ Icc (c.node i.castSucc) (c.node i.succ)) :
      HasCovariantDerivativeWithinAt C c f (Icc (c.node i.castSucc) (c.node i.succ)) z 0 := by
    have hV := PiecewiseCurves.withinVelocity_spec (c.regular i)
      (c.continuousOn.mono (piece_subset c i)) hz
    obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c z)
      (PiecewiseCurves.withinVelocity S c (Icc (c.node i.castSucc) (c.node i.succ)) z)
    rw [← hX] at hV
    have h := CurveCovariantDerivative.derivative_section_field C sectionValue X hz hV
    rw [hparallel X] at h
    exact h
  have hf : ParallelField C c f := by
    refine ⟨hcont, ?_, hd⟩
    intro i
    rcases lt_or_eq_of_le (c.monotone_node (Fin.castSucc_le_succ i)) with hi | he
    · exact c1FieldOn_of_parallel_equation C hi (c.regular i)
        (c.continuousOn.mono (piece_subset c i)) (hcont.mono (piece_subset c i)) (hd i hi)
    · rw [he, Icc_self]
      exact c1FieldOn_subsingleton f subsingleton_singleton
  have h := (parallelField_iff_transport C γ s f).mp hf t
  have hcast {p q : M} (hpq : p = q) : fiberCast hpq (sectionValue.val p) = sectionValue.val q := by
    cases hpq
    rfl
  simp only [parallelTransportAt, hcast]
  change fiberCast (γ.toPiecewiseC1Curve_apply t) (transport C c s t (f s)) = sectionValue.val (γ t)
  rw [← h]
  exact hcast (γ.toPiecewiseC1Curve_apply t)

end Geo0702
