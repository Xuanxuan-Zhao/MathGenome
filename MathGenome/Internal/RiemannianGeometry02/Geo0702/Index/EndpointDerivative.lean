import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.EndpointDerivative
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexRadical
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

namespace Geo0702.Index.EndpointDerivative

open Set Filter
open scoped ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurvatureData P202.LeviCivitaData P202.MetricData
  P202.GeodesicData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.NodalReduction Specs.Geo0702.Index.ShortJacobi
  Specs.Geo0702.Index.ParallelReduction Specs.Geo0702.Index.EndpointDerivative
open Geo0702.Index.ParallelReduction Geo0702.Index.ShortJacobi

universe u

section CoordinateCalculus

variable {n : ℕ}

private theorem dot_comm (x y : Euclidean n) : dot x y = dot y x := by
  unfold dot
  simp_rw [mul_comm (x _)]

private theorem dot_neg_left (x y : Euclidean n) : dot (-x) y = -dot x y := by
  simp [dot, neg_mul, Finset.sum_neg_distrib]

private theorem dot_neg_right (x y : Euclidean n) : dot x (-y) = -dot x y := by
  simp [dot, mul_neg, Finset.sum_neg_distrib]

private theorem dot_pos {x : Euclidean n} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  unfold dot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem dot_deriv {f g : ℝ → Euclidean n} {p q : Euclidean n} {s : ℝ}
    (hf : HasDerivAt f p s) (hg : HasDerivAt g q s) :
    HasDerivAt (fun t => dot (f t) (g t)) (dot p (g s) + dot (f s) q) s := by
  simp only [dot, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private theorem dot_smooth {f g : ℝ → Euclidean n} {O : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun t => dot (f t) (g t)) O :=
  ContDiffOn.sum fun i _ => ((contDiff_apply ℝ _ i).comp_contDiffOn hf).mul
    ((contDiff_apply ℝ _ i).comp_contDiffOn hg)

variable {A : ℝ → Euclidean n → Euclidean n}

/-- The Wronskian of two Jacobi solutions is constant on their common interval. -/
private theorem wronskian {l r : ℝ} (hlr : l < r)
    {f g : ℝ → Euclidean n}
    (hsymm : ∀ s ∈ Icc l r, ∀ x y, dot (A s x) y = dot x (A s y))
    (hf : ∀ s ∈ Icc l r, HasDerivAt f (deriv f s) s)
    (hg : ∀ s ∈ Icc l r, HasDerivAt g (deriv g s) s)
    (hf' : ∀ s ∈ Icc l r, HasDerivAt (deriv f) (-(A s (f s))) s)
    (hg' : ∀ s ∈ Icc l r, HasDerivAt (deriv g) (-(A s (g s))) s) :
    dot (deriv f r) (g r) - dot (f r) (deriv g r) =
      dot (deriv f l) (g l) - dot (f l) (deriv g l) := by
  let w := fun s => dot (deriv f s) (g s) - dot (f s) (deriv g s)
  have hw (s : ℝ) (hs : s ∈ Icc l r) : HasDerivAt w 0 s := by
    convert (dot_deriv (hf' s hs) (hg s hs)).sub (dot_deriv (hf s hs) (hg' s hs)) using 1
    rw [dot_neg_left, dot_neg_right, hsymm s hs]
    ring
  exact eq_of_derivWithin_eq
    (fun s hs => (hw s hs).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (w l))
    (fun s hs => by
      have h := mem_Icc_of_Ico hs
      rw [(hw s h).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlr s h)]
      exact ((hasDerivAt_const s (w l)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlr s h)).symm)
    rfl r (right_mem_Icc.mpr hlr.le)

variable {J O : Set ℝ} {l : ℝ} {U : ℝ → ℝ → Euclidean n}

private theorem slice_smooth (hU : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => U z.1 z.2) (J ×ˢ O))
    {r : ℝ} (hr : r ∈ O) : ContDiffOn ℝ ∞ (fun s => U s r) J :=
  hU.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs, hr⟩)

private theorem space_deriv_smooth
    (hJ : IsOpen J) (hO : IsOpen O)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => U z.1 z.2) (J ×ˢ O))
    (hl : l ∈ J) :
    ContDiffOn ℝ ∞ (fun t => deriv (fun s => U s t) l) O := by
  let V := fun z : ℝ × ℝ => U z.1 z.2
  have hh := hU.fderiv_of_isOpen (hJ.prod hO) (m := ∞) (by simp)
  have hi : MapsTo (fun t : ℝ => (l, t)) O (J ×ˢ O) := fun _ ht => ⟨hl, ht⟩
  refine ((hh.comp (contDiffOn_const.prodMk contDiffOn_id) hi).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr (fun t ht => ?_)
  have hm : (l, t) ∈ J ×ˢ O := ⟨hl, ht⟩
  have hV := ((hU.contDiffAt ((hJ.prod hO).mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt
  exact (hV.comp_hasDerivAt l ((hasDerivAt_id l).prodMk (hasDerivAt_const l t))).deriv

/-- The fixed-node and moving-end traces give the two parameter derivatives. -/
private theorem endpoint_traces (hJ : IsOpen J) (hO : IsOpen O)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => U z.1 z.2) (J ×ˢ O))
    (hOJ : O ⊆ J) {v : Euclidean n}
    (hleft : ∀ t ∈ O, U l t = v) (hright : ∀ t ∈ O, U t t = 0)
    {r : ℝ} (hr : r ∈ O) :
    HasDerivAt (U l) 0 r ∧
      HasDerivAt (U r) (-deriv (fun s => U s r) r) r := by
  constructor
  · exact (hasDerivAt_const r v).congr_of_eventuallyEq
      (Filter.Eventually.mono (hO.mem_nhds hr) fun t ht => hleft t ht)
  · let V := fun z : ℝ × ℝ => U z.1 z.2
    have hm : (r, r) ∈ J ×ˢ O := ⟨hOJ hr, hr⟩
    have hV := ((hU.contDiffAt ((hJ.prod hO).mem_nhds hm)).differentiableAt
      (by simp)).hasFDerivAt
    let D := fderiv ℝ V (r, r)
    have hx : HasDerivAt (fun s => U s r) (D (1, 0)) r :=
      hV.comp_hasDerivAt r (f := fun s : ℝ => (s, r))
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r r))
    have hy : HasDerivAt (U r) (D (0, 1)) r :=
      hV.comp_hasDerivAt r ((hasDerivAt_const r r).prodMk (hasDerivAt_id r))
    have hz : HasDerivAt (fun t => U t t) (D (1, 1)) r :=
      hV.comp_hasDerivAt r (f := fun s : ℝ => (s, s))
        ((hasDerivAt_id r).prodMk (hasDerivAt_id r))
    have hz0 : HasDerivAt (fun t => U t t) 0 r :=
      (hasDerivAt_const r (0 : Euclidean n)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hO.mem_nhds hr) fun t ht => hright t ht)
    have hd : D (1, 0) + D (0, 1) = 0 := by
      rw [← map_add, show ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) by simp]
      exact hz.deriv.symm.trans hz0.deriv
    rw [hx.deriv, ← eq_neg_of_add_eq_zero_right hd]
    exact hy

/-- Differentiate the Green boundary term via the Wronskian on the overlap. -/
private theorem boundary_energy_deriv (hJ : IsOpen J) (hO : IsOpen O)
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => U z.1 z.2) (J ×ˢ O))
    (hl : l ∈ J) (hOJ : O ⊆ J)
    (hsub : ∀ t ∈ O, l < t ∧ Icc l t ⊆ J) {v : Euclidean n}
    (hleft : ∀ t ∈ O, U l t = v) (hright : ∀ t ∈ O, U t t = 0)
    (hsymm : ∀ s ∈ J, ∀ x y, dot (A s x) y = dot x (A s y))
    (hode : ∀ t ∈ O, ∀ s ∈ Icc l t,
      HasDerivAt (deriv (fun w => U w t)) (-(A s (U s t))) s)
    {r : ℝ} (hr : r ∈ O) :
    HasDerivAt (fun t => -dot (deriv (fun s => U s t) l) v)
      (-dot (deriv (fun s => U s r) r) (deriv (fun s => U s r) r)) r := by
  let e := fun t => -dot (deriv (fun s => U s t) l) v
  let w := deriv (fun s => U s r) r
  let p := fun t => e r + dot w (U r t)
  have he : DifferentiableAt ℝ e r :=
    ((dot_smooth (space_deriv_smooth hJ hO hU hl) contDiffOn_const).neg.contDiffAt
      (hO.mem_nhds hr)).differentiableAt (by simp)
  have hp : HasDerivAt p (-dot w w) r := by
    have hd := dot_deriv (hasDerivAt_const r w)
      (endpoint_traces hJ hO hU hOJ hleft hright hr).2
    simpa [p, dot, mul_neg, Finset.sum_neg_distrib] using hd.const_add (e r)
  have eq : p =ᶠ[𝓝[Ioi r] r] e := by
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hr), self_mem_nhdsWithin] with t ht hrt
    have hrt' : Icc l r ⊆ Icc l t := Icc_subset_Icc_right (le_of_lt hrt)
    have hd (t : ℝ) (ht : t ∈ O) (s : ℝ) (hs : s ∈ J) :
        HasDerivAt (fun w => U w t) (deriv (fun w => U w t) s) s :=
      (((slice_smooth hU ht).contDiffAt (hJ.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt
    have hw := wronskian (hsub r hr).1 (fun s hs => hsymm s ((hsub r hr).2 hs))
      (fun s hs => hd r hr s ((hsub r hr).2 hs))
      (fun s hs => hd t ht s ((hsub r hr).2 hs)) (hode r hr)
      (fun s hs => hode t ht s (hrt' hs))
    rw [hright r hr, hleft r hr, hleft t ht] at hw
    simp only [show ∀ y : Euclidean n, dot 0 y = 0 by simp [dot]] at hw
    rw [dot_comm v] at hw
    dsimp [p, e, w]
    linarith
  have hpr : p r = e r := by simp [p, hright r hr, dot]
  have hh := hp.hasDerivWithinAt.congr_of_eventuallyEq eq.symm hpr.symm
  rw [← hh.derivWithin (uniqueDiffWithinAt_Ioi r),
    he.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi r)]
  exact he.hasDerivAt

end CoordinateCalculus

open private shortPartition boundary_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.IndexRadical
open private mem_broken_iff fixed_split value_zero value_heq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.NodalReduction
open private jacobi_piecewiseSmooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ShortJacobi

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
  {g : RiemannianMetric S} (hC : IsLeviCivita g C)
  {R : CurvatureTensor S} (hR : RepresentsCurvature C R)
  {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
  (hq : IsGeodesicOn S C I.carrier q)
  (F : Frame g C I q)

private theorem fixed_node {a r t : ℝ} (P : Partition a r) (ht : lastFixed P < t)
    (i : Fin (P.interiorNodes + 1)) : (moveRight P ht).node i.castSucc = P.node i.castSucc := by
  simp only [moveRight, Fin.lastCases_castSucc]

private theorem last_node {a r t : ℝ} (P : Partition a r) (ht : lastFixed P < t) :
    (moveRight P ht).node (Fin.last P.interiorNodes).succ = t := by
  exact (moveRight P ht).last

private theorem lastFixed_mem {a r : ℝ} (P : Partition a r) : lastFixed P ∈ Icc a r :=
  (nodeTime P (Fin.last P.interiorNodes).castSucc).property

private theorem lastFixed_lt {a r : ℝ} (P : Partition a r) : lastFixed P < r := by
  simpa only [lastFixed, show (Fin.last P.interiorNodes).succ =
    Fin.last (P.interiorNodes + 1) from Fin.ext rfl, P.last] using
    pieceOrder P (Fin.last P.interiorNodes)

private theorem mesh_move {a r t h : ℝ} (P : Partition a r) (ht : lastFixed P < t)
    (hfixed : ∀ i : Fin (P.interiorNodes + 1), P.node i.succ - P.node i.castSucc ≤ h)
    (hlast : t - lastFixed P ≤ h) (i : Fin (P.interiorNodes + 1)) :
    (moveRight P ht).node i.succ - (moveRight P ht).node i.castSucc ≤ h := by
  induction i using Fin.lastCases with
  | last => rw [last_node, fixed_node]; exact hlast
  | cast i =>
    rw [fixed_node, show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, fixed_node]
    exact hfixed i.castSucc

/-- End data as a single array, with zero at both extreme nodes. -/
private def nodeData {k : ℕ} (x : Fin k → Euclidean n) : Fin (k + 2) → Euclidean n :=
  Fin.lastCases 0 (Fin.cases 0 x)

private theorem all_values {a b : ℝ} {hab : a < b} {hs : Icc a b ⊆ I.carrier}
    (P : Partition a b)
    (V : FixedFields (restrictSegmentValue C I q hq hab hs)) (x : Fin P.interiorNodes → Euclidean n)
    (hV : ∀ i : Fin P.interiorNodes, V.val.val (interiorTime P i) =
      F.atTime (P.node i.succ.castSucc) (x i)) :
    ∀ k, V.val.val (nodeTime P k) = F.atTime (P.node k) (nodeData x k) := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    have h := V.property.2
    have he : nodeTime P (Fin.last (P.interiorNodes + 1)) =
        (restrictSegmentValue C I q hq hab hs).right := Subtype.ext P.last
    simp only [nodeData, Fin.lastCases_last, map_zero]
    exact value_zero V.val.val he.symm h
  | cast k =>
    induction k using Fin.cases with
    | zero =>
      have he : nodeTime P (0 : Fin (P.interiorNodes + 2)) =
          (restrictSegmentValue C I q hq hab hs).left := Subtype.ext P.first
      change V.val.val (nodeTime P 0) = _
      simp only [nodeData, Fin.lastCases_castSucc, Fin.cases_zero, map_zero]
      exact value_zero V.val.val he.symm V.property.1
    | succ k => simpa only [nodeData, Fin.lastCases_castSucc, Fin.cases_succ] using hV k

variable {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ I.carrier)

local notation "δ" => restrictSegmentValue C I q hq hab hs

include hC in
/-- A smooth coordinate representative fixes the closed-interval derivative
of the Jacobi field, also at either endpoint. -/
private theorem jacobi_coordinate_derivatives
    (J : jacobiFields δ R) (D : (δ).Field) (hD : (δ).IsJacobiJet R J.val D)
    {f : ℝ → Euclidean n} (hf : ContDiffOn ℝ ∞ f I.carrier)
    (hJ : ∀ t : Icc a b, J.val t = F.atTime t (f t)) :
    (∀ t : Icc a b, D t = F.atTime t (deriv f t)) ∧
    (∀ t ∈ Icc a b, HasDerivAt (deriv f) (-(radial R q F.atTime t (f t))) t) := by
  let X (V : (δ).Field) (t : ℝ) :=
    (F.atTime (projIcc a b hab.le t).val).symm ((δ).fieldRepresentative V t)
  have hder (t : ℝ) (ht : t ∈ I.carrier) : HasDerivAt f (deriv f t) t :=
    ((hf.contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hder' (t : ℝ) (ht : t ∈ I.carrier) : DifferentiableAt ℝ (deriv f) t := by
    have hh := hf.fderiv_of_isOpen I.isOpen (m := 1) (by simp)
    have hh' := hh.clm_apply (contDiffOn_const (c := (1 : ℝ)))
    exact (hh'.contDiffAt (I.isOpen.mem_nhds ht)).differentiableAt one_ne_zero
  have hj := (jacobi_jet_iff g hq hab hs F hC R J.val D).mp hD
  have hX : EqOn (X J.val) f (Icc a b) := by
    intro t ht
    simp [X, Segment.fieldRepresentative, projIcc_of_mem hab.le ht, hJ]
  have hXD : EqOn (X D) (deriv f) (Icc a b) := by
    intro t ht
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab t ht)
      ((hj t ht).1.congr (fun s hs => (hX hs).symm) (hX ht).symm)
      (hder t (hs ht)).hasDerivWithinAt
  constructor
  · intro t
    have hh : (F.atTime t.val).symm (D t) = deriv f t := by
      have hh := hXD t.property
      change (F.atTime (projIcc a b hab.le t.val).val).symm
        (D (projIcc a b hab.le t.val)) = _ at hh
      rw [projIcc_of_mem hab.le t.property] at hh
      exact hh
    exact ((F.atTime t.val).symm_apply_eq).mp hh
  · intro t ht
    have hd := (hj t ht).2.congr (fun s hs => (hXD hs).symm) (hXD ht).symm
    change HasDerivWithinAt (deriv f) (-(radial R q F.atTime t (X J.val t)))
      (Icc a b) t at hd
    rw [hX ht] at hd
    have hh := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab t ht)
      (hder' t (hs ht)).hasDerivAt.hasDerivWithinAt hd
    rw [← hh]
    exact (hder' t (hs ht)).hasDerivAt

include hC hR in
private theorem jacobi_boundary_energy
    (J : jacobiFields δ R) (D : (δ).Field) (hD : (δ).IsJacobiJet R J.val D)
    {f : ℝ → Euclidean n} (hf : ContDiffOn ℝ ∞ f I.carrier)
    (hJ : ∀ t : Icc a b, J.val t = F.atTime t (f t)) :
    indexIntegral g R δ J.val J.val = dot (deriv f b) (f b) - dot (deriv f a) (f a) := by
  have hd := (jacobi_coordinate_derivatives hC hq F hab hs J D hD hf hJ).1
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  rw [Geo0702.Index.IndexParts.jacobiGreen g hC R hR (by simp) J.val D
    ⟨J.val, jacobi_piecewiseSmooth g hC R hR δ J⟩ hD,
    boundary_pairing g I q hq hab hs D J.val hb, boundary_pairing g I q hq hab hs D J.val ha,
    hd, hd, hJ, hJ, F.orthonormal b (hs hb), F.orthonormal a (hs ha)]

/-- The energy of the unique interpolant is determined by its endpoints
and their coordinates. The off-domain value does not enter the construction. -/
private noncomputable def pieceEnergy (a b : ℝ) (x y : Euclidean n) : ℝ := by
  classical
  exact if h : ∃ (hab : a < b) (hs : Icc a b ⊆ I.carrier),
      PositiveFixedIndex g R (restrictSegmentValue C I q hq hab hs) then
    let hab := h.choose
    let hs := h.choose_spec.choose
    let δp := restrictSegmentValue C I q hq hab hs
    let e := (endpointInterpolation g C hC R hR δp h.choose_spec.choose_spec).2.choose
    let J := e.symm (F.atTime a x, F.atTime b y)
    indexIntegral g R δp J.val J.val
  else 0

include hC hR in
private theorem pieceEnergy_eq (hp : PositiveFixedIndex g R δ)
    (J : jacobiFields δ R) {x y : Euclidean n}
    (hx : J.val (δ).left = F.atTime a x) (hy : J.val (δ).right = F.atTime b y) :
    pieceEnergy hC hR hq F a b x y = indexIntegral g R δ J.val J.val := by
  classical
  unfold pieceEnergy
  rw [dite_eq_left ⟨hab, hs, hp⟩]
  dsimp only
  let e := (endpointInterpolation g C hC R hR δ hp).2.choose
  have he := (endpointInterpolation g C hC R hR δ hp).2.choose_spec J
  rw [hx, hy] at he
  change indexIntegral g R δ (e.symm (F.atTime a x, F.atTime b y)).val _ = _
  rw [← he, e.symm_apply_apply]

open P202.CurveConnectionData P202.JacobiData

include hC hR in
private theorem terminal_unique
    (J D : (δ).Field) (hD : (δ).IsJacobiJet R J D)
    (hJ : J (δ).right = 0) (hDz : D (δ).right = 0) : J = 0 := by
  obtain ⟨L, V, hLV, he⟩ :=
    (Geo0702.jacobiJet_extends g C hC R hR I q hq hab hs J D).mp hD
  have hb := hs (δ).right.property
  obtain ⟨K, _, _, _, hk⟩ := P202.Geometry.JacobiIVP.exists_unique
    S g C hC R hR I q hq b hb 0 0
  have hzero (t : ℝ) (ht : t ∈ I.carrier) :
      HasCovariantDerivativeAt C (fun s => (q s).1) (fun _ => 0) t 0 := by
    simpa only [zero_smul] using
      P202.Geometry.CurveCovariantDerivative.derivative_const_smul C (hLV t ht).1 (0 : ℝ)
  have hzero' : IsJacobiField C R I.carrier q (fun _ => 0) := by
    refine ⟨fun _ => 0, fun t ht => ⟨hzero t ht, ?_⟩⟩
    simpa only [map_zero, LinearMap.zero_apply,
      show -(0 : TangentSpace S (q t).1) = 0 from @neg_zero (TangentSpace S (q t).1) _]
      using hzero t ht
  have hlb : L b = 0 := (he (δ).right).1.trans hJ
  have hvb : V b = 0 := (he (δ).right).2.trans hDz
  have hL := hk L ⟨V, hLV⟩ hlb (hvb ▸ (hLV b hb).1)
  have hK := hk (fun _ => 0) hzero' rfl (hzero b hb)
  funext t
  exact (he t).1.symm.trans ((hL t (hs t.property)).trans (hK t (hs t.property)).symm)

include hC in
private theorem terminal_coordinate
    (J D : (δ).Field) (hD : (δ).IsJacobiJet R J D)
    {l : ℝ} (hal : a ≤ l) (hlb : l < b)
    {f : ℝ → Euclidean n} (hf : HasDerivAt f (deriv f b) b)
    (hJ : ∀ s : Icc l b, J ⟨s, ⟨hal.trans s.property.1, s.property.2⟩⟩ =
      F.atTime s (f s)) :
    D (δ).right = F.atTime b (deriv f b) := by
  let X (V : (δ).Field) (t : ℝ) :=
    (F.atTime (projIcc a b hab.le t).val).symm ((δ).fieldRepresentative V t)
  have hb : b ∈ Icc a b := (δ).right.property
  have hb' := right_mem_Icc.mpr hlb.le
  have hj := ((jacobi_jet_iff g hq hab hs F hC R J D).mp hD b hb).1.mono
    (Icc_subset_Icc_left hal)
  have he : EqOn (X J) f (Icc l b) := by
    intro s hst
    have hh : s ∈ Icc a b := ⟨hal.trans hst.1, hst.2⟩
    change (F.atTime (projIcc a b hab.le s).val).symm (J (projIcc a b hab.le s)) = _
    rw [projIcc_of_mem hab.le hh, hJ ⟨s, hst⟩]
    exact (F.atTime s).symm_apply_apply _
  have hh := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hlb b hb')
    (hj.congr (fun _ hx => (he hx).symm) (he hb').symm) hf.hasDerivWithinAt
  have heq : (F.atTime b).symm (D (δ).right) = deriv f b := by
    change (F.atTime (projIcc a b hab.le b).val).symm
      (D (projIcc a b hab.le b)) = _ at hh
    rw [projIcc_of_mem hab.le hb] at hh
    exact hh
  exact ((F.atTime b).symm_apply_eq).mp heq

private theorem transport_jacobi
    {l r l' r' : ℝ} (hlr : l < r) (hsub : Icc l r ⊆ I.carrier)
    (hlr' : l' < r') (hsub' : Icc l' r' ⊆ I.carrier) (hl : l = l') (hr : r = r')
    (J : jacobiFields (restrictSegmentValue C I q hq hlr hsub) R) :
    ∃ K : jacobiFields (restrictSegmentValue C I q hq hlr' hsub') R,
      (∀ s : Icc l r, J.val s =
        K.val ⟨s, ⟨hl ▸ s.property.1, hr ▸ s.property.2⟩⟩) ∧
      indexIntegral g R (restrictSegmentValue C I q hq hlr hsub) J.val J.val =
        indexIntegral g R (restrictSegmentValue C I q hq hlr' hsub') K.val K.val := by
  subst l'
  subst r'
  exact ⟨J, fun _ => rfl, rfl⟩

end Geometry

set_option maxHeartbeats 3000000 in
theorem movingEndpoint : MovingEndpoint.{u} := by
  classical
  intro n M _ S g C hC R hR I q hq b hb hbI r hr
  have h0I := hbI (left_mem_Icc.mpr hb.le)
  have hbi := hbI (right_mem_Icc.mpr hb.le)
  obtain ⟨a', B', ⟨hb', hB'⟩, hbox⟩ := mem_nhds_iff_exists_Ioo_subset.mp (I.isOpen.mem_nhds hbi)
  let B := (b + B') / 2
  have hB : b < B := by dsimp [B]; linarith
  have hBI : Icc 0 B ⊆ I.carrier :=
    I.ordConnected.out h0I (hbox ⟨hb'.trans hB, by dsimp [B]; linarith⟩)
  let Γ := restrictSegmentValue C I q hq (hb.trans hB) hBI
  obtain ⟨h, hh, hpos⟩ := uniformPositivity g C hC R hR Γ
  obtain ⟨P, hmesh⟩ := shortPartition hr.1 (half_pos hh)
  let k := P.interiorNodes
  let l := lastFixed P
  have hl0 : 0 ≤ l := (lastFixed_mem P).1
  have hlr : l < r := lastFixed_lt P
  have hrB : r < B := hr.2.trans_lt hB
  have hlI (t : ℝ) (hlt : l < t) (htB : t ≤ B) : Icc l t ⊆ I.carrier :=
    (Icc_subset_Icc hl0 htB).trans hBI
  have eqLast : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
  have hshort : r - l ≤ h / 2 := by
    have hend : P.node (Fin.last k).succ = r := eqLast ▸ P.last
    simpa only [l, lastFixed, hend] using hmesh (Fin.last k)
  have hshort' : r - l < h := hshort.trans_lt (half_lt_self hh)
  have hδpos : PositiveFixedIndex g R (restrictSegmentValue C I q hq hlr (hlI r hlr hrB.le)) :=
    hpos hlr (Icc_subset_Icc hl0 hrB.le) hshort'.le
  obtain ⟨F, O₀, hO₀, hr₀, _, W, hW, hInterp⟩ :=
    smoothInterpolation g C hC R hR I q hq hlr (hlI r hlr hrB.le)
      (endpointInterpolation g C hC R hR _ hδpos).1
  let O := O₀ ∩ Ioo l (min B (l + h))
  have hO : IsOpen O := hO₀.inter isOpen_Ioo
  have hrO : r ∈ O := ⟨hr₀, hlr, lt_min hrB (by linarith)⟩
  have hleft (t : ℝ) (ht : t ∈ O) : l < t := ht.2.1
  have htB (t : ℝ) (ht : t ∈ O) : t ≤ B :=
    (lt_min_iff.mp ht.2.2).1.le
  have htpos (t : ℝ) (ht : t ∈ O) : 0 < t := hl0.trans_lt (hleft t ht)
  have hsub (t : ℝ) (ht : t ∈ O) : Icc 0 t ⊆ I.carrier :=
    (Icc_subset_Icc_right (htB t ht)).trans hBI
  have hOI : O ⊆ I.carrier := fun t ht => hsub t ht (right_mem_Icc.mpr (htpos t ht).le)
  have hlI' : l ∈ I.carrier := hBI ⟨hl0, hlr.le.trans hrB.le⟩
  let X := Fin k → Euclidean n
  let γ (t : ℝ) (ht : t ∈ O) := restrictSegmentValue C I q hq (htpos t ht) (hsub t ht)
  let P' (t : ℝ) (ht : t ∈ O) := moveRight P (hleft t ht)
  have hsmall t (ht : t ∈ O) (i : Fin (k + 1)) :
      (P' t ht).node i.succ - (P' t ht).node i.castSucc ≤ h :=
    mesh_move P (hleft t ht) (fun i => (hmesh i).trans (half_le_self hh.le))
      (by have hh' := (lt_min_iff.mp ht.2.2).2; linarith) i
  have hpositive t (ht : t ∈ O) (i : Fin (k + 1)) : PositiveFixedIndex g R (pieceSegment (γ t ht) (P' t ht) i) :=
    hpos (pieceOrder (P' t ht) i)
      (((P' t ht).piece_subset i).trans (Icc_subset_Icc_right (htB t ht))) (hsmall t ht i)
  have H t (ht : t ∈ O) :=
    Geo0702.Index.NodalReduction.nodalReduction g C hC R hR (γ t ht) (P' t ht) (hpositive t ht)
  let coord t (ht : t ∈ O) : X ≃ₗ[ℝ] NodalValues (γ t ht) (P' t ht) :=
    LinearEquiv.piCongrRight (fun i => F.atTime ((P' t ht).node i.succ.castSucc))
  let j t (ht : t ∈ O) : X ≃ₗ[ℝ] brokenJacobi (γ t ht) (P' t ht) R :=
    (coord t ht).trans (H t ht).choose
  have hnod t (ht : t ∈ O) x i :
      (j t ht x).val.val.val (interiorTime (P' t ht) i) =
        F.atTime ((P' t ht).node i.succ.castSucc) (x i) :=
    congrFun ((H t ht).choose_spec.1 (coord t ht x)) i
  let lin t (ht : t ∈ O) := (brokenJacobi (γ t ht) (P' t ht) R).subtype.comp (j t ht).toLinearMap
  let Q (t : ℝ) : LinearMap.BilinForm ℝ X := if ht : t ∈ O then
    (fixedIndexForm g R (γ t ht) ⊤ le_top).compl₁₂ (lin t ht) (lin t ht) else 0
  have hQ t (ht : t ∈ O) x y :
      Q t x y = fixedIndexForm g R (γ t ht) ⊤ le_top (j t ht x).val (j t ht y).val := by
    dsimp only [Q]
    rw [dite_eq_left ht]
    rfl
  have hsymm t (ht : t ∈ O) : (Q t).IsSymm := by
    constructor
    intro x y
    rw [hQ t ht, hQ t ht]
    exact (Geo0702.Index.IndexParts.indexSymmetric g hC R hR (by simp)).2 _ _
  let v (x : X) := nodeData x (Fin.last k).castSucc
  let U (s t : ℝ) (x : X) := W s t (v x, 0)
  have hUs : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × X => U z.1 z.2.1 z.2.2)
      (I.carrier ×ˢ O ×ˢ univ) := by
    have hv : ContDiff ℝ ∞ v := by
      change ContDiff ℝ ∞ (fun x : X => nodeData x (Fin.last k).castSucc)
      simp only [nodeData, Fin.lastCases_castSucc]
      generalize Fin.last k = i
      induction i using Fin.cases with
      | zero => simpa only [Fin.cases_zero] using (contDiff_const (c := (0 : Euclidean n)))
      | succ i => simpa only [Fin.cases_succ] using
          (contDiff_apply ℝ (fun _ : Fin k => Euclidean n) i)
    exact hW.comp (contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((hv.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.prodMk contDiffOn_const)))
      (fun _ hz => ⟨hz.1, hz.2.1.1, mem_univ _⟩)
  have hUxy (x : X) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => U z.1 z.2 x) (I.carrier ×ˢ O) :=
    hUs.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun _ hz => ⟨hz.1, hz.2, mem_univ _⟩)
  let lsub t (ht : t ∈ O) := hlI t (hleft t ht) (htB t ht)
  let LJ (t : ℝ) (ht : t ∈ O) (x : X) :=
    (hInterp t ht.1 (hleft t ht) (lsub t ht) (v x) 0).choose
  have hL t (ht : t ∈ O) (x : X) :=
    (hInterp t ht.1 (hleft t ht) (lsub t ht) (v x) 0).choose_spec
  let J (t : ℝ) (ht : t ∈ O) (x : X) (i : Fin (k + 1)) :
      jacobiFields (pieceSegment (γ t ht) (P' t ht) i) R :=
    ⟨restrictField (γ t ht) (P' t ht) i (j t ht x).val.val.val,
      (mem_broken_iff (P' t ht) R _).mp (j t ht x).property i⟩
  have hva t (ht : t ∈ O) (x : X) (i : Fin (k + 1)) :
      (J t ht x i).val (pieceSegment (γ t ht) (P' t ht) i).left =
        F.atTime ((P' t ht).node i.castSucc) (nodeData x i.castSucc) :=
    all_values hq F (P' t ht) (j t ht x).val x (hnod t ht x) i.castSucc
  have hvb t (ht : t ∈ O) (x : X) (i : Fin (k + 1)) :
      (J t ht x i).val (pieceSegment (γ t ht) (P' t ht) i).right =
        F.atTime ((P' t ht).node i.succ) (nodeData x i.succ) :=
    all_values hq F (P' t ht) (j t ht x).val x (hnod t ht x) i.succ
  have hlast t (ht : t ∈ O) x :
      (∀ s : Icc l t, (j t ht x).val.val.val ⟨s, ⟨hl0.trans s.property.1, s.property.2⟩⟩ =
        F.atTime s (U s t x)) ∧
      indexIntegral g R (pieceSegment (γ t ht) (P' t ht) (Fin.last k))
        (J t ht x (Fin.last k)).val (J t ht x (Fin.last k)).val =
      indexIntegral g R (restrictSegmentValue C I q hq (hleft t ht) (lsub t ht))
        (LJ t ht x).val (LJ t ht x).val := by
    have ha : (P' t ht).node (Fin.last k).castSucc = l := fixed_node P (hleft t ht) _
    have hb' : (P' t ht).node (Fin.last k).succ = t := last_node P (hleft t ht)
    obtain ⟨K, he, hE⟩ := transport_jacobi (g := g) hq (pieceOrder (P' t ht) (Fin.last k))
      (((P' t ht).piece_subset (Fin.last k)).trans (hsub t ht)) (hleft t ht) (lsub t ht)
      ha hb' (J t ht x (Fin.last k))
    have hv₁ := (he (pieceSegment (γ t ht) (P' t ht) (Fin.last k)).left).symm
    have hv₂ := (he (pieceSegment (γ t ht) (P' t ht) (Fin.last k)).right).symm
    have hk : K = LJ t ht x := by
      apply (hL t ht x).2.2.2 K
      · have heq := (hva t ht x (Fin.last k))
        exact (eq_of_heq ((value_heq K.val (Subtype.ext ha.symm)).trans
          ((heq_of_eq hv₁).trans ((heq_of_eq heq).trans
            (value_heq (fun s => F.atTime s (v x)) ha)))))
      · have heq := (hvb t ht x (Fin.last k))
        simp only [nodeData, eqLast, Fin.lastCases_last] at heq
        exact (eq_of_heq ((value_heq K.val (Subtype.ext hb'.symm)).trans
          ((heq_of_eq hv₂).trans ((heq_of_eq heq).trans
            (value_heq (fun s => F.atTime s (0 : Euclidean n)) hb')))))
    subst K
    refine ⟨fun s => ?_, hE⟩
    let w : Icc ((P' t ht).node (Fin.last k).castSucc) ((P' t ht).node (Fin.last k).succ) :=
      ⟨s, ⟨ha.symm ▸ s.property.1, hb'.symm ▸ s.property.2⟩⟩
    exact (he w).trans ((hL t ht x).2.2.1 s)
  have htrace₁ (x : X) t (ht : t ∈ O) : U l t x = v x :=
    (F.atTime l).injective (((hL t ht x).2.2.1
      ⟨l, left_mem_Icc.mpr (hleft t ht).le⟩).symm.trans (hL t ht x).1)
  have htrace₂ (x : X) t (ht : t ∈ O) : U t t x = 0 :=
    (F.atTime t).injective (((hL t ht x).2.2.1
      ⟨t, right_mem_Icc.mpr (hleft t ht).le⟩).symm.trans (hL t ht x).2.1)
  have hode (x : X) t (ht : t ∈ O) :=
    (jacobi_coordinate_derivatives hC hq F (hleft t ht) (lsub t ht) (LJ t ht x)
      (Classical.choose (LJ t ht x).property) (Classical.choose_spec (LJ t ht x).property)
      (f := fun s => U s t x) (slice_smooth (U := fun s t => U s t x) (hUxy x) ht) (hL t ht x).2.2.1).2
  let c (x : X) := ∑ i : Fin k,
    pieceEnergy hC hR hq F (P.node i.castSucc.castSucc) (P.node i.succ.castSucc)
      (nodeData x i.castSucc.castSucc) (nodeData x i.castSucc.succ)
  let E (x : X) (t : ℝ) := -dot (deriv (fun s => U s t x) l) (v x)
  have hdiag (x : X) t (ht : t ∈ O) : Q t x x = c x + E x t := by
    rw [hQ t ht, fixed_split (P' t ht) g R, Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      let a := (P' t ht).node i.castSucc.castSucc
      let b := (P' t ht).node i.castSucc.succ
      have hEa : a = P.node i.castSucc.castSucc := fixed_node P (hleft t ht) _
      have hEb : b = P.node i.succ.castSucc := by
        change (P' t ht).node i.castSucc.succ = _
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, fixed_node]
      rw [← hEa, ← hEb]
      exact (pieceEnergy_eq hC hR hq F (pieceOrder (P' t ht) i.castSucc)
        (((P' t ht).piece_subset i.castSucc).trans (hsub t ht)) (hpositive t ht i.castSucc)
        (J t ht x i.castSucc) (hva t ht x i.castSucc) (hvb t ht x i.castSucc)).symm
    · have hfinal : indexIntegral g R
          (restrictSegmentValue C I q hq (hleft t ht) (lsub t ht))
          (LJ t ht x).val (LJ t ht x).val = E x t := by
        obtain ⟨D, hD⟩ := (LJ t ht x).property
        rw [jacobi_boundary_energy hC hR hq F (hleft t ht) (lsub t ht) _ D hD
          (f := fun s => U s t x) (slice_smooth (U := fun s t => U s t x) (hUxy x) ht)
          (hL t ht x).2.2.1, htrace₁ x t ht, htrace₂ x t ht]
        simp [E, dot]
      exact ((hlast t ht x).2).trans hfinal
  have hdiagSmooth (x : X) : ContDiffOn ℝ ∞ (fun t => Q t x x) O :=
    (contDiffOn_const.add ((dot_smooth (space_deriv_smooth (U := fun s t => U s t x) I.isOpen hO (hUxy x) hlI')
      contDiffOn_const).neg)).congr (hdiag x)
  have hderiv (x : X) t (ht : t ∈ O) :
      HasDerivAt (fun s => Q s x x)
        (-dot (deriv (fun s => U s t x) t) (deriv (fun s => U s t x) t)) t := by
    have hd := boundary_energy_deriv (U := fun s t => U s t x) I.isOpen hO (hUxy x) hlI' hOI
      (fun t ht => ⟨hleft t ht, lsub t ht⟩) (htrace₁ x) (htrace₂ x)
      ((fun _ ht => radial_symmetric g hC R hR F ht)) (hode x) ht
    exact (hd.const_add (c x)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hO.mem_nhds ht) fun s hs => hdiag x s hs)
  refine ⟨h, P, O, F, hh, hO, hrO, hleft, htpos, hsub, j, Q, U, hUs, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine (((hdiagSmooth (x + y)).sub (hdiagSmooth x) |>.sub (hdiagSmooth y)).div_const 2).congr
      (fun t ht => ?_)
    have he := (hsymm t ht).eq x y
    simp only [map_add, LinearMap.add_apply]
    linarith
  · intro t ht
    refine ⟨fun i => ⟨hsmall t ht i, hpositive t ht i⟩, hsymm t ht, fun x y => ?_⟩
    exact ⟨hnod t ht x, (hlast t ht x).1, hQ t ht x y,
      (endpoint_traces (U := fun s t => U s t x) I.isOpen hO (hUxy x) hOI (htrace₁ x) (htrace₂ x) ht).1,
      (endpoint_traces (U := fun s t => U s t x) I.isOpen hO (hUxy x) hOI (htrace₁ x) (htrace₂ x) ht).2,
      hderiv x t ht⟩
  · intro x hx hne
    rw [(hderiv x r hrO).deriv]
    apply neg_lt_zero.mpr
    apply dot_pos
    intro hd0
    let y := (j r hrO x).val
    let Br := fixedIndexForm g R (γ r hrO) ⊤ le_top
    have hker : y ∈ Br.ker := by
      rw [LinearMap.mem_ker]
      ext w
      obtain ⟨⟨z, v⟩, hzw, _⟩ := (H r hrO).choose_spec.2.1 w
      have hze : z = j r hrO ((j r hrO).symm z) := ((j r hrO).apply_symm_apply z).symm
      have hz : Br y z.val = 0 := by
        rw [hze, ← hQ r hrO]
        exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) _
      have hv : Br y v.val = 0 :=
        (H r hrO).choose_spec.2.2.1 (j r hrO x) v
      change Br y w = 0
      rw [← hzw, map_add, hz, hv, add_zero]
    obtain ⟨D, hD⟩ := (Geo0702.Index.IndexRadical.radicalCharacterization
      g C hC R hR (γ r hrO) y).mp hker
    have hd := terminal_coordinate hC hq F (htpos r hrO) (hsub r hrO)
      y.val.val D hD hl0 hlr (f := fun s => U s r x)
      (((slice_smooth (U := fun s t => U s t x) (hUxy x) hrO).contDiffAt (I.isOpen.mem_nhds (hOI hrO))).differentiableAt
        (by simp)).hasDerivAt (hlast r hrO x).1
    have hz := terminal_unique hC hR hq (htpos r hrO) (hsub r hrO)
      y.val.val D hD y.property.2 (by simpa only [hd0, map_zero] using hd)
    apply hne
    apply (j r hrO).injective
    rw [map_zero]
    apply Subtype.ext
    apply Subtype.ext
    exact Subtype.ext hz
  · intro hrb x
    rw [← hrb]
    exact (hderiv x r hrO).hasDerivWithinAt

end Geo0702.Index.EndpointDerivative
