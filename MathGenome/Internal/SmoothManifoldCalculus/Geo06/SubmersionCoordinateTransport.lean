import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SubmersionCoordinateTransport
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundaryTangentFlow
namespace Geo06.SubmersionCoordinateTransport

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData
open Specs.Geo06.SubmersionCoordinateTransport
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily FlowSmoothAt)
open Specs.Geo06.BoundaryTangentFlow (domain_open_smoothType lifespan_flow_lawType
  preserves_boundary_interiorType IsTangentToBoundary FaceTangent)
open Set Filter
open scoped Topology ContDiff

universe u

open private productMapProperty from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

private theorem cube_open {m : ℕ} {B : Type u} [TopologicalSpace B]
    (c : ModelChart m .euclidean B) (r : ℝ) : IsOpen (coordinateCube c r) := by
  have h : IsOpen (⋂ i : Fin m, {y : ModelSpace m .euclidean | |y.val i| < r}) :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt (((continuous_apply i).comp continuous_subtype_val).abs) continuous_const
  convert c.isOpen_inter_preimage h using 1
  ext y
  simp [coordinateCube]

private def euclideanPoint {m : ℕ} (x : Euclidean m) : ModelSpace m .euclidean :=
  ⟨x, mem_univ _⟩

private theorem cube_injective {m : ℕ} {B : Type u} [TopologicalSpace B]
    {c : ModelChart m .euclidean B} {r : ℝ} {x y : B}
    (hx : x ∈ coordinateCube c r) (hy : y ∈ coordinateCube c r)
    (h : (c x).val = (c y).val) : x = y :=
  c.injOn hx.1 hy.1 (Subtype.ext h)

private theorem abs_update {m : ℕ} {i : Fin m} {a t : ℝ} {y : Euclidean m}
    {r : ℝ} (hy : ∀ j, |y j| < r) (ha : |a| < r) (ht : t ∈ uIcc 0 (a - y i)) :
    |((y + t • Pi.single i (1 : ℝ) : Euclidean m) i)| < r := by
  have hi := hy i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [abs_lt] at hi ha ⊢
  rcases le_total (y i) a with h | h
  · rw [uIcc_of_le (sub_nonneg.mpr h)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [uIcc_of_ge (sub_nonpos.mpr h)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- On the cube, a projected trajectory agrees with its affine coordinate segment. -/
private theorem projected_segment {n m : ℕ} {a : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {T : SmoothManifold m .euclidean B}
    {p : E → B} {c : ModelChart m .euclidean B} {hc : c ∈ T.smoothStructure.val}
    {r : ℝ} {VE : TangentBundleStructure S}
    {VB : TangentBundleStructure T}
    {F : Fin m → CurveFamily E} (L : CoordinateLifts p c hc r VE VB F)
    (hTarget : ∀ x : ModelSpace m .euclidean, (∀ j, |x.val j| ≤ r) → x ∈ c.target)
    (q : E) (hq : p q ∈ coordinateCube c r) (i : Fin m) (a₀ : ℝ) (ha : |a₀| < r) :
    let y := (c (p q)).val
    let t := a₀ - y i
    p ((F i).curve q t) ∈ coordinateCube c r ∧
      (c (p ((F i).curve q t))).val = Function.update y i a₀ := by
  classical
  have : T2Space B := T.topologicalManifold.hausdorff
  let γ : ℝ → B := p ∘ (F i).curve q
  let y : Euclidean m := (c (p q)).val
  let t : ℝ := a₀ - y i
  let J : Set ℝ := uIcc 0 t
  let x : ℝ → Euclidean m := fun s => y + s • Pi.single i (1 : ℝ)
  let σ : ℝ → B := fun s => c.symm (euclideanPoint (x s))
  have hγ := L.projects i q
  have hγc : Continuous γ := continuousOn_univ.mp hγ.1
  have hγzero : γ 0 = p q := congrArg p (L.maximal i q).2.1
  have hx : ∀ s ∈ J, ∀ j, |x s j| < r := by
    intro s hs j
    by_cases hij : j = i
    · subst j
      exact abs_update hq.2 ha hs
    · simpa [x, Pi.single_eq_of_ne hij] using hq.2 j
  have hxT : ∀ s ∈ J, euclideanPoint (x s) ∈ c.target :=
    fun s hs => hTarget _ (fun j => le_of_lt (hx s hs j))
  have hσcoord : ∀ s ∈ J, (c (σ s)).val = x s :=
    fun s hs => congrArg Subtype.val (c.right_inv (hxT s hs))
  have hσU : ∀ s ∈ J, σ s ∈ coordinateCube c r := by
    intro s hs
    exact ⟨c.map_target (hxT s hs), fun j => by rw [hσcoord s hs]; exact hx s hs j⟩
  have hxd (s : ℝ) : HasDerivAt x (Pi.single i 1) s := by
    have hd := (hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const
      (Pi.single i (1 : ℝ)))
    rw [one_smul, zero_add] at hd
    exact hd
  have hσc : ContinuousOn σ J :=
    c.symm.continuousOn.comp
      ((continuous_iff_continuousAt.mpr fun s => (hxd s).continuousAt).subtype_mk
        (fun s => (euclideanPoint (x s)).property)).continuousOn hxT
  let V := γ ⁻¹' coordinateCube c r
  have hV : IsOpen V := (cube_open c r).preimage hγc
  let f : ℝ → Euclidean m := fun s => (c (γ s)).val - x s
  have hf (s : ℝ) (hs : s ∈ V) : HasDerivAt f 0 s := by
    have hd := (hγ.2 s (mem_univ _) c hc hs.1).2
    rw [L.coordinateField i (γ s) hs] at hd
    have hd' := hd.sub (hxd s)
    rw [sub_self] at hd'
    exact hd'
  have hOpen : IsOpen (V ∩ f ⁻¹' {0}) :=
    hV.isOpen_inter_preimage_of_deriv_eq_zero
      (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hf s hs).deriv) _
  let K : Set J := {s | γ s.val = σ s.val}
  have hEqK : K = Subtype.val ⁻¹' (V ∩ f ⁻¹' {0}) := by
    apply Set.ext
    intro s
    simp only [K, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_singleton_iff, f, sub_eq_zero]
    constructor
    · intro he
      exact ⟨by change γ s.val ∈ coordinateCube c r; rw [he]; exact hσU _ s.property,
        he ▸ hσcoord _ s.property⟩
    · rintro ⟨hs, he⟩
      exact cube_injective hs (hσU _ s.property) (he.trans (hσcoord _ s.property).symm)
  have hK : IsClopen K :=
    ⟨isClosed_eq hγc.continuousOn.domRestrict hσc.domRestrict,
      hEqK ▸ hOpen.preimage continuous_subtype_val⟩
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_uIcc
  have hK0 : (⟨0, left_mem_uIcc⟩ : J) ∈ K := by
    change γ 0 = σ 0
    rw [hγzero]
    apply cube_injective hq (hσU _ left_mem_uIcc)
    rw [hσcoord _ left_mem_uIcc]
    simp [x, y]
  have hKt : (⟨t, right_mem_uIcc⟩ : J) ∈ K := by
    rw [(isClopen_iff.mp hK).resolve_left (nonempty_iff_ne_empty.mp ⟨_, hK0⟩)]
    exact mem_univ _
  change γ t = σ t at hKt
  change γ t ∈ coordinateCube c r ∧ (c (γ t)).val = Function.update y i a₀
  rw [hKt, hσcoord _ right_mem_uIcc]
  refine ⟨hσU _ right_mem_uIcc, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    simp [x, t]
  · simp [x, Pi.single_eq_of_ne hj, Function.update_of_ne hj]


private theorem transport_congr_times {m : ℕ} {E : Type u} (F : Fin m → CurveFamily E)
    (order : List (Fin m)) (s t : Euclidean m) (h : ∀ i ∈ order, s i = t i) (q : E) :
    transport F order s q = transport F order t q := by
  induction order generalizing q with
  | nil => rfl
  | cons i order ih =>
    simp only [transport, List.foldl_cons]
    rw [h i (by simp)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

private theorem projected_transport {n m : ℕ} {a : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {T : SmoothManifold m .euclidean B}
    {p : E → B} {c : ModelChart m .euclidean B} {hc : c ∈ T.smoothStructure.val}
    {r : ℝ} {VE : TangentBundleStructure S}
    {VB : TangentBundleStructure T}
    {F : Fin m → CurveFamily E} (L : CoordinateLifts p c hc r VE VB F)
    (hTarget : ∀ x : ModelSpace m .euclidean, (∀ j, |x.val j| ≤ r) → x ∈ c.target)
    (order : List (Fin m)) (hOrder : order.Nodup) (x : Euclidean m) (hx : ∀ i, |x i| < r)
    (q : E) (hq : p q ∈ coordinateCube c r) :
    let z := transport F order (x - (c (p q)).val) q
    p z ∈ coordinateCube c r ∧
      ∀ j, (c (p z)).val j = if j ∈ order then x j else (c (p q)).val j := by
  induction order generalizing q with
  | nil => exact ⟨hq, fun _ => rfl⟩
  | cons i order ih =>
    have hni := (List.nodup_cons.mp hOrder).1
    let q' := (F i).curve q (x i - (c (p q)).val i)
    obtain ⟨hq', hcoord⟩ := projected_segment L hTarget q hq i (x i) (hx i)
    change p q' ∈ coordinateCube c r at hq'
    change (c (p q')).val = Function.update (c (p q)).val i (x i) at hcoord
    have heq : transport F order (x - (c (p q)).val) q' =
        transport F order (x - (c (p q')).val) q' := by
      apply transport_congr_times
      intro j hj
      have hji : j ≠ i := fun h => hni (h ▸ hj)
      simp [hcoord, Function.update_of_ne hji]
    change p (transport F order (x - (c (p q)).val) q') ∈ coordinateCube c r ∧
      ∀ j, (c (p (transport F order (x - (c (p q)).val) q'))).val j =
        if j ∈ i :: order then x j else (c (p q)).val j
    rw [heq]
    obtain ⟨hmem, hvalue⟩ := ih (List.nodup_cons.mp hOrder).2 q' hq'
    refine ⟨hmem, fun j => (hvalue j).trans ?_⟩
    by_cases hj : j ∈ order
    · simp [hj]
    · by_cases hji : j = i
      · subst j
        simp [hj, hcoord]
      · simp [hj, hji, hcoord]

private theorem transport_reverse {m : ℕ} {E : Type u} (F : Fin m → CurveFamily E)
    (times : Euclidean m)
    (h : ∀ i q, (F i).curve ((F i).curve q (times i)) (-times i) = q)
    (order : List (Fin m)) (q : E) :
    transport F order.reverse (-times) (transport F order times q) = q := by
  induction order generalizing q with
  | nil => rfl
  | cons i order ih =>
    simp only [transport, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at *
    rw [ih]
    exact h i q

private theorem transport_zero {m : ℕ} {E : Type u} (F : Fin m → CurveFamily E)
    (h : ∀ i q, (F i).curve q 0 = q) (order : List (Fin m)) (q : E) :
    transport F order 0 q = q := by
  induction order generalizing q with
  | nil => rfl
  | cons i order ih =>
    change transport F order 0 ((F i).curve q 0) = q
    rw [h, ih]

private theorem transport_preserves {m : ℕ} {E : Type u} (F : Fin m → CurveFamily E)
    (A : Set E) (h : ∀ i q t, (F i).curve q t ∈ A ↔ q ∈ A)
    (order : List (Fin m)) (times : Euclidean m) (q : E) :
    transport F order times q ∈ A ↔ q ∈ A := by
  induction order generalizing q with
  | nil => rfl
  | cons i order ih =>
    exact (ih ((F i).curve q (times i))).trans (h i q (times i))


private theorem smooth_comp
    {n m d : ℕ} {a b k : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} {R : SmoothManifold d k Q}
    {f : M → N} {g : N → Q} (hf : IsSmoothMap S T f) (hg : IsSmoothMap T R g) :
    IsSmoothMap S R (g ∘ f) :=
  Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 _ _ hf hg

private theorem smooth_into_open
    {n m : ℕ} {a k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m k N}
    {V : Set N} {hV : IsOpen V} {R : SmoothManifold m k V}
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas T.smoothStructure.val V hV))
    (f : M → V) (hf : IsSmoothMap S T (Subtype.val ∘ f)) : IsSmoothMap S R f := by
  intro x
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d, hd, hy⟩ := T.smoothStructure.property.1.1 (f x).val
  let d' := d.subtypeRestr (s := ⟨V, hV⟩) ⟨f x⟩
  have hd' : d' ∈ R.smoothStructure.val := by
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1 V hV)
      ⟨⟨f x⟩, d, hd, rfl⟩
  apply (Geo06.ManifoldMaps.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 R.smoothStructure.property.1 f x).mpr
  refine ⟨(continuousAt_codRestrict_iff (fun y => (f y).property)).mpr (hf x).1,
    e, he, d', hd', hx, ?_, ?_⟩
  · simpa [d'] using hy
  · exact (hf x).2 e he d hd hx hy

/-- Evaluate a jointly smooth flow at a time given by a signed base coordinate. -/
private theorem smooth_coordinate_step
    {n m d : ℕ} {a k : ModelKind} {E B Q : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Q]
    {S : SmoothManifold n a E} {T : SmoothManifold m .euclidean B}
    {D : SmoothManifold d k Q} {F : CurveFamily E} (hF : ∀ z, FlowSmoothAt S F z)
    {c : ModelChart m .euclidean B} (hc : c ∈ T.smoothStructure.val)
    (i : Fin m) (sign : ℝ)
    {f : Q → B} (hf : IsSmoothMap D T f) (hfc : ∀ q, f q ∈ c.source)
    {g : Q → E} (hg : IsSmoothMap D S g) :
    IsSmoothMap D S (fun q => F.curve (g q) (sign * (c (f q)).val i)) := by
  intro q
  let t : Q → ℝ := fun z => sign * (c (f z)).val i
  let pair : Q → ℝ × E := fun z => (t z, g z)
  have ht : ContinuousAt t q :=
    continuousAt_const.mul (((continuous_apply i).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (c.continuousAt (hfc q)))).comp (hf q).1)
  have hp : ContinuousAt pair q := ht.prodMk (hg q).1
  refine ⟨(hF (pair q)).1.comp hp, ?_⟩
  intro e he out hout hqe hqo
  obtain ⟨state, hstate, hqstate⟩ := S.smoothStructure.property.1.1 (g q)
  obtain ⟨U, hU, hqU, A, hA, heA⟩ := (hf q).2 e he c hc hqe (hfc q)
  obtain ⟨V, hV, hqV, G, hG, heG⟩ := (hg q).2 e he state hstate hqe hqstate
  obtain ⟨W, hW, hqW, H, hH, heH⟩ :=
    (hF (pair q)).2 state hstate out hout hqstate hqo
  let K : Euclidean d → ℝ × Euclidean n := fun z => (sign * A z i, G z)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K (U ∩ V) :=
    (contDiffOn_const.mul ((contDiff_apply ℝ (fun _ : Fin m => ℝ) i).comp_contDiffOn (hA.mono inter_subset_left))).prodMk
      (hG.mono inter_subset_right)
  have hk : (fun z : Q => K (e z).val) =ᶠ[𝓝 q]
      (fun z => (t z, (state (g z)).val)) := by
    filter_upwards [heA, heG] with z hzA hzG
    change A (e z).val = (c (f z)).val at hzA
    change G (e z).val = (state (g z)).val at hzG
    simp only [K, t, hzA, hzG]
  have hqK : K (e q).val ∈ W := hk.eq_of_nhds.symm ▸ hqW
  have hS : U ∩ V ∩ K ⁻¹' W ∈ 𝓝 (e q).val := by
    have hUV := (hU.inter hV).mem_nhds ⟨hqU, hqV⟩
    exact inter_mem hUV <|
      ((hK.continuousOn _ ⟨hqU, hqV⟩).continuousAt hUV).preimage_mem_nhds
        (hW.mem_nhds hqK)
  obtain ⟨O, hOS, hO, hqO⟩ := mem_nhds_iff.mp hS
  refine ⟨O, hO, hqO, H ∘ K, hH.comp (hK.mono (fun _ h => (hOS h).1))
    (fun _ h => (hOS h).2), ?_⟩
  exact (hk.fun_comp H).trans (heH.comp_tendsto hp)

private theorem transport_smooth
    {n m d : ℕ} {a k : ModelKind} {E B Q : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Q]
    {S : SmoothManifold n a E} {T : SmoothManifold m .euclidean B}
    {D : SmoothManifold d k Q} {F : Fin m → CurveFamily E}
    (hF : ∀ i z, FlowSmoothAt S (F i) z)
    {c : ModelChart m .euclidean B} (hc : c ∈ T.smoothStructure.val)
    (order : List (Fin m)) (sign : ℝ)
    {f : Q → B} (hf : IsSmoothMap D T f) (hfc : ∀ q, f q ∈ c.source)
    {g : Q → E} (hg : IsSmoothMap D S g) :
    IsSmoothMap D S (fun q => transport F order (sign • (c (f q)).val) (g q)) := by
  induction order generalizing g with
  | nil => exact hg
  | cons i order ih =>
    exact ih (smooth_coordinate_step (hF i) hc i sign hf hfc hg)


/-- Along a two-sided integral curve through a boundary point, its nonnegative
normal coordinate has a local minimum at zero. -/
private theorem tangent_of_family
    {n : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold n a E} {VE : TangentBundleStructure S} {X : SmoothField VE}
    {F : CurveFamily E} (hF : IsMaximalFamily X F) : IsTangentToBoundary X := by
  intro q hq e he hqe
  cases n with
  | zero => trivial
  | succ n =>
    cases a with
    | euclidean => trivial
    | halfSpace =>
      have hZero := (hF q).2.1
      have hface := (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S e he q hqe).mp hq
      have hnormal : (e q).val (Fin.last n) = 0 := hface
      let f : ℝ → ℝ := fun t => (e (F.curve q t)).val (Fin.last n)
      have hMin : IsLocalMin f 0 := by
        apply Eventually.of_forall
        intro t
        change (e (F.curve q 0)).val (Fin.last n) ≤ (e (F.curve q t)).val (Fin.last n)
        rw [hZero, hnormal]
        exact (e (F.curve q t)).property
      have hd := ((hF q).2.2.1.2 0 (hF q).1 e he (by simpa only [hZero] using hqe)).2
      have hcoeff (y : E) (hy : y = q) (hye : y ∈ e.source) :
          VE.fiberCoordinates.equiv e he y hye (X.val y) =
            VE.fiberCoordinates.equiv e he q hqe (X.val q) := by
        subst y
        rfl
      rw [hcoeff _ hZero] at hd
      let ev : Euclidean (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
      exact hMin.hasDerivAt_eq_zero (ev.hasFDerivAt.comp_hasDerivAt 0 hd)

theorem coordinate_transport_conditional
    (hSmooth : domain_open_smoothType.{u})
    (hLaw : lifespan_flow_lawType.{u})
    (hStrata : preserves_boundary_interiorType.{u}) :
    coordinate_transportType.{u} := by
  classical
  intro n m r a k E B _ _ S T p hp _ b A hA c hc hb hc₀ radius hr hTarget VE VB F L
  let U := coordinateCube c radius
  let W := p ⁻¹' U
  have hU : IsOpen U := cube_open c radius
  have hW : IsOpen W := hU.preimage (continuous_iff_continuousAt.mpr fun q => (hp q).1)
  have hbU : b ∈ U := ⟨hb, by simp [hc₀, hr]⟩
  let center : U := ⟨b, hbU⟩
  obtain ⟨U₀, _, hU₀, hUinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U hU
  obtain ⟨W₀, _, hW₀, hWinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S W hW
  obtain ⟨C⟩ := SmoothManifolds.exists_productCoordinates
    (n := m) (m := r) (a := .euclidean) (b := k) (Or.inl rfl)
  obtain ⟨P, _, hP⟩ := SmoothManifolds.exists_product_smoothManifold U₀ A C
  have hProd : ProductMapProperty.{u,u,u} U₀ A P := productMapProperty U₀ A C P hP
  let order := List.finRange m
  have hOrder : order.Nodup := List.nodup_finRange m
  have hFull (i : Fin m) : i ∈ order := List.mem_finRange i
  have hProj (ls : List (Fin m)) (hls : ls.Nodup) (hAll : ∀ i, i ∈ ls)
      (x : U) (q : E) (hq : p q ∈ U) :
      p (transport F ls ((c x.val).val - (c (p q)).val) q) = x.val := by
    obtain ⟨hm, hval⟩ := projected_transport L hTarget ls hls (c x.val).val x.property.2 q hq
    exact cube_injective hm x.property (funext fun i => by simpa [hAll i] using hval i)
  have hForward (z : U × fiber p b) :
      p (transport F order (c z.1.val).val z.2.val) = z.1.val := by
    have hz : p z.2.val = b := z.2.property
    have hzU : p z.2.val ∈ U := by rw [hz]; exact hbU
    simpa only [hz, hc₀, sub_zero] using hProj order hOrder hFull z.1 z.2.val hzU
  have hBackward (q : W) :
      p (transport F order.reverse (-(c (p q.val)).val) q.val) = b := by
    have hv := hProj order.reverse (List.nodup_reverse.mpr hOrder)
      (fun i => List.mem_reverse.mpr (hFull i)) center q.val q.property
    change p (transport F order.reverse ((c b).val - (c (p q.val)).val) q.val) = b at hv
    simpa only [hc₀, zero_sub] using hv
  let f : U × fiber p b → W := fun z =>
    ⟨transport F order (c z.1.val).val z.2.val, by
      change p (transport F order (c z.1.val).val z.2.val) ∈ U
      rw [hForward z]
      exact z.1.property⟩
  let g : W → U × fiber p b := fun q =>
    (⟨p q.val, q.property⟩, ⟨transport F order.reverse (-(c (p q.val)).val) q.val, hBackward q⟩)
  have hTangent (i : Fin m) := tangent_of_family (L.maximal i)
  have hZero (i : Fin m) (q : E) : (F i).curve q 0 = q := (L.maximal i q).2.1
  have hCancel (i : Fin m) (q : E) (s : ℝ) :
      (F i).curve ((F i).curve q s) (-s) = q := by
    have hAll : ∀ t, t ∈ ((F i).interval q).carrier := fun t => by rw [L.complete]; trivial
    simpa only [add_neg_cancel, hZero] using
      (hLaw S VE (L.liftField i) (hTangent i) (F i) (L.maximal i) q s (hAll s)).2
        (-s) (hAll (s + -s))
  have hLeft : Function.LeftInverse g f := by
    intro z
    refine Prod.ext (Subtype.ext (hForward z)) (Subtype.ext ?_)
    change transport F order.reverse (-(c (p (f z).val)).val)
      (transport F order (c z.1.val).val z.2.val) = z.2.val
    rw [show p (f z).val = z.1.val from hForward z]
    exact transport_reverse F _ (fun i q => hCancel i q _) order z.2.val
  have hRight : Function.RightInverse g f := by
    intro q
    apply Subtype.ext
    change transport F order (c (p q.val)).val
      (transport F order.reverse (-(c (p q.val)).val) q.val) = q.val
    simpa only [List.reverse_reverse, neg_neg] using
      transport_reverse F (-(c (p q.val)).val) (fun i z => hCancel i z _)
        order.reverse q.val
  have hFlow (i : Fin m) (z : ℝ × E) : FlowSmoothAt S (F i) z :=
    (hSmooth S VE (L.liftField i) (hTangent i) (F i) (L.maximal i)).2 z
      (by change z.1 ∈ ((F i).interval z.2).carrier; rw [L.complete]; trivial)
  have hp₁ : IsSmoothMap P T (fun z => z.1.val) := smooth_comp hProd.1 hUinc
  obtain ⟨hj, _⟩ := hA.1
  have hp₂ : IsSmoothMap P S (fun z => z.2.val) := smooth_comp hProd.2.1 hj
  have hf : IsSmoothMap P W₀ f := by
    apply smooth_into_open hW₀
    change IsSmoothMap P S (fun z => transport F order (c z.1.val).val z.2.val)
    simpa only [one_smul] using transport_smooth hFlow hc order 1 hp₁
      (fun z => z.1.property.1) hp₂
  have hBase : IsSmoothMap W₀ T (fun q => p q.val) := smooth_comp hWinc hp
  have hg : IsSmoothMap W₀ P g := by
    apply (hProd.2.2 W₀ g).mpr
    refine ⟨smooth_into_open hU₀ (Prod.fst ∘ g) hBase, hA.2 W₀ (Prod.snd ∘ g) ?_⟩
    change IsSmoothMap W₀ S (fun q : W =>
      transport F order.reverse (-(c (p q.val)).val) q.val)
    simpa only [neg_one_smul] using transport_smooth hFlow hc order.reverse (-1) hBase
      (fun q : W => q.property.1) hWinc
  let Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val :=
    ⟨⟨f, g, hLeft, hRight⟩, hf, hg⟩
  refine ⟨U₀, W₀, ⟨hU, hU₀⟩, ⟨hW, hW₀⟩, C, P, hP, hProd, Φ, hForward, ?_,
    fun _ => rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · intro z hz
    change transport F order (c z.1.val).val z.2.val = z.2.val
    rw [hz, hc₀, transport_zero F hZero]
  · intro hBoundary z
    change transport F order (c z.1.val).val z.2.val ∈ intrinsicBoundary S ↔
      z.2 ∈ intrinsicBoundary A
    refine (transport_preserves F (intrinsicBoundary S) ?_ order _ _).trans (hBoundary _).symm
    intro i q t
    exact (hStrata S VE (L.liftField i) (hTangent i) (F i) (L.maximal i) q t
      (by rw [L.complete]; trivial)).1

end Geo06.SubmersionCoordinateTransport

universe v8_closure_c8a87d3897fffffe_u0
theorem _root_.«Geo06».«SubmersionCoordinateTransport».«coordinate_transport» : _root_.«Specs».«Geo06».«SubmersionCoordinateTransport».«coordinate_transportType».{v8_closure_c8a87d3897fffffe_u0} :=
  @_root_.«Geo06».«SubmersionCoordinateTransport».«coordinate_transport_conditional».{v8_closure_c8a87d3897fffffe_u0} (@_root_.«Geo06».«BoundaryTangentFlow».«domain_open_smooth».{v8_closure_c8a87d3897fffffe_u0}) (@_root_.«Geo06».«BoundaryTangentFlow».«lifespan_flow_law».{v8_closure_c8a87d3897fffffe_u0}) (@_root_.«Geo06».«BoundaryTangentFlow».«preserves_boundary_interior».{v8_closure_c8a87d3897fffffe_u0})
