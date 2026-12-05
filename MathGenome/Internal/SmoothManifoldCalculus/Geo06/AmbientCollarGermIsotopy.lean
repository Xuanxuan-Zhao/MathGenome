import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.AmbientCollarGermIsotopy
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ControlledBoundaryEvolution
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothCutoffs
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothProperExhaustion
import Batteries.Tactic.OpenPrivate

namespace Geo06.AmbientCollarGermIsotopy

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.CollarData SmoothManifolds.PartitionData
  SmoothManifolds.ProductData SmoothManifolds.RegularDomainData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.VectorFieldData
open Specs.Geo06.AmbientCollarGermIsotopy Specs.Geo06.ControlledBoundaryEvolution
  Specs.Geo06.MaximalSmoothFlow Specs.Geo06.MaximalIntegralCurves
open Set Filter Topology
open scoped ContDiff

universe u

open private productChart_mem mem_productChart scalar_derivative from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ControlledBoundaryEvolution
open private snocEquiv curve_derivative_changeChart from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks

section Width

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private theorem simultaneous_width (U : Set (CollarSource S × ℝ)) (hU : IsOpen U)
    (hzero : ∀ q : intrinsicBoundary S, ∀ s ∈ Icc (0 : ℝ) 1, ((q, timeZero), s) ∈ U) :
    ∃ ε : intrinsicBoundary S → ℝ, Continuous ε ∧ (∀ q, ε q ∈ Ioo (0 : ℝ) 1) ∧
      (∀ (e : ModelChart n a M), e ∈ S.smoothStructure.val →
        ∀ q : intrinsicBoundary S, q.val ∈ e.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun p : intrinsicBoundary S => Fin.init (collarCoordinates e (p, timeZero)))
          (fun p (_ : Fin 1) => ε p) q) ∧
      ∀ q (t : CollarTime), t.val < ε q → ∀ s ∈ Icc (0 : ℝ) 1, ((q, t), s) ∈ U := by
  cases n with
  | zero =>
    have noPoint (q : intrinsicBoundary S) : False := by
      have h := q.property
      exact (congrArg (fun b : Set M => q.val ∈ b)
        (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S)).mp h
    exact ⟨fun _ => 1 / 2, continuous_const, fun q => (noPoint q).elim,
      fun _ _ q => (noPoint q).elim, fun q => (noPoint q).elim⟩
  | succ n =>
    let K : Set (CollarSource S) := {x | ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ U}
    have hK : IsOpen K := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have hsub : {x} ×ˢ Icc (0 : ℝ) 1 ⊆ U := by
        rintro ⟨y, s⟩ ⟨hy, hs⟩
        obtain rfl : y = x := hy
        exact hx s hs
      obtain ⟨L, J, hL, _, hxL, hsJ, hLJ⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hU hsub
      apply Filter.mem_of_superset (hL.mem_nhds (hxL rfl))
      exact fun y hy s hs => hLJ ⟨hy, hsJ hs⟩
    let clip (t : ℝ) : CollarTime := ⟨max 0 (min t (1 / 2)),
      le_max_left _ _, max_lt_iff.mpr ⟨zero_lt_one, (min_le_right _ _).trans_lt (by norm_num)⟩⟩
    have hclip : Continuous clip :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    have hclip_id (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) : (clip t).val = t := by
      change max 0 (min t (1 / 2)) = t
      rw [min_eq_left ht', max_eq_right ht]
    let W : Set (intrinsicBoundary S × ℝ) :=
      (fun x => (x.1, clip x.2)) ⁻¹' K ∩ Prod.snd ⁻¹' Iio (1 / 2)
    have hW : IsOpen W := (hK.preimage (continuous_fst.prodMk (hclip.comp continuous_snd))).inter
      (isOpen_Iio.preimage continuous_snd)
    have hz (q : intrinsicBoundary S) : (q, 0) ∈ W := by
      have h : clip 0 = timeZero := Subtype.ext (hclip_id 0 le_rfl (by norm_num))
      refine ⟨?_, by norm_num⟩
      change (q, clip 0) ∈ K
      rw [h]
      exact hzero q
    obtain ⟨R, _, hface⟩ := SmoothManifolds.exists_boundary_smoothManifold S
    obtain ⟨ε, hε, hpos, hεW⟩ := SmoothManifolds.Collars.exists_smooth_width R W
      (fun q => mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hz q)))
    have hbound (q : intrinsicBoundary S) : ε q ≤ 1 / 2 := by
      by_contra! h
      have h' := hεW (show (q, (1 / 2 : ℝ)) ∈ SmoothManifolds.Collars.variableWidthSet ε from
        ⟨by norm_num, h⟩)
      exact lt_irrefl (1 / 2 : ℝ) h'.2
    refine ⟨ε, continuous_iff_continuousAt.mpr (fun q =>
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hε q)).1),
      fun q => ⟨hpos q, (hbound q).trans_lt (by norm_num)⟩, ?_, ?_⟩
    · intro e he q hq
      obtain ⟨b, hb, hbe⟩ := hface e he ⟨⟨q, hq⟩⟩
      have hqb : q ∈ b.source := by rw [hbe.1]; exact hq
      have hcoord (y : intrinsicBoundary S) (hy : y ∈ b.source) :
          Fin.init (collarCoordinates e (y, timeZero)) = (b y).val := by
        rw [collarCoordinates, Fin.init_snoc]
        funext i
        exact (hbe.2.2 y hy i).symm
      obtain ⟨O, hO, hqO, G, hG, hrep⟩ := (hε q).2 b hb hqb
      refine ⟨O, hO, by change Fin.init (collarCoordinates e (q, timeZero)) ∈ O; rwa [hcoord q hqb], G, hG, ?_⟩
      filter_upwards [b.open_source.mem_nhds hqb, hrep] with y hy hyG
      simpa only [hcoord y hy] using hyG
    · intro q t ht s hs
      have h := hεW (show (q, t.val) ∈ SmoothManifolds.Collars.variableWidthSet ε from
        ⟨t.property.1, ht⟩)
      have hct : clip t.val = t := Subtype.ext
        (hclip_id t.val t.property.1 (ht.le.trans (hbound q)))
      have hk : (q, clip t.val) ∈ K := h.1
      rw [hct] at hk
      exact hk s hs

end Width

section Tracks

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}
  {A : Set (CollarSource S × ℝ)} {V : Set (M × ℝ)} (H : A ≃ₜ V)

private noncomputable def trackLine (x : CollarSource S) (p : M × ℝ) (s : ℝ) : M × ℝ := by
  classical
  exact if hs : (x, s) ∈ A then (H ⟨(x, s), hs⟩).val else p

private theorem trackLine_continuousAt (hA : IsOpen A) (x : CollarSource S) (p : M × ℝ)
    {s : ℝ} (hs : (x, s) ∈ A) : ContinuousAt (trackLine H x p) s := by
  let j : ℝ → CollarSource S × ℝ := fun r => (x, r)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  let T := j ⁻¹' A
  let k : T → A := fun r => ⟨j r.val, r.property⟩
  let r : T := ⟨s, hs⟩
  have hk : Continuous k := (hj.comp continuous_subtype_val).subtype_mk _
  have ht := (hA.preimage hj).isOpenEmbedding_subtypeVal.map_nhds_eq r
  change Tendsto (trackLine H x p) (𝓝 r.val) (𝓝 (trackLine H x p r.val))
  rw [← ht, tendsto_map'_iff]
  have heq : (fun u : T => trackLine H x p u.val) = fun u => (H (k u)).val := by
    funext u
    simp [trackLine, k, j, show (x, u.val) ∈ A from u.property]
  rw [show trackLine H x p ∘ Subtype.val = _ from heq, congrFun heq r]
  exact (continuous_subtype_val.comp (H.continuous.comp hk)).continuousAt

private theorem trackLine_chart_deriv (hA : IsOpen A)
    {e d : ModelChart n a M} {x : A}
    {U : Set (Euclidean (n - 1 + 1 + 1))}
    {G : Euclidean (n - 1 + 1 + 1) → Euclidean n}
    (hU : IsOpen U) (hxU : Fin.snoc (collarCoordinates e x.val.1) x.val.2 ∈ U)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hrep : (fun y : A => G (Fin.snoc (collarCoordinates e y.val.1) y.val.2)) =ᶠ[𝓝 x]
      fun y => (d (H y).val.1).val) (p : M × ℝ) :
    HasDerivAt (fun r => (d (trackLine H x.val.1 p r).1).val)
      (fderiv ℝ G (Fin.snoc (collarCoordinates e x.val.1) x.val.2)
        (snocEquiv (n - 1 + 1) (0, 1))) x.val.2 := by
  let j : ℝ → CollarSource S × ℝ := fun r => (x.val.1, r)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  let T := j ⁻¹' A
  let k : T → A := fun r => ⟨j r.val, r.property⟩
  have hk : Continuous k := (hj.comp continuous_subtype_val).subtype_mk _
  let r : T := ⟨x.val.2, x.property⟩
  have hs : IsOpen T := hA.preimage hj
  have hev : (fun u : ℝ => G (Fin.snoc (collarCoordinates e x.val.1) u)) =ᶠ[𝓝 x.val.2]
      fun u => (d (trackLine H x.val.1 p u).1).val := by
    change _ =ᶠ[𝓝 r.val] _
    rw [← hs.isOpenEmbedding_subtypeVal.map_nhds_eq r]
    change (fun u : T => G (Fin.snoc (collarCoordinates e x.val.1) u.val)) =ᶠ[𝓝 r]
      (fun u : T => (d (trackLine H x.val.1 p u.val).1).val)
    have hr : k r = x := Subtype.ext (Prod.eta _)
    have hrep' := hrep.comp_tendsto (show Tendsto k (𝓝 r) (𝓝 x) from hr ▸ hk.continuousAt)
    filter_upwards [hrep'] with u hu
    simpa [k, j, trackLine, show (x.val.1, u.val) ∈ A from u.property]
      using hu
  have hline := (snocEquiv (n - 1 + 1)).hasFDerivAt.comp_hasDerivAt x.val.2
    ((hasDerivAt_const x.val.2 (collarCoordinates e x.val.1)).prodMk (hasDerivAt_id x.val.2))
  have h := ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt x.val.2 hline
  exact h.congr_of_eventuallyEq hev.symm

private theorem collarInput_continuousAt (e : ModelChart n a M) (x : A)
    (hx : x.val.1.1.val ∈ e.source) :
    ContinuousAt (fun y : A => (Fin.snoc (collarCoordinates e y.val.1) y.val.2 :
      Euclidean (n - 1 + 1 + 1))) x := by
  have hq : Continuous (fun y : A => y.val.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have ht : Continuous (fun y : A => y.val.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  have hs : Continuous (fun y : A => y.val.2) := continuous_snd.comp continuous_subtype_val
  have he : ContinuousAt (fun y : A => (e y.val.1.1.val).val) x :=
    continuous_subtype_val.continuousAt.comp
      ((e.continuousAt hx).comp (f := fun y : A => y.val.1.1.val) hq.continuousAt)
  exact (snocEquiv (n - 1 + 1)).continuous.continuousAt.comp
    (((snocEquiv (n - 1)).continuous.continuousAt.comp
      ((continuousAt_pi.mpr (fun i : Fin (n - 1) =>
        (continuous_apply ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).continuousAt.comp he)).prodMk
          ht.continuousAt)).prodMk hs.continuousAt)

private theorem trackLine_at (x : A) (p : M × ℝ) :
    trackLine H x.val.1 p x.val.2 = (H x).val := by
  classical
  simp only [trackLine, dite_eq_left x.property]

private theorem trackLine_time (hA : IsOpen A)
    (hparam : ∀ x : A, (H x).val.2 = x.val.2) (x : A) (p : M × ℝ) :
    HasDerivAt (fun r => (trackLine H x.val.1 p r).2) 1 x.val.2 := by
  apply (hasDerivAt_id x.val.2).congr_of_eventuallyEq
  have h : ∀ᶠ r in 𝓝 x.val.2, (x.val.1, r) ∈ A :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (hA.mem_nhds x.property)
  filter_upwards [h] with r hr
  simpa only [trackLine, dite_eq_left hr, id_eq] using hparam ⟨(x.val.1, r), hr⟩

private def IsTrackVelocity (B : TangentBundleStructure S)
    (W : (z : V) → TangentSpace S z.val.1) : Prop :=
  ∀ (x : A) (p : M × ℝ) (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val)
    (hx : (H x).val.1 ∈ d.source),
      HasDerivAt (fun r => (d (trackLine H x.val.1 p r).1).val)
        (B.fiberCoordinates.equiv d hd (H x).val.1 hx (W (H x))) x.val.2

variable (B : TangentBundleStructure S) (hA : IsOpen A)

private theorem track_derivative_change_chart {γ : ℝ → M} {s : ℝ} {y : M}
    (hγ : ContinuousAt γ s) (hy : γ s = y)
    {c d : ModelChart n a M} (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hyc : y ∈ c.source) (hyd : y ∈ d.source) (v : TangentSpace S y)
    (h : HasDerivAt (fun r => (c (γ r)).val) (B.fiberCoordinates.equiv c hc y hyc v) s) :
    HasDerivAt (fun r => (d (γ r)).val) (B.fiberCoordinates.equiv d hd y hyd v) s := by
  subst y
  exact (curve_derivative_changeChart B hγ.continuousWithinAt (mem_univ _)
    hc hd hyc hyd v h.hasDerivWithinAt).hasDerivAt univ_mem

include hA in
private theorem track_velocity_exists
    (hf : ∀ (e d : ModelChart n a M),
      e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ x : A, x.val.1.1.val ∈ e.source → (H x).val.1 ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun y : A => Fin.snoc (collarCoordinates e y.val.1) y.val.2)
          (fun y : A => Fin.snoc (d (H y).val.1).val (H y).val.2) x) :
    ∃ W : (z : V) → TangentSpace S z.val.1, IsTrackVelocity H B W := by
  classical
  have hex (x : A) : ∃ v : TangentSpace S (H x).val.1,
      ∀ (p : M × ℝ) (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val)
        (hx : (H x).val.1 ∈ d.source),
        HasDerivAt (fun r => (d (trackLine H x.val.1 p r).1).val)
          (B.fiberCoordinates.equiv d hd (H x).val.1 hx v) x.val.2 := by
    obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 x.val.1.1.val
    obtain ⟨c, hc, hxc⟩ := S.smoothStructure.property.1.1 (H x).val.1
    obtain ⟨U, hU, hxU, G, hG, hrep⟩ := hf e c he hc x hxe hxc
    let g : Euclidean (n - 1 + 1 + 1) → Euclidean n := fun u => Fin.init (G u)
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U :=
      contDiffOn_pi.mpr (fun i => (contDiffOn_pi.mp hG) i.castSucc)
    have hgre : (fun y : A => g (Fin.snoc (collarCoordinates e y.val.1) y.val.2)) =ᶠ[𝓝 x]
        fun y => (c (H y).val.1).val := by
      filter_upwards [hrep] with y hy
      rw [show g _ = Fin.init (G (Fin.snoc (collarCoordinates e y.val.1) y.val.2)) from rfl,
        hy, Fin.init_snoc]
    let C := B.fiberCoordinates.equiv c hc (H x).val.1 hxc
    refine ⟨C.symm (fderiv ℝ g (Fin.snoc (collarCoordinates e x.val.1) x.val.2)
      (snocEquiv (n - 1 + 1) (0, 1))), ?_⟩
    intro p d hd hx
    have hvel := trackLine_chart_deriv H hA hU hxU hg hgre p
    let γ (r : ℝ) := (trackLine H x.val.1 p r).1
    have hcont : ContinuousAt γ x.val.2 :=
      continuous_fst.continuousAt.comp (trackLine_continuousAt H hA x.val.1 p x.property)
    refine track_derivative_change_chart B hcont (congrArg Prod.fst (trackLine_at H x p))
      hc hd hxc hx _ ?_
    change HasDerivAt (fun r => (c (trackLine H x.val.1 p r).1).val) (C (C.symm _)) x.val.2
    rwa [LinearEquiv.apply_symm_apply]
  choose v hv using hex
  let W := Equiv.piCongrLeft (fun z : V => TangentSpace S z.val.1) H.toEquiv v
  refine ⟨W, ?_⟩
  intro x p d hd hx
  have hw : W (H x) = v x := Equiv.piCongrLeft_apply_apply (fun z : V => TangentSpace S z.val.1) H.toEquiv v x
  rw [hw]
  exact hv x p d hd hx

include hA in
private theorem track_coefficient (W : (z : V) → TangentSpace S z.val.1)
    (hW : IsTrackVelocity H B W)
    (hf : ∀ (e d : ModelChart n a M),
      e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ x : A, x.val.1.1.val ∈ e.source → (H x).val.1 ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun y : A => Fin.snoc (collarCoordinates e y.val.1) y.val.2)
          (fun y : A => Fin.snoc (d (H y).val.1).val (H y).val.2) x)
    (hi : ∀ (d e : ModelChart n a M),
      d ∈ S.smoothStructure.val → e ∈ S.smoothStructure.val →
      ∀ z : V, z.val.1 ∈ d.source → (H.symm z).val.1.1.val ∈ e.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun y : V => Fin.snoc (d y.val.1).val y.val.2)
          (fun y : V => Fin.snoc (collarCoordinates e (H.symm y).val.1) (H.symm y).val.2) z)
    (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val)
    (z : V) (hz : z.val.1 ∈ d.source) :
    LocalCoordinateExtension (⊤ : ℕ∞)
      (fun y : V => Fin.snoc (d y.val.1).val y.val.2)
      (fun y : V => Geo06.TangentBundleStructure.chartFiber B d hd ⟨y.val.1, W y⟩) z := by
  let x := H.symm z
  have hxH : H x = z := H.apply_symm_apply z
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x.val.1.1.val
  obtain ⟨U, hU, hxU, G, hG, hrep⟩ := hf e d he hd x hx (hxH ▸ hz)
  let input (y : A) : Euclidean (n - 1 + 1 + 1) := Fin.snoc (collarCoordinates e y.val.1) y.val.2
  let g : Euclidean (n - 1 + 1 + 1) → Euclidean n := fun u => Fin.init (G u)
  let K : Euclidean (n - 1 + 1 + 1) → Euclidean n :=
    fun u => fderiv ℝ g u (snocEquiv (n - 1 + 1) (0, 1))
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U :=
    contDiffOn_pi.mpr (fun i => (contDiffOn_pi.mp hG) i.castSucc)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg).2.clm_apply contDiffOn_const
  have hgre : (fun y : A => g (input y)) =ᶠ[𝓝 x] fun y => (d (H y).val.1).val := by
    exact (hrep.fun_comp Fin.init).trans (Eventually.of_forall (fun _ => Fin.init_snoc _ _))
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hgre
  have hout : Continuous (fun y : A => (H y).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp H.continuous)
  have hformula : ∀ᶠ y in 𝓝 x,
      K (input y) = Geo06.TangentBundleStructure.chartFiber B d hd ⟨(H y).val.1, W (H y)⟩ := by
    have hxD : (H x).val.1 ∈ d.source := by rw [hxH]; exact hz
    filter_upwards [(collarInput_continuousAt e x hx).eventually (hU.mem_nhds hxU),
      hout.continuousAt.eventually (d.open_source.mem_nhds hxD), hO.mem_nhds hxO] with y hyU hyd hyO
    have hgy : (fun w : A => g (input w)) =ᶠ[𝓝 y] fun w => (d (H w).val.1).val :=
      mem_of_superset (hO.mem_nhds hyO) hOsub
    have hderiv := trackLine_chart_deriv H hA hU hyU hg hgy (H y).val
    rw [Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨(H y).val.1, W (H y)⟩ hyd]
    exact hderiv.unique (hW y (H y).val d hd hyd)
  have hcomp : LocalCoordinateExtension (⊤ : ℕ∞)
      (fun y : V => input (H.symm y))
      (fun y : V => Geo06.TangentBundleStructure.chartFiber B d hd ⟨y.val.1, W y⟩) z := by
    refine ⟨U, hU, hxU, K, hK, ?_⟩
    filter_upwards [H.symm.continuous.continuousAt.eventually hformula] with y hy
    exact hy.trans (congrArg (fun w : V =>
      Geo06.TangentBundleStructure.chartFiber B d hd ⟨w.val.1, W w⟩) (H.apply_symm_apply y))
  exact SmoothManifolds.LocalCoordinateExtension.comp hcomp (hi d e hd he z hz hx)

private theorem extension_continuousAt {Q : Type*} [TopologicalSpace Q]
    {k m : ℕ} {i : Q → Euclidean k} {g : Q → Euclidean m} {z : Q}
    (h : LocalCoordinateExtension (⊤ : ℕ∞) i g z) (hi : ContinuousAt i z) :
    ContinuousAt g z := by
  obtain ⟨U, hU, hz, G, hG, hrep⟩ := h
  exact ((hG.continuousOn.continuousAt (hU.mem_nhds hz)).comp hi).congr_of_eventuallyEq hrep.symm

private theorem snocCoords_continuousAt (d : ModelChart n a M) (z : V)
    (hz : z.val.1 ∈ d.source) :
    ContinuousAt (fun w : V => (Fin.snoc (d w.val.1).val w.val.2 : Euclidean (n + 1))) z :=
  (snocEquiv n).continuous.continuousAt.comp
    ((continuous_subtype_val.continuousAt.comp ((d.continuousAt hz).comp (f := fun w : V => w.val.1)
      (continuous_fst.comp continuous_subtype_val).continuousAt)).prodMk
        (continuous_snd.comp continuous_subtype_val).continuousAt)

include hA in
private theorem track_velocity_zero
    {W : (z : V) → TangentSpace S z.val.1} (hW : IsTrackVelocity H B W)
    (hzero : ∀ (q : intrinsicBoundary S) (s : ℝ) (hs : ((q, timeZero), s) ∈ A),
      (H ⟨((q, timeZero), s), hs⟩).val = (q.val, s))
    (q : intrinsicBoundary S) (s : ℝ) (hs : ((q, timeZero), s) ∈ A) :
    W (H ⟨((q, timeZero), s), hs⟩) = 0 := by
  let x : A := ⟨((q, timeZero), s), hs⟩
  obtain ⟨d, hd, hx⟩ := S.smoothStructure.property.1.1 (H x).val.1
  apply (B.fiberCoordinates.equiv d hd (H x).val.1 hx).injective
  rw [map_zero]
  have hc : HasDerivAt (fun r => (d (trackLine H (q, timeZero) (q.val, s) r).1).val) 0 s := by
    apply (hasDerivAt_const s (d q.val).val).congr_of_eventuallyEq
    have he : ∀ᶠ r in 𝓝 s, ((q, timeZero), r) ∈ A :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hA.mem_nhds hs)
    filter_upwards [he] with r hr
    simp only [trackLine, dite_eq_left hr, hzero q r hr]
  exact (hW x (q.val, s) d hd hx).unique hc

private theorem evaluation_from_derivative {γ : ℝ → M} {s : ℝ} {p : M}
    (hy : γ s = p) (hγ : ContinuousAt γ s) (d : ModelChart n a M)
    (hd : d ∈ S.smoothStructure.val) (hp : p ∈ d.source)
    (v : TangentSpace S p)
    (hvel : HasDerivAt (fun r => (d (γ r)).val) (B.fiberCoordinates.equiv d hd p hp v) s)
    {f : M → ℝ} (hf : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f p) :
    HasDerivAt (fun r => f (γ r)) (v.val (scalarGerm hf)) s := by
  subst p
  exact scalar_derivative B hγ d hd hp v hvel hf

include hA in
private theorem continuous_exhaustion_evaluation {W : (z : V) → TangentSpace S z.val.1}
    (hW : IsTrackVelocity H B W)
    (hc : ∀ (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val) (z : V),
      z.val.1 ∈ d.source →
      ContinuousAt (fun y : V => Geo06.TangentBundleStructure.chartFiber B d hd ⟨y.val.1, W y⟩) z)
    {f : M → ℝ} (hf : ScalarSmooth S.smoothStructure.val f) :
    Continuous (fun z : V => (W z).val (scalarGerm (hf z.val.1))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨d, hd, hz⟩ := S.smoothStructure.property.1.1 z.val.1
  obtain ⟨U, hU, hxU, G, hG, hrep⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hf z.val.1)).2 d hd hz
  obtain ⟨O, hOsub, hO, hzO⟩ := mem_nhds_iff.mp hrep
  have hp : Continuous (fun y : V => y.val.1) := continuous_fst.comp continuous_subtype_val
  have hdp : ContinuousAt (fun y : V => (d y.val.1).val) z :=
    continuous_subtype_val.continuousAt.comp
      ((d.continuousAt hz).comp (f := fun y : V => y.val.1) hp.continuousAt)
  have hD := (((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hG).2.continuousOn
    |>.continuousAt (hU.mem_nhds hxU)).comp (f := fun y : V => (d y.val.1).val) hdp
  have hcont := hD.clm_apply (hc d hd z hz)
  apply hcont.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (d.open_source.mem_nhds hz),
    hdp.eventually (hU.mem_nhds hxU), hp.continuousAt.eventually (hO.mem_nhds hzO)] with y hy hyU hyO
  let x := H.symm y
  have hxy : H x = y := H.apply_symm_apply y
  let γ := Prod.fst ∘ trackLine H x.val.1 y.val
  have hγ := continuous_fst.continuousAt.comp (trackLine_continuousAt H hA x.val.1 y.val x.property)
  have hpoint : γ x.val.2 = y.val.1 := (congrArg Prod.fst (trackLine_at H x y.val)).trans
    (congrArg (fun w : V => w.val.1) hxy)
  have htransport (w : V) (hw : w = H x) (hwD : w.val.1 ∈ d.source) :
      HasDerivAt (fun r => (d (γ r)).val)
        (B.fiberCoordinates.equiv d hd w.val.1 hwD (W w)) x.val.2 := by
    subst w
    exact hW x y.val d hd hwD
  have hvel' := htransport y hxy.symm hy
  have ha := evaluation_from_derivative B hpoint hγ d hd hy (W y) hvel' (hf y.val.1)
  have hG' : HasFDerivAt G (fderiv ℝ G (d y.val.1).val) (d (γ x.val.2)).val := by
    rw [hpoint]
    exact ((hG.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
  have hb := hG'.comp_hasDerivAt x.val.2 hvel'
  have he : (fun w => G (d w).val) =ᶠ[𝓝 y.val.1] f :=
    mem_of_superset (hO.mem_nhds hyO) hOsub
  have hγ' : Tendsto γ (𝓝 x.val.2) (𝓝 y.val.1) := hpoint ▸ hγ
  rw [Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨y.val.1, W y⟩ hy]
  exact ha.unique (hb.congr_of_eventuallyEq (he.comp_tendsto hγ').symm)

end Tracks

section GlobalField

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {V : Set (M × ℝ)}
  (P : EvolutionProduct S) (B : TangentBundleStructure S)

open private product_maps from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ControlledBoundaryEvolution

private noncomputable def cutField (χ : M × ℝ → ℝ) (W : (z : V) → TangentSpace S z.val.1)
    (s : ℝ) (p : M) : TangentSpace S p := by
  classical
  exact if h : (p, s) ∈ V then χ (p, s) • W ⟨(p, s), h⟩ else 0

private theorem cutField_smooth (hV : IsOpen V) {χ : M × ℝ → ℝ}
    (hχ : ScalarSmooth P.manifold.smoothStructure.val χ) (hsupp : sectionSupport χ ⊆ V)
    (W : (z : V) → TangentSpace S z.val.1)
    (hc : ∀ (d : ModelChart n a M) (hd : d ∈ S.smoothStructure.val) (z : V),
      z.val.1 ∈ d.source →
      LocalCoordinateExtension (⊤ : ℕ∞)
        (fun y : V => Fin.snoc (d y.val.1).val y.val.2)
        (fun y : V => Geo06.TangentBundleStructure.chartFiber B d hd ⟨y.val.1, W y⟩) z) :
    IsSmoothTimeField P B (cutField χ W) := by
  classical
  intro z
  obtain ⟨d, hd, hz⟩ := S.smoothStructure.property.1.1 z.1
  let E := productChart P.coordinates d realChart
  let w (y : M × ℝ) := Geo06.TangentBundleStructure.chartFiber B d hd
    ⟨y.1, cutField χ W y.2 y.1⟩
  have he : z ∈ E.source := mem_productChart P d hz
  have hE : E ∈ P.manifold.smoothStructure.val := productChart_mem P d hd
  have hw : LocalCoordinateExtension (⊤ : ℕ∞) (fun y : M × ℝ => (E y).val) w z := by
    by_cases hzV : z ∈ V
    · let b : V := ⟨z, hzV⟩
      obtain ⟨U, hU, hzU, K, hK, hKrep⟩ := hc d hd b hz
      obtain ⟨O, hO, hzO, G, hG, hGrep⟩ :=
        ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hχ z)).2 E hE he
      let L (x : Euclidean (n + 1)) := (P.coordinates.linearEquiv.symm x)
      let J (x : Euclidean (n + 1)) : Euclidean (n + 1) := Fin.snoc (L x).1 ((L x).2 0)
      have hL : ContDiff ℝ (⊤ : ℕ∞) L := P.coordinates.linearEquiv.symm.contDiff
      have hJ : ContDiff ℝ (⊤ : ℕ∞) J := (snocEquiv n).contDiff.comp
        (hL.fst.prodMk ((contDiff_pi.mp hL.snd) 0))
      have hJE (y : M × ℝ) : J (E y).val = Fin.snoc (d y.1).val y.2 := by
        unfold J L E
        rw [SmoothManifolds.productChart_val, ContinuousLinearEquiv.symm_apply_apply]
        rfl
      have hloc : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => G v • K (J v)) (O ∩ J ⁻¹' U) :=
        (hG.mono inter_subset_left).smul
          (hK.comp hJ.contDiffOn (fun _ hv => hv.2))
      refine ⟨O ∩ J ⁻¹' U, hO.inter (hU.preimage hJ.continuous), ⟨hzO, ?_⟩, _, hloc, ?_⟩
      · change J (E z).val ∈ U
        rwa [hJE]
      · rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq b]
        change (fun y : V => G (E y.val).val • K (J (E y.val).val)) =ᶠ[𝓝 b]
          fun y : V => w y.val
        filter_upwards [hKrep, continuous_subtype_val.continuousAt.eventually hGrep,
          (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
            (d.open_source.mem_nhds hz)] with y hyK hyG hyd
        have hyK' := hyK
        change K (Fin.snoc (d y.val.1).val y.val.2) = _ at hyK'
        change G (E y.val).val = χ y.val at hyG
        rw [hJE, hyK', hyG]
        change _ = Geo06.TangentBundleStructure.chartFiber B d hd
          ⟨y.val.1, cutField χ W y.val.2 y.val.1⟩
        rw [Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨y.val.1, W y⟩ hyd,
          Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨y.val.1, cutField χ W y.val.2 y.val.1⟩ hyd]
        have hy : (y.val.1, y.val.2) ∈ V := y.property
        simp only [cutField, dite_eq_left hy, map_smul]
    · have hzout : z ∈ (sectionSupport χ)ᶜ := fun hz' => hzV (hsupp hz')
      have hnear := isClosed_closure.isOpen_compl.mem_nhds hzout
      refine ⟨univ, isOpen_univ, mem_univ _, fun _ => 0, contDiffOn_const, ?_⟩
      filter_upwards [hnear, continuous_fst.continuousAt.eventually
        (d.open_source.mem_nhds hz)] with y hy hyd
      have hyχ : χ y = 0 := by
        by_contra h
        exact hy (subset_closure h)
      change 0 = Geo06.TangentBundleStructure.chartFiber B d hd ⟨y.1, cutField χ W y.2 y.1⟩
      rw [Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨y.1, cutField χ W y.2 y.1⟩ hyd]
      by_cases hyv : (y.1, y.2) ∈ V
      · simp only [cutField, dite_eq_left hyv, hyχ, zero_smul, map_zero]
      · simp only [cutField, dite_eq_right hyv, map_zero]
  have hw' : ManifoldContDiffToEuclideanAt (⊤ : ℕ∞) P.manifold.smoothStructure.val w z := by
    refine ⟨extension_continuousAt hw
      (continuous_subtype_val.continuousAt.comp (E.continuousAt he)), ?_⟩
    intro e he' hze
    exact SmoothManifolds.LocalCoordinateExtension.comp hw
      (SmoothManifolds.chartContDiffAt_of_compatible
        (P.manifold.smoothStructure.property.1.2 e he' E hE) hze he)
  apply Geo06.TangentBundleStructure.lift_smoothAt_of_coeff S B P.manifold
    (fun y => ⟨y.1, cutField χ W y.2 y.1⟩) z d hd hz w ((product_maps P).1 z) hw'
  filter_upwards [continuous_fst.continuousAt.eventually (d.open_source.mem_nhds hz)] with y hyd
  exact ⟨hyd, Geo06.TangentBundleStructure.chartFiber_eq S B d hd ⟨y.1, cutField χ W y.2 y.1⟩ hyd⟩

end GlobalField

section Agreement

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {A : Set (CollarSource S × ℝ)} {V : Set (M × ℝ)}
  (H : A ≃ₜ V) (hA : IsOpen A) (P : EvolutionProduct S) (B : TangentBundleStructure S)

include hA in
private theorem trackLine_contDiffAt {e d : ModelChart n a M} (x : A) (p : M × ℝ)
    (h : LocalCoordinateExtension (⊤ : ℕ∞)
      (fun y : A => Fin.snoc (collarCoordinates e y.val.1) y.val.2)
      (fun y : A => Fin.snoc (d (H y).val.1).val (H y).val.2) x) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r => (productChart P.coordinates d realChart (trackLine H x.val.1 p r)).val) x.val.2 := by
  obtain ⟨U, hU, hxU, G, hG, hrep⟩ := h
  let j : ℝ → CollarSource S × ℝ := fun r => (x.val.1, r)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  let T := j ⁻¹' A
  let k : T → A := fun r => ⟨j r.val, r.property⟩
  have hk : Continuous k := (hj.comp continuous_subtype_val).subtype_mk _
  let r : T := ⟨x.val.2, x.property⟩
  have hr : k r = x := Subtype.ext (Prod.eta _)
  let γ := trackLine H x.val.1 p
  have he : (fun u => G (Fin.snoc (collarCoordinates e x.val.1) u)) =ᶠ[𝓝 x.val.2]
      fun u => (Fin.snoc (d (γ u).1).val (γ u).2 : Euclidean (n + 1)) := by
    change _ =ᶠ[𝓝 r.val] _
    rw [← (hA.preimage hj).isOpenEmbedding_subtypeVal.map_nhds_eq r]
    change (fun u : T => G (Fin.snoc (collarCoordinates e x.val.1) u.val)) =ᶠ[𝓝 r]
      fun u : T => Fin.snoc (d (γ u.val).1).val (γ u.val).2
    have hrep' := hrep.comp_tendsto (show Tendsto k (𝓝 r) (𝓝 x) from hr ▸ hk.continuousAt)
    filter_upwards [hrep'] with u hu
    simpa [k, j, γ, trackLine, show (x.val.1, u.val) ∈ A from u.property] using hu
  let L (w : Euclidean (n + 1)) :=
    P.coordinates.linearEquiv ((snocEquiv n).symm w |>.1, fun _ => (snocEquiv n).symm w |>.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := P.coordinates.linearEquiv.contDiff.comp
    ((snocEquiv n).symm.contDiff.fst.prodMk
      (contDiff_pi.mpr (fun _ => (snocEquiv n).symm.contDiff.snd)))
  have hline : ContDiff ℝ (⊤ : ℕ∞)
      (fun (u : ℝ) => (snocEquiv (n - 1 + 1)) (collarCoordinates e x.val.1, u)) :=
    (snocEquiv (n - 1 + 1)).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcomp := (hG.contDiffAt (hU.mem_nhds hxU)).comp x.val.2 hline.contDiffAt
  apply (hL.contDiffAt.comp x.val.2 hcomp).congr_of_eventuallyEq
  filter_upwards [he] with u hu
  symm
  change L (G (Fin.snoc (collarCoordinates e x.val.1) u)) = _
  rw [hu]
  change L ((snocEquiv n) ((d (γ u).1).val, (γ u).2)) = _
  rw [SmoothManifolds.productChart_val]
  simp only [L, ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem interval_of_open_neighborhood {T : Set ℝ} (hT : IsOpen T)
    (hI : Icc (0 : ℝ) 1 ⊆ T) :
    ∃ J : D13Unified.OpenTimeInterval, Icc (0 : ℝ) 1 ⊆ J.carrier ∧ J.carrier ⊆ T := by
  obtain ⟨l, r, h0, hsmall⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hT.mem_nhds (hI (by simp : (0 : ℝ) ∈ Icc 0 1)))
  obtain ⟨b, u, h1, hbig⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hT.mem_nhds (hI (by simp : (1 : ℝ) ∈ Icc 0 1)))
  refine ⟨D13Unified.OpenTimeInterval.bounded l u (by linarith [h0.1, h1.2]), ?_, ?_⟩
  · intro t ht
    exact ⟨h0.1.trans_le ht.1, ht.2.trans_lt h1.2⟩
  · intro t ht
    change t ∈ Ioo l u at ht
    by_cases ht0 : t < 0
    · exact hsmall ⟨ht.1, ht0.trans h0.2⟩
    by_cases ht1 : 1 < t
    · exact hbig ⟨h1.1.trans ht1, ht.2⟩
    exact hI ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩

include hA in
private theorem track_follows_evolution
    (hf : ∀ (e d : ModelChart n a M),
      e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ x : A, x.val.1.1.val ∈ e.source → (H x).val.1 ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞)
          (fun y : A => Fin.snoc (collarCoordinates e y.val.1) y.val.2)
          (fun y : A => Fin.snoc (d (H y).val.1).val (H y).val.2) x)
    (hparam : ∀ x : A, (H x).val.2 = x.val.2)
    {W : (z : V) → TangentSpace S z.val.1} (hW : IsTrackVelocity H B W)
    {χ : M × ℝ → ℝ} {O : Set (M × ℝ)} (hO : IsOpen O)
    (hχO : EqOn χ (fun _ => 1) O)
    {D : TangentBundleStructure P.manifold} {X : SmoothField D}
    (hX : IsEvolutionLift P B D (cutField χ W) X)
    {F : CurveFamily (M × ℝ)} (hF : IsMaximalFamily X F)
    (q : CollarSource S) (p : M)
    (h0 : (q, 0) ∈ A) (hstart : (H ⟨(q, 0), h0⟩).val.1 = p)
    (hstrip : ∀ r ∈ Icc (0 : ℝ) 1, ∃ hr : (q, r) ∈ A, (H ⟨(q, r), hr⟩).val ∈ O) :
    ∀ r ∈ Icc (0 : ℝ) 1, F.curve (p, 0) r = trackLine H q (p, 0) r := by
  classical
  let γ := trackLine H q (p, 0)
  let j : ℝ → CollarSource S × ℝ := fun r => (q, r)
  let T : Set ℝ := j ⁻¹' (Subtype.val '' (H ⁻¹' (Subtype.val ⁻¹' O)))
  have hopen : IsOpen T :=
    ((hA.isOpenEmbedding_subtypeVal.isOpenMap) _
      ((hO.preimage continuous_subtype_val).preimage H.continuous)).preimage
      (continuous_const.prodMk continuous_id)
  have hT : Icc (0 : ℝ) 1 ⊆ T := by
    intro r hr
    obtain ⟨h, hO'⟩ := hstrip r hr
    exact ⟨⟨(q, r), h⟩, hO', rfl⟩
  obtain ⟨J, hIJ, hJT⟩ := interval_of_open_neighborhood hopen hT
  have hpts (r : ℝ) (hr : r ∈ J.carrier) : ∃ hx : (q, r) ∈ A, γ r ∈ O := by
    obtain ⟨y, hy, hyj⟩ := hJT hr
    have hx : (q, r) ∈ A := by change j r ∈ A; rw [← hyj]; exact y.property
    have hey : (⟨(q, r), hx⟩ : A) = y := Subtype.ext hyj.symm
    change (H y).val ∈ O at hy
    exact ⟨hx, by simpa only [γ, trackLine, dite_eq_left hx, hey] using hy⟩
  have hγ : IsIntegralCurveOnValue X J.carrier γ := by
    refine ⟨fun r hr => (trackLine_continuousAt H hA q (p, 0) (hpts r hr).choose).continuousWithinAt, ?_⟩
    intro r hr d hd hrd
    obtain ⟨hx, hrO⟩ := hpts r hr
    let x : A := ⟨(q, r), hx⟩
    have hAt : γ r = (H x).val := trackLine_at H x (p, 0)
    obtain ⟨e, he, hre⟩ := S.smoothStructure.property.1.1 (γ r).1
    let E := productChart P.coordinates e realChart
    have hE := productChart_mem P e he
    have hrE := mem_productChart P e hre
    obtain ⟨b, hb, hxb⟩ := S.smoothStructure.property.1.1 q.1.val
    have hxe : (H x).val.1 ∈ e.source := by rw [← hAt]; exact hre
    have hsmooth := trackLine_contDiffAt H hA P x (p, 0) (hf b e hb he x hxb hxe)
    have hcont : ContinuousAt γ r := trackLine_continuousAt H hA q (p, 0) hx
    have hvel : HasDerivAt (fun w => (e (γ w).1).val)
        (B.fiberCoordinates.equiv e he (γ r).1 hre (cutField χ W (γ r).2 (γ r).1)) r := by
      have aux (z : M × ℝ) (hz : γ r = z) (hze : z.1 ∈ e.source) (hzχ : χ z = 1)
          (hzV : z ∈ V) (heq : (⟨z, hzV⟩ : V) = H x) :
          HasDerivAt (fun w => (e (γ w).1).val)
            (B.fiberCoordinates.equiv e he z.1 hze (cutField χ W z.2 z.1)) r := by
        obtain rfl : z = (H x).val := congrArg Subtype.val heq
        have hmem : ((H x).val.1, (H x).val.2) ∈ V := (H x).property
        simpa only [cutField, dite_eq_left hmem, hzχ, one_smul] using hW x (p, 0) e he hze
      exact aux (γ r) rfl hre (hχO hrO) (hAt ▸ (H x).property) (Subtype.ext hAt)
    have ht : HasDerivAt (fun w => (γ w).2) 1 r := trackLine_time H hA hparam x (p, 0)
    have ht' : HasDerivAt (fun w (_ : Fin 1) => (γ w).2) (fun _ => 1) r :=
      hasDerivAt_pi.mpr (fun _ => ht)
    have hvelE : HasDerivAt (fun w => (E (γ w)).val)
        (D.fiberCoordinates.equiv E hE (γ r) hrE (X.val (γ r))) r := by
      rw [hX (γ r) e he hre hE hrE]
      exact (P.coordinates.linearEquiv.hasFDerivAt.comp_hasDerivAt r (hvel.prodMk ht')).congr_of_eventuallyEq
        (Eventually.of_forall (fun w => SmoothManifolds.productChart_val _ _ _ _))
    have hext := SmoothManifolds.chartContDiffAt_of_compatible
      (P.manifold.smoothStructure.property.1.2 E hE d hd) hrE hrd
    obtain ⟨U, hU, hγU, G, hG, hrep⟩ := hext
    have hh := (hG.contDiffAt (hU.mem_nhds hγU)).comp r hsmooth
    exact ⟨hh.congr_of_eventuallyEq (hrep.comp_tendsto hcont).symm,
      track_derivative_change_chart D hcont rfl hE hd hrE hrd (X.val (γ r)) hvelE⟩
  have hγzero : γ 0 = (p, 0) := by
    simp only [γ, trackLine, dite_eq_left h0]
    exact Prod.ext hstart (hparam ⟨(q, 0), h0⟩)
  intro r hr
  exact ((hF (p, 0)).2.2.2 J γ (hIJ (by simp)) hγzero hγ).2 (hIJ hr)

end Agreement

section Assembly

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} (P : EvolutionProduct S)

private theorem evolution_parameter_smooth {F : CurveFamily (M × ℝ)}
    (hF : ∀ z, FlowSmoothAt P.manifold F z)
    (Φ : Icc (0 : ℝ) 1 → Diffeomorph S.smoothStructure.val S.smoothStructure.val)
    (hΦ : ∀ s p, (Φ s).toEquiv p = evolve F 0 s.val p) :
    Continuous (fun z : M × Icc (0 : ℝ) 1 => (Φ z.2).toEquiv z.1) ∧
    (∀ (e d : ModelChart n a M), e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ z : M × Icc (0 : ℝ) 1, z.1 ∈ e.source → (Φ z.2).toEquiv z.1 ∈ d.source →
      LocalCoordinateExtension (⊤ : ℕ∞)
        (fun w : M × Icc (0 : ℝ) 1 => Fin.snoc (e w.1).val w.2.val)
        (fun w => (d ((Φ w.2).toEquiv w.1)).val) z) := by
  let j (z : M × Icc (0 : ℝ) 1) : ℝ × (M × ℝ) := (z.2.val, (z.1, 0))
  have hj : Continuous j := (continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_fst.prodMk continuous_const)
  have hv (w : M × Icc (0 : ℝ) 1) : (Φ w.2).toEquiv w.1 = (flow F (j w)).1 := by
    rw [hΦ]
    simp only [evolve, flow, sub_zero, j]
  refine ⟨?_, ?_⟩
  · simp_rw [hv]
    exact continuous_iff_continuousAt.mpr (fun z =>
      continuous_fst.continuousAt.comp ((hF (j z)).1.comp hj.continuousAt))
  intro e d he hd z hze hzd
  let E := productChart P.coordinates e realChart
  let D := productChart P.coordinates d realChart
  have hE : (j z).2 ∈ E.source := mem_productChart P e hze
  have hD : flow F (j z) ∈ D.source := mem_productChart P d (hv z ▸ hzd)
  obtain ⟨U, hU, hzU, G, hG, hrep⟩ := (hF (j z)).2 E (productChart_mem P e he)
    D (productChart_mem P d hd) hE hD
  let J (x : Euclidean (n + 1)) : ℝ × Euclidean (n + 1) :=
    ((snocEquiv n).symm x |>.2, P.coordinates.linearEquiv ((snocEquiv n).symm x |>.1, 0))
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J := (snocEquiv n).symm.contDiff.snd.prodMk
    (P.coordinates.linearEquiv.contDiff.comp ((snocEquiv n).symm.contDiff.fst.prodMk contDiff_const))
  let L (x : Euclidean (n + 1)) : Euclidean n := (P.coordinates.linearEquiv.symm x).1
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := P.coordinates.linearEquiv.symm.contDiff.fst
  have hJE (w : M × Icc (0 : ℝ) 1) :
      J (Fin.snoc (e w.1).val w.2.val) = ((j w).1, (E (j w).2).val) := by
    change J ((snocEquiv n) ((e w.1).val, w.2.val)) = _
    simp only [J, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨J ⁻¹' U, hU.preimage hJ.continuous, ?_, fun x => L (G (J x)),
    hL.comp_contDiffOn (hG.comp hJ.contDiffOn (fun _ h => h)), ?_⟩
  · change J (Fin.snoc (e z.1).val z.2.val) ∈ U
    rwa [hJE]
  · have hev := hrep.comp_tendsto (hj.continuousAt (x := z))
    filter_upwards [hev] with w hw
    change G ((j w).1, (E (j w).2).val) = (D (flow F (j w))).val at hw
    rw [hJE, hw, hv]
    simp only [L, D, SmoothManifolds.productChart_val, ContinuousLinearEquiv.symm_apply_apply]

end Assembly

/-- A smooth ambient isotopy of the collar germs, with a smooth variable width
on the whole intrinsic boundary. -/
theorem ambient_collar_germ_isotopy : ambient_collar_germ_isotopyType.{u} := by
  classical
  intro n a M _ S c₀ c₁
  obtain ⟨A, V, hA, hV, hAzero, hVzero, H, hpar, hzero, hc₀, hc₁, hf, hi⟩ :=
    Geo06.CollarIsotopyTracks.collar_tracks S c₀ c₁
  obtain ⟨P⟩ := Geo06.ControlledBoundaryEvolution.evolution_product_exists S
  obtain ⟨B⟩ := Geo06.TangentBundleStructure.exists_bundle S
  obtain ⟨W, hW⟩ := track_velocity_exists H B hA hf
  have hcoeff := track_coefficient H B hA W hW hf hi
  have hzeroW (z : V) (hz : z.val.1 ∈ intrinsicBoundary S) : W z = 0 := by
    let q : intrinsicBoundary S := ⟨z.val.1, hz⟩
    let x : A := ⟨((q, timeZero), z.val.2), hAzero q z.val.2⟩
    have hx : H x = z := Subtype.ext ((hzero q z.val.2 x.property).trans (Prod.eta _))
    exact (congrArg (fun w : V => W w = 0) hx).mp
      (track_velocity_zero H B hA hW hzero q z.val.2 x.property)
  obtain ⟨f, hf', hfpos, hcompact, _⟩ := Geo06.SmoothProperExhaustion.exists_smooth_exhaustion S
  have hcont := continuous_exhaustion_evaluation H B hA hW
    (fun d hd z hz => extension_continuousAt (hcoeff d hd z hz) (snocCoords_continuousAt d z hz)) hf'
  let U : Set (M × ℝ) := Subtype.val '' {z : V | |(W z).val (scalarGerm (hf' z.val.1))| < 1}
  have hU : IsOpen U := (hV.isOpenEmbedding_subtypeVal.isOpenMap) _
    (isOpen_lt hcont.abs continuous_const)
  have hUV : U ⊆ V := fun _ ⟨z, _, he⟩ => he ▸ z.property
  let boundary := intrinsicBoundary S ×ˢ (univ : Set ℝ)
  have hboundary : boundary ⊆ U := by
    intro z hz
    let w : V := ⟨z, hVzero hz⟩
    refine ⟨w, ?_, rfl⟩
    change |(W w).val (scalarGerm (hf' w.val.1))| < 1
    rw [hzeroW w hz.1]
    simp
  obtain ⟨χ, hχ, hχbound, ⟨O, hO, hboundaryO, hχO⟩, hsupport⟩ :=
    Geo06.SmoothCutoffs.exists_smooth_cutoff P.manifold boundary U
      ((Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).prod isClosed_univ) hU hboundary
  let Y := cutField χ W
  have hY := cutField_smooth P B hV hχ (hsupport.trans hUV) W hcoeff
  have hYzero : ∀ s, ∀ p ∈ intrinsicBoundary S, Y s p = 0 := by
    intro s p hp
    have hz : (p, s) ∈ V := hVzero ⟨hp, mem_univ _⟩
    simp only [Y, cutField, dite_eq_left hz, hzeroW ⟨(p, s), hz⟩ hp, smul_zero]
  have htan : IsTimeFieldTangent B Y := by
    intro s p hp e he hpe
    rw [hYzero s p hp, map_zero]
    cases n <;> cases a <;> simp [Specs.Geo06.BoundaryTangentFlow.FaceTangent]
  have hbound : ∀ s p, |(Y s p).val (scalarGerm (hf' p))| ≤ 1 := by
    intro s p
    by_cases hχ0 : χ (p, s) = 0
    · have hy : Y s p = 0 := by
        by_cases hz : (p, s) ∈ V
        · simp [Y, cutField, hz, hχ0]
        · simp [Y, cutField, hz]
      simp [hy]
    · have hzU : (p, s) ∈ U := hsupport (subset_closure hχ0)
      have hz := hUV hzU
      have hb : |(W ⟨(p, s), hz⟩).val (scalarGerm (hf' p))| < 1 := by
        obtain ⟨w, hw, hEq⟩ := hzU
        exact (congrArg (fun z : V => |(W z).val (scalarGerm (hf' z.val.1))| < 1)
          (Subtype.ext hEq)).mp hw
      have hh := hχbound (p, s)
      change |(cutField χ W s p).val (scalarGerm (hf' p))| ≤ 1
      rw [show cutField χ W s p = χ (p, s) • W ⟨(p, s), hz⟩ by simp [cutField, hz]]
      change |χ (p, s) * (W ⟨(p, s), hz⟩).val (scalarGerm (hf' p))| ≤ 1
      rw [abs_mul, abs_of_nonneg hh.1]
      calc
        χ (p, s) * |(W ⟨(p, s), hz⟩).val (scalarGerm (hf' p))| ≤
            1 * |(W ⟨(p, s), hz⟩).val (scalarGerm (hf' p))| :=
          mul_le_mul_of_nonneg_right hh.2 (abs_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hb.le
  obtain ⟨D, X, F, hX, _, hF, _, hFsmooth, _, _, hdiff, hid, _, hfixed⟩ :=
    Geo06.ControlledBoundaryEvolution.controlled_evolution S P B Y hY htan f hf' hfpos hcompact hbound
  choose Φ hΦ _ using fun s : Icc (0 : ℝ) 1 => hdiff 0 s.val
  obtain ⟨hΦc, hΦs⟩ := evolution_parameter_smooth P hFsmooth Φ hΦ
  let T : Set (CollarSource S × ℝ) := Subtype.val '' (H ⁻¹' (Subtype.val ⁻¹' O))
  have hT : IsOpen T := (hA.isOpenEmbedding_subtypeVal.isOpenMap) _
    ((hO.preimage continuous_subtype_val).preimage H.continuous)
  have hTzero (q : intrinsicBoundary S) (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) :
      ((q, timeZero), s) ∈ T := by
    refine ⟨⟨((q, timeZero), s), hAzero q s⟩, ?_, rfl⟩
    change (H ⟨((q, timeZero), s), hAzero q s⟩).val ∈ O
    rw [hzero]
    exact hboundaryO ⟨q.property, mem_univ _⟩
  obtain ⟨ε, hεc, hεbound, hεs, hstrip⟩ := simultaneous_width T hT hTzero
  refine ⟨Φ, ε, hΦc, hΦs, fun p => (hΦ _ p).trans (hid 0 0 p rfl),
    fun s p hp => (hΦ s p).trans (hfixed hYzero 0 s.val p hp), hεc, hεbound, hεs, ?_⟩
  intro q t ht
  have hseg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ∃ hrA : ((q, t), r) ∈ A, (H ⟨((q, t), r), hrA⟩).val ∈ O := by
    obtain ⟨x, hx, hxe⟩ := hstrip q t ht r hr
    have hrA : ((q, t), r) ∈ A := hxe ▸ x.property
    exact ⟨hrA, congrArg (fun y : A => (H y).val ∈ O) (Subtype.ext hxe) |>.mp hx⟩
  obtain ⟨h₀, _⟩ := hseg 0 (by simp)
  obtain ⟨h₁, _⟩ := hseg 1 (by simp)
  have heq := track_follows_evolution H hA P B hf hpar hW hO hχO hX hF (q, t)
    (c₀.toHomeomorph (q, t)).val h₀ (hc₀ ⟨((q, t), 0), h₀⟩ rfl) hseg 1 (by simp)
  have hEnd := congrArg Prod.fst heq
  rw [hΦ]
  change (F.curve ((c₀.toHomeomorph (q, t)).val, 0) ((1 : ℝ) - 0)).1 =
    (c₁.toHomeomorph (q, t)).val
  rw [sub_zero, hEnd]
  simpa only [trackLine, dite_eq_left h₁] using hc₁ ⟨((q, t), 1), h₁⟩ rfl

end Geo06.AmbientCollarGermIsotopy
