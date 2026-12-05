import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IsotopyOfWholeCollars
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.AmbientCollarGermIsotopy
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate

namespace Geo06.IsotopyOfWholeCollars

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
  SmoothManifolds.CollarData SmoothManifolds.Collars
open SmoothManifolds (LocalCoordinateExtension Diffeomorph)
open Specs.Geo06.IsotopyOfWholeCollars
open Set Filter Topology
open scoped ContDiff

open private contDiffOn_snoc contDiff_init from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar

universe u v

private abbrev Interval := Icc (0 : ℝ) 1

private theorem extension_of_contDiff {X : Type v} [TopologicalSpace X]
    {k l : ℕ} {ι : X → Euclidean k} {x : X} {f : Euclidean k → Euclidean l}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    LocalCoordinateExtension (⊤ : ℕ∞) ι (f ∘ ι) x :=
  ⟨univ, isOpen_univ, mem_univ _, f, hf.contDiffOn, EventuallyEq.rfl⟩

private theorem extension_snoc {X : Type v} [TopologicalSpace X]
    {k l : ℕ} {ι : X → Euclidean k} {x : X} {f : X → Euclidean l} {g : X → ℝ}
    (hf : LocalCoordinateExtension (⊤ : ℕ∞) ι f x)
    (hg : LocalCoordinateExtension (⊤ : ℕ∞) ι (fun z (_ : Fin 1) => g z) x) :
    LocalCoordinateExtension (⊤ : ℕ∞) ι (fun z => Fin.snoc (f z) (g z)) x := by
  obtain ⟨U, hU, hxU, F, hF, heF⟩ := hf
  obtain ⟨V, hV, hxV, G, hG, heG⟩ := hg
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, fun y => Fin.snoc (F y) (G y 0),
    contDiffOn_snoc (hF.mono inter_subset_left) ((contDiffOn_pi.mp hG 0).mono inter_subset_right),
    ?_⟩
  filter_upwards [heF, heG] with z hzF hzG
  exact congrArg₂ Fin.snoc hzF (congrFun hzG 0)

section Collar

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private abbrev faceCoordinates (e : ModelChart n a M) (q : intrinsicBoundary S) :
    Euclidean (n - 1) :=
  fun i => (e q.val).val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

private abbrev cylinderCoordinates (e : ModelChart n a M)
    (z : CollarSource S × Interval) : Euclidean (n - 1 + 1 + 1) :=
  Fin.snoc (collarCoordinates e z.1) z.2.val

private abbrev collarMap (c : SmoothCollar S) (x : CollarSource S) : M :=
  (c.toHomeomorph x).val

private abbrev WidthSmooth (w : intrinsicBoundary S → ℝ) :=
  ∀ (e : ModelChart n a M), e ∈ S.smoothStructure.val →
    ∀ q : intrinsicBoundary S, q.val ∈ e.source →
    LocalCoordinateExtension (⊤ : ℕ∞) (faceCoordinates e) (fun q (_ : Fin 1) => w q) q

private theorem width_scalar {w : intrinsicBoundary S → ℝ}
    (hw : WidthSmooth w) {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val)
    {q : intrinsicBoundary S} (hq : q.val ∈ e.source) :
    ∃ U : Set (Euclidean (n - 1)), IsOpen U ∧ faceCoordinates e q ∈ U ∧
      ∃ E : Euclidean (n - 1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) E U ∧
        (fun p => E (faceCoordinates e p)) =ᶠ[𝓝 q] w := by
  obtain ⟨U, hU, hqU, F, hF, heq⟩ := hw e he q hq
  exact ⟨U, hU, hqU, fun y => F y 0, contDiffOn_pi.mp hF 0, heq.fun_comp (fun z => z 0)⟩

private def scale (w : intrinsicBoundary S → ℝ) (hpos : ∀ q, 0 < w q)
    (hle : ∀ q, w q ≤ 1) (x : CollarSource S) : CollarSource S :=
  (x.1, ⟨w x.1 * x.2.val, mul_nonneg (hpos x.1).le x.2.property.1,
    (mul_lt_of_lt_one_right (hpos x.1) x.2.property.2).trans_le (hle x.1)⟩)

private theorem scale_zero (w : intrinsicBoundary S → ℝ) (hpos : ∀ q, 0 < w q)
    (hle : ∀ q, w q ≤ 1) (q : intrinsicBoundary S) :
    scale w hpos hle (q, timeZero) = (q, timeZero) :=
  Prod.ext rfl (Subtype.ext (mul_zero _))

private theorem scale_openEmbedding (w : intrinsicBoundary S → ℝ) (hc : Continuous w)
    (hpos : ∀ q, 0 < w q) (hle : ∀ q, w q ≤ 1) :
    IsOpenEmbedding (scale w hpos hle) := by
  let j (x : variableWidthSet w) : CollarSource S :=
    (x.val.1, ⟨x.val.2, x.property.1, x.property.2.trans_le (hle x.val.1)⟩)
  have hj : IsOpenEmbedding j := by
    have hι : IsEmbedding (fun x : CollarSource S => (x.1, x.2.val)) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    refine ⟨(IsEmbedding.of_comp_iff hι).mp IsEmbedding.subtypeVal, ?_⟩
    have hr : range j = {x : CollarSource S | x.2.val < w x.1} := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property.2,
        fun hx => ⟨⟨(x.1, x.2.val), x.2.property.1, hx⟩, rfl⟩⟩
    rw [hr]
    exact isOpen_lt (continuous_subtype_val.comp continuous_snd) (hc.comp continuous_fst)
  exact hj.comp (variableWidthHomeomorph w hc hpos).isOpenEmbedding

/-- Restrict the original collar to a smooth strip and normalize its time. -/
private noncomputable def rescale (c : SmoothCollar S) (w : intrinsicBoundary S → ℝ)
    (hc : Continuous w) (hw : WidthSmooth w) (hpos : ∀ q, 0 < w q)
    (hle : ∀ q, w q ≤ 1) : SmoothCollar S := by
  let j := scale w hpos hle
  let f := collarMap c ∘ j
  have hj := scale_openEmbedding w hc hpos hle
  have hf : IsOpenEmbedding f :=
    (c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding).comp hj
  let H := hf.isEmbedding.toHomeomorph
  have hH (x : CollarSource S) : (H x).val = f x := rfl
  have hzero (q : intrinsicBoundary S) : (H (q, timeZero)).val = q.val := by
    rw [hH]
    change collarMap c (scale w hpos hle (q, timeZero)) = q.val
    rw [scale_zero]
    exact c.zero_section q
  refine ⟨range f, hf.isOpen_range, fun p hp => ⟨(⟨p, hp⟩, timeZero), hzero ⟨p, hp⟩⟩,
    H, hzero, ?_, ?_⟩
  · intro e d he hd x hx hy
    obtain ⟨U, hU, hxU, E, hE, hrep⟩ := width_scalar hw he hx
    have hscale := localCoordinateExtension_timeScale (faceCoordinates e ∘ Prod.fst)
      (fun y : CollarSource S => y.2.val) (w ∘ Prod.fst) x
      ⟨U, hU, hxU, E, hE, hrep.comp_tendsto continuous_fst.continuousAt⟩
    have hforward := LocalCoordinateExtension.precomp
      (c.smooth_forward e d he hd (j x) hx hy) (hj.continuous.continuousAt (x := x)) rfl
    exact LocalCoordinateExtension.comp hforward hscale
  · intro d e hd he y hy hx
    let i (z : range f) : c.neighborhood := c.toHomeomorph (j (H.symm z))
    have hi : Continuous i := c.toHomeomorph.continuous.comp (hj.continuous.comp H.symm.continuous)
    have hi_val (z : range f) : (i z).val = z.val := by
      change (H (H.symm z)).val = _
      rw [H.apply_symm_apply]
    have hi_inv (z : range f) : c.toHomeomorph.symm (i z) = j (H.symm z) :=
      c.toHomeomorph.symm_apply_apply _
    have hbase : (c.toHomeomorph.symm (i y)).1.val ∈ e.source := by rw [hi_inv]; exact hx
    have hinverse := LocalCoordinateExtension.precomp
      (c.smooth_inverse d e hd he (i y) (by rwa [hi_val]) hbase)
      (hi.continuousAt (x := y)) rfl
    obtain ⟨U, hU, hxU, E, hE, hrep⟩ := width_scalar hw he hx
    have hdivide := localCoordinateExtension_timeUnscale
      (fun z : range f => faceCoordinates e (H.symm z).1)
      (fun z => (j (H.symm z)).2.val) (fun z => w (H.symm z).1) y
      ⟨U, hU, hxU, E, hE, hrep.comp_tendsto
        ((continuous_fst.comp H.symm.continuous).continuousAt (x := y))⟩
      (hpos _).ne'
    have hsource (z : range f) :
        Fin.snoc (faceCoordinates e (H.symm z).1) (j (H.symm z)).2.val =
          collarCoordinates e (c.toHomeomorph.symm (i z)) := by rw [hi_inv]; rfl
    have htarget (z : range f) :
        Fin.snoc (faceCoordinates e (H.symm z).1) ((j (H.symm z)).2.val / w (H.symm z).1) =
          collarCoordinates e (H.symm z) := by
      change (Fin.snoc (faceCoordinates e (H.symm z).1)
        (w (H.symm z).1 * (H.symm z).2.val / w (H.symm z).1) : Euclidean (n - 1 + 1)) = _
      rw [mul_comm, mul_div_cancel_right₀ _ (hpos _).ne']
      rfl
    have hdivide' := (localCoordinateExtension_congr_source hdivide
      (Eventually.of_forall hsource)).congr (Eventually.of_forall htarget)
    exact localCoordinateExtension_congr_source (LocalCoordinateExtension.comp hdivide' hinverse)
      (Eventually.of_forall (fun z => by change (d (i z).val).val = _; rw [hi_val]))

/-- Postcomposition by a boundary-fixing diffeomorphism preserves collars. -/
private noncomputable def postcompose (c : SmoothCollar S)
    (D : Diffeomorph S.smoothStructure.val S.smoothStructure.val)
    (hfix : ∀ p ∈ intrinsicBoundary S, D.toEquiv p = p) : SmoothCollar S := by
  let f := D.toEquiv ∘ collarMap c
  have hf : IsOpenEmbedding f := D.toHomeomorph.isOpenEmbedding.comp
    (c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding)
  let H := hf.isEmbedding.toHomeomorph
  have hH (x : CollarSource S) : (H x).val = f x := rfl
  have hzero (q : intrinsicBoundary S) : (H (q, timeZero)).val = q.val := by
    rw [hH]
    change D.toEquiv (collarMap c (q, timeZero)) = q.val
    rw [show collarMap c (q, timeZero) = q.val from c.zero_section q, hfix _ q.property]
  refine ⟨range f, hf.isOpen_range, fun p hp => ⟨(⟨p, hp⟩, timeZero), hzero ⟨p, hp⟩⟩,
    H, hzero, ?_, ?_⟩
  · intro e d he hd x hx hy
    obtain ⟨j, hj, hxj⟩ := S.smoothStructure.property.1.1 (collarMap c x)
    exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp (h := collarMap c)
      ((D.contDiff_toFun (collarMap c x)).2 j hj d hd hxj hy)
      (continuous_subtype_val.comp c.toHomeomorph.continuous).continuousAt rfl)
      (c.smooth_forward e j he hj x hx hxj)
  · intro d e hd he y hy hx
    let i (z : range f) := c.toHomeomorph (H.symm z)
    have hi_val (z : range f) : (i z).val = D.toEquiv.symm z.val := by
      apply D.toEquiv.injective
      exact (congrArg Subtype.val (H.apply_symm_apply z)).trans
        (D.toEquiv.apply_symm_apply _).symm
    obtain ⟨j, hj, hyj⟩ := S.smoothStructure.property.1.1 (i y).val
    have hj' : D.toEquiv.symm y.val ∈ j.source := by rwa [← hi_val]
    have hs := LocalCoordinateExtension.precomp
      ((D.contDiff_invFun y.val).2 d hd j hj hy hj') continuous_subtype_val.continuousAt rfl
    have hs' := hs.congr (Eventually.of_forall
      (fun z => show (j (D.toEquiv.symm z.val)).val = (j (i z).val).val by rw [hi_val]))
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (c.smooth_inverse j e hj he (i y) hyj
        (by simpa only [i, Homeomorph.symm_apply_apply] using hx))
        (c.toHomeomorph.continuous.comp H.symm.continuous).continuousAt rfl |>.congr
          (Eventually.of_forall (fun z => by simp))) hs'

private def interpolateWidth (ε : intrinsicBoundary S → ℝ) (r : ℝ)
    (q : intrinsicBoundary S) : ℝ :=
  (1 - r) + r * ε q

private theorem interpolateWidth_pos {ε : intrinsicBoundary S → ℝ}
    (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (q : intrinsicBoundary S) : 0 < interpolateWidth ε r q := by
  have h := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr (hε q).2.le)
  have hle : ε q ≤ interpolateWidth ε r q := by unfold interpolateWidth; nlinarith only [h]
  exact (hε q).1.trans_le hle

private theorem interpolateWidth_le_one {ε : intrinsicBoundary S → ℝ}
    (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (q : intrinsicBoundary S) : interpolateWidth ε r q ≤ 1 := by
  have h := mul_nonneg hr.1 (sub_nonneg.mpr (hε q).2.le)
  unfold interpolateWidth
  nlinarith only [h]

private theorem interpolateWidth_continuous {ε : intrinsicBoundary S → ℝ}
    (hε : Continuous ε) (r : ℝ) : Continuous (interpolateWidth ε r) :=
  continuous_const.add (continuous_const.mul hε)

private theorem interpolateWidth_smooth {ε : intrinsicBoundary S → ℝ}
    (hε : WidthSmooth ε) (r : ℝ) : WidthSmooth (interpolateWidth ε r) := by
  intro e he q hq
  obtain ⟨U, hU, hqU, E, hE, hrep⟩ := width_scalar hε he hq
  refine ⟨U, hU, hqU, fun y (_ : Fin 1) => (1 - r) + r * E y,
    contDiffOn_pi.mpr (fun _ => contDiffOn_const.add (contDiffOn_const.mul hE)), ?_⟩
  filter_upwards [hrep] with p hp
  exact funext (fun _ => congrArg (fun z : ℝ => (1 - r) + r * z) hp)

/-- This parameter map is defined on the whole product. Its time component
lies in the admissible strip for each fixed parameter. -/
private abbrev scaledPoint (ε : intrinsicBoundary S → ℝ)
    (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1) (α : ℝ → ℝ)
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (z : CollarSource S × Interval) : CollarSource S :=
  scale (interpolateWidth ε (α z.2.val)) (interpolateWidth_pos hε (hα _))
    (interpolateWidth_le_one hε (hα _)) z.1

private theorem scaledPoint_continuous {ε : intrinsicBoundary S → ℝ}
    (hc : Continuous ε) (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1)
    {α : ℝ → ℝ} (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hαc : Continuous α) :
    Continuous (scaledPoint ε hε α hα) := by
  have hs : Continuous (fun z : CollarSource S × Interval => α z.2.val) :=
    hαc.comp (continuous_subtype_val.comp continuous_snd)
  have hq : Continuous (fun z : CollarSource S × Interval => z.1.1) :=
    continuous_fst.comp continuous_fst
  exact hq.prodMk ((((continuous_const.sub hs).add (hs.mul (hc.comp hq))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).subtype_mk _)

/-- The rescaling is jointly smooth in the collar coordinates and parameter. -/
private theorem scaledPoint_smooth {ε : intrinsicBoundary S → ℝ}
    (hw : WidthSmooth ε) (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1)
    {α : ℝ → ℝ} (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hαs : ContDiff ℝ (⊤ : ℕ∞) α)
    (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (z : CollarSource S × Interval) (hz : z.1.1.val ∈ e.source) :
    LocalCoordinateExtension (⊤ : ℕ∞) (cylinderCoordinates e)
      (fun y => collarCoordinates e (scaledPoint ε hε α hα y)) z := by
  obtain ⟨U, hU, hzU, E, hE, hrep⟩ := width_scalar hw he hz
  let f (x : Euclidean (n - 1 + 1 + 1)) : Euclidean (n - 1) := Fin.init (Fin.init x)
  let t (x : Euclidean (n - 1 + 1 + 1)) : ℝ := Fin.init x (Fin.last (n - 1))
  let s (x : Euclidean (n - 1 + 1 + 1)) : ℝ := x (Fin.last (n - 1 + 1))
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_init.comp contDiff_init
  have ht : ContDiff ℝ (⊤ : ℕ∞) t :=
    contDiff_apply ℝ (fun _ : Fin (n - 1 + 1 + 1) => ℝ) (Fin.last (n - 1)).castSucc
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := contDiff_apply ℝ _ _
  have hf_eq (y : CollarSource S × Interval) : f (cylinderCoordinates e y) =
      faceCoordinates e y.1.1 := by simp [f, collarCoordinates]
  have ht_eq (y : CollarSource S × Interval) : t (cylinderCoordinates e y) =
      y.1.2.val := by simp [t, collarCoordinates]
  have hs_eq (y : CollarSource S × Interval) : s (cylinderCoordinates e y) =
      y.2.val := by simp [s]
  have hα' : ContDiffOn ℝ (⊤ : ℕ∞) (α ∘ s) (f ⁻¹' U) := (hαs.comp hs).contDiffOn
  refine ⟨f ⁻¹' U, hU.preimage hf.continuous, ?_,
    fun x => Fin.snoc (f x) (((1 - α (s x)) + α (s x) * E (f x)) * t x), ?_, ?_⟩
  · change f (cylinderCoordinates e z) ∈ U
    rwa [hf_eq]
  · exact contDiffOn_snoc hf.contDiffOn
      (((contDiffOn_const.sub hα').add (hα'.mul (hE.comp hf.contDiffOn (fun _ h => h)))).mul
        ht.contDiffOn)
  · filter_upwards [hrep.comp_tendsto ((continuous_fst.comp continuous_fst).continuousAt
      (x := z))] with y hy
    change E (faceCoordinates e y.1.1) = ε y.1.1 at hy
    rw [hf_eq, ht_eq, hs_eq, hy]
    rfl

private abbrev SmoothFamily (F : CollarSource S × Interval → M) : Prop :=
  Continuous F ∧
    ∀ (e d : ModelChart n a M), e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ z : CollarSource S × Interval, z.1.1.val ∈ e.source → F z ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞) (cylinderCoordinates e) (fun y => (d (F y)).val) z

private theorem smoothFamily_rescale (c : SmoothCollar S) {ε : intrinsicBoundary S → ℝ}
    (hc : Continuous ε) (hw : WidthSmooth ε) (hε : ∀ q, ε q ∈ Ioo (0 : ℝ) 1)
    {α : ℝ → ℝ} (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hαs : ContDiff ℝ (⊤ : ℕ∞) α) :
    SmoothFamily (fun z => collarMap c (scaledPoint ε hε α hα z)) := by
  have hcont := scaledPoint_continuous hc hε hα hαs.continuous
  refine ⟨(continuous_subtype_val.comp c.toHomeomorph.continuous).comp hcont, ?_⟩
  intro e d he hd z hz hdz
  exact LocalCoordinateExtension.comp
    (LocalCoordinateExtension.precomp (h := scaledPoint ε hε α hα)
      (c.smooth_forward e d he hd (scaledPoint ε hε α hα z) hz hdz)
      hcont.continuousAt rfl)
    (scaledPoint_smooth hw hε hα hαs e he z hz)

/-- Compose a full collar family with a smoothly reparameterized ambient isotopy. -/
private theorem smoothFamily_ambient {F : CollarSource S × Interval → M} (hF : SmoothFamily F)
    {G : M × Interval → M} (hGc : Continuous G)
    (hG : ∀ (e d : ModelChart n a M), e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
      ∀ z : M × Interval, z.1 ∈ e.source → G z ∈ d.source →
        LocalCoordinateExtension (⊤ : ℕ∞) (fun w : M × Interval => Fin.snoc (e w.1).val w.2.val)
          (fun w => (d (G w)).val) z)
    {β : ℝ → ℝ} (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1) (hβs : ContDiff ℝ (⊤ : ℕ∞) β) :
    SmoothFamily (fun z => G (F z, ⟨β z.2.val, hβ _⟩)) := by
  let j (z : CollarSource S × Interval) : M × Interval := (F z, ⟨β z.2.val, hβ _⟩)
  have hj : Continuous j := hF.1.prodMk
    ((hβs.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  refine ⟨hGc.comp hj, ?_⟩
  intro e d he hd z hze hzd
  obtain ⟨b, hb, hzb⟩ := S.smoothStructure.property.1.1 (F z)
  have hbF := hF.2 e b he hb z hze hzb
  have hbτ : LocalCoordinateExtension (⊤ : ℕ∞) (cylinderCoordinates e)
      (fun w (_ : Fin 1) => β w.2.val) z := by
    apply (extension_of_contDiff (ι := cylinderCoordinates e)
      (f := fun w (_ : Fin 1) => β (w (Fin.last (n - 1 + 1)))) ?_).congr
    · exact Eventually.of_forall (fun y => by simp)
    · exact contDiff_pi.mpr (fun _ => hβs.comp (contDiff_apply ℝ _ _))
  exact LocalCoordinateExtension.comp
    (LocalCoordinateExtension.precomp (h := j) (hG b d hb hd (j z) hzb hzd) hj.continuousAt rfl)
    (extension_snoc hbF hbτ)

end Collar

-- The active intervals are [1/6, 1/3], [5/12, 7/12], and [2/3, 5/6].
private noncomputable def shrinkProfile (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 1)
private noncomputable def ambientProfile (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 5 / 2)
private noncomputable def expandProfile (s : ℝ) : ℝ := Real.smoothTransition (5 - 6 * s)

private theorem transition_bounds (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

private theorem shrinkProfile_smooth : ContDiff ℝ (⊤ : ℕ∞) shrinkProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem ambientProfile_smooth : ContDiff ℝ (⊤ : ℕ∞) ambientProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem expandProfile_smooth : ContDiff ℝ (⊤ : ℕ∞) expandProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- Two collars are smoothly isotopic on their entire common source. -/
theorem collar_isotopy : collar_isotopyType.{u} := by
  classical
  intro n a M _ S c₀ c₁
  obtain ⟨Φ, ε, hΦc, hΦs, hΦzero, hΦfix, hεc, hε, hεs, hagree⟩ :=
    Geo06.AmbientCollarGermIsotopy.ambient_collar_germ_isotopy S c₀ c₁
  have hεsmooth : WidthSmooth ε := by
    intro e he q hq
    simpa only [collarCoordinates, Fin.init_snoc] using hεs e he q hq
  let hα (s : ℝ) : shrinkProfile s ∈ Icc (0 : ℝ) 1 := transition_bounds _
  let hβ (s : ℝ) : ambientProfile s ∈ Icc (0 : ℝ) 1 := transition_bounds _
  let hγ (s : ℝ) : expandProfile s ∈ Icc (0 : ℝ) 1 := transition_bounds _
  let makeCollar (c : SmoothCollar S) (r : Interval) : SmoothCollar S :=
    rescale c (interpolateWidth ε r.val) (interpolateWidth_continuous hεc r.val)
      (interpolateWidth_smooth hεsmooth r.val) (interpolateWidth_pos hε r.property)
      (interpolateWidth_le_one hε r.property)
  let leftCollar (s : Interval) : SmoothCollar S :=
    postcompose (makeCollar c₀ ⟨shrinkProfile s.val, hα _⟩)
      (Φ ⟨ambientProfile s.val, hβ _⟩) (hΦfix _)
  let rightCollar (s : Interval) : SmoothCollar S :=
    makeCollar c₁ ⟨expandProfile s.val, hγ _⟩
  let C (s : Interval) : SmoothCollar S :=
    if s.val < (5 / 8 : ℝ) then leftCollar s else rightCollar s
  let left (z : CollarSource S × Interval) := collarMap (leftCollar z.2) z.1
  let right (z : CollarSource S × Interval) := collarMap (rightCollar z.2) z.1
  let f (z : CollarSource S × Interval) := collarMap (C z.2) z.1
  have hleft : SmoothFamily left := smoothFamily_ambient
    (smoothFamily_rescale c₀ hεc hεsmooth hε hα shrinkProfile_smooth) hΦc hΦs hβ ambientProfile_smooth
  have hright : SmoothFamily right :=
    smoothFamily_rescale c₁ hεc hεsmooth hε hγ expandProfile_smooth
  -- The two formulas already agree on a neighborhood of the joining time.
  have hjoin (z : CollarSource S × Interval) (hlo : (7 / 12 : ℝ) < z.2.val)
      (hhi : z.2.val < (2 / 3 : ℝ)) : left z = right z := by
    have ha : shrinkProfile z.2.val = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hb : ambientProfile z.2.val = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hg : expandProfile z.2.val = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    let t : CollarTime := (scaledPoint ε hε shrinkProfile hα z).2
    have ht : t.val = ε z.1.1 * z.1.2.val := by
      change interpolateWidth ε (shrinkProfile z.2.val) z.1.1 * z.1.2.val = _
      simp [ha, interpolateWidth]
    have ht' : t.val < ε z.1.1 := by
      rw [ht]
      exact mul_lt_of_lt_one_right (hε _).1 z.1.2.property.2
    have htr : (scaledPoint ε hε expandProfile hγ z).2 = t := by
      apply Subtype.ext
      change interpolateWidth ε (expandProfile z.2.val) z.1.1 * z.1.2.val = t.val
      simp [hg, interpolateWidth, ht]
    have htime : (⟨ambientProfile z.2.val, hβ _⟩ : Interval) = ⟨1, by simp⟩ := Subtype.ext hb
    change (Φ ⟨ambientProfile z.2.val, hβ _⟩).toEquiv (collarMap c₀ (z.1.1, t)) =
      collarMap c₁ (z.1.1, (scaledPoint ε hε expandProfile hγ z).2)
    rw [htime, htr]
    exact hagree _ _ ht'
  have hscont : Continuous (fun z : CollarSource S × Interval => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hf_left (z : CollarSource S × Interval) (hz : z.2.val < (2 / 3 : ℝ)) :
      left =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt hscont continuous_const).mem_nhds hz] with y hy
    change y.2.val < (2 / 3 : ℝ) at hy
    by_cases h : y.2.val < (5 / 8 : ℝ)
    · simp only [f, C, ite_eq_left h, left]
    · simpa only [f, C, ite_eq_right h, right] using hjoin y (by linarith) hy
  have hf_right (z : CollarSource S × Interval) (hz : (7 / 12 : ℝ) < z.2.val) :
      right =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_lt continuous_const hscont).mem_nhds hz] with y hy
    change (7 / 12 : ℝ) < y.2.val at hy
    by_cases h : y.2.val < (5 / 8 : ℝ)
    · simpa only [f, C, ite_eq_left h, left] using (hjoin y hy (by linarith)).symm
    · simp only [f, C, ite_eq_right h, right]
  have hf : SmoothFamily f := by
    have hlocal (z : CollarSource S × Interval) :
        ∃ g : CollarSource S × Interval → M, SmoothFamily g ∧ g =ᶠ[𝓝 z] f := by
      by_cases hz : z.2.val < (2 / 3 : ℝ)
      · exact ⟨left, hleft, hf_left z hz⟩
      · exact ⟨right, hright, hf_right z (by linarith)⟩
    refine ⟨continuous_iff_continuousAt.mpr (fun z => ?_), ?_⟩
    · obtain ⟨g, hg, heq⟩ := hlocal z
      exact hg.1.continuousAt.congr heq
    · intro e d he hd z hze hzf
      obtain ⟨g, hg, heq⟩ := hlocal z
      exact (hg.2 e d he hd z hze (by rwa [heq.eq_of_nhds])).congr
        (heq.fun_comp (fun p => (d p).val))
  refine ⟨C, hf.1, hf.2, ?_, ?_⟩
  · intro x
    let s₀ : Interval := ⟨0, by simp⟩
    have hcut : s₀.val < (5 / 8 : ℝ) := by norm_num [s₀]
    have ha : shrinkProfile s₀.val = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num [s₀])
    have hb : ambientProfile s₀.val = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num [s₀])
    have htime : (⟨ambientProfile s₀.val, hβ _⟩ : Interval) = s₀ := Subtype.ext hb
    have hx : scaledPoint ε hε shrinkProfile hα (x, s₀) = x := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change interpolateWidth ε (shrinkProfile s₀.val) x.1 * x.2.val = x.2.val
      simp [ha, interpolateWidth]
    change collarMap (C s₀) x = collarMap c₀ x
    simp only [C, ite_eq_left hcut]
    change (Φ ⟨ambientProfile s₀.val, hβ _⟩).toEquiv
      (collarMap c₀ (scaledPoint ε hε shrinkProfile hα (x, s₀))) = collarMap c₀ x
    rw [htime, hΦzero, hx]
  · intro x
    let s₁ : Interval := ⟨1, by simp⟩
    have hcut : ¬ s₁.val < (5 / 8 : ℝ) := by norm_num [s₁]
    have hg : expandProfile s₁.val = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num [s₁])
    have hx : scaledPoint ε hε expandProfile hγ (x, s₁) = x := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change interpolateWidth ε (expandProfile s₁.val) x.1 * x.2.val = x.2.val
      simp [hg, interpolateWidth]
    change collarMap (C s₁) x = collarMap c₁ x
    simp only [C, ite_eq_right hcut]
    change collarMap c₁ (scaledPoint ε hε expandProfile hγ (x, s₁)) = collarMap c₁ x
    rw [hx]

end Geo06.IsotopyOfWholeCollars
