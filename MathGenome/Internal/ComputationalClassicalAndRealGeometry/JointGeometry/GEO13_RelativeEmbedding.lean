import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeEmbedding
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Collars
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Embedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.ProperEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.InteriorHomotopyEquivalence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace JointGeometry.RelativeEmbedding

open JointGeometry.Smooth
open Specs.JointGeometry.GEO13_RelativeEmbedding
open SmoothManifolds (ModelKind LocalCoordinateExtension)
open SmoothManifolds.ModelData SmoothManifolds.CollarData
open SmoothManifolds.MapData hiding LocalCoordinateExtension
open SmoothManifolds.BoundaryData
open SmoothManifolds.MapClassData (IsImmersion)
open SmoothManifolds.FiniteRegularityData
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.InteriorHomotopies
open Set Filter Topology
open scoped ContDiff

universe u

private def horizontal {q k : ℕ} (x : Euclidean (q + k + 1)) : Euclidean q :=
  fun i => x (Fin.castSucc (Fin.castAdd k i))

private def extra {q k : ℕ} (x : Euclidean (q + k + 1)) : Euclidean k :=
  fun i => x (Fin.castSucc (Fin.natAdd q i))

@[simp] private theorem horizontal_pack {q k : ℕ} (x : Euclidean q) (y : Euclidean k) (t : ℝ) :
    horizontal (q := q) (k := k) (Fin.snoc (Fin.append x y) t) = x := by
  funext i
  simp [horizontal]

@[simp] private theorem extra_pack {q k : ℕ} (x : Euclidean q) (y : Euclidean k) (t : ℝ) :
    extra (q := q) (k := k) (Fin.snoc (Fin.append x y) t) = y := by
  funext i
  simp only [extra, Fin.snoc_castSucc, Fin.append_right]

private theorem smooth_pack {q k : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → Euclidean q} {g : X → Euclidean k} {t : X → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (ht : ContDiff ℝ (⊤ : ℕ∞) t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (Fin.snoc (Fin.append (f x) (g x)) (t x) : Euclidean (q + k + 1))) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using ht
  · simp only [Fin.snoc_castSucc]
    refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · simpa only [Fin.append_left, Function.comp_def] using (contDiff_apply ℝ _ l).comp hf
    · simpa only [Fin.append_right, Function.comp_def] using (contDiff_apply ℝ _ r).comp hg

private theorem ext_post {X : Type u} [TopologicalSpace X] {n q k : ℕ}
    {ι : X → Euclidean n} {f : X → Euclidean q} {p : X}
    (h : LocalCoordinateExtension ⊤ ι f p) (F : Euclidean q → Euclidean k)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    LocalCoordinateExtension ⊤ ι (fun x => F (f x)) p :=
  (extension_of_contDiff f F hF p).comp h

private theorem embed_of_local_inverse {n m : ℕ} {a : ModelKind} {W : Type u}
    [TopologicalSpace W] [CompactSpace W] (S : Manifold n a W)
    (T : Manifold m .euclidean (Euclidean m)) (hT : euclideanChart m ∈ T.smoothStructure.val)
    (f : W → Euclidean m) (hi : Function.Injective f)
    (h : ∀ p, ∃ d ∈ S.smoothStructure.val, p ∈ d.source ∧
      LocalCoordinateExtension ⊤ (fun x => (d x).val) f p ∧
      LocalCoordinateExtension ⊤ f (fun x => (d x).val) p) :
    IsSmoothEmbedding S T f := by
  have hf : JointGeometry.Smooth.IsSmoothMap S T f := by
    intro p
    obtain ⟨d, hd, hp, he, _⟩ := h p
    have hpc : ContinuousAt (fun x => (d x).val) p :=
      continuous_subtype_val.continuousAt.comp (d.continuousAt hp)
    have hc : ContinuousAt f p := by
      obtain ⟨U, hU, hpU, F, hF, heq⟩ := he
      have hFC : ContinuousAt F (d p).val := hF.continuousOn.continuousAt (hU.mem_nhds hpU)
      exact (ContinuousAt.comp' (f := fun x : W => (d x).val) (x := p) hFC hpc).congr heq
    exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 f p).mpr
      ⟨hc, d, hd, euclideanChart m, hT, hp, mem_univ _, he⟩
  apply SmoothManifolds.ProperEmbedding.compact_injective_immersion S T f hf hi
  intro p
  obtain ⟨d, hd, hp, hF, hG⟩ := h p
  have h₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf
  apply (SmoothManifolds.MapClasses.chart_invariants S T f h₁ p d (euclideanChart m)
    hd hT hp (mem_univ _)).2.1.mpr
  obtain ⟨U, hU, hpU, F, hFcd, hFeq⟩ := hF
  obtain ⟨V, hV, hpV, G, hGcd, hGeq⟩ := hG
  have hDF := ((hFcd.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  have hDG := ((hGcd.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
  have hJ : chartDerivative d (euclideanChart m) f p = fderiv ℝ F (d p).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d f p hp _ ⟨F, hDF, hFeq⟩
  have hbase : F (d p).val = f p := hFeq.eq_of_nhds
  have hDG' : HasFDerivAt G (fderiv ℝ G (f p)) (F (d p).val) := hbase.symm ▸ hDG
  have hcomp := hDG'.comp (d p).val hDF
  have hId : chartDerivative d d id p = _ :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d _ p hp _
      ⟨G ∘ F, hcomp, (hFeq.fun_comp G).trans hGeq⟩
  rw [SmoothManifolds.FiniteRegularity.chartDerivative_id d p hp] at hId
  rw [hJ]
  intro v w h
  have hh := congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => L v = L w) hId
  exact hh.mpr (congrArg (fderiv ℝ G (f p)) h)

/-- The auxiliary coordinates start before the horizontal and height coordinates
leave their product form. The two recovery formulas thus cover the transition. -/
private noncomputable def cutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 1)

private noncomputable def weight (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * t - 1)

private def endTime (s : Bool) (t : ℝ) : ℝ := if s then 1 - t else t

private noncomputable def collarHeight (s : Bool) (t : ℝ) : ℝ :=
  weight t * endTime s t + (1 - weight t) * (1 / 2)

private theorem smooth_cutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem smooth_weight : ContDiff ℝ (⊤ : ℕ∞) weight :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem smooth_endTime (s : Bool) : ContDiff ℝ (⊤ : ℕ∞) (endTime s) := by
  cases s
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

private theorem smooth_collarHeight (s : Bool) : ContDiff ℝ (⊤ : ℕ∞) (collarHeight s) :=
  (smooth_weight.mul (smooth_endTime s)).add ((contDiff_const.sub smooth_weight).mul contDiff_const)

private theorem cutoff_eq_zero (t : ℝ) : cutoff t = 0 ↔ t ≤ 1 / 8 := by
  rw [cutoff, Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

private theorem cutoff_far {t : ℝ} (h : 1 / 2 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem weight_near {t : ℝ} (h : t ≤ 1 / 4) : weight t = 1 := by
  simp [weight, Real.smoothTransition.zero_of_nonpos (show 4 * t - 1 ≤ 0 by linarith)]

private theorem weight_far {t : ℝ} (h : 1 / 2 ≤ t) : weight t = 0 := by
  simp [weight, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * t - 1 by linarith)]

private theorem height_near (s : Bool) {t : ℝ} (h : t ≤ 1 / 4) :
    collarHeight s t = endTime s t := by simp [collarHeight, weight_near h]

private theorem height_far (s : Bool) {t : ℝ} (h : 1 / 2 ≤ t) :
    collarHeight s t = 1 / 2 := by simp [collarHeight, weight_far h]

private theorem height_interior (s : Bool) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < collarHeight s t ∧ collarHeight s t < 1 := by
  have hw : 0 ≤ weight t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hw' : weight t ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have ht : 0 < endTime s t ∧ endTime s t < 1 := by
    cases s <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  unfold collarHeight
  by_cases h : weight t = 0
  · norm_num [h]
  · have hp : 0 < weight t := lt_of_le_of_ne hw (Ne.symm h)
    constructor <;> nlinarith [mul_pos hp ht.1, mul_pos hp (sub_pos.mpr ht.2)]


section Construction

variable {n q m : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
  {S : Manifold n a W}

private def collarMap (c : SmoothCollar S) : CollarSource S → W :=
  fun z => (c.toHomeomorph z).val

private theorem collarMap_open (c : SmoothCollar S) : IsOpenEmbedding (collarMap c) :=
  c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding

private noncomputable def pack (x : Euclidean q) (h : ℝ) (y : Euclidean m) (t : ℝ) :
    Euclidean (q + (m + 1) + 1) :=
  Fin.snoc (Fin.append x (Fin.cons h (h • y))) t

private theorem smooth_pack' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X → Euclidean q} {h : X → ℝ} {y : X → Euclidean m} {t : X → ℝ}
    (hx : ContDiff ℝ (⊤ : ℕ∞) x) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) y) (ht : ContDiff ℝ (⊤ : ℕ∞) t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => pack (x z) (h z) (y z) (t z)) := by
  apply smooth_pack hx _ ht
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using hh
  · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    exact hh.mul ((contDiff_apply ℝ _ j).comp hy)

private def marker (v : Euclidean (q + (m + 1) + 1)) : ℝ :=
  (extra (q := q) (k := m + 1) v) 0

private noncomputable def unscale (v : Euclidean (q + (m + 1) + 1)) : Euclidean m :=
  fun i => (extra (q := q) (k := m + 1) v) i.succ / marker (q := q) (m := m) v

@[simp] private theorem marker_pack (x : Euclidean q) (h : ℝ) (y : Euclidean m) (t : ℝ) :
    marker (q := q) (m := m) (pack x h y t) = h := by simp [marker, pack]

private theorem unscale_pack (x : Euclidean q) {h : ℝ} (hh : h ≠ 0)
    (y : Euclidean m) (t : ℝ) : unscale (q := q) (m := m) (pack x h y t) = y := by
  funext i
  simp only [unscale, marker_pack]
  simp only [pack, extra_pack, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ _ hh

private noncomputable def assemble (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) (p : W) :
    Euclidean (q + (m + 1) + 1) := by
  classical
  exact if hp : p ∈ c.neighborhood then
      let z := c.toHomeomorph.symm ⟨p, hp⟩
      pack (weight z.2.val • e z.1) (cutoff z.2.val) (A p) (collarHeight (side z.1) z.2.val)
    else pack 0 1 (A p) (1 / 2)

private theorem assemble_on (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) (z : CollarSource S) :
    assemble c e side A (collarMap c z) =
      pack (weight z.2.val • e z.1) (cutoff z.2.val) (A (collarMap c z))
        (collarHeight (side z.1) z.2.val) := by
  have h : collarMap c z ∈ c.neighborhood := (c.toHomeomorph z).property
  simp only [assemble, dite_eq_left h]
  rw [show (⟨collarMap c z, h⟩ : c.neighborhood) = c.toHomeomorph z from rfl,
    c.toHomeomorph.symm_apply_apply]

private theorem assemble_near (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) (z : CollarSource S)
    (hz : z.2.val ≤ 1 / 8) :
    assemble c e side A (collarMap c z) =
      Fin.snoc (Fin.append (e z.1) (0 : Euclidean (m + 1))) (endTime (side z.1) z.2.val) := by
  rw [assemble_on, (cutoff_eq_zero _).mpr hz, weight_near (by linarith : z.2.val ≤ 1 / 4),
    height_near _ (by linarith : z.2.val ≤ 1 / 4)]
  have hzero : Fin.cons (0 : ℝ) (0 : Euclidean m) = (0 : Euclidean (m + 1)) := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  simp only [pack, one_smul, zero_smul, hzero]

/-- The image of the closed time interval up to one half is compact. Its
complement gives a neighborhood on which the outer formula holds. -/
private theorem assemble_far [CompactSpace (boundary S)] [T2Space W]
    (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) {p : W} (hp : p ∉ c.neighborhood) :
    assemble c e side A =ᶠ[𝓝 p] (fun x => pack 0 1 (A x) (1 / 2)) := by
  let K : Set (CollarSource S) := {z | z.2.val ≤ 1 / 2}
  have hK : IsCompact K := by
    have htime : IsCompact {t : CollarTime | t.val ≤ 1 / 2} := by
      apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      convert (isCompact_Icc : IsCompact (Icc (0 : ℝ) (1 / 2))) using 1
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property.1, hx⟩
      · intro ht
        exact ⟨⟨t, ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩, ht.2, rfl⟩
    have hKeq : K = (univ : Set (boundary S)) ×ˢ {t : CollarTime | t.val ≤ 1 / 2} := by
      ext z; simp [K]
    rw [hKeq]
    exact isCompact_univ.prod htime
  have hclosed := (hK.image (collarMap_open c).continuous).isClosed
  have hx : p ∉ collarMap c '' K := by
    rintro ⟨z, _, rfl⟩
    exact hp (c.toHomeomorph z).property
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with x hx
  by_cases h : x ∈ c.neighborhood
  · let z := c.toHomeomorph.symm ⟨x, h⟩
    have hz : collarMap c z = x :=
      congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨x, h⟩)
    have ht : 1 / 2 ≤ z.2.val := le_of_not_ge (fun ht => hx ⟨z, ht, hz⟩)
    rw [← hz, assemble_on, cutoff_far ht, weight_far ht, height_far _ ht, zero_smul]
  · simp [assemble, h]

private theorem endTime_involutive (s : Bool) (t : ℝ) : endTime s (endTime s t) = t := by
  cases s <;> simp [endTime]

private theorem short_time_injective {s r : Bool} {t v : ℝ}
    (ht : t ≤ 1 / 8) (hv : v ≤ 1 / 8) (he : endTime s t = endTime r v) :
    s = r ∧ t = v := by
  cases s <;> cases r <;> simp [endTime] at he ⊢ <;> linarith

private theorem assemble_unscale (c : SmoothCollar S) {e : boundary S → Euclidean q}
    {side : boundary S → Bool} {A : W → Euclidean m} {p : W}
    (hp : marker (q := q) (m := m) (assemble c e side A p) ≠ 0) :
    unscale (q := q) (m := m) (assemble c e side A p) = A p := by
  by_cases h : p ∈ c.neighborhood
  · let z := c.toHomeomorph.symm ⟨p, h⟩
    have hz : collarMap c z = p :=
      congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p, h⟩)
    rw [← hz, assemble_on, marker_pack] at hp
    rw [← hz, assemble_on, unscale_pack _ hp]
  · simp only [assemble, dite_eq_right h]
    exact unscale_pack _ one_ne_zero _ _

private theorem assemble_injective (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) (hA : Function.Injective A)
    (he : ∀ x y, side x = side y → e x = e y → x = y) :
    Function.Injective (assemble c e side A) := by
  intro x y h
  have hmark := congrArg (marker (q := q) (m := m)) h
  by_cases hzero : marker (q := q) (m := m) (assemble c e side A x) = 0
  · have get (p : W) (hp : marker (q := q) (m := m) (assemble c e side A p) = 0) :
        ∃ z : CollarSource S, collarMap c z = p ∧ z.2.val ≤ 1 / 8 := by
      by_cases hpU : p ∈ c.neighborhood
      · let z := c.toHomeomorph.symm ⟨p, hpU⟩
        have hz : collarMap c z = p :=
          congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p, hpU⟩)
        refine ⟨z, hz, (cutoff_eq_zero _).mp ?_⟩
        rwa [← hz, assemble_on, marker_pack] at hp
      · simp [assemble, hpU] at hp
    obtain ⟨z, rfl, hz⟩ := get x hzero
    obtain ⟨v, rfl, hv⟩ := get y (hmark ▸ hzero)
    rw [assemble_near c e side A z hz, assemble_near c e side A v hv] at h
    have hh := congrArg (fun w : Euclidean (q + (m + 1) + 1) => w (Fin.last _)) h
    simp only [Fin.snoc_last] at hh
    obtain ⟨hs, ht⟩ := short_time_injective hz hv hh
    have hb := congrArg (horizontal (q := q) (k := m + 1)) h
    simp only [horizontal_pack] at hb
    exact congrArg (collarMap c) (Prod.ext (he z.1 v.1 hs hb) (Subtype.ext ht))
  · exact hA ((assemble_unscale c hzero).symm.trans
      ((congrArg (unscale (q := q) (m := m)) h).trans (assemble_unscale c (hmark ▸ hzero))))

end Construction

section LocalCoordinates

variable {n q m : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
  {S : Manifold (n + 1) a W}
  {e : boundary S → Euclidean q} {side : boundary S → Bool}
  {A : W → Euclidean m}

private theorem collar_head (d : ModelChart (n + 1) a W)
    (b : ModelChart n .euclidean (boundary S)) (hb : IsFaceRestriction S d b)
    {z : CollarSource S} (hz : z.1 ∈ b.source) :
    Fin.init (collarCoordinates d z) = (b z.1).val := by
  funext i
  rw [hb.2.2 z.1 hz i]
  simp only [collarCoordinates, Fin.init_snoc]
  rfl

private theorem collar_side_eventually (hs : Continuous side) (z : CollarSource S) :
    ∀ᶠ y : CollarSource S in 𝓝 z, side y.1 = side z.1 :=
  (hs.comp continuous_fst).continuousAt.preimage_mem_nhds
    (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))

private theorem assemble_ext_on (c : SmoothCollar S) (z : CollarSource S)
    (d₀ d : ModelChart (n + 1) a W)
    (hd₀ : d₀ ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hz : z.1.val ∈ d₀.source) (hp : collarMap c z ∈ d.source)
    (b : ModelChart n .euclidean (boundary S)) (hb : IsFaceRestriction S d₀ b)
    (he : LocalCoordinateExtension ⊤ (fun x => (b x).val) e z.1)
    (hA : LocalCoordinateExtension ⊤ (fun x => (d x).val) A (collarMap c z))
    (hs : Continuous side) :
    LocalCoordinateExtension ⊤ (fun x => (d x).val) (assemble c e side A) (collarMap c z) := by
  let ι : CollarSource S → Euclidean (n + 1) := collarCoordinates d₀
  have hzc : z.1 ∈ b.source := by rw [hb.1]; exact hz
  have hbext : LocalCoordinateExtension ⊤ ι (fun y => (b y.1).val) z := by
    apply (extension_of_contDiff ι Fin.init (contDiff_pi.mpr (fun i =>
      contDiff_apply ℝ _ i.castSucc)) z).congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (b.open_source.mem_nhds hzc)] with y hy
    exact collar_head d₀ b hb hy
  have he' : LocalCoordinateExtension ⊤ ι (e ∘ Prod.fst) z :=
    (he.precomp continuous_fst.continuousAt rfl).comp hbext
  have hA' : LocalCoordinateExtension ⊤ ι (A ∘ collarMap c) z :=
    (hA.precomp (collarMap_open c).continuous.continuousAt rfl).comp
      (c.smooth_forward d₀ d hd₀ hd z hz hp)
  have hex : LocalCoordinateExtension ⊤ ι (assemble c e side A ∘ collarMap c) z := by
    obtain ⟨U, hU, hzU, F, hF, hFeq⟩ := he'
    obtain ⟨V, hV, hzV, G, hG, hGeq⟩ := hA'
    let t : Euclidean (n + 1) → ℝ := fun x => x (Fin.last n)
    let P : Euclidean (n + 1) × (Euclidean q × Euclidean m) →
        Euclidean (q + (m + 1) + 1) := fun x =>
      pack (weight (t x.1) • x.2.1) (cutoff (t x.1)) x.2.2
        (collarHeight (side z.1) (t x.1))
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclidean (n + 1) ×
        (Euclidean q × Euclidean m) => t x.1) := (contDiff_apply ℝ _ _).comp contDiff_fst
    have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
      smooth_pack' ((smooth_weight.comp ht).smul (contDiff_fst.comp contDiff_snd))
        (smooth_cutoff.comp ht) (contDiff_snd.comp contDiff_snd)
        ((smooth_collarHeight (side z.1)).comp ht)
    refine ⟨U ∩ V, hU.inter hV, ⟨hzU, hzV⟩, (fun x => P (x, F x, G x)), ?_, ?_⟩
    · exact hP.comp_contDiffOn (contDiffOn_id.prodMk
        ((hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right)))
    · filter_upwards [hFeq, hGeq, collar_side_eventually hs z] with y hfy hgy hsy
      change F (ι y) = e y.1 at hfy
      change G (ι y) = A (collarMap c y) at hgy
      simp only [P, hfy, hgy, ← hsy, Function.comp_apply, assemble_on]
      have hlast : t (ι y) = y.2.val := Fin.snoc_last _ _
      rw [hlast]
  have hc : LocalCoordinateExtension ⊤ ((fun x => (d x).val) ∘ collarMap c) ι z :=
    (SmoothManifolds.LocalCoordinateExtension.precomp
      (c.smooth_inverse d d₀ hd hd₀ (c.toHomeomorph z) hp
        (by rwa [c.toHomeomorph.symm_apply_apply]))
      c.toHomeomorph.continuous.continuousAt rfl).congr
        (Eventually.of_forall (fun y => congrArg (collarCoordinates d₀)
          (c.toHomeomorph.symm_apply_apply y)))
  exact extension_of_openEmbedding (collarMap_open c) _ _ z (hex.comp hc)

private theorem assemble_inv_near (c : SmoothCollar S) (z : CollarSource S)
    (d₀ d : ModelChart (n + 1) a W)
    (hd₀ : d₀ ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hz : z.1.val ∈ d₀.source) (hp : collarMap c z ∈ d.source)
    (b : ModelChart n .euclidean (boundary S)) (hb : IsFaceRestriction S d₀ b)
    (he : LocalCoordinateExtension ⊤ e (fun x => (b x).val) z.1)
    (hs : Continuous side) (ht : z.2.val < 1 / 4) :
    LocalCoordinateExtension ⊤ (assemble c e side A) (fun x => (d x).val) (collarMap c z) := by
  let j : CollarSource S → Euclidean (q + (m + 1) + 1) := assemble c e side A ∘ collarMap c
  have hnear : ∀ᶠ y : CollarSource S in 𝓝 z, y.2.val < 1 / 4 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (gt_mem_nhds ht)
  have hh : LocalCoordinateExtension ⊤ j (e ∘ Prod.fst) z := by
    apply (extension_of_contDiff j (horizontal (q := q) (k := m + 1))
      (contDiff_pi.mpr (fun i => contDiff_apply ℝ _ (Fin.castSucc (Fin.castAdd _ i)))) z).congr
    filter_upwards [hnear] with y hy
    simp only [Function.comp_apply, j, assemble_on, pack, horizontal_pack, weight_near hy.le,
      one_smul]
  have hb' := (he.precomp continuous_fst.continuousAt rfl).comp hh
  let t : Euclidean (q + (m + 1) + 1) → Euclidean 1 :=
    fun v _ => endTime (side z.1) (v (Fin.last _))
  have ht' : LocalCoordinateExtension ⊤ j (fun y (_ : Fin 1) => y.2.val) z := by
    apply (extension_of_contDiff j t
      (contDiff_pi.mpr fun _ => (smooth_endTime (side z.1)).comp
        (contDiff_apply ℝ _ (Fin.last _))) z).congr
    filter_upwards [hnear, collar_side_eventually hs z] with y hy hsy
    funext i
    simp only [t, Function.comp_apply, j, assemble_on, pack, Fin.snoc_last,
      height_near _ hy.le, ← hsy, endTime_involutive]
  let F : Euclidean n × Euclidean 1 → Euclidean (n + 1) := fun v => Fin.snoc v.1 (v.2 0)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simpa only [F, Fin.snoc_last, Function.comp_def] using
        (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp
          (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (Prod.snd : Euclidean n × Euclidean 1 → _))
    · simpa only [F, Fin.snoc_castSucc, Function.comp_def] using
        (contDiff_apply ℝ (fun _ : Fin n => ℝ) l).comp
          (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : Euclidean n × Euclidean 1 → _))
  have hc : LocalCoordinateExtension ⊤ j (collarCoordinates d₀) z := by
    apply (extension_combine hb' ht' F hF).congr
    have hz' : z.1 ∈ b.source := by rw [hb.1]; exact hz
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (b.open_source.mem_nhds hz')] with y hy
    change Fin.snoc (b y.1).val y.2.val = collarCoordinates d₀ y
    rw [← collar_head d₀ b hb hy]
    simpa only [collarCoordinates, Fin.snoc_last] using
      Fin.snoc_init_self (collarCoordinates d₀ y)
  exact extension_of_openEmbedding (collarMap_open c) _ _ z
    (SmoothManifolds.LocalCoordinateExtension.comp (c.smooth_forward d₀ d hd₀ hd z hz hp) hc)

end LocalCoordinates

section Verification

variable {n q m : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
  {S : Manifold n a W} {e : boundary S → Euclidean q}
  {side : boundary S → Bool} {A : W → Euclidean m}

private theorem assemble_inv_aux (c : SmoothCollar S) {p : W}
    (d : ModelChart n a W) (hd : p ∈ d.source)
    (hf : LocalCoordinateExtension ⊤ (fun x => (d x).val) (assemble c e side A) p)
    (hmark : marker (q := q) (m := m) (assemble c e side A p) ≠ 0)
    (hA : LocalCoordinateExtension ⊤ A (fun x => (d x).val) p) :
    LocalCoordinateExtension ⊤ (assemble c e side A) (fun x => (d x).val) p := by
  let j := assemble c e side A
  let U : Set (Euclidean (q + (m + 1) + 1)) := {x | marker (q := q) (m := m) x ≠ 0}
  have hc : Continuous (marker (q := q) (m := m)) := continuous_apply _
  have hU : IsOpen U := isOpen_ne_fun hc continuous_const
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (unscale (q := q) (m := m)) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℝ _ _).contDiffOn.div (contDiff_apply ℝ _ _).contDiffOn
      (fun _ hx => hx)
  have hj : ContinuousAt j p := by
    obtain ⟨V, hV, hpV, F, hF, hFeq⟩ := hf
    have hd' : ContinuousAt (fun x => (d x).val) p :=
      continuous_subtype_val.continuousAt.comp (d.continuousAt hd)
    have hFC : ContinuousAt F (d p).val := hF.continuousOn.continuousAt (hV.mem_nhds hpV)
    exact (ContinuousAt.comp' (f := fun x : W => (d x).val) (x := p) hFC hd').congr hFeq
  apply hA.comp
  refine ⟨U, hU, hmark, unscale, hcd, ?_⟩
  filter_upwards [hj.preimage_mem_nhds (hU.mem_nhds hmark)] with x hx
  exact assemble_unscale c hx

private theorem assemble_height (c : SmoothCollar S) (e : boundary S → Euclidean q)
    (side : boundary S → Bool) (A : W → Euclidean m) (p : W) :
    let t := assemble c e side A p (Fin.last _)
    t ∈ Icc (0 : ℝ) 1 ∧
    (t = 0 ↔ ∃ b : boundary S, b.val = p ∧ side b = false) ∧
    (t = 1 ↔ ∃ b : boundary S, b.val = p ∧ side b = true) := by
  dsimp only
  have atBoundary (b : boundary S) :
      assemble c e side A b.val (Fin.last _) = endTime (side b) 0 := by
    have hz := assemble_near c e side A (b, timeZero)
      (show (timeZero : ℝ) ≤ 1 / 8 by norm_num [timeZero])
    change assemble c e side A (c.toHomeomorph (b, timeZero)).val = _ at hz
    rw [c.zero_section] at hz
    exact congrArg (fun v : Euclidean (q + (m + 1) + 1) => v (Fin.last _)) hz |>.trans
      (Fin.snoc_last _ _)
  have h0 (h : ∃ b : boundary S, b.val = p ∧ side b = false) :
      assemble c e side A p (Fin.last _) = 0 := by
    obtain ⟨b, rfl, hb⟩ := h
    simp [atBoundary, hb, endTime]
  have h1 (h : ∃ b : boundary S, b.val = p ∧ side b = true) :
      assemble c e side A p (Fin.last _) = 1 := by
    obtain ⟨b, rfl, hb⟩ := h
    simp [atBoundary, hb, endTime]
  refine ⟨?_, ⟨?_, h0⟩, ⟨?_, h1⟩⟩
  all_goals
    by_cases hp : p ∈ c.neighborhood
    · let z := c.toHomeomorph.symm ⟨p, hp⟩
      have hz : collarMap c z = p :=
        congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p, hp⟩)
      by_cases ht : z.2.val = 0
      · have heq : z.2 = timeZero := Subtype.ext ht
        have hb : z.1.val = p := by
          rw [← hz]
          change z.1.val = (c.toHomeomorph (z.1, z.2)).val
          rw [heq, c.zero_section]
        rw [← hb, atBoundary]
        cases hside : side z.1 <;> simp [endTime, hside]
      · have hI := height_interior (side z.1)
          (lt_of_le_of_ne z.2.property.1 (Ne.symm ht)) z.2.property.2
        rw [← hz, assemble_on]
        simp only [pack, Fin.snoc_last]
        first | exact ⟨hI.1.le, hI.2.le⟩ | exact fun h => (hI.1.ne h.symm).elim |
          exact fun h => (hI.2.ne h).elim
    · rw [assemble, dite_eq_right hp]
      simp only [pack, Fin.snoc_last]
      norm_num

end Verification

/-- A cutoff coordinate and the scaled auxiliary embedding recover the
auxiliary chart wherever the cutoff is nonzero. Where the cutoff vanishes,
the horizontal and height coordinates recover the collar chart on a neighborhood. -/
theorem bordismEmbedding : bordismEmbeddingType.{u} := by
  intro n q a W _ _ S B hB E hE e side he hei hs hsep
  obtain ⟨_, _, _, ⟨c⟩⟩ := JointGeometry.Collars.collarExists S
  let : CompactSpace (boundary S) := boundaryCompact S
  let := S.topologicalManifold.hausdorff
  let m := 2 * n + 1
  obtain ⟨D, hD, A, hA⟩ := compactEuclideanEmbedding (q := m) S le_rfl
  obtain ⟨T, hT⟩ := euclideanAtlasExists (q + (m + 1) + 1)
  let j := assemble c e side A
  have hJ : JointGeometry.Smooth.IsSmoothEmbedding S T j := by
    apply embed_of_local_inverse S T hT j (assemble_injective c e side A hA.2.1 hsep)
    intro p
    obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
    refine ⟨d, hd, hp, ?_⟩
    have hAext : LocalCoordinateExtension ⊤ (fun x => (d x).val) A p :=
      (hA.1 p).2 d hd (euclideanChart m) hD hp (mem_univ _)
    have hAinv : LocalCoordinateExtension ⊤ A (fun x => (d x).val) p :=
      SmoothManifolds.TransversePreimage.immersion_coordinate_retraction S D A hA.1 p
        (hA.2.2.1 p) d (euclideanChart m) hd hD hp (mem_univ _)
    by_cases hU : p ∈ c.neighborhood
    · let z := c.toHomeomorph.symm ⟨p, hU⟩
      have hz : collarMap c z = p :=
        congrArg Subtype.val (c.toHomeomorph.apply_symm_apply ⟨p, hU⟩)
      cases n with
      | zero => exact False.elim (by
          have h : z.1.val ∈ boundary S := z.1.property
          rw [boundaryZero S] at h
          exact h)
      | succ n =>
        obtain ⟨d₀, hd₀, hz₀⟩ := S.smoothStructure.property.1.1 z.1.val
        obtain ⟨b, hb, hface⟩ := hB d₀ hd₀ ⟨⟨z.1, hz₀⟩⟩
        have hbz : z.1 ∈ b.source := by rw [hface.1]; exact hz₀
        rw [← hz] at hp hAext hAinv ⊢
        have hEext : LocalCoordinateExtension ⊤ (fun x => (b x).val) e z.1 :=
          (he z.1).2 b hb (euclideanChart q) hE hbz (mem_univ _)
        have hjext := assemble_ext_on c z d₀ d hd₀ hd hz₀ hp b hface hEext hAext hs
        refine ⟨hjext, ?_⟩
        by_cases ht : z.2.val < 1 / 4
        · have hEinv : LocalCoordinateExtension ⊤ e (fun x => (b x).val) z.1 :=
            SmoothManifolds.TransversePreimage.immersion_coordinate_retraction B E e he z.1
              (hei z.1) b (euclideanChart q) hb hE hbz (mem_univ _)
          exact assemble_inv_near c z d₀ d hd₀ hd hz₀ hp b hface hEinv hs ht
        · apply assemble_inv_aux c d hp hjext _ hAinv
          rw [assemble_on, marker_pack]
          exact fun heq => ht (lt_of_le_of_lt ((cutoff_eq_zero _).mp heq) (by norm_num))
    · have hfar := assemble_far c e side A hU
      have hF : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euclidean m =>
          pack (0 : Euclidean q) 1 v (1 / 2)) :=
        smooth_pack' contDiff_const contDiff_const contDiff_id contDiff_const
      have hjext := (ext_post hAext _ hF).congr hfar.symm
      exact ⟨hjext, assemble_inv_aux c d hp hjext (by simp [assemble, hU]) hAinv⟩
  refine ⟨m + 1, T, c, 1 / 8, j, hT, hJ, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact fun p => (assemble_height c e side A p).1
  · exact fun p => (assemble_height c e side A p).2.1
  · exact fun p => (assemble_height c e side A p).2.2
  · intro b t ht
    exact assemble_near c e side A (b, t) ht.le

theorem neatEmbedding : neatEmbeddingType.{u} := by
  intro n q a W _ _ S B hB E hE e he
  obtain ⟨k, T, c, ε, j, hT, hj, hε, hε', hband, h0, _, hprod⟩ :=
    bordismEmbedding S B hB E hE e (fun _ => false) he.1 he.2.2.1 continuous_const
      (fun _ _ _ h => he.2.1 h)
  refine ⟨k, T, c, ε, j, hT, hj, hε, hε', fun p => (hband p).1, ?_, ?_⟩
  · intro p
    rw [h0 p]
    exact ⟨fun ⟨b, hb, _⟩ => hb ▸ b.property, fun hp => ⟨⟨p, hp⟩, rfl, rfl⟩⟩
  · exact hprod

end JointGeometry.RelativeEmbedding
