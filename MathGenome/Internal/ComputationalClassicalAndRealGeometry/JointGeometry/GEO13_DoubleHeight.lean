import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DoubleHeight
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.DoubleHeight

open Set Filter Topology
open Smooth
open SmoothManifolds (ModelKind LocalCoordinateExtension)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MapData hiding LocalCoordinateExtension
open SmoothManifolds.CollarData (SmoothCollar timeZero)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.FiniteRegularityData
open SmoothManifolds.FiniteRegularity (coordinateDerivative_eq chartDerivative_exists)
open SmoothManifolds.MapClassData hiding IsSmoothEmbedding
open SmoothManifolds.InteriorHomotopies
open SmoothManifolds.SubmanifoldRestrictions (immersion_coordinate_recovery)
open Specs.Geo06.CollarDouble Specs.JointGeometry.GEO13_DoubleHeight
open scoped ContDiff

open private signedTime_surj unsignedTime
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarDouble
open private embed_of_local_inverse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeEmbedding

universe u

private theorem post {X : Type u} [TopologicalSpace X] {a b c : ℕ}
    {i : X → Euclidean a} {f : X → Euclidean b} {x : X}
    (h : LocalCoordinateExtension ⊤ i f x) (G : Euclidean b → Euclidean c)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    LocalCoordinateExtension ⊤ i (G ∘ f) x :=
  (extension_of_contDiff f G hG x).comp h

private theorem append_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℕ} {f : X → Euclidean a} {g : X → Euclidean b}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => Fin.append (f x) (g x)) := by
  apply contDiff_pi.mpr
  exact Fin.addCases
    (fun j => by simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin a => ℝ) j).comp hf)
    (fun j => by simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin b => ℝ) j).comp hg)

private theorem snoc_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℕ} {f : X → Euclidean a} {g : X → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (Fin.snoc (f x) (g x) : Euclidean (a + 1))) := by
  apply contDiff_pi.mpr
  exact Fin.lastCases (by simpa using hg)
    (fun j => by simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin a => ℝ) j).comp hf)

private theorem smoothAt_of_chart {X : Type u} [TopologicalSpace X] {a m : ℕ}
    {kind : ModelKind} (D : Manifold a kind X) (T : Manifold m .euclidean (Euclidean m))
    (hT : euclideanChart m ∈ T.smoothStructure.val)
    {x : X} {f : X → Euclidean m} {e : ModelChart a kind X}
    (he : e ∈ D.smoothStructure.val) (hx : x ∈ e.source)
    (h : LocalCoordinateExtension ⊤ (fun z => (e z).val) f x) :
    ManifoldSmoothAt D.smoothStructure.val T.smoothStructure.val f x := by
  have hc : ContinuousAt f x := by
    obtain ⟨U, hU, hxU, G, hG, hEq⟩ := h
    have hc : ContinuousAt (fun y => (e y).val) x :=
      continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
    exact ((hG.continuousOn.continuousAt (hU.mem_nhds hxU)).comp
      (f := fun y => (e y).val) (x := x) hc).congr hEq
  exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    D.smoothStructure.property.1 T.smoothStructure.property.1 f x).mpr
    ⟨hc, e, he, euclideanChart m, hT, hx, mem_univ _, h⟩

section Double

variable {d m : ℕ} {W : Type u} [TopologicalSpace W]
  {S : Manifold (d + 1) .halfSpace W}

private abbrev height {m : ℕ} (x : Euclidean (m + 1)) : ℝ := x (Fin.last m)

private def flipHeight (s : Bool) (x : Euclidean (m + 1)) : Euclidean (m + 1) :=
  Fin.snoc (Fin.init x) (if s then height x else -height x)

@[simp] private theorem flipHeight_height (s : Bool) (x : Euclidean (m + 1)) :
    height (flipHeight s x) = if s then height x else -height x := by simp [flipHeight, height]

private theorem flipHeight_smooth (s : Bool) : ContDiff ℝ (⊤ : ℕ∞) (@flipHeight m s) :=
  snoc_smooth (contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _))
    (by
      have h : ContDiff ℝ (⊤ : ℕ∞) (@height m) := contDiff_apply ℝ _ _
      cases s
      · exact h.neg
      · exact h)

private theorem flipHeight_involutive (s : Bool) : Function.Involutive (@flipHeight m s) := by
  intro x
  unfold flipHeight
  rw [Fin.init_snoc]
  change Fin.snoc (Fin.init x) (if s then height (flipHeight s x)
    else -height (flipHeight s x)) = x
  rw [flipHeight_height]
  cases s <;> simp [height]

private def glue (f : W → Euclidean (m + 1)) (h : ∀ w ∈ boundary S, height (f w) = 0) :
    Double S → Euclidean (m + 1) :=
  Quotient.lift (fun z : Bool × W => flipHeight z.1 (f z.2)) (by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨hxy, hst⟩
    change x = y at hxy
    subst y
    rcases hst with hst | hst
    · change s = t at hst
      subst t
      rfl
    · cases s <;> cases t <;> simp [flipHeight, h x hst])

@[simp] private theorem glue_copy (f : W → Euclidean (m + 1))
    (h : ∀ w ∈ boundary S, height (f w) = 0) (s : Bool) (w : W) :
    glue (S := S) f h (copy S s w) = flipHeight s (f w) := rfl

private theorem glue_injective {f : W → Euclidean (m + 1)} (hf : Function.Injective f)
    (hn : ∀ w, 0 ≤ height (f w))
    (hz : ∀ w, height (f w) = 0 ↔ w ∈ boundary S) :
    Function.Injective (glue (S := S) f (fun w hw => (hz w).mpr hw)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨s, w⟩ ⟨t, v⟩ h
  change flipHeight s (f w) = flipHeight t (f v) at h
  have hH := congrArg height h
  have hI := congrArg Fin.init h
  simp only [flipHeight_height] at hH
  simp only [flipHeight, Fin.init_snoc] at hI
  have hh : height (f w) = height (f v) := by
    cases s <;> cases t <;> simp at hH <;> linarith [hn w, hn v]
  have hwv : w = v := hf (by
    rw [← Fin.snoc_init_self (f w), ← Fin.snoc_init_self (f v)]
    exact congrArg₂ Fin.snoc hI hh)
  subst v
  apply Quotient.sound
  refine ⟨rfl, ?_⟩
  by_cases hst : s = t
  · exact Or.inl hst
  · right
    apply (hz w).mp
    cases s <;> cases t
    · exact (hst rfl).elim
    · simp at hH; linarith [hn w]
    · simp at hH; linarith [hn w]
    · exact (hst rfl).elim

private theorem glue_height_zero {f : W → Euclidean (m + 1)}
    (hz : ∀ w, height (f w) = 0 ↔ w ∈ boundary S) (x : Double S) :
    height (glue (S := S) f (fun w hw => (hz w).mpr hw) x) = 0 ↔ x ∈ seam S := by
  refine Quotient.inductionOn x ?_
  rintro ⟨s, w⟩
  change height (flipHeight s (f w)) = 0 ↔ copy S s w ∈ seam S
  rw [flipHeight_height]
  have hs : copy S s w ∈ seam S ↔ w ∈ boundary S := by
    constructor
    · rintro ⟨v, hv, he⟩
      have h : v = w := (Quotient.exact he).1
      exact h ▸ hv
    · intro hw
      exact ⟨w, hw, Quotient.sound ⟨rfl, Or.inr hw⟩⟩
  rw [hs, ← hz]
  cases s <;> simp

private theorem glue_collar {q k : ℕ} {f : W → Euclidean (q + k + 1)}
    {c : SmoothCollar S} (j : SignedCollar c) {ε : ℝ} {e : boundary S → Euclidean q}
    (hz : ∀ w ∈ boundary S, height (f w) = 0)
    (h : ∀ (b : boundary S) (t : SmoothManifolds.CollarData.CollarTime), t.val < ε →
      f (c.toHomeomorph (b, t)).val = Fin.snoc (Fin.append (e b) (0 : Euclidean k)) t.val)
    (b : boundary S) (t : Ioo (-1 : ℝ) 1) (ht : |t.val| < ε) :
    glue f hz (j.toHomeomorph (b, t)).val =
      Fin.snoc (Fin.append (e b) (0 : Euclidean k)) t.val := by
  obtain ⟨s, hs⟩ := signedTime_surj t
  have htime : (unsignedTime t).val < ε := ht
  conv_lhs => rw [← hs, j.on_copy, glue_copy, h b _ htime]
  conv_rhs => rw [← hs]
  cases s <;> simp [flipHeight, height, signedTime, reflectTime]

private theorem bulk_coordinates {f : W → Euclidean (m + 1)}
    {D : Manifold (d + 1) .euclidean (Double S)} {T : Manifold (m + 1) .euclidean _}
    (hT : euclideanChart (m + 1) ∈ T.smoothStructure.val)
    {c : SmoothCollar S} {j : SignedCollar c} (hD : IsDoubleAtlas j D)
    (hCopy : ∀ s, IsClosedEmbedding (copy S s)) (hf : IsSmoothEmbedding S T f)
    (hz : ∀ w ∈ boundary S, height (f w) = 0) (s : Bool) (w : W) (hw : w ∉ boundary S) :
    ∃ a ∈ D.smoothStructure.val, copy S s w ∈ a.source ∧
      LocalCoordinateExtension ⊤ (fun x => (a x).val) (glue f hz) (copy S s w) ∧
      LocalCoordinateExtension ⊤ (glue f hz) (fun x => (a x).val) (copy S s w) := by
  obtain ⟨e, he, hwe⟩ := S.smoothStructure.property.1.1 w
  obtain ⟨a, ha, hsrc, hcoord⟩ := hD.bulk_charts s e he
  let U := e.source \ boundary S
  let u : U := ⟨w, hwe, hw⟩
  let i : U → Double S := copy S s ∘ Subtype.val
  have hi : IsOpenEmbedding i := by
    refine ⟨(hCopy s).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have : range i = a.source := by
      rw [hsrc]
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
        fun ⟨x, hx, heq⟩ => ⟨⟨x, hx⟩, heq⟩⟩
    exact this ▸ a.open_source
  have hEq : (fun x : U => (a (i x)).val) = fun x => (e x.val).val :=
    funext (fun x => hcoord x.val x.property)
  have hSide : (glue f hz ∘ i) = fun x => flipHeight s (f x.val) := rfl
  have hE : LocalCoordinateExtension ⊤ (fun x => (e x).val) f w :=
    (hf.1 w).2 e he (euclideanChart _) hT hwe (mem_univ _)
  have hInv : LocalCoordinateExtension ⊤ f (fun x => (e x).val) w :=
    immersion_coordinate_recovery S T f hf.1 hf.2.2.1 w e _ he hT hwe (mem_univ _)
  refine ⟨a, ha, hsrc ▸ ⟨w, ⟨hwe, hw⟩, rfl⟩, ?_, ?_⟩
  · apply extension_of_openEmbedding hi _ _ u
    change LocalCoordinateExtension ⊤ (fun x : U => (a (i x)).val) (glue f hz ∘ i) u
    rw [hEq, hSide]
    exact (post hE _ (flipHeight_smooth s)).precomp continuous_subtype_val.continuousAt rfl
  · apply extension_of_openEmbedding hi _ _ u
    change LocalCoordinateExtension ⊤ (glue f hz ∘ i) (fun x : U => (a (i x)).val) u
    rw [hEq, hSide]
    have hBack : LocalCoordinateExtension ⊤ (fun x => flipHeight s (f x)) f w :=
      (extension_of_contDiff _ _ (flipHeight_smooth s) w).congr
        (Eventually.of_forall (fun x => flipHeight_involutive s (f x)))
    exact (hInv.comp hBack).precomp continuous_subtype_val.continuousAt rfl

private theorem seam_coordinates {q k : ℕ}
    {B : Manifold d .euclidean (boundary S)} (hB : HasInducedBoundaryCharts (d + 1) S B)
    {D : Manifold (d + 1) .euclidean (Double S)} {E : Manifold q .euclidean (Euclidean q)}
    (hE : euclideanChart q ∈ E.smoothStructure.val)
    {c : SmoothCollar S} {j : SignedCollar c} (hD : IsDoubleAtlas j D)
    {e : boundary S → Euclidean q} (he : IsSmoothEmbedding B E e)
    {F : Double S → Euclidean (q + k + 1)} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ b t, |t.val| < ε → F (j.toHomeomorph (b, t)).val =
      Fin.snoc (Fin.append (e b) (0 : Euclidean k)) t.val)
    (b : boundary S) :
    ∃ a ∈ D.smoothStructure.val, copy S true b.val ∈ a.source ∧
      LocalCoordinateExtension ⊤ (fun x => (a x).val) F (copy S true b.val) ∧
      LocalCoordinateExtension ⊤ F (fun x => (a x).val) (copy S true b.val) ∧
      (height ∘ F) =ᶠ[𝓝 (copy S true b.val)] fun x => (a x).val (Fin.last d) := by
  let Z := boundary S × Ioo (-1 : ℝ) 1
  let z : Z := (b, signedTime true timeZero)
  let i : Z → Double S := Subtype.val ∘ j.toHomeomorph
  have hi : IsOpenEmbedding i :=
    j.isOpen_image.isOpenEmbedding_subtypeVal.comp j.toHomeomorph.isOpenEmbedding
  have hzero : (z.2 : ℝ) = 0 := rfl
  have hiz : i z = copy S true b.val := by
    change (j.toHomeomorph (b, signedTime true timeZero)).val = _
    rw [j.on_copy, c.zero_section]
  obtain ⟨w, hw, hwb⟩ := S.smoothStructure.property.1.1 b.val
  obtain ⟨a, ha, hsrc, hcoord⟩ := hD.signed_charts w hw
  obtain ⟨v, hv, hface⟩ := hB w hw ⟨⟨b, hwb⟩⟩
  have hbv : b ∈ v.source := hface.1.symm ▸ hwb
  have hza : i z ∈ a.source := hsrc ▸ ⟨z, hwb, rfl⟩
  let A : Z → Euclidean (d + 1) := fun y => (a (i y)).val
  let H : Z → Euclidean (q + k + 1) := F ∘ i
  let t : Z → ℝ := fun y => y.2.val
  have hA : A =ᶠ[𝓝 z] fun y => Fin.snoc (v y.1).val (t y) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (v.open_source.mem_nhds hbv)] with y hy
    have hyn : y.1.val ∈ w.source := by
      change y.1 ∈ v.source at hy
      rw [hface.1] at hy
      exact hy
    change (a (j.toHomeomorph y).val).val = _
    rw [hcoord y hyn]
    funext l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp [signedCoordinates, t]
    · have hlt : l.val ≠ d := Nat.ne_of_lt l.isLt
      simp [signedCoordinates, hlt, hface.2.2 y.1 hy l]
  have hH : H =ᶠ[𝓝 z] fun y => Fin.snoc (Fin.append (e y.1) (0 : Euclidean k)) (t y) := by
    have hc : Continuous fun y : Z => |t y| :=
      (continuous_subtype_val.comp continuous_snd).abs
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds
      (show |t z| < ε by simpa [t, hzero] using hε))] with y hy
    exact hF y.1 y.2 hy
  have hInit : LocalCoordinateExtension ⊤ A (fun y => (v y.1).val) z :=
    (extension_of_contDiff A Fin.init (contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)) z).congr
      (by filter_upwards [hA] with y hy; simp [hy])
  have hForward : LocalCoordinateExtension ⊤ (fun x => (v x).val) e b :=
    (he.1 b).2 v hv (euclideanChart _) hE hbv (mem_univ _)
  have hReverse := immersion_coordinate_recovery B E e he.1 he.2.2.1 b v _ hv hE hbv (mem_univ _)
  have hFE : LocalCoordinateExtension ⊤ A (e ∘ Prod.fst) z :=
    (hForward.precomp continuous_fst.continuousAt rfl).comp hInit
  let takeFirst (x : Euclidean (q + k + 1)) : Euclidean q :=
    fun l => x (Fin.castSucc (Fin.castAdd k l))
  have hTake : LocalCoordinateExtension ⊤ H (e ∘ Prod.fst) z :=
    (extension_of_contDiff H takeFirst (contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _)) z).congr
      (by filter_upwards [hH] with y hy; funext l; simp [takeFirst, hy])
  have hHR : LocalCoordinateExtension ⊤ H (fun y => (v y.1).val) z :=
    (hReverse.precomp continuous_fst.continuousAt rfl).comp hTake
  have h1 : LocalCoordinateExtension ⊤ A H z := by
    refine (extension_combine hFE (SmoothManifolds.LocalCoordinateExtension.self ⊤ A z)
      (fun x => Fin.snoc (Fin.append x.1 (0 : Euclidean k)) (height x.2))
      (snoc_smooth (append_smooth contDiff_fst contDiff_const)
        ((contDiff_apply ℝ _ _).comp contDiff_snd))).congr ?_
    filter_upwards [hA, hH] with y hy hy'
    simp [height, hy, hy']
  have h2 : LocalCoordinateExtension ⊤ H A z := by
    refine (extension_combine hHR (SmoothManifolds.LocalCoordinateExtension.self ⊤ H z)
      (fun x => Fin.snoc x.1 (height x.2))
      (snoc_smooth contDiff_fst ((contDiff_apply ℝ _ _).comp contDiff_snd))).congr ?_
    filter_upwards [hA, hH] with y hy hy'
    simp [height, hy, hy']
  rw [← hiz]
  refine ⟨a, ha, hza, extension_of_openEmbedding hi _ _ z h1,
    extension_of_openEmbedding hi _ _ z h2, ?_⟩
  rw [← hi.map_nhds_eq z]
  change ∀ᶠ y in 𝓝 z, height (H y) = (A y) (Fin.last d)
  filter_upwards [hH, hA] with y hy hy'
  simp [height, hy, hy']

private theorem regular_height {X : Type u} [TopologicalSpace X] {n : ℕ}
    (D : Manifold (n + 1) .euclidean X) (L : Manifold 1 .euclidean (Euclidean 1))
    (hL : euclideanChart 1 ∈ L.smoothStructure.val)
    (f : X → Euclidean 1) (hf : Smooth.IsSmoothMap D L f) (x : X) (a : ModelChart (n + 1) .euclidean X)
    (ha : a ∈ D.smoothStructure.val) (hx : x ∈ a.source)
    (h : f =ᶠ[𝓝 x] fun y _ => (a y).val (Fin.last n)) :
    IsSubmersionAt D L f x := by
  let G : Euclidean (n + 1) →L[ℝ] Euclidean 1 :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.proj (Fin.last n))
  have hEq : (fun y => G (a y).val) =ᶠ[𝓝 x] f := h.symm
  have hone := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf
  apply (SmoothManifolds.MapClasses.chart_invariants D L f hone x a _ ha hL hx (mem_univ _)).2.2.mpr
  have hder : chartDerivative a (euclideanChart 1) f x = G :=
    coordinateDerivative_eq a _ x hx _ ⟨G, G.hasFDerivAt, hEq⟩
  rw [hder]
  intro v
  refine ⟨fun _ => v 0, ?_⟩
  funext i
  exact congrArg v (Subsingleton.elim 0 i)

end Double

section BoundaryEmbedding

variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
  {d q a : ℕ} (B : Manifold d .euclidean X)
  (E : Manifold q .euclidean (Euclidean q)) (hE : euclideanChart q ∈ E.smoothStructure.val)
  (A : Manifold a .euclidean (Euclidean a)) (hA : euclideanChart a ∈ A.smoothStructure.val)

include hE in
omit [CompactSpace X] in
private theorem projected_immersion {m : ℕ} (T : Manifold m .euclidean (Euclidean m))
    (hT : euclideanChart m ∈ T.smoothStructure.val) {f : X → Euclidean m}
    (hf : Smooth.IsSmoothMap B T f) {p : X → Euclidean q} {x : X}
    (hp : IsImmersionAt B E p x)
    (pr : Euclidean m → Euclidean q) (hpr : ContDiff ℝ (⊤ : ℕ∞) pr)
    (hEq : pr ∘ f =ᶠ[𝓝 x] p) : IsImmersionAt B T f x := by
  obtain ⟨b, hb, hx⟩ := B.smoothStructure.property.1.1 x
  obtain ⟨_, U, V, L, hL, hi⟩ := hp
  have hpi : Function.Injective (chartDerivative b (euclideanChart q) p x) :=
    (SmoothManifolds.MapClasses.differential_chart_invariants B E p x U V b
      (euclideanChart q) hb hE hx (mem_univ _) L hL).2.1.mp hi
  obtain ⟨G, hG, heG⟩ := chartDerivative_exists ⊤ le_top b (euclideanChart m) f x
    ((hf x).2 b hb (euclideanChart m) hT hx (mem_univ _))
  have hd := (hpr.differentiable (by simp) _).hasFDerivAt.comp _ hG
  have hder : chartDerivative b (euclideanChart q) p x = _ :=
    coordinateDerivative_eq b _ x hx _ ⟨pr ∘ G, hd, (heG.fun_comp pr).trans hEq⟩
  apply (SmoothManifolds.MapClasses.chart_invariants B T f
    (SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf)
    x b _ hb hT hx (mem_univ _)).2.1.mpr
  intro v w hvw
  apply hpi
  rw [hder]
  exact congrArg (fderiv ℝ pr (G (b x).val)) hvw

include hE hA in
private theorem boundary_embedding
    (T : Manifold (q + (a + 1)) .euclidean (Euclidean (q + (a + 1))))
    (hT : euclideanChart (q + (a + 1)) ∈ T.smoothStructure.val)
    (side : X → Bool) (hs : Continuous side) (p : X → Euclidean q)
    (hp : InjOn p {x | side x = true})
    (hp' : ∀ x, side x = true →
      ManifoldSmoothAt B.smoothStructure.val E.smoothStructure.val p x ∧ IsImmersionAt B E p x)
    (g : X → Euclidean a) (hg : IsSmoothEmbedding B A g) :
    ∃ e : X → Euclidean (q + (a + 1)), IsSmoothEmbedding B T e ∧
      ∀ x, side x = true → e x = Fin.append (p x) (0 : Euclidean (a + 1)) := by
  let e (x : X) : Euclidean (q + (a + 1)) :=
    if side x then Fin.append (p x) (0 : Euclidean (a + 1))
    else Fin.append (0 : Euclidean q) (Fin.snoc (g x) (1 : ℝ))
  have hs' (x : X) : ∀ᶠ y in 𝓝 x, side y = side x :=
    hs.continuousAt.preimage_mem_nhds ((isOpen_discrete {side x}).mem_nhds (mem_singleton _))
  have hSmooth : Smooth.IsSmoothMap B T e := by
    intro x
    obtain ⟨b, hb, hx⟩ := B.smoothStructure.property.1.1 x
    apply smoothAt_of_chart B T hT hb hx
    by_cases h : side x = true
    · have hExt : LocalCoordinateExtension ⊤ (fun y => (b y).val) p x :=
        (hp' x h).1.2 b hb (euclideanChart q) hE hx (mem_univ _)
      refine (post hExt (fun z => Fin.append z (0 : Euclidean (a + 1)))
        (append_smooth contDiff_id contDiff_const)).congr ?_
      filter_upwards [hs' x] with y hy
      simp [e, hy, h]
    · have hExt : LocalCoordinateExtension ⊤ (fun y => (b y).val) g x :=
        (hg.1 x).2 b hb (euclideanChart a) hA hx (mem_univ _)
      refine (post hExt (fun z => Fin.append (0 : Euclidean q) (Fin.snoc z 1))
        (append_smooth contDiff_const (snoc_smooth contDiff_id contDiff_const))).congr ?_
      filter_upwards [hs' x] with y hy
      simp [e, hy, h]
  have hInj : Function.Injective e := by
    intro x y hxy
    have htag := congrArg (fun z : Euclidean (q + (a + 1)) => z ((Fin.last a).natAdd q)) hxy
    have hxys : side x = side y := by
      cases hx : side x <;> cases hy : side y
      · rfl
      · simp only [e, hx, hy, Bool.false_eq_true, ite_false, ite_true, Fin.append_right,
          Fin.snoc_last, Pi.zero_apply, one_ne_zero] at htag
      · simp only [e, hx, hy, Bool.false_eq_true, ite_false, ite_true, Fin.append_right,
          Fin.snoc_last, Pi.zero_apply, zero_ne_one] at htag
      · rfl
    by_cases h : side x = true
    · apply hp h (show side y = true by rw [← hxys, h])
      funext i
      simpa [e, h, ← hxys] using congrArg (fun z => z (i.castAdd (a + 1))) hxy
    · apply hg.2.1
      funext i
      simpa [e, h, ← hxys] using congrArg (fun z => z (i.castSucc.natAdd q)) hxy
  refine ⟨e, SmoothManifolds.ProperEmbedding.compact_injective_immersion B T e hSmooth hInj ?_,
    fun x hx => by simp [e, hx]⟩
  intro x
  by_cases h : side x = true
  · apply projected_immersion B E hE T hT hSmooth (hp' x h).2
      (fun z i => z (i.castAdd (a + 1))) (contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _))
    filter_upwards [hs' x] with y hy
    funext i
    simp [e, hy, h]
  · apply projected_immersion B A hA T hT hSmooth (hg.2.2.1 x)
      (fun z i => z (i.castSucc.natAdd q)) (contDiff_pi.mpr (fun _ => contDiff_apply ℝ _ _))
    filter_upwards [hs' x] with y hy
    funext i
    simp [e, hy, h]

end BoundaryEmbedding

/-- Double a compact bordism in Euclidean space by reflecting its neat
embedding in the height-zero hyperplane. -/
theorem doubleHeight : doubleHeightType.{u} := by
  intro d q W _ _ S B hB P hP hAlg hNs E hE onP hs p hpImage hp hp'
  let _ : CompactSpace (boundary S) := Smooth.boundaryCompact S
  obtain ⟨A, hA, g, hg⟩ := Smooth.compactEuclideanEmbedding
    B (q := 2 * d + 1) le_rfl
  let r := 2 * d + 1 + 1
  obtain ⟨U, hU⟩ := Smooth.euclideanAtlasExists (q + r)
  obtain ⟨e, he, hpadded⟩ := boundary_embedding B E hE A hA U hU onP hs p hp hp' g hg
  obtain ⟨k, T, c, ε, f, hT, hf, hε, hε', hnonneg, hz, hprod⟩ :=
    RelativeEmbedding.neatEmbedding S B hB U hU e he
  obtain ⟨j, hj⟩ := Geo06.CollarDouble.signed_collar S c
  obtain ⟨D, hD⟩ := Geo06.CollarDouble.double_atlas S c j
  obtain ⟨_, _, hCopy, hUnion, _, _, _⟩ := Geo06.CollarDouble.double_topology S
  have hCompact : IsCompact (univ : Set (Double S)) := by
    rw [← hUnion]
    exact (isCompact_range (hCopy true).continuous).union (isCompact_range (hCopy false).continuous)
  let _ : CompactSpace (Double S) := ⟨hCompact⟩
  obtain ⟨L, hL⟩ := Smooth.euclideanAtlasExists 1
  let F := glue f (fun w hw => (hz w).mpr hw)
  have hCollar := glue_collar j (fun w hw => (hz w).mpr hw) hprod
  have hZero := glue_height_zero hz
  have hSeam := seam_coordinates hB hU hD he hε hCollar
  have hEmbed : IsSmoothEmbedding D T F := by
    apply embed_of_local_inverse D T hT F (glue_injective hf.2.1 hnonneg hz)
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨s, w⟩
    change ∃ a ∈ D.smoothStructure.val, copy S s w ∈ a.source ∧
      LocalCoordinateExtension ⊤ (fun x => (a x).val) F (copy S s w) ∧
      LocalCoordinateExtension ⊤ F (fun x => (a x).val) (copy S s w)
    by_cases hw : w ∈ boundary S
    · have hEq : copy S s w = copy S true w := Quotient.sound ⟨rfl, Or.inr hw⟩
      rw [hEq]
      obtain ⟨a, ha, hxa, h1, h2, _⟩ := hSeam ⟨w, hw⟩
      exact ⟨a, ha, hxa, h1, h2⟩
    · exact bulk_coordinates hT hD hCopy hf _ s w hw
  refine ⟨r, k, c, j, D, T, L, F, e, ε, by dsimp [r]; omega,
    ⟨inferInstance, SmoothManifolds.intrinsicBoundary_euclidean D⟩,
    hD, hT, hL, hEmbed, hε, hε', hZero, ?_, ?_, ?_, hpadded, hCollar⟩
  · intro w hw
    change 0 < height (F (copy S true w))
    unfold F
    rw [glue_copy, flipHeight_height]
    simpa using lt_of_le_of_ne (hnonneg w) (Ne.symm (mt (hz w).mp hw))
  · intro w hw
    change height (F (copy S false w)) < 0
    unfold F
    rw [glue_copy, flipHeight_height]
    simpa using lt_of_le_of_ne (hnonneg w) (Ne.symm (mt (hz w).mp hw))
  · let H : Euclidean (q + r + k + 1) →L[ℝ] Euclidean 1 :=
      ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.proj (Fin.last (q + r + k)))
    let τ : Double S → Euclidean 1 := H ∘ F
    have hτ : Smooth.IsSmoothMap D L τ := by
      intro x
      obtain ⟨a, ha, hax⟩ := D.smoothStructure.property.1.1 x
      apply smoothAt_of_chart D L hL ha hax
      exact post ((hEmbed.1 x).2 a ha (euclideanChart _) hT hax (mem_univ _)) H H.contDiff
    change IsRegularValue D L τ 0
    rintro x hx
    have h0 : height (F x) = 0 := congrFun hx 0
    obtain ⟨w, hw, rfl⟩ := (hZero x).mp h0
    obtain ⟨a, ha, hxa, _, _, hLast⟩ := hSeam ⟨w, hw⟩
    apply regular_height D L hL τ hτ _ a ha hxa
    exact hLast.mono (fun _ hy => funext (fun _ => hy))

end JointGeometry.DoubleHeight
