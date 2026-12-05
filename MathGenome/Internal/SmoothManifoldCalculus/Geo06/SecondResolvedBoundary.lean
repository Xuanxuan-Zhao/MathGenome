import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SecondResolvedBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedFaceOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace Geo06.SecondResolvedBoundary

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.CornerData
  SmoothManifolds.CornerOrientationData SmoothManifolds.CornerStokesData
  SmoothManifolds.OrientationData
open Specs.Geo06.CornerForms
open Specs.Geo06.CornerIntegration
open Specs.Geo06.SecondResolvedBoundary
open Specs.Geo06.CornerManifolds (IsCornerAtlas)

universe u

private abbrev faceCharts {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold (n + 1) M) :=
  {e : CornerChart n (ResolvedFaceSpace S) | IsResolvedFaceChart S e}

private def active {n : ℕ} {k : Fin (n + 1)} {x : Orthant n k}
    (i : Fin n) (hi : i.val < k.val) (hz : x.val i = 0) : activeCoordinates x :=
  ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hz⟩⟩

private theorem active_bound {n : ℕ} {k : Fin (n + 1)} {x : Orthant n k}
    (a : activeCoordinates x) : a.val.val < k.val :=
  (Finset.mem_filter.mp a.property).2.1

private theorem active_zero {n : ℕ} {k : Fin (n + 1)} {x : Orthant n k}
    (a : activeCoordinates x) : x.val a.val = 0 :=
  (Finset.mem_filter.mp a.property).2.2

private def chartGerms {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (c : CornerChart n M) (hc : c ∈ S.atlas)
    (p : M) (hp : p ∈ c.2.source) : activeCoordinates (c.2 p) ≃ LocalFaceGerm S p :=
  Equiv.ofBijective (chartFaceAt S c hc p hp)
    (Geo06.ResolvedCornerBoundary.chart_face_germs
      (r := (⊤ : ℕ∞)) (by simp) S.maximal.1 c hc p hp)

private theorem chartGerms_val {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold n M) (c : CornerChart n M) (hc : c ∈ S.atlas)
    (p : M) (hp : p ∈ c.2.source) (a : activeCoordinates (c.2 p)) :
    (chartGerms S c hc p hp a).val = chartFaceGerm c p a.val := rfl

private structure FaceCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} (T : CornerManifold n (ResolvedFaceSpace S))
    (c : CornerChart (n + 1) M) (i : Fin (n + 1))
    (e : CornerChart n (ResolvedFaceSpace S)) : Prop where
  mem : e ∈ T.atlas
  count : e.1 = faceConstraintCount c.1
  source : e.2.source = faceSheet S c i univ
  coords : ∀ q ∈ e.2.source, (e.2 q).val = i.removeNth (c.2 q.1).val

private theorem exists_faceCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    (c : CornerChart (n + 1) M) (hc : c ∈ S.atlas)
    (i : Fin (n + 1)) (hi : i.val < c.1.val) (hp : Nonempty (ChartFacePatch c i)) :
    ∃ e, FaceCoordinates T c i e := by
  obtain ⟨e, hn, hs, he, _⟩ := Geo06.ResolvedCornerBoundary.exists_face_chart c hc i hi hp
  have hF : e ∈ faceCharts S := ⟨c, hc, i, hi, hn, hs, he⟩
  have hsub : faceCharts S ⊆ T.atlas := by
    have hf := (@Geo06.ResolvedCornerBoundary.resolved_corner_structure.{u}
      (⊤ : ℕ∞) n M _ S.hausdorff S.secondCountable (by simp) S.atlas S.maximal.1).1
    rw [hT]
    exact fun d hd _ hf' => hf.2 d hd _ hf'
  exact ⟨e, hsub hF, hn, hs, he⟩

private theorem FaceCoordinates.mem_of_germ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    {c : CornerChart (n + 1) M} {i : Fin (n + 1)}
    {e : CornerChart n (ResolvedFaceSpace S)} (he : FaceCoordinates T c i e)
    (q : ResolvedFaceSpace S) (hp : q.1 ∈ c.2.source) (hz : (c.2 q.1).val i = 0)
    (hg : q.2.val = chartFaceGerm c q.1 i) : q ∈ e.2.source := by
  rw [he.source]
  exact ⟨mem_univ _, hp, hz, hg⟩

private theorem lift_bound {n : ℕ} (k : Fin (n + 2)) (i : Fin (n + 1)) (a : Fin n)
    (hi : i.val < k.val) :
    (i.succAbove a).val < k.val ↔ a.val < (faceConstraintCount k).val := by
  change _ ↔ a.val < k.val - 1
  by_cases h : a.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_castSucc] at h ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    simp only [Fin.val_succ]
    omega

private def liftActive {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    {c : CornerChart (n + 1) M} {i : Fin (n + 1)}
    {e : CornerChart n (ResolvedFaceSpace S)} (he : FaceCoordinates T c i e)
    (hi : i.val < c.1.val) {q : ResolvedFaceSpace S} (hq : q ∈ e.2.source)
    (a : activeCoordinates (e.2 q)) : activeCoordinates (c.2 q.1) :=
  active (i.succAbove a.val)
    ((lift_bound c.1 i a.val hi).mpr (he.count ▸ active_bound a)) (by
      have hz := active_zero a
      rw [he.coords q hq] at hz
      exact hz)

private theorem restrict_chartGerm {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    {c : CornerChart (n + 1) M} {i : Fin (n + 1)}
    {e : CornerChart n (ResolvedFaceSpace S)} (he : FaceCoordinates T c i e)
    (h : Continuous (faceProjection S)) {q : ResolvedFaceSpace S} (hq : q ∈ e.2.source)
    (a : Fin n) :
    (chartFaceGerm c q.1 (i.succAbove a)).compTendsto (faceProjection S) (h.tendsto q) =
      chartFaceGerm e q a := by
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [e.2.open_source.mem_nhds hq] with r hr
  have hrc : r.1 ∈ c.2.source := (he.source ▸ hr).2.1
  change (r.1 ∈ c.2.source ∧ (c.2 r.1).val (i.succAbove a) = 0) =
    (r ∈ e.2.source ∧ (e.2 r).val a = 0)
  rw [he.coords r hr]
  simp [hrc, hr, Fin.removeNth]

private theorem exists_chart_over {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    (c : CornerChart (n + 1) M) (hc : c ∈ S.atlas)
    (q : ResolvedFaceSpace S) (hp : q.1 ∈ c.2.source) :
    ∃ (i : activeCoordinates (c.2 q.1)) (e : CornerChart n (ResolvedFaceSpace S)),
      chartGerms S c hc q.1 hp i = q.2 ∧ FaceCoordinates T c i.val e ∧ q ∈ e.2.source := by
  let i := (chartGerms S c hc q.1 hp).symm q.2
  have hi : chartGerms S c hc q.1 hp i = q.2 := Equiv.apply_symm_apply _ _
  obtain ⟨e, he⟩ := exists_faceCoordinates hT c hc i.val (active_bound i)
    ⟨⟨q.1, hp, active_zero i⟩⟩
  exact ⟨i, e, hi, he, he.mem_of_germ q hp (active_zero i)
    ((congrArg Subtype.val hi).symm.trans (chartGerms_val S c hc _ hp i))⟩

private theorem faceRestriction_bijective {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    (h : Continuous (faceProjection S)) (q : ResolvedFaceSpace S) :
    ∃ E : {g : LocalFaceGerm S q.1 // g ≠ q.2} ≃ LocalFaceGerm T q,
      ∀ g, (E g).val = g.val.val.compTendsto (faceProjection S) (h.tendsto q) := by
  obtain ⟨c, hc, hp⟩ := S.maximal.1.1 q.1
  obtain ⟨i, e, hi, he, hq⟩ := exists_chart_over hT c hc q hp
  let I := chartGerms S c hc q.1 hp
  let J := chartGerms T e he.mem q hq
  let L := liftActive he (active_bound i) hq
  have hne (a : activeCoordinates (e.2 q)) : I (L a) ≠ q.2 := by
    intro h'
    have hLi : L a = i := I.injective (h'.trans hi.symm)
    exact Fin.succAbove_ne i.val a.val (congrArg Subtype.val hLi)
  let f (a : activeCoordinates (e.2 q)) : {g : LocalFaceGerm S q.1 // g ≠ q.2} :=
    ⟨I (L a), hne a⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact Fin.succAbove_right_injective (p := i.val)
        (congrArg Subtype.val (I.injective (congrArg Subtype.val hab)))
    · intro g
      let j := I.symm g.val
      have hIj : I j = g.val := Equiv.apply_symm_apply _ _
      have hji : j.val ≠ i.val := by
        intro h'
        have : j = i := Subtype.ext h'
        exact g.property (hIj.symm.trans (this ▸ hi))
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hji
      have hac : a.val < e.1.val := by
        rw [he.count, ← lift_bound c.1 i.val a (active_bound i), ha]
        exact active_bound j
      have haz : (e.2 q).val a = 0 := by
        rw [he.coords q hq]
        change (c.2 q.1).val (i.val.succAbove a) = 0
        rw [ha]
        exact active_zero j
      refine ⟨active a hac haz, Subtype.ext ?_⟩
      exact (congrArg I (Subtype.ext ha)).trans hIj
  let Q := Equiv.ofBijective f hf
  refine ⟨Q.symm.trans J, ?_⟩
  intro g
  let a := Q.symm g
  have h' : I (L a) = g.val := congrArg Subtype.val (Q.apply_symm_apply g)
  change (J a).val = _
  rw [← h']
  exact (restrict_chartGerm he h hq a.val).symm

private theorem identifies_faces {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    (h : Continuous (faceProjection S)) :
    ∃ E : OrderedFaces S ≃ ResolvedFaceSpace T, IdentifiesFaces h E := by
  classical
  choose E hE using faceRestriction_bijective hT h
  exact ⟨Equiv.sigmaCongrRight E, fun t => ⟨E t.1 t.2, rfl, hE t.1 t.2⟩⟩

theorem second_resolved_boundary_empty : second_resolved_boundary_emptyType.{u} := by
  intro n M _ hn S
  constructor
  · have hdim : n = 0 ∨ n = 1 := by omega
    rcases hdim with rfl | rfl
    · obtain ⟨_, ⟨R⟩⟩ := Geo06.ResolvedCornerBoundary.resolved_boundary_zero S.atlas
      exact ⟨⟨R.hausdorff, R.secondCountable, R.atlas, R.maximal⟩⟩
    · obtain ⟨_, R, _, _⟩ := @Geo06.ResolvedCornerBoundary.resolved_corner_structure.{u}
        (⊤ : ℕ∞) 0 M _ S.hausdorff S.secondCountable (by simp) S.atlas S.maximal.1
      exact ⟨⟨R.hausdorff, R.secondCountable, R.atlas, R.maximal⟩⟩
  · intro T
    have h0 : n - 1 = 0 := by omega
    generalize hm : n - 1 = m at T
    have hm0 := hm.symm.trans h0
    clear hm
    subst m
    exact (Geo06.ResolvedCornerBoundary.resolved_boundary_zero T.atlas).1

private theorem identification_unique {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    {h : Continuous (faceProjection S)} {E E' : OrderedFaces S ≃ ResolvedFaceSpace T}
    (hE : IdentifiesFaces h E) (hE' : IdentifiesFaces h E') : E' = E := by
  apply Equiv.ext
  intro t
  obtain ⟨g, hg, hr⟩ := hE t
  obtain ⟨g', hg', hr'⟩ := hE' t
  have he : g' = g := Subtype.ext (hr'.trans hr.symm)
  exact hg'.trans (he ▸ hg.symm)

private theorem identifiesFaces_first {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    {h : Continuous (faceProjection S)} {E : OrderedFaces S ≃ ResolvedFaceSpace T}
    (hE : IdentifiesFaces h E) (t : OrderedFaces S) : (E t).1 = t.1 := by
  obtain ⟨a, ha, _⟩ := hE t
  exact congrArg Sigma.fst ha

private theorem restrict_injective {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    (h : Continuous (faceProjection S)) (q : ResolvedFaceSpace S) :
    Function.Injective (fun g : {g : LocalFaceGerm S q.1 // g ≠ q.2} =>
      g.val.val.compTendsto (faceProjection S) (h.tendsto q)) := by
  obtain ⟨E, hE⟩ := faceRestriction_bijective hT h q
  intro a b hab
  apply E.injective
  exact Subtype.ext ((hE a).trans (hab.trans (hE b).symm))

private def onOrderedSheet {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} (c : CornerChart n M) (i j : Fin n) (t : OrderedFaces S) : Prop :=
  t.1.1 ∈ c.2.source ∧ (c.2 t.1.1).val i = 0 ∧ t.1.2.val = chartFaceGerm c t.1.1 i ∧
    (c.2 t.1.1).val j = 0 ∧ t.2.val.val = chartFaceGerm c t.1.1 j

private theorem interchange_sheet {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} (c : CornerChart n M) (i j : Fin n) (t : OrderedFaces S) :
    onOrderedSheet c j i (interchange t) ↔ onOrderedSheet c i j t := by
  rcases t with ⟨⟨p, g⟩, ⟨h, hh⟩⟩
  unfold onOrderedSheet interchange
  tauto

private theorem double_sheet {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 2) M} {T : CornerManifold (n + 1) (ResolvedFaceSpace S)}
    {U : CornerManifold n (ResolvedFaceSpace T)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S))
    {h : Continuous (faceProjection S)} {E : OrderedFaces S ≃ ResolvedFaceSpace T}
    (hE : IdentifiesFaces h E)
    {c : CornerChart (n + 2) M} (hc : c ∈ S.atlas)
    {i : Fin (n + 2)} (hi : i.val < c.1.val)
    {e : CornerChart (n + 1) (ResolvedFaceSpace S)} (he : FaceCoordinates T c i e)
    {a : Fin (n + 1)} (ha : a.val < e.1.val) {d : CornerChart n (ResolvedFaceSpace T)}
    (hd : FaceCoordinates U e a d) (t : OrderedFaces S) :
    E t ∈ d.2.source ↔ onOrderedSheet c i (i.succAbove a) t := by
  obtain ⟨g, hg, hrestr⟩ := hE t
  rw [hg]
  constructor
  · intro htd
    obtain ⟨_, hte, haz, hag⟩ := hd.source ▸ htd
    obtain ⟨_, hp, hiz, hig⟩ := he.source ▸ hte
    have hjz : (c.2 t.1.1).val (i.succAbove a) = 0 := by
      rw [he.coords t.1 hte] at haz
      exact haz
    let J := chartGerms S c hc t.1.1 hp
    let I := active i hi hiz
    let K := active (i.succAbove a)
      ((lift_bound c.1 i a hi).mpr (he.count ▸ ha)) hjz
    have hk : J K ≠ t.1.2 := by
      intro hk
      have hki : K = I := J.injective (Subtype.ext (hk ▸ hig))
      exact Fin.succAbove_ne i a (congrArg Subtype.val hki)
    have hgr : t.2 = ⟨J K, hk⟩ := by
      apply restrict_injective hT h t.1
      change t.2.val.val.compTendsto (faceProjection S) (h.tendsto t.1) =
        (chartFaceGerm c t.1.1 (i.succAbove a)).compTendsto (faceProjection S) (h.tendsto t.1)
      exact hrestr.symm.trans (hag.trans (restrict_chartGerm he h hte a).symm)
    exact ⟨hp, hiz, hig, hjz, congrArg (fun x => x.val.val) hgr⟩
  · rintro ⟨hp, hiz, hig, hjz, hjg⟩
    have hte := he.mem_of_germ t.1 hp hiz hig
    apply hd.mem_of_germ ⟨t.1, g⟩ hte
    · rw [he.coords t.1 hte]
      exact hjz
    · rw [hrestr, hjg, restrict_chartGerm he h hte]

private theorem swap_involutive {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} : Function.Involutive (@interchange n M _ S) := by
  rintro ⟨⟨p, a⟩, ⟨b, h⟩⟩
  rfl

private theorem swap_ne {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold n M} (t : OrderedFaces S) : interchange t ≠ t := by
  rintro h
  rcases t with ⟨⟨p, a⟩, ⟨b, hn⟩⟩
  have he := congrArg Sigma.fst h
  exact hn (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

private def swapMap {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (E : OrderedFaces S ≃ ResolvedFaceSpace T) (q : ResolvedFaceSpace T) :
    ResolvedFaceSpace T :=
  E (interchange (E.symm q))

private theorem swapMap_involutive {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (E : OrderedFaces S ≃ ResolvedFaceSpace T) : Function.Involutive (swapMap E) := by
  intro q
  simp only [swapMap, Equiv.symm_apply_apply]
  rw [swap_involutive (E.symm q), E.apply_symm_apply]

private theorem signs_swap {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) (v : ℝ) :
    faceSign (faceSign v (i.succAbove a)) (a.predAbove i) =
      -faceSign (faceSign v i) a := by
  have hpar :
      (i.succAbove a).val + (a.predAbove i).val = i.val + a.val + 1 ∨
        i.val + a.val = (i.succAbove a).val + (a.predAbove i).val + 1 := by
    by_cases ht : a.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ ht, Fin.predAbove_of_castSucc_lt _ _ ht]
      simp only [Fin.val_castSucc, Fin.val_pred, Fin.lt_def] at ht ⊢
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt ht),
        Fin.predAbove_of_le_castSucc _ _ (le_of_not_gt ht)]
      simp only [Fin.val_succ, Fin.coe_castPred]
      omega
  unfold faceSign
  simp only [mul_assoc, ← pow_add]
  rcases hpar with hpar | hpar
  · rw [show (i.succAbove a).val + 1 + ((a.predAbove i).val + 1) =
      (i.val + 1 + (a.val + 1)) + 1 by omega, pow_succ]
    ring
  · rw [show i.val + 1 + (a.val + 1) =
      ((i.succAbove a).val + 1 + ((a.predAbove i).val + 1)) + 1 by omega, pow_succ]
    ring

set_option maxHeartbeats 700000 in
private theorem matched_double_charts {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 2) M} {T : CornerManifold (n + 1) (ResolvedFaceSpace S)}
    {U : CornerManifold n (ResolvedFaceSpace T)}
    {o : CornerOrientation S} {b : CornerOrientation T} {d : CornerOrientation U}
    (hb : IsResolvedOrientation o b) (hd : IsResolvedOrientation b d)
    {h : Continuous (faceProjection S)} {E : OrderedFaces S ≃ ResolvedFaceSpace T}
    (hE : IdentifiesFaces h E) (z : ResolvedFaceSpace T) :
    ∃ (C : CornerChart n (ResolvedFaceSpace T)) (hC : C ∈ U.atlas) (hz : z ∈ C.2.source)
      (D : CornerChart n (ResolvedFaceSpace T)) (hD : D ∈ U.atlas),
      (∀ w, swapMap E w ∈ D.2.source ↔ w ∈ C.2.source) ∧
      (∀ w ∈ C.2.source, (D.2 (swapMap E w)).val = (C.2 w).val) ∧
      ∃ hz' : swapMap E z ∈ D.2.source,
        signValue (d.sign D hD ⟨swapMap E z, hz'⟩) = -signValue (d.sign C hC ⟨z, hz⟩) := by
  let t := E.symm z
  let s := interchange t
  have hzE : E t = z := E.apply_symm_apply z
  have hzs : E s = swapMap E z := rfl
  obtain ⟨c, hc, hp⟩ := S.maximal.1.1 t.1.1
  obtain ⟨i, e, hig, he, hte⟩ := exists_chart_over hb.1 c hc t.1 hp
  let J := chartGerms S c hc t.1.1 hp
  let j := J.symm t.2.val
  have hjg : J j = t.2.val := J.apply_symm_apply _
  have hjig : j.val ≠ i.val := by
    intro heq
    have hji : j = i := Subtype.ext heq
    exact t.2.property (hjg.symm.trans (hji ▸ hig))
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hjig
  let a' := a.predAbove i.val
  have ha' : j.val.succAbove a' = i.val := by
    rw [← ha]
    exact Fin.succAbove_succAbove_predAbove _ _
  obtain ⟨e', he'⟩ := exists_faceCoordinates hb.1 c hc j.val (active_bound j)
    ⟨⟨t.1.1, hp, active_zero j⟩⟩
  have hse : s.1 ∈ e'.2.source :=
    he'.mem_of_germ s.1 hp (active_zero j) ((congrArg Subtype.val hjg).symm)
  have hac : a.val < e.1.val := by
    rw [he.count, ← lift_bound c.1 i.val a (active_bound i), ha]
    exact active_bound j
  have hac' : a'.val < e'.1.val := by
    rw [he'.count, ← lift_bound c.1 j.val a' (active_bound j), ha']
    exact active_bound i
  have haz : (e.2 t.1).val a = 0 := by
    rw [he.coords t.1 hte]
    change (c.2 t.1.1).val (i.val.succAbove a) = 0
    rw [ha]
    exact active_zero j
  have haz' : (e'.2 s.1).val a' = 0 := by
    rw [he'.coords s.1 hse]
    change (c.2 t.1.1).val (j.val.succAbove a') = 0
    rw [ha']
    exact active_zero i
  obtain ⟨C, hC⟩ := exists_faceCoordinates hd.1 e he.mem a hac ⟨⟨t.1, hte, haz⟩⟩
  obtain ⟨D, hD⟩ := exists_faceCoordinates hd.1 e' he'.mem a' hac' ⟨⟨s.1, hse, haz'⟩⟩
  have hCsheet (w : OrderedFaces S) : E w ∈ C.2.source ↔ onOrderedSheet c i.val j.val w := by
    rw [double_sheet hb.1 hE hc (active_bound i) he hac hC w, ha]
  have hDsheet (w : OrderedFaces S) : E w ∈ D.2.source ↔ onOrderedSheet c j.val i.val w := by
    rw [double_sheet hb.1 hE hc (active_bound j) he' hac' hD w, ha']
  have hswap (w : ResolvedFaceSpace T) : swapMap E w ∈ D.2.source ↔ w ∈ C.2.source := by
    obtain ⟨w, rfl⟩ := E.surjective w
    simp only [swapMap, Equiv.symm_apply_apply, hDsheet, hCsheet, interchange_sheet]
  have hzC : z ∈ C.2.source := by
    rw [← hzE, hCsheet]
    exact ⟨hp, active_zero i, (congrArg Subtype.val hig).symm, active_zero j,
      (congrArg Subtype.val hjg).symm⟩
  have hzD := (hswap z).mpr hzC
  refine ⟨C, hC.mem, hzC, D, hD.mem, hswap, ?_, hzD, ?_⟩
  · intro w hw
    have hw' := (hswap w).mpr hw
    obtain ⟨r, rfl⟩ := E.surjective w
    rw [hC.coords _ hw, hD.coords _ hw']
    have hre : (E r).1 ∈ e.2.source := (hC.source ▸ hw).2.1
    have hre' : (swapMap E (E r)).1 ∈ e'.2.source := (hD.source ▸ hw').2.1
    rw [he.coords _ hre, he'.coords _ hre']
    simp only [swapMap, Equiv.symm_apply_apply, (identifiesFaces_first hE)]
    change a'.removeNth (j.val.removeNth (c.2 r.1.1).val) =
      a.removeNth (i.val.removeNth (c.2 r.1.1).val)
    rw [← ha]
    exact (Fin.removeNth_removeNth_eq_swap _ _ _).symm
  · have htE : z.1 = t.1 := hzE ▸ (identifiesFaces_first hE) t
    have hsE : (swapMap E z).1 = s.1 := hzs ▸ (identifiesFaces_first hE) s
    have ht' : z.1 ∈ e.2.source := htE ▸ hte
    have hs' : (swapMap E z).1 ∈ e'.2.source := hsE ▸ hse
    rw [hd.2 e he.mem a hac C hC.mem hC.count hC.source hC.coords z hzC ht',
        hd.2 e' he'.mem a' hac' D hD.mem hD.count hD.source hD.coords _ hzD hs']
    have hp1 : z.1.1 ∈ c.2.source := htE ▸ hp
    have hp2 : (swapMap E z).1.1 ∈ c.2.source := hsE ▸ hp
    rw [hb.2 c hc i.val (active_bound i) e he.mem he.count he.source he.coords z.1 ht' hp1,
        hb.2 c hc j.val (active_bound j) e' he'.mem he'.count he'.source he'.coords _ hs' hp2]
    have hp12 : (⟨(swapMap E z).1.1, hp2⟩ : c.2.source) = ⟨z.1.1, hp1⟩ :=
      Subtype.ext ((congrArg Sigma.fst hsE).trans (congrArg Sigma.fst htE).symm)
    rw [hp12, ← ha]
    exact signs_swap i.val a _

open private smooth_of_matching_charts from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
open private orthant_of_expression expression_comp map_expr isOpen_mapDomain
  mem_mapDomain from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerForms

private theorem matching_continuous {n : ℕ} {X : Type u} [TopologicalSpace X]
    {f : X → X} (c d : CornerChart n X)
    (hmem : ∀ w ∈ c.2.source, f w ∈ d.2.source)
    (heq : ∀ w ∈ c.2.source, (d.2 (f w)).val = (c.2 w).val) :
    ContinuousOn f c.2.source := by
  have hchart : ContinuousOn (fun w => d.2 (f w)) c.2.source := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact (continuous_subtype_val.comp_continuousOn c.2.continuousOn).congr heq
  have htarget : MapsTo (fun w => d.2 (f w)) c.2.source d.2.target :=
    fun w hw => d.2.map_source (hmem w hw)
  exact (d.2.symm.continuousOn.comp hchart htarget).congr fun w hw =>
    (d.2.left_inv (hmem w hw)).symm

private theorem matching_derivative {n : ℕ} {X : Type u} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (c d : CornerChart n X)
    (heq : ∀ w ∈ c.2.source, (d.2 (f w)).val = (c.2 w).val)
    {p : X} (hp : p ∈ c.2.source) (hq : f p ∈ d.2.source) :
    coordinateDerivativeValue f c d p = ContinuousLinearMap.id ℝ (Euclidean n) := by
  unfold coordinateDerivativeValue
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv (isOpen_mapDomain hf c d)
    (mem_mapDomain hp hq) isOpen_univ (mem_univ _) differentiableAt_id
    (g := id) (fun x hx _ => by
      have he := heq (c.2.symm x) (c.2.map_target hx.1)
      rw [c.2.right_inv hx.1] at he
      exact he.symm), fderiv_id]

private theorem smooth_comp {n m k : ℕ} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : CornerManifold n X} {B : CornerManifold m Y} {C : CornerManifold k Z}
    {f : X → Y} {g : Y → Z}
    (hf : CornerMapContDiff ⊤ A B f) (hg : CornerMapContDiff ⊤ B C g) :
    CornerMapContDiff ⊤ A C (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun c hc e he => orthant_of_expression ?_⟩
  intro p hp hq
  obtain ⟨d, hd, hpd⟩ := B.maximal.1.1 (f p)
  exact expression_comp hf.1 (map_expr hf hc hd hp hpd) (map_expr hg hd he hpd hq)

private theorem smooth_to_C1 {n m : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : CornerManifold n X} {T : CornerManifold m Y} {f : X → Y}
    (hf : CornerMapContDiff ⊤ S T f) : CornerMapContDiff 1 S T f := by
  refine ⟨hf.1, ?_⟩
  intro c hc d hd p
  obtain ⟨U, hU, hp, H, hH, he⟩ := hf.2 c hc d hd p
  exact ⟨U, hU, hp, H, hH.of_le (by simp), he⟩

private theorem smooth_projection {n : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold (n + 1) X} {T : CornerManifold n (ResolvedFaceSpace S)}
    (hT : T.atlas = cornerMaximalExtension (faceCharts S)) :
    CornerMapContDiff ⊤ T S (faceProjection S) := by
  change Specs.Geo06.CornerManifolds.CornerMapContDiffIn ⊤ T.atlas S.atlas (faceProjection S)
  rw [hT]
  exact Geo06.ResolvedCornerBoundary.face_projection_contDiff (r := (⊤ : ℕ∞))
    (by simp) S.maximal.1

private theorem proper_projection {n : ℕ} {X : Type u} [TopologicalSpace X]
    (S : CornerManifold n X) : IsProperMap (faceProjection S) :=
  Geo06.ResolvedCornerBoundary.face_projection_proper (r := (⊤ : ℕ∞))
    (by simp) S.maximal.1

private theorem compact_pullback {n m : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : CornerManifold n X} {T : CornerManifold m Y}
    {f : X → Y} (hf : CornerMapContDiff 1 S T f) (hproper : IsProperMap f)
    (η : Form T n) (hη : IsContinuousForm η) (hK : IsCompact (formSupport η)) :
    ∃ α : CompactTopForm S, IsPullback f η α.form := by
  obtain ⟨α, hα, _⟩ := Geo06.CornerForms.pullback_exists S T n f hf η
  have hs : formSupport α ⊆ f ⁻¹' formSupport η := by
    apply closure_minimal _ (isClosed_closure.preimage hf.1)
    rintro p ⟨c, hc, hp, hne⟩
    obtain ⟨d, hd, hq⟩ := T.maximal.1.1 (f p)
    apply subset_closure
    refine ⟨d, hd, hq, ?_⟩
    intro hzero
    apply hne
    rw [hα c hc d hd ⟨p, hp⟩ hq, hzero]
    ext v
    simp
  exact ⟨⟨α, (Geo06.CornerForms.continuous_coefficients S n α).mp
    (Geo06.CornerForms.pullback_continuous S T n f hf η α hα hη),
    (hproper.isCompact_preimage hK).of_isClosed_subset isClosed_closure hs⟩, hα⟩

private theorem swap_sign {n : ℕ} {X : Type u} [TopologicalSpace X]
    {V : CornerManifold n X} (d : CornerOrientation V) (F : X ≃ₜ X)
    (hmatch : ∀ z : X,
      ∃ (C : CornerChart n X) (hC : C ∈ V.atlas) (hz : z ∈ C.2.source)
        (D : CornerChart n X) (hD : D ∈ V.atlas),
        (∀ w ∈ C.2.source, (D.2 (F w)).val = (C.2 w).val) ∧
        ∃ hz' : F z ∈ D.2.source,
          signValue (d.sign D hD ⟨F z, hz'⟩) = -signValue (d.sign C hC ⟨z, hz⟩))
    {ε : X → Bool} (hε : IsDiffeomorphismSignValue d d F ε) : ε = fun _ => false := by
  funext w
  obtain ⟨z, rfl⟩ := F.surjective w
  obtain ⟨C, hC, hz, D, hD, hcoords, hz', hsign⟩ := hmatch z
  have hs := hε.2 C hC D hD ⟨z, hz⟩ hz'
  rw [matching_derivative F.continuous C D hcoords hz hz', hsign] at hs
  change signValue (ε (F z)) = signValue (d.sign C hC ⟨z, hz⟩) *
    -signValue (d.sign C hC ⟨z, hz⟩) *
      Real.sign (LinearMap.det (LinearMap.id : Euclidean n →ₗ[ℝ] Euclidean n)) at hs
  rw [LinearMap.det_id, Real.sign_one, mul_one] at hs
  cases hεz : ε (F z) with
  | false => rfl
  | true =>
    cases hdC : d.sign C hC ⟨z, hz⟩ <;> norm_num [signValue, hεz, hdC] at hs

private theorem induced_orientation {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} (o : CornerOrientation S) :
    ∃ (T : CornerManifold n (ResolvedFaceSpace S)) (b : CornerOrientation T),
      IsResolvedOrientation o b := by
  obtain ⟨T, b, ⟨hb, _⟩, _⟩ := Geo06.ResolvedFaceOrientation.resolved_orientation o
  exact ⟨T, b, hb⟩

set_option maxHeartbeats 900000 in
theorem second_resolved_boundary : second_resolved_boundaryType.{u} := by
  intro n M _ S o
  obtain ⟨T, b, hb⟩ := induced_orientation o
  obtain ⟨U, d, hd⟩ := induced_orientation b
  letI : TopologicalSpace (ResolvedFaceSpace T) := faceSpaceTopology T
  have hS := smooth_projection hb.1
  have hT := smooth_projection hd.1
  obtain ⟨E, hE⟩ := identifies_faces hb.1 hS.1
  let f : ResolvedFaceSpace T → ResolvedFaceSpace T := swapMap E
  have hf2 : Function.Involutive f := swapMap_involutive E
  have hmatch := matched_double_charts hb hd hE
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨C, hC, hz, D, hD, hm, he, _⟩ := hmatch z
    have hloc := @matching_continuous n (ResolvedFaceSpace T) (faceSpaceTopology T)
      f C D (fun w hw => (hm w).mpr hw) he
    exact (hloc z hz).continuousAt (C.2.open_source.mem_nhds hz)
  let F : ResolvedFaceSpace T ≃ₜ ResolvedFaceSpace T :=
    ⟨⟨f, f, hf2, hf2⟩, hf, hf⟩
  have hFs : CornerMapContDiff ⊤ U U F := by
    apply smooth_of_matching_charts U.maximal.1 U.maximal.1 f hf
    intro z
    obtain ⟨C, hC, hz, D, hD, hm, he, _⟩ := hmatch z
    refine ⟨C, hC, hz, D, hD, ?_, id, contDiff_id, he⟩
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hm v).mpr hv
    · intro hw
      have hw' : f (f w) ∈ D.2.source := by
        rw [hf2 w]
        exact hw
      exact ⟨f w, (hm (f w)).mp hw', hf2 w⟩
  let j := faceProjection S ∘ faceProjection T
  have hjF : j ∘ F = j := by
    funext z
    obtain ⟨t, rfl⟩ := E.surjective z
    change (E (interchange (E.symm (E t)))).1.1 = (E t).1.1
    simp only [Equiv.symm_apply_apply, (identifiesFaces_first hE)]
    rfl
  have hjs : CornerMapContDiff ⊤ U S j := smooth_comp hT hS
  have hjp : IsProperMap j := (proper_projection S).comp (proper_projection T)
  obtain ⟨ε, hε, hcov⟩ := Geo06.CornerIntegration.substitution d d F hFs hFs
  have heps : ε = fun _ => false := by
    apply swap_sign d F _ hε
    intro z
    obtain ⟨C, hC, hz, D, hD, _, hval, hsign⟩ := hmatch z
    exact ⟨C, hC, hz, D, hD, hval, hsign⟩
  refine ⟨T, b, U, d, hb, hd, hS.1, E, F, hE,
    (fun _ hE' => identification_unique hE hE'), ?_, hf2, ?_, hjF, hFs, heps ▸ hε, hjp, hjs, ?_⟩
  · intro t
    change E (interchange (E.symm (E t))) = _
    rw [E.symm_apply_apply]
  · intro z
    obtain ⟨t, rfl⟩ := E.surjective z
    intro heq
    change E (interchange (E.symm (E t))) = E t at heq
    rw [E.symm_apply_apply] at heq
    exact swap_ne t (E.injective heq)
  · intro η hη hK
    obtain ⟨α, hα⟩ := compact_pullback (smooth_to_C1 hjs) hjp η hη hK
    obtain ⟨β, γ, hβ, hγ, hI⟩ := hcov α
    have hβj := (Geo06.CornerForms.pullback_comp U U S n F j
      (smooth_to_C1 hFs) (smooth_to_C1 hjs) η α.form β.form hα hβ).2
    have hβ' : IsPullback j η β.form :=
      Eq.mp (congrArg (fun g : ResolvedFaceSpace T → M => IsPullback g η β.form) hjF) hβj
    have heq : α.form = β.form := by
      obtain ⟨δ, _, hδ⟩ := Geo06.CornerForms.pullback_exists U S n j (smooth_to_C1 hjs) η
      exact (hδ _ hα).trans (hδ _ hβ').symm
    have hβα : β = α := by
      cases α
      cases β
      cases heq
      rfl
    have hneg := (Geo06.CornerIntegration.integral_spec d).2.1 (-1) α γ (by
      intro c hc p
      rw [hγ c hc p, heps]
      rfl)
    rw [hβα, hneg] at hI
    exact ⟨α, hα, CharZero.eq_neg_self_iff.mp (by simpa only [neg_one_mul] using hI)⟩

end Geo06.SecondResolvedBoundary
