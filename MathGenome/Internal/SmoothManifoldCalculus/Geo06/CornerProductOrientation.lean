import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerProductOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.FaceOrientations

namespace Geo06.CornerProductOrientation

open Specs.Geo06.CornerProductOrientation
open SmoothManifolds.ModelData SmoothManifolds.CornerData
  SmoothManifolds.CornerProductData SmoothManifolds.CornerOrientationData
open SmoothManifolds.CornerProducts (productChart_source productChart_val)
open Set Filter Topology
open scoped Classical

universe u

noncomputable section

theorem labelled_product : labelled_productType.{u} := by
  intro m n X Y _ _ S T
  let C := SmoothManifolds.CornerProducts.productCoordinates m n
  obtain ⟨P, hP, hsub⟩ := SmoothManifolds.CornerProducts.product_corner_structure S T C
  exact ⟨C, P, fun k l => ⟨SmoothManifolds.CornerProducts.productLabels k l⟩, hP, hsub⟩

theorem product_orientation : product_orientationType.{u} :=
  SmoothManifolds.CornerFaceOrientations.product_orientation_all_coordinates

theorem left_sheet_orientation : left_sheet_orientationType.{u} :=
  SmoothManifolds.CornerFaceOrientations.product_left_resolved_sheet_orientation

theorem right_sheet_orientation : right_sheet_orientationType.{u} :=
  SmoothManifolds.CornerFaceOrientations.product_right_resolved_sheet_orientation

section Product

variable {m n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : CornerManifold m X} {T : CornerManifold n Y}
  {C : ProductCoordinateFamily m n} {P : CornerManifold (m + n) (X × Y)}

private def liftGerm (p : X × Y) :
    LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2 → Germ (𝓝 p) Prop :=
  Sum.elim (fun g => g.val.compTendsto Prod.fst continuous_fst.continuousAt)
    (fun g => g.val.compTendsto Prod.snd continuous_snd.continuousAt)

private theorem exists_fiberEquiv (label : ∀ k l, Nonempty (ProductLabels (C k l)))
    (hP : productAtlas C S.atlas T.atlas ⊆ P.atlas) (p : X × Y) :
    ∃ e : (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p,
      ∀ g, (e g).val = liftGerm p g := by
  obtain ⟨c, hc, hp⟩ := S.maximal.1.1 p.1
  obtain ⟨d, hd, hq⟩ := T.maximal.1.1 p.2
  obtain ⟨f, hf, hfval⟩ := SmoothManifolds.CornerProducts.product_face_germs
    C c d (label c.1 d.1).some P (hP ⟨c, hc, d, hd, rfl⟩) p ⟨hp, hq⟩
  let ac := Equiv.ofBijective _ (SmoothManifolds.Corners.chart_face_germs S c hc p.1 hp)
  let ad := Equiv.ofBijective _ (SmoothManifolds.Corners.chart_face_germs T d hd p.2 hq)
  let a := Equiv.sumCongr ac ad
  refine ⟨a.symm.trans (Equiv.ofBijective f hf), ?_⟩
  intro g
  obtain ⟨i, rfl⟩ := a.surjective g
  change (f (a.symm (a i))).val = _
  rw [a.symm_apply_apply, hfval]
  cases i <;> rfl

private def pack (p : X × Y) :
    LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2 →
      (ResolvedFaceSpace S × Y) ⊕ (X × ResolvedFaceSpace T) :=
  Sum.elim (fun g => .inl (⟨p.1, g⟩, p.2)) (fun g => .inr (p.1, ⟨p.2, g⟩))

private def totalEquiv
    (E : ∀ p : X × Y, (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p) :
    (ResolvedFaceSpace S × Y) ⊕ (X × ResolvedFaceSpace T) ≃ ResolvedFaceSpace P where
  toFun := Sum.elim (fun z => ⟨(z.1.1, z.2), E (z.1.1, z.2) (.inl z.1.2)⟩)
    (fun z => ⟨(z.1, z.2.1), E (z.1, z.2.1) (.inr z.2.2)⟩)
  invFun q := pack q.1 ((E q.1).symm q.2)
  left_inv := by
    rintro (⟨⟨x, g⟩, y⟩ | ⟨x, y, g⟩)
    · change pack (x, y) ((E (x, y)).symm (E (x, y) (.inl g))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change pack (x, y) ((E (x, y)).symm (E (x, y) (.inr g))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv := by
    rintro ⟨p, g⟩
    change Sum.elim _ _ (pack p ((E p).symm g)) = _
    cases h : (E p).symm g with
    | inl a =>
      have he := congrArg (E p) h
      rw [Equiv.apply_symm_apply] at he
      exact Sigma.ext rfl (heq_of_eq he.symm)
    | inr b =>
      have he := congrArg (E p) h
      rw [Equiv.apply_symm_apply] at he
      exact Sigma.ext rfl (heq_of_eq he.symm)

private theorem totalEquiv_spec
    (E : ∀ p : X × Y, (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p)
    (hE : ∀ p g, (E p g).val = liftGerm p g) :
    IsProductBoundaryIdentification S T P (totalEquiv E) :=
  ⟨fun z y => ⟨_, rfl, hE (z.1,y) (.inl z.2)⟩,
    fun x z => ⟨_, rfl, hE (x,z.1) (.inr z.2)⟩⟩

private theorem left_coord {c : CornerChart m X} {d : CornerChart n Y}
    (L : ProductLabels (C c.1 d.1)) {a : Fin (m + n)} {i : Fin m}
    (ha : L.indexEquiv a = .inl i) (p : X × Y) :
    ((productChart C c d).2 p).val a = (c.2 p.1).val i := by
  rw [productChart_val, L.coordinate, ha]
  rfl

private theorem right_coord {c : CornerChart m X} {d : CornerChart n Y}
    (L : ProductLabels (C c.1 d.1)) {a : Fin (m + n)} {i : Fin n}
    (ha : L.indexEquiv a = .inr i) (p : X × Y) :
    ((productChart C c d).2 p).val a = (d.2 p.2).val i := by
  rw [productChart_val, L.coordinate, ha]
  rfl

private theorem left_germ {c : CornerChart m X} {d : CornerChart n Y}
    (L : ProductLabels (C c.1 d.1)) {a : Fin (m + n)} {i : Fin m}
    (ha : L.indexEquiv a = .inl i) {p : X × Y} (hp : p.2 ∈ d.2.source) :
    chartFaceGerm (productChart C c d) p a =
      (chartFaceGerm c p.1 i).compTendsto Prod.fst continuous_fst.continuousAt := by
  apply Germ.coe_eq.mpr
  filter_upwards [continuous_snd.continuousAt (d.2.open_source.mem_nhds hp)] with q hq
  change q.2 ∈ d.2.source at hq
  change (q ∈ (productChart C c d).2.source ∧ ((productChart C c d).2 q).val a = 0) =
    (q.1 ∈ c.2.source ∧ (c.2 q.1).val i = 0)
  rw [productChart_source, left_coord L ha]
  simp [hq]

private theorem right_germ {c : CornerChart m X} {d : CornerChart n Y}
    (L : ProductLabels (C c.1 d.1)) {a : Fin (m + n)} {i : Fin n}
    (ha : L.indexEquiv a = .inr i) {p : X × Y} (hp : p.1 ∈ c.2.source) :
    chartFaceGerm (productChart C c d) p a =
      (chartFaceGerm d p.2 i).compTendsto Prod.snd continuous_snd.continuousAt := by
  apply Germ.coe_eq.mpr
  filter_upwards [continuous_fst.continuousAt (c.2.open_source.mem_nhds hp)] with q hq
  change q.1 ∈ c.2.source at hq
  change (q ∈ (productChart C c d).2.source ∧ ((productChart C c d).2 q).val a = 0) =
    (q.2 ∈ d.2.source ∧ (d.2 q.2).val i = 0)
  rw [productChart_source, right_coord L ha]
  simp [hq]

private theorem left_image
    (E : ∀ p : X × Y, (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p)
    (hE : ∀ p g, (E p g).val = liftGerm p g)
    (c : CornerChart m X) (hc : c ∈ S.atlas) (d : CornerChart n Y)
    (L : ProductLabels (C c.1 d.1)) (i : Fin m) (hi : i.val < c.1.val)
    (a : Fin (m + n)) (ha : L.indexEquiv a = .inl i) :
    (fun z => totalEquiv E (Sum.inl z)) '' (faceSheet S c i univ ×ˢ d.2.source) =
      faceSheet P (productChart C c d) a univ := by
  ext q
  constructor
  · rintro ⟨⟨z, y⟩, ⟨⟨_, hz, hzero, hg⟩, hy⟩, rfl⟩
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [productChart_source]
      exact ⟨hz, hy⟩
    · rw [left_coord L ha]
      exact hzero
    · change (E (z.1, y) (.inl z.2)).val = _
      rw [hE, left_germ L ha hy]
      change z.2.val.compTendsto Prod.fst (continuous_fst.continuousAt (x := (z.1, y))) = _
      rw [hg]
      rfl
  · rintro ⟨_, hq, hzero, hg⟩
    rw [productChart_source] at hq
    rw [left_coord L ha] at hzero
    let g : LocalFaceGerm S q.1.1 := ⟨_, c, hc, hq.1, i, hi, hzero, rfl⟩
    refine ⟨(⟨q.1.1, g⟩, q.1.2), ⟨⟨mem_univ _, hq.1, hzero, rfl⟩, hq.2⟩, ?_⟩
    have h : (E q.1 (.inl g)).val = q.2.val := by
      rw [hE, hg, left_germ L ha hq.2]
      rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

private theorem right_image
    (E : ∀ p : X × Y, (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p)
    (hE : ∀ p g, (E p g).val = liftGerm p g)
    (c : CornerChart m X) (d : CornerChart n Y) (hd : d ∈ T.atlas)
    (L : ProductLabels (C c.1 d.1)) (i : Fin n) (hi : i.val < d.1.val)
    (a : Fin (m + n)) (ha : L.indexEquiv a = .inr i) :
    (fun z => totalEquiv E (Sum.inr z)) '' (c.2.source ×ˢ faceSheet T d i univ) =
      faceSheet P (productChart C c d) a univ := by
  ext q
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, _, hz, hzero, hg⟩, rfl⟩
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [productChart_source]
      exact ⟨hx, hz⟩
    · rw [right_coord L ha]
      exact hzero
    · change (E (x, z.1) (.inr z.2)).val = _
      rw [hE, right_germ L ha hx]
      change z.2.val.compTendsto Prod.snd (continuous_snd.continuousAt (x := (x, z.1))) = _
      rw [hg]
      rfl
  · rintro ⟨_, hq, hzero, hg⟩
    rw [productChart_source] at hq
    rw [right_coord L ha] at hzero
    let g : LocalFaceGerm T q.1.2 := ⟨_, d, hd, hq.2, i, hi, hzero, rfl⟩
    refine ⟨(q.1.1, ⟨q.1.2, g⟩), ⟨hq.1, mem_univ _, hq.2, hzero, rfl⟩, ?_⟩
    have h : (E q.1 (.inr g)).val = q.2.val := by
      rw [hE, hg, right_germ L ha hq.1]
      rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

end Product

private def insertNormal : ∀ {d : ℕ}, Fin d → Euclidean (d - 1) →ₗ[ℝ] Euclidean d
  | 0, i => Fin.elim0 i
  | _ + 1, i => faceInsertion i

private theorem insertNormal_removeNormal {d : ℕ} (i : Fin d) (x : Euclidean d)
    (h : x i = 0) : insertNormal i (removeNormal i x) = x := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    change i.insertNth 0 (i.removeNth x) = x
    exact Fin.insertNth_eq_iff.mpr ⟨h.symm, rfl⟩

private theorem removeNormal_insertNormal {d : ℕ} (i : Fin d) (x : Euclidean (d - 1)) :
    removeNormal i (insertNormal i x) = x := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    exact Fin.removeNth_insertNth (α := fun _ => ℝ) i 0 x

private theorem boundary_chart {d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : CornerManifold d X) (c : CornerChart d X) (hc : c ∈ S.atlas)
    (i : Fin d) (hi : i.val < c.1.val) (hp : Nonempty (ChartFacePatch c i)) :
    ∃ b ∈ boundaryAtlas S, b.2.source = faceSheet S c i univ ∧
      ∀ q ∈ b.2.source, (b.2 q).val = removeNormal i (c.2 q.1).val := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ k =>
    let := S.hausdorff
    let := S.secondCountable
    obtain ⟨b, hbcount, hbsource, hbval, _⟩ :=
      Geo06.ResolvedCornerBoundary.exists_face_chart c hc i hi hp
    obtain ⟨_, R, hR, hsub⟩ :=
      Geo06.ResolvedCornerBoundary.resolved_corner_structure (r := ⊤) (by simp) S.maximal.1
    have hb : b ∈ R.atlas := hsub ⟨c, hc, i, hi, hbcount, hbsource, hbval⟩
    rw [hR] at hb
    exact ⟨b, hb, hbsource, hbval⟩

private theorem boundary_atlas {d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : CornerManifold d X) : IsSmoothCornerAtlas (boundaryAtlas S) := by
  cases d with
  | zero =>
    let := SmoothManifolds.Corners.zero_faces S
    exact (SmoothManifolds.Corners.cornerMaximalExtension_isMaximal
      (A := ∅) ⟨fun x => isEmptyElim x, by simp⟩).1
  | succ k =>
    obtain ⟨R, hR⟩ := SmoothManifolds.Corners.resolved_corner_structure S
    have h := R.maximal.1
    rw [hR] at h
    exact h

section SmoothSheets

variable {m n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : CornerManifold m X} {T : CornerManifold n Y}
  {C : ProductCoordinateFamily m n} {P : CornerManifold (m + n) (X × Y)}
  (label : ∀ k l, Nonempty (ProductLabels (C k l)))
  (hP : productAtlas C S.atlas T.atlas ⊆ P.atlas)
  (E : ∀ p : X × Y, (LocalFaceGerm S p.1 ⊕ LocalFaceGerm T p.2) ≃ LocalFaceGerm P p)
  (hE : ∀ p g, (E p g).val = liftGerm p g)

include label hP hE in
private theorem left_linear (D : ProductCoordinateFamily (m - 1) n) :
    SheetwiseLinear (cornerMaximalExtension (productAtlas D (boundaryAtlas S) T.atlas))
      (boundaryAtlas P) (fun z => totalEquiv E (Sum.inl z)) := by
  rintro ⟨q, y⟩
  obtain ⟨c, hc, hq, i, hi, hzero, hg⟩ := q.2.property
  obtain ⟨d, hd, hy⟩ := T.maximal.1.1 y
  let L := (label c.1 d.1).some
  let a := L.indexEquiv.symm (Sum.inl i)
  have ha : L.indexEquiv a = Sum.inl i := L.indexEquiv.apply_symm_apply _
  have ha' : a.val < (productChart C c d).1.val :=
    (L.constrained a).mpr (by rw [ha]; exact hi)
  obtain ⟨b, hb, hbsource, hbcoord⟩ :=
    boundary_chart S c hc i hi ⟨⟨q.1, hq, hzero⟩⟩
  obtain ⟨e, he, hesource, hecoord⟩ := boundary_chart P (productChart C c d)
    (hP ⟨c, hc, d, hd, rfl⟩) a ha'
    ⟨⟨(q.1, y), by rw [productChart_source]; exact ⟨hq, hy⟩,
      (left_coord L ha _).trans hzero⟩⟩
  let c₀ := productChart D b d
  have hc₀ : c₀ ∈ cornerMaximalExtension (productAtlas D (boundaryAtlas S) T.atlas) :=
    SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
      (SmoothManifolds.CornerProducts.product_atlas D _ _
        (boundary_atlas S) T.maximal.1) ⟨b, hb, d, hd, rfl⟩
  have hsource : c₀.2.source = faceSheet S c i univ ×ˢ d.2.source := by
    change (productChart D b d).2.source = _
    rw [productChart_source, hbsource]
  have himage : (fun z => totalEquiv E (Sum.inl z)) '' c₀.2.source = e.2.source := by
    rw [hsource, hesource, left_image E hE c hc d L i hi a ha]
  refine ⟨c₀, hc₀, hsource.symm ▸ ⟨⟨mem_univ _, hq, hzero, hg⟩, hy⟩,
    e, he, himage, ?_⟩
  let U := (C c.1 d.1).linearEquiv.toLinearEquiv
  let V := (D b.1 d.1).linearEquiv.toLinearEquiv
  refine ⟨(removeNormal a).comp (U.toLinearMap.comp
      (((insertNormal i).prodMap LinearMap.id).comp V.symm.toLinearMap)),
    V.toLinearMap.comp (((removeNormal i).prodMap LinearMap.id).comp
      (U.symm.toLinearMap.comp (insertNormal a))), ?_⟩
  rintro ⟨z, w⟩ hz
  let r := totalEquiv E (Sum.inl (z, w))
  have hr : r ∈ e.2.source := himage ▸ mem_image_of_mem _ hz
  have hr' := hr
  rw [hesource] at hr'
  have hz' := hz
  rw [hsource] at hz'
  have hbz : z ∈ b.2.source := hbsource.symm ▸ hz'.1
  have hx : (c₀.2 (z, w)).val = V (removeNormal i (c.2 z.1).val, (d.2 w).val) := by
    rw [show c₀ = productChart D b d from rfl, productChart_val, hbcoord _ hbz]
    rfl
  have hy' : (e.2 r).val = removeNormal a (U ((c.2 z.1).val, (d.2 w).val)) := by
    rw [hecoord _ hr]
    rfl
  have hnormal : (U ((c.2 z.1).val, (d.2 w).val)) a = 0 := hr'.2.2.1
  change (e.2 r).val = _ ∧ (c₀.2 (z, w)).val = _
  rw [hx, hy']
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    insertNormal_removeNormal _ _ hz'.1.2.2.1, insertNormal_removeNormal _ _ hnormal, and_self]

include label hP hE in
private theorem right_linear (D : ProductCoordinateFamily m (n - 1)) :
    SheetwiseLinear (cornerMaximalExtension (productAtlas D S.atlas (boundaryAtlas T)))
      (boundaryAtlas P) (fun z => totalEquiv E (Sum.inr z)) := by
  rintro ⟨x, q⟩
  obtain ⟨d, hd, hq, i, hi, hzero, hg⟩ := q.2.property
  obtain ⟨c, hc, hx⟩ := S.maximal.1.1 x
  let L := (label c.1 d.1).some
  let a := L.indexEquiv.symm (Sum.inr i)
  have ha : L.indexEquiv a = Sum.inr i := L.indexEquiv.apply_symm_apply _
  have ha' : a.val < (productChart C c d).1.val :=
    (L.constrained a).mpr (by rw [ha]; exact hi)
  obtain ⟨b, hb, hbsource, hbcoord⟩ :=
    boundary_chart T d hd i hi ⟨⟨q.1, hq, hzero⟩⟩
  obtain ⟨e, he, hesource, hecoord⟩ := boundary_chart P (productChart C c d)
    (hP ⟨c, hc, d, hd, rfl⟩) a ha'
    ⟨⟨(x, q.1), by rw [productChart_source]; exact ⟨hx, hq⟩,
      (right_coord L ha _).trans hzero⟩⟩
  let c₀ := productChart D c b
  have hc₀ : c₀ ∈ cornerMaximalExtension (productAtlas D S.atlas (boundaryAtlas T)) :=
    SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
      (SmoothManifolds.CornerProducts.product_atlas D _ _
        S.maximal.1 (boundary_atlas T)) ⟨c, hc, b, hb, rfl⟩
  have hsource : c₀.2.source = c.2.source ×ˢ faceSheet T d i univ := by
    change (productChart D c b).2.source = _
    rw [productChart_source, hbsource]
  have himage : (fun z => totalEquiv E (Sum.inr z)) '' c₀.2.source = e.2.source := by
    rw [hsource, hesource, right_image E hE c d hd L i hi a ha]
  refine ⟨c₀, hc₀, hsource.symm ▸ ⟨hx, mem_univ _, hq, hzero, hg⟩,
    e, he, himage, ?_⟩
  let U := (C c.1 d.1).linearEquiv.toLinearEquiv
  let V := (D c.1 b.1).linearEquiv.toLinearEquiv
  refine ⟨(removeNormal a).comp (U.toLinearMap.comp
      ((LinearMap.id.prodMap (insertNormal i)).comp V.symm.toLinearMap)),
    V.toLinearMap.comp ((LinearMap.id.prodMap (removeNormal i)).comp
      (U.symm.toLinearMap.comp (insertNormal a))), ?_⟩
  rintro ⟨w, z⟩ hz
  let r := totalEquiv E (Sum.inr (w, z))
  have hr : r ∈ e.2.source := himage ▸ mem_image_of_mem _ hz
  have hr' := hr
  rw [hesource] at hr'
  have hz' := hz
  rw [hsource] at hz'
  have hbz : z ∈ b.2.source := hbsource.symm ▸ hz'.2
  have hx' : (c₀.2 (w, z)).val = V ((c.2 w).val, removeNormal i (d.2 z.1).val) := by
    rw [show c₀ = productChart D c b from rfl, productChart_val, hbcoord _ hbz]
    rfl
  have hy : (e.2 r).val = removeNormal a (U ((c.2 w).val, (d.2 z.1).val)) := by
    rw [hecoord _ hr]
    rfl
  have hnormal : (U ((c.2 w).val, (d.2 z.1).val)) a = 0 := hr'.2.2.1
  change (e.2 r).val = _ ∧ (c₀.2 (w, z)).val = _
  rw [hx', hy]
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    insertNormal_removeNormal _ _ hz'.2.2.2.1, insertNormal_removeNormal _ _ hnormal, and_self]

end SmoothSheets

private theorem continuousOn_of_linearChart {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {a b : ℕ}
    {c : CornerChart a X} {d : CornerChart b Y} {f : X → Y}
    (hsource : MapsTo f c.2.source d.2.source) (L : Euclidean a →ₗ[ℝ] Euclidean b)
    (hcoord : ∀ z ∈ c.2.source, (d.2 (f z)).val = L (c.2 z).val) :
    ContinuousOn f c.2.source := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let g : c.2.source → Orthant b d.1 := fun z => d.2 (f z)
  have hg : Continuous g := continuous_induced_rng.mpr (by
    change Continuous (fun z : c.2.source => (d.2 (f z)).val)
    simp_rw [fun z : c.2.source => hcoord z.val z.property]
    exact L.toContinuousLinearMap.continuous.comp
      (continuous_subtype_val.comp c.2.continuousOn.domRestrict))
  have hc : ContinuousOn (d.2.symm ∘ g) univ := d.2.symm.continuousOn.comp hg.continuousOn
    (fun z _ => d.2.map_source (hsource z.property))
  exact continuousOn_univ.mp (hc.congr (fun z _ =>
    (d.2.left_inv (hsource z.property)).symm))

private theorem continuous_of_sheetwiseLinear {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {a b : ℕ} {A : Set (CornerChart a X)} {B : Set (CornerChart b Y)}
    {f : X → Y} (h : SheetwiseLinear A B f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨c, _, hx, d, _, hsource, L, _, hcoord⟩ := h x
  exact (continuousOn_of_linearChart (hsource ▸ mapsTo_image f c.2.source) L
    (fun z hz => (hcoord z hz).1)).continuousAt (c.2.open_source.mem_nhds hx)

private theorem continuousAt_inverse_sheet {X Y W : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] {a b : ℕ}
    {A : Set (CornerChart a X)} {B : Set (CornerChart b Y)}
    (e : W ≃ Y) {j : X → W} (hj : Continuous j) (hji : Function.Injective j)
    (h : SheetwiseLinear A B (e ∘ j)) (x : X) :
    ContinuousAt e.symm (e (j x)) := by
  obtain ⟨c, _, hx, d, _, hsource, _, K, hcoord⟩ := h x
  let : Nonempty X := ⟨x⟩
  let g : Y → X := Function.invFun j ∘ e.symm
  have hg (y : Y) (hy : y ∈ d.2.source) :
      g y ∈ c.2.source ∧ e.symm y = j (g y) ∧ (c.2 (g y)).val = K (d.2 y).val := by
    rw [← hsource] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have he : e.symm ((e ∘ j) z) = j z := e.symm_apply_apply _
    have hg' : g ((e ∘ j) z) = z := by
      change Function.invFun j (e.symm ((e ∘ j) z)) = z
      rw [he, Function.leftInverse_invFun hji z]
    rw [he, hg']
    exact ⟨hz, rfl, (hcoord z hz).2⟩
  have hgcont := continuousOn_of_linearChart (c := d) (d := c)
    (f := g) (fun y hy => (hg y hy).1) K (fun y hy => (hg y hy).2.2)
  have hcont : ContinuousOn e.symm d.2.source :=
    (hj.comp_continuousOn hgcont).congr (fun y hy => (hg y hy).2.1)
  exact hcont.continuousAt (d.2.open_source.mem_nhds
    (hsource ▸ mem_image_of_mem (e ∘ j) hx))

theorem product_boundary : product_boundaryType.{u} := by
  intro m n X Y _ _ S T C label P hP
  have h := exists_fiberEquiv label hP
  choose E hE using h
  let e := totalEquiv E
  have hleft := left_linear label hP E hE
  have hright := right_linear label hP E hE
  have hl := hleft (SmoothManifolds.CornerProducts.productCoordinates (m - 1) n)
  have hr := hright (SmoothManifolds.CornerProducts.productCoordinates m (n - 1))
  have he : Continuous e := continuous_sum_dom.mpr
    ⟨continuous_of_sheetwiseLinear hl, continuous_of_sheetwiseLinear hr⟩
  have he' : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨z, rfl⟩ := e.surjective q
    cases z with
    | inl z => exact continuousAt_inverse_sheet e continuous_inl Sum.inl_injective hl z
    | inr z => exact continuousAt_inverse_sheet e continuous_inr Sum.inr_injective hr z
  exact ⟨⟨e, he, he'⟩, totalEquiv_spec E hE, hleft, hright⟩

section Orientations

open Module SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
  SmoothManifolds.BoundaryOrientationData SmoothManifolds.BoundaryOrientations
open SmoothManifolds.CornerFaceOrientations
  (standardRayEquiv_positive_iff local_face_ray)
open SmoothManifolds.OrientationResults (standardRayEquiv signValue_ne_zero positive_iff_pos_smul)

private theorem face_coordinate_positive_iff {k : ℕ} {ε : ℝ} {a : Fin (k + 1)}
    {r : Ray ℝ (⋀[ℝ]^k (Euclidean k))}
    (hr : IsPositive r (faceSign ε a • coordinateVolume k)) (ζ : ⋀[ℝ]^k (Euclidean k)) :
    FaceCoordinatePositive ε a ζ ↔ IsPositive r ζ := by
  rw [← hr.choose_spec, positive_iff_pos_smul _ hr.choose]
  rfl

private theorem positive_after_deletion {V : Type u} [AddCommGroup V] [Module ℝ V]
    {k d : ℕ} (hd : k + 1 = d) (a : Fin d) (J : V →ₗ[ℝ] Euclidean d)
    (hJ : ∀ z, J z a = 0) (v : Euclidean d) (hv : v a < 0)
    {ε : ℝ} (hε : ε ≠ 0) {r : Ray ℝ (⋀[ℝ]^d (Euclidean d))}
    (hr : IsPositive r (ε • coordinateVolume d)) (ζ : ⋀[ℝ]^k V)
    (hζ : IsPositive r (castExterior hd (normalWedge J v ζ))) :
    FaceCoordinatePositive ε a
      (castExterior (by omega : k = d - 1) (exteriorPower.map k ((removeNormal a).comp J) ζ)) := by
  subst d
  obtain ⟨s, ⟨hs, htest⟩, _⟩ := local_face_ray a ε hε r hr
  have hmaps : (faceInsertion a).comp ((removeNormal a).comp J) = J := by
    ext z
    exact congrFun (insertNormal_removeNormal a (J z) (hJ z)) _
  have hw :
      normalWedge (faceInsertion a) v (exteriorPower.map k ((removeNormal a).comp J) ζ) =
        normalWedge J v ζ := by
    apply Subtype.ext
    simp only [coe_normalWedge, exteriorPower.coe_map, exteriorMap_comp_apply, hmaps]
  apply (face_coordinate_positive_iff hs _).mpr
  apply (htest v hv _).mpr
  change IsPositive r (normalWedge (faceInsertion a) v
    (exteriorPower.map k ((removeNormal a).comp J) ζ))
  rw [hw]
  exact hζ

private theorem signed_product_positive {V : Type u} [AddCommGroup V] [Module ℝ V]
    (m : ℕ) {r : Ray ℝ V} {ζ : V} (hζ : IsPositive r ζ) :
    IsPositive (if Even m then r else -r) ((-1 : ℝ)^m • ζ) := by
  rcases m.even_or_odd with hm | hm
  · simpa only [ite_eq_left hm, hm.neg_one_pow, one_smul] using hζ
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm), hm.neg_one_pow, neg_one_smul]
    exact ⟨neg_ne_zero.mpr hζ.choose, by
      simpa only [neg_rayOfNeZero] using congrArg (fun r => -r) hζ.choose_spec⟩

private theorem coordinate_generator_positive (k : ℕ) (b : Bool) :
    IsPositive (standardRayEquiv k b) (signValue b • coordinateVolume k) :=
  (standardRayEquiv_positive_iff b _).mpr ⟨1, one_pos, (one_smul ℝ _).symm⟩

theorem left_chart_orientation : left_chart_orientationType.{u} := by
  intro m n X Y _ _ S T P C oS oT oP hprod c hc d hd L he q hp hq i hg
  let bS := oS.sign c hc ⟨q.1.1, hp.1⟩
  let bT := oT.sign d hd ⟨q.1.2, hp.2⟩
  let bP := oP.sign (productChart C c d) he ⟨q.1, hq⟩
  have hS := coordinate_generator_positive (m + 1) bS
  have hT := coordinate_generator_positive n bT
  have hP := coordinate_generator_positive ((m + 1) + n) bP
  obtain ⟨a, rA, rB, ha, htan, hA, hwedge, htest⟩ :=
    left_sheet_orientation C oS oT oP hprod c hc d hd L he q hp hq i hg
      (standardRayEquiv (m+1) bS) (standardRayEquiv n bT)
      (standardRayEquiv ((m+1)+n) bP) hS hT hP
  refine ⟨a, ha, fun η θ hη hθ => ?_⟩
  let v : Euclidean (m+1) := -((Pi.basisFun ℝ (Fin (m+1))) i.val)
  have hv : v i.val < 0 := by simp [v]
  obtain ⟨hν, hsign⟩ := htest v hv
  have hw := hwedge η θ ((face_coordinate_positive_iff hA _).mp hη)
    ((standardRayEquiv_positive_iff bT _).mpr hθ)
  exact positive_after_deletion (Nat.add_right_comm m n 1) a.val _ htan _
    hν (signValue_ne_zero bP) hP _ ((hsign _).mp hw)

theorem right_chart_orientation : right_chart_orientationType.{u} := by
  intro m n X Y _ _ S T P C oS oT oP hprod c hc d hd L he q hp hq i hg
  let bS := oS.sign c hc ⟨q.1.1, hp.1⟩
  let bT := oT.sign d hd ⟨q.1.2, hp.2⟩
  let bP := oP.sign (productChart C c d) he ⟨q.1, hq⟩
  have hS := coordinate_generator_positive m bS
  have hT := coordinate_generator_positive (n + 1) bT
  have hP := coordinate_generator_positive (m + (n + 1)) bP
  obtain ⟨a, rA, rB, ha, htan, hA, hwedge, htest⟩ :=
    right_sheet_orientation C oS oT oP hprod c hc d hd L he q hp hq i hg
      (standardRayEquiv m bS) (standardRayEquiv (n+1) bT)
      (standardRayEquiv (m+(n+1)) bP) hS hT hP
  refine ⟨a, ha, fun η θ hη hθ => ?_⟩
  let v : Euclidean (n+1) := -((Pi.basisFun ℝ (Fin (n+1))) i.val)
  have hv : v i.val < 0 := by simp [v]
  obtain ⟨hν, hsign⟩ := htest v hv
  have hw := hwedge η θ ((standardRayEquiv_positive_iff bS _).mpr hη)
    ((face_coordinate_positive_iff hA _).mp hθ)
  exact positive_after_deletion (Nat.add_assoc m n 1) a.val _ htan _
    hν (signValue_ne_zero bP) hP _ ((hsign _).mp (signed_product_positive m hw))

end Orientations

end

end Geo06.CornerProductOrientation
