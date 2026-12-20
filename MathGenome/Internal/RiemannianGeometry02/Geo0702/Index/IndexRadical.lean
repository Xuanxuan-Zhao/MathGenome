import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexRadical
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.NodalReduction
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 350000

namespace Geo0702.Index.IndexRadical

open Set
open scoped BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData P202.GeodesicData
  P202.JacobiData P202.LeviCivitaData P202.MetricData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData
  Specs.Geo0702.Index.ShortJacobi Specs.Geo0702.Index.NodalReduction
  Specs.Geo0702.Index.IndexRadical

open private exists_piece mem_broken_iff fixed_split restrict_piecewise
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.NodalReduction
open private jet jet_spec from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction
open private jacobi_piecewiseSmooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ShortJacobi

universe u

private theorem mem_interp_of_radical {V N : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] (J : Submodule ℝ V)
    (B : LinearMap.BilinForm ℝ V) (ev : V →ₗ[ℝ] N) (e : N ≃ₗ[ℝ] J)
    (hev : ∀ x, ev (e x).val = x)
    (hort : ∀ (v : J) (w : ev.ker), B v.val w.val = 0)
    (hpos : ∀ w : ev.ker, w ≠ 0 → 0 < B w.val w.val)
    (v : V) (hv : v ∈ B.ker) : (e (ev v)).val = v := by
  let w : ev.ker := ⟨v - (e (ev v)).val, by simp [hev]⟩
  have hs : (e (ev v)).val + w.val = v := by
    change _ + (_ - _) = _
    abel
  have hz : B v w.val = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hv) _
  rw [← hs, map_add, LinearMap.add_apply, hort, zero_add] at hz
  have hw : w = 0 := by
    by_contra h
    exact (ne_of_gt (hpos w h)) hz
  simpa [hw] using hs

private theorem radical_equiv {V N : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup N] [Module ℝ N] (J : Submodule ℝ V)
    (B : LinearMap.BilinForm ℝ V) (ev : V →ₗ[ℝ] N) (e : N ≃ₗ[ℝ] J)
    (hev : ∀ x, ev (e x).val = x)
    (hort : ∀ (v : J) (w : ev.ker), B v.val w.val = 0)
    (hpos : ∀ w : ev.ker, w ≠ 0 → 0 < B w.val w.val) :
    let j := J.subtype.comp e.toLinearMap
    ∃ E : B.ker ≃ₗ[ℝ] (B.compl₁₂ j j).ker, ∀ v, (E v).val = ev v.val := by
  let j := J.subtype.comp e.toLinearMap
  let Q := B.compl₁₂ j j
  have hrad (x : N) : j x ∈ B.ker ↔ x ∈ Q.ker := by
    change B (j x) = 0 ↔ Q x = 0
    constructor
    · intro h
      ext y
      change B (j x) (j y) = 0
      rw [h, LinearMap.zero_apply]
    · intro h
      ext v
      let w : ev.ker := ⟨v - j (ev v), by change ev (v - (e (ev v)).val) = 0; simp [hev]⟩
      have hw : j (ev v) + w.val = v := by
        change _ + (_ - _) = _
        abel
      change B (j x) v = 0
      rw [← hw, map_add]
      change Q x (ev v) + B (e x).val w.val = 0
      rw [h, LinearMap.zero_apply, hort, add_zero]
  let L : Q.ker →ₗ[ℝ] B.ker :=
    (j.comp Q.ker.subtype).codRestrict B.ker fun x => (hrad x).mpr x.property
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      have hxy : j x.val = j y.val := congrArg (fun v : B.ker => v.val) h
      exact (hev x.val).symm.trans ((congrArg ev hxy).trans (hev y.val))
    · intro v
      have hv : j (ev v.val) = v.val := mem_interp_of_radical J B ev e hev hort hpos v.val v.property
      exact ⟨⟨_, (hrad _).mp (hv.symm ▸ v.property)⟩, Subtype.ext hv⟩
  let E := LinearEquiv.ofBijective L hL
  refine ⟨E.symm, fun v => ?_⟩
  have hv : j (E.symm v).val = v.val := congrArg Subtype.val (E.apply_symm_apply v)
  exact (hev _).symm.trans (congrArg ev hv)

private theorem shortPartition {a b h : ℝ} (hab : a < b) (hh : 0 < h) :
    ∃ P : Partition a b, ∀ i : Fin (P.interiorNodes + 1),
      P.node i.succ - P.node i.castSucc ≤ h := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / h)
  let d := (b - a) / ((k : ℝ) + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  have hd' : d ≤ h := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hbound := (div_lt_iff₀ hh).mp hk
    nlinarith
  let P : Partition a b :=
    { interiorNodes := k
      node := fun i => a + (i.val : ℝ) * d
      strictMono := fun _ _ hij => add_lt_add_right (mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) hd) _
      first := by simp
      last := by
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, d]
        field_simp
        ring }
  refine ⟨P, fun i => ?_⟩
  change a + ((i.val + 1 : ℕ) : ℝ) * d - (a + (i.val : ℝ) * d) ≤ h
  push_cast
  linarith

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}
  (g : RiemannianMetric S) (hC : IsLeviCivita g C)
  (R : CurvatureTensor S) (hR : RepresentsCurvature C R)

private abbrev fieldAddCommGroup (γ : Segment C a b) : AddCommGroup γ.Field :=
  Pi.addCommGroup

private abbrev fixedFieldAddCommGroup (γ : Segment C a b) : AddCommGroup (FixedFields γ) :=
  letI := fieldAddCommGroup γ
  letI : AddCommGroup (piecewiseSmoothFields γ) := Submodule.addCommGroup _
  Submodule.addCommGroup _

private theorem boundary_pairing (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hs : Icc a b ⊆ I.carrier)
    (D W : (restrictSegmentValue C I q hq hab hs).Field) {t : ℝ} (ht : t ∈ Icc a b) :
    let γ := restrictSegmentValue C I q hq hab hs
    pairing g (baseCurve γ t) (γ.fieldRepresentative D t) (extendField γ W t) =
      pairing g (q t).1 (D ⟨t, ht⟩) (W ⟨t, ht⟩) := by
  dsimp only
  rw [extendField, ite_eq_left (show a ≤ t ∧ t ≤ b from ht)]
  change pairing g (q (projIcc a b hab.le t).val).1 (D (projIcc a b hab.le t))
    (W (projIcc a b hab.le t)) = _
  rw [projIcc_of_mem hab.le ht]

include hC hR in
private theorem glue_radical (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hs : Icc a b ⊆ I.carrier)
    (P : Partition a b)
    (V : FixedFields (restrictSegmentValue C I q hq hab hs))
    (hV : V ∈ (fixedIndexForm g R (restrictSegmentValue C I q hq hab hs) ⊤ le_top).ker)
    (hbroken : V ∈ brokenJacobi (restrictSegmentValue C I q hq hab hs) P R)
    (hsurj : Function.Surjective (nodeEvaluation (restrictSegmentValue C I q hq hab hs) P)) :
    V.val.val ∈ jacobiFields (restrictSegmentValue C I q hq hab hs) R := by
  let γ := restrictSegmentValue C I q hq hab hs
  let δ := pieceSegment γ P
  let K (i : Fin (P.interiorNodes + 1)) : jacobiFields (δ i) R :=
    ⟨_, (mem_broken_iff P R V).mp hbroken i⟩
  have hex (i : Fin (P.interiorNodes + 1)) :=
    (Geo0702.jacobiJet_extends g C hC R hR I q hq (pieceOrder P i)
      ((P.piece_subset i).trans hs) (K i).val (jet (δ i) (K i))).mp (jet_spec (δ i) (K i))
  choose J D hJD hmatch using hex
  have hends (W : FixedFields γ) (i : Fin (P.interiorNodes + 1)) :
      indexIntegral g R (δ i) (restrictField γ P i V.val.val) (restrictField γ P i W.val.val) =
        pairing g (q (P.node i.succ)).1 (D i (P.node i.succ)) (W.val.val (nodeTime P i.succ)) -
        pairing g (q (P.node i.castSucc)).1 (D i (P.node i.castSucc))
          (W.val.val (nodeTime P i.castSucc)) := by
    let w : piecewiseSmoothFields (δ i) :=
      ⟨_, restrict_piecewise P i W.val.property⟩
    have h := Geo0702.Index.IndexParts.jacobiGreen g hC R hR (m := ⊤) le_top
      (K i).val (jet (δ i) (K i)) w (jet_spec (δ i) (K i))
    have hr := boundary_pairing g I q hq (pieceOrder P i) ((P.piece_subset i).trans hs)
      (jet (δ i) (K i)) w.val (t := P.node i.succ) (δ i).right.property
    have hl := boundary_pairing g I q hq (pieceOrder P i) ((P.piece_subset i).trans hs)
      (jet (δ i) (K i)) w.val (t := P.node i.castSucc) (δ i).left.property
    refine h.trans ((congrArg₂ (· - ·) hr hl).trans ?_)
    refine congrArg₂ (· - ·) ?_ ?_
    · exact congrArg (fun d => pairing g (q (P.node i.succ)).1 d
        (W.val.val (nodeTime P i.succ))) (hmatch i (δ i).right).2.symm
    · exact congrArg (fun d => pairing g (q (P.node i.castSucc)).1 d
        (W.val.val (nodeTime P i.castSucc))) (hmatch i (δ i).left).2.symm
  let jump : NodalValues γ P := fun k =>
    D k.castSucc (P.node k.succ.castSucc) - D k.succ (P.node k.succ.castSucc)
  obtain ⟨W, hW⟩ := hsurj jump
  have hz : fixedIndexForm g R γ ⊤ le_top V W = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hV) W
  rw [fixed_split P, Finset.sum_congr rfl (fun i _ => hends W i), Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hz
  have hleft : W.val.val (nodeTime P (0 : Fin (P.interiorNodes + 1)).castSucc) = 0 := by
    rw [show nodeTime P (0 : Fin (P.interiorNodes + 1)).castSucc = γ.left from Subtype.ext P.first]
    exact W.property.1
  have hright : W.val.val (nodeTime P (Fin.last P.interiorNodes).succ) = 0 := by
    rw [show nodeTime P (Fin.last P.interiorNodes).succ = γ.right from Subtype.ext P.last]
    exact W.property.2
  have hz' : (∑ k : Fin P.interiorNodes,
      pairing g (q (P.node k.succ.castSucc)).1 (jump k) (jump k)) = 0 := by
    simp only [hleft, hright, LinearMap.map_zero, add_zero, zero_add] at hz
    rw [← Finset.sum_sub_distrib] at hz
    convert hz using 1
    apply Finset.sum_congr rfl
    intro k _
    have hw : W.val.val (interiorTime P k) = jump k :=
      congrArg (fun x : NodalValues γ P => x k) hW
    change pairing g (q (P.node k.succ.castSucc)).1 (jump k) (jump k) =
      pairing g (q (P.node k.succ.castSucc)).1 (D k.castSucc (P.node k.succ.castSucc))
        (W.val.val (interiorTime P k)) -
      pairing g (q (P.node k.succ.castSucc)).1 (D k.succ (P.node k.succ.castSucc))
        (W.val.val (interiorTime P k))
    rw [hw, ← LinearMap.sub_apply, ← map_sub]
  have hn (k : Fin P.interiorNodes) :
      0 ≤ pairing g (q (P.node k.succ.castSucc)).1 (jump k) (jump k) := by
    by_cases hk : jump k = 0
    · simp [hk]
    · exact (g.positive _ _ hk).le
  have hjump (k : Fin P.interiorNodes) : jump k = 0 := by
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hz' k (Finset.mem_univ _)
    by_contra h
    exact (ne_of_gt (g.positive _ _ h)) hk
  have hadj (k : Fin P.interiorNodes) : ∀ z ∈ I.carrier, J k.succ z = J k.castSucc z := by
    let t := P.node k.succ.castSucc
    have ht : t ∈ I.carrier := hs (nodeTime P k.succ.castSucc).property
    have hval : J k.succ t = J k.castSucc t :=
      ((hmatch k.succ (δ k.succ).left).1).trans ((hmatch k.castSucc (δ k.castSucc).right).1).symm
    have hder : D k.castSucc t = D k.succ t := sub_eq_zero.mp (hjump k)
    obtain ⟨L, _, _, _, huniq⟩ := Geo0701.C0205.exists_unique S g C hC R hR I q hq
      t ht (J k.castSucc t) (D k.castSucc t)
    intro z hz
    exact (huniq _ ⟨_, hJD k.succ⟩ hval (hder.symm ▸ (hJD k.succ t ht).1) z hz).trans
      (huniq _ ⟨_, hJD k.castSucc⟩ rfl (hJD k.castSucc t ht).1 z hz).symm
  have hall (i : Fin (P.interiorNodes + 1)) (t : ℝ) (ht : t ∈ I.carrier) :
      J i t = J 0 t := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hadj k t ht).trans ih
  refine ⟨fun t => D 0 t.val, (Geo0702.jacobiJet_extends g C hC R hR I q hq hab hs
    V.val.val (fun t => D 0 t.val)).mpr ⟨J 0, D 0, hJD 0, fun t => ⟨?_, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := exists_piece P t
  exact (hall i t.val (hs t.property)).symm.trans (hmatch i ⟨t, hi⟩).1

end Geometry

theorem radicalCharacterization : RadicalCharacterization.{u} := by
  intro n M _ S g C hC R hR a b γ V
  constructor
  · intro hV
    obtain ⟨I, q, hs, hq, heq⟩ := γ.extends_geodesic
    have hab := γ.ordered
    have hγ : γ = restrictSegmentValue C I q hq hab hs := by
      cases γ with
      | mk ordered phase _ =>
        dsimp [restrictSegmentValue] at heq ⊢
        congr 1
        exact funext fun t => (heq t).symm
    subst γ
    let γ := restrictSegmentValue C I q hq hab hs
    obtain ⟨h, hh, hshort⟩ := Geo0702.Index.ShortJacobi.uniformPositivity g C hC R hR γ
    obtain ⟨P, hP⟩ := shortPartition hab hh
    have hp (i : Fin (P.interiorNodes + 1)) : PositiveFixedIndex g R (pieceSegment γ P i) :=
      hshort (pieceOrder P i) (P.piece_subset i) (hP i)
    obtain ⟨e, hev, _, hort, hpos, _⟩ :=
      Geo0702.Index.NodalReduction.nodalReduction g C hC R hR γ P hp
    have hV' : (e (nodeEvaluation γ P V)).val = V :=
      @mem_interp_of_radical (FixedFields γ) (NodalValues γ P) (fixedFieldAddCommGroup γ)
        (Submodule.module _) Pi.addCommGroup (Pi.module _ _ ℝ)
        (brokenJacobi γ P R) (fixedIndexForm g R γ ⊤ le_top)
        (nodeEvaluation γ P) e hev hort hpos V hV
    have hb : V ∈ brokenJacobi γ P R := hV' ▸ (e (nodeEvaluation γ P V)).property
    exact glue_radical g hC R hR I q hq hab hs P V hV hb
      (fun x => ⟨(e x).val, hev x⟩)
  · intro hJ
    obtain ⟨D, hD⟩ := (show γ.IsJacobi R V.val.val from hJ)
    apply LinearMap.mem_ker.mpr
    ext W
    exact Geo0702.Index.IndexParts.jacobiGreenFixed g hC R hR (m := ⊤) le_top V W D hD

open private orthogonal positive_kernel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.NodalReduction

theorem nodalRadical : NodalRadical.{u} := by
  intro n M _ S g C hC R hR a b γ P hp e
  dsimp only
  intro hev
  exact @radical_equiv (FixedFields γ) (NodalValues γ P) (fixedFieldAddCommGroup γ)
    (Submodule.module _) Pi.addCommGroup (Pi.module _ _ ℝ)
    (brokenJacobi γ P R) (fixedIndexForm g R γ ⊤ le_top)
    (nodeEvaluation γ P) e hev (orthogonal P g hC R hR) (positive_kernel P g R hp)

theorem nullityMultiplicity : NullityMultiplicity.{u} := by
  intro n M _ S g C hC R hR t γ
  let B := fixedIndexForm g R γ ⊤ le_top
  let F := fixedEndpoints γ (jacobiFields γ R)
  have hrad := radicalCharacterization g C hC R hR γ
  let L : B.ker →ₗ[ℝ] F :=
    { toFun := fun V => ⟨⟨V.val.val.val, (hrad V.val).mp V.property⟩, V.val.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro U V huv
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun J : F => J.val.val) huv)))
    · intro J
      let V : FixedFields γ :=
        ⟨⟨J.val.val, jacobi_piecewiseSmooth g hC R hR γ J.val⟩, J.property⟩
      exact ⟨⟨V, (hrad V).mpr J.val.property⟩, rfl⟩
  exact (LinearEquiv.ofBijective L hL).rank_eq

end Geo0702.Index.IndexRadical
