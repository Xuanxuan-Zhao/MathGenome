import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ConnectionGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Geo0702.ConnectionGluing

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.Geometry
open Set Filter
open scoped Topology
open Specs.Geo0702.Core.ConnectionGluing

universe u v w t

noncomputable section

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {α : Type t}
  {U V : Set M} {hU : IsOpen U} {hV : IsOpen V}

private def d (f : U → ℝ) (p : U) (v : TangentSpace S p.val) : ℝ :=
  scalarDerivative S (totalize f) p.val v

private abbrev SmoothAtLocal (f : U → ℝ) (p : U) : Prop :=
  VectorSmoothAt S.smoothStructure.val (totalize f) p.val

private theorem d_rep {f : U → ℝ} {p : U} (v : TangentSpace S p.val)
    (g : GlobalSmooth S) (he : g.val =ᶠ[𝓝 p.val] totalize f) :
    d f p v = v.val (SmoothManifolds.globalToGerm S p.val g) :=
  ConnectionForms.scalarDerivative_representative _ g _ he v

private theorem local_rep {f : U → ℝ} {p : U} (hf : SmoothAtLocal (S := S) f p) :
    ∃ (g : GlobalSmooth S), g.val =ᶠ[𝓝 p.val] totalize f := by
  obtain ⟨g, hg, he⟩ := SmoothManifolds.exists_global_representative S p.val _
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  exact ⟨⟨g, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hg⟩, he⟩

include hU in
private theorem totalize_restrict (h : U ⊆ V) (f : V → ℝ) (p : U) :
    totalize f =ᶠ[𝓝 p.val] totalize (fun q : U => f ⟨q.val, h q.property⟩) := by
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q (h hq), totalize_of_mem _ q hq]

include hU in
private theorem d_restrict (h : U ⊆ V) (f : V → ℝ) (p : U) (v : TangentSpace S p.val)
    (hf : SmoothAtLocal (S := S) f ⟨p.val, h p.property⟩) :
    d (fun q : U => f ⟨q.val, h q.property⟩) p v = d f ⟨p.val, h p.property⟩ v :=
  (ScalarCalculus.scalarDerivative_congr hf (totalize_restrict (hU := hU) h f p) v).symm

include hU in
private theorem d_add (f g : U → ℝ) (p : U) (v : TangentSpace S p.val)
    (hf : SmoothAtLocal (S := S) f p) (hg : SmoothAtLocal (S := S) g p) :
    d (fun q => f q + g q) p v = d f p v + d g p v := by
  obtain ⟨F, hF⟩ := local_rep hf
  obtain ⟨G, hG⟩ := local_rep hg
  have he : (F + G).val =ᶠ[𝓝 p.val] totalize (fun q => f q + g q) := by
    filter_upwards [hU.mem_nhds p.property, hF, hG] with q hq hFq hGq
    change F.val q + G.val q = _
    rw [hFq, hGq, totalize_of_mem _ q hq, totalize_of_mem _ q hq, totalize_of_mem _ q hq]
  rw [d_rep v _ he, d_rep v F hF, d_rep v G hG, map_add, map_add]

include hU in
private theorem d_mul (f g : U → ℝ) (p : U) (v : TangentSpace S p.val)
    (hf : SmoothAtLocal (S := S) f p) (hg : SmoothAtLocal (S := S) g p) :
    d (fun q => f q * g q) p v = f p * d g p v + g p * d f p v := by
  unfold d
  have h := ScalarCalculus.scalarDerivative_mul hf hg v
  rw [totalize_of_mem _ p.val p.property, totalize_of_mem _ p.val p.property] at h
  rw [← h]
  apply (ScalarCalculus.scalarDerivative_congr (ScalarCalculus.vectorSmooth_mul hf hg) ?_ v).symm
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq, totalize_of_mem _ q hq, totalize_of_mem _ q hq]

include hU in
private theorem d_sum {β : Type*} [Fintype β] (f : β → U → ℝ) (p : U)
    (v : TangentSpace S p.val) (hf : ∀ j, SmoothAtLocal (S := S) (f j) p) :
    d (fun q => ∑ j, f j q) p v = ∑ j, d (f j) p v := by
  unfold d
  rw [← ScalarCalculus.scalarDerivative_sum _ hf v]
  apply (ScalarCalculus.scalarDerivative_congr (VectorSmoothAt.sum hf) ?_ v).symm
  filter_upwards [hU.mem_nhds p.property] with q hq
  simp only [totalize_of_mem _ q hq]

include hU in
private theorem const_smooth (p : U) (c : ℝ) :
    SmoothAtLocal (S := S) (fun _ => c) p := by
  have H : VectorSmoothAt S.smoothStructure.val (fun _ => c) p.val :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    (SmoothManifolds.scalarContDiff_const (⊤ : ℕ∞) S.smoothStructure.val c p.val)
  apply H.congr
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq]

include hU in
private theorem d_const (p : U) (v : TangentSpace S p.val) (c : ℝ) :
    d (fun _ => c) p v = 0 := by
  have he : (algebraMap ℝ (GlobalSmooth S) c).val =ᶠ[𝓝 p.val] totalize (fun _ : U => c) := by
    filter_upwards [hU.mem_nhds p.property] with q hq
    exact (totalize_of_mem (fun _ : U => c) q hq).symm
  rw [d_rep v _ he, AlgHom.commutes]
  have hz := v.property (1 : SmoothManifolds.SmoothGerm S p.val) 1
  simp only [one_mul, map_one] at hz
  have hzero : v.val 1 = 0 := by linarith
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hzero, smul_zero]

include hU in
private theorem mul_smooth (f g : U → ℝ) (p : U)
    (hf : SmoothAtLocal (S := S) f p) (hg : SmoothAtLocal (S := S) g p) :
    SmoothAtLocal (S := S) (fun q => f q * g q) p := by
  apply (ScalarCalculus.vectorSmooth_mul hf hg).congr
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq, totalize_of_mem _ q hq, totalize_of_mem _ q hq]

private def coef (b : LocalFrame B U hU) (s : Section B) (p : U) : Euclidean r :=
  (b.basis p).equivFun (s.val p.val)

private theorem coef_smooth (b : LocalFrame B U hU) (s : Section B) (p : U) (j : Fin r) :
    SmoothAtLocal (S := S) (fun q => coef b s q j) p :=
  VectorSmoothAt.totalize hU
    ((SmoothManifolds.Frames.smooth_section_iff_coefficients B U hU b _).mp
      (restrictGlobalSection s U hU).property j p)

private def column (D : LocalConnectionData B α) (i : α)
    (s : Section B) (p : D.domain i) (v : TangentSpace S p.val) : Euclidean r :=
  (fun j => d (fun q => coef (D.frame i) s q j) p v) +
    (D.matrix i p v).mulVec (coef (D.frame i) s p)

private def candidate (D : LocalConnectionData B α) (i : α)
    (s : Section B) (p : D.domain i) (v : TangentSpace S p.val) : E p.val :=
  ((D.frame i).basis p).equivFun.symm (column D i s p v)

private def diffColumn (b : LocalFrame B U hU) (s : Section B)
    (p : U) (v : TangentSpace S p.val) : Euclidean r :=
  fun j => d (fun q => coef b s q j) p v

private theorem diffColumn_change (b c : LocalFrame B U hU) (s : Section B)
    (p : U) (v : TangentSpace S p.val) :
    diffColumn b s p v = (localTransition b c p).mulVec (diffColumn c s p v) +
      (localTransitionDerivative b c p v).mulVec (coef c s p) := by
  ext j
  have hcoef : (fun q => coef b s q j) =
      fun q => ∑ l, localTransition b c q j l * coef c s q l :=
    funext fun q => ConnectionForms.local_coefficient_change B b c q (s.val q.val) j
  have ht (l : Fin r) : SmoothAtLocal (S := S) (fun q => localTransition b c q j l) p :=
    VectorSmoothAt.totalize hU (ConnectionForms.localTransition_smooth B b c j l p)
  change d _ p v = _
  rw [hcoef, d_sum (hU := hU) _ _ _ (fun l => mul_smooth (hU := hU) _ _ _ (ht l)
    (coef_smooth c s p l))]
  simp only [d_mul (hU := hU) _ _ _ _ (ht _) (coef_smooth c s p _),
    Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  change _ + (∑ l, coef c s p l * d (fun q => localTransition b c q j l) p v) =
    _ + (∑ l, d (fun q => localTransition b c q j l) p v * coef c s p l)
  simp only [diffColumn, mul_comm (coef c s p _)]

private theorem diffColumn_restrict (b : LocalFrame B V hV) (h : U ⊆ V)
    (s : Section B) (p : U) (v : TangentSpace S p.val) :
    diffColumn (restrictFrame (hU := hU) b h) s p v =
      diffColumn b s ⟨p.val, h p.property⟩ v := by
  ext j
  exact d_restrict (hU := hU) h _ p v (coef_smooth b s _ j)

private theorem candidate_agrees (D : LocalConnectionData B α) (i j : α)
    (s : Section B) (p : (D.domain i ∩ D.domain j : Set M)) (v : TangentSpace S p.val) :
    candidate D i s ⟨p.val, p.property.1⟩ v =
      candidate D j s ⟨p.val, p.property.2⟩ v := by
  let pi : D.domain i := ⟨p.val, p.property.1⟩
  let pj : D.domain j := ⟨p.val, p.property.2⟩
  let ei := restrictFrame (hU := (D.isOpen i).inter (D.isOpen j)) (D.frame i)
    Set.inter_subset_left
  let ej := restrictFrame (hU := (D.isOpen i).inter (D.isOpen j)) (D.frame j)
    Set.inter_subset_right
  let g := localTransition ei ej p
  let dg := localTransitionDerivative ei ej p v
  have hInv : g * localTransition ej ei p = 1 :=
    (ConnectionForms.local_transition_inverse B ei ej p).1
  have hGauge : D.matrix j pj v = localTransition ej ei p * D.matrix i pi v * g +
      localTransition ej ei p * dg := D.gauge i j p v
  have hg : g * D.matrix j pj v = D.matrix i pi v * g + dg := by
    rw [hGauge, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hInv, Matrix.one_mul, Matrix.one_mul]
  have hchange (z : E p.val) :
      (ei.basis p).equivFun z = g.mulVec ((ej.basis p).equivFun z) := by
    ext l
    exact ConnectionForms.local_coefficient_change B ei ej p z l
  apply (ei.basis p).equivFun.injective
  conv_rhs => rw [hchange]
  simp only [candidate]
  change (ei.basis p).equivFun ((ei.basis p).equivFun.symm (column D i s pi v)) =
    g.mulVec ((ej.basis p).equivFun ((ej.basis p).equivFun.symm (column D j s pj v)))
  simp only [LinearEquiv.apply_symm_apply]
  have hd := diffColumn_change ei ej s p v
  rw [diffColumn_restrict, diffColumn_restrict] at hd
  change diffColumn (D.frame i) s pi v =
    g.mulVec (diffColumn (D.frame j) s pj v) + dg.mulVec (coef (D.frame j) s pj) at hd
  change diffColumn (D.frame i) s pi v + (D.matrix i pi v).mulVec (coef (D.frame i) s pi) =
    g.mulVec (diffColumn (D.frame j) s pj v + (D.matrix j pj v).mulVec (coef (D.frame j) s pj))
  rw [show coef (D.frame i) s pi = g.mulVec (coef (D.frame j) s pj) from hchange (s.val p.val)]
  rw [hd, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg, Matrix.add_mulVec]
  abel

private def covValue (D : LocalConnectionData B α) (X : Field S) (s : Section B) (p : M) : E p :=
  candidate D (D.covers p).choose s ⟨p, (D.covers p).choose_spec⟩ (X.val p)

private theorem covValue_eq (D : LocalConnectionData B α) (X : Field S) (s : Section B)
    (i : α) (p : D.domain i) :
    covValue D X s p.val = candidate D i s p (X.val p.val) :=
  candidate_agrees D _ _ s ⟨p.val, (D.covers p.val).choose_spec, p.property⟩ (X.val p.val)

include hU in
private theorem d_smooth (f : U → ℝ) (X : Field S) (p : U)
    (hf : SmoothAtLocal (S := S) f p) :
    SmoothAtLocal (S := S) (fun q => d f q (X.val q.val)) p := by
  obtain ⟨F, hF⟩ := local_rep hf
  have hA : VectorSmoothAt S.smoothStructure.val (act S X F).val p.val :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (act S X F).property p.val)
  apply hA.congr
  filter_upwards [hU.mem_nhds p.property, eventually_eventually_nhds.mpr hF] with q hq hFq
  rw [totalize_of_mem _ q hq, d_rep (f := f) (p := ⟨q, hq⟩) _ F hFq, ConnectionForms.act_apply]

private theorem form_eval_smooth (D : LocalConnectionData B α) (i : α)
    (p : D.domain i) (X : Field S) (j l : Fin r) :
    SmoothAtLocal (S := S) (fun q => D.form i q j l (X.val q.val)) p := by
  let f := SmoothManifolds.SectionExtension.totalSection
    (E := fun q => Module.Dual ℝ (TangentSpace S q)) (fun q => D.form i q j l)
  obtain ⟨F, hF⟩ := ConnectionForms.exists_section_representative
    (cotangentBundle S) (D.domain i) (D.isOpen i) f (D.smooth i j l) p.val p.property
  have h := InducedConnections.pairing_smooth (tangentBundle S) (cotangentDual S) F X p.val
  apply h.congr
  filter_upwards [(D.isOpen i).mem_nhds p.property, hF] with q hq he
  rw [totalize_of_mem _ q hq, he]
  exact congrArg (fun l : Module.Dual ℝ (TangentSpace S q) => l (X.val q))
    (SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq)

private theorem column_smooth (D : LocalConnectionData B α) (i : α) (X : Field S)
    (s : Section B) :
    VectorSmooth (openSubsetAtlas S.smoothStructure.val (D.domain i) (D.isOpen i))
      (fun p => column D i s p (X.val p.val)) := by
  intro p
  apply VectorSmoothAt.pi
  intro j
  let f : D.domain i → ℝ := fun q => d (fun t => coef (D.frame i) s t j) q (X.val q.val)
  let g : Fin r → D.domain i → ℝ := fun l q =>
    D.form i q j l (X.val q.val) * coef (D.frame i) s q l
  have hf := d_smooth (hU := D.isOpen i) _ X p (coef_smooth (D.frame i) s p j)
  have hg (l : Fin r) : SmoothAtLocal (S := S) (g l) p :=
    mul_smooth (hU := D.isOpen i) _ _ _ (form_eval_smooth D i p X j l) (coef_smooth (D.frame i) s p l)
  have h := (hf.prod (VectorSmoothAt.sum hg)).postcomp (contDiff_fst.add contDiff_snd)
  have hr := SmoothManifolds.OrientationResults.vectorSmoothAt_restrict
    (D.domain i) (D.isOpen i) p h
  apply hr.congr
  exact Filter.Eventually.of_forall fun q => by
    change totalize f q.val + ∑ l, totalize (g l) q.val = f q + ∑ l, g l q
    simp only [totalize_of_mem _ q.val q.property, Subtype.eta]

private theorem covValue_smooth (D : LocalConnectionData B α) (X : Field S)
    (s : Section B) : SmoothSection B (covValue D X s) := by
  intro p
  obtain ⟨i, hp⟩ := D.covers p
  let z := frameSection (D.frame i) (fun q => column D i s q (X.val q.val))
    (column_smooth D i X s)
  have hz := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞) S.smoothStructure.val B.totalManifold.smoothStructure.val
    (fun q => (⟨q, covValue D X s q⟩ : Bundle.TotalSpace (Euclidean r) E))
    (D.domain i) (D.isOpen i)).mpr
  apply hz _ p hp
  have he : (fun q : D.domain i => (⟨q.val, covValue D X s q.val⟩ :
      Bundle.TotalSpace (Euclidean r) E)) = fun q => ⟨q.val, z.val q⟩ := by
    funext q
    rw [covValue_eq D X s i q]
    rfl
  rw [he]
  exact z.property


private theorem column_add_v (D : LocalConnectionData B α) (i : α) (s : Section B)
    (p : D.domain i) (v w : TangentSpace S p.val) :
    column D i s p (v + w) = column D i s p v + column D i s p w := by
  ext j
  simp only [column, Pi.add_apply, d, Matrix.mulVec, dotProduct, LocalConnectionData.matrix,
    map_add, add_mul, Finset.sum_add_distrib]
  abel

private theorem column_smul_v (D : LocalConnectionData B α) (i : α) (s : Section B)
    (p : D.domain i) (v : TangentSpace S p.val) (c : ℝ) :
    column D i s p (c • v) = c • column D i s p v := by
  ext j
  simp only [column, Pi.add_apply, Pi.smul_apply, d, Matrix.mulVec, dotProduct,
    LocalConnectionData.matrix, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem column_add_s (D : LocalConnectionData B α) (i : α) (s t : Section B)
    (p : D.domain i) (v : TangentSpace S p.val) :
    column D i (s + t) p v = column D i s p v + column D i t p v := by
  have h (q : D.domain i) : coef (D.frame i) (s + t) q =
      coef (D.frame i) s q + coef (D.frame i) t q := by
    simp only [coef, ConnectionForms.section_add_apply, map_add]
  ext j
  simp only [column, Pi.add_apply, h, Matrix.mulVec_add,
    d_add (hU := D.isOpen i) _ _ _ _ (coef_smooth (D.frame i) s p _)
      (coef_smooth (D.frame i) t p _)]
  abel

include hU in
private theorem global_restrict_rep (f : GlobalSmooth S) (p : U) :
    f.val =ᶠ[𝓝 p.val] totalize (fun q : U => f.val q.val) := by
  filter_upwards [hU.mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq]

include hU in
private theorem global_restrict_smooth (f : GlobalSmooth S) (p : U) :
    SmoothAtLocal (S := S) (fun q : U => f.val q.val) p := by
  have H : VectorSmoothAt S.smoothStructure.val f.val p.val :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p.val)
  exact H.congr (global_restrict_rep (hU := hU) f p)

private theorem column_leibniz (D : LocalConnectionData B α) (i : α) (s : Section B)
    (p : D.domain i) (X : Field S) (f : GlobalSmooth S) :
    column D i (mulSection f s) p (X.val p.val) =
      (act S X f).val p.val • coef (D.frame i) s p + f.val p.val • column D i s p (X.val p.val) := by
  have h (q : D.domain i) : coef (D.frame i) (mulSection f s) q =
      f.val q.val • coef (D.frame i) s q := by
    simp only [coef, ConnectionForms.mulSection_apply, map_smul]
  ext j
  simp only [column, h, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_smul,
    d_mul (hU := D.isOpen i) _ _ _ _ (global_restrict_smooth (hU := D.isOpen i) f p)
      (coef_smooth (D.frame i) s p _)]
  rw [d_rep (X.val p.val) f (global_restrict_rep (hU := D.isOpen i) f p),
    ← ConnectionForms.act_apply]
  ring

private theorem column_smul_s (D : LocalConnectionData B α) (i : α) (s : Section B)
    (p : D.domain i) (v : TangentSpace S p.val) (c : ℝ) :
    column D i (c • s) p v = c • column D i s p v := by
  have h (q : D.domain i) : coef (D.frame i) (c • s) q = c • coef (D.frame i) s q := by
    simp only [coef, ConnectionForms.section_smul_apply, map_smul]
  ext j
  simp only [column, h, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_smul,
    d_mul (hU := D.isOpen i) _ _ _ _ (const_smooth (hU := D.isOpen i) p c)
      (coef_smooth (D.frame i) s p _), d_const (hU := D.isOpen i), mul_zero, add_zero, mul_add]

private def covSection (D : LocalConnectionData B α) (X : Field S) (s : Section B) :
    Section B := ⟨covValue D X s, covValue_smooth D X s⟩

private theorem covSection_eq (D : LocalConnectionData B α) (X : Field S) (s : Section B)
    (i : α) (p : D.domain i) :
    (covSection D X s).val p.val = candidate D i s p (X.val p.val) :=
  covValue_eq D X s i p

private def glue (D : LocalConnectionData B α) : Connection B where
  cov :=
    { toFun := fun X =>
        { toFun := covSection D X
          map_add' := fun s t => ConnectionForms.section_ext fun p => by
            obtain ⟨i, hp⟩ := D.covers p
            let q : D.domain i := ⟨p, hp⟩
            change _ = (covSection D X s).val q.val + (covSection D X t).val q.val
            rw [covSection_eq D X _ i q, covSection_eq D X s i q, covSection_eq D X t i q]
            simp only [candidate, column_add_s, map_add]
          map_smul' := fun c s => ConnectionForms.section_ext fun p => by
            obtain ⟨i, hp⟩ := D.covers p
            let q : D.domain i := ⟨p, hp⟩
            change _ = c • (covSection D X s).val q.val
            rw [covSection_eq D X _ i q, covSection_eq D X s i q]
            simp only [candidate, column_smul_s, map_smul] }
      map_add' := fun X Y => LinearMap.ext fun s => ConnectionForms.section_ext fun p => by
        obtain ⟨i, hp⟩ := D.covers p
        let q : D.domain i := ⟨p, hp⟩
        change (covSection D (X + Y) s).val q.val =
          (covSection D X s).val q.val + (covSection D Y s).val q.val
        rw [covSection_eq D _ s i q, covSection_eq D X s i q, covSection_eq D Y s i q]
        simp only [candidate, ConnectionForms.section_add_apply, column_add_v, map_add]
      map_smul' := fun c X => LinearMap.ext fun s => ConnectionForms.section_ext fun p => by
        obtain ⟨i, hp⟩ := D.covers p
        let q : D.domain i := ⟨p, hp⟩
        change (covSection D (c • X) s).val q.val = c • (covSection D X s).val q.val
        rw [covSection_eq D _ s i q, covSection_eq D X s i q]
        simp only [candidate, ConnectionForms.section_smul_apply, column_smul_v, map_smul] }
  linear_field := fun f X s => ConnectionForms.section_ext fun p => by
    obtain ⟨i, hp⟩ := D.covers p
    let q : D.domain i := ⟨p, hp⟩
    change (covSection D (mulSection f X) s).val q.val =
      f.val q.val • (covSection D X s).val q.val
    rw [covSection_eq D _ s i q, covSection_eq D X s i q]
    simp only [candidate, ConnectionForms.mulSection_apply, column_smul_v, map_smul]
  leibniz := fun X f s => ConnectionForms.section_ext fun p => by
    obtain ⟨i, hp⟩ := D.covers p
    let q : D.domain i := ⟨p, hp⟩
    change (covSection D X (mulSection f s)).val q.val =
      (act S X f).val q.val • s.val q.val + f.val q.val • (covSection D X s).val q.val
    rw [covSection_eq D X _ i q, covSection_eq D X s i q]
    simp only [candidate, column_leibniz, map_add, map_smul, coef, LinearEquiv.symm_apply_apply]

private theorem d_eq_const (f : U → ℝ) (p : U) (v : TangentSpace S p.val)
    (hf : SmoothAtLocal (S := S) f p) (c : ℝ)
    (he : totalize f =ᶠ[𝓝 p.val] totalize (fun _ : U => c)) (ho : IsOpen U) :
    d f p v = 0 :=
  (ScalarCalculus.scalarDerivative_congr hf he v).trans (d_const (hU := ho) p v c)

private theorem glue_realizes (D : LocalConnectionData B α) : D.Realizes (glue D) := by
  intro i p v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p.val v
  subst v
  ext j l
  obtain ⟨s, hs⟩ := ConnectionForms.local_frame_representative B (D.frame i) p
  let e := SmoothManifolds.SectionExtension.totalSection ((D.frame i).section_ l)
  have hg := ConnectionForms.pointDerivative_congr B (glue D) (s l).val e p.val
    ⟨s l, Eventually.of_forall (fun _ => rfl)⟩ (hs l)
  have hnear : ∀ᶠ q in 𝓝 p.val, ∀ hq : q ∈ D.domain i,
      coef (D.frame i) (s l) ⟨q, hq⟩ = Pi.single l 1 := by
    filter_upwards [hs l] with q he hq
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq] at he
    funext m
    rw [coef, he, ← (D.frame i).basis_eq, Module.Basis.equivFun_self]
    simp [Pi.single_apply, eq_comm]
  have hc := hnear.self_of_nhds p.property
  have hd : d (fun q => coef (D.frame i) (s l) q j) p (X.val p.val) = 0 := by
    apply d_eq_const _ _ _ (coef_smooth (D.frame i) (s l) p j) ((Pi.single l 1 : Euclidean r) j) _ (D.isOpen i)
    filter_upwards [(D.isOpen i).mem_nhds p.property, hnear] with q hq he
    simp only [totalize_of_mem _ q hq, he hq]
  change ((D.frame i).basis p).equivFun (pointDerivative (glue D) e p.val (X.val p.val)) j = _
  change pointDerivative (glue D) (s l).val p.val = pointDerivative (glue D) e p.val at hg
  rw [← hg, ConnectionForms.pointDerivative_global]
  change ((D.frame i).basis p).equivFun ((covSection D X (s l)).val p.val) j = _
  rw [covSection_eq D X (s l) i p]
  simp only [candidate, LinearEquiv.apply_symm_apply, column, Pi.add_apply, hd, zero_add, hc,
    Matrix.mulVec_single_one]
  rfl

private theorem cov_coordinates (D : LocalConnectionData B α) (C : Connection B) (h : D.Realizes C)
    (i : α) (p : D.domain i) (X : Field S) (s : Section B) :
    coef (D.frame i) (C.cov X s) p = column D i s p (X.val p.val) := by
  let t := restrictGlobalSection s (D.domain i) (D.isOpen i)
  let t₀ := SmoothManifolds.SectionExtension.totalSection (E := E) t.val
  have he : ∀ᶠ q in 𝓝 p.val, s.val q = t₀ q := by
    filter_upwards [(D.isOpen i).mem_nhds p.property] with q hq
    simp only [t₀, SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq]
    rfl
  have hg := ConnectionForms.pointDerivative_congr B C s.val _ p.val ⟨s, Eventually.of_forall (fun _ => rfl)⟩ he
  have hf := Geo0702.BundleCalculus.local_frame_synthesis B C (D.frame i) t p (X.val p.val)
  change pointDerivative C s.val p.val = pointDerivative C t₀ p.val at hg
  change pointDerivative C t₀ p.val (X.val p.val) = _ at hf
  rw [← hg, ConnectionForms.pointDerivative_global, h i p (X.val p.val)] at hf
  change (C.cov X s).val p.val = ((D.frame i).basis p).equivFun.symm
    (column D i s p (X.val p.val)) at hf
  rw [coef, hf, LinearEquiv.apply_symm_apply]

theorem exists_unique (D : LocalConnectionData B α) : exists_uniqueOn D := by
  refine ⟨glue D, glue_realizes D, fun C hC => ?_⟩
  have he : C.cov = (glue D).cov := by
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro s
    apply ConnectionForms.section_ext
    intro p
    obtain ⟨i, hp⟩ := D.covers p
    let q : D.domain i := ⟨p, hp⟩
    apply ((D.frame i).basis q).equivFun.injective
    exact (cov_coordinates D C hC i q X s).trans
      (cov_coordinates D (glue D) (glue_realizes D) i q X s).symm
  cases C
  cases hgl : glue D
  cases (he.trans (congrArg Connection.cov hgl))
  rfl


private theorem dot_smooth (b : LocalFrame B U hU) (s t : Section B) (p : U) :
    SmoothAtLocal (S := S) (fun q => dotProduct (coef b s q) (coef b t q)) p := by
  have h (j : Fin r) := mul_smooth (hU := hU) _ _ p (coef_smooth b s p j) (coef_smooth b t p j)
  apply (VectorSmoothAt.sum h).congr
  filter_upwards [hU.mem_nhds p.property] with q hq
  simp only [totalize_of_mem _ q hq, dotProduct]

private theorem d_dot (b : LocalFrame B U hU) (s t : Section B)
    (p : U) (v : TangentSpace S p.val) :
    d (fun q => dotProduct (coef b s q) (coef b t q)) p v =
      dotProduct (diffColumn b s p v) (coef b t p) +
        dotProduct (coef b s p) (diffColumn b t p v) := by
  simp only [dotProduct, diffColumn]
  rw [d_sum (hU := hU) _ _ _ (fun j => mul_smooth (hU := hU) _ _ _
    (coef_smooth b s p j) (coef_smooth b t p j))]
  simp only [d_mul (hU := hU) _ _ _ _ (coef_smooth b s p _) (coef_smooth b t p _),
    Finset.sum_add_distrib, mul_comm (coef b t p _), add_comm]

private theorem pairing_derivative (D : LocalConnectionData B α)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (hg : ∀ i p (x y : E p.val),
      g p.val x y = dotProduct (((D.frame i).basis p).equivFun x)
        (((D.frame i).basis p).equivFun y))
    (i : α) (p : D.domain i) (s t : Section B) (v : TangentSpace S p.val) :
    scalarDerivative S (fun q => g q (s.val q) (t.val q)) p.val v =
      dotProduct (diffColumn (D.frame i) s p v) (coef (D.frame i) t p) +
        dotProduct (coef (D.frame i) s p) (diffColumn (D.frame i) t p v) := by
  rw [← d_dot]
  symm
  apply ScalarCalculus.scalarDerivative_congr (dot_smooth (D.frame i) s t p)
  filter_upwards [(D.isOpen i).mem_nhds p.property] with q hq
  rw [totalize_of_mem _ q hq, hg i ⟨q, hq⟩]
  rfl

theorem metric_compatible (D : LocalConnectionData B α) (C : Connection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p)) : metric_compatibleOn D C g := by
  intro h hskew hg X s t q
  obtain ⟨i, hi⟩ := D.covers q
  let p : D.domain i := ⟨q, hi⟩
  let v := X.val p.val
  change scalarDerivative S (fun q => g q (s.val q) (t.val q)) p.val v =
    g p.val ((C.cov X s).val p.val) (t.val p.val) +
      g p.val (s.val p.val) ((C.cov X t).val p.val)
  rw [pairing_derivative D g hg i p s t v, hg i p, hg i p]
  change _ = dotProduct (coef (D.frame i) (C.cov X s) p) (coef (D.frame i) t p) +
    dotProduct (coef (D.frame i) s p) (coef (D.frame i) (C.cov X t) p)
  rw [cov_coordinates D C h, cov_coordinates D C h]
  change _ = dotProduct (diffColumn (D.frame i) s p v +
    (D.matrix i p v).mulVec (coef (D.frame i) s p)) (coef (D.frame i) t p) +
      dotProduct (coef (D.frame i) s p) (diffColumn (D.frame i) t p v +
        (D.matrix i p v).mulVec (coef (D.frame i) t p))
  rw [add_dotProduct, dotProduct_add]
  have hs := hskew i p v (coef (D.frame i) s p) (coef (D.frame i) t p)
  linarith


include hU in
private theorem d_neg (f : U → ℝ) (p : U) (v : TangentSpace S p.val)
    (hf : SmoothAtLocal (S := S) f p) :
    d (fun q => -f q) p v = -d f p v := by
  have he : (fun q : U => -f q) = fun q => (-1 : ℝ) * f q := by
    funext q
    rw [neg_one_mul]
  rw [he, d_mul (hU := hU) _ _ _ _ (const_smooth (hU := hU) p (-1)) hf,
    d_const (hU := hU), mul_zero, add_zero, neg_one_mul]

section Complex
open Geo0702.BundleData

variable {k : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
  {B' : SmoothVectorBundle S (k + k) ι E}

private theorem modelI_add (x y : Euclidean (k + k)) :
    modelI k (x + y) = modelI k x + modelI k y := by
  ext j
  induction j using Fin.addCases with
  | left j => simp only [modelI, Fin.addCases_left, Pi.add_apply, neg_add_rev, add_comm]
  | right j => simp only [modelI, Fin.addCases_right, Pi.add_apply]

theorem complex_compatible (D : LocalConnectionData B' α) (C : Connection B')
    (J : ComplexStructure B') : complex_compatibleOn D C J := by
  intro h hJ hA X s
  apply ConnectionForms.section_ext
  intro q
  have H (i : α) (p : D.domain i) (t : Section B') :
      coef (D.frame i) (J.mulISection t) p = modelI k (coef (D.frame i) t p) :=
    hJ i p (t.val p.val)
  obtain ⟨i, hi⟩ := D.covers q
  let p : D.domain i := ⟨q, hi⟩
  let v := X.val p.val
  change (C.cov X (J.mulISection s)).val p.val = (J.mulISection (C.cov X s)).val p.val
  apply ((D.frame i).basis p).equivFun.injective
  change coef (D.frame i) (C.cov X (J.mulISection s)) p =
    coef (D.frame i) (J.mulISection (C.cov X s)) p
  rw [H, cov_coordinates D C h, cov_coordinates D C h]
  have hd : diffColumn (D.frame i) (J.mulISection s) p v =
      modelI k (diffColumn (D.frame i) s p v) := by
    ext j
    induction j using Fin.addCases with
    | left j =>
      simp only [diffColumn, H, modelI, Fin.addCases_left]
      exact d_neg (hU := D.isOpen i) _ _ _ (coef_smooth (D.frame i) s p _)
    | right j =>
      simp only [diffColumn, H, modelI, Fin.addCases_right]
  change diffColumn (D.frame i) (J.mulISection s) p v +
      (D.matrix i p v).mulVec (coef (D.frame i) (J.mulISection s) p) =
    modelI k (diffColumn (D.frame i) s p v + (D.matrix i p v).mulVec (coef (D.frame i) s p))
  rw [hd, H, hA, modelI_add]

private theorem deriv_neg {f : M → ℝ} {p : M} (v : TangentSpace S p)
    (hf : VectorSmoothAt S.smoothStructure.val f p) :
    scalarDerivative S (fun q => -f q) p v = -scalarDerivative S f p v := by
  obtain ⟨F, hF, he⟩ := SmoothManifolds.exists_global_representative S p _
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  let G : GlobalSmooth S := ⟨F, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hF⟩
  have hg : G.val =ᶠ[𝓝 p] f := he
  have hneg : (-G).val =ᶠ[𝓝 p] (fun q => -f q) := hg.mono fun q hq => by
    change -G.val q = -f q
    rw [hq]
  rw [ConnectionForms.scalarDerivative_representative _ (-G) p hneg v,
    ConnectionForms.scalarDerivative_representative _ G p hg v, map_neg, map_neg]

theorem hermitian_compatible (D : LocalConnectionData B' α) (C : Connection B')
    (J : ComplexStructure B') (g : HermitianMetric J) : hermitian_compatibleOn D C J g := by
  intro h hskew hg hJ hA
  have hC := complex_compatible D C J h hJ hA
  let reForm : (p : M) → LinearMap.BilinForm ℝ (E p) :=
    fun p => (g.form p).compr₂ Complex.reLm
  have hmetric := metric_compatible D C reForm h hskew hg
  refine ⟨hC, ?_⟩
  intro X s t p
  let f : M → ℝ := fun q => (g.form q ((J.mulISection s).val q) (t.val q)).re
  have hf : VectorSmoothAt S.smoothStructure.val f p := by
    obtain ⟨i, hi⟩ := D.covers p
    apply (dot_smooth (D.frame i) (J.mulISection s) t ⟨p, hi⟩).congr
    filter_upwards [(D.isOpen i).mem_nhds hi] with q hq
    rw [totalize_of_mem _ q hq]
    exact (hg i ⟨q, hq⟩ _ _).symm
  have hre := hmetric X s t p
  have him := hmetric X (J.mulISection s) t p
  change scalarDerivative S f p (X.val p) = _ at him
  rw [hC X s] at him
  have hi (q : M) (x y : E q) : (g.form q (J.mulI q x) y).re = -(g.form q x y).im := by
    rw [g.linear_i, Complex.mul_re]
    simp
  change scalarDerivative S f p (X.val p) =
    (g.form p (J.mulI p ((C.cov X s).val p)) (t.val p)).re +
      (g.form p (J.mulI p (s.val p)) ((C.cov X t).val p)).re at him
  rw [hi, hi] at him
  have he : (fun q => (g.form q (s.val q) (t.val q)).im) = fun q => -f q := by
    funext q
    change _ = -(g.form q (J.mulI q (s.val q)) (t.val q)).re
    rw [hi, neg_neg]
  constructor
  · rw [Complex.add_re]
    exact hre
  · rw [he, deriv_neg _ hf, him, Complex.add_im]
    ring

end Complex

end
end Geo0702.ConnectionGluing
