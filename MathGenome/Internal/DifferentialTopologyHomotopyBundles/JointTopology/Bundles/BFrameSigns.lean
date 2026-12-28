import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSigns
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BReductions
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.FrameObstruction
open JointTopology.Homotopy Stages BOrientationSpec FiberBundle
open private metricOf from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

/-- Exactness on path components makes the two completions of one fixed
partial frame representatives for all components. -/
private lemma two (n : ℕ) (hn : 0 < n) :
    ∃ a b : V ℝ n n, ∀ c, Joined a c ∨ Joined b c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hb := (prove_realStages (j+1) j le_rfl).1
  rw [Nat.sub_self] at hb
  obtain ⟨x⟩ := (conn ℝ (j+1) (j+1) le_rfl).1
  have pc := (conn ℝ (j+1) j (by omega)).2.1 (by rw [Module.finrank_self]; omega)
  obtain ⟨e,_,⟨f⟩⟩ := hb.2 (drop x)
  obtain ⟨g⟩ := HSphereConn.zero.{0}.1
  let E := (e.trans f).trans g
  refine ⟨(E.symm 0).val,(E.symm 1).val,fun c => ?_⟩
  obtain ⟨z,hz⟩ := (C1_8.components drop x (serre hb) (ZerothHomotopy.mk c)).mpr
    ((pathConnectedSpace_iff_zerothHomotopy.mp pc).2.elim _ _)
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective z
  have h : Joined y.val c := Quotient.exact hz
  have hy : E y = 0 ∨ E y = 1 := by omega
  rcases hy with hy|hy
  · left
    rwa [← hy,E.symm_apply_apply]
  · right
    rwa [← hy,E.symm_apply_apply]

variable {X : Type u} [TopologicalSpace X] (W : VBundle ℝ X) (m : W.Metric)
    (i : Chart W) (x : X)

/-- Use an orthonormal chart for transport only. The determinant below
is evaluated in the original, possibly non-isometric chart. -/
private lemma twoFull (hr : 0 < W.rank) :
    ∃ a b : Full W m x, ∀ c, Joined a c ∨ Joined b c := by
  obtain ⟨B,hB,_⟩ := Frames.metricCharts W (trivializationAt W.F W.E x) m
  let y : (trivializationAt W.F W.E x).baseSet :=
    ⟨x,mem_baseSet_trivializationAt _ _ _⟩
  let L : Ambient ℝ W.rank ≃L[ℝ] W.E x :=
    (Reductions.eu ℝ W.rank).symm.trans (B y).toContinuousLinearEquiv
  have eq (v w) : m.inner x (L v) (L w) = inner ℝ v w := by
    change m.inner y.val (B y _) (B y _) = _
    rw [hB,← Reductions.eu_inner]
    simp
  let f : V ℝ W.rank W.rank → Full W m x := fun a =>
    ⟨fun t => L (a.val t),fun t s => (eq _ _).trans (orthonormal_iff_ite.mp a.property t s)⟩
  have hf : Continuous f := (continuous_pi fun t =>
    L.continuous.comp ((continuous_apply t).comp continuous_subtype_val)).subtype_mk _
  obtain ⟨a,b,h⟩ := two W.rank hr
  refine ⟨f a,f b,fun c => ?_⟩
  have ho : Orthonormal ℝ (fun t => L.symm (c.val t)) := by
    apply orthonormal_iff_ite.mpr
    intro t s
    rw [← eq,L.apply_symm_apply,L.apply_symm_apply,c.property]
  let d : V ℝ W.rank W.rank := ⟨_,ho⟩
  have hd : f d = c := Subtype.ext (funext fun _ => L.apply_symm_apply _)
  rw [← hd]
  exact (h d).imp (fun p => p.map hf) (fun p => p.map hf)

private lemma volumeNonzero (hi : x ∈ i.val.baseSet) (a : Full W m x) :
    volume W m i x hi a ≠ 0 := by
  have li : LinearIndependent ℝ a.val := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    let f : W.E x →ₗ[ℝ] ℝ :=
      { toFun := m.inner x (a.val k)
        map_add' := m.add x _
        map_smul' := m.smul x _ }
    have e := congrArg f hc
    rw [map_sum,map_zero] at e
    simpa [map_smul, f, a.property] using e
  let b := (EuclideanSpace.basisFun (Fin W.rank) ℝ).toBasis
  let L := (frame W i x hi).symm.toLinearEquiv
  have li' := li.map' L.toLinearMap L.ker
  have hc : Fintype.card (Fin W.rank) = Module.finrank ℝ (DiskSpec.E W.rank) := by
    exact (Module.finrank_eq_card_basis b).symm
  have hn := (b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank' _ li' hc)).ne_zero
  rw [coe_basisOfLinearIndependentOfCardEqFinrank'] at hn
  exact hn

set_option synthInstance.maxHeartbeats 160000 in
private lemma same (hi : x ∈ i.val.baseSet) {a b : Full W m x} (h : Joined a b) :
    label W m i x hi a = label W m i x hi b := by
  have hv : Continuous (volume W m i x hi) := by
    unfold volume
    simp only [Module.Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro s t
    exact ((EuclideanSpace.basisFun (Fin W.rank) ℝ).toBasis.coord s).continuous_of_finiteDimensional.comp
      ((frame W i x hi).symm.continuous.comp ((continuous_apply t).comp continuous_subtype_val))
  obtain ⟨p⟩ := h
  have no (s t) (hs : volume W m i x hi (p s) ≤ 0)
      (ht : 0 ≤ volume W m i x hi (p t)) : False := by
    obtain ⟨r,hr⟩ := intermediate_value_univ s t (hv.comp p.continuous) (show
      (0 : ℝ) ∈ Set.Icc _ _ from ⟨hs,ht⟩)
    exact volumeNonzero W m i x hi (p r) hr
  unfold label
  have h0 := no 0 1
  have h1 := no 1 0
  rw [p.source,p.target] at h0 h1
  split_ifs with ha hb hb
  · rfl
  · exact (h1 (le_of_not_gt hb) ha.le).elim
  · exact (h0 (le_of_not_gt ha) hb.le).elim
  · rfl

private lemma both (hr : 0 < W.rank) (hi : x ∈ i.val.baseSet) (a : Full W m x) :
    Set.range (label W m i x hi) = {1,-1} := by
  let k : Fin W.rank := ⟨0,hr⟩
  have neg (v w) : m.inner x v (-w) = -m.inner x v w := by
    simpa using m.smul x v (-1) w
  have neg' (v w) : m.inner x (-v) w = -m.inner x v w := by
    rw [← m.symm,neg,star_neg,m.symm]
  let b : Full W m x := ⟨Function.update a.val k (-a.val k),by
    intro s t
    by_cases hs : s = k <;> by_cases ht : t = k <;>
      simp [hs,ht,neg',neg,a.property]
    simp_all [eq_comm]⟩
  have hb : volume W m i x hi b = -volume W m i x hi a := by
    let v := fun t => (frame W i x hi).symm (a.val t)
    have e : (fun t => (frame W i x hi).symm (b.val t)) = Function.update v k (-v k) := by
      funext t
      by_cases h : t = k <;> simp [b,v,h]
    unfold volume
    rw [e,AlternatingMap.map_update_neg,Function.update_eq_self]
  apply Set.Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    unfold label
    split <;> simp
  rintro z (rfl|hz)
  · rcases lt_or_gt_of_ne (volumeNonzero W m i x hi a) with h|h
    · exact ⟨b,by simp [label,hb,h]⟩
    · exact ⟨a,by simp [label,h]⟩
  · change z = -1 at hz
    subst z
    rcases lt_or_gt_of_ne (volumeNonzero W m i x hi a) with h|h
    · exact ⟨a,by simp [label,not_lt.mpr h.le]⟩
    · exact ⟨b,by simp [label,hb,not_lt.mpr h.le]⟩

/-- In positive rank both signs occur and classify the full-frame components. -/
theorem fiberSigns : fiberSignsType.{u} := by
  intro X _ _ W hr
  refine ⟨metricOf W,fun m i x hi => ?_⟩
  obtain ⟨a,b,h⟩ := twoFull W m x hr
  have r := both W m i x hr hi a
  let l := label W m i x hi
  have eq : ∀ {c d}, Joined c d → l c = l d := fun p => same W m i x hi p
  have ne : l a ≠ l b := by
    intro he
    have hc (c) : l a = l c := (h c).elim eq (fun p => he.trans (eq p))
    obtain ⟨c,hc'⟩ : (1 : ℝ) ∈ Set.range l := by unfold l; rw [r]; simp
    obtain ⟨d,hd⟩ : (-1 : ℝ) ∈ Set.range l := by unfold l; rw [r]; simp
    have bad : (1 : ℝ) = -1 := hc'.symm.trans (((hc c).symm.trans (hc d)).trans hd)
    norm_num at bad
  refine ⟨r,fun c d => ⟨eq,fun e => ?_⟩⟩
  rcases h c with p|p <;> rcases h d with q|q
  · exact p.symm.trans q
  · exact (ne ((eq p).trans (e.trans (eq q).symm))).elim
  · exact (ne ((eq q).trans (e.symm.trans (eq p).symm))).elim
  · exact p.symm.trans q

end JointTopology.Bundles.FrameObstruction
