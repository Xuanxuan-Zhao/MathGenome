import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCPTangent
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16

noncomputable section
namespace JointTopology.ProjectiveTangent
open Bundles Bundles.Projective Filter Topology
open scoped ComplexConjugate ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma reflected (p : ℂ × ℝ) : reflect (reflect p) = p := by simp [reflect]
lemma onSurface {p : ℂ × ℝ} (h : p ∈ surface) : reflect p ∈ surface := by
  simpa [surface,radiusSq,reflect] using h

lemma param_spec (z : ℂ) : param z ∈ surface ∧ stereo (param z) = z ∧ (param z).2 ≠ 1 := by
  have h := Complex.normSq_nonneg z
  have hd : 1 + Complex.normSq z ≠ 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · change Complex.normSq _ + _ ^ 2 = 1
    simp only [param,Complex.real_smul,map_mul,Complex.normSq_ofReal]
    field_simp
    ring
  · simp only [stereo,param,sub_sub_cancel,Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (div_ne_zero two_ne_zero hd))
  · simp [param,hd]

lemma inverse_param {p : ℂ × ℝ} (hp : p ∈ surface) (ht : p.2 ≠ 1) :
    param (stereo p) = p := by
  change Complex.normSq p.1 + p.2 ^ 2 = 1 at hp
  have hd : 1 - p.2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have eq : 1 + Complex.normSq (stereo p) = 2 / (1 - p.2) := by
    simp only [stereo,Complex.normSq_div,Complex.normSq_ofReal]
    field_simp
    linarith
  unfold param
  rw [eq,div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),sub_sub_cancel, Complex.real_smul]
  exact Prod.ext (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)) rfl

lemma disk_boundary : frontier ball = surface := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  have hb : IsClosed ball := isClosed_le hc continuous_const
  ext p
  rw [frontier_eq_closure_inter_closure,hb.closure_eq]
  change (radiusSq p ≤ 1 ∧ p ∈ closure ballᶜ) ↔ radiusSq p = 1
  constructor
  · intro h
    exact le_antisymm h.1 (closure_minimal (s := ballᶜ)
      (t := {p | 1 ≤ radiusSq p}) (fun x (h : ¬radiusSq x ≤ 1) => (not_le.mp h).le)
      (isClosed_le continuous_const hc) h.2)
  intro h
  refine ⟨h.le,?_⟩
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝[>] 1) (𝓝 p) := by
    have f :
      Continuous (fun t : ℝ => t • p) := by fun_prop
    have g := f.continuousAt (x := 1) |>.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
    rw [one_smul] at g
    exact g
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  change ¬radiusSq (t • p) ≤ 1
  have eq : radiusSq (t • p) = t^2 * radiusSq p := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
      map_mul,Complex.normSq_ofReal,smul_eq_mul]
    ring
  rw [eq,h]
  nlinarith

lemma smooth_param : ContDiff ℝ ∞ param := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hd : ∀ z, 1 + Complex.normSq z ≠ 0 := fun z => by
    linarith [Complex.normSq_nonneg z]
  have hr : ContDiff ℝ ∞ (fun z : ℂ => 2 / (1 + Complex.normSq z)) :=
    contDiff_const.div (contDiff_const.add hn) hd
  exact (hr.smul contDiff_id).prodMk (contDiff_const.sub hr)

lemma smooth_stereo : ContDiffOn ℝ ∞ stereo {p | p.2 ≠ 1} := by
  unfold stereo
  simp only [div_eq_mul_inv]
  apply contDiffOn_fst.mul
  apply ContDiffOn.inv
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).contDiffOn
  · exact fun p hp => Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hp))

lemma switch {p : ℂ × ℝ} (hp : p ∈ surface) (h : p.2 ≠ 1) :
    (stereo p ≠ 0 ↔ p.2 ≠ -1) ∧
    (p.2 ≠ -1 → stereo (reflect p) = 1 / stereo p) := by
  change Complex.normSq p.1 + p.2 ^ 2 = 1 at hp
  have hd := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h.symm)
  have hn : p.1 ≠ 0 ↔ p.2 ≠ -1 := by
    rw [← not_iff_not,not_not,not_not,← Complex.normSq_eq_zero]
    constructor
    · intro e
      have he : (p.2-1)*(p.2+1) = 0 := by linarith
      rcases mul_eq_zero.mp he with a|a
      · exact (h (by linarith)).elim
      linarith
    · intro e; rw [e] at hp; linarith
  constructor
  · rw [stereo,div_ne_zero_iff,hn]; exact and_iff_left hd
  intro k
  have hk : ((1 - -p.2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by intro e; apply k; linarith)
  have he : p.1 * conj p.1 = ((1 - p.2 : ℝ) : ℂ) * ((1 - -p.2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by linarith)
  unfold stereo reflect
  dsimp
  rw [one_div,inv_div,div_eq_div_iff hk (hn.mpr k),mul_comm]
  exact he

def patch (i : Fin 2) (z : ℂ) : Lines ℂ 1 :=
  line (Projective.insert i (fun _ => z))

lemma read_patch (i : Fin 2) (z : ℂ) :
    patch i z ∈ domain i ∧ affine i (patch i z) 0 = z := by
  simp [patch,line_domain,affine,ratio_line]

lemma other_patch (i j : Fin 2) (h : i ≠ j) (z : ℂ) :
    (patch i z ∈ domain j ↔ z ≠ 0) ∧
    (z ≠ 0 → patch i z = patch j (1 / z)) := by
  have a : i.succAbove (0 : Fin 1) = j := by revert h; decide +revert
  have b : j.succAbove (0 : Fin 1) = i := by revert h; decide +revert
  have u : (Projective.insert i (fun _ : Fin 1 => z)).val j = z :=
    a ▸ insert_other i (fun _ => z) 0
  constructor
  · rw [patch,line_domain,u]
  intro hz
  have hm : patch i z ∈ domain j := (line_domain _ _).mpr (u.trans_ne hz)
  have he : affine j (patch i z) = fun _ => 1 / z := by
    funext k
    rw [Subsingleton.elim k 0,affine,b,patch,ratio_line,insert_i,u]
  have e := insert_affine j (patch i z) hm
  rw [he] at e
  exact e.symm

open Classical in
def toLine (p : surface) :=
  if p.val.2 ≠ 1 then patch 0 (stereo p.val) else patch 1 (stereo (reflect p.val))

lemma north (p : surface) (h : p.val.2 ≠ 1) :
    toLine p = patch 0 (stereo p.val) := ite_eq_left h

lemma south (p : surface) (h : p.val.2 ≠ -1) :
    toLine p = patch 1 (stereo (reflect p.val)) := by
  by_cases k : p.val.2 ≠ 1
  · rw [north p k,(switch p.property k).2 h]
    exact (other_patch 0 1 (by decide) _).2 ((switch p.property k).1.mpr h)
  exact ite_eq_right k

lemma domains (p : surface) : (toLine p ∈ domain 0 ↔ p.val.2 ≠ 1) ∧
    (toLine p ∈ domain 1 ↔ p.val.2 ≠ -1) := by
  by_cases h : p.val.2 ≠ 1
  · rw [north p h]
    exact ⟨iff_of_true (read_patch _ _).1 h,
      (other_patch 0 1 (by decide) _).1.trans (switch p.property h).1⟩
  push Not at h
  have k : p.val.2 ≠ -1 := by linarith
  rw [south p k]
  refine ⟨(other_patch 1 0 (by decide) _).1.trans ?_,iff_of_true (read_patch _ _).1 k⟩
  rw [(switch (onSurface p.property) (by norm_num [reflect,h])).1]
  simp [reflect,h]

lemma injective : Function.Injective toLine := by
  intro p q he
  apply Subtype.ext
  by_cases h : p.val.2 ≠ 1
  · have k := (domains q).1.mp (he ▸ (domains p).1.mpr h)
    rw [north p h,north q k] at he
    have a := congrArg (fun x => affine 0 x 0) he
    simp only [(read_patch _ _).2] at a
    exact (inverse_param p.property h).symm.trans
      ((congrArg param a).trans (inverse_param q.property k))
  push Not at h
  have l : p.val.2 ≠ -1 := by linarith
  have k := (domains q).2.mp (he ▸ (domains p).2.mpr l)
  rw [south p l,south q k] at he
  have a := congrArg (fun x => affine 1 x 0) he
  simp only [(read_patch _ _).2] at a
  have b := congrArg param a
  rw [inverse_param (onSurface p.property) (by norm_num [reflect,h]),
    inverse_param (onSurface q.property) (by change -q.val.2 ≠ 1; exact fun e => k (by linarith))] at b
  simpa only [reflected] using congrArg reflect b

lemma surjective : Function.Surjective toLine := by
  intro x
  obtain ⟨i,hi⟩ := domain_cover x
  let z := affine i x 0
  have a : patch i z = x := by
    have e : (fun _ : Fin 1 => z) = affine i x := funext fun j =>
      congrArg (affine i x) (Subsingleton.elim 0 j)
    rw [patch,e,insert_affine _ _ hi]
  obtain ⟨hp,hs,ht⟩ := param_spec z
  fin_cases i
  · refine ⟨⟨param z,hp⟩,?_⟩
    rw [north _ ht]
    exact (congrArg (patch 0) hs).trans a
  · refine ⟨⟨reflect (param z),onSurface hp⟩,?_⟩
    rw [south _ (by change -(param z).2 ≠ -1; exact fun k => ht (by linarith))]
    change patch 1 (stereo (reflect (reflect (param z)))) = x
    rw [reflected,hs]
    exact a

theorem sphere : sphereType := by
  have hr : ContDiff ℝ ∞ reflect :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd.neg
  refine ⟨disk_boundary,smooth_param,hr.comp smooth_param,
    smooth_stereo,smooth_stereo.comp hr.contDiffOn ?_,
    fun z => ⟨(param_spec z).1,(param_spec z).2.1⟩,
    geometry (interleave 1), Equiv.ofBijective toLine ⟨injective,surjective⟩,?_⟩
  · intro p (hp : p.2 ≠ -1)
    change -p.2 ≠ 1
    exact fun h => hp (by linarith)
  intro p
  refine ⟨(domains p).1,(domains p).2,fun h => ⟨?_,inverse_param p.property h⟩,
    fun h => ⟨?_,?_⟩⟩
  · change (interleave 1).symm (interleave 1 (affine 0 (toLine p))) 0 = _
    rw [ContinuousLinearEquiv.symm_apply_apply,north p h,(read_patch _ _).2]
  · change (interleave 1).symm (interleave 1 (affine 1 (toLine p))) 0 = _
    rw [ContinuousLinearEquiv.symm_apply_apply,south p h,(read_patch _ _).2]
  · rw [inverse_param (onSurface p.property) (by change -p.val.2 ≠ 1; exact fun e => h (by linarith)),reflected]

theorem stable : CP.stableType := CP.stable
end JointTopology.ProjectiveTangent

namespace JointTopology.ProjectiveTangent
open Bundles Bundles.Projective Bundles.Projective.CP
open scoped Topology
variable {m : ℕ} {i j : Fin (m+1)} {p : X m}

lemma ratio_unit (hj : p ∈ domain j) (i : Fin (m+1)) :
    inc p (unit hj) i = ratio j p i := by
  rw [affine_formula j p _ (unit hj).property (one hj |>.trans_ne one_ne_zero)]
  change _ = inc p (unit hj) i / inc p (unit hj) j
  rw [one,div_one]

lemma scaled (hi : p ∈ domain i) (hj : p ∈ domain j) :
    ratio j p i • unit hi = unit hj := by rw [← ratio_unit hj,CP.span]

lemma affine_continuous (i : Fin (m+1)) :
    ContinuousOn (affine (K := ℂ) i) (domain i) :=
  continuousOn_pi.mpr fun k => ratio_cont i (i.succAbove k)

def localQ (i : Fin (m+1)) (p : X m) : CP.H p ≃ₗ[ℂ] Z m := by
  classical
  exact if h : p ∈ domain i then Q h else Q (covers p)

lemma localQ_eq (hi : p ∈ domain i) : localQ i p = Q hi := by
  simp [localQ,hi]

lemma transition (hi : p ∈ domain i) (hj : p ∈ domain j) (z : Z m) :
    localQ j p ((localQ i p).symm z) =
      graph j (Projective.insert j (affine j p)).val (ratio j p i • up i z) := by
  rw [localQ_eq hi,localQ_eq hj,← unit_val hj]
  let b := ((LinearMap.proj i).comp (inc p)).smulRight ((L p).mkQ (up i z))
  have e : b (unit hi) = (L p).mkQ (up i z) := by
    change inc p (unit hi) i • (L p).mkQ (up i z) = _
    rw [one,one_smul]
  have eq : (Q hi).symm z = b := by
    apply (Q hi).injective
    rw [LinearEquiv.apply_symm_apply,Q_apply hi b _ e]
    ext; simp [graph,up]
  rw [eq]
  apply Q_apply
  rw [← scaled hi hj,map_smul,e,map_smul]

/-- Tangent transition functions in the graph coordinates of CP.stable. -/
def tangentCore (m : ℕ) : VectorBundleCore ℂ (X m) (Z m) (Fin (m+1)) where
  baseSet := domain
  isOpen_baseSet := domain_open
  indexAt := CP.base
  mem_baseSet_at := covers
  coordChange i j p := ((localQ i p).symm.trans (localQ j p)).toLinearMap.toContinuousLinearMap
  coordChange_self i p _ z := (localQ i p).apply_symm_apply z
  coordChange_comp i j k p _ z := by
    change localQ k p ((localQ j p).symm (localQ j p ((localQ i p).symm z))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  continuousOn_coordChange i j := by
    rw [continuousOn_clm_apply]
    intro z
    have hc : ContinuousOn (fun p : X m => (CP.F j (affine j p, ratio j p i • up i z)).1)
        (domain i ∩ domain j) :=
      ((smoothF j).continuous.comp_continuousOn
        (((affine_continuous j).mono Set.inter_subset_right).prodMk
        (((ratio_cont j i).mono Set.inter_subset_right).smul continuousOn_const))).fst
    exact hc.congr fun p hp => transition hp.1 hp.2 z

def tangent (m : ℕ) : VBundle ℂ (X m) where
  F := Z m
  E := (tangentCore m).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Z m))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Z m))

lemma tangent_rank (m : ℕ) : (tangent m).rank = m := by
  change Module.finrank ℂ (Fin m → ℂ) = m
  simp

def tangentId (p : X m) : (tangent m).E p ≃ₗ[ℂ] CP.H p := (localQ (CP.base p) p).symm

lemma tangent_chart (hi : p ∈ domain i) (v : (tangent m).E p) :
    ((tangentCore m).localTriv i ⟨p,v⟩).2 = Q hi (tangentId p v) := by
  rw [← localQ_eq hi]
  rfl

def dualCore (m : ℕ) : VectorBundleCore ℂ (X m) ℂ (Fin (m+1)) where
  baseSet := domain
  isOpen_baseSet := domain_open
  indexAt := CP.base
  mem_baseSet_at := covers
  coordChange i j p := ratio j p i • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i p h z := by
    change ratio i p i * z = z
    rw [← ratio_unit h,one,one_mul]
  coordChange_comp i j k p h z := by
    change ratio k p j * (ratio j p i * z) = ratio k p i * z
    have e := congrArg (fun v => inc p v i) (scaled h.1.2 h.2)
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,ratio_unit h.1.2,ratio_unit h.2] at e
    rw [← mul_assoc,e]
  continuousOn_coordChange i j :=
    ((ratio_cont j i).mono Set.inter_subset_right).smul continuousOn_const

def dualLine (m : ℕ) : VBundle ℂ (X m) where
  F := ℂ
  E := (dualCore m).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ ℂ)

def dualId (p : X m) : (p.space →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (dualLine m).E p :=
  show (p.space →ₗ[ℂ] ℂ) ≃ₗ[ℂ] ℂ from
  LinearEquiv.ofBijective (LinearMap.applyₗ (unit (covers p))) (by
    constructor
    · intro f g e
      change f (unit (covers p)) = g (unit (covers p)) at e
      ext x
      rw [← CP.span (covers p) x,map_smul,map_smul,e]
    intro c
    refine ⟨c • (LinearMap.proj (CP.base p)).comp (inc p),?_⟩
    change c * inc p (unit (covers p)) _ = c
    rw [one,mul_one])

lemma dual_chart (hi : p ∈ domain i) (a : p.space →ₗ[ℂ] ℂ) :
    ((dualCore m).localTriv i ⟨p,dualId p a⟩).2 = a (unit hi) := by
  change ratio i p (CP.base p) • a (unit (covers p)) = _
  rw [← map_smul,scaled (covers p) hi]

abbrev trivialLine (m : ℕ) :=
  (VBundle.trivial ℂ PUnit.{1} 1).pullback (ContinuousMap.const (X m) PUnit.unit)
abbrev stabilized (m : ℕ) := (tangent m).sum (trivialLine m)

def splitMap (p : X m) : (stabilized m).E p ≃ₗ[ℂ] (Fin (m+1) → (dualLine m).E p) :=
  ((LinearEquiv.prodCongr (tangentId p) (LinearEquiv.funUnique (Fin 1) ℂ ℂ)).trans
    (S p).symm).trans (LinearEquiv.piCongrRight fun _ => dualId p)

lemma rank_stabilized (m : ℕ) : (stabilized m).rank = m+1 := by
  change Module.finrank ℂ ((Fin m → ℂ) × (Fin 1 → ℂ)) = _
  simp [Module.finrank_prod]

lemma second_cont (m : ℕ) : Continuous (fun z : (stabilized m).Total =>
    (z.2.2 : Fin 1 → ℂ) 0) := by
  have f := (FiberBundle.Prod.isInducing_diag (tangent m).F (tangent m).E
    (trivialLine m).F (trivialLine m).E).continuous.snd
  exact (continuous_apply 0).comp
    (((Bundle.Trivial.homeomorphProd PUnit.{1} (Fin 1 → ℂ)).continuous.comp
      (Pullback.continuous_lift (Fin 1 → ℂ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℂ))
        (⇑(ContinuousMap.const (X m) PUnit.unit)))).snd.comp f)

lemma split_cont (j : Fin (m+1)) : Continuous (fun z : (stabilized m).Total =>
    (⟨z.1,splitMap z.1 z.2 j⟩ : (dualLine m).Total)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let i := CP.base x.1
  have hi : x.1 ∈ domain i := covers _
  have hb := (FiberBundle.continuous_proj (stabilized m).F (stabilized m).E).continuousAt (x := x)
  have hu := hb.preimage_mem_nhds ((domain_open i).mem_nhds hi)
  let e := (dualCore m).localTriv i
  refine (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hu).mpr ?_
  let f : (stabilized m).Total → (tangent m).Total := fun z => ⟨z.1,z.2.1⟩
  have hf : Continuous f := (FiberBundle.Prod.isInducing_diag (tangent m).F (tangent m).E
    (trivialLine m).F (trivialLine m).E).continuous.fst
  let t := (tangentCore m).localTriv i
  have ht : ContinuousAt (fun z => (t (f z)).2) x :=
    (t.continuousAt (show f x ∈ t.source from hi) |>.comp hf.continuousAt).snd
  have ha := ((affine_continuous i).continuousAt ((domain_open i).mem_nhds hi)).comp hb
  have hc := ((smoothR i).continuous.continuousAt.comp
    (ha.prodMk (ht.prodMk (second_cont m).continuousAt)))
  apply (hb.prodMk ((continuous_apply j).continuousAt.comp hc)).congr
  filter_upwards [hu] with y hy
  have h : y.1 ∈ domain i := hy
  let b : CP.H y.1 × ℂ := (tangentId y.1 y.2.1, (y.2.2 : Fin 1 → ℂ) 0)
  change (y.1,R i (affine i y.1,(t ⟨y.1,y.2.1⟩).2,b.2) j) =
    (y.1,((dualCore m).localTriv i ⟨y.1,dualId y.1 (((S y.1).symm b) j)⟩).2)
  rw [dual_chart h,tangent_chart h]
  change (y.1,R i (affine i y.1,Q h b.1,b.2) j) = _
  rw [reverse_formula h b]
  rfl

def splitting (m : ℕ) : Characteristic.LineSplitting (stabilized m) (fun _ => dualLine m) where
  rank _ := Module.finrank_self ℂ
  coord p := (splitMap p).trans
    (LinearEquiv.piCongrLeft ℂ (fun _ : Fin (stabilized m).rank => (dualLine m).E p)
      (finCongr (rank_stabilized m).symm))
  continuous j := split_cont ((finCongr (rank_stabilized m).symm).symm j)

def sectionLine (i : Fin (m+1)) (p : X m) (c : ℂ) : (dualLine m).E p :=
  dualId p (c • (LinearMap.proj i).comp (inc p))

lemma section_chart (i : Fin (m+1)) (hj : p ∈ domain j) (c : ℂ) :
    ((dualCore m).localTriv j ⟨p,sectionLine i p c⟩).2 = c * ratio j p i := by
  rw [sectionLine,dual_chart hj,← ratio_unit hj]
  rfl

lemma section_cont (i : Fin (m+1)) : Continuous (fun z : X m × ℂ =>
    (⟨z.1,sectionLine i z.1 z.2⟩ : (dualLine m).Total)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let j := CP.base z.1
  have h : z.1 ∈ domain j := covers _
  have hu := (continuousAt_fst (p := z)).preimage_mem_nhds ((domain_open j).mem_nhds h)
  refine (((dualCore m).localTriv j).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hu).mpr ?_
  apply (continuousAt_fst.prodMk (continuousAt_snd.mul
    (((ratio_cont j i).continuousAt ((domain_open j).mem_nhds h)).comp continuousAt_fst))).congr
  filter_upwards [hu] with w hw
  exact Prod.ext rfl (section_chart i (show w.1 ∈ domain j from hw) w.2).symm

def dualDescription (m : ℕ) : ProjectiveRingSpec.Dual (dualLine m).underlyingReal where
  identify p := (dualId p).symm.toAddEquiv
  scalar p t v := (dualId p).symm.map_smul (t : ℂ) v
  coord := sectionLine
  formula i p t v := by
    change (dualId p).symm (dualId p _) v = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  cont := section_cont

open Characteristic P202Specs.CupProduct
lemma line_rank (m : ℕ) : (dualLine m).rank = 1 := Module.finrank_self ℂ

def complexFrameMap (hi : p ∈ domain i) : ℂ ≃ₗ[ℂ] (dualLine m).E p :=
  (((dualCore m).localTriv i).continuousLinearEquivAt ℂ p hi).symm.toLinearEquiv

lemma complexFrameMap_apply (hi : p ∈ domain i) (c : ℂ) :
    complexFrameMap hi c = sectionLine i p c := by
  apply (((dualCore m).localTriv i).continuousLinearEquivAt ℂ p hi).injective
  change _ = ((dualCore m).localTriv i ⟨p,sectionLine i p c⟩).2
  rw [section_chart i hi,← ratio_unit hi,one,mul_one]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

lemma orderedFrame {Y : Type} [TopologicalSpace Y] (W : VBundle ℂ Y)
    (r : W.rank = 1) (h : W.underlyingReal.rank = 2 * W.rank)
    (k : W.underlyingReal.rank = 2) (x : Y) (e : ℂ ≃ₗ[ℂ] W.E x)
    (b : BOrientationSpec.Frame W.underlyingReal x)
    (hb : ∀ z, b z = e (((k ▸ z : DiskSpec.E 2) 0 : ℂ) + Complex.I * (k ▸ z : DiskSpec.E 2) 1)) :
    ComplexFrame W h x b := by
  let : Unique (Fin W.rank) := by rw [r]; infer_instance
  refine ⟨(Module.Basis.singleton (Fin W.rank) ℂ).map e,?_⟩
  intro z
  rw [Fintype.sum_unique,Module.Basis.map_apply,Module.Basis.singleton_apply,← map_smul,smul_eq_mul,mul_one,hb]
  have a : (default : Fin W.rank).val = 0 := by omega
  have aux {n : ℕ} (k : n = 2) (z : DiskSpec.E n) (i : Fin n) (j : Fin 2)
      (he : i.val = j.val) : (k ▸ z : DiskSpec.E 2) j = z i := by
    subst n; rw [Fin.ext he]
  congr 1
  rw [aux k z ⟨2*(default : Fin W.rank).val,by omega⟩ 0 (by simp [a]),
    aux k z ⟨2*(default : Fin W.rank).val+1,by omega⟩ 1 (by simp [a])]

def realCoords : DiskSpec.E 2 ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z 0 : ℂ) + Complex.I * z 1
    invFun := fun w => WithLp.toLp 2 ![w.re,w.im]
    left_inv := by intro z; ext j; fin_cases j <;> simp
    right_inv := by intro w; apply Complex.ext <;> simp
    map_add' := by intro x y; apply Complex.ext <;> simp
    map_smul' := by intro a x; apply Complex.ext <;> simp }

def coordAdjust {n : ℕ} (e : n = 2) : DiskSpec.E n ≃L[ℝ] ℂ := e.symm ▸ realCoords

lemma coordAdjust_apply {n : ℕ} (e : n = 2) (z : DiskSpec.E n) :
    coordAdjust e z = realCoords (e ▸ z) := by subst n; rfl

lemma normalizedLine (ht : topComplexType.{0}) (ho : BOrientationSpec.assemblyType.{0})
    (μ : NaturalCohomologyRing.{0,0} ℤ) (m : ℕ) :
    ∃ D : ProjectiveRingSpec.ComplexData m,
      ProjectiveRingSpec.Matches D (chern μ (dualLine m) 1) := by
  let W := dualLine m
  obtain ⟨h,_,hh⟩ := ht μ W
  have r : W.rank = 1 := line_rank m
  have k : W.underlyingReal.rank = 2 := by omega
  have pos : 0 < W.underlyingReal.rank := by omega
  obtain ⟨O⟩ := ho W.underlyingReal
  obtain ⟨φ,hφ,read⟩ := hh pos O
  refine ⟨⟨W.underlyingReal,k,pos,dualDescription m,O,φ,?_⟩,?_⟩
  · intro i p hp
    let e := complexFrameMap hp
    let b : BOrientationSpec.Frame W.underlyingReal p :=
      (coordAdjust k).trans ((show ℂ ≃ₗ[ℂ] ℂ from e).restrictScalars ℝ).toContinuousLinearEquiv
    have hb (z) : b z = e (realCoords (k ▸ z)) := congrArg e (coordAdjust_apply k z)
    refine ⟨b,fun z => (hb z).trans (complexFrameMap_apply hp _),
      hφ p b (orderedFrame W r h k p e b hb)⟩
  · have aux (n : ℕ) (a : n = 1) (d : W.underlyingReal.rank = 2*n) :
        ReadsTop W.underlyingReal d pos O φ (chern μ W n) →
        ReadsTop W.underlyingReal k pos O φ (chern μ W 1) := by
      subst n; exact id
    exact aux _ r h read
end JointTopology.ProjectiveTangent

namespace JointTopology.ProjectiveTangent
open Bundles.Projective Characteristic P202Specs P202Specs.CupProduct
open CategoryTheory P202Specs.SingularChains
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

lemma modelsT (m : ℕ) : ModelsTangent (tangent m) := by
  let a := interleave m
  obtain ⟨B⟩ := SmoothManifolds.TangentBundle.exists_bundle (model a)
  refine ⟨tangent_rank m,geometry a,B,fun p => (CP.E a B p).trans
    ((tangentId p).symm.restrictScalars ℝ),LinearEquiv.refl ℂ (CP.Z m),?_⟩
  intro i
  refine ⟨(tangentCore m).localTriv i, inferInstanceAs (((tangentCore m).localTriv i).IsLinear ℂ),
    rfl,?_⟩
  intro p hp v
  have h : p ∈ domain i := hp
  change ((tangentCore m).localTriv i ⟨p,(tangentId p).symm (CP.E a B p v)⟩).2 = _
  rw [tangent_chart h,LinearEquiv.apply_symm_apply]
  exact CP.compatible a B h v

lemma modelsD (m : ℕ) : ModelsDual (dualLine m) :=
  ⟨line_rank m,dualDescription m,fun p c v => (dualId p).symm.map_smul c v⟩

lemma vanishing (law : EulerLawsSpec.nonzeroType.{0,0}) : unstableType := by
  intro Y _ T
  let L := VBundle.trivial ℝ Y 1
  let V := T.sum L
  let s : ∀ y, V.E y := fun _ => (0,fun _ => (1 : ℝ))
  have hc : Continuous (fun y => (⟨y,s y⟩ : V.Total)) := by
    apply (FiberBundle.Prod.isInducing_diag T.F T.E L.F L.E).continuous_iff.mpr
    exact (Bundle.Trivialization.continuous_zeroSection ℝ (F := T.F) (E := T.E)).prodMk
      ((Bundle.Trivial.homeomorphProd Y (Fin 1 → ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  have hn (y : Y) : s y ≠ 0 := by
    intro he
    exact one_ne_zero (α := ℝ) (congrArg (fun v : V.E y => (v.2 : Fin 1 → ℝ) 0) he)
  exact ⟨s,hc,hn,fun O h => ((law V s hc hn ℤ).1 O h).1⟩

variable {Y : TopCat.{0}} (μ : NaturalCohomologyRing.{0,0} ℤ)

/-- Extract one component of a binomial in the full graded ring. Only the
unit and the chosen homogeneous class need to commute. -/
lemma binomial_degree {d : ℕ} (hd : 0 < d) (u : H ℤ Y d) (n i : ℕ) :
    letI := (μ.ring Y).gradedRing
    Characteristic.homogeneous Y (d*i) ((1+DirectSum.of _ d u)^n) = n.choose i • (DirectSum.of _ d u)^i := by
  letI := (μ.ring Y).gradedRing
  let x := DirectSum.of _ d u
  have e (k : ℕ) : Characteristic.homogeneous Y (d*i) (x^k) = if i = k then x^k else 0 := by
    obtain ⟨b,h⟩ := ProjectiveFormula.power_degree (μ.ring _) u k
    unfold x
    rw [h]
    change DirectSum.of _ _ ((DirectSum.of _ _ b) _) = _
    split
    · subst k; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (fun a => by
        have := Nat.eq_of_mul_eq_mul_left hd a; omega),map_zero]
  change Characteristic.homogeneous Y (d*i) ((1+x)^n) = _
  rw [add_comm,(Commute.one_right x).add_pow,map_sum]
  simp only [one_pow,mul_one,← nsmul_eq_mul',map_nsmul,e,smul_ite,smul_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i),zero_smul]

lemma signed_extract {u : H ℤ Y 2} (n i : ℕ) :
    letI := (μ.ring Y).gradedRing
    let x := DirectSum.of _ 2 u
    (-1 : ℤ)^i • Characteristic.homogeneous Y (4*i) ((1-x^2)^n) = n.choose i • x^(2*i) := by
  letI := (μ.ring Y).gradedRing
  let x := DirectSum.of _ 2 u
  obtain ⟨b,h⟩ := ProjectiveFormula.power_degree (μ.ring _) u 2
  have e : DirectSum.of (H ℤ Y) 4 (-b) = -(x^2) := by rw [map_neg]; exact congrArg Neg.neg h.symm
  have t := binomial_degree μ (by decide : 0 < 4) (-b) n i
  rw [e] at t
  change (-1 : ℤ)^i • Characteristic.homogeneous Y (4*i) ((1-x^2)^n) = _
  rw [sub_eq_add_neg,t,smul_comm,pow_mul]
  congr 1
  rcases Nat.even_or_odd i with hi|hi
  · rw [hi.neg_one_pow,hi.neg_pow,one_smul]
  · rw [hi.neg_one_pow,hi.neg_pow,neg_one_zsmul,neg_neg]

open CP
open scoped ComplexConjugate

def flip (m : ℕ) : Z m ≃ₗ[ℝ] Z m where
  toFun v j := conj (v j)
  invFun v j := conj (v j)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp
  left_inv := by intro v; ext; simp
  right_inv := by intro v; ext; simp

lemma flip_smul {m : ℕ} (c : ℂ) (v : Z m) : flip m (c • v) = conj c • flip m v := by
  ext j
  simp [flip]

def conjugateMap {m : ℕ} (f : Z m →L[ℂ] Z m) : Z m →ₗ[ℂ] Z m where
  toFun v := flip m (f (flip m v))
  map_add' := by intros; simp
  map_smul' := by intros; simp [flip_smul]

lemma flip_flip {m : ℕ} (v : Z m) : flip m (flip m v) = v :=
  (flip m).symm_apply_apply v

def conjugateCore (m : ℕ) : VectorBundleCore ℂ (X m) (Z m) (Fin (m+1)) where
  baseSet := domain
  isOpen_baseSet := domain_open
  indexAt := CP.base
  mem_baseSet_at := covers
  coordChange i j p := (conjugateMap ((tangentCore m).coordChange i j p)).toContinuousLinearMap
  coordChange_self i p h z := by
    change flip m ((tangentCore m).coordChange i i p (flip m z)) = z
    rw [(tangentCore m).coordChange_self i p h,flip_flip]
  coordChange_comp i j k p h z := by
    let f := (tangentCore m).coordChange
    change flip m (f j k p (flip m (flip m (f i j p (flip m z))))) =
      flip m (f i k p (flip m z))
    rw [flip_flip]
    exact congrArg (flip m) ((tangentCore m).coordChange_comp i j k p h _)
  continuousOn_coordChange i j := by
    rw [continuousOn_clm_apply]
    intro z
    exact (flip m).toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_clm_apply.mp ((tangentCore m).continuousOn_coordChange i j) (flip m z))

def barT (m : ℕ) : VBundle ℂ (X m) where
  F := Z m
  E := (conjugateCore m).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Z m))
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Z m))

/-- Pass from real and imaginary parts to the two conjugate summands. -/
def mix (m : ℕ) : (Z m × Z m) ≃ₗ[ℝ] (Z m × Z m) where
  toFun v := (v.1 + Complex.I • v.2, flip m (v.1 - Complex.I • v.2))
  invFun v := ((2:ℂ)⁻¹ • (v.1 + flip m v.2), (-Complex.I / 2) • (v.1 - flip m v.2))
  map_add' := by
    intros
    simp only [Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk,← map_add]
    apply Prod.ext
    · abel
    · exact congrArg (flip m) (by abel)
  map_smul' := by
    intro c v
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_sub,Prod.smul_mk,← map_smul,
      RingHom.id_apply,smul_comm c Complex.I]
  left_inv := by
    intro v
    simp only [flip_flip]
    ext j <;> simp <;> ring_nf
    simp [Complex.I_sq]
  right_inv := by
    intro v
    apply Prod.ext
    · ext j; simp; ring_nf; simp [Complex.I_sq]; ring
    · apply (flip m).injective
      simp only [flip_flip]
      ext j; simp; ring_nf; simp [Complex.I_sq]; ring

open Bundles.Operations

def conjugateIso (m : ℕ) : (tangent m).underlyingReal.Iso (barT m).underlyingReal where
  equiv _ := flip m
  continuous := by
    refine viaCharts (tangent m).underlyingReal (barT m).underlyingReal _ (fun _ => rfl)
      (flip m) (flip m).toContinuousLinearEquiv.continuous ?_
    intro x p _ _
    let f := (tangentCore m).coordChange (CP.base p.1) (CP.base x) p.1
    change flip m (f (flip m (flip m p.2))) = flip m (f p.2)
    rw [flip_flip]
  continuous_inv := by
    refine viaCharts (barT m).underlyingReal (tangent m).underlyingReal _ (fun _ => rfl)
      (flip m) (flip m).toContinuousLinearEquiv.continuous ?_
    intro x p _ _
    let f := (tangentCore m).coordChange (CP.base p.1) (CP.base x) p.1
    change f (flip m p.2) = flip m (flip m (f (flip m p.2)))
    rw [flip_flip]

lemma mix_change {m : ℕ} (f : Z m →L[ℂ] Z m) (v : Z m × Z m) :
    (f (mix m v).1, conjugateMap f (mix m v).2) = mix m (f v.1,f v.2) := by
  change (f (v.1 + Complex.I • v.2), flip m (f (flip m (flip m (v.1 - Complex.I • v.2))))) =
    (f v.1 + Complex.I • f v.2,flip m (f v.1 - Complex.I • f v.2))
  rw [flip_flip,map_add,map_sub,map_smul]

abbrev doubled (m : ℕ) := (tangent m).underlyingReal.sum (tangent m).underlyingReal
abbrev paired (m : ℕ) := (tangent m).sum (barT m)

def mixIso (m : ℕ) : (doubled m).Iso (paired m).underlyingReal where
  equiv _ := mix m
  continuous := by
    refine viaCharts (doubled m) (paired m).underlyingReal _ (fun _ => rfl)
      (mix m) (mix m).toContinuousLinearEquiv.continuous ?_
    intro x p _ _
    exact mix_change ((tangentCore m).coordChange (CP.base p.1) (CP.base x) p.1) p.2
  continuous_inv := by
    refine viaCharts (paired m).underlyingReal (doubled m) _ (fun _ => rfl)
      (mix m).symm (mix m).toContinuousLinearEquiv.symm.continuous ?_
    intro x p _ _
    apply (mix m).injective
    rw [LinearEquiv.apply_symm_apply]
    let f := (tangentCore m).coordChange (CP.base p.1) (CP.base x) p.1
    have e := mix_change f ((mix m).symm p.2)
    rw [LinearEquiv.apply_symm_apply] at e
    exact e.symm

lemma mix_action {m : ℕ} (c : ℂ) (v : Z m × Z m) :
    mix m (c.re • v.1 - c.im • v.2,c.im • v.1 + c.re • v.2) = c • mix m v := by
  apply Prod.ext
  · funext j
    apply Complex.ext <;> simp [mix] <;> ring
  · funext j
    apply Complex.ext <;> simp [mix,flip] <;> ring

def decomposition {m : ℕ} (C : Complexification (tangent m).underlyingReal) :
    C.W.Iso (paired m) where
  equiv p := {
    toAddEquiv := ((C.parts.equiv p).trans ((mixIso m).equiv p)).toAddEquiv
    map_smul' := by
      intro c v
      change mix m (C.parts.equiv p (c • v)) = c • mix m (C.parts.equiv p v)
      rw [C.action]
      exact mix_action c (C.parts.equiv p v) }
  continuous := (mixIso m).continuous.comp C.parts.continuous
  continuous_inv := C.parts.continuous_inv.comp (mixIso m).continuous_inv

lemma paired_rank (m : ℕ) : (paired m).rank = (tangent m).underlyingReal.rank := by
  change Module.finrank ℂ ((Fin m → ℂ) × (Fin m → ℂ)) = Module.finrank ℝ (Fin m → ℂ)
  rw [Module.finrank_prod,finrank_real_of_complex]
  exact (two_mul _).symm
end JointTopology.ProjectiveTangent

namespace JointTopology.ProjectiveTangent
open Characteristic P202Specs P202Specs.CupProduct ProjectiveFormula
open CategoryTheory P202Specs.SingularChains Bundles.Projective ComplexProjectiveRing
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
variable (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
  {Y : Type} [TopologicalSpace Y]

attribute [-instance] AddCommGroup.toIntModule in
lemma norm_unique {m : ℕ} (D : ProjectiveRingSpec.ComplexData m)
    {u v : H ℤ (space m) 2}
    (hu : ProjectiveRingSpec.Matches D u) (hv : ProjectiveRingSpec.Matches D v) : u = v := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (EulerSpec.integralEuler D.V D.O D.pos)
  have e := rep_unique (hu a ha) (hv a ha)
  have aux {d : ℕ} (h : 2 = d) (t : (h ▸ u : H ℤ (space m) d) = (h ▸ v : H ℤ (space m) d)) :
      u = v := by subst d; exact t
  exact aux D.rank.symm e

lemma stable_chern (wh : whitneyComplexType.{0}) (sp : splitComplexType.{0}) (m : ℕ) :
    letI := (μ.ring (space m)).gradedRing
    totalCh μ (trivialLine m) = 1 →
    totalCh μ (tangent m) = (1 + DirectSum.of _ 2 (chern μ (dualLine m) 1)) ^ (m+1) := by
  letI := (μ.ring (space m)).gradedRing
  intro ht
  have h : totalCh μ (stabilized m) = totalCh μ (tangent m) * totalCh μ (trivialLine m) :=
    wh μ _ _
  rw [ht,mul_one] at h
  rw [← h]
  have e := total_split μ _ _ _ (sp μ _ _ (splitting m))
  rw [List.map_const',List.prod_replicate,List.length_finRange,rank_stabilized] at e
  exact e

lemma component_chern (T : VBundle ℂ Y) (i : ℕ) :
    Characteristic.homogeneous (TopCat.of Y) (2*i) (totalCh μ T) = DirectSum.of _ (2*i) (chern μ T i) :=
  congrArg (DirectSum.of _ _) (total_component μ _ T (by decide : 0 < 2) i)

lemma chern_odd (T : VBundle ℂ Y) (i : ℕ) :
    totalCh μ T (2*i+1) = 0 := by
  letI := (μ.ring (TopCat.of Y)).gradedRing
  have h : (1 : HStar ℤ (TopCat.of Y)) = DirectSum.of _ 0
      (GradedMonoid.GOne.one : H ℤ (TopCat.of Y) 0) := rfl
  unfold totalCh total
  rw [h,DFinsupp.add_apply,DFinsupp.finsetSum_apply,DirectSum.of_eq_of_ne _ _ _ (by omega),zero_add]
  exact Finset.sum_eq_zero fun j _ => DirectSum.of_eq_of_ne _ _ _ (by omega)

lemma total_eq {V W : VBundle ℂ Y} (h : ∀ i, chern μ V i = chern μ W i) :
    totalCh μ V = totalCh μ W := by
  apply DFinsupp.ext
  intro n
  rcases Nat.even_or_odd n with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [← two_mul]
    have a := component_chern μ V i
    rw [h,← component_chern] at a
    exact DirectSum.of_injective _ a
  · rw [chern_odd,chern_odd]

lemma negative_power {A : Type} [Ring A] (x : A) (i : ℕ) :
    (-1 : ℤ)^i • x^i = (-x)^i := by
  rcases Nat.even_or_odd i with hi|hi
  · rw [hi.neg_one_pow,hi.neg_pow,one_smul]
  · rw [hi.neg_one_pow,hi.neg_pow,neg_one_zsmul]

lemma conjugate_total (conjLaw : comparisonConjugateType.{0}) (m : ℕ) (u : H ℤ (space m) 2) :
    letI := (μ.ring (space m)).gradedRing
    totalCh μ (tangent m) = (1+DirectSum.of _ 2 u)^(m+1) →
    totalCh μ (barT m) = (1-DirectSum.of _ 2 u)^(m+1) := by
  letI := (μ.ring (space m)).gradedRing
  intro ht
  have h := conjLaw μ (tangent m) (barT m)
    ⟨conjugateIso m,fun _ c v => flip_smul c v⟩
  rw [sub_eq_add_neg,← map_neg]
  apply DFinsupp.ext
  intro n
  rcases Nat.even_or_odd n with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [← two_mul]
    apply DirectSum.of_injective (β := H ℤ (space m)) (2*i)
    change Characteristic.homogeneous _ _ _ = Characteristic.homogeneous _ _ _
    rw [component_chern,h,map_zsmul,← component_chern,ht,
      binomial_degree μ (by decide),binomial_degree μ (by decide),smul_comm,negative_power,map_neg]
  rw [chern_odd,add_comm (1 : HStar ℤ (space m)),(Commute.one_right _).add_pow,DFinsupp.finsetSum_apply,eq_comm]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨b,hb⟩ := ProjectiveFormula.power_degree (μ.ring _) (-u) j
  rw [one_pow,mul_one,← nsmul_eq_mul',hb,← map_nsmul,DirectSum.of_eq_of_ne _ _ _ (by omega)]

lemma chern_product {A : Type} [Ring A] (x : A) (n : ℕ) :
    (1+x)^n * (1-x)^n = (1-x^2)^n := by
  have h : Commute (1+x) (1-x) :=
    (Commute.one_left _).add_left ((Commute.one_right x).sub_right (Commute.refl x))
  rw [← h.mul_pow,add_mul,one_mul,mul_sub,mul_one,pow_two]
  congr 1
  abel

lemma reduce_total (evenLaw : comparisonEvenType.{0}) (oddLaw : comparisonOddType.{0})
    (T : VBundle ℂ Y) (r : ∀ i, H ℤ (TopCat.of Y) i →+ H (ZMod 2) (TopCat.of Y) i)
    (hr : ∀ i a f, Rep a f → Rep (r i a) (fun s => (f s : ZMod 2))) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    letI := (ν.ring (TopCat.of Y)).gradedRing
    ∀ ρ : HStar ℤ (TopCat.of Y) →+* HStar (ZMod 2) (TopCat.of Y),
    (∀ i a, ρ (DirectSum.of _ i a) = DirectSum.of _ i (r i a)) →
    total ν (d := 1) (fun z => z 0) T.underlyingReal = ρ (totalCh μ T) := by
  letI := (μ.ring (TopCat.of Y)).gradedRing
  letI := (ν.ring (TopCat.of Y)).gradedRing
  intro ρ hρ
  have proj (n : ℕ) (x : HStar ℤ (TopCat.of Y)) : (ρ x) n = r n (x n) := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,DFinsupp.add_apply,hx,hy,DFinsupp.add_apply,map_add]
    | of i a =>
      rw [hρ]
      by_cases h : n = i
      · subst i; rw [DirectSum.of_eq_same,DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ h,DirectSum.of_eq_of_ne _ _ _ h,map_zero]
  let W := total ν (d := 1) (fun z => z 0) T.underlyingReal
  have hw (n : ℕ) : W n = (Nat.one_mul n ▸ sw ν T.underlyingReal n) := by
    have aux (i : ℕ) (h : i = n) : W n = (h ▸ W i) := by subst i; rfl
    unfold sw
    rw [← total_component ν _ _ (by decide : 0 < 1)]
    exact aux _ _
  apply DFinsupp.ext
  intro n
  rw [proj]
  rcases Nat.even_or_odd n with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [← two_mul,hw]
    unfold totalCh
    rw [total_component _ _ _ (by decide)]
    obtain ⟨f,hf⟩ := rep_exists (chern μ T i)
    exact rep_unique (evenLaw μ ν T i f hf) (hr _ _ f hf)
  rw [hw,oddLaw,chern_odd,map_zero]
  exact (show ∀ {a b : ℕ} (h : a = b),
    (h ▸ (0 : H (ZMod 2) (TopCat.of Y) a) : H (ZMod 2) (TopCat.of Y) b) = 0 from
    fun h => by cases h; rfl) _

lemma pontryagin_formula (m : ℕ) (C : Complexification (tangent m).underlyingReal)
    (u : H ℤ (space m) 2) :
    letI := (μ.ring (space m)).gradedRing
    let x := DirectSum.of _ 2 u
    totalCh μ C.W = (1-x^2)^(m+1) →
    ∀ i, DirectSum.of _ (4*i) (pontryaginValue μ C i) = (m+1).choose i • x^(2*i) := by
  letI := (μ.ring (space m)).gradedRing
  intro x hc i
  have cast_of {a b : ℕ} (h : a = b) (v : H ℤ (space m) a) :
      DirectSum.of (H ℤ (space m)) b (h ▸ v) = DirectSum.of _ a v := by subst b; rfl
  unfold pontryaginValue
  rw [map_zsmul,cast_of,← component_chern,show 2*(2*i) = 4*i by omega,hc]
  exact signed_extract μ (u := u) (m+1) i

lemma euler_top (top : topComplexType.{0}) (T : VBundle ℂ Y) (m : ℕ)
    (r : T.rank = m) (u : H ℤ (TopCat.of Y) 2) (b : H ℤ (TopCat.of Y) (2*m)) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    totalCh μ T = (1+DirectSum.of _ 2 u)^(m+1) →
    (DirectSum.of _ 2 u)^m = DirectSum.of _ (2*m) b →
    ∃ (h : T.underlyingReal.rank = 2*m) (hT : T.rank = m),
      (∀ k : T.underlyingReal.rank = 0, ZeroTop T.underlyingReal k (by omega) ((m+1) • b)) ∧
      ∀ hr : 0 < T.underlyingReal.rank, ∀ O : BOrientationSpec.Orientation T.underlyingReal,
        ∃ φ : O.system ⟶ LocalSystems.constant (TopCat.of Y) (ModuleCat.of ℤ ℤ),
          (∀ x t, ComplexFrame T (by omega) x t → ∀ g, LinearSignSpec.Oriented ℤ t 1 g →
            φ.app ⟨x⟩ (O.fiber x g) = (1 : ℤ)) ∧ ReadsTop T.underlyingReal h hr O φ ((m+1) • b) := by
  subst m
  letI := (μ.ring (TopCat.of Y)).gradedRing
  intro ht hb
  have e : chern μ T T.rank = (T.rank+1) • b := by
    apply DirectSum.of_injective (β := H ℤ (TopCat.of Y)) (2*T.rank)
    rw [← component_chern,ht,binomial_degree μ (by decide),hb,Nat.choose_succ_self_right,map_nsmul]
  obtain ⟨h,z,p⟩ := top μ T
  rw [← e]
  exact ⟨h,rfl,fun k => z (by omega),p⟩

lemma integral_top (m : ℕ) (b : H ℤ (space m) (2*m)) (F : ComplexFundamentalData m) :
    let ev := fun x : H ℤ (space m) (2*m) =>
      UniversalCoefficientsCohomology.evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (space m))
        ((2*m : ℕ) : ℤ) x ((homologyFunctor ℤ ℤ ((2*m : ℕ) : ℤ)).map
          (ProjectiveRingSpec.forward (complexEquiv m)) F.fundamental)
    ev b = 1 → ev ((m+1) • b) = (m+1 : ℤ) ∧ (m = 1 → ev ((m+1) • b) = 2) := by
  intro ev hb
  have h : ev ((m+1) • b) = (m+1 : ℤ) := by
    unfold ev at *
    rw [map_nsmul,LinearMap.smul_apply,hb]
    simp
  exact ⟨h,fun hm => h.trans (by omega)⟩
end JointTopology.ProjectiveTangent

namespace JointTopology.ProjectiveTangent
open Characteristic P202Specs P202Specs.CupProduct ProjectiveFormula
open CategoryTheory P202Specs.SingularChains Bundles.Projective ComplexProjectiveRing
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

/-- Combine the bundle calculations with coefficient change and the normalized
fundamental class. The application below supplies the general cohomology laws. -/
lemma compute
    (orientation : BOrientationSpec.assemblyType.{0})
    (top : topComplexType.{0}) (wh : whitneyComplexType.{0}) (sp : splitComplexType.{0})
    (evenLaw : comparisonEvenType.{0}) (oddLaw : comparisonOddType.{0})
    (conjugation : comparisonConjugateType.{0})
    (triviality : ∀ (m : ℕ) (μ : NaturalCohomologyRing.{0,0} ℤ),
      letI := (μ.ring (space m)).gradedRing
      totalCh μ (trivialLine m) = 1)
    (iso : ∀ (m : ℕ) (μ : NaturalCohomologyRing.{0,0} ℤ)
      (V W : VBundle ℂ (CP.X m)), V.Iso W → V.rank = W.rank →
      ∀ i, chern μ V i = chern μ W i)
    (reduction : ∀ (m : ℕ) (μ : NaturalCohomologyRing.{0,0} ℤ)
      (ν : NaturalCohomologyRing.{0,0} (ZMod 2)),
      letI := (μ.ring (space m)).gradedRing
      letI := (ν.ring (space m)).gradedRing
      ∃ (r : ∀ i, H ℤ (space m) i →+ H (ZMod 2) (space m) i)
        (ρ : HStar ℤ (space m) →+* HStar (ZMod 2) (space m)),
        (∀ i a f, Rep a f → Rep (r i a) (fun s => (f s : ZMod 2))) ∧
        (∀ i a, ρ (DirectSum.of _ i a) = DirectSum.of _ i (r i a)))
    (normalization : ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (m : ℕ),
      letI := (μ.ring (space m)).gradedRing
      ∃ (v : H ℤ (space m) 2) (a : truncatedPolynomial m ≃+* HStar ℤ (space m))
        (b : H ℤ (space m) (2*m)) (F : ComplexFundamentalData m),
        a (polynomialClass m Polynomial.X) = DirectSum.of _ 2 v ∧
        (∀ D : ProjectiveRingSpec.ComplexData m, ProjectiveRingSpec.Matches D v) ∧
        (DirectSum.of _ 2 v)^m = DirectSum.of _ (2*m) b ∧
        UniversalCoefficientsCohomology.evaluation ℤ ℤ (ordinaryComplex ℤ ℤ (space m))
          ((2*m : ℕ) : ℤ) b ((homologyFunctor ℤ ℤ ((2*m : ℕ) : ℤ)).map
            (ProjectiveRingSpec.forward (complexEquiv m)) F.fundamental) = 1) :
    classesType := by
  intro m μ ν
  letI := (μ.ring (space m)).gradedRing
  letI := (ν.ring (space m)).gradedRing
  obtain ⟨v,a,b,F,ha,hv,hb,hF⟩ := normalization μ m
  obtain ⟨D,hD⟩ := normalizedLine top orientation μ m
  have eq := norm_unique D (hv D) hD
  subst v
  let u := chern μ (dualLine m) 1
  let U := DirectSum.of (H ℤ (space m)) 2 u
  have ht := stable_chern μ wh sp m (triviality m μ)
  obtain ⟨r,ρ,hr,hρ⟩ := reduction m μ ν
  refine ⟨tangent m,dualLine m,modelsT m,modelsD m,r 2 u,b,a,complexEquiv m,F,
    fun x => line_span x,ha,hr 2 u,hb,hF,ht,?_,?_,
    euler_top μ top _ m (tangent_rank m) u b ht hb,integral_top m b F hF⟩
  · rw [reduce_total μ ν evenLaw oddLaw _ r hr ρ hρ,ht,map_pow,map_add,map_one,hρ]
  intro C
  have hc : totalCh μ C.W = (1-U^2)^(m+1) := by
    have hw : totalCh μ (paired m) = totalCh μ (tangent m) * totalCh μ (barT m) :=
      wh μ _ _
    rw [total_eq μ (iso m μ C.W (paired m) (decomposition C)
      (C.rank.trans (paired_rank m).symm)),hw,conjugate_total μ conjugation m u ht,ht]
    exact chern_product U (m+1)
  exact ⟨hc,pontryagin_formula μ m C u hc⟩

theorem unstable : unstableType := vanishing EulerLaws.nonzero

theorem projectiveClasses : classesType := by
  refine compute BOrientation.assembly comparisonComplex whitneyComplex splitComplex
    comparisonEven comparisonOdd comparisonConjugate ?_ ?_ ?_ ProjectiveRing.complexEulerPower
  · intro m μ
    exact total_trivial (CP.X m) 1 μ
  · intro m μ V W e h i
    exact ProjectiveIso.classes_eq e h μ (by decide : 0 < 2) complex_scalarSign
      (Characteristic.complex μ V) (Characteristic.complex μ W) i
  · intro m μ ν
    exact ⟨Comparison.modTwo (space m),Comparison.reduceStar μ ν (space m),
      fun _ a => Comparison.modTwo_spec a,fun _ a => Comparison.reduceStar_of μ ν a⟩

end JointTopology.ProjectiveTangent
