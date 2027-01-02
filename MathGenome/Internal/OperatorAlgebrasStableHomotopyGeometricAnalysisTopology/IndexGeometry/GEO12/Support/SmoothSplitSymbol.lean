import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmoothSplitSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SmoothSplitSymbol
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {D T : SmoothBundle M ℂ} {E F : B M}

structure Coordinates (D : SmoothBundle M ℂ) where
  n : ℕ
  i : ∀ x, D.fiber x →ₗ[ℂ] (Fin n → ℂ)
  r : ∀ x, (Fin n → ℂ) →ₗ[ℂ] D.fiber x
  hi : ∀ a v j, ScalarOn M (D.patch a) (fun x => i x ((D.coord a x).symm v) j)
  hr : ∀ a v j, ScalarOn M (D.patch a) (fun x => D.coord a x (r x v) j)
  left : ∀ x v, r x (i x v) = v

lemma weighted {U V : Set M} (hu : IsOpen U) (hv : IsOpen V)
    (f : M → ℝ) (hf : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ f)
    (hs : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, f y = 0) (g : M → ℂ)
    (hg : ScalarOn M (U ∩ V) g) :
    ScalarOn M U (fun x => (f x : ℂ) * g x) := by
  let _ := smoothMul ℂ
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  by_cases h : x ∈ V
  · exact (Complex.ofRealCLM.contMDiff.comp hf x).mul
      (hg.contMDiffAt ((hu.inter hv).mem_nhds ⟨hx,h⟩))
  apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [hs x h] with y hy
  simp [hy]

lemma coordinates (hM : Closed M) (D : SmoothBundle M ℂ) : Nonempty (Coordinates D) := by
  classical
  let := hM.1
  obtain ⟨U⟩ := Sobolev.Scale.partition_exists hM D
  let a := U.center
  have sub (j) : tsupport (U.cut j) ⊆ D.patch (a j) := fun _ h => (U.subordinate j h).2
  choose ρ h0 h1 hρ using fun j =>
    exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
      (D.opened (a j)).isClosed_compl (isClosed_tsupport (U.cut j))
      (Set.disjoint_left.mpr fun _ hx hy => hx (sub j hy))
  let e : Fin U.count × Fin D.rank ≃ Fin (U.count * D.rank) := finProdFinEquiv
  let i := fun x => LinearMap.pi fun k : Fin (U.count * D.rank) =>
    (U.cut (e.symm k).1 x : ℂ) • ((LinearMap.proj (e.symm k).2).comp
      (D.coord (a (e.symm k).1) x).toLinearMap)
  let block := fun j : Fin U.count => LinearMap.pi fun l : Fin D.rank =>
    (LinearMap.proj (e (j,l)) : (Fin (U.count * D.rank) → ℂ) →ₗ[ℂ] ℂ)
  let r := fun x => ∑ j, (ρ j x : ℂ) •
    ((D.coord (a j) x).symm.toLinearMap.comp (block j))
  have re (x v) : r x v = ∑ j, (ρ j x : ℂ) • (D.coord (a j) x).symm (block j v) := by
    simp [r,LinearMap.sum_apply]
  refine ⟨⟨_,i,r,?_,?_,?_⟩⟩
  · intro b v k
    let j := (e.symm k).1
    apply weighted (D.opened b) (D.opened (a j)) (U.cut j)
      (contMDiffOn_univ.mp (U.smooth j)) _ _ ((D.transition (a j) b v (e.symm k).2).mono
        (fun _ h => ⟨h.2,h.1⟩))
    exact fun x hx => notMem_tsupport_iff_eventuallyEq.mp (mt (@sub j x) hx)
  · intro b v k
    simp only [re,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply contMDiffOn_finsetSum
    intro j _
    exact weighted (D.opened b) (D.opened (a j)) (ρ j) (ρ j).contMDiff
      (fun x hx => (h0 j).filter_mono (nhds_le_nhdsSet hx)) _
      (D.transition b (a j) (block j v) k)
  · intro x v
    rw [re]
    have eq (j) : block j (i x v) = (U.cut j x : ℂ) • D.coord (a j) x v := by
      funext l
      simp [block,i]
    have hs : ∑ j, (U.cut j x : ℂ) = 1 := by
      rw [← Complex.ofReal_sum,U.unity x trivial,Complex.ofReal_one]
    calc
      _ = ∑ j, (U.cut j x : ℂ) • v := by
        apply Finset.sum_congr rfl
        intro j _
        rw [eq,map_smul,LinearEquiv.symm_apply_apply]
        by_cases h : x ∈ tsupport (U.cut j)
        · simp [(h1 j).self_of_nhdsSet x h]
        · simp [image_eq_zero_of_notMem_tsupport h]
      _ = v := by rw [← Finset.sum_smul,hs,one_smul]

open Forget.Proof

def Coordinates.summand (c : Coordinates D) (l : Forget.Underlying D E) : Summand E where
  n := c.n
  i x := (c.i x).comp (l.identify x).symm.toLinearMap
  r x := (l.identify x).toLinearMap.comp (c.r x)
  left x v := by simp [c.left]
  embed := by
    apply continuous_sigma_iff.mpr
    intro n
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases e : n = l.n
    · subst n
      let a := z.1.val
      let p : M → Forget.Vec D →L[ℂ] (Fin c.n → ℂ) := fun x =>
        ((c.i x).comp (D.coord a x).symm.toLinearMap).toContinuousLinearMap
      have cp : ContinuousAt p a := by
        rw [continuousAt_clm_apply]
        exact fun v => continuousAt_pi.mpr fun j =>
          (c.hi a v j).continuousOn.continuousAt ((D.opened a).mem_nhds (D.covers a))
      have hf : ContinuousAt (fun y : (E.part l.n).Total => y.1.val) z :=
        (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)).continuousAt
      apply ((cp.comp hf).clm_apply (read_continuousAt l z)).congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro y
      change c.i y.1.val ((l.identify y.1.val).symm (E.vector ⟨l.n,y⟩)) =
        c.i y.1.val ((D.coord a y.1.val).symm (D.coord a y.1.val _))
      rw [read_vector, LinearEquiv.symm_apply_apply]
    · exact False.elim (e (z.1.property.symm.trans (l.level z.1.val)))
  retract := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply point_continuousAt l Prod.fst (fun y => c.r y.1 y.2) z continuous_fst.continuousAt
    let p : M → (Fin c.n → ℂ) →L[ℂ] Forget.Vec D := fun x =>
      ((D.coord z.1 x).toLinearMap.comp (c.r x)).toContinuousLinearMap
    have cp : ContinuousAt p z.1 := by
      rw [continuousAt_clm_apply]
      exact fun v => continuousAt_pi.mpr fun j =>
        (c.hr z.1 v j).continuousOn.continuousAt ((D.opened _).mem_nhds (D.covers _))
    exact (cp.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
  regular := by
    intro v j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    intro a _
    have h := smoothEval (fun x => D.coord a x (c.r x v)) (c.hr a v)
      (fun x => (LinearMap.proj j).comp ((c.i x).comp (D.coord a x).symm.toLinearMap))
      (fun w => c.hi a w j)
    simp only [LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at h
    exact (h.contMDiffAt ((D.opened a).mem_nhds (D.covers a))).contMDiffWithinAt

def Coordinates.split (c : Coordinates D) (l : Forget.Underlying D E) :
    Split D (c.summand l) :=
  ⟨c.i,c.r,c.hi,c.hr,c.left,fun x v => by simp [summand]⟩

open Support.SymbolTriples.Approx
open JointExpansions.AN19
open private lp chartEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus

variable (C : SymbolSpec.Model M)
def eta (p : S C) : Cotangent M (πs C p) :=
  C.dual _ (C.V.vector p.val.val)

lemma eta_ne (p : S C) : eta C p ≠ 0 := by
  intro h
  have he : C.V.vector p.val.val = 0 := (C.dual _).injective (h.trans (map_zero _).symm)
  have hz := Support.BundlePairs.norm_zero C.g p.val.val (fun hn => hn he)
  exact zero_ne_one (hz.symm.trans p.property)

lemma realizeFrame (b x : M) (hx : x ∈ chartDomain b) :
    ∃ X : Fin M.dim → Geometry.TangentField M, (∀ j, VectorFieldOn M Set.univ (X j)) ∧
      ∀ᶠ y in 𝓝 x, ∀ j, X j y = chartBasis b y j := by
  obtain ⟨ρ,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    ((isOpen_extChartAt_source b).mem_nhds hx)
  refine ⟨fun j y => ρ y • chartBasis b y j,fun j => ?_,?_⟩
  · exact (ρ.contMDiff.contMDiffOn.smul_section_of_tsupport (isOpen_extChartAt_source b)
      hs (SymbolRules.chartFrame b j)).contMDiffOn
  · filter_upwards [ρ.eventuallyEq_one] with y hy
    intro j
    change ρ y = 1 at hy
    simp [hy]

lemma globalize (z : Ambient M) (f : Ambient M → ℂ)
    (h : ∀ᶠ y in 𝓝 z, ContMDiffAt (mdl M) 𝓘(ℝ, ℂ) ∞ f y) :
    ∃ g, ContMDiff (mdl M) 𝓘(ℝ, ℂ) ∞ g ∧ g =ᶠ[𝓝 z] f := by
  let _ := smoothMul ℂ
  obtain ⟨ρ,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := mdl M) z).mem_iff.mp h
  refine ⟨fun y => (ρ y : ℂ) * f y,fun y => ?_,?_⟩
  · by_cases hy : y ∈ tsupport ρ
    · exact (Complex.ofRealCLM.contMDiff.comp ρ.contMDiff y).mul (hs hy)
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with w hw
    change ρ w = 0 at hw
    simp [hw]
  · filter_upwards [ρ.eventuallyEq_one] with y hy
    change ρ y = 1 at hy
    simp [hy]

variable (d : Coordinates D) (s : Coordinates T)
    (R : Psi.Presentation D T) (i : R.atlas.Index)
    (A : BundleCalculus.Field R.atlas T.rank D.rank)

def phase (z : Ambient M) :=
  (lp M (extChartAt M.model (R.center i) z.1), lp M z.2.1)

def localValue (v : Fin d.n → ℂ) (j : Fin s.n) (z : Ambient M) : ℂ :=
  let b := R.center i
  s.i z.1 ((T.coord b z.1).symm (Matrix.toLin' (A i (phase R i z))
    (D.coord b z.1 (d.r z.1 v)))) j

lemma phaseSmooth (z : Ambient M) (h : R.base z.1 ∈ (R.atlas.chart i).source) :
    ContMDiffAt (mdl M) 𝓘(ℝ, JointExpansions.AN19.E M.dim × JointExpansions.AN19.E M.dim) ∞ (phase R i) z := by
  have hx := (R.domain i z.1 h).1.1
  have hb : ContMDiffAt (mdl M) M.model ∞ Prod.fst z := contMDiffAt_fst
  have ht : ContMDiff (mdl M) 𝓘(ℝ, Fin M.dim → ℝ) ∞ (fun y : Ambient M => y.2.1) :=
    (ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) ℝ).contMDiff.comp contMDiff_snd
  exact (((lp M).contDiff.contMDiff.contMDiffAt.comp _ (SymbolRules.chartSmooth hx)).comp z hb).prodMk_space
    ((lp M).contDiff.contMDiff.comp ht z)

lemma localSmooth {K : BundleKernel R.src R.dst} (ha : Psi.Leading 0 K A)
    (v : Fin d.n → ℂ) (j : Fin s.n) (z : Ambient M)
    (h : R.base z.1 ∈ (R.atlas.chart i).source) (hn : lp M z.2.1 ≠ 0) :
    ContMDiffAt (mdl M) 𝓘(ℝ, ℂ) ∞ (localValue d s R i A v j) z := by
  let _ := smoothMul ℂ
  let b := R.center i
  have hx := R.domain i z.1 h
  have hb : ContMDiffAt (mdl M) M.model ∞ Prod.fst z := contMDiffAt_fst
  let w := fun y : Ambient M => Matrix.toLin' (A i (phase R i y))
    (D.coord b y.1 (d.r y.1 v))
  have hw (k) : ContMDiffAt (mdl M) 𝓘(ℝ, ℂ) ∞ (fun y => w y k) z := by
    simp only [w,Matrix.toLin'_apply, Matrix.mulVec,dotProduct]
    apply contMDiffAt_finsetSum
    intro l _
    have hp : phase R i z ∈ (patch R.atlas i : Set _) ×ˢ {ξ | ξ ≠ 0} := by
      refine ⟨?_,hn⟩
      simp only [phase,← chartEq R i z.1 h]
      exact (R.atlas.chart i).map_source h
    have hm := ((ha.1.1 i).2 k l).contDiffAt
      (((patch R.atlas i).isOpen.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds hp)
    exact (hm.contMDiffAt.comp z (phaseSmooth R i z h)).mul
      (((d.hr b v l).contMDiffAt ((D.opened b).mem_nhds hx.1.2)).comp z hb)
  let L := fun x => (LinearMap.proj j).comp ((s.i x).comp (T.coord b x).symm.toLinearMap)
  have eq : localValue d s R i A v j =
      fun y => ∑ k, w y k * L y.1 (Pi.basisFun ℂ (Fin T.rank) k) := by
    funext y
    change L y.1 (w y) = _
    simpa [map_sum] using (congrArg (L y.1) ((Pi.basisFun ℂ (Fin T.rank)).sum_repr (w y))).symm
  rw [eq]
  apply contMDiffAt_finsetSum
  intro k _
  exact (hw k).mul (((s.hi b (Pi.basisFun ℂ (Fin T.rank) k) j).contMDiffAt
    ((T.opened b).mem_nhds hx.2)).comp z hb)

open scoped unitInterval

lemma phase_record (X : Fin M.dim → Geometry.TangentField M) (q : S C × I)
    (hq : R.base (πs C q.1) ∈ (R.atlas.chart i).source)
    (he : ∀ j, X j (πs C q.1) = chartBasis (R.center i) (πs C q.1) j) :
    phase R i (record C X q) =
      (R.atlas.chart i (R.base (πs C q.1)), LocalCalculus.covector R i _ (eta C q.1)) := by
  refine Prod.ext (chartEq R i _ hq).symm ?_
  ext k
  change eta C q.1 (X k (πs C q.1)) = eta C q.1 (chartBasis (R.center i) (πs C q.1) k)
  rw [he]

lemma regular [CompactSpace M] {K : Psi.Action D T} {τ : Psi.Symbol D T}
    (hτ : Psi.PrincipalSymbol 0 K τ) (v : Fin d.n → ℂ) (j : Fin s.n) :
    SymbolSpec.Regular C (fun p _ => s.i _ (τ _ (eta C p) (d.r _ v)) j) := by
  obtain ⟨R,L,A,_,_,ha,hr⟩ := hτ
  intro a p t hp
  obtain ⟨i,hi⟩ := R.atlas.cover (R.base (πs C p))
  obtain ⟨X,hX,eX⟩ := realizeFrame _ _ (R.domain i _ hi).1.1
  obtain ⟨k,hk,ek⟩ := record_ext C X hX a p t hp
  let z : Ambient M := record C X (p,t)
  have hn : lp M z.2.1 ≠ 0 := by
    have e := congrArg Prod.snd (phase_record C R i X (p,t) hi eX.self_of_nhds)
    exact fun h => LocalCalculus.covector_ne R i (eta_ne C p) (e.symm.trans h)
  have ho : ∀ᶠ y : Ambient M in 𝓝 z, R.base y.1 ∈ (R.atlas.chart i).source :=
    ((R.atlas.chart i).open_source.preimage (R.base.continuous.comp continuous_fst)).mem_nhds hi
  have hu : ∀ᶠ y : Ambient M in 𝓝 z, lp M y.2.1 ≠ 0 :=
    ((lp M).continuous.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_ne hn
  obtain ⟨g,hg,eg⟩ := globalize z (localValue d s R i A v j)
    ((ho.and hu).mono fun y hy => localSmooth d s R i A ha v j y hy.1 hy.2)
  refine ⟨g ∘ k, hg.comp hk,?_⟩
  have hc := (record_cont C X hX).continuousAt (x := (p,t))
  filter_upwards [ek,hc.eventually eg,hc.eventually ho,
    (((πs C).continuous.comp continuous_fst).continuousAt (x := (p,t))).eventually eX]
    with q hq hq' hq'' hqX
  change g (k (arg C a q)) = _
  rw [hq,hq']
  unfold localValue
  rw [phase_record C R i X q hq'' hqX]
  dsimp only [record, LocalCalculus.covector]
  rw [← hr i (πs C q.1) hq'' (eta C q.1) (eta_ne C q.1),LinearEquiv.symm_apply_apply]

theorem exists_split : existence := by
  intro M hM C D T K τ _ hτ t ht
  let := hM.1
  obtain ⟨E,F,l,r,u,hu,he⟩ := ht
  obtain ⟨d⟩ := coordinates hM D
  obtain ⟨s⟩ := coordinates hM T
  have eq (p : S C) (v : Fin d.n → ℂ) :
      (s.summand r).i _ (u.e p ((d.summand l).r _ v)) =
        s.i _ (τ _ (eta C p) (d.r _ v)) := by
    change s.i _ ((r.identify _).symm (u.e p (l.identify _ (d.r _ v)))) = _
    rw [he,LinearEquiv.symm_apply_apply]
    rfl
  have hs : SmoothSeam C (d.summand l) (s.summand r) u := by
    intro v j
    simp_rw [eq]
    exact regular C d s hτ v j
  exact ⟨⟨E,F,d.summand l,s.summand r,u,hs⟩,t,hu,Rel.refl t,d.split l,s.split r,eq⟩
end IndexGeometry.GEO12.SmoothSplitSymbol
