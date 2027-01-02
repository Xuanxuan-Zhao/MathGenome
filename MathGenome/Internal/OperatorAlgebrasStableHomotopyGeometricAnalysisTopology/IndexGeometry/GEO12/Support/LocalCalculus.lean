import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_05
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

noncomputable section
open scoped Manifold ContDiff Topology
open JointExpansions.AN19
namespace IndexGeometry.GEO12.LocalCalculus
open Psi SymbolRules

theorem proper : Specs.IndexGeometry.GEO12.LocalCalculus.proper := by
  intro M hM D T C K
  let := hM.1
  let : CompactSpace C.atlas.Base := C.base.compactSpace
  have h := BundleCalculus.supportClosed K
  exact ⟨fun _ hc => (h.inter (hc.isClosed.preimage continuous_fst)).isCompact,
    fun _ hc => (h.inter (hc.isClosed.preimage continuous_snd)).isCompact⟩

theorem coordinates : Specs.IndexGeometry.GEO12.LocalCalculus.coordinates := by
  intro M D T C m K a h
  exact h.1.2

variable {M : Manifold} (D T : SmoothBundle M ℂ)

private def lp (M : Manifold) : Model M ≃L[ℝ] E M.dim :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).symm

private def euclidChart (hM : Closed M) (a : M) : OpenPartialHomeomorph M (Model M) where
  toPartialEquiv := extChartAt M.model a
  continuousOn_toFun := continuousOn_extChartAt a
  continuousOn_invFun := continuousOn_extChartAt_symm a
  open_source := isOpen_extChartAt_source a
  open_target := chartTargetOpen hM a

private def localChart (hM : Closed M) (a : M) : OpenPartialHomeomorph M (E M.dim) :=
  ((euclidChart hM a).transHomeomorph (lp M).toHomeomorph).restrOpen
    (D.patch a ∩ T.patch a) ((D.opened a).inter (T.opened a))

private theorem source (hM : Closed M) (a x : M) :
    x ∈ (localChart D T hM a).source ↔ x ∈ chartDomain a ∧ x ∈ D.patch a ∧ x ∈ T.patch a := by
  simp only [localChart, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.transHomeomorph_source]
  rfl

private theorem invSmooth (hM : Closed M) (a : M) (t : E M.dim)
    (ht : t ∈ (localChart D T hM a).target) :
    ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ (localChart D T hM a).symm t := by
  let c := localChart D T hM a
  have hx := ((source D T hM a _).mp (c.map_target ht)).1
  have hi := inverseSmooth hM hx
  have he : extChartAt M.model a (c.symm t) = (lp M).symm t := by
    apply (lp M).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact c.right_inv ht
  rw [he] at hi
  exact hi.comp t (lp M).symm.contDiff.contMDiff.contMDiffAt

private abbrev commonAtlas (hM : Closed M) : SmoothAtlas M.dim where
  Base := M
  paracompact := by let _ := hM.1; infer_instance
  Index := M
  chart := localChart D T hM
  cover x := ⟨x, (source D T hM x x).mpr ⟨mem_extChartAt_source x, D.covers x, T.covers x⟩⟩
  smooth i j := by
    intro t ht
    have hx := ((source D T hM i _).mp ht.2).1
    have hi := (lp M).contDiff.contMDiff.contMDiffAt.comp _ (chartSmooth hx)
    exact (hi.comp t (invSmooth D T hM j t ht.1)).contDiffAt.contDiffWithinAt

private def framesOf (hM : Closed M) (B : SmoothBundle M ℂ)
    (hb : ∀ i x, x ∈ (localChart D T hM i).source → x ∈ B.patch i) :
    FrameBundle (commonAtlas D T hM) B.rank where
  S i j t := change B i j ((localChart D T hM j).symm t)
  unit i t _ := by
    ext a b : 1
    simp only [change, LinearEquiv.apply_symm_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst a; simp
    · simp [h]
  cocycle i j k t hj _ := by
    change change B i j ((localChart D T hM j).symm (localChart D T hM j
      ((localChart D T hM k).symm t))) * _ = _
    erw [(localChart D T hM j).left_inv hj.2]
    exact change_comp B i j k _
  smooth i j a b := by
    intro t ht
    have hx := hb i _ ht.2
    have hy := hb j _ ((localChart D T hM j).map_target ht.1)
    have hf := (B.transition i j (Pi.single b 1) a).contMDiffAt
      (((B.opened i).inter (B.opened j)).mem_nhds ⟨hx, hy⟩)
    have hh := (hf.comp t (invSmooth D T hM j t ht.1)).contDiffAt
    exact ((RCLike.map ℂ ℂ).contDiff.contDiffAt.comp t hh).contDiffWithinAt

private theorem changeCoord (B : SmoothBundle M ℂ) (i j x : M) (v : B.fiber x) :
    Matrix.toLin' (change B i j x) (B.coord j x v) = B.coord i x v := by
  have hc (a : M) : column B a x v = B.coord a x v := by
    funext l
    change RCLike.map ℂ ℂ _ = _
    simp
  simpa only [hc, Matrix.toLin'_apply] using change_column B i j x v

theorem frames : Specs.IndexGeometry.GEO12.LocalCalculus.frames := by
  intro M hM D T
  refine ⟨⟨commonAtlas D T hM, Homeomorph.refl M, id, ?_, ?_,
    framesOf D T hM D (fun i x h => ((source D T hM i x).mp h).2.1),
    framesOf D T hM T (fun i x h => ((source D T hM i x).mp h).2.2), ?_, ?_⟩⟩
  · intro i x h
    exact and_assoc.mpr ((source D T hM i x).mp h)
  · intros; rfl
  · intro i j x _ hx v
    change Matrix.toLin' (change D i j ((localChart D T hM j).symm
      (localChart D T hM j x))) (D.coord j x v) = D.coord i x v
    erw [(localChart D T hM j).left_inv hx, changeCoord]
    rfl
  · intro i j x _ hx v
    change Matrix.toLin' (change T i j ((localChart D T hM j).symm
      (localChart D T hM j x))) (T.coord j x v) = T.coord i x v
    erw [(localChart D T hM j).left_inv hx, changeCoord]
    rfl

variable {D T} (C : Presentation D T)
open Filter

private theorem chartEq (i : C.atlas.Index) (x : M) (hi : C.base x ∈ (C.atlas.chart i).source) :
    C.atlas.chart i (C.base x) = lp M (extChartAt M.model (C.center i) x) := by
  ext l
  exact C.coordinates i x hi l

private theorem derivTransition (hM : Closed M) {i j : C.atlas.Index} {x : M}
    (hi : C.base x ∈ (C.atlas.chart i).source) (hj : C.base x ∈ (C.atlas.chart j).source)
    (l : Fin M.dim) :
    fderiv ℝ (transition C.atlas j i) (C.atlas.chart i (C.base x))
      (EuclideanSpace.single l 1) =
      lp M (part (C.center i) l (extChartAt M.model (C.center j)) x) := by
  let I := extChartAt M.model (C.center i)
  let J := extChartAt M.model (C.center j)
  have hx := (C.domain i x hi).1.1
  have hy := (C.domain j x hj).1.1
  have he : transition C.atlas j i =ᶠ[𝓝 (lp M (I x))]
      (lp M) ∘ (J ∘ I.symm) ∘ (lp M).symm := by
    have ht : Tendsto (fun t => I.symm ((lp M).symm t)) (𝓝 (lp M (I x))) (𝓝 x) := by
      have h := (lp M).symm.continuous.continuousAt (x := lp M (I x))
      unfold ContinuousAt at h
      rw [ContinuousLinearEquiv.symm_apply_apply] at h
      exact (symmTendsto hM hx).comp h
    have hs : Tendsto (lp M).symm (𝓝 (lp M (I x))) (𝓝 (I x)) := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        ((lp M).symm.continuous.tendsto (lp M (I x)))
    filter_upwards [hs.eventually (chartTarget hM hx),
      (C.base.continuous.tendsto x |>.comp ht).eventually
        ((C.atlas.chart i).open_source.eventually_mem hi),
      (C.base.continuous.tendsto x |>.comp ht).eventually
        ((C.atlas.chart j).open_source.eventually_mem hj)] with t ht' hi' hj'
    let y := I.symm ((lp M).symm t)
    have eq : C.atlas.chart i (C.base y) = t := by
      rw [chartEq C i y hi']
      change lp M (I (I.symm _)) = _
      rw [I.right_inv ht', ContinuousLinearEquiv.apply_symm_apply]
    have inv : (C.atlas.chart i).symm t = C.base y :=
      eq ▸ (C.atlas.chart i).left_inv hi'
    unfold transition
    rw [inv]
    exact chartEq C j y hj'
  have hd : DifferentiableAt ℝ (J ∘ I.symm) ((lp M).symm (lp M (I x))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (inChart hM hx (chartSmooth hy)).differentiableAt (by simp)
  rw [chartEq C i x hi]
  change fderiv ℝ _ (lp M (I x)) _ = _
  rw [he.fderiv_eq, fderiv_comp _ (lp M).differentiableAt
    (hd.comp _ (lp M).symm.differentiableAt),
    fderiv_comp _ hd (lp M).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv, ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

def covector (i : C.atlas.Index) (x : M) (ξ : Cotangent M x) : E M.dim :=
  WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l))

theorem covector_ne (i : C.atlas.Index) {x : M} {ξ : Cotangent M x} (hξ : ξ ≠ 0) :
    covector C i x ξ ≠ 0 := by
  intro h
  apply hξ
  apply (chartBasis (C.center i) x).ext
  intro l
  exact congrArg (fun z : E M.dim => z l) h

theorem covector_change (hM : Closed M) {i j : C.atlas.Index} {x : M}
    (hi : C.base x ∈ (C.atlas.chart i).source) (hj : C.base x ∈ (C.atlas.chart j).source)
    (ξ : Cotangent M x) :
    cotangentTransition C.atlas i j (C.atlas.chart j (C.base x)) (covector C j x ξ) =
      covector C i x ξ := by
  have hx := (C.domain i x hi).1.1
  have hy := (C.domain j x hj).1.1
  ext l
  unfold cotangentTransition transition
  rw [(C.atlas.chart j).left_inv hj]
  have eq := ContinuousLinearMap.adjoint_inner_right
    (fderiv ℝ (transition C.atlas j i) (C.atlas.chart i (C.base x)))
    (EuclideanSpace.single l 1) (covector C j x ξ)
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, derivTransition C hM hi hj,
    PiLp.inner_apply] at eq
  refine eq.trans ?_
  have ha : chartBasis (C.center i) x l =
      ∑ k, part (C.center i) l (extChartAt M.model (C.center j)) x k •
        chartBasis (C.center j) x k := by
    simp_rw [basisDerivative hM hx, basisDerivative hM hy]
    exact partChange hM hy hx (chartSmooth (mem_extChartAt_source x)) l
  change _ = ξ (chartBasis (C.center i) x l)
  rw [ha, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, Real.inner_apply]
  rfl

theorem descend (hM : Closed M) {a : BundleCalculus.Field C.atlas T.rank D.rank}
    {m : ℝ} (ha : BundleCalculus.Symbol C.src C.dst m a) :
    ∃ σ, Represents C a σ := by
  choose j hj using fun x : M => C.atlas.cover (C.base x)
  let A (x : M) (ξ : Cotangent M x) (i : C.atlas.Index) :=
    a i (C.atlas.chart i (C.base x), covector C i x ξ)
  let σ : Symbol D T := fun x ξ =>
    (T.coord (C.center (j x)) x).symm.toLinearMap.comp
      ((Matrix.toLin' (A x ξ (j x))).comp (D.coord (C.center (j x)) x).toLinearMap)
  refine ⟨σ, ?_⟩
  intro i x hi ξ hξ v
  have ht : C.atlas.chart (j x) (C.base x) ∈ overlap C.atlas i (j x) :=
    ⟨(C.atlas.chart (j x)).map_source (hj x), by
      rw [Set.mem_preimage, (C.atlas.chart (j x)).left_inv (hj x)]
      exact hi⟩
  have e := ha.2 i (j x) _ ht _ (covector_ne C (j x) hξ)
  rw [covector_change C hM hi (hj x)] at e
  unfold transition at e
  rw [(C.atlas.chart (j x)).left_inv (hj x)] at e
  have E := congrArg (fun L => Matrix.toLin' L (D.coord (C.center (j x)) x v)) e
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, C.src_change i (j x) x hi (hj x)] at E
  rw [← C.dst_change i (j x) x hi (hj x)]
  simp only [σ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact E.symm

theorem intrinsic (hM : Closed M) {K : BundleKernel C.src C.dst} {m : ℝ}
    (hK : ClassicalKernel m K) :
    ∃ a σ, Leading m K a ∧ Represents C a σ := by
  obtain ⟨a, ha⟩ := BundleCalculus.principal hK
  obtain ⟨σ, hs⟩ := descend C hM ha.1
  exact ⟨a, σ, ha, hs⟩

theorem principal_exists (hM : Closed M) {m : ℝ} {P : Action D T} (hP : IsClassical m P) :
    ∃ σ, PrincipalSymbol m P σ := by
  obtain ⟨F, K, hA, hK⟩ := hP
  obtain ⟨a, σ, ha, hs⟩ := intrinsic F hM hK
  exact ⟨σ, F, K, a, hA, hK, ha, hs⟩

theorem unique_fixed {K : BundleKernel C.src C.dst} {m : ℝ} {a b} {σ τ : Symbol D T}
    (ha : Leading m K a) (hb : Leading m K b) (hs : Represents C a σ) (ht : Represents C b τ)
    (x : M) (ξ : Cotangent M x) (hξ : ξ ≠ 0) : σ x ξ = τ x ξ := by
  obtain ⟨i, hi⟩ := C.atlas.cover (C.base x)
  have hx := (C.atlas.chart i).map_source hi
  have eq : a i (C.atlas.chart i (C.base x), covector C i x ξ) =
      b i (C.atlas.chart i (C.base x), covector C i x ξ) := by
    ext u v : 1
    exact (hb.2 i _ hx _ (covector_ne C i hξ) u v _).mp
      ((ha.2 i _ hx _ (covector_ne C i hξ) u v _).mpr rfl)
  apply LinearMap.ext
  intro v
  apply (T.coord (C.center i) x).injective
  rw [hs i x hi ξ hξ, ht i x hi ξ hξ]
  exact congrArg (fun L => Matrix.toLin' L (D.coord (C.center i) x v)) eq

theorem bijective_iff {a} {σ : Symbol D T} (hs : Represents C a σ)
    (i : C.atlas.Index) (x : M) (hi : C.base x ∈ (C.atlas.chart i).source)
    (ξ : Cotangent M x) (hξ : ξ ≠ 0) :
    Function.Bijective (σ x ξ) ↔
      Function.Bijective (Matrix.toLin' (a i (C.atlas.chart i (C.base x), covector C i x ξ))) := by
  let L := Matrix.toLin' (a i (C.atlas.chart i (C.base x), covector C i x ξ))
  let S := D.coord (C.center i) x
  let R := T.coord (C.center i) x
  constructor
  · intro h
    have e : ⇑L = R ∘ σ x ξ ∘ S.symm := by
      funext w
      simp only [Function.comp_apply, hs i x hi ξ hξ, S, R, LinearEquiv.apply_symm_apply]
      rfl
    exact e.symm ▸ R.bijective.comp (h.comp S.symm.bijective)
  · intro h
    have e : ⇑(σ x ξ) = R.symm ∘ L ∘ S := by
      funext w
      apply R.injective
      rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
      exact hs i x hi ξ hξ w
    rw [e]
    exact R.symm.bijective.comp (h.comp S.bijective)

theorem frameCriterion {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q}
    {R : FrameBundle A p} {m : ℝ} {K : BundleKernel B R} {a}
    (hk : ClassicalKernel m K) (ha : Leading m K a)
    (z : PuncturedCotangent A) (i : A.Index) (hi : z.val.1 ∈ (A.chart i).source) :
    (∃ h : p = q, squareElliptic m K h z) ↔
    Function.Bijective (Matrix.toLin' (a i (A.chart i z.val.1, z.val.2.coord i hi))) := by
  by_cases h : p = q
  · subst p
    have hp : IsBundlePsi m K := ⟨hk.1, fun j u v => (hk.2 j u v).1⟩
    have hx := (A.chart i).map_source hi
    obtain ⟨V, f, hv, hf, cf⟩ := Change.common_symbols (hk.2 i) hx
    let W := patch A i ⊓ V
    have hw : A.chart i z.val.1 ∈ W := ⟨hx, hv⟩
    have hs : Change.ComponentSymbol W m (diagonalKernel K i) f :=
      fun u v => Change.left_mono (hf u v) inf_le_right
    have hl : ∀ u v, PrincipalHomogeneous W m (fun w => f w u v)
        (fun w => a i w u v) := by
      intro u v
      obtain ⟨χ, b, hb⟩ := Composition.classical_mono (show W ≤ V from inf_le_right) (cf u v)
      refine ⟨χ, b, hb, ?_⟩
      intro x hxx ξ hξ
      exact ((ha.2 i x hxx.1 ξ hξ u v _).mp
        ⟨W, _, b 0, hxx, hs u v, ⟨χ, b, hb, fun _ _ _ _ => rfl⟩, rfl⟩).symm
    have e := (Conic.bundle.2 hp z i hi W f hw inf_le_left hs).trans
      (Conic.principal (a := f) (p := a i) W.isOpen hl _ hw (z.property i hi))
    have hu (L : Matrix (Fin q) (Fin q) ℂ) :
        IsUnit L ↔ Function.Bijective (Matrix.toLin' L) := by
      rw [← Module.End.isUnit_iff]
      let e := Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin q)
      change IsUnit L ↔ IsUnit (e L)
      exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
    exact ⟨fun ⟨_, h'⟩ => (hu _).mp (e.mp h'), fun h' => ⟨rfl, e.mpr ((hu _).mpr h')⟩⟩
  · refine ⟨fun ⟨e, _⟩ => (h e).elim, fun hb => (h ?_).elim⟩
    have he := (LinearEquiv.ofBijective _ hb).finrank_eq
    simpa using he.symm

theorem fixedEllipticity (hM : Closed M) {m : ℝ} {K : BundleKernel C.src C.dst}
    {a} {σ : Symbol D T} (hk : ClassicalKernel m K) (ha : Leading m K a)
    (hs : Represents C a σ) :
    (∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)) ↔
    ∀ z : PuncturedCotangent C.atlas, ∃ h : T.rank = D.rank, squareElliptic m K h z := by
  constructor
  · rintro h ⟨⟨y, eta⟩, heta⟩
    obtain ⟨x, rfl⟩ := C.base.surjective y
    obtain ⟨i, hi⟩ := C.atlas.cover (C.base x)
    let ξ : Cotangent M x := (chartBasis (C.center i) x).constr ℝ (fun k => eta.coord i hi k)
    have e : covector C i x ξ = eta.coord i hi := by
      ext k
      change ξ (chartBasis (C.center i) x k) = _
      simp [ξ]
    have hn : ξ ≠ 0 := by
      intro hz
      apply heta i hi
      rw [← e, hz]
      ext k
      rfl
    apply (frameCriterion hk ha _ i hi).mpr
    have hb := (bijective_iff C hs i x hi ξ hn).mp (h x ξ hn)
    rw [e] at hb
    exact hb
  · intro h x ξ hn
    obtain ⟨i, hi⟩ := C.atlas.cover (C.base x)
    let eta : AtlasCovector C.atlas (C.base x) :=
      ⟨fun j _ => covector C j x ξ, fun _ _ hj hk => (covector_change C hM hj hk ξ).symm⟩
    let z : PuncturedCotangent C.atlas :=
      ⟨⟨C.base x, eta⟩, fun j _ => covector_ne C j hn⟩
    exact (bijective_iff C hs i x hi ξ hn).mpr ((frameCriterion hk ha z i hi).mp (h z))

theorem elliptic_of_kernel (hM : Closed M) {m : ℝ} {K : BundleKernel C.src C.dst}
    {P : Action D T} (hP : Acts C K P) (hk : ClassicalKernel m K)
    (he : ∀ z : PuncturedCotangent C.atlas, ∃ h : T.rank = D.rank, squareElliptic m K h z) :
    Elliptic m P := by
  obtain ⟨a, σ, ha, hs⟩ := intrinsic C hM hk
  exact ⟨σ, ⟨C, K, a, hP, hk, ha, hs⟩, (fixedEllipticity C hM hk ha hs).mpr he⟩

open TopologicalSpace
section Difference
variable {n p q : ℕ} {U : Opens (E n)} {m : ℝ}

theorem expansionDifference {a b : Sym n} {χ ψ : E n → ℂ} {f g : ℕ → Sym n}
    (ha : ClassicalExpansion U m a χ f) (hb : ClassicalExpansion U m b ψ g)
    (he : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → f 0 (x,ξ) = g 0 (x,ξ)) :
    ClassicalExpansion U (m-1) (a-b) χ (fun k => f (k+1) - g (k+1)) := by
  have hc := C01_01.change_cutoff hb ha.2.1
  refine ⟨PositiveSquare.cancel ha hb he, ha.2.1, ?_, ?_⟩
  · intro k
    have h := ha.2.2.1 (k+1)
    have h' := hb.2.2.1 (k+1)
    refine ⟨?_, h.2.sub h'.2⟩
    intro x hx ξ hξ r hr
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, h.1 x hx ξ hξ r hr, h'.1 x hx ξ hξ r hr,
      Nat.cast_add, Nat.cast_one, add_comm (k : ℝ), ← sub_sub, smul_sub]
  · intro N _
    have h := ProperCalculus.symbol_sub (ha.2.2.2 (N+1) (Nat.succ_pos _))
      (hc.2.2.2 (N+1) (Nat.succ_pos _)) le_rfl le_rfl
    rw [Nat.cast_add, Nat.cast_one, add_comm (N : ℝ), ← sub_sub] at h
    apply PositiveSquare.symbol_congr h
    intro x hx ξ
    have h0 : χ ξ * f 0 (x,ξ) = χ ξ * g 0 (x,ξ) := by
      by_cases hz : ξ = 0
      · simp [hz, ha.2.1.2.1.self_of_nhds]
      · rw [he x hx ξ hz]
    simp only [Pi.sub_apply, remainderSym, Finset.sum_range_succ', mul_sub,
      Finset.sum_sub_distrib, h0]
    abel

theorem localDifference {K L : Kernel U} (hk : IsClassicalPsi m K) (hl : IsClassicalPsi m L)
    (he : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c d, Change.PrincipalAt K m x ξ c →
      Change.PrincipalAt L m x ξ d → c = d) :
    IsClassicalPsi (m-1) (K-L) := by
  refine ⟨PositiveSquare.order_drop hk hl he, ?_⟩
  intro x hx
  obtain ⟨V, hv, a, hka, χ, f, ha⟩ := hk.2 x hx
  obtain ⟨W, hw, b, hlb, ψ, g, hb⟩ := hl.2 x hx
  have hvu : V ≤ U := by obtain ⟨_, ⟨e,_⟩, _⟩ := hka; exact e
  have h := expansionDifference (Change.expansion_mono ha (inf_le_left (b := W)))
    (Change.expansion_mono hb (inf_le_right (a := V))) (by
      intro y hy ξ hξ
      exact he y (hvu hy.1) ξ hξ _ _
        ⟨V, a, f 0, hy.1, hka, ⟨χ, f, ha, fun _ _ _ _ => rfl⟩, rfl⟩
        ⟨W, b, g 0, hy.2, hlb, ⟨ψ, g, hb, fun _ _ _ _ => rfl⟩, rfl⟩)
  obtain ⟨J, hr, _, hs⟩ := MicrolocalInverse.leftSub
    (Change.left_mono hka (inf_le_left (b := W))) (Change.left_mono hlb inf_le_right)
  exact ⟨V ⊓ W, ⟨hv, hw⟩, a-b, ⟨J, hr, h.1, hs⟩, χ, _, h⟩

theorem kernelDifference {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    {K L : BundleKernel B R} {a} (hk : ClassicalKernel m K) (hl : ClassicalKernel m L)
    (ha : Leading m K a) (hb : Leading m L a) :
    ClassicalKernel (m-1) (MicrolocalInverse.difference K L) := by
  have hp : IsBundlePsi m K := ⟨hk.1, fun i u v => (hk.2 i u v).1⟩
  have hq : IsBundlePsi m L := ⟨hl.1, fun i u v => (hl.2 i u v).1⟩
  refine ⟨(MicrolocalInverse.bundlePsiDifference hp hq).1, ?_⟩
  intro i u v
  apply localDifference (hk.2 i u v) (hl.2 i u v)
  intro x hx ξ hξ c d hc hd
  exact ((ha.2 i x hx ξ hξ u v c).mp hc).trans ((hb.2 i x hx ξ hξ u v d).mp hd).symm

end Difference

open MeasureTheory
def output (i : C.atlas.Index) (s : T.sections) (a : Fin T.rank) (t : E M.dim) : ℂ :=
  let x := C.base.symm ((C.atlas.chart i).symm t)
  T.coord (C.center i) x (s.val x) a

theorem integrable_output (i : C.atlas.Index) (s : T.sections) (a : Fin T.rank)
    (v : TestSpace (patch C.atlas i)) :
    Integrable (fun t => output C i s a t * v t) (euclideanVolume M.dim) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ tsupport v
    · have hm := v.tsupport_subset ht
      let x := C.base.symm ((C.atlas.chart i).symm t)
      have hx : C.base x ∈ (C.atlas.chart i).source := by
        rw [show C.base x = _ from C.base.apply_symm_apply _]
        exact (C.atlas.chart i).map_target hm
      have h := (coordSmooth s (C.domain i x hx).2 a).continuousAt
      have ht' := C.base.symm.continuous.continuousAt.comp ((C.atlas.chart i).continuousAt_symm hm)
      have hc := h.comp (f := C.base.symm ∘ (C.atlas.chart i).symm) (x := t) ht'
      exact hc.mul v.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds ht] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  · exact v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

theorem actsDifference {K L : BundleKernel C.src C.dst} {P Q : Action D T}
    (hp : Acts C K P) (hq : Acts C L Q) :
    Acts C (MicrolocalInverse.difference K L) (P-Q) := by
  intro i j s h u hu v
  rw [MicrolocalInverse.difference_action, hp i j s h u hu, hq i j s h u hu,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change testPairing (output C i (P s) a) (v a) - testPairing (output C i (Q s) a) (v a) =
    testPairing (output C i ((P-Q) s) a) (v a)
  unfold testPairing
  rw [← integral_sub (integrable_output C i (P s) a (v a)) (integrable_output C i (Q s) a (v a))]
  congr 1
  funext t
  simp [output, sub_mul]

theorem sameField {a b} {σ : Symbol D T} (ha : Represents C a σ) (hb : Represents C b σ)
    (i : C.atlas.Index) (t : E M.dim) (ht : t ∈ patch C.atlas i)
    (ζ : E M.dim) (hz : ζ ≠ 0) : a i (t,ζ) = b i (t,ζ) := by
  let x := C.base.symm ((C.atlas.chart i).symm t)
  have he : C.base x = (C.atlas.chart i).symm t := C.base.apply_symm_apply _
  have hi : C.base x ∈ (C.atlas.chart i).source := he.symm ▸ (C.atlas.chart i).map_target ht
  let ξ : Cotangent M x := (chartBasis (C.center i) x).constr ℝ (fun k => ζ k)
  have e : covector C i x ξ = ζ := by
    ext k
    change ξ (chartBasis (C.center i) x k) = _
    simp [ξ]
  have hn : ξ ≠ 0 := by
    intro h
    apply hz
    rw [← e, h]
    ext k
    rfl
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (D.coord (C.center i) x).surjective w
  have eq := (ha i x hi ξ hn v).symm.trans (hb i x hi ξ hn v)
  unfold covector at e
  rw [e, he, (C.atlas.chart i).right_inv ht] at eq
  exact eq

theorem commonRemainder {m : ℝ} {K L : BundleKernel C.src C.dst} {P Q : Action D T}
    {a b} {σ : Symbol D T} (hp : Acts C K P) (hq : Acts C L Q)
    (hk : ClassicalKernel m K) (hl : ClassicalKernel m L) (ha : Leading m K a)
    (hb : Leading m L b) (hs : Represents C a σ) (ht : Represents C b σ) :
    IsClassical (m-1) (P-Q) := by
  refine ⟨C, _, actsDifference C hp hq, kernelDifference hk hl ha ⟨ha.1, ?_⟩⟩
  intro i x hx ξ hξ u v c
  rw [sameField C hs ht i x hx ξ hξ]
  exact hb.2 i x hx ξ hξ u v c


/-- Intrinsic ellipticity is equivalent to the existence of an elliptic kernel
presentation. Proving it for every presentation also requires comparing actions. -/
theorem elliptic_iff_exists (hM : Closed M) {m : ℝ} {P : Action D T} :
    Elliptic m P ↔ ∃ (F : Presentation D T) (K : BundleKernel F.src F.dst),
      Acts F K P ∧ ClassicalKernel m K ∧
      ∀ z : PuncturedCotangent F.atlas, ∃ h : T.rank = D.rank, squareElliptic m K h z := by
  constructor
  · rintro ⟨σ, ⟨F, K, a, hp, hk, ha, hs⟩, he⟩
    exact ⟨F, K, hp, hk, (fixedEllipticity F hM hk ha hs).mp he⟩
  · rintro ⟨F, K, hp, hk, he⟩
    exact elliptic_of_kernel F hM hp hk he

theorem presentSymbol (tr : Specs.IndexGeometry.GEO12.LocalCalculus.transport)
    (hM : Closed M) {m : ℝ} {P : Action D T} {σ : Symbol D T} (hs : PrincipalSymbol m P σ) :
    ∃ (K : BundleKernel C.src C.dst) (a : BundleCalculus.Field C.atlas T.rank D.rank), Acts C K P ∧ ClassicalKernel m K ∧ Leading m K a ∧
      Represents C a σ := by
  have hc : IsClassical m P := by
    obtain ⟨F, K, _, hp, hk, _⟩ := hs
    exact ⟨F, K, hp, hk⟩
  obtain ⟨K, a, τ, hp, hk, ha, ht, hu⟩ := tr hM hc C
  refine ⟨K, a, hp, hk, ha, ?_⟩
  intro i x hi ξ hξ v
  rw [(hu σ).mp hs x ξ hξ]
  exact ht i x hi ξ hξ v

theorem remainder_of_transport (tr : Specs.IndexGeometry.GEO12.LocalCalculus.transport) :
    Specs.IndexGeometry.GEO12.LocalCalculus.remainder := by
  intro M hM D T m P Q σ hp hq
  obtain ⟨F, K, a, hp, hk, ha, hs⟩ := hp
  obtain ⟨L, b, hq, hl, hb, ht⟩ := presentSymbol F tr hM hq
  exact commonRemainder F hp hq hk hl ha hb hs ht

theorem ellipticity_of_transport (tr : Specs.IndexGeometry.GEO12.LocalCalculus.transport) :
    Specs.IndexGeometry.GEO12.LocalCalculus.ellipticity := by
  intro M hM D T C m K P hp hk
  refine ⟨?_, elliptic_of_kernel C hM hp hk⟩
  rintro ⟨σ, hs, he⟩
  obtain ⟨a, τ, ha, ht⟩ := intrinsic C hM hk
  have hτ : PrincipalSymbol m P τ := ⟨C, K, a, hp, hk, ha, ht⟩
  obtain ⟨_, _, _, _, _, _, _, hu⟩ := tr hM (show IsClassical m P from ⟨C, K, hp, hk⟩) C
  apply (fixedEllipticity C hM hk ha ht).mp
  intro x ξ hξ
  rw [(hu τ).mp hτ x ξ hξ, ← (hu σ).mp hs x ξ hξ]
  exact he x ξ hξ


def backPoint (i : C.atlas.Index) (t : E M.dim) :=
  C.base.symm ((C.atlas.chart i).symm t)

lemma back_mem (i : C.atlas.Index) {t} (ht : t ∈ patch C.atlas i) :
    C.base (backPoint C i t) ∈ (C.atlas.chart i).source := by
  unfold backPoint
  rw [Homeomorph.apply_symm_apply]
  exact (C.atlas.chart i).map_target ht

lemma back_chart (i : C.atlas.Index) {x} (hx : C.base x ∈ (C.atlas.chart i).source) :
    backPoint C i (C.atlas.chart i (C.base x)) = x := by
  simp [backPoint, (C.atlas.chart i).left_inv hx]

lemma smoothBack (hM : Closed M) (i : C.atlas.Index) {t} (ht : t ∈ patch C.atlas i) :
    ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ (backPoint C i) t := by
  let I := extChartAt M.model (C.center i)
  have e (y) (hy : y ∈ patch C.atlas i) : I (backPoint C i y) = (lp M).symm y := by
    apply (lp M).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← chartEq C i _ (back_mem C i hy)]
    simp [backPoint, (C.atlas.chart i).right_inv hy]
  have hi := inverseSmooth hM (C.domain i _ (back_mem C i ht)).1.1
  rw [e t ht] at hi
  apply (hi.comp t (lp M).symm.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(patch C.atlas i).isOpen.mem_nhds ht] with y hy
  change _ = I.symm ((lp M).symm y)
  rw [← e y hy, I.left_inv (C.domain i _ (back_mem C i hy)).1.1]

lemma output_ext (hM : Closed M) {s r : T.sections}
    (he : ∀ i (v : BundleCalculus.Tests C.atlas i T.rank),
      ∑ a, testPairing (output C i s a) (v a) = ∑ a, testPairing (output C i r a) (v a)) :
    s = r := by
  classical
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  apply (T.coord (C.center i) x).injective
  funext a
  have hs (u : T.sections) : ContDiffOn ℝ ∞ (output C i u a) (patch C.atlas i : Set _) := by
    intro y hy
    exact ((coordSmooth u (C.domain i _ (back_mem C i hy)).2 a).comp y
      (smoothBack C hM i hy)).contDiffAt.contDiffWithinAt
  have hp (v : TestSpace (patch C.atlas i)) :
      testPairing (output C i s a) v = testPairing (output C i r a) v := by
    have h := he i (Pi.single a v)
    have eq (u : T.sections) : ∑ b, testPairing (output C i u b)
        ((Pi.single a v : BundleCalculus.Tests C.atlas i T.rank) b) =
        testPairing (output C i u a) v := by
      rw [Finset.sum_eq_single a]
      · rw [Pi.single_eq_same]
      · intro b _ hba
        simp [Pi.single_eq_of_ne hba, testPairing]
      · simp
    exact (eq s).symm.trans (h.trans (eq r))
  have e := BundleProductKernel.Local.test_unique (U := patch C.atlas i)
    (hs s) (hs r) hp _ ((C.atlas.chart i).map_source hi)
  unfold output at e
  dsimp only at e
  erw [(C.atlas.chart i).left_inv hi, C.base.symm_apply_apply] at e
  exact e

lemma input_tests (hM : Closed M) (j : C.atlas.Index) (s : D.sections)
    (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source) :
    ∃ u : BundleCalculus.Tests C.atlas j D.rank, ∀ x,
      C.base x ∈ (C.atlas.chart j).source → ∀ b,
      u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b := by
  classical
  let _ := hM.1
  let U : Set (E M.dim) := patch C.atlas j
  let F := C.atlas.chart j ∘ C.base
  let S := F '' sectionSupport s
  have hc : IsCompact S := (isClosed_closure.isCompact : IsCompact (sectionSupport s)).image_of_continuousOn
    ((C.atlas.chart j).continuousOn.comp C.base.continuous.continuousOn hs)
  have sub : S ⊆ U := Set.image_subset_iff.mpr fun _ hx => (C.atlas.chart j).map_source (hs hx)
  let f := fun b t => D.coord (C.center j) (backPoint C j t) (s.val (backPoint C j t)) b
  have sup (b) : tsupport (U.indicator (f b)) ⊆ S := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    have hy' := Set.support_indicator_subset hy
    refine ⟨backPoint C j y, subset_closure ?_, ?_⟩
    · change s.val _ ≠ 0
      intro e
      apply hy
      simp [Set.indicator_of_mem hy', f, e]
    · simp [F, backPoint, (C.atlas.chart j).right_inv hy']
  have hd (b) : ContDiff ℝ ∞ (U.indicator (f b)) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have h := ((coordSmooth s (C.domain j _ (back_mem C j hy)).1.2 b).comp y
        (smoothBack C hM j hy)).contDiffAt
      apply h.congr_of_eventuallyEq
      filter_upwards [(patch C.atlas j).isOpen.mem_nhds hy] with z hz
      exact Set.indicator_of_mem hz _
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (mt (@sub y) hy)] with z hz
      exact image_eq_zero_of_notMem_tsupport (mt (@sup b z) hz)
  refine ⟨fun b => ⟨_, hd b, hc.of_isClosed_subset (isClosed_tsupport _) (sup b),
    (sup b).trans sub⟩, ?_⟩
  intro x hx b
  change U.indicator (f b) (F x) = _
  rw [Set.indicator_of_mem (show F x ∈ U from (C.atlas.chart j).map_source hx)]
  simp only [f, F, Function.comp_apply]
  erw [back_chart C j hx]

open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
def multiplier (B : SmoothBundle M ℂ) {f : M → ℂ} (hf : ScalarOn M Set.univ f) :
    Action B B where
  toFun s := ⟨fun x => f x • s.val x, by
    let _ := smoothMul ℂ
    intro a i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact ContMDiffOn.mul (ContMDiffOn.mono hf Set.inter_subset_left) (s.property a i)⟩
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact smul_add _ _ _
  map_smul' c s := by
    apply Subtype.ext
    funext x
    exact smul_comm (f x) c (s.val x)

lemma multiplier_support (B : SmoothBundle M ℂ) {f : M → ℂ} (hf : ScalarOn M Set.univ f)
    (s : B.sections) : sectionSupport (multiplier B hf s) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  change f x ≠ 0
  intro e
  apply hx
  change f x • s.val x = 0
  rw [e, zero_smul]

lemma section_decomposition (hM : Closed M) (s : D.sections) :
    ∃ (J : Finset C.atlas.Index) (w : J → D.sections),
      (∀ j, sectionSupport (w j) ⊆ C.base ⁻¹' (C.atlas.chart j.val).source) ∧
      (∀ j, sectionSupport (w j) ⊆ sectionSupport s) ∧ ∑ j, w j = s := by
  classical
  let _ := hM.1
  let U := fun i => C.base ⁻¹' (C.atlas.chart i).source
  have ho (i) : IsOpen (U i) := (C.atlas.chart i).open_source.preimage C.base.continuous
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ =>
    Set.mem_iUnion.mpr (C.atlas.cover (C.base x)))
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun j : J => U j.val) (fun _ => ho _) (by simpa only [Set.iUnion_subtype] using hJ)
  have h (j : J) : ScalarOn M Set.univ (fun x => (ρ j x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ j).contMDiff).contMDiffOn
  refine ⟨J, fun j => multiplier D (h j) s, ?_, ?_, ?_⟩
  · intro j
    apply (multiplier_support D (h j) s).trans
    apply Set.Subset.trans _ (hρ j)
    exact closure_mono fun x hx e => hx (by simp [e])
  · intro j
    apply closure_mono
    intro x hx e
    apply hx
    change (ρ j x : ℂ) • s.val x = 0
    rw [e,smul_zero]
  · apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    change ∑ j : J, (ρ j x : ℂ) • s.val x = s.val x
    have he := ρ.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at he
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, he, Complex.ofReal_one, one_smul]

theorem action_unique (hM : Closed M) {K : BundleKernel C.src C.dst} {P Q : Action D T}
    (hp : Acts C K P) (hq : Acts C K Q) : P = Q := by
  apply LinearMap.ext
  intro s
  obtain ⟨J,w,hw,_,e⟩ := section_decomposition C hM s
  rw [← e, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨u,hu⟩ := input_tests C hM j.val (w j) (hw j)
  exact output_ext C hM fun i v =>
    (hp i j.val _ (hw j) u hu v).symm.trans (hq i j.val _ (hw j) u hu v)

open BundleProductKernel BundleCalculus

def values (B : SmoothBundle M ℂ) (i : C.atlas.Index) (s : B.sections)
    (a : Fin B.rank) (t : E M.dim) :=
  B.coord (C.center i) (backPoint C i t) (s.val (backPoint C i t)) a

def fits (B : SmoothBundle M ℂ) :=
  ∀ i x, C.base x ∈ (C.atlas.chart i).source → x ∈ B.patch (C.center i)

lemma fitsSrc : fits C D := fun i x h => (C.domain i x h).1.2
lemma fitsDst : fits C T := fun i x h => (C.domain i x h).2

lemma values_integrable {B : SmoothBundle M ℂ} (hb : fits C B)
    (i : C.atlas.Index) (s : B.sections) (a : Fin B.rank) (v : TestSpace (patch C.atlas i)) :
    Integrable (fun t => values C B i s a t * v t) (euclideanVolume M.dim) := by
  unfold euclideanVolume
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ tsupport v
    · have hm := v.tsupport_subset ht
      have h := (coordSmooth s (hb i _ (back_mem C i hm)) a).continuousAt
      have ht' := C.base.symm.continuous.continuousAt.comp ((C.atlas.chart i).continuousAt_symm hm)
      have hc := h.comp (f := C.base.symm ∘ (C.atlas.chart i).symm) (x := t) ht'
      exact hc.mul v.contDiff.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds ht] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · exact v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right

def pairSection {B : SmoothBundle M ℂ} (hb : fits C B)
    (i : C.atlas.Index) (v : Tests C.atlas i B.rank) : B.sections →ₗ[ℂ] ℂ where
  toFun s := ∑ a, testPairing (values C B i s a) (v a)
  map_add' s r := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold testPairing
    rw [← integral_add (values_integrable C hb i s a (v a)) (values_integrable C hb i r a (v a))]
    simp [values, add_mul]
  map_smul' c s := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold testPairing
    rw [← integral_smul]
    simp [values, mul_assoc]

lemma components_eq (j : C.atlas.Index) (s : D.sections)
    (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source)
    (u : Tests C.atlas j D.rank) (hu : ∀ x, C.base x ∈ (C.atlas.chart j).source →
      ∀ b, u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b)
    (i : C.atlas.Index) {t} (ht : t ∈ patch C.atlas i) (a : Fin D.rank) :
    components C.src i j u t a = values C D i s a t := by
  let x := backPoint C i t
  have ex : C.base x = (C.atlas.chart i).symm t := C.base.apply_symm_apply _
  unfold components
  by_cases h : C.base x ∈ (C.atlas.chart j).source
  · rw [Set.indicator_of_mem (show t ∈ overlap C.atlas j i from ⟨ht, by change (C.atlas.chart i).symm t ∈ (C.atlas.chart j).source; rw [← ex]; exact h⟩)]
    have e : transition C.atlas j i t = C.atlas.chart j (C.base x) := congrArg _ ex.symm
    rw [e, funext (hu x h)]
    exact congrFun (C.src_change i j x (back_mem C i ht) h (s.val x)) a
  · have hz : s.val x = 0 := by
      by_contra hn
      exact h (hs (subset_closure hn))
    rw [Set.indicator_of_notMem (show t ∉ overlap C.atlas j i from fun he =>
      h (ex.symm ▸ he.2))]
    change (0 : ℂ) = D.coord _ x (s.val x) a
    rw [hz, map_zero]; rfl

lemma testPairing_eq {n : ℕ} {U : Opens (E n)} {f g : E n → ℂ}
    (v : TestSpace U) (e : ∀ x ∈ U, f x = g x) : testPairing f v = testPairing g v := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · rw [e x (v.tsupport_subset hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma reconstruct {K : BundleKernel C.src C.dst} {j} {u : Tests C.atlas j D.rank}
    (F : Representative K j u) :
    ∃ r : T.sections, ∀ i v, bundleKernelAction K i j u v = pairSection C (fitsDst C) i v r := by
  classical
  choose k hk using fun x : M => C.atlas.cover (C.base x)
  let s := fun x : M => (T.coord (C.center (k x)) x).symm
    (F.f (k x) (C.atlas.chart (k x) (C.base x)))
  have coord (i : C.atlas.Index) (x : M) (hx : C.base x ∈ (C.atlas.chart i).source) :
      T.coord (C.center i) x (s x) = F.f i (C.atlas.chart i (C.base x)) := by
    have ho : C.atlas.chart i (C.base x) ∈ overlap C.atlas (k x) i :=
      ⟨(C.atlas.chart i).map_source hx, by
        change (C.atlas.chart i).symm (C.atlas.chart i (C.base x)) ∈ (C.atlas.chart (k x)).source
        rw [(C.atlas.chart i).left_inv hx]
        exact hk x⟩
    have e := F.glue i (k x) _ ho
    unfold transition at e
    rw [(C.atlas.chart i).left_inv hx] at e
    rw [← C.dst_change i (k x) x hx (hk x)]
    unfold s
    rw [LinearEquiv.apply_symm_apply]
    exact e
  have sm : T.SectionOn Set.univ s := by
    let _ := smoothMul ℂ
    intro c a x hx
    let i := k x
    let b := C.center i
    have hi : C.base x ∈ (C.atlas.chart i).source := hk x
    have hb := (C.domain i x hi).2
    have hcol (d : Fin T.rank) : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞
        (fun y => T.coord b y (s y) d) x := by
      have h := ((F.smooth i d).contDiffAt ((patch C.atlas i).isOpen.mem_nhds
        ((C.atlas.chart i).map_source hi))).contMDiffAt
      rw [chartEq C i x hi] at h
      apply (h.comp x ((lp M).contDiff.contMDiff.contMDiffAt.comp x
        (chartSmooth (C.domain i x hi).1.1))).congr_of_eventuallyEq
      filter_upwards [((C.atlas.chart i).open_source.preimage C.base.continuous).mem_nhds hi]
        with y hy
      exact congrFun ((coord i y hy).trans (congrArg (F.f i) (chartEq C i y hy))) d
    have he (y : M) : T.coord c y (s y) a =
        ∑ d, T.coord b y (s y) d * T.coord c y ((T.coord b y).symm (Pi.single d 1)) a := by
      have hv : ∑ d, T.coord b y (s y) d • (T.coord b y).symm (Pi.single d 1) = s y := by
        apply (T.coord b y).injective
        simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
        ext l
        simp [Finset.sum_apply, Pi.single_apply]
      conv => lhs; rw [← hv]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply ContMDiffAt.contMDiffWithinAt
    simp_rw [he]
    apply contMDiffAt_finsetSum
    intro d _
    exact (hcol d).mul ((T.transition c b (Pi.single d 1) a).contMDiffAt
      (((T.opened c).inter (T.opened b)).mem_nhds ⟨hx.2,hb⟩))
  refine ⟨⟨s,sm⟩, fun i v => (F.action i v).trans ?_⟩
  apply Finset.sum_congr rfl
  intro a _
  apply testPairing_eq
  intro t ht
  have e := coord i _ (back_mem C i ht)
  have eq : C.atlas.chart i (C.base (backPoint C i t)) = t := by
    unfold backPoint
    rw [Homeomorph.apply_symm_apply]
    exact (C.atlas.chart i).right_inv ht
  rw [eq] at e
  exact congrFun e.symm a

lemma dualSection {K : BundleKernel C.src C.dst} (h : DualRegular K)
    (i : C.atlas.Index) (v : Tests C.atlas i T.rank) :
    ∃ l : D.sections →ₗ[ℂ] ℂ, ∀ j (s : D.sections),
      sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source →
      ∀ u : Tests C.atlas j D.rank, (∀ x, C.base x ∈ (C.atlas.chart j).source →
        ∀ b, u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b) →
        bundleKernelAction K i j u v = l s := by
  obtain ⟨N,t,w,hw⟩ := h i v
  refine ⟨∑ k, pairSection C (fitsSrc C) (t k) (w k), ?_⟩
  intro j s hs u hu
  rw [hw j u, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  exact testPairing_eq (w k a) fun _ ht => components_eq C j s hs u hu (t k) ht a

theorem action_of_regular (hM : Closed M) {K : BundleKernel C.src C.dst}
    (hr : Regular K) (hd : DualRegular K) : ∃! P, Acts C K P := by
  classical
  choose l hl using dualSection C hd
  have ext {s t : T.sections}
      (he : ∀ i v, pairSection C (fitsDst C) i v s = pairSection C (fitsDst C) i v t) :
      s = t := output_ext C hM he
  have rep (s : D.sections) : ∃ t : T.sections, ∀ i v,
      pairSection C (fitsDst C) i v t = l i v s := by
    obtain ⟨J,w,hw,_,e⟩ := section_decomposition C hM s
    have piece (j : J) : ∃ t : T.sections, ∀ i v,
        pairSection C (fitsDst C) i v t = l i v (w j) := by
      obtain ⟨u,hu⟩ := input_tests C hM j.val (w j) (hw j)
      obtain ⟨F⟩ := hr j.val u
      obtain ⟨t,ht⟩ := reconstruct C F
      exact ⟨t, fun i v => (ht i v).symm.trans (hl i v j.val _ (hw j) u hu)⟩
    choose t ht using piece
    refine ⟨∑ j, t j, fun i v => ?_⟩
    rw [← e, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => ht j i v
  choose P hP using rep
  let Q : Action D T := {
    toFun := P
    map_add' := fun s t => ext fun i v => by rw [hP, map_add, map_add, hP, hP]
    map_smul' := fun c s => ext fun i v => by rw [hP, map_smul, map_smul, hP]; rfl }
  have hq : Acts C K Q := by
    intro i j s hs u hu v
    exact (hl i v j s hs u hu).trans (hP s i v).symm
  exact ⟨Q, hq, fun _ hp => action_unique C hM hp hq⟩

theorem action : Specs.IndexGeometry.GEO12.LocalCalculus.action := by
  intro M hM D T C m K hk
  have h : IsBundlePsi m K := ⟨hk.1,fun i a b => (hk.2 i a b).1⟩
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  exact action_of_regular C hM (BundleProductKernel.Local.regular h)
    (BundleProductKernel.Local.dual_regular W ⟨proper hM C K, h⟩)

structure Third (U : SmoothBundle M ℂ) where
  frame : FrameBundle C.atlas U.rank
  domain : fits C U
  change : ∀ i j x, C.base x ∈ (C.atlas.chart i).source → C.base x ∈ (C.atlas.chart j).source →
    ∀ v, Matrix.toLin' (frame.S i j (C.atlas.chart j (C.base x))) (U.coord (C.center j) x v) =
      U.coord (C.center i) x v

variable {U : SmoothBundle M ℂ}

def secondPair (H : Third C U) : Presentation T U where
  atlas := C.atlas
  base := C.base
  center := C.center
  domain i x h := ⟨⟨(C.domain i x h).1.1, (C.domain i x h).2⟩, H.domain i x h⟩
  coordinates := C.coordinates
  src := C.dst
  dst := H.frame
  src_change := C.dst_change
  dst_change := H.change

def outerPair (H : Third C U) : Presentation D U where
  atlas := C.atlas
  base := C.base
  center := C.center
  domain i x h := ⟨(C.domain i x h).1, H.domain i x h⟩
  coordinates := C.coordinates
  src := C.src
  dst := H.frame
  src_change := C.src_change
  dst_change := H.change

lemma triple (hM : Closed M) (D T U : SmoothBundle M ℂ) :
    ∃ C : Presentation D T, Nonempty (Third C U) := by
  let B : SmoothBundle M ℂ := { T with
    patch := fun i => T.patch i ∩ U.patch i
    opened := fun i => (T.opened i).inter (U.opened i)
    covers := fun i => ⟨T.covers i,U.covers i⟩
    transition := fun a b v i => ContMDiffOn.mono (T.transition a b v i)
      (fun _ h => ⟨h.1.1,h.2.1⟩) }
  have aux (V : SmoothBundle M ℂ)
      (hv : ∀ i x, x ∈ (localChart D B hM i).source → x ∈ V.patch i) :
      ∀ i j x, x ∈ (localChart D B hM i).source → x ∈ (localChart D B hM j).source →
        ∀ v, Matrix.toLin' ((framesOf D B hM V hv).S i j (localChart D B hM j x))
          (V.coord j x v) = V.coord i x v := by
    intro i j x _ hx v
    change Matrix.toLin' (change V i j ((localChart D B hM j).symm
      (localChart D B hM j x))) (V.coord j x v) = V.coord i x v
    erw [(localChart D B hM j).left_inv hx, changeCoord]
  have hd := fun i x h => ((source D B hM i x).mp h).2.1
  have ht := fun i x h => ((source D B hM i x).mp h).2.2.1
  have hu := fun i x h => ((source D B hM i x).mp h).2.2.2
  exact ⟨⟨commonAtlas D B hM, Homeomorph.refl M, id,
    fun i x h => ⟨⟨((source D B hM i x).mp h).1, hd i x h⟩, ht i x h⟩,
    fun _ _ _ _ => rfl, framesOf D B hM D hd, framesOf D B hM T ht,
    aux D hd, aux T ht⟩, ⟨⟨framesOf D B hM U hu, hu, aux U hu⟩⟩⟩

theorem actsProduct (H : Third C U) (hM : Closed M)
    {L : BundleKernel C.src C.dst} {K : BundleKernel C.dst H.frame}
    {N : BundleKernel C.src H.frame} {P : Action D T} {Q : Action T U}
    (hp : Acts C L P) (hq : Acts (secondPair C H) K Q) (h : Product K L N) :
    Acts (outerPair C H) N (Q.comp P) := by
  classical
  intro i j s hs u hu v
  let F := secondPair C H
  obtain ⟨J,w,hw,_,e⟩ := section_decomposition F hM (P s)
  let d := (Fintype.equivFin J).symm
  let t := fun k => (d k).val
  choose z hz using fun k => input_tests F hM (t k) (w (d k)) (hw (d k))
  have ew : ∑ k, w (d k) = P s := (Equiv.sum_comp d w).trans e
  have ho : Output L j u _ t z := by
    apply MicrolocalInverse.output_iff.mpr
    intro l b
    rw [hp l j s hs u hu b]
    change pairSection C (fitsDst C) l b (P s) = _
    rw [← ew, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    symm
    apply Finset.sum_congr rfl
    intro a _
    exact testPairing_eq (b a) fun _ ht =>
      components_eq F (t k) (w (d k)) (hw (d k)) (z k) (hz k) l ht a
  refine ((h j u).2 _ t z ho i v).trans ?_
  change _ = pairSection F (fitsDst F) i v (Q (P s))
  rw [← ew, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => hq i (t k) _ (hw (d k)) (z k) (hz k) v

theorem commonComposition (H : Third C U) (hM : Closed M)
    {L : BundleKernel C.src C.dst} {K : BundleKernel C.dst H.frame}
    {P : Action D T} {Q : Action T U} {m l : ℝ} {a b} {σ τ}
    (hp : Acts C L P) (hl : ClassicalKernel m L) (ha : Psi.Leading m L a)
    (hs : Represents C a σ)
    (hq : Acts (secondPair C H) K Q) (hk : ClassicalKernel l K) (hb : Psi.Leading l K b)
    (ht : Represents (secondPair C H) b τ) :
    PrincipalSymbol (l+m) (Q.comp P) (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
  have hK : Proper l K := ⟨proper hM (secondPair C H) K, hk.1,fun i r s => (hk.2 i r s).1⟩
  have hL : Proper m L := ⟨proper hM C L, hl.1,fun i r s => (hl.2 i r s).1⟩
  obtain ⟨⟨N,h⟩,laws⟩ := BundleCalculus.composition hK hL
  obtain ⟨hc,hlead⟩ := (laws N h).2.2 hk hl
  refine ⟨outerPair C H, N, _, actsProduct C H hM hp hq h, hc, hlead b a hb ha, ?_⟩
  intro i x hi ξ hξ v
  exact (ht i x hi ξ hξ (σ x ξ v)).trans (by
    simp only [secondPair, outerPair, Matrix.toLin'_mul, LinearMap.comp_apply, hs i x hi ξ hξ]
    rfl)

theorem composition_of_transport (tr : Specs.IndexGeometry.GEO12.LocalCalculus.transport) :
    Specs.IndexGeometry.GEO12.LocalCalculus.composition := by
  intro M hM D T U m l P Q σ τ hp hq
  obtain ⟨C,⟨H⟩⟩ := triple hM D T U
  obtain ⟨L,a,hp,hl,ha,hs⟩ := presentSymbol C tr hM hp
  obtain ⟨K,b,hq,hk,hb,ht⟩ := presentSymbol (secondPair C H) tr hM hq
  exact commonComposition C H hM hp hl ha hs hq hk hb ht

def orderZero (B : SmoothBundle M ℂ) {f : M → ℂ} (hf : ScalarOn M Set.univ f) :
    DifferentialOperator B B 0 where
  act := multiplier B hf
  coeff _ x _ _ := f x • (1 : Matrix (Fin B.rank) (Fin B.rank) ℂ)
  smooth := by
    intro a k _ w i j
    let _ := smoothMul ℂ
    exact ContMDiffOn.mul (ContMDiffOn.mono hf (Set.subset_univ _))
      (contMDiffOn_const (c := (1 : Matrix (Fin B.rank) (Fin B.rank) ℂ) i j))
  formula := by
    intro a x hx s i
    change B.coord a x (f x • s.val x) i = _
    simp [jetZero hx.1.1, Matrix.one_apply]

lemma orderZero_symbol (B : SmoothBundle M ℂ) {f : M → ℂ} (hf : ScalarOn M Set.univ f)
    (x : M) (ξ : Cotangent M x) (v : B.fiber x) :
    (orderZero B hf).symbol x ξ v = f x • v := by
  apply (B.coord x x).injective
  funext i
  simp [DifferentialOperator.symbol, DifferentialOperator.symbolMatrix, orderZero,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, RCLike.re_to_complex,
    RCLike.im_to_complex]

theorem cutoff_of_calculus (diff : Specs.IndexGeometry.GEO12.LocalCalculus.differential)
    (comp : Specs.IndexGeometry.GEO12.LocalCalculus.composition) :
    Specs.IndexGeometry.GEO12.LocalCalculus.cutoff := by
  intro M hM D T m P σ hp f g hf hg
  refine ⟨multiplier T hf, multiplier D hg, fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun s => ⟨multiplier_support T hf _, multiplier_support D hg _⟩⟩
  have h := comp hM (comp hM (diff hM (orderZero D hg)) hp) (diff hM (orderZero T hf))
  rw [Nat.cast_zero, add_zero, zero_add] at h
  have eq : (fun x ξ => ((orderZero T hf).symbol x ξ).comp
      ((σ x ξ).comp ((orderZero D hg).symbol x ξ))) =
      (fun x ξ => (f x * g x) • σ x ξ) := by
    funext x ξ
    apply LinearMap.ext
    intro v
    simp [orderZero_symbol, mul_smul]
    exact smul_comm _ _ _
  rw [eq] at h
  exact h


lemma realizeTest (j : C.atlas.Index) (b : Fin D.rank) (u : TestSpace (patch C.atlas j)) :
    ∃ s : D.sections, sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source ∧
      ∀ x, C.base x ∈ (C.atlas.chart j).source → ∀ d,
        single b u d (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) d := by
  classical
  let _ := smoothMul ℂ
  let W := C.base ⁻¹' (C.atlas.chart j).source
  let S := backPoint C j '' tsupport u
  have sub : S ⊆ W := Set.image_subset_iff.mpr fun _ h => back_mem C j (u.tsupport_subset h)
  have hc : IsCompact S := u.hasCompactSupport.image_of_continuousOn
    (C.base.symm.continuous.comp_continuousOn
      ((C.atlas.chart j).continuousOn_symm.mono u.tsupport_subset))
  let a := C.center j
  let f := fun x : M => u (lp M (extChartAt M.model a x))
  let s := fun x : M => if x ∈ W then f x • (D.coord a x).symm (Pi.single b 1) else 0
  have sup : closure {x | s x ≠ 0} ⊆ S := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    change s x ≠ 0 at hx
    by_cases h : x ∈ W
    · refine ⟨C.atlas.chart j (C.base x), ?_, back_chart C j h⟩
      by_contra hn
      apply hx
      have hz : f x = 0 := by
        unfold f a
        rw [← chartEq C j x h]
        exact image_eq_zero_of_notMem_tsupport hn
      simp [s,h,hz]
    · simp [s,h] at hx
  have sm : D.SectionOn Set.univ s := by
    intro c i x hx
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x ∈ W
    · have ha := C.domain j x h
      have hf : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ f x :=
        u.contDiff.contMDiff.contMDiffAt.comp x
          ((lp M).contDiff.contMDiff.contMDiffAt.comp x (chartSmooth ha.1.1))
      have ht := (D.transition c a (Pi.single b 1) i).contMDiffAt
        (((D.opened c).inter (D.opened a)).mem_nhds ⟨hx.2,ha.1.2⟩)
      apply (hf.mul ht).congr_of_eventuallyEq
      filter_upwards [((C.atlas.chart j).open_source.preimage C.base.continuous).mem_nhds h]
        with y hy
      simp [s,show y ∈ W from hy]
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (mt (@sub x) h)] with y hy
      have e : s y = 0 := by
        by_contra hn
        exact hy (sup (subset_closure hn))
      simp [e]
  refine ⟨⟨s,sm⟩,sup.trans sub,?_⟩
  intro x hx d
  change _ = D.coord a x (s x) d
  have eq : u (C.atlas.chart j (C.base x)) = f x := congrArg u (chartEq C j x hx)
  by_cases hd : d = b
  · subst d
    simp [single, s, show x ∈ W from hx, eq]
  · simp [single, s, show x ∈ W from hx, hd]

theorem kernel_unique {K L : BundleKernel C.src C.dst} {P : Action D T}
    (hk : Acts C K P) (hl : Acts C L P) : K = L := by
  have e : K.val = L.val := by
    funext i j a b
    apply entry_ext
    intro v u
    rw [← action_single, ← action_single]
    obtain ⟨s,hs,hu⟩ := realizeTest C j b u
    exact (hk i j s hs _ hu _).trans (hl i j s hs _ hu _).symm
  cases K
  cases L
  congr


lemma jacobian (hM : Closed M) {i j : C.atlas.Index} {x : M}
    (hi : C.base x ∈ (C.atlas.chart i).source) (hj : C.base x ∈ (C.atlas.chart j).source) :
    absJacobian (transition C.atlas j i) (C.atlas.chart i (C.base x)) =
    |(fderiv ℝ (extChartAt M.model (C.center j) ∘ (extChartAt M.model (C.center i)).symm)
       (extChartAt M.model (C.center i) x)).det| := by
  let L := fderiv ℝ (extChartAt M.model (C.center j) ∘ (extChartAt M.model (C.center i)).symm)
       (extChartAt M.model (C.center i) x)
  let e := (lp M).toLinearEquiv
  let F := fderiv ℝ (transition C.atlas j i) (C.atlas.chart i (C.base x))
  have he : F.toLinearMap = e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap) := by
    apply ((Pi.basisFun ℝ (Fin M.dim)).map e).ext
    intro k
    rw [Module.Basis.map_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Pi.basisFun_apply]
    exact derivTransition C hM hi hj k
  unfold absJacobian
  rw [he, LinearMap.det_conj]

lemma chart_back (i : C.atlas.Index) {t} (ht : t ∈ patch C.atlas i) :
    C.atlas.chart i (C.base (backPoint C i t)) = t := by
  unfold backPoint
  rw [Homeomorph.apply_symm_apply]
  exact (C.atlas.chart i).right_inv ht

def localDensity (hM : Closed M) (ρ : IndexGeometry.GEO12.PositiveDensity M) :
    JointExpansions.AN19.PositiveDensity C.atlas where
  weight i t := densityAt ρ (C.center i) (backPoint C i t)
  positive _ _ _ := ρ.positive _ _
  smooth i := by
    intro t ht
    have hx := (C.domain i _ (back_mem C i ht)).1.1
    exact (((densitySmooth ρ (C.center i)).contMDiffAt (extChartAt_source_mem_nhds' hx)).comp t
      (smoothBack C hM i ht)).contDiffAt.contDiffWithinAt
  glue i j t ht := by
    let x := backPoint C j t
    have hj := back_mem C j ht.1
    have ex : C.base x = (C.atlas.chart j).symm t := C.base.apply_symm_apply _
    have hi : C.base x ∈ (C.atlas.chart i).source := by rw [ex]; exact ht.2
    have e : transition C.atlas i j t = C.atlas.chart i (C.base x) := congrArg _ ex.symm
    have hjac := jacobian C hM hj hi
    rw [chart_back C j ht.1] at hjac
    rw [e, back_chart C i hi, hjac, mul_comm]
    exact densityChange hM ρ (C.domain j x hj).1.1 (C.domain i x hi).1.1

lemma metric_pair {B : SmoothBundle M ℂ} (h : B.Metric) (a x : M) (v w : B.fiber x) :
    fiberPair (gram h a x) (B.coord a x v) (B.coord a x w) = h.h x v w := by
  have hc (z : B.fiber x) : column B a x z = B.coord a x z := by
    funext k
    change RCLike.map ℂ ℂ _ = _
    simp
  have e := metricColumn h a x v w
  rw [hc, hc] at e
  change RCLike.map ℂ ℂ _ = _ at e
  simp at e
  exact e.symm

def localMetric (hM : Closed M) (h : D.Metric) : JointExpansions.AN19.HermitianMetric C.src where
  gram i t := SymbolRules.gram h (C.center i) (backPoint C i t)
  smooth i a b := by
    intro t ht
    have he := (frameMetricSmooth h (fitsSrc C i _ (back_mem C i ht)) b a).comp t
      (smoothBack C hM i ht)
    exact ((RCLike.map ℂ ℂ).contDiff.contDiffAt.comp t he.contDiffAt).contDiffWithinAt
  hermitian i t _ a b := by
    simp only [gram]
    simp [h.hermitian _ ((D.coord (C.center i) (backPoint C i t)).symm (Pi.single a 1))
      ((D.coord (C.center i) (backPoint C i t)).symm (Pi.single b 1))]
  positive i t _ v hv := by
    let x := backPoint C i t
    let e := D.coord (C.center i) x
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [metric_pair]
    exact h.positive x w (fun he => hv (by rw [he, map_zero]))
  glue i j t ht v w := by
    let x := backPoint C j t
    have hj := back_mem C j ht.1
    have ex : C.base x = (C.atlas.chart j).symm t := C.base.apply_symm_apply _
    have hi : C.base x ∈ (C.atlas.chart i).source := by rw [ex]; exact ht.2
    have e : transition C.atlas i j t = C.atlas.chart i (C.base x) := congrArg _ ex.symm
    have hc (u : D.fiber x) :
        (C.src.S i j t).mulVec (D.coord (C.center j) x u) = D.coord (C.center i) x u := by
      have hu := C.src_change i j x hi hj u
      rw [show C.atlas.chart j (C.base x) = t from chart_back C j ht.1] at hu
      exact hu
    obtain ⟨v,rfl⟩ := (D.coord (C.center j) x).surjective v
    obtain ⟨w,rfl⟩ := (D.coord (C.center j) x).surjective w
    rw [e, back_chart C i hi, hc, hc, metric_pair, metric_pair]

def reversePair : Presentation T D where
  atlas := C.atlas
  base := C.base
  center := C.center
  domain i x h := ⟨⟨(C.domain i x h).1.1, (C.domain i x h).2⟩, (C.domain i x h).1.2⟩
  coordinates := C.coordinates
  src := C.dst
  dst := C.src
  src_change := C.dst_change
  dst_change := C.src_change

open Matrix in
lemma fiber_star {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    (G : JointExpansions.AN19.HermitianMetric B) (H : JointExpansions.AN19.HermitianMetric R)
    (i : A.Index) {t : E n} (ht : t ∈ patch A i)
    (a : Matrix (Fin p) (Fin q) ℂ) (v : Fin q → ℂ) (w : Fin p → ℂ) :
    fiberPair (H.gram i t) (a *ᵥ v) w =
    fiberPair (G.gram i t) v (((G.gram i t)⁻¹ * aᴴ * H.gram i t) *ᵥ w) := by
  have hn : (G.gram i t).det ≠ 0 := by
    intro he
    obtain ⟨u,hu,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have := G.positive i t ht u hu
    simp [fiberPair,h] at this
  have hg : (G.gram i t)ᴴ = G.gram i t := by
    ext r s : 1
    exact (G.hermitian i t ht r s).symm
  have hh : (H.gram i t)ᴴ = H.gram i t := by
    ext r s : 1
    exact (H.hermitian i t ht r s).symm
  change Star.star w ⬝ᵥ _ = Star.star (_ *ᵥ w) ⬝ᵥ _
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose,
    hg, hh, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.mul_one]

open scoped ComplexConjugate
abbrev Density (M : Manifold) := IndexGeometry.GEO12.PositiveDensity M

lemma pair_integral (hM : Closed M) (ρ : Density M) (h : D.Metric)
    (i : C.atlas.Index) (s r : D.sections)
    (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart i).source)
    (u v : Tests C.atlas i D.rank) (hu : ∀ x, C.base x ∈ (C.atlas.chart i).source →
      ∀ b, u b (C.atlas.chart i (C.base x)) = D.coord (C.center i) x (s.val x) b)
    (hv : DualTest (localMetric C hM h) (localDensity C hM ρ) i u v) :
    pairSection C (fitsSrc C) i v r =
      chartIntegral ρ (C.center i) (fun x => h.h x (r.val x) (s.val x)) := by
  classical
  let a := C.center i
  let I := extChartAt M.model a
  let p := fun x => (densityAt ρ a x : ℂ) * h.h x (r.val x) (s.val x)
  change ∑ b, testPairing (values C D i r b) (v b) = _
  unfold testPairing
  rw [← integral_finsetSum _ (fun b _ => values_integrable C (fitsSrc C) i r b (v b)),
    chartIntegral_eq_raw hM]
  unfold euclideanVolume
  rw [← (PiLp.volume_preserving_toLp (Fin M.dim)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with y
  let t := lp M y
  change ∑ b, values C D i r b t * v b t = chartLift a p y
  by_cases ht : t ∈ patch C.atlas i
  · let x := backPoint C i t
    have hx := back_mem C i ht
    have ha := (C.domain i x hx).1.1
    have he : I x = y := (lp M).injective ((chartEq C i x hx).symm.trans (chart_back C i ht))
    have ep : chartLift a p y = p x := by
      rw [← he]
      unfold chartLift
      rw [Set.indicator_of_mem (I.map_source ha), Function.comp_apply, I.left_inv ha]
    rw [ep]
    have eu : (fun d => u d t) = D.coord a x (s.val x) := by
      have e := funext (hu x hx)
      rw [show C.atlas.chart i (C.base x) = t from chart_back C i ht] at e
      exact e
    have ev (b) : v b t = (densityAt ρ a x : ℂ) *
        conj ((gram h a x).mulVec (D.coord a x (s.val x)) b) := by
      have e := hv t ht b
      rw [eu] at e
      exact e
    unfold p
    rw [h.hermitian x (s.val x) (r.val x), ← metric_pair h a, fiberPair, star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [ev, star_mul]
    change D.coord a x (r.val x) b * (_ * _) =
      _ * (_ * conj (conj (D.coord a x (r.val x) b)))
    rw [starRingEnd_self_apply]
    ring_nf
    rfl
  · have ez (b) : v b t = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => ht ((v b).tsupport_subset h))
    simp only [ez, mul_zero, Finset.sum_const_zero]
    by_cases hy : y ∈ I.target
    · have hz : s.val (I.symm y) = 0 := by
        by_contra hn
        have hx := hs (subset_closure hn)
        apply ht
        have e : C.atlas.chart i (C.base (I.symm y)) = t :=
          (chartEq C i _ hx).trans (congrArg (lp M) (I.right_inv hy))
        exact e ▸ (C.atlas.chart i).map_source hx
      unfold chartLift
      rw [Set.indicator_of_mem hy, Function.comp_apply]
      unfold p
      rw [hz,metricZero,mul_zero]
    · exact (Set.indicator_of_notMem hy (p ∘ I.symm)).symm

lemma chart_conj (ρ : Density M) (h : D.Metric) (a : M) (s t : D.sections) :
    conj (chartIntegral ρ a (fun x => h.h x (s.val x) (t.val x))) =
      chartIntegral ρ a (fun x => h.h x (t.val x) (s.val x)) := by
  unfold chartIntegral
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [h.hermitian _ (s.val _) (t.val _), Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  rfl

lemma integralFirstSum (hM : Closed M) (ρ : Density M) (h : D.Metric)
    {a : M} (t : D.sections) (ht : sectionSupport t ⊆ chartDomain a)
    {ι : Type} [Fintype ι] (s : ι → D.sections) :
    chartIntegral ρ a (fun x => h.h x ((∑ i, s i).val x) (t.val x)) =
      ∑ i, chartIntegral ρ a (fun x => h.h x ((s i).val x) (t.val x)) := by
  let _ := smoothMul ℂ
  let p := fun i x => (densityAt ρ a x : ℂ) * h.h x ((s i).val x) (t.val x)
  have hp (i : ι) : SupportedIn a (sectionSupport t) (p i) := by
    refine ⟨sectionCompact hM t,ht,?_,?_⟩
    · intro x hx
      have hs := h.smooth Set.univ isOpen_univ _ _ (s i).property t.property
      exact (densityAtSmooth ρ (ht hx)).mul ((hs x (Set.mem_univ x)).contMDiffAt univ_mem)
    · intro x _ hn
      unfold p
      rw [outsideSection hn,metricZero,mul_zero]
  have e (x : M) : h.h x ((∑ i, s i).val x) (t.val x) =
      ∑ i, h.h x ((s i).val x) (t.val x) := by
    let L : D.fiber x →ₗ[ℂ] ℂ :=
      { toFun := fun z => h.h x z (t.val x)
        map_add' := fun z w => h.add x z w (t.val x)
        map_smul' := fun c z => h.linear x c z (t.val x) }
    rw [sectionSum]
    exact map_sum L _ _
  simp_rw [chartIntegral_eq_raw hM, e, Finset.mul_sum]
  exact raw_sum hM Finset.univ (fun i _ => hp i)

lemma localAdjointPairIndependentCharts (hM : Closed M) (ρ : Density M) (h : D.Metric) (g : T.Metric)
    {K : BundleKernel C.src C.dst} {L : BundleKernel C.dst C.src}
    {P : Action D T} {Q : Action T D} (hp : Acts C K P) (hq : Acts (reversePair C) L Q)
    (had : IsAdjoint (localMetric C hM h) (localMetric (reversePair C) hM g)
      (localDensity C hM ρ) K L)
    (a b : M) (s : D.sections) (t : T.sections) (j i : C.atlas.Index)
    (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source)
    (ht : sectionSupport t ⊆ C.base ⁻¹' (C.atlas.chart i).source)
    (hsa : sectionSupport s ⊆ chartDomain a) (htb : sectionSupport t ⊆ chartDomain b) :
    chartIntegral ρ b (fun x => g.h x ((P s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x)) := by
  obtain ⟨u,hu⟩ := input_tests C hM j s hs
  obtain ⟨v,hv⟩ := input_tests (reversePair C) hM i t ht
  obtain ⟨u',v',hu',hv',e⟩ := had i j u v
  erw [hp i j s hs u hu v', hq j i t ht v hv u'] at e
  have h1 := pair_integral (reversePair C) hM ρ g i t (P s) ht v v' hv hv'
  have h2 := pair_integral C hM ρ h j s (Q t) hs u u' hu hu'
  have e' := h1.symm.trans (e.trans (congrArg (starRingEnd ℂ) h2))
  erw [chart_conj] at e'
  rw [chartIntegral_change hM ρ (sectionCompact hM t) htb
    (show sectionSupport t ⊆ chartDomain (C.center i) from fun x hx => (C.domain i x (ht hx)).1.1)
    _ (fun y hy => by rw [outsideSection hy,metricZero]),
    chartIntegral_change hM ρ (sectionCompact hM s) hsa
    (show sectionSupport s ⊆ chartDomain (C.center j) from fun x hx => (C.domain j x (hs hx)).1.1)
    (fun x => h.h x (s.val x) ((Q t).val x)) (fun y hy => by rw [outsideSection hy,metricFirstZero])]
  exact e'

lemma localAdjointPair (hM : Closed M) (ρ : Density M) (h : D.Metric) (g : T.Metric)
    {K : BundleKernel C.src C.dst} {L : BundleKernel C.dst C.src}
    {P : Action D T} {Q : Action T D} (hp : Acts C K P) (hq : Acts (reversePair C) L Q)
    (had : IsAdjoint (localMetric C hM h) (localMetric (reversePair C) hM g)
      (localDensity C hM ρ) K L)
    (a : M) (s : D.sections) (t : T.sections) (j i : C.atlas.Index)
    (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source)
    (ht : sectionSupport t ⊆ C.base ⁻¹' (C.atlas.chart i).source)
    (hsa : sectionSupport s ⊆ chartDomain a) (hta : sectionSupport t ⊆ chartDomain a) :
    chartIntegral ρ a (fun x => g.h x ((P s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x)) :=
  localAdjointPairIndependentCharts C hM ρ h g hp hq had a a s t j i hs ht hsa hta

lemma pairDoubleSum (hM : Closed M) (ρ : Density M) (h : D.Metric)
    {a : M} {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : ι → D.sections) (t : κ → D.sections)
    (r : D.sections) (hr : sectionSupport r ⊆ chartDomain a)
    (ht : ∀ k, sectionSupport (t k) ⊆ sectionSupport r) :
    chartIntegral ρ a (fun x => h.h x ((∑ i, s i).val x) ((∑ k, t k).val x)) =
      ∑ k, ∑ i, chartIntegral ρ a (fun x => h.h x ((s i).val x) ((t k).val x)) := by
  rw [integralPairSum hM ρ h a _ _ t (sectionCompact hM r) hr ht]
  exact Finset.sum_congr rfl fun k _ => integralFirstSum hM ρ h (t k) ((ht k).trans hr) s

lemma globalAdjointPairIndependentCharts (hM : Closed M) (ρ : Density M) (h : D.Metric) (g : T.Metric)
    {K : BundleKernel C.src C.dst} {L : BundleKernel C.dst C.src}
    {P : Action D T} {Q : Action T D} (hp : Acts C K P) (hq : Acts (reversePair C) L Q)
    (had : IsAdjoint (localMetric C hM h) (localMetric (reversePair C) hM g)
      (localDensity C hM ρ) K L)
    (a b : M) (s : D.sections) (t : T.sections)
    (hsa : sectionSupport s ⊆ chartDomain a) (htb : sectionSupport t ⊆ chartDomain b) :
    chartIntegral ρ b (fun x => g.h x ((P s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x)) := by
  classical
  obtain ⟨J,w,hw,hw',ew⟩ := section_decomposition C hM s
  obtain ⟨I,z,hz,hz',ez⟩ := section_decomposition (reversePair C) hM t
  have e := pairDoubleSum hM ρ g (fun j => P (w j)) z t htb hz'
  have f := pairDoubleSum hM ρ h (fun i => Q (z i)) w s hsa hw'
  rw [← map_sum, ew, ez] at e
  rw [← map_sum, ez, ew] at f
  rw [e, ← chart_conj ρ h a (Q t) s, f, map_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [chart_conj]
  exact localAdjointPairIndependentCharts C hM ρ h g hp hq had a b (w j) (z i) j.val i.val (hw j) (hz i)
    ((hw' j).trans hsa) ((hz' i).trans htb)

lemma globalAdjointPair (hM : Closed M) (ρ : Density M) (h : D.Metric) (g : T.Metric)
    {K : BundleKernel C.src C.dst} {L : BundleKernel C.dst C.src}
    {P : Action D T} {Q : Action T D} (hp : Acts C K P) (hq : Acts (reversePair C) L Q)
    (had : IsAdjoint (localMetric C hM h) (localMetric (reversePair C) hM g)
      (localDensity C hM ρ) K L)
    (a : M) (s : D.sections) (t : T.sections)
    (hsa : sectionSupport s ⊆ chartDomain a) (hta : sectionSupport t ⊆ chartDomain a) :
    chartIntegral ρ a (fun x => g.h x ((P s).val x) (t.val x)) =
    chartIntegral ρ a (fun x => h.h x (s.val x) ((Q t).val x)) :=
  globalAdjointPairIndependentCharts C hM ρ h g hp hq had a a s t hsa hta

theorem adjointIndependentCharts : Specs.IndexGeometry.GEO12.LocalCalculus.adjointIndependentCharts := by
  rintro M hM D T ρ h g m P σ ⟨C,K,a,hp,hk,ha,hs⟩
  let R := reversePair C
  let G := localMetric C hM h
  let H := localMetric R hM g
  have hK : Proper m K := ⟨proper hM C K, hk.1, fun i u v => (hk.2 i u v).1⟩
  obtain ⟨L,had,_,_,hl⟩ := BundleCalculus.adjoint G H (localDensity C hM ρ) hK
  obtain ⟨hc,hstar⟩ := hl hk
  obtain ⟨Q,hq,_⟩ := action hM R hc
  have hb := hstar a ha
  obtain ⟨τ,ht⟩ := descend R hM hb.1
  refine ⟨Q,τ,⟨R,L,_,hq,hc,hb,ht⟩,?_, globalAdjointPairIndependentCharts C hM ρ h g hp hq had⟩
  intro x ξ hξ v w
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  let t := C.atlas.chart i (C.base x)
  have eG : G.gram i t = gram h (C.center i) x := by
    change gram h _ (backPoint C i t) = _
    rw [show backPoint C i t = x from back_chart C i hi]
  have eH : H.gram i t = gram g (C.center i) x := by
    change gram g (C.center i) (backPoint C i t) = _
    rw [show backPoint C i t = x from back_chart C i hi]
  have e := fiber_star G H i (t := t) ((C.atlas.chart i).map_source hi)
    (a i (t, covector C i x ξ)) (D.coord (C.center i) x v) (T.coord (C.center i) x w)
  rw [← metric_pair g (C.center i), ← metric_pair h (C.center i), ← eG, ← eH, hs i x hi ξ hξ]
  erw [ht i x hi ξ hξ]
  exact e


theorem adjoint : Specs.IndexGeometry.GEO12.LocalCalculus.adjoint := by
  intro M hM D T ρ h g m P σ hp
  obtain ⟨Q, τ, hQ, hτ, pair⟩ := adjointIndependentCharts hM ρ h g hp
  exact ⟨Q, τ, hQ, hτ, fun a => pair a a⟩

open MicrolocalInverse.LocalProduct
open private principalOfValues from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

def shear (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,z;0,1]

lemma shear_inv (z : ℂ) : (shear z)⁻¹ = shear (-z) := by
  apply Matrix.inv_eq_right_inv
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, shear]

lemma shear_frame {n : ℕ} {V : Opens (E n)} {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f V) : Change.Frames V (fun t => shear (f t)) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact hf | exact contDiffOn_const
  · intro x _
    simp [Matrix.det_fin_two,shear]

/-- Replicate one entry in a two by two system. The first row sum of the
inverse output frame and last column sum of the input frame can be arbitrary,
including zero, even though both frame changes are invertible. -/
lemma weightedEntry {n : ℕ} {V : Opens (E n)} {f g : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    {m : ℝ} {K : Kernel V} (hk : IsClassicalPsi m K) {L : Kernel V}
    (he : ∀ φ : KernelTest V, ∀ ψ : KernelTest V,
      (∀ z, ψ z = f z.1 * g z.2 * φ z) → L φ = K ψ) :
    IsClassicalPsi m L ∧ ∀ x ∈ V, ∀ ξ, ξ ≠ 0 → ∀ d, Change.PrincipalAt K m x ξ d →
      ∀ c, Change.PrincipalAt L m x ξ c ↔ c = f x * g x * d := by
  let T := fun x => shear (1 - f x)
  let S := fun x => shear (g x - 1)
  have ht : Change.Frames V T := shear_frame (contDiffOn_const.sub hf)
  have hs : Change.Frames V S := shear_frame (hg.sub contDiffOn_const)
  let F := P102.U4.SmoothChart.refl V
  let A : MatrixKernel V 2 2 := fun _ _ => K
  obtain ⟨⟨B,hb⟩,law⟩ := Change.conjugation F ht hs false m A (fun _ _ => hk.1)
  have eq : B 0 1 = L := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,hψ,e⟩ := hb 0 1 φ
    rw [e, he φ (∑ i, ∑ j, ψ i j) (by
      intro z
      by_cases hz : z ∈ kernelDomain V
      · have ev (i j) : ψ i j z = (T z.1)⁻¹ 0 i * S z.2 j 1 * φ z := by
          rw [congrFun (hψ i j) z, Set.indicator_of_mem hz]
          simp [F]
          rfl
        simp only [Fin.sum_univ_two]
        change ψ 0 0 z + ψ 0 1 z + (ψ 1 0 z + ψ 1 1 z) = _
        erw [ev 0 0, ev 0 1, ev 1 0, ev 1 1]
        simp only [T,S,shear_inv]
        simp [shear]
        ring
      · have zero (u : KernelTest V) : u z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hz (u.tsupport_subset h)
        rw [zero,zero,mul_zero])]
    simp only [A,map_sum]
  rw [← eq]
  refine ⟨(law B hb).2.2.1 (fun _ _ => hk) 0 1, ?_⟩
  intro x hx ξ hξ d hd c
  obtain ⟨M,hM⟩ := Change.framePrincipal F ht hs false m A B (fun _ _ => hk) hb x hx ξ hξ
  have em (i j) : M i j = d := by
    symm
    apply ((hM i j).1 _).mp
    change Change.PrincipalAt K m x (Coordinate.dualInv (fderiv ℝ (id : E n → E n) x) ξ) d
    rw [fderiv_id]
    unfold Coordinate.dualInv
    rw [ContinuousLinearMap.adjoint_id, show (ContinuousLinearMap.id ℝ (E n)).inverse =
      ContinuousLinearMap.id ℝ (E n) from by apply ContinuousLinearMap.inverse_eq <;> rfl]
    exact hd
  rw [(hM 0 1).2]
  simp only [T,S,shear_inv,Matrix.mul_apply,Fin.sum_univ_two,em]
  simp [shear]
  ring_nf

lemma weightedKernel {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    (f g : Window A) {m : ℝ} {K : BundleKernel B R} {a}
    (hk : ClassicalKernel m K) (ha : Psi.Leading m K a) :
    ClassicalKernel m (trim f g K) ∧
    Psi.Leading m (trim f g K) (fun i z => (f.atChart i z.1 * g.atChart i z.1) • a i z) := by
  have entry (i : A.Index) (u v) := weightedEntry (f.smooth i) (g.smooth i) (hk.2 i u v)
    (L := diagonalKernel (trim f g K) i u v) (by
      intro φ ψ h
      change K.val i i u v (mult (coeffSmooth f g i i) φ) = K.val i i u v ψ
      apply congrArg (K.val i i u v)
      apply TestFunction.ext
      intro z
      erw [mult_eval, h]
      rfl)
  have hc : ClassicalKernel m (trim f g K) :=
    ⟨trimOff f g hk.1, fun i u v => (entry i u v).1⟩
  refine ⟨hc, principalOfValues Change.framePrincipal hc ?_⟩
  intro i x hx ξ hξ u v c
  exact (entry i u v).2 x hx ξ hξ _ ((ha.2 i x hx ξ hξ u v _).mpr rfl) c

def scalarWindow (hM : Closed M) {f : M → ℂ} (hf : ScalarOn M Set.univ f) :
    Window C.atlas where
  val := f ∘ C.base.symm
  smooth i := by
    intro t ht
    exact ((ContMDiffOn.contMDiffAt hf univ_mem).comp t
      (smoothBack C hM i ht)).contDiffAt.contDiffWithinAt

lemma window_eq (hM : Closed M) {f : M → ℂ} (hf : ScalarOn M Set.univ f)
    (i : C.atlas.Index) {x} (hx : C.base x ∈ (C.atlas.chart i).source) :
    (scalarWindow C hM hf).atChart i (C.atlas.chart i (C.base x)) = f x :=
  congrArg f (back_chart C i hx)

theorem cutoff : Specs.IndexGeometry.GEO12.LocalCalculus.cutoff := by
  rintro M hM D T m P σ ⟨C,K,a,hp,hk,ha,hs⟩ f g hf hg
  let F := scalarWindow C hM hf
  let G := scalarWindow C hM hg
  obtain ⟨hc,hl⟩ := weightedKernel F G hk ha
  refine ⟨multiplier T hf, multiplier D hg, fun _ _ => rfl, fun _ _ => rfl,
    ⟨C,trim F G K,_,?_,hc,hl,?_⟩,
    fun s => ⟨multiplier_support T hf _, multiplier_support D hg _⟩⟩
  · intro i j s h u hu v
    have hsub : sectionSupport (multiplier D hg s) ⊆ sectionSupport s := by
      apply closure_mono
      intro x hx e
      apply hx
      change g x • s.val x = 0
      rw [e,smul_zero]
    have e (x) (hx : C.base x ∈ (C.atlas.chart j).source) (b) :
        times G u b (C.atlas.chart j (C.base x)) =
        D.coord (C.center j) x ((multiplier D hg s).val x) b := by
      rw [times_eval, hu x hx]
      change (scalarWindow C hM hg).atChart _ _ * _ = D.coord _ x (g x • s.val x) b
      rw [window_eq C hM hg j hx, map_smul]; rfl
    rw [trimAct, hp i j _ (hsub.trans h) (times G u) e (times F v)]
    apply Finset.sum_congr rfl
    intro b _
    unfold testPairing
    apply integral_congr_ae
    filter_upwards with y
    let x := backPoint C i y
    change T.coord (C.center i) x ((P (multiplier D hg s)).val x) b *
        (f x * v b y) =
      T.coord (C.center i) x (f x • (P (multiplier D hg s)).val x) b * v b y
    rw [map_smul, Pi.smul_apply,smul_eq_mul]
    ring
  · intro i x hx ξ hξ v
    simp only [LinearMap.smul_apply, map_smul, hs i x hx ξ hξ, F, G,
      window_eq C hM hf i hx, window_eq C hM hg i hx, Matrix.toLin'_apply]
    <;> rfl


/-- Once a witness with its symbol can be carried to an arbitrary presentation,
kernel determination supplies the uniqueness clause, even when the two original
witnesses used different presentations. -/
theorem transport_of_symbol_transfer
    (transfer : ∀ {M : Manifold}, Closed M → ∀ {D T : SmoothBundle M ℂ}
      {m : ℝ} {P : Action D T} {σ}, PrincipalSymbol m P σ → ∀ C : Presentation D T,
        ∃ (K : BundleKernel C.src C.dst) (a : BundleCalculus.Field C.atlas T.rank D.rank),
          Acts C K P ∧ ClassicalKernel m K ∧ Psi.Leading m K a ∧ Represents C a σ) :
    Specs.IndexGeometry.GEO12.LocalCalculus.transport := by
  intro M hM D T m P hp C
  obtain ⟨σ,hσ⟩ := principal_exists hM hp
  obtain ⟨K,a,hk,hc,ha,hs⟩ := transfer hM hσ C
  refine ⟨K,a,σ,hk,hc,ha,hs,?_⟩
  intro τ
  constructor
  · intro hτ
    obtain ⟨L,b,hl,_,hb,ht⟩ := transfer hM hτ C
    obtain rfl := kernel_unique C hk hl
    exact unique_fixed C hb ha ht hs
  · intro e
    refine ⟨C,K,a,hk,hc,ha,?_⟩
    intro i x hi ξ hξ v
    rw [e x ξ hξ]
    exact hs i x hi ξ hξ v

end IndexGeometry.GEO12.LocalCalculus

namespace IndexGeometry.GEO12.CalculusRectangles
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
open BundleCalculus BundleCalculus.Extension
open private cutTransport transport_test transport_chain transport pull wt op incl moved back
  base_move dom_of_base move_smooth wt_smooth meetClosed off off_open jac jac_smooth_pair
  subst_pair testInt classical_of_germs diagonalSmooth liftGerm germ_of_classical classicalSub
  frames localK conjugateLocal common_le chartChange from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

variable {n r s : ℕ} {A : SmoothAtlas n} {I J H : Idx A}
  (B : FrameBundle A r) (R : FrameBundle A s)

/-- A local distribution matrix on a possibly non-square chart rectangle. -/
abbrev Entries (A : SmoothAtlas n) (H : Idx A) (s r : ℕ) :=
  Fin s → Fin r → Test A H →L[ℂ] ℂ

def OffSmooth (P : Entries A H s r) : Prop :=
  ∀ a b, ∃ f : Pair n → ℂ, ContDiffOn ℝ ∞ f (off A H) ∧
    ∀ φ : Test A H, tsupport φ ⊆ off A H →
      P a b φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)

variable (ρ : Test A H) (P : Entries A H s r)

def transfer (I : Idx A) (a b c d) := (cutTransport B R I H ρ a b c d).choose

lemma transfer_apply (I : Idx A) (a b c d) (φ : Test A I) (z) :
    transfer B R ρ I a b c d φ z = ρ z * transport B R I H a b c d φ z :=
  (cutTransport B R I H ρ a b c d).choose_spec φ z
lemma transfer_explicit (I : Idx A) (a b c d) (φ : Test A I) (z) :
    transfer B R ρ I a b c d φ z = ρ z * (dom A I H).indicator (fun x => wt B R I H a b c d x * φ (move A I H x)) z := transfer_apply B R ρ I a b c d φ z

def piece (I : Idx A) : Entries A I s r :=
  fun a b => ∑ c, ∑ d, (P c d).comp (transfer B R ρ I a b c d)

lemma piece_apply (I : Idx A) (a b) (φ : Test A I) :
    piece B R ρ P I a b φ = ∑ c, ∑ d, P c d (transfer B R ρ I a b c d φ) := by
  simp only [piece,sum_apply,ContinuousLinearMap.comp_apply]

lemma piece_change (a b) (φ : Test A I) (hφ : tsupport φ ⊆ dom A J I)
    (ψ : Fin s → Fin r → Test A J)
    (he : ∀ c d, ⇑(ψ c d) = transport B R I J a b c d φ) :
    piece B R ρ P I a b φ = ∑ c, ∑ d, piece B R ρ P J c d (ψ c d) := by
  have eq (e f) : transfer B R ρ I a b e f φ =
      ∑ c, ∑ d, transfer B R ρ J c d e f (ψ c d) := by
    apply TestFunction.ext
    intro z
    let ev := FunLike.coeAddMonoidHom (Test A H) (Pair n) ℂ
    change _ = ev (∑ c, ∑ d, transfer B R ρ J c d e f (ψ c d)) z
    simp only [ev,map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,transfer_apply,
      transport_chain B R a b e f φ hφ ψ he,Finset.mul_sum]
  rw [piece_apply]
  simp only [piece_apply,eq,map_sum]
  let G := fun (p q : Fin s × Fin r) =>
    P p.1 p.2 (transfer B R ρ J q.1 q.2 p.1 p.2 (ψ q.1 q.2))
  simpa only [Fintype.sum_prod_type,G] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := G))

lemma transfer_support (a b c d) (φ : Test A I) :
    tsupport (transfer B R ρ I a b c d φ) ⊆ tsupport ρ ∩ base A H ⁻¹' (base A I '' tsupport φ) := by
  have hc := φ.hasCompactSupport.image_of_continuousOn
    ((unchartContinuous A I.1 I.2).mono φ.tsupport_subset)
  apply closure_minimal _ (meetClosed (J := H) (isClosed_tsupport ρ) ρ.tsupport_subset hc.isClosed)
  intro z hz
  change transfer B R ρ I a b c d φ z ≠ 0 at hz
  rw [transfer_apply,transport,pull] at hz
  by_cases h : z ∈ dom A I H
  · rw [indicator_of_mem h] at hz
    exact ⟨subset_tsupport ρ (left_ne_zero_of_mul hz),_,subset_tsupport φ
      (right_ne_zero_of_mul (right_ne_zero_of_mul hz)),base_move h⟩
  · simp [h] at hz



def pushDensity (I : Idx A) (a : Fin s) (b : Fin r) (c : Fin s) (d : Fin r) (f : Pair n → ℂ) : Pair n → ℂ :=
  (dom A H I).indicator fun x =>
    let y := move A H I x
    jac A H I x • (f y * (ρ y * wt B R I H a b c d y))

lemma density_pair (I : Idx A) (a b c d) (f : Pair n → ℂ) (φ : Test A I) :
    (∫ z, f z * transfer B R ρ I a b c d φ z ∂(euclideanVolume n).prod (euclideanVolume n)) =
      ∫ z, pushDensity B R ρ I a b c d f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
  unfold euclideanVolume
  have hz (z) (h : z ∉ dom A I H) : f z * transfer B R ρ I a b c d φ z = 0 := by
    rw [transfer_explicit,indicator_of_notMem h,mul_zero,mul_zero]
  have hw (w) (h : w ∉ dom A H I) : pushDensity B R ρ I a b c d f w * φ w = 0 := by
    rw [pushDensity,indicator_of_notMem h,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,subst_pair,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hw]
  apply setIntegral_congr_fun (op _ _ _).measurableSet
  intro x hx
  dsimp only
  rw [pushDensity,indicator_of_mem hx,transfer_explicit,indicator_of_mem (moved hx),back hx]
  simp only [Complex.real_smul]
  ring

lemma density_smooth (I : Idx A) (a b c d) {f : Pair n → ℂ} (hf : ContDiffOn ℝ ∞ f (off A H)) :
    ContDiffOn ℝ ∞ (pushDensity B R ρ I a b c d f) (off A I) := by
  intro x hx
  by_cases h : x ∈ dom A H I
  · have nh := (op _ _ _).mem_nhds h
    have hy : move A H I x ∈ off A H := by
      refine ⟨incl A I H (moved h),?_⟩
      rw [base_move h]
      exact hx.2
    have hm := (move_smooth A H I).contDiffAt nh
    have hf' := hf.contDiffAt ((off_open A H).mem_nhds hy)
    have hw := (wt_smooth B R I H a b c d).contDiffAt ((op _ _ _).mem_nhds (moved h))
    have hd := ((jac_smooth_pair A H I).contDiffAt nh).smul
      ((hf'.mul (ρ.contDiff.contDiffAt.mul hw)).comp x hm)
    exact (hd.congr_of_eventuallyEq (eventually_of_mem nh fun _ h' =>
      indicator_of_mem h' _)).contDiffWithinAt
  · have hc := ρ.hasCompactSupport.image_of_continuousOn
      ((unchartContinuous A H.1 H.2).mono ρ.tsupport_subset)
    have hn : base A I x ∉ base A H '' tsupport ρ := by
      rintro ⟨z,hz,e⟩
      exact h (dom_of_base hx.1 (ρ.tsupport_subset hz) e)
    have cn := (unchartContinuous A I.1 I.2).continuousAt ((box A I).isOpen.mem_nhds hx.1)
    apply ContDiffAt.contDiffWithinAt
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cn.eventually (hc.isClosed.isOpen_compl.eventually_mem hn)] with y hy
    by_cases h' : y ∈ dom A H I
    · have hz : move A H I y ∉ tsupport ρ := fun he => hy ⟨_,he,base_move h'⟩
      simp [pushDensity,h',image_eq_zero_of_notMem_tsupport hz]
    · exact indicator_of_notMem h' _

lemma piece_smooth (hp : OffSmooth (H := H) P) (I : Idx A) :
    OffSmooth (H := I) (piece B R ρ P I) := by
  intro a b
  choose f hf he using hp
  let g := fun c d => pushDensity B R ρ I a b c d (f c d)
  have hg (c d) : ContDiffOn ℝ ∞ (g c d) (off A I) := density_smooth B R ρ I a b c d (hf c d)
  refine ⟨fun z => ∑ c, ∑ d, g c d z,
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => hg c d,?_⟩
  intro φ hs
  rw [piece_apply]
  have hi (c d) := testInt (off_open A I) (hg c d).continuousOn φ hs
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hi c d))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => hi c d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [he c d _ ?_]
  · exact density_pair B R ρ I a b c d _ φ
  · intro z hz
    obtain ⟨hr,w,hw,ew⟩ := transfer_support B R ρ a b c d φ hz
    refine ⟨ρ.tsupport_subset hr,?_⟩
    change base A I w = base A H z at ew
    rw [← ew]
    exact (hs hw).2

variable {ι : Type} [Fintype ι] (idx : ι → Idx A)
    (χ : (k : ι) → Test A (idx k)) (L : (k : ι) → Entries A (idx k) s r)

def assemble : BundleKernel B R where
  val i j a b := ∑ k, piece B R (χ k) (L k) (i,j) a b
  glue := by
    intro i j l t a b φ hφ
    choose ψ he using fun c d => transport_test B R (I := (i,j)) (J := (l,t)) a b c d φ hφ
    refine ⟨ψ,?_,?_⟩
    · intro c d
      rw [he,transport,pull]
      apply indicator_congr
      intro z hz
      simp only [wt,move]
      rw [mul_right_comm]
      rfl
    · simp only [sum_apply]
      simp_rw [piece_change B R (I := (i,j)) (J := (l,t)) _ _ a b φ hφ ψ he]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma assemble_off (hL : ∀ k, OffSmooth (H := idx k) (L k)) :
    BundleSmoothOffDiagonal (assemble B R idx χ L) := by
  intro i j a b
  choose f hf he using fun k => piece_smooth B R (χ k) (L k) (hL k) (i,j) a b
  refine ⟨fun z => ∑ k, f k z, ContDiffOn.sum fun k _ => hf k,?_⟩
  intro φ hs
  change (∑ k, piece B R (χ k) (L k) (i,j) a b) φ = _
  simp only [sum_apply,Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => testInt (off_open A (i,j)) (hf k).continuousOn φ hs)]
  exact Finset.sum_congr rfl fun k _ => he k φ hs

open _root_.JointExpansions.AN19.MicrolocalInverse.LocalProduct hiding pull

def localize (I H : Idx A) (f : TestSpace (patch A H.1)) (g : TestSpace (patch A H.2)) :=
  mult (coeffSmooth (window (A := A) (p := H.1) f) (window (p := H.2) g) I.1 I.2)

lemma localize_apply (I H : Idx A) (f : TestSpace (patch A H.1)) (g : TestSpace (patch A H.2))
    (φ : Test A I) (z) :
    localize I H f g φ z =
      liftCut A H.1 f (base A I z).1 * liftCut A H.2 g (base A I z).2 * φ z :=
  mult_eval _ _ _

lemma lifted_mem (i : A.Index) (f : TestSpace (patch A i)) {x}
    (h : liftCut A i f x ≠ 0) : x ∈ (A.chart i).symm '' tsupport f := by
  by_cases hx : x ∈ (A.chart i).source
  · rw [liftCut,indicator_of_mem hx] at h
    exact ⟨_,subset_tsupport _ h,(A.chart i).left_inv hx⟩
  · exact (h (indicator_of_notMem hx _)).elim

lemma localize_support (I H : Idx A) (f : TestSpace (patch A H.1)) (g : TestSpace (patch A H.2))
    (φ : Test A I) : tsupport (localize I H f g φ) ⊆ dom A H I := by
  have hc (i : A.Index) (v : TestSpace (patch A i)) :
      IsCompact ((A.chart i).symm '' tsupport v) :=
    v.hasCompactSupport.image_of_continuousOn ((A.chart i).continuousOn_symm.mono v.tsupport_subset)
  have hcl := meetClosed (J := I) (isClosed_tsupport φ) φ.tsupport_subset
    ((hc H.1 f).prod (hc H.2 g)).isClosed
  refine (closure_minimal ?_ hcl).trans ?_
  · intro z hz
    change localize I H f g φ z ≠ 0 at hz
    rw [localize_apply] at hz
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hz),
      lifted_mem _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
      lifted_mem _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))⟩
  · rintro z ⟨hz,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact dom_of_base (φ.tsupport_subset hz)
      (show (x,y) ∈ box A H from ⟨f.tsupport_subset hx,g.tsupport_subset hy⟩) (Prod.ext ex ey)

lemma localize_transfer (I H : Idx A) (f : TestSpace (patch A H.1)) (g : TestSpace (patch A H.2))
    (φ : Test A I) (a b c d) :
    ⇑(transfer B R (H := H) (productTest f g) I a b c d φ) =
      transport B R I H a b c d (localize I H f g φ) := by
  funext z
  rw [transfer_apply,transport,transport,pull,pull]
  by_cases hz : z ∈ dom A I H
  · rw [indicator_of_mem hz,indicator_of_mem hz,localize_apply,base_move hz]
    have ev (i : A.Index) (u : TestSpace (patch A i)) (t) (ht : t ∈ patch A i) :
        liftCut A i u ((A.chart i).symm t) = u t := by
      rw [liftCut,indicator_of_mem ((A.chart i).map_target ht),(A.chart i).right_inv ht]
    rw [show liftCut A H.1 f (base A H z).1 = f z.1 from ev _ _ _ hz.1.1,
        show liftCut A H.2 g (base A H z).2 = g z.2 from ev _ _ _ hz.2.1]
    change f z.1 * g z.2 * (_ * _) = _
    ring
  · simp [hz]

variable {α : Type} (e : α → A.Index)

lemma classical_cover {K : BundleKernel B R} {m : ℝ}
    (ho : BundleSmoothOffDiagonal K)
    (cover : ∀ x : A.Base, ∃ i, x ∈ (A.chart (e i)).source)
    (hc : ∀ i a b, IsClassicalPsi m (K.val (e i) (e i) a b)) :
    IsClassicalBundlePsi m K := by
  refine ⟨ho, fun j u v => classical_of_germs (diagonalSmooth ho j u v) ?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := cover ((A.chart j).symm x)
  let i := e k
  have ht : x ∈ overlap A i j := ⟨hx,hk⟩
  have old : EntrywiseKernel (IsClassicalPsi m) (localK K j i) :=
    fun a b => classicalSub (common_le A j i) (hc k a b)
  have new := (Change.conjugation (chartChange A i j) (frames R i j) (frames B i j)
    false m _ (fun a b => (old a b).1)).2 _ (conjugateLocal K i j)
  exact ⟨0,liftGerm (common_le A i j)
    (germ_of_classical (new.2.2.1 old u v) ht (fun h0 => (h0 rfl).elim))⟩

def Compatible (Q : ∀ i j, Entries A (e i,e j) s r) : Prop :=
  ∀ i j k l a b (φ : Test A (e i,e j)),
    tsupport φ ⊆ dom A (e k,e l) (e i,e j) →
    ∀ ψ : Fin s → Fin r → Test A (e k,e l),
      (∀ c d, ⇑(ψ c d) = transport B R (e i,e j) (e k,e l) a b c d φ) →
      Q i j a b φ = ∑ c, ∑ d, Q k l c d (ψ c d)

lemma extend {m : ℝ} (Q : ∀ i j, Entries A (e i,e j) s r)
    (cover : ∀ x : A.Base, ∃ i, x ∈ (A.chart (e i)).source)
    (hg : Compatible B R e Q)
    (ho : ∀ i j, OffSmooth (H := (e i,e j)) (Q i j))
    (hc : ∀ i a b, IsClassicalPsi m (Q i i a b))
    {N : ℕ} (p : Fin N → α) (f : ∀ k, TestSpace (patch A (e (p k))))
    (h : ∀ x : A.Base, ∑ k, liftCut A (e (p k)) (f k) x = 1) :
    ∃ K : BundleKernel B R, IsClassicalBundlePsi m K ∧ ∀ i j, K.val (e i) (e j) = Q i j := by
  let d : Fin N × Fin N → Idx A := fun k => (e (p k.1),e (p k.2))
  let w : ∀ k, Test A (d k) := fun k => productTest (f k.1) (f k.2)
  let L : ∀ k, Entries A (d k) s r := fun k => Q (p k.1) (p k.2)
  let K := assemble B R d w L
  have recov (i j) : K.val (e i) (e j) = Q i j := by
    funext a b
    apply ContinuousLinearMap.ext
    intro φ
    let I : Idx A := (e i,e j)
    let ψ := fun k => localize I (d k) (f k.1) (f k.2) φ
    have eq (k) : piece B R (w k) (L k) I a b φ = Q i j a b (ψ k) := by
      rw [piece_apply]
      exact (hg i j (p k.1) (p k.2) a b (ψ k)
        (localize_support I (d k) _ _ φ) _ (localize_transfer B R I (d k) _ _ φ a b)).symm
    have total : ∑ k, ψ k = φ := by
      apply TestFunction.ext
      intro z
      change (FunLike.coeAddMonoidHom (Test A I) (Pair n) ℂ (∑ k, ψ k)) z = _
      simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,ψ,localize_apply,
        Fintype.sum_prod_type,d,← Finset.sum_mul,← Finset.mul_sum,h,one_mul,mul_one]
    change (∑ k, piece B R (w k) (L k) I a b) φ = _
    rw [sum_apply]
    exact (Finset.sum_congr rfl (fun k _ => eq k)).trans
      ((map_sum (Q i j a b) ψ Finset.univ).symm.trans (congrArg _ total))
  refine ⟨K, classical_cover B R e (assemble_off B R d w L fun k => ho _ _) cover ?_,recov⟩
  intro i a b
  rw [recov]
  exact hc i a b

end IndexGeometry.GEO12.CalculusRectangles


namespace IndexGeometry.GEO12.LocalCalculus
open Psi SymbolRules TopologicalSpace Filter Set
variable {M : Manifold} {D T : SmoothBundle M ℂ}

structure View (D T : SmoothBundle M ℂ) where
  center : M
  chart : OpenPartialHomeomorph M (E M.dim)
  domain : ∀ x ∈ chart.source, x ∈ operatorPatch D T center
  eq : ∀ x ∈ chart.source, ∀ l, chart x l = extChartAt M.model center x l
  inverse : ∀ t ∈ chart.target, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ chart.symm t

def view (C : Presentation D T) (hM : Closed M) (i : C.atlas.Index) : View D T where
  center := C.center i
  chart := {
    toFun := fun x => C.atlas.chart i (C.base x)
    invFun := backPoint C i
    source := C.base ⁻¹' (C.atlas.chart i).source
    target := (C.atlas.chart i).target
    map_source' := fun _ h => (C.atlas.chart i).map_source h
    map_target' := fun _ h => back_mem C i h
    left_inv' := fun _ h => back_chart C i h
    right_inv' := fun _ h => chart_back C i h
    open_source := (C.atlas.chart i).open_source.preimage C.base.continuous
    open_target := (C.atlas.chart i).open_target
    continuousOn_toFun := (C.atlas.chart i).continuousOn.comp C.base.continuous.continuousOn
      (fun _ h => h)
    continuousOn_invFun := C.base.symm.continuous.comp_continuousOn
      (C.atlas.chart i).continuousOn_symm }
  domain := C.domain i
  eq := C.coordinates i
  inverse := fun _ ht => smoothBack C hM i ht

lemma View.forward (v : View D T) {x} (hx : x ∈ v.chart.source) :
    ContMDiffAt M.model 𝓘(ℝ, E M.dim) ∞ v.chart x := by
  apply ((lp M).contDiff.contMDiff.contMDiffAt.comp x
    (chartSmooth (v.domain x hx).1.1)).congr_of_eventuallyEq
  filter_upwards [v.chart.open_source.mem_nhds hx] with y hy
  ext l
  exact v.eq y hy l

variable {ι : Type} (hM : Closed M) (v : ι → View D T)
  (cov : ∀ x : M, ∃ i, x ∈ (v i).chart.source)

def gridAtlas : SmoothAtlas M.dim where
  Base := M
  paracompact := by let _ := hM.1; infer_instance
  Index := ι
  chart i := (v i).chart
  cover := cov
  smooth i j := by
    intro t ht
    exact (((v i).forward ht.2).comp t ((v j).inverse t ht.1)).contDiffAt.contDiffWithinAt


def gridFrame (B : SmoothBundle M ℂ)
    (hb : ∀ i x, x ∈ (v i).chart.source → x ∈ B.patch (v i).center) :
    FrameBundle (gridAtlas hM v cov) B.rank where
  S i j t := change B (v i).center (v j).center ((v j).chart.symm t)
  unit i t _ := by
    ext a b : 1
    simp only [change, LinearEquiv.apply_symm_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst a; simp
    · simp [h]
  cocycle i j k t hj _ := by
    change change B _ _ ((v j).chart.symm ((v j).chart ((v k).chart.symm t))) * _ = _
    erw [(v j).chart.left_inv hj.2]
    exact change_comp B _ _ _ _
  smooth i j a b := by
    intro t ht
    have hx := hb i _ ht.2
    have hy := hb j _ ((v j).chart.map_target ht.1)
    have hf := (B.transition (v i).center (v j).center (Pi.single b 1) a).contMDiffAt
      (((B.opened _).inter (B.opened _)).mem_nhds ⟨hx, hy⟩)
    exact ((RCLike.map ℂ ℂ).contDiff.contDiffAt.comp t
      (hf.comp t ((v j).inverse t ht.1)).contDiffAt).contDiffWithinAt

def grid : Presentation D T where
  atlas := gridAtlas hM v cov
  base := Homeomorph.refl M
  center i := (v i).center
  domain i := (v i).domain
  coordinates i := (v i).eq
  src := gridFrame hM v cov D fun i x h => ((v i).domain x h).1.2
  dst := gridFrame hM v cov T fun i x h => ((v i).domain x h).2
  src_change i j x _ hx u := by
    change Matrix.toLin' (change D _ _ ((v j).chart.symm ((v j).chart x))) _ = _
    erw [(v j).chart.left_inv hx,changeCoord]
    rfl
  dst_change i j x _ hx u := by
    change Matrix.toLin' (change T _ _ ((v j).chart.symm ((v j).chart x))) _ = _
    erw [(v j).chart.left_inv hx,changeCoord]
    rfl

open CalculusRectangles
open private transport pull wt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
open BundleCalculus.Extension

def Witness (C : Presentation D T) (m : ℝ) (P : Action D T) (σ : Symbol D T) :=
  ∃ (K : BundleKernel C.src C.dst) (a : BundleCalculus.Field C.atlas T.rank D.rank),
    Acts C K P ∧ ClassicalKernel m K ∧ Leading m K a ∧ Represents C a σ

variable {α : Type} (e : α → ι) (ce : ∀ x : M, ∃ i, x ∈ (v (e i)).chart.source)

def restrictGrid (K : BundleKernel (grid hM v cov).src (grid hM v cov).dst) :
    BundleKernel (grid hM (v ∘ e) ce).src (grid hM (v ∘ e) ce).dst where
  val i j := K.val (e i) (e j)
  glue i j k l := K.glue (e i) (e j) (e k) (e l)

lemma restrictClassical {m : ℝ} {K : BundleKernel (grid hM v cov).src (grid hM v cov).dst}
    (hk : ClassicalKernel m K) : ClassicalKernel m (restrictGrid hM v cov e ce K) :=
  ⟨fun i j => hk.1 (e i) (e j), fun i => hk.2 (e i)⟩

lemma restrictActs {K : BundleKernel (grid hM v cov).src (grid hM v cov).dst} {P : Action D T}
    (hp : Acts (grid hM v cov) K P) :
    Acts (grid hM (v ∘ e) ce) (restrictGrid hM v cov e ce K) P :=
  fun i j => hp (e i) (e j)

open private principalOfValues from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma restrictWitness {m : ℝ} {P : Action D T} {σ : Symbol D T}
    (h : Witness (grid hM v cov) m P σ) : Witness (grid hM (v ∘ e) ce) m P σ := by
  obtain ⟨K,a,hp,hk,ha,hs⟩ := h
  have hc := restrictClassical hM v cov e ce hk
  exact ⟨_, fun i => a (e i), restrictActs hM v cov e ce hp, hc,
    principalOfValues Change.framePrincipal hc (fun i => ha.2 (e i)), fun i => hs (e i)⟩

lemma extendGrid {m : ℝ} {K : BundleKernel (grid hM (v ∘ e) ce).src (grid hM (v ∘ e) ce).dst}
    (hk : ClassicalKernel m K) :
    ∃ L : BundleKernel (grid hM v cov).src (grid hM v cov).dst,
      ClassicalKernel m L ∧ restrictGrid hM v cov e ce L = K := by
  let A := (grid hM v cov).atlas
  let C := grid hM (v ∘ e) ce
  let _ := hM.1
  let _ : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨cut⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨N,p,hp⟩ := BundleProductKernel.finite_unity cut isCompact_univ
  have hg : Compatible (grid hM v cov).src (grid hM v cov).dst e K.val := by
    intro i j k l a b φ hφ ψ he
    obtain ⟨ψ',he',eq⟩ := K.glue i j k l a b φ hφ
    refine eq.trans ?_
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    apply congrArg (K.val k l c d)
    apply TestFunction.ext
    intro z
    erw [congrFun (he' c d) z, congrFun (he c d) z, transport, pull]
    by_cases hz : z ∈ dom A (e i,e j) (e k,e l)
    · erw [indicator_of_mem hz, indicator_of_mem hz]
      unfold wt move
      rw [mul_right_comm]
      rfl
    · erw [indicator_of_notMem hz,indicator_of_notMem hz]
  obtain ⟨L,hL,eq⟩ := CalculusRectangles.extend (grid hM v cov).src (grid hM v cov).dst
    e K.val ce hg (fun i j => hk.1 i j) hk.2 (fun k => cut.idx (p k))
    (fun k => cut.outCut (p k)) (fun x => hp x (Set.mem_univ x))
  refine ⟨L,hL,?_⟩
  have ev : (restrictGrid hM v cov e ce L).val = K.val := funext fun i => funext (eq i)
  generalize restrictGrid hM v cov e ce L = N at *
  cases N
  cases K
  congr

lemma extendWitness {m : ℝ} {P : Action D T} {σ : Symbol D T}
    (h : Witness (grid hM (v ∘ e) ce) m P σ) : Witness (grid hM v cov) m P σ := by
  obtain ⟨K,a,hp,hk,ha,hs⟩ := h
  obtain ⟨L,hl,rfl⟩ := extendGrid hM v cov e ce hk
  obtain ⟨Q,hq,_⟩ := action hM (grid hM v cov) hl
  obtain rfl := action_unique _ hM hp (restrictActs hM v cov e ce hq)
  obtain ⟨b,τ,hb,ht⟩ := intrinsic (grid hM v cov) hM hl
  have hc := restrictClassical hM v cov e ce hl
  have hb' : Leading m (restrictGrid hM v cov e ce L) (fun i => b (e i)) :=
    principalOfValues Change.framePrincipal hc (fun i => hb.2 (e i))
  have he := unique_fixed (grid hM (v ∘ e) ce) ha hb' hs (σ := σ) (τ := τ)
    (fun i => ht (e i))
  refine ⟨L,b,hq,hl,hb,?_⟩
  intro i x hi ξ hξ u
  rw [he x ξ hξ]
  exact ht i x hi ξ hξ u

variable (C : Presentation D T)

def normalized := grid hM (view C hM) (fun x => C.atlas.cover (C.base x))

lemma norm_overlap (i j : C.atlas.Index) :
    overlap (normalized hM C).atlas i j = overlap C.atlas i j := by
  ext t
  change (_ ∧ C.base (C.base.symm ((C.atlas.chart j).symm t)) ∈ (C.atlas.chart i).source) ↔ _
  rw [Homeomorph.apply_symm_apply]
  rfl

lemma norm_transition (i j : C.atlas.Index) :
    transition (normalized hM C).atlas i j = transition C.atlas i j := by
  funext t
  change C.atlas.chart i (C.base (C.base.symm ((C.atlas.chart j).symm t))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

lemma norm_frames (i j : C.atlas.Index) {t} (ht : t ∈ overlap C.atlas i j) :
    (normalized hM C).src.S i j t = C.src.S i j t ∧
    (normalized hM C).dst.S i j t = C.dst.S i j t := by
  let x := backPoint C j t
  have hj := back_mem C j ht.1
  have hi : C.base x ∈ (C.atlas.chart i).source := by
    rw [show C.base x = _ from C.base.apply_symm_apply _]
    exact ht.2
  have e : C.atlas.chart j (C.base x) = t := chart_back C j ht.1
  constructor
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := (D.coord (C.center j) x).surjective w
    have h := C.src_change i j x hi hj u
    rw [e] at h
    exact (changeCoord D _ _ _ _).trans h.symm
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := (T.coord (C.center j) x).surjective w
    have h := C.dst_change i j x hi hj u
    rw [e] at h
    exact (changeCoord T _ _ _ _).trans h.symm


def testFormula (i j k l : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (φ : RectangleTest (patch C.atlas i) (patch C.atlas j)) (c : Fin T.rank) (d : Fin D.rank) :=
  (overlap C.atlas i k ×ˢ overlap C.atlas j l).indicator (fun z =>
    C.dst.S i k z.1 a c * C.src.S l j (transition C.atlas j l z.2) d b *
    φ (transition C.atlas i k z.1, transition C.atlas j l z.2) *
    (absJacobian (transition C.atlas i k) z.1 : ℂ))

lemma norm_formula (i j k l : C.atlas.Index) (a b)
    (φ : RectangleTest (patch C.atlas i) (patch C.atlas j)) (c d) :
    testFormula (normalized hM C) i j k l a b φ c d = testFormula C i j k l a b φ c d := by
  unfold testFormula
  erw [norm_overlap hM C i k, norm_overlap hM C j l, norm_transition hM C i k,
    norm_transition hM C j l]
  apply Set.indicator_congr
  intro z hz
  have hl : transition C.atlas j l z.2 ∈ overlap C.atlas l j := by
    refine ⟨(C.atlas.chart j).map_source hz.2.2,?_⟩
    change (C.atlas.chart j).symm (C.atlas.chart j ((C.atlas.chart l).symm z.2)) ∈
      (C.atlas.chart l).source
    rw [(C.atlas.chart j).left_inv hz.2.2]
    exact (C.atlas.chart l).map_target hz.2.1
  dsimp only
  erw [(norm_frames hM C i k hz.1).2,(norm_frames hM C l j hl).1]
  rfl

def normalizeKernel (K : BundleKernel C.src C.dst) :
    BundleKernel (normalized hM C).src (normalized hM C).dst where
  val := K.val
  glue := by
    intro i j k l a b φ hφ
    erw [norm_overlap hM C k i, norm_overlap hM C l j] at hφ
    obtain ⟨ψ,hψ,he⟩ := K.glue i j k l a b φ hφ
    exact ⟨ψ,fun c d => (hψ c d).trans (norm_formula hM C i j k l a b φ c d).symm,he⟩

def restoreKernel (K : BundleKernel (normalized hM C).src (normalized hM C).dst) :
    BundleKernel C.src C.dst where
  val := K.val
  glue := by
    intro i j k l a b φ hφ
    rw [← norm_overlap hM C k i, ← norm_overlap hM C l j] at hφ
    obtain ⟨ψ,hψ,he⟩ := K.glue i j k l a b φ hφ
    exact ⟨ψ,fun c d => (hψ c d).trans (norm_formula hM C i j k l a b φ c d),he⟩

lemma norm_off (i j : C.atlas.Index) (z : E M.dim × E M.dim) :
    (backPoint C i z.1 ≠ backPoint C j z.2) ↔
    ((C.atlas.chart i).symm z.1 ≠ (C.atlas.chart j).symm z.2) :=
  not_congr C.base.symm.injective.eq_iff

set_option maxHeartbeats 800000 in
lemma norm_witness {m : ℝ} {P : Action D T} {σ : Symbol D T} :
    Witness (normalized hM C) m P σ ↔ Witness C m P σ := by
  constructor
  · rintro ⟨K,a,hp,hk,ha,hs⟩
    have hc : ClassicalKernel m (restoreKernel hM C K) := by
      refine ⟨?_,hk.2⟩
      intro i j b d
      obtain ⟨f,hf,he⟩ := hk.1 i j b d
      exact ⟨f,hf.mono (fun z hz => ⟨hz.1,(norm_off C i j z).mpr hz.2⟩),
        fun φ hφ => he φ (fun z hz => ⟨(hφ hz).1,(norm_off C i j z).mpr (hφ hz).2⟩)⟩
    exact ⟨restoreKernel hM C K,a,hp,hc,principalOfValues Change.framePrincipal hc ha.2,hs⟩
  · rintro ⟨K,a,hp,hk,ha,hs⟩
    have hc : ClassicalKernel m (normalizeKernel hM C K) := by
      refine ⟨?_,hk.2⟩
      intro i j b d
      obtain ⟨f,hf,he⟩ := hk.1 i j b d
      exact ⟨f,hf.mono (fun z hz => ⟨hz.1,(norm_off C i j z).mp hz.2⟩),
        fun φ hφ => he φ (fun z hz => ⟨(hφ hz).1,(norm_off C i j z).mp (hφ hz).2⟩)⟩
    exact ⟨normalizeKernel hM C K,a,hp,hc,principalOfValues Change.framePrincipal hc ha.2,hs⟩

theorem transport : Specs.IndexGeometry.GEO12.LocalCalculus.transport := by
  apply transport_of_symbol_transfer
  rintro M hM D T m P σ ⟨F,K,a,hp,hk,ha,hs⟩ C
  let v := Sum.elim (view F hM) (view C hM)
  have cov (x : M) : ∃ i, x ∈ (v i).chart.source := by
    obtain ⟨i,h⟩ := F.atlas.cover (F.base x)
    exact ⟨Sum.inl i,h⟩
  have hf : Witness (normalized hM F) m P σ :=
    (norm_witness hM F).mpr ⟨K,a,hp,hk,ha,hs⟩
  have hw := extendWitness hM v cov Sum.inl (fun x => F.atlas.cover (F.base x)) hf
  exact (norm_witness hM C).mp
    (restrictWitness hM v cov Sum.inr (fun x => C.atlas.cover (C.base x)) hw)

theorem ellipticity : Specs.IndexGeometry.GEO12.LocalCalculus.ellipticity :=
  ellipticity_of_transport transport

theorem composition : Specs.IndexGeometry.GEO12.LocalCalculus.composition :=
  composition_of_transport transport

theorem remainder : Specs.IndexGeometry.GEO12.LocalCalculus.remainder :=
  remainder_of_transport transport

end IndexGeometry.GEO12.LocalCalculus


namespace IndexGeometry.GEO12.LocalCalculus.Differential
open Psi SymbolRules TopologicalSpace MeasureTheory Set Filter Topology
open private transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open private cutSymbol symbolCutoffExists from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
open private wordFourier invert from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_05

variable {n : ℕ} {U : Opens (E n)} {d : ℕ}

lemma smoothHomogeneous {a : Sym n} {m : ℝ} (h : HomogeneousOn U m a)
    (hs : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ Set.univ)) : IsSymbol U m a := by
  obtain ⟨χ,hχ⟩ := symbolCutoffExists n
  obtain ⟨R,hR⟩ := hχ.2.2
  have hc := cutSymbol (U := U) (m := m) (a := a)
    ⟨h,hs.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))⟩ hχ
  exact transfer U.isOpen hs hc.2.2 R (fun z hz => by rw [hR _ hz,one_mul])

lemma finiteExpansion (A : ℕ → Sym n)
    (hh : ∀ k ≤ d, HomogeneousOn U (k : ℝ) (A k))
    (hs : ∀ k ≤ d, ContDiffOn ℝ ∞ (A k) ((U : Set _) ×ˢ Set.univ)) :
    PrincipalHomogeneous U d (∑ k ∈ Finset.range (d+1), A k) (A d) := by
  obtain ⟨χ,hχ⟩ := symbolCutoffExists n
  let b : ℕ → Sym n := fun j => if j ≤ d then A (d-j) else 0
  have hb (j : ℕ) : HomogeneousOn U ((d:ℝ)-j) (b j) ∧
      ContDiffOn ℝ ∞ (b j) ((U : Set _) ×ˢ Set.univ) := by
    by_cases hj : j ≤ d
    · rw [show b j = A (d-j) from if_pos hj, ← Nat.cast_sub hj]
      exact ⟨hh _ (Nat.sub_le _ _),hs _ (Nat.sub_le _ _)⟩
    · rw [show b j = 0 from if_neg hj]
      exact ⟨fun _ _ _ _ _ _ => by simp,contDiffOn_const⟩
  have ht : (∑ k ∈ Finset.range (d+1), A k) = ∑ j ∈ Finset.range (d+1), b j := by
    rw [← Finset.sum_range_reflect A (d+1)]
    exact Finset.sum_congr rfl fun j hj => by
      simp [b,Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
  rw [ht]
  have sym (N : ℕ) : IsSymbol U ((d:ℝ)-N)
      (∑ j ∈ Finset.Ico N (d+1), b j) := by
    apply Composition.symbol_sum
    intro j hj
    apply Composition.lower_order (smoothHomogeneous (hb j).1 (hb j).2)
    exact sub_le_sub_left (by exact_mod_cast (Finset.mem_Ico.mp hj).1) _
  have ha : IsSymbol U (d:ℝ) (∑ j ∈ Finset.range (d+1), b j) := by
    simpa [Nat.Ico_zero_eq_range] using sym 0
  refine ⟨χ,b,⟨ha,hχ,fun j => ⟨(hb j).1,(hb j).2.mono (fun _ hx => ⟨hx.1,trivial⟩)⟩,?_⟩,
    fun _ _ _ _ => by simp [b]⟩
  intro N _
  obtain ⟨R,hR⟩ := hχ.2.2
  have sm : ContDiffOn ℝ ∞ (remainderSym (∑ j ∈ Finset.range (d+1), b j) χ b N)
      ((U : Set _) ×ˢ Set.univ) :=
    ha.2.1.sub (ContDiffOn.sum fun j _ =>
      (hχ.1.comp contDiff_snd).contDiffOn.mul (hb j).2)
  apply transfer U.isOpen sm (sym N).2.2 R
  intro z hz
  simp only [remainderSym,hR _ hz,one_mul,Finset.sum_apply]
  by_cases hn : N ≤ d+1
  · rw [← Finset.sum_range_add_sum_Ico (fun j => b j z) hn, add_sub_cancel_left]
  · rw [← Finset.sum_range_add_sum_Ico (fun j => b j z) (le_of_not_ge hn),
      Finset.Ico_eq_empty_of_le (le_of_not_ge hn), Finset.sum_empty]
    rw [Finset.sum_eq_zero (s := Finset.Ico (d+1) N) (fun j hj => by
      simp [b,show ¬ j ≤ d from by have := (Finset.mem_Ico.mp hj).1; omega])]
    simp


abbrev Coeffs (n : ℕ) := (k : ℕ) → (Fin k → Fin n) → E n → ℂ

def layer (c : Coeffs n) (k : ℕ) : Sym n :=
  fun z => ∑ w : Fin k → Fin n, (c k w z.1 * Complex.I ^ k) * ∏ j, (z.2 (w j) : ℂ)

lemma layer_homogeneous (c : Coeffs n) (k : ℕ) : HomogeneousOn U k (layer c k) := by
  intro x _ ξ _ r _
  simp only [layer, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,Real.rpow_natCast,Complex.real_smul,
    Complex.ofReal_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def word {k : ℕ} (w : Fin k → Fin n) (u : TestSpace U) :=
  (List.ofFn w).foldr JointExpansions.AN19.D ⇑u

open KernelLimit

lemma evalPoly (c : Coeffs n) (d : ℕ) (u : TestSpace U) (x : E n) :
    Op (∑ k ∈ Finset.range (d+1), layer c k) u x =
      ∑ k ∈ Finset.range (d+1), ∑ w : Fin k → Fin n,
        c k w x * (Complex.I ^ k * word w u x) := by
  have hi (k : ℕ) (w : Fin k → Fin n) := invert (word w u)
    (wordFourier u (List.ofFn w)).1 (wordFourier u (List.ofFn w)).2.1 x
  let F := fun k (w : Fin k → Fin n) ξ =>
    (c k w x * Complex.I ^ k) * (wave x ξ * JointExpansions.AN19.fourier (word w u) ξ)
  have he (ξ) : wave x ξ * ((∑ k ∈ Finset.range (d+1), layer c k) (x,ξ) * JointExpansions.AN19.fourier u ξ) =
      ∑ k ∈ Finset.range (d+1), ∑ w : Fin k → Fin n, F k w ξ := by
    simp only [Finset.sum_apply,layer,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro w _
    unfold F word
    rw [(wordFourier u (List.ofFn w)).2.2,List.map_ofFn,Fin.prod_ofFn]
    simp only [Function.comp_apply]
    ring
  change coeff n * (∫ ξ, wave x ξ * ((∑ k ∈ Finset.range (d+1), layer c k) (x,ξ) * JointExpansions.AN19.fourier u ξ)) = _
  simp_rw [he]
  have hg (k w) : Integrable (F k w) := (hi k w).2.const_mul _
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun w _ => hg k w)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun w _ => hg k w),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  unfold F
  rw [integral_const_mul, mul_left_comm, ← mul_assoc (c k w x)]
  exact congrArg ((c k w x * Complex.I ^ k) * ·) (hi k w).1


lemma polyKernel (c : Coeffs n)
    (hc : ∀ k ≤ d, ∀ w, ContDiffOn ℝ ∞ (c k w) (U : Set _)) :
    ∃ K : Kernel U, IsClassicalPsi d K ∧
      (∀ x ∈ U, ∀ ξ, ξ ≠ 0 → Change.PrincipalAt K d x ξ (layer c d (x,ξ))) ∧
      ∀ u v : TestSpace U, kernelAction K u v = testPairing
        (fun x => ∑ k ∈ Finset.range (d+1), ∑ w : Fin k → Fin n,
          c k w x * (Complex.I ^ k * word w u x)) v := by
  have hs (k) (hk : k ≤ d) :
      ContDiffOn ℝ ∞ (layer c k) ((U : Set _) ×ˢ Set.univ) := by
    apply ContDiffOn.sum
    intro w _
    apply ContDiffOn.mul
    · exact ((hc k hk w).comp contDiffOn_fst (fun _ h => h.1)).mul contDiffOn_const
    · apply contDiffOn_prod
      intro j _
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj (𝕜 := ℝ) (w j)).contDiff.comp_contDiffOn contDiffOn_snd)
  let a := ∑ k ∈ Finset.range (d+1), layer c k
  have hpr : PrincipalHomogeneous U d a (layer c d) :=
    finiteExpansion _ (fun k _ => layer_homogeneous c k) hs
  obtain ⟨χ,b,hb,hpre⟩ := hpr
  have ha := leftAmplitude hb.1
  obtain ⟨K,hk,_⟩ := distributionLimit ha
  obtain ⟨f,hf,he,_⟩ := regular ha hk
  have hl : HasLocalLeftSymbol U d K a :=
    ⟨K,⟨le_rfl,fun _ => rfl⟩,hb.1,K,hk,0,contDiffOn_const,fun _ => by simp [kernelPairing]⟩
  refine ⟨K,⟨⟨⟨f,hf,he⟩,fun x hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,_,ha,hk⟩⟩,
    fun x hx => ⟨U,hx,a,hl,χ,b,hb⟩⟩,fun x hx ξ _ => ⟨U,a,layer c d,hx,hl,⟨χ,b,hb,hpre⟩,rfl⟩,?_⟩
  intro u v
  rw [agreement hb.1 hk]
  exact congrArg (fun g => testPairing g v) (funext (evalPoly c d u))

variable {M : Manifold} {D T : SmoothBundle M ℂ}
    (C : Presentation D T) (hM : Closed M)
include hM in
lemma wordJet (i : C.atlas.Index) (s : D.sections) (b : Fin D.rank)
    (u : TestSpace (patch C.atlas i))
    {k : ℕ} (w : Fin k → Fin M.dim) (x : M) (hx : C.base x ∈ (C.atlas.chart i).source)
    (hu : ∀ᶠ y in 𝓝 x, u (C.atlas.chart i (C.base y)) = D.coord (C.center i) y (s.val y) b) :
    Complex.I ^ k * word w u (C.atlas.chart i (C.base x)) =
      jetEntry D (C.center i) x s w b := by
  let a := C.center i
  let I := extChartAt M.model a
  induction k generalizing x with
  | zero =>
    rw [jetZero (C.domain i x hx).1.1,pow_zero,one_mul]
    simpa [word] using hu.self_of_nhds
  | succ k ih =>
    let g := word (Fin.tail w) u
    let f := fun y => jetEntry D a y s (Fin.tail w) b
    have ha := (C.domain i x hx).1
    have he : f ∘ I.symm =ᶠ[𝓝 (I x)] fun t => Complex.I ^ k * (g ∘ lp M) t := by
      filter_upwards [chartTarget hM ha.1,(symmTendsto hM ha.1).eventually
        (((C.atlas.chart i).open_source.preimage C.base.continuous).mem_nhds hx),
        (symmTendsto hM ha.1).eventually (eventually_eventually_nhds.mpr hu)] with t ht hm hn
      have e := ih (Fin.tail w) (I.symm t) hm hn
      rw [chartEq C i _ hm] at e
      change Complex.I ^ k * g (lp M (I (I.symm t))) = f (I.symm t) at e
      rw [I.right_inv ht] at e
      exact e.symm
    have hd : DifferentiableAt ℝ g (lp M (I x)) :=
      (wordFourier u (List.ofFn (Fin.tail w))).1.differentiable (by simp) _
    rw [jetSucc hM ha,chartEq C i x hx]
    change Complex.I ^ (k+1) * word w u (lp M (I x)) =
      fderiv ℝ (f ∘ I.symm) (I x) (Pi.single (w 0) 1)
    rw [he.fderiv_eq,fderiv_const_mul (hd.comp _ (lp M).differentiableAt),
      fderiv_comp _ hd (lp M).differentiableAt,ContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
    unfold word
    rw [List.ofFn_succ,List.foldr_cons]
    change Complex.I ^ (k+1) * (-Complex.I * fderiv ℝ g (lp M (I x))
      (EuclideanSpace.single (w 0) 1)) = Complex.I ^ k * fderiv ℝ g (lp M (I x))
      (EuclideanSpace.single (w 0) 1)
    rw [pow_succ,mul_assoc,← mul_assoc Complex.I]
    simp [Complex.I_mul_I]


variable (P : DifferentialOperator D T d)

def chartCoeffs (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank) : Coeffs M.dim :=
  fun k w t => P.coeff (C.center i) (backPoint C i t) k w a b

def chartResult (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank)
    (u : TestSpace (patch C.atlas i)) (t : E M.dim) :=
  ∑ k ∈ Finset.range (d+1), ∑ w : Fin k → Fin M.dim,
    chartCoeffs C P i a b k w t * (Complex.I ^ k * word w u t)

include hM in
lemma chartEntry (i : C.atlas.Index) (a : Fin T.rank) (b : Fin D.rank) :
    ∃ K : Kernel (patch C.atlas i), IsClassicalPsi d K ∧
      (∀ x ∈ patch C.atlas i, ∀ ξ, ξ ≠ 0 →
        Change.PrincipalAt K d x ξ (layer (chartCoeffs C P i a b) d (x,ξ))) ∧
      ∀ u v : TestSpace (patch C.atlas i), kernelAction K u v = testPairing
        (chartResult C P i a b u) v := by
  apply polyKernel
  intro k hk w t ht
  have hd := C.domain i _ (back_mem C i ht)
  exact (((P.smooth _ k hk w a b).contMDiffAt ((patchOpen D T _).mem_nhds hd)).comp t
    (smoothBack C hM i ht)).contDiffAt.contDiffWithinAt

open BundleCalculus (Tests components)
open BundleProductKernel (localPiece components_smooth)
open BundleProductKernel.Extension (OutTest outTest)
open BundleProductKernel.Local (localized_test change_pair)
open CalculusRectangles
open BundleCalculus.Extension
open private transport pull wt off from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

include hM in
lemma chartResult_smooth (i : C.atlas.Index) (a b) (u : TestSpace (patch C.atlas i)) :
    ContDiffOn ℝ ∞ (chartResult C P i a b u) (patch C.atlas i) := by
  apply ContDiffOn.sum
  intro k hk
  apply ContDiffOn.sum
  intro w _
  apply ContDiffOn.mul
  · intro t ht
    have hd := C.domain i _ (back_mem C i ht)
    exact (((P.smooth _ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) w a b).contMDiffAt
      ((patchOpen D T _).mem_nhds hd)).comp t (smoothBack C hM i ht)).contDiffAt.contDiffWithinAt
  · exact contDiffOn_const.mul (wordFourier u (List.ofFn w)).1.contDiffOn

include hM in
lemma chartResult_eval (i : C.atlas.Index) (a) (s : D.sections) (u : Tests C.atlas i D.rank)
    (x : M) (hx : C.base x ∈ (C.atlas.chart i).source)
    (hu : ∀ b, ∀ᶠ y in 𝓝 x, u b (C.atlas.chart i (C.base y)) =
      D.coord (C.center i) y (s.val y) b) :
    ∑ b, chartResult C P i a b (u b) (C.atlas.chart i (C.base x)) =
      T.coord (C.center i) x ((P.act s).val x) a := by
  rw [P.formula _ _ (C.domain i x hx)]
  unfold chartResult
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro b _
  rw [wordJet C hM i s b (u b) w x hx (hu b)]
  unfold chartCoeffs
  erw [back_chart C i hx]

section Rect
variable {r s : ℕ} {A : SmoothAtlas n} {B : FrameBundle A r} {R : FrameBundle A s}
    {i j k : A.Index}

def movedInput (B : FrameBundle A r) (g : TestSpace (patch A k)) (u : Tests A j r) :
    Tests A k r := fun b => localPiece g _ (components_smooth B k j u b)

lemma piece_tensor (B : FrameBundle A r) (R : FrameBundle A s)
    (f g : TestSpace (patch A k)) (u : Tests A j r) (v v' : TestSpace (patch A i))
    (hv : ∀ x, v' x = v x * BundleCalculus.liftCut A k f ((A.chart i).symm x))
    (a : Fin s) (w : Tests A k s) (hw : OutTest R i k a v' w) (c d) :
    ∑ b, transfer B R (H := (k,k)) (productTest f g) (i,j) a b c d (productTest v (u b)) =
      productTest (w c) (movedInput B g u d) := by
  apply TestFunction.ext
  intro z
  change (FunLike.coeAddMonoidHom (Test A (k,k)) (Pair n) ℂ (∑ b,
    transfer B R (H := (k,k)) (productTest f g) (i,j) a b c d (productTest v (u b)))) z =
    w c z.1 * (g z.2 * components B k j u z.2 d)
  simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,transfer_explicit,
    components,show ∀ c, ⇑(w c) = _ from hw]
  by_cases h : z ∈ dom A (i,j) (k,k)
  · simp only [indicator_of_mem h,indicator_of_mem h.1,indicator_of_mem h.2,
      Matrix.mulVec,dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have e : BundleCalculus.liftCut A k f ((A.chart i).symm (transition A i k z.1)) = f z.1 := by
      unfold transition BundleCalculus.liftCut
      rw [(A.chart i).left_inv h.1.2, indicator_of_mem ((A.chart k).map_target h.1.1),
        (A.chart k).right_inv h.1.1]
    change (f z.1 * g z.2) * ((R.S i k z.1 a c * B.S k j (transition A j k z.2) d b *
      (absJacobian (transition A i k) z.1 : ℂ)) *
      (v (transition A i k z.1) * u b (transition A j k z.2))) = _
    rw [hv,e]
    ring
  · simp only [indicator_of_notMem h, mul_zero,Finset.sum_const_zero]
    by_cases hi : z.1 ∈ overlap A i k
    · rw [indicator_of_notMem (show z.2 ∉ overlap A j k from fun hj => h ⟨hi,hj⟩)]
      simp
    · rw [indicator_of_notMem hi,zero_mul]

end Rect

lemma sum_pair {r : ℕ} {W : Set (E n)} (ho : IsOpen W)
    (v : TestSpace U) (hv : tsupport v ⊆ W) (f : Fin r → E n → ℂ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (f c) W) :
    (∑ c, testPairing (f c) v) = testPairing (fun x => ∑ c, f c x) v := by
  have hi (c) : Integrable (fun x => f c x * v x) (euclideanVolume n) := by
    let W' : Opens (E n) := ⟨W,ho⟩
    let t := localPiece (U := W') ⟨v,v.contDiff,v.hasCompactSupport,hv⟩ (f c) (hf c)
    exact (t.continuous.integrable_of_hasCompactSupport (μ := volume)
      t.hasCompactSupport).congr (Eventually.of_forall fun x => mul_comm (v x) (f c x))
  unfold testPairing
  simp_rw [Finset.sum_mul]
  exact (integral_finsetSum _ (fun c _ => hi c)).symm

lemma frame_pair {r : ℕ} {A : SmoothAtlas n} {B : FrameBundle A r} {i k : A.Index}
    {a : Fin r} {v : TestSpace (patch A i)} {w : Tests A k r}
    (hv : tsupport v ⊆ overlap A k i) (hw : OutTest B i k a v w)
    (f : Fin r → E n → ℂ) (hf : ∀ c, ContDiffOn ℝ ∞ (f c) (patch A k))
    (g : E n → ℂ)
    (he : ∀ x ∈ overlap A k i, v x ≠ 0 →
      (B.S i k (transition A k i x)).mulVec (fun c => f c (transition A k i x)) a = g x) :
    ∑ c, testPairing (f c) (w c) = testPairing g v := by
  let F := fun c x => B.S i k (transition A k i x) a c * f c (transition A k i x)
  have hm : Set.MapsTo (transition A k i) (overlap A k i) (overlap A i k) := by
    intro x hx
    refine ⟨(A.chart k).map_source hx.2,?_⟩
    change (A.chart k).symm (A.chart k ((A.chart i).symm x)) ∈ (A.chart i).source
    rw [(A.chart k).left_inv hx.2]
    exact (A.chart i).map_target hx.1
  have hd (c) : ContDiffOn ℝ ∞ (F c) (overlap A k i) :=
    ((B.smooth i k a c).comp (A.smooth k i) hm).mul
      ((hf c).comp (A.smooth k i) (fun _ hx => (hm hx).1))
  refine (Finset.sum_congr rfl (fun c _ => change_pair hv hw c (f c))).trans ?_
  refine (sum_pair (BundleProductKernel.overlap_open A k i) v hv F hd).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : v x = 0
  · simp [hx]
  · exact congrArg (· * v x) (he x (hv (subset_tsupport v hx)) hx)

lemma kernel_pair {r s : ℕ} {Q : MatrixKernel U s r}
    {Z : Fin s → Fin r → TestSpace U → E n → ℂ}
    (hq : ∀ a b u v, kernelAction (Q a b) u v = testPairing (Z a b u) v)
    (hz : ∀ a b u, ContDiffOn ℝ ∞ (Z a b u) U)
    (u : Fin r → TestSpace U) (v : Fin s → TestSpace U) :
    ∑ a, ∑ b, Q a b (productTest (v a) (u b)) =
      ∑ a, testPairing (fun x => ∑ b, Z a b (u b) x) (v a) := by
  apply Finset.sum_congr rfl
  intro a _
  refine Eq.trans ?_ (sum_pair U.isOpen (v a) (v a).tsupport_subset (fun b => Z a b (u b))
    (fun b => hz a b (u b)))
  exact Finset.sum_congr rfl fun b _ => hq a b _ _


include hM in
lemma piece_eval (i j k : C.atlas.Index) (Q : MatrixKernel (patch C.atlas k) T.rank D.rank)
    (hq : ∀ a b u v, kernelAction (Q a b) u v =
      testPairing (chartResult C P k a b u) v)
    (f g : TestSpace (patch C.atlas k)) (hg : ∀ t ∈ tsupport f, ∀ᶠ y in 𝓝 t, g y = 1)
    (s : D.sections) (hs : sectionSupport s ⊆ C.base ⁻¹' (C.atlas.chart j).source)
    (u : Tests C.atlas j D.rank) (hu : ∀ x, C.base x ∈ (C.atlas.chart j).source →
      ∀ b, u b (C.atlas.chart j (C.base x)) = D.coord (C.center j) x (s.val x) b)
    (a : Fin T.rank) (v : TestSpace (patch C.atlas i)) :
    ∑ b, piece C.src C.dst (H := (k,k)) (productTest f g) Q (i,j) a b (productTest v (u b)) =
      testPairing (output C i (P.act s) a)
        (fun t => v t * BundleCalculus.liftCut C.atlas k f ((C.atlas.chart i).symm t)) := by
  obtain ⟨v',hv,ev⟩ := localized_test i k f v
  obtain ⟨w,hw⟩ := outTest C.dst i k a v' hv
  let y := movedInput C.src g u
  trans ∑ c, ∑ l, Q c l (productTest (w c) (y l))
  · simp only [piece_apply C.src C.dst (H := (k,k)) (productTest f g) Q (i,j)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    exact (map_sum (Q c l) (fun b => CalculusRectangles.transfer C.src C.dst (H := (k,k))
      (productTest f g) (i,j) a b c l (productTest v (u b))) Finset.univ).symm.trans
      (congrArg (Q c l) (piece_tensor C.src C.dst f g u v v' ev a w hw c l))
  refine (kernel_pair hq (chartResult_smooth C hM P k) y w).trans ?_
  rw [← funext ev]
  refine frame_pair hv hw _ (fun c => ContDiffOn.sum fun b _ =>
    chartResult_smooth C hM P k c b (y b)) _ ?_
  intro x hx hn
  let p := backPoint C i x
  have hi := back_mem C i hx.1
  have ep : C.base p = (C.atlas.chart i).symm x := C.base.apply_symm_apply _
  have hk : C.base p ∈ (C.atlas.chart k).source := ep.symm ▸ hx.2
  have e : transition C.atlas k i x = C.atlas.chart k (C.base p) := congrArg _ ep.symm
  have hF : f (C.atlas.chart k (C.base p)) ≠ 0 := by
    rw [ev, BundleCalculus.liftCut, indicator_of_mem (show (C.atlas.chart i).symm x ∈ (C.atlas.chart k).source from hx.2)] at hn
    rw [← e]
    exact right_ne_zero_of_mul hn
  have hy (b) : ∀ᶠ q in 𝓝 p, y b (C.atlas.chart k (C.base q)) =
      D.coord (C.center k) q (s.val q) b := by
    have ht := ((C.atlas.chart k).continuousAt hk).comp (x:=p) C.base.continuous.continuousAt
    filter_upwards [((C.atlas.chart k).open_source.preimage C.base.continuous).mem_nhds hk,
      ht.eventually (hg _ (subset_tsupport f hF))] with q hq h1
    change g (C.atlas.chart k (C.base q)) * components C.src k j u
      (C.atlas.chart k (C.base q)) b = _
    rw [show g (C.atlas.chart k (C.base q)) = 1 from h1,one_mul,
      components_eq C j s hs u hu k ((C.atlas.chart k).map_source hq) b]
    unfold values
    erw [back_chart C k hq]
  rw [e, funext fun c => chartResult_eval C hM P k c s y p hk hy]
  exact congrFun (C.dst_change i k p hi hk ((P.act s).val p)) a


open BundleProductKernel (entry_ext single action_single)

include hM in
lemma glue (Q : (i : C.atlas.Index) → MatrixKernel (patch C.atlas i) T.rank D.rank)
    (hq : ∀ i a b u v, kernelAction (Q i a b) u v =
      testPairing (chartResult C P i a b u) v)
    (hc : ∀ i a b, IsClassicalPsi d (Q i a b)) :
    ∃ L : BundleKernel C.src C.dst, BundleSmoothOffDiagonal L ∧ Acts C L P.act := by
  let _ := hM.1
  let _ : CompactSpace C.atlas.Base := C.base.compactSpace
  obtain ⟨cut⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨N,p,hp⟩ := BundleProductKernel.finite_unity cut isCompact_univ
  let k := fun l => cut.idx (p l)
  let idx := fun l => (k l,k l)
  let χ := fun l => productTest (cut.outCut (p l)) (cut.inCut (p l))
  let L := assemble C.src C.dst idx χ (fun l => Q (k l))
  refine ⟨L,assemble_off _ _ idx χ (fun l => Q (k l)) ?_,?_⟩
  · intro l a b
    obtain ⟨f,hf,he⟩ := (hc (k l) a b).1.1
    have sub : off C.atlas (idx l) ⊆ KernelLimit.offDiag (patch C.atlas (k l)) :=
      fun z hz => ⟨hz.1,fun e => hz.2 (congrArg (C.atlas.chart (k l)).symm e)⟩
    exact ⟨f,hf.mono sub,fun φ hφ => he φ (hφ.trans sub)⟩
  intro i j s hs u hu v
  unfold bundleKernelAction
  apply Finset.sum_congr rfl
  intro a _
  change ∑ b, (∑ l, piece C.src C.dst (H := idx l) (χ l) (Q (k l)) (i,j) a b)
    (productTest (v a) (u b)) = testPairing (output C i (P.act s) a) (v a)
  simp only [sum_apply]
  rw [Finset.sum_comm]
  choose t ht et using fun l => localized_test i (k l) (cut.outCut (p l)) (v a)
  trans ∑ l, testPairing (output C i (P.act s) a) (t l)
  · apply Finset.sum_congr rfl
    intro l _
    rw [funext (et l)]
    exact piece_eval C hM P i j (k l) _ (hq _) _ _ (cut.around (p l)) s hs u hu a (v a)
  unfold testPairing
  rw [← integral_finsetSum _ (fun l _ => integrable_output C i (P.act s) a (t l))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [et,← Finset.mul_sum,k,hp _ (Set.mem_univ _),mul_one]


include hM in
lemma diagonal (L : BundleKernel C.src C.dst) (hL : Acts C L P.act)
    (i : C.atlas.Index) (Q : MatrixKernel (patch C.atlas i) T.rank D.rank)
    (hq : ∀ a b u v, kernelAction (Q a b) u v =
      testPairing (chartResult C P i a b u) v) :
    diagonalKernel L i = Q := by
  funext a b
  apply entry_ext
  intro v u
  change L.val i i a b (productTest v u) = _
  rw [← action_single]
  obtain ⟨s,hs,hu⟩ := realizeTest C i b u
  rw [hL i i s hs _ hu _]
  trans ∑ c, ∑ l, Q c l (productTest (single a v c) (single b u l))
  · rw [kernel_pair hq (chartResult_smooth C hM P i)]
    apply Finset.sum_congr rfl
    intro c _
    apply testPairing_eq
    intro t ht
    have hy (l) : ∀ᶠ q in 𝓝 (backPoint C i t), single b u l (C.atlas.chart i (C.base q)) =
        D.coord (C.center i) q (s.val q) l := by
      filter_upwards [((C.atlas.chart i).open_source.preimage C.base.continuous).mem_nhds
        (back_mem C i ht)] with q hq
      exact hu q hq l
    have e := chartResult_eval C hM P i c s _ _ (back_mem C i ht) hy
    rw [chart_back C i ht] at e
    exact e.symm
  have vanish (c l) (h : c ≠ a ∨ l ≠ b) :
      Q c l (productTest (single a v c) (single b u l)) = 0 := by
    suffices productTest (single a v c) (single b u l) = 0 by rw [this]; exact map_zero (Q c l)
    apply TestFunction.ext
    intro z
    change single a v c z.1 * single b u l z.2 = 0
    rcases h with h|h <;> simp [single,h]
  rw [Fintype.sum_eq_single a (fun c h => Finset.sum_eq_zero fun l _ => vanish c l (.inl h)),
    Fintype.sum_eq_single b (fun l h => vanish a l (.inr h))]
  simp [single] <;> rfl


include C hM in
lemma principal : PrincipalSymbol d P.act P.symbol := by
  choose Q hc htop hact using fun i a b => chartEntry C hM P i a b
  obtain ⟨L,ho,hL⟩ := glue C hM P Q hact hc
  have eq (i) := diagonal C hM P L hL i (Q i) (hact i)
  have hk : ClassicalKernel d L := by
    refine ⟨ho,fun i => ?_⟩
    rw [eq]
    exact hc i
  obtain ⟨a,ha⟩ := BundleCalculus.principal hk
  refine ⟨C,L,a,hL,hk,ha,?_⟩
  intro i x hx ξ hξ v
  have ht := (C.atlas.chart i).map_source hx
  have e : a i (C.atlas.chart i (C.base x), covector C i x ξ) =
      polynomial P (C.center i) x (fun l => ξ (chartBasis (C.center i) x l)) := by
    ext r s : 1
    have hp := htop i r s _ ht _ (covector_ne C i hξ)
    rw [← eq i] at hp
    refine ((ha.2 i _ ht _ (covector_ne C i hξ) r s _).mp hp).symm.trans ?_
    simp [layer, chartCoeffs, polynomial, covector, back_chart C i hx,
      Finset.prod_mul_distrib, mul_assoc]
  change _ = Matrix.toLin' (a i (_, covector C i x ξ)) _
  rw [e, SymbolRules.intrinsic hM P P rfl _ _ (C.domain i x hx) ξ,
    Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply,
    changeCoord D, ← changeCoord T (C.center i) x x (P.symbol x ξ v)]
  simp [DifferentialOperator.symbol]

end IndexGeometry.GEO12.LocalCalculus.Differential

namespace IndexGeometry.GEO12.LocalCalculus

theorem differential : Specs.IndexGeometry.GEO12.LocalCalculus.differential := by
  intro M hM D T d P
  obtain ⟨C⟩ := frames hM D T
  exact Differential.principal C hM P

end IndexGeometry.GEO12.LocalCalculus

noncomputable section
open JointExpansions.AN19
namespace IndexGeometry.GEO12.LocalCalculus
open Psi Psi.Summand
variable {M : Manifold} {D T : Summand M}

private lemma fixedV {x : M} (v : D.fiber x) : D.p x v.val = v.val :=
  sub_eq_zero.mp v.property

private lemma fixedS (s : D.sections) : D.e.act s.val = s.val :=
  sub_eq_zero.mp s.property

private lemma fixedAt (s : D.sections) (x : M) : D.p x (s.val.val x) = s.val.val x := by
  unfold p
  rw [← D.point, fixedS]

private lemma projS (s : D.sections) : D.proj s.val = s := Subtype.ext (fixedS s)
private lemma projV {x : M} (v : D.fiber x) : D.project x v.val = v := Subtype.ext (fixedV v)

private lemma eSym (D : Summand M) (x : M) (ξ : Cotangent M x) :
    D.e.symbol x ξ = D.p x := by
  have he : D.e.symbolMatrix x ξ = D.e.symbolMatrix x 0 := by
    ext i j : 1
    simp [DifferentialOperator.symbolMatrix]
  unfold p DifferentialOperator.symbol
  rw [he]

theorem compression : Specs.IndexGeometry.GEO12.LocalCalculus.compression := by
  intro M hM D T m P σ hp
  refine ⟨?_, fun s x => T.point (P s.val) x⟩
  have hd := differential hM D.e
  have ht := differential hM T.e
  have h := composition hM (composition hM hd hp) ht
  simp only [Nat.cast_zero, add_zero, zero_add, eSym] at h
  exact h

theorem imageDifferential : Specs.IndexGeometry.GEO12.LocalCalculus.imageDifferential := by
  intro M hM D T d P
  exact (compression hM D T (differential hM P)).1

theorem imageAction : Specs.IndexGeometry.GEO12.LocalCalculus.imageAction := by
  intro M hM D T C m K hk
  obtain ⟨P,hp,_⟩ := action hM C hk
  obtain ⟨a,σ,ha,hs⟩ := intrinsic C hM hk
  exact ⟨P,a,σ,hp,ha,hs,(compression hM D T (P := P) (σ := σ) (m := m)
    ⟨C,K,a,hp,hk,ha,hs⟩).1⟩

theorem imageComposition : Specs.IndexGeometry.GEO12.LocalCalculus.imageComposition := by
  intro M hM D T U m l P Q σ τ hp hq
  have h := composition hM hp hq
  have e : (extendOp Q).comp (extendOp P) = extendOp (Q.comp P) := by
    apply LinearMap.ext
    intro s
    change (Q (T.proj (P (D.proj s)).val)).val = (Q (P (D.proj s))).val
    rw [projS]
  have f : (fun x ξ => (extendSym τ x ξ).comp (extendSym σ x ξ)) =
      extendSym (D := D) (T := U) (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
    funext x ξ
    apply LinearMap.ext
    intro v
    change (τ x ξ (T.project x (σ x ξ (D.project x v)).val)).val =
      (τ x ξ (σ x ξ (D.project x v))).val
    rw [projV]
  rw [e,f] at h
  exact h

theorem imageRemainder : Specs.IndexGeometry.GEO12.LocalCalculus.imageRemainder := by
  intro M hM D T m P Q σ hp hq
  exact remainder hM hp hq

theorem imageFrameCriterion : Specs.IndexGeometry.GEO12.LocalCalculus.imageFrameCriterion := by
  intro M D T x L p q S R A B F m K a hk ha z i hi eq
  rw [frameCriterion hk ha z i hi]
  let H := Matrix.toLin' (a i (A.chart i z.val.1, z.val.2.coord i hi))
  constructor
  · intro h
    have e : ⇑H = R ∘ L ∘ S.symm := by
      funext v
      simp only [Function.comp_apply,eq,LinearEquiv.apply_symm_apply]
      rfl
    exact e.symm ▸ R.bijective.comp (h.comp S.symm.bijective)
  · intro h
    have e : ⇑L = R.symm ∘ H ∘ S := by
      funext v
      apply R.injective
      rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
      exact eq v
    rw [e]
    exact R.symm.bijective.comp (h.comp S.bijective)

private lemma bijRange {X Y V W : Type} (s : X → V) (t : Y → W)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (f : X → Y) (g : V → W) (comm : ∀ x, t (f x) = g (s x)) :
    Function.Bijective f ↔ Set.BijOn g (Set.range s) (Set.range t) := by
  constructor
  · rintro ⟨hi,ho⟩
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,comm x⟩
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
      rw [← comm, ← comm] at h
      exact congrArg s (hi (ht h))
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := ho y
      exact ⟨_,⟨x,rfl⟩,(comm x).symm⟩
  · intro h
    constructor
    · intro x y e
      exact hs (h.2.1 (Set.mem_range_self x) (Set.mem_range_self y)
        (by rw [← comm, ← comm,e]))
    · intro y
      obtain ⟨_,⟨x,rfl⟩,e⟩ := h.2.2 (Set.mem_range_self y)
      exact ⟨x,ht ((comm x).trans e)⟩

theorem imageTransport : Specs.IndexGeometry.GEO12.LocalCalculus.imageTransport := by
  intro M hM D T m P hp C
  obtain ⟨K,a,b,hk,hc,ha,hb,hu⟩ := transport hM hp C
  let σ := restrictSym D T b
  have e : compress D T (extendOp P) = P := by
    apply LinearMap.ext
    intro s
    change T.proj (P (D.proj s.val)).val = P s
    rw [projS,projS]
  have hσ : Principal m P σ := by
    have h := (compression hM D T ((hu b).2 (fun _ _ _ => rfl))).1
    rw [e] at h
    exact h
  have eq := (hu _).1 hσ
  have rep : Represents C a (extendSym σ) := by
    intro i x hx ξ hξ v
    rw [eq x ξ hξ]
    exact hb i x hx ξ hξ v
  refine ⟨K,a,σ,hk,hc,ha,rep,hσ,?_,?_⟩
  · intro τ
    constructor
    · intro ht x ξ hξ
      have he := ((hu _).1 ht x ξ hξ).trans (eq x ξ hξ).symm
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      have hv := DFunLike.congr_fun he v.val
      change (τ x ξ (D.project x v.val)).val = (σ x ξ (D.project x v.val)).val at hv
      rwa [projV] at hv
    · intro ht
      apply (hu (extendSym τ)).2
      intro x ξ hξ
      rw [← eq x ξ hξ]
      unfold extendSym
      rw [ht x ξ hξ]
  · intro i x hx ξ hξ
    apply bijRange (fun v : D.fiber x => D.B.coord (C.center i) x v.val)
      (fun w : T.fiber x => T.B.coord (C.center i) x w.val)
    · exact fun _ _ h => Subtype.ext ((D.B.coord _ _).injective h)
    · exact fun _ _ h => Subtype.ext ((T.B.coord _ _).injective h)
    · intro v
      have hv := rep i x hx ξ hξ v.val
      simp only [extendSym, LinearMap.comp_apply, Submodule.subtype_apply, projV] at hv
      exact hv

theorem imageAdjoint : Specs.IndexGeometry.GEO12.LocalCalculus.imageAdjoint := by
  intro M hM D T ρ h g hd _ m P σ hp
  obtain ⟨Q,τ,hq,ht,had⟩ := adjointIndependentCharts hM ρ h g hp
  refine ⟨compress T D Q,restrictSym T D τ,(compression hM T D hq).1,?_,?_⟩
  · intro x ξ hξ v w
    change g.h x (σ x ξ v).val w.val = h.h x v.val (D.p x (τ x ξ w.val))
    rw [← hd, fixedV]
    have H := ht x ξ hξ v.val w.val
    simp only [extendSym, LinearMap.comp_apply, Submodule.subtype_apply, projV] at H
    exact H
  · intro a b s t hs ht'
    have H := had a b s.val t.val hs ht'
    have e : extendOp P s.val = (P s).val := by
      change (P (D.proj s.val)).val = _
      rw [projS]
    rw [e] at H
    refine H.trans ?_
    apply congrArg (chartIntegral ρ a)
    funext x
    rw [(compression hM T D hq).2, ← hd, fixedAt]

private lemma scalarCompression {f : M → ℂ} {F : Action D.B D.B}
    (h : ∀ s x, (F s).val x = f x • s.val x) (s : D.sections) :
    (compress D D F s).val = F s.val := by
  apply Subtype.ext
  funext x
  change (D.e.act (F s.val)).val x = _
  rw [D.point,h,map_smul]
  rw [show D.e.symbol x 0 (s.val.val x) = s.val.val x from fixedAt s x]

theorem imageCutoff : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff := by
  intro M hM D T m P σ hp f g hf hg
  obtain ⟨F,G,hF,hG,hc,hs⟩ := cutoff hM hp f g hf hg
  refine ⟨compress T T F,compress D D G,?_,?_,?_,?_⟩
  · intro s x
    rw [scalarCompression hF,hF]
  · intro s x
    rw [scalarCompression hG,hG]
  · have h := (compression hM D T hc).1
    have e : compress D T (F.comp ((extendOp P).comp G)) =
        (compress T T F).comp (P.comp (compress D D G)) := by
      apply LinearMap.ext
      intro s
      rfl
    have b : restrictSym D T (fun x ξ => (f x * g x) • extendSym σ x ξ) =
        (fun x ξ => (f x * g x) • σ x ξ) := by
      funext x ξ
      apply LinearMap.ext
      intro v
      change T.project x ((f x * g x) • (σ x ξ (D.project x v.val)).val) =
        (f x * g x) • σ x ξ v
      rw [map_smul,projV,projV]
    rw [e,b] at h
    exact h
  · intro s
    rw [scalarCompression hF,scalarCompression hG]
    exact hs s.val

end IndexGeometry.GEO12.LocalCalculus

namespace IndexGeometry.GEO12.LocalCalculus
open Psi Psi.Summand SymbolRules Filter TopologicalSpace Module
variable {M : Manifold}
namespace LocalFrames
variable (D : Summand M) (a x : M)

def incl : D.fiber x →ₗ[ℂ] (Fin D.B.rank → ℂ) :=
  (D.B.coord a x).toLinearMap.comp (D.fiber x).subtype

def retract : (Fin D.B.rank → ℂ) →ₗ[ℂ] D.fiber x :=
  (D.project x).comp (D.B.coord a x).symm.toLinearMap

lemma left (v : D.fiber x) : retract D a x (incl D a x v) = v := by
  change D.project x ((D.B.coord a x).symm (D.B.coord a x v.val)) = v
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (sub_eq_zero.mp v.property)

def mat := LinearMap.toMatrix' ((incl D a x).comp (retract D a x))

lemma mul (v) : (mat D a x).mulVec v = incl D a x (retract D a x v) := by
  rw [← Matrix.toLin'_apply, mat, Matrix.toLin'_toMatrix', LinearMap.comp_apply]

lemma rank : (mat D a x).rank = finrank ℂ (D.fiber x) := by
  unfold Matrix.rank
  rw [← Matrix.toLin'_apply', mat, Matrix.toLin'_toMatrix',
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (show Function.Surjective (retract D a x) from fun v => ⟨_,left D a x v⟩))]
  exact LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (left D a x))

lemma cont (hM : Closed M) (hx : x ∈ operatorPatch D.B D.B a) (i j) :
    ContinuousAt (fun y => mat D a y i j) x := by
  have eq : (fun y => mat D a y i j) =ᶠ[𝓝 x]
      fun y => polynomial D.e a y 0 i j := by
    filter_upwards [(((isOpen_extChartAt_source a).inter (D.B.opened a)).inter
      (D.B.opened a)).mem_nhds hx] with y hy
    have h := SymbolRules.intrinsic hM D.e D.e rfl a y hy 0
    simp only [LinearMap.zero_apply] at h
    let v := (D.B.coord a y).symm (Pi.single j 1)
    have e : Matrix.toLin' (polynomial D.e a y 0) (D.B.coord a y v) =
        D.B.coord a y (D.p y v) := by
      rw [show polynomial D.e a y 0 = _ from h, Matrix.toLin'_mul, Matrix.toLin'_mul,
        LinearMap.comp_apply, LinearMap.comp_apply, changeCoord]
      unfold p DifferentialOperator.symbol
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      conv_rhs => rw [← changeCoord D.B a y y, LinearEquiv.apply_symm_apply]
    rw [show D.B.coord a y v = Pi.single j 1 from LinearEquiv.apply_symm_apply _ _,
      Matrix.toLin'_apply, Matrix.mulVec_single_one] at e
    exact (congrFun (mul D a y (Pi.single j 1) |>.symm.trans
      (Matrix.mulVec_single_one _ j)) i).symm.trans (congrFun e.symm i)
  have ho : IsOpen (operatorPatch D.B D.B a) := ((isOpen_extChartAt_source a).inter (D.B.opened a)).inter (D.B.opened a)
  have hc := (SymbolRules.smooth D.e a i j).continuousOn.continuousAt
    ((ho.prod isOpen_univ).mem_nhds (show (x,(0 : Model M)) ∈ _ from ⟨hx,Set.mem_univ _⟩))
  exact (hc.comp (f := fun y : M => (y,(0 : Model M))) (continuousAt_id.prodMk
    continuousAt_const)).congr_of_eventuallyEq eq

lemma select {n : ℕ} (v : Fin n → Fin n → ℂ) {k : ℕ}
    (hk : finrank ℂ (Submodule.span ℂ (Set.range v)) = k) :
    ∃ c : Fin k → Fin n, LinearIndependent ℂ (v ∘ c) := by
  obtain ⟨ι,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ v
  let := Fintype.ofInjective f hf
  have he : Fintype.card ι = k := by
    rw [← hk, ← hs]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := (Fintype.equivFinOfCardEq he).symm
  exact ⟨f ∘ e, hi.comp e e.injective⟩

local instance finiteFiber : Module.Finite ℂ (D.fiber x) :=
  Module.Finite.of_injective (incl D x x) (Function.LeftInverse.injective (left D x x))

lemma upper (hM : Closed M) (hx : x ∈ operatorPatch D.B D.B a) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (D.fiber y) ≤ finrank ℂ (D.fiber x) := by
  let N := fun y => 1 - mat D a y + mat D a x
  have hi : LinearIndependent ℂ (N x).col := by
    rw [show N x = 1 from sub_add_cancel _ _, ← Matrix.mulVec_injective_iff]
    intro u v e; simpa only [Matrix.one_mulVec] using e
  have hc : ContinuousAt (fun y => (N y).col) x :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i =>
      (continuousAt_const.sub (cont D a x hM hx i j)).add continuousAt_const
  filter_upwards [hc.eventually hi.eventually] with y hy
  apply LinearMap.finrank_le_finrank_of_injective (f := (retract D a x).comp (incl D a y))
  intro v w e
  have hh (z : D.fiber y) : (N y).mulVec (incl D a y z) =
      incl D a x (retract D a x (incl D a y z)) := by
    simp only [N, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, mul, left,
      sub_self, zero_add]
  apply (Function.LeftInverse.injective (left D a y))
  apply Matrix.mulVec_injective_iff.mpr hy
  rw [hh,hh]
  exact congrArg (incl D a x) e

def Input (q : ℕ) (c : Fin q → Fin D.B.rank) :=
  ∃ S : D.fiber x ≃ₗ[ℂ] (Fin q → ℂ), ∀ b, S.symm (Pi.single b 1) =
    retract D a x (Pi.single (c b) 1)

def Output (q : ℕ) (r : Fin q → Fin D.B.rank) :=
  ∃ R : D.fiber x ≃ₗ[ℂ] (Fin q → ℂ), ∀ v d, R v d = incl D a x v (r d)

lemma input (hM : Closed M) (hx : x ∈ operatorPatch D.B D.B a) :
    ∃ q c, ∀ᶠ y in 𝓝 x, Input D a y q c := by
  let q := finrank ℂ (D.fiber x)
  obtain ⟨c,hc⟩ := select (mat D a x).col (k := q)
    ((mat D a x).rank_eq_finrank_span_cols.symm.trans (rank D a x))
  refine ⟨q,c,?_⟩
  have ht : ContinuousAt (fun y => (mat D a y).col ∘ c) x :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i => cont D a x hM hx i (c j)
  filter_upwards [ht.eventually hc.eventually, upper D a x hM hx] with y hy hu
  let w := fun b => retract D a y (Pi.single (c b) 1)
  have hi : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (incl D a y)
    have he : incl D a y ∘ w = (mat D a y).col ∘ c := by
      funext b
      exact (mul D a y _).symm.trans (Matrix.mulVec_single_one _ _)
    rw [he]
    exact hy
  let F := (LinearMap.lsum ℂ (fun _ : Fin q => ℂ) ℕ) fun i => LinearMap.id.smulRight (w i)
  have inj : Function.Injective F := by
    rw [Fintype.linearIndependent_iff'] at hi
    exact LinearMap.ker_eq_bot.mp hi
  have dim : finrank ℂ (Fin q → ℂ) = finrank ℂ (D.fiber y) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
      (by rw [finrank_pi,Fintype.card_fin]; exact hu)
  let e := LinearEquiv.ofBijective F ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e.symm,fun b => ?_⟩
  change F (Pi.single b 1) = w b
  simp [F, LinearMap.lsum_apply, Pi.single_apply]

lemma output (hM : Closed M) (hx : x ∈ operatorPatch D.B D.B a) :
    ∃ q r, ∀ᶠ y in 𝓝 x, Output D a y q r := by
  let q := finrank ℂ (D.fiber x)
  obtain ⟨r,hr⟩ := select (mat D a x).row (k := q)
    ((mat D a x).rank_eq_finrank_span_row.symm.trans (rank D a x))
  refine ⟨q,r,?_⟩
  have ht : ContinuousAt (fun y => (mat D a y).row ∘ r) x :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => cont D a x hM hx (r i) j
  filter_upwards [ht.eventually hr.eventually, upper D a x hM hx] with y hy hu
  let F : D.fiber y →ₗ[ℂ] (Fin q → ℂ) := LinearMap.pi fun i =>
    (LinearMap.proj (r i)).comp (incl D a y)
  have sur : Function.Surjective F := by
    intro v
    have h : LinearIndependent ℂ ((mat D a y).submatrix r id).row := hy
    obtain ⟨w,rfl⟩ := h.mulVec_surjective v
    refine ⟨retract D a y w,?_⟩
    funext i
    exact congrFun (mul D a y w).symm (r i)
  have dim : finrank ℂ (D.fiber y) = finrank ℂ (Fin q → ℂ) :=
    le_antisymm (by rw [finrank_pi,Fintype.card_fin]; exact hu)
      (LinearMap.finrank_le_finrank_of_surjective sur)
  exact ⟨LinearEquiv.ofBijective F
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩,fun _ _ => rfl⟩

def shrink {B F : SmoothBundle M ℂ} (v : View B F) (U : Set M) (ho : IsOpen U) :
    View B F where
  center := v.center
  chart := v.chart.restrOpen U ho
  domain y h := v.domain y h.1
  eq y h := v.eq y h.1
  inverse t h := v.inverse t h.1

lemma adapted {T : Summand M} (hM : Closed M) :
    ∃ (C : Psi.Presentation D.B T.B) (i : C.atlas.Index),
      C.base x ∈ (C.atlas.chart i).source ∧
      ∃ q p c r, ∀ y, C.base y ∈ (C.atlas.chart i).source →
        Input D (C.center i) y q c ∧ Output T (C.center i) y p r := by
  obtain ⟨C⟩ := frames hM D.B T.B
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  obtain ⟨⟨hx,hd⟩,ht⟩ := C.domain i x hi
  obtain ⟨q,c,hc⟩ := input D (C.center i) x hM ⟨⟨hx,hd⟩,hd⟩
  obtain ⟨p,r,hr⟩ := output T (C.center i) x hM ⟨⟨hx,ht⟩,ht⟩
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp (hc.and hr)
  let v : Option C.atlas.Index → View D.B T.B
    | none => shrink (view C hM i) U ho
    | some j => view C hM j
  have cov (y : M) : ∃ j, y ∈ (v j).chart.source := by
    obtain ⟨j,hj⟩ := C.atlas.cover (C.base y)
    exact ⟨some j,hj⟩
  exact ⟨grid hM v cov,none,⟨hi,hm⟩,q,p,c,r,fun _ h => hu h.2⟩
section Patch
variable {n p q : ℕ} {V : Opens (E n)} (h : Nonempty V)

lemma selfDeriv (t : E n) (ht : t ∈ V) :
    fderiv ℝ (transition (patchAtlas V h) () ()) t = ContinuousLinearMap.id ℝ _ := by
  have eq : transition (patchAtlas V h) () () =ᶠ[𝓝 t] id :=
    Filter.Eventually.mono (V.isOpen.mem_nhds ht) fun _ hy => (patchChart V h).right_inv hy
  rw [eq.fderiv.eq_of_nhds, fderiv_id]

lemma selfCot (t : E n) (ht : t ∈ V) (ξ : E n) :
    cotangentTransition (patchAtlas V h) () () t ξ = ξ := by
  unfold cotangentTransition
  rw [show transition (patchAtlas V h) () () t = t from (patchChart V h).right_inv ht,
    selfDeriv h t ht]
  rw [ContinuousLinearMap.adjoint_id]; rfl

def system (L : MatrixKernel V p q) :
    BundleKernel (constantFrame (patchAtlas V h) q) (constantFrame (patchAtlas V h) p) where
  val _ _ := L
  glue := by
    intro i j k l a b φ hφ
    change Unit at i j k l
    cases i; cases j; cases k; cases l
    change RectangleTest V V at φ
    classical
    refine ⟨fun c d => if c = a ∧ d = b then φ else 0,?_,?_⟩
    · intro c d
      funext z
      rw [Set.indicator_apply]
      split
      next hz =>
        have hj : absJacobian (transition (patchAtlas V h) () ()) z.1 = 1 := by
          unfold absJacobian
          rw [selfDeriv h _ hz.1.1]
          simp
        change _ = (1 : Matrix (Fin p) (Fin p) ℂ) a c *
          (1 : Matrix (Fin q) (Fin q) ℂ) d b *
          φ (transition (patchAtlas V h) () () z.1,transition (patchAtlas V h) () () z.2) *
          (absJacobian (transition (patchAtlas V h) () ()) z.1 : ℂ)
        rw [hj, show transition (patchAtlas V h) () () z.1 = z.1 from
          (patchChart V h).right_inv hz.1.1,
          show transition (patchAtlas V h) () () z.2 = z.2 from (patchChart V h).right_inv hz.2.1]
        by_cases e : c = a <;> by_cases f : d = b <;>
          simp [e,f,Matrix.one_apply,show a = c ↔ c = a from eq_comm]; rfl
      next hz =>
        change (if c = a ∧ d = b then φ else (0 : RectangleTest V V)) z = 0
        by_cases e : c = a ∧ d = b
        · rw [ite_eq_left e]
          exact image_eq_zero_of_notMem_tsupport fun hw => hz (hφ hw)
        · rw [ite_eq_right e]; rfl
    · change L a b φ = ∑ c, ∑ d, L c d (if c = a ∧ d = b then φ else 0)
      rw [Fintype.sum_eq_single a]
      · rw [Fintype.sum_eq_single b]
        · simp
        · intro d hd; simp [hd]
      · intro c hc; simp [hc]

lemma classicalSystem {m : ℝ} {L : MatrixKernel V p q}
    (hl : EntrywiseKernel (IsClassicalPsi m) L) : ClassicalKernel m (system h L) := by
  refine ⟨?_,fun _ => hl⟩
  intro i j a b
  obtain ⟨f,hf,eq⟩ := (hl a b).1.1
  refine ⟨f,hf.mono ?_,fun φ hp => eq φ (hp.trans ?_)⟩ <;>
    exact fun z hz => ⟨hz.1,fun e => hz.2 (congrArg (patchChart V h).symm e)⟩

variable {A : SmoothAtlas n} {s t : ℕ} {B : FrameBundle A s} {F : FrameBundle A t}
    {K : BundleKernel B F} {m : ℝ} {a : BundleCalculus.Field A t s}

lemma leadingSystem (ha : Leading m K a) (i : A.Index) (hi : Nonempty (patch A i))
    (r : Fin p → Fin t) (c : Fin q → Fin s) :
    Leading m (system hi (fun d b => K.val i i (r d) (c b)))
      (fun _ z => (a i z).submatrix r c) := by
  refine ⟨⟨fun _ => ⟨fun d b => (ha.1.1 i).1 (r d) (c b),
    fun d b => (ha.1.1 i).2 (r d) (c b)⟩,?_⟩,
    fun _ x hx ξ hn d b => ha.2 i x hx ξ hn (r d) (c b)⟩
  intro j k u hu ξ _
  change (a i (transition (patchAtlas _ hi) () () u,
    cotangentTransition (patchAtlas _ hi) () () u ξ)).submatrix r c * 1 =
    1 * (a i (u,ξ)).submatrix r c
  rw [selfCot hi _ hu.1,show transition (patchAtlas _ hi) () () u = u from
    (patchChart _ hi).right_inv hu.1,Matrix.mul_one,Matrix.one_mul]
end Patch
variable {D T : Summand M}

lemma projectedTest (C : Psi.Presentation D.B T.B) (i : C.atlas.Index)
    {P : D.Op T} {K : BundleKernel C.src C.dst} (hk : Acts C K (extendOp P))
    (b : Fin D.B.rank) (u : TestSpace (patch C.atlas i)) :
    ∃ s : D.sections, sectionSupport s.val ⊆ C.base ⁻¹' (C.atlas.chart i).source ∧
      (∀ y, C.base y ∈ (C.atlas.chart i).source →
        s.val.val y = u (C.atlas.chart i (C.base y)) •
          D.p y ((D.B.coord (C.center i) y).symm (Pi.single b 1))) ∧
      ∀ d (v : TestSpace (patch C.atlas i)),
        K.val i i d b (productTest v u) =
          testPairing (LocalCalculus.output C i (P s).val d) v := by
  obtain ⟨w,hw,he⟩ := realizeTest C i b u
  refine ⟨D.proj w,Set.Subset.trans (closure_mono ?_) hw,?_,?_⟩
  · intro y hy
    change (D.e.act w).val y ≠ 0 at hy
    intro h
    rw [D.point,show w.val y = 0 from h,map_zero] at hy
    exact hy rfl
  · intro y hy
    change (D.e.act w).val y = _
    rw [D.point,← map_smul,← map_smul]
    congr 1
    apply (D.B.coord (C.center i) y).injective
    rw [LinearEquiv.apply_symm_apply]
    funext d
    rw [← he y hy d]
    by_cases hd : d = b <;> simp [JointExpansions.AN19.BundleProductKernel.single,hd]
  · intro d v
    rw [← JointExpansions.AN19.BundleProductKernel.action_single, hk i i w hw _ he]
    rw [Fintype.sum_eq_single d]
    · simp only [JointExpansions.AN19.BundleProductKernel.single,ite_true]
      rfl
    · intro l hl
      simp [JointExpansions.AN19.BundleProductKernel.single,hl,testPairing]

lemma represented (C : Psi.Presentation D.B T.B) (i : C.atlas.Index)
    {σ : D.Symb T} {a} (ha : Represents C a (extendSym σ))
    (y : M) (hy : C.base y ∈ (C.atlas.chart i).source)
    {p q : ℕ} (c : Fin q → Fin D.B.rank) (r : Fin p → Fin T.B.rank)
    (S : D.fiber y ≃ₗ[ℂ] (Fin q → ℂ)) (R : T.fiber y ≃ₗ[ℂ] (Fin p → ℂ))
    (hs : ∀ b, S.symm (Pi.single b 1) = retract D (C.center i) y (Pi.single (c b) 1))
    (hr : ∀ v d, R v d = incl T (C.center i) y v (r d))
    (ξ : Cotangent M y) (hn : ξ ≠ 0) (v : D.fiber y) :
    R (σ y ξ v) = Matrix.toLin' ((a i (C.atlas.chart i (C.base y),
      covector C i y ξ)).submatrix r c) (S v) := by
  let H := a i (C.atlas.chart i (C.base y),covector C i y ξ)
  have eq : R.toLinearMap.comp ((σ y ξ).comp S.symm.toLinearMap) =
      Matrix.toLin' (H.submatrix r c) := by
    apply (Pi.basisFun ℂ (Fin q)).ext
    intro b
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,hs,
      Matrix.toLin'_apply,Matrix.mulVec_single_one]
    funext d
    rw [hr]
    have e := ha i y hy ξ hn ((D.B.coord (C.center i) y).symm (Pi.single (c b) 1))
    rw [LinearEquiv.apply_symm_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one] at e
    exact congrFun e (r d)
  change _ = Matrix.toLin' (H.submatrix r c) (S v)
  rw [← eq]
  simp

end LocalFrames

open LocalFrames in
theorem imageLocalSystem : Specs.IndexGeometry.GEO12.LocalCalculus.imageLocalSystem := by
  intro M hM D T m P σ hp x
  obtain ⟨C,i,hx,q,p,c,r,hfr⟩ := adapted D x (T := T) hM
  have h : Nonempty (patch C.atlas i) :=
    ⟨⟨_,(C.atlas.chart i).map_source hx⟩⟩
  have hc : IsClassical m (extendOp P) := by
    obtain ⟨F,K,_,hk,hl,_⟩ := hp
    exact ⟨F,K,hk,hl⟩
  obtain ⟨K,a,τ,hk,hl,ha,hr,_,hu,_⟩ := imageTransport hM hc C
  have rep : Represents C a (extendSym σ) := by
    intro j y hy ξ hn v
    have e : extendSym σ y ξ = extendSym τ y ξ := by
      unfold extendSym
      rw [(hu σ).mp hp y ξ hn]
    rw [e]
    exact hr j y hy ξ hn v
  let L : MatrixKernel (patch C.atlas i) p q := fun d b => K.val i i (r d) (c b)
  have cl : ClassicalKernel m (system h L) :=
    classicalSystem h (fun d b => hl.2 i (r d) (c b))
  have lead := leadingSystem ha i h r c
  refine ⟨C,i,hx,h,q,p,c,r,system h L,_,cl,lead,?_,?_⟩
  · intro b u
    obtain ⟨s,hs,he,ht⟩ := projectedTest C i hk (c b) u
    exact ⟨s,hs,he,fun d => ht (r d)⟩
  intro y hy
  obtain ⟨⟨S,hs⟩,⟨R,ht⟩⟩ := hfr y hy
  refine ⟨S,R,hs,ht,?_⟩
  intro ξ hn
  let A := patchAtlas (patch C.atlas i) h
  let t : A.Base := (⟨_,(C.atlas.chart i).map_source hy⟩ : patch C.atlas i)
  let η : AtlasCovector A t :=
    ⟨fun _ _ => covector C i y ξ,fun _ _ _ _ =>
      (selfCot h _ ((C.atlas.chart i).map_source hy) _).symm⟩
  let z : PuncturedCotangent A :=
    ⟨⟨t,η⟩,fun _ _ => covector_ne C i hn⟩
  have hz : z.val.1 ∈ (A.chart ()).source := Set.mem_univ _
  have eq := represented C i rep y hy c r S R hs ht ξ hn
  exact ⟨z,hz,rfl,rfl,eq,imageFrameCriterion y (σ y ξ) S R cl lead z () hz eq⟩
end IndexGeometry.GEO12.LocalCalculus
