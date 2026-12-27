import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.OpenVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LocalVectorKernel

noncomputable section
open TopologicalSpace P102.U4 Filter Set
open JointAnalysis.AN07 (splitCoords productOpen productCompact productSpan productApproximation CubePartition existsCubePartition outerFun outerFun_support outerFun_smooth)
open scoped ContDiff Topology
namespace JointAnalysis.AN11.OpenKernel
open LocalSpec LocalKernelSpec

theorem density : OpenKernelSpec.density := by
  intro a b X Y h
  obtain ⟨M,hm,x,s,hx,hs,ht⟩ := productApproximation a b X Y h
  rw [← hx]
  exact mem_closure_of_tendsto ((stageInclusion ℂ hm).continuous.continuousAt.tendsto.comp ht)
    (Eventually.of_forall hs)

variable {d a b : ℕ} {X : Opens (Space a)} {Y : Opens (Space b)}
  {K : Compacts (Space a)} {L : Compacts (Space b)}

/-- Multiplication changes the support stage. The derivative structure maps
are independent of the compact used to bundle the resulting function. -/
def cut (M N : Compacts (Space d)) (w : Space d → ℝ)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ N) : Stage M →L[ℂ] Stage N where
  toFun x := .of_support_subset (hw.smul x.contDiff)
    ((Function.support_smul_subset_left w x).trans ((subset_tsupport w).trans hs))
  map_add' x y := ContDiffMapSupportedIn.ext fun z => smul_add (w z) (x z) (y z)
  map_smul' c x := ContDiffMapSupportedIn.ext fun z => smul_comm (w z) c (x z)
  cont := by
    let A : Stage M →L[ℂ] Stage M :=
      ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
        (Complex.ofRealCLM.contDiff.comp hw)
    apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
    intro i
    apply ((ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous.comp A.continuous).congr
    intro x
    apply DFunLike.coe_injective
    simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    apply congrArg (iteratedFDeriv ℝ i)
    funext z
    change x z * (w z : ℂ) = w z • x z
    rw [Complex.real_smul, mul_comm]

lemma splitSum {U : Opens (Space d)} {M : Compacts (Space d)}
    (hM : (M : Set (Space d)) ⊆ U) (P : CubePartition U M)
    (x : Stage M) (t : ↥P.centers → TestSpace ℂ U)
    (ht : ∀ i z, t i z = P.weight i z • x z) :
    ∑ i, t i = stageInclusion ℂ hM x := by
  apply TestFunction.ext
  intro z
  simp only [FunLike.coe_sum, Finset.sum_apply, ht, ← Finset.sum_smul]
  change _ = x z
  by_cases hz : z ∈ M
  · rw [(P.unity z hz).self_of_nhds, one_smul]
  · rw [show x z = 0 from x.zero_on_compl hz, smul_zero]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
  (B : TestSpace ℂ X →ₗ[ℂ] TestSpace ℂ Y →ₗ[ℂ] E)
  (h₁ : ∀ g, Continuous (fun f => B f g)) (h₂ : ∀ f, Continuous (B f))

include h₁ h₂ in
set_option maxHeartbeats 900000 in
/-- Use finite partitions in each variable on the prescribed compact pair. -/
lemma onPair (hK : (K : Set (Space a)) ⊆ X) (hL : (L : Set (Space b)) ⊆ Y) :
    ∃ T : Stage (productCompact K L) →L[ℂ] E, Represents B hK hL T := by
  obtain ⟨P⟩ := existsCubePartition X K.isCompact hK
  obtain ⟨Q⟩ := existsCubePartition Y L.isCompact hL
  choose A H hi hH hA using AN07.Approximation.box P
  choose D J hj hJ hD using AN07.Approximation.box Q
  let F := fun i => cut K (H i) (P.weight i) (P.smooth i) ((P.subordinate i).trans (hi i))
  let G := fun j => cut L (J j) (Q.weight j) (Q.smooth j) ((Q.subordinate j).trans (hj j))
  let I := fun i => stageInclusion ℂ ((hH i).trans (hA i))
  let W := fun j => stageInclusion ℂ ((hJ j).trans (hD j))
  have localRep (i j) : ∃ T : Stage (productCompact (H i) (J j)) →L[ℂ] E,
      Represents B ((hH i).trans (hA i)) ((hJ j).trans (hD j)) T := by
    obtain ⟨T,_,_,_,_,_,_,_,_,ht,_⟩ :=
      LocalKernel.existence B h₁ h₂ (A i) (D j) (H i) (J j) (hH i) (hJ j) (hA i) (hD j)
    exact ⟨T,ht⟩
  choose T ht using localRep
  let C := fun i j => cut (productCompact K L) (productCompact (H i) (J j))
    (outerFun (P.weight i) (Q.weight j)) (outerFun_smooth (P.smooth i) (Q.smooth j))
    ((outerFun_support _ _).trans (preimage_mono (Set.prod_mono
      ((P.subordinate i).trans (hi i)) ((Q.subordinate j).trans (hj j)))))
  refine ⟨∑ i, ∑ j, (T i j).comp (C i j), ?_⟩
  intro x y φ he
  have hx := splitSum hK P x (fun i => I i (F i x)) (fun _ _ => rfl)
  have hy := splitSum hL Q y (fun j => W j (G j y)) (fun _ _ => rfl)
  rw [← hx, ← hy, map_sum B, LinearMap.sum_apply]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply ht i j (F i x) (G j y)
  intro z
  change (P.weight i (splitCoords a b z).1 * Q.weight j (splitCoords a b z).2) • φ z =
    (P.weight i (splitCoords a b z).1 • x (splitCoords a b z).1) *
    (Q.weight j (splitCoords a b z).2 • y (splitCoords a b z).2)
  rw [he]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

structure Patch where
  K : Compacts (Space a)
  L : Compacts (Space b)
  hK : (K : Set (Space a)) ⊆ X
  hL : (L : Set (Space b)) ⊆ Y
  T : Stage (productCompact K L) →L[ℂ] E
  rep : Represents B hK hL T

variable {B}

def inside {n : ℕ} (M : Compacts (Space n)) : Opens (Space n) :=
  ⟨interior (M : Set _), isOpen_interior⟩

def Patch.region (p : Patch B) := productOpen (inside p.K) (inside p.L)

omit [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] in
lemma Patch.sub (p : Patch B) :
    (p.region : Set (Space (a+b))) ⊆ (productCompact p.K p.L : Set (Space (a+b))) :=
  fun _ h => ⟨interior_subset h.1, interior_subset h.2⟩

abbrev Test (X : Opens (Space a)) (Y : Opens (Space b)) := TestSpace ℂ (productOpen X Y)

def Patch.eval (p : Patch B) (φ : Test X Y) (h : tsupport φ ⊆ p.region) : E :=
  p.T (.of_support_subset φ.contDiff ((subset_tsupport φ).trans (h.trans p.sub)))

omit [PolynormableSpace ℂ E] [CompleteSpace E] in
lemma Patch.agree (p q : Patch B) (φ : Test X Y)
    (hp : tsupport φ ⊆ p.region) (hq : tsupport φ ⊆ q.region) :
    p.eval φ hp = q.eval φ hq := by
  apply LocalKernel.overlap B p.hK p.hL q.hK q.hL p.T q.T p.rep q.rep
    (inside p.K ⊓ inside q.K) (inside p.L ⊓ inside q.L)
    (fun _ h => interior_subset h.1) (fun _ h => interior_subset h.2)
    (fun _ h => interior_subset h.1) (fun _ h => interior_subset h.2)
  · exact fun _ => rfl
  · exact fun _ h => ⟨⟨(hp h).1, (hq h).1⟩, ⟨(hp h).2, (hq h).2⟩⟩

variable (B)
include h₁ h₂

lemma coverPair {S : Set (Space a)} {R : Set (Space b)}
    (hs : IsCompact S) (hr : IsCompact R) (hx : S ⊆ X) (hy : R ⊆ Y) :
    ∃ p : Patch B, S ⊆ (inside p.K : Set _) ∧ R ⊆ (inside p.L : Set _) := by
  obtain ⟨K,hK,_,hi,h⟩ := exists_compact_closed_between hs X.isOpen hx
  obtain ⟨L,hL,_,hj,g⟩ := exists_compact_closed_between hr Y.isOpen hy
  obtain ⟨T,ht⟩ := onPair B h₁ h₂ (K := ⟨K,hK⟩) (L := ⟨L,hL⟩) h g
  exact ⟨⟨_,_,h,g,T,ht⟩,hi,hj⟩

lemma cover {S : Set (Space (a+b))} (hs : IsCompact S) (h : S ⊆ productOpen X Y) :
    ∃ p : Patch B, S ⊆ (p.region : Set _) := by
  obtain ⟨p,hx,hy⟩ := coverPair B h₁ h₂ (hs.image (splitCoords a b).continuous.fst)
    (hs.image (splitCoords a b).continuous.snd)
    (image_subset_iff.mpr fun _ hz => (h hz).1) (image_subset_iff.mpr fun _ hz => (h hz).2)
  exact ⟨p, fun _ hz => ⟨hx (mem_image_of_mem _ hz), hy (mem_image_of_mem _ hz)⟩⟩

/-- Choose values on interiors of compact pairs. Overlap compatibility lets
us use a single pair for all tests on any fixed support. -/
lemma glue :
    ∃ T : Test X Y →L[ℂ] E, ∀ (φ : Test X Y) (p : Patch B)
      (h : tsupport φ ⊆ p.region), T φ = p.eval φ h := by
  have ex (φ : Test X Y) : ∃ y : E, ∀ (p : Patch B) (h : tsupport φ ⊆ p.region),
      y = p.eval φ h := by
    obtain ⟨q,hq⟩ := cover B h₁ h₂ φ.hasCompactSupport φ.tsupport_subset
    exact ⟨q.eval φ hq, fun p hp => q.agree p φ hq hp⟩
  choose F hf using ex
  let A : Test X Y →ₗ[ℂ] E := {
    toFun := F
    map_add' := by
      intro x y
      have hx : IsCompact (tsupport x) := x.hasCompactSupport
      obtain ⟨p,hp⟩ := cover B h₁ h₂ (hx.union y.hasCompactSupport)
        (union_subset x.tsupport_subset y.tsupport_subset)
      rw [hf (x+y) p ((tsupport_add x y).trans hp), hf x p (subset_union_left.trans hp),
        hf y p (subset_union_right.trans hp)]
      unfold Patch.eval
      rw [← map_add]
      exact congrArg p.T (ContDiffMapSupportedIn.ext fun _ => rfl)
    map_smul' := by
      intro c x
      obtain ⟨p,hp⟩ := cover B h₁ h₂ x.hasCompactSupport x.tsupport_subset
      rw [hf (c • x) p ((tsupport_smul_subset_right (fun _ => c) x).trans hp), hf x p hp]
      unfold Patch.eval
      rw [RingHom.id_apply, ← map_smul]
      exact congrArg p.T (ContDiffMapSupportedIn.ext fun _ => rfl) }
  refine ⟨⟨A,?_⟩,hf⟩
  let := Module.restrictScalars ℝ ℂ E
  let := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : ContinuousSMul ℝ E :=
    ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  apply (TestFunction.continuous_iff_continuous_comp A).mpr
  intro M hm
  obtain ⟨p,hp⟩ := cover B h₁ h₂ M.isCompact hm
  let D : Stage M →L[ℂ] Stage (productCompact p.K p.L) := ContDiffMapSupportedIn.monoCLM ℂ
  apply (p.T.comp D).continuous.congr
  intro x
  change p.T (D x) = F (stageInclusion ℂ hm x)
  rw [hf _ p (x.tsupport_subset.trans hp)]
  unfold Patch.eval
  apply congrArg p.T
  apply ContDiffMapSupportedIn.ext
  intro z
  unfold D
  rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl, hp.trans p.sub⟩]
  rfl

omit h₁ h₂ in
theorem existence : OpenKernelSpec.existence := by
  intro a b X Y E _ _ _ _ _ _ _ B h₁ h₂
  obtain ⟨T,hT⟩ := glue B h₁ h₂
  have rep (f : TestSpace ℂ X) (g : TestSpace ℂ Y) (φ : Test X Y)
      (he : ∀ z, φ z = f (splitCoords a b z).1 * g (splitCoords a b z).2) :
      T φ = B f g := by
    obtain ⟨p,hx,hy⟩ := coverPair B h₁ h₂ f.hasCompactSupport g.hasCompactSupport
      f.tsupport_subset g.tsupport_subset
    have hp : tsupport φ ⊆ p.region := by
      rw [show (φ : Space (a+b) → ℂ) = outerFun f g from funext he]
      exact (outerFun_support f g).trans (preimage_mono (Set.prod_mono hx hy))
    let x : Stage p.K := .of_support_subset f.contDiff
      ((subset_tsupport f).trans (hx.trans interior_subset))
    let y : Stage p.L := .of_support_subset g.contDiff
      ((subset_tsupport g).trans (hy.trans interior_subset))
    rw [hT φ p hp]
    exact p.rep x y _ he
  refine ⟨T,rep,fun S hS => ?_⟩
  have sub : (productSpan X Y : Set _) ⊆ {x | S x = T x} := by
    intro x hx
    change S x = T x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f,g,h⟩ := hy
      exact (hS f g y h).trans (rep f g y h).symm
    | zero => simp
    | add x y _ _ ih jh => simp only [map_add, ih, jh]
    | smul r x _ ih => simp only [map_smul, ih]
  exact ContinuousLinearMap.ext fun x =>
    closure_minimal sub (isClosed_eq S.continuous T.continuous) (density X Y x)

end JointAnalysis.AN11.OpenKernel
