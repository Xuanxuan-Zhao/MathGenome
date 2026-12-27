import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BoxPartition
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_03

noncomputable section
open TopologicalSpace P102.U4 Filter Set ExpandedFA.PartIV.Periodic
open scoped Topology
namespace JointAnalysis.AN07
namespace Approximation

variable {d : ℕ} {Ω : Opens (Space d)} {S : Submodule ℂ (TestSpace ℂ Ω)}

def Approx (S : Submodule ℂ (TestSpace ℂ Ω)) (h : TestSpace ℂ Ω) : Prop :=
  ∃ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ Ω)
    (x : FixedSupport d ℂ K) (s : ℕ → FixedSupport d ℂ K),
    stageInclusion ℂ hK x = h ∧ (∀ n, stageInclusion ℂ hK (s n) ∈ S) ∧
    Tendsto s atTop (𝓝 x)

lemma enlarge {K L : Compacts (Space d)} (hK : (K : Set (Space d)) ⊆ Ω)
    (hL : (L : Set (Space d)) ⊆ Ω) (hle : K ≤ L) (x : FixedSupport d ℂ K) :
    stageInclusion ℂ hL (ContDiffMapSupportedIn.monoCLM ℂ x) = stageInclusion ℂ hK x := by
  apply TestFunction.ext
  intro z
  change ((ContDiffMapSupportedIn.monoCLM ℂ x : FixedSupport d ℂ L) : Space d → ℂ) z = x z
  rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl, hle⟩]

lemma add {u v : TestSpace ℂ Ω} (hu : Approx S u) (hv : Approx S v) : Approx S (u + v) := by
  obtain ⟨K,hK,x,s,rfl,hs,ht⟩ := hu
  obtain ⟨L,hL,y,t,rfl,hu,hv⟩ := hv
  have h : ((K ⊔ L : Compacts (Space d)) : Set (Space d)) ⊆ Ω := union_subset hK hL
  let A : FixedSupport d ℂ K →L[ℂ] FixedSupport d ℂ (K ⊔ L) :=
    ContDiffMapSupportedIn.monoCLM ℂ
  let B : FixedSupport d ℂ L →L[ℂ] FixedSupport d ℂ (K ⊔ L) :=
    ContDiffMapSupportedIn.monoCLM ℂ
  refine ⟨K ⊔ L, h, A x + B y, fun n => A (s n) + B (t n), ?_, ?_,
    (A.continuous.continuousAt.tendsto.comp ht).add (B.continuous.continuousAt.tendsto.comp hv)⟩
  · rw [map_add, show stageInclusion ℂ h (A x) = _ from enlarge hK h le_sup_left x,
      show stageInclusion ℂ h (B y) = _ from enlarge hL h le_sup_right y]
  · intro n
    rw [map_add, show stageInclusion ℂ h (A (s n)) = _ from enlarge hK h le_sup_left (s n),
      show stageInclusion ℂ h (B (t n)) = _ from enlarge hL h le_sup_right (t n)]
    exact S.add_mem (hs n) (hu n)

lemma sum {ι : Type} (F : Finset ι) (f : ι → TestSpace ℂ Ω)
    (hf : ∀ i, Approx S (f i)) : Approx S (∑ i ∈ F, f i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨⊥, empty_subset _, 0, fun _ => 0, map_zero _, fun _ => by simp, tendsto_const_nhds⟩
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i) ih

lemma series {ι : Type} [Countable ι] {K : Compacts (Space d)}
    (hK : (K : Set (Space d)) ⊆ Ω) {x : FixedSupport d ℂ K}
    {s : ι → FixedSupport d ℂ K} (hs : HasSum s x)
    (hm : ∀ i, stageInclusion ℂ hK (s i) ∈ S) :
    Approx S (stageInclusion ℂ hK x) := by
  obtain ⟨F, _, hF⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  refine ⟨K, hK, x, fun n => ∑ i ∈ F n, s i, rfl, ?_, hs.comp hF⟩
  intro n
  rw [map_sum]
  exact S.sum_mem fun i _ => hm i

lemma box {W : Set (Space d)} (P : CubePartition Ω W) (i : ↥P.centers) :
    ∃ (Q : PeriodBox d) (K : Compacts (Space d)),
      coordCube i.val (P.inner i) ⊆ (K : Set (Space d)) ∧
      (K : Set (Space d)) ⊆ Q.region ∧ (Q.region : Set (Space d)) ⊆ Ω := by
  let r := P.outer i
  have hr : 0 < r := (P.pos i).trans (P.lt i)
  let Q : PeriodBox d := ⟨fun j => i.val j - r, fun _ => 2*r, fun _ => by positivity⟩
  have he : (Q.region : Set (Space d)) = coordCube i.val r := by
    ext x
    change (∀ j, i.val j - r < x j ∧ x j < i.val j - r + 2*r) ↔
      dist x.ofLp i.val.ofLp < r
    rw [dist_pi_lt_iff hr]
    apply forall_congr'
    intro j
    rw [Real.dist_eq, abs_lt]
    change _ ↔ -r < x j - i.val j ∧ x j - i.val j < r
    constructor <;> intro h <;> constructor <;> linarith
  have hc := (P.compact i).of_isClosed_subset isClosed_closure
    ((P.nested i).trans subset_closure)
  refine ⟨Q, ⟨_, hc⟩, subset_closure, ?_, ?_⟩
  · rw [he]
    exact P.nested i
  · rw [he]
    exact subset_closure.trans (P.inside i)

lemma onBox {a b : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
    (Q : PeriodBox a) (R : PeriodBox b) (K : Compacts (Space a)) (L : Compacts (Space b))
    (hK : (K : Set (Space a)) ⊆ Q.region) (hL : (L : Set (Space b)) ⊆ R.region)
    (hQ : (Q.region : Set (Space a)) ⊆ U) (hR : (R.region : Set (Space b)) ⊆ V)
    (h : TestSpace ℂ (productOpen U V))
    (hh : tsupport h ⊆ (productCompact K L : Set (Space (a+b)))) :
    Approx (productSpan U V) h := by
  let φ : FixedSupport (a+b) ℂ (productCompact K L) :=
    .of_support_subset h.contDiff ((subset_tsupport h).trans hh)
  obtain ⟨H,J,f,g,u,v,c,t,_,hH,_,hJ,_,_,ht,_,_,hexp⟩ :=
    JointAnalysis.AN11.localDecomposition Q R K L hK hL
  obtain ⟨ψ,hψ,hs⟩ := (hexp φ).1
  have hHU := hH.trans hQ
  have hJV := hJ.trans hR
  have hM : (productCompact H J : Set (Space (a+b))) ⊆ productOpen U V :=
    fun _ hz => ⟨hHU hz.1, hJV hz.2⟩
  have he : stageInclusion ℂ hM ψ = h := TestFunction.ext hψ
  rw [← he]
  apply series hM hs
  intro p
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span
    ⟨stageInclusion ℂ hHU (f p.1), stageInclusion ℂ hJV (g p.2), ht p⟩

end Approximation

theorem productApproximation : Expected.productApproximation := by
  intro a b U V h
  obtain ⟨P,Q,t,he,ht⟩ := existsBoxPartition a b ℂ U V h
  change Approximation.Approx (productSpan U V) h
  rw [he]
  apply Approximation.sum
  intro i
  apply Approximation.sum
  intro j
  obtain ⟨A,K,hi,hK,hA⟩ := Approximation.box P i
  obtain ⟨B,L,hj,hL,hB⟩ := Approximation.box Q j
  apply Approximation.onBox A B K L hK hL hA hB
  exact (ht i j).2.trans (preimage_mono (Set.prod_mono hi hj))

end JointAnalysis.AN07
