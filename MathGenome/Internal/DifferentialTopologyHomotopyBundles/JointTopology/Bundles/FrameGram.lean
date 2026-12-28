import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameGram
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Frames
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace JointTopology.Bundles.FrameGram
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open SmoothManifolds.FrameData Filter Topology
variable {n r : ℕ} {X K : Type} [TopologicalSpace X] [RCLike K]

private def unitVec (i : Fin r) : Std K r := Pi.single i 1

private lemma decompose (v : Std K r) :
    ∑ i, v i • (unitVec i : Std K r) = v := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, unitVec] using
    (Pi.basisFun K (Fin r)).sum_repr v

private lemma expandForm (g : Std K r → Std K r → K)
    (hs : ∀ u v, star (g u v) = g v u)
    (ha : ∀ u v w, g u (v + w) = g u v + g u w)
    (hm : ∀ u (c : K) v, g u (c • v) = c * g u v)
    (v w : Std K r) :
    g v w = ∑ i, w i * star (∑ j, v j * g (unitVec i) (unitVec j)) := by
  have right (a b : Std K r) : g a b = ∑ i, b i * g a (unitVec i) := by
    let L : Std K r →ₗ[K] K := ⟨⟨g a, ha a⟩, hm a⟩
    change L b = _
    rw [← decompose b, map_sum, decompose]
    exact Finset.sum_congr rfl fun i _ => map_smul L _ _
  rw [right v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← right, hs]

private def length (g : Std K r → Std K r → K) (v : Std K r) : K :=
  (Real.sqrt (RCLike.re (g v v)) : K)

/-- Use the fiber calculation on the trivial bundle over a point. -/
private lemma pointwise (g : Std K r → Std K r → K)
    (hs : ∀ u v, star (g u v) = g v u)
    (ha : ∀ u v w, g u (v + w) = g u v + g u w)
    (hm : ∀ u (c : K) v, g u (c • v) = c * g u v)
    (hp : ∀ v, v ≠ 0 → 0 < RCLike.re (g v v)) :
    ∃ (w : Fin r → Std K r) (b : GeneralLinear K r),
      (∀ i, length g (w i) ≠ 0) ∧
      (∀ i, w i = unitVec i - ∑ j ∈ Finset.Iio i,
        (g (w j) (unitVec i) / length g (w j) ^ 2) • w j) ∧
      (∀ i, b (unitVec i) = (length g (w i))⁻¹ • w i) ∧
      ∀ u v, g (b u) (b v) = pairing u v := by
  let V := VBundle.trivial K Unit r
  let m : V.Metric := {
    inner := fun _ => g
    symm := fun _ => hs
    add := fun _ => ha
    smul := fun _ => hm
    pos := fun _ => hp
    continuous := by
      let T := Bundle.Trivial Unit (Std K r)
      have hd := (FiberBundle.Prod.isInducing_diag (Std K r) T (Std K r) T).continuous
      have he := (Bundle.Trivial.homeomorphProd Unit (Std K r)).continuous.snd
      have h₁ : Continuous (fun p : (V.sum V).Total => (p.2.1 : Std K r)) := he.comp hd.fst
      have h₂ : Continuous (fun p : (V.sum V).Total => (p.2.2 : Std K r)) := he.comp hd.snd
      change Continuous (fun p : (V.sum V).Total => g p.2.1 p.2.2)
      refine Continuous.congr ?_ (fun p => (expandForm g hs ha hm (p.2.1 : Std K r) (p.2.2 : Std K r)).symm)
      apply continuous_finsetSum
      intro i _
      apply ((continuous_apply i).comp h₂).mul
      apply Continuous.star
      apply continuous_finsetSum
      intro j _
      exact ((continuous_apply j).comp h₁).mul continuous_const }
  exact gs_fiber V m () (LinearEquiv.refl K (Std K r))

variable {S : Manifold n .euclidean X} {U : Set X}
  {h : X → Std K r → Std K r → K}

private lemma smoothForm (hU : IsOpen U)
    (hs : ∀ x ∈ U, ∀ u v, star (h x u v) = h x v u)
    (ha : ∀ x ∈ U, ∀ u v w, h x u (v + w) = h x u v + h x u w)
    (hm : ∀ x ∈ U, ∀ u (c : K) v, h x u (c • v) = c * h x u v)
    (hh : ∀ v w, SmoothOnBase S (fun x => h x v w) U)
    {v w : X → Std K r} (hv : SmoothOnBase S v U) (hw : SmoothOnBase S w U) :
    SmoothOnBase S (fun x => h x (v x) (w x)) U := by
  intro p hp
  have coord {f : X → Std K r} (hf : SmoothOnBase S f U) (i : Fin r) :
      VectorSmoothAt S.smoothStructure.val (fun x => f x i) p :=
    VectorSmoothAt.postcomp (hf p hp)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => K) i).contDiff
  refine VectorSmoothAt.congr (f := fun x => ∑ i, w x i *
    star (∑ j, v x j * h x (unitVec i) (unitVec j))) ?_ ?_
  · apply VectorSmoothAt.sum
    intro i
    refine ((coord hw i).prod ?_).postcomp contDiff_mul
    refine VectorSmoothAt.postcomp (h := (RCLike.conjCLE : K ≃L[ℝ] K)) ?_
      (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.contDiff
    apply VectorSmoothAt.sum
    intro j
    exact ((coord hv j).prod (hh (unitVec i) (unitVec j) p hp)).postcomp contDiff_mul
  · filter_upwards [hU.mem_nhds hp] with x hx
    exact (expandForm _ (hs x hx) (ha x hx) (hm x hx) _ _).symm

private lemma smoothLength {v : X → Std K r}
    (hv : SmoothOnBase S (fun x => h x (v x) (v x)) U)
    (hn : ∀ x ∈ U, length (h x) (v x) ≠ 0) :
    SmoothOnBase S (fun x => length (h x) (v x)) U := by
  intro p hp
  have H := VectorSmoothAt.postcomp (hv p hp) RCLike.reCLM.contDiff
  have hz : RCLike.re (h p (v p) (v p)) ≠ 0 := by
    intro hz
    apply hn p hp
    simp [length, hz]
  have d : ContDiffOn ℝ (⊤ : ℕ∞) Real.sqrt {x : ℝ | x ≠ 0} :=
    contDiffOn_id.sqrt (fun _ hx => hx)
  exact (H.postcompOn (isOpen_ne_fun continuous_id continuous_const) hz d).postcomp
    (RCLike.ofRealCLM (K := K)).contDiff

private lemma invAt {f : X → K} {p : X}
    (hf : VectorSmoothAt S.smoothStructure.val f p) (hne : f p ≠ 0) :
    VectorSmoothAt S.smoothStructure.val (fun x => (f x)⁻¹) p :=
  hf.postcompOn (s := {z : K | z ≠ 0}) (h := fun z => z⁻¹)
    (isOpen_ne_fun continuous_id continuous_const) hne (contDiffOn_id.inv (fun _ hz => hz))

theorem result : statement := by
  classical
  intro n r X K _ _ S U hU h hs ha hm hp hh
  choose! w b hn hw hb ho using fun x (hx : x ∈ U) =>
    pointwise (h x) (hs x hx) (ha x hx) (hm x hx) (hp x hx)
  have hc (i : Fin r) : SmoothOnBase S (fun _ => (unitVec i : Std K r)) U :=
    fun p _ => VectorSmoothAt.const _ _ p
  have smoothW (i : Fin r) : SmoothOnBase S (fun x => w x i) U := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let term (j : Fin r) (x : X) :=
        (h x (w x j) (unitVec i) / length (h x) (w x j) ^ 2) • w x j
      intro p hpu
      refine VectorSmoothAt.congr (f := fun x => unitVec i -
        ∑ j : ↥(Finset.Iio i), term j.val x) ?_ ?_
      · refine (VectorSmoothAt.prod (hc i p hpu) ?_).postcomp
          (h := fun z : Std K r × Std K r => z.1 - z.2) (contDiff_fst.sub contDiff_snd)
        apply VectorSmoothAt.sum
        intro j
        have hj := ih j.val (Finset.mem_Iio.mp j.property)
        have H := smoothForm hU hs ha hm hh hj (hc i)
        have L := smoothLength (smoothForm hU hs ha hm hh hj hj)
          (fun x hx => hn x hx j.val)
        have Lp : VectorSmoothAt S.smoothStructure.val
            (fun x => length (h x) (w x j.val)) p := L p hpu
        have I := invAt (S := S) (Lp.postcomp (h := fun z => z ^ 2)
          (contDiff_id.pow 2)) (pow_ne_zero _ (hn p hpu j.val))
        dsimp only [term]
        simp only [div_eq_mul_inv]
        exact (((VectorSmoothAt.prod (H p hpu) I).postcomp contDiff_mul).prod
          (hj p hpu)).postcomp contDiff_smul
      · filter_upwards [hU.mem_nhds hpu] with x hx
        rw [hw x hx i]
        exact congrArg (unitVec i - ·)
          (Finset.sum_attach (Finset.Iio i) (fun j => term j x))
  have col (i : Fin r) : SmoothOnBase S (fun x => b x (unitVec i)) U := by
    have L := smoothLength (smoothForm hU hs ha hm hh (smoothW i) (smoothW i))
      (fun x hx => hn x hx i)
    intro p hpu
    have I := invAt (S := S) (f := fun x => length (h x) (w x i))
      (L p hpu) (hn p hpu i)
    refine ((I.prod (smoothW i p hpu)).postcomp contDiff_smul).congr ?_
    filter_upwards [hU.mem_nhds hpu] with x hx
    exact (hb x hx i).symm
  refine ⟨b, ho, ?_⟩
  intro v p hpu
  refine VectorSmoothAt.congr (f := fun x => ∑ i, v i • b x (unitVec i)) ?_ ?_
  · apply VectorSmoothAt.sum
    intro i
    exact ((VectorSmoothAt.const _ (v i) p).prod (col i p hpu)).postcomp contDiff_smul
  · exact Eventually.of_forall fun x => by
      simp only [← map_smul, ← map_sum, decompose]

end JointTopology.Bundles.FrameGram
