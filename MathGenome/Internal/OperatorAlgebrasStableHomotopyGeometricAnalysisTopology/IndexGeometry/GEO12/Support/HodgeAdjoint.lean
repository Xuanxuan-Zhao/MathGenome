import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HodgeAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HodgeSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamSquare
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped Manifold ContDiff
open Filter Topology
namespace IndexGeometry.GEO12.Support.HodgeAdjoint
open Geometry Forms Exterior HodgeSquare Transport.Native
variable {M : Manifold} {U : Set M} {g : RiemannianMetric M} {x : M}
  {E : SmoothBundle M ℂ} {q p : ℕ}

open Module
set_option maxHeartbeats 800000

lemma frameStep (b : Frame M x) (k : Fin M.dim) (r : ℝ) (hr : r ≠ 0)
    (c : Fin M.dim → ℝ) :
    ∃ d : Frame M x, ∀ i, d i = if i = k then r • b k else b i - c i • b k := by
  let v := fun i => if i = k then r • b k else b i - c i • b k
  let S := Submodule.span ℝ (Set.range v)
  have hv (i) : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hk : b k ∈ S := by
    simpa [v,inv_smul_smul₀ hr] using S.smul_mem r⁻¹ (hv k)
  have hs : ⊤ ≤ S := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i = k
    · exact h.symm ▸ hk
    · simpa [v,h] using S.add_mem (hv i) (S.smul_mem (c i) hk)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hs (finrank_eq_card_basis b).symm, by simp [v]⟩

/-- Orthogonalize each selected vector against all remaining vectors, maintaining a basis on U. -/
lemma partialFrame (g : RiemannianMetric M) (ho : IsOpen U)
    (b₀ : ∀ y : M, Frame M y) (hb₀ : FrameOn M U b₀) (s : Finset (Fin M.dim)) :
    ∃ b : ∀ y : M, Frame M y, FrameOn M U b ∧
      ∀ y ∈ U, ∀ i ∈ s, ∀ j, g.g y (b y i) (b y j) = if i=j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨b₀,hb₀,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨b,hb,H⟩ := ih
    let a := fun y => g.g y (b y k) (b y k)
    let r := fun y => (Real.sqrt (a y))⁻¹
    let c := fun y i => (a y)⁻¹ * g.g y (b y k) (b y i)
    have pos (y) : 0 < a y := g.positive y _ ((b y).ne_zero k)
    have hr (y) : r y ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (pos y))).ne'
    choose d hd using fun y => frameStep (b y) k (r y) (hr y) (c y)
    refine ⟨d,?_,?_⟩
    · have ha : ScalarOn M U a := g.smooth U ho _ _ (hb k) (hb k)
      have hs : ScalarOn M U (fun y => Real.sqrt (a y)) := by
        intro y hy
        exact ((contDiffAt_id (𝕜 := ℝ) (x := a y) (n := ∞)).sqrt (pos y).ne').comp_contMDiffWithinAt (ha y hy)
      intro i
      simp_rw [hd]
      by_cases hi : i = k
      · simp only [ite_eq_left hi]
        exact (hs.inv₀ (fun y _ => (Real.sqrt_pos.mpr (pos y)).ne')).smul_section (hb k)
      · simp only [ite_eq_right hi]
        have hc : ScalarOn M U (fun y => c y i) :=
          (ha.inv₀ (fun y _ => (pos y).ne')).mul (g.smooth U ho _ _ (hb k) (hb i))
        exact (hb i).sub_section (hc.smul_section (hb k))
    · intro y hy i hi j
      have hp := pos y
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [hd,hd,ite_eq_left rfl]
        by_cases h : j = i
        · subst j
          simp only [ite_true,map_smul,LinearMap.smul_apply,smul_eq_mul]
          change r y * (r y * a y) = 1
          unfold r
          field_simp
          rw [Real.sq_sqrt hp.le]
        · rw [ite_eq_right h,ite_eq_right (Ne.symm h),map_smul,LinearMap.smul_apply,map_sub,map_smul]
          simp only [smul_eq_mul,c,show g.g y (b y i) (b y i) = a y from rfl]
          field_simp
          ring
      · have ne : i ≠ k := fun e => hk (e ▸ hi)
        have hz := H y hy i hi k
        rw [ite_eq_right ne] at hz
        have hc : c y i = 0 := by simp [c,g.symm y (b y k) (b y i),hz]
        rw [hd,hd,ite_eq_right ne,hc,zero_smul,sub_zero]
        by_cases h : j = k
        · subst j
          simp [ne,hz]
        · simp [h,hz,H y hy i hi j]

lemma localFrameON (g : RiemannianMetric M) (x : M) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ b : ∀ y : M, Frame M y,
      FrameOn M V b ∧ ∀ y ∈ V, orthonormal g y (b y) := by
  classical
  let t := trivializationAt (Model M) (Tangent M) x
  let a := Pi.basisFun ℝ (Fin M.dim)
  let b := fun y => if h : y ∈ t.baseSet then t.basisAt a h else basis y
  have hb : FrameOn M t.baseSet b := by
    intro i
    have he : VectorFieldOn M t.baseSet (t.localFrame a i) :=
      t.contMDiffOn_localFrame_baseSet ∞ a i
    apply ContMDiffOn.congr he
    intro y hy
    simp [b,hy]
  obtain ⟨d,hd,H⟩ := partialFrame g t.open_baseSet b hb Finset.univ
  exact ⟨_,t.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,d,hd,
    fun y hy => on_iff.mpr fun i => H y hy i (Finset.mem_univ i)⟩

lemma signSmooth (o : Orientation M) (ho : IsOpen U) {b : ∀ y : M, Frame M y}
    (hb : FrameOn M U b) : ScalarOn M U (fun y => o.sign y (b y)) := by
  intro y hy
  have hn := ((o.continuous U ho b hb).continuousAt (ho.mem_nhds hy)).eventually_ne
    (show o.sign y (b y) ≠ -o.sign y (b y) by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp (o.unit y (b y)) with h|h <;> norm_num [h])
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c := o.sign y (b y))).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  change o.sign z (b z) ≠ -o.sign y (b y) at hz
  have hu := abs_eq_abs.mp ((o.unit z (b z)).trans (o.unit y (b y)).symm)
  exact hu.resolve_right hz

def component (E : SmoothBundle M ℂ) (a : M) (i : Fin E.rank) (y : M) :
    letI := Module.restrictScalars ℝ ℂ (E.fiber y)
    E.fiber y →ₗ[ℝ] ℂ :=
  letI := Module.restrictScalars ℝ ℂ (E.fiber y)
  { toFun := fun v => E.coord a y v i
    map_add' := by intros; simp
    map_smul' := by
      intro r v
      change E.coord a y ((r : ℂ) • v) i = r • E.coord a y v i
      rw [map_smul,Pi.smul_apply,Complex.real_smul,smul_eq_mul] }

/-- Use local orthonormal frames to evaluate the star on injective tuples, then expand by multilinearity. -/
lemma smoothStar (o : Orientation M) (e : q+p=M.dim)
    {α : BundleForm E q} {β : BundleForm E p} (ha : SmoothForm α)
    (h : ∀ y, @hodgeStar M g o y (E.fiber y) _
      (Module.restrictScalars ℝ ℂ (E.fiber y)) q p e (α y) (β y)) :
    SmoothForm β := by
  intro W hw X hX a i z hz
  obtain ⟨V,hv,hzv,b,hb,ho⟩ := localFrameON g z
  let U := W ∩ V ∩ E.patch a
  have hu : IsOpen U := (hw.inter hv).inter (E.opened a)
  have hn : U ∈ 𝓝 z := hu.mem_nhds ⟨⟨hz.1,hzv⟩,hz.2⟩
  let f := fun (t : Fin p → Fin M.dim) (y : M) =>
    component E a i y (β y (b y ∘ t))
  have hf (t) : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (f t) z := by
    by_cases ht : Function.Injective t
    · let R := fun j : Fin p => Fin.cast e (Fin.natAdd q j)
      have hr : Function.Injective R := by
        intro j k he
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : q+j.val = q+k.val))
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair R t hr ht
      let c := fun y => (b y).reindex σ.symm
      have hc : FrameOn M V c := by
        intro j
        simpa [c] using hb (σ j)
      let Y : Fin q → TangentField M := fun j y => c y (Fin.cast e (Fin.castAdd p j))
      have hs := (signSmooth o hv hc).contMDiffAt (hv.mem_nhds hzv)
      have hy := (ha V hv Y (fun j => hc _) a i).contMDiffAt
        ((hv.inter (E.opened a)).mem_nhds ⟨hzv,hz.2⟩)
      apply (hs.smul hy).congr_of_eventuallyEq
      filter_upwards [hv.mem_nhds hzv] with y hyy
      have he : b y ∘ t = fun j => c y (Fin.cast e (Fin.natAdd q j)) := by
        funext j
        change b y (t j) = c y (R j)
        simp [c,hσ]
      let := Module.restrictScalars ℝ ℂ (E.fiber y)
      unfold f
      rw [he,h y (c y) (reindexON (ho y hyy) σ),map_smul]
      rfl
    · apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards with y
      let := Module.restrictScalars ℝ ℂ (E.fiber y)
      unfold f
      rw [(β y).map_eq_zero_of_not_injective _ (fun hi => ht hi.of_comp),map_zero]
  let w := fun (t : Fin p → Fin M.dim) (y : M) =>
    ∏ j, g.g y (b y (t j)) (X j y)
  have hw' (t) : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (w t) z := by
    apply ContMDiffAt.prod
    intro j _
    exact (g.smooth U hu _ _ ((hb (t j)).mono fun _ hy => hy.1.2)
      ((hX j).mono fun _ hy => hy.1.1)).contMDiffAt hn
  apply ContMDiffAt.contMDiffWithinAt
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => ∑ t, w t y • f t y) z :=
    ContMDiffAt.sum fun t _ => (hw' t).smul (hf t)
  apply H.congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hzv] with y hy
  let := Module.restrictScalars ℝ ℂ (E.fiber y)
  change component E a i y (β y (fun j => X j y)) = _
  rw [expand (β y) (b y),map_sum]
  simp only [coord (ho y hy),map_smul]
  rfl

theorem existsStarGraph (g : RiemannianMetric M) (o : Orientation M)
    (e : q+p=M.dim) (α : BundleForm E q) (ha : SmoothForm α) :
    ∃ β : BundleForm E p, StarGraph g o e α β := by
  choose β h using fun y => @existsStar M (E.fiber y) _
    (Module.restrictScalars ℝ ℂ (E.fiber y)) q p g o y e (α y)
  exact ⟨β,smoothStar o e ha h,h⟩

theorem starDerivative (hc : Closed M) (g : RiemannianMetric M) (o : Orientation M)
    (D : E.Connection) (hf : Flat D) (e : q+1+p=M.dim)
    (α : BundleForm E (q+1)) (ha : SmoothForm α) :
    ∃ (β : BundleForm E p) (γ : BundleForm E (p+1)) (δ : BundleForm E q),
      StarGraph g o e α β ∧ CovariantExterior D β γ ∧ StarGraph g o (by omega) γ δ := by
  obtain ⟨β,hb⟩ := existsStarGraph g o e α ha
  obtain ⟨γ,⟨hg,_⟩,_⟩ := DeRhamSquare.flatSquare hc D hf β hb.1
  obtain ⟨δ,hd⟩ := existsStarGraph (p := q) g o (by omega) γ hg.2.1
  exact ⟨β,γ,δ,hb,hg,hd⟩

lemma adjointSign (e : q+1+p=M.dim) :
    (-1:ℂ)^(M.dim*(q+2)+1) = -((-1:ℂ)^q * (-1:ℂ)^((p+1)*q)) := by
  rw [← e,show (q+1+p)*(q+2)+1 = q+(p+1)*q+1+q*(q+1)+2*(p+1) by ring,
    pow_add,pow_mul,show (-1:ℂ)^2 = 1 by norm_num,one_pow,mul_one,pow_add,
    (Nat.even_mul_succ_self q).neg_one_pow,mul_one,pow_succ,pow_add,mul_neg_one]

def herm (h : E.Metric) (x : M) :
    letI := Module.restrictScalars ℝ ℂ (E.fiber x)
    E.fiber x →ₗ[ℝ] E.fiber x →ₗ[ℝ] ℂ :=
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  LinearMap.mk₂ ℝ (h.h x) (h.add x)
    (by
      intro r v w
      change h.h x ((r:ℂ) • v) w = r • h.h x v w
      rw [h.linear,Complex.real_smul])
    (by
      intro v w z
      rw [h.hermitian x (w+z) v,h.add,star_add,← h.hermitian,← h.hermitian])
    (by
      intro r v w
      change h.h x v ((r:ℂ) • w) = r • h.h x v w
      rw [h.hermitian x ((r:ℂ) • w) v,h.linear,star_mul,← h.hermitian x w v,
        Complex.real_smul]
      simp [mul_comm])

def contraction (h : E.Metric) (α β : BundleForm E q) (x : M) (b : Frame M x) :=
  ∑ t : Fin q → Fin M.dim, herm h x (α x (b ∘ t)) (β x (b ∘ t))

lemma frameInvariant (h : E.Metric) (α β : BundleForm E q)
    {b c : Frame M x} (hb : orthonormal g x b) (hc : orthonormal g x c) :
    contraction h α β x b = contraction h α β x c := by
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  unfold contraction
  simp_rw [expand (α x) c (b ∘ _),map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [expand (β x) b (c ∘ s),map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [map_smul,LinearMap.smul_apply,Function.comp_apply,coord hb,coord hc]
  exact congrArg (fun r : ℝ => r • herm h x (α x (c ∘ s)) (β x (b ∘ t)))
    (Finset.prod_congr rfl fun i _ => g.symm x _ _)

lemma contractionSmooth (h : E.Metric) {α β : BundleForm E q}
    (ha : SmoothForm α) (hb : SmoothForm β) (b : ∀ y : M, Frame M y)
    (ho : ∀ y, orthonormal g y (b y)) :
    ScalarOn M Set.univ (fun y => contraction h α β y (b y)) := by
  intro z _
  obtain ⟨V,hv,hz,c,hs,hc⟩ := localFrameON g z
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => contraction h α β y (c y)) z := by
    unfold contraction
    apply ContMDiffAt.sum
    intro t _
    let X : Fin q → TangentField M := fun j y => c y (t j)
    exact (h.smooth V hv _ _ (ha V hv X (fun j => hs (t j)))
      (hb V hv X (fun j => hs (t j)))).contMDiffAt (hv.mem_nhds hz)
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [hv.mem_nhds hz] with y hy
  exact frameInvariant h α β (ho y) (hc y hy)

variable {n : ℕ}

/-- Unnormalized alternation of the Hermitian pairing, regarded as real bilinear. -/
def wedgeSum (h : E.Metric) (e : q+p=n) (α : BundleForm E q) (β : BundleForm E p) :
    ScalarForm M ℂ n := fun y =>
  letI := Module.restrictScalars ℝ ℂ (E.fiber y)
  let m := MultilinearMap.domCoprod (α y).toMultilinearMap (β y).toMultilinearMap
  let L := TensorProduct.lift (herm h y)
  (L.compMultilinearMap (m.domDomCongr (finSumFinEquiv.trans (finCongr e)))).alternatization

lemma wedgeSum_apply (h : E.Metric) (e : q+p=n) (α : BundleForm E q) (β : BundleForm E p)
    (v : Fin n → Tangent M x) :
    wedgeSum h e α β x v = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
      h.h x (α x (fun i => v (σ (Fin.cast e (Fin.castAdd p i)))))
        (β x (fun j => v (σ (Fin.cast e (Fin.natAdd q j))))) := by
  unfold wedgeSum
  rw [MultilinearMap.alternatization_apply]
  rfl

lemma wedgeSmooth (h : E.Metric) (e : q+p=n) {α : BundleForm E q} {β : BundleForm E p}
    (ha : SmoothForm α) (hb : SmoothForm β) : SmoothScalar (wedgeSum h e α β) := by
  intro V hv X hX y hy
  simp_rw [wedgeSum_apply]
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.sum
  intro σ _
  let A := fun i : Fin q => X (σ (Fin.cast e (Fin.castAdd p i)))
  let B := fun j : Fin p => X (σ (Fin.cast e (Fin.natAdd q j)))
  have H := (h.smooth V hv _ _ (ha V hv A (fun _ => hX _))
    (hb V hv B (fun _ => hX _))).contMDiffAt (hv.mem_nhds hy)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · rw [hs]
    simp only [one_smul]
    exact H
  · rw [hs]
    simp [Units.smul_def]
    exact H.neg

lemma wedgeStarFrame (h : E.Metric) (o : Orientation M) (e : q+p=M.dim)
    (u α : BundleForm E q) {β : BundleForm E p} (hs : StarGraph g o e α β)
    {b : Frame M x} (hb : orthonormal g x b) :
    wedgeSum h e u β x b = o.sign x b •
      ∑ σ : Equiv.Perm (Fin M.dim),
        h.h x (u x (fun i => b (σ (Fin.cast e (Fin.castAdd p i)))))
          (α x (fun i => b (σ (Fin.cast e (Fin.castAdd p i))))) := by
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  rw [wedgeSum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let c := b.reindex σ.symm
  have H := hs.2 x c (reindexON hb σ)
  have hc : ⇑c = ⇑b ∘ σ := by funext i; simp [c]
  rw [← vol o hb (show orthonormal g x c from reindexON hb σ)] at H
  simp only [hc,Function.comp_apply,b.det.map_perm,Module.Basis.det_self] at H
  rw [H]
  change _ • herm h x _ (_ • _) = _ • herm h x _ _
  rw [map_smul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ <;> simp [hσ]

/-- Each injective tuple has p! completions. Noninjective tuples have zero weight. -/
lemma countExtensions (A : (Fin q ⊕ Fin p) ≃ Fin n)
    (F : (Fin q → Fin n) → ℂ) (hF : ∀ t, ¬Function.Injective t → F t = 0) :
    (∑ σ : Equiv.Perm (Fin n), F (fun i => σ (A (.inl i)))) =
      (p.factorial : ℂ) * ∑ t, F t := by
  classical
  let L := fun i => A (.inl i)
  have hl : Function.Injective L := A.injective.comp Sum.inl_injective
  have expandSum (σ : Equiv.Perm (Fin n)) :
      F (σ ∘ L) = ∑ t, if σ ∘ L = t then F t else 0 := by simp
  change (∑ σ : Equiv.Perm (Fin n), F (σ ∘ L)) = _
  simp_rw [expandSum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : Function.Injective t
  · obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair L t hl ht
    let G := fun ρ : Equiv.Perm (Fin p) =>
      A.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin q)) ρ).trans (A.trans τ))
    have left (ρ i) : G ρ (L i) = t i := by simp [G,L,show ∀ i, τ (A (.inl i)) = t i from hτ]
    have right (ρ j) : G ρ (A (.inr j)) = τ (A (.inr (ρ j))) := by simp [G]
    have hg : Function.Injective G := by
      intro ρ μ he
      apply Equiv.ext
      intro j
      have he' := DFunLike.congr_fun he (A (.inr j))
      rw [right,right] at he'
      exact Sum.inr.inj (A.injective (τ.injective he'))
    have aux : (∑ _ : Equiv.Perm (Fin p), F t) =
        ∑ σ : Equiv.Perm (Fin n), if σ ∘ L = t then F t else 0 := by
      refine Fintype.sum_of_injective G hg _ _ ?_ ?_
      · intro σ hσ
        split
        · rename_i he
          exfalso
          have H (j : Fin p) : ∃ k, τ (A (.inr k)) = σ (A (.inr j)) := by
            obtain ⟨i,hi⟩ := (A.trans τ).surjective (σ (A (.inr j)))
            cases i with
            | inr k => exact ⟨k,hi⟩
            | inl i =>
              change τ (L i) = _ at hi
              rw [hτ,← he] at hi
              have hh : Sum.inl i = Sum.inr j := A.injective (σ.injective hi)
              contradiction
          choose f hf using H
          have hi : Function.Injective f := by
            intro i j hij
            have h := hf i
            rw [hij,hf] at h
            exact (Sum.inr.inj (A.injective (σ.injective h))).symm
          let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
          apply hσ
          refine ⟨ρ,Equiv.ext fun a => ?_⟩
          obtain ⟨i,rfl⟩ := A.surjective a
          cases i with
          | inl i => exact (left ρ i).trans (congrFun he i).symm
          | inr j => exact (right ρ j).trans (hf j)
        · rfl
      · intro ρ
        simp [show G ρ ∘ L = t from funext (left ρ)]
    rw [← aux]
    simp [Fintype.card_perm]
  · simp [hF t ht]

/-- Convert the signed determinant in an orthonormal frame to the chart volume density. -/
lemma chartWeight (o : Orientation M) (a : M) {b : Frame M x}
    (hb : orthonormal g x b) :
    chartSign o a x * b.det (chartFrame a x) * o.sign x b = Integration.weight g a x := by
  let v := chartFrame a x
  have hg : Matrix.of (fun i j => g.g x (v i) (v j)) =
      (b.toMatrix v).transpose * b.toMatrix v := by
    ext i j
    simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Basis.toMatrix_apply]
    conv => lhs; rw [← b.sum_repr (v i)]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul,coord hb (v j)]
  have hw : Integration.weight g a x = |b.det v| := by
    unfold Integration.weight
    rw [hg,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs,Basis.det_apply]
  let d := basis x
  have he : b.det v = b.det d * d.det v := by
    rw [Basis.det_apply,Basis.det_apply,Basis.det_apply,← Matrix.det_mul,
      Basis.toMatrix_mul_toMatrix]
  change ((if 0 < d.det v then 1 else -1) * o.sign x d) * b.det v * o.sign x b = _
  rw [hw,he,abs_mul,o.change x b d,← Basis.det_apply]
  have hu : o.sign x b ^ 2 = 1 := by rw [← sq_abs,o.unit,one_pow]
  have aux (r : ℝ) : (if 0 < r then (1:ℝ) else -1) * r = |r| := by
    split
    · rename_i h; rw [one_mul,abs_of_pos h]
    · rename_i h; rw [neg_one_mul,abs_of_nonpos (le_of_not_gt h)]
  calc
    _ = ((if 0 < b.det d then (1:ℝ) else -1) * b.det d) *
        ((if 0 < d.det v then (1:ℝ) else -1) * d.det v) * o.sign x b ^ 2 := by ring
    _ = _ := by rw [aux,aux,hu,mul_one]

lemma topTransform (b : Frame M x) (f : FormAt x ℂ M.dim) (v : Fin M.dim → Tangent M x) :
    f v = b.det v • f b := by
  have H (L : ℂ →ₗ[ℝ] ℝ) : L (f v) = b.det v * L (f b) := by
    have h := congrArg (fun a : FormAt x ℝ M.dim => a v)
      ((L.compAlternatingMap f).eq_smul_basis_det b)
    simpa [mul_comm] using h
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]; exact H Complex.reCLM.toLinearMap
  · rw [Complex.smul_im,smul_eq_mul]; exact H Complex.imCLM.toLinearMap

def wedge (h : E.Metric) (e : q+p=n) (α : BundleForm E q) (β : BundleForm E p) :
    ScalarForm M ℂ n := fun y =>
  ((q.factorial:ℝ) * p.factorial)⁻¹ • wedgeSum h e α β y

lemma wedgePair (h : E.Metric) (o : Orientation M) (e : q+p=M.dim)
    (u α : BundleForm E q) {β : BundleForm E p} (hs : StarGraph g o e α β)
    {b : Frame M x} (hb : orthonormal g x b) (a : M) :
    chartSign o a x • wedge h e u β x (chartFrame a x) =
      (Integration.weight g a x : ℂ) * (q.factorial : ℂ)⁻¹ * contraction h u α x b := by
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  let F := fun t : Fin q → Fin M.dim => h.h x (u x (b ∘ t)) (α x (b ∘ t))
  have hz (t) (ht : ¬Function.Injective t) : F t = 0 := by
    change herm h x (u x (b ∘ t)) (α x (b ∘ t)) = 0
    rw [(α x).map_eq_zero_of_not_injective _ (fun hi => ht hi.of_comp),map_zero]
  have H := countExtensions (finSumFinEquiv.trans (finCongr e)) F hz
  rw [topTransform b, wedge,smul_apply,wedgeStarFrame h o e u α hs hb]
  change _ • (_ • (_ • (_ • (∑ σ : Equiv.Perm (Fin M.dim),

    F (fun i => σ (Fin.cast e (Fin.castAdd p i))))))) = _ * ∑ t, F t
  change (∑ σ : Equiv.Perm (Fin M.dim), F (fun i => σ (Fin.cast e (Fin.castAdd p i)))) = _ at H
  rw [H,← chartWeight o a hb]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp [show (p.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_pos p).ne']

lemma integralWedge (h : E.Metric) (o : Orientation M) (e : q+p=M.dim)
    (u α : BundleForm E q) {β : BundleForm E p} (hs : StarGraph g o e α β)
    (P : ChartPartition M) (b : ∀ y : M, Frame M y) (hb : ∀ y, orthonormal g y (b y)) :
    Geometry.integrateForm o P (wedge h e u β) = L2 g h P b u α := by
  unfold Geometry.integrateForm L2
  apply tsum_congr
  intro i
  dsimp only
  simp_rw [fun y => wedgePair h o e u α hs (hb y) (P.center i)]
  rfl

lemma integralSecond (h : E.Metric) (o : Orientation M) (e : p+1+q=M.dim)
    (u : BundleForm E q) (γ : BundleForm E (p+1)) {δ : BundleForm E q}
    (hs : StarGraph g o e γ δ) (hsm : SmoothForm γ) (P : ChartPartition M) (b : ∀ y : M, Frame M y)
    (hb : ∀ y, orthonormal g y (b y)) :
    Geometry.integrateForm o P (wedge h (by omega) u γ) =
      (-1:ℂ)^((p+1)*q) * L2 g h P b u δ := by
  have hγ : ∀ y, @hodgeStar M g o y (E.fiber y) _
      (Module.restrictScalars ℝ ℂ (E.fiber y)) (p+1) q e (γ y) (δ y) := hs.2
  let ε := (-1:ℝ)^((p+1)*q)
  have he : ε * ε = 1 := by
    unfold ε
    rw [← mul_pow]
    norm_num
  have H (y : M) : @hodgeStar M g o y (E.fiber y) _
      (Module.restrictScalars ℝ ℂ (E.fiber y)) q (p+1) (by omega)
      ((ε:ℂ) • δ y) (γ y) := by
    let := Module.restrictScalars ℝ ℂ (E.fiber y)
    intro c hc
    have S := square o e (γ y) (hγ y) c hc
    change _ = _ • (ε • δ y) _
    rw [smul_apply,smul_comm,← S,smul_apply,smul_smul,show ε * (-1:ℝ)^((p+1)*q) = 1 from he,one_smul]
  have H' : StarGraph g o (by omega) (fun y => (ε:ℂ) • δ y) γ := by
    exact ⟨hsm,H⟩
  rw [integralWedge h o _ u _ H' P b hb]
  unfold L2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext z
  have hh (y : M) (s t : E.fiber y) :
      h.h y s ((ε:ℂ) • t) = (-1:ℂ)^((p+1)*q) * h.h y s t := by
    rw [h.hermitian y ((ε:ℂ) • t) s,h.linear,star_mul,← h.hermitian y t s]
    simp [ε,mul_comm]
  simp only [smul_apply,hh,← Finset.mul_sum]
  ring

theorem adjointOfParts
    (parts : ∀ {M : Manifold}, Closed M → ∀ (o : Orientation M)
      {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric),
      Integration.Compatible D h → ∀ {q p : ℕ} (e : q+1+p=M.dim)
      (u : BundleForm E q) (v : BundleForm E (q+1)) (β : BundleForm E p)
      (γ : BundleForm E (p+1)), CovariantExterior D u v → CovariantExterior D β γ →
      ∀ P, Geometry.integrateForm o P (wedge h e v β) + (-1:ℂ)^q *
        Geometry.integrateForm o P (wedge h (by omega) u γ) = 0) :
    Specs.IndexGeometry.GEO12.HodgeAdjoint.starAdjoint := by
  intro M hc g o E D h hf hh q p e α ha
  obtain ⟨β,γ,δ,hb,hg,hd⟩ := starDerivative hc g o D hf e α ha
  refine ⟨β,γ,δ,hb,hg,hd,?_⟩
  intro P b ho u v hu
  have H := parts hc o D h hh e u v β γ hu hg P
  rw [integralWedge h o e v α hb P b ho,integralSecond h o _ u γ hd hg.2.1 P b ho] at H
  rw [adjointSign e,neg_mul,mul_assoc]
  exact eq_neg_of_add_eq_zero_left H

open SmoothManifolds SmoothManifolds.BoundaryData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.GlobalIntegrationData SmoothManifolds.TangentBundleData

lemma closedBoundary (hc : Closed M) : BoundaryData.intrinsicBoundary M.presentation = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have h := (M.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
    (show y ∉ M.model.boundary M by simp [hc.2])
  change extChartAt M.model y y ∈ interior (Set.range M.model) at h
  rw [AtlasComparison.extValue,AtlasComparison.modelRange] at h
  exact (Set.disjoint_left.mp (disjoint_compl_left :
      Disjoint (BoundaryData.intrinsicBoundary M.presentation)ᶜ (BoundaryData.intrinsicBoundary M.presentation)))
    (by rw [compl_intrinsicBoundary]; exact ⟨_,M.compatible (chart_mem_atlas _ y),
      mem_chart_source _ y,h⟩) hy

/-- Stokes on a closed presentation, with an explicit cast from the derivative degree to the dimension. -/
lemma stokesReal {X : Type} [TopologicalSpace X] [CompactSpace X] {a : ModelKind}
    {k : ℕ} (S : SmoothManifold n a X) (hn : k+1=n)
    (C : CotangentBundle S) (o : OrientationData.Orientation S)
    (I : CompactTopForm S → ℝ) (hI : IsIntegral o I)
    (hc : BoundaryData.intrinsicBoundary S = ∅)
    (w : ExteriorData.Field S k) (hw : IsRegularField C 1 k w) :
    ∃ (η : ExteriorData.Field S (k+1)) (T : CompactTopForm S),
      HasExteriorDerivative C w η ∧ I T = 0 ∧
      ∀ x (v : Fin n → TangentData.TangentSpace S x),
        ExteriorData.evaluate _ n (T.field x) v =
          ExteriorData.evaluate _ (k+1) (η x) (v ∘ Fin.cast hn) := by
  subst n
  obtain ⟨⟨B,hB⟩,hb⟩ := BoundaryOrientations.boundary_orientation S o
  obtain ⟨b,⟨hbo,_⟩,_⟩ := hb B hB
  obtain ⟨A⟩ := BundleOperations.exists_cotangent B
  obtain ⟨J,hJ,_⟩ := GlobalIntegrationResults.exists_integral B b
  have empty (p : BoundaryData.intrinsicBoundary S) : False := by
    have := p.property
    simp [hc] at this
  obtain ⟨T,R,hT,_,_,h⟩ := StokesResults.stokes S C B A hB o b hbo
    (fun p => (empty p).elim) (fun p => (empty p).elim) I J hI hJ w hw
    (StokesResults.compact_support S k w)
  exact ⟨T.field,T,hT,h.trans (StokesResults.empty_boundary_integral S B b J hJ hc R),
    fun _ _ => rfl⟩

open Atlas

def Represents (L : ℂ →L[ℝ] ℝ) (α : ScalarForm M ℂ M.dim)
    (T : CompactTopForm M.presentation) : Prop :=
  ∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) M.dim (T.field x) v =
    L (α x (fun i => (tangentEquiv M x).symm (v i)))

lemma representsExists (hc : Closed M) (C : CotangentBundle M.presentation)
    (L : ℂ →L[ℝ] ℝ) {α : ScalarForm M ℂ M.dim} (ha : SmoothScalar α) :
    ∃ T, Represents L α T := by
  let : CompactSpace M := hc.1
  obtain ⟨w,hr,_,hw,_⟩ := Integration.formTransport M C M.dim ℂ L α ha
  exact ⟨⟨w,StokesResults.continuous_top_of_coefficients C w
    (ExteriorDerivativeResults.regular_continuous C M.dim 1 w hr),
    StokesResults.compact_support M.presentation M.dim w⟩,hw⟩

lemma Represents.chart {L : ℂ →L[ℝ] ℝ} {α : ScalarForm M ℂ M.dim}
    {T : CompactTopForm M.presentation} (h : Represents L α T)
    (K : FiberCoordinates M.presentation) (a y : M) (hy : y ∈ (Atlas.chart M a).source) :
    L (α y (chartFrame a y)) =
      FormPullbackData.topCoefficient K (Atlas.chart M a) (M.compatible (chart_mem_atlas _ a))
        y hy T.field := by
  unfold FormPullbackData.topCoefficient
  rw [h]
  congr 2
  funext i
  symm
  rw [LinearEquiv.symm_apply_eq]
  simpa [CovectorData.coordinateVector] using (Integration.frameCoords K a y hy i)

lemma field_ext {S T : ExteriorData.Field M.presentation M.dim}
    (he : ∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) M.dim (S x) v =
      ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) M.dim (T x) v) :
    S = T := by
  funext y
  let W := TangentData.TangentSpace M.presentation y
  let : FiniteDimensional ℝ W := FiniteDimensional.of_injective
    (coords M y).toLinearMap (coords M y).injective
  apply (ExteriorAlgebraResults.alternating_interpretation W M.dim).1
  exact AlternatingMap.ext (he y)

def derivValue {k : ℕ} (w : ScalarForm M ℂ k) (x : M) (v : Fin (k+1) → Tangent M x) : ℂ :=
  ∑ i : Fin (k+1), (-1 : ℝ)^i.val •
    mfderiv M.model 𝓘(ℝ, ℂ)
      (fun y => w y (fun j => Geometry.extend x (i.removeNth v j) y)) x (v i)

lemma stokesComponent {k : ℕ} (hc : Closed M) (hn : k+1=M.dim)
    (C : CotangentBundle M.presentation) (O : OrientationData.Orientation M.presentation)
    (I : CompactTopForm M.presentation → ℝ) (hI : IsIntegral O I)
    (L : ℂ →L[ℝ] ℝ) {w : ScalarForm M ℂ k} (hw : SmoothScalar w)
    {α β : ScalarForm M ℂ M.dim} {A B : CompactTopForm M.presentation}
    (ha : Represents L α A) (hb : Represents L β B) (hs : SmoothScalar β)
    (r : ℝ) (he : ∀ (y : M) (v : Fin M.dim → Tangent M y),
      derivValue w y (v ∘ Fin.cast hn) = α y v + r • β y v) :
    I A + r * I B = 0 := by
  let : CompactSpace M := hc.1
  obtain ⟨u,hu,_,_,hd⟩ := Integration.formTransport M C k ℂ L w hw
  obtain ⟨η,T,hη,hT,hv⟩ := stokesReal M.presentation hn C O I hI (closedBoundary hc) u hu
  obtain ⟨R,hR⟩ := representsExists hc C (r • L) hs
  have hr : R.field = r • B.field := by
    apply field_ext
    intro y v
    rw [hR]
    simp only [Pi.smul_apply,map_smul,smul_apply]
    rw [hb y v]
  have ht : T.field = A.field + R.field := by
    apply field_ext
    intro y v
    rw [hv]
    simp only [Pi.add_apply,map_add,add_apply]
    rw [ha y v,hR y v,smul_apply]
    let z := fun i => (tangentEquiv M y).symm (v i)
    have hv' : v ∘ Fin.cast hn = fun i => tangentEquiv M y ((z ∘ Fin.cast hn) i) := by
      funext i; simp [z]
    rw [hv',hd η hη]
    change L (derivValue w y (z ∘ Fin.cast hn)) = _
    rw [he,map_add,map_smul]
  rw [← hI.2.1 r B R hr,← hI.1 A R T ht,hT]

lemma stokesComplex {k : ℕ} (hc : Closed M) (o : Orientation M) (hn : k+1=M.dim)
    {w : ScalarForm M ℂ k} (hw : SmoothScalar w)
    {α β : ScalarForm M ℂ M.dim} (ha : SmoothScalar α) (hb : SmoothScalar β)
    (r : ℝ) (he : ∀ (y : M) (v : Fin M.dim → Tangent M y),
      derivValue w y (v ∘ Fin.cast hn) = α y v + r • β y v) (P : ChartPartition M) :
    Geometry.integrateForm o P α + (r:ℂ) * Geometry.integrateForm o P β = 0 := by
  obtain ⟨C⟩ := BundleOperations.exists_cotangent M.presentation
  obtain ⟨O,s,hs,hsign⟩ := Integration.signedCharts M o
  obtain ⟨I,hI,_⟩ := GlobalIntegrationResults.exists_integral M.presentation O
  let K := C.tangent.fiberCoordinates
  obtain ⟨A,hA⟩ := representsExists hc C Complex.reCLM ha
  obtain ⟨B,hB⟩ := representsExists hc C Complex.reCLM hb
  obtain ⟨U,hU⟩ := representsExists hc C Complex.imCLM ha
  obtain ⟨V,hV⟩ := representsExists hc C Complex.imCLM hb
  have hr := stokesComponent hc hn C O I hI _ hw hA hB hb r he
  have hi := stokesComponent hc hn C O I hI _ hw hU hV hb r he
  rw [← Integration.complexFormComparison M o O s hs I hI K A U α P hsign (hA.chart K) (hU.chart K),
      ← Integration.complexFormComparison M o O s hs I hI K B V β P hsign (hB.chart K) (hV.chart K)]
  apply Complex.ext <;> simp [hr,hi]

open Equiv
section Alternation
variable {T : Type}

def alternatingSum (F : (Fin n → T) → ℂ) (v : Fin n → T) :=
  ∑ σ : Perm (Fin n), Perm.sign σ • F (v ∘ σ)

lemma alternatingHead (F : T → (Fin n → T) → ℂ) (v : Fin (n+1) → T) :
    alternatingSum (fun w => F (w 0) (fun j => w j.succ)) v =
      ∑ i, (-1:ℝ)^i.val • alternatingSum (F (v i)) (i.removeNth v) := by
  cases n with
  | zero =>
    simp [alternatingSum]
    congr 1
  | succ n =>
    unfold alternatingSum
    rw [← Equiv.sum_comp (Perm.decomposeFin'.symm),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Perm.decomposeFin'_symm,Perm.sign_decomposeFin'Symm,mul_smul]
    simp only [Function.comp_apply,Perm.decomposeFin'Symm_zero,Perm.decomposeFin'Symm_succ,
      Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
      ← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl

lemma alternatingMove (F : T → (Fin n → T) → ℂ) (v : Fin (n+1) → T)
    (i : Fin (n+1)) :
    alternatingSum (fun w => F (w i) (i.removeNth w)) v =
      (-1:ℝ)^i.val • alternatingSum (fun w => F (w 0) (fun j => w j.succ)) v := by
  unfold alternatingSum
  rw [Finset.smul_sum,← Equiv.sum_comp (Equiv.mulRight i.cycleRange.symm)
    (fun σ : Perm (Fin (n+1)) => (-1:ℝ)^i.val • Perm.sign σ •
      F ((v ∘ σ) 0) (fun j => (v ∘ σ) j.succ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulRight,Perm.mul_apply,Function.comp_apply,Fin.cycleRange_symm_zero,
    Fin.cycleRange_symm_succ,map_mul,Perm.sign_symm,Fin.sign_cycleRange]
  rw [mul_comm (Perm.sign σ),mul_smul]
  simp only [Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
      ← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_smul,
      ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
  rfl

/-- Moving the derivative from a block starting at offset a to the front leaves the common sign (-1)^a. -/
lemma alternatingSlots {m : ℕ} (F : T → (Fin n → T) → ℂ) (v : Fin (n+1) → T)
    (s : Fin m → Fin (n+1)) (a : ℕ) (hs : ∀ i, (s i).val = a+i.val) :
    alternatingSum (fun w => ∑ i : Fin m, (-1:ℝ)^i.val • F (w (s i)) ((s i).removeNth w)) v =
      (m:ℝ) • (-1:ℝ)^a • alternatingSum (fun w => F (w 0) (fun j => w j.succ)) v := by
  let z := alternatingSum (fun w : Fin (n+1) → T => F (w 0) (fun j => w j.succ)) v
  have H : (∑ _ : Fin m, (-1:ℝ)^a • z) = (m:ℝ) • (-1:ℝ)^a • z := by simp
  rw [← H]
  unfold alternatingSum
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (∑ σ : Perm (Fin (n+1)), Perm.sign σ • (-1:ℝ)^i.val •
      F ((v ∘ σ) (s i)) ((s i).removeNth (v ∘ σ))) =
      (-1:ℝ)^i.val • alternatingSum (fun w => F (w (s i)) ((s i).removeNth w)) v := by
    unfold alternatingSum
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _
  rw [eq,alternatingMove F v (s i),hs,pow_add,mul_comm ((-1:ℝ)^a),mul_smul,smul_smul,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

def front (q p : ℕ) : Fin q → Fin (q+p) := Fin.castAdd p
def back (q p : ℕ) : Fin p → Fin (q+p) := Fin.natAdd q

lemma skipFront (i : Fin (q+1)) (e : q+1+p=q+p+1) :
    let s := Fin.cast e ∘ front (q+1) p
    (∀ j, (s i).succAbove (front q p j) = s (i.succAbove j)) ∧
    (∀ j, (s i).succAbove (back q p j) = Fin.cast e (back (q+1) p j)) := by
  dsimp [front,back]
  constructor <;> intro j <;> apply Fin.ext <;>
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> simp <;> omega

lemma skipBack (i : Fin (p+1)) (e : q+(p+1)=q+p+1) :
    let s := Fin.cast e ∘ back q (p+1)
    (∀ j, (s i).succAbove (front q p j) = Fin.cast e (front q (p+1) j)) ∧
    (∀ j, (s i).succAbove (back q p j) = s (i.succAbove j)) := by
  dsimp [front,back]
  constructor <;> intro j <;> apply Fin.ext <;>
    simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> simp <;> omega

end Alternation

variable {D : E.Connection} {u : BundleForm E q} {v : BundleForm E (q+1)}
  {β : BundleForm E p} {γ : BundleForm E (p+1)}

def variation (D : E.Connection) (u : BundleForm E q) (x : M) (a : Tangent M x)
    (z : Fin q → Tangent M x) :=
  covD D (fun y => u y (fun j => Geometry.extend x (z j) y)) x a

lemma exteriorReal (hu : CovariantExterior D u v) (z : Fin (q+1) → Tangent M x) :
    letI := Module.restrictScalars ℝ ℂ (E.fiber x)
    v x z = ∑ i : Fin (q+1), (-1:ℝ)^i.val • variation D u x (z i) (i.removeNth z) := by
  refine (hu.2.2 x z).trans (Finset.sum_congr rfl fun i _ => ?_)
  change (-1:ℂ)^i.val • variation D u x (z i) (i.removeNth z) =
    (((-1:ℝ)^i.val:ℝ):ℂ) • variation D u x (z i) (i.removeNth z)
  simp

def leftTerm (h : E.Metric) (D : E.Connection) (u : BundleForm E q) (β : BundleForm E p)
    (x : M) (a : Tangent M x) (z : Fin (q+p) → Tangent M x) :=
  herm h x (variation D u x a (z ∘ front q p)) (β x (z ∘ back q p))

def rightTerm (h : E.Metric) (D : E.Connection) (u : BundleForm E q) (β : BundleForm E p)
    (x : M) (a : Tangent M x) (z : Fin (q+p) → Tangent M x) :=
  herm h x (u x (z ∘ front q p)) (variation D β x a (z ∘ back q p))

def headSum {T : Type} (F : T → (Fin n → T) → ℂ) (z : Fin (n+1) → T) :=
  alternatingSum (fun w => F (w 0) (fun j => w j.succ)) z

lemma leftSum (h : E.Metric) (hu : CovariantExterior D u v) (β : BundleForm E p)
    (e : q+1+p=q+p+1) (z : Fin (q+p+1) → Tangent M x) :
    wedgeSum h e v β x z = ((q+1:ℕ):ℝ) • headSum (leftTerm h D u β x) z := by
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  let s := Fin.cast e ∘ front (q+1) p
  have H := alternatingSlots (leftTerm h D u β x) z s 0 (by intro i; simp [s,front])
  rw [pow_zero,one_smul] at H
  refine Eq.trans ?_ H
  rw [wedgeSum_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (fun c : ℂ => Perm.sign σ • c) ?_
  let w := z ∘ σ
  change herm h x (v x (w ∘ s)) (β x _) = _
  rw [exteriorReal hu,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearMap.smul_apply]
  have hl : (s i).removeNth w ∘ front q p = i.removeNth (w ∘ s) :=
    funext fun j => congrArg w ((skipFront i e).1 j)
  have hr : (s i).removeNth w ∘ back q p = fun j => w (Fin.cast e (back (q+1) p j)) :=
    funext fun j => congrArg w ((skipFront i e).2 j)
  unfold leftTerm
  rw [hl,hr]
  rfl

lemma rightSum (h : E.Metric) (u : BundleForm E q) (hg : CovariantExterior D β γ)
    (e : q+(p+1)=q+p+1) (z : Fin (q+p+1) → Tangent M x) :
    wedgeSum h e u γ x z = ((p+1:ℕ):ℝ) • (-1:ℝ)^q • headSum (rightTerm h D u β x) z := by
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  let s := Fin.cast e ∘ back q (p+1)
  refine Eq.trans ?_ (alternatingSlots (rightTerm h D u β x) z s q (by intro i; rfl))
  rw [wedgeSum_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (fun c : ℂ => Perm.sign σ • c) ?_
  let w := z ∘ σ
  change herm h x (u x _) (γ x (w ∘ s)) = _
  rw [exteriorReal hg,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have hl : (s i).removeNth w ∘ front q p = fun j => w (Fin.cast e (front q (p+1) j)) :=
    funext fun j => congrArg w ((skipBack i e).1 j)
  have hr : (s i).removeNth w ∘ back q p = i.removeNth (w ∘ s) :=
    funext fun j => congrArg w ((skipBack i e).2 j)
  unfold rightTerm
  rw [hl,hr]
  rfl

def dirC (x : M) (a : Tangent M x) (f : M → ℂ) : ℂ :=
  mvfderiv M.model f x a

lemma dirScale (a : Tangent M x) (r : ℝ) {f : M → ℂ}
    (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x) :
    dirC x a (fun y => r • f y) = r • dirC x a f := by
  have H := mvfderiv_smul (mdifferentiableAt_const (I := M.model) (c := r))
    (hf.mdifferentiableAt (by simp))
  rw [mvfderiv_const] at H
  change mvfderiv M.model ((fun _ : M => r) • f) x a = _
  rw [H]
  simp [dirC]

lemma dirSum {ι : Type} (a : Tangent M x) (s : Finset ι) (f : ι → M → ℂ)
    (hf : ∀ i, ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (f i) x) :
    dirC x a (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, dirC x a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,dirC,mvfderiv_const,zero_apply]
  | insert i s hi ih =>
    have hg : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => ∑ j ∈ s, f j y) x :=
      ContMDiffAt.sum fun j _ => hf j
    simp only [Finset.sum_insert hi,← ih]
    unfold dirC
    rw [mvfderiv_fun_add ((hf i).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)),add_apply]

lemma dirAlternating (a : Tangent M x) (z : Fin n → Tangent M x)
    (f : (Fin n → Tangent M x) → M → ℂ)
    (hf : ∀ t, ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (f t) x) :
    dirC x a (fun y => alternatingSum (fun t => f t y) z) =
      alternatingSum (fun t => dirC x a (f t)) z := by
  have sm (σ : Perm (Fin n)) :
      ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y => Perm.sign σ • f (z ∘ σ) y) x := by
    rcases Int.units_eq_one_or (Perm.sign σ) with he|he
    · simp [he,hf]
    · simp [he,Units.smul_def]
      exact (hf _).neg
  unfold alternatingSum
  rw [dirSum a _ _ sm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ]
  exact dirScale a _ (hf _)

def pairAt (h : E.Metric) (u : BundleForm E q) (β : BundleForm E p)
    (x : M) (z : Fin (q+p) → Tangent M x) (y : M) :=
  h.h y (u y (fun j => Geometry.extend x (z (front q p j)) y))
    (β y (fun j => Geometry.extend x (z (back q p j)) y))

lemma pairRegular (h : E.Metric) (hu : SmoothForm u) (hb : SmoothForm β)
    (z : Fin (q+p) → Tangent M x) :
    ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (pairAt h u β x z) x := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  exact (h.smooth _ ho _ _
    (hu _ ho _ (fun j => extend_smooth x (z (front q p j))))
    (hb _ ho _ (fun j => extend_smooth x (z (back q p j))))).contMDiffAt
      (extChartAt_source_mem_nhds (I := M.model) x)

/-- Apply metric compatibility to the two sections evaluated on constant coordinate extensions. -/
lemma dirPair {h : E.Metric} (hh : Integration.Compatible D h)
    (hu : SmoothForm u) (hb : SmoothForm β)
    (a : Tangent M x) (z : Fin (q+p) → Tangent M x) :
    dirC x a (pairAt h u β x z) = leftTerm h D u β x a z + rightTerm h D u β x a z := by
  have H (L : ℂ →L[ℝ] ℝ) : L (dirC x a (pairAt h u β x z)) =
      L (leftTerm h D u β x a z + rightTerm h D u β x a z) := by
    unfold dirC
    rw [DeRhamSquare.dir_post L (pairRegular h hu hb z),map_add]
    have ho := isOpen_extChartAt_source (I := M.model) x
    have he := ParallelFrames.localCompatible hh ho (mem_extChartAt_source x)
      (hu _ ho _ (fun j => extend_smooth x (z (front q p j))))
      (hb _ ho _ (fun j => extend_smooth x (z (back q p j)))) L a
    simp only [extend_self] at he
    exact he
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

lemma wedgeRegular (h : E.Metric) (e : q+p=n)
    (hu : SmoothForm u) (hb : SmoothForm β) : SmoothScalar (wedge h e u β) := by
  intro V ho X hx
  simp only [wedge,smul_apply]
  have H : ScalarOn M V (fun _ => ((q.factorial:ℝ)*p.factorial)⁻¹) := contMDiffOn_const
  exact H.smul (wedgeSmooth h e hu hb V ho X hx)

lemma dirWedge {h : E.Metric} (hh : Integration.Compatible D h)
    (hu : SmoothForm u) (hb : SmoothForm β)
    (a : Tangent M x) (z : Fin (q+p) → Tangent M x) :
    dirC x a (fun y => wedge h rfl u β y (fun j => Geometry.extend x (z j) y)) =
      ((q.factorial:ℝ)*p.factorial)⁻¹ •
        (alternatingSum (leftTerm h D u β x a) z + alternatingSum (rightTerm h D u β x a) z) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have H := (wedgeSmooth h rfl hu hb _ ho _ (fun j => extend_smooth x (z j))).contMDiffAt
    (extChartAt_source_mem_nhds (I := M.model) x)
  simp only [wedge,smul_apply]
  rw [dirScale a _ H]
  have he (y : M) : wedgeSum h rfl u β y (fun j => Geometry.extend x (z j) y) =
      alternatingSum (fun t => pairAt h u β x t y) z := by
    rw [wedgeSum_apply]
    rfl
  simp_rw [he]
  rw [dirAlternating a z (pairAt h u β x) (pairRegular h hu hb)]
  simp only [alternatingSum,dirPair hh hu hb,smul_add,Finset.sum_add_distrib]

lemma derivHead {h : E.Metric} (hh : Integration.Compatible D h)
    (hu : SmoothForm u) (hb : SmoothForm β) (z : Fin (q+p+1) → Tangent M x) :
    derivValue (wedge h rfl u β) x z =
      ((q.factorial:ℝ)*p.factorial)⁻¹ •
        (headSum (leftTerm h D u β x) z + headSum (rightTerm h D u β x) z) := by
  unfold headSum
  rw [alternatingHead,alternatingHead,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1:ℝ)^i.val • dirC x (z i)
    (fun y => wedge h rfl u β y (fun j => Geometry.extend x (i.removeNth z j) y)) = _
  rw [dirWedge hh hu hb,smul_comm,smul_add]

lemma wedgeCast {m : ℕ} (h : E.Metric) (e : q+p=n) (d : m=n)
    (u : BundleForm E q) (β : BundleForm E p) (z : Fin n → Tangent M x) :
    wedge h e u β x z = wedge h (e.trans d.symm) u β x (z ∘ Fin.cast d) := by
  subst m
  rfl

lemma normalize (A B : ℂ) (p q : ℕ) :
    ((q.factorial:ℝ) * p.factorial)⁻¹ • (A+B) =
    (((q+1).factorial:ℝ) * p.factorial)⁻¹ • (((q+1:ℕ):ℝ) • A) +
    (-1:ℝ)^q • (((q.factorial:ℝ) * (p+1).factorial)⁻¹ •
      (((p+1:ℕ):ℝ) • (-1:ℝ)^q • B)) := by
  have hq : (q.factorial:ℝ) ≠ 0 := by positivity
  have hp : (p.factorial:ℝ) ≠ 0 := by positivity
  rw [smul_add,smul_comm ((-1:ℝ)^q),smul_comm ((-1:ℝ)^q),smul_smul ((-1:ℝ)^q),
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_smul,smul_smul]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 2 <;> field_simp

lemma wedgeLeibniz {h : E.Metric} (hh : Integration.Compatible D h)
    (hu : CovariantExterior D u v) (hg : CovariantExterior D β γ)
    (e : q+1+p=M.dim) (d : q+p+1=M.dim) (z : Fin M.dim → Tangent M x) :
    derivValue (wedge h rfl u β) x (z ∘ Fin.cast d) =
      wedge h e v β x z + (-1:ℝ)^q • wedge h (by omega) u γ x z := by
  rw [derivHead hh hu.1 hg.1,wedgeCast h e d,wedgeCast h _ d u γ]
  simp only [wedge,smul_apply]
  rw [leftSum h hu,rightSum h u hg]
  exact normalize _ _ p q

/-- The formal adjoint on degree q+1 has sign (-1)^(n(q+2)+1). -/
theorem starAdjoint : Specs.IndexGeometry.GEO12.HodgeAdjoint.starAdjoint := by
  apply adjointOfParts
  intro M hc o E D h hh q p e u v β γ hu hg P
  have hd : q+p+1=M.dim := by omega
  have H := stokesComplex hc o hd (wedgeRegular h rfl hu.1 hg.1)
    (wedgeRegular h e hu.2.1 hg.1)
    (wedgeRegular h (show q+(p+1)=M.dim by omega) hu.1 hg.2.1)
    ((-1:ℝ)^q) (fun _ z => wedgeLeibniz hh hu hg e hd z) P
  simpa only [Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one] using H

end IndexGeometry.GEO12.Support.HodgeAdjoint
