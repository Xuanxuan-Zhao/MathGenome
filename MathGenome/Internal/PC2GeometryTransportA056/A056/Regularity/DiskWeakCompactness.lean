import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskWeakCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskHilbert
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskPoincare

noncomputable section
open MeasureTheory Filter Topology P102.U4 SlabPoincareData
open scoped InnerProductSpace
namespace A056.Disk
variable {m q : ℕ} (D : Disk m)

private lemma componentBound (u : D.Pair q) (j : Fin q)
    (w : Sobolev ℝ ⟨D.domain, Metric.isOpen_ball⟩ 1 2)
    (h : sobolevUnderlying w =ᵐ[D.measure] (fun x => u.fst x j))
    (hg : sobolevGradient w =ᵐ[D.measure] (fun x => WithLp.toLp 2 (fun i => u.snd x i j))) :
    ‖w‖ ≤ (1 + (m : ℝ)) * ‖u‖ := by
  have hf : ‖sobolevUnderlying w‖ ≤ ‖u.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h] with x hx
    rw [hx]
    exact PiLp.norm_apply_le _ _
  have hd : ‖sobolevGradient w‖ ≤ ‖u.snd‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg] with x hx
    rw [hx]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (u.snd x i) j) _
  refine (tupleNorm D w).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (Real.sqrt_le_iff).mpr
  rw [WithLp.prod_norm_sq_eq_of_L2 u]
  exact ⟨norm_nonneg _, add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf _)
    (pow_le_pow_left₀ (norm_nonneg _) hd _)⟩

private def injectCoord (j : Fin q) : ℝ →L[ℝ] E q :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin q) ℝ j)

private lemma reassemble (f : Lp (E q) 2 D.measure) (g : Fin q → Lp ℝ 2 D.measure)
    (h : ∀ j, g j =ᵐ[D.measure] fun x => f x j) :
    (∑ j, (injectCoord j).compLpL 2 D.measure (g j)) = f := by
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have he : ∀ᵐ x ∂D.measure, ∀ j, ((injectCoord j).compLpL 2 D.measure (g j)) x =
      injectCoord j (f x j) := ae_all_iff.mpr fun j =>
    ((injectCoord j).coeFn_compLpL (g j)).trans ((h j).mono fun _ hx => congrArg _ hx)
  filter_upwards [he] with x hx
  simp only [hx]
  exact (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr (f x)

private theorem strongSubseq (u : ℕ → D.Pair q) (R : ℝ)
    (hu : ∀ n, u n ∈ D.W12 q) (hb : ∀ n, ‖u n‖ ≤ R) :
    ∃ (z : Lp (E q) 2 D.measure) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => (u (σ n)).fst) atTop (𝓝 z) := by
  cases m with
  | zero => exact absurd D.dim_pos (by decide)
  | succ m =>
    choose w hw hd using fun n => (weakRows D (u n)).mp (hu n)
    let A := Set.range fun p : ℕ × Fin q => w p.1 p.2
    have ha : Bornology.IsBounded A := by
      refine isBounded_iff_forall_norm_le.mpr ⟨(1 + ((m+1 : ℕ) : ℝ)) * R, ?_⟩
      rintro _ ⟨⟨n,j⟩, rfl⟩
      exact (componentBound D (u n) j (w n j) (hw n j) (hd n j)).trans
        (mul_le_mul_of_nonneg_left (hb n) (by positivity))
    let g : ℕ → Fin q → Lp ℝ 2 D.measure := fun n j => sobolevUnderlying (w n j)
    let K : Set (Lp ℝ 2 D.measure) := closure (sobolevUnderlying '' A)
    have hk : IsCompact K := D.rellich A ha
    have hc := isCompact_univ_pi fun _ : Fin q => hk
    obtain ⟨a, _, σ, hs, ht⟩ := hc.tendsto_subseq (x := g) fun n j _ =>
      subset_closure ⟨w n j, ⟨(n,j), rfl⟩, rfl⟩
    let L := fun j : Fin q => (injectCoord j).compLpL 2 D.measure
    refine ⟨∑ j, L j (a j), σ, hs, ?_⟩
    have hsum := tendsto_finsetSum (f := fun j n => L j (g (σ n) j))
      (a := fun j => L j (a j)) Finset.univ fun j _ =>
        ((L j).continuous.tendsto _).comp (tendsto_pi_nhds.mp ht j)
    exact hsum.congr (fun n =>
      reassemble D (u (σ n)).fst (g (σ n)) (hw (σ n)))

theorem boundedCompactness : DiskWeakCompactnessSpec.bounded := by
  intro m q D u R hu hb
  let e := fun n => ‖(u n).snd‖ ^ 2
  have hi : IsBoundedUnder (· ≤ ·) atTop e :=
    isBoundedUnder_of_eventually_le (a := R^2) (Eventually.of_forall fun n =>
      pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le _ _).trans (hb n)) 2)
  have lo : IsBoundedUnder (· ≥ ·) atTop e :=
    isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => sq_nonneg _)
  obtain ⟨α, ha, he⟩ := (MapClusterPt.liminf hi.isCoboundedUnder_ge lo).tendsto_subseq
  obtain ⟨z, β, hβ, hz⟩ := strongSubseq D (u ∘ α) R (fun n => hu _) (fun n => hb _)
  obtain ⟨v, γ, hv, _, hγ, hf, hg, hl⟩ :=
    compactness D (D.W12 q) (.inl rfl) (u ∘ α ∘ β) R (fun n => hu _) (fun n => hb _)
  refine ⟨v, α ∘ β ∘ γ, hv, ha.comp (hβ.comp hγ), ?_, hg, ?_⟩
  · have ht := hz.comp hγ.tendsto_atTop
    let f := innerSL ℝ (z - v.fst)
    have eq : f z = f v.fst :=
      tendsto_nhds_unique ((f.continuous.tendsto z).comp ht) (hf f)
    have hzero : f (z - v.fst) = 0 := by rw [map_sub, eq, sub_self]
    have h : z = v.fst := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    rwa [← h]
  · exact hl.trans_eq (he.comp (hβ.comp hγ).tendsto_atTop).liminf_eq

theorem meanZeroCompactness : DiskWeakCompactnessSpec.meanZero := by
  intro m q D u C hu hm hb
  let K := (2 : ℝ) ^ (m + 2) * D.radius
  apply boundedCompactness D u (Real.sqrt ((K * Real.sqrt C)^2 + C)) hu
  intro n
  have hp := meanPoincare D (u n) (hu n)
  simp only [hm n, sub_zero] at hp
  have hr := D.radius_pos
  have hf : ‖(u n).fst‖ ≤ K * Real.sqrt C := by
    rw [Lp.norm_def]
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hb n))
      (by positivity))
  apply Real.le_sqrt_of_sq_le
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2) (hb n)

end A056.Disk
