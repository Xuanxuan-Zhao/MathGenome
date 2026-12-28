import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Popcorn
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01

noncomputable section
open Set Classical D04 Filter Topology
namespace FourVolumeAnalysis.AN02.Popcorn
open Integration

def t := Specs.FourVolumeAnalysis.AN02.Popcorn.tValue
def square := Specs.FourVolumeAnalysis.AN02.Popcorn.squareValue
def f := Specs.FourVolumeAnalysis.AN02.Popcorn.fValue

theorem t_rat (q : ℚ) : t q = 1 / (q.den : ℝ) := by
  simp [t, Specs.FourVolumeAnalysis.AN02.Popcorn.tValue]

theorem t_irr (x : ℝ) (hx : Irrational x) : t x = 0 :=
  dite_eq_right hx

theorem bounds (x : ℝ) : t x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h
    rw [t_rat]
    have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    exact ⟨by positivity, div_le_one_of_le₀ hd (by positivity)⟩
  · rw [t_irr x h]
    exact ⟨le_rfl, zero_le_one⟩

theorem positive (x : ℝ) : 0 < t x ↔ ∃ q : ℚ, (q : ℝ) = x := by
  constructor
  · intro hx
    by_contra h
    rw [t_irr x h] at hx
    exact lt_irrefl _ hx
  · rintro ⟨q, rfl⟩
    rw [t_rat]
    have := q.den_pos
    positivity

theorem finiteLevel (ε : ℝ) (hε : 0 < ε) :
    {x ∈ Icc (0 : ℝ) 1 | ε ≤ t x}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine (((finite_Icc (0 : ℤ) (N : ℤ)).prod (finite_Icc 0 N)).image
    (fun p : ℤ × ℕ => (p.1 : ℝ) / p.2)).subset ?_
  rintro x ⟨hx, ht⟩
  obtain ⟨q, rfl⟩ := (positive x).mp (hε.trans_le ht)
  rw [t_rat] at ht
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hdN : (q.den : ℝ) ≤ N := by
    apply le_trans _ hN.le
    rw [le_div_iff₀ hε, mul_comm]
    exact (le_div_iff₀ hd).mp ht
  rw [Rat.cast_def] at hx
  have hn : (0 : ℝ) ≤ q.num := by
    simpa using (le_div_iff₀ hd).mp hx.1
  have hm : (q.num : ℝ) ≤ q.den := by
    simpa using (div_le_iff₀ hd).mp hx.2
  refine ⟨(q.num, q.den), ⟨⟨?_, ?_⟩, Nat.zero_le _, ?_⟩, (Rat.cast_def q).symm⟩
  · exact_mod_cast hn
  · exact_mod_cast hm.trans hdN
  · exact_mod_cast hdN

theorem continuousT (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) (hi : Irrational x) :
    ContinuousWithinAt t (Icc 0 1) x := by
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  have ha : ∀ᶠ y in 𝓝 x, y ∉ {u ∈ Icc (0 : ℝ) 1 | ε ≤ t u} :=
    (finiteLevel ε hε).isClosed.isOpen_compl.mem_nhds
      (fun h => hε.not_ge (by simpa [t_irr x hi] using h.2))
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  rw [Real.dist_eq, t_irr x hi, sub_zero, abs_of_nonneg (bounds y).1]
  exact lt_of_not_ge fun h => hy ⟨hy', h⟩

theorem continuousF (z : E 2) (hz : z ∈ carrier square) (hi : Irrational (z 0)) :
    ContinuousWithinAt f (carrier square) z := by
  have hp : ContinuousWithinAt (fun w : E 2 => w 0) (carrier square) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousWithinAt
  have ht := (continuousT (z 0) (hz 0) hi).comp (f := fun w : E 2 => w 0) hp (fun w hw => hw 0)
  unfold ContinuousWithinAt at ht ⊢
  change Tendsto _ _ (𝓝 (t (z 0))) at ht
  have hf : f z = 0 := by
    change t (z 0) * _ = 0
    rw [t_irr _ hi, zero_mul]
  rw [hf]
  rw [t_irr _ hi] at ht
  refine tendsto_const_nhds.squeeze ht ?_ ?_
  · intro w
    change 0 ≤ t (w 0) * (if ∃ q : ℚ, (q : ℝ) = w 1 then 1 else 0)
    split <;> simp [(bounds (w 0)).1]
  · intro w
    change t (w 0) * (if ∃ q : ℚ, (q : ℝ) = w 1 then 1 else 0) ≤ t (w 0)
    split <;> simp [(bounds (w 0)).1]

theorem nullVertical : Null {z ∈ carrier square | ∃ q : ℚ, (q : ℝ) = z 0} := by
  intro ε hε
  refine ⟨ℚ, inferInstance, fun q => NullCovers.faceBox square 0 q, ?_, ?_⟩
  · rintro z ⟨hz, q, hq⟩
    exact mem_iUnion.mpr ⟨q, NullCovers.coordinateFace_subset square 0 q ⟨hz, hq.symm⟩⟩
  · simp [NullCovers.faceBox_content, ENNReal.ofReal_pos.mpr hε]

end FourVolumeAnalysis.AN02.Popcorn
