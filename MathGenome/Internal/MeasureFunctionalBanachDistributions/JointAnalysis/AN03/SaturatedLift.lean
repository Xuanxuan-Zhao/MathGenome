import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.SaturatedLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.BoundedSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Saturation

open Filter MeasureTheory MeasurableSpace
namespace JointAnalysis.Loeb
universe u
variable {U : Ultrafilter ℕ} {X : Type u}

theorem internalMassBall (H : InternalSet U X) (w G : InternalFun U X ℝ) (r : ℝ) :
    ∃ B : InternalFamily U (X × ℝ), realize B ⊆ realize (mapFamily H) ∧
      ∀ F : InternalFun U X ℝ, graphOn H F ∈ realize B ↔
        absMass H w (F - G) < standard U r := by
  obtain ⟨A,rfl⟩ := representative U _ H
  obtain ⟨a,rfl⟩ := representative U _ w
  obtain ⟨g,rfl⟩ := representative U _ G
  let d (i : ℕ) (f : X → ℝ) := (finitePart (A i)).sum fun x => a i x * |f x - g i x|
  let B (i : ℕ) := restrictedGraph (A i) '' {f | d i f < r}
  refine ⟨starMk U B, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨q,rfl⟩ := representative U _ Q
    change ∀ᶠ i in (U : Filter ℕ), q i ∈ B i at hQ
    exact hQ.mono fun i hi => Set.image_subset_range _ _ hi
  intro F
  obtain ⟨f,rfl⟩ := representative U _ F
  change (∀ᶠ i in (U : Filter ℕ), restrictedGraph (A i) (f i) ∈ B i) ↔
    starMk U (fun i => d i (f i)) < starMk U (fun _ => r)
  rw [show (starMk U (fun i => d i (f i)) < starMk U (fun _ => r)) ↔
      (∀ᶠ i in (U : Filter ℕ), d i (f i) < r) from Germ.coe_lt]
  refine ⟨fun h => h.mono ?_, fun h => h.mono fun i hi => ⟨f i, hi, rfl⟩⟩
  rintro i ⟨k,hk,he⟩
  have eq : d i (f i) = d i k := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x ∈ A i := by
      unfold finitePart at hx
      split at hx <;> simp_all only [Set.Finite.mem_toFinset, Finset.notMem_empty]
    have hy : (x,k x) ∈ restrictedGraph (A i) (f i) := he ▸
      (show (x,k x) ∈ restrictedGraph (A i) k from ⟨hx',rfl⟩)
    rw [show f i x = k x from hy.2]
  exact eq.symm ▸ (show d i k < r from hk)

private noncomputable def magnitude (F : InternalFun U X ℝ) :=
  Germ.map (fun (f : X → ℝ) x => |f x|) F

private theorem evalMagnitude (F : InternalFun U X ℝ) (x : Star U X) :
    evalFun (magnitude F) x = |evalFun F x| := by
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨y,rfl⟩ := representative U _ x
  rw [Germ.abs_def]
  rfl

private theorem evalSub (F G : InternalFun U X ℝ) (x : Star U X) :
    evalFun (F - G) x = evalFun F x - evalFun G x := by
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨g,rfl⟩ := representative U _ G
  obtain ⟨y,rfl⟩ := representative U _ x
  rfl

private theorem massEq (H : InternalSet U X) (w F : InternalFun U X ℝ) :
    absMass H w F = hfSum H (w * magnitude F) := by
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨a,rfl⟩ := representative U _ w
  rfl

private theorem stDifference {a b : StarReal U} (ha : IsFiniteReal a) (hb : IsFiniteReal b) :
    IsFiniteReal |a - b| ∧ st |a - b| = |st a - st b| := by
  obtain ⟨f,rfl⟩ := representative U _ a
  obtain ⟨g,rfl⟩ := representative U _ b
  rw [Germ.abs_def]
  exact finite_and_st_of_tendsto ((tendsto_st ha).sub (tendsto_st hb)).abs

theorem absMass_triangle [Nonempty X] (H : InternalSet U X) (w F G : InternalFun U X ℝ)
    (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x) :
    absMass H w F ≤ absMass H w (F - G) + absMass H w G := by
  unfold absMass
  rw [← (Hyperfinite.sumLinear H (weightedAbs w (F - G)) (weightedAbs w G) 0).1]
  apply Hyperfinite.sumMono
  intro x hx
  have add (A B : InternalFun U X ℝ) : evalFun (A + B) x = evalFun A x + evalFun B x := by
    obtain ⟨a,rfl⟩ := representative U _ A
    obtain ⟨b,rfl⟩ := representative U _ B
    obtain ⟨y,rfl⟩ := representative U _ x
    rfl
  rw [add, eval_weightedAbs, eval_weightedAbs, eval_weightedAbs, evalSub, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  simpa using abs_sub_le (evalFun F x) (evalFun G x) 0

private theorem realDistance {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
    {s t f : Y → ℝ} (hs : Integrable s μ) (ht : Integrable t μ) (hf : Integrable f μ)
    {k n : ℕ} (hnk : n ≤ k)
    (es : (∫ x, ‖s x - f x‖ ∂μ) < ((2 : ℝ) ^ (k + 3))⁻¹)
    (et : (∫ x, ‖t x - f x‖ ∂μ) < ((2 : ℝ) ^ (n + 3))⁻¹) :
    (∫ x, |s x - t x| ∂μ) < ((2 : ℝ) ^ n)⁻¹ := by
  have h₁ := (hs.sub hf).norm
  have h₂ := (ht.sub hf).norm
  calc
    _ ≤ ∫ x, ‖s x - f x‖ + ‖t x - f x‖ ∂μ := by
      apply integral_mono (hs.sub ht).abs (h₁.add h₂)
      intro x
      simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
      simpa only [abs_sub_comm (f x) (t x)] using abs_sub_le (s x) (f x) (t x)
    _ = _ := integral_add h₁ h₂
    _ < ((2 : ℝ) ^ (n + 3))⁻¹ + ((2 : ℝ) ^ (n + 3))⁻¹ :=
      add_lt_add (es.trans_le (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hnk 3)))) et
    _ < _ := by
      rw [pow_add, mul_inv_rev]
      have hp : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
      norm_num
      linarith

theorem saturatedLift :
  ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (w : InternalFun U X ℝ),
    IsFree U → Hyperfinite H → (∀ x ∈ realize H, 0 ≤ evalFun w x) →
    IsFiniteReal (hfSum H w) →
    ∀ (M : InternalMass U H), M.family = subFamily H →
    (∀ A ∈ realize M.family, evalFun M.map A = hfSum A w) →
    ∀ (ν : @Measure (realize H) (generateFrom M.algebra)),
    (∀ E ∈ M.algebra, ν E = M.cost E) →
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    ∀ (f : realize H → ℝ), Integrable f ν.completion →
    ∀ (s : ℕ → realize H → ℝ) (G : ℕ → InternalFun U X ℝ),
    (∀ n : ℕ, 1 ≤ n → Integrable (s n) ν.completion ∧
      (∫ x, ‖s n x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
      (∃ C : ℝ, ∀ x ∈ realize H, |evalFun (G n) x| ≤ standard U C) ∧
      (∀ᵐ x ∂ν.completion, st (evalFun (G n) x.val) = s n x)) →
    ∃ F : InternalFun U X ℝ, IsFiniteReal (absMass H w F) ∧
      ∀ n : ℕ, 1 ≤ n → absMass H w (F - G n) < standard U ((2 : ℝ) ^ n)⁻¹ := by
  intro U X _ H w hu hh hw ht M hm hmap ν agree
  let : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  intro f hf s G h
  have close (k n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) :
      absMass H w (G k - G n) < standard U ((2 : ℝ) ^ n)⁻¹ := by
    obtain ⟨ik, ek, ⟨a, ha⟩, sk⟩ := h k (hn.trans hnk)
    obtain ⟨inn, en, ⟨b, hb⟩, sn⟩ := h n hn
    have bd : ∀ x ∈ realize H,
        |evalFun (magnitude (G k - G n)) x| ≤ standard U (a + b) := by
      intro x hx
      rw [evalMagnitude, abs_abs, evalSub]
      exact (abs_sub _ _).trans (add_le_add (ha x hx) (hb x hx))
    obtain ⟨fin, _, eq⟩ := boundedSum H w _ hh hw ht _ bd M hm hmap ν agree
    have iden : (∫ x, standardPartOn H (magnitude (G k - G n)) x ∂ν.completion) =
        ∫ x, |s k x - s n x| ∂ν.completion := by
      apply integral_congr_ae
      filter_upwards [sk, sn] with x hk hn'
      have hd := stDifference (show IsFiniteReal (evalFun (G k) x.val) from
        ⟨a, ha _ x.property⟩) (show IsFiniteReal (evalFun (G n) x.val) from
        ⟨b, hb _ x.property⟩)
      change st (evalFun (G k) x.val) = s k x at hk
      change st (evalFun (G n) x.val) = s n x at hn'
      unfold standardPartOn
      rw [evalMagnitude, evalSub, ite_eq_left hd.1, hd.2, hk, hn']
    rw [massEq]
    apply lt_of_not_ge
    intro bad
    have rev := stMono (finite_standard _).1 fin bad
    rw [(finite_standard _).2, ← eq, iden] at rev
    exact (realDistance ik inn hf hnk ek en).not_ge rev
  choose B sub mem using fun j : ℕ =>
    internalMassBall H w (G (j+1)) ((2 : ℝ) ^ (j+1))⁻¹
  have fip (T : Finset ℕ) : ∃ Q : InternalSet U (X × ℝ), ∀ j ∈ T, Q ∈ realize (B j) := by
    refine ⟨graphOn H (G (T.sup id + 2)), ?_⟩
    intro j hj
    have le : j ≤ T.sup id := Finset.le_sup (f := id) hj
    exact (mem j _).mpr (close _ _ (by omega) (by omega))
  obtain ⟨Q,hQ,hall⟩ := countableSaturation U hu _ (mapFamily H) B sub fip
  obtain ⟨F,rfl⟩ := (Hyperfinite.maps H Q).mp hQ
  have dist (n : ℕ) (hn : 1 ≤ n) :
      absMass H w (F - G n) < standard U ((2 : ℝ) ^ n)⁻¹ := by
    cases n with
    | zero => omega
    | succ j => exact (mem j F).mp (hall j)
  refine ⟨F, ?_, dist⟩
  obtain ⟨C,hC⟩ := (h 1 le_rfl).2.2.1
  have bd : ∀ x ∈ realize H, |evalFun (magnitude (G 1)) x| ≤ standard U C := by
    intro x hx
    rw [evalMagnitude, abs_abs]
    exact hC x hx
  have fin : IsFiniteReal (absMass H w (G 1)) := by
    rw [massEq]
    exact (boundedSum H w _ hh hw ht _ bd M hm hmap ν agree).1
  obtain ⟨R,hR⟩ := fin
  have pos : 0 ≤ absMass H w F := by
    apply hfSum_nonneg
    intro x hx
    rw [eval_weightedAbs]
    exact mul_nonneg (hw x hx) (abs_nonneg _)
  refine ⟨((2 : ℝ) ^ 1)⁻¹ + R, ?_⟩
  rw [abs_of_nonneg pos]
  exact (absMass_triangle H w F (G 1) hw).trans
    (add_le_add (dist 1 le_rfl).le ((le_abs_self _).trans hR))

end JointAnalysis.Loeb
