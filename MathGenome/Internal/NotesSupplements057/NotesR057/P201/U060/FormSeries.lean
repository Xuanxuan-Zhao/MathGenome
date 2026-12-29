import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Resolution
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Lift
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletEigenbasis
import Batteries.Tactic.OpenPrivate

/-! R057-P2-01-060. Complex form expansion and the exact form domain. -/
open P201 P201Specs.Dirichlet P201Specs.DirichletEigenbasis MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
open NotesR057.P201.U059
open private B_real from MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy
namespace NotesR057.P201.U060
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

private theorem range_components {m : ℕ} (Ω : Domain (m+1)) (x : Hℂ Ω) :
    x ∈ (Jℂ Ω).range ↔ reH Ω x ∈ (Jℝ Ω).range ∧ imH Ω x ∈ (Jℝ Ω).range := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨⟨_, J_re Ω u⟩, ⟨_, J_im Ω u⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨pairV Ω a b, ?_⟩
    exact (J_pair Ω a b).trans ((congrArg₂ (pairH Ω) ha hb).trans (reconstructH Ω x).symm)

private theorem summable_parts (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    Summable (fun i => f i + g i) ↔ Summable f ∧ Summable g := by
  constructor
  · intro h
    exact ⟨Summable.of_nonneg_of_le hf (fun i => le_add_of_nonneg_right (hg i)) h,
      Summable.of_nonneg_of_le hg (fun i => le_add_of_nonneg_left (hf i)) h⟩
  · exact fun h => h.1.add h.2

theorem liftFormData {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (ha : MemLp A ∞ (domainMeasure Ω)) (hs : Symmetric Ω A)
    (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (w : ℕ → Vℝ Ω)
    (hp : ∀ i, 0 < ev i) (hr : FormData Ω A b ev w)
    (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (v : ℕ → Vℂ Ω)
    (he : ∀ i, e i = ofRealH Ω (b i)) (hv : ∀ i, v i = ofRealV Ω (w i)) :
    FormDataC Ω A e ev v := by
  obtain ⟨⟨ho, hd⟩, hsum, hdom⟩ := hr
  let f := fun (x : Hℝ Ω) (i : ℕ) => ev i * inner ℝ (b i) x ^ 2
  have split (x : Hℂ Ω) :
      (fun i => ev i * ‖coeffC Ω e i x‖ ^ 2) =
      fun i => f (reH Ω x) i + f (imH Ω x) i := by
    funext i
    change ev i * ‖inner ℂ (e i) x‖ ^ 2 = _
    rw [he, norm_sq_inner_ofRealH, mul_add]
  refine ⟨?_, ?_, ?_⟩
  · let t := fun i => (Real.sqrt (ev i))⁻¹ • w i
    have ht : (fun i => (Real.sqrt (ev i))⁻¹ • v i) =
        fun i => ofRealV Ω (t i) := by
      funext i
      dsimp only [t]
      rw [hv, map_smul]
    dsimp only
    rw [ht]
    refine ⟨?_, denseSpanV Ω t hd⟩
    intro i j
    change B Ω A ((Real.sqrt (ev i))⁻¹ • v i) ((Real.sqrt (ev j))⁻¹ • v j) = _
    rw [congrFun ht i, congrFun ht j, B_real Ω A]
    refine (congrArg Complex.ofReal (ho i j)).trans ?_
    split <;> simp
  · intro u
    change HasSum (fun i => ev i * ‖coeffC Ω e i (Jℂ Ω u)‖ ^ 2) (B Ω A u u).re
    rw [split, B_diagonal Ω A ha hs, Complex.ofReal_re, ← J_re, ← J_im]
    exact (hsum (reV Ω u)).add (hsum (imV Ω u))
  · intro x
    rw [range_components, hdom, hdom, split]
    exact (summable_parts (f (reH Ω x)) (f (imH Ω x))
      (fun i => mul_nonneg (hp i).le (sq_nonneg _))
      (fun i => mul_nonneg (hp i).le (sq_nonneg _))).symm

end NotesR057.P201.U060
