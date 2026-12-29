import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.OperatorSeries
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Lift
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Resolution

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Graph
/-! R057-P2-01-060. Split the weighted series and recombine the two graph outputs. -/
open P201 P201.DirichletResolvent Specs.NotesR057.P201.U059
namespace NotesR057.P201.U060

private theorem splitSum (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    Summable f ∧ Summable g ↔ Summable (fun i => f i + g i) := by
  refine ⟨fun h => h.1.add h.2, fun h => ⟨?_, ?_⟩⟩
  · exact Summable.of_nonneg_of_le hf (fun i => le_add_of_nonneg_right (hg i)) h
  · exact Summable.of_nonneg_of_le hg (fun i => le_add_of_nonneg_left (hf i)) h

set_option maxHeartbeats 1200000 in
theorem operatorSeries_conditional (graphs : Specs.NotesR057.P201.U059.graph_components) :
    Specs.NotesR057.P201.U060.operatorSeries := by
  intro m Ω A hA a ha b ev v data e he
  obtain ⟨_, _, _, _, _, dom, series⟩ := data
  have graph := graphs Ω A hA a ha
  let T := (coefficientForm Ω A hA).associatedOperator
  constructor
  · intro x
    have hd : x ∈ (L Ω a).domain ↔ reH Ω x ∈ T.domain ∧ imH Ω x ∈ T.domain := by
      simp only [LinearPMap.mem_domain_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨⟨_, ((graph x y).mp hy).1⟩, ⟨_, ((graph x y).mp hy).2⟩⟩
      · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
        refine ⟨pairH Ω r s, (graph _ _).mpr ?_⟩
        rw [U059.reH_pair, U059.imH_pair]
        exact ⟨hr, hs⟩
    rw [hd, dom, dom]
    simp only [Specs.NotesR057.P201.U060.coeffC, he, norm_sq_inner_ofRealH, mul_add]
    exact splitSum _ _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro x
    obtain ⟨hr, hi⟩ := (graph _ _).mp ((L Ω a).mem_graph x)
    obtain ⟨r, xr, yr⟩ := T.mem_graph_iff.mp hr
    obtain ⟨s, xs, ys⟩ := T.mem_graph_iff.mp hi
    have h := ((ofRealH Ω).hasSum (series r)).add
      (((ofRealH Ω).hasSum (series s)).const_smul Complex.I)
    change r.val = reH Ω x.val at xr
    change s.val = imH Ω x.val at xs
    change T r = reH Ω (L Ω a x) at yr
    change T s = imH Ω (L Ω a x) at ys
    change HasSum _ (pairH Ω (T r) (T s)) at h
    have out : pairH Ω (T r) (T s) = L Ω a x := by
      rw [yr, ys]
      exact (U059.reconstructH Ω _).symm
    rw [out] at h
    convert h using 1
    funext i
    simp only [Specs.NotesR057.P201.U060.coeffC, he, inner_ofRealH, xr, xs, map_smul,
      mul_add, add_smul]
    rw [mul_left_comm _ Complex.I, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_smul,
      Complex.coe_smul, Complex.coe_smul]
    rfl

end NotesR057.P201.U060

theorem _root_.«NotesR057».«P201».«U060».«operatorSeries» : _root_.«Specs».«NotesR057».«P201».«U060».«operatorSeries» :=
  @_root_.«NotesR057».«P201».«U060».«operatorSeries_conditional» (@_root_.«NotesR057».«P201».«U059».«graph_components»)
