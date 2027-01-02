import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.D02_04
open PermutationSpace TopologicalSpace Filter Topology Function
universe u v

theorem isomorphism_orbit : Expected.isomorphism_orbit.{u} := by
  intro L _ a M N
  exact (orbit_iff M N).symm

variable {L : Type u} {X : Type v}

private theorem assign (a : L → ℕ) (ha : ∀ n : ℕ, Infinite {r : L // a r = n + 1}) :
    ∃ d : L → ℕ, ∀ n k : ℕ, ∃ r, a r = n + 1 ∧ d r = k := by
  let e (n : ℕ) := Infinite.natEmbedding {r : L // a r = n + 1}
  let f (n k : ℕ) : L := e n k
  have hi (n : ℕ) : Injective (f n) := Subtype.val_injective.comp (e n).injective
  refine ⟨fun r => invFun (f (a r - 1)) r, fun n k => ⟨f n k, (e n k).property, ?_⟩⟩
  have he : a (f n k) = n + 1 := (e n k).property
  dsimp only
  rw [he, Nat.add_sub_cancel]
  exact leftInverse_invFun (hi n) k

variable [MulAction SInf X]

private def test {n : ℕ} (U : Set X) (t : Fin n → ℕ) (x : X) : Prop :=
  ∃ h : SInf, (∀ i, h i.val = t i) ∧ h⁻¹ • x ∈ U

private theorem translate {n : ℕ} (U : Set X) (t : Fin n → ℕ) (x : X) (g : SInf) :
    test U t (g • x) ↔ test U (g.symm ∘ t) x := by
  constructor
  · rintro ⟨h, hh, hx⟩
    refine ⟨g⁻¹ * h, fun i => congrArg g.symm (hh i), ?_⟩
    simpa [mul_smul] using hx
  · rintro ⟨h, hh, hx⟩
    refine ⟨g * h, fun i => ?_, ?_⟩
    · change g (h i.val) = _
      rw [hh]
      exact g.apply_symm_apply _
    · simpa [mul_smul] using hx

variable [TopologicalSpace X] [ContinuousSMul SInf X]

private theorem open_test {n : ℕ} {U : Set X} (hU : IsOpen U) (t : Fin n → ℕ) :
    IsOpen {x | test U t x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h, hh, hx⟩
  exact Filter.mem_of_superset
    ((continuous_const.smul continuous_id : Continuous fun z : X => h⁻¹ • z).continuousAt
      (hU.mem_nhds hx)) (fun z hz => ⟨h, hh, hz⟩)

-- Witnesses for successively longer initial tuples converge pointwise to the identity.
private theorem separates {y : X} {U V : Set X}
    (hv : IsOpen V) (hy : y ∈ V) (hd : Disjoint U V)
    (ht : ∀ n : ℕ, test U (Fin.val : Fin (n+1) → ℕ) y) : False := by
  unfold test at ht
  choose h hh hm using ht
  have hc : Tendsto h atTop (𝓝 (1 : SInf)) := by
    apply forward.isInducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hh n ⟨i, Nat.lt_succ_of_le hn⟩).symm
  have hl : Tendsto (fun n => (h n)⁻¹ • y) atTop (𝓝 y) := by
    simpa using hc.inv.smul (tendsto_const_nhds (x := y))
  obtain ⟨n, hn⟩ := (hl.eventually (hv.mem_nhds hy)).exists
  exact Set.disjoint_left.mp hd (hm n) hn

theorem coding : Expected.coding.{u,v} := by
  classical
  intro L _ a ha X _ _ m _ _ hact
  obtain ⟨σ, hp, he, hc⟩ := D02_03.realizeBorelAction hact
  letI : TopologicalSpace X := σ
  have hb : BorelSpace X := ⟨he.symm⟩
  obtain ⟨B, hB⟩ := exists_seq_basis X
  obtain ⟨d, hd⟩ := assign a ha
  let F : X → Str a := fun x r t => decide (test (B (d r)) t x)
  have truth (x : X) (r : L) (t : Fin (a r) → ℕ) :
      F x r t = true ↔ test (B (d r)) t x := decide_eq_true_iff
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply Measurable.of_eval
    intro r
    apply Measurable.of_eval
    intro t
    apply measurable_to_bool
    have eq : (fun x => F x r t) ⁻¹' {true} = {x | test (B (d r)) t x} :=
      Set.ext fun x => truth x r t
    rw [eq]
    exact (open_test (hB.isOpen (Set.mem_range_self _)) t).measurableSet
  · intro x y h
    by_contra hxy
    obtain ⟨U, V, hu, hv, hx, hy, huv⟩ := t2_separation hxy
    obtain ⟨_, ⟨k, rfl⟩, hk, hs⟩ := hB.exists_subset_of_mem_open hx hu
    apply separates hv hy (huv.mono_left hs)
    intro n
    obtain ⟨r, hr, hdr⟩ := hd n k
    have hxt : F x r Fin.val = true := by
      apply (truth _ _ _).mpr
      exact ⟨1, fun _ => rfl, by simpa [hdr] using hk⟩
    rw [h, truth, hdr, hr] at hxt
    exact hxt
  · intro g x
    funext r t
    change decide (test (B (d r)) t (g • x)) = decide (test (B (d r)) (g.symm ∘ t) x)
    simp only [translate]
  · intro x r t ht
    apply Bool.eq_false_iff.mpr
    rw [Ne, truth]
    rintro ⟨h, hh, _⟩
    exact ht fun i j hij => Fin.ext (h.injective ((hh i).trans (hij.trans (hh j).symm)))

end PC2D1.FND06.D02_04
