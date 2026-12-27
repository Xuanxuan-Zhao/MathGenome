import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Basic.Countable.Basic

open Filter Topology Set

namespace JointAnalysis.AN03.UniversalClosed

private abbrev B := ℕ → ℕ
private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ
private def initial (n : ℕ) (p : B × B) : Word n :=
  fun i => (p.1 i, p.2 i)

private theorem mem_of_initial (F : Set (B × B)) (hF : IsClosed F) (p : B × B)
    (h : ∀ n, ∃ q ∈ F, initial n q = initial n p) : p ∈ F := by
  choose q hq he using h
  have coord (i : ℕ) : ∀ᶠ n in atTop, ((q n).1 i, (q n).2 i) = (p.1 i, p.2 i) := by
    filter_upwards [eventually_gt_atTop i] with n hn
    exact congrFun (he n) ⟨i, hn⟩
  have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq
      ((coord i).mono fun _ e => congrArg Prod.fst e)
  have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq
      ((coord i).mono fun _ e => congrArg Prod.snd e)
  exact hF.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall hq)

/-- Every closed subset of the Baire square is a section of one closed set. -/
theorem exists_universal_closed :
    ∃ U : Set ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)), IsClosed U ∧
      ∀ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F →
        ∃ a : ℕ → ℕ, ∀ p, (a, p) ∈ U ↔ p ∈ F := by
  classical
  obtain ⟨j, hj⟩ := exists_injective_nat (Σ n, Word n)
  -- Each test reads a fixed coordinate and applies only on its own cylinder.
  let test (n : ℕ) (s : Word n) : Set (B × B × B) :=
    {z | initial n z.2 = s → 0 < z.1 (j ⟨n, s⟩)}
  refine ⟨⋂ n, ⋂ s, test n s, isClosed_iInter fun n => isClosed_iInter fun s => ?_, ?_⟩
  · have hc : Continuous (fun z : B × B × B => initial n z.2) :=
      continuous_pi fun i =>
        ((continuous_apply i.val).comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_apply i.val).comp (continuous_snd.comp continuous_snd))
    exact (isClosed_discrete {w : Word n × ℕ | w.1 = s → 0 < w.2}).preimage
      (hc.prodMk ((continuous_apply (j ⟨n, s⟩)).comp continuous_fst))
  intro F hF
  let hits (k : ℕ) := ∃ n, ∃ q ∈ F, j ⟨n, initial n q⟩ = k
  refine ⟨fun k => if hits k then 1 else 0, fun p => ?_⟩
  simp only [mem_iInter, test, mem_ofPred_eq]
  constructor
  · intro hp
    apply mem_of_initial F hF p
    intro n
    have pos := hp n (initial n p) rfl
    have hit : hits (j ⟨n, initial n p⟩) := by
      by_contra h
      simp [h] at pos
    obtain ⟨m, q, hq, e⟩ := hit
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp (hj e)
    exact ⟨q, hq, eq_of_heq he⟩
  · rintro hp n s rfl
    have hit : hits (j ⟨n, initial n p⟩) := ⟨n, p, hp, rfl⟩
    simp [hit]

end JointAnalysis.AN03.UniversalClosed
