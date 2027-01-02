import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Configurations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_02

namespace PC2D1.FND06.Configurations
open PC2D1.FND05.SequenceTrees Analytic Set C02_01
universe u v

variable {X : Type u} [TopologicalSpace X] {G : Set (X × X)}

theorem smallUnion {B : ℕ → Set X} (h : ∀ i, Small G (B i)) : Small G (⋃ i, B i) := by
  choose U hu hs using h
  refine ⟨fun k => U k.unpair.1 k.unpair.2, fun _ => hu _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs i hi)
  exact mem_iUnion.mpr ⟨Nat.pair i j, by simpa using hj⟩

theorem smallHull {B : Set X} (h : Small G B) :
    ∃ D, Small G D ∧ @MeasurableSet X (borel X) D ∧ B ⊆ D := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨U, hu, hs⟩ := h
  exact ⟨_, ⟨U, hu, Subset.rfl⟩, MeasurableSet.iUnion fun i => (hu i).1, hs⟩

theorem largePiece {m : ℕ} {A : Set (Config X m)} (h : Large G A)
    (U : ℕ → Set (Config X m)) (hc : A ⊆ ⋃ i, U i) : ∃ i, Large G (A ∩ U i) := by
  by_contra! hn
  unfold Large at hn
  push Not at hn
  choose B hb hit using hn
  obtain ⟨c, ha, hout⟩ := h _ (smallUnion hb)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc ha)
  obtain ⟨j, hj⟩ := hit i c ⟨ha, hi⟩
  exact hout j (mem_iUnion.mpr ⟨i, hj⟩)

variable [PolishSpace X] {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]

theorem closedWitness {G : Set (X × X)} (hg : analytic G) :
    ∃ F : Set ((X × X) × Baire), IsClosed F ∧ G = Prod.fst '' F :=
  (analytic_iff_closed G).mp hg

private theorem interA {A B : Set X} (ha : analytic A) (hb : analytic B) :
    analytic (A ∩ B) := by
  let S : Bool → Set X := fun b => if b then A else B
  have e : A ∩ B = ⋂ b, S b := by
    ext x
    rw [mem_inter_iff, mem_iInter]
    exact ⟨fun h b => by cases b; exact h.2; exact h.1, fun h => ⟨h true,h false⟩⟩
  rw [e]
  exact analytic_iInter (fun b => by cases b; exact hb; exact ha)

private theorem preA {A : Set Y} {f : X → Y} (hf : Continuous f) (ha : analytic A) :
    analytic (f ⁻¹' A) := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  exact analytic_preimage hf.measurable ha

private theorem imageA {A : Set X} {f : X → Y} (hf : Continuous f) (ha : analytic A) :
    analytic (f '' A) := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  let := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  exact analytic_image hf.measurable ha

private def neighbors (G : Set (X × X)) (A : Set X) := {x | ∃ y ∈ A, (x,y) ∈ G}

private theorem neighborsA (hg : analytic G) {A : Set X} (ha : analytic A) :
    analytic (neighbors G A) := by
  have e : neighbors G A = Prod.fst '' (G ∩ Prod.snd ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x,y),⟨h,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨h,hy⟩,rfl⟩
      exact ⟨y,hy,h⟩
  rw [e]
  exact analytic_projection (interA hg (preA continuous_snd ha))

theorem independentHull {G : Set (X × X)} (hg : analytic G) (symm : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    {A : Set X} (ha : analytic A) (hi : Independent G A) :
    ∃ B, @MeasurableSet X (borel X) B ∧ A ⊆ B ∧ Independent G B := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  have sep {D : Set X} (hd : analytic D) (h : Disjoint A (neighbors G D)) :=
    C02_02.separation ((standardAnalytic_iff _).mpr ha)
      ((standardAnalytic_iff _).mpr (neighborsA hg hd)) h
  obtain ⟨B,hb,hab,hdis⟩ := sep ha (disjoint_left.mpr fun x hx ⟨y,hy,e⟩ => hi x hx y hy e)
  obtain ⟨C,hc,hac,hdis'⟩ := sep (analytic_of_borel hb)
    (disjoint_left.mpr fun x hx ⟨y,hy,e⟩ => disjoint_left.mp hdis hy ⟨x,hx,symm _ _ e⟩)
  exact ⟨B ∩ C,hb.inter hc,subset_inter hab hac,
    fun x hx y hy e => disjoint_left.mp hdis' hx.2 ⟨y,hy.1,e⟩⟩

private theorem borelA {A : Set X} (h : @MeasurableSet X (borel X) A) : analytic A := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact analytic_of_borel h

private theorem openA {A : Set X} (h : IsOpen A) : analytic A := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact analytic_of_borel h.measurableSet

variable {s : ℕ → Word Bool} {F : Set ((X × X) × Baire)} {n : ℕ} {A : Set (Config X n)}

private theorem extA (hf : IsClosed F) (ha : analytic A) : analytic (extend s F A) := by
  have hc (b : Bool) : Continuous (copy (X := X) (n := n) b) :=
    (continuous_pi fun i => (continuous_apply (b,i)).comp continuous_fst).prodMk
      (continuous_pi fun e => (continuous_apply (some (b,e))).comp continuous_snd)
  have ht : Continuous (bridge (X := X) (n := n) s) := by
    unfold bridge
    fun_prop
  have he : extend s F A = (⋂ b, copy b ⁻¹' A) ∩ bridge s ⁻¹' F := by
    ext c
    simp [extend]
  rw [he]
  apply interA (analytic_iInter fun b => preA (hc b) ha)
  apply preA ht
  let := borel ((X × X) × Baire)
  have : BorelSpace ((X × X) × Baire) := ⟨rfl⟩
  exact analytic_of_borel hf.measurableSet

theorem extension {s : ℕ → Word Bool} {G : Set (X × X)} {F : Set ((X × X) × Baire)}
    (hf : IsClosed F) (he : G = Prod.fst '' F)
    (symm : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    {n : ℕ} {A : Set (Config X n)}
    (hv : A ⊆ {c | Valid s F n c}) (ha : analytic A) (hl : Large G A) :
    extend s F A ⊆ {c | Valid s F (n+1) c} ∧ analytic (extend s F A) ∧ Large G (extend s F A) := by
  refine ⟨?_, extA hf ha, ?_⟩
  · intro c hc
    change Valid s F (n+1) c
    rw [Valid]
    exact ⟨fun b => hv (hc.1 b), hc.2⟩
  intro B hb
  obtain ⟨D,hd,hdm,hbd⟩ := smallHull hb
  let ev (i : Bits n) (c : Config X n) := c.1 i
  have cev (i) : Continuous (ev i) := (continuous_apply i).comp continuous_fst
  let R := A ∩ ⋂ i, ev i ⁻¹' Dᶜ
  let P := ev (node s n) '' R
  have hp : analytic P := imageA (cev _) (interA ha
    (analytic_iInter fun i => preA (cev i) (borelA hdm.compl)))
  have hni : ¬ Independent G P := by
    intro hi
    obtain ⟨C,hc,hpc,hic⟩ := independentHull
      ((analytic_iff_closed G).mpr ⟨F,hf,he⟩) symm hp hi
    obtain ⟨U,hu,hs⟩ := hd
    have hdc : Small G (D ∪ C) := by
      refine ⟨(fun i => Nat.casesOn i C U), ?_, ?_⟩
      · rintro (_|i)
        · exact ⟨hc,hic⟩
        · exact hu i
      · rintro x (hx|hx)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
          exact mem_iUnion.mpr ⟨i+1,hi⟩
        · exact mem_iUnion.mpr ⟨0,hx⟩
    obtain ⟨c,hca,ho⟩ := hl _ hdc
    exact ho (node s n) (Or.inr (hpc ⟨c,⟨hca,mem_iInter.mpr fun i h => ho i (Or.inl h)⟩,rfl⟩))
  unfold Independent at hni
  push Not at hni
  obtain ⟨_,⟨a,ha',rfl⟩,_,⟨b,hb',rfl⟩,edge⟩ := hni
  rw [he] at edge
  obtain ⟨⟨p,w⟩,hw,ep⟩ := edge
  change p = _ at ep
  subst p
  let t : Bool → Config X n := fun i => if i then b else a
  have ht (i) : t i ∈ R := by cases i; exact ha'; exact hb'
  let c : Config X (n+1) :=
    (fun i : Bool × Bits n => (t i.1).1 i.2,
     fun e : Option (Bool × Split n) => e.elim w (fun j => (t j.1).2 j.2))
  refine ⟨c, ⟨fun i => (ht i).1, hw⟩, ?_⟩
  intro i hi
  change Bool × Bits n at i
  exact (mem_iInter.mp (ht i.1).2 i.2) (hbd hi)

attribute [local instance] PiNat.metricSpaceNatNat
open TopologicalSpace

theorem thin {X : Type u} [MetricSpace X] [PolishSpace X] {G : Set (X × X)}
    {m : ℕ} {A : Set (Config X m)} (ha : analytic A) (hl : Large G A) (ε : ℝ) (hε : 0 < ε) :
    ∃ D ⊆ A, analytic D ∧ Large G D ∧
      ∃ r : ℝ, r < ε ∧ ∀ c ∈ D, ∀ d ∈ D,
        (∀ i, dist (c.1 i) (d.1 i) ≤ r) ∧ (∀ e, dist (c.2 e) (d.2 e) ≤ r) := by
  letI := borel X
  have hem : Small G ∅ :=
    ⟨fun _ => ∅, fun _ => ⟨MeasurableSet.empty, fun _ hx => False.elim hx⟩, empty_subset _⟩
  obtain ⟨c₀,_⟩ := hl _ hem
  have : Nonempty (Config X m) := ⟨c₀⟩
  let z := denseSeq (Config X m)
  let U (i : ℕ) := Metric.ball (z i) (ε / 2 / 2)
  have cov : A ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr
    (Metric.denseRange_iff.mp (denseRange_denseSeq _) x _ (half_pos (half_pos hε)))
  obtain ⟨i,hi⟩ := largePiece hl U cov
  refine ⟨A ∩ U i,inter_subset_left,interA ha (openA Metric.isOpen_ball),hi,
    ε/2,half_lt_self hε,?_⟩
  intro c hc d hd
  have h : dist c d ≤ ε / 2 := calc
    _ ≤ dist c (z i) + dist d (z i) := dist_triangle_right _ _ _
    _ ≤ ε / 2 / 2 + ε / 2 / 2 := add_le_add (Metric.mem_ball.mp hc.2).le (Metric.mem_ball.mp hd.2).le
    _ = _ := add_halves _
  rw [Prod.dist_eq, max_le_iff] at h
  exact ⟨fun j => (dist_le_pi_dist _ _ j).trans h.1,fun j => (dist_le_pi_dist _ _ j).trans h.2⟩

end PC2D1.FND06.Configurations
