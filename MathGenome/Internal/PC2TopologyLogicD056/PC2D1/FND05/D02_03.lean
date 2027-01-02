import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SparseSum
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DigitObstructions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleRuns

namespace PC2D1.FND05.D02_03
open MetricNames RationalCodes Enumeration RealOperations DigitObstructions Filter Topology
open FND04.PairData FND04.Pair
noncomputable section

private theorem graph_iff (p : Name) (i : ℕ) :
    i ∈ graph p ↔ p (fstT i) = sndT i := by
  constructor
  · rintro ⟨n,rfl⟩
    rw [(projections ..).1, (projections ..).2]
  · intro h
    exact ⟨fstT i, by dsimp; rw [h]; exact (reconstruction i).1⟩

private theorem finiteRead {e y : ℕ} {p : Name} (h : y ∈ Oracle.phi e (graph p) 0) :
    ∃ n, ∀ q, Agrees p q n → y ∈ Oracle.phi e (graph q) 0 := by
  obtain ⟨s,l,hv,hl⟩ := (Oracle.exactness.2.2 ..).mp h
  refine ⟨Oracle.use l, fun q hq => (Oracle.exactness.2.2 ..).mpr ⟨s,l,hv,?_⟩⟩
  rintro ⟨i,b⟩ hi
  have he : Oracle.full (graph q) i = Oracle.full (graph p) i := by
    unfold Oracle.full Oracle.bit
    congr 1
    apply decide_eq_decide.mpr
    rw [graph_iff, graph_iff, hq _ (lt_of_le_of_lt (reconstruction i).2.1 (Oracle.lt_use hi))]
  change Oracle.full (graph q) i = some b
  rw [he]
  exact hl _ hi

private theorem zeroTest {R} (h : Semi R) : OpenTest (fun x => R x 0) := by
  obtain ⟨e,he⟩ := h
  let z : Name := fun _ => code 0
  have hz : Valid center z 0 := by
    intro n
    simpa [z,center,rat_code] using RealOperations.pos n
  refine ⟨fun p => (Oracle.phi e (inputs p z) 0).Dom,
    fun x p hp => he x 0 p z hp hz, ?_⟩
  intro p hp
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨n,hn⟩ := finiteRead hy
  refine ⟨n, fun q hq => Part.dom_iff_mem.mpr ⟨y,hn (fun i => pairT (q i) (z i)) ?_⟩⟩
  intro i hi
  exact congrArg (fun a => pairT a (z i)) (hq i hi)

theorem operations : operationsSpec :=
  ⟨cutsTheorem, RealOperations.arithmeticTheorem, comparisonTheorem,
    fun h => tests.1 (zeroTest h), fun h => tests.2.2 (zeroTest h),
    fun h => tests.2.1 (zeroTest h)⟩

theorem decimal : decimalSpec := by
  classical
  refine ⟨obstruction, reverse, ?_⟩
  rintro ⟨e,he⟩
  let F : Name → Name := fun p i =>
    if h : (Oracle.phi e (graph p) i).Dom then (Oracle.phi e (graph p) i).get h else 0
  have hf (x) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (p) (hp : Valid center p x) :
      Oracle.computes e (graph p) (F p) ∧ Decimal (F p) x := by
    obtain ⟨d,hd,hx'⟩ := he x hx p hp
    have eq : F p = d := by
      funext i
      have hi := Part.dom_iff_mem.mpr ⟨d i, hd i⟩
      dsimp [F]
      rw [dif_pos hi]
      exact Part.mem_unique (Part.get_mem _) (hd i)
    rw [eq]
    exact ⟨hd,hx'⟩
  apply obstruction
  refine ⟨F, fun x hx p hp => (hf x hx p hp).2, ?_⟩
  intro x hx p hp
  obtain ⟨n,hn⟩ := finiteRead ((hf x hx p hp).1 0)
  exact ⟨n, fun y hy q hq hag => Part.mem_unique (hn q hag) ((hf y hy q hq).1 0)⟩

open SparseSum

theorem limit_not_computable : ¬ ComputablePoint center (1 + value K) := by
  intro h
  have one : ComputablePoint center 1 := by
    refine ⟨fun _ => code 1, ?_, Computable.const _⟩
    intro n
    simpa [center,rat_code] using RealOperations.pos n
  have hv : ComputablePoint center (value K) := by
    simpa using RealOperations.arithmeticTheorem.2.1.2 _ _ h one trivial
  obtain ⟨p,hp,cp⟩ := hv
  obtain ⟨_,d,_,cd,hd⟩ := recovery
  apply C02_02.diagonal.2.1
  refine ⟨d p,cd p cp,fun i => ?_⟩
  rw [hd K p hp i]
  exact ⟨fun hi => if_pos hi, fun hi => if_neg hi⟩

theorem noModuli {r : ℕ → ℚ} {x : ℝ} (cr : Computable (fun n => code (r n)))
    (lim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x)) (hx : ¬ ComputablePoint center x) :
    (¬ ∃ m : ℕ → ℕ, Computable m ∧ ∀ k n, m k ≤ n → dist (r n : ℝ) x ≤ error k) ∧
    (¬ ∃ m : ℕ → ℕ, Computable m ∧ ∀ k i j, m k ≤ i → m k ≤ j →
        dist (r i : ℝ) (r j : ℝ) ≤ error k) := by
  have bad (m : ℕ → ℕ) (cm : Computable m)
      (hm : ∀ k, dist (r (m k) : ℝ) x ≤ error k) : False := by
    let p : Name := fun k => code (r (m k))
    have hw : Weak center p x := by
      intro k
      simpa [p,center,rat_code] using hm k
    exact hx ⟨_, (shiftTheorem center p x).2 hw,
      (cr.comp cm).comp Primrec.succ.to_comp⟩
  constructor
  · rintro ⟨m,cm,hm⟩
    exact bad m cm (fun k => hm k _ le_rfl)
  · rintro ⟨m,cm,hm⟩
    apply bad m cm
    intro k
    apply le_of_tendsto (tendsto_const_nhds.dist lim)
    exact (eventually_ge_atTop (m k)).mono fun j hj => hm k _ j le_rfl hj

theorem specker : speckerSpec := by
  obtain ⟨p,cp,hp⟩ := (C02_01.presentations K).2.2.1.mp C02_02.ceK
  obtain ⟨mono,bnd,_,_,lim⟩ := approximation.2.2 p K hp
  let r : ℕ → ℚ := fun n => 1 - eps n + rat (stage p n)
  have cr : Computable (fun n => code (r n)) := by
    have pr : Primrec (fun z : ℕ => code (1 - eps (fstT z) + rat (sndT z))) :=
      (((Q.const 1).sub (qeps fstT_pr)).add (Q.read sndT_pr)).encode
    simpa [Function.comp_def,r] using pr.to_comp.comp
      (pairT_pr.to_comp.comp Computable.id (approximation.2.1 p cp))
  have convR : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (1 + value K)) := by
    simpa [r,center] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub small).add lim
  refine ⟨r,cr,?_,?_,_,convR,limit_not_computable,noModuli cr convR limit_not_computable⟩
  · intro i j hij
    have he : eps j < eps i := by
      unfold eps
      exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_right₀ (by norm_num) hij)
    exact add_lt_add_of_lt_of_le (sub_lt_sub_left he 1) (mono hij.le)
  · intro n
    have he : eps n ≤ 1 := by
      unfold eps
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hn : 0 < eps n := by unfold eps; positivity
    obtain ⟨hl,hu⟩ := bnd n
    change 0 ≤ 1 - eps n + rat (stage p n) ∧ 1 - eps n + rat (stage p n) ≤ 2
    constructor <;> linarith

end
end PC2D1.FND05.D02_03
