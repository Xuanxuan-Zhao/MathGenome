import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D02_01
open MetricNames Oracle FND04 PairData Pair PrefixOpen
open OracleBlocks (Generated generatedInterpreter)
open private small positive full_eq even from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PrefixOpen
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {a : ℕ → X} {b : ℕ → Y}

private def answer (z : ℕ) : ℕ :=
  if fstT z % 2 = 0 then 0 else if sndT z = sndT (fstT z / 2) then 1 else 0

private theorem answer_pr : Primrec answer :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp fstT_pr (.const 2)) (.const 0))
    (.const 0) (Primrec.ite (Primrec.eq.comp sndT_pr
      (sndT_pr.comp (Primrec.nat_div.comp fstT_pr (.const 2)))) (.const 1) (.const 0))

private theorem outputOracle :
    ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e A q, computes e A q →
      computes (k e) A (characteristic (join ∅ (graph q))) := by
  have read := (Generated.pr _ (pairT_pr.comp fstT_pr
    (fstT_pr.comp (Primrec.nat_div.comp sndT_pr (.const 2))))).bind generatedInterpreter
  obtain ⟨k,hk,h⟩ := (((Generated.pr _ sndT_pr).pair read).bind
    (.pr _ answer_pr)).uniform.parameters
  refine ⟨k,hk,?_⟩
  intro e A q he n
  have hb := full_eq ∅ q n
  unfold full at hb
  rw [h]
  simp only [Part.bind_some, OracleBlocks.Machine.left, OracleBlocks.Machine.right,
    Part.eq_some_iff.mpr (he (fstT (n/2))), Part.map_some, Part.mem_some_iff]
  split at hb
  · rw [characteristic,Option.some.inj hb]
    simp [bit,answer, *]
  · by_cases ht : q (fstT (n/2)) = sndT (n/2) <;>
      simp [characteristic,Option.some.inj hb,answer, *]

theorem forward (ha : Presentation a) (hb : Presentation b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ A (f : X → Y) e,
      Realizes a b A e f → NamesPreimages a b A (t e) f := by
  obtain ⟨r,hr⟩ := ballTheorem b hb
  obtain ⟨d,hd⟩ := convertTheorem a ha
  obtain ⟨k,hk,h⟩ := outputOracle
  obtain ⟨sub,hs,hspec⟩ := OraclePrograms.substitution
  obtain ⟨s,hp,_,hs'⟩ := OraclePrograms.specialization
  refine ⟨fun e => s d (sub (k e) r),
    (hp.comp (.const d) (hs.comp hk (.const r))).to_comp,?_⟩
  intro A f e he
  have test (j : ℕ) := hd A (sub (k e) r) j (f ⁻¹' basic b j) (by
    intro x p hx
    obtain ⟨q,hq,hv⟩ := he x p hx
    rw [hspec _ _ _ _ (h _ _ _ hq)]
    exact hr ∅ j _ _ hv)
  obtain ⟨q,hq,_⟩ := test 0
  refine ⟨fun z => q (pairT (sub (k e) r) z),fun z => by rw [hs']; exact hq _,?_⟩
  intro j
  obtain ⟨q',hq',ho⟩ := test j
  have eq : q = q' := funext fun z => Part.mem_unique (hq z) (hq' z)
  subst q'
  exact ho

private theorem liftIndex :
    ∃ l : ℕ → ℕ, Primrec l ∧ ∀ d A B q, computes d A q → computes (l d) (join A B) q := by
  obtain ⟨e,he⟩ := ((Generated.pr _ (Primrec.nat_mul.comp (.const 2) Primrec.id)).bind
    Generated.ask).uniform
  obtain ⟨sub,hs,h⟩ := OraclePrograms.substitution
  refine ⟨sub e,hs.comp (.const e) .id,?_⟩
  intro d A B q hd
  have hq : computes e (join A B) (characteristic A) := by
    intro n
    simp only [he,Part.bind_some,id_eq,Part.mem_some_iff,characteristic,bit]
    exact congrArg Bool.toNat (decide_eq_decide.mpr (even A B n).symm)
  rw [computes,h _ _ _ _ hq]
  exact hd

private theorem unpause :
    ∃ g : OracleBlocks.Family, Generated g ∧ ∀ A z k, k ∈ g A z ↔ z = k+1 := by
  let c : ℕ → ℕ := fun z => if fstT z = sndT z + 1 then 0 else 1
  have hc : Primrec c := Primrec.ite (Primrec.eq.comp fstT_pr (Primrec.succ.comp sndT_pr))
    (.const 0) (.const 1)
  refine ⟨_,OracleBlocks.generatedSearch _ (Generated.pr c hc),?_⟩
  intro A z k
  constructor
  · intro h
    simpa [c] using (Nat.mem_rfind.mp h).1
  · rintro rfl
    apply Nat.mem_rfind.mpr
    exact ⟨by simp [c],fun {m} hm => by simp [c,Nat.ne_of_gt hm]⟩

private def request (z : ℕ) :=
  pairT (fstT (fstT z))
    (pairT (dyBall (fstT (sndT z)) (sndT (fstT z))) (sndT (sndT z)))

private theorem request_pr : Primrec request :=
  pairT_pr.comp (fstT_pr.comp fstT_pr)
    (pairT_pr.comp (Primrec₂.natPair.comp (fstT_pr.comp sndT_pr)
      (RationalCodes.dyadicTheorem.2.2.1.comp (sndT_pr.comp fstT_pr))) (sndT_pr.comp sndT_pr))

private theorem branch (ha : Presentation a) :
    ∃ r, ∀ A (x : X) p, Valid a p x → ∀ d q, computes d (join A (graph p)) q →
      ∀ n i t, (phi r (join A (graph p)) (pairT (pairT d n) (pairT i t))).Dom ↔
        ∃ k, q (pairT (dyBall i n) t) = k+1 ∧ x ∈ basic a k := by
  obtain ⟨e,he⟩ := ballTheorem a ha
  obtain ⟨g,hg,hu⟩ := unpause
  have test : Generated (phi e) := OracleBlocks.Uniform.generated ⟨e,fun _ _ => rfl⟩
  obtain ⟨r,hr⟩ := ((((Generated.pr _ request_pr).bind generatedInterpreter).bind hg).bind test).uniform
  refine ⟨r,?_⟩
  intro A x p hp d q hd n i t
  rw [hr]
  simp only [Part.bind_some,request,OracleBlocks.Machine.left,OracleBlocks.Machine.right,
    Part.eq_some_iff.mpr (hd (pairT (dyBall i n) t))]
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨k,hk,hy⟩ := Part.mem_bind_iff.mp hy
    exact ⟨k,(hu ..).mp hk,(he A k x p hp).mp (Part.dom_iff_mem.mpr ⟨_,hy⟩)⟩
  · rintro ⟨k,hk,hx⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((he A k x p hp).mpr hx)
    exact ⟨y,Part.mem_bind_iff.mpr ⟨k,(hu ..).mpr hk,hy⟩⟩

theorem backward (ha : Presentation a) (hb : Presentation b) :
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ A (f : X → Y) e,
      NamesPreimages a b A e f → Realizes a b A (t e) f := by
  obtain ⟨l,hl,hleft⟩ := liftIndex
  obtain ⟨r,hr⟩ := branch ha
  obtain ⟨race,_,h⟩ := OraclePrograms.dovetail
  have run : Generated (phi (race r)) :=
    OracleBlocks.Uniform.generated ⟨_,fun _ _ => rfl⟩
  obtain ⟨k,hk,hk'⟩ := (run.bind (.pr _ (fstT_pr.comp fstT_pr))).uniform.parameters
  refine ⟨fun e => k (l e),(hk.comp hl).to_comp,?_⟩
  rintro A f e ⟨q,hq,hf⟩ x p hp
  let B := join A (graph p)
  have test (n i : ℕ) :
      (∃ t, (phi r B (pairT (pairT (l e) n) (pairT i t))).Dom) ↔
        dist (f x) (b i) < error n := by
    rw [← dyBall_mem (a := b)]
    change _ ↔ x ∈ f ⁻¹' basic b (dyBall i n)
    rw [hf _ x]
    exact exists_congr fun t => hr A x p hp _ _ (hleft e A _ q hq) n i t
  have total (n : ℕ) : ∃ z, z ∈ phi (race r) B (pairT (l e) n) := by
    apply Part.dom_iff_mem.mp
    apply (h r B _).1.mpr
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hb.1 (f x) _ (positive n)
    obtain ⟨t,ht⟩ := (test n i).mpr hi
    exact ⟨pairT i t,ht⟩
  choose z hz using total
  refine ⟨fun n => fstT (fstT (z n)),?_,?_⟩
  · intro n
    rw [hk']
    exact Part.mem_bind_iff.mpr ⟨_,hz n,Part.mem_some _⟩
  · intro n
    rw [dist_comm]
    apply (test n _).mp
    refine ⟨sndT (fstT (z n)),?_⟩
    rw [(reconstruction _).1]
    exact Part.dom_iff_mem.mpr ⟨_,(h r B _).2 _ (hz n)⟩

theorem basic_inside (ha : DenseRange a) {U : Set X} (ho : IsOpen U)
    {x : X} (hx : x ∈ U) : ∃ j, x ∈ basic a j ∧ basic a j ⊆ U := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨n,hn⟩ := small (half_pos hr)
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha x _ (positive n)
  refine ⟨dyBall i n,(dyBall_mem ..).mpr hi,?_⟩
  intro y hy
  apply hs
  rw [Metric.mem_ball]
  have h := (dyBall_mem ..).mp hy
  linarith [dist_triangle y (a i) x,dist_comm x (a i)]

theorem named_open {q : Name} {U : Set X} (h : OpenName a q U) : IsOpen U := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨t,j,ht,hxj⟩ := (h x).mp hx
  have ho : IsOpen (basic a j) := Metric.isOpen_ball
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hxj
  exact ⟨r,hr,fun y hy => (h y).mpr ⟨t,j,ht,hs hy⟩⟩

theorem continuous_iff_named (ha : DenseRange a) (hb : DenseRange b) (f : X → Y) :
    Continuous f ↔ ∃ q, FunctionName a b q f := by
  classical
  constructor
  · intro hf
    let q : Name := fun z =>
      if basic a (sndT z) ⊆ f ⁻¹' basic b (fstT z) then sndT z + 1 else 0
    refine ⟨q,?_⟩
    intro k x
    constructor
    · intro hx
      have ho : IsOpen (basic b k) := Metric.isOpen_ball
      obtain ⟨j,hj,hs⟩ := basic_inside ha (ho.preimage hf) hx
      exact ⟨j,j,by simp [q,hs],hj⟩
    · rintro ⟨t,j,ht,hj⟩
      simp only [q,OracleBlocks.Machine.left,OracleBlocks.Machine.right] at ht
      split at ht
      · rename_i hs
        obtain rfl := Nat.succ.inj ht
        exact hs hj
      · omega
  · rintro ⟨q,hq⟩
    apply continuous_def.mpr
    intro V hV
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨j,hj,hs⟩ := basic_inside hb hV (show f x ∈ V from hx)
    obtain ⟨r,hr,hrj⟩ := Metric.isOpen_iff.mp (named_open (hq j)) x hj
    exact ⟨r,hr,fun _ hy => hs (hrj hy)⟩

theorem metricTheorem : metricSpec.{u,v} := by
  intro X Y instX instY a b ha hb
  obtain ⟨t,ht,hf⟩ := forward ha hb
  obtain ⟨s,hs,hg⟩ := backward ha hb
  refine ⟨⟨t,s,ht,hs,fun A f e => ⟨hf A f e,hg A f e⟩⟩,?_,
    continuous_iff_named ha.1 hb.1⟩
  intro A f
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨e,he⟩
    exact ⟨_,hf A f e he⟩
  · rintro ⟨d,hd⟩
    exact ⟨_,hg A f d hd⟩
  · rintro ⟨e,he⟩
    obtain ⟨q,_,hq⟩ := hf A f e he
    exact (continuous_iff_named ha.1 hb.1 f).mpr ⟨q,hq⟩

end
end PC2D1.FND05.D02_01
