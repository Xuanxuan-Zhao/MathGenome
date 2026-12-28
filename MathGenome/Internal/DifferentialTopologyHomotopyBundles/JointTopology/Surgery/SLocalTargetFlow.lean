import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLocalTargetFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
import Batteries.Tactic.OpenPrivate

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control MaximalFlowData Set Filter
open scoped Topology
open private represent lowerLimit from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
universe u v w z

/-- Local finiteness keeps all the other strata away from a maximal stratum. -/
private lemma maximalNeighborhood {n : ℕ} {k : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : Manifold n k M} {X : Set M} {ι : Type v}
    (D : Stratification S X ι) (i : ι) (h : ¬ Lower D i)
    (a : (D.piece i).carrier) :
    ∀ᶠ x in 𝓝 (inclusion D i a), x.val ∈ (D.piece i).carrier := by
  filter_upwards [D.locallyFinite.closure.iInter_compl_mem_nhds
    (fun _ => isClosed_closure) (inclusion D i a)] with x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.ge x.property)
  by_cases e : (D.piece i).carrier = (D.piece j).carrier
  · exact e.symm ▸ hj
  have cl : inclusion D i a ∈ closure {y : X | y.val ∈ (D.piece j).carrier} := by
    by_contra hn
    exact mem_iInter₂.mp hx j hn (subset_closure hj)
  apply False.elim
  apply h
  refine ⟨j,e,a.val,a.property,(inclusion D i a).property,?_⟩
  exact (closure_minimal (show {y : X | y.val ∈ (D.piece j).carrier} ⊆
    Subtype.val ⁻¹' closure (D.piece j).carrier from fun _ hy => subset_closure hy)
    (isClosed_closure.preimage continuous_subtype_val)) cl

/-- Direct assembly on the locally finite partition. The compact-segment
arguments for existence and for continuity over lower strata already work
without a finite index type. -/
theorem localAssembly : localAssemblyType.{u,v,w,z} := by
  classical
  intro n m k M _ S X ι D T R Y P f b compat cv proper lift
  choose F hf op sm laws using existence D T R Y P f b cv proper lift
  have dom := fun i x s => ((laws i x).2 s).1
  have glue (q : ℝ × X) : ∃ y : X, ∀ i x, q.2 = inclusion D i x →
      y = inclusion D i ((F i).curve x q.1) := by
    obtain ⟨j,a,ha⟩ := represent D q.2
    refine ⟨inclusion D j ((F j).curve a q.1),?_⟩
    intro i x hx
    have eq : a.val = x.val := congrArg Subtype.val (ha.symm.trans hx)
    have : j = i := by
      by_contra ne
      exact disjoint_left.mp (D.disjoint ne) a.property (eq.symm ▸ x.property)
    subst j
    rw [Subtype.ext eq]
  choose Φ hΦ using glue
  have agree := fun i x (s : ℝ) => hΦ (s,inclusion D i x) i x rfl
  refine ⟨Φ,?_,?_,?_⟩
  · rintro ⟨t,x⟩ ht
    obtain ⟨i,a,rfl⟩ := represent D x
    have ha := (dom i a t).mpr ht
    by_cases low : Lower D i
    · exact lowerLimit F hf dom Φ agree compat lift low a t ha
    apply ContinuousAt.continuousWithinAt
    let g : X → (D.piece i).carrier := fun y =>
      if h : y.val ∈ (D.piece i).carrier then ⟨y.val,h⟩ else a
    have near : ∀ᶠ y in 𝓝 (inclusion D i a), inclusion D i (g y) = y := by
      filter_upwards [maximalNeighborhood D i low a] with y hy
      simp only [g,dite_eq_left hy]
      rfl
    have cg : Tendsto g (𝓝 (inclusion D i a)) (𝓝 a) :=
      tendsto_subtype_rng.mpr ((continuous_subtype_val.tendsto (inclusion D i a)).congr'
        (near.mono fun _ e => congrArg (fun y : X => y.val) e.symm))
    have pair : Tendsto (fun q : ℝ × X => (q.1,g q.2)) (𝓝 (t,inclusion D i a)) (𝓝 (t,a)) :=
      continuous_fst.continuousAt.prodMk_nhds (cg.comp continuous_snd.continuousAt)
    change Tendsto Φ _ _
    rw [agree]
    have ci : Continuous (inclusion D i) := continuous_subtype_val.subtype_mk _
    refine ((ci.tendsto _).comp ((sm i (t,a) ha).1.tendsto.comp pair)).congr' ?_
    filter_upwards [(continuous_snd.tendsto (t,inclusion D i a)).eventually near] with q hq
    exact (agree i (g q.2) q.1).symm.trans (congrArg Φ (Prod.ext rfl hq))
  · intro i
    refine ⟨F i,hf i,op i,sm i,fun x s => ⟨dom i x s,fun _ => agree i x s⟩,?_⟩
    intro x I γ hz init sol s hs _
    rw [agree]
    exact congrArg (inclusion D i) (((hf i x).2.2.2 I γ hz init sol).2 hs)
  · intro x
    obtain ⟨i,a,rfl⟩ := represent D x
    refine ⟨(agree i a 0).trans (congrArg _ (laws i a).1),?_⟩
    intro s hs
    obtain ⟨base,inv,back,add⟩ := ((laws i a).2 s).2 ((dom i a s).mpr hs)
    rw [agree]
    refine ⟨base,(dom i _ _).mp inv,?_,?_⟩
    · rw [agree,back]
    intro t
    refine ⟨by rw [← dom,← dom,(add t).1],?_⟩
    intro h
    rw [agree,agree,(add t).2 ((dom i a _).mpr h)]

end JointTopology.TargetFlow
