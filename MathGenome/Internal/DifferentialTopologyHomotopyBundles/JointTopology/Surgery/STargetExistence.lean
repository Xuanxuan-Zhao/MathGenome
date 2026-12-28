import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STargetExistence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SNoEscape
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_9
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Analysis.Convex.Topology

namespace JointTopology.TargetFlow
open SmoothManifolds ModelData Whitney Control TangentBundleData MaximalFlowData Set Filter
open scoped Topology
noncomputable section
universe u v w z

theorem presentation : presentationType.{u} := by
  intro n k M _ S A
  obtain ⟨L,h,g⟩ := exists_boundaryless_euclidean_smoothManifold A.smooth A.noBoundary
  obtain ⟨B⟩ := TangentBundle.exists_bundle L
  exact ⟨⟨L,h,g,B⟩⟩

variable {n m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {X : Set M} {ι : Type v}
  {D : Stratification S X ι} {T : System.{u,v,w,z} D}
  {R : ∀ i, Presentation (D.piece i)}
  {Y : ∀ i, VectorFieldData.SmoothField (R i).bundle}
  {P : Set (ModelData.Euclidean m)} {f : X → P} {b : ModelData.Euclidean m}
  {i : ι} {F : CurveFamily (D.piece i).carrier}

theorem velocity (hf : IsMaximalFamily (Y i) F) (x) (s) (hs : s ∈ (F.interval x).carrier) :
    Velocity (R i) (Y i) (F.curve x) s :=
  ⟨(hf x).2.2.1.1.continuousAt ((F.interval x).isOpen.mem_nhds hs),
    (hf x).2.2.1.2 s hs⟩

theorem translate (h : Lift D T R Y P f b) (hf : IsMaximalFamily (Y i) F)
    (x) (s) (hs : s ∈ (F.interval x).carrier) :
    (f (inclusion D i (F.curve x s))).val = (f (inclusion D i x)).val + s • b := by
  let g := fun t => (f (inclusion D i (F.curve x t))).val - t • b
  have dg (t) (ht : t ∈ (F.interval x).carrier) : HasDerivAt g 0 t := by
    have d := h.1 i _ t (velocity hf x t ht)
    simpa [g] using! d.sub ((hasDerivAt_id' t).smul_const b)
  have eq := (F.interval x).isOpen.is_const_of_deriv_eq_zero
    (F.interval x).ordConnected.isPreconnected
    (fun t ht => (dg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dg t ht).deriv) hs (hf x).1
  apply sub_eq_iff_eq_add.mp
  simpa [g,(hf x).2.1] using eq

/-- A convergent subsequence in X at finite time forces that time
to belong to the interval. -/
theorem extend (h : Lift D T R Y P f b) (hf : IsMaximalFamily (Y i) F)
    (x) (τ : ℝ) (s : ℕ → ℝ) (hi : ∀ l, s l ∈ (F.interval x).carrier)
    (hs : Tendsto s atTop (𝓝 τ)) (a : X)
    (lim : Tendsto (fun l => inclusion D i (F.curve x (s l))) atTop (𝓝 a)) :
    τ ∈ (F.interval x).carrier := by
  let := S.topologicalManifold.secondCountable
  have lm : Tendsto (fun l => (F.curve x (s l)).val) atTop (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp lim
  by_cases ha : a.val ∈ (D.piece i).carrier
  · let y : (D.piece i).carrier := ⟨a.val,ha⟩
    have ly : Tendsto (fun l => F.curve x (s l)) atTop (𝓝 y) :=
      tendsto_subtype_rng.mpr lm
    have lt : Tendsto (fun l => τ - s l) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := τ)).sub hs
    have ho := (Flow.flow.2.1 _ _ _ F hf).1
    have hz : (0,y) ∈ flowDomain F := (hf y).1
    obtain ⟨l,hl⟩ := ((lt.prodMk_nhds ly).eventually (ho.eventually_mem hz)).exists
    change τ - s l ∈ (F.interval (F.curve x (s l))).carrier at hl
    rw [(Flow.flow.2.2.1 _ _ _ F hf x _ (hi l)).1, mem_ofPred_eq] at hl
    rwa [add_sub_cancel] at hl
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.cover.ge a.property)
  have ne : (D.piece j).carrier ≠ (D.piece i).carrier := fun e => ha (e ▸ hj)
  have inc : Incident X (D.piece j) (D.piece i) :=
    ⟨ne,a.val,hj,a.property,mem_closure_iff_seq_limit.mpr
      ⟨_, fun l => (F.curve x (s l)).property,lm⟩⟩
  have low : Lower D j := ⟨i,inc⟩
  obtain ⟨U,ho,hu,_,ctrl⟩ := h.2 j low
  let p : (D.piece j).carrier := ⟨a.val,hj⟩
  have ct : NoEscape.Controlled (T j low).tube (Y j) U (F.interval x).carrier
      (Subtype.val ∘ F.curve x) p := by
    refine ⟨continuous_subtype_val.comp_continuousOn (hf x).2.2.1.1,?_⟩
    intro t ht htU _
    obtain ⟨dr,dp⟩ := ctrl i inc _ t htU (velocity hf x t ht)
    exact ⟨dr,(dp p).2⟩
  apply False.elim
  refine NoEscape.noLimit (T j low).tube (Y j) U _ _ p ho ?_
    (F.interval x).isOpen (F.interval x).ordConnected ct ?_ τ s hi hs lm
  · rintro _ ⟨q,rfl⟩
    exact hu q.property
  · rintro t ht ⟨q,hq⟩
    exact ((D.frontier j i inc).1 q.property).2 (hq.symm ▸ (F.curve x t).property)

theorem reach (cv : Convex ℝ P) (proper : ∀ K : Set P, IsCompact K → IsCompact (f ⁻¹' K))
    (h : Lift D T R Y P f b) (hf : IsMaximalFamily (Y i) F) (x) (t : ℝ)
    (ht : (f (inclusion D i x)).val + t • b ∈ P) : t ∈ (F.interval x).carrier := by
  let := S.topologicalManifold.secondCountable
  let I := (F.interval x).carrier
  let H := uIcc 0 t
  let y := (f (inclusion D i x)).val
  let line := fun r : ℝ => y + r • b
  have sub : line '' H ⊆ range (Subtype.val : P → _) := by
    rintro _ ⟨r,hr,rfl⟩
    rw [Subtype.range_coe]
    apply cv.segment_subset (f (inclusion D i x)).property ht
    change r ∈ uIcc 0 t at hr
    rw [← segment_eq_uIcc] at hr
    obtain ⟨a,c,ha,hc,hac,rfl⟩ := hr
    refine ⟨a,c,ha,hc,hac,?_⟩
    change a • y + c • (y + t • b) = y + (a • (0:ℝ) + c • t) • b
    rw [smul_add,← add_assoc,← add_smul,hac,one_smul,smul_zero,zero_add,
      smul_eq_mul,mul_smul]
  have ck : IsCompact ((Subtype.val : P → _) ⁻¹' (line '' H)) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset sub]
    exact isCompact_uIcc.image (continuous_const.add (continuous_id.smul continuous_const))
  have closed : closure (H ∩ I) ⊆ I := by
    intro τ hτ
    obtain ⟨s,hs,ls⟩ := mem_closure_iff_seq_limit.mp hτ
    have mem (l : ℕ) : inclusion D i (F.curve x (s l)) ∈ f ⁻¹' (Subtype.val ⁻¹' (line '' H)) :=
      ⟨s l,(hs l).1,(translate h hf x _ (hs l).2).symm⟩
    obtain ⟨a,_,φ,hφ,lim⟩ := (proper _ ck).tendsto_subseq mem
    exact extend h hf x τ (s ∘ φ) (fun l => (hs (φ l)).2) (ls.comp hφ.tendsto_atTop) a lim
  by_contra hn
  have pc : IsPreconnected H := isPreconnected_uIcc
  obtain ⟨r,hr,hrI,hrc⟩ := pc I (closure (H ∩ I))ᶜ (F.interval x).isOpen
    isClosed_closure.isOpen_compl (fun r _ => or_iff_not_imp_right.mpr
      fun hn' => closed (not_not.mp hn')) ⟨0,left_mem_uIcc,(hf x).1⟩
      ⟨t,right_mem_uIcc,fun hc => hn (closed hc)⟩
  exact hrc (subset_closure ⟨hr,hrI⟩)

theorem existence : existenceType.{u,v,w,z} := by
  intro n m k M _ S X ι D T R Y P f b cv proper h i
  obtain ⟨F,hf⟩ := Flow.flow.1 _ _ (Y i)
  obtain ⟨ho,sm⟩ := Flow.flow.2.1 _ _ _ F hf
  refine ⟨F,hf,ho,sm,fun x => ⟨(hf x).2.1,fun s => ⟨⟨?_,reach cv proper h hf x s⟩,?_⟩⟩⟩
  · intro hs
    rw [← translate h hf x s hs]
    exact Subtype.property _
  intro hs
  obtain ⟨domain,law⟩ := Flow.flow.2.2.1 _ _ _ F hf x s hs
  have hz : s + -s ∈ (F.interval x).carrier := by rw [add_neg_cancel]; exact (hf x).1
  refine ⟨translate h hf x s hs,?_,?_,fun t => ⟨?_,law t⟩⟩
  · rw [domain]
    exact hz
  · rw [law _ hz,add_neg_cancel,(hf x).2.1]
  · rw [domain]
    rfl

end
end JointTopology.TargetFlow
