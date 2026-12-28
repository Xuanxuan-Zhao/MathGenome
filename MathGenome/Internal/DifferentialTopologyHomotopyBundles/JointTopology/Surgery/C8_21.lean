import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_21
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SOverLiftStep
import Batteries.Tactic.OpenPrivate

namespace JointTopology.OverStep
open Whitney Control ControlOver AmbientTubes SmoothManifolds
  FiniteRegularityData BundleData FrameData Set Filter Topology
noncomputable section
universe u v w z a b c d
open private uniqueV pushOf changeV smoothD readPair writePair pr sq scalarD from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SOverLiftStep
open private center from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
set_option maxHeartbeats 1000000

/-- Glue in each chart, using the linear transition law to identify the sums. -/
private theorem glueField {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n k M) (P : ∀ x, Tangent S x → Prop)
    (patches : ∀ x : M, ∃ e ∈ S.smoothStructure.val,
      ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ s : M → Euclidean n, SmoothOnBase S s O ∧
        ∀ y ∈ O, ∃ h : y ∈ e.source, ∃ a : e ∈ S.smoothStructure.val,
          P y (tangentClass _ y e a h (s y)))
    (aff : ∀ x e (a : e ∈ S.smoothStructure.val) (h : x ∈ e.source)
      (I : Finset M) (r : M → ℝ) (s : M → Euclidean n),
      (∑ i ∈ I, r i) = 1 →
      (∀ i ∈ I, P x (tangentClass _ x e a h (s i))) →
      P x (tangentClass _ x e a h (∑ i ∈ I, r i • s i))) :
    ∃ η, SmoothField S η ∧ ∀ x, P x (η x) := by
  classical
  choose e ae O ho xo s hs good using patches
  obtain ⟨ρ,hr,_,hf,ht,sub⟩ := Partition.smoothPartition S O ho (fun x => ⟨x,xo x⟩)
  let v (c : ModelChart n k M) (i x : M) := chartDerivative (e i) c id x (s i x)
  let Z (c : ModelChart n k M) (x : M) := ∑ᶠ i, ρ i x • v c i x
  have repr (c : ModelChart n k M) (x : M) (I : Finset M)
      (hi : ∀ i, x ∈ tsupport (ρ i) → i ∈ I) :
      Z c x = ∑ i ∈ I, ρ i x • v c i x := by
    apply finsum_eq_sum_of_support_subset
    intro i h
    exact hi i (subset_closure (show ρ i x ≠ 0 from fun hz => h (by simp [hz])))
  have localEq (c : ModelChart n k M) (ac : c ∈ S.smoothStructure.val)
      (x : M) (xc : x ∈ c.source) (i : M) (hi : x ∈ tsupport (ρ i)) :
      tangentClass _ x c ac xc (v c i x) =
        tangentClass _ x (e i) (ae i) (good i x (sub i hi)).choose (s i x) :=
    changeV S (ae i) _ ac xc _
  choose d ad xd using S.smoothStructure.property.1.1
  let η := fun x => tangentClass _ x (d x) (ad x) (xd x) (Z (d x) x)
  refine ⟨η,?_,?_⟩
  · intro c ac x xc
    have sm (i : M) : VectorSmoothAt S.smoothStructure.val (fun y => ρ i y • v c i y) x := by
      by_cases hi : x ∈ tsupport (ρ i)
      · have hρ : VectorSmoothAt S.smoothStructure.val (ρ i) x :=
          (scalarContDiffAt_iff _ _ _ _).mp (hr i x)
        have hv : VectorSmoothAt S.smoothStructure.val (v c i) x :=
          (smoothD S (ae i) (good i x (sub i hi)).choose
            (Tensors.chartCoordinate_smoothAt S c ac x xc)).clm_apply (hs i x (sub i hi))
        exact (hρ.prod hv).postcomp (contDiff_fst.smul contDiff_snd)
      apply (VectorSmoothAt.const _ 0 x).congr
      filter_upwards [(isClosed_tsupport (ρ i)).compl_mem_nhds hi] with y hy
      have hz : ρ i y = 0 := Function.notMem_support.mp (fun h => hy (subset_closure h))
      simp [hz]
    obtain ⟨V,hV,fin⟩ := hf x
    have smoothZ : VectorSmoothAt S.smoothStructure.val (Z c) x := by
      apply (VectorSmoothAt.sum (κ := ↥fin.toFinset)
        (f := fun i y => ρ i.val y • v c i.val y) (fun i => sm i.val)).congr
      filter_upwards [hV] with y hy
      rw [repr c y fin.toFinset (fun i h => fin.mem_toFinset.mpr ⟨y,h,hy⟩)]
      exact Finset.sum_attach _ (fun i => ρ i y • v c i y)
    obtain ⟨U,hu,hx,F,hF,eq⟩ := smoothZ.2 c ac xc
    refine ⟨U,hu,hx,F,hF,?_⟩
    filter_upwards [eq,c.open_source.mem_nhds xc] with y hy yc
    refine ⟨yc,?_⟩
    rw [hy]
    apply (FiniteRegularity.tangentClass_eq_iff ⊤ le_top _ S.smoothStructure.property.1
      y c (d y) ac (ad y) yc (xd y) _ _).mpr
    have fy := hf.point_finite y
    rw [repr c y fy.toFinset (fun _ => fy.mem_toFinset.mpr),
      repr (d y) y fy.toFinset (fun _ => fy.mem_toFinset.mpr),map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    have h := fy.mem_toFinset.mp hi
    exact congrArg (fun z => ρ i y • z) ((FiniteRegularity.tangentClass_eq_iff ⊤ le_top _
      S.smoothStructure.property.1 y c (d y) ac (ad y) yc (xd y) _ _).mp
        ((localEq c ac y yc i h).trans (localEq (d y) (ad y) y (xd y) i h).symm))
  · intro x
    have fx := hf.point_finite x
    unfold η
    rw [repr _ x fx.toFinset (fun _ => fx.mem_toFinset.mpr)]
    apply aff x _ _ _ fx.toFinset (fun i => ρ i x) (fun i => v (d x) i x)
    · exact (finsum_eq_sum_of_support_subset _ (s := fx.toFinset)
        (fun i h => fx.mem_toFinset.mpr (subset_closure h))).symm.trans (ht x)
    intro i hi
    have h := fx.mem_toFinset.mp hi
    rw [localEq _ _ _ _ i h]
    exact (good i x (sub i h)).choose_spec.choose_spec

private theorem affineImage {I : Type u} {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Z : Type v} {f : W → Z} (inj : Function.Injective f)
    (L : V →L[ℝ] W) {z : Z} {F : Finset I} {r : I → ℝ} {s : I → V}
    (hr : (∑ i ∈ F, r i) = 1) (h : ∀ i ∈ F, f (L (s i)) = z) :
    f (L (∑ i ∈ F, r i • s i)) = z := by
  have hn : F.Nonempty := by
    by_contra! he
    simp [he] at hr
  obtain ⟨j,hj⟩ := hn
  have eq : L (∑ i ∈ F, r i • s i) = L (s j) := by
    rw [map_sum]
    calc
      _ = ∑ i ∈ F, r i • L (s j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul,inj ((h i hi).trans (h j hj).symm)]
      _ = _ := by rw [← Finset.sum_smul, hr, one_smul]
  rw [eq,h j hj]

section Stage
variable {n m : ℕ} {k l : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
  {D : Stratification S X ι} {E : Stratification R Y κ}
  {g : X → Y} {G : Along D E g}
  {U : FullSystem.{u,w,a,b} D} {T : FullSystem.{v,z,c,d} E}
  {ξ : Fields E} {η : Fields D} {V : κ → Set N}
  {r : ℕ} {O W C : ι → Set M} {f : M → N} {i j : ι}

private theorem glueStratum (patches : ∀ x, Patch G U ξ η C j x) :
    ∃ t, SmoothField (D.piece j).smooth t ∧ ∀ x, Push G ξ j x (t x) ∧
      ∀ i, Incident X (D.piece i) (D.piece j) → x.val ∈ C i → EqAt G U η i j x (t x) := by
  apply glueField (D.piece j).smooth (fun x v => Push G ξ j x v ∧
    ∀ i, Incident X (D.piece i) (D.piece j) → x.val ∈ C i → EqAt G U η i j x v)
  · intro x
    obtain ⟨e,ae,P,ho,hx,s,hs,good⟩ := patches x
    refine ⟨e,ae,P,ho,hx,s,hs,?_⟩
    intro y hy
    obtain ⟨h,a,hp,he⟩ := good y hy
    refine ⟨h,a,hp,?_⟩
    intro i inc hi
    obtain ⟨h₁,h₂⟩ := he i (D.frontier i j inc).2
    exact h₁ (Classical.byContradiction fun hn => h₂ hn hi)
  intro x e ae xe F r s hr hs
  constructor
  · obtain ⟨d,ad,yd⟩ := (E.piece (G.star j)).smooth.smoothStructure.property.1.1 (G.restr j x)
    apply pushOf ae ad xe yd
    apply affineImage (uniqueV _ ad yd) _ hr
    intro p hp
    obtain ⟨u,hu,hv⟩ := (hs p hp).1 e ae d ad xe yd
    rwa [← uniqueV _ ae xe hu]
  intro i inc hi
  have hn : F.Nonempty := by
    by_contra! he
    simp [he] at hr
  obtain ⟨q,hq⟩ := hn
  obtain ⟨h,_⟩ := (hs q hq).2 i inc hi
  let A := allTubes D U i
  let B := D.piece j
  obtain ⟨d,ad,yd⟩ := (D.piece i).smooth.smoothStructure.property.1.1 (pr A B x)
  have equations (p) (hp : p ∈ F) :
      tangentClass _ _ d ad yd (chartDerivative e d (pr A B) x (s p)) = η i (pr A B x) ∧
      (G.star i = G.star j → scalarD e (sq A B) x (s p) = 0) := by
    obtain ⟨_,ht⟩ := (hs p hp).2 i inc hi
    obtain ⟨u,hu,hv,hz⟩ := readPair A h (η := η i) (P := G.star i = G.star j)
      ht ae ad xe yd
    rw [← uniqueV _ ae xe hu]
    exact ⟨hv,hz⟩
  refine ⟨h,writePair A h (η := η i) (P := G.star i = G.star j) ae ad xe yd _ ?_ ?_⟩
  · exact affineImage (uniqueV _ ad yd) _ hr (fun p hp => (equations p hp).1)
  intro eq
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [map_smul,(equations p hp).2 eq,smul_zero]

private theorem targetNeighborhoods (hc : Controlled E (toControl E T) ξ) :
    ∃ V, Target T ξ V := by
  classical
  let V := fun i => if h : Lower E i then (hc.2 i h).choose
    else (allTubes E T i).tube.domain
  refine ⟨V,hc.1,?_⟩
  intro i
  unfold V
  split
  · rename_i h
    exact (hc.2 i h).choose_spec
  · rename_i h
    exact ⟨(allTubes E T i).tube.open_domain,fun x hx => (center _ ⟨x,hx⟩).1,
      Subset.rfl,fun j inc => (h ⟨j,inc⟩).elim⟩

private theorem changeLower {η' : Fields D} (h : η' i = η i)
    {x : (D.piece j).carrier} {v : Tangent (D.piece j).smooth x}
    (hv : EqAt G U η i j x v) : EqAt G U η' i j x v := by
  unfold EqAt
  rw [h]
  exact hv

/-- Only the new dimension changes. Each old control is restricted to
the interior of its buffer, common to every higher incident stratum. -/
private theorem advance (old : Prior G U ξ η r O) (buf : Buffers G U T f O V W C)
    (patches : ∀ j, (D.piece j).dim = r → ∀ x, Patch G U ξ η C j x) :
    ∃ θ, Prior G U ξ θ (r+1) (fun i => interior (C i)) := by
  classical
  let newField := fun j (h : (D.piece j).dim = r) => glueStratum (patches j h)
  let θ : Fields D := fun j => if h : (D.piece j).dim = r then
    (newField j h).choose else η j
  have keep (i) (hi : (D.piece i).dim < r) : θ i = η i := dite_eq_right hi.ne
  refine ⟨θ,fun i => ⟨isOpen_interior,(buf.1 i).2.2.2.2.1⟩,?_⟩
  intro j hj
  have le : (D.piece j).dim ≤ r := Nat.le_of_lt_succ hj
  rcases le.eq_or_lt with h|h
  · have eq : θ j = (newField j h).choose := dite_eq_left h
    rw [eq]
    obtain ⟨sm,good⟩ := (newField j h).choose_spec
    refine ⟨sm,fun x => (good x).1,?_⟩
    intro i inc x hx
    exact changeLower (keep i (lt_of_lt_of_le (D.frontier i j inc).2 h.le))
      ((good x).2 i inc (interior_subset hx))
  · rw [keep j h]
    obtain ⟨sm,push,eq⟩ := old.2 j h
    refine ⟨sm,push,?_⟩
    intro i inc x hx
    have hw := (buf.1 i).2.2.2.2.2.1 (interior_subset hx)
    exact changeLower (keep i (lt_trans (D.frontier i j inc).2 h))
      (eq i inc x ((buf.1 i).2.1 hw))

end Stage

theorem overLift : overLiftType.{u,v,w,z,a,b,c,d} := by
  classical
  intro n m k l M N _ _ S R X Y ι κ _ _ D E f hf G U T cf wh co sub af ξ hc
  obtain ⟨V,tv⟩ := targetNeighborhoods hc
  have stages (r : ℕ) : ∃ η O, Prior G U ξ η r O := by
    induction r with
    | zero =>
      let zeroField : Fields D := fun j x =>
        let ex := (D.piece j).smooth.smoothStructure.property.1.1 x
        tangentClass _ x ex.choose ex.choose_spec.1 ex.choose_spec.2 0
      exact ⟨zeroField,fun _ => univ,fun _ => ⟨isOpen_univ,subset_univ _⟩,
        fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ r ih =>
      obtain ⟨η,O,old⟩ := ih
      obtain ⟨W,C,buf,patches⟩ := liftStep D E f hf G U T cf wh co sub af ξ η r O V tv old
      obtain ⟨θ,nextStage⟩ := advance old buf patches
      exact ⟨θ,_,nextStage⟩
  obtain ⟨bnd,hb⟩ := (Set.finite_range (fun i => (D.piece i).dim)).bddAbove
  obtain ⟨η,O,old⟩ := stages (bnd+1)
  have good (j) := old.2 j (Nat.lt_succ_of_le (hb (Set.mem_range_self j)))
  refine ⟨η,hc,fun j => (good j).1,fun j x => (good j).2.1 x,?_⟩
  intro i _
  refine ⟨O i ∩ (allTubes D U i).tube.domain,
    (old.1 i).1.inter (allTubes D U i).tube.open_domain,
    fun x hx => ⟨(old.1 i).2 hx,(center _ ⟨x,hx⟩).1⟩,inter_subset_right,?_⟩
  intro j inc x hx
  exact ((good j).2.2 i inc x hx.1).choose_spec

end
end JointTopology.OverStep
