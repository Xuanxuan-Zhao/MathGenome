import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBaseLiftStep
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Control
open Whitney SmoothManifolds FiniteRegularityData Filter Topology Set
open private uniqueRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBaseLiftStep
noncomputable section
universe u v w z t
variable {n m : ℕ} {k l : ModelKind} {M : Type u} [TopologicalSpace M]
  {P : Type t} [TopologicalSpace P] {S : Manifold n k M} {X : Set M} {ι : Type v}

private def coord (R : Manifold n k M) (x : M) (e : ModelChart n k M)
    (ae : e ∈ R.smoothStructure.val) (xe : x ∈ e.source) :
    Tangent R x ≃ Euclidean n :=
  FiniteRegularity.quotientCoordinates ⊤ (by simp) _ R.smoothStructure.property.1 x e ae xe

private theorem reprCoord {R : Manifold n k M} {x : M} {e : ModelChart n k M}
    {ae : e ∈ R.smoothStructure.val} {xe : x ∈ e.source}
    {r : Euclidean n} {a : Tangent R x} (h : tangentClass _ x e ae xe r = a) :
    coord R x e ae xe a = r :=
  (congrArg (coord R x e ae xe) h.symm).trans ((coord R x e ae xe).apply_symm_apply r)

/-- Every affine equation in a chart that holds on all participating
sections also holds on their mean. -/
private def Mean (R : Manifold n k M) (U : ι → Set M)
    (s : ι → ∀ y, Tangent R y) (x : M) (a : Tangent R x) : Prop :=
  ∀ e, ∀ ae : e ∈ R.smoothStructure.val, ∀ xe : x ∈ e.source,
  ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Euclidean n →L[ℝ] W) (c : W),
    (∀ i, x ∈ U i → L (coord R x e ae xe (s i x)) = c) →
    L (coord R x e ae xe a) = c

private theorem glueFields (R : Manifold n k M) (U : ι → Set M)
    (s : ι → ∀ y, Tangent R y) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hs : ∀ i x, x ∈ U i → FieldAt R (s i) x) :
    ∃ a, SmoothField R a ∧ ∀ x, Mean R U s x (a x) := by
  classical
  obtain ⟨ρ,hρ,_,hf,ht,hsub⟩ := Partition.smoothPartition R U ho hc
  let I := fun x => (hf.point_finite x).toFinset
  have mem (x : M) (i : ι) : i ∈ I x ↔ x ∈ tsupport (ρ i) :=
    (hf.point_finite x).mem_toFinset
  have total (x : M) : ∑ i ∈ I x, ρ i x = 1 := by
    rw [← ht x]
    exact (finsum_eq_sum_of_support_subset _ (s := I x)
      (fun i hi => (mem x i).mpr (subset_closure hi))).symm
  have make (x : M) : ∃ a : Tangent R x,
      ∀ e, ∀ ae : e ∈ R.smoothStructure.val, ∀ xe : x ∈ e.source,
      coord R x e ae xe a = ∑ i ∈ I x, ρ i x • coord R x e ae xe (s i x) := by
    obtain ⟨d,ad,xd⟩ := R.smoothStructure.property.1.1 x
    let E := coord R x d ad xd
    refine ⟨E.symm (∑ i ∈ I x, ρ i x • E (s i x)),?_⟩
    intro e ae xe
    have changeChart (v : Tangent R x) :
        coord R x e ae xe v = chartDerivative d e id x (E v) := by
      exact congrArg (coord R x e ae xe) (E.symm_apply_apply v).symm
    rw [changeChart, E.apply_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, changeChart (s i x)]
  choose a ha using make
  refine ⟨a,?_,?_⟩
  · intro e ae x xe
    have rep (J : Finset ι) (hJ : J ⊆ I x) :
        ∃ V : Set (Euclidean n), IsOpen V ∧ (e x).val ∈ V ∧
        ∃ F : Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) F V ∧
          ∀ᶠ y in 𝓝 x, ∀ ye : y ∈ e.source,
            F (e y).val = ∑ i ∈ J, ρ i y • coord R y e ae ye (s i y) := by
      induction J using Finset.induction_on with
      | empty =>
        exact ⟨univ,isOpen_univ,trivial,fun _ => 0,contDiffOn_const,
          Eventually.of_forall fun _ _ => by simp⟩
      | @insert i J hi ih =>
        obtain ⟨V,hV,xV,F,hF,gF⟩ := ih (Finset.subset_insert _ _ |>.trans hJ)
        obtain ⟨W,hW,xW,G,hG,gG⟩ := hs i x
          (hsub i ((mem x i).mp (hJ (Finset.mem_insert_self _ _)))) e ae xe
        obtain ⟨Z,hZ,xZ,H,hH,gH⟩ :=
          ((scalarContDiffAt_iff _ _ _ _).mp (hρ i x)).2 e ae xe
        refine ⟨Z ∩ W ∩ V,(hZ.inter hW).inter hV,⟨⟨xZ,xW⟩,xV⟩,
          fun p => H p • G p + F p,
          ((hH.mono fun _ h => h.1.1).smul (hG.mono fun _ h => h.1.2)).add
            (hF.mono inter_subset_right),?_⟩
        filter_upwards [gF,gG,gH] with y fy gy hy ye
        obtain ⟨_,gy⟩ := gy
        rw [Finset.sum_insert hi,fy ye,reprCoord (R := R) gy, show H (e y).val = ρ i y from hy]
    obtain ⟨V,hV,xV,F,hF,gF⟩ := rep (I x) (Finset.Subset.refl _)
    refine ⟨V,hV,xV,F,hF,?_⟩
    filter_upwards [gF,e.open_source.mem_nhds xe,
      hf.eventually_subset (fun _ => isClosed_tsupport _) x] with y fy ye sub
    refine ⟨ye,(coord R y e ae ye).injective ?_⟩
    change coord R y e ae ye ((coord R y e ae ye).symm _) = _
    rw [Equiv.apply_symm_apply,fy ye,ha y e ae ye]
    symm
    apply Finset.sum_subset (show I y ⊆ I x from fun i hi =>
      (mem x i).mpr (sub ((mem y i).mp hi)))
    intro i _ hi
    have hz : ρ i y = 0 := by
      by_contra hn
      exact hi ((mem y i).mpr (subset_closure hn))
    rw [hz,zero_smul]
  · intro x e ae xe W _ _ L c eq
    rw [ha x e ae xe,map_sum]
    calc
      _ = ∑ i ∈ I x, ρ i x • c := by
        exact Finset.sum_congr rfl fun i hi => by
          rw [map_smul,eq i (hsub i ((mem x i).mp hi))]
      _ = c := by rw [← Finset.sum_smul,total,one_smul]

private theorem meanPush {R : Manifold n k M} {Q : Manifold m l P}
    {g : M → P} {b : ∀ p, Tangent Q p} {U : ι → Set M}
    {s : ι → ∀ y, Tangent R y} {x : M} {a : Tangent R x}
    (h : Mean R U s x a) (hp : ∀ i, x ∈ U i → Push R Q g x (s i x) b) :
    Push R Q g x a b := by
  intro e ae d ad xe yd
  let E := coord R x e ae xe
  let D := coord Q (g x) d ad yd
  refine ⟨E a,E.symm_apply_apply a,?_⟩
  have eq := h e ae xe (chartDerivative e d g x) (D (b (g x))) (by
    intro i hi
    obtain ⟨r,hr,hd⟩ := hp i hi e ae d ad xe yd
    rw [reprCoord (R := R) hr]
    exact (reprCoord (R := Q) hd).symm)
  exact (congrArg D.symm eq).trans (D.symm_apply_apply _)

private theorem meanTube {A B : Stratum S} {T : StratumTube.{u,w,z} A}
    {x : B.carrier} {hx : x.val ∈ T.tube.domain} {a : Tangent B.smooth x}
    {b : ∀ p, Tangent A.smooth p} {U : ι → Set B.carrier}
    {s : ι → ∀ y, Tangent B.smooth y}
    (h : Mean B.smooth U s x a) (hc : ∃ i, x ∈ U i)
    (hp : ∀ i, x ∈ U i → TubeEq (B := B) T x hx (s i x) b) :
    TubeEq (B := B) T x hx a b := by
  intro e ae d ad xe yd
  obtain ⟨j,hj⟩ := hc
  obtain ⟨V,ho,hv,F,hf,gf,L,df,_⟩ := hp j hj e ae d ad xe yd
  let E := coord B.smooth x e ae xe
  let y := T.tube.pi ⟨x.val,hx⟩
  let D := coord A.smooth y d ad yd
  have eq := h e ae xe L (D (b y),0) (by
    intro i hi
    obtain ⟨_,_,_,G,_,gg,K,dg,r,hr,hd,hz⟩ := hp i hi e ae d ad xe yd
    have lk := uniqueRep xe df dg (by
      filter_upwards [gf,gg] with p fp gp
      obtain ⟨_,_,f'⟩ := fp
      obtain ⟨_,_,g'⟩ := gp
      exact f'.trans g'.symm)
    rw [lk,reprCoord (R := B.smooth) hr]
    exact Prod.ext (reprCoord (R := A.smooth) hd).symm hz)
  refine ⟨V,ho,hv,F,hf,gf,L,df,E a,E.symm_apply_apply a,?_,congrArg Prod.snd eq⟩
  exact (congrArg D.symm (congrArg Prod.fst eq)).trans (D.symm_apply_apply _)

private theorem liftBelow (D : Stratification S X ι) (T : System.{u,v,w,z} D)
    (Q : Manifold m l P) (f : X → P) (data : CompatibleTubeData D T Q f)
    (b : ∀ p, Tangent Q p) (hb : SmoothField Q b) (d : ℕ) :
    ∃ a : Fields D,
    (∀ j, (D.piece j).dim < d → SmoothField (D.piece j).smooth (a j) ∧
      ∀ x, Push (D.piece j).smooth Q (f ∘ inclusion D j) x (a j x) b) ∧
    ∀ i : Earlier D d, ∃ U : Set M, IsOpen U ∧ (D.piece i).carrier ⊆ U ∧
      ∃ sub : U ⊆ (T i i.property.1).tube.domain,
      ∀ j, (D.piece j).dim < d → Incident X (D.piece i) (D.piece j) →
        ∀ (x : (D.piece j).carrier) (h : x.val ∈ U),
          TubeEq (B := D.piece j) (T i i.property.1) x (sub h) (a j x) (a i) := by
  classical
  induction d with
  | zero =>
    refine ⟨fun i x => ?_,fun j hj => (Nat.not_lt_zero _ hj).elim,
      fun i => (Nat.not_lt_zero _ i.property.2).elim⟩
    exact Classical.choice (show Nonempty (Tangent (D.piece i).smooth x) from by
      obtain ⟨e,ae,xe⟩ := (D.piece i).smooth.smoothStructure.property.1.1 x
      exact ⟨tangentClass _ x e ae xe 0⟩)
  | succ d ih =>
    obtain ⟨a,old,ctrl⟩ := ih
    choose U hu using ctrl
    obtain ⟨C,hc,_,_,loc⟩ := baseLiftStep D T Q f data b hb d a U old hu
    have extend (j : ι) : ∃ r : ∀ x, Tangent (D.piece j).smooth x,
        ((D.piece j).dim < d → r = a j) ∧
        ((D.piece j).dim = d → SmoothField (D.piece j).smooth r ∧
          (∀ x, Push (D.piece j).smooth Q (f ∘ inclusion D j) x (r x) b) ∧
          ∀ i : Earlier D d, ∀ (x : (D.piece j).carrier), x.val ∈ C i →
            ∃ h, TubeEq (B := D.piece j) (T i i.property.1) x h (r x) (a i)) := by
      by_cases hj : (D.piece j).dim = d
      · choose V ho hv s hs using loc j hj
        have cover : ∀ x, ∃ y, x ∈ V y := fun x => ⟨x,hv x⟩
        obtain ⟨r,hr,hm⟩ := glueFields (D.piece j).smooth V s ho cover
          (fun i x h => (hs i x h).1)
        refine ⟨r,fun h => (h.ne hj).elim,fun _ => ⟨hr,
          fun x => meanPush (hm x) (fun i h => (hs i x h).2.1),?_⟩⟩
        intro i x hx
        obtain ⟨h,_⟩ := ((hs x x (hv x)).2.2 i hx).2
        refine ⟨h,meanTube (hm x) (cover x) ?_⟩
        intro y hy
        exact ((hs y x hy).2.2 i hx).2.choose_spec
      exact ⟨a j,fun _ => rfl,fun h => (hj h).elim⟩
    choose r keep new using extend
    refine ⟨r,?_,?_⟩
    · intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq|lt
      · exact ⟨(new j eq).1,(new j eq).2.1⟩
      rw [keep j lt]
      exact old j lt
    intro i
    by_cases hi : (D.piece i).dim < d
    · let p : Earlier D d := ⟨i,i.property.1,hi⟩
      obtain ⟨sub,he⟩ := (hu p).2.2
      refine ⟨interior (C p),isOpen_interior,(hc p).1,
        interior_subset.trans ((hc p).2.1.trans sub),?_⟩
      intro j hj inc x hx
      rw [keep i hi]
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq|lt
      · exact ((new j eq).2.2 p x (interior_subset hx)).choose_spec
      rw [keep j lt]
      exact he j lt inc x ((hc p).2.1 (interior_subset hx))
    let t := (T i i.property.1).tube
    refine ⟨t.domain,t.open_domain,fun x h =>
      (STube.containsCenter t).1 ⟨⟨x,h⟩,rfl⟩,Subset.rfl,?_⟩
    intro j hj inc
    exact (hi (lt_of_lt_of_le (D.frontier _ _ inc).2 (Nat.le_of_lt_succ hj))).elim

theorem controlledLift : controlledLiftSpec.{u,v,w,z,t} := by
  intro n m k l M _ P _ S X ι D T Q f data b hb
  let : Finite ι := data.2.1
  obtain ⟨d,hd⟩ := Finite.exists_le (fun i => (D.piece i).dim)
  have bound (i : ι) : (D.piece i).dim < d + 1 := Nat.lt_succ_of_le (hd i)
  obtain ⟨a,ha,ctrl⟩ := liftBelow D T Q f data b hb (d+1)
  refine ⟨a,⟨fun j => (ha j (bound j)).1,?_⟩,fun j => (ha j (bound j)).2⟩
  intro i hi
  obtain ⟨U,ho,hc,sub,eq⟩ := ctrl ⟨i,hi,bound i⟩
  exact ⟨U,ho,hc,sub,fun j => eq j (bound j)⟩

end
end JointTopology.Control
