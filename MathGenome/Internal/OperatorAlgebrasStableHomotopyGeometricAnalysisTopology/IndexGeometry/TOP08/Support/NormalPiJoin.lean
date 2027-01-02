import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalPiHandle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPiJoin
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace IndexGeometry.TOP08.NormalPiJoin
open NormalSpec NormalMapSpec PDSpec NormalPiSpec Surgery
open P202Specs.SingularChains P202.Cellular
open ConnectedComponents
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X}

private def integers (X : TopCat.{0}) : LocalSpec.System.{0,0} X where
  F _ := ℤ
  ab _ := inferInstance
  transport _ := AddEquiv.refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

private lemma inhabitedLevel (L : Level z ξ) (h : bothCaps.{0,0} Y z) (x : X) :
    Nonempty L.R.M := by
  by_contra he
  obtain ⟨c,b,_,hb,eq⟩ := L.degree.2
  have hc : c.val = 0 := by
    ext s
    exact (he ⟨point s⟩).elim
  rw [hc,map_zero] at eq
  let a : Co (integers X) 0 := fun _ => (1 : ℤ)
  have ha : cocycle (integers X) ∅ a := by
    constructor
    · intro s hs
      exact (hs (.single 0)).elim
    · funext s
      change (∑ i : Fin 2, (-1 : ℤ)^i.val • (1 : ℤ)) = 0
      simp [Fin.sum_univ_two]
  have hd := ((h b hb (integers X)).2.1 0 n (zero_add n)).1 a ha
  have ht : a = 0 := hd.2.mp (by
    rw [← eq,map_zero]
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero]
    exact fun _ _ => rfl)
  have e := congrFun ht ((simplexEquiv X 0).symm (ContinuousMap.const _ x))
  exact one_ne_zero (α := ℤ) e

private lemma localPath (M : GEO12.Manifold) : LocallyPathConnectedSpace M := by
  let I := M.model
  have emb := I.isClosedEmbedding.isEmbedding
  have : LocallyPathConnectedSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) := by
    apply LocallyPathConnectedSpace.of_bases
      (fun z => emb.isInducing.basis_nhds (Metric.nhds_basis_ball (x := I z)))
    intro z r hr
    rw [emb.isInducing.isPathConnected_iff]
    change IsPathConnected (I '' (I ⁻¹' Metric.ball (I z) r))
    rw [Set.image_preimage_eq_inter_range]
    exact ((convex_ball _ _).inter I.convex_range).isPathConnected
      ⟨I z, Metric.mem_ball_self hr, Set.mem_range_self z⟩
  exact ChartedSpace.locallyPathConnectedSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M

private lemma finiteComponents (L : Level z ξ) : Finite (ConnectedComponents L.R.M) := by
  have := localPath L.R.M
  have := L.R.compact
  infer_instance

private def left : S 0 := ⟨EuclideanSpace.single 0 (-1 : ℝ), by
  rw [mem_sphere_zero_iff_norm]; simp [EuclideanSpace.single]⟩
private def right : S 0 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
  rw [mem_sphere_zero_iff_norm]; simp [EuclideanSpace.single]⟩

private lemma coordNorm (x : CoreSpec.E 1) : |x 0| = ‖x‖ := by
  have h : EuclideanSpace.single 0 (x 0) = x := by
    ext i
    fin_cases i
    simp [EuclideanSpace.single]
  exact (Real.norm_eq_abs _).symm.trans ((PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 (x 0)).symm.trans
    (congrArg norm h))

private lemma ends (x : S 0) : x = left ∨ x = right := by
  have h := (coordNorm x.val).trans (mem_sphere_zero_iff_norm.mp x.property)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
  · right
    apply Subtype.ext
    ext i
    fin_cases i
    simpa [right,EuclideanSpace.single] using h
  · left
    apply Subtype.ext
    ext i
    fin_cases i
    simpa [left,EuclideanSpace.single] using h

private def time : C(CoreSpec.Disk 1,unitInterval) :=
  ⟨fun x => ⟨(x.val 0 + 1)/2, by
    have h := abs_le.mp ((coordNorm x.val).le.trans (mem_closedBall_zero_iff.mp x.property))
    constructor <;> linarith⟩, by fun_prop⟩

private lemma endpoints (L : Level z ξ) (a b : L.R.M) (d : Path (L.R.f a) (L.R.f b)) :
    ∃ c : CoreSpec.ClassData L.R 1, c.e left = a ∧ c.e right = b := by
  classical
  have : Finite (S 0) := by
    apply Set.finite_univ_iff.mp
    exact (Set.finite_singleton left |>.insert right).subset (fun x _ => by
      rcases ends x with rfl|rfl <;> simp)
  have : DiscreteTopology (S 0) := inferInstance
  let e : C(S 0,L.R.M) := ⟨fun x => if x = left then a else b,continuous_of_discreteTopology⟩
  have el : e left = a := ite_eq_left rfl
  have er : e right = b := by
    apply ite_eq_right
    intro h
    have := congrArg (fun x : S 0 => x.val 0) h
    norm_num [left,right,EuclideanSpace.single] at this
  refine ⟨⟨e,⟨fun x => d (time x),d.continuous.comp time.continuous⟩,?_⟩,el,er⟩
  intro x
  change d (time (CoreSpec.rim x)) = L.R.f (e x)
  rcases ends x with rfl|rfl
  · rw [el,show time (CoreSpec.rim left) = 0 by
      apply Subtype.ext; norm_num [time,CoreSpec.rim,left,EuclideanSpace.single],d.source]
  · rw [er,show time (CoreSpec.rim right) = 1 by
      apply Subtype.ext; norm_num [time,CoreSpec.rim,right,EuclideanSpace.single],d.target]

private lemma diskConnected (p : ℕ) : ConnectedSpace (D p) := by
  apply isConnected_iff_connectedSpace.mp
  change IsConnected {x : CoreSpec.E (p+1) | ‖x‖ ≤ 1}
  rw [show {x : CoreSpec.E (p+1) | ‖x‖ ≤ 1} = Metric.closedBall 0 1 by
    ext; exact mem_closedBall_zero_iff.symm]
  exact (convex_closedBall _ _).isConnected ⟨0,Metric.mem_closedBall_self zero_le_one⟩

private lemma sphereConnected (p : ℕ) (hp : 1 ≤ p) : ConnectedSpace (S p) := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < p+1 by omega)

variable {M : GEO12.Manifold} {p r : ℕ} {T : Type} [TopologicalSpace T] [DiscreteTopology T]

private lemma reverseLabels (a : Datum M p r) (hp : 1 ≤ p)
    (f : C(M,T)) (hf : Function.Surjective f) :
    ∃ g : C(Surgery.Trace a,T), Function.Surjective g := by
  have hs := sphereConnected p hp
  have hd := diskConnected r
  let x : Foot p r := Classical.choice inferInstance
  let F : (M × unitInterval) ⊕ (D p × D r) → T :=
    Sum.elim (fun y => f y.1) (fun _ => f (a.a x))
  have h : ∀ u v, glue (fun z => (a.a z,(1 : unitInterval)))
      (fun z => (edge z.1,z.2)) u v → F u = F v := by
    rintro _ _ ⟨z,rfl,rfl⟩
    exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Foot p r))
      (f.continuous.comp a.embedding.continuous) (x := z) (y := x)
  refine ⟨⟨Quot.lift F h,continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨f.continuous.comp continuous_fst,continuous_const⟩)⟩,?_⟩
  intro t
  obtain ⟨m,rfl⟩ := hf t
  exact ⟨incoming a m,rfl⟩

private lemma forwardLabels (a : Datum M 0 r) (g : C(Surgery.Trace a,T))
    (hg : Function.Surjective g) :
    Function.Surjective (g.comp (start a)) ∧
      ∀ x y : S 0, g (incoming a (core a x)) = g (incoming a (core a y)) := by
  have hd := diskConnected r
  have hd' := diskConnected 0
  have hc (m : M) (t : unitInterval) : g (incoming a m) = g (cylinder a (m,t)) := by
    have h : Continuous (fun s : unitInterval => g (cylinder a (m,s))) :=
      g.continuous.comp ((continuous_quot_mk.comp continuous_inl).comp
        (continuous_const.prodMk continuous_id))
    exact PreconnectedSpace.constant inferInstance h (x := 0) (y := t)
  have hb (x : S 0) (z : D 0 × D r) : g (incoming a (core a x)) = g (block a z) := by
    rw [hc (core a x) 1, show cylinder a (core a x,1) = block a (edge x,center r)
      from Quot.sound ⟨(x,center r),rfl,rfl⟩]
    have h : Continuous (fun u => g (block a u)) :=
      g.continuous.comp (continuous_quot_mk.comp continuous_inr)
    exact PreconnectedSpace.constant inferInstance h
  constructor
  · intro t
    obtain ⟨v,rfl⟩ := hg t
    refine Quot.inductionOn v ?_
    rintro (⟨m,s⟩|u)
    · exact ⟨m,hc m s⟩
    · exact ⟨core a left,hb left u⟩
  · exact fun x y => (hb x (center 0,center r)).trans (hb y _).symm

private def count (L : Level z ξ) := Nat.card (ConnectedComponents L.R.M)

private lemma decrease (L K : Level z ξ) (hn : 5 ≤ n) (h : Move 0 L K)
    (F : C(unitInterval × S 0,L.R.M)) (hf : ∀ x, F (1,x) = core h.a x)
    (hne : mk (F (0,left)) ≠ mk (F (0,right))) : count K < count L := by
  have := localPath K.R.M
  obtain ⟨b,e,_⟩ := h.indices.2
  obtain ⟨j,_⟩ := h.realized.2
  have hr : 1 ≤ h.r := by
    have hd := h.a.dim
    rw [L.R.dim] at hd
    omega
  obtain ⟨u,hu⟩ := reverseLabels b hr
    (⟨fun x => mk (j x),continuous_coe.comp j.continuous⟩ : C(h.P.N,ConnectedComponents K.R.M))
    (surjective_coe.comp j.surjective)
  let g : C(Surgery.Trace h.a,ConnectedComponents K.R.M) :=
    ⟨fun x => u (e.symm x),u.continuous.comp e.symm.continuous⟩
  obtain ⟨hs,he⟩ := forwardLabels h.a g (hu.comp e.symm.surjective)
  let f := g.comp (start h.a)
  let v := f.continuous.connectedComponentsLift
  have hv : Function.Surjective v := by
    intro t
    obtain ⟨m,rfl⟩ := hs t
    exact ⟨mk m,rfl⟩
  have hh (x : S 0) : f (F (0,x)) = f (core h.a x) := by
    rw [← hf]
    have ht : Continuous (fun t : unitInterval => f (F (t,x))) :=
      f.continuous.comp (F.continuous.comp (continuous_id.prodMk continuous_const))
    exact PreconnectedSpace.constant inferInstance ht
  have hi : ¬ Function.Injective v := fun hi =>
    hne (hi ((hh left).trans ((he left right).trans (hh right).symm)))
  have := finiteComponents L
  let := Fintype.ofFinite (ConnectedComponents L.R.M)
  have := finiteComponents K
  let := Fintype.ofFinite (ConnectedComponents K.R.M)
  unfold count
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective v hv hi

private lemma reduce (realize : NormalPiHandleSpec.realizeMoveType)
    [PathConnectedSpace X] (hn : 5 ≤ n) (h : bothCaps.{0,0} Y z) (x : X)
    (L : Level z ξ) :
    ∃ B : Based z ξ x, Relation.ReflTransGen (fun U V => Nonempty (Move 0 U V)) L B.L := by
  obtain ⟨a⟩ := inhabitedLevel L h x
  by_cases hc : ∀ b : L.R.M, mk a = mk b
  · have eq : connectedComponent a = Set.univ :=
      Set.eq_univ_of_forall fun b => coe_eq_coe'.mp (hc b).symm
    have conn : ConnectedSpace L.R.M := connectedSpace_iff_univ.mpr
      (eq ▸ (isConnected_connectedComponent (x := a)))
    exact ⟨⟨L,conn,a,PathConnectedSpace.somePath _ _⟩,.refl⟩
  push Not at hc
  obtain ⟨b,hb⟩ := hc
  obtain ⟨c,hl,hr⟩ := endpoints L a b (PathConnectedSpace.somePath _ _)
  obtain ⟨K,m,F,_,h₀,h₁,_⟩ := realize L hn 0 (.inl rfl) c
  have lt := decrease L K hn m F h₁ (by rwa [h₀,h₀,hl,hr])
  obtain ⟨B,hB⟩ := reduce realize hn h x K
  exact ⟨B,.head ⟨m⟩ hB⟩
termination_by count L

theorem joinComponents : NormalPiJoinSpec.joinType := by
  intro X _ _ A n z hn hA R x
  have := (Covering.cw X).2.1
  exact reduce Support.NormalPiHandle.realizeMove hn hA.2.1 x ⟨R.rep,R.degree⟩

end IndexGeometry.TOP08.NormalPiJoin
