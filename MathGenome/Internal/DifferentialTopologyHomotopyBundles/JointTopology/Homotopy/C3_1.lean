import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBarCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open P202Specs.Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Bar
set_option maxHeartbeats 800000

variable {G H : Type u} [Group G] [Group H]

private theorem cov (G : Type u) [Group G] : IsCoveringMap (barMap G) := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (bar_principal G).1

private def origin (G : Type u) [Group G] : (barMap G) ⁻¹' {vertex G} :=
  ⟨identityVertex G, rfl⟩

private def terminal (a : Pi1 (BG G) (vertex G)) :=
  (cov G).monodromy (pathClass a) (origin G)

private theorem terminal_unique (a : Pi1 (BG G) (vertex G)) :
    ∃! g, (action G).act (identityVertex G) g = (terminal a).val :=
  (fiber _ _).mp (show vertex G = barMap G (terminal a).val from
    Eq.symm (terminal a).property)

private def label (a : Pi1 (BG G) (vertex G)) : G := (terminal_unique a).exists.choose

private theorem label_spec (a : Pi1 (BG G) (vertex G)) :
    (action G).act (identityVertex G) (label a) = (terminal a).val :=
  (terminal_unique a).exists.choose_spec

private theorem loop_rep (a : Pi1 (BG G) (vertex G)) :
    ∃ p : Path (vertex G) (vertex G), loopClass p = a := by
  obtain ⟨p,h⟩ := Quotient.exists_rep (pathClass a)
  exact ⟨p, congrArg ofClass h⟩

private theorem lift_rep (p : Path (vertex G) (vertex G)) :
    ∃ l : C(I, EG G), l 0 = identityVertex G ∧ barMap G ∘ l = p ∧
      l 1 = (terminal (loopClass p)).val :=
  ⟨(cov G).liftPath p _ p.source, (cov G).liftPath_zero .., (cov G).liftPath_lifts .., rfl⟩


private theorem label_bijective (G : Type u) [Group G] :
    Function.Bijective (label (G := G)) := by
  let : ContractibleSpace (EG G) := (bar_contraction G).1
  let back (y : (barMap G) ⁻¹' {vertex G}) : PathClass (vertex G) (vertex G) :=
    let q : PathClass (origin G).val y.val :=
      .mk (PathConnectedSpace.somePath _ _)
    (q.map (barMap G).hom).cast rfl (Eq.symm y.property)
  have hb (a : Pi1 (BG G) (vertex G)) : back (terminal a) = pathClass a := by
    let q := (cov G).liftPathQuotient (pathClass a) (origin G)
    change (Path.Homotopic.Quotient.map
      (.mk (PathConnectedSpace.somePath (origin G).val (terminal a).val))
      (barMap G).hom).cast _ _ = _
    rw [Subsingleton.elim (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (origin G).val (terminal a).val)) q]
    have h := (cov G).map_liftPathQuotient (pathClass a) (origin G)
    change q.map (barMap G).hom = _ at h
    erw [h, Path.Homotopic.Quotient.cast_cast]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  constructor
  · intro a b h
    have ht : terminal a = terminal b := Subtype.ext (by rw [← label_spec, ← label_spec, h])
    exact congrArg ofClass ((hb a).symm.trans ((congrArg back ht).trans (hb b)))
  · intro g
    let y : (barMap G) ⁻¹' {vertex G} :=
      ⟨(action G).act (identityVertex G) g, proj_act _ _⟩
    have ht : terminal (ofClass (back y)) = y := by
      apply (cov G).monodromy_eq_of_map_eq
        (.mk (PathConnectedSpace.somePath (origin G).val y.val))
      change _ = (back y).cast _ _
      rfl
    exact ⟨ofClass (back y), (terminal_unique _).unique (label_spec _) (by rw [ht])⟩

private theorem label_mul (a b : Pi1 (BG G) (vertex G)) :
    label (a * b) = label b * label a := by
  obtain ⟨p,rfl⟩ := loop_rep b
  obtain ⟨l,h₀,hl,h₁⟩ := lift_rep p
  apply (terminal_unique _).unique (label_spec _)
  change _ = ((cov G).monodromy ((pathClass a).trans (.mk p)) (origin G)).val
  rw [IsCoveringMap.monodromy_trans_apply]
  let L : C(I, EG G) := ⟨fun t => (action G).act (l t) (label a),
    (act_cont _).comp l.continuous⟩
  have hL : barMap G ∘ L = p := funext fun t =>
    (proj_act _ _).trans (congrFun hl t)
  have h0 : L 0 = (terminal a).val := by
    change (action G).act (l 0) _ = _
    rw [h₀, label_spec]
  refine Eq.trans ?_ ((cov G).monodromy_eq_apply_one (e := terminal a) hL h0).symm
  change _ = (action G).act (l 1) _
  rw [← (action G).act_mul, label_spec, h₁]

private def identify (G : Type u) [Group G] : Pi1 (BG G) (vertex G) ≃* G where
  toEquiv := Equiv.ofBijective (fun a => (label a)⁻¹)
    ((Equiv.inv G).bijective.comp (label_bijective G))
  map_mul' a b := by
    change (label (a * b))⁻¹ = (label a)⁻¹ * (label b)⁻¹
    rw [label_mul, mul_inv_rev]

private theorem natural_label (f : G →* H) (h : mapB f (vertex G) = vertex H)
    (a : Pi1 (BG G) (vertex G)) :
    label ((PointedMap.induced ⟨(mapB f).hom,h⟩) a) = f (label a) := by
  obtain ⟨p,rfl⟩ := loop_rep a
  obtain ⟨l,h₀,hl,h₁⟩ := lift_rep p
  obtain ⟨he,_,hs,ha,_⟩ := bar_natural.2 f
  let q : Path (vertex H) (vertex H) :=
    (p.map (mapB f).hom.continuous).cast h.symm h.symm
  have eq : (PointedMap.induced ⟨(mapB f).hom,h⟩) (loopClass p) = loopClass q := by
    exact congrArg MulOpposite.op (FundamentalGroup.mapOfEq_apply (mapB f).hom h
      (loopClass p).unop)
  rw [eq]
  apply (terminal_unique _).unique (label_spec _)
  let L := (mapE f).hom.comp l
  have hL : barMap H ∘ L = q := funext fun t =>
    (hs (l t)).trans (congrArg (mapB f) (congrFun hl t))
  have h0 : L 0 = identityVertex H := (congrArg (mapE f) h₀).trans he
  refine Eq.trans ?_ ((cov H).monodromy_eq_apply_one (e := origin H) hL h0).symm
  change _ = mapE f (l 1)
  rw [← he, ← ha, label_spec, h₁]

/-- Lift by expanding the cube from its zero corner. Each face has constant lift,
and each face meets a zero face in a different coordinate. -/
private theorem cube_lift {n : ℕ} (a : CubeMap (n+2) (vertex G)) :
    ∃ F : C(UnitCube (n+2), EG G), (∀ z, barMap G (F z) = a.val z) ∧
      ∀ z ∈ CubeBoundary (n+2), F z = identityVertex G := by
  let K : C(I × UnitCube (n+2), BG G) :=
    ⟨fun p => a.val (fun i => p.1 * p.2 i), a.val.continuous.comp
      (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd))⟩
  have az : a.val 0 = vertex G := a.property _ ⟨0,Or.inl rfl⟩
  let c := ContinuousMap.const (UnitCube (n+2)) (identityVertex G)
  have hK : ∀ z, K (0,z) = barMap G (c z) := by
    intro z
    change a.val (fun i => (0 : I) * z i) = vertex G
    simpa only [zero_mul] using! az
  let L := (cov G).liftHomotopy K c hK
  have hL (t : I) (z : UnitCube (n+2)) :
      barMap G (L (t,z)) = a.val (fun i => t * z i) :=
    congrFun ((cov G).liftHomotopy_lifts K c hK) (t,z)
  let F : C(UnitCube (n+2), EG G) := ⟨fun z => L (1,z),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hp (z) : barMap G (F z) = a.val z := by
    simpa only [one_mul] using! hL 1 z
  have hz : F 0 = identityVertex G := by
    have eq : (fun t : I => L (t,0)) = fun _ => identityVertex G := by
      refine (cov G).eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => ?_) 0 ((cov G).liftHomotopy_zero K c hK 0)
      exact (hL t 0).trans (by simpa only [Pi.zero_apply, mul_zero] using! az)
    exact congrFun eq 1
  have face (i : Fin (n+2)) (z : UnitCube (n+2)) (hi : z i = 0 ∨ z i = 1) :
      F z = F (Function.update 0 i (z i)) := by
    let r : UnitCube (n+2) → UnitCube (n+2) := fun x => Function.update x i (z i)
    have hr : Continuous r := (continuous_update i).comp (continuous_id.prodMk continuous_const)
    have h (x) : barMap G (F (r x)) = vertex G :=
      (hp _).trans (a.property _ ⟨i, by simpa only [r, Function.update_self] using hi⟩)
    have eq : F ∘ r = fun _ => F (r 0) := (cov G).eq_of_comp_eq
      (F.continuous.comp hr) continuous_const (funext fun x => (h x).trans (h 0).symm) 0 rfl
    simpa only [Function.comp_apply, r, Function.update_eq_self] using congrFun eq z
  refine ⟨F,hp,?_⟩
  rintro z ⟨i,hi⟩
  obtain ⟨j,hj⟩ := exists_ne i
  let w := Function.update (0 : UnitCube (n+2)) i (z i)
  have hw : w j = 0 := Function.update_of_ne hj _ _
  refine (face i z hi).trans ((face j w (.inl hw)).trans ?_)
  rw [hw]
  exact (congrArg F (Function.update_eq_self j (0 : UnitCube (n+2)))).trans hz

private theorem higher (G : Type u) [Group G] (n : ℕ) :
    Subsingleton (HigherPi (n+2) (BG G) (vertex G)) := by
  obtain ⟨K⟩ := (bar_contraction G).2
  let d : Path (vertex G) (vertex G) :=
    (K.evalAt (identityVertex G)).map (barMap G).hom.continuous
  obtain ⟨e,he⟩ := P202.Topology.higherBasepointTransport (n+1) (BG G) _ _ d
  let b : CubeMap (n+2) (vertex G) := ⟨ContinuousMap.const _ (vertex G), fun _ _ => rfl⟩
  have h (x : HigherPi (n+2) (BG G) (vertex G)) : e x = cubeClass b := by
    obtain ⟨a,rfl⟩ := P202.Topology.cubeClass_surjective x
    obtain ⟨F,hF,hb⟩ := cube_lift a
    apply he
    exact ⟨{
      toFun := fun p => barMap G (K (p.1,F p.2))
      continuous_toFun := (barMap G).hom.continuous.comp (K.continuous.comp
        (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
      map_zero_left := fun z => (congrArg (barMap G) (K.apply_zero (F z))).trans (hF z)
      map_one_left := fun z => congrArg (barMap G) (K.apply_one (F z))
      boundary := fun t z hz => congrArg (fun y => barMap G (K (t,y))) (hb z hz)
    }⟩
  exact ⟨fun x y => e.injective ((h x).trans (h y).symm)⟩

theorem classifyingSpace : classifyingSpaceSpec.{u} := by
  refine ⟨bar_cells, bar_principal, bar_contraction, bar_natural, higher, identify, ?_, ?_⟩
  · intro G _ a l h₀ hl
    change (action G).act _ ((label (loopClass a))⁻¹)⁻¹ = _
    rw [inv_inv, label_spec]
    exact (cov G).monodromy_eq_apply_one (e := origin G) hl h₀
  · intro G H _ _ f h a
    change (label ((PointedMap.induced ⟨(mapB f).hom,h⟩) a))⁻¹ = f (label a)⁻¹
    rw [natural_label, map_inv]

end JointTopology.Homotopy.Bar
