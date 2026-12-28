import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi

noncomputable section
universe u v w
open Topology P202Specs.Topology
open scoped unitInterval
namespace JointTopology.Homotopy.HCGMaps
open HCG

theorem raiseProbes : Spec.raiseProbesType.{u,v} := by
  intro A _ _
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y _ f h
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro S g
  exact (h (CompHaus.of (ULift.{v} S))
    ⟨fun s => g s.down, g.continuous.comp continuous_uliftDown⟩).comp continuous_uliftUp

theorem forgetContinuous {X : Type u} [TopologicalSpace X] :
    Continuous (forgetK (X := X)) :=
  continuous_from_compactlyGenerated.{u} (id : X → X) fun _ g => g.continuous

theorem liftMap : Spec.liftMapType.{u,v} := by
  intro A X _ _ _ f
  refine ⟨fun h => forgetContinuous.comp h, fun h => ?_⟩
  apply continuous_from_uCompactlyGeneratedSpace.{v}
  intro S g
  let ev : (Σ i : (T : CompHaus.{v}) × C(T, X), i.1) → K X :=
    fun p => forgetK.symm (p.1.2 p.2)
  have he : Continuous ev := continuous_coinduced_rng
  exact continuous_sigma_iff.mp he ⟨S, ⟨_, h.comp g.continuous⟩⟩

theorem liftContinuous {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{v} A] {f : A → X} (h : Continuous f) :
    Continuous (forgetK.symm ∘ f) :=
  (liftMap (forgetK.symm ∘ f)).2 h

theorem mapping : Spec.mappingType.{u,v} := by
  intro A X Y _ _ _ _ f
  let := raiseProbes.{u,v} A
  exact liftMap f

theorem simplices : Spec.simplicesType.{u} := by
  intro X _ n
  refine ⟨⟨fun f => ⟨_, forgetContinuous.comp f.continuous⟩,
    fun f => ⟨_, liftContinuous f.continuous⟩, ?_, ?_⟩, fun _ _ => rfl⟩
  all_goals intro f; rfl

theorem generatedProduct (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B]
    [CompactlyGeneratedSpace A] [LocallyCompactSpace B] [T2Space B] :
    CompactlyGeneratedSpace (A × B) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ f test
  have aux (S : CompHaus.{u}) (g : C(S,A)) :
      Continuous fun p : S × B => f (g p.1, p.2) := by
    apply continuous_from_uCompactlyGeneratedSpace.{max u v}
    intro T k
    exact test T ⟨fun t => (g (k t).1, (k t).2), by fun_prop⟩
  let F : A → C(B,Z) := fun a =>
    ⟨fun b => f (a,b), (aux (CompHaus.of (ULift.{u} Unit)) (ContinuousMap.const _ a)).comp
      (continuous_const (y := ULift.up ()) |>.prodMk continuous_id)⟩
  have hF : Continuous F := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro S g
    exact ContinuousMap.continuous_of_continuous_uncurry _ (aux S g)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F,hF⟩

theorem product : Spec.productType.{u,v} := by
  intro A B _ _ _ _ _
  let := generatedProduct A B
  exact liftContinuous (continuous_id (X := A × B))

theorem eval : Spec.evalType.{u} := by
  intro X _
  exact (forgetContinuous.comp continuous_fst).eval continuous_snd

theorem paths : Spec.pathsType.{u,v} := by
  intro A X _ _ _ f
  rw [liftMap f]
  exact ⟨fun h => (h.comp continuous_fst).eval continuous_snd,
    ContinuousMap.continuous_of_continuous_uncurry _⟩

theorem constrained : Spec.constrainedType.{u,v} := by
  intro A X _ _ _ S f
  rw [liftMap f, continuous_induced_rng]
  exact ⟨fun h => (h.comp continuous_fst).eval continuous_snd,
    ContinuousMap.continuous_of_continuous_uncurry (fun a => (forgetK (f a)).val)⟩

theorem shorten : Spec.shortenType.{u} := by
  intro X _
  let := generatedProduct (pathSpace X) I
  let G : C((pathSpace X × I) × I,X) :=
    ⟨fun p => forgetK p.1.1 (p.1.2*p.2),
      (eval X).comp (show Continuous (fun p : (pathSpace X × I) × I =>
        (p.1.1,p.1.2*p.2)) by fun_prop)⟩
  exact ⟨⟨_, liftContinuous G.curry.continuous⟩, fun _ _ _ => rfl⟩

theorem gluing : Spec.gluingType.{u,w} := by
  intro A B Z _ _ _ _ q hq f
  let : CompactlyGeneratedSpace B :=
    compactlyGeneratedSpace_of_coinduced hq.continuous hq.isCoinducing.eq_coinduced
  constructor
  · intro h
    exact h.comp ((product B I).comp
      ((hq.continuous.comp (continuous_fst.comp forgetContinuous)).prodMk
        (continuous_snd.comp forgetContinuous)))
  · intro h
    have hg : Continuous (fun p : B × I => f (forgetK.symm p)) :=
      hq.continuous_lift_prod_left (h.comp (product A I))
    exact hg.comp forgetContinuous

theorem disk : Spec.diskType.{u} := by
  intro E B _ _ p
  refine ⟨liftContinuous (p.continuous.comp forgetContinuous), ?_⟩
  intro D _ _ g P
  refine ⟨fun hg => ⟨liftContinuous hg, ?_⟩, fun h => forgetContinuous.comp h.1⟩
  constructor
  · rintro ⟨f,hf,hP⟩
    exact ⟨⟨_,liftContinuous f.continuous⟩, congrArg (forgetK.symm ∘ ·) hf, hP⟩
  · rintro ⟨f,hf,hP⟩
    exact ⟨⟨_,forgetContinuous.comp f.continuous⟩, congrArg (forgetK ∘ ·) hf, hP⟩

private theorem cubeSurj {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (z : HigherPi n X x) : ∃ a : CubeMap n x, cubeClass a = z := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep z.unop
  exact ⟨a, congrArg MulOpposite.op ha⟩

theorem weak : Spec.weakType.{u} := by
  intro X _
  refine ⟨forgetContinuous, ⟨?_, ?_⟩, ?_⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
    have hj : Joined (forgetK x) (forgetK y) :=
      Quotient.exact (s := pathSetoid X) h
    obtain ⟨p⟩ := hj
    exact ZerothHomotopy.sound ⟨⟨_, liftContinuous p.continuous⟩,
      congrArg forgetK.symm p.source, congrArg forgetK.symm p.target⟩
  · intro a
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ⟨ZerothHomotopy.mk (forgetK.symm x),rfl⟩
  intro n x
  let F : PointedMap (K X) X x (forgetK x) := ⟨⟨forgetK,forgetContinuous⟩,rfl⟩
  constructor
  · intro a b h
    obtain ⟨p,rfl⟩ := cubeSurj a
    obtain ⟨q,rfl⟩ := cubeSurj b
    change cubeClass (cubeMap F p) = cubeClass (cubeMap F q) at h
    have hh : GenLoop.Homotopic (cubeMap F p) (cubeMap F q) :=
      Quotient.exact (MulOpposite.op_injective h)
    obtain ⟨H⟩ := hh
    apply congrArg MulOpposite.op
    apply Quotient.sound
    exact ⟨{
      toFun := forgetK.symm ∘ H
      continuous_toFun := liftContinuous H.continuous
      map_zero_left := fun t => congrArg forgetK.symm (H.map_zero_left t)
      map_one_left := fun t => congrArg forgetK.symm (H.map_one_left t)
      prop' := fun t z hz => congrArg forgetK.symm (H.prop' t z hz)
    }⟩
  · intro a
    obtain ⟨p,rfl⟩ := cubeSurj a
    let q : CubeMap (n+1) x :=
      ⟨⟨_,liftContinuous p.val.continuous⟩,
        fun t ht => congrArg forgetK.symm (GenLoop.boundary p t ht)⟩
    exact ⟨cubeClass q,rfl⟩

private def clip : ℝ → I := Set.projIcc 0 1 zero_le_one

private theorem clip_coe (r : I) : clip (r : ℝ) = r :=
  Set.projIcc_of_mem zero_le_one r.property

theorem append : Spec.appendType.{u} := by
  intro A X _ _ _ a h seam
  let := generatedProduct A I
  let d : (A × I) × I → ℝ := fun p => (1 + (p.1.2 : ℝ)) * p.2
  have hd : Continuous d := by unfold d; fun_prop
  have hc : Continuous clip := continuous_projIcc
  let L : (A × I) × I → X := fun p => forgetK (a p.1.1) (clip (d p))
  let R : (A × I) × I → X := fun p => h (p.1.1, clip (d p - 1))
  have hl : Continuous L :=
    (eval X).comp ((a.continuous.comp continuous_fst.fst).prodMk (hc.comp hd))
  have hr : Continuous R :=
    h.continuous.comp (continuous_fst.fst.prodMk (hc.comp (hd.sub continuous_const)))
  have agree (p) (hp : d p = 1) : L p = R p := by
    unfold L R
    rw [hp, sub_self, show clip 1 = 1 from clip_coe 1, show clip 0 = 0 from clip_coe 0]
    exact seam _
  let G : C((A × I) × I, X) :=
    ⟨fun p => if d p ≤ 1 then L p else R p,
      continuous_if_le hd continuous_const hl.continuousOn hr.continuousOn agree⟩
  have left (p) (r : I) (e : (r : ℝ) = d p) :
      G p = forgetK (a p.1.1) r := by
    change (if d p ≤ 1 then L p else R p) = _
    rw [ite_eq_left (e ▸ r.property.2)]
    unfold L
    rw [← e, clip_coe]
  have right (p) (r : I) (e : (r : ℝ) = d p - 1) :
      G p = h (p.1.1,r) := by
    have ge : 1 ≤ d p := sub_nonneg.mp (e ▸ r.property.1)
    have eq : G p = R p := by
      change (if d p ≤ 1 then L p else R p) = _
      split
      · exact agree p (le_antisymm ‹_› ge)
      · rfl
    rw [eq]
    unfold R
    rw [← e, clip_coe]
  refine ⟨⟨_,liftContinuous G.curry.continuous⟩, ?_,
    fun x t s => ⟨left ((x,t),s), right ((x,t),s)⟩⟩
  intro x
  apply forgetK.injective
  apply ContinuousMap.ext
  intro s
  exact left ((x,0),s) s (by simp [d])

end JointTopology.Homotopy.HCGMaps
