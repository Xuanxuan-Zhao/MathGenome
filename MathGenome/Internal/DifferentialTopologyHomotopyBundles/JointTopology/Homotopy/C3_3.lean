import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMonoCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPull

noncomputable section
universe u
namespace JointTopology.Homotopy.C3_3
open P202.Cellular P202Specs.Topology Bar HMonoCover.Spec
open Specs.Geo0702.Core.Principal Bundles
open scoped unitInterval
set_option maxHeartbeats 800000

variable {X Y G E D T : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace T]
  [Group G] [TopologicalSpace G] {x : X} {y : Y}

theorem Iso.trans {A : PrincipalBundle G X E} {B : PrincipalBundle G X D}
    {C : PrincipalBundle G X T} (i : Iso A B) (j : Iso B C) : Iso A C := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  exact ⟨⟨i.toHomeomorph.trans j.toHomeomorph,
    fun z => (j.over_base _).trans (i.over_base z),
    fun z h => (congrArg j.toHomeomorph (i.equivariant z h)).trans (j.equivariant _ h)⟩⟩

theorem Iso.symm {A : PrincipalBundle G X E} {B : PrincipalBundle G X D}
    (i : Iso A B) : Iso B A := by
  obtain ⟨i⟩ := i
  refine ⟨⟨i.toHomeomorph.symm,?_,?_⟩⟩
  · intro z
    rw [← i.over_base, i.toHomeomorph.apply_symm_apply]
  · intro z h
    apply i.toHomeomorph.injective
    rw [i.toHomeomorph.apply_symm_apply,i.equivariant,i.toHomeomorph.apply_symm_apply]

def atPoint (A : PrincipalBundle G X E) (x : X) : Marked G x :=
  let c := (A.covers x).choose
  let z : c.baseSet := ⟨x,(A.covers x).choose_spec.2⟩
  { total := E, bundle := A, mark := c.section z, point := c.section_proj z }

theorem successive (B : Marked G y) (f : PointedMap X Y x y) {z : D}
    (k : PointedMap D X z x) :
    Same (markedPull (markedPull B f) k) (markedPull B (f.comp k)) := by
  obtain ⟨i,hi⟩ := Pull.principalSuccessive B.bundle f.map k.map
  exact ⟨i,Subtype.ext (hi _)⟩

variable [DiscreteTopology G]

/-- Transport along a free homotopy is equivariant by uniqueness of path lifts. -/
theorem homotopyIso (x : X) (B : PrincipalBundle G Y E) {f g : C(X,Y)}
    (h : f.Homotopic g) :
    Iso (pullback B f f.continuous) (pullback B g g.continuous) := by
  obtain ⟨H⟩ := h
  let A := pullback B f f.continuous
  let C := pullback B g g.continuous
  have cov : IsCoveringMap B.proj := HMonoCover.cov (atPoint B (f x))
  let K : C(I × PullbackTotal B f,Y) :=
    ⟨fun z => H (z.1,A.proj z.2),H.continuous.comp
      (continuous_fst.prodMk (A.continuous_proj.comp continuous_snd))⟩
  let b := (Pull.principalProjection B f).toFun
  have hz (a) : K (0,a) = B.proj (b a) := (H.apply_zero _).trans a.property
  let L := cov.liftHomotopy K b hz
  have hp (t a) : B.proj (L (t,a)) = H (t,A.proj a) :=
    congrFun (cov.liftHomotopy_lifts K b hz) (t,a)
  let F : C(PullbackTotal B f,PullbackTotal B g) :=
    ⟨fun a => ⟨(A.proj a,L (1,a)),((hp 1 a).trans (H.apply_one _)).symm⟩,
      (A.continuous_proj.prodMk (L.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have eqv (a r) : F (A.action.act a r) = C.action.act (F a) r := by
    have eq : (fun t : I => L (t,A.action.act a r)) =
        fun t => B.action.act (L (t,a)) r := by
      refine cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        (B.continuous_action.comp ((L.continuous.comp
          (continuous_id.prodMk continuous_const)).prodMk continuous_const))
        (funext fun t => (hp t _).trans ((B.proj_act _ r).trans (hp t a)).symm) 0 ?_
      exact (cov.liftHomotopy_zero K b hz _).trans
        (congrArg (fun w => B.action.act w r) (cov.liftHomotopy_zero K b hz a)).symm
    exact Subtype.ext (Prod.ext rfl (congrFun eq 1))
  obtain ⟨i,_⟩ := HMonoCover.isoOfMap (B := atPoint A x) (D := atPoint C x)
    F (fun _ => rfl) eqv
  exact ⟨i⟩

theorem pullRep [CWStructure X] [ConnectedSpace X] {B : Marked G y}
    {ρ : Pi1 Y y →* G} (h : Represents B ρ) (f : PointedMap X Y x y) :
    Represents (markedPull B f) (ρ.comp f.induced) := by
  obtain ⟨psi,k⟩ := HMonoCover.existsRep (markedPull B f)
  exact HMonoCover.naturality _ _ _ _ k h f (Pull.principalProjection B.bundle f.map) rfl ▸ k

theorem forget [CWStructure X] [ConnectedSpace X] {A B : Marked G x}
    {ρ psi : Pi1 X x →* G} (h : Represents A ρ) (k : Represents B psi) :
    Iso A.bundle B.bundle ↔ ∃ r : G, ∀ a, psi a = r⁻¹ * ρ a * r := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨r,hr,_⟩ := API.uniqueAction A.bundle A.mark (i.toHomeomorph.symm B.mark)
      (by rw [← i.over_base (i.toHomeomorph.symm _),i.toHomeomorph.apply_symm_apply,
          A.point,B.point])
    obtain ⟨τ,t⟩ := HMonoCover.existsRep (move A r)
    have e : τ = psi := HMonoCover.sameRep t k
      ⟨i,(congrArg i.toHomeomorph hr).trans (i.toHomeomorph.apply_symm_apply _)⟩
    subst τ
    exact ⟨r,HMonoCover.changeMark h r t⟩
  · rintro ⟨r,hr⟩
    obtain ⟨τ,t⟩ := HMonoCover.existsRep (move A r)
    have e : τ = psi := MonoidHom.ext fun a =>
      (HMonoCover.changeMark h r t a).trans (hr a).symm
    obtain ⟨i,_⟩ := (HMonoCover.classification.2.1 _ _ _ _ t k).mpr e
    exact ⟨i⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem conjugate {P Q : Type u} [Group P] [Group Q] (e : Q ≃* G) (f g : P →* Q) :
    (∃ r : G, ∀ a, e (g a) = r⁻¹ * e (f a) * r) ↔
    ∃ c : Q, ∀ a, f a * c = c * g a := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨e.symm r, fun a => e.injective ?_⟩
    rw [map_mul,map_mul,e.apply_symm_apply,h,← mul_assoc, mul_inv_cancel_left]
  · rintro ⟨c,h⟩
    refine ⟨e c,fun a => ?_⟩
    rw [mul_assoc,← map_mul,h,map_mul,inv_mul_cancel_left]

theorem vertexCW (G : Type u) [Group G] :
    ∃ C : CWStructure (BG G), letI := C; vertex G ∈ skeleton (BG G) 0 := by
  obtain ⟨e,_,cw⟩ := bar_cells.1
  obtain ⟨C,idx,chart,_⟩ := cw (orbits G)
  let _ := C
  obtain ⟨t,_,ht⟩ := (bar_cells.2 G).2.2
  let v : (orbits G).nonDegenerate 0 :=
    ⟨(projection G).app _ (fun _ => 1),by rw [SSet.nonDegenerate_zero]; trivial⟩
  have h := P202.Topology.characteristic_mem_skeletonLT 0 ((idx 0).symm v) ((e 0).symm t)
  rw [chart,Equiv.apply_symm_apply,Homeomorph.apply_symm_apply,← P202.Topology.skeletonIndexing] at h
  exact ⟨C,ht.symm ▸ h⟩

theorem classification : Spec.classification.{u} := by
  intro G _ _ _
  obtain ⟨_,principal,contract,_,van,ident,endpoint,_⟩ := classifyingSpace.{u}
  obtain ⟨cov,B,p,act⟩ := principal G
  let e := ident G
  have rep : Represents (universal B p) e.toMonoidHom := by
    intro a
    let l := cov.liftPath a (identityVertex G) a.source
    have hz : l 0 = identityVertex G := cov.liftPath_zero ..
    have hl : barMap G ∘ l = a := cov.liftPath_lifts ..
    refine ⟨l,hz,fun t => (congrFun p _).trans (congrFun hl t),?_⟩
    change l 1 = B.action.act (identityVertex G) (e (loopClass a))⁻¹
    rw [act]
    exact (endpoint G a l hz hl).symm
  refine ⟨B,p,e,act,rep,?_⟩
  intro X _ _ _ x hx
  let _ : ContractibleSpace (EG G) := (contract G).1
  let _ : ConnectedSpace (BG G) := (bar_quotient_map G).surjective.connectedSpace cov.continuous
  obtain ⟨C,hv⟩ := vertexCW G
  let _ := C
  obtain ⟨sur,uniq,based,free⟩ :=
    C3_2.classification X (BG G) x (vertex G) hx hv (van G)
  let M := fun f : PointedMap X (BG G) x (vertex G) => markedPull (universal B p) f
  have mr (f) : Represents (M f) (e.toMonoidHom.comp f.induced) := pullRep rep f
  have ms (D : Marked G x) : ∃ f, Same (M f) D := by
    obtain ⟨ρ,hρ⟩ := HMonoCover.existsRep D
    obtain ⟨f,hf⟩ := sur (e.symm.toMonoidHom.comp ρ)
    refine ⟨f,(HMonoCover.classification.2.1 _ _ _ _ (mr f) hρ).mpr ?_⟩
    rw [hf]
    exact MonoidHom.ext fun a => e.apply_symm_apply (ρ a)
  refine ⟨mr,ms,?_,?_,?_,fun f g => forget (mr f) (mr g),
    fun _ _ _ k f => successive _ f k,?_⟩
  · intro f g
    rw [uniq,HMonoCover.classification.2.1 _ _ _ _ (mr f) (mr g)]
    exact ⟨fun h => MonoidHom.ext fun a => e.injective (DFunLike.congr_fun h a),
      fun h => congrArg (fun t => e.toMonoidHom.comp t) h⟩
  · intro D
    obtain ⟨f,i,_⟩ := ms (atPoint D.bundle x)
    exact ⟨f.map,⟨i⟩⟩
  · intro f g
    refine ⟨fun i => ?_,homotopyIso x B⟩
    obtain ⟨a,ha⟩ := based f
    obtain ⟨b,hb⟩ := based g
    have j : Iso (M a).bundle (M b).bundle :=
      ((homotopyIso x B ha).symm.trans i).trans (homotopyIso x B hb)
    exact ha.trans (((free a b).mpr ((conjugate e a.induced b.induced).mp
      ((forget (mr a) (mr b)).mp j))).trans hb.symm)
  · intro Y _ k f
    obtain ⟨i,_⟩ := Pull.principalSuccessive B f k
    exact ⟨i⟩

end JointTopology.Homotopy.C3_3
