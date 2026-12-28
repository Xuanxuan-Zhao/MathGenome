import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison

noncomputable section
open P202Specs.CellularDegrees
open CategoryTheory CategoryTheory.Limits P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
universe u
namespace JointTopology.Homotopy.HCellularCover
open HCover.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}

open Set HCellCover.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private lemma center_mem (A : Subcomplex X) {n} (c : Cell X n) (z : OpenDisk n) :
    interiorMap X n c z ∈ A.carrier ↔ c ∈ A.cells n := by
  constructor
  · intro h
    obtain ⟨m,d,w,hw⟩ := mem_iUnion₂.mp h
    have e : (⟨m,d.val⟩ : Σ j, Cell X j) = ⟨n,c⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        ⟨w,hw⟩ ⟨z,rfl⟩
    cases e
    exact d.property
  · intro h
    exact mem_iUnion₂.mpr ⟨n,⟨c,h⟩,z,rfl⟩

private lemma index_eq {n} (i j : Index A n)
    (h : ∀ t, characteristic X n i.val t = characteristic X n j.val t) : i = j :=
  perm_ext n i j h

variable [ConnectedSpace X] [CWStructure (Total x)]
private lemma labels (A : Subcomplex X) (S : Subcomplex (Total x))
    (full : S.carrier = π x ⁻¹' A.carrier) (n : ℕ)
    (e : Lifts (π x) n ≃ Cell (Total x) n)
    (he : ∀ f, characteristic (Total x) n (e f) = f.val) :
    ∃ l : (Index A n × Pi1 X x) ≃ Index S n,
      (∀ i g t, π x (characteristic (Total x) n (l (i,g)).val t) =
        characteristic X n i.val t) ∧
      ∀ i g h t, prepend g (characteristic (Total x) n (l (i,h)).val t) =
        characteristic (Total x) n (l (i,g*h)).val t := by
  have orb := (HCellCover.deckOrbit x).2 n
  choose s hs using fun c => (orb c).1
  let z : OpenDisk n := ⟨0,by simp⟩
  have outside (f : Lifts (π x) n) (c : Cell X n)
      (h : ∀ t, π x (f.val t) = characteristic X n c t) :
      e f ∈ S.cells n ↔ c ∈ A.cells n := by
    rw [← center_mem S _ z,← center_mem A _ z,full,mem_preimage]
    unfold interiorMap
    rw [he]
    exact iff_of_eq (congrArg (· ∈ A.carrier) (h _))
  let u (a : Index A n × Pi1 X x) : Lifts (π x) n :=
    ⟨⟨fun t => prepend a.2 (s a.1.val t),
      (HCover.continuous_prepend a.2).comp (s a.1.val).continuous⟩,a.1.val,hs a.1.val⟩
  let l (a : Index A n × Pi1 X x) : Index S n :=
    ⟨e (u a),mt (outside _ a.1.val (hs a.1.val)).mp a.1.property⟩
  have val (i g t) : characteristic (Total x) n (l (i,g)).val t =
      prepend g (s i.val t) := congrArg (fun k : C(Disk n,Total x) => k t) (he (u (i,g)))
  have proj (i g t) : π x (characteristic (Total x) n (l (i,g)).val t) =
      characteristic X n i.val t := by rw [val]; exact hs i.val t
  have inj : Function.Injective l := by
    rintro ⟨i,g⟩ ⟨j,h⟩ eq
    have ij : i = j := by
      apply index_eq
      intro t
      rw [← proj i g,← proj j h,eq]
    subst j
    have gh : g = h := (HCover.simplyTransitive (s i.val (interiorInclusion n z))
      (prepend h (s i.val (interiorInclusion n z))) rfl).unique
      (by rw [← val,← val,eq]) rfl
    rw [gh]
  have surj : Function.Surjective l := by
    rintro ⟨c,hc⟩
    obtain ⟨f,rfl⟩ := e.surjective c
    obtain ⟨d,hd⟩ := f.property
    obtain ⟨g,hg,_⟩ := (orb d).2 _ _ (hs d) hd
    refine ⟨(⟨d,mt (outside f d hd).mpr hc⟩,g),Subtype.ext (congrArg e ?_)⟩
    exact Subtype.ext (ContinuousMap.ext hg)
  refine ⟨Equiv.ofBijective l ⟨inj,surj⟩,proj,?_⟩
  intro i g h t
  change prepend g (characteristic _ _ (l (i,h)).val t) =
    characteristic _ _ (l (i,g*h)).val t
  rw [val,val]
  exact (HCover.prepend_mul g h _).symm

theorem existsLifted : Expected.existsLifted.{u} := by
  intro X _ _ _ A x
  have hp := (HCellCover.deckOrbit x).1
  obtain ⟨lift,C,e,he,hS⟩ := HCellCover.liftedStructure (π x) hp
  obtain ⟨S,full⟩ := hS A
  have sk (n : ℕ) : skeletonLT (Total x) n = π x ⁻¹' skeletonLT X n := by
    ext y
    simp only [skeletonLT,mem_preimage,mem_iUnion,openCell,mem_range]
    constructor
    · rintro ⟨m,hm,c,z,rfl⟩
      obtain ⟨f,rfl⟩ := (e m).surjective c
      obtain ⟨d,hd⟩ := f.property
      refine ⟨m,hm,d,z,?_⟩
      unfold interiorMap
      rw [he]
      exact (hd _).symm
    · rintro ⟨m,hm,d,z,hz⟩
      obtain ⟨f,⟨hf,h⟩,_⟩ := lift m d (interiorInclusion m z) y hz.symm
      refine ⟨m,hm,e m ⟨f,d,hf⟩,z,?_⟩
      unfold interiorMap
      rw [he]
      exact h
  choose l hl ht using fun n => labels A S full n (e n) (he n)
  let a (g : Pi1 X x) : CellularMap (Total x) (Total x) :=
    ⟨⟨prepend g,HCover.continuous_prepend g⟩,fun n => by rw [sk]; exact fun _ h => h⟩
  let r (n : ℕ) (g : Pi1 X x) : Equiv.Perm (Index S n) :=
    (l n).symm.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)).trans (l n))
  have hr (n i g h) : r n g (l n (i,h)) = l n (i,g*h) := by
    simp [r]
  have tr (n g c t) : (a g).map (characteristic (Total x) n c.val t) =
      characteristic (Total x) n (r n g c).val t := by
    obtain ⟨⟨i,h⟩,rfl⟩ := (l n).surjective c
    rw [hr]
    exact ht n i g h t
  have free (n g c) : r n g c = c → g = 1 := by
    obtain ⟨⟨i,h⟩,rfl⟩ := (l n).surjective c
    rw [hr]
    intro eq
    exact mul_right_cancel ((congrArg Prod.snd ((l n).injective eq)).trans (one_mul h).symm)
  exact ⟨C,⟨⟨S,full,sk,⟨a,HCover.prepend_one,HCover.prepend_mul,
    fun g => by rw [full]; exact fun _ h => h,r,tr,free⟩,fun _ _ => rfl,l,hl,hr⟩⟩⟩

theorem comparison : Expected.comparison.{u} := by
  intro X _ _ A x _ L
  obtain ⟨cmp,van⟩ := existsComparison L.act
  refine ⟨cmp,van,fun n => (columns ℤ ℤ L.sub n).2.1,?_⟩
  intro o
  choose e he using fun n => P202.Homology.cellularOrientedCoordinates (Total x) ℤ ℤ n (o n)
  choose r hr hd using fun n =>
    survivingEntries L.sub ℤ ℤ n (fun _ => o n) (e n) (he n)
  let b (n : ℕ) : Module.Basis (Index L.sub n) ℤ (group L.sub ℤ ℤ n) :=
    .ofRepr ((r n).trans (Finsupp.mapRange.linearEquiv (o n).symm))
  have hb (n : ℕ) (c : Index L.sub n) : b n c =
      (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (diskMap L.sub n c) (o n 1) := by
    apply (b n).repr.injective
    rw [Module.Basis.repr_self]
    change _ = Finsupp.mapRange.linearEquiv (o n).symm (r n _)
    rw [hr,Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single,
      LinearEquiv.symm_apply_apply]
  refine ⟨b,hb,?_,?_⟩
  · intro n i g h
    rw [← L.translate,hb,hb]
    let T := relativeHomologyFunctor ℤ ℤ (n : ℤ)
    let c := L.label n (i,h)
    have eq : diskMap L.sub n c ≫ onLayer L.sub L.sub (L.act.act g) (L.act.stable g) n =
        diskMap L.sub n (L.act.perm n g c) := by
      apply PairMap.ext
      ext t
      apply Subtype.ext
      exact L.act.transport n g c t.down
    change (T.map (diskMap L.sub n c) ≫ T.map _) (o n 1) = _
    rw [← T.map_comp,eq]
  · intro n
    refine ⟨e n,he n,?_⟩
    intro c d
    rw [hb]
    exact hd n c (o (n+1) 1) d

omit [CWStructure Y] in
private lemma translations {Z : Type u} [TopologicalSpace Z] [PreconnectedSpace Z]
    (z : Z) (hp : IsCoveringMap (π y)) (l k : C(Z, Total y))
    (h : ∀ t, π y (l t) = π y (k t)) :
    ∃! g : Pi1 Y y, ∀ t, k t = prepend g (l t) := by
  obtain ⟨g,hg,hu⟩ := HCover.simplyTransitive (l z) (k z) (h z)
  refine ⟨g,?_,fun a ha => hu a (ha z).symm⟩
  have e := hp.eq_of_comp_eq ((HCover.continuous_prepend g).comp l.continuous)
    k.continuous (funext h) z hg
  exact fun t => (congrFun e t).symm

omit [CWStructure X] [CWStructure Y] [ConnectedSpace X] [CWStructure (Total x)] in
private lemma induced [PreconnectedSpace (Total x)]
    (hp : IsCoveringMap (π y)) (l : C(Total x,Total y))
    (h : ∀ g z, π y (l (prepend g z)) = π y (l z)) :
    ∃ φ : Pi1 X x →* Pi1 Y y, Expected.Intertwines l φ := by
  have ex (g : Pi1 X x) : ∃! a : Pi1 Y y, ∀ z, l (prepend g z) = prepend a (l z) :=
    translations (basepoint ⊥) hp l (l.comp ⟨prepend g,HCover.continuous_prepend g⟩)
      (fun t => (h g t).symm)
  choose φ hφ using fun g => (ex g).exists
  have one : φ 1 = 1 := by
    apply (ex 1).unique (hφ 1)
    intro z
    rw [HCover.action.1,HCover.action.1]
  have mul (g k) : φ (g*k) = φ g * φ k := by
    apply (ex (g*k)).unique (hφ _)
    intro z
    rw [HCover.action.2.1,hφ,hφ,HCover.action.2.1]
  exact ⟨⟨⟨φ,one⟩,mul⟩,hφ⟩

theorem naturality : Expected.naturality.{u} := by
  intro X Y _ _ _ _ _ _ A B x y _ _ L M p q f hf
  obtain ⟨hl,hc,hs⟩ := HCellCover.localConditions X
  obtain ⟨hx,sc,_⟩ := HCover.universalCover.{u,u} X hs x
  have hy := (HCellCover.deckOrbit y).1
  have px : IsCoveringMap (π x) := P202.Topology.covering_to_library hx
  have py : IsCoveringMap (π y) := P202.Topology.covering_to_library hy
  let z : Total x := basepoint ⊥
  constructor
  · let := CWTopology.localPaths (Total x)
    obtain ⟨w,hw⟩ := hy.1 (f.map (π x z))
    obtain ⟨l,⟨_,h⟩,_⟩ := py.existsUnique_continuousMap_lifts
      (f.map.comp ⟨π x,px.continuous⟩) z w hw
    exact ⟨l,congrFun h⟩
  intro l h
  obtain ⟨φ,hφ⟩ := induced py l (fun g t => (h _).trans (h t).symm)
  refine ⟨φ,hφ,?_,?_⟩
  · intro k hk
    obtain ⟨a,ha,hu⟩ := translations z py l k (fun t => (h t).trans (hk t).symm)
    refine ⟨a,⟨ha,?_⟩,fun b hb => hu b hb.1⟩
    intro g t
    change k (prepend g t) = prepend (a * φ g * a⁻¹) (k t)
    rw [ha,hφ,ha,← HCover.action.2.1,← HCover.action.2.1,inv_mul_cancel_right]
  · let a : CellularMap (Total x) (Total y) := ⟨l,by
      intro n
      rw [L.sk,M.sk]
      intro t ht
      change π y (l t) ∈ skeletonLT Y n
      rw [h]
      exact f.skeletal n ht⟩
    have ha : MapsTo a.map L.sub.carrier M.sub.carrier := by
      rw [L.full,M.full]
      intro t ht
      change π y (l t) ∈ B.carrier
      rw [h]
      exact hf ht
    refine ⟨a,rfl,ha,CellComparison.naturality L.act M.act p q φ a ha ?_⟩
    intro g t
    rw [L.deck,M.deck]
    exact hφ g t

end JointTopology.Homotopy.HCellularCover
