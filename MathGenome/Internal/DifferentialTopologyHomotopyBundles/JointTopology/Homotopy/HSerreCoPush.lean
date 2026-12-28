import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoPush
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayerMap

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoBasis
noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients JointTopology.CellComparison
open JointTopology.Incidence P202.Topology.SubgroupCoverConstruction
namespace JointTopology.Homotopy.HSerreCoPush
open HCover.Spec HCellularCover HSerreCoBasis
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
  {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}

private lemma appendLift {a b : Y} {q t : Total y}
    (r : PathClass y a) (hr : mkClass ⊥ r = q)
    (w : Path q t) (v : Path a b) (hw : ∀ s, π y (w s) = v s) :
    mkClass ⊥ (r.trans (Path.Homotopic.Quotient.mk v)) = t := by
  obtain ⟨hl,_,hs⟩ := HCellCover.localConditions Y
  have hp := P202.Topology.covering_to_library (HCellCover.deckOrbit y).1
  induction r using Path.Homotopic.Quotient.ind with
  | mk r =>
    let R : Path (basepoint (b := y) ⊥) q :=
      ⟨⟨prefixClasses ⊥ r,prefixClasses_continuous ⊥ hs r⟩,
        prefixClasses_zero ⊥ r,(prefixClasses_one ⊥ r).trans hr⟩
    have he : prefixClasses ⊥ (r.trans v) = ⇑(R.trans w) := by
      apply hp.eq_of_comp_eq (prefixClasses_continuous ⊥ hs _) (R.trans w).continuous _ 0
      · exact (prefixClasses_zero ⊥ _).trans (R.trans w).source.symm
      · funext s
        change (r.trans v) s = π y ((R.trans w) s)
        rw [Path.trans_apply,Path.trans_apply]
        split
        · rfl
        · exact (hw _).symm
    exact (prefixClasses_one ⊥ (r.trans v)).symm.trans
      ((congrFun he 1).trans (R.trans w).target)

variable [CWStructure (Total x)] [CWStructure (Total y)]

private lemma mapLift (b : CellularMap X Y) (l : CellularMap (Total x) (Total y))
    (hl : ∀ z, π y (l.map z) = b.map (π x z)) (r : PathClass y (b.map x))
    (hr : mkClass ⊥ r = l.map (basepoint ⊥)) {z : X} (c : PathClass x z) :
    mkClass ⊥ (r.trans (c.map b.map)) = l.map (mkClass ⊥ c) := by
  obtain ⟨hx,_,hs⟩ := HCellCover.localConditions X
  induction c using Path.Homotopic.Quotient.ind with
  | mk c =>
    let C : Path (basepoint (b := x) ⊥) (SubgroupCover.mk ⊥ c) :=
      ⟨⟨prefixClasses ⊥ c,prefixClasses_continuous ⊥ hs c⟩,
        prefixClasses_zero ⊥ c,prefixClasses_one ⊥ c⟩
    exact appendLift r hr (C.map l.map.continuous) (c.map b.map.continuous) (fun s => hl _)

private lemma sameClass {P : Pair.{u}} {k : ℤ} {c : Splitting.C P.space k}
    {a b : relativeHomology ℤ ℤ P k} (ha : Splitting.Represents P k c a)
    (hb : Splitting.Represents P k c b) : a = b := by
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨w,hw,rfl⟩ := hb
  exact congrArg _ ((ModuleCat.mono_iff_injective ((ordinary ℤ ℤ P).iCycles k)).mp
    inferInstance (hv.trans hw.symm))

open P202Specs.SpheresDisks (diskPair)

omit [ConnectedSpace X] [ConnectedSpace Y] in
/-- Postcompose the prescribed orientation in the relative layer itself.
This keeps the original disk generator even when there are no pieces. -/
private lemma evaluate {p : ℕ} {b : C(X,Y)} {a : Cell X p}
    (d : HLayerMap.Disks b p a) (Q : Pair.{u})
    (f : referenceDiskPair p ⟶ Q) (e : Fin d.n → (referenceDiskPair p ⟶ Q))
    (G : C(↥(Disk p) × unitInterval,Q.space))
    (start : ∀ z, G (z,0) = f.map (ULift.up z))
    (fixed : ∀ z : Disk p, ‖z.val‖ = 1 → ∀ s, G (z,s) = f.map (ULift.up z))
    (rest : ∀ z ∈ d.D.rest, G (z,1) ∈ Q.subspace)
    (piece : ∀ i z, G (d.D.param i z,1) = (e i).map (ULift.up z))
    (v : (H p).obj (referenceDiskPair p)) :
    (H p).map f v = ∑ i, d.sign i • (H p).map (e i) v := by
  obtain ⟨hi,hd,eq⟩ := d.orientation
  let R : Pair.{u} := upPair ⟨(diskPair p).space,d.D.rest⟩
  let out : R ⟶ Q :=
    ⟨TopCat.ofHom ⟨fun x => G (x.down,1),
      G.continuous.comp (continuous_uliftDown.prodMk continuous_const)⟩,
      fun x hx => rest _ hx⟩
  let inc : referenceDiskPair p ⟶ R := ⟨𝟙 _,fun _ h => hi h⟩
  let enter (i : Fin d.n) : referenceDiskPair p ⟶ R :=
    ⟨Splitting.enter (P := diskPair p) d.D i,fun x hx => hd i x.down hx⟩
  have hom : P202Specs.PrismHomotopy.PairHomotopy f (inc ≫ out) :=
    { homotopy := {
        toFun := fun q => G (q.2.down,q.1)
        continuous_toFun := G.continuous.comp
          ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)
        map_zero_left := fun x => start x.down
        map_one_left := fun _ => rfl }
      preserves := by
        intro t z
        change G (z.val.down,t) ∈ Q.subspace
        rw [fixed _ z.property]
        exact f.mapsTo z.property }
  have h : (H p).map f = (H p).map (inc ≫ out) :=
    (JointTopology.Singular.relativeHomology ℤ ℤ hom p).1
  have hv : (H p).map inc v = ∑ i, d.sign i • (H p).map (enter i) v := eq v
  rw [h,Functor.map_comp,ModuleCat.comp_apply,hv,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : enter i ≫ out = e i := by
    apply PairMap.ext
    ext z
    exact piece i z.down
  rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,he]

open HLayer (origin spoke radialPoint)

omit [ConnectedSpace X] in
/-- Lift the normalization through the given cellular lift. Uniqueness along
the radius followed by the track identifies its pieces with the ones
selected by liftedIncidences. -/
private lemma normalize (D : Lifted A x) (b : CellularMap X Y)
    (l : CellularMap (Total x) (Total y)) (hl : ∀ z, π y (l.map z) = b.map (π x z))
    (p : ℕ) (a : Index A p) (g : Pi1 X x) (d : HLayerMap.Disks b.map p a.val) :
    let j := D.label p (a,g)
    let f := l.map.comp (characteristic (Total x) p j.val)
    ∃ G : C(↥(Disk p) × unitInterval, Total y),
      (∀ z, π y (G z) = d.G z) ∧ (∀ z, G (z,0) = f z) ∧
      (∀ z : Disk p, ‖z.val‖ = 1 → ∀ s, G (z,s) = f z) ∧
      ∀ i, ∃ w : Path (f (origin p)) (G (d.D.param i (origin p),1)),
        ∀ s, π y (w s) = HLayerMap.route d i s := by
  intro j f
  have hp := (HCellCover.deckOrbit y).1
  have pr (z : Disk p) : π y (f z) = b.map (characteristic X p a.val z) :=
    (hl _).trans (congrArg b.map (D.projects p a g z))
  obtain ⟨G,⟨proj,start⟩,_⟩ := HCover.homotopyLifting (Total y) Y (↥(Disk p))
    (π y) hp d.G f (fun z => (pr z).trans (d.start z).symm)
  refine ⟨G,proj,start,?_,?_⟩
  · intro z hz s
    let u : C(unitInterval,Total y) := ⟨fun t => G (z,t),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact (P202.Topology.constantLift _ _ _ hp _ u
      (fun t => (proj _).trans (d.fixed z hz t)) s).trans (start z)
  obtain ⟨_,c,_,_,_,_,wc⟩ := HLayerMap.liftedIncidences d (π y) hp _ (pr (origin p))
  intro i
  let z := d.D.param i (origin p)
  let u := (spoke p j.val z).map l.map.continuous
  let v : Path (f z) (G (z,1)) := ⟨⟨fun t => G (z,t),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩,start z,rfl⟩
  obtain ⟨w,hw⟩ := wc i
  have he : ⇑(u.trans v) = ⇑w := by
    apply (P202.Topology.covering_to_library hp).eq_of_comp_eq
      (u.trans v).continuous w.continuous _ 0
    · exact (u.trans v).source.trans w.source.symm
    · funext s
      change π y ((u.trans v) s) = π y (w s)
      rw [hw]
      unfold HLayerMap.route
      rw [Path.trans_apply,Path.trans_apply]
      split
      · exact pr _
      · exact proj _
  exact ⟨u.trans v,fun s => (congrArg (π y) (congrFun he s)).trans (hw s)⟩

private lemma findIndex (hc : HSerreCoBasis.Expected.centers.{u})
    (E : Lifted B y) (p : ℕ) (a : Index B p) (F : C(Disk p,Total y))
    (hf : ∀ z, π y (F z) = characteristic Y p a.val z) :
    ∃ k, ∀ z, F z = characteristic (Total y) p (E.label p (a,k)).val z := by
  obtain ⟨j,⟨ha,hj⟩,_⟩ := (hc E p a).2.2 _ (hf (origin p))
  let k := ((E.label p).symm j).2
  have e : E.label p (a,k) = j := by
    rw [← ha]
    exact (E.label p).apply_symm_apply j
  refine ⟨k,?_⟩
  have hp := P202.Topology.covering_to_library (HCellCover.deckOrbit y).1
  have eu := HCellCover.diskLift hp p a.val (origin p) _ (hf (origin p))
  have he := eu.unique (y₁ := F) ⟨hf,rfl⟩
    (y₂ := characteristic (Total y) p (E.label p (a,k)).val)
    ⟨E.projects p a k,by rw [e]; exact hj⟩
  exact fun z => DFunLike.congr_fun he z

omit [CWStructure Y] [ConnectedSpace Y] [CWStructure (Total y)] in
private lemma over_eq (q : Total y) {z : Y} (e : π y q = z) :
    mkClass ⊥ (pathOver q e) = q := by
  subst z
  exact congrArg (Sigma.mk q.1) (Quotient.out_eq q.2)

theorem formula_conditional (hc : HSerreCoBasis.Expected.centers.{u}) :
    Expected.formula.{u} := by
  intro X Y _ _ _ _ _ _ A B x y _ _ η D E L R _ hB b l hl h p a g d j
  have outside (i : Fin d.n) : d.c i ∉ B.cells p := by
    intro hi
    let z : OpenDisk p := ⟨0,by simp⟩
    have hm : interiorMap Y p (d.c i) z ∈ B.carrier :=
      Set.mem_iUnion₂.mpr ⟨p,⟨d.c i,hi⟩,z,rfl⟩
    rw [hB] at hm
    exact hm
  let a' (i : Fin d.n) : Index B p := ⟨d.c i,outside i⟩
  obtain ⟨G,proj,start,fixed,paths⟩ := normalize D b l hl p a g d
  let F (i : Fin d.n) : C(Disk p,Total y) := ⟨fun z => G (d.D.param i z,1),
    G.continuous.comp ((d.D.param i).continuous.prodMk continuous_const)⟩
  choose k piece using fun i => findIndex hc E p (a' i) (F i)
    (fun z => (proj _).trans (d.piece i z))
  let t (i : Fin d.n) := E.label p (a' i,k i)
  let r := pathOver (l.map (basepoint ⊥)) (show π y _ = b.map x from hl _)
  have hr : mkClass ⊥ r = l.map (basepoint ⊥) := over_eq _ _
  have routes (i : Fin d.n) : ∃ w : Path (l.map (liftedCenter D p j)) (liftedCenter E p (t i)),
      ∀ s, π y (w s) = HLayerMap.route d i s := by
    obtain ⟨w,hw⟩ := paths i
    exact ⟨w.cast rfl (piece i (origin p)).symm,hw⟩
  refine ⟨r,outside,k,hr,routes,?_,?_⟩
  · intro i
    obtain ⟨w,hw⟩ := routes i
    apply HCover.class_injective
    have hstart : mkClass ⊥ (r.trans ((centerPath D p a g).map b.map)) =
        l.map (liftedCenter D p j) :=
      (mapLift b l hl r hr _).trans (congrArg l.map ((hc D p a).1 g))
    exact ((hc E p (a' i)).1 (k i)).trans
      (appendLift _ hstart w (HLayerMap.route d i) hw).symm
  · let Q := layer E.sub p
    let f := diskMap D.sub p j ≫ CellChains.onLayer D.sub E.sub l h p
    let e (i : Fin d.n) := diskMap E.sub p (t i)
    have stageG (q) : G q ∈ stage E.sub (p+1) := by
      right
      rw [E.sk]
      exact Set.mem_preimage.mpr ((proj q).symm ▸ d.stage q)
    let T : C(↥(Disk p) × unitInterval,Q.space) :=
      ⟨fun q => ⟨G q,stageG q⟩,G.continuous.subtype_mk _⟩
    have rest (z) (hz : z ∈ d.D.rest) : T (z,1) ∈ Q.subspace := by
      change G (z,1) ∈ stage E.sub p
      right
      rw [E.sk,Set.mem_preimage,proj]
      exact d.rest z hz
    have eq := evaluate d Q f e T (fun z => Subtype.ext (start z))
      (fun z hz s => Subtype.ext (fixed z hz s)) rest
      (fun i z => Subtype.ext (piece i z)) (L.o p 1)
    have same : L.o p 1 = R.o p 1 := sameClass (L.represents p) (R.represents p)
    rw [L.disk_eq]
    unfold layerPush
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    refine eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [same,R.disk_eq]

theorem formula : Expected.formula.{u} :=
  formula_conditional.{u} HSerreCoBasis.centers.{u}

end JointTopology.Homotopy.HSerreCoPush
