import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreLifts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellularCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
noncomputable section
open CategoryTheory P202.Cellular P202Specs.RelativeSingularChains
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open JointTopology.Incidence JointTopology.Incidence.Splitting
universe u
namespace JointTopology.Homotopy.HSerreLifts
open HCover.Spec HCellularCover HAttachBoundary HLayer
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open HomologicalComplex
open P202Specs.CellularChains (pairConnecting pairConnecting_eq)
open scoped unitInterval

lemma oriented (η : ChainsByDim) (hη : ∀ p, Fundamental p (η p)) (p : ℕ) :
    Represents (disk.{u} p) p (insertChain (raiseChain p (η p))) (diskClass η p) ∧
      ∃ o : Orientation.{u} p, o 1 = diskClass η p := by
  obtain ⟨z,e,hz,he⟩ := raised_primitive.{u} p _ (hη p)
  have h : Represents (disk.{u} p) p (insertChain (raiseChain p (η p))) (diskClass η p) := by
    unfold diskClass
    erw [dite_eq_left (show ∃ t, Represents (disk.{u} p) p (insertChain (raiseChain p (η p))) t from ⟨z,hz⟩)]
    exact Classical.choose_spec _
  refine ⟨h,e.symm,?_⟩
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := hz
  have eq : a = b := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((relC (disk.{u} p)).iCycles p)) (ha.trans hb.symm)
  erw [← he,e.symm_apply_apply,← ea,eq,eb]

theorem liftedBasis : Spec.liftedBasis.{u} := by
  intro η hη
  refine ⟨oriented η hη,?_⟩
  intro X _ _ _ A x _ L _ p
  choose o ho using fun n => (oriented.{u} η hη n).2
  obtain ⟨b,hb,_⟩ := (HCellularCover.comparison L).2.2.2 o
  refine ⟨b p,fun c => ?_⟩
  erw [hb,ho]
  rfl

variable {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
  {A : Subcomplex X} {x : X} [CWStructure (Total x)] (L : Lifted A x) {p : ℕ}

lemma identify (hA : A.carrier = ∅) (a : Cell X p) (f : C(Disk p,Total x))
    (hf : ∀ z, π x (f z) = characteristic X p a z) :
    ∃ c : Index L.sub p, Above L c a ∧ ∀ z, f z = characteristic (Total x) p c.val z := by
  have ha : a ∉ A.cells p := by
    intro h
    have h' : interiorMap X p a ⟨0,by simp⟩ ∈ A.carrier :=
      Set.mem_iUnion₂.mpr ⟨p,⟨a,h⟩,⟨0,by simp⟩,rfl⟩
    erw [hA] at h'
    exact h'
  let i : Index A p := ⟨a,ha⟩
  obtain ⟨g,hg,_⟩ := ((HCellCover.deckOrbit x).2 p a).2
    (characteristic (Total x) p (L.label p (i,1)).val) f (L.projects p i 1) hf
  refine ⟨_,L.projects p i g,fun z => ?_⟩
  erw [← hg,← L.deck,L.act.transport,L.translate,mul_one]

omit [ConnectedSpace X] in
lemma stageOf {z : Total x} (h : π x z ∈ skeletonLT X p) : z ∈ stage L.sub p :=
  Or.inr (by erw [L.sk]; exact h)


omit [ConnectedSpace X] in
lemma evaluate {m n : ℕ} (η : ChainsByDim) (hη : ∀ p, Fundamental p (η p))
    (D : Family (spherePair m) m n) (w : Fin n → ℤ)
    (d : Fin n → Index L.sub m) (g : S.{u} m ⟶ (CellQuotients.layer L.sub m).space)
    (rest : ∀ z : (restPair.{u} D).sub, g z.val ∈ (CellQuotients.layer L.sub m).subspace)
    (piece : ∀ i, enter D i ≫ g = (diskMap L.sub m (d i)).map)
    (a : (K.obj (S.{u} m)).cycles m)
    (r : C (restPair.{u} D).sub m) (v : C (S.{u} m) ((m : ℤ)+1))
    (ha : (K.obj (S.{u} m)).iCycles m a =
      (∑ i, w i • (K.map (enter D i)).f m (insertChain (raiseChain m (η m)))) +
      (show C (S.{u} m) m from Splitting.inc (restPair D) m r) + (K.obj (S.{u} m)).d ((m : ℤ)+1) m v) :
    homologyMap (K.map g ≫ projection K (CellQuotients.layer L.sub m)) (m : ℤ)
      ((K.obj (S.{u} m)).homologyπ m a) = ∑ i, w i • gen L η (d i) := by
  let Q := CellQuotients.layer L.sub m
  let R := restPair.{u} D
  let T := K.map g ≫ projection K Q
  let x₀ := insertChain (raiseChain.{u} m (η m))
  let y (i : Fin n) := (K.map (diskMap L.sub m (d i)).map).f m x₀
  have hy (i) : Represents Q m (y i) (gen L η (d i)) :=
    (oriented η hη m).1.push (diskMap L.sub m (d i))
  obtain ⟨b,hb,eb⟩ := weighted w y _ hy
  have hz : K.map R.inclusion ≫ T = 0 := by
    unfold T
    rw [← Category.assoc,← Functor.map_comp]
    exact Cross.vanish_map _ rest
  have hzero : T.f m (Splitting.inc R m r) = 0 :=
    congrArg (fun t => t.f (m : ℤ) r) hz
  have hi (i) : T.f m ((K.map (enter D i)).f m x₀) = proj Q m (y i) := by
    have e : K.map (enter D i) ≫ T = K.map (diskMap L.sub m (d i)).map ≫ projection K Q := by
      unfold T
      rw [← Category.assoc,← Functor.map_comp,piece]
    exact congrArg (fun t => t.f (m : ℤ) x₀) e
  let U := ordinary ℤ ℤ Q
  have eq : cyclesMap T (m : ℤ) a = b + U.toCycles ((m : ℤ)+1) m (T.f _ v) := by
    apply (ModuleCat.mono_iff_injective (U.iCycles m)).mp inferInstance
    rw [map_add,← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ha,
      map_add,map_add,hzero,add_zero,hb,← ModuleCat.comp_apply (U.toCycles _ _),toCycles_i]
    simp only [map_sum,map_zsmul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (hi i)
    · exact (CategoryTheory.congr_fun (T.comm _ _) v).symm
  change homologyMap T (m : ℤ) _ = _
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq,
    map_add,eb,← ModuleCat.comp_apply (U.toCycles _ _),toCycles_comp_homologyπ]
  exact add_zero _

open P202Specs.SingularChains (homologyFunctor)

omit [ConnectedSpace X] in
lemma computeBoundary {m : ℕ} (η : ChainsByDim) (hη : ∀ p, Fundamental p (η p))
    (c : Index L.sub (m+1)) (b : C (S.{u} m) m)
    (hb : (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m
      (insertChain (raiseChain (m+1) (η (m+1)))) = (K.map (rim m)).f m b)
    (g : S.{u} m ⟶ (CellQuotients.layer L.sub m).space)
    (ht : TopCat.Homotopy ((diskMap L.sub (m+1) c).restrict ≫ lower L.sub (m+1))
      ((rimIso m).hom ≫ g)) :
    ∃ a : (absC (S.{u} m)).cycles m, (absC (S.{u} m)).iCycles m a = b ∧
      CellChains.boundary L.sub ℤ ℤ m (gen L η c) =
        homologyMap (K.map g ≫ projection K (CellQuotients.layer L.sub m)) (m : ℤ)
          ((absC (S.{u} m)).homologyπ m a) := by
  let P := disk.{u} (m+1)
  let Q := CellQuotients.layer L.sub m
  let j := diskMap L.sub (m+1) c
  let f := K.map (rimIso.{u} m).hom
  obtain ⟨z,hz,δ⟩ := boundary_representative P m _ _ (oriented η hη (m+1)).1
  let a := cyclesMap f (m : ℤ) z
  refine ⟨a,?_,?_⟩
  · have e : f ≫ K.map (rim m) = K.map P.inclusion := by
      unfold f
      erw [← Functor.map_comp]
      rfl
    have inj : Function.Injective ((K.map (rim.{u} m)).f m) := by
      intro v w h
      obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f m)).mp (by unfold f; infer_instance) v
      obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f m)).mp (by unfold f; infer_instance) w
      have eq : Splitting.inc P m v = Splitting.inc P m w := by
        unfold Splitting.inc
        erw [← e]
        exact h
      erw [(exactAt P m).1 eq]
    apply inj
    have h₁ := CategoryTheory.congr_fun (cyclesMap_i f (m : ℤ)) z
    exact (congrArg ((K.map (rim m)).f m) h₁).trans
      ((congrArg (fun t => t.f (m : ℤ) ((absC P.sub).iCycles m z)) e).trans
        (hz.symm.trans hb))
  · let F := homologyFunctor ℤ ℤ (m : ℤ)
    have nat : (H (m+1)).map j ≫ pairConnecting ℤ ℤ _ m =
        pairConnecting ℤ ℤ P m ≫ F.map j.restrict :=
      (P202.Homology.pairConnecting_natural ℤ ℤ j m).symm
    have ed : pairConnecting ℤ ℤ P m (diskClass η (m+1)) = (absC P.sub).homologyπ m z := by
      erw [pairConnecting_eq ℤ ℤ _ _ (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)]
      exact δ
    have eh : F.map (j.restrict ≫ lower L.sub (m+1)) = F.map ((rimIso m).hom ≫ g) :=
      (JointTopology.Singular.homology ℤ ℤ ht m).1
    have ee : (H (m+1)).map j ≫ CellChains.boundary L.sub ℤ ℤ m =
        pairConnecting ℤ ℤ P m ≫ F.map (rimIso m).hom ≫ F.map g ≫ homologyMap (projection K Q) (m : ℤ) := by
      unfold CellChains.boundary
      erw [← Category.assoc,nat,Category.assoc]
      change _ ≫ F.map j.restrict ≫ F.map (lower L.sub (m+1)) ≫ _ = _
      erw [← Category.assoc (F.map j.restrict),← Functor.map_comp,eh,Functor.map_comp,Category.assoc]
    refine (CategoryTheory.congr_fun ee (diskClass η (m+1))).trans ?_
    change homologyMap (projection K Q) (m : ℤ)
      (homologyMap (K.map g) (m : ℤ) (homologyMap f (m : ℤ)
        (pairConnecting ℤ ℤ P m (diskClass η (m+1))))) = _
    rw [ed,homologyMap_comp]
    exact congrArg (fun v => homologyMap (projection K Q) (m : ℤ)
      (homologyMap (K.map g) (m : ℤ) v)) (CategoryTheory.congr_fun (homologyπ_naturality f (m : ℤ)) z)

theorem liftedBoundary : Spec.liftedBoundary.{u} := by
  intro η hη X _ _ _ A x _ L hA m n a N w hw lifts c hc
  obtain ⟨G,hg,h0⟩ := lifts (π x) (HCellCover.deckOrbit x).1
    (characteristic (Total x) (m+1) c.val) hc
  choose d hd ed using fun i => identify L hA (N.c i)
    ⟨fun z => G (N.D.param i z,1),G.continuous.comp ((N.D.param i).continuous.prodMk continuous_const)⟩
    (fun z => (hg _).trans (N.piece i z))
  refine ⟨d,fun i => ⟨hd i,?_⟩,?_⟩
  · let z := N.D.param i (origin m)
    let α := spoke (m+1) c.val (boundaryInclusion _ z)
    let β : Path (characteristic (Total x) (m+1) c.val (boundaryInclusion _ z)) (center L (d i)) :=
      ⟨⟨fun t => G (z,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,h0 z,ed i _⟩
    refine ⟨α.trans β,fun r => ?_⟩
    unfold route
    erw [Path.trans_apply,Path.trans_apply]
    split
    · exact hc _
    · exact hg _
  let Q := CellQuotients.layer L.sub m
  have mem (q) : G q ∈ stage L.sub (m+1) := stageOf L (by erw [hg]; exact N.stays _)
  let g : S.{u} m ⟶ Q.space := TopCat.ofHom ⟨fun z => ⟨G (z.down,1),mem _⟩,
    (G.continuous.comp (continuous_uliftDown.prodMk continuous_const)).subtype_mk _⟩
  let ht : TopCat.Homotopy ((diskMap L.sub (m+1) c).restrict ≫ lower L.sub (m+1))
      ((rimIso m).hom ≫ g) :=
    { toFun := fun q => ⟨G (((rimIso m).hom q.2).down,q.1),mem _⟩
      continuous_toFun := (G.continuous.comp ((continuous_uliftDown.comp
        ((rimIso m).hom.hom.continuous.comp continuous_snd)).prodMk continuous_fst)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (h0 (((rimIso m).hom z).down))
      map_one_left := fun _ => rfl }
  obtain ⟨_,b,r,v,hb,hs⟩ := hw
  obtain ⟨t,et,e⟩ := computeBoundary L η hη c b hb g ht
  refine e.trans (evaluate L η hη N.D w d g ?_ ?_ t r v (et.trans hs))
  · intro z
    change G (z.val.down,1) ∈ stage L.sub m
    exact stageOf L (by erw [hg]; exact N.rest _ z.property)
  · intro i
    apply TopCat.ext
    intro z
    exact Subtype.ext (ed i z.down)

theorem liftedPush : Spec.liftedPush.{u} := by
  intro η _ X Y _ _ _ _ _ _ A B x y _ _ L M _ hB b l h hl p a D c hc
  let f := l.map.comp (characteristic (Total x) p c.val)
  have hf (z : Disk p) : π y (f z) = b.map (characteristic X p a z) :=
    (hl _).trans (congrArg b.map (hc z))
  have hp := (HCellCover.deckOrbit y).1
  obtain ⟨G,⟨hg,h0⟩,_⟩ := HCover.homotopyLifting (Total y) Y (↥(Disk p)) (π y) hp
    D.G f (fun z => (hf z).trans (D.start z).symm)
  have fixed (z : Disk p) (hz : ‖z.val‖ = 1) (r : I) : G (z,r) = f z := by
    let γ : C(I,Total y) := ⟨fun t => G (z,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact (P202.Topology.constantLift (Total y) Y (π y) hp _ γ
      (fun t => (hg (z,t)).trans (D.fixed z hz t)) r).trans (h0 z)
  choose d hd ed using fun i => identify M hB (D.c i)
    ⟨fun z => G (D.D.param i z,1),G.continuous.comp ((D.D.param i).continuous.prodMk continuous_const)⟩
    (fun z => (hg _).trans (D.piece i z))
  refine ⟨d,fun i => ⟨hd i,?_⟩,?_⟩
  · let z := D.D.param i (origin p)
    let α := (spoke p c.val z).map l.map.continuous
    let β : Path (f z) (center M (d i)) := ⟨⟨fun t => G (z,t),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩,h0 z,ed i _⟩
    refine ⟨α.trans β,fun r => ?_⟩
    unfold HLayerMap.route
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact hf _
    · exact hg _
  let Q := CellQuotients.layer M.sub p
  let F : disk.{u} p ⟶ Q := diskMap L.sub p c ≫ CellChains.onLayer L.sub M.sub l h p
  let R := restPair.{u} D.D
  let g : (disk.{u} p).space → I → Q.space :=
    fun z t => ⟨G (z.down,t),stageOf M (by rw [hg]; exact D.stage _)⟩
  let last : R ⟶ Q :=
    ⟨TopCat.ofHom ⟨fun z => g z 1,(G.continuous.comp
      (continuous_uliftDown.prodMk continuous_const)).subtype_mk _⟩,
      fun z hz => stageOf M (z := G (z.down,1)) (by rw [hg]; exact D.rest _ hz)⟩
  obtain ⟨hi,hdisk,eq⟩ := D.orientation
  let j : disk.{u} p ⟶ R := ⟨𝟙 _,fun _ hz => hi hz⟩
  let k (i : Fin D.n) : disk.{u} p ⟶ R :=
    ⟨(enter (P := P202Specs.SpheresDisks.diskPair p) D.D i),fun z hz => hdisk i z.down hz⟩
  let Ht : P202Specs.PrismHomotopy.PairHomotopy F (j ≫ last) :=
    { homotopy := {
        toFun := fun q => g q.2 q.1
        continuous_toFun := (G.continuous.comp
          ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
        map_zero_left := fun z => Subtype.ext (h0 z.down)
        map_one_left := fun _ => rfl }
      preserves := fun t z => by
        have e : g z.val t = F.map z.val := Subtype.ext (fixed _ z.property t)
        change g z.val t ∈ Q.subspace
        rw [e]
        exact F.mapsTo z.property }
  have ek (i) : k i ≫ last = diskMap M.sub p (d i) := by
    apply PairMap.ext
    apply TopCat.ext
    intro z
    exact Subtype.ext (ed i z.down)
  have e := eq (diskClass η p)
  change (H p).map j (diskClass η p) =
    ∑ i, D.sign i • (H p).map (k i) (diskClass η p) at e
  change (H p).map (CellChains.onLayer L.sub M.sub l h p)
    ((H p).map (diskMap L.sub p c) (diskClass η p)) = _
  rw [← ModuleCat.comp_apply,← Functor.map_comp]
  change (H p).map F _ = _
  rw [(JointTopology.Singular.relativeHomology ℤ ℤ Ht p).1,Functor.map_comp,
    ModuleCat.comp_apply,e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,← ModuleCat.comp_apply,← Functor.map_comp,ek]
  rfl
end JointTopology.Homotopy.HSerreLifts
