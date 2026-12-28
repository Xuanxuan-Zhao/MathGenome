import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoBasis
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology SubgroupCover
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open JointTopology.CellQuotients
namespace JointTopology.Homotopy.HSerreCoBoundary
open HCover.Spec HCellularCover HSerreCoBasis HAttachBoundary
open Incidence Incidence.Splitting HLayer C4_2.Spec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
  {x y z : X}

lemma follow (a : PathClass x y) (r : Path y z) (l : C(unitInterval, Total x))
    (h : ∀ t, π x (l t) = r t) (e : l 0 = mkClass ⊥ a) :
    l 1 = mkClass ⊥ (a.trans (.mk r)) := by
  obtain ⟨hl,hc,hs⟩ := HCellCover.localConditions X
  obtain ⟨p,rfl⟩ := Quotient.exists_rep a
  have pref := P202.Topology.SubgroupCoverConstruction.prefixLift X hs x
  obtain ⟨hp,h0,h1,hp'⟩ := pref y ⊥ p
  let f : Path (basepoint (b := x) ⊥) (l 0) := ⟨⟨_,hp⟩,h0,h1.trans e.symm⟩
  let g : Path (l 0) (l 1) := ⟨l,rfl,rfl⟩
  obtain ⟨ht,ht0,ht1,ht'⟩ := pref z ⊥ (p.trans r)
  have eq := (P202.Topology.covering_to_library (HCellCover.deckOrbit x).1).eq_of_comp_eq
    (f.trans g).continuous ht (by
      funext t
      change π x ((f.trans g) t) = _
      rw [Function.comp_apply,ht',Path.trans_apply,Path.trans_apply]
      split
      · exact hp' _
      · exact h _) 0 ((f.trans g).source.trans ht0.symm)
  exact (f.trans g).target.symm.trans ((congrFun eq 1).trans ht1)

omit [ConnectedSpace X] in
lemma outside {A : Subcomplex X} (ha : A.carrier = ∅) (m : ℕ) (c : Cell X m) :
    c ∉ A.cells m := by
  intro h
  let z : OpenDisk m := ⟨0,by simp⟩
  have hm : interiorMap X m c z ∈ A.carrier :=
    Set.mem_iUnion₂.mpr ⟨m,⟨c,h⟩,z,rfl⟩
  rw [ha] at hm
  exact hm


variable {A : Subcomplex X} [CWStructure (Total x)] {p n : ℕ}
  (D : Lifted A x) (c : Index A (p+1)) (g : Pi1 X x)
  (N : Normalization c.val n)

def attach : S.{u} p ⟶ (CellQuotients.layer D.sub p).space :=
  (rimIso p).inv ≫ (CellQuotients.diskMap D.sub _ (D.label _ (c,g))).restrict ≫
    CellChains.lower D.sub (p+1)

lemma geometry (centers : HSerreCoBasis.Expected.centers.{u})
    (ha : A.carrier = ∅) (hl : Lifts N) :
    ∃ (k : Fin n → Pi1 X x) (f : S.{u} p ⟶ (CellQuotients.layer D.sub p).space),
      Nonempty (TopCat.Homotopy (attach D c g) f) ∧
      (∀ z : (restPair.{u} N.D).sub, f z.val ∈ (CellQuotients.layer D.sub p).subspace) ∧
      (∀ i, centerPath D p ⟨N.c i,outside ha _ _⟩ (k i) =
        (centerPath D (p+1) c g).trans (.mk (route N i))) ∧
      ∀ i, enter N.D i ≫ f =
        (CellQuotients.diskMap D.sub p (D.label p (⟨N.c i,outside ha _ _⟩,k i))).map := by
  let j := D.label _ (c,g)
  let F := characteristic (Total x) (p+1) j.val
  have hp := (HCellCover.deckOrbit x).1
  obtain ⟨H,hH,h0⟩ := hl (π x) hp F (D.projects _ c g)
  have mem (z : Sphere (p+1) × unitInterval) : H z ∈ stage D.sub (p+1) := by
    right
    rw [D.sk,Set.mem_preimage,hH]
    exact N.stays z
  let f : S.{u} p ⟶ (CellQuotients.layer D.sub p).space :=
    TopCat.ofHom ⟨fun z => ⟨H (z.down,1),mem _⟩,
      (H.continuous.comp (continuous_uliftDown.prodMk continuous_const)).subtype_mk _⟩
  have piece (i : Fin n) :
      ∃ k : Pi1 X x, centerPath D p ⟨N.c i,outside ha _ _⟩ k =
        (centerPath D (p+1) c g).trans (.mk (route N i)) ∧
        enter N.D i ≫ f =
          (CellQuotients.diskMap D.sub p (D.label p (⟨N.c i,outside ha _ _⟩,k))).map := by
    let d : Index A p := ⟨N.c i,outside ha _ _⟩
    let l : C(Disk p,Total x) := ⟨fun z => H (N.D.param i z,1),
      H.continuous.comp ((N.D.param i).continuous.prodMk continuous_const)⟩
    have projl (z) : π x (l z) = characteristic X p d.val z :=
      (hH _).trans (N.piece i z)
    obtain ⟨j',⟨hj,he⟩,_⟩ := (centers D p d).2.2 (l (origin p)) (projl _)
    obtain ⟨⟨d',k⟩,rfl⟩ := (D.label p).surjective j'
    rw [Equiv.symm_apply_apply] at hj
    change d' = d at hj
    subst d'
    refine ⟨k,?_,?_⟩
    · let y := N.D.param i (origin p)
      let z := boundaryInclusion _ y
      let r : Path (characteristic X _ c.val z) (center p d.val) :=
        ⟨⟨fun t => N.G (y,t), N.G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
          N.start y,N.piece i _⟩
      let a := centerPath D (p+1) c g
      have hs : F z = mkClass ⊥ (a.trans (.mk (spoke _ c.val z))) := by
        let s := spoke (p+1) j.val z
        exact s.target.symm.trans (follow a (spoke _ c.val z) s.toContinuousMap
          (fun t => D.projects _ c g _) (s.source.trans ((centers D _ c).1 g).symm))
      have ht := follow (a.trans (.mk (spoke _ c.val z))) r
        ⟨fun t => H (y,t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hH _) ((h0 y).trans hs)
      apply HCover.class_injective
      rw [(centers D p d).1,he]
      exact ht.trans (congrArg (mkClass ⊥) (Path.Homotopic.Quotient.trans_assoc _ _ _))
    · have el := (HCellCover.diskLift (P202.Topology.covering_to_library hp) p d.val
        (origin p) (l (origin p)) (projl _)).unique
        (show (∀ z, π x (l z) = characteristic X p d.val z) ∧ l (origin p) = l (origin p)
          from ⟨projl,rfl⟩)
        (show (∀ z, π x (characteristic _ p (D.label p (d,k)).val z) =
          characteristic X p d.val z) ∧ _ from ⟨D.projects _ d k,he⟩)
      ext z
      apply Subtype.ext
      exact congrArg (fun t : C(Disk p,Total x) => t z.down) el
  choose k hk using piece
  refine ⟨k,f,⟨?_⟩,?_,fun i => (hk i).1,fun i => (hk i).2⟩
  · exact {
      toFun := fun t => ⟨H (t.2.down,t.1),mem _⟩
      continuous_toFun := (H.continuous.comp
        ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (h0 z.down)
      map_one_left := fun _ => rfl }
  · intro z
    change H (z.val.down,1) ∈ stage D.sub p
    right
    rw [D.sk,Set.mem_preimage,hH]
    exact N.rest _ z.property

abbrev ordinaryH (p : ℕ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℤ ℤ (p : ℤ)

omit [ConnectedSpace X] in
lemma attaching_class {η : Generators} (B : LiftBasis η D)
    (b : C (S.{u} p) p)
    (hb : (K.obj (bigDisk (p+1))).d ((p+1 : ℕ) : ℤ) p
      (insertChain (raiseChain (p+1) (η (p+1)))) = (K.map (rim p)).f p b) :
    ∃ a : (K.obj (S.{u} p)).cycles p, (K.obj (S p)).iCycles p a = b ∧
      CellChains.boundary D.sub ℤ ℤ p (B.b (p+1) (D.label _ (c,g))) =
      homologyMap (projection K (CellQuotients.layer D.sub p)) (p : ℤ)
        ((ordinaryH p).map (attach D c g) ((K.obj (S p)).homologyπ p a)) := by
  let P := disk.{u} (p+1)
  let e := rimIso.{u} p
  let f := CellQuotients.diskMap D.sub (p+1) (D.label _ (c,g))
  let L := CellChains.lower D.sub (p+1)
  obtain ⟨a,ha,hδ⟩ := boundary_representative P p _ _ (B.represents (p+1))
  have hinc : K.map (rim.{u} p) = K.map e.inv ≫ K.map P.inclusion := by
    rw [← K.map_comp]
    rfl
  have hx : (K.obj P.sub).iCycles p a = (K.map e.inv).f p b := by
    apply (exactAt P _).1
    rw [hinc, comp_f,ModuleCat.comp_apply] at hb
    exact ha.symm.trans hb
  refine ⟨cyclesMap (K.map e.hom) (p : ℤ) a,?_,?_⟩
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,hx,
      ← ModuleCat.comp_apply,← comp_f,← K.map_comp,e.inv_hom_id,K.map_id]
    rfl
  · have hd : pairConnecting ℤ ℤ P p (B.o (p+1) 1) = (K.obj P.sub).homologyπ p a := by
      rw [pairConnecting_eq ℤ ℤ P p (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)]
      exact hδ
    rw [B.disk_eq,CellChains.boundary,ModuleCat.comp_apply,ModuleCat.comp_apply]
    have hn := CategoryTheory.congr_fun (P202.Homology.pairConnecting_natural ℤ ℤ f p)
      (B.o (p+1) 1)
    change (ordinaryH p).map f.restrict (pairConnecting ℤ ℤ P p (B.o (p+1) 1)) =
      pairConnecting ℤ ℤ _ p ((relativeHomologyFunctor ℤ ℤ ((p+1 : ℕ) : ℤ)).map f
        (B.o (p+1) 1)) at hn
    rw [← hn,hd,← ModuleCat.comp_apply (cyclesMap _ _),← homologyπ_naturality,
      ModuleCat.comp_apply]
    have he : e.hom ≫ attach D c g = f.restrict ≫ L := by
      change e.hom ≫ e.inv ≫ f.restrict ≫ L = _
      rw [Iso.hom_inv_id_assoc]
    change homologyMap (projection K (CellQuotients.layer D.sub p)) (p : ℤ) ((ordinaryH p).map L ((ordinaryH p).map f.restrict _)) =
      homologyMap (projection K (CellQuotients.layer D.sub p)) (p : ℤ) ((ordinaryH p).map (attach D c g) ((ordinaryH p).map e.hom _))
    rw [← ModuleCat.comp_apply ((ordinaryH p).map e.hom),← Functor.map_comp,he,
      Functor.map_comp,ModuleCat.comp_apply]
    rfl

lemma sum_class {Q : Pair.{u}} {m : ℤ}
    (R : Pair.{u}) (f : R.space ⟶ Q.space)
    (hf : ∀ z : R.sub, f z.val ∈ Q.subspace)
    (a : (K.obj R.space).cycles m) (t : C R.space m)
    (r : C R.sub m) (v : C R.space (m+1))
    (ha : (K.obj R.space).iCycles m a = t + inc R m r + (K.obj R.space).d (m+1) m v)
    (z : relativeHomology ℤ ℤ Q m) (hz : Represents Q m ((K.map f).f m t) z) :
    homologyMap (projection K Q) m (homologyMap (K.map f) m
      ((K.obj R.space).homologyπ m a)) = z := by
  let F := K.map f ≫ projection K Q
  let T := ordinary ℤ ℤ Q
  have h0 : K.map R.inclusion ≫ F = 0 := by
    unfold F
    rw [← Category.assoc,← K.map_comp]
    exact Cross.vanish_map _ hf
  have hr : F.f m (inc R m r) = 0 := by
    exact congrArg (fun l => l.f m r) h0
  obtain ⟨b,hb,rfl⟩ := hz
  have he : cyclesMap F m a = b + T.toCycles (m+1) m (F.f (m+1) v) := by
    apply (ModuleCat.mono_iff_injective (T.iCycles m)).mp inferInstance
    rw [map_add,← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ha,map_add,
      map_add,hr,add_zero,← ModuleCat.comp_apply (T.toCycles _ _),toCycles_i]
    exact congrArg (fun u => F.f m t + u) (CategoryTheory.congr_fun (F.comm (m+1) m).symm v)
      |>.trans (congrArg (fun u => u + T.d (m+1) m (F.f (m+1) v)) hb.symm)
  rw [← ModuleCat.comp_apply (homologyMap _ _),← homologyMap_comp]
  change homologyMap F m _ = _
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,he,map_add,
    ← ModuleCat.comp_apply (T.toCycles _ _),toCycles_comp_homologyπ]
  exact add_zero _

theorem formula_conditional : HSerreCoBasis.Expected.centers.{u} → Expected.formula.{u} := by
  intro centers X _ _ _ A x _ η D B ha p c g n N w hs hl
  obtain ⟨k,f,⟨H⟩,hr,hk,he⟩ := geometry D c g N centers ha hl
  refine ⟨fun i => outside ha _ _,k,hk,?_⟩
  obtain ⟨_,b,r,v,hb,hb'⟩ := hs
  obtain ⟨a,ea,ba⟩ := attaching_class D c g B b hb
  rw [ba,(P202.PrismHomotopy.homology ℤ ℤ H (p : ℤ)).1]
  let d (i) := D.label p (⟨N.c i,outside ha _ _⟩,k i)
  let y := insertChain (raiseChain.{u} p (η p))
  let t : C (S.{u} p) p := ∑ i, w i • (K.map (enter N.D i)).f p y
  refine sum_class (Q := CellQuotients.layer D.sub p) (restPair N.D) f hr a t r v
    (ea.trans hb') _ ?_
  unfold t
  rw [map_sum]
  simp only [map_zsmul]
  apply weighted
  intro i
  have eq : K.map (enter N.D i) ≫ K.map f = K.map (CellQuotients.diskMap D.sub p (d i)).map := by
    rw [← K.map_comp,he]
  have e := congrArg (fun l => l.f (p : ℤ) y) eq
  change Represents _ _ (((K.map (enter N.D i) ≫ K.map f).f (p : ℤ)) y) _
  rw [e]
  rw [B.disk_eq]
  exact (B.represents p).push (CellQuotients.diskMap D.sub p (d i))

theorem formula : Expected.formula.{u} :=
  formula_conditional.{u} HSerreCoBasis.centers.{u}

end JointTopology.Homotopy.HSerreCoBoundary
