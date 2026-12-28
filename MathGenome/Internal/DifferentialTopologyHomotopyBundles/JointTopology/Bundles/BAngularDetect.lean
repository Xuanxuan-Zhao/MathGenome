import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAngularDetect
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObEdges
import Batteries.Tactic.OpenPrivate

/-! Detection of local cocycles by characteristic disks.

Pass to each connected component and use the relative cellular comparison
on its universal cover. The evaluation of a lifted disk is computed on a
singular representative, so the disk primitive only needs to vanish on
simplices in the rim. No orientation choices need to agree across cells.
-/
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.CellularDegrees P202.Homology.CellularDegrees
open P202.Homology.CellularDegrees.ConnectingBridge P202.Homology.CellLocalization
open JointTopology
open JointTopology.LocalSystems hiding boundary
open JointTopology.Bundles.Loop JointTopology.Bundles.Loop.Obstruction
open JointTopology.Homotopy JointTopology.Homotopy.HCover.Spec
open JointTopology.Homotopy.HCellularCover JointTopology.Homotopy.C3_7
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
open Top03Specs.LocalSingular (vertex postcompose realize straightPath initial)
open Top03.UniversalCoverDeckAction
open Path.Homotopic.Quotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
universe w
namespace JointTopology.EulerOb.Angular.Detection

abbrev F := ordinaryFunctor.{0,0,w} ℤ ℤ
abbrev pr (P : Pair.{w}) (n : ℕ) := (projection (chainFunctor ℤ ℤ) P).f n
abbrev O (P : Pair.{w}) := ordinary ℤ ℤ P
abbrev deg (P : Pair.{w}) (n : ℕ) := (ordinaryDegreeIso ℤ ℤ P n).hom

lemma rep (P : Pair.{w}) (n : ℕ) (v : (O P).X (n : ℤ)) :
    ∃ a : Chains ℤ P.space n, pr P n a = deg P n v := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ P n
  obtain ⟨a,ha⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ P n
    (e (deg P n v))
  exact ⟨a,e.injective ((h a).trans ha)⟩

lemma deg_d (P : Pair.{w}) (n : ℕ) (v : (O P).X ((n+1:ℕ) : ℤ)) :
    deg P n ((O P).d _ _ v) =
      (nonnegative ℤ ℤ P).d (n+1) n (deg P (n+1) v) := by
  have e := congrArg (fun f => f (deg P (n+1) v))
    (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ P n)
  simpa only [deg,ModuleCat.comp_apply,Iso.hom_inv_id_apply] using e

variable {X : Type w} [TopologicalSpace X] {L : integral.{0,w} X} {x : X}
  {P : Pair.{w}} {n : ℕ} {f : P.space ⟶ TopCat.of X}

def read (k : ∀ y, PathClass x (f y)) (b : Cochain (pullback f L) n) :
    Chains ℤ P.space n →ₗ[ℤ] Coeff L x :=
  Finsupp.linearCombination ℤ (fun s => lifted L (k (vertex s 0)) (b s))

lemma read_one (k : ∀ y, PathClass x (f y)) (b : Cochain (pullback f L) n)
    (s : Simplex P.space n) :
    read (P := P) k b (Finsupp.single s 1) = lifted L (k (vertex s 0)) (b s) := by
  rw [read,Finsupp.linearCombination_single,one_smul]

lemma read_zero (k : ∀ y, PathClass x (f y)) (b : Cochain (pullback f L) n)
    (hb : b ∈ vanishing P (pullback f L) n)
    (a : Chains ℤ P.space n) (ha : pr P n a = 0) :
    read (P := P) k b a = 0 := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ P n
  have hz := (h a).symm.trans ((congrArg e ha).trans e.map_zero)
  rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hin : InSubspace P n s := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (congrArg (fun u => u (⟨s,hn⟩ : Outside P n)) hz)
  rw [read,Finsupp.linearCombination_single,hb s hin]
  simp [lifted]

/-- Transport to the base fiber converts the twisted coboundary into an ordinary one. -/
lemma read_d [CWStructure X] (k : ∀ y, PathClass x (f y))
    (hk : ∀ {i j} (p : Path i j), (k i).trans (mk (p.map f.hom.continuous)) = k j)
    (b : Cochain (pullback f L) n) (s : Simplex P.space (n+1)) :
    read (P := P) k (coboundary (pullback f L) n b) (Finsupp.single s 1) =
      read (P := P) k b (P202Specs.SingularChains.boundary ℤ ℤ P.space n (Finsupp.single s 1)) := by
  rw [read_one,Compare.coboundary_eval,P202.SingularChains.boundary_single]
  unfold lifted
  simp only [map_sum,map_zsmul,read_one]
  apply Finset.sum_congr rfl
  intro i _
  let p := (straightPath (initial (Opposite.op (SimplexCategory.mk (n+1))))
    (faceInclusion i (.single 0))).map (simplexEquiv P.space (n+1) s).continuous
  erw [← hk p,Difference.back_trans (L := L)]
  rfl


lemma single_ext {I V : Type*} [AddCommGroup V] [Module ℤ V]
    (g h : (I →₀ ℤ) →ₗ[ℤ] V)
    (e : ∀ s, g (Finsupp.single s 1) = h (Finsupp.single s 1)) : g = h := by
  apply Finsupp.lhom_ext
  intro s m
  have h1 := g.map_smul m (Finsupp.single s 1)
  rw [e] at h1
  exact (by simpa only [Finsupp.smul_single_one] using h1.trans (h.map_smul m (Finsupp.single s 1)).symm)

lemma pr_single (P : Pair.{w}) (n : ℕ) (s : Simplex P.space n) :
    deg P n (relativeSimplexChain ℤ ℤ P n s 1) = pr P n (Finsupp.single s 1) := by
  rw [deg,relativeSimplexChain,← ModuleCat.comp_apply,
    P202.RelativeSingularChains.ordinary_degree,ModuleCat.comp_apply,simplexChainZ]
  erw [Iso.inv_hom_id_apply]

variable [CWStructure X] [ConnectedSpace X] [CWStructure (Total x)]
  {A : Subcomplex X} {B : Lifted A x} (W : Model B L)

def down (g : P ⟶ total B.sub) : P.space ⟶ TopCat.of X :=
  g.map ≫ TopCat.ofHom ⟨π x,Obstruction.Comparison.continuous_π x⟩

lemma routes (g : P ⟶ total B.sub) :
    ∃ k : ∀ y, PathClass x (down (B := B) g y),
      (∀ y, (pathPoint (k y)).val = g.map y) ∧
      ∀ {i j} (p : Path i j), (k i).trans (mk (p.map (down (B := B) g).hom.continuous)) = k j := by
  choose k h using fun y => (pathClassBijective x (down (B := B) g y)).surjective ⟨g.map y,rfl⟩
  have e (y) := congrArg Subtype.val (h y)
  refine ⟨k,e,?_⟩
  intro i j p
  apply (pathClassBijective x _).injective
  apply Subtype.ext
  exact (Obstruction.Comparison.point_end (x := x) (y := g.map i) (k i) (e i)
    (p.map g.map.hom.continuous) (Obstruction.Comparison.continuous_π x)).trans (e j).symm

def ev (n : ℕ) (v : W.co.X n) : (O (total B.sub)).X (n : ℤ) →ₗ[ℤ] Coeff L x :=
  (Natural.readS W n v).val.comp (deg (total B.sub) n).hom

lemma ev_zero (v : W.co.X n) (hv : W.co.d n (n+1) v = 0)
    (y : (O (total B.sub)).X ((n+1:ℕ) : ℤ)) :
    ev W n v ((O (total B.sub)).d _ _ y) = 0 := by
  change (Natural.readS W n v).val (deg _ n _) = _
  rw [deg_d]
  exact (Natural.readS_d W (n+1) n v _).symm.trans (by rw [hv,map_zero]; rfl)

/-- Every relative disk cycle pairs trivially with a relatively exact restriction. -/
lemma ev_disk (g : P ⟶ total B.sub) (v : W.co.X (n+1))
    (b : Cochain (pullback (down (B := B) g) L) n)
    (hb : b ∈ vanishing P _ n)
    (he : coboundary _ n b =
      pull (down (B := B) g) (K := L) (𝟙 _) (n+1) (W.z _ v).val)
    (t : (O P).cycles ((n+1:ℕ) : ℤ)) :
    ev W (n+1) v ((relativeMap F g).f _ ((O P).iCycles _ t)) = 0 := by
  let f := down (B := B) g
  obtain ⟨k,hk,hp⟩ := routes (B := B) g
  let m := (relativeMap F g).f ((n+1:ℕ) : ℤ)
  let d := ordinaryDegreeIso ℤ ℤ P (n+1)
  let l := (((ev W (n+1) v).comp m.hom).comp d.inv.hom).comp (pr P (n+1)).hom
  have eq : l = (read (P := P) k b).comp (P202Specs.SingularChains.boundary ℤ ℤ P.space n) := by
    apply single_ext
    intro s
    simp only [LinearMap.comp_apply]
    refine Eq.trans ?_ (read_d k hp b s)
    rw [he,read_one]
    let r : HSingLocalCover.Lift (P := total A) x (postcompose f s) :=
      ⟨postcompose g.map s,fun _ => rfl⟩
    change ev W (n+1) v (m (d.inv (pr P (n+1) (Finsupp.single s 1)))) = _
    rw [← pr_single]
    change ev W _ v (m (d.inv (d.hom _))) = _
    rw [Iso.hom_inv_id_apply]
    unfold m F
    rw [relativeSimplexChain_map]
    change (Natural.readS W _ v).val (deg _ (n+1) _) = _
    rw [pr_single]
    refine (Natural.readS_apply W _ v (Finsupp.single r.val 1)).trans ?_
    exact W.R.eval _ _ r (k (vertex s 0)) (hk _) _
  obtain ⟨a,ha⟩ := rep P (n+1) ((O P).iCycles _ t)
  have h : l a = ev W (n+1) v (m ((O P).iCycles _ t)) := by
    change ev W _ v (m (d.inv (pr P (n+1) a))) = _
    rw [ha]
    exact congrArg (fun q => ev W _ v (m q)) (d.hom_inv_id_apply _)
  refine h.symm.trans ?_
  rw [eq,LinearMap.comp_apply]
  apply read_zero k b hb
  have e := congrArg (fun u => u a) ((projection (chainFunctor ℤ ℤ) P).comm (n+1) n)
  refine e.symm.trans ?_
  change (nonnegative ℤ ℤ P).d (n+1) n (pr P (n+1) a) = _
  rw [ha,← deg_d,← ModuleCat.comp_apply ((O P).iCycles _),iCycles_d]
  exact map_zero _


def into {j : ℕ} (D : Lifted (skeletalSubcomplex X j) x) :
    layer D.sub j ⟶ total D.sub where
  map := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  mapsTo := by
    intro a ha
    rcases ha with h | h
    · exact h
    · change a.val ∈ D.sub.carrier
      rw [D.full,skeletalSubcomplex_carrier,← D.sk]
      exact h

section
variable {j : ℕ} {D : Lifted (skeletalSubcomplex X j) x} (U : Model D L)

lemma filtered :
    ∃ z : group D.sub ℤ ℤ j ⟶ (O (layer D.sub j)).cycles (j : ℤ),
      z ≫ (O (layer D.sub j)).homologyπ (j : ℤ) = 𝟙 _ ∧
      U.p.e.hom.f j = z ≫ (O (layer D.sub j)).iCycles (j : ℤ) ≫
        (relativeMap F (into D)).f (j : ℤ) ≫ deg (total D.sub) j := by
  obtain ⟨t,ht,z,hz,h⟩ := U.p.filtered j
  refine ⟨z,h,?_⟩
  let p := P202Specs.RelativeFundamentalClass.Triple.tripleProjection
    (show (stagePair D.sub (j+1)).subspace ⊆ (layer D.sub j).subspace from fun _ hx => Or.inl hx)
  have e : toUnion D.sub (j+1) = p ≫ into D := rfl
  rw [ht]
  change t ≫ ((relativeFunctor F).map (toUnion D.sub (j+1))).f (j : ℤ) ≫ _ = _
  rw [e,Functor.map_comp,HomologicalComplex.comp_f,← Category.assoc,Category.assoc]
  have eq := congrArg (fun a => a ≫ (relativeMap F (into D)).f (j : ℤ) ≫ deg (total D.sub) j) hz
  simp only [Category.assoc] at eq ⊢
  exact eq

/-- Filtered comparison and disk evaluation agree modulo a singular boundary. -/
lemma cell_zero (v : U.co.X j) (hv : U.co.d j (j+1) v = 0)
    (i : Index D.sub j) (o : Orientation.{w} j)
    (hd : ∀ t : (O (referenceDiskPair.{w} j)).cycles (j : ℤ),
      ev U j v ((relativeMap F (diskMap D.sub j i ≫ into D)).f _
        ((O (referenceDiskPair.{w} j)).iCycles _ t)) = 0) :
    (U.h j (U.hom.hom.f j v)).val
      ((relativeHomologyFunctor ℤ ℤ (j : ℤ)).map (diskMap D.sub j i) (o 1)) = 0 := by
  obtain ⟨z,hz,hf⟩ := filtered U
  let M := O (layer D.sub j)
  let N := O (referenceDiskPair.{w} j)
  let m := relativeMap F (diskMap D.sub j i)
  let k := relativeMap F (into D)
  let c := (relativeHomologyFunctor ℤ ℤ (j : ℤ)).map (diskMap D.sub j i) (o 1)
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective (N.homologyπ (j : ℤ))).mp inferInstance (o 1)
  have e : M.homologyπ (j : ℤ) (z c - cyclesMap m (j : ℤ) t) = 0 := by
    rw [map_sub,← ModuleCat.comp_apply z,hz,← ModuleCat.comp_apply,← homologyπ_naturality,
      ModuleCat.comp_apply,ht]
    exact sub_self c
  obtain ⟨y,hy⟩ := DiskGenerator.fill (M := M) (j := ((j+1:ℕ):ℤ)) (by simp) _ e
  rw [map_sub,← ModuleCat.comp_apply (cyclesMap m _),cyclesMap_i,ModuleCat.comp_apply] at hy
  have h : M.iCycles _ (z c) = m.f _ (N.iCycles _ t) + M.d _ _ y := by rw [hy]; abel
  rw [Natural.compareH,hf]
  change ev U j v (k.f _ (M.iCycles _ (z c))) = _
  rw [h,map_add,← ModuleCat.comp_apply (M.d ((j+1:ℕ):ℤ) (j:ℤ)),← k.comm,ModuleCat.comp_apply,
    map_add,ev_zero U v hv,add_zero]
  have comp : relativeMap F (diskMap D.sub j i ≫ into D) = m ≫ k :=
    (relativeFunctor F).map_comp _ _
  have a := hd t
  rw [comp] at a
  exact a
end


lemma primitive (v : W.co.X (n+1)) (hv : W.co.d (n+1) (n+2) v = 0)
    (he : W.hom.hom.f (n+1) v = 0) :
    ∃ t : Co L n, δ L n t = (W.z _ v).val := by
  let H := W.hom.homotopyHomInvId
  let a := H.hom (n+1) n v
  have h : W.hom.inv.f (n+1) (W.hom.hom.f (n+1) v) = W.co.d n (n+1) a + v := by
    change (W.hom.hom ≫ W.hom.inv).f (n+1) v = _
    rw [H.comm,dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
      prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
    simp [hv,a]
  rw [he,map_zero] at h
  have ha : W.co.d n (n+1) (-a) = v := by
    rw [map_neg,neg_eq_iff_add_eq_zero]
    exact h.symm
  refine ⟨(W.z n (-a)).val,?_⟩
  rw [← ha,W.dz]
  rfl

def TrivialOn (z : Co L (n+1)) (f : (referenceDiskPair.{w} (n+1)).space ⟶ TopCat.of X) : Prop :=
  ∃ b ∈ vanishing (referenceDiskPair.{w} (n+1)) (pullback f L) n,
    coboundary (pullback f L) n b = pull f (K := L) (𝟙 _) (n+1) z

def disk (c : Cell X n) : (referenceDiskPair.{w} n).space ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun y => characteristic X n c y.down,
    (characteristic X n c).continuous.comp continuous_uliftDown⟩

lemma connected (z : Co L (n+1)) (hz : δ L (n+1) z = 0)
    (hr : ∀ s : Sim X (n+1), (∀ y, realize s y ∈ skeletonLT X (n+1)) → z s = 0)
    (hd : ∀ c : Cell X (n+1), TrivialOn (L := L) z (disk c)) :
    ∃ b : Co L n, δ L n b = z := by
  let p : X := Classical.arbitrary _
  let S := skeletalSubcomplex X (n+1)
  obtain ⟨⟨T,⟨D⟩⟩,model⟩ := prove_comparison S p L
  obtain ⟨U,_⟩ := model D
  let a : RelativeCochain (total S) L (n+1) :=
    ⟨z,fun s hs => hr s fun y => by
      have h := hs y
      change realize s y ∈ (skeletalSubcomplex X (n+1)).carrier at h
      rwa [skeletalSubcomplex_carrier] at h⟩
  let v := (U.z _).symm a
  have e : U.z _ v = a := (U.z _).apply_symm_apply a
  have hv : U.co.d (n+1) (n+2) v = 0 := by
    apply (U.z _).injective
    rw [map_zero,U.dz,e]
    exact Subtype.ext hz
  suffices he : U.hom.hom.f (n+1) v = 0 by
    obtain ⟨t,ht⟩ := primitive U v hv he
    rw [e] at ht
    exact ⟨t,ht⟩
  obtain ⟨_,_,ex,make⟩ := HCellularCover.comparison D
  let o := fun j => (ex j).some
  obtain ⟨b,hb,_⟩ := make o
  apply (U.h _).injective
  rw [map_zero]
  apply Subtype.ext
  apply (b (n+1)).ext
  intro i
  rw [hb]
  apply cell_zero U v hv i (o _)
  intro t
  obtain ⟨⟨c,g⟩,rfl⟩ := (D.label (n+1)).surjective i
  let q := diskMap D.sub (n+1) (D.label _ (c,g)) ≫ into D
  have hq : down (B := D) q = disk c.val := by
    ext y
    exact D.projects (n+1) c g y.down
  have h : TrivialOn (L := L) (U.z _ v).val (down (B := D) q) := by
    rw [hq,e]
    exact hd c.val
  obtain ⟨u,hu,he⟩ := h
  exact ev_disk U q v u hu he t


end JointTopology.EulerOb.Angular.Detection

namespace JointTopology.EulerOb.Angular.Detection
attribute [local instance] Obstruction.Components.cw Obstruction.Components.conn

lemma arbitrary_base {X : Type w} [TopologicalSpace X] [CWStructure X]
    {n : ℕ} (L : integral.{0,w} X) (z : Co L (n+1)) (hz : δ L (n+1) z = 0)
    (hr : ∀ s : Sim X (n+1), (∀ y, realize s y ∈ skeletonLT X (n+1)) → z s = 0)
    (hd : ∀ c : Cell X (n+1), TrivialOn (L := L) z (disk c)) :
    ∃ b : Co L n, δ L n b = z := by
  have loc (i : Components.Part X) : ∃ b : Co (Components.coeff L i) n, δ (Components.coeff L i) n b = Components.res z i := by
    apply connected (L := Components.coeff L i)
    · rw [← Components.res_d,hz]
      rfl
    · intro s hs
      apply hr (postcompose (Components.inclusion i) s)
      intro y
      have h := hs y
      rw [Components.skeleton] at h
      exact h
    · intro c
      exact hd c.val
  choose t ht using loc
  obtain ⟨u,hu⟩ := Components.glue_co t
  refine ⟨u,?_⟩
  apply Components.res_ext
  intro i
  rw [Components.res_d,hu,ht]

/-- Descend an absolute primitive through a map with a continuous section. -/
lemma transfer {T Y : TopCat.{w}} (f : T ⟶ Y) (g : Y ⟶ T) (M : integral.{0,w} Y)
    {n : ℕ} (z : Cochain M (n+1)) (h : ∀ y, f (g y) = y)
    (a : Cochain (pullback f M) n)
    (ha : coboundary _ n a = pull f (K := M) (𝟙 _) _ z) :
    ∃ b : Cochain M n, coboundary M n b = z := by
  have e : g ≫ f = 𝟙 Y := by ext y; exact h y
  have d := ((Compare.maps (K := pullback f M) (L := pullback g (pullback f M)) g n).2
    (𝟙 _)).1.2 a
  rw [ha] at d
  have p : ∃ b : Cochain (pullback (g ≫ f) M) n,
      coboundary _ n b = pull (g ≫ f) (K := M) (𝟙 _) _ z :=
    ⟨pull g (K := pullback f M) (𝟙 _) _ a,d⟩
  rw [e] at p
  exact p

end JointTopology.EulerOb.Angular.Detection

namespace JointTopology.EulerOb.Angular
open Detection KTheoryFoundations.RelativeObstructionStages
open private subcomplex_skeleton from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

theorem detect : detectType.{w} := by
  intro Y _ _ j hj M z hz hr hd
  cases j with
  | zero => omega
  | succ n =>
    let S := skeletalSubcomplex Y (n+1+1)
    letI := subcomplexCWStructure S
    have eq : S.carrier = skeletonLT Y (n+1+1) := skeletalSubcomplex_carrier _ _
    let f : TopCat.of S ⟶ skeletalSpace Y (n+1+1) :=
      TopCat.ofHom ⟨fun x => ⟨x.val,eq.subset x.property⟩,continuous_subtype_val.subtype_mk _⟩
    let g : skeletalSpace Y (n+1+1) ⟶ TopCat.of S :=
      TopCat.ofHom ⟨fun x => ⟨x.val,eq.symm.subset x.property⟩,continuous_subtype_val.subtype_mk _⟩
    let N := pullback f M
    let a := pull f (K := M) (𝟙 N) (n+1) z
    have ha : δ N (n+1) a = 0 := by
      have d := ((Compare.maps (K := M) (L := N) f (n+1)).2 (𝟙 _)).1.2 z
      rw [hz,map_zero] at d
      exact d
    have hs (s : Sim S (n+1)) (h : ∀ y, realize s y ∈ skeletonLT S (n+1)) : a s = 0 := by
      apply hr (postcompose f s)
      intro y
      have e := h y
      rw [subcomplex_skeleton] at e
      exact e
    have hc (c : Cell S (n+1)) : TrivialOn (L := N) a (disk c) := by
      obtain ⟨b,hb,he⟩ := hd c.val
      exact ⟨b,hb.1,he⟩
    obtain ⟨u,hu⟩ := arbitrary_base N a ha hs hc
    obtain ⟨b,hb⟩ := transfer f g M z (fun _ => rfl) u hu
    have h : b ∈ vanishing ⟨skeletalSpace Y (n+1+1),∅⟩ M n :=
      fun _ ht => (ht (.single 0)).elim
    exact ⟨b,⟨h,h⟩,hb⟩

end JointTopology.EulerOb.Angular

