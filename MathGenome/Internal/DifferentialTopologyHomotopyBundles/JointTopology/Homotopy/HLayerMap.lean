import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayerMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open JointTopology.Incidence
universe u
namespace JointTopology.Homotopy.HLayerMap
open HLayer HCG HReplacements.Spec C4_2.Spec
set_option maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false
open HReplacements (continuous_pathSource continuous_pathProj continuous_forgetK)
set_option backward.defeqAttrib.useBackward true

theorem induced : Spec.induced.{u} := by
  intro E B T Y _ _ _ _ s t e b h
  let x : ∀ z : mappingPath s, hofib s (pathProj s z) := fun z => forgetK.symm ⟨z,rfl⟩
  let w : ∀ z : mappingPath s, Path (t (e (pathSource s z))) (b (pathProj s z)) :=
    fun z => ((track s (x z)).map b.continuous).cast (h _) rfl
  have hw : C4_2.Joint w :=
    b.continuous.comp (C4_2.jointTrack s x continuous_id)
  refine ⟨⟨_,C4_2.continuousPack t (e.continuous.comp (continuous_pathSource s)) hw⟩,
    fun z => (forgetK (pack t _ (w z))).property,fun z => ⟨rfl,fun _ => rfl⟩⟩

theorem appendTrack : Spec.appendTrack.{u} := by
  intro E B T Y _ _ _ _ s t b c F h w hw
  let x : ∀ z : mappingPath s, hofib t (b (pathProj s z)) := fun z => forgetK.symm ⟨F z,h z⟩
  have hw' : C4_2.Joint (fun z => w (pathProj s z)) :=
    hw.comp (((continuous_pathProj s).comp continuous_fst).prodMk continuous_snd)
  exact ⟨⟨_,C4_2.continuousMove t x F.continuous hw'⟩,
    fun z => (forgetK (move t (w (pathProj s z)) (x z))).property, fun _ => rfl⟩

variable {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace T] [TopologicalSpace Y] [CWStructure B] [CWStructure Y]
  {s : C(E,B)} {t : C(T,Y)} {b : C(B,Y)} {p : ℕ} {a : Cell B p}

def fiberMap {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (d : Disks b p a) (i : Fin d.n) : fiber s p a ⟶ fiber t p (d.c i) :=
  let x : fiber s p a → hofib t (b (characteristic B p a (origin p))) :=
    fun z => forgetK.symm ⟨F (forgetK z).val,(h _).trans (congrArg b (forgetK z).property)⟩
  TopCat.ofHom ⟨fun z => move t (route d i) (x z), by
    apply C4_2.continuousFiber
    exact C4_2.continuousMove t x
      (F.continuous.comp (continuous_subtype_val.comp continuous_forgetK))
      (g := fun _ => route d i) ((route d i).continuous.comp continuous_snd)⟩

open P202.Homology.CellLocalization Set

lemma signs {n : ℕ} (D : Family (diskPair p) p n) (hp : 1 ≤ p) :
    ∃ s : Fin n → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      Oriented.{u} D s (LinearEquiv.refl ℤ _) := by
  let A := Raise.equiv.{u} (diskPair p) p
  obtain ⟨s,hs,⟨o,ho⟩,_⟩ := sourceSigns.{u,u} p hp _ (.inr rfl) n D
  obtain ⟨r⟩ := Family.rank_disk p
  obtain ⟨k,hk,eq0⟩ := Family.sign_change r ((A.trans o).trans A.symm) (LinearEquiv.refl ℤ _)
  have eq (z : (H p).obj (upPair.{u} (diskPair p))) : o z = k • z := by
    apply A.symm.injective
    simpa using! eq0 (A.symm z)
  obtain ⟨hf,ha,H⟩ := ho
  refine ⟨fun i => s i * k,?_,hf,ha,?_⟩
  · intro i
    rcases hs i with e|e <;> rcases hk with g|g <;> simp [e,g]
  · intro z
    rw [H z,eq z]
    simp only [map_zsmul,mul_smul]
    rfl

private lemma vertex (hb : CellularAt b 0) (a : Cell B 0) :
    Nonempty (Disks b 0 a) := by
  have unique (z w : Disk 0) : z = w := by
    ext i
    exact Fin.elim0 i
  have empty (z : Disk 0) : ‖z.val‖ ≠ 1 := by
    rw [unique z (origin 0)]
    simp [origin]
  let u : OpenDisk 0 := ⟨0,by simp⟩
  let D : Family (diskPair 0) 0 1 :=
    { param := fun _ => ContinuousMap.id _
      embed := fun _ => Topology.IsEmbedding.id
      disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      inside := fun _ => disjoint_left.mpr fun {z} _ hz => empty z hz
      opened := fun _ => by
        exact isOpen_iff_mem_nhds.mpr fun z _ => Filter.mem_of_superset Filter.univ_mem (fun y _ => ⟨u,unique _ y⟩) }
  have h (z : Disk 0) := hb.2 (P202.Topology.characteristic_mem_skeletonLT 0 a z)
  obtain ⟨m,hm,c,v,hv⟩ : ∃ m, m < 1 ∧ ∃ c : Cell Y m, ∃ v : OpenDisk m,
      characteristic Y m c (interiorInclusion m v) = b (characteristic B 0 a (origin 0)) := by
    obtain ⟨m,hm,c,v,hv⟩ := (show ∃ m, ∃ _ : m < 1, ∃ c : Cell Y m, ∃ v, interiorMap Y m c v = b (characteristic B 0 a (origin 0)) by simpa only [skeletonLT,mem_iUnion,openCell,mem_range] using h (origin 0))
    exact ⟨m,hm,c,v,hv⟩
  have : m = 0 := by omega
  subst m
  refine ⟨⟨⟨fun q => b (characteristic B 0 a q.1),
    b.continuous.comp ((characteristic B 0 a).continuous.comp continuous_fst)⟩,
    fun q => h _,fun _ => rfl,fun _ _ _ => rfl,1,D,fun _ => c,?_,?_,
    fun _ => 1,fun _ => Or.inl rfl,?_⟩⟩
  · intro z hz
    exact (hz (mem_iUnion.mpr ⟨0,u,unique _ z⟩)).elim
  · intro i z
    change b (characteristic B 0 a (D.param i z)) = characteristic Y 0 c z
    rw [unique (D.param i z) (origin 0),← hv,unique (interiorInclusion 0 v) z]
  · refine ⟨fun _ h => D.sub h,D.bd,?_⟩
    intro z
    rw [Fin.sum_univ_one, one_smul]
    rfl

theorem incidences : Spec.incidences.{u} := by
  intro B Y _ _ _ _ b p hb a
  by_cases hp : p = 0
  · subst p
    exact vertex hb a
  let S := skeletalSubcomplex Y (p+1)
  obtain ⟨inst,e,he⟩ := JointTopology.CWTopology.induced S
  let L := skeletalSubcomplex S p
  have mem (x : S) : x ∈ L.carrier ↔ x.val ∈ skeletonLT Y p := by
    rw [show L.carrier = _ from skeletalSubcomplex_carrier S p]
    simp only [skeletonLT,mem_iUnion,openCell,mem_range]
    constructor
    · rintro ⟨m,hm,c,z,hz⟩
      obtain ⟨c,rfl⟩ := (e m).surjective c
      exact ⟨m,hm,c.val,z,(he m c _).symm.trans (congrArg Subtype.val hz)⟩
    · rintro ⟨m,hm,c,z,hz⟩
      let d : S.cells m := ⟨c,show m < p+1 by omega⟩
      exact ⟨m,hm,e m d,z,Subtype.ext ((he m d _).trans hz)⟩
  have dim (k : ℕ) (c : Cell S k) (hc : c ∉ L.cells k) : k = p := by
    have hk : k < p+1 := ((e k).symm c).property
    change ¬ k < p at hc
    omega
  have lands (z : Disk p) : b (characteristic B p a z) ∈ S.carrier := by
    rw [skeletalSubcomplex_carrier]
    exact hb.2 (P202.Topology.characteristic_mem_skeletonLT p a z)
  let f : C((diskPair p).space,S) :=
    ⟨fun z => ⟨_,lands z⟩,by apply Continuous.subtype_mk; exact b.continuous.comp (characteristic B p a).continuous⟩
  have hf : MapsTo f (diskPair p).subspace L.carrier := by
    intro z hz
    apply (mem _).mpr
    have hv : z.val ∈ Sphere p := by rw [Metric.mem_sphere,dist_zero_right]; exact hz
    exact hb.1 (CWStructure.boundary_lands p a (mem_univ (⟨z.val,hv⟩ : Sphere p)))
  obtain ⟨G,n,D,c,h0,hfix,hr,hc⟩ :=
    normalization p (by omega) S L dim _ (.inr rfl) f hf
  obtain ⟨s,hs,ho⟩ := signs.{u} D (by omega)
  refine ⟨⟨⟨fun q => (G q).val, continuous_subtype_val.comp G.continuous⟩,?_,
    fun z => congrArg Subtype.val (h0 z),fun z hz r => congrArg Subtype.val (hfix z hz r),
    n,D,fun i => ((e p).symm (c i)).val,fun z hz => (mem _).mp (hr z hz),?_,s,hs,ho⟩⟩
  · intro q
    rw [← skeletalSubcomplex_carrier]
    exact (G q).property
  · intro i z
    exact (congrArg Subtype.val ((hc i).2 z)).trans (by
      simpa only [Equiv.apply_symm_apply] using he p ((e p).symm (c i)) z)

open scoped unitInterval

omit [CWStructure Y] in
/-- Extending the image paths along a deformation, with exact control of
the endpoint map at both ends of the deformation. -/
lemma liftTrack {A : Type u} [TopologicalSpace A] [CompactlyGeneratedSpace A]
    (t : C(T,Y)) (f : C(A,mappingPath t)) {v : A → Y}
    (w : ∀ x, Path (pathProj t (f x)) (v x)) (hw : C4_2.Joint w) :
    ∃ L : C(A × I,mappingPath t), (∀ x, L (x,0) = f x) ∧
      (∀ x r, pathProj t (L (x,r)) = w x r) ∧
      ∀ x, L (x,1) = (forgetK (move t (w x) (forgetK.symm ⟨f x,rfl⟩))).val := by
  let old : C(A,HCG.Spec.pathSpace Y) :=
    ⟨fun x => (forgetK (f x)).val.2,
      (continuous_subtype_val.comp (continuous_forgetK.comp f.continuous)).snd⟩
  obtain ⟨P,h0,rule⟩ := HCGMaps.append old ⟨_,hw⟩ (fun x => (w x).source.symm)
  let := HCGMaps.generatedProduct A I
  have start (q : A × I) : forgetK (P q) 0 = t (pathSource t (f q.1)) :=
    ((rule q.1 q.2 0).1 0 (by simp)).trans (forgetK (f q.1)).property
  let L : C(A × I,mappingPath t) :=
    ⟨fun q => forgetK.symm ⟨(pathSource t (f q.1),P q),start q⟩,
      HReplacements.continuous_toK (Continuous.subtype_mk
        (((continuous_pathSource t).comp (f.continuous.comp continuous_fst)).prodMk P.continuous) _)⟩
  refine ⟨L,fun x => forgetK.injective (Subtype.ext (Prod.ext rfl (h0 x))),
    fun x r => (rule x r 1).2 r (by simp),?_⟩
  intro x
  apply forgetK.injective
  apply Subtype.ext
  refine Prod.ext rfl (forgetK.injective (ContinuousMap.ext ?_))
  intro r
  change forgetK (P (x,1)) r =
    ((track t (forgetK.symm ⟨f x,rfl⟩ : hofib t (pathProj t (f x)))).trans (w x)) r
  rw [Path.trans_apply]
  split
  · exact (rule x 1 r).1 _ (by norm_num)
  · exact (rule x 1 r).2 _ (by norm_num)

open P202Specs.PrismHomotopy

def restProduct (d : Disks b p a) (X : TopCat.{u}) : Pair.{u} :=
  ⟨(diskProduct p X).space,{x | x.1.down ∈ d.D.rest}⟩

def enlarge (d : Disks b p a) (X : TopCat.{u}) :
    diskProduct p X ⟶ restProduct d X := ⟨𝟙 _,fun _ h => d.D.sub h⟩

def normalizationPath (d : Disks b p a) (z : Disk p) :
    Path (b (characteristic B p a z)) (d.G (z,1)) :=
  ⟨⟨fun r => d.G (z,r), d.G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    d.start z,rfl⟩

lemma normalize (d : Disks b p a) (hb : CellularAt b p)
    {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    {g : diskProduct p (fiber s p a) ⟶ layer s p} (hg : TransportFormula s p a g) :
    ∃ N : restProduct d (fiber s p a) ⟶ layer t p,
      Nonempty (PairHomotopy (g ≫ onLayer s t b p F h hb) (enlarge d _ ≫ N)) ∧
      ∀ z x, (N.map (z,x)).val = (forgetK (move t (normalizationPath d z.down)
        (forgetK.symm ⟨F (forgetK (move s (spoke p a z.down) x)).val,
          (h _).trans (congrArg b (forgetK (move s (spoke p a z.down) x)).property)⟩))).val := by
  let X := fiber s p a
  let A := X × ↥(Disk p)
  let : CompactlyGeneratedSpace A := HCGMaps.generatedProduct (hofib s _) (↥(Disk p))
  let f : C(A,mappingPath t) := ⟨fun q => F (g.map (ULift.up q.2,q.1)).val,
    F.continuous.comp (continuous_subtype_val.comp (g.map.hom.continuous.comp
      ((continuous_uliftUp.comp continuous_snd).prodMk continuous_fst)))⟩
  have hf (q : A) : pathProj t (f q) = b (characteristic B p a q.2) := by
    change pathProj t (F (g.map (ULift.up q.2,q.1)).val) = _
    rw [h,hg]
    exact congrArg b (forgetK (move s (spoke p a q.2) q.1)).property
  let w (q : A) := (normalizationPath d q.2).cast (hf q) rfl
  have hw : C4_2.Joint w := d.G.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  obtain ⟨L,h0,he,h1⟩ := liftTrack t f w hw
  let D := (diskProduct p X).space
  let l : C(I × D,(layer t p).space) :=
    ⟨fun q => ⟨L ((q.2.2,q.2.1.down),q.1),by rw [he]; exact d.stage _⟩,by
      apply Continuous.subtype_mk
      exact L.continuous.comp ((continuous_snd.snd.prodMk
        (continuous_uliftDown.comp continuous_snd.fst)).prodMk continuous_fst)⟩
  have hl (r : I) (x : D) : pathProj t (l (r,x)).val = d.G (x.1.down,r) := he _ _
  let N : restProduct d X ⟶ layer t p :=
    ⟨TopCat.ofHom ⟨fun x => l (1,x), l.continuous.comp (continuous_const.prodMk continuous_id)⟩,by
      intro x hx
      change pathProj t (l (1,x)).val ∈ skeletonLT Y p
      rw [hl]
      exact d.rest _ hx⟩
  refine ⟨N,⟨⟨⟨l,fun x => Subtype.ext (h0 _),fun _ => rfl⟩,?_⟩⟩,?_⟩
  · intro r x
    change pathProj t (l (r,x.val)).val ∈ skeletonLT Y p
    rw [hl,d.fixed _ x.property,← hf (x.val.2,x.val.1.down)]
    exact (g ≫ onLayer s t b p F h hb).mapsTo x.property
  · intro z x
    refine (h1 (x,z.down)).trans ?_
    have eq : f (x,z.down) = F (forgetK (move s (spoke p a z.down) x)).val :=
      congrArg F (hg z x)
    apply congrArg (fun u : hofib t (b (characteristic B p a z.down)) =>
      (forgetK (move t (normalizationPath d z.down) u)).val)
      (a₁ := forgetK.symm ⟨f (x,z.down),hf _⟩)
    exact forgetK.injective (Subtype.ext eq)

def pieceMap (d : Disks b p a) (X : TopCat.{u}) (i : Fin d.n) :
    diskProduct p X ⟶ restProduct d X where
  map := TopCat.ofHom ⟨fun x => (ULift.up (d.D.param i x.1.down),x.2),
    (continuous_uliftUp.comp ((d.D.param i).continuous.comp
      (continuous_uliftDown.comp continuous_fst))).prodMk continuous_snd⟩
  mapsTo := fun _ h => d.D.bd i _ h

abbrev rel := relativeFunctor (ordinaryFunctor.{0,0,u} ℤ ℤ)

def ProductSplitting : Prop :=
  ∀ {B Y : Type u} [TopologicalSpace B] [TopologicalSpace Y] [CWStructure B]
    [CWStructure Y] {b : C(B,Y)} {p : ℕ} {a : Cell B p} (d : Disks b p a)
    (X : TopCat.{u}) (η : Chains ℤ (disk p) p), Fundamental p η →
    ∀ f, CrossFormula p X η f →
      Nonempty (Homotopy (f ≫ rel.map (enlarge d X))
        (∑ i, d.sign i • (f ≫ rel.map (pieceMap d X i))))

def PieceComparison : Prop :=
  ∀ {E B T Y : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace Y] [CWStructure B] [CWStructure Y]
    {s : C(E,B)} {t : C(T,Y)} {b : C(B,Y)} {p : ℕ} {a : Cell B p}
    (d : Disks b p a) {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (N : restProduct d (fiber s p a) ⟶ layer t p),
    (∀ z x, (N.map (z,x)).val = (forgetK (move t (normalizationPath d z.down)
        (forgetK.symm ⟨F (forgetK (move s (spoke p a z.down) x)).val,
          (h _).trans (congrArg b (forgetK (move s (spoke p a z.down) x)).property)⟩))).val) →
    ∀ (η : Chains ℤ (disk p) p) f R, CrossFormula p (fiber s p a) η f →
      Comparison t p η R → ∀ i,
      Nonempty (Homotopy (f ≫ rel.map (pieceMap d _ i ≫ N))
        (shiftMap p (fiberMap h d i) ≫ R (d.c i)))

lemma sumHomotopies {ι : Type} {C D : Cplx.{u}} {f g : ι → (C ⟶ D)}
    (h : ∀ i, Nonempty (Homotopy (f i) (g i))) (S : Finset ι) :
    Nonempty (Homotopy (∑ i ∈ S, f i) (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨Homotopy.refl _⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(h i).some.add ih.some⟩

theorem formula_of_splitting (split : ProductSplitting.{u}) (piece : PieceComparison.{u}) :
    Spec.formula.{u} := by
  intro E B T Y _ _ _ _ _ _ s t b p hb F h η hη L R hL hR a d
  refine ⟨fiberMap h d,fun _ _ => rfl,?_⟩
  obtain ⟨g,f,hg,hf,e⟩ := hL a
  obtain ⟨N,⟨H⟩,hN⟩ := normalize d hb h hg
  obtain ⟨_,_,pr,_,_⟩ := P202.PrismHomotopy.relative ℤ ℤ H
  let X := fiber s p a
  have first : Homotopy (L a ≫ rel.map (onLayer s t b p F h hb))
      ((f ≫ rel.map (enlarge d X)) ≫ rel.map N) := by
    rw [e,Category.assoc,Category.assoc]
    change Homotopy (f ≫ rel.map g ≫ _) _
    rw [← rel.map_comp,← rel.map_comp]
    exact pr.symm.compLeft f
  have mid := (split d X η hη f hf).some.compRight (rel.map N)
  rw [Preadditive.sum_comp] at mid
  refine ⟨(first.trans mid).trans (sumHomotopies ?_ Finset.univ).some⟩
  intro i
  rw [Preadditive.zsmul_comp,Category.assoc,← rel.map_comp]
  exact ⟨(piece d h N hN η f R hf hR i).some.smul (d.sign i)⟩


section Lift
variable {A : Type u} [TopologicalSpace A] [CompactlyGeneratedSpace A]
omit [CWStructure Y] in
/-- Stop a lift at time r and append the remaining base path for time 1-r.
This deforms transport to the lifted endpoint within its fiber. -/
lemma endTransport (t : C(T,Y)) {u v : A → Y} (w : ∀ x, Path (u x) (v x))
    (hw : C4_2.Joint w) (k : C(A × I,mappingPath t))
    (hk : ∀ x r, pathProj t (k (x,r)) = w x r)
    (f : ∀ x, hofib t (u x)) (hf : ∀ x, k (x,0) = (forgetK (f x)).val) :
    ∃ l : C(A × I,mappingPath t),
      (∀ x, l (x,0) = (forgetK (move t (w x) (f x))).val) ∧
      (∀ x, l (x,1) = k (x,1)) ∧ ∀ x r, pathProj t (l (x,r)) = v x := by
  let := HCGMaps.generatedProduct A I
  let plus (r s : I) : I := ⟨min 1 ((r : ℝ) + s), le_min zero_le_one
    (add_nonneg r.property.1 s.property.1), min_le_left _ _⟩
  have hc : Continuous fun z : I × I => plus z.1 z.2 := by unfold plus; fun_prop
  have h0 (r : I) : plus r 0 = r := Subtype.ext (by simp [plus,min_eq_right r.property.2])
  have h1 (r : I) : plus r 1 = 1 := Subtype.ext (by
    change min 1 ((r : ℝ)+1) = 1; exact min_eq_left (le_add_of_nonneg_left r.property.1))
  have hs (r : I) : plus r (unitInterval.symm r) = 1 := Subtype.ext (by simp [plus])
  let g (q : A × I) : Path (pathProj t (k q)) (v q.1) :=
    ⟨⟨fun s => w q.1 (plus q.2 s), (w q.1).continuous.comp
        (hc.comp (continuous_const.prodMk continuous_id))⟩,
      by change w q.1 (plus q.2 0) = _; rw [h0,hk],by change w q.1 (plus q.2 1) = _; rw [h1,Path.target]⟩
  have hg : C4_2.Joint g := hw.comp
    (continuous_fst.fst.prodMk (hc.comp (continuous_fst.snd.prodMk continuous_snd)))
  obtain ⟨L,L0,Le,L1⟩ := liftTrack t k g hg
  refine ⟨⟨fun q => L (q,unitInterval.symm q.2),
    L.continuous.comp (continuous_id.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,
    ?_,?_,?_⟩
  · intro x
    change L ((x,0),unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,L1]
    have eq : g (x,0) = (w x).cast ((hk x 0).trans (w x).source) rfl := by
      ext s
      exact congrArg (w x) (show plus 0 s = s from Subtype.ext (by simp [plus,min_eq_right s.property.2]))
    rw [eq]
    exact congrArg (fun z : hofib t (u x) => (forgetK (move t (w x) z)).val)
      (show (forgetK.symm ⟨k (x,0),(hk x 0).trans (w x).source⟩ : hofib t (u x)) = f x from
        forgetK.injective (Subtype.ext (hf x)))
  · intro x
    change L ((x,1),unitInterval.symm 1) = _
    rw [unitInterval.symm_one,L0]
  · intro x r
    change pathProj t (L ((x,r),unitInterval.symm r)) = _
    rw [Le]
    change w x (plus r (unitInterval.symm r)) = _
    rw [hs,Path.target]
end Lift

def Normalized (d : Disks b p a) {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (N : restProduct d (fiber s p a) ⟶ layer t p) : Prop :=
  ∀ z x, (N.map (z,x)).val = (forgetK (move t (normalizationPath d z.down)
        (forgetK.symm ⟨F (forgetK (move s (spoke p a z.down) x)).val,
          (h _).trans (congrArg b (forgetK (move s (spoke p a z.down) x)).property)⟩))).val

/-- Concatenate the image of a lifted radius with the lift of the normalization.
Its projection is exactly the path used to label the incidence. -/
lemma centerTransport (d : Disks b p a) {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (N : restProduct d (fiber s p a) ⟶ layer t p) (hn : Normalized d h N) (i : Fin d.n) :
    ∃ l : C(fiber s p a × I,fiber t p (d.c i)),
      (∀ x, l (x,0) = fiberMap h d i x) ∧
      ∀ x, (forgetK (l (x,1))).val = (N.map (ULift.up (d.D.param i (origin p)),x)).val := by
  let X := fiber s p a
  let z := d.D.param i (origin p)
  let f : C(X,mappingPath s) := ⟨fun x => (forgetK x).val,
    continuous_subtype_val.comp continuous_forgetK⟩
  let w (x : X) := (spoke p a z).cast (forgetK x).property rfl
  have hw : C4_2.Joint w := (spoke p a z).continuous.comp continuous_snd
  obtain ⟨L,L0,Le,L1⟩ := liftTrack s f w hw
  let g : C(X,mappingPath t) :=
    ⟨fun x => F (L (x,1)), F.continuous.comp (L.continuous.comp
      (continuous_id.prodMk continuous_const))⟩
  have eg (x : X) : pathProj t (g x) = b (characteristic B p a z) :=
    (h _).trans (congrArg b ((Le x 1).trans (w x).target))
  let v (x : X) := (normalizationPath d z).cast (eg x) rfl
  have hv : C4_2.Joint v := (normalizationPath d z).continuous.comp continuous_snd
  obtain ⟨M,M0,Me,M1⟩ := liftTrack t g v hv
  let α (x : X) : Path (F (f x)) (g x) :=
    ⟨⟨fun r => F (L (x,r)),F.continuous.comp (L.continuous.comp
      (continuous_const.prodMk continuous_id))⟩,congrArg F (L0 x),rfl⟩
  let β (x : X) : Path (g x) (M (x,1)) :=
    ⟨⟨fun r => M (x,r),M.continuous.comp (continuous_const.prodMk continuous_id)⟩,M0 x,rfl⟩
  have ha : C4_2.Joint α := F.continuous.comp L.continuous
  have hb : C4_2.Joint β := M.continuous
  let k : C(X × I,mappingPath t) :=
    ⟨fun q => ((α q.1).trans (β q.1)) q.2,ha.append hb⟩
  have hk (x : X) (r : I) : pathProj t (k (x,r)) = route d i r := by
    change pathProj t (((α x).trans (β x)) r) = _
    unfold route
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact (h _).trans (congrArg b (Le x _))
    · exact Me x _
  let y : X → hofib t (b (characteristic B p a (origin p))) :=
    fun x => forgetK.symm ⟨F (f x),(h _).trans (congrArg b (forgetK x).property)⟩
  obtain ⟨l,l0,l1,le⟩ := endTransport t (fun _ => route d i) (C4_2.fixedJoint _)
    k hk y (fun x => ((α x).trans (β x)).source)
  let := HCGMaps.generatedProduct X I
  refine ⟨⟨fun q => forgetK.symm ⟨l q,le q.1 q.2⟩,by
    apply C4_2.continuousFiber
    exact l.continuous⟩,?_,?_⟩
  · intro x
    apply forgetK.injective
    exact Subtype.ext (l0 x)
  intro x
  refine (l1 x).trans (((α x).trans (β x)).target.trans ((M1 x).trans ?_))
  rw [hn]
  apply congrArg (fun u : hofib t (b (characteristic B p a z)) =>
    (forgetK (move t (normalizationPath d z) u)).val)
    (a₁ := forgetK.symm ⟨g x,eg x⟩)
  exact forgetK.injective (Subtype.ext (congrArg F (L1 x)))

def diskFiber (p : ℕ) {X Z : TopCat.{u}} (f : X ⟶ Z) :
    diskProduct p X ⟶ diskProduct p Z :=
  ⟨P202Specs.AlexanderWhitney.productMap (𝟙 (bigDisk p)) f,fun _ h => h⟩

/-- Vary the disk parameter inside the lift while keeping the endpoint over
the original target coordinate. This preserves the relative boundary. -/
lemma pieceHomotopy (d : Disks b p a) {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (N : restProduct d (fiber s p a) ⟶ layer t p) (hn : Normalized d h N) (i : Fin d.n)
    {g : diskProduct p (fiber t p (d.c i)) ⟶ layer t p} (hg : TransportFormula t p (d.c i) g) :
    Nonempty (PairHomotopy (diskFiber p (fiberMap h d i) ≫ g)
      (pieceMap d _ i ≫ N)) := by
  let c := d.c i
  let X := fiber s p a
  let A := X × ↥(Disk p)
  let := HCGMaps.generatedProduct (hofib s (characteristic B p a (origin p))) (↥(Disk p))
  let D := diskProduct p X
  let m : D ⟶ layer t p := pieceMap d _ i ≫ N
  have em (z : Disk p) (x : X) :
      pathProj t (m.map (ULift.up z,x)).val = characteristic Y p c z := by
    change pathProj t (N.map (ULift.up (d.D.param i z),x)).val = _
    rw [hn]
    exact (forgetK (move t (normalizationPath d (d.D.param i z)) _)).property.trans (d.piece i z)
  obtain ⟨l,l0,l1⟩ := centerTransport d h N hn i
  let k : C(A × I,mappingPath t) :=
    ⟨fun q => (m.map (ULift.up (radialPoint q.1.2 q.2),q.1.1)).val, by
      apply continuous_subtype_val.comp
      apply m.map.hom.continuous.comp
      exact (continuous_uliftUp.comp (((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst.snd)).subtype_mk _)).prodMk continuous_fst.fst⟩
  have hk (q : A) (r : I) : pathProj t (k (q,r)) = spoke p c q.2 r := em _ _
  have h0 (q : A) : k (q,0) = (forgetK (l (q.1,1))).val := by
    rw [l1]
    change (m.map (ULift.up (radialPoint q.2 0),q.1)).val = _
    rw [show radialPoint q.2 0 = origin p by ext; simp [radialPoint,origin]]
    rfl
  obtain ⟨J,J0,J1,Je⟩ := endTransport t (fun q : A => spoke p c q.2)
    (jointSpoke p c continuous_snd) k hk (fun q => l (q.1,1)) h0
  let mid := diskFiber p (TopCat.ofHom (show C(X,fiber t p c) from
    ⟨fun x => l (x,1),l.continuous.comp (continuous_id.prodMk continuous_const)⟩)) ≫ g
  have left : Nonempty (PairHomotopy (diskFiber p (fiberMap h d i) ≫ g) mid) := by
    let H : C(I × D.space,(layer t p).space) := ⟨fun q => g.map (q.2.1,l (q.2.2,q.1)),
      g.map.hom.continuous.comp (continuous_snd.fst.prodMk
        (l.continuous.comp (continuous_snd.snd.prodMk continuous_fst)))⟩
    refine ⟨⟨⟨H,?_,fun _ => rfl⟩,fun r x =>
      @g.mapsTo (x.val.1,l (x.val.2,r)) x.property⟩⟩
    intro x
    change g.map (x.1,l (x.2,0)) = _
    rw [l0]
    rfl
  let H : C(I × D.space,(layer t p).space) :=
    ⟨fun q => ⟨J ((q.2.2,q.2.1.down),q.1),by
      rw [Je]; exact P202.Topology.characteristic_mem_skeletonLT _ _ _⟩,by
      apply Continuous.subtype_mk
      exact J.continuous.comp ((continuous_snd.snd.prodMk
        (continuous_uliftDown.comp continuous_snd.fst)).prodMk continuous_fst)⟩
  have right : Nonempty (PairHomotopy mid m) := by
    refine ⟨⟨⟨H,?_,?_⟩,?_⟩⟩
    · intro x
      exact Subtype.ext ((J0 (x.2,x.1.down)).trans (hg x.1 (l (x.2,1))).symm)
    · intro x
      apply Subtype.ext
      refine (J1 (x.2,x.1.down)).trans ?_
      change (m.map (ULift.up (radialPoint x.1.down 1),x.2)).val = _
      rw [show radialPoint x.1.down 1 = x.1.down by ext; simp [radialPoint]]
      rfl
    · intro r x
      change pathProj t (J ((x.val.2,x.val.1.down),r)) ∈ skeletonLT Y p
      rw [Je,← em _ x.val.2]
      exact m.mapsTo x.property
  obtain ⟨⟨U,hU⟩⟩ := left
  obtain ⟨⟨V,hV⟩⟩ := right
  refine ⟨⟨U.trans V,?_⟩⟩
  intro r x
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hU _ x
  · exact hV _ x

open P202Specs.AlexanderWhitney P202Specs.ShuffleModel
open scoped TensorProduct

lemma insert_natural {X Z : TopCat.{u}} (f : X ⟶ Z) {q : ℕ} (x : Chains ℤ X q) :
    ((ordinaryFunctor ℤ ℤ).map f).f q (insertChain x) =
      insertChain ((chainMap ℤ ℤ f).f q x) := by
  unfold insertChain
  have e : (ordinaryNonnegativeIso ℤ ℤ X q).inv ≫
      (extendMap (chainMap ℤ ℤ f) (degreeEmbedding 0)).f (q : ℤ) =
      (chainMap ℤ ℤ f).f q ≫ (ordinaryNonnegativeIso ℤ ℤ Z q).inv := by
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f q = (q : ℤ) from zero_add _)]
    simp [ordinaryNonnegativeIso]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

lemma project_natural {P Q : Pair.{u}} (f : P ⟶ Q) {q : ℕ} (x : Chains ℤ P.space q) :
    (rel.map f).f q (projectChain P x) = projectChain Q ((chainMap ℤ ℤ f.map).f q x) := by
  unfold projectChain
  change (relativeMap (ordinaryFunctor ℤ ℤ) f).f _ _ = _
  rw [← ModuleCat.comp_apply,← comp_f,projection_map,comp_f,ModuleCat.comp_apply,insert_natural]

lemma shuffle_natural {X X' Z Z' : TopCat.{u}} (f : X ⟶ X') (g : Z ⟶ Z')
    {p q : ℕ} (v : Chains ℤ X p) (x : Chains ℤ Z q) :
    (chainMap ℤ ℤ (productMap f g)).f (p+q)
      (shuffleComponent ℤ X Z p q (v ⊗ₜ[ℤ] x)) =
    shuffleComponent ℤ X' Z' p q
      (((chainMap ℤ ℤ f).f p v) ⊗ₜ[ℤ] ((chainMap ℤ ℤ g).f q x)) := by
  have e := LinearMap.congr_fun (P202.ShuffleModel.component_natural ℤ f g p q) (v ⊗ₜ[ℤ] x)
  simp only [LinearMap.comp_apply] at e
  exact e

def gen {X : TopCat.{u}} (p : ℕ) {q : ℕ} (x : Chains ℤ X q) :
    (shifted p X).X ((p+q : ℕ) : ℤ) :=
  ((absC X).XIsoOfEq (show (q : ℤ) = ((p+q : ℕ) : ℤ) - p by omega)).hom (insertChain x)

lemma gen_natural {X Z : TopCat.{u}} (p : ℕ) (f : X ⟶ Z) {q : ℕ} (x : Chains ℤ X q) :
    (shiftMap p f).f _ (gen p x) = gen p ((chainMap ℤ ℤ f).f q x) := by
  unfold gen
  change ((ordinaryFunctor ℤ ℤ).map f).f _ _ = _
  rw [← insert_natural]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (XIsoOfEq_hom_naturality
    ((ordinaryFunctor ℤ ℤ).map f) (show (q : ℤ) = ((p+q : ℕ) : ℤ)-p by omega)).symm) (insertChain x)

lemma gen_ext {X : TopCat.{u}} {L : Cplx.{u}} {f g : shifted p X ⟶ L}
    (h : ∀ (q : ℕ) (x : Chains ℤ X q), f.f _ (gen p x) = g.f _ (gen p x)) : f = g := by
  ext n x
  by_cases hn : n - (p : ℤ) < 0
  · rw [DiskQuotient.abs_zero hn x,map_zero,map_zero]
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - (p : ℤ))
  obtain rfl : n = ((p+q : ℕ) : ℤ) := by omega
  let e := (absC X).XIsoOfEq hq.symm
  obtain ⟨v,hv⟩ := DiskQuotient.insert_surj X q (e.inv x)
  have hx : gen p v = x := by
    change e.hom (insertChain v) = x
    rw [hv,← ModuleCat.comp_apply,e.inv_hom_id]
    rfl
  rw [← hx]
  exact h q v

lemma cross_natural {X Z : TopCat.{u}} {η : Chains ℤ (disk p) p} {f g}
    (hf : CrossFormula p X η f) (hg : CrossFormula p Z η g) (m : X ⟶ Z) :
    f ≫ rel.map (diskFiber p m) = shiftMap p m ≫ g := by
  apply gen_ext
  intro q x
  rw [comp_f,comp_f,ModuleCat.comp_apply,ModuleCat.comp_apply,gen_natural]
  unfold gen
  erw [hf q x,hg q ((chainMap ℤ ℤ m).f q x),project_natural]
  have e := shuffle_natural (𝟙 (bigDisk p)) m (raiseChain p η) x
  rw [show chainMap ℤ ℤ (𝟙 (bigDisk p)) = 𝟙 _ from (chainFunctor ℤ ℤ).map_id _] at e
  exact congrArg (projectChain (diskProduct p Z)) e

theorem pieceComparison : PieceComparison.{u} := by
  intro E B T Y _ _ _ _ _ _ s t b p a d F h N hn η f R hf hr i
  obtain ⟨g,k,hg,hk,e⟩ := hr (d.c i)
  obtain ⟨H⟩ := pieceHomotopy d h N hn i hg
  obtain ⟨_,_,pr,_,_⟩ := P202.PrismHomotopy.relative ℤ ℤ H
  rw [e]
  change Nonempty (Homotopy _ (shiftMap p (fiberMap h d i) ≫ k ≫ rel.map g))
  rw [← Category.assoc,← cross_natural hf hk,Category.assoc,← rel.map_comp]
  exact ⟨pr.compLeft f⟩

namespace Filling
open JointTopology.Incidence.Splitting

lemma difference {P : Pair.{u}} {k : ℤ} {x y : Splitting.C P.space k}
    {z : relativeHomology ℤ ℤ P k} (hx : Represents P k x z) (hy : Represents P k y z) :
    ∃ (v : Splitting.C P.space (k+1)) (r : Splitting.C P.sub k),
      x-y = (Splitting.K.obj P.space).d (k+1) k v + inc P k r := by
  obtain ⟨u,hu,eu⟩ := hx
  obtain ⟨w,hw,ew⟩ := hy
  let L := ordinary ℤ ℤ P
  have h : L.homologyπ k (u-w) = 0 := by rw [map_sub,eu,ew,sub_self]
  obtain ⟨a,ha⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (L.sc k) (u-w)).mp h
  change L.d ((ComplexShape.down ℤ).prev k) k a = L.iCycles k (u-w) at ha
  have ex : ∃ a, L.d (k+1) k a = L.iCycles k (u-w) := by
    rw [← (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (k+1) k by simp)]
    exact ⟨a,ha⟩
  obtain ⟨c,hc⟩ := ex
  rw [map_sub,hu,hw] at hc
  obtain ⟨v,hv⟩ := (exactAt P (k+1)).2.2 c
  let dv := (Splitting.K.obj P.space).d (k+1) k v
  have hd : proj P k dv = proj P k x - proj P k y := by
    unfold dv
    rw [← ModuleCat.comp_apply,← Hom.comm,ModuleCat.comp_apply,hv]
    exact hc
  have zero : proj P k (x - y - dv) = 0 := by rw [map_sub,map_sub,hd,sub_self]
  obtain ⟨r,hr⟩ := (exactAt P k).2.1 _ zero
  refine ⟨v,r,?_⟩
  change x - y = dv + inc P k r
  rw [hr,add_comm,sub_add_cancel]

lemma fill {P : Pair.{0}} {n : ℕ} (D : Family P p n) (s : Fin n → ℤ)
    (o : (H.{u} p).obj (upPair P) ≃ₗ[ℤ] (H p).obj (Splitting.disk p))
    (ho : Oriented D s o) {z : (H.{u} p).obj (upPair P)}
    {x : Splitting.C (upPair.{u} P).space p} {y : Splitting.C (Splitting.disk.{u} p).space p}
    (hx : Represents (upPair P) p x z) (hy : Represents (Splitting.disk p) p y (o z)) :
    ∃ (v : Splitting.C (upPair.{u} P).space ((p : ℤ)+1))
      (r : Splitting.C (restPair.{u} D).sub p),
      x - (∑ i, s i • (Splitting.K.map (enter D i)).f p y) =
        (Splitting.K.obj (upPair.{u} P).space).d ((p : ℤ)+1) p v +
        (show Splitting.C (upPair.{u} P).space p from inc (restPair D) p r) := by
  let N := restPair.{u} D
  let U := upPair.{u} P
  let j : U ⟶ N := ⟨𝟙 _,fun _ h => D.sub h⟩
  let q (i : Fin n) : Splitting.disk.{u} p ⟶ N :=
    ⟨enter (P := P) D i,fun y h => D.bd i y.down h⟩
  obtain ⟨_,_,o'⟩ := ho
  have eq : homologyMap (relativeMap Splitting.K j) (p : ℤ) z =
      ∑ i, s i • homologyMap (relativeMap Splitting.K (q i)) (p : ℤ) (o z) := o' z
  have rep := weighted (A := N) s (fun i => (Splitting.K.map (q i).map).f p y)
    (fun i => homologyMap (relativeMap Splitting.K (q i)) (p : ℤ) (o z)) (fun i => hy.push (q i))
  rw [← eq] at rep
  have rep' := hx.push j
  change Represents N p ((Splitting.K.map (𝟙 U.space)).f p x) _ at rep'
  rw [Splitting.K.map_id] at rep'
  exact difference rep' rep
end Filling

namespace Filling
open JointTopology.Incidence.Splitting
lemma raisedCycle (p : ℕ) (η : Chains ℤ (disk p) p) (h : Fundamental p η) :
    ∃ z, Represents (raisedPair.{u} p) p (insertChain (raiseChain p η)) z := by
  let P := raisedPair.{u} p
  let x := insertChain (raiseChain.{u} p η)
  have e : (ordinary ℤ ℤ P).d p ((p : ℤ)-1) (proj P p x) = 0 := by
    change (ordinary ℤ ℤ P).d _ _ ((projection Splitting.K P).f _ _) = _
    rw [← ModuleCat.comp_apply,Hom.comm,ModuleCat.comp_apply]
    cases p with
    | zero =>
      have hz := DiskQuotient.abs_zero (X := P.space) (show (↑(0 : ℕ) : ℤ)-1 < 0 by omega)
        ((Splitting.K.obj P.space).d 0 _ x)
      erw [hz,map_zero]
    | succ n =>
      rw [show ((n.succ : ℕ) : ℤ) - 1 = n by omega]
      obtain ⟨a,ha,_⟩ := h
      have he : boundary ℤ ℤ (bigDisk.{u} (n+1)) n (raiseChain (n+1) η) ∈
          (toDisk (n+1) n).ker := by
        erw [LinearMap.mem_ker,← toDisk_boundary,toDisk_top,← ha,← ModuleCat.comp_apply,iCycles_d]
        rfl
      rw [toDisk_ker] at he
      obtain ⟨r,hr⟩ := he
      have hh : (Splitting.K.obj P.space).d (n.succ : ℤ) n x = inc P n (insertChain r) := by
        refine (DiskQuotient.insert_d _ n _).trans ?_
        exact (congrArg (fun v => insertChain (X := P.space) (q := n) v) hr.symm).trans
          (insert_natural P.inclusion r).symm
      rw [hh]
      change (projection Splitting.K P).f _ ((inclusion Splitting.K P).f _ _) = _
      rw [← ModuleCat.comp_apply,← comp_f,CategoryTheory.Limits.cokernel.condition]
      rfl
  have next : (ComplexShape.down ℤ).next (p : ℤ) = (p : ℤ)-1 := by simp
  let L := ordinary ℤ ℤ P
  let a := L.cyclesMk (i := (p : ℤ)) (proj P p x) _ next e
  exact ⟨L.homologyπ _ a,a,L.i_cyclesMk (i := (p : ℤ)) _ _ next e,rfl⟩

/-- Use the same oriented generator on the source and every subdisk.
The difference is a boundary plus a chain supported in the complement. -/
lemma signed (d : Disks b p a) (η : Chains ℤ (disk p) p) (h : Fundamental p η) :
    let x := insertChain (raiseChain.{u} p η)
    ∃ (v : (absC (bigDisk.{u} p)).X ((p : ℤ)+1)) (r : (absC (restPair.{u} d.D).sub).X p),
      x - (∑ i, d.sign i • (show (absC (bigDisk.{u} p)).X p from (Splitting.K.map (enter d.D i)).f p x)) =
        (absC (bigDisk p)).d ((p : ℤ)+1) p v +
        (show (absC (bigDisk.{u} p)).X p from inc (restPair d.D) p r) := by
  obtain ⟨z,hz⟩ := raisedCycle.{u} p η h
  exact fill d.D d.sign _ d.orientation (z := z) hz hz
end Filling

namespace Cross
open P202.ShuffleBoundary (chain_identity totalBoundary_single_positive totalBoundary_single_zero_right)
variable {U X : TopCat.{u}}

def out (U X : TopCat.{u}) (n : ℕ) :
    Total ℤ U X n →ₗ[ℤ] (absC (productSpace U X)).X n :=
  (ordinaryNonnegativeIso ℤ ℤ (productSpace U X) n).inv.hom.comp (shuffle ℤ U X n)

def pairN (U X : TopCat.{u}) (n : ℕ) (d : Diagonal n) :
    (absC U).X d.val.1 →+ (absC X).X d.val.2 →ₗ[ℤ] (absC (productSpace U X)).X n :=
  let l := LinearMap.single ℤ (fun i : Diagonal n => Summand ℤ U X i.val.1 i.val.2) d
  (DiskQuotient.curryRight ((out U X n).comp l)
    (ordinaryNonnegativeIso ℤ ℤ X d.val.2).hom.hom).toAddMonoidHom.comp (ordinaryNonnegativeIso ℤ ℤ U d.val.1).hom.hom.toAddMonoidHom

def pair (U X : TopCat.{u}) (p : ℕ) (j n : ℤ) (h : (p : ℤ)+j=n) :
    (absC U).X p →+ (absC X).X j →ₗ[ℤ] (absC (productSpace U X)).X n :=
  match j,n with
  | .ofNat q, .ofNat m => pairN U X m ⟨(p,q),by change (p : ℤ) + q = m at h; omega⟩
  | _,_ => 0

lemma pair_apply (p q n : ℕ) (h : p+q=n) (v : Chains ℤ U p) (z : Chains ℤ X q) :
    pair U X p q n (by omega) (insertChain v) (insertChain z) =
    out U X n (Pi.single (⟨(p,q),h⟩ : Diagonal n) (v ⊗ₜ[ℤ] z)) := by
  change out U X n (Pi.single (⟨(p,q),h⟩ : Diagonal n)
    ((ordinaryNonnegativeIso ℤ ℤ U p).hom ((ordinaryNonnegativeIso ℤ ℤ U p).inv v) ⊗ₜ[ℤ]
     (ordinaryNonnegativeIso ℤ ℤ X q).hom ((ordinaryNonnegativeIso ℤ ℤ X q).inv z))) = _
  have inverse {V : TopCat.{u}} {j : ℕ} (y : Chains ℤ V j) :
      (ordinaryNonnegativeIso ℤ ℤ V j).hom ((ordinaryNonnegativeIso ℤ ℤ V j).inv y) = y := by
    erw [← ModuleCat.comp_apply,Iso.inv_hom_id]; rfl
  erw [inverse v,inverse z]
lemma pair_shuffle {p q : ℕ} (v : Chains ℤ U p) (z : Chains ℤ X q) :
    pair U X p q ((p+q : ℕ) : ℤ) (by omega) (insertChain v) (insertChain z) =
      insertChain (shuffleComponent ℤ U X p q (v ⊗ₜ[ℤ] z)) := by
  rw [pair_apply p q (p+q) rfl]
  exact congrArg (fun a => insertChain (X := productSpace U X) (q := p+q) a) (shuffle_pure v z)

lemma out_d (n : ℕ) (v : Total ℤ U X (n+1)) :
    (absC (productSpace U X)).d ((n+1 : ℕ) : ℤ) n (out U X (n+1) v) =
      out U X n (totalBoundary ℤ U X n v) := by
  refine (DiskQuotient.insert_d _ _ _).trans ?_
  exact congrArg (fun a => insertChain (X := productSpace U X) (q := n) a)
    (LinearMap.congr_fun (chain_identity ℤ U X n) v)

lemma diff (p : ℕ) (j n l m : ℤ) (h : ((p+1 : ℕ) : ℤ)+j=n) (hj : l+1=j) (hn : m+1=n)
    (x : (absC U).X ((p+1 : ℕ) : ℤ)) (y : (absC X).X j) :
    (absC (productSpace U X)).d n m (pair U X (p+1) j n h x y) =
      pair U X p j m (by omega) ((absC U).d ((p+1 : ℕ) : ℤ) p x) y +
      (-1 : ℤ)^(p+1) • pair U X (p+1) l m (by omega) x ((absC X).d j l y) := by
  by_cases hb : j < 0
  · rw [DiskQuotient.abs_zero hb y]; simp only [map_zero,zsmul_zero,add_zero]
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain ⟨v,rfl⟩ := DiskQuotient.insert_surj U (p+1) x
  obtain ⟨z,rfl⟩ := DiskQuotient.insert_surj X q y
  cases q with
  | zero =>
    obtain rfl := (show n = ((p+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = (p : ℤ) by omega)
    rw [DiskQuotient.abs_zero (show l < 0 by omega) ((absC X).d (0 : ℕ) l (insertChain z)),
      map_zero,zsmul_zero,add_zero,pair_apply (p+1) 0 (p+1) rfl,out_d,
      totalBoundary_single_zero_right,DiskQuotient.insert_d,pair_apply p 0 p rfl]
    rfl
  | succ q =>
    obtain rfl := (show n = ((p+q+1+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = ((p+q+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show l = (q : ℤ) by omega)
    rw [pair_apply (p+1) (q+1) (p+q+1+1) (by omega),out_d,totalBoundary_single_positive,
      map_add,map_zsmul,DiskQuotient.insert_d,DiskQuotient.insert_d,
      pair_apply p (q+1) (p+q+1) (by omega),pair_apply (p+1) q (p+q+1) (by omega)]
    rfl

lemma pair_gen {q : ℕ} (v : (absC U).X p) (x : Chains ℤ X q) :
    pair U X p (((p+q : ℕ) : ℤ)-p) ((p+q : ℕ) : ℤ) (by omega) v (gen p x) =
    pair U X p q ((p+q : ℕ) : ℤ) (by omega) v (insertChain x) := by
  have aux (j : ℤ) (h : (q : ℤ) = j) :
      pair U X p j ((p+q : ℕ) : ℤ) (by omega) v (((absC X).XIsoOfEq h).hom (insertChain x)) =
      pair U X p q ((p+q : ℕ) : ℤ) (by omega) v (insertChain x) := by subst j; rfl
  exact aux _ _

lemma on_all {L : Cplx.{u}} (f g : shifted p X ⟶ L)
    (π : absC (productSpace U X) ⟶ L) (w : (absC U).X p)
    (e : ∀ (q : ℕ) (x : Chains ℤ X q), f.f _ (gen p x) - g.f _ (gen p x) =
      π.f _ (pair U X p q ((p+q : ℕ) : ℤ) (by omega) w (insertChain x))) :
    ∀ (n : ℤ) (y : (shifted p X).X n), f.f n y - g.f n y =
      π.f n (pair U X p (n-p) n (by omega) w y) := by
  intro n y
  by_cases hn : n - (p : ℤ) < 0
  · erw [DiskQuotient.abs_zero hn y,map_zero,map_zero,map_zero,map_zero,sub_zero]
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - (p : ℤ))
  obtain rfl : n = ((p+q : ℕ) : ℤ) := by omega
  let i := (absC X).XIsoOfEq hq.symm
  obtain ⟨x,hx⟩ := DiskQuotient.insert_surj X q (i.inv y)
  have hy : gen p x = y := by
    change i.hom (insertChain x) = y
    rw [hx,← ModuleCat.comp_apply,i.inv_hom_id]
    rfl
  rw [← hy,e,pair_gen]

/-- Cross a filling with fiber chains. The sign in the source differential
cancels the second term of the shuffle boundary in degree p+1. -/
lemma homotopy {L : Cplx.{u}} (f g : shifted p X ⟶ L)
    (π : absC (productSpace U X) ⟶ L) (v : (absC U).X ((p+1 : ℕ) : ℤ))
    (e : ∀ (q : ℕ) (x : Chains ℤ X q), f.f _ (gen p x) - g.f _ (gen p x) =
      π.f _ (pair U X p q ((p+q : ℕ) : ℤ) (by omega)
        ((absC U).d ((p+1 : ℕ) : ℤ) p v) (insertChain x))) : Nonempty (Homotopy f g) := by
  let k (n m : ℤ) : (shifted p X).X n ⟶ L.X m :=
    if h : n+1=m then ModuleCat.ofHom (pair U X (p+1) (n-p) m (by omega) v) ≫ π.f m else 0
  refine ⟨⟨k,fun i j h => dite_eq_right h,?_⟩⟩
  intro n
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n-1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (n+1) n by simp)]
  ext y
  dsimp only [k]
  rw [dite_eq_left (show n-1+1=n by omega),dite_eq_left (show n+1=n+1 by rfl),Category.assoc,π.comm]
  let j := n - (p : ℤ)
  let l := n-1 - (p : ℤ)
  change f.f n y = π.f n (pair U X (p+1) l n (by unfold l; omega) v
      (((-1 : ℤ)^p • (absC X).d j l) y)) +
    π.f n ((absC (productSpace U X)).d (n+1) n
      (pair U X (p+1) j (n+1) (by unfold j; omega) v y)) + g.f n y
  apply sub_eq_iff_eq_add.mp
  rw [on_all f g π _ e, diff p j (n+1) l n _ (by unfold j l; omega) rfl]
  have hs : ((-1 : ℤ)^p • (absC X).d j l) y = (-1 : ℤ)^p • (absC X).d j l y := rfl
  rw [hs,map_zsmul,map_zsmul,map_add,map_zsmul,pow_succ,mul_neg_one,neg_zsmul]
  abel


abbrev K := ordinaryFunctor.{0,0,u} ℤ ℤ

lemma natural {V : TopCat.{u}} (f : U ⟶ V) {p q : ℕ} (w : (absC U).X p)
    (x : Chains ℤ X q) :
    (K.map (productMap f (𝟙 X))).f ((p+q : ℕ) : ℤ)
        (pair U X p q ((p+q : ℕ) : ℤ) (by omega) w (insertChain x)) =
      pair V X p q ((p+q : ℕ) : ℤ) (by omega) ((K.map f).f p w) (insertChain x) := by
  obtain ⟨v,rfl⟩ := DiskQuotient.insert_surj U p w
  have e := shuffle_natural f (𝟙 X) v x
  rw [show chainMap ℤ ℤ (𝟙 X) = 𝟙 _ from (chainFunctor ℤ ℤ).map_id _] at e
  erw [pair_shuffle,insert_natural,insert_natural,pair_shuffle]
  exact congrArg (fun z => insertChain (X := productSpace V X) (q := p+q) z) e

def times (P : Pair.{u}) (X : TopCat.{u}) : Pair.{u} :=
  ⟨productSpace P.space X,{z | z.1 ∈ P.subspace}⟩

def value (P : Pair.{u}) (p : ℕ) {q : ℕ} (x : Chains ℤ X q) :
    (absC P.space).X p →+ (relC (times P X)).X ((p+q : ℕ) : ℤ) where
  toFun w := (projection K (times P X)).f _ (pair P.space X p q ((p+q : ℕ) : ℤ)
    (by omega) w (insertChain x))
  map_zero' := by rw [map_zero,LinearMap.zero_apply,map_zero]
  map_add' := by intros; rw [map_add,LinearMap.add_apply,map_add]

lemma complement (P : Pair.{u}) {q : ℕ} (x : Chains ℤ X q) (r : (absC P.sub).X p) :
    value P p x ((K.map P.inclusion).f p r) = 0 := by
  let i : productSpace P.sub X ⟶ (times P X).sub :=
    TopCat.ofHom ⟨fun z => ⟨(z.1.val,z.2),z.1.property⟩,by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have h : productMap P.inclusion (𝟙 X) = i ≫ (times P X).inclusion := rfl
  change (projection K (times P X)).f _ (pair _ _ _ _ _ _ _ _) = _
  erw [← natural P.inclusion r x,h,K.map_comp,comp_f,ModuleCat.comp_apply]
  change (projection K (times P X)).f _ ((inclusion K (times P X)).f _ _) = _
  rw [← ModuleCat.comp_apply,← comp_f,CategoryTheory.Limits.cokernel.condition]
  rfl

lemma push {P : Pair.{u}} (m : bigDisk.{u} p ⟶ P.space)
    (j : diskProduct p X ⟶ times P X) (hj : j.map = productMap m (𝟙 X))
    {η : Chains ℤ (disk p) p} {f} (hf : CrossFormula p X η f)
    {q : ℕ} (x : Chains ℤ X q) :
    (f ≫ rel.map j).f _ (gen p x) =
      value P p x ((K.map m).f p (insertChain (raiseChain p η))) := by
  rw [comp_f,ModuleCat.comp_apply]
  unfold gen
  erw [hf q x,project_natural,hj]
  change projectChain _ _ = (projection K (times P X)).f _ (pair _ _ _ _ _ _ _ _)
  erw [← natural m (insertChain (raiseChain p η)) x,pair_shuffle,insert_natural]
  rfl

def evalChain {C L : Cplx.{u}} (n : ℤ) (y : C.X n) : (C ⟶ L) →+ L.X n where
  toFun f := f.f n y
  map_zero' := rfl
  map_add' _ _ := rfl

end Cross

open JointTopology.Homotopy.HLayerMap.Cross
theorem productSplitting : ProductSplitting.{u} := by
  intro B Y _ _ _ _ b p a d X η h f hf
  obtain ⟨v,r,hv⟩ := Filling.signed d η h
  let P := Splitting.restPair.{u} d.D
  let x := insertChain (raiseChain.{u} p η)
  let m (i : Fin d.n) : bigDisk.{u} p ⟶ P.space := Splitting.enter (P := diskPair p) d.D i
  let w (i : Fin d.n) : (absC P.space).X p := (Cross.K.map (m i)).f p x
  let dv := (absC (bigDisk.{u} p)).d ((p+1 : ℕ) : ℤ) p v
  have eq : (show (absC P.space).X p from x) - (∑ i, d.sign i • w i) =
      (show (absC P.space).X p from dv) +
        (show (absC P.space).X p from (Cross.K.map P.inclusion).f p r) := hv
  refine Cross.homotopy (U := bigDisk p) _ _ (projection Cross.K (times P X)) v ?_
  intro q z
  have e := congrArg (value P p z) eq
  rw [map_sub,map_sum,map_add,complement,add_zero] at e
  simp only [map_zsmul] at e
  have first : (f ≫ rel.map (enlarge d X)).f _ (gen p z) = value P p z x := by
    have h₁ := push (P := P) (𝟙 (bigDisk p)) (enlarge d X) rfl hf z
    rw [Cross.K.map_id] at h₁
    exact h₁
  let E := evalChain (C := shifted p X) (L := relC (times P X)) _ (gen p z)
  have term (i : Fin d.n) : E (f ≫ rel.map (pieceMap d X i)) = value P p z (w i) :=
    push (P := P) (m i) (pieceMap d X i) rfl hf z
  change E (f ≫ rel.map (enlarge d X)) -
      E (∑ i, d.sign i • (f ≫ rel.map (pieceMap d X i))) = _
  have firstE : E (f ≫ rel.map (enlarge d X)) = value P p z x := first
  rw [firstE,map_sum]
  simp only [map_zsmul,term]
  exact e

theorem formula : Spec.formula.{u} :=
  formula_of_splitting productSplitting pieceComparison


/-- Each chosen lift of the source center gives lifted incidence disks.
The paths used for transport lift to paths ending at their actual centers. -/
theorem liftedIncidences (d : Disks b p a) {Z : Type u} [TopologicalSpace Z]
    (π : Z → Y) (hp : P202Specs.Topology.Covering π)
    (u : Z) (hu : π u = b (characteristic B p a (origin p))) :
    ∃ (f : C(Disk p,Z)) (c : Fin d.n → C(Disk p,Z)),
      f (origin p) = u ∧ (∀ z, π (f z) = b (characteristic B p a z)) ∧
      (∀ i z, π (c i z) = characteristic Y p (d.c i) z) ∧
      Signed d.D d.sign (Q := ⟨TopCat.of Z,π ⁻¹' skeletonLT Y p⟩) f c ∧
      ∀ i, ∃ w : Path u (c i (origin p)), ∀ r, π (w r) = route d i r := by
  let H : C(↥(Disk p) × I,Y) :=
    ⟨fun q => b (spoke p a q.1 q.2),b.continuous.comp ((characteristic B p a).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _))⟩
  obtain ⟨L,⟨proj,start⟩,_⟩ := HCover.homotopyLifting Z Y (↥(Disk p)) π hp H
    (ContinuousMap.const _ u) (fun z => hu.trans (congrArg b (spoke p a z).source.symm))
  let f : C(Disk p,Z) := ⟨fun z => L (z,1),L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hf (z : Disk p) : π (f z) = b (characteristic B p a z) :=
    (proj (z,1)).trans (congrArg b (spoke p a z).target)
  obtain ⟨G,⟨hg,h0⟩,_⟩ := HCover.homotopyLifting Z Y (↥(Disk p)) π hp d.G f
    (fun z => (hf z).trans (d.start z).symm)
  let c (i : Fin d.n) : C(Disk p,Z) :=
    ⟨fun z => G (d.D.param i z,1),G.continuous.comp ((d.D.param i).continuous.prodMk continuous_const)⟩
  refine ⟨f,c,?_,hf,fun i z => (hg _).trans (d.piece i z),?_,?_⟩
  · let γ : C(I,Z) :=
      ⟨fun r => L (origin p,r),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have e (r : I) : π (γ r) = π u := by
      rw [hu]
      refine (proj _).trans (congrArg b (congrArg (characteristic B p a) ?_))
      exact Subtype.ext (by simp [radialPoint,origin])
    exact (P202.Topology.constantLift Z Y π hp _ γ e 1).trans (start _)
  · apply d.orientation.signed ⟨TopCat.of Z,π ⁻¹' skeletonLT Y p⟩ f c G h0
    · intro z hz r
      let γ : C(I,Z) := ⟨fun t => G (z,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      exact (P202.Topology.constantLift Z Y π hp _ γ
        (fun t => (hg (z,t)).trans (d.fixed z hz t)) r).trans (h0 z)
    · intro z hz
      change π (G (z,1)) ∈ skeletonLT Y p
      rw [hg]
      exact d.rest z hz
    · exact fun _ _ => rfl
  · intro i
    let z := d.D.param i (origin p)
    let α : Path u (f z) := ⟨⟨fun r => L (z,r),
      L.continuous.comp (continuous_const.prodMk continuous_id)⟩,start z,rfl⟩
    let β : Path (f z) (c i (origin p)) := ⟨⟨fun r => G (z,r),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩,h0 z,rfl⟩
    refine ⟨α.trans β,fun r => ?_⟩
    unfold route
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact proj _
    · exact hg _

open CategoryTheory.Limits

theorem layerComparison (s : C(E,B)) (p : ℕ) (η : Chains ℤ (disk p) p)
    (hη : Fundamental p η) :
    ∃ L, Comparison s p η L ∧ homotopyEquivalences _ _ (Sigma.desc L) := by
  obtain ⟨g,f,h,e⟩ := HLayer.comparison s p (fun _ => η) (fun _ => hη)
  exact ⟨_,fun a => ⟨g a,f a,(h a).1,(h a).2,rfl⟩,e⟩

/-- Assemble the component formula without any finiteness assumption on
the number of source cells. Each individual signed sum is finite. -/
theorem sumFormula (hb : CellularAt b p) {F : C(mappingPath s,mappingPath t)} (h : Over s t b F)
    (η : Chains ℤ (disk p) p) (hη : Fundamental p η)
    {L R} (hL : Comparison s p η L) (hR : Comparison t p η R)
    (d : ∀ a, Disks b p a) :
    Nonempty (Homotopy (Sigma.desc L ≫ rel.map (onLayer s t b p F h hb))
      (Sigma.desc (fun a => ∑ i, (d a).sign i •
        (shiftMap p (fiberMap h (d a) i) ≫ R ((d a).c i))))) := by
  apply sumHomotopy
  intro a
  rw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc]
  apply Classical.choice
  obtain ⟨f,hf,he⟩ := formula s t b p hb F h η hη L R hL hR a (d a)
  have eq : f = fiberMap h (d a) := by
    funext i
    ext x
    exact hf i x
  subst f
  exact he

end JointTopology.Homotopy.HLayerMap
