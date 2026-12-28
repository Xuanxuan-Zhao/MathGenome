import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import Mathlib.Topology.Subpath
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular Set
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ShuffleModel
open scoped TensorProduct
universe u
namespace JointTopology.Homotopy.HAttachBoundary
open HReplacements.Spec HLayer C4_2.Spec Incidence Incidence.Splitting
open P202.Homology.CellLocalization
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {B : Type u} [TopologicalSpace B] [CWStructure B] {m n : ℕ}
  {a : Cell B (m+1)}

theorem lift_normalization (N : Normalization a n) : Lifts N := by
  intro Y _ p hp f hf
  exact (HCover.homotopyLifting Y B (↥(Sphere (m+1))) p hp N.G
    ⟨fun x => f (boundaryInclusion _ x), f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    (fun x => (hf _).trans (N.start x).symm)).exists

theorem normalize_positive (a : Cell B (m+1)) (hm : 1 ≤ m) :
    ∃ n, Nonempty (Normalization a n) := by
  let A := skeletalSubcomplex B (m+1)
  obtain ⟨cw,e,he⟩ := CWTopology.induced_conditional A
  letI := cw
  let L := skeletalSubcomplex (↥A) m
  have onlyM : ∀ k, ∀ c : Cell A k, c ∉ L.cells k → k = m := by
    intro k c hc
    have h : k < m+1 := ((e k).symm c).property
    change ¬ k < m at hc
    omega
  have sub (x : Sphere (m+1)) : boundaryMap B _ a x ∈ A.carrier := by
    unfold A; rw [skeletalSubcomplex_carrier]
    exact CWStructure.boundary_lands _ a (mem_univ x)
  let f : C((spherePair m).space,↥A) :=
    ⟨fun x => ⟨boundaryMap B _ a x,sub x⟩, by
      change Continuous (fun x : Sphere (m+1) => (⟨boundaryMap B _ a x,sub x⟩ : A))
      exact ((characteristic B _ a).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  obtain ⟨G,n,D,c,w,hG,_,hr,hc,_⟩ := degreeDisks.{u,u} m hm (↥A) L onlyM
    (spherePair m) (.inl rfl) f (fun _ h => False.elim h)
  refine ⟨n,⟨⟨D,fun i => ((e m).symm (c i)).val,
    ⟨fun x => (G x).val,continuous_subtype_val.comp G.continuous⟩,
    fun x => congrArg Subtype.val (hG x),?_,?_,?_,fun h => by omega⟩⟩⟩
  · intro x
    have h := (G x).property
    exact (show A.carrier ⊆ skeletonLT B (m+1) from (skeletalSubcomplex_carrier B (m+1)).subset) h
  · intro x hx
    have h := hr x hx
    rw [show L.carrier = _ from skeletalSubcomplex_carrier (↥A) m] at h
    simp only [skeletonLT,mem_iUnion] at h
    obtain ⟨k,hk,d,z,hz⟩ := h
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr
      ⟨((e k).symm d).val,⟨z,?_⟩⟩⟩⟩
    have h' := he k ((e k).symm d) (interiorInclusion k z)
    rw [Equiv.apply_symm_apply] at h'
    exact h'.symm.trans (congrArg Subtype.val hz)
  · intro i z
    have h := he m ((e m).symm (c i)) z
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg Subtype.val ((hc i).2.2 z)).trans h


open P202.SpheresDisks (zeroSphereHomeomorph)

def ends : Fin 2 ≃ ↥(Sphere 1) :=
  Equiv.ulift.symm.trans zeroSphereHomeomorph.toEquiv

def endFamily : Family (spherePair 0) 0 2 where
  param i := ContinuousMap.const _ (ends i)
  embed i := by
    haveI : Subsingleton (↥(Disk 0)) := ⟨fun x y => Subtype.ext (by ext j; exact Fin.elim0 j)⟩
    exact (continuous_const : Continuous (fun _ : Disk 0 => ends i)).isClosedEmbedding
      (fun x y _ => Subsingleton.elim x y) |>.isEmbedding
  disjoint := by
    intro i j hij
    exact disjoint_left.mpr fun _ ⟨x,hx⟩ ⟨y,hy⟩ => hij (ends.injective (hx.trans hy.symm))
  inside i := disjoint_empty _
  opened i := by
    letI : DiscreteTopology (↥(Sphere 1)) := zeroSphereHomeomorph.discreteTopology
    exact isOpen_discrete (α := ↥(Sphere 1)) _

theorem endFamily_cover (x : Sphere 1) : x ∉ endFamily.rest := by
  intro hx
  apply hx
  exact mem_iUnion.mpr ⟨ends.symm x,⟨⟨0,by simp⟩,ends.apply_symm_apply x⟩⟩

theorem normalize_interval (a : Cell B 1) :
    ∃ N : Normalization (m := 0) a 2, N.D = endFamily := by
  have atVertex (i : Fin 2) : ∃ c : Cell B 0, ∀ z, boundaryMap B 1 a (ends i) =
      characteristic B 0 c z := by
    have h : boundaryMap B 1 a (ends i) ∈ skeletonLT B 1 :=
      CWStructure.boundary_lands _ a (mem_univ _)
    simp only [skeletonLT,mem_iUnion] at h
    obtain ⟨k,hk,c,z,hz⟩ := h
    obtain rfl : k = 0 := by omega
    refine ⟨c,fun t => hz.symm.trans ?_⟩
    exact congrArg (characteristic B 0 c) (Subtype.ext (by ext j; exact Fin.elim0 j))
  choose c hc using atVertex
  refine ⟨⟨endFamily,c,⟨fun x => boundaryMap B 1 a x.1,?_⟩,fun _ => rfl,?_,
    fun x h => (endFamily_cover x h).elim,hc,fun _ => ⟨rfl,fun _ _ => rfl⟩⟩,rfl⟩
  · exact (characteristic B 1 a).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
  · exact fun x => CWStructure.boundary_lands _ a (mem_univ x.1)


/-- Equality of relative classes gives both an absolute filling and
a correction supported in the subspace. -/
lemma fill_relative (P : Pair.{u}) (j : ℤ) (x y : C P.space j)
    (z : relativeHomology ℤ ℤ P j) (hx : Represents P j x z) (hy : Represents P j y z) :
    ∃ (r : C P.sub j) (v : C P.space (j+1)),
      x = y + inc P j r + (K.obj P.space).d (j+1) j v := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  let L := relC P
  have he : L.homologyπ j (a-b) = 0 := by rw [map_sub,ea,eb]; exact sub_self _
  obtain ⟨w,hw⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (L.sc j) (a-b)).mp he
  let k := (ComplexShape.down ℤ).prev j
  change L.d k j w = L.iCycles j (a-b) at hw
  rw [map_sub,ha,hb] at hw
  obtain ⟨v,hv⟩ := (exactAt P k).2.2 w
  have ed : proj P j ((K.obj P.space).d k j v) = proj P j x - proj P j y := by
    rw [← ModuleCat.comp_apply, ← Hom.comm, ModuleCat.comp_apply,hv]
    exact hw
  have e : proj P j (x - y - (K.obj P.space).d k j v) = 0 := by
    rw [map_sub,map_sub,ed,sub_self]
  obtain ⟨r,hr⟩ := (exactAt P _).2.1 _ e
  have h : ∃ v : C P.space k, x = y + inc P j r + (K.obj P.space).d k j v :=
    ⟨v,by rw [hr]; abel⟩
  rw [show k = j+1 by simp [k]] at h
  exact ⟨r,h⟩

def Primitive (P : Pair.{u}) (m : ℕ) (x : C P.space m) : Prop :=
  ∃ (z : (H m).obj P) (e : (H m).obj P ≃ₗ[ℤ] ℤ), Represents P m x z ∧ e z = 1

lemma change_orientation {V : Type u} [AddCommGroup V] [Module ℤ V]
    (e f : V ≃ₗ[ℤ] ℤ) (x y : V) (hx : e x = 1) (hy : f y = 1) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ t • y = x := by
  let g := e.symm.trans f
  have eq (j : ℤ) : g j = j * g 1 := by simpa using g.map_smul j (1 : ℤ)
  have hu : IsUnit (g 1) := by
    apply isUnit_of_dvd_one
    exact ⟨g.symm 1,by rw [mul_comm,← eq,g.apply_symm_apply]⟩
  refine ⟨g 1,Int.isUnit_iff.mp hu,f.injective ?_⟩
  rw [map_zsmul,hy,zsmul_eq_mul,Int.cast_id,mul_one]
  change f (e.symm 1) = f x
  rw [← hx,e.symm_apply_apply]

lemma signs_positive (N : Normalization a n) (hm : 1 ≤ m)
    (η : Ori (m+1)) (θ : Cell B m → Ori m)
    (b : C (S.{u} m) m)
    (hη : (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m (insertChain (raiseChain (m+1) η)) =
      (K.map (rim m)).f m b)
    (hb : Primitive (upPair (spherePair m)) m b)
    (hθ : ∀ c, Primitive (disk.{u} m) m (insertChain (raiseChain m (θ c)))) :
    ∃ w, Signs N η θ w := by
  let D := N.D
  let P := upPair.{u} (spherePair m)
  let Q := restPair.{u} D
  letI : T2Space (spherePair m).space := inferInstanceAs (T2Space (Sphere (m+1)))
  obtain ⟨s,o,hs,he⟩ := D.signed_sum hm (.inl rfl)
  obtain ⟨e,hi,hd,eq⟩ := Family.raiseSigns.{u} D s o he
  let l : P ⟶ Q := ⟨𝟙 _,fun _ h => hi h⟩
  let q (i : Fin n) : disk.{u} m ⟶ Q := ⟨enter (P := spherePair m) D i,fun y h => hd i y.down h⟩
  obtain ⟨z,f,hz,hf⟩ := hb
  choose y g hy hg using hθ
  have ht (i : Fin n) := change_orientation (e.symm.trans f) (g (N.c i)) (e z)
    (y (N.c i)) (by simpa only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using hf) (hg (N.c i))
  choose t unit et using ht
  let w := fun i : Fin n => s i * t i
  let x (i : Fin n) : C (disk.{u} m).space m := insertChain (raiseChain m (θ (N.c i)))
  have hsum : homologyMap (relativeMap K l) (m : ℤ) z =
      ∑ i, w i • homologyMap (relativeMap K (q i)) (m : ℤ) (y (N.c i)) := by
    have hh : homologyMap (relativeMap K l) (m : ℤ) z =
        ∑ i, s i • homologyMap (relativeMap K (q i)) (m : ℤ) (e z) := eq z
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    unfold w
    rw [← et i,map_zsmul,mul_smul]
  have rep := weighted (A := Q) w (fun i => (K.map (q i).map).f m (x i))
    (fun i => homologyMap (relativeMap K (q i)) (m : ℤ) (y (N.c i)))
    (fun i => (hy (N.c i)).push (q i))
  rw [← hsum] at rep
  have h := hz.push l
  change Represents Q _ ((K.map (𝟙 P.space)).f m b) _ at h
  rw [K.map_id] at h
  obtain ⟨r,v,hv⟩ := fill_relative Q m _ _ _ h rep
  refine ⟨w,?_,b,r,v,hη,hv⟩
  intro i
  exact Int.isUnit_iff.mp ((Int.isUnit_iff.mpr (hs i)).mul (Int.isUnit_iff.mpr (unit i)))


open scoped unitInterval
variable (N : Normalization a n)

/-- Follow a spoke and then the initial portion of the normalization track. -/
def sweep (x : Sphere (m+1)) (t : I) :
    Path (characteristic B (m+1) a (origin _)) (N.G (x,t)) :=
  (spoke _ a (boundaryInclusion _ x)).trans
    ⟨⟨fun r => N.G (x,t*r),by fun_prop⟩,by simpa using N.start x,by simp⟩

lemma sweep_continuous :
    Continuous fun q : (↥(Sphere (m+1)) × I) × I => sweep N q.1.1 q.1.2 q.2 := by
  let w (q : ↥(Sphere (m+1)) × I) : Path
      (characteristic B (m+1) a (boundaryInclusion _ q.1)) (N.G q) :=
    ⟨⟨fun r => N.G (q.1,q.2*r),by fun_prop⟩,by simpa using N.start q.1,by simp⟩
  refine Path.trans_continuous_family (fun q : ↥(Sphere (m+1)) × I =>
    spoke _ a (boundaryInclusion _ q.1)) ?_ w ?_
  · exact (characteristic B _ a).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst.fst)).subtype_mk _)
  · exact N.G.continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd))

variable (i : Fin n)

/-- Freeze the fiber path at radius t and finish on the radial segment.
The endpoint stays fixed throughout, even on the relative boundary. -/
def freeze (z : Disk m) (t : I) :
    Path (characteristic B (m+1) a (origin _)) (characteristic B m (N.c i) z) :=
  (sweep N (N.D.param i (radialPoint z t)) 1).trans
    (((spoke m (N.c i) z).subpath t 1).cast (N.piece i _) (spoke m (N.c i) z).target.symm)

lemma freeze_continuous :
    Continuous fun q : (↥(Disk m) × I) × I => freeze N i q.1.1 q.1.2 q.2 := by
  refine Path.trans_continuous_family (fun q : ↥(Disk m) × I =>
    sweep N (N.D.param i (radialPoint q.1 q.2)) 1) ?_ (fun q =>
      ((spoke m (N.c i) q.1).subpath q.2 1).cast (N.piece i _)
        (spoke m (N.c i) q.1).target.symm) ?_
  · have h : Continuous fun q : (↥(Disk m) × I) × I => radialPoint q.1.1 q.1.2 :=
      ((continuous_subtype_val.comp continuous_fst.snd).smul
        (continuous_subtype_val.comp continuous_fst.fst)).subtype_mk _
    have hp : Continuous (N.D.param i : ↥(Disk m) → ↥(Sphere (m+1))) := (N.D.param i).continuous
    have hcomp : Continuous (fun q : (↥(Disk m) × I) × I => (((N.D.param i (radialPoint q.1.1 q.1.2), (1 : I)),q.2) : (↥(Sphere (m+1)) × I) × I)) :=
      ((hp.comp h).prodMk continuous_const).prodMk continuous_snd
    have e := (sweep_continuous N).comp hcomp
    exact e
  · have h : Continuous fun q : (↥(Disk m) × I) × I => Icc.convexComb q.1.2 (1 : I) q.2 :=
      Icc.continuous_convexComb_prod.comp
        (continuous_fst.snd.prodMk ((continuous_const (y := (1 : I))).prodMk continuous_snd))
    exact (characteristic B _ (N.c i)).continuous.comp
      (((continuous_subtype_val.comp h).smul
        (continuous_subtype_val.comp continuous_fst.fst)).subtype_mk _)

lemma freeze_center (z : Disk m) :
    freeze N i z 0 = (route N i).trans (spoke m (N.c i) z) := by
  have h : radialPoint z 0 = origin m := Subtype.ext (by simp [radialPoint,origin])
  ext r
  simp only [freeze,Path.trans_apply,Path.cast_coe,Path.subpath_zero_one,
    sweep,route,h,one_mul]
  split
  · simp [spoke,h]
  · rfl

lemma freeze_outer (z : Disk m) :
    freeze N i z 1 =
    ((sweep N (N.D.param i z) 1).cast rfl (N.piece i z).symm).trans
      (Path.refl (characteristic B m (N.c i) z)) := by
  have h : radialPoint z 1 = z := Subtype.ext (by simp [radialPoint])
  ext r
  simp only [freeze,Path.trans_apply,Path.cast_coe,Path.subpath_self]
  split
  · exact congrArg (fun x => sweep N (N.D.param i x) 1 ⟨2 * ↑r,by constructor <;> linarith [r.property.1]⟩) h
  · exact (spoke m (N.c i) z).target


lemma sweep_start (x : Sphere (m+1)) :
    (sweep N x 0).cast rfl (N.start x).symm =
    (spoke _ a (boundaryInclusion _ x)).trans (Path.refl _) := by
  ext t
  simp only [sweep, Path.cast_coe, Path.trans_apply]
  split
  · rfl
  · simpa using N.start x

lemma sweep_finish (x : Sphere (m+1)) (hx : x ∈ N.D.rest) :
    sweep N x 1 1 ∈ skeletonLT B m := by
  rw [Path.target]
  exact N.rest x hx

theorem normalized_lifts (a : Cell B (m+1)) :
    ∃ (n : ℕ) (N : Normalization a n), Lifts N := by
  cases m with
  | zero =>
    obtain ⟨N,_⟩ := normalize_interval a
    exact ⟨2,N,lift_normalization N⟩
  | succ k =>
    obtain ⟨n,⟨N⟩⟩ := normalize_positive a (Nat.succ_pos _)
    exact ⟨n,N,lift_normalization N⟩


open P202Specs.SpheresDisks (diskPair)

lemma insert_map {X Y : TopCat.{u}} (f : X ⟶ Y) (j : ℕ) (v : Chains ℤ X j) :
    (K.map f).f j (insertChain v) = insertChain ((chainMap ℤ ℤ f).f j v) :=
  CategoryTheory.congr_fun (P202.CupProduct.ordinary_chainMap_degree ℤ f j) v

def lower (p j : ℕ) : C (bigDisk.{u} p) j →ₗ[ℤ] (relC (diskPair p)).X j :=
  (toDisk p j).comp (ordinaryNonnegativeIso ℤ ℤ (bigDisk p) j).hom.hom

lemma lower_insert (p j : ℕ) (v : Chains ℤ (bigDisk.{u} p) j) :
    lower p j (insertChain v) = toDisk p j v := by
  change toDisk p j ((ordinaryNonnegativeIso ℤ ℤ (bigDisk p) j).hom
    ((ordinaryNonnegativeIso ℤ ℤ (bigDisk p) j).inv v)) = _
  rw [← ModuleCat.comp_apply,Iso.inv_hom_id]; rfl

lemma lower_d (p j : ℕ) (v : C (bigDisk.{u} p) ((j+1 : ℕ) : ℤ)) :
    lower p j ((absC (bigDisk p)).d ((j+1 : ℕ) : ℤ) j v) =
    (relC (diskPair p)).d ((j+1 : ℕ) : ℤ) j (lower p (j+1) v) := by
  obtain ⟨w,rfl⟩ := DiskQuotient.insert_surj (bigDisk p) (j+1) v
  rw [DiskQuotient.insert_d, lower_insert, lower_insert,toDisk_boundary]

lemma lower_zero (p j : ℕ) (v : C (bigDisk.{u} p) j) :
    lower p j v = 0 ↔ proj (disk p) j v = 0 := by
  have ker : ∀ w : C (bigDisk.{u} p) j, lower p j w = 0 ↔
      ∃ r, inc (disk p) j r = w := by
    intro w
    obtain ⟨x,rfl⟩ := DiskQuotient.insert_surj (bigDisk p) j w
    rw [lower_insert,← LinearMap.mem_ker,toDisk_ker]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨insertChain r,(insert_map (disk p).inclusion j r).trans (congrArg insertChain hr)⟩
    · rintro ⟨r,hr⟩
      obtain ⟨y,rfl⟩ := DiskQuotient.insert_surj (disk p).sub j r
      refine ⟨y,?_⟩
      apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℤ ℤ (bigDisk p) j).inv).mp inferInstance
      exact (insert_map (disk p).inclusion j y).symm.trans hr
  rw [ker]
  refine ⟨?_,(exactAt (disk p) j).2.1 _⟩
  rintro ⟨r,rfl⟩
  rw [← ModuleCat.comp_apply]
  exact CategoryTheory.congr_fun ((sequence K (disk p)).map (eval _ _ (j : ℤ))).zero r

lemma raised_cycle (p : ℕ) (η : Ori p) (h : Fundamental p η) :
    ∃ x : (relC (disk.{u} p)).cycles p,
      (relC (disk p)).iCycles _ x = proj (disk p) p (insertChain (raiseChain p η)) := by
  let L := relC (disk.{u} p)
  let v := insertChain (raiseChain.{u} p η)
  let y := proj (disk p) p v
  suffices hd : L.d p (↑p-1) y = 0 from
    ⟨L.cyclesMk (i := p) y _ (by simp) hd,L.i_cyclesMk (i := p) y _ (by simp) hd⟩
  cases p with
  | zero =>
    exact (ModuleCat.subsingleton_of_isZero
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (disk.{u} 0) _ (by norm_num : (↑(0 : ℕ) : ℤ)-1 < 0)).1).elim _ _
  | succ j =>
    rw [show ((j+1 : ℕ) : ℤ)-1 = j by omega]
    change (relC (disk (j+1))).d _ _ ((projection K (disk (j+1))).f _ v) = _
    rw [← ModuleCat.comp_apply,Hom.comm,ModuleCat.comp_apply]
    apply (lower_zero (j+1) j _).mp
    obtain ⟨x,hx,_⟩ := h
    unfold v
    erw [lower_d,lower_insert,toDisk_top,← hx,← ModuleCat.comp_apply,iCycles_d]
    rfl

lemma lower_cycle (p : ℕ) (x : C (bigDisk.{u} p) p) (z : (H p).obj (disk.{u} p))
    (hx : Represents (disk p) p x z) :
    ∃ y : (relC (diskPair p)).cycles p, (relC (diskPair p)).iCycles _ y = lower p p x := by
  let L := relC (diskPair p)
  let y := lower p p x
  suffices hd : L.d p (↑p-1) y = 0 from
    ⟨L.cyclesMk (i := p) y _ (by simp) hd,L.i_cyclesMk (i := p) y _ (by simp) hd⟩
  cases p with
  | zero =>
    exact (ModuleCat.subsingleton_of_isZero
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (diskPair 0) _ (by norm_num : (↑(0 : ℕ) : ℤ)-1 < 0)).1).elim _ _
  | succ j =>
    rw [show ((j+1 : ℕ) : ℤ)-1 = j by omega]
    unfold y L
    rw [← lower_d,lower_zero]
    obtain ⟨a,ha,_⟩ := hx
    erw [← ModuleCat.comp_apply,← Hom.comm,ModuleCat.comp_apply,← ha,← ModuleCat.comp_apply,iCycles_d]
    rfl

lemma raised_primitive (p : ℕ) (η : Ori p) (h : Fundamental p η) :
    Primitive (disk.{u} p) p (insertChain (raiseChain p η)) := by
  let P := disk.{u} p
  let D := relC (diskPair p)
  obtain ⟨e⟩ := (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,u} ℤ ℤ p p).1 rfl
  obtain ⟨a,ha⟩ := raised_cycle.{u} p η h
  let z := (relC P).homologyπ p a
  let k := e z
  obtain ⟨x,hx⟩ := liftClass P p (e.symm 1)
  obtain ⟨y,hy⟩ := lower_cycle p x _ hx
  have hrep : Represents P p (k • x) z := by
    obtain ⟨b,hb,eb⟩ := hx
    refine ⟨k • b,by rw [map_zsmul,hb,map_zsmul],?_⟩
    rw [map_zsmul,eb]
    apply e.injective
    rw [map_zsmul,e.apply_symm_apply,zsmul_eq_mul,Int.cast_id,mul_one]
  obtain ⟨r,v,hv⟩ := fill_relative P p _ _ z ⟨a,ha,rfl⟩ hrep
  obtain ⟨b,hb,f,hf⟩ := h
  have hr : lower p p (inc P p r) = 0 := by
    apply (lower_zero _ _ _).mpr
    rw [← ModuleCat.comp_apply]
    exact CategoryTheory.congr_fun ((sequence K P).map (eval _ _ (p : ℤ))).zero r
  have he := congrArg (lower p p) hv
  rw [lower_insert,toDisk_top,map_add,map_add,hr,add_zero,map_zsmul] at he
  have hd (t : C (bigDisk.{u} p) ((p : ℤ)+1)) :
      ∃ w : D.X ((p : ℤ)+1),
      lower p p ((absC (bigDisk p)).d ((p : ℤ)+1) p t) = D.d _ _ w := by
    revert t
    rw [← show ((p+1 : ℕ) : ℤ) = p+1 by omega] 
    intro t
    exact ⟨_,lower_d p p t⟩
  obtain ⟨w,hw⟩ := hd v
  have eq : b = k • y + D.toCycles _ _ w := by
    apply (ModuleCat.mono_iff_injective (D.iCycles p)).mp inferInstance
    rw [map_add,map_zsmul,hy,hb,← ModuleCat.comp_apply,toCycles_i]
    exact he.trans (congrArg (_ + ·) hw)
  have one : k * f (D.homologyπ _ y) = 1 := by
    rw [eq,map_add,map_zsmul,← ModuleCat.comp_apply,toCycles_comp_homologyπ] at hf
    change f (k • D.homologyπ _ y + 0) = 1 at hf
    simpa only [add_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] using hf
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,one.symm⟩) with h1|h1
  · exact ⟨z,e,⟨a,ha,rfl⟩,h1⟩
  · refine ⟨z,e.trans (LinearEquiv.neg ℤ),⟨a,ha,rfl⟩,?_⟩
    change -k = 1
    change k = -1 at h1
    rw [h1,neg_neg]

open CategoryTheory.Limits
abbrev pairExact (P : Pair.{u}) := shortExact_of_degreewise_shortExact (sequence K P)
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)

lemma boundary_representative (P : Pair.{u}) (m : ℕ)
    (x : C P.space ((m+1 : ℕ) : ℤ)) (z : (H (m+1)).obj P)
    (hz' : Represents P ((m+1 : ℕ) : ℤ) x z) :
    ∃ b : (absC P.sub).cycles m,
      (absC P.space).d ((m+1 : ℕ) : ℤ) m x = inc P m ((absC P.sub).iCycles _ b) ∧
      (pairExact P).δ ((m+1 : ℕ) : ℤ) m (by simp) z = (absC P.sub).homologyπ _ b := by
  let T := sequence K P
  have hT := shortExact_of_degreewise_shortExact T
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  let j : ℤ := m
  let i : ℤ := ((m+1 : ℕ) : ℤ)
  have hij : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  let d := hT.δ i j hij
  have hh : ∃ r, T.X₂.d i (i-1) x = T.f.f (i-1) r := hz'.boundary
  rw [show i-1 = j by unfold i j; omega] at hh
  obtain ⟨r,hr'⟩ := hh
  obtain ⟨a,ha,rfl⟩ := hz'
  have hy : T.X₃.d i j (T.X₃.iCycles i a) = 0 := by
    rw [← ModuleCat.comp_apply,iCycles_d]; rfl
  let b := T.X₁.cyclesMk (i := j) r _ rfl
    (hT.d_eq_zero_of_f_eq_d_apply i j x r hr'.symm _)
  refine ⟨b,?_,?_⟩
  · change T.X₂.d i j x = T.f.f j (T.X₁.iCycles j b)
    unfold b
    exact hr'.trans (congrArg (fun z => T.f.f j z) (T.X₁.i_cyclesMk (i := j) r _ rfl (hT.d_eq_zero_of_f_eq_d_apply i j x r hr'.symm _)).symm)
  · have hδ : d (T.X₃.homologyπ i a) = T.X₁.homologyπ j b := by
      have eq : T.X₃.cyclesMk (i := i) (T.X₃.iCycles i a) j
          ((ComplexShape.down ℤ).next_eq' hij) hy = a := by
        apply (ModuleCat.mono_iff_injective (T.X₃.iCycles i)).mp inferInstance
        exact T.X₃.i_cyclesMk (i := i) _ j ((ComplexShape.down ℤ).next_eq' hij) hy
      have eq' := hT.δ_apply i j hij (T.X₃.iCycles i a) hy x ha.symm r hr'.symm _ rfl
      change d (T.X₃.homologyπ i (T.X₃.cyclesMk (i := i) (T.X₃.iCycles i a) j
          ((ComplexShape.down ℤ).next_eq' hij) hy)) = T.X₁.homologyπ j b at eq'
      rw [eq] at eq'
      exact eq'
    exact hδ

lemma generator_boundary (P : Pair.{u}) [ContractibleSpace P.space]
    (hm : 1 ≤ m) (x : C P.space ((m+1 : ℕ) : ℤ)) (hx : Primitive P (m+1) x) :
    ∃ (b : (absC P.sub).cycles m) (e : (absC P.sub).homology m ≃ₗ[ℤ] ℤ),
      (absC P.space).d ((m+1 : ℕ) : ℤ) m x = inc P m ((absC P.sub).iCycles _ b) ∧
      e ((absC P.sub).homologyπ _ b) = 1 := by
  let T := sequence K P
  have hT := shortExact_of_degreewise_shortExact T
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  have hz (k : ℕ) (hk : 1 ≤ k) : IsZero (T.X₂.homology k) :=
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ P.space k hk).isZero_iff.mp
      (P202.PrismHomotopy.contractible ℤ ℤ P.space _)
  let j : ℤ := m
  let i : ℤ := ((m+1 : ℕ) : ℤ)
  have hij : (ComplexShape.down ℤ).Rel i j := by simp [i,j]
  let d := hT.δIso i j hij (hz _ (Nat.succ_pos m)) (hz m hm)
  obtain ⟨z,e,hz',he⟩ := hx
  obtain ⟨b,hb,hδ⟩ := boundary_representative P m x z hz'
  refine ⟨b,d.symm.toLinearEquiv.trans e,hb,?_⟩
  change d.hom z = T.X₁.homologyπ j b at hδ
  change e (d.inv (T.X₁.homologyπ j b)) = 1
  rw [← hδ,← ModuleCat.comp_apply,d.hom_inv_id]
  exact he

def rimIso (m : ℕ) : (disk.{u} (m+1)).sub ≅ S.{u} m :=
  TopCat.isoOfHomeo
    ((P202.Homology.DiskBridge.diskBoundaryTransport (m+1)).symm.trans
      ((P202.SpheresDisks.diskBoundaryHomeomorph (m+1)).trans Homeomorph.ulift.symm))

lemma sphere_boundary (hm : 1 ≤ m) (η : Ori (m+1)) (h : Fundamental (m+1) η) :
    ∃ b : C (S.{u} m) m,
      (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m (insertChain (raiseChain (m+1) η)) =
        (K.map (rim m)).f m b ∧ Primitive (upPair (spherePair m)) m b := by
  let P := disk.{u} (m+1)
  let Q := upPair.{u} (spherePair m)
  letI : ContractibleSpace (↥(Disk (m+1))) := P202.SpheresDisks.disk_contractible _
  letI : ContractibleSpace P.space := (P202Specs.CellularChains.referenceDiskHomeomorph _).contractibleSpace
  obtain ⟨a,e,ha,he⟩ := generator_boundary P hm _ (raised_primitive _ η h)
  let f := K.map (rimIso.{u} m).hom
  letI : IsEmpty Q.sub := ⟨fun z => z.property⟩
  letI : IsIso (projection K Q) := P202.Homology.emptySubspace_projection_isIso ℤ ℤ Q
  let g := f ≫ projection K Q
  haveI : IsIso g := by unfold g f; infer_instance
  let d := asIso (homologyMap g (m : ℤ))
  let x := (absC P.sub).iCycles m a
  refine ⟨f.f m x,?_,d.hom ((absC P.sub).homologyπ m a),d.symm.toLinearEquiv.trans e,
    ⟨cyclesMap g (m : ℤ) a,?_,?_⟩,?_⟩
  · have eq : f ≫ K.map (rim m) = K.map P.inclusion := by
      unfold f
      rw [← Functor.map_comp]
      rfl
    exact ha.trans (congrArg (fun t => t.f (m : ℤ) x) eq.symm)
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
    rfl
  · rw [← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply]
    rfl
  · change e (d.inv (d.hom _)) = 1
    rw [← ModuleCat.comp_apply,d.hom_inv_id]
    exact he

theorem positive_data (a : Cell B (m+1)) (hm : 1 ≤ m) (η : Ori (m+1))
    (θ : Cell B m → Ori m) (hη : Fundamental (m+1) η) (hθ : ∀ c, Fundamental m (θ c)) :
    ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ), Signs N η θ w ∧ Lifts N := by
  obtain ⟨n,⟨N⟩⟩ := normalize_positive a hm
  obtain ⟨b,he,hb⟩ := sphere_boundary.{u} hm η hη
  obtain ⟨w,hw⟩ := signs_positive N hm η θ b he hb (fun c => raised_primitive _ _ (hθ c))
  exact ⟨n,N,w,hw,lift_normalization N⟩


abbrev pt := (disk.{u} 0).space
abbrev endMap (i : Fin 2) : pt.{u} ⟶ S.{u} 0 := enter endFamily i
abbrev edgeEnd (i : Fin 2) : pt.{u} ⟶ (disk.{u} 1).sub :=
  endMap i ≫ (rimIso 0).inv

lemma endpoint_projection :
    ∃ r : absC (disk.{u} 1).sub ⟶ absC pt.{u},
    K.map (edgeEnd 0) ≫ r = 𝟙 _ ∧ K.map (edgeEnd 1) ≫ r = 0 := by
  let J := ULift.{u} (Fin 2)
  let X := fun _ : J => pt.{u}
  let f := fun i : J => endMap.{u} i.down
  letI : DiscreteTopology (↥(Sphere 1)) := zeroSphereHomeomorph.discreteTopology
  have ho (i : J) : IsOpenMap (f i) := fun _ _ =>
    isOpen_discrete (α := ULift.{u} (↥(Sphere 1))) _
  have hb : Function.Bijective (fun x : Σ i, X i => f x.1 x.2) := by
    constructor
    · rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩ h
      have eq : i = j := ends.injective (congrArg ULift.down h)
      subst j
      have eq' : x = y := ULift.ext (Subtype.ext (by ext k; exact Fin.elim0 k))
      rw [eq']
    · intro x
      exact ⟨⟨⟨ends.symm x.down⟩,⟨origin 0⟩⟩,ULift.ext (ends.apply_symm_apply _)⟩
  let F := fun i : J => K.obj (X i)
  let d := Sigma.desc (fun i : J => K.map (f i))
  haveI : IsIso d := sum_absolute (X := X) f ho hb
  let l : ∀ i : J, F i ⟶ absC pt.{u} := fun i => if i.down = 0 then 𝟙 _ else 0
  let r := inv d ≫ Sigma.desc l
  have hr (i : J) : K.map (f i) ≫ r = l i := by
    have eq : Sigma.ι F i ≫ d = K.map (f i) := Sigma.ι_comp_desc _ _
    rw [← eq, Category.assoc]
    unfold r
    rw [IsIso.hom_inv_id_assoc,Sigma.ι_comp_desc]
  refine ⟨K.map (rimIso 0).hom ≫ r,?_,?_⟩
  · rw [← Category.assoc,← K.map_comp,edgeEnd,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact hr ⟨0⟩
  · rw [← Category.assoc,← K.map_comp,edgeEnd,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact hr ⟨1⟩

lemma ends_agree :
    homologyMap (K.map (edgeEnd.{u} 0)) 0 ≫ homologyMap (K.map (disk 1).inclusion) 0 =
    homologyMap (K.map (edgeEnd 1)) 0 ≫ homologyMap (K.map (disk 1).inclusion) 0 := by
  rw [← homologyMap_comp,← homologyMap_comp,← K.map_comp,← K.map_comp]
  letI : ContractibleSpace (↥(Disk 1)) := P202.SpheresDisks.disk_contractible _
  letI : ContractibleSpace (disk.{u} 1).space :=
    (P202Specs.CellularChains.referenceDiskHomeomorph _).contractibleSpace
  let e := fun i => edgeEnd.{u} i ≫ (disk 1).inclusion
  let x : pt.{u} := ⟨origin 0⟩
  obtain ⟨γ⟩ := (show Joined (e 0 x) (e 1 x) from PathConnectedSpace.joined _ _)
  have he (i : Fin 2) (z : pt.{u}) : e i x = e i z := rfl
  exact (P202.PrismHomotopy.homology ℤ ℤ (f := e 0) (g := e 1)
    ⟨⟨fun p => γ p.1,γ.continuous.comp continuous_fst⟩,
      fun z => γ.source.trans (he 0 z),fun z => γ.target.trans (he 1 z)⟩ _).1

abbrev intervalExact := shortExact_of_degreewise_shortExact (sequence K (disk.{u} 1))
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (disk 1))

abbrev edgeDelta := intervalExact.{u}.δ 1 0 (by simp)
abbrev edgeH (i : Fin 2) := homologyMap (K.map (edgeEnd.{u} i)) 0

lemma edge_formula (z : (relC (disk.{u} 1)).homology 1)
    (e : (relC (disk.{u} 1)).homology 1 ≃ₗ[ℤ] ℤ) (he : e z = 1)
    (x : (absC pt.{u}).homology 0) (f : (absC pt.{u}).homology 0 ≃ₗ[ℤ] ℤ) (hf : f x = 1) :
    ∃ t : ℤ, (t = 1 ∨ t = -1) ∧
      edgeDelta z = t • (edgeH 0 x - edgeH 1 x) := by
  let v := edgeH 0 x - edgeH 1 x
  have hv : homologyMap (K.map (disk 1).inclusion) 0 v = 0 := by
    unfold v edgeH
    rw [map_sub,← ModuleCat.comp_apply,← ModuleCat.comp_apply,ends_agree,sub_self]
  have hy : ∃ y, edgeDelta y = v := by
    change v ∈ edgeDelta.hom.range
    rw [(intervalExact.homology_exact₁ 1 0 (by simp)).moduleCat_range_eq_ker]
    exact hv
  obtain ⟨y,hy⟩ := hy
  have hy' : y = (e y) • z := by
    apply e.injective
    rw [map_zsmul,he,zsmul_eq_mul,Int.cast_id,mul_one]
  obtain ⟨r,h0,h1⟩ := endpoint_projection.{u}
  let R := homologyMap r 0
  have hr : R v = x := by
    unfold v edgeH R
    erw [map_sub,← ModuleCat.comp_apply (homologyMap (K.map (edgeEnd 0)) 0) R,← homologyMap_comp,h0,homologyMap_id,← ModuleCat.comp_apply (homologyMap (K.map (edgeEnd 1)) 0) R,← homologyMap_comp,h1,homologyMap_zero]
    exact sub_zero _
  have hu : IsUnit (e y) := by
    apply isUnit_of_dvd_one
    refine ⟨f (R (edgeDelta z)),?_⟩
    have eq : f (R (edgeDelta ((e y) • z))) = 1 := by rw [← hy',hy,hr,hf]
    rw [map_zsmul,map_zsmul,map_zsmul,zsmul_eq_mul,Int.cast_id] at eq
    exact eq.symm
  refine ⟨e y,Int.isUnit_iff.mp hu,?_⟩
  change edgeDelta z = e y • v
  erw [← hy,← map_zsmul]
  congr 1
  apply e.injective
  rw [map_zsmul,he,zsmul_eq_mul,Int.cast_id]
  rcases Int.isUnit_iff.mp hu with h|h <;> rw [h] <;> norm_num

lemma pt_primitive (θ : Ori 0) (h : Fundamental 0 θ) :
    ∃ (x : (absC pt.{u}).cycles 0) (e : (absC pt.{u}).homology 0 ≃ₗ[ℤ] ℤ),
      (absC pt).iCycles 0 x = insertChain (raiseChain 0 θ) ∧
      e ((absC pt).homologyπ 0 x) = 1 := by
  let P := disk.{u} 0
  letI : IsEmpty P.sub := ⟨fun z =>
    P202.SpheresDisks.disk_zero_boundary_empty.false
      ((P202.Homology.DiskBridge.diskBoundaryTransport 0).symm z)⟩
  let g := projection K P
  letI : IsIso g := P202.Homology.emptySubspace_projection_isIso ℤ ℤ P
  obtain ⟨z,e,⟨b,hb,rfl⟩,he⟩ := raised_primitive.{u} 0 θ h
  let v := insertChain (raiseChain.{u} 0 θ)
  obtain ⟨a,ha⟩ := cycle (k := 0) (X := pt) v
    ((ModuleCat.subsingleton_of_isZero (P202.SingularChains.ordinary_negative_chains ℤ ℤ
      pt (0-1) (by norm_num))).elim _ _)
  have eq : cyclesMap g 0 a = b := by
    apply (ModuleCat.mono_iff_injective ((relC P).iCycles 0)).mp inferInstance
    erw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ha]
    exact hb.symm
  refine ⟨a,(asIso (homologyMap g 0)).toLinearEquiv.trans e,ha,?_⟩
  change e (homologyMap g 0 ((K.obj pt).homologyπ 0 a)) = 1
  erw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq]
  exact he

lemma absolute_filling (X : TopCat.{u}) (a b : (absC X).cycles 0)
    (h : (absC X).homologyπ 0 a = (absC X).homologyπ 0 b) :
    ∃ v : C X 1, (absC X).iCycles 0 a = (absC X).iCycles 0 b + (absC X).d 1 0 v := by
  let L := absC X
  have he : L.homologyπ 0 (a-b) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨w,hw⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (L.sc 0) (a-b)).mp he
  let k := (ComplexShape.down ℤ).prev 0
  change L.d k 0 w = L.iCycles 0 (a-b) at hw
  rw [map_sub] at hw
  have hh : ∃ v : L.X k, L.iCycles 0 a = L.iCycles 0 b + L.d k 0 v :=
    ⟨w,by rw [hw]; abel⟩
  rw [show k = 1 by simp [k]] at hh
  exact hh

lemma sign_sub {V W : ModuleCat.{u} ℤ} (f g : V ⟶ W) (x y : V)
    (t r : ℤ) (h : r • y = x) :
    t • (f x - g x) = t • f x + -(t*r) • g y := by
  rw [zsmul_sub,neg_zsmul,mul_zsmul,← h,map_zsmul,map_zsmul,sub_eq_add_neg]

lemma interval_signs {a : Cell B 1} (N : Normalization (m := 0) a 2) (hN : N.D = endFamily)
    (η : Ori 1) (θ : Cell B 0 → Ori 0) (hη : Fundamental 1 η) (hθ : ∀ c, Fundamental 0 (θ c)) :
    ∃ w, Signs N η θ w := by
  let P := disk.{u} 1
  let A := absC P.sub
  let X := absC pt.{u}
  let v := insertChain (raiseChain.{u} 1 η)
  obtain ⟨z,e,hz,he⟩ := raised_primitive.{u} 1 η hη
  obtain ⟨b,hb,hd⟩ := boundary_representative P 0 v z hz
  obtain ⟨x,f,hx,hf⟩ := pt_primitive.{u} _ (hθ (N.c 0))
  obtain ⟨y,g,hy,hg⟩ := pt_primitive.{u} _ (hθ (N.c 1))
  obtain ⟨t,ht,et⟩ := edge_formula z e he _ f hf
  obtain ⟨r,hr,er⟩ := change_orientation f g _ _ hf hg
  let w : Fin 2 → ℤ := ![t,-(t*r)]
  let l (i : Fin 2) := K.map (edgeEnd.{u} i)
  let c := t • cyclesMap (l 0) 0 x + (-(t*r)) • cyclesMap (l 1) 0 y
  have hc : A.homologyπ 0 b = A.homologyπ 0 c := by
    have hh : A.homologyπ 0 b = t • (edgeH 0 (X.homologyπ 0 x) - edgeH 1 (X.homologyπ 0 x)) :=
      hd.symm.trans et
    rw [hh]
    unfold c
    erw [map_add,map_zsmul,map_zsmul,← ModuleCat.comp_apply (cyclesMap (l 0) 0),
      ← homologyπ_naturality,ModuleCat.comp_apply,← ModuleCat.comp_apply (cyclesMap (l 1) 0),
      ← homologyπ_naturality,ModuleCat.comp_apply]
    exact sign_sub (edgeH 0) (edgeH 1) _ _ t r er
  obtain ⟨u,hu⟩ := absolute_filling P.sub b c hc
  let j := K.map (rimIso.{u} 0).hom
  refine ⟨w,?_,j.f 0 (A.iCycles 0 b),0,j.f 1 u,?_,?_⟩
  · intro i
    fin_cases i
    · exact ht
    · exact Int.isUnit_iff.mp (((Int.isUnit_iff.mpr ht).mul (Int.isUnit_iff.mpr hr)).neg)
  · have eq : j ≫ K.map (rim 0) = K.map P.inclusion := by
      unfold j
      rw [← K.map_comp]
      rfl
    exact hb.trans (congrArg (fun t => t.f (0 : ℤ) (A.iCycles 0 b)) eq.symm)
  · have eq (i : Fin 2) (d : X.cycles 0) :
        j.f 0 (A.iCycles 0 (cyclesMap (l i) 0 d)) =
          (K.map (enter N.D i)).f 0 (X.iCycles 0 d) := by
      have hj : l i ≫ j = K.map (enter N.D i) := by
        unfold j l edgeEnd
        rw [← K.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,hN]
      erw [← ModuleCat.comp_apply (cyclesMap (l i) 0),cyclesMap_i,ModuleCat.comp_apply]
      exact congrArg (fun t => t.f (0 : ℤ) (X.iCycles 0 d)) hj
    have hu' := congrArg (j.f 0) hu
    change j.f 0 (A.iCycles 0 b) = j.f 0 (A.iCycles 0 c + A.d 1 0 u) at hu'
    unfold c at hu'
    rw [map_add,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,
      eq,eq,hx,hy] at hu'
    rw [Fin.sum_univ_two,map_zero,add_zero]
    erw [← ModuleCat.comp_apply (j.f 1),Hom.comm,ModuleCat.comp_apply]
    exact hu'

theorem incidence_data (a : Cell B (m+1)) (η : Ori (m+1))
    (θ : Cell B m → Ori m) (hη : Fundamental (m+1) η) (hθ : ∀ c, Fundamental m (θ c)) :
    ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ), Signs N η θ w ∧ Lifts N := by
  cases m with
  | zero =>
    obtain ⟨N,hN⟩ := normalize_interval a
    obtain ⟨w,hw⟩ := interval_signs N hN η θ hη hθ
    exact ⟨2,N,w,hw,lift_normalization N⟩
  | succ m => exact positive_data a (Nat.succ_pos _) η θ hη hθ

end JointTopology.Homotopy.HAttachBoundary
end


noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ShuffleModel
open P202Specs.AlexanderWhitney
open scoped TensorProduct
universe u
namespace JointTopology.Homotopy.HAttachBoundary
open HLayer
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! The integral shuffle, including the negative degrees of the extended complexes. -/
namespace Cross
open HLayer.DiskQuotient
variable {X Y X' Y' : TopCat.{u}}
def out (X Y : TopCat.{u}) (n : ℕ) :
    Total ℤ X Y n →ₗ[ℤ] (absC (productSpace X Y)).X n :=
  (ordinaryNonnegativeIso ℤ ℤ (productSpace X Y) n).inv.hom.comp (shuffle ℤ X Y n)

lemma out_d (n : ℕ) (v : Total ℤ X Y (n+1)) :
    (absC (productSpace X Y)).d ((n+1 : ℕ) : ℤ) n (out X Y _ v) =
      out X Y n (totalBoundary ℤ X Y n v) := by
  obtain ⟨c,_,_⟩ := JointTopology.EZ.naturalComparison.{0,u} ℤ
  have h := (c X Y).fromTensor.comm (n+1) n
  rw [(c X Y).fromTensor_f,(c X Y).fromTensor_f] at h
  change (absC _).d _ _ (insertChain (shuffle ℤ X Y _ v)) = _
  rw [insert_d]
  simp only [tensorComplex,ChainComplex.of_d] at h
  exact congrArg insertChain (CategoryTheory.congr_fun h v)

def raw (X Y : TopCat.{u}) (n : ℕ) (d : Diagonal n) :
    (absC X).X d.val.1 →+ (absC Y).X d.val.2 →ₗ[ℤ] (absC (productSpace X Y)).X n :=
  let l := LinearMap.single ℤ (fun i : Diagonal n => Summand ℤ X Y i.val.1 i.val.2) d
  (curryRight ((out X Y n).comp l) (ordinaryNonnegativeIso ℤ ℤ Y d.val.2).hom.hom).toAddMonoidHom.comp
    (ordinaryNonnegativeIso ℤ ℤ X d.val.1).hom.hom.toAddMonoidHom

def mul (i j n : ℤ) (h : i+j=n) :
    (absC X).X i →+ (absC Y).X j →ₗ[ℤ] (absC (productSpace X Y)).X n :=
  match i,j,n with
  | .ofNat a, .ofNat b, .ofNat m => raw X Y m ⟨(a,b),by change (a : ℤ)+b=m at h; omega⟩
  | _,_,_ => 0

lemma mul_apply (a b n : ℕ) (h : a+b=n) (v : Chains ℤ X a) (z : Chains ℤ Y b) :
    mul a b n (by omega) (insertChain v) (insertChain z) =
      out X Y n (Pi.single (⟨(a,b),h⟩ : Diagonal n) (v ⊗ₜ[ℤ] z)) := by
  change out X Y n (Pi.single (⟨(a,b),h⟩ : Diagonal n)
    ((ordinaryNonnegativeIso ℤ ℤ X a).hom ((ordinaryNonnegativeIso ℤ ℤ X a).inv v) ⊗ₜ[ℤ]
    (ordinaryNonnegativeIso ℤ ℤ Y b).hom ((ordinaryNonnegativeIso ℤ ℤ Y b).inv z))) = _
  rw [← ModuleCat.comp_apply,Iso.inv_hom_id,← ModuleCat.comp_apply,Iso.inv_hom_id]
  rfl

lemma mul_insert (a b : ℕ) (v : Chains ℤ X a) (z : Chains ℤ Y b) :
    mul a b ((a+b : ℕ) : ℤ) (by omega) (insertChain v) (insertChain z) =
      insertChain (shuffleComponent ℤ X Y a b (v ⊗ₜ[ℤ] z)) := by
  rw [mul_apply a b (a+b) rfl,← shuffle_pure]
  rfl

lemma map_insert (f : X ⟶ X') (a : ℕ) (x : Chains ℤ X a) :
    ((ordinaryFunctor ℤ ℤ).map f).f a (insertChain x) = insertChain ((chainMap ℤ ℤ f).f a x) :=
  CategoryTheory.congr_fun (P202.CupProduct.ordinary_chainMap_degree ℤ f a) x

lemma natural (f : X ⟶ X') (g : Y ⟶ Y') (i j n : ℤ) (h : i+j=n)
    (x : (absC X).X i) (y : (absC Y).X j) :
    ((ordinaryFunctor ℤ ℤ).map (productMap f g)).f n (mul i j n h x y) =
      mul i j n h (((ordinaryFunctor ℤ ℤ).map f).f i x)
        (((ordinaryFunctor ℤ ℤ).map g).f j y) := by
  by_cases hi : i < 0
  · rw [abs_zero hi x]; simp
  by_cases hj : j < 0
  · rw [abs_zero hj y]; simp
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain rfl := (show n = ((a+b : ℕ) : ℤ) by omega)
  obtain ⟨v,rfl⟩ := insert_surj X a x
  obtain ⟨z,rfl⟩ := insert_surj Y b y
  obtain ⟨c,_,hn⟩ := JointTopology.EZ.naturalComparison.{0,u} ℤ
  have e := hn f g (a+b)
  rw [(c X Y).fromTensor_f,(c X' Y').fromTensor_f] at e
  have e' := DFunLike.congr_fun e (pureTotal v z)
  change (chainMap ℤ ℤ (productMap f g)).f (a+b) (shuffle ℤ X Y _ (pureTotal v z)) =
    shuffle ℤ X' Y' _ (totalMap ℤ f g _ (pureTotal v z)) at e'
  unfold pureTotal at e'
  rw [P202.EZTensorHomotopy.totalMap_single,TensorProduct.map_tmul] at e'
  rw [map_insert f, map_insert g, mul_apply a b (a+b) rfl, mul_apply a b (a+b) rfl]
  change ((ordinaryFunctor ℤ ℤ).map (productMap f g)).f _ (insertChain
    (shuffle ℤ X Y _ (pureTotal v z))) = _
  rw [map_insert]
  exact congrArg insertChain e'

open P202.ShuffleBoundary (totalBoundary_single_positive totalBoundary_single_zero_left
  totalBoundary_single_zero_right)
lemma diff (i j n k l m : ℤ) (h : i+j=n) (hi : k+1=i) (hj : l+1=j) (hn : m+1=n)
    (x : (absC X).X i) (y : (absC Y).X j) :
    (absC (productSpace X Y)).d n m (mul i j n h x y) =
      mul k j m (by omega) ((absC X).d i k x) y +
      parity i • mul i l m (by omega) x ((absC Y).d j l y) := by
  by_cases ha : i < 0
  · rw [abs_zero ha x]; simp [zsmul_zero]
  by_cases hb : j < 0
  · rw [abs_zero hb y]; simp [zsmul_zero]
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain ⟨v,rfl⟩ := insert_surj X a x
  obtain ⟨z,rfl⟩ := insert_surj Y b y
  rcases a with _|a <;> rcases b with _|b
  · exact (ModuleCat.subsingleton_of_isZero
      (P202.SingularChains.ordinary_negative_chains ℤ ℤ _ m (by omega))).elim _ _
  · obtain rfl := (show n = ((b+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = (b : ℤ) by omega)
    obtain rfl := (show l = (b : ℤ) by omega)
    rw [abs_zero (show k < 0 by omega) ((absC X).d (0 : ℕ) k (insertChain v)),
      map_zero,LinearMap.zero_apply,zero_add,mul_apply 0 (b+1) (b+1) (by omega),out_d,
      totalBoundary_single_zero_left,insert_d,mul_apply 0 b b (by omega),
      show parity (0 : ℕ) = 1 by rfl,one_zsmul]
    rfl
  · obtain rfl := (show n = ((a+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = (a : ℤ) by omega)
    obtain rfl := (show k = (a : ℤ) by omega)
    rw [abs_zero (show l < 0 by omega) ((absC Y).d (0 : ℕ) l (insertChain z)),map_zero,
      zsmul_zero,add_zero,mul_apply (a+1) 0 (a+1) rfl,out_d,totalBoundary_single_zero_right,
      insert_d,mul_apply a 0 a rfl]
    rfl
  · obtain rfl := (show n = ((a+b+1+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show m = ((a+b+1 : ℕ) : ℤ) by omega)
    obtain rfl := (show k = (a : ℤ) by omega)
    obtain rfl := (show l = (b : ℤ) by omega)
    rw [mul_apply (a+1) (b+1) (a+b+1+1) (by omega),out_d,
      totalBoundary_single_positive,map_add,map_zsmul,insert_d,insert_d,
      mul_apply a (b+1) (a+b+1) (by omega),mul_apply (a+1) b (a+b+1) (by omega)]
    rfl

end Cross

/-! Degree minus one maps and their homotopies in the shifted grading. -/
open CategoryTheory.Limits
namespace Cross
open Incidence.Splitting
variable {A B D : Cplx.{u}}
abbrev Level (A B : Cplx.{u}) := ∀ j : ℤ, A.X j ⟶ B.X j
abbrev Down (A B : Cplx.{u}) := ∀ j : ℤ, A.X (j+1) ⟶ B.X j

def defect (L : Level A B) : Down A B :=
  fun j => L (j+1) ≫ B.d (j+1) j - A.d (j+1) j ≫ L j

def post (F : Down A B) (g : B ⟶ D) : Down A D := fun j => F j ≫ g.f j
lemma post_comp {E : Cplx.{u}} (F : Down A B) (g : B ⟶ D) (h : D ⟶ E) :
    post (post F g) h = post F (g ≫ h) := by
  funext j; simp only [post,comp_f,Category.assoc]
lemma post_defect (L : Level A B) (g : B ⟶ D) :
    post (defect L) g = defect (A := A) (B := D) (fun j => L j ≫ g.f j) := by
  funext j; simp only [post,defect,Preadditive.sub_comp,Category.assoc,g.comm]
lemma post_sub (F G : Down A B) (h : B ⟶ D) :
    post (F-G) h = post F h - post G h := by
  funext j; exact Preadditive.sub_comp _ _ _
def Same (F G : Down A B) := ∃ L : Level A B, F-G = defect L
def Closed (F : Down A B) := ∀ j, F (j+1) ≫ B.d (j+1) j +
    A.d (j+1+1) (j+1) ≫ F j = 0

lemma Same.trans {F G H : Down A B} (e : Same F G) (e' : Same G H) : Same F H := by
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := e'
  refine ⟨u+v,?_⟩
  rw [← sub_add_sub_cancel F G H,hu,hv]
  funext j
  simp only [Pi.add_apply,defect,Preadditive.add_comp,Preadditive.comp_add]
  abel

lemma Same.after {F G : Down A B} (e : Same F G) (h : B ⟶ D) :
    Same (post F h) (post G h) := by
  obtain ⟨u,hu⟩ := e
  exact ⟨_,by rw [← post_sub,hu,post_defect]⟩

lemma Same.sum {n : ℕ} (F G : Fin n → Down A B) (s : Fin n → ℤ)
    (e : ∀ i, Same (F i) (G i)) : Same (∑ i, s i • F i) (∑ i, s i • G i) := by
  unfold Same at e
  choose L h using e
  refine ⟨∑ i, s i • L i,?_⟩
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub,h]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,defect,Preadditive.sum_comp,Preadditive.comp_sum,
    Preadditive.zsmul_comp,Preadditive.comp_zsmul,zsmul_sub,Finset.sum_sub_distrib]

lemma Closed.homotopic {F : Down A B} (e : Closed F) {g h : B ⟶ D} (u : Homotopy g h) :
    Same (post F g) (post F h) := by
  let L : Level A D := fun j => (A.XIsoOfEq (show j=j-1+1 by omega)).hom ≫
    F (j-1) ≫ u.hom (j-1) j
  have hl (j : ℤ) : L (j+1) = F j ≫ u.hom j (j+1) := by
    suffices ∀ k (hk : j+1=k+1), (A.XIsoOfEq hk).hom ≫ F k ≫ u.hom k (j+1) = F j ≫ u.hom j (j+1) from this (j+1-1) (by omega)
    intro k hk
    obtain rfl : k = j := by omega
    simp
  refine ⟨L,?_⟩
  funext j
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  have hc := u.comm (i+1)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1+1) (i+1) by simp)] at hc
  have he := eq_neg_of_add_eq_zero_left (e i)
  simp only [Pi.sub_apply,post,defect,hl,hc,Preadditive.comp_add,add_sub_cancel_right,
    Category.assoc]
  rw [← Category.assoc,he,Preadditive.neg_comp,Category.assoc]
  abel

variable {X Y X' Y' : TopCat.{u}}

def top (Y : TopCat.{u}) (p : ℕ) (x : (absC X).X p) :
    Level (shifted p Y) (absC (productSpace X Y)) :=
  fun j => ModuleCat.ofHom (mul p (j-p) j (by omega) x)

def op (Y : TopCat.{u}) (m : ℕ) :
    (absC X).X m →+ Down (shifted (m+1) Y) (absC (productSpace X Y)) where
  toFun x j := ModuleCat.ofHom (mul m (j+1-((m+1 : ℕ) : ℤ)) j (by omega) x)
  map_zero' := by funext j; rw [map_zero]; rfl
  map_add' x y := by funext j; rw [map_add]; rfl

lemma diff_top (m : ℕ) (v : (absC X).X ((m+1 : ℕ) : ℤ)) :
    defect (top Y (m+1) v) = op Y m ((absC X).d _ m v) := by
  funext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let p := m+1
  change (absC (productSpace X Y)).d (j+1) j (mul p (j+1-p) (j+1) _ v y) -
    mul p (j-p) j _ v (((-1 : ℤ)^p) • (absC Y).d (j+1-p) (j-p) y) =
    mul m (j+1-p) j _ ((absC X).d _ m v) y
  rw [diff _ _ _ m (j-p) j _ (by unfold p; omega) (by omega) rfl,
    map_zsmul,show parity (p : ℤ) = (-1 : ℤ)^p by rfl,add_sub_cancel_right]

lemma op_left (m : ℕ) (f : X ⟶ X') (x : (absC X).X m) :
    op Y m ((K.map f).f m x) = post (op Y m x) (K.map (productMap f (𝟙 Y))) := by
  funext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  have h := natural f (𝟙 Y) m (j+1-((m+1 : ℕ) : ℤ)) j (by omega) x y
  rw [CategoryTheory.Functor.map_id,id_f,ModuleCat.id_apply] at h
  exact h.symm

lemma op_right (m : ℕ) (g : Y ⟶ Y') (x : (absC X).X m) (j : ℤ) :
    post (op Y m x) (K.map (productMap (𝟙 X) g)) j =
    shiftedMove m g j ≫ top Y' m x j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  have h := natural (𝟙 X) g m (j+1-((m+1 : ℕ) : ℤ)) j (by omega) x y
  rw [CategoryTheory.Functor.map_id,id_f,ModuleCat.id_apply] at h
  refine h.trans ?_
  suffices ∀ k (hk : k = j-m) (z : (absC Y).X k),
      mul m k j (by omega) x ((K.map g).f k z) =
      mul m (j-m) j (by omega) x ((K.map g).f _ (((absC Y).XIsoOfEq hk).hom z)) from
    this _ (by omega) y
  intro k hk z
  subst k
  rfl

lemma top_apply (p q : ℕ) (v : Chains ℤ X p) (z : Chains ℤ Y q) :
    top Y p (insertChain v) ((p+q : ℕ) : ℤ)
      (((absC Y).XIsoOfEq (show (q : ℤ) = ((p+q : ℕ) : ℤ)-p by omega)).hom (insertChain z)) =
    insertChain (shuffleComponent ℤ X Y p q (v ⊗ₜ[ℤ] z)) := by
  suffices ∀ k (hk : (q : ℤ) = k),
      mul p k ((p+q : ℕ) : ℤ) (by omega) (insertChain v)
        (((absC Y).XIsoOfEq hk).hom (insertChain z)) =
      insertChain (shuffleComponent ℤ X Y p q (v ⊗ₜ[ℤ] z)) from this _ (by omega)
  intro k hk
  subst k
  exact mul_insert _ _ _ _


lemma op_closed (m : ℕ) (x : (absC X).X m) (f : absC (productSpace X Y) ⟶ D)
    (h : ∀ (k j : ℤ) (hj : (m : ℤ)-1+k=j) (y : (absC Y).X k),
      f.f j (mul _ _ _ hj ((absC X).d m (m-1) x) y) = 0) :
    Closed (post (op Y m x) f) := by
  intro j
  unfold post
  rw [Category.assoc,f.comm,← Category.assoc,← Category.assoc,
    ← Preadditive.add_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let p : ℤ := ((m+1 : ℕ) : ℤ)
  let k := j+1+1-p
  let l := j+1-p
  change f.f j ((absC (productSpace X Y)).d (j+1) j (mul m k (j+1) _ x y) +
    mul m l j _ x (((-1 : ℤ)^(m+1)) • (absC Y).d k l y)) = 0
  have hs : parity (m : ℤ) = (-1 : ℤ)^m := rfl
  rw [diff _ _ _ (m-1) l j _ (by omega) (by unfold l k; omega) rfl,
    hs,map_zsmul,pow_succ,mul_neg_one,neg_zsmul,add_assoc,add_neg_cancel,add_zero]
  exact h _ _ _ _

lemma vanish_map {P : Pair.{u}} (f : X ⟶ P.space) (hf : ∀ x, f x ∈ P.subspace) :
    K.map f ≫ projection K P = 0 := by
  let l : X ⟶ P.sub := TopCat.ofHom ⟨fun x => ⟨f x,hf x⟩,f.hom.continuous.subtype_mk _⟩
  have he : f = l ≫ P.inclusion := rfl
  rw [he,K.map_comp,Category.assoc,show K.map P.inclusion ≫ projection K P = 0 from
    (sequence K P).zero,comp_zero]

lemma rel_closed (m : ℕ) (P : Pair.{u}) (x : (absC P.space).X m)
    (r : (absC P.sub).X ((m : ℤ)-1)) (hr : (absC P.space).d m (m-1) x = (K.map P.inclusion).f _ r)
    (Y : TopCat.{u}) (f : absC (productSpace P.space Y) ⟶ D)
    (hf : K.map (productMap P.inclusion (𝟙 Y)) ≫ f = 0) :
    Closed (post (op Y m x) f) := by
  refine op_closed m x f ?_
  intro k j hj y
  have e := natural P.inclusion (𝟙 Y) _ _ _ hj r y
  rw [CategoryTheory.Functor.map_id,id_f,ModuleCat.id_apply] at e
  erw [hr,← e,← ModuleCat.comp_apply]
  exact CategoryTheory.congr_fun (congrArg (fun t => t.f j) hf) _

lemma disk_closed (m : ℕ) (η : Ori m) (hη : Fundamental m η) (Y : TopCat.{u}) :
    Closed (post (op Y m (insertChain (raiseChain m η))) (projection K (diskProduct m Y))) := by
  obtain ⟨z,_,hz,_⟩ := raised_primitive.{u} m η hη
  obtain ⟨r,hr⟩ := hz.boundary
  exact rel_closed m (disk m) (insertChain (raiseChain m η)) r hr Y
    (projection K (diskProduct m Y)) (vanish_map (P := diskProduct m Y)
      (productMap (disk m).inclusion (𝟙 Y)) (fun z => z.1.property))

lemma sphere_closed (m : ℕ) (η : Ori (m+1)) (b : (absC (S.{u} m)).X m)
    (h : (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m (insertChain (raiseChain (m+1) η)) =
      (K.map (rim m)).f m b) (Y : TopCat.{u}) :
    Closed (op Y m b) := by
  have hd : (absC (S m)).d m (m-1) b = 0 := by
    let g := K.map (rimIso.{u} m).inv
    have he : K.map (rim.{u} m) = g ≫ K.map (disk (m+1)).inclusion := by
      unfold g
      rw [← K.map_comp]
      rfl
    have hi : Function.Injective ((K.map (rim.{u} m)).f ((m : ℤ)-1)) := by
      rw [he,comp_f]
      exact (exactAt (disk (m+1)) _).1.comp
        ((ModuleCat.mono_iff_injective (g.f _)).mp inferInstance)
    apply hi
    erw [map_zero,← ModuleCat.comp_apply,← Hom.comm,ModuleCat.comp_apply,← h,
      ← ModuleCat.comp_apply,d_comp_d]
    rfl
  have hc := op_closed m b (𝟙 (absC (productSpace (S m) Y)))
    (by intro k j hj y; rw [hd,map_zero,LinearMap.zero_apply,map_zero])
  have hid : post (op Y m b) (𝟙 _) = op Y m b := by funext i; simp [post]
  rw [hid] at hc
  exact hc

end Cross

/-! Split the sphere product by the signed chain equation and discard the complement. -/
open CategoryTheory.Limits
namespace Cross
open Incidence.Splitting
variable {A B D : Cplx.{u}} {X Y Z W : TopCat.{u}} {n m : ℕ}
def postAdd (A : Cplx.{u}) (g : B ⟶ D) : Down A B →+ Down A D where
  toFun F := post F g
  map_zero' := by funext j; exact zero_comp
  map_add' F G := by funext j; simp only [post,Pi.add_apply,Preadditive.add_comp]

lemma filling (m : ℕ) (Y : TopCat.{u}) (x : (absC X).X m)
    (v : (absC X).X ((m : ℤ)+1)) :
    Same (op Y m (x + (absC X).d _ m v)) (op Y m x) := by
  revert v
  rw [← show ((m+1 : ℕ) : ℤ) = m+1 by omega]
  intro v
  refine ⟨top Y (m+1) v,?_⟩
  rw [map_add,add_sub_cancel_left,diff_top]

lemma split_sum (m : ℕ) (b : (K.obj X).X m)
    (a : Fin n → (Z ⟶ X)) (x : Fin n → (absC Z).X m) (w : Fin n → ℤ)
    (l : W ⟶ X) (r : (absC W).X m) (v : (K.obj X).X ((m : ℤ)+1))
    (hb : b = (∑ i, w i • (K.map (a i)).f m (x i)) +
      (K.map l).f m r + (K.obj X).d _ m v)
    (f : absC (productSpace X Y) ⟶ D) (hf : K.map (productMap l (𝟙 Y)) ≫ f = 0) :
    Same (post (op Y m b) f)
      (∑ i, w i • post (op Y m (x i)) (K.map (productMap (a i) (𝟙 Y)) ≫ f)) := by
  rw [hb]
  have hr : post (post (op Y m r) (K.map (productMap l (𝟙 Y)))) f = 0 := by
    rw [post_comp,hf]
    funext j
    simp only [post,zero_f,comp_zero,Pi.zero_apply]
  have eq : post (op Y m ((∑ i, w i • (K.map (a i)).f m (x i)) + (K.map l).f m r)) f =
      ∑ i, w i • post (op Y m (x i)) (K.map (productMap (a i) (𝟙 Y)) ≫ f) := by
    change postAdd _ f _ = _
    rw [map_add,map_add,op_left,show postAdd _ f (post (op Y m r) _) = 0 from hr,add_zero,
      map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,op_left]
    exact congrArg (w i • ·) (post_comp _ _ _)
  rw [← eq]
  exact (filling m Y _ v).after f

lemma pair_prism {P Q : Pair.{u}} (f g : P ⟶ Q)
    (H : P202Specs.PrismHomotopy.PairHomotopy g f)
    (F : Down A (absC P.space)) (hc : Closed (post F (projection K P))) :
    Same (post F (K.map f.map ≫ projection K Q))
      (post F (K.map g.map ≫ projection K Q)) := by
  obtain ⟨_,_,h,_⟩ := P202.PrismHomotopy.relative ℤ ℤ H
  rw [← projection_map,← projection_map,← post_comp,← post_comp]
  exact hc.homotopic h

end Cross

/-! Lift the normalization and contract the disk parameter while fixing the target coordinate. -/
namespace Geometry
open HCG HReplacements.Spec C4_2.Spec C4_2
open Incidence Incidence.Splitting P202Specs.PrismHomotopy
open scoped unitInterval
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) {m n : ℕ} {a : Cell B (m+1)}

lemma productGenerated (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [CompactlyGeneratedSpace Y] :
    CompactlyGeneratedSpace (X × Y) := by
  let := HCGMaps.generatedProduct Y X
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ f test
  have h : Continuous (f ∘ Prod.swap : Y × X → Z) :=
    continuous_from_uCompactlyGeneratedSpace.{u} _ fun K k =>
      test K ⟨_,continuous_swap.comp k.continuous⟩
  exact h.comp continuous_swap

lemma fixed_paths {Z : TopCat.{u}} [CompactlyGeneratedSpace Z]
    (m : ℕ) (e : Z → E) (he : Continuous e)
    (b : Z → B) (hb : ∀ z, b z ∈ skeletonLT B (m+1))
    {w v : ∀ z, Path (s (e z)) (b z)} (h : Deform w v)
    (f g : Z ⟶ (layer s m).space)
    (hf : ∀ z, (forgetK (pack s (e z) (w z))).val = (f z).val)
    (hg : ∀ z, (forgetK (pack s (e z) (v z))).val = (g z).val) :
    ∃ H : TopCat.Homotopy f g, ∀ t z, pathProj s (H (t,z)).val = b z := by
  let := HCGMaps.generatedProduct (↥Z) I
  let R (z : Z) (p : Path (s (e z)) (b z)) : (layer s m).space :=
    ⟨(forgetK (pack s (e z) p)).val,by
      rw [(forgetK (pack s (e z) p)).property]
      exact hb z⟩
  have hh : ContinuousMap.HomotopicWith f.hom g.hom
      (fun F => ∀ z, pathProj s (F z).val = b z) := by
    refine C4_2.realize h R ?_ _ _ (fun z => Subtype.ext (hf z)) (fun z => Subtype.ext (hg z))
      (fun z y => pathProj s y.val = b z) (fun z p => (forgetK (pack s (e z) p)).property)
    intro W hW
    apply Continuous.subtype_mk
    exact continuousPack s (he.comp continuous_fst) hW
  obtain ⟨H⟩ := hh
  exact ⟨H.toHomotopy,H.prop'⟩

abbrev source (a : Cell B (m+1)) := fiber s (m+1) a
abbrev boundarySpace (a : Cell B (m+1)) := productSpace (S m) (source s a)
abbrev center (a : Cell B (m+1)) := characteristic B (m+1) a (origin _)

lemma sphere_gen (a : Cell B (m+1)) : CompactlyGeneratedSpace (boundarySpace s a) :=
  productGenerated (ULift.{u} (Sphere (m+1))) (hofib s (center a))

variable (N : Normalization a n)

def original (a : Cell B (m+1)) : boundarySpace s a ⟶ (layer s m).space := by
  let f := productMap (rim m) (𝟙 (source s a)) ≫ (diskMap s _ a).map
  have h (z : boundarySpace s a) : pathProj s (f z).val ∈ skeletonLT B (m+1) := by
    change pathProj s (appendSpoke s _ a (boundaryInclusion _ z.1.down) z.2) ∈ _
    rw [endpoint_appendSpoke]
    exact CWStructure.boundary_lands _ a (Set.mem_univ z.1.down)
  exact TopCat.ofHom ⟨fun z => ⟨(f z).val,h z⟩,(continuous_subtype_val.comp f.hom.continuous).subtype_mk _⟩

def lifted (z : boundarySpace s a) (t : I) : (layer s m).space :=
  ⟨(forgetK (move s (sweep N z.1.down t) z.2)).val,by
    rw [(forgetK (move s (sweep N z.1.down t) z.2)).property]
    exact N.stays _⟩

lemma lifted_cont :
    Continuous (fun q : (boundarySpace s a) × I => lifted s N q.1 q.2) := by
  let := sphere_gen s a
  let := HCGMaps.generatedProduct (↥(boundarySpace s a)) I
  apply Continuous.subtype_mk
  refine continuousMove s (X := (boundarySpace s a) × I) (b := fun _ => center a)
    (fun q => q.1.2)
    (continuous_subtype_val.comp (HReplacements.continuous_forgetK.comp continuous_fst.snd))
    (g := fun q => sweep N q.1.1.down q.2) ?_
  have h := (sweep_continuous N).comp
    (((continuous_uliftDown.comp (continuous_fst.fst.fst :
      Continuous (fun q : ((boundarySpace s a) × I) × I => q.1.1.1))).prodMk
        continuous_fst.snd).prodMk continuous_snd)
  exact h

def atTime (t : I) : boundarySpace s a ⟶ (layer s m).space :=
  TopCat.ofHom ⟨fun z => lifted s N z t,by
    have hc : Continuous (fun z : boundarySpace s a => (z,t)) := continuous_id.prodMk continuous_const
    have e := (lifted_cont s N).comp hc
    exact e⟩

lemma sphere_homotopy : Nonempty (TopCat.Homotopy (original s a) (atTime s N 1)) := by
  let Z := boundarySpace s a
  let := sphere_gen s a
  let x : Z → hofib s (center a) := fun z => z.2
  have hx : Continuous fun z => (forgetK (x z)).val :=
    continuous_subtype_val.comp (HReplacements.continuous_forgetK.comp continuous_snd)
  let w := fun z : Z => spoke (m+1) a (boundaryInclusion _ z.1.down)
  have hsp : Continuous (fun z : Z => boundaryInclusion _ z.1.down) :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).subtype_mk _
  have hw := jointSpoke (m+1) a hsp
  have hd := (jointTrack s x hx).left hw.unit
  obtain ⟨H,_⟩ := fixed_paths s (Z := Z) m (fun z => pathSource s (forgetK (x z)).val)
    ((HReplacements.continuous_pathSource s).comp hx) (fun z => boundaryMap B _ a z.1.down)
    (fun z => CWStructure.boundary_lands _ a (Set.mem_univ z.1.down)) hd
    (atTime s N 0) (original s a) (by
      intro z
      rw [← sweep_start N z.1.down]
      rfl) (fun _ => rfl)
  have hcont := (lifted_cont s N).comp (continuous_swap (X := I) (Y := ↥Z))
  let G : TopCat.Homotopy (atTime s N 0) (atTime s N 1) :=
    ⟨⟨fun q => lifted s N q.2 q.1,hcont⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact ⟨H.symm.trans G⟩

omit [CWStructure B] in
lemma deform_family {Z : Type u} [TopologicalSpace Z] {b c : Z → B}
    (W : ∀ z, I → Path (b z) (c z))
    (h : Continuous fun q : (Z × I) × I => W q.1.1 q.1.2 q.2) :
    Deform (fun z => W z 0) (fun z => W z 1) := by
  let H (z : Z) : (W z 0).Homotopy (W z 1) :=
    { toFun := fun p => W z p.1 p.2
      continuous_toFun := h.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        rcases hx with rfl | hx
        · exact (W z t).source.trans (W z 0).source.symm
        · obtain rfl : x = 1 := hx
          exact (W z t).target.trans (W z 0).target.symm }
  exact ⟨H,h⟩

variable (i : Fin n)

def transport : source s a ⟶ fiber s m (N.c i) :=
  TopCat.ofHom (transportMap s (route N i))

abbrev pieceSource (a : Cell B (m+1)) := diskProduct m (source s a)

def standard : pieceSource s a ⟶ layer s m :=
  ⟨productMap (𝟙 (bigDisk m)) (transport s N i) ≫ (diskMap s m (N.c i)).map,
   fun _ hx => (diskMap s m (N.c i)).mapsTo hx⟩

lemma boundary_mem (c : Cell B m) (z : Disk m) (hz : ‖z.val‖ = 1) :
    characteristic B m c z ∈ skeletonLT B m := by
  have hx : z.val ∈ Sphere m := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  exact CWStructure.boundary_lands m c (Set.mem_univ ⟨_,hx⟩)

def normalized : pieceSource s a ⟶ layer s m where
  map := productMap (enter N.D i) (𝟙 (source s a)) ≫ atTime s N 1
  mapsTo := by
    intro z hz
    change pathProj s (forgetK (move s (sweep N (N.D.param i z.1.down) 1) z.2)).val ∈ skeletonLT B m
    rw [(forgetK (move s (sweep N (N.D.param i z.1.down) 1) z.2)).property,N.piece]
    exact boundary_mem _ _ hz

lemma rest_zero (z : productSpace (restPair.{u} N.D).sub (source s a)) :
    (productMap (restPair N.D).inclusion (𝟙 (source s a)) ≫ atTime s N 1) z ∈
      (layer s m).subspace := by
  change pathProj s (forgetK (move s (sweep N z.1.val.down 1) z.2)).val ∈ skeletonLT B m
  rw [(forgetK (move s (sweep N z.1.val.down 1) z.2)).property]
  exact N.rest _ z.1.property

lemma disk_homotopy : Nonempty (PairHomotopy (standard s N i) (normalized s N i)) := by
  let Z := (pieceSource s a).space
  letI : CompactlyGeneratedSpace Z :=
    productGenerated (ULift.{u} (Disk m)) (hofib s (center a))
  let x : Z → hofib s (center a) := fun z => z.2
  have hx : Continuous fun z => (forgetK (x z)).val :=
    continuous_subtype_val.comp (HReplacements.continuous_forgetK.comp continuous_snd)
  let d : Z → ↥(Disk m) := fun z => z.1.down
  have hd : Continuous d := continuous_uliftDown.comp continuous_fst
  let b := fun z => characteristic B m (N.c i) (d z)
  let u := fun z : Z => spoke m (N.c i) (d z)
  let v : ∀ z, Path (center a) (b z) := fun z =>
    (sweep N (N.D.param i (d z)) 1).cast rfl (N.piece i (d z)).symm
  have hv : Joint v := by
    have h : Continuous (N.D.param i : ↥(Disk m) → ↥(Sphere (m+1))) := (N.D.param i).continuous
    have e : Continuous (fun q : Z × I => (((N.D.param i (d q.1), (1 : I)),q.2) :
        (↥(Sphere (m+1)) × I) × I)) :=
      (((h.comp hd).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
    have hh := (sweep_continuous N).comp e
    exact hh
  have hW : Continuous fun q : (Z × I) × I => freeze N i (d q.1.1) q.1.2 q.2 := by
    have he : Continuous (fun q : (Z × I) × I => ((d q.1.1,q.1.2),q.2)) :=
      ((hd.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
    have hh := (freeze_continuous N i).comp he
    exact hh
  have hf : Deform (fun z => (route N i).trans (u z))
      (fun z => (v z).trans (Path.refl (b z))) := by
    have h := deform_family (b := fun _ : Z => center a) (c := b)
      (fun z t => freeze N i (d z) t) hW
    simp only [freeze_center,freeze_outer] at h
    exact h
  have ht := jointTrack s x hx
  have e := (ht.assoc (fixedJoint (route N i)) (jointSpoke m (N.c i) hd)).trans
    (ht.left (hf.trans hv.unit))
  obtain ⟨H,hH⟩ := fixed_paths s (Z := Z) m (fun z => pathSource s (forgetK (x z)).val)
    ((HReplacements.continuous_pathSource s).comp hx) b
    (fun z => (diskToSkeleton B CWStructure.boundary_lands m (N.c i) (d z)).property)
    e (standard s N i).map (normalized s N i).map (fun _ => rfl) (fun _ => rfl)
  refine ⟨⟨H,?_⟩⟩
  intro t z
  change pathProj s (H (t,z.val)).val ∈ skeletonLT B m
  rw [hH]
  exact boundary_mem (N.c i) (d z.val) z.property

end Geometry

/-! The defect of the graded lift and the transport formula. -/
open Incidence Incidence.Splitting JointTopology.Homotopy.HAttachBoundary.Cross Geometry
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) {m n : ℕ} {a : Cell B (m+1)}

def diskLift {p : ℕ} (c : Cell B p) (η : Ori p) : Lift s c :=
  fun j => top (fiber s p c) p (insertChain (raiseChain p η)) j ≫
    (K.map (diskMap s p c).map).f j

lemma diskLift_product {p : ℕ} (c : Cell B p) (η : Ori p) :
    ProductLift s c η (diskLift s c η) := by
  refine ⟨diskMap s p c,diskMap_formula s p c,?_⟩
  intro q z
  unfold diskLift
  erw [ModuleCat.comp_apply,top_apply]
  rfl

abbrev Dom (a : Cell B (m+1)) := shifted (m+1) (source s a)

def connecting (a : Cell B (m+1)) (b : C (S.{u} m) m) :
    Down (Dom s a) (absC (layer s m).space) :=
  post (op (source s a) m b) (K.map (original s a))

lemma connecting_eq (η : Ori (m+1)) (b : C (S.{u} m) m)
    (hb : (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m (insertChain (raiseChain (m+1) η)) =
      (K.map (rim m)).f m b) :
    defect (A := Dom s a) (B := absC (layer s (m+1)).space) (diskLift s a η) =
      post (connecting s a b) (K.map (inclusionStage s m)) := by
  have e := post_defect (top (source s a) (m+1) (insertChain (raiseChain (m+1) η)))
    (K.map (diskMap s (m+1) a).map)
  rw [diff_top,hb,op_left,post_comp,← K.map_comp] at e
  unfold connecting
  rw [post_comp,← K.map_comp]
  exact e.symm

variable (N : Normalization a n)

def term (θ : Cell B m → Ori m) (i : Fin n) :
    Down (Dom s a) (relC (layer s m)) :=
  fun j => shiftedMove m (Geometry.transport s N i) j ≫
    diskLift s (N.c i) (θ (N.c i)) j ≫ proj (layer s m) j

lemma standard_term (θ : Cell B m → Ori m) (i : Fin n) :
    post (op (source s a) m (insertChain (raiseChain m (θ (N.c i)))))
      (K.map (standard s N i).map ≫ projection K (layer s m)) =
      term s N θ i := by
  change post _ (K.map (productMap (𝟙 (bigDisk m)) (Geometry.transport s N i) ≫
    (diskMap s m (N.c i)).map) ≫ _) = _
  rw [K.map_comp,Category.assoc,← post_comp]
  funext j
  rw [show ∀ {A B D : Cplx.{u}} (F : Down A B) (g : B ⟶ D) (k : ℤ),
    post F g k = F k ≫ g.f k from fun _ _ _ => rfl,op_right]
  simp only [term,diskLift,proj,comp_f,Category.assoc]

lemma piece_prism (θ : Cell B m → Ori m) (hθ : ∀ c, Fundamental m (θ c)) (i : Fin n) :
    Same (post (op (source s a) m (insertChain (raiseChain m (θ (N.c i)))))
        (K.map (productMap (enter N.D i) (𝟙 (source s a))) ≫
          K.map (atTime s N 1) ≫ projection K (layer s m))) (term s N θ i) := by
  rw [← standard_term,← Category.assoc,← K.map_comp]
  obtain ⟨H⟩ := Geometry.disk_homotopy s N i
  exact pair_prism (normalized s N i) (standard s N i) H _
    (disk_closed m _ (hθ (N.c i)) (source s a))

lemma comparison (η : Ori (m+1)) (θ : Cell B m → Ori m) (hθ : ∀ c, Fundamental m (θ c))
    (w : Fin n → ℤ) (h : Signs N η θ w) : Comparison s N w η θ := by
  obtain ⟨_,b,r,v,hb,hs⟩ := h
  let X := source s a
  let P := layer s m
  let π := projection K P
  let g := K.map (atTime s N 1) ≫ π
  have hzero : K.map (productMap (restPair N.D).inclusion (𝟙 X)) ≫ g = 0 := by
    unfold g
    rw [← Category.assoc,← K.map_comp]
    exact vanish_map (P := P) _ (Geometry.rest_zero s N)
  have hsum := split_sum m b (fun i => enter N.D i)
    (fun i => insertChain (raiseChain m (θ (N.c i)))) w (restPair N.D).inclusion r v hs g hzero
  obtain ⟨H⟩ := sphere_homotopy s N
  have he := ((sphere_closed m η b hb X).homotopic
    (P202.PrismHomotopy.ordinaryPrism ℤ ℤ H.symm)).after π
  rw [post_comp (op X m b) (K.map (atTime s N 1))] at he
  have ht := (he.trans hsum).trans (Same.sum _ _ w (piece_prism s N θ hθ))
  obtain ⟨L,hL⟩ := ht
  refine ⟨diskLift s a η,fun c => diskLift s c (θ c),Geometry.transport s N,connecting s a b,L,
    diskLift_product s a η,fun c => diskLift_product s c (θ c),fun _ _ => rfl,fun j => ⟨?_,?_⟩⟩
  · exact congrFun (connecting_eq s (a := a) η b hb) j
  · have eq := congrFun hL j
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] at eq
    exact eq

theorem attachBoundary : result.{u} := by
  intro B _ _ m a η θ hη hθ
  obtain ⟨n,N,w,h,hL⟩ := incidence_data a η θ hη hθ
  exact ⟨n,N,w,h,hL,fun {_} _ s => comparison s N η θ hθ w h⟩

end JointTopology.Homotopy.HAttachBoundary
end
