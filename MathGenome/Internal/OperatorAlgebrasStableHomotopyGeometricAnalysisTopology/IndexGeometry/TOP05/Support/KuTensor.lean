import Mathlib.RingTheory.Flat.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.KuTensor
open OrthogonalSpec ConfigurationSpec AssemblySpec StableGrass BundleKSpec ConnectiveSpec
open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev W := Fin 2 → I
abbrev Sq (Z : Type) [TopologicalSpace Z] :=
  ↥(GenLoop (Fin 2) _ (ContinuousMap.const Z (level 2).point))
abbrev Cl (Z : Type) [TopologicalSpace Z] :=
  HomotopyGroup (Fin 2) _ (ContinuousMap.const Z (level 2).point)
variable {Z X Y : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
def cls (p : Sq Z) : Cl Z := Quotient.mk' p
def cat (g k : C(Z,D)) : C(Z,D) :=
  ⟨fun z => (asPath (g z)).trans (asPath (k z)),
    Path.continuous_trans.comp (g.continuous.prodMk k.continuous)⟩

lemma ev : Continuous (fun z : D × I => asPath z.1 z.2) :=
  (continuous_eval : Continuous (fun z : Path (level 1).point (level 1).point × I => z.1 z.2))

variable {a : Action} {v : IsSpectrum (diagram a)} (m : Mult a v)
variable [CompactSpace Z] [T2Space Z]
def cross (g k : C(Z,D)) : Sq Z := by
  let F : C(W × Z,level 1 × level 1) :=
    ⟨fun p => (asPath (g p.2) (p.1 0), asPath (k p.2) (p.1 1)),
      (ev.comp ((g.continuous.comp continuous_snd).prodMk ((continuous_apply 0).comp continuous_fst))).prodMk
      (ev.comp ((k.continuous.comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_fst)))⟩
  let G : C(W × Z,level 2) :=
    ⟨_, (m.cont 1 1).comp (continuous_to_kification (K := CompHaus.of (W × Z)) F)⟩
  refine ⟨G.curry, ?_⟩
  rintro w ⟨i,hi⟩
  apply ContinuousMap.ext
  intro z
  change m.pair 1 1 (asPath (g z) (w 0)) (asPath (k z) (w 1)) = (level 2).point
  fin_cases i
  · change w 0 = 0 ∨ w 0 = 1 at hi
    rcases hi with h|h <;> rw [h] <;> simp only [Path.source,Path.target] <;> exact m.left _ _ _
  · change w 1 = 0 ∨ w 1 = 1 at hi
    rcases hi with h|h <;> rw [h] <;> simp only [Path.source,Path.target] <;> exact m.right _ _ _

def susp (a : Action) (v : IsSpectrum (diagram a)) (g : C(Z,D)) : Sq Z := by
  let G : C(W × Z,level 2) :=
    ⟨fun p => a (circle 1 (p.1 0)) (asPath (g p.2) (p.1 1)),
      (v.continuous 1 2).comp (((continuous_circle 1).comp ((continuous_apply 0).comp continuous_fst)).prodMk
        (ev.comp ((g.continuous.comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_fst))))⟩
  refine ⟨G.curry, ?_⟩
  rintro w ⟨i,hi⟩
  apply ContinuousMap.ext
  intro z
  change a (circle 1 (w 0)) (asPath (g z) (w 1)) = (level 2).point
  fin_cases i
  · change w 0 = 0 ∨ w 0 = 1 at hi
    have h : circle 1 (w 0) = ∞ := by rcases hi with h|h <;> rw [h] <;> norm_num [circle]
    rw [h]; exact v.infinity _ _ _
  · change w 1 = 0 ∨ w 1 = 1 at hi
    rcases hi with h|h <;> rw [h] <;> simp only [Path.source,Path.target] <;> exact v.based _

lemma cat_cls (F : C(Z,D) → Sq Z) (i : Fin 2)
    (B : W → Z → level 1 → level 2)
    (hb : ∀ w z u x, B (Function.update w i u) z x = B w z x)
    (hf : ∀ g w z, F g w z = B w z (asPath (g z) (w i))) (g k : C(Z,D)) :
    cls (F (cat g k)) = cls (F k) * cls (F g) := by
  suffices F (cat g k) = GenLoop.transAt i (F g) (F k) by
    rw [this]
    exact (HomotopyGroup.mul_spec (i := i)).symm
  apply GenLoop.ext
  intro w
  apply ContinuousMap.ext
  intro z
  change F (cat g k) w z = (if (w i : ℝ) ≤ 1/2 then
    F g (Function.update w i (Set.projIcc 0 1 zero_le_one (2 * w i))) else
    F k (Function.update w i (Set.projIcc 0 1 zero_le_one (2 * w i - 1)))) z
  rw [hf]
  change B w z (((asPath (g z)).trans (asPath (k z))) (w i)) = _
  rw [Path.trans_apply]
  split_ifs
  · rw [hf,hb,Function.update_self,Set.projIcc_of_mem _ (show 2 * (w i : ℝ) ∈ I by
      constructor <;> linarith [(w i).property.1])]
  · rw [hf,hb,Function.update_self,Set.projIcc_of_mem _ (show 2 * (w i : ℝ) - 1 ∈ I by
      constructor <;> linarith [(w i).property.2])]

lemma cross_left (g h k : C(Z,D)) :
    cls (cross m (cat g h) k) = cls (cross m h k) * cls (cross m g k) :=
  cat_cls (fun b => cross m b k) 0 (fun w z x => m.pair 1 1 x (asPath (k z) (w 1)))
    (by intros; rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]) (by intros; rfl) g h

lemma cross_right (g h k : C(Z,D)) :
    cls (cross m g (cat h k)) = cls (cross m g k) * cls (cross m g h) :=
  cat_cls (cross m g) 1 (fun w z x => m.pair 1 1 (asPath (g z) (w 0)) x)
    (by intros; rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]) (by intros; rfl) h k

lemma susp_cat (a : Action) (v : IsSpectrum (diagram a)) (g h : C(Z,D)) :
    cls (susp a v (cat g h)) = cls (susp a v h) * cls (susp a v g) :=
  cat_cls (susp a v) 1 (fun w _ x => a (circle 1 (w 0)) x)
    (by intros; rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]) (by intros; rfl) g h

lemma vary (P : Sq (I × Z)) (p q : Sq Z)
    (hp : ∀ w z, P w (0,z) = p w z) (hq : ∀ w z, P w (1,z) = q w z) :
    cls p = cls q := by
  let G : C((I × W) × Z,level 2) :=
    ⟨fun x => P x.1.2 (x.1.1,x.2), P.val.uncurry.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))⟩
  apply Quotient.sound
  refine ⟨⟨⟨G.curry,fun w => ContinuousMap.ext (hp w),fun w => ContinuousMap.ext (hq w)⟩,?_⟩⟩
  intro t w hw
  apply ContinuousMap.ext
  intro z
  change P w (t,z) = p w z
  rw [GenLoop.boundary P w hw,GenLoop.boundary p w hw]
  rfl


lemma cross_congr {g g' k k' : C(Z,D)} (hg : g.Homotopic g') (hk : k.Homotopic k') :
    cls (cross m g k) = cls (cross m g' k') := by
  obtain ⟨G⟩ := hg
  obtain ⟨K⟩ := hk
  apply vary (cross m G.toContinuousMap K.toContinuousMap)
  all_goals
    intro w z
    change m.pair 1 1 (asPath (G (_,z)) (w 0)) (asPath (K (_,z)) (w 1)) = _
    simp only [G.apply_zero,G.apply_one,K.apply_zero,K.apply_one]
    rfl

lemma susp_congr (a : Action) (v : IsSpectrum (diagram a)) {g k : C(Z,D)}
    (h : g.Homotopic k) : cls (susp a v g) = cls (susp a v k) := by
  obtain ⟨G⟩ := h
  apply vary (susp a v G.toContinuousMap)
  all_goals
    intro w z
    change a (circle 1 (w 0)) (asPath (G (_,z)) (w 1)) = _
    simp only [G.apply_zero,G.apply_one]
    rfl

def unpack (p : Sq Z) : C(Z × I × I,level 2) :=
  ⟨fun x => p ![x.2.1,x.2.2] x.1, p.val.uncurry.continuous.comp
    ((continuous_pi (fun i : Fin 2 => by fin_cases i <;>
      first | exact continuous_snd.fst | exact continuous_snd.snd)).prodMk continuous_fst)⟩

lemma unpack_eq {p q : Sq Z} (h : cls p = cls q) :
    (unpack p).HomotopicRel (unpack q)
      {z | z.1 ∈ (∅ : Set Z) ∨ z.2.1 = 0 ∨ z.2.1 = 1 ∨ z.2.2 = 0 ∨ z.2.2 = 1} := by
  have he : GenLoop.Homotopic p q := Quotient.exact h
  obtain ⟨H⟩ := he
  let G : C(I × Z × I × I,level 2) :=
    ⟨fun x => H (x.1,![x.2.2.1,x.2.2.2]) x.2.1, H.toHomotopy.toContinuousMap.uncurry.continuous.comp
      ((continuous_fst.prodMk (continuous_pi (fun i : Fin 2 => by fin_cases i <;>
        first | exact continuous_snd.snd.fst | exact continuous_snd.snd.snd))).prodMk continuous_snd.fst)⟩
  refine ⟨⟨⟨G,?_,?_⟩,?_⟩⟩
  · intro x
    exact congrArg (fun f => f x.1) (H.apply_zero ![x.2.1,x.2.2])
  · intro x
    exact congrArg (fun f => f x.1) (H.apply_one ![x.2.1,x.2.2])
  · intro u x hx
    apply congrArg (fun f : C(Z,level 2) => f x.1) (H.eq_fst u (x := ![x.2.1,x.2.2]) ?_)
    rcases hx with h|h|h|h|h
    · cases h
    · exact ⟨0,.inl h⟩
    · exact ⟨0,.inr h⟩
    · exact ⟨1,.inl h⟩
    · exact ⟨1,.inr h⟩

variable {R : Test} {d : C(PowerSpec.M,D)}
lemma extend (Cz : Classifies R d Z) (F : C(Z,D) → Cl Z)
    (cc : ∀ g k, ContinuousMap.Homotopic g k → F g = F k)
    (add : ∀ g k, F (cat g k) = F k * F g)
    (T : K0 Z →+ K0 Z)
    (base : ∀ (E : PlaneBundle ℂ Z) N (j : Emb E N) g, Single j g →
      ∀ l, R Z (T (ofBundle E)) l → F (d.comp g) = cls (susp a v l))
    (b : K0 Z) (g l : C(Z,D)) (hg : R Z b g) (hl : R Z (T b) l) :
    F g = cls (susp a v l) := by
  obtain ⟨E,n,h⟩ := BundleGroup.normal b
  let A := PlaneBundle.trivial ℂ Z n
  have he : b + ofBundle A = ofBundle E := sub_eq_iff_eq_add.mp h.symm |>.symm
  have surj := Cz.1
  obtain ⟨_,_,eq,_,rep,sum,_⟩ := Cz
  obtain ⟨N,j,x,hx⟩ := (rep E).1
  obtain ⟨M,i,y,hy⟩ := (rep A).1
  have hr := ((rep A).2 M i).2 y hy
  obtain ⟨k,hk⟩ := surj (T (ofBundle A))
  have hs := sum _ _ _ _ hg hr (cat g (d.comp y)) (fun _ => rfl)
  have ht := sum _ _ _ _ hl hk (cat l k) (fun _ => rfl)
  rw [← map_add,he] at ht
  have hu := cc _ _ ((eq _ _ _ _ hs (((rep E).2 N j).2 x hx)).mp he)
  rw [add,base E N j x hx _ ht,susp_cat,base A M i y hy _ hk] at hu
  exact mul_left_cancel hu


def Planes {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (d : C(PowerSpec.M,D)) : Prop :=
  ∀ (E F : PlaneBundle ℂ Z) N M (i : Emb E N) (j : Emb F M) g k,
    Single i g → Single j k →
    ∃ L, ∃ b : Emb (E.tensor F) L, ∃ u, Single b u ∧
      cls (cross m (d.comp g) (d.comp k)) = cls (susp a v (d.comp u))

lemma virtual_product {t : Products.Binary.{0}} (ht : Products.TensorRing t)
    (cz : Classifies R d Z) (hp : Planes (Z := Z) m d)
    (b c : K0 Z) (g k l : C(Z,D)) (hg : R Z b g) (hk : R Z c k)
    (hl : R Z (t Z b c) l) :
    cls (cross m g k) = cls (susp a v l) := by
  rw [ht.comm] at hl
  refine extend cz (fun x => cls (cross m x k))
    (fun _ _ h => cross_congr m h (.refl k)) (fun x y => cross_left m x y k)
    (t Z c) ?_ b g l hg hl
  intro E N i x hx r hr
  rw [ht.comm] at hr
  refine extend cz (fun y => cls (cross m (d.comp x) y))
    (fun _ _ h => cross_congr m (.refl _) h) (cross_right m (d.comp x))
    (t Z (ofBundle E)) ?_ c k r hk hr
  intro F M j y hy s hs
  rw [ht.tensor] at hs
  obtain ⟨L,b',u,hu,e⟩ := hp E F N M i j x y hx hy
  rw [e]
  apply susp_congr
  exact (cz.2.2.1 _ _ _ _ (((cz.2.2.2.2.1 _).2 L b').2 u hu) hs).mp rfl

lemma of_planes {t : Products.Binary.{0}} (ht : Products.TensorRing t)
    (classify : ∀ (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A],
      FinCW A → Classifies R d A)
    (prod : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      [CompactSpace X] [CompactSpace Y], FinCW X → FinCW Y → FinCW (X × Y))
    (planes : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z],
      FinCW Z → Planes (Z := Z) m d) :
    KuTensorSpec.Unbased a v m R t := by
  intro X Y _ _ _ _ _ _ hx hy p q hp hq b c g k hg hk
  have hz := prod hx hy
  have cz := classify _ hz
  obtain ⟨l,hl⟩ := cz.1 (t _ (p b) (q c))
  have h₁ := (classify _ hx).2.2.2.2.2.2.1 _ hz _ _ hp _ _ hg
  have h₂ := (classify _ hy).2.2.2.2.2.2.1 _ hz _ _ hq _ _ hk
  have e := virtual_product m ht cz (planes _ hz) _ _ _ _ _ h₁ h₂ hl
  exact ⟨l,hl,_,_,fun _ _ _ _ => rfl,fun _ _ _ => rfl,unpack_eq e⟩


namespace Cells
open P202.Cellular P202.Topology.DiskCylinder Set Topology

set_option maxHeartbeats 800000 in
lemma disks (m n : ℕ) :
    ∃ (e : Disk (m+n) ≃ₜ Disk m × Disk n) (f : OpenDisk (m+n) ≃ₜ OpenDisk m × OpenDisk n),
    ∀ x, e (interiorInclusion _ x) =
      (interiorInclusion _ (f x).1,interiorInclusion _ (f x).2) := by
  induction n with
  | zero =>
    letI : Unique (Disk 0) := ⟨⟨⟨0,by simp⟩⟩,fun _ => Subsingleton.elim _ _⟩
    letI : Unique (OpenDisk 0) := ⟨⟨⟨0,by simp⟩⟩,fun _ => Subsingleton.elim _ _⟩
    exact ⟨(Homeomorph.prodUnique _ _).symm,(Homeomorph.prodUnique _ _).symm,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,f,h⟩ := ih
    refine ⟨(parametrization (m+n)).trans ((e.prodCongr (.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr (parametrization n).symm))),
      (interiorParametrization (m+n)).trans ((f.prodCongr (.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr (interiorParametrization n).symm))),?_⟩
    intro x
    let y := interiorParametrization (m+n) x
    change ((e (interiorInclusion _ y.1)).1,(parametrization n).symm
      ((e (interiorInclusion _ y.1)).2,y.2.val)) =
      (interiorInclusion _ (f y.1).1,interiorInclusion _ ((interiorParametrization n).symm
        ((f y.1).2,y.2)))
    rw [h]
    apply Prod.ext rfl
    apply (parametrization n).injective
    change parametrization n ((parametrization n).symm (interiorInclusion _ (f y.1).2,y.2.val)) = parametrization n (interiorInclusion _ ((interiorParametrization n).symm ((f y.1).2,y.2))) 
    rw [Homeomorph.apply_symm_apply,← interiorParametrization_val,Homeomorph.apply_symm_apply]

variable [T2Space X] [T2Space Y]
lemma finish [CellStructure X] [Finite (Σ n, Cell X n)]
    (hi : ∀ n (c : Cell X n), IsEmbedding (interiorMap X n c))
    (hd : (univ : Set (Σ n, Cell X n)).PairwiseDisjoint (fun c => openCell X c.1 c.2))
    (hc : ∀ x : X, ∃ n, ∃ c : Cell X n, x ∈ openCell X n c)
    (hb : ∀ n (c : Cell X n), MapsTo (boundaryMap X n c) univ (skeletonLT X n)) :
    FinCW X := by
  classical
  letI := Fintype.ofFinite (Σ n, Cell X n)
  have cov : ⋃ (n : ℕ) (c : Cell X n), openCell X n c = univ := by
    ext x
    simpa using hc x
  refine ⟨P202.Topology.cwStructureOfWeak hi hd cov hb ?_ ?_,(inferInstance : Finite (Σ n, Cell X n))⟩
  · intro n c
    refine ⟨Finset.univ,fun x _ => ?_⟩
    obtain ⟨k,i,h⟩ := hc x
    exact mem_iUnion₂.mpr ⟨⟨k,i⟩,Finset.mem_univ _,h⟩
  intro B
  refine ⟨fun h n i => h.preimage (characteristic X n i).continuous,fun h => ?_⟩
  have eq : B = ⋃ i : Σ n, Cell X n,
      characteristic X _ i.2 '' (characteristic X _ i.2 ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,c,y,rfl⟩ := hc x
      exact mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion _ y,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    ((h _ i.2).isCompact.image (characteristic X _ i.2).continuous).isClosed

variable [CWStructure X] [CWStructure Y]
abbrev Idx (X : Type) [TopologicalSpace X] [CWStructure X] := Σ n, Cell X n
abbrev PC (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    (k : ℕ) := {p : Idx X × Idx Y // p.1.1 + p.2.1 = k}
def pc {k : ℕ} (c : PC X Y k) : C(Disk k,X × Y) := by
  obtain ⟨⟨⟨m,i⟩,⟨n,j⟩⟩,rfl⟩ := c
  exact ⟨_,((characteristic X _ i).continuous.prodMap
    (characteristic Y _ j).continuous).comp (disks m n).choose.continuous⟩

@[instance_reducible] def cells (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X] [CWStructure Y] :
    CellStructure (X × Y) := ⟨PC X Y,fun _ => pc⟩
attribute [local instance] cells

lemma interior (m n : ℕ) (i : Cell X m) (j : Cell Y n) :
    interiorMap (X × Y) (m+n) (⟨(⟨m,i⟩,⟨n,j⟩),rfl⟩ : PC X Y (m+n)) =
      Prod.map (interiorMap X m i) (interiorMap Y n j) ∘ (disks m n).choose_spec.choose := by
  funext x
  change Prod.map (characteristic X m i) (characteristic Y n j)
    ((disks m n).choose (interiorInclusion _ x)) = _
  rw [(disks m n).choose_spec.choose_spec]
  rfl

lemma mem (m n : ℕ) (i : Cell X m) (j : Cell Y n) (z : X × Y) :
    z ∈ openCell (X × Y) (m+n) (⟨(⟨m,i⟩,⟨n,j⟩),rfl⟩ : PC X Y (m+n)) ↔
    z.1 ∈ openCell X m i ∧ z.2 ∈ openCell Y n j := by
  rw [openCell,interior]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨w,hw⟩ := (disks m n).choose_spec.choose.surjective (x,y)
    exact ⟨w,by rw [Function.comp_apply,hw]; exact Prod.ext hx hy⟩

lemma face {m : ℕ} (i : Cell X m) (x : Disk m) :
    ∃ r, ∃ c : Cell X r, characteristic X _ i x ∈ openCell X r c ∧ r ≤ m ∧
      (r = m → ∃ y, interiorInclusion m y = x) := by
  rcases (Metric.mem_closedBall.mp x.property).lt_or_eq with h|h
  · exact ⟨m,i,⟨⟨x.val,Metric.mem_ball.mpr h⟩,rfl⟩,le_rfl,fun _ => ⟨⟨x.val,Metric.mem_ball.mpr h⟩,rfl⟩⟩
  · have H := CWStructure.boundary_lands m i (mem_univ (⟨x.val,Metric.mem_sphere.mpr h⟩ : P202.Cellular.Sphere m))
    simp only [skeletonLT,mem_iUnion] at H
    obtain ⟨r,hr,c,hc⟩ := H
    exact ⟨r,c,hc,hr.le,fun e => (hr.ne e).elim⟩

lemma product [Finite (Idx X)] [Finite (Idx Y)] : FinCW (X × Y) := by
  let ix : (Σ k, PC X Y k) → Idx X × Idx Y := fun p => p.2.val
  have inj : Function.Injective ix := by
    rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩ (h : a = b)
    subst b
    rfl
  letI : Finite (Σ k, PC X Y k) := Finite.of_injective ix inj
  apply finish (X := X × Y)
  · rintro _ ⟨⟨⟨m,i⟩,⟨n,j⟩⟩,rfl⟩
    rw [interior]
    exact ((CWStructure.interior_embedding m i).prodMap
      (CWStructure.interior_embedding n j)).comp (disks m n).choose_spec.choose.isEmbedding
  · rintro ⟨_,⟨⟨⟨m,i⟩,⟨n,j⟩⟩,rfl⟩⟩ _ ⟨_,⟨⟨⟨r,b⟩,⟨s,c⟩⟩,rfl⟩⟩ _ h
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨hx,hy⟩ := (mem m n i j z).mp hz
    obtain ⟨hu,hv⟩ := (mem r s b c z).mp hw
    apply h
    apply inj
    exact Prod.ext
      ((CWStructure.disjoint_interiors (X := X)).elim_set (mem_univ (⟨m,i⟩ : Idx X)) (mem_univ (⟨r,b⟩ : Idx X)) _ hx hu)
      ((CWStructure.disjoint_interiors (X := Y)).elim_set (mem_univ (⟨n,j⟩ : Idx Y)) (mem_univ (⟨s,c⟩ : Idx Y)) _ hy hv)
  · intro z
    have hx := CWStructure.cover (X := X) ▸ (mem_univ z.1)
    have hy := CWStructure.cover (X := Y) ▸ (mem_univ z.2)
    simp only [mem_iUnion] at hx hy
    obtain ⟨m,i,hx⟩ := hx
    obtain ⟨n,j,hy⟩ := hy
    exact ⟨_,_,(mem m n i j z).mpr ⟨hx,hy⟩⟩
  · rintro _ ⟨⟨⟨m,i⟩,⟨n,j⟩⟩,rfl⟩ w _
    let u := (disks m n).choose (boundaryInclusion _ w)
    obtain ⟨r,b,hb,hr,hr'⟩ := face i u.1
    obtain ⟨s,c,hc,hs,hs'⟩ := face j u.2
    have h : r+s < m+n := by
      by_contra h
      obtain ⟨x,hx⟩ := hr' (by omega)
      obtain ⟨y,hy⟩ := hs' (by omega)
      obtain ⟨z,hz⟩ := (disks m n).choose_spec.choose.surjective (x,y)
      have e : interiorInclusion _ z = boundaryInclusion _ w := by
        apply (disks m n).choose.injective
        rw [(disks m n).choose_spec.choose_spec,hz]
        exact Prod.ext hx hy
      have he : z.val = w.val := congrArg Subtype.val e
      exact (Metric.mem_ball.mp z.property).ne (he ▸ Metric.mem_sphere.mp w.property)
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨_,(mem r s b c
      (characteristic X m i u.1,characteristic Y n j u.2)).mpr ⟨hb,hc⟩⟩⟩⟩
end Cells

lemma finite_prod [T2Space X] [T2Space Y] (hx : FinCW X) (hy : FinCW Y) : FinCW (X × Y) := by
  obtain ⟨cx,fx⟩ := hx
  obtain ⟨cy,fy⟩ := hy
  exact Cells.product


section Motion
open PowerAssembly
abbrev U2 := PowerSpec.Config (PowerSpec.sphere 2)
abbrev zero2 := PowerSpec.empty (PowerSpec.sphere 2)
lemma fixed (H : Motion) (t : I) : H.run t zero2 = zero2 := by
  apply at_injective
  funext x
  change PowerSpec.fiber (H.raw t _) x = _
  rw [H.fiber_raw t _ x le_rfl]
  change (PowerSpec.atLabel zero2 x).map _ = PowerSpec.atLabel zero2 x
  rw [at_empty,Submodule.map_bot]

variable (e : ℕ ≃ Exps 2) (s : OnePoint (V 2) ≃ₜ PowerSpec.sphere 2)
  (hs : s ∞ = (PowerSpec.sphere 2).point)
abbrev enc := Assembly.homeo e s hs
lemma enc_empty : enc e s hs (level 2).point = zero2 := (Assembly.identify e s hs).point_eq

def track (p : Sq Z) (H : Motion) : Sq (I × Z) := by
  let E := enc e s hs
  let f : C(W × I × Z,level 2) :=
    ⟨fun x => E.symm (H.run x.2.1 (E (p x.1 x.2.2))),
      E.symm.continuous.comp (H.continuous_run.comp (continuous_snd.fst.prodMk
        (E.continuous.comp (p.val.uncurry.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))))⟩
  refine ⟨f.curry,?_⟩
  intro w hw
  apply ContinuousMap.ext
  intro x
  change E.symm (H.run x.1 (E (p w x.2))) = (level 2).point
  rw [GenLoop.boundary p w hw,ContinuousMap.const_apply,enc_empty,fixed,← enc_empty e s hs]
  exact E.symm_apply_apply _

include hs in
lemma move_cls (p q : Sq Z) (h : ∀ w z x, (atLabel (q w z) x).map (coords e) =
    ((atLabel (p w z) x).map (coords e)).map (PowerSpec.block 0)) : cls p = cls q := by
  let E := enc e s hs
  have endpt (w z) : turn.run 0 (E (p w z)) = E (q w z) := by
    apply Assembly.power_ext s hs
    intro x
    rw [turn_zero]
    exact ((congrArg (Submodule.map (PowerSpec.block 0))
      (Assembly.at_encode e s hs (p w z) x)).trans (h w z x).symm).trans
        (Assembly.at_encode e s hs (q w z) x).symm
  let r : Sq Z := by
    let f : C(W × Z,level 2) :=
      ⟨fun x => E.symm (shift.run 1 (E (p x.1 x.2))),
        E.symm.continuous.comp (shift.continuous_run.comp
          (continuous_const.prodMk (E.continuous.comp p.val.uncurry.continuous)))⟩
    refine ⟨f.curry,?_⟩
    intro w hw
    apply ContinuousMap.ext
    intro z
    exact DFunLike.congr_fun (GenLoop.boundary (track e s hs p shift) w hw) (1,z)
  refine (vary (track e s hs p shift) p r ?_ (fun _ _ => rfl)).trans
    (vary (track e s hs p turn) q r ?_ ?_).symm
  · intro w z
    change E.symm (shift.run 0 (E (p w z))) = _
    rw [shift_zero]; exact E.symm_apply_apply _
  · intro w z
    change E.symm (turn.run 0 (E (p w z))) = _
    rw [endpt]; exact E.symm_apply_apply _
  · intro w z
    change E.symm (turn.run 1 (E (p w z))) = _
    rw [turn_one]
    rfl
end Motion


section Tensor
open scoped TensorProduct
open PlaneBundle Transport BundleGroup ProductOperator
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
abbrev A (n : ℕ) := Fin n → ℂ
variable {N M L : ℕ} {E F : PlaneBundle ℂ Z}
def lin (i : Emb E N) (j : Emb F M) (z : Z) :
    (E.tensor F).Fiber z →ₗ[ℂ] A N ⊗[ℂ] A M :=
  (TensorProduct.map (i.i z) (j.i z)).comp (E.tensorEquiv F z).symm.toLinearMap

lemma lin_inj (i : Emb E N) (j : Emb F M) (z : Z) : Function.Injective (lin i j z) :=
  (TensorProduct.map_injective_of_flat_flat _ _ (i.inj z) (j.inj z)).comp
    (E.tensorEquiv F z).symm.injective

lemma lin_cont (i : Emb E N) (j : Emb F M) (B : A N ⊗[ℂ] A M →ₗ[ℂ] A L) :
    Continuous fun p : (E.tensor F).Total =>
      B (lin i j ((E.tensor F).proj p) ((E.tensor F).vector p)) := by
  let x := (E.tensor F).proj
  have hx : Continuous x := proj_cont _
  let f := fun p => B.comp (lin i j (x p))
  apply (trivialGood L x hx _).mp
  refine good_test (E := E.tensor F) (F := .trivial ℂ Z L) hx hx f ?_ _ (taut _)
  intro p v
  obtain ⟨u,rfl⟩ := (E.tensorEquiv F (x p)).surjective v
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨r,hr,er⟩ := good_through (E := E) hx p a
    obtain ⟨s,hs,es⟩ := good_through (E := F) hx p b
    refine ⟨_,tensor_cont E F x hx r s hr hs,by rw [er,es],?_⟩
    apply (trivialGood L x hx _).mpr
    change Continuous fun t => B (TensorProduct.map (i.i (x t)) (j.i (x t)) ((E.tensorEquiv F (x t)).symm (E.tensorEquiv F (x t) (r t ⊗ₜ[ℂ] s t))))
    simp only [LinearEquiv.symm_apply_apply,TensorProduct.map_tmul]
    let C : A N →ₗ[ℂ] A M →L[ℂ] A L :=
      LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.curry B)
    exact (C.continuous_of_finiteDimensional.comp (i.good x r hr)).clm_apply (j.good x s hs)
  | add u v hu hv =>
    obtain ⟨a,ha,ea,ca⟩ := hu
    obtain ⟨b,hb,eb,cb⟩ := hv
    refine ⟨_,good_add hx ha hb,?_,?_⟩
    · rw [ea,eb,map_add]
    · simp only [map_add]
      exact good_add hx ca cb

open GrassSpec (pad)
def load (e : ℕ ≃ Exps 1) (n : ℕ) : A n →ₗ[ℂ] Sym 1 where
  toFun u := Assembly.decode e n (pad u)
  map_add' := by
    intro u w
    apply Assembly.inj_coord e
    have h (v : A n) : coords e (Assembly.decode e n (pad v)) = pad v :=
      Assembly.decode_coord e (fun i hi => by simp [pad,not_lt.mpr hi])
    rw [map_add,h,h,h]
    funext i
    simp [pad]
    split <;> simp
  map_smul' := by
    intro r u
    apply Assembly.inj_coord e
    have h (v : A n) : coords e (Assembly.decode e n (pad v)) = pad v :=
      Assembly.decode_coord e (fun i hi => by simp [pad,not_lt.mpr hi])
    rw [map_smul,h,h]
    funext i
    simp [pad]

lemma load_eq (e : ℕ ≃ Exps 1) (v : A N) : coords e (load e N v) = pad v :=
  Assembly.decode_coord e (fun i hi => by simp [pad,not_lt.mpr hi])

lemma load_inj (e : ℕ ≃ Exps 1) (n : ℕ) : Function.Injective (load e n) := by
  intro v w h
  have he := congrArg (coords e) h
  rw [load_eq,load_eq] at he
  funext i
  simpa [pad] using congrFun he i.val

def ambient (e : ℕ ≃ Exps 1) (N M : ℕ) : A N ⊗[ℂ] A M →ₗ[ℂ] Sym 2 :=
  (Configuration.tensorEquiv 1 1).choose.toLinearMap.comp
    (TensorProduct.map (load e N) (load e M))

lemma ambient_inj (e : ℕ ≃ Exps 1) (N M : ℕ) : Function.Injective (ambient e N M) :=
  (Configuration.tensorEquiv 1 1).choose.injective.comp
    (TensorProduct.map_injective_of_flat_flat _ _ (load_inj e N) (load_inj e M))

lemma finite_cut {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (B : T →ₗ[ℂ] Sym 2) (e : ℕ ≃ Exps 2) :
    ∃ n, ∃ C : T →ₗ[ℂ] A n, ∀ x, pad (C x) = coords e (B x) := by
  classical
  let b := Module.finBasis ℂ T
  let S := Finset.univ.biUnion fun i => (B (b i)).support
  let n := Assembly.size e S
  let C : T →ₗ[ℂ] A n := LinearMap.pi fun i : Fin n =>
    (LinearMap.proj i.val).comp ((coords e).comp B)
  let P : A n →ₗ[ℂ] PowerSpec.Vec :=
    { toFun := pad
      map_add' := by intros; funext i; simp [pad]; split <;> simp
      map_smul' := by intros; funext i; simp [pad] }
  suffices P.comp C = (coords e).comp B from ⟨n,C,fun x => DFunLike.congr_fun this x⟩
  apply b.ext
  intro i
  have h : (B (b i)).support ⊆ S :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  funext k
  change pad (C (b i)) k = coords e (B (b i)) k
  by_cases hk : k < n
  · rw [pad,dite_eq_left hk]; rfl
  · rw [pad,dite_eq_right hk]; exact (Assembly.bounded e h k (not_lt.mp hk)).symm


lemma tensor_emb (i : Emb E N) (j : Emb F M) (e : ℕ ≃ Exps 1) (o : ℕ ≃ Exps 2) :
    ∃ n, ∃ b : Emb (E.tensor F) n, ∀ z v,
      pad (b.i z v) = coords o (ambient e N M (lin i j z v)) := by
  obtain ⟨n,C,h⟩ := finite_cut (ambient e N M) o
  have hc : Function.Injective C := by
    intro u w he
    apply ambient_inj e N M
    apply Assembly.inj_coord o
    rw [← h,← h,he]
  exact ⟨n,⟨fun z => C.comp (lin i j z),fun z => hc.comp (lin_inj i j z),
    lin_cont i j C⟩,fun z v => h _⟩

lemma tensor_span (i : Emb E N) (j : Emb F M) (e : ℕ ≃ Exps 1) (z : Z)
    (P Q : Submodule ℂ (Sym 1))
    (hp : ∀ p, p ∈ P ↔ ∃ u, load e N (i.i z u) = p)
    (hq : ∀ q, q ∈ Q ↔ ∃ v, load e M (j.i z v) = q) :
    Submodule.span ℂ {r | ∃ p ∈ P, ∃ q ∈ Q, ConfigurationSpec.tensor p q = r} =
      LinearMap.range ((ambient e N M).comp (lin i j z)) := by
  have key (u v) : ambient e N M (lin i j z (E.tensorEquiv F z (u ⊗ₜ[ℂ] v))) =
      ConfigurationSpec.tensor (load e N (i.i z u)) (load e M (j.i z v)) := by
    simp only [ambient,lin,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,TensorProduct.map_tmul,(Configuration.tensorEquiv 1 1).choose_spec]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp',q,hq',rfl⟩
    obtain ⟨u,rfl⟩ := (hp p).mp hp'
    obtain ⟨v,rfl⟩ := (hq q).mp hq'
    exact ⟨_,key u v⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨t,rfl⟩ := (E.tensorEquiv F z).surjective x
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add]
      exact Submodule.add_mem _ hx hy
    | tmul u v =>
      rw [LinearMap.comp_apply,key]
      exact Submodule.subset_span ⟨_,(hp _).mpr ⟨u,rfl⟩,_,(hq _).mpr ⟨v,rfl⟩,rfl⟩

open Classical in
lemma label_act (ha : Models a) (v : IsSpectrum (diagram a)) (t : I) (g : Config 1) (x : V 2) :
    atLabel (a (circle 1 t) g) x =
      if label t = OnePoint.some ((OrthogonalSpec.split 1 1 x).ofLp.1) then
        (atLabel g ((OrthogonalSpec.split 1 1 x).ofLp.2)).map (push (inclusion 1)).toLinearMap
      else ⊥ := by
  unfold label circle
  split
  next h =>
    let r := (orderIsoIooNegOneOne ℝ).symm ⟨2 * t.val - 1,h⟩
    let u := (OrthogonalSpec.split 1 1 x).ofLp.1
    let w := (OrthogonalSpec.split 1 1 x).ofLp.2
    have hu : u 0 = x 0 := rfl
    have hw : w = Assembly.tailV x := by ext i; fin_cases i; rfl
    have iff : OnePoint.some (standard 0 r).vec = OnePoint.some u ↔ r = x 0 := by
      rw [OnePoint.coe_injective.eq_iff]
      constructor
      · intro he
        rw [← hu,← he]
        simp [standard,EuclideanSpace.single]
      · intro he
        ext i
        fin_cases i
        change (standard 0 r).vec 0 = u 0
        simp [standard,EuclideanSpace.single,hu,he]
    change atLabel (a (OnePoint.some (standard 1 r)) g) x =
      if OnePoint.some (standard 0 r).vec = OnePoint.some u then
        (atLabel g w).map (push (inclusion 1)).toLinearMap else ⊥
    rw [ha,if_congr iff rfl rfl,hw]
    unfold imageAt
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun hy => ?_
      have hr := (Assembly.firstV r y).symm.trans (congrArg (fun z : V 2 => z 0) hy)
      have ht := (Assembly.tail_add r y).symm.trans (congrArg Assembly.tailV hy)
      rw [ite_eq_left hr,ht]
      exact le_rfl
    · split
      next he =>
        apply le_iSup_of_le (Assembly.tailV x)
        apply le_iSup_of_le (show (standard 1 r).vec + (standard 1 r).emb (Assembly.tailV x) = x by
          rw [he]; exact Assembly.cons_tail x)
        exact le_rfl
      next => exact bot_le
  next h =>
    have hv : a (∞ : J 1 2) g = empty 2 := v.infinity _ _ _
    rw [hv]
    have he : atLabel (empty 2) x = ⊥ := by
      change fiber _ x = ⊥
      simp [fiber]
    simp [he]


variable {e : ℕ ≃ Exps 1} {h : PowerSpec.L ≃ₜ D}
  {f : PowerSpec.Assembly (PowerSpec.sphere 0)}
abbrev chartMap (h : PowerSpec.L ≃ₜ D) (f : PowerSpec.Assembly (PowerSpec.sphere 0)) :
    C(PowerSpec.M,D) := (⟨h,h.continuous⟩ : C(PowerSpec.L,D)).comp f.hom

open Classical in
lemma single_eq (ch : Chart e h f) {i : Emb E N} {g : C(Z,PowerSpec.M)}
    (hg : Single i g) (z : Z) (t : I) (x : V 1) :
    atLabel (asPath ((chartMap h f).comp g z) t) x =
      if label t = OnePoint.some x then LinearMap.range ((load e N).comp (i.i z)) else ⊥ := by
  apply Submodule.map_injective_of_injective (Assembly.inj_coord e)
  rw [show (chartMap h f).comp g z = h (f (g z)) from rfl,ch.2]
  split
  · apply SetLike.coe_injective
    rw [hg z]
    ext u
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨_,⟨b,rfl⟩,load_eq e _⟩
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨b,(load_eq e _).symm⟩
  · rw [Submodule.map_bot]

lemma range_eq (i : Emb E N) (j : Emb F M) (b : Emb (E.tensor F) L)
    (o : ℕ ≃ Exps 2)
    (hb : ∀ z v, pad (b.i z v) = coords o (ambient e N M (lin i j z v))) (z : Z) :
    (LinearMap.range ((load e L).comp (b.i z))).map (coords e) =
    (LinearMap.range ((ambient e N M).comp (lin i j z))).map (coords o) := by
  ext u
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,((load_eq e _).trans (hb z x)).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,⟨x,rfl⟩,(load_eq e _).trans (hb z x)⟩

lemma planes (ha : Models a) (hm : ∀ i j x y, atLabel (m.pair i j x y) = productAt x y)
    (ch : Chart e h f) (cz : Classifies R (chartMap h f) Z) :
    Planes (Z := Z) m (chartMap h f) := by
  classical
  intro E F N M i j g k hg hk
  obtain ⟨o,ho⟩ := Assembly.larger e
  obtain ⟨n,b,hb⟩ := tensor_emb i j e o
  obtain ⟨u,hu⟩ := ((cz.2.2.2.2.1 _).2 n b).1
  refine ⟨n,b,u,hu,?_⟩
  obtain ⟨s,hs⟩ := Assembly.sphere_chart 2
  apply move_cls o s hs
  intro w z x
  let d := chartMap h f
  change (atLabel (a (circle 1 (w 0)) (asPath (d.comp u z) (w 1))) x).map (coords o) =
    ((atLabel (m.pair 1 1 (asPath (d.comp g z) (w 0)) (asPath (d.comp k z) (w 1))) x).map
      (coords o)).map (PowerSpec.block 0)
  rw [label_act ha v,hm]
  unfold productAt
  rw [single_eq ch hu,single_eq ch hg,single_eq ch hk]
  split_ifs
  · rw [← Submodule.map_comp,show (coords o).comp (push (inclusion 1)).toLinearMap =
        (PowerSpec.block 0).comp (coords e) from ho,Submodule.map_comp,range_eq i j b o hb z,
        tensor_span i j e z _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)]
  all_goals
    simp only [Submodule.map_bot]
    symm
    apply bot_unique
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,q,hq,rfl⟩
    first
    | rw [Submodule.mem_bot] at hp
      simp [ConfigurationSpec.tensor,hp]
    | rw [Submodule.mem_bot] at hq
      simp [ConfigurationSpec.tensor,hq]
end Tensor

theorem unbased : KuTensorSpec.unbasedType := by
  intro a v m ha hm R t hr ht
  obtain ⟨U,w,f,e,h,_,_,_,ch,cl⟩ := hr
  have classify (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (hz : FinCW Z) :
      Classifies R (chartMap h f) Z := (cl Z hz).2.2
  apply of_planes m ht classify
  · intro X Y _ _ _ _ _ _ hx hy; exact finite_prod hx hy
  · intro Z _ _ _ hz
    exact planes m ha hm ch (classify _ hz)

end IndexGeometry.TOP05.KuTensor

