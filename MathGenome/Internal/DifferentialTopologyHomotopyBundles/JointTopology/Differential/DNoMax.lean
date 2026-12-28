import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNoMax
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_8_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFillExhaust
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleDomains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace JointTopology.NoMax
open SmoothManifolds ModelData HandleData MorseData Set Filter Topology
  SmoothHandle RegularSlab InteriorInverse
universe u
variable {M : Type u} [TopologicalSpace M] {n : ℕ} {a : ModelKind}
  {S : Manifold n a M} {K L : Set M} {f : M → ℝ} {t : ℝ}
set_option maxHeartbeats 700000

lemma notExtr (hs : IsBoundaryless S) (hf : IsSmoothReal S f) {p : M}
    (hr : ¬ IsCritical S f p) : ¬ IsLocalExtr f p := by
  intro hm
  obtain ⟨e,G,h⟩ := scalarExtension hf p
  apply hr
  refine ⟨e,G,h,?_⟩
  obtain ⟨he,hp,V,hV,hv,hG,eg⟩ := h
  have src : p ∈ (ambientChart e).source := by
    refine ⟨hp,?_⟩
    by_contra hn
    exact (Set.nonempty_iff_ne_empty.mp ⟨_,(intrinsicBoundary_iff_chart S e he _ hp).mpr
      ((mem_modelFace_iff_not_mem_interior (e p)).mpr hn)⟩) hs
  let E := ambientChart e
  have hu : E.symm (E p) = p := E.left_inv src
  have mx : IsLocalExtr f (E.symm (E p)) := by rw [hu]; exact hm
  have ct := E.symm.continuousAt (E.map_source src)
  have m : IsLocalExtr G (E p) := by
    apply (mx.comp_continuous ct).congr
    filter_upwards [ct.eventually (show ∀ᶠ q in 𝓝 (E.symm (E p)), G (E q) = f q by
      rw [hu]; exact eg), E.open_target.eventually_mem (E.map_source src)] with z hz hz'
    rw [E.right_inv hz'] at hz
    exact hz.symm
  exact m.fderiv_eq_zero

lemma innerSide (hs : IsBoundaryless S) (hk : Fill.regularSide S f t K)
    {p : M} (hp : p ∈ frontier K) :
    ∀ᶠ q in 𝓝 p, q ∉ interior K ↔ t ≤ f q := by
  obtain ⟨_,he⟩ := hk.2.2 p hp
  have cf := scalarContinuous hk.1
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  have eq : ∀ᶠ y in 𝓝 q, y ∈ K ↔ f y ≤ t := hq.mono fun _ h => iff_of_eq h
  constructor
  · intro hn
    exact le_of_not_gt fun h => hn (mem_interior_iff_mem_nhds.mpr
      ((eq.and (cf.continuousAt.eventually (gt_mem_nhds h))).mono fun _ h' => h'.1.mpr h'.2.le))
  · intro h hi
    have e := le_antisymm (eq.self_of_nhds.mp (interior_subset hi)) h
    apply notExtr hs hk.1 (hk.2.1 q e)
    right
    filter_upwards [eq,mem_interior_iff_mem_nhds.mp hi] with y hy hy'
    exact (hy.mp hy').trans e.ge

lemma faceOfClopen (W : Body.{u} (n+1)) [CompactSpace W.X]
    (U : Set (boundary W.smooth)) (ho : IsClopen U) :
    ∃ (A : Closed.{u} n) (F : Face W A), range F.incl = U := by
  obtain ⟨T,hT,_⟩ := DCollar.full W
  let _ := W.smooth.topologicalManifold.hausdorff
  let _ : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  obtain ⟨R,hR,_⟩ := BoundaryRegularLevels.open_subset_embedding_boundary T U ho.2
  let A : Closed n := ⟨⟨_,.euclidean,R⟩,isCompact_iff_compactSpace.mp ho.1.isCompact,
    intrinsicBoundary_euclidean R⟩
  exact ⟨A,⟨Subtype.val,T,hT,hR,by rw [Subtype.range_val]; exact ho⟩,Subtype.range_val⟩

/-- A seam can be empty, including the initial seam. -/
def Seam (S : Manifold n a M) (f : M → ℝ) (t : ℝ) (K : Set M) : Prop :=
  IsCompact K ∧ (K = ∅ ∨ Fill.regularSide S f t K)

lemma Seam.side (hk : Seam S f t K) {x : M} (hx : x ∈ frontier K) :
    Fill.regularSide S f t K :=
  hk.2.resolve_left fun he => by simp [he] at hx

variable {s : ℝ}

lemma ends (hs : IsBoundaryless S) (hk : Seam S f s K) (hl : Seam S f t L)
    (sub : K ⊆ interior L) :
    frontier (L \ interior K) = frontier L ∪ frontier K := by
  let _ := S.topologicalManifold.hausdorff
  have ck := hk.1.isClosed
  have cl := hl.1.isClosed
  ext p
  constructor
  · intro hp
    rcases frontier_inter_subset L (interior K)ᶜ hp with h | h
    · exact .inl h.1
    · rw [frontier_compl] at h
      exact .inr (frontier_interior_subset h.2)
  rintro (hp|hp)
  · have h : p ∈ L := cl.frontier_subset hp
    exact ⟨subset_closure ⟨h,fun hi => hp.2 (sub (interior_subset hi))⟩,
      fun hi => hp.2 (interior_mono sdiff_subset hi)⟩
  · have h := hk.side hp
    have he := (h.2.2 p hp).1
    refine ⟨subset_closure ⟨interior_subset (sub (ck.frontier_subset hp)),hp.2⟩,?_⟩
    intro hi
    apply notExtr hs h.1 (h.2.1 p he)
    left
    filter_upwards [innerSide hs h hp,mem_interior_iff_mem_nhds.mp hi] with y hy hy'
    exact he.le.trans (hy.mp hy'.2)

lemma slabDomain (hs : IsBoundaryless S) (hk : Seam S f s K) (hl : Seam S f t L)
    (sub : K ⊆ interior L) : Nonempty (Domain S (L \ interior K)) := by
  let _ := S.topologicalManifold.hausdorff
  have ck := hk.1.isClosed
  apply Domains.domain (hl.1.isClosed.sdiff isOpen_interior).frontier_subset
  intro p hp
  refine ⟨by simp [hs],?_⟩
  rw [ends hs hk hl sub] at hp
  rcases hp with hp|hp
  · have h := hl.side hp
    obtain ⟨he,eq⟩ := h.2.2 p hp
    apply Domains.height h.1 (h.2.1 p he) he
    have hn : p ∈ Kᶜ := fun h => hp.2 (sub h)
    filter_upwards [eq,ck.isOpen_compl.eventually_mem hn] with y hy hn'
    exact ⟨fun h => (iff_of_eq hy).mp h.1,fun h => ⟨(iff_of_eq hy).mpr h,
      fun hi => hn' (interior_subset hi)⟩⟩
  · have h := hk.side hp
    have he := (h.2.2 p hp).1
    obtain ⟨c,g,hg⟩ := scalarExtension h.1 p
    have hd : fderiv ℝ g (c p).val ≠ 0 := fun hz => h.2.1 p he ⟨c,g,hg,hz⟩
    obtain ⟨hc,hp',U,ho,hu,hg,eg⟩ := hg
    refine ⟨c,fun z => s - g z,hc,hp',⟨U,ho.mem_nhds hu,contDiffOn_const.sub hg⟩,
      sub_eq_zero.mpr (eg.eq_of_nhds.trans he).symm,?_,?_⟩
    · rw [fderiv_const_sub]; exact neg_ne_zero.mpr hd
    · filter_upwards [innerSide hs h hp,eg,mem_interior_iff_mem_nhds.mp
        (sub (ck.frontier_subset hp))] with y hy ey hyL
      simp only [Set.mem_sdiff,hyL,true_and,ey,sub_nonpos,hy]

variable {R : Manifold (n+1) a M}

def Raw (D : Domain R (L \ interior K)) (g : D.body.X → ℝ) : Prop :=
  IsMorse D.body.smooth g ∧ (∀ x, ¬ HasIndex D.body.smooth g x 0) ∧
    MapsTo g univ (Icc 0 1) ∧ MapsTo g (boundary D.body.smooth)ᶜ (Ioo 0 1) ∧
    level g 0 = D.i ⁻¹' frontier L ∧ level g 1 = D.i ⁻¹' frontier K ∧
    IsRegularLevel D.body.smooth g 0 ∧ IsRegularLevel D.body.smooth g 1

lemma relative (rel : Contracts.relativeMorseWithoutMinimaType.{u}) (hn : 1 ≤ n)
    (hs : IsBoundaryless R) (hk : Seam R f s K) (hl : Seam R f t L)
    (sub : K ⊆ interior L)
    (hits : ∀ x ∈ L \ interior K,
      (connectedComponentIn (L \ interior K) x ∩ frontier L).Nonempty)
    (D : Domain R (L \ interior K)) : ∃ g, Raw D g := by
  let _ := R.topologicalManifold.hausdorff
  let E : D.body.X ≃ₜ (L \ interior K : Set M) :=
    D.emb.toHomeomorph.trans (Homeomorph.setCongr D.image)
  let _ : CompactSpace (L \ interior K : Set M) :=
    isCompact_iff_compactSpace.mp (hl.1.inter_right isOpen_interior.isClosed_compl)
  let _ : CompactSpace D.body.X := E.symm.compactSpace
  have face : D.i '' boundary D.body.smooth = frontier L ∪ frontier K := by
    rw [D.face,hs,inter_empty,empty_union,ends hs hk hl sub]
  let j : boundary D.body.smooth → M := D.i ∘ Subtype.val
  have cj : Continuous j := D.emb.continuous.comp continuous_subtype_val
  let U := j ⁻¹' frontier L
  let V := j ⁻¹' frontier K
  have sep : Disjoint U V := disjoint_left.mpr fun _ h h' =>
    h.2 (sub (hk.1.isClosed.frontier_subset h'))
  have cov : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    show D.i x.val ∈ frontier L ∪ frontier K
    rw [← face]
    exact mem_image_of_mem _ x.property
  have cp : IsCompl U V := ⟨sep,codisjoint_iff.mpr cov⟩
  have cu : IsClosed U := isClosed_frontier.preimage cj
  have cv : IsClosed V := isClosed_frontier.preimage cj
  obtain ⟨A,F,hF⟩ := faceOfClopen D.body U ⟨cu,by rw [← cp.symm.compl_eq]; exact cv.isOpen_compl⟩
  obtain ⟨B,G,hG⟩ := faceOfClopen D.body V ⟨cv,by rw [← cp.compl_eq]; exact cu.isOpen_compl⟩
  let C : Cobordism A B := ⟨D.body,inferInstance,F,G,by rwa [hF,hG],by rwa [hF,hG]⟩
  have lift {Z : Closed.{u} n} (J : Face D.body Z) {H : Set M}
      (eq : range J.incl = j ⁻¹' H) (le : H ⊆ frontier L ∪ frontier K) :
      range J.map = D.i ⁻¹' H := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (eq ▸ mem_range_self z : J.incl z ∈ j ⁻¹' H)
    · intro hx
      have hy := le hx
      rw [← face] at hy
      obtain ⟨y,hy,ey⟩ := hy
      have ex : y = x := D.emb.injective ey
      subst y
      have hz : (⟨x,hy⟩ : boundary D.body.smooth) ∈ range J.incl := by rw [eq]; exact hx
      obtain ⟨z,hz⟩ := hz
      exact ⟨z,congrArg Subtype.val hz⟩
  have left := lift F hF subset_union_left
  have right := lift G hG subset_union_right
  have meet (x : D.body.X) : ∃ z, F.map z ∈ connectedComponent x := by
    obtain ⟨y,hy,fy⟩ := hits (E x).val (E x).property
    rw [connectedComponentIn_eq_image (E x).property] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have he : D.i (E.symm z) = z.val := congrArg Subtype.val (E.apply_symm_apply z)
    have hz' : E.symm z ∈ range F.map := by rw [left,mem_preimage,he]; exact fy
    obtain ⟨w,hw⟩ := hz'
    refine ⟨w,?_⟩
    rw [hw]
    simpa using E.symm.continuous.mapsTo_connectedComponent (E x) hz
  obtain ⟨g,hm,h0,hb,hi,e0,e1,r0,r1⟩ := rel C hn meet
  exact ⟨g,hm,h0,hb,hi,e0.trans left,e1.trans right,r0,r1⟩

/-- Smooth Morse germ with no local maximum. -/
def Nice (S : Manifold n a M) (f : M → ℝ) (x : M) : Prop :=
  PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val f x ∧
    (IsCritical S f x → IsNondegenerateCritical S f x) ∧ ¬ IsLocalMax f x

lemma changeExt {p : M} {g : M → ℝ} {c G} (e : f =ᶠ[𝓝 p] g)
    (h : IsChartExtension S f p c G) : IsChartExtension S g p c G := by
  obtain ⟨hc,hp,U,ho,hu,hG,eg⟩ := h
  exact ⟨hc,hp,U,ho,hu,hG,eg.trans e⟩

lemma Nice.congr {x : M} {g : M → ℝ} (h : Nice S f x) (e : f =ᶠ[𝓝 x] g) :
    Nice S g x := by
  obtain ⟨⟨ct,ext⟩,nd,mx⟩ := h
  have eq : (fun y (_ : Fin 1) => f y) =ᶠ[𝓝 x] fun y _ => g y :=
    e.mono fun _ h => funext fun _ => h
  refine ⟨⟨ct.congr eq,?_⟩,?_,fun mg => mx (mg.congr e.symm)⟩
  · intro c hc hx
    obtain ⟨U,ho,hu,G,hG,he⟩ := ext c hc hx
    exact ⟨U,ho,hu,G,hG,he.trans eq⟩
  · rintro ⟨c,G,hG,hz⟩
    obtain ⟨d,H,B,⟨⟨he,hd⟩,hb⟩,hn⟩ := nd ⟨c,G,changeExt e.symm hG,hz⟩
    exact ⟨d,H,B,⟨⟨changeExt e he,hd⟩,hb⟩,hn⟩

def ringSet (K : ℕ → Set M) (i : ℕ) := K (i+1) \ interior (K i)

structure Cover (K : ℕ → Set M) : Prop where
  compact : ∀ i, IsCompact (K i)
  zero : K 0 = ∅
  step : ∀ i, K i ⊆ interior (K (i+1))
  all : ∀ x, ∃ i, x ∈ interior (K i)

namespace Cover
variable {A : ℕ → Set M} (C : Cover A)
include C

lemma mono : Monotone A :=
  monotone_nat_of_le_succ fun i => (C.step i).trans interior_subset

lemma cover (x : M) : ∃ i, x ∈ ringSet A i := by
  classical
  have ex : ∃ i, x ∈ A (i+1) := by
    obtain ⟨i,h⟩ := C.all x
    exact ⟨i,C.mono (Nat.le_succ i) (interior_subset h)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro hi
  have hx := interior_subset hi
  cases e : Nat.find ex with
  | zero => rw [e,C.zero] at hx; exact hx
  | succ j =>
    rw [e] at hx
    exact Nat.find_min ex (show j < Nat.find ex by omega) hx

lemma agree {g : ℕ → M → ℝ}
    (lo : ∀ i, ∀ x ∈ frontier (A i), g i x = i)
    (hi : ∀ i, ∀ x ∈ frontier (A (i+1)), g i x = ↑(i+1 : ℕ))
    {i j : ℕ} (ij : i ≤ j) {x : M}
    (hx : x ∈ ringSet A i) (hy : x ∈ ringSet A j) : g i x = g j x := by
  rcases ij.eq_or_lt with rfl|lt
  · rfl
  by_cases h : i+1 = j
  · subst j
    have hb : x ∈ frontier (A (i+1)) := ⟨subset_closure hx.1,hy.2⟩
    exact (hi i x hb).trans (lo _ x hb).symm
  exact (hy.2 (interior_mono (C.mono (show i+2 ≤ j by omega)) (C.step _ hx.1))).elim

lemma proper {h : M → ℝ} (ct : Continuous h)
    (bounds : ∀ i, ∀ x ∈ ringSet A i, h x ∈ Icc (i : ℝ) (i+1)) :
    BddBelow (range h) ∧ IsProper h ∧ ∀ r, IsCompact (sublevel h r) := by
  have comp (r : ℝ) : IsCompact (sublevel h r) := by
    obtain ⟨N,hN⟩ := exists_nat_gt r
    apply (C.compact N).of_isClosed_subset (isClosed_le ct continuous_const)
    intro x hx
    obtain ⟨i,hi⟩ := C.cover x
    have lt : (i : ℝ) < N := ((bounds i x hi).1.trans hx).trans_lt hN
    exact C.mono (Nat.succ_le_of_lt (by exact_mod_cast lt)) hi.1
  refine ⟨⟨0,?_⟩,?_,comp⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := C.cover x
    exact (Nat.cast_nonneg i).trans (bounds i x hi).1
  · intro U hu
    obtain ⟨r,hr⟩ := hu.bddAbove
    exact (comp r).of_isClosed_subset (hu.isClosed.preimage ct) (fun _ hx => hr hx)

end Cover

/-- On each closed slab the local formula agrees near both ends with
the respective common height germ. Values off the slab are immaterial. -/
structure Patched (S : Manifold n a M) (A : ℕ → Set M) (v : ℕ → M → ℝ)
    (i : ℕ) (g : M → ℝ) : Prop where
  bounds : ∀ x ∈ ringSet A i, g x ∈ Icc (i : ℝ) (i+1)
  inside : ∀ x ∈ interior (ringSet A i), Nice S g x
  lower : ∀ x ∈ frontier (A i), ∀ᶠ y in 𝓝 x, y ∈ ringSet A i → g y = v i y
  upper : ∀ x ∈ frontier (A (i+1)), ∀ᶠ y in 𝓝 x, y ∈ ringSet A i → g y = v (i+1) y

lemma glue {A : ℕ → Set M} (C : Cover A) {v : ℕ → M → ℝ}
    (seams : ∀ i, ∀ x ∈ frontier (A i), v i x = ↑i ∧ Nice S (v i) x)
    (patches : ∀ i, ∃ g, Patched S A v i g) :
    ∃ h : M → ℝ, IsMorse S h ∧ BddBelow (range h) ∧ IsProper h ∧
      (∀ r, IsCompact (sublevel h r)) ∧ ∀ x, ¬ IsLocalMax h x := by
  classical
  let _ := S.topologicalManifold.hausdorff
  choose g hg using patches
  have lo (i) (x) (hx : x ∈ frontier (A i)) : g i x = i := by
    have mem : x ∈ ringSet A i :=
      ⟨C.mono (Nat.le_succ i) ((C.compact i).isClosed.frontier_subset hx),hx.2⟩
    exact ((hg i).lower x hx |>.self_of_nhds mem).trans (seams i x hx).1
  have hi (i) (x) (hx : x ∈ frontier (A (i+1))) : g i x = ↑(i+1 : ℕ) := by
    have mem : x ∈ ringSet A i := ⟨(C.compact _).isClosed.frontier_subset hx,
      fun hy => hx.2 (C.step _ (interior_subset hy))⟩
    exact ((hg i).upper x hx |>.self_of_nhds mem).trans (seams _ x hx).1
  choose j hj using C.cover
  let h (x : M) := g (j x) x
  have eq (i) (x) (hx : x ∈ ringSet A i) : h x = g i x := by
    rcases le_total (j x) i with h|h
    · exact C.agree lo hi h (hj x) hx
    · exact (C.agree lo hi h hx (hj x)).symm
  have onEnd (i) (x) (hx : x ∈ frontier (A i)) : Nice S h x := by
    cases i with
    | zero => simp [C.zero] at hx
    | succ i =>
      apply (seams _ x hx).2.congr
      have out : x ∈ (A i)ᶜ := fun hy => hx.2 (C.step i hy)
      have inn := C.step _ ((C.compact _).isClosed.frontier_subset hx)
      filter_upwards [(hg i).upper x hx,(hg (i+1)).lower x hx,
        (C.compact i).isClosed.isOpen_compl.eventually_mem out,
        mem_interior_iff_mem_nhds.mp inn] with y hl hr hy hy'
      by_cases hm : y ∈ A (i+1)
      · have m : y ∈ ringSet A i := ⟨hm,fun ht => hy (interior_subset ht)⟩
        exact ((eq _ y m).trans (hl m)).symm
      · have m : y ∈ ringSet A (i+1) := ⟨hy',fun ht => hm (interior_subset ht)⟩
        exact ((eq _ y m).trans (hr m)).symm
  have good (x : M) : Nice S h x := by
    obtain ⟨i,hi⟩ := C.cover x
    by_cases hx : x ∈ A i
    · exact onEnd i x ⟨subset_closure hx,hi.2⟩
    by_cases hy : x ∈ interior (A (i+1))
    · have mem : x ∈ interior (ringSet A i) := by
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [mem_interior_iff_mem_nhds.mp hy,
          (C.compact i).isClosed.isOpen_compl.eventually_mem hx] with y h₁ h₂
        exact ⟨h₁,fun h => h₂ (interior_subset h)⟩
      apply ((hg i).inside x mem).congr
      filter_upwards [mem_interior_iff_mem_nhds.mp mem] with y h
      exact (eq i y h).symm
    exact onEnd _ x ⟨subset_closure hi.1,hy⟩
  have smooth : IsSmoothReal S h := fun x => (good x).1
  obtain ⟨b,p,c⟩ := C.proper (scalarContinuous smooth) (by
    intro i x hx; rw [eq i x hx]; exact (hg i).bounds x hx)
  exact ⟨h,⟨smooth,fun x => (good x).2.1⟩,b,p,c,fun x => (good x).2.2⟩

open private smoothAt nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
open scoped ContDiff
variable {p : M} {c : ModelData.ModelChart n a M} {G : ModelData.Euclidean n → ℝ}

lemma scalar (h : IsChartExtension S f p c G) :
    PartitionData.ScalarContDiffAt ⊤ S.smoothStructure.val f p := by
  obtain ⟨hc,hp,U,ho,hu,hG,he⟩ := h
  exact scalarContDiffAt_of_chart S.smoothStructure.property.1 hc hp ⟨U,ho,hu,G,hG,he⟩

lemma niceReg (hs : IsBoundaryless S) (h : IsChartExtension S f p c G)
    (hd : fderiv ℝ G (c p).val ≠ 0) : Nice S f p := by
  refine ⟨scalar h,?_,?_⟩
  · rintro ⟨d,H,hH⟩
    exact (hd (Hessian.change S f p c d G H hH h).1.2).elim
  · intro hm
    obtain ⟨he,hp,V,hV,hv,hG,eg⟩ := h
    have src : p ∈ (ambientChart c).source := by
      refine ⟨hp,?_⟩
      by_contra hn
      exact (Set.nonempty_iff_ne_empty.mp ⟨_,(intrinsicBoundary_iff_chart S c he _ hp).mpr
        ((mem_modelFace_iff_not_mem_interior (c p)).mpr hn)⟩) hs
    let E := ambientChart c
    have hu : E.symm (E p) = p := E.left_inv src
    have mx : IsLocalMax f (E.symm (E p)) := by rw [hu]; exact hm
    have ct := E.symm.continuousAt (E.map_source src)
    apply hd
    apply IsLocalMax.fderiv_eq_zero
    apply (mx.comp_continuous ct).congr
    filter_upwards [ct.eventually (show ∀ᶠ q in 𝓝 (E.symm (E p)), G (E q) = f q by
      rw [hu]; exact eg), E.open_target.eventually_mem (E.map_source src)] with z hz hz'
    rw [E.right_inv hz'] at hz
    exact hz.symm

lemma extAt (h : IsSmoothReal S f) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    ∃ G, IsChartExtension S f p c G := by
  obtain ⟨U,ho,hu,G,hG,he⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (h p)).2 c hc hp
  exact ⟨G,hc,hp,U,ho,hu,hG,he⟩

/-- Ambient extension of a function on a smooth domain, tested on
the subset of the ambient coordinate space occupied by that domain. -/
lemma extend {A : Set M} (D : Domain S A) {g : D.body.X → ℝ}
    (hg : IsSmoothReal D.body.smooth g) (x : D.body.X)
    (hc : c ∈ S.smoothStructure.val) (hx : D.i x ∈ c.source) :
    ∃ (F : ModelData.Euclidean n → ℝ) (U : Set (ModelData.Euclidean n)),
      IsOpen U ∧ (c (D.i x)).val ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ᶠ y in 𝓝 x, F (c (D.i y)).val = g y := by
  classical
  let v := fun y => (c (D.i y)).val
  let T := v '' (D.i ⁻¹' c.source)
  let z : T := ⟨v x,x,hx,rfl⟩
  let j : T → D.body.X := fun y => y.property.choose
  have spec (y : T) : D.i (j y) ∈ c.source ∧ v (j y) = y.val := y.property.choose_spec
  have recov (y : T) (w) (hw : D.i w ∈ c.source) (eq : y.val = v w) : j y = w :=
    D.emb.injective (c.injOn (spec y).1 hw (Subtype.ext ((spec y).2.trans eq)))
  have ct : ContinuousAt (c ∘ (D.i ∘ j)) z :=
    IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_subtype_val.congr (Eventually.of_forall fun y => (spec y).2.symm))
  have cj : ContinuousAt (D.i ∘ j) z :=
    ((c.symm.continuousAt (c.map_source (spec z).1)).comp (f := c ∘ (D.i ∘ j)) ct).congr
      (Eventually.of_forall fun y => c.left_inv (spec y).1)
  have plot := (D.induced _ n T j z rfl).mpr ((DGlue.testChart S hc T _ z
    (spec z).1).mpr ⟨cj,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun y => (spec y).2.symm⟩)
  obtain ⟨U,ho,hu,F,hF,eq⟩ := scalarPlot hg plot
  refine ⟨F,U,ho,hu,hF,?_⟩
  have cv : ContinuousAt v x :=
    continuousAt_subtype_val.comp ((c.continuousAt hx).comp D.emb.continuous.continuousAt)
  obtain ⟨O,hO,op,mz⟩ := mem_nhds_iff.mp eq
  obtain ⟨B,hb,rfl⟩ := isOpen_induced_iff.mp op
  filter_upwards [cv.eventually (hb.eventually_mem (show v x ∈ B from mz)),
    D.emb.continuous.continuousAt.eventually (c.open_source.eventually_mem hx)] with y hB hy
  let q : T := ⟨v y,y,hy,rfl⟩
  exact (show F (v y) = g (j q) from hO (a := q) hB).trans (congrArg g (recov q y hy rfl))

lemma smoothIncl {A : Set M} (D : Domain S A) : IsSmooth D.body.smooth S D.i :=
  DGlue.smoothOfMatches D.emb.continuous D.induced


lemma noMinimum (h : IsNondegenerateCritical S f p) (hb : p ∉ boundary S)
    (hn : ¬ HasIndex S f p 0) : ¬ IsLocalMin f p := by
  intro hm
  obtain ⟨k,l,hk,_,e,he,hp,X,Y,φ,ψ,ox,oy,hx,sub,hφ,hψ,li,ri,_,ds,hz,form⟩ :=
    LocalMorse.normalForm S f p h hb
  have pos : 0 < k := Nat.pos_of_ne_zero (fun h => hn (h ▸ hk))
  have hy := hφ hx
  rw [hz] at hy
  have eq := li hx
  rw [hz] at eq
  let E := ambientChart e
  have src : p ∈ E.source := by
    refine ⟨hp,?_⟩
    by_contra h'
    exact hb ((intrinsicBoundary_iff_chart S e he _ hp).mpr
        ((mem_modelFace_iff_not_mem_interior (e p)).mpr h'))
  have ct : Tendsto ψ (𝓝 0) (𝓝 (E p)) := by
    have ht := (ds.continuousOn.continuousAt (oy.mem_nhds hy)).tendsto
    rwa [eq] at ht
  have ct' : Tendsto E.symm (𝓝 (E p)) (𝓝 p) := by
    simpa [E.left_inv src] using (E.symm.continuousAt (E.map_source src)).tendsto
  let J : ℝ → ModelData.Euclidean k × ModelData.Euclidean l := fun r => (fun _ => r,0)
  have jt : Tendsto J (𝓝[>] 0) (𝓝 0) :=
    (show Continuous J by unfold J; fun_prop).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hY,ht,hm'⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and ((jt.eventually (oy.eventually_mem hy)).and
    (((ct.comp jt).eventually (E.open_target.eventually_mem (E.map_source src))).and
      ((ct'.comp (ct.comp jt)).eventually hm)))).exists
  let y := E.symm (ψ (J r))
  have ey : (e y).val = ψ (J r) := E.right_inv ht
  have hq : (e y).val ∈ X := ey.symm ▸ hψ hY
  have hf := form y (E.map_target ht).1 hq
  rw [ey,ri hY] at hf
  have hp' : 0 < squareSum (J r).1 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0,pos⟩,Finset.mem_univ _,sq_pos_of_pos hr⟩
  have hz' : squareSum (J r).2 = 0 := by simp [squareSum,J]
  change f p ≤ f y at hm'
  unfold quadraticModel at hf
  linarith

lemma pullHessian {A : Set M} (D : Domain S A) {x : D.body.X}
    {g : D.body.X → ℝ} (hg : IsMorse D.body.smooth g)
    (h : IsCriticalChart S f (D.i x) c G)
    (eq : f ∘ D.i =ᶠ[𝓝 x] g) :
    IsCritical D.body.smooth g x ∧ IsNonsingular (chartHessian G (c (D.i x)).val) := by
  obtain ⟨d,hd,hx⟩ := D.body.smooth.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,F,hF,ef⟩ := (smoothIncl D x).2 d hd c h.1.1 hx h.1.2.1
  have base : F (d x).val = (c (D.i x)).val := ef.eq_of_nhds
  have sf := hF.contDiffAt (ho.mem_nhds hu)
  have sg : ContDiffAt ℝ ∞ G (F (d x).val) := by rw [base]; exact smoothAt h.1
  have ext : IsChartExtension D.body.smooth g x d (G ∘ F) := by
    obtain ⟨_,_,V,ov,hv,hG,eG⟩ := h.1
    refine ⟨hd,hx,_,hF.continuousOn.isOpen_inter_preimage ho ov,
      ⟨hu,show F (d x).val ∈ V by rwa [base]⟩,
      hG.comp (hF.mono inter_subset_left) (fun _ h => h.2),?_⟩
    filter_upwards [ef,D.emb.continuous.continuousAt.eventually eG,eq] with y hy hy' he
    exact (congrArg G hy).trans (hy'.trans he)
  have z : fderiv ℝ G (F (d x).val) = 0 := by rw [base,h.2]
  have df := (sf.differentiableAt (by simp)).hasFDerivAt
  have crit : IsCritical D.body.smooth g x := by
    refine ⟨d,G ∘ F,ext,?_⟩
    rw [fderiv_comp _ (sg.differentiableAt (by simp)) df.differentiableAt,z]
    rfl
  refine ⟨crit,?_⟩
  obtain ⟨e,H,_,⟨hh,rfl⟩,ns⟩ := hg.2 x crit
  have nd := (Hessian.change _ _ _ _ _ _ _ hh ext).2.2.2.mpr ns
  have grad : fderiv ℝ (G ∘ F) =ᶠ[𝓝 (d x).val]
      fun y => (fderiv ℝ G (F y)).comp (fderiv ℝ F y) := by
    filter_upwards [(sf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      sf.continuousAt.eventually ((sg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have chain := (((sg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
        _ df).clm_comp ((sf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  let J := fderiv ℝ F (d x).val
  have form (v w) : chartHessian (G ∘ F) (d x).val v w =
      chartHessian G (c (D.i x)).val (J v) (J w) := by
    unfold chartHessian
    erw [grad.fderiv_eq,chain.fderiv]
    simp [J,base,h.2]
  have inj : Function.Injective J.toLinearMap := by
    intro v w he
    apply sub_eq_zero.mp
    apply nd
    intro u
    rw [form,map_sub,show J v = J w from he,sub_self,map_zero]
    rfl
  intro v hv
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj v
  change J u = v at hu
  have uz := nd u fun w => by rw [form,hu,hv]
  rw [← hu,uz,map_zero]

lemma reverseNice {A : Set M} (D : Domain S A) {x : D.body.X}
    {g : D.body.X → ℝ} (hg : IsMorse D.body.smooth g)
    (hn : ¬ HasIndex D.body.smooth g x 0) (hb : x ∉ boundary D.body.smooth)
    (hs : IsBoundaryless S) (ext : IsChartExtension S f (D.i x) c G)
    (eq : f ∘ D.i =ᶠ[𝓝 x] g) (b : ℝ) :
    Nice S (fun y => b - f y) (D.i x) := by
  have ex : IsChartExtension S (fun y => b - f y) (D.i x) c (fun z => b - G z) := by
    obtain ⟨hc,hx,U,ho,hu,hG,he⟩ := ext
    exact ⟨hc,hx,U,ho,hu,contDiffOn_const.sub hG,he.mono fun y hy => congrArg (b - ·) hy⟩
  by_cases hz : fderiv ℝ G (c (D.i x)).val = 0
  · obtain ⟨crit,nd⟩ := pullHessian D hg ⟨ext,hz⟩ eq
    refine ⟨scalar ex,fun _ => ⟨c,_,_,⟨⟨ex,by rw [fderiv_const_sub,hz,neg_zero]⟩,rfl⟩,?_⟩,?_⟩
    · intro v hv
      apply nd
      intro w
      have h := hv w
      unfold chartHessian at *
      simp only [show fderiv ℝ (fun z => b - G z) = -fderiv ℝ G from
        funext fun z => fderiv_const_sub b,fderiv_neg,neg_apply,
        neg_eq_zero] at h
      exact h
    · intro hm
      apply noMinimum (hg.2 x crit) hb hn
      filter_upwards [D.emb.continuous.continuousAt.eventually hm,eq] with y hy ey
      rw [← eq.eq_of_nhds,← ey]
      exact (sub_le_sub_iff_left b).mp hy
  · apply niceReg hs ex
    rw [fderiv_const_sub]
    exact neg_ne_zero.mpr hz

private lemma positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] ℝ} (h : T ≠ 0) : ∃ v, 0 < T v := by
  by_contra! hn
  apply h
  ext v
  exact le_antisymm (hn v) (by simpa using hn (-v))

lemma align {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U T : E → ℝ} {z : E} (du : DifferentiableAt ℝ U z) (dt : DifferentiableAt ℝ T z)
    (hu : fderiv ℝ U z ≠ 0) (ht : fderiv ℝ T z ≠ 0)
    (side : ∀ᶠ w in 𝓝 z, T z ≤ T w → U z ≤ U w) :
    ∃ v, 0 < fderiv ℝ U z v ∧ 0 < fderiv ℝ T z v := by
  obtain ⟨v,hv⟩ := positive ht
  obtain ⟨w,hw⟩ := positive hu
  have dr : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have r : z + (0 : ℝ) • v = z := by simp
  have ds {H : E → ℝ} (d : DifferentiableAt ℝ H z) :
      Tendsto (slope (fun t : ℝ => H (z + t • v)) 0) (𝓝[>] 0) (𝓝 (fderiv ℝ H z v)) := by
    apply Tendsto.mono_left _ (nhdsGT_le_nhdsNE 0)
    apply hasDerivAt_iff_tendsto_slope.mp
    have d' : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • v) := by rw [r]; exact d.hasFDerivAt
    exact d'.comp_hasDerivAt 0 dr
  have ge : 0 ≤ fderiv ℝ U z v := by
    apply ge_of_tendsto (ds du)
    have near := dr.continuousAt.eventually (show ∀ᶠ y in 𝓝 (z + (0:ℝ) • v),
        T z ≤ T y → U z ≤ U y by rw [r]; exact side)
    filter_upwards [(ds dt).eventually (lt_mem_nhds hv),near.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h h' ht'
    rw [slope_def_field,r,sub_zero] at h ⊢
    exact div_nonneg (sub_nonneg.mpr (h' (sub_nonneg.mp
      ((div_pos_iff_of_pos_right ht').mp h).le))) (le_of_lt ht')
  have ct : ContinuousAt (fun t : ℝ => fderiv ℝ T z (v + t • w)) 0 := by fun_prop
  have ev : ∀ᶠ t : ℝ in 𝓝 0, 0 < fderiv ℝ T z (v + t • w) :=
    ct.eventually (lt_mem_nhds (by simpa using hv))
  obtain ⟨t,h1,h2⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨_,by rw [map_add,map_smul,smul_eq_mul]; exact add_pos_of_nonneg_of_pos ge (mul_pos h2 hw),h1⟩

def Aligned (S : Manifold n a M) (u r : M → ℝ) (x : M) :=
  ∃ c U T v, IsChartExtension S u x c U ∧ IsChartExtension S r x c T ∧
    0 < fderiv ℝ U (c x).val v ∧ 0 < fderiv ℝ T (c x).val v

lemma Aligned.near {u r : M → ℝ} (h : Aligned S u r p) :
    ∀ᶠ q in 𝓝 p, Aligned S u r q := by
  obtain ⟨c,U,T,v,hU,hT,hu,ht⟩ := h
  have ct := continuous_subtype_val.continuousAt.comp (c.continuousAt hU.2.1)
  have pos {H : ModelData.Euclidean n → ℝ} {g : M → ℝ}
      (he : IsChartExtension S g p c H) (hp : 0 < fderiv ℝ H (c p).val v) :
      ∀ᶠ q in 𝓝 p, 0 < fderiv ℝ H (c q).val v := by
    have hd : ContinuousAt (fun z => fderiv ℝ H z v) (c p).val :=
      ((smoothAt he).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact ct.eventually (hd.eventually (lt_mem_nhds hp))
  filter_upwards [nearby hU,nearby hT,pos hU hu,pos hT ht] with y h1 h2 h3 h4
  exact ⟨c,U,T,v,h1,h2,h3,h4⟩

def Reg (S : Manifold n a M) (f : M → ℝ) (p : M) :=
  ∃ c G, IsChartExtension S f p c G ∧ fderiv ℝ G (c p).val ≠ 0

lemma Reg.nice (h : Reg S f p) (hs : IsBoundaryless S) : Nice S f p := by
  obtain ⟨_,_,he,hd⟩ := h
  exact niceReg hs he hd

lemma Reg.noncrit (h : Reg S f p) : ¬ IsCritical S f p := by
  obtain ⟨_,_,he,hd⟩ := h
  rintro ⟨_,_,hh⟩
  exact hd (Hessian.change _ _ _ _ _ _ _ hh he).1.2

lemma Reg.affine (h : Reg S f p) (b d : ℝ) (hd : d ≠ 0) :
    Reg S (fun x => b + d * f x) p := by
  obtain ⟨c,G,⟨hc,hp,U,ho,hu,hG,he⟩,hn⟩ := h
  refine ⟨c,fun z => b + d * G z,⟨hc,hp,U,ho,hu,contDiffOn_const.add
    (contDiffOn_const.mul hG),he.mono fun y hy => congrArg (fun w => b + d * w) hy⟩,?_⟩
  rw [fderiv_const_add,fderiv_const_mul ((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt
    (by simp))]
  exact smul_ne_zero hd hn

lemma Reg.shift (h : Reg S f p) (b : ℝ) : Reg S (fun x => b + f x) p := by
  simpa using h.affine b 1 one_ne_zero

lemma Reg.reflect (h : Reg S f p) (b : ℝ) : Reg S (fun x => b - f x) p := by
  simpa [sub_eq_add_neg] using h.affine b (-1) (by norm_num)

def cut (e x : ℝ) := Real.smoothTransition ((x-e)/e)

def blend (e d u t : ℝ) := d*t + cut e u * (u - d*t)

lemma cutSm (e : ℝ) : ContDiff ℝ ∞ (cut e) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e)

lemma blendLow {e d u t : ℝ} (he : 0 < e) (h : u ≤ e) : blend e d u t = d*t := by
  simp [blend,cut,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) he.le)]

lemma blendHigh {e d u t : ℝ} (he : 0 < e) (h : 2*e ≤ u) : blend e d u t = u := by
  have hc := Real.smoothTransition.one_of_one_le (show 1 ≤ (u-e)/e by
    rw [le_div_iff₀ he]; linarith)
  unfold blend cut
  rw [hc,one_mul]
  ring

lemma blendReg {u r : M → ℝ} {e d : ℝ} (he : 0 < e) (hd : 0 < d)
    (al : Aligned S u r p) (small : d * r p ≤ e) :
    Reg S (fun x => blend e d (u x) (r x)) p := by
  obtain ⟨c,U,T,v,hU,hT,hu,ht⟩ := al
  have su := smoothAt hU
  have st := smoothAt hT
  obtain ⟨hc,hp,A,oa,ha,sa,ea⟩ := hU
  obtain ⟨_,_,B,ob,hb,sb,eb⟩ := hT
  let Z := (c p).val
  let F := fun z => blend e d (U z) (T z)
  have sf : ContDiffOn ℝ ∞ F (A ∩ B) := by
    have a' := sa.mono (inter_subset_left (t := B))
    have b' := (contDiffOn_const (c := d)).mul (sb.mono (inter_subset_right (s := A)))
    exact b'.add (((cutSm e).comp_contDiffOn a').mul (a'.sub b'))
  have hx : Z ∈ A ∩ B := ⟨ha,hb⟩
  refine ⟨c,F,⟨hc,hp,_,oa.inter ob,hx,sf,?_⟩,?_⟩
  · filter_upwards [ea,eb] with x ex ey
    exact congrArg₂ (blend e d) ex ey
  have df := (sf.contDiffAt ((oa.inter ob).mem_nhds hx)).differentiableAt (by simp)
  have dr : HasDerivAt (fun s : ℝ => Z + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add Z
  have line {H : ModelData.Euclidean n → ℝ} (h : DifferentiableAt ℝ H Z) :
      HasDerivAt (fun t : ℝ => H (Z + t • v)) (fderiv ℝ H Z v) 0 := by
    have h' : HasFDerivAt H (fderiv ℝ H Z) (Z + (0:ℝ) • v) := by simpa using h.hasFDerivAt
    exact h'.comp_hasDerivAt 0 dr
  have du := line (su.differentiableAt (by simp))
  have dt := (line (st.differentiableAt (by simp))).const_mul d
  have mono : Monotone (cut e) := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl) he.le)
  by_cases lt : u p < e
  · have le : F =ᶠ[𝓝 Z] fun z => d * T z := by
      filter_upwards [su.continuousAt.eventually (gt_mem_nhds
        (show U Z < e from ea.eq_of_nhds.trans_lt lt))] with z hz
      exact blendLow he hz.le
    intro h
    have hz := le.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_mul (st.differentiableAt (by simp))] at hz
    exact (smul_ne_zero hd.ne' (show fderiv ℝ T Z ≠ 0 from fun hh => by
      change 0 < fderiv ℝ T Z v at ht; rw [hh] at ht; exact lt_irrefl _ ht)) (hz.symm.trans h)
  have dc := ((cutSm e).differentiable (by simp) _).hasDerivAt.comp 0 du
  have eq := (line df).unique (dt.add (dc.mul (du.sub dt)))
  simp only [Function.comp_apply,zero_smul,add_zero] at eq
  have h0 : 0 ≤ cut e (U Z) := Real.smoothTransition.nonneg _
  have h1 : cut e (U Z) ≤ 1 := Real.smoothTransition.le_one _
  have nn : 0 ≤ U Z - d * T Z := by
    rw [show U Z = u p from ea.eq_of_nhds,show T Z = r p from eb.eq_of_nhds]
    exact sub_nonneg.mpr (small.trans (le_of_not_gt lt))
  have extra := mul_nonneg (mul_nonneg (mono.deriv_nonneg (x := U Z)) hu.le) nn
  have pos : 0 < fderiv ℝ F Z v := by
    rw [eq]
    change 0 < fderiv ℝ U Z v at hu
    change 0 < fderiv ℝ T Z v at ht
    rcases h0.eq_or_lt with h|h
    · rw [← h]; linarith [mul_pos hd ht]
    · linarith [mul_pos h hu,mul_nonneg (sub_nonneg.mpr h1) (mul_pos hd ht).le]
  intro h
  change fderiv ℝ F Z = 0 at h
  rw [h] at pos
  exact lt_irrefl _ pos

variable {A : Set M} {u r : M → ℝ}

lemma onDomain (D : Domain S A) {x : D.body.X} {P : M → Prop}
    (h : ∀ᶠ y in 𝓝 x, P (D.i y)) : ∀ᶠ y in 𝓝[A] (D.i x), P y := by
  have map := D.emb.map_nhds_eq x
  rw [D.image] at map
  rw [← map]
  exact h

lemma contDomain (D : Domain S A) (h : IsSmoothReal D.body.smooth (u ∘ D.i)) :
    ContinuousOn u A := by
  intro p hp
  obtain ⟨x,rfl⟩ := (show p ∈ range D.i by rwa [D.image])
  have map := D.emb.map_nhds_eq x
  rw [D.image] at map
  rw [ContinuousWithinAt,← map,tendsto_map'_iff]
  exact (scalarContinuous h).continuousAt

lemma sideAlign (hs : IsBoundaryless S) (D : Domain S A)
    (sm : IsSmoothReal D.body.smooth (u ∘ D.i))
    (nn : ∀ x ∈ A, 0 ≤ u x) (hp : p ∈ A) (hu : u p = 0)
    (hr : r p = 0) (reg : Reg S r p)
    (free : ∀ x, D.i x = p → Reg D.body.smooth (u ∘ D.i) x)
    (side : ∀ᶠ y in 𝓝 p, y ∈ A ↔ 0 ≤ r y) :
    ∀ᶠ y in 𝓝 p, y ∈ A → 0 ≤ r y ∧ (y ∈ interior A → Aligned S u r y) := by
  obtain ⟨x,rfl⟩ := (show p ∈ range D.i by rwa [D.image])
  obtain ⟨c,T,et,dt⟩ := reg
  obtain ⟨G,V,ov,hv,hG,eg⟩ := extend D sm x et.1 et.2.1
  let F := fun y => G (c y).val
  have ext : IsChartExtension S F (D.i x) c G := ⟨et.1,et.2.1,V,ov,hv,hG,EventuallyEq.rfl⟩
  have eq : F =ᶠ[𝓝[A] (D.i x)] u := onDomain D (P := fun y => F y = u y) eg
  have dg : fderiv ℝ G (c (D.i x)).val ≠ 0 := by
    intro hz
    apply (free x rfl).noncrit
    obtain ⟨d,hd,hx⟩ := D.body.smooth.smoothStructure.property.1.1 x
    obtain ⟨B,ob,hb,J,hJ,ej⟩ := (smoothIncl D x).2 d hd c et.1 hx et.2.1
    have base : J (d x).val = (c (D.i x)).val := ej.eq_of_nhds
    have h : J (d x).val ∈ V := base.symm ▸ hv
    refine ⟨d,G ∘ J,⟨hd,hx,_,hJ.continuousOn.isOpen_inter_preimage ob ov,⟨hb,h⟩,
      hG.comp (hJ.mono inter_subset_left) (fun _ h => h.2),(ej.fun_comp G).trans eg⟩,?_⟩
    rw [fderiv_comp _ ((hG.contDiffAt (ov.mem_nhds h)).differentiableAt (by simp))
      ((hJ.contDiffAt (ob.mem_nhds hb)).differentiableAt (by simp)),base,hz]
    rfl
  let E := ambientChart c
  have src : D.i x ∈ E.source := by
    refine ⟨et.2.1,?_⟩
    by_contra hn
    exact (Set.nonempty_iff_ne_empty.mp ⟨_,(intrinsicBoundary_iff_chart S c et.1 _ et.2.1).mpr
      ((mem_modelFace_iff_not_mem_interior (c _)).mpr hn)⟩) hs
  have ct : Tendsto E.symm (𝓝 (E (D.i x))) (𝓝 (D.i x)) := by
    simpa [E.left_inv src] using (E.symm.continuousAt (E.map_source src)).tendsto
  have er := et.2.2.choose_spec.2.2.2
  have zero : G (E (D.i x)) = 0 := eg.self_of_nhds.trans hu
  have zero' : T (E (D.i x)) = 0 := er.eq_of_nhds.trans hr
  have sign : ∀ᶠ z in 𝓝 (E (D.i x)), T (E (D.i x)) ≤ T z → G (E (D.i x)) ≤ G z := by
    filter_upwards [E.open_target.eventually_mem (E.map_source src),ct.eventually side,
      ct.eventually er,ct.eventually (eventually_nhdsWithin_iff.mp eq)] with z hz h1 h2 h3
    change T (E (E.symm z)) = _ at h2
    rw [E.right_inv hz] at h2
    rw [zero,zero',h2]
    intro ht
    have mem := h1.mpr ht
    have h4 : G (E (E.symm z)) = u (E.symm z) := h3 mem
    rw [E.right_inv hz] at h4
    rw [h4]
    exact nn _ mem
  obtain ⟨v,hv,ht⟩ := align ((smoothAt ext).differentiableAt (by simp))
    ((smoothAt et).differentiableAt (by simp)) dg dt sign
  have ok : Aligned S F r (D.i x) := ⟨c,G,T,v,ext,et,hv,ht⟩
  filter_upwards [side,ok.near,eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp eq)] with y hy hy' ey
  refine fun m => ⟨hy.mp m,fun hi => ?_⟩
  obtain ⟨j,B,H,w,eB,eH,hB,hH⟩ := hy'
  have e : F =ᶠ[𝓝 y] u := by
    filter_upwards [ey,mem_interior_iff_mem_nhds.mp hi] with z hz mz
    exact hz mz
  exact ⟨j,B,H,w,changeExt e eB,eH,hB,hH⟩

lemma nearZero {P : M → Prop} (ca : IsCompact A) (ct : ContinuousOn u A)
    (nn : ∀ x ∈ A, 0 ≤ u x)
    (near : ∀ x ∈ A, u x = 0 → ∀ᶠ y in 𝓝 x, y ∈ A → P y) :
    ∃ e : ℝ, 0 < e ∧ e < 1/8 ∧ ∀ x ∈ A, u x ≤ 2*e → P x := by
  let B := interior {y | y ∈ A → P y}
  have h (x) (hx : x ∈ A) (hz : u x = 0) : x ∈ B :=
    mem_interior_iff_mem_nhds.mpr (near _ hx hz)
  by_cases ne : (A \ B).Nonempty
  · obtain ⟨z,hz,m⟩ := (ca.inter_right (show IsClosed Bᶜ from isOpen_interior.isClosed_compl)
      ).exists_isMinOn ne (ct.mono sdiff_subset)
    have pos : 0 < u z := (nn z hz.1).lt_of_ne (fun eq => hz.2 (h z hz.1 eq.symm))
    obtain ⟨e,he,he'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/8) (half_pos pos))
    refine ⟨e,he,(lt_min_iff.mp he').1,fun x hx hx' => ?_⟩
    have mem : x ∈ B := by
      by_contra hn
      have le : u z ≤ u x := m (show x ∈ A \ B from ⟨hx,hn⟩)
      linarith [(lt_min_iff.mp he').2]
    exact (show x ∈ A → P x from interior_subset mem) hx
  refine ⟨1/16,by norm_num,by norm_num,fun x hx _ => ?_⟩
  have mem : x ∈ B := by by_contra hn; exact ne ⟨x,hx,hn⟩
  exact (show x ∈ A → P x from interior_subset mem) hx

structure Piece (S : Manifold n a M) (A : Set M) (u r : M → ℝ) (d : ℝ)
    (w : M → ℝ) : Prop where
  bounds : ∀ x ∈ A, w x ∈ Icc 0 1
  fixed : ∀ x, 1/4 ≤ u x → w x = u x
  near : ∀ x ∈ A, u x = 0 → ∀ᶠ y in 𝓝 x, y ∈ A → w y = d * r y
  good : ∀ x ∈ interior A, Reg S w x ∨ w =ᶠ[𝓝 x] u

lemma piece (hs : IsBoundaryless S) (D : Domain S A) (ca : IsCompact A)
    (sm : IsSmoothReal D.body.smooth (u ∘ D.i))
    (bd : ∀ x ∈ A, u x ∈ Icc 0 1)
    (side : ∀ p ∈ A, u p = 0 → r p = 0 ∧ Reg S r p ∧
      (∀ x, D.i x = p → Reg D.body.smooth (u ∘ D.i) x) ∧
      ∀ᶠ y in 𝓝 p, y ∈ A ↔ 0 ≤ r y) :
    ∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 < d → d ≤ e → ∃ w, Piece S A u r d w := by
  have ct := contDomain D sm
  have nn := fun x hx => (bd x hx).1
  have near (p) (hp : p ∈ A) (hu : u p = 0) :
      ∀ᶠ y in 𝓝 p, y ∈ A → r y ∈ Icc 0 1 ∧ (y ∈ interior A → Aligned S u r y) := by
    obtain ⟨hr,hg,hf,he⟩ := side p hp hu
    have near := sideAlign hs D sm nn hp hu hr hg hf he
    obtain ⟨c,T,hT,_⟩ := hg
    have cr := ((scalarContDiffAt_iff _ _ _ _).mp (scalar hT)).1
    filter_upwards [near,cr.eventually (gt_mem_nhds (show r p < 1 by rw [hr]; norm_num))]
      with y hy h'
    exact fun h => ⟨⟨(hy h).1,h'.le⟩,(hy h).2⟩
  obtain ⟨e,he,he',h⟩ := nearZero ca ct nn near
  refine ⟨e,he,fun d hd de => ⟨fun x => blend e d (u x) (r x),?_,?_,?_,?_⟩⟩
  · intro x hx
    by_cases hi : 2*e ≤ u x
    · rw [blendHigh he hi]; exact bd x hx
    have hr := (h x hx (le_of_not_ge hi)).1
    have a0 := mul_nonneg hd.le hr.1
    have a1 : d*r x ≤ 1 := (mul_le_of_le_one_right hd.le hr.2).trans (by linarith)
    have h0 : 0 ≤ cut e (u x) := Real.smoothTransition.nonneg _
    have h1 : cut e (u x) ≤ 1 := Real.smoothTransition.le_one _
    unfold blend
    constructor
    · nlinarith [(bd x hx).1]
    · nlinarith [(bd x hx).2]
  · intro x hx; exact blendHigh he (by linarith)
  · intro x hx hz
    filter_upwards [eventually_nhdsWithin_iff.mp ((ct x hx).eventually
      (gt_mem_nhds (show u x < e by rwa [hz])))] with y hy
    exact fun h => blendLow he (hy h).le
  · intro x hx
    have cx := (ct x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.mp hx)
    rcases le_or_gt (u x) (2*e) with low|high
    · obtain ⟨hr,al⟩ := h x (interior_subset hx) low
      exact Or.inl (blendReg he hd (al hx) ((mul_le_of_le_one_right hd.le hr.2).trans de))
    right
    filter_upwards [cx.eventually (lt_mem_nhds high)] with y hy
    exact blendHigh he hy.le

def seamHeight (f : M → ℝ) (t d : ℕ → ℝ) (i : ℕ) (x : M) :=
  (i : ℝ) + d i * (f x - t i)

lemma combine {B : ℕ → Set M} {i : ℕ} {t d : ℕ → ℝ} {w z : M → ℝ}
    (hs : IsBoundaryless S) (ct : ContinuousOn u (ringSet B i))
    (inner : ∀ x ∈ frontier (B i), x ∈ ringSet B i ∧ u x = 1)
    (outer : ∀ x ∈ frontier (B (i+1)), x ∈ ringSet B i ∧ u x = 0)
    (raw : ∀ x ∈ interior (ringSet B i), Nice S (fun y => (i:ℝ)+1 - u y) x)
    (top : Piece S (ringSet B i) u (fun y => t (i+1) - f y) (d (i+1)) w)
    (bot : Piece S (ringSet B i) (fun y => 1 - u y) (fun y => f y - t i) (d i) z) :
    ∃ g, Patched S B (seamHeight f t d) i g := by
  let g := fun x => if u x ≤ 1/2 then (i:ℝ)+1 - w x else i + z x
  have up (x) (h : u x < 3/4) : g x = (i:ℝ)+1 - w x := by
    unfold g
    split
    · rfl
    · rw [top.fixed x (by linarith),bot.fixed x (by linarith)]
      ring
  have dn (x) (h : 1/4 < u x) : g x = (i:ℝ) + z x := by
    unfold g
    split
    · rw [top.fixed x h.le,bot.fixed x (by linarith)]
      ring
    · rfl
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x hx
    have ht := top.bounds x hx
    have hb := bot.bounds x hx
    unfold g
    split <;> constructor <;> linarith [ht.1,ht.2,hb.1,hb.2]
  · intro x hx
    have cx := (ct x (interior_subset hx)).continuousAt (mem_interior_iff_mem_nhds.mp hx)
    by_cases h : u x < 3/4
    · have eq : (fun y => (i:ℝ)+1 - w y) =ᶠ[𝓝 x] g :=
        (cx.eventually (gt_mem_nhds h)).mono fun y hy => (up y hy).symm
      rcases top.good x hx with h|h
      · exact ((h.reflect _).nice hs).congr eq
      exact (raw x hx).congr ((h.symm.fun_comp ((i:ℝ)+1 - ·)).trans eq)
    have eq : (fun y => (i:ℝ) + z y) =ᶠ[𝓝 x] g :=
      (cx.eventually (lt_mem_nhds (show 1/4 < u x by linarith))).mono fun y hy => (dn y hy).symm
    rcases bot.good x hx with h|h
    · exact ((h.shift _).nice hs).congr eq
    apply (raw x hx).congr
    filter_upwards [h,eq] with y hy ey
    rw [← ey,hy]
    ring
  · intro x hx
    obtain ⟨m,e⟩ := inner x hx
    filter_upwards [bot.near x m (sub_eq_zero.mpr e.symm),eventually_nhdsWithin_iff.mp
      ((ct x m).eventually (lt_mem_nhds (show 1/4 < u x by rw [e]; norm_num)))] with y hy h
    intro my
    rw [dn y (h my),hy my]
    rfl
  · intro x hx
    obtain ⟨m,e⟩ := outer x hx
    filter_upwards [top.near x m e,eventually_nhdsWithin_iff.mp
      ((ct x m).eventually (gt_mem_nhds (show u x < 3/4 by rw [e]; norm_num)))] with y hy h
    intro my
    rw [up y (h my),hy my]
    simp only [seamHeight,Nat.cast_add,Nat.cast_one]
    ring

lemma regOf (h : IsSmoothReal S f) (hn : ¬ IsCritical S f p) : Reg S f p := by
  obtain ⟨c,G,he⟩ := scalarExtension h p
  exact ⟨c,G,he,fun hz => hn ⟨c,G,he,hz⟩⟩

lemma smoothReflect (h : IsSmoothReal S f) (b : ℝ) : IsSmoothReal S (fun x => b - f x) := by
  intro p
  obtain ⟨c,G,hc,hp,U,ho,hu,hG,he⟩ := scalarExtension h p
  apply scalar (c := c) (G := fun z => b - G z)
  exact ⟨hc,hp,U,ho,hu,contDiffOn_const.sub hG,he.mono fun _ h => congrArg (b - ·) h⟩

lemma shiftReg (h : Reg S f p) (t : ℝ) : Reg S (fun y => f y - t) p := by
  simpa only [sub_eq_add_neg,add_comm] using h.shift (-t)

lemma rawInside (hs : IsBoundaryless S) (D : Domain S A) {g : D.body.X → ℝ}
    (hg : IsMorse D.body.smooth g) (hn : ∀ x, ¬ HasIndex D.body.smooth g x 0)
    (eq : u ∘ D.i = g) (p : M) (hp : p ∈ interior A) (b : ℝ) :
    Nice S (fun y => b - u y) p := by
  obtain ⟨x,rfl⟩ := (show p ∈ range D.i by rw [D.image]; exact interior_subset hp)
  have hb : x ∉ boundary D.body.smooth := by
    intro h
    have mem := mem_image_of_mem D.i h
    rw [D.face,hs,inter_empty,empty_union] at mem
    exact mem.2 hp
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (D.i x)
  obtain ⟨F,V,ov,hv,hF,ef⟩ := extend D hg.1 x hc hx
  apply reverseNice D hg (hn x) hb hs (c := c) (G := F) _ (EventuallyEq.of_eq eq) b
  refine ⟨hc,hx,V,ov,hv,hF,?_⟩
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hp)]
  apply onDomain D (P := fun y => F (c y).val = u y)
  exact ef.mono fun y h => h.trans (congrFun eq.symm y)

/-- A single slab works for all sufficiently small slopes at its two ends. -/
lemma prepareSlab (rel : Contracts.relativeMorseWithoutMinimaType.{u}) (hn : 1 ≤ n)
    (hs : IsBoundaryless R) {B : ℕ → Set M} {t : ℕ → ℝ} (i : ℕ)
    (hk : Seam R f (t i) (B i)) (hl : Seam R f (t (i+1)) (B (i+1)))
    (sub : B i ⊆ interior (B (i+1)))
    (hits : ∀ x ∈ ringSet B i,
      (connectedComponentIn (ringSet B i) x ∩ frontier (B (i+1))).Nonempty) :
    ∃ e : ℝ, 0 < e ∧ ∀ d : ℕ → ℝ, (∀ j, 0 < d j) → d i ≤ e → d (i+1) ≤ e →
      ∃ g, Patched R B (seamHeight f t d) i g := by
  let _ := R.topologicalManifold.hausdorff
  obtain ⟨D⟩ := slabDomain hs hk hl sub
  obtain ⟨g,hg⟩ := relative rel hn hs hk hl sub hits D
  let u := Function.extend D.i g (fun _ => 0)
  have eq : u ∘ D.i = g := funext (D.emb.injective.extend_apply g (fun _ => 0))
  rw [← eq] at hg
  obtain ⟨hm,hnm,hb,_,e0,e1,r0,r1⟩ := hg
  have ca : IsCompact (ringSet B i) := hl.1.inter_right isOpen_interior.isClosed_compl
  have rep (x) (hx : x ∈ ringSet B i) : ∃ y, D.i y = x := by
    change x ∈ range D.i
    rwa [D.image]
  have bd (x) (hx : x ∈ ringSet B i) : u x ∈ Icc 0 1 := by
    obtain ⟨y,rfl⟩ := rep x hx
    exact hb (mem_univ y)
  have zero (x) (hx : x ∈ ringSet B i) : u x = 0 ↔ x ∈ frontier (B (i+1)) := by
    obtain ⟨y,rfl⟩ := rep x hx
    exact Set.ext_iff.mp e0 y
  have one (x) (hx : x ∈ ringSet B i) : u x = 1 ↔ x ∈ frontier (B i) := by
    obtain ⟨y,rfl⟩ := rep x hx
    exact Set.ext_iff.mp e1 y
  have inner (x) (hx : x ∈ frontier (B i)) : x ∈ ringSet B i ∧ u x = 1 := by
    have mem : x ∈ ringSet B i :=
      ⟨interior_subset (sub (hk.1.isClosed.frontier_subset hx)),hx.2⟩
    exact ⟨mem,(one x mem).mpr hx⟩
  have outer (x) (hx : x ∈ frontier (B (i+1))) : x ∈ ringSet B i ∧ u x = 0 := by
    have mem : x ∈ ringSet B i :=
      ⟨hl.1.isClosed.frontier_subset hx,fun h => hx.2 (sub (interior_subset h))⟩
    exact ⟨mem,(zero x mem).mpr hx⟩
  have upper : ∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 < d → d ≤ e →
      ∃ w, Piece R (ringSet B i) u (fun y => t (i+1) - f y) d w := by
    apply piece hs D ca hm.1 bd
    intro p hp hu
    have hx := (zero p hp).mp hu
    have h := hl.side hx
    obtain ⟨he,hm⟩ := h.2.2 p hx
    refine ⟨sub_eq_zero.mpr he.symm,(regOf h.1 (h.2.1 p he)).reflect _,?_,?_⟩
    · intro x ex
      exact r0 x (show u (D.i x) = 0 by rw [ex,hu])
    · have out : p ∈ (B i)ᶜ := fun h => hx.2 (sub h)
      filter_upwards [hm,hk.1.isClosed.isOpen_compl.eventually_mem out] with y hy hy'
      rw [sub_nonneg]
      exact ⟨fun h => (iff_of_eq hy).mp h.1,fun h => ⟨(iff_of_eq hy).mpr h,
        fun hi => hy' (interior_subset hi)⟩⟩
  have lower : ∃ e : ℝ, 0 < e ∧ ∀ d : ℝ, 0 < d → d ≤ e →
      ∃ w, Piece R (ringSet B i) (fun y => 1 - u y) (fun y => f y - t i) d w := by
    apply piece (u := fun y => 1 - u y) hs D ca (smoothReflect hm.1 1)
    · intro x hx
      have h := bd x hx
      constructor <;> linarith [h.1,h.2]
    intro p hp hu
    have h1 := (sub_eq_zero.mp hu).symm
    have hx := (one p hp).mp h1
    have h := hk.side hx
    have he := (h.2.2 p hx).1
    refine ⟨sub_eq_zero.mpr he,shiftReg (regOf h.1 (h.2.1 p he)) _,?_,?_⟩
    · intro x ex
      exact Reg.reflect (r1 x (show u (D.i x) = 1 by rw [ex,h1])) 1
    · filter_upwards [innerSide hs h hx,mem_interior_iff_mem_nhds.mp
        (sub (hk.1.isClosed.frontier_subset hx))] with y hy hy'
      rw [sub_nonneg]
      exact ⟨fun h => hy.mp h.2,fun h => ⟨hy',hy.mpr h⟩⟩
  obtain ⟨e,he,top⟩ := upper
  obtain ⟨a,ha,bot⟩ := lower
  refine ⟨min e a,lt_min he ha,fun d hd h1 h2 => ?_⟩
  obtain ⟨w,hw⟩ := top _ (hd _) (le_min_iff.mp h2).1
  obtain ⟨z,hz⟩ := bot _ (hd _) (le_min_iff.mp h1).2
  exact combine hs (contDomain D hm.1) inner outer
    (fun x hx => rawInside hs D hm hnm rfl x hx _) hw hz

end JointTopology.NoMax

namespace JointTopology.Contracts
open NoMax MorseData Set
universe u

theorem noMaxExhaustion_conditional :
    relativeMorseWithoutMinimaType.{u} → noMaxExhaustionType.{u} := by
  intro rel m a M _ _ S hs hm hnc
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨f,t,B,_,_,_,zero,all,H⟩ := Fill.sequence S hs hm hnc
    let C : Cover B := ⟨fun i => (H i).1,zero,fun i => (H i).2.2.2.2.1,all⟩
    let T := fun i : ℕ => t (i-1)
    have seam (i) : Seam S f (T i) (B i) := by
      refine ⟨C.compact i,?_⟩
      cases i with
      | zero => exact Or.inl zero
      | succ i => exact Or.inr (H i).2.2.2.2.2.2.1
    have prep (i : ℕ) := prepareSlab rel (by omega : 1 ≤ n) hs i (seam i) (seam (i+1))
      (C.step i) (H i).2.2.2.2.2.2.2
    choose e he ready using prep
    let d := fun i : ℕ => min (e (i-1)) (e i)
    have hd (i) : 0 < d i := lt_min (he _) (he _)
    apply glue C (v := seamHeight f T d)
    · intro i x hx
      have h := (seam i).side hx
      have eq := (h.2.2 x hx).1
      refine ⟨by simp [seamHeight,eq],?_⟩
      exact ((shiftReg (regOf h.1 (h.2.1 x eq)) (T i)).affine i (d i) (hd i).ne').nice hs
    · intro i
      exact ready i d hd (min_le_right _ _) (min_le_left _ _)

end JointTopology.Contracts

section
universe manual_level0
theorem _root_.«JointTopology».«Contracts».«noMaxExhaustion» : _root_.«JointTopology».«Contracts».«noMaxExhaustionType».{manual_level0} :=
  @_root_.«JointTopology».«Contracts».«noMaxExhaustion_conditional».{manual_level0} (@_root_.«JointTopology».«Contracts».«relativeMorseWithoutMinima».{manual_level0})
end
