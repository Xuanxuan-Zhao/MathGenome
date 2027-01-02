import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.SmoothingHomotopies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore

noncomputable section
open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieImmersion
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec
open RelativeCore hiding atCore
open JointTopology.Homotopy
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
section
open JetSpec
variable {m : ℕ} {Q : Fin m → Manifold} {M : Manifold}
  {C : Fixed Q true} {g : MapsAt Q M true}

/-- At a free point, testing just one branch forces the normal derivative
to be onto. Even corank one requires more directions than the movie has. -/
theorem free_immersion (hg : General C 1 g) (t : JetSpec.Time true) (ht : t ∈ cube true)
    (i : Fin m) (x : Q i) (hx : (t,x) ∉ C i) (hd : 2 * (Q i).dim < M.dim) :
    Function.Injective (spatial g t i x) := by
  have test := hg t ht 1 le_rfl (fun _ => i) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) univ
  have reg := test (by
    intro a h
    exact ⟨0,0,0,fun j hj => False.elim (hx hj)⟩)
  have sur : Function.Surjective (rankD g t i x) := by
    intro h
    obtain ⟨u,w,v,hv⟩ := reg 0 (fun _ => h)
    exact ⟨(u,v 0), (hv 0 trivial).2 trivial⟩
  have bound := LinearMap.finrank_le_finrank_of_surjective sur
  let A := spatial g t i x
  rw [MultiJet.normalDimension (X := Q i) (M := M) A, Module.finrank_prod,
    show Module.finrank ℝ (JetSpec.Time true) = 1 by simp [JetSpec.Time],
    show Module.finrank ℝ (JetSpec.E (Q i)) = (Q i).dim by simp [JetSpec.E]] at bound
  have k := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (JetSpec.E (Q i)) = (Q i).dim by simp [JetSpec.E]] at k
  by_contra hn
  have pos := Submodule.one_le_finrank_iff.mpr (mt (LinearMap.ker_eq_bot (f := A)).mp hn)
  have lt : 1 + (Q i).dim < M.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  have hp : 1 ≤ (Q i).dim - Module.finrank ℝ (LinearMap.range A) := by omega
  exact (not_le.mpr lt) ((Nat.le_mul_of_pos_left _ hp).trans bound)
end

variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}
abbrev clockVal (r : ℝ) : JetSpec.Time true := fun _ => r
abbrev domains (k m : ℕ) : Fin m → Manifold := fun _ => roundSphere k
abbrev Film (M : Manifold) (k m : ℕ) := JetSpec.MapsAt (domains k m) M true
def liftFilm {M : Manifold} (g : Film M k m) : Family M k m :=
  fun i z => g i (clockVal z.1, radialPoint k z.2.1)

lemma onSphere (g : Film P.M k m) (i : Fin m) (s : Time) (y : S k) :
    atCore (P := P) (liftFilm g) s (i,y) =
      g i (clockVal s.val,sphereCoordinates k y) := by
  simp only [atCore,liftFilm,pt,radialPoint_eq]

lemma clock_mem (s : Time) : clockVal s.val ∈ JetSpec.cube true :=
  ⟨fun _ => s.property.1,fun _ => s.property.2⟩

local instance : NeZero true.toNat := ⟨by decide⟩
local instance : Subsingleton (Fin true.toNat) := inferInstanceAs (Subsingleton (Fin 1))
lemma cube_open {t : JetSpec.Time true} (h : t 0 ∈ Ioo (0:ℝ) 1) :
    JetSpec.cube true ∈ 𝓝 t := by
  filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds h)] with y hy
  change y 0 ∈ Ioo (0:ℝ) 1 at hy
  exact ⟨fun j => by rw [Subsingleton.elim j 0]; exact hy.1.le,
    fun j => by rw [Subsingleton.elim j 0]; exact hy.2.le⟩

def ends (k m : ℕ) (δ : ℝ) : JetSpec.Fixed (domains k m) true :=
  fun _ => {z | z.1 0 ≤ δ ∨ 1-δ ≤ z.1 0}

lemma ends_relative {δ : ℝ} (hδ : 0 < δ) : JetSpec.Relative (ends k m δ) := by
  intro i
  have c : Continuous (fun z : JetSpec.Time true × domains k m i => z.1 0) :=
    (continuous_apply _).comp continuous_fst
  refine ⟨(isClosed_le c continuous_const).union (isClosed_le continuous_const c),?_⟩
  intro t ht y h
  rcases h with h|h
  · have hr : range (roundSphere k).model = univ :=
      eq_univ_of_forall fun x => ⟨⟨x,trivial⟩,rfl⟩
    change extChartAt (roundSphere k).model y y ∈ frontier (range (roundSphere k).model) at h
    simp [hr] at h
  · change t 0 ≤ δ ∨ 1-δ ≤ t 0
    by_contra! hn
    exact h.2 (mem_interior_iff_mem_nhds.mpr (cube_open ⟨by linarith,by linarith⟩))

lemma radial_ne (y : S k) : y.val ≠ 0 := norm_ne_zero_iff.mp (by
  rw [mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero)

lemma slice_kernel {M : Manifold} (L : ℝ × T k → M) (r : ℝ) (y : S k)
    (h : ContMDiffAt 𝓘(ℝ,ℝ × T k) M.model ∞ L (r,pt y)) (u : N k)
    (hz : mfderiv 𝓘(ℝ,ℝ × T k) M.model L (r,pt y) (0,u,0) = 0) :
    mfderiv 𝓘(ℝ,N k) M.model (fun z => L (r,z,0)) y.val u = 0 := by
  let j : N k → ℝ × T k := fun z => (r,z,0)
  have dj : HasFDerivAt j
      ((0 : N k →L[ℝ] ℝ).prod ((1 : N k →L[ℝ] N k).prod 0)) y.val :=
    (hasFDerivAt_const r _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (0 : N k) _))
  change mfderiv _ _ (L ∘ j) _ _ = _
  rw [mfderiv_comp y.val (f := j) (g := L) (h.mdifferentiableAt (by simp)) dj.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,dj.fderiv]
  exact hz

lemma free_kernel (g : Film P.M k m) (hg : JetSpec.Admissible g)
    (i : Fin m) (s : Time) (y : S k)
    (hi : Function.Injective (JetSpec.spatial g (clockVal s.val) i (radialPoint k y.val)))
    (u : N k) (hu : inner ℝ y.val u = 0)
    (hz : mfderiv 𝓘(ℝ,N k) P.M.model (fun z => liftFilm g i (s.val,z,0)) y.val u = 0) :
    u = 0 := by
  let f := fun a => g i (clockVal s.val,a)
  have hf := ((hg i).2 _ (clock_mem s)).1
  change mfderiv 𝓘(ℝ,N k) P.M.model (f ∘ radialPoint k) y.val u = 0 at hz
  rw [mfderiv_comp _ (hf.mdifferentiable (by simp) (radialPoint k y.val))
    ((radialPoint_smooth (radial_ne y)).mdifferentiableAt (by simp))] at hz
  exact radialPoint_injective y u hu (hi (hz.trans (map_zero _).symm))

def constantAt (A : ListData P x d m) (g : Film P.M k m) (r : ℝ) :=
  ∀ i y, g i (clockVal r,sphereCoordinates k y) = foot A i y

lemma fixed_slice (A : ListData P x d m) (g : Film P.M k m) (r : ℝ)
    (hr : constantAt A g r) (i : Fin m) {z : N k} (hz : z ≠ 0) (v : N k) :
    liftFilm g i (r,z,v) = (A.t i).ext (unitVec z,0) := by
  simp only [liftFilm,radialPoint,dite_eq_left hz]
  apply hr

lemma fixed_kernel (A : ListData P x d m) (g : Film P.M k m) (r : ℝ)
    (hr : constantAt A g r) (i : Fin m) (y : S k)
    (u : N k) (hu : inner ℝ y.val u = 0)
    (hz : mfderiv 𝓘(ℝ,N k) P.M.model (fun z => liftFilm g i (r,z,0)) y.val u = 0) :
    u = 0 := by
  let j : N k → T k := fun z => (unitVec z,0)
  have eq : (fun z => liftFilm g i (r,z,0)) =ᶠ[𝓝 y.val] (A.t i).ext ∘ j := by
    filter_upwards [eventually_ne_nhds (radial_ne y)] with z h
    exact fixed_slice A g r hr i h 0
  have hj : j y.val = pt y := by simp [j,pt,unitVec,mem_sphere_zero_iff_norm.mp y.property]
  have dj := ((unitVec_smooth (radial_ne y)).differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_const (0 : N k) y.val)
  have he : ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ (A.t i).ext (j y.val) := by
    rw [hj]; exact (A.t i).regular (y,center _)
  rw [eq.mfderiv_eq, mfderiv_comp y.val (f := j) (he.mdifferentiableAt (by simp))
    dj.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, dj.fderiv] at hz
  change mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (j y.val) (fderiv ℝ unitVec y.val u,0) = 0 at hz
  rw [unitVec_deriv y u hu,hj] at hz
  exact ((A.t i).immersion (y,center _) u 0 hu hz).1

lemma fixed_smooth (A : ListData P x d m) (g : Film P.M k m) (r : ℝ)
    (hr : ∀ᶠ a in 𝓝 r, constantAt A g a) (i : Fin m) (y : S k) :
    ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (liftFilm g i) (r,pt y) := by
  let j : ℝ × T k → T k := fun z => (unitVec z.2.1,0)
  have hj : j (r,pt y) = pt y := by simp [j,pt,unitVec,mem_sphere_zero_iff_norm.mp y.property]
  have he : ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ (A.t i).ext (j (r,pt y)) := by
    rw [hj]; exact (A.t i).regular (y,center _)
  have dj : ContDiffAt ℝ ∞ j (r,pt y) :=
    ((unitVec_smooth (radial_ne y)).comp (r,pt y) (f := fun z : ℝ × T k => z.2.1) contDiffAt_snd.fst).prodMk contDiffAt_const
  apply (he.comp _ dj.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (r,pt y)).eventually hr,
    (continuous_snd.fst.tendsto (r,pt y)).eventually (eventually_ne_nhds (radial_ne y))]
    with z h h'
  exact fixed_slice A g z.1 h i h' _

lemma interior_smooth (g : Film P.M k m) (hg : JetSpec.Admissible g)
    (i : Fin m) (s : Time) (y : S k) (h : s.val ∈ Ioo (0:ℝ) 1) :
    ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (liftFilm g i) (s.val,pt y) := by
  let w := (s.val,pt y)
  let a := fun z : ℝ × T k => clockVal z.1
  let b := fun z : ℝ × T k => radialPoint k z.2.1
  have da : ContDiffAt ℝ ∞ a w := contDiffAt_pi.mpr fun _ => contDiffAt_fst
  have db : ContMDiffAt 𝓘(ℝ,ℝ × T k) (roundSphere k).model ∞ b w :=
    (radialPoint_smooth (radial_ne y)).comp w (f := fun z : ℝ × T k => z.2.1)
      (contDiffAt_snd.fst.contMDiffAt)
  have hm : JetSpec.cube true ×ˢ (univ : Set (domains k m i)) ∈ 𝓝 (a w,b w) :=
    prod_mem_nhds (cube_open h) univ_mem
  exact ((hg i).1.contMDiffAt hm).comp w (da.contMDiffAt.prodMk db)

theorem immersed_of_general (A B : ListData P x d m) (g : Film P.M k m)
    (hg : JetSpec.Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ r ≤ δ, constantAt A g r) (hb : ∀ r, 1-δ ≤ r → constantAt B g r)
    (gen : JetSpec.General (ends k m δ) 1 g) : Immersed A B (liftFilm g) := by
  refine ⟨?_,δ,hδ,fun s hs i y => (onSphere (P := P) g i s y).trans (ha _ hs i y),
    fun s hs i y => (onSphere (P := P) g i s y).trans (hb _ hs i y)⟩
  intro i s y
  have sm : ContMDiffAt 𝓘(ℝ,ℝ × T k) P.M.model ∞ (liftFilm g i) (s.val,pt y) := by
    by_cases hl : s.val < δ
    · exact fixed_smooth A g _ ((gt_mem_nhds hl).mono fun a h => ha a (le_of_lt h)) i y
    by_cases hr : 1-δ < s.val
    · exact fixed_smooth B g _ ((lt_mem_nhds hr).mono fun a h => hb a (le_of_lt h)) i y
    exact interior_smooth (P := P) g hg i s y ⟨by linarith,by linarith⟩
  refine ⟨sm,((hg i).2 _ (clock_mem s)).2 _,?_⟩
  intro u hu hz
  have ker := slice_kernel (M := P.M) (liftFilm g i) s.val y sm u hz
  by_cases he : (clockVal s.val,radialPoint k y.val) ∈ ends k m δ i
  · rcases he with h|h
    · exact fixed_kernel A g _ (ha _ h) i y u hu ker
    · exact fixed_kernel B g _ (hb _ h) i y u hu ker
  exact free_kernel (P := P) g hg i s y
    (free_immersion gen _ (clock_mem s) i _ he (by
      change 2*k < P.M.dim; rw [P.dim]; omega)) u hu ker

lemma move_trans {F G L : Family P.M k m} (h : Move P F G) (j : Move P G L) :
    Move P F L := by
  intro i
  obtain ⟨K,ka,kb,kc⟩ := h i
  obtain ⟨J,ja,jb,jc⟩ := j i
  let a : C(Time × S k,P.M) := K.comp ⟨fun z => (0,z), continuous_const.prodMk continuous_id⟩
  let b : C(Time × S k,P.M) := K.comp ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
  let c : C(Time × S k,P.M) := J.comp ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
  let D := {z : Time × S k | z.1 = 0 ∨ z.1 = 1}
  let H : a.HomotopyRel b D := ⟨⟨K,fun _ => rfl,fun _ => rfl⟩,
    fun t z hz => (kc t _ _ hz).trans (ka _ _).symm⟩
  let I : b.HomotopyRel c D := ⟨⟨J,fun z => (ja z.1 z.2).trans (kb _ _).symm,fun _ => rfl⟩,
    fun t z hz => (jc t _ _ hz).trans (kb _ _).symm⟩
  let R := H.trans I
  exact ⟨R.toContinuousMap,fun s y => (R.apply_zero (s,y)).trans (ka s y),
    fun s y => (R.apply_one (s,y)).trans (jb s y),
    fun t s y hz => (R.eq_fst t (x := (s,y)) hz).trans (ka s y)⟩

theorem perturb (A B : ListData P x d m) (f : Film P.M k m)
    (hf : JetSpec.Admissible f) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ r ≤ δ, constantAt A f r) (hb : ∀ r, 1-δ ≤ r → constantAt B f r) :
    ∃ L : Family P.M k m, Immersed A B L ∧ Move P (liftFilm f) L := by
  let : ∀ i, CompactSpace (domains k m i) := fun _ => (sphereCoordinates k).compactSpace
  obtain ⟨H,h0,hs,hA,hg⟩ := MultiJet.perturbation m (domains k m) P.M true f
    (ends k m δ) hf (ends_relative hδ) 1 0 Fin.elim0
  obtain ⟨a,gen,_⟩ := hg.exists
  have fixed (b r : ℝ) (h : r ≤ δ ∨ 1-δ ≤ r) (i : Fin m) (z : roundSphere k) :
      H b i (clockVal r,z) = f i (clockVal r,z) :=
    ((hA b).2 i).1 (show (clockVal r,z) ∈ ends k m δ i from h)
  refine ⟨liftFilm (H a),immersed_of_general A B _ (hA a).1 hδ
    (fun r h i y => (fixed a r (.inl h) i _).trans (ha r h i y))
    (fun r h i y => (fixed a r (.inr h) i _).trans (hb r h i y)) gen,?_⟩
  intro i
  let K (z : Time × Time × S k) := H (z.1.val * a) i (clockVal z.2.1.val,sphereCoordinates k z.2.2)
  have hc : Continuous K := (hs i).continuousOn.comp_continuous
    ((continuous_fst.subtype_val.mul continuous_const).prodMk
      ((continuous_pi fun _ => continuous_snd.fst.subtype_val).prodMk
        ((sphereCoordinates k).continuous.comp continuous_snd.snd)))
    (fun z => ⟨trivial,clock_mem z.2.1,trivial⟩)
  refine ⟨⟨K,hc⟩,?_,?_,?_⟩
  · intro s y
    rw [onSphere]
    change H ((0 : ℝ)*a) i _ = _
    rw [zero_mul,h0]
  · intro s y
    rw [onSphere]
    change H ((1 : ℝ)*a) i _ = _
    rw [one_mul]
  · intro t s y e
    rw [onSphere]
    apply fixed
    rcases e with rfl|rfl
    · exact .inl hδ.le
    · exact .inr (sub_le_self _ hδ.le)

open SmoothManifolds
open SmoothManifolds.SmoothingHomotopies

set_option backward.isDefEq.respectTransparency false
lemma interior_iff {M : Manifold} {z : M} :
    z ∈ M.model.interior M ↔ z ∈ manifoldInterior M.presentation := by
  rw [← compl_intrinsicBoundary]
  refine ⟨fun h => ?_,fun h => Collars.interior_coord h⟩
  change extChartAt M.model z z ∈ interior (range M.model) at h
  rw [Support.AtlasComparison.extValue] at h
  intro hb
  have hj := (intrinsicBoundary_iff_chart M.presentation _ (M.compatible (chart_mem_atlas _ z))
    z (mem_chart_source _ z)).mp hb
  apply (mem_modelFace_iff_not_mem_interior _).mp hj
  apply interior_mono _ h
  rintro _ ⟨w,rfl⟩
  rw [M.inclusion]
  exact w.property

lemma inverse_coords_smooth (k : ℕ) :
    ContMDiff (roundSphere k).model 𝓘(ℝ,N k) ∞
      (fun z => ((sphereCoordinates k).symm z).val) := by
  intro z
  let c := chartAt (ModelData.ModelSpace (roundSphere k).dim (roundSphere k).kind) z
  have hc : c ∈ SphereTorusData.hemisphereAtlas k := chart_mem_atlas (ModelData.ModelSpace (roundSphere k).dim (roundSphere k).kind) z
  obtain ⟨i,b,_,ht,_,hs⟩ := hc
  have hz : z ∈ c.source := mem_chart_source _ _
  have hm := c.map_source hz
  rw [ht] at hm
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+1) => ℝ)).symm
  have hd : ContDiffAt ℝ ∞ (SphereTorusData.insertRoot i b) (c z).val :=
    (SphereTorus.contDiffOn_insertRoot i b).contDiffAt
      ((isOpen_lt (SphereTorus.contDiff_squareSum k).continuous continuous_const).mem_nhds hm)
  let j : (roundSphere k).carrier → ModelData.Euclidean k := fun y => (c y).val
  have he : ContMDiffAt (roundSphere k).model 𝓘(ℝ,ModelData.Euclidean k) ∞ j z := by
    exact contMDiffAt_extChartAt' (n := ∞) (I := (roundSphere k).model) (x := z) (mem_chart_source _ z)
  apply ((L.contDiff.contDiffAt.comp _ hd).contMDiffAt.comp z (f := j) he).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hz] with y hy
  change L y.val = L (SphereTorusData.insertRoot i b (c y).val)
  rw [← hs _ (c.map_source hy), c.left_inv hy]

def footMap (A : ListData P x d m) (i : Fin m) (z : roundSphere k) :=
  foot A i ((sphereCoordinates k).symm z)

lemma foot_smooth (A : ListData P x d m) (i : Fin m) :
    Smooth (roundSphere k) P.M (footMap A i) := by
  intro z
  have he := (A.t i).regular ((sphereCoordinates k).symm z,center _)
  exact he.comp z (f := fun a => pt ((sphereCoordinates k).symm a)) (g := (A.t i).ext) ((inverse_coords_smooth k z).prodMk_space contMDiffAt_const)

lemma foot_inside (A : ListData P x d m) (i : Fin m) (z : roundSphere k) :
    footMap A i z ∈ manifoldInterior P.M.presentation :=
  (interior_iff (M := P.M)).mp ((A.t i).inside ((sphereCoordinates k).symm z,center _))

lemma into_open {D M : Manifold} (f : D → M) (hf : Smooth D M f)
    (hi : ∀ z, f z ∈ manifoldInterior M.presentation)
    (ho : IsOpen (manifoldInterior M.presentation)) :
    ManifoldSmooth D.presentation.smoothStructure.val
      (openSubsetAtlas M.presentation.smoothStructure.val (manifoldInterior M.presentation) ho)
      (fun z => ⟨f z,hi z⟩) := by
  intro z
  refine ⟨((hf.continuous.subtype_mk hi).continuousAt),?_⟩
  rintro c hc _ ⟨ne,e,he,rfl⟩ hz hy
  exact (((Support.AtlasComparison.maps D M f).mp hf z).2 c hc e he hz (by simpa using hy))

abbrev Clock := ModelData.Euclidean 1

lemma product_smooth (D M : Manifold) {a : ModelKind}
    (R : SmoothManifold 1 .euclidean Clock)
    (hR : euclideanChart 1 ∈ R.smoothStructure.val)
    (C : ProductData.ProductCoordinates 1 .euclidean D.dim D.kind a)
    (Q : SmoothManifold (1 + D.dim) a (Clock × D))
    (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (ProductData.productAtlas C R.smoothStructure.val D.presentation.smoothStructure.val))
    (g : Clock × D → M) (hg : IsSmoothMap Q M.presentation g) :
    ContMDiff (𝓘(ℝ,Clock).prod D.model) M.model ∞ g := by
  intro z
  let e := Atlas.chart D z.2
  let d := Atlas.chart M (g z)
  let c := ProductData.productChart C (euclideanChart 1) e
  have hc : c ∈ Q.smoothStructure.val := by
    rw [hQ]
    apply subset_maximalExtension (productAtlas_isContDiffAtlas C (⊤ : ℕ∞) _ _
      R.smoothStructure.property.1 D.presentation.smoothStructure.property.1)
    exact ⟨euclideanChart 1,hR,e,D.compatible (chart_mem_atlas _ _),rfl⟩
  have hze : z.2 ∈ e.source := mem_chart_source _ _
  have hzc : z ∈ c.source := by simpa [c] using hze
  obtain ⟨U,ho,hu,H,hH,he⟩ := (hg z).2 c hc d (M.compatible (chart_mem_atlas _ _)) hzc
    (mem_chart_source _ _)
  refine contMDiffAt_iff_target.mpr ⟨(hg z).1,?_⟩
  let I := 𝓘(ℝ,Clock).prod D.model
  have hs : ContMDiffAt I 𝓘(ℝ,ModelData.Euclidean D.dim) ∞ (fun w => (e w.2).val) z := by
    have he' : ContMDiffAt D.model 𝓘(ℝ,ModelData.Euclidean D.dim) ∞
        (fun w => (e w).val) z.2 := by
      simp only [show (fun w => (e w).val) = extChartAt D.model z.2 from
        funext fun w => (Support.AtlasComparison.extValue D z.2 w).symm]
      exact contMDiffAt_extChartAt' (mem_chart_source _ _)
    exact he'.comp z (f := Prod.snd) contMDiffAt_snd
  have hp : ContMDiffAt I 𝓘(ℝ,ModelData.Euclidean (1+D.dim)) ∞ (fun w => (c w).val) z :=
    C.linearEquiv.contDiff.contDiffAt.contMDiffAt.comp z
      (f := fun w : Clock × D => (w.1,(e w.2).val)) (contMDiffAt_fst.prodMk_space hs)
  apply ((hH.contDiffAt (ho.mem_nhds hu)).contMDiffAt.comp z
    (f := fun w => (c w).val) hp).congr_of_eventuallyEq
  filter_upwards [he] with w hw
  exact (Support.AtlasComparison.extValue M (g z) (g w)).trans hw.symm

/-- Whitney approximation on the extended cylinder, with both half-infinite
end collars fixed pointwise throughout the deformation. -/
theorem approximate (D M : Manifold) (f : Clock × D → M) (a b : D → M)
    (ha : Smooth D M a) (hb : Smooth D M b) (cf : Continuous f)
    (hi : ∀ z, f z ∈ manifoldInterior M.presentation)
    (hl : ∀ z : Clock × D, z.1 0 ≤ 1/8 → f z = a z.2)
    (hr : ∀ z : Clock × D, 1-1/8 ≤ z.1 0 → f z = b z.2) :
    ∃ g : Clock × D → M, ContMDiff (𝓘(ℝ,Clock).prod D.model) M.model ∞ g ∧
      (∀ z, g z ∈ M.model.interior M) ∧
      ∃ H : C(Time × Clock × D,M), (∀ z, H (0,z) = f z) ∧ (∀ z, H (1,z) = g z) ∧
        ∀ t z, z.1 0 ≤ 1/8 ∨ 1-1/8 ≤ z.1 0 → H (t,z) = f z := by
  obtain ⟨R,hR⟩ := standardEuclidean_exists 1
  obtain ⟨C,Q,_,hQ⟩ := exists_ordinaryProduct_smoothManifold R D.presentation (Or.inl rfl)
  have hs := timeProduct_snd_smooth D.presentation R hR C Q hQ
  have ho := isOpen_manifoldInterior M.presentation
  obtain ⟨E,hAE,hEM⟩ := interior_euclidean_structure M.presentation ho
  have toE (u : D → M) (hu : Smooth D M u) (hui : ∀ x, u x ∈ manifoldInterior M.presentation) :
      IsSmoothMap Q E (fun z => ⟨u z.2,hui z.2⟩) := by
    have h := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ M.presentation.smoothStructure.property.1
        (manifoldInterior M.presentation) ho).1 _ id (into_open u hu hui ho) hAE
    exact manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.presentation.smoothStructure.property.1.1
      _ _ hs h
  have ia : ∀ x, a x ∈ manifoldInterior M.presentation := fun x =>
    hl (0,x) (by change (0:ℝ) ≤ 1/8; norm_num) ▸ hi (0,x)
  have ib : ∀ x, b x ∈ manifoldInterior M.presentation := fun x =>
    hr ((fun _ => 1),x) (by norm_num) ▸ hi ((fun _ => 1),x)
  let A : Set (Clock × D) := {z | z.1 0 ≤ 1/8 ∨ 1-1/8 ≤ z.1 0}
  let F : Clock × D → manifoldInterior M.presentation := fun z => ⟨f z,hi z⟩
  have ct : Continuous (fun z : Clock × D => z.1 0) := (continuous_apply _).comp continuous_fst
  have ca : IsClosed A := (isClosed_le ct continuous_const).union (isClosed_le continuous_const ct)
  have loc : LocallySmoothOnSubsetToManifold Q.smoothStructure.val E.smoothStructure.val
      A (fun z => F z.val) := by
    intro z
    rcases z.property with hz|hz
    · refine ⟨{w | w.1 0 < 1/2},isOpen_Iio.preimage ct,show z.val.1 0 < 1/2 by linarith,
        _,fun w _ => toE a ha ia w,?_⟩
      intro w hw
      change w.val.1 0 < 1/2 at hw
      exact Subtype.ext (hl w.val (w.property.resolve_right (by linarith))).symm
    · refine ⟨{w | 1/2 < w.1 0},isOpen_Ioi.preimage ct,show 1/2 < z.val.1 0 by linarith,
        _,fun w _ => toE b hb ib w,?_⟩
      intro w hw
      change 1/2 < w.val.1 0 at hw
      exact Subtype.ext (hr w.val (w.property.resolve_left (by linarith))).symm
  obtain ⟨G,hG,_,H,hH,h0,h1,hfix,_⟩ :=
    RelativeManifoldApproximation.relative_manifold_approximation Q E A F univ ca
      (cf.subtype_mk hi) loc isOpen_univ (fun _ => trivial)
  have hg := manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ E.smoothStructure.property.1.1 G
    Subtype.val hG hEM
  exact ⟨_,product_smooth D M R hR C Q hQ _ hg,
    fun z => (interior_iff (M := M)).mpr (G z).property, ⟨_,hH.subtype_val⟩,
    fun z => congrArg Subtype.val (h0 z),fun z => congrArg Subtype.val (h1 z),
    fun t z h => congrArg Subtype.val (hfix t z h)⟩

def clip : ℝ → Time := projIcc 0 1 zero_le_one
lemma clip_left {r : ℝ} (h : r ≤ 0) : clip r = 0 := projIcc_of_le_left _ h
lemma clip_right {r : ℝ} (h : 1 ≤ r) : clip r = 1 := projIcc_of_right_le _ h

def speed (r : ℝ) := min (8*r-1) (8*(1-r)-1)
def param (t : Time) (r : ℝ) := clip (r + t.val*(r-1/2))
def depth (t : Time) (r : ℝ) := clip (t.val * speed r)

lemma early (t : Time) {r : ℝ} (h : r ≤ 1/8) : depth t r = 0 :=
  clip_left (mul_nonpos_of_nonneg_of_nonpos t.property.1
    ((min_le_left _ _).trans (by linarith)))
lemma late (t : Time) {r : ℝ} (h : 1-1/8 ≤ r) : depth t r = 0 :=
  clip_left (mul_nonpos_of_nonneg_of_nonpos t.property.1
    ((min_le_right _ _).trans (by linarith)))
lemma early_param {r : ℝ} (h : r ≤ 1/4) : param 1 r = 0 := by
  apply clip_left
  change r + 1*(r-1/2) ≤ 0
  linarith
lemma late_param {r : ℝ} (h : 3/4 ≤ r) : param 1 r = 1 := by
  apply clip_right
  change 1 ≤ r + 1*(r-1/2)
  linarith

theorem prepare (A B : ListData P x d m) (F : Family P.M k m)
    (cf : ∀ i, Continuous (fun p : Time × S k => atCore (P := P) F p.1 (i,p.2)))
    (e : ∀ i y, atCore (P := P) F 0 (i,y) = foot A i y ∧
        atCore (P := P) F 1 (i,y) = foot B i y) :
    ∃ f : Film P.M k m, Move P F (liftFilm f) ∧
      ∀ i, Continuous (f i) ∧ (∀ z, f i z ∈ manifoldInterior P.M.presentation) ∧
        (∀ z : Clock × roundSphere k, z.1 0 ≤ 1/8 → f i z = footMap A i z.2) ∧
        (∀ z : Clock × roundSphere k, 1-1/8 ≤ z.1 0 → f i z = footMap B i z.2) := by
  obtain ⟨R⟩ := InteriorHomotopies.interior_inclusion_homotopy_equivalence P.M.presentation
  let J (i : Fin m) (z : Time × ℝ × S k) :=
    R.homotopy (depth z.1 z.2.1,atCore (P := P) F (param z.1 z.2.1) (i,z.2.2))
  have cj (i) : Continuous (J i) := by
    have cc : Continuous clip := continuous_projIcc
    have cd : Continuous (fun z : Time × ℝ × S k => depth z.1 z.2.1) := by
      apply cc.comp (f := fun z : Time × ℝ × S k => z.1.val * speed z.2.1)
      unfold speed; fun_prop
    have cp : Continuous (fun z : Time × ℝ × S k => param z.1 z.2.1) :=
      cc.comp (f := fun z : Time × ℝ × S k => z.2.1 + z.1.val*(z.2.1-1/2)) (by fun_prop)
    exact R.smooth_homotopy.1.comp (cd.prodMk ((cf i).comp (cp.prodMk continuous_snd.snd)))
  have j0 (i) (s : Time) (y) : J i (0,s.val,y) = atCore (P := P) F s (i,y) := by
    have hp : param 0 s.val = s := by
      change clip (s.val + 0 * _) = s
      rw [zero_mul,add_zero]; exact projIcc_val _ _
    have hd : depth 0 s.val = 0 := clip_left (by change (0:ℝ)*_ ≤ 0; simp)
    simp only [J,hp,hd]; exact R.homotopy_zero _
  have jend (t : Time) (i) (s : Time) (y) (h : s = 0 ∨ s = 1) :
      J i (t,s.val,y) = atCore (P := P) F s (i,y) := by
    have he : depth t s.val = 0 ∧ param t s.val = s := by
      rcases h with rfl|rfl
      · refine ⟨early t (by change (0:ℝ) ≤ 1/8; norm_num),clip_left ?_⟩
        change 0 + t.val*(0-1/2) ≤ 0
        linarith [t.property.1]
      · refine ⟨late t (by change 1-1/8 ≤ (1:ℝ); norm_num),clip_right ?_⟩
        change 1 ≤ 1 + t.val*(1-1/2)
        linarith [t.property.1]
    simp only [J,he.1,he.2]; exact R.homotopy_zero _
  let f : Film P.M k m := fun i z => J i (1,z.1 0,(sphereCoordinates k).symm z.2)
  refine ⟨f,?_,?_⟩
  · intro i
    refine ⟨⟨fun z => J i (z.1,z.2.1.val,z.2.2),(cj i).comp
      (continuous_fst.prodMk (continuous_snd.fst.subtype_val.prodMk continuous_snd.snd))⟩,
      j0 i,?_,fun t s y => jend t i s y⟩
    intro s y
    rw [onSphere]
    simp only [f,clockVal,Homeomorph.symm_apply_apply]
    rfl
  intro i
  refine ⟨(cj i).comp (continuous_const.prodMk (((continuous_apply (0 : Fin 1)).comp
    continuous_fst).prodMk ((sphereCoordinates k).symm.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro z
    let r := z.1 (0 : Fin 1)
    let y := (sphereCoordinates k).symm z.2
    by_cases ha : r ≤ 1/4
    · have h : atCore (P := P) F (param 1 r) (i,y) ∈ manifoldInterior P.M.presentation := by
        rw [early_param ha,(e i y).1]; exact foot_inside A i z.2
      exact R.preserves_interior (depth 1 r) ⟨_,h⟩
    by_cases hb : 3/4 ≤ r
    · have h : atCore (P := P) F (param 1 r) (i,y) ∈ manifoldInterior P.M.presentation := by
        rw [late_param hb,(e i y).2]; exact foot_inside B i z.2
      exact R.preserves_interior (depth 1 r) ⟨_,h⟩
    have hd : depth 1 r = 1 := by
      apply clip_right
      change 1 ≤ 1 * min (8*r-1) (8*(1-r)-1)
      rw [one_mul]; exact le_min (by linarith) (by linarith)
    change R.homotopy (depth 1 r,atCore (P := P) F (param 1 r) (i,y)) ∈ _
    rw [hd]
    exact (R.homotopy_one _).symm ▸ (R.inverse _).property
  · intro z h
    simp only [f,J,early 1 h,early_param (show z.1 0 ≤ 1/4 by linarith)]
    exact (R.homotopy_zero _).trans (e _ _).1
  · intro z h
    simp only [f,J,late 1 h,late_param (show 3/4 ≤ z.1 0 by linarith)]
    exact (R.homotopy_zero _).trans (e _ _).2

theorem immersion : MovieImmersionSpec.immersion := by
  intro X ξ k m _ P x d A B F cf e
  obtain ⟨f,mf,hf⟩ := prepare A B F cf e
  choose g sg ig H h0 h1 hfix using fun i =>
    approximate (roundSphere k) P.M (f i) (footMap A i) (footMap B i)
      (foot_smooth A i) (foot_smooth B i) (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2
  let G : Film P.M k m := g
  have adm : JetSpec.Admissible G := by
    intro i
    refine ⟨(sg i).contMDiffOn,fun t _ => ⟨?_,fun z => ig i (t,z)⟩⟩
    have ht : ContMDiff (roundSphere k).model 𝓘(ℝ,Clock) ∞
        (fun _ : roundSphere k => (show Clock from t)) := contMDiff_const
    exact (sg i).comp (ht.prodMk contMDiff_id)
  have fixed (i : Fin m) (z : Clock × roundSphere k) (h : z.1 0 ≤ 1/8 ∨ 1-1/8 ≤ z.1 0) :
      G i z = f i z := (h1 i z).symm.trans (hfix i 1 z h)
  have ha : ∀ r ≤ 1/8, constantAt A G r := by
    intro r hr i y
    let z : Clock × roundSphere k := (clockVal r,sphereCoordinates k y)
    refine (fixed i z (.inl hr)).trans (((hf i).2.2.1 z hr).trans ?_)
    simp only [footMap,z,Homeomorph.symm_apply_apply]
  have hb : ∀ r, 1-1/8 ≤ r → constantAt B G r := by
    intro r hr i y
    let z : Clock × roundSphere k := (clockVal r,sphereCoordinates k y)
    refine (fixed i z (.inr hr)).trans (((hf i).2.2.2 z hr).trans ?_)
    simp only [footMap,z,Homeomorph.symm_apply_apply]
  obtain ⟨L,hl,ml⟩ := perturb A B G adm (by norm_num : (0:ℝ) < 1/8) ha hb
  refine ⟨L,hl,move_trans mf (move_trans ?_ ml)⟩
  intro i
  let u : Time × Time × S k → Time × Clock × roundSphere k :=
    fun z => (z.1,clockVal z.2.1.val,sphereCoordinates k z.2.2)
  have cu : Continuous u := continuous_fst.prodMk
    ((continuous_pi fun _ => continuous_snd.fst.subtype_val).prodMk
      ((sphereCoordinates k).continuous.comp continuous_snd.snd))
  refine ⟨(H i).comp ⟨u,cu⟩,?_,?_,?_⟩
  · intro s y
    rw [onSphere]; exact h0 i _
  · intro s y
    rw [onSphere]; exact h1 i _
  · intro t s y h
    rw [onSphere]
    apply hfix
    rcases h with rfl|rfl
    · exact .inl (by change (0:ℝ) ≤ 1/8; norm_num)
    · exact .inr (by change 1-1/8 ≤ (1:ℝ); norm_num)

end IndexGeometry.TOP08.MovieImmersion
