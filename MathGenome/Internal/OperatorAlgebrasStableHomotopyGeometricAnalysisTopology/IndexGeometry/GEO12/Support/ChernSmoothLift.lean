import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernSmoothLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.ChernSmoothLift
open TOP05 ChernForms JointTopology.Bundles Frames FrameEquivalence SmoothFrames
open Specs.Geo0702.Core.Principal SmoothManifolds BundleData FrameData Filter Set
open scoped Topology
open Support.AtlasComparison
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {W : SmoothBundle M ℂ} {V : PlaneBundle ℂ M}
  (u : Forget.Underlying W V) (h : W.Metric)

theorem rank_eq : (fixed u).rank = W.rank := by
  change Module.finrank ℂ (V.part u.n).F = W.rank
  simpa [Forget.Vec] using u.charts.model.finrank_eq.symm

def fiber (x : M) : W.fiber x ≃ₗ[ℂ] (fixed u).E x :=
  Forget.Proof.frame u.charts x

theorem read (a x : M) (hx : x ∈ W.patch a) (v : W.fiber x) :
    (PlaneBundle.chart (fixed u) a ⟨x,fiber u x v⟩).2 = u.charts.model (W.coord a x v) :=
  Forget.Proof.readFrame u.charts a x hx v


variable {u h}

theorem assemble (D : Data u h)
    (bridge : ∀ (U : Set M) (ho : IsOpen U) (s : ∀ x, W.fiber x),
      Plot D.A (openManifold D.S U ho) (fun x => ⟨x.val,D.e x.val (s x.val)⟩) →
        W.SectionOn U s) : Nonempty (Presentation u h) := by
  classical
  have build (U : Set M) (s : Local D U) (x : M) :
      ∃ f : Std ℂ (fixed u).rank ≃ₗ[ℂ] W.fiber x, ∀ hx : x ∈ U,
        (∀ v, D.J.ev (s.s ⟨x,hx⟩) v = ⟨x,D.e x (f v)⟩) ∧
        ∀ v w, h.h x (f v) (f w) = JointTopology.Bundles.Frames.pairing w v := by
    by_cases hx : x ∈ U
    · obtain ⟨a,ha,hb⟩ := D.J.linear x _ (s.proj ⟨x,hx⟩)
      refine ⟨a.trans (D.e x).symm,fun _ => ⟨?_,?_⟩⟩
      · intro v
        simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,ha]
      · intro v w
        rw [← D.metric]
        simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
        exact hb w v
    · refine ⟨?_,fun hu => (hx hu).elim⟩
      rw [D.rank]
      exact (W.coord x x).symm
  choose f hf using build
  have cols (U : Set M) (s : Local D U) v : W.SectionOn U (fun x => f U s x v) := by
    apply bridge U s.opened
    have he := (D.evaluates.2 _ s.s).1.mp s.smooth v
    simpa only [(show (fun x : U => D.J.ev (s.s x) v) =
      fun x : U => ⟨x.val,D.e x.val (f U s x.val v)⟩ from
        funext fun x => (hf U s x.val x.property).1 v)] using he
  refine ⟨{ toData := D
            frame := fun {U} => f U
            eval := fun s x => (hf _ s x.val x.property).1
            orthonormal := fun s x hx => (hf _ s x hx).2
            columns := fun {U} => cols U
            coordinates := ?_
            change := ?_
            cover := ?_ }⟩
  · intro U s t ht i
    apply ContMDiffOn.congr (h.smooth U s.opened t _ ht (cols U s (Pi.single i 1)))
    intro x hx
    have eq := (hf U s x hx).2 ((f U s x).symm (t x)) (Pi.single i 1)
    rw [LinearEquiv.apply_symm_apply] at eq
    simpa [JointTopology.Bundles.Frames.pairing, Pi.single_apply] using eq.symm
  · intro U T s t x hx hy g hg v
    have eq := D.J.act (s.s ⟨x,hx⟩) g v
    rw [hg,(hf T t x hy).1,(hf U s x hx).1] at eq
    exact (f U s x).symm_apply_eq.mpr ((D.e x).injective (Bundle.TotalSpace.mk_inj.mp eq))
  · intro x
    obtain ⟨c,hc,hx⟩ := D.B.covers x
    exact ⟨c.baseSet,hx,⟨c.isOpen_baseSet,c.section,c.section_proj,
      Geo0702.Holonomy.Induced.smooth_chart_section D.B ⟨c,hc⟩ _ _ rfl⟩⟩

variable (u h)
def basis (W : SmoothBundle M ℂ) (a : M) (i : Fin W.rank) (x : M) :=
  (W.coord a x).symm (Pi.single i 1)

lemma basis_section (a : M) (i : Fin W.rank) : W.SectionOn (W.patch a) (basis W a i) := by
  intro b j
  rw [inter_comm]
  exact W.transition b a _ j

lemma expand (a x : M) (v w : W.fiber x) :
    h.h x v w = ∑ i, W.coord a x v i * h.h x (basis W a i x) w := by
  let L : W.fiber x →ₗ[ℂ] ℂ :=
    { toFun := fun y => h.h x y w
      map_add' := fun y z => h.add x y z w
      map_smul' := fun c y => h.linear x c y w }
  have eq := congrArg (L ∘ (W.coord a x).symm)
    ((Pi.basisFun ℂ (Fin W.rank)).sum_repr (W.coord a x v))
  simp only [Function.comp_apply, map_sum, map_smul, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearEquiv.symm_apply_apply] at eq
  exact eq.symm

lemma continuousPair {X : Type} [TopologicalSpace X] (f : X → M)
    (s t : ∀ y, W.fiber (f y)) (z : X) (hf : ContinuousAt f z)
    (hs : ContinuousAt (fun y => W.coord (f z) (f y) (s y)) z)
    (ht : ContinuousAt (fun y => W.coord (f z) (f y) (t y)) z) :
    ContinuousAt (fun y => h.h (f y) (s y) (t y)) z := by
  let a := f z
  simp_rw [expand h a _ (s _) (t _)]
  apply tendsto_finsetSum
  intro i _
  apply ((continuousAt_pi.mp hs) i).mul
  simp_rw [h.hermitian _ (t _) (basis W a i _),expand h a _ (t _) (basis W a i _)]
  apply ContinuousAt.star
  apply tendsto_finsetSum
  intro j _
  apply ((continuousAt_pi.mp ht) j).mul
  exact ((ContMDiffOn.continuousOn (h.smooth _ (W.opened a) _ _
    (basis_section a j) (basis_section a i))).continuousAt
      ((W.opened a).mem_nhds (W.covers a))).comp hf

lemma coordContinuous {X : Type} [TopologicalSpace X] (f : X → M)
    (s : ∀ y, (fixed u).E (f y)) (z : X) (hf : ContinuousAt f z)
    (hs : ContinuousAt (fun y => (PlaneBundle.chart (fixed u) (f z) ⟨f y,s y⟩).2) z) :
    ContinuousAt (fun y => W.coord (f z) (f y) ((fiber u (f y)).symm (s y))) z := by
  apply (u.charts.model.toContinuousLinearEquiv.symm.continuous.continuousAt.comp hs).congr_of_eventuallyEq
  filter_upwards [hf ((W.opened (f z)).mem_nhds (W.covers (f z)))] with y hy
  apply u.charts.model.injective
  rw [← read u _ _ hy,LinearEquiv.apply_symm_apply]
  exact (u.charts.model.apply_symm_apply _).symm

def transported : (fixed u).Metric where
  inner x v w := h.h x ((fiber u x).symm w) ((fiber u x).symm v)
  symm x v w := (h.hermitian x _ _).symm
  add x v w t := by rw [map_add,h.add]
  smul x v c w := by rw [map_smul,h.linear]
  pos x v hv := h.positive x _ ((map_ne_zero_iff _ (fiber u x).symm.injective).mpr hv)
  continuous := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨hf,hc⟩ := (FiberBundle.continuousAt_totalSpace _ id).mp (continuousAt_id (x := z))
    exact continuousPair h (fun p : ((fixed u).sum (fixed u)).Total => p.1)
      (fun p => (fiber u p.1).symm p.2.2) (fun p => (fiber u p.1).symm p.2.1) z hf
      (coordContinuous u (fun p : ((fixed u).sum (fixed u)).Total => p.1) (fun p => p.2.2) z hf hc.snd)
      (coordContinuous u (fun p : ((fixed u).sum (fixed u)).Total => p.1) (fun p => p.2.1) z hf hc.fst)

variable {S : SmoothManifold M.dim .euclidean M}

def shifted (back : IsSmoothMap S M.presentation id) (E : SmoothBundle M ℝ) :
    BundleData.SmoothCocycle S E.rank M where
  baseSet := E.patch
  isOpen_baseSet := E.opened
  covers := (cocycle E).covers
  g := (cocycle E).g
  self := (cocycle E).self
  comp := (cocycle E).comp
  smooth a b x hx := VectorSmoothAt.comp (g := id)
    M.presentation.smoothStructure.property.1.1 ((cocycle E).smooth a b x hx) (back x)

variable (R : Atlas.RealForm M W)
def join : ModelData.Euclidean R.B.rank ≃ₗ[ℝ] Forget.Vec W where
  toFun v i := ⟨v (R.indices (.inl i)),v (R.indices (.inr i))⟩
  invFun w j := Sum.elim (fun i => (w i).re) (fun i => (w i).im) (R.indices.symm j)
  left_inv v := by
    funext j
    obtain ⟨i,rfl⟩ := R.indices.surjective j
    cases i <;> simp
  right_inv w := by funext i; simp
  map_add' v w := by funext i; rfl
  map_smul' c v := by funext i; apply Complex.ext <;> simp

theorem join_coord (a x : M) (v : W.fiber x) :
    join R (R.B.coord a x (R.e x v)) = W.coord a x v := by
  funext i
  exact Complex.ext (R.re a x v i) (R.im a x v i)

lemma smoothComplex {U : Set M} (ho : IsOpen U) {f : M → ℂ}
    (hf : ScalarOn M U f) (back : IsSmoothMap S M.presentation id) :
    SmoothOnBase S f U := by
  intro x hx
  obtain ⟨hr,hi⟩ := complexScalar.mp hf
  have hr' : VectorSmoothAt M.presentation.smoothStructure.val (fun y => (f y).re) x :=
    (scalarContDiffAt_iff _ _ _ _).mp ((scalars M _ ho _).mp hr x hx)
  have hi' : VectorSmoothAt M.presentation.smoothStructure.val (fun y => (f y).im) x :=
    (scalarContDiffAt_iff _ _ _ _).mp ((scalars M _ ho _).mp hi x hx)
  exact VectorSmoothAt.comp (f := f) (g := id) M.presentation.smoothStructure.property.1.1
    ((hr'.prod hi').postcomp Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff) (back x)

section Realized
variable {r : ℕ} {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean r) E)]
  (B : BundleData.SmoothVectorBundle S r M E)
  (e : ∀ x, W.fiber x ≃+ E x)
  (L : ModelData.Euclidean r ≃ₗ[ℝ] Forget.Vec W)
  (dom : B.baseSet = W.patch)
  (co : ∀ a x, x ∈ W.patch a → ∀ v, L (B.trivialization a ⟨x,e x v⟩).2 = W.coord a x v)

include dom co in
theorem topology :
    ∃ H : Bundle.TotalSpace (ModelData.Euclidean r) E ≃ₜ (fixed u).Total,
      ∀ x v, H ⟨x,v⟩ = ⟨x,fiber u x ((e x).symm v)⟩ := by
  let F : Bundle.TotalSpace (ModelData.Euclidean r) E → (fixed u).Total :=
    fun z => ⟨z.1,fiber u z.1 ((e z.1).symm z.2)⟩
  let G : (fixed u).Total → Bundle.TotalSpace (ModelData.Euclidean r) E :=
    fun z => ⟨z.1,e z.1 ((fiber u z.1).symm z.2)⟩
  have hb (x : M) : (B.trivialization x).baseSet = W.patch x := by
    rw [B.trivialization_baseSet,dom]
  refine ⟨⟨⟨F,G,?_,?_⟩,?_,?_⟩,fun _ _ => rfl⟩
  · rintro ⟨x,v⟩; simp [G,F]
  · rintro ⟨x,v⟩; simp [G,F]
  · rw [continuous_iff_continuousAt]
    intro z
    have hz : z ∈ (B.trivialization z.1).source := by
      rw [Bundle.Trivialization.mem_source,hb]; exact W.covers _
    have hp := (B.trivialization z.1).continuousAt_proj hz
    have hc := ((B.trivialization z.1).continuousOn.continuousAt
      ((B.trivialization z.1).open_source.mem_nhds hz)).snd
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨hp,?_⟩
    apply (u.charts.model.toContinuousLinearEquiv.continuous.continuousAt.comp
      (L.toContinuousLinearEquiv.continuous.continuousAt.comp hc)).congr_of_eventuallyEq
    filter_upwards [hp ((W.opened z.1).mem_nhds (W.covers z.1))] with y hy
    refine (read u z.1 y.1 hy ((e y.1).symm y.2)).trans ?_
    rw [← co _ _ hy,AddEquiv.apply_symm_apply]
    rfl
  · rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨hp,hc⟩ := (FiberBundle.continuousAt_totalSpace _ id).mp (continuousAt_id (x := z))
    have ht := coordContinuous u (fun p : (fixed u).Total => p.1) (fun p => p.2) z hp hc
    refine (B.trivialization z.1).continuousAt_of_comp_left hp ?_ ?_
    · rw [hb]; exact W.covers _
    apply (hp.prodMk (L.symm.toContinuousLinearEquiv.continuous.continuousAt.comp ht)).congr_of_eventuallyEq
    filter_upwards [hp ((W.opened z.1).mem_nhds (W.covers z.1))] with y hy
    apply Prod.ext
    · exact (B.trivialization z.1).coe_fst' (by rw [hb]; exact hy)
    · exact L.eq_symm_apply.mpr (co _ _ hy _)

include dom co in
lemma smoothSection (fw : IsSmoothMap M.presentation S id)
    {U : Set M} (ho : IsOpen U) (s : ∀ x, W.fiber x)
    (hs : IsSmoothMap (openManifold S U ho) B.totalManifold
      (fun z => ⟨z.val,e z.val (s z.val)⟩)) : W.SectionOn U s := by
  intro a i
  let g : U → Bundle.TotalSpace (ModelData.Euclidean r) E :=
    fun z => ⟨z.val,e z.val (s z.val)⟩
  let f : M → ℂ := fun x => W.coord a x (s x) i
  have aux (x : M) (hx : x ∈ U ∩ W.patch a) :
      VectorSmoothAt M.presentation.smoothStructure.val f x := by
    let z : U := ⟨x,hx.1⟩
    have hb : (g z).1 ∈ B.baseSet a := by rw [dom]; exact hx.2
    have ht := VectorSmoothAt.comp (g := g) B.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B a (g z) hb) (hs z)
    let t := fun y => (B.trivialization a (g y)).2
    have ht' : VectorSmoothAt (openSubsetAtlas S.smoothStructure.val U ho) t z := by
      refine ⟨ht.1,fun c hc => ht.2 c ?_⟩
      change c ∈ (exists_openSubset_smoothManifold S U ho).choose.smoothStructure.val
      rw [(exists_openSubset_smoothManifold S U ho).choose_spec.2.1]
      exact subset_maximalExtension
        (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U ho) hc
    have hv : VectorSmoothAt S.smoothStructure.val f x := by
      apply (((ht'.totalize ho).postcomp L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).postcomp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin W.rank => ℂ) i).contDiff).congr
      filter_upwards [ho.mem_nhds hx.1,(W.opened a).mem_nhds hx.2] with y hy ha
      rw [totalize_of_mem t y hy]
      exact congrFun (co a y ha (s y)) i
    exact VectorSmoothAt.comp (f := f) (g := id) S.smoothStructure.property.1.1 hv (fw x)
  apply complexScalar.mpr
  constructor
  · apply (scalars M _ (ho.inter (W.opened a)) _).mpr
    intro x hx
    exact (scalarContDiffAt_iff _ _ _ _).mpr ((aux x hx).postcomp Complex.reCLM.contDiff)
  · apply (scalars M _ (ho.inter (W.opened a)) _).mpr
    intro x hx
    exact (scalarContDiffAt_iff _ _ _ _).mpr ((aux x hx).postcomp Complex.imCLM.contDiff)

include dom co in
theorem realized (fw : IsSmoothMap M.presentation S id) (back : IsSmoothMap S M.presentation id) :
    Nonempty (Presentation u h) := by
  obtain ⟨H,over⟩ := topology u B e L dom co
  let model : Forget.Vec W ≃ₗ[ℂ] Std ℂ (fixed u).rank :=
    u.charts.model.trans (fixed u).standard.toLinearEquiv
  let A : Lift S (fixed u) := {
    dim := r
    index := M
    E := E
    B := B
    e := fun x => (e x).symm.trans (fiber u x).toAddEquiv
    total := H
    over := over
    model := L.trans (model.restrictScalars ℝ)
    adapted := by
      intro a x hx
      rw [dom] at hx
      refine ⟨((fiber u x).symm.trans (W.coord a x)).trans model,fun v => ?_⟩
      change model (W.coord a x ((fiber u x).symm (fiber u x ((e x).symm v)))) =
        model (L (B.trivialization a ⟨x,v⟩).2)
      rw [LinearEquiv.symm_apply_apply,← co a x hx,AddEquiv.apply_symm_apply] }
  have reg : Regular A (some (transported u h)) := by
    intro a j k
    let sec (i : Fin r) (x : M) := (W.coord a x).symm (L (Pi.single i 1))
    have ok (i : Fin r) : W.SectionOn (W.patch a) (sec i) := by
      intro b l
      rw [inter_comm]
      exact W.transition b a _ l
    have hs := smoothComplex (W.opened a)
      (h.smooth _ (W.opened a) _ _ (ok k) (ok j)) back
    intro x hx
    change x ∈ B.baseSet a at hx
    rw [dom] at hx
    apply VectorSmoothAt.congr (f := fun y => h.h y (sec k y) (sec j y)) (hs x hx)
    filter_upwards [(W.opened a).mem_nhds hx] with y hy
    have eq (i : Fin r) : (B.trivialization a).symm y (Pi.single i 1) = e y (sec i y) := by
      have ht : y ∈ (B.trivialization a).baseSet := by
        rw [B.trivialization_baseSet,dom]; exact hy
      have he : (B.trivialization a ⟨y,e y (sec i y)⟩).2 = Pi.single i 1 := by
        apply L.injective
        rw [co a y hy]
        exact (W.coord a y).apply_symm_apply _
      exact he ▸ (B.trivialization a).symm_apply_apply_mk ht (e y (sec i y))
    change h.h y _ _ = h.h y
      ((fiber u y).symm (fiber u y ((e y).symm ((B.trivialization a).symm y (Pi.single k 1)))))
      ((fiber u y).symm (fiber u y ((e y).symm ((B.trivialization a).symm y (Pi.single j 1)))))
    rw [eq k,eq j,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  obtain ⟨C,_⟩ := (SmoothFrames.frames ℂ (fixed u).rank).2
  obtain ⟨P,_,_,J,hJ,_⟩ := (SmoothFrames.tautological ℂ A).2 (transported u h) reg C
  let D : Data u h := {
    S := S
    forward := fw
    backward := back
    A := A
    m := transported u h
    e := fiber u
    metric := by intro x v w; simp [transported]
    rank := rank_eq u
    C := C
    P := OrthoFrame (fixed u) (transported u h)
    B := P
    J := J
    evaluates := hJ }
  apply assemble D
  intro U ho s hs
  apply smoothSection B e L dom co fw ho s
  have inv (x : M) : H.symm ⟨x,fiber u x (s x)⟩ = ⟨x,e x (s x)⟩ := by
    apply H.injective
    rw [Homeomorph.apply_symm_apply,over,AddEquiv.symm_apply_apply]
  change IsSmoothMap (openManifold S U ho) B.totalManifold
    (fun z => H.symm ⟨z.val,fiber u z.val (s z.val)⟩) at hs
  simp_rw [inv] at hs
  exact hs
end Realized

theorem existsPresentation : resultType := by
  intro M closed W V u h
  obtain ⟨S,fw,back⟩ := exists_boundaryless_euclidean_smoothManifold M.presentation
    ((Support.Integration.boundary_eq M).trans closed.2)
  obtain ⟨R⟩ := realForms M W
  obtain ⟨G⟩ := exists_gluedBundle (shifted back R.B)
  let := G.addCommGroup
  let := G.module
  let := G.topology
  have dom : G.bundle.baseSet = R.B.patch := funext G.realizes.1
  have hx (x : M) : x ∈ G.bundle.baseSet x := dom.symm ▸ R.B.covers x
  let e (x : M) := (R.B.coord x x).trans (G.bundle.fiberCoordinates x x (hx x)).symm
  let d (x : M) : W.fiber x ≃+ G.Fiber x := (R.e x).toAddEquiv.trans (e x).toAddEquiv
  refine realized u h G.bundle d (join R) (dom.trans R.patch) ?_ fw back
  intro a x ha v
  have ha' : x ∈ R.B.patch a := by rw [R.patch]; exact ha
  rw [G.bundle.coordinates_transition G.realizes x a x (R.B.covers x) ha']
  change join R (R.B.coord a x ((R.B.coord x x).symm
    (G.bundle.fiberCoordinates x x (hx x) ((G.bundle.fiberCoordinates x x (hx x)).symm
      (R.B.coord x x (R.e x v)))))) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,join_coord]

end IndexGeometry.GEO12.ChernSmoothLift
