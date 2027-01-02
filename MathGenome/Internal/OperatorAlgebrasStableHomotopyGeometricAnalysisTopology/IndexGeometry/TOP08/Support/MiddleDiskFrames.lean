import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleDiskFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open scoped unitInterval Bundle
open JointTopology Bundle IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open PlaneBundle Transport
namespace IndexGeometry.TOP08.MiddleDiskFrames
open MiddleSpec NormalMapSpec NormalSpec
set_option maxHeartbeats 1600000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/- On a single rank stratum the assembly coordinates are continuous.
In a fixed chart the moving chart cancels against the transition map. -/
open PlaneBundle.Assembly Filter Topology in
lemma assemble_cont {J : Type} [TopologicalSpace J] [DiscreteTopology J]
    (f : C(X,J)) (D : ∀ i, VBundle ℝ (Level f i)) (i : J) :
    Continuous (fun p : (D i).Total =>
      (assemble f D).point p.1.val
        ((fiberEquiv f D p.1.val) (by
          obtain ⟨⟨x,h⟩,v⟩ := p
          subst i
          exact v))) := by
  let n := (D i).rank
  let g : Level f i → Base f D n := fun x => ⟨x.val, by
    change (D (f x.val)).rank = _
    rw [x.property]⟩
  have cg : Continuous g := continuous_subtype_val.subtype_mk _
  let w := fun p : (D i).Total => coordinates (D i) n rfl
    (VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E p.1 p.2)
  suffices hc : Continuous (fun p : (D i).Total =>
      (⟨g p.1,w p⟩ : ((assemble f D).part n).Total)) by
    apply (continuous_sigmaMk.comp hc).congr
    rintro ⟨⟨x,h⟩,v⟩
    subst i
    rfl
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(cg.comp (FiberBundle.continuous_proj _ _)).continuousAt, ?_⟩
  let a := p.1
  have hc := (FiberBundle.continuousAt_totalSpace (D i).F id (x₀ := p)).mp continuousAt_id
  apply ((coordinates (D i) n rfl).continuous.continuousAt.comp hc.2).congr_of_eventuallyEq
  have hm := (chart (D i) a).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt (D i).F (D i).E a)
  filter_upwards [(FiberBundle.continuous_proj (D i).F (D i).E).continuousAt hm] with q hq
  change q.1 ∈ (chart (D i) a).baseSet at hq
  symm
  change coordinates (D i) n rfl ((chart (D i) a q).2) =
    transition f D n (core f D n |>.indexAt (g q.1)) (core f D n |>.indexAt (g a))
      (g q.1) (w q)
  have idx (x : Level f i) : (core f D n).indexAt (g x) = ⟨i,⟨x,rfl⟩⟩ := by
    obtain ⟨x,h⟩ := x
    subst i
    rfl
  rw [idx,idx,same f D n _ _ _ q.1.property]
  simp only [standardCore,w,ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.coe_coe]
  rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
    ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,hq⟩]
  simp [VectorBundle.continuousLinearEquivAt]
  rw [Trivialization.symm_proj_apply _ q (FiberBundle.mem_baseSet_trivializationAt _ _ _)]

variable (A : Oriented X) (n j : ℕ)
def blocks (x : X) : (A.bundle.Fiber x × V j) ≃ₗ[ℝ] (stabilized A j).Fiber x :=
  let B := PlaneBundle.trivial ℝ X j
  (Assembly.fiberEquiv (A.bundle.rank.prodMk B.rank)
    (fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)) x).toLinearEquiv

abbrev Model := (A.bundle.part n).F × V j

def combine (x : Level A.bundle.rank n)
    (e : (A.bundle.part n).F ≃ₗ[ℝ] (A.bundle.part n).E x) :
    Model A n j ≃ₗ[ℝ] (stabilized A j).Fiber x.val :=
  ((e.trans (atLevel A.bundle n x).symm).prodCongr (LinearEquiv.refl ℝ (V j))).trans
    (blocks A j x.val)

lemma combine_cont (x : Y → Level A.bundle.rank n) (cx : Continuous x)
    (e : ∀ y, (A.bundle.part n).F ≃ₗ[ℝ] (A.bundle.part n).E (x y))
    (ce : ∀ v, Continuous fun y => (⟨x y,e y v⟩ : (A.bundle.part n).Total))
    (v : Model A n j) :
    Continuous fun y => (stabilized A j).point (x y).val (combine A n j (x y) (e y) v) := by
  let W := PlaneBundle.trivial ℝ X j
  let f := A.bundle.rank.prodMk W.rank
  let D := fun i => (A.bundle.jointLeft W i).sum (A.bundle.jointRight W i)
  let g : Level A.bundle.rank n → Level f (n,j) :=
    fun z => ⟨z.val,Prod.ext z.property rfl⟩
  have cg : Continuous (g ∘ x) := (continuous_subtype_val.comp cx).subtype_mk _
  let p : Y → (D (n,j)).Total := fun y => ⟨g (x y),e y v.1,v.2⟩
  have cp : Continuous p := by
    let L := A.bundle.jointLeft W (n,j)
    let R := A.bundle.jointRight W (n,j)
    apply (FiberBundle.Prod.isInducing_diag L.F L.E R.F R.E).continuous_iff.mpr
    apply Continuous.prodMk
    · apply (inducing_pullbackTotalSpaceEmbedding (A.bundle.part n).F (A.bundle.part n).E
        (fun z : Level f (n,j) => (⟨z.val,congrArg Prod.fst z.property⟩ : Level A.bundle.rank n))).continuous_iff.mpr
      exact cg.prodMk (ce v.1)
    · apply (inducing_pullbackTotalSpaceEmbedding (V j) (Bundle.Trivial (Level W.rank j) (V j))
        (fun z : Level f (n,j) => (⟨z.val,rfl⟩ : Level W.rank j))).continuous_iff.mpr
      apply cg.prodMk
      apply (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.mpr
      exact ((continuous_subtype_val.comp cx).subtype_mk _).prodMk continuous_const
  apply ((assemble_cont f D (n,j)).comp cp).congr
  intro y
  dsimp only [Function.comp_apply,p]
  generalize e y = u
  generalize x y = z at u ⊢
  obtain ⟨z,h⟩ := z
  subst n
  rfl


abbrev Fr (x : Level A.bundle.rank n) :=
  (A.bundle.part n).F ≃ₗ[ℝ] (A.bundle.part n).E x

def Good (x : Y → Level A.bundle.rank n) (e : ∀ y, Fr A n (x y)) :=
  ∀ v, Continuous fun y => (⟨x y,e y v⟩ : (A.bundle.part n).Total)

lemma extend [CompactSpace Y] [T2Space Y] (x : I × Y → Level A.bundle.rank n)
    (cx : Continuous x) (e : ∀ y, Fr A n (x (0,y))) (ce : Good A n (fun y => x (0,y)) e) :
    ∃ d : ∀ p, Fr A n (x p), Good A n x d ∧ (∀ y, d (0,y) = e y) ∧
      ∀ t y, Positive (A.orientation n) (x (t,y)) (d (t,y)) ↔
        Positive (A.orientation n) (x (0,y)) (e y) := by
  let f : C(Y × I,X) := ⟨fun z => (x z.swap).val,
    continuous_subtype_val.comp (cx.comp continuous_swap)⟩
  let U := A.bundle.pullback f
  let T := fun m => (moves U m).some
  let l := fun p => atLevel A.bundle n (x p)
  let a := fun y => (e y).trans (l (0,y)).symm
  let d := fun p : I × Y => ((a p.2).trans (travel U T p.2 0 p.1)).trans (l p)
  have hd : Good A n x d := by
    intro v
    apply (level_cont A.bundle n x (fun p => travel U T p.2 0 p.1 (a p.2 v))).mp
    apply (pull_cont A.bundle f Prod.swap continuous_swap _).mp
    apply travel_cont U T Prod.snd (fun _ => 0) Prod.fst (fun p => a p.2 v)
      continuous_snd continuous_const continuous_fst
    apply (pull_cont A.bundle f (fun p : I × Y => (p.2,0))
      (continuous_snd.prodMk continuous_const) _).mpr
    apply (level_cont A.bundle n (fun p : I × Y => x (0,p.2)) (fun p => a p.2 v)).mpr
    apply ((ce v).comp (continuous_snd (X := I))).congr
    intro p
    exact congrArg (fun w => (⟨x (0,p.2),w⟩ : (A.bundle.part n).Total))
      ((l (0,p.2)).apply_symm_apply _).symm
  have h0 (y) : d (0,y) = e y := by
    ext v
    change l (0,y) (travel U T y 0 0 (a y v)) = _
    refine (congrArg (l (0,y)) (travel_same U T y 0 (a y v))).trans ?_
    exact (l (0,y)).apply_symm_apply _
  refine ⟨d,hd,h0,fun t y => ?_⟩
  rw [← h0]
  exact frame_constant _ (fun s => x (s,y)) (cx.comp (continuous_id.prodMk continuous_const))
    (fun s => d (s,y)) (fun v => (hd v).comp (continuous_id.prodMk continuous_const)) t


def modelBasis :=
  ((Module.finBasis ℝ (A.bundle.part n).F).prod (Pi.basisFun ℝ (Fin j))).reindex finSumFinEquiv

def localDet (x : Level A.bundle.rank n) (e : Fr A n x) :=
  LinearMap.det (e.trans
    (VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part n).F
      (A.bundle.part n).E x).toLinearEquiv).toLinearMap

/-- The chart change acts on the first factor and fixes the extra coordinates. -/
lemma block_det (x : Level A.bundle.rank n) (e : Fr A n x)
    (b : Module.Basis (Fin ((A.bundle.part n).rank+j)) ℝ (Model A n j)) :
    ∃ h : (A.bundle.part (A.bundle.rank x.val)).rank+j = (A.bundle.part n).rank+j,
    let a := (blockFrame A j x.val).reindex (finSumFinEquiv.trans (finCongr h))
    (a.toMatrix (b.map (combine A n j x e))).det =
      localDet A n x e * (modelBasis A n j).det b := by
  obtain ⟨x,h⟩ := x
  subst n
  let n := A.bundle.rank x
  let z : Level A.bundle.rank n := ⟨x,rfl⟩
  let D := A.bundle.part n
  let c := (VectorBundle.continuousLinearEquivAt ℝ D.F D.E z).toLinearEquiv
  let l := (c.symm.prodCongr (LinearEquiv.refl ℝ (V j))).trans (blocks A j x)
  have he : (blockFrame A j x).reindex (finSumFinEquiv.trans (finCongr rfl)) =
      (modelBasis A n j).map l := by
    apply DFunLike.ext
    intro i
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := D.rank) (n := j)).surjective i
    have er (s : ℕ) : finCongr (rfl : s = s) = Equiv.refl _ := by ext; rfl
    erw [Module.Basis.reindex_apply, er, Equiv.trans_refl]
  refine ⟨rfl, ?_⟩
  dsimp only
  erw [he, ← Module.Basis.det_apply, Module.Basis.det_map]
  let m := (e.trans c).toLinearMap.prodMap (LinearMap.id : V j →ₗ[ℝ] V j)
  have eq : l.symm ∘ (b.map (combine A n j z e)) = m ∘ b := by
    funext i
    change l.symm (blocks A j x (e (b i).1,(b i).2)) = _
    simp only [l,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  erw [eq,Module.Basis.det_comp]
  simp only [m, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  rfl


lemma negative {r : ℕ} (hr : 0 < r) {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin r) ℝ E) : ∃ b' : Module.Basis (Fin r) ℝ E, b.det b' = -1 := by
  let i : Fin r := ⟨0,hr⟩
  let w := fun a => if a = i then (-1 : ℝˣ) else 1
  refine ⟨b.unitsSMul w, ?_⟩
  rw [Module.Basis.det_unitsSMul_self, Finset.prod_eq_single i]
  · simp [w]
  · intro a _ ha
    simp [w,ha]
  · simp

/-- Reverse one basis vector when necessary. For an empty frame the
ambient reference must carry the sign instead. -/
lemma correct {r d : ℕ} (hd : 0 < d) {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin r) ℝ E) (P : Prop) :
    ∃ (b' : Module.Basis (Fin r) ℝ E) (l : V d ≃ₗ[ℝ] V d),
      (0 < r → ∀ v, l v = v) ∧ ∀ (t : ℝ), t ≠ 0 → ∀ s : Bool,
      ((s = true ↔ 0 < t) ↔ P) →
      polarity (t * b.det b') * polarity (LinearMap.det l.toLinearMap) =
        if s then 1 else -1 := by
  by_cases h : P
  · refine ⟨b,LinearEquiv.refl _ _,fun _ _ => rfl,?_⟩
    intro t ht s hs
    cases s <;> simp_all [polarity,LinearEquiv.refl_toLinearMap,Module.Basis.det_self]
  by_cases hr : 0 < r
  · obtain ⟨b',hb⟩ := negative hr b
    refine ⟨b',LinearEquiv.refl _ _,fun _ _ => rfl,?_⟩
    intro t ht s hs
    cases s <;> simp_all [polarity,LinearEquiv.refl_toLinearMap] <;> grind
  obtain ⟨b',hb⟩ := negative hd (Pi.basisFun ℝ (Fin d))
  refine ⟨b,(Pi.basisFun ℝ (Fin d)).equiv b' (Equiv.refl _), fun h' => (hr h').elim,?_⟩
  intro t ht s hs
  rw [Module.Basis.det_basis,hb]
  cases s <;> simp_all [polarity]
  split_ifs <;> norm_num at *
  grind


/-- Extend first along the curve of centres, then in the radial direction. -/
lemma sections [CompactSpace Y] [T2Space Y] (x : I × Y → Level A.bundle.rank n)
    (cx : Continuous x) (c : I → Level A.bundle.rank n) (cc : Continuous c)
    (p : Y → I) (cp : Continuous p) (h : ∀ y, x (0,y) = c (p y)) :
    ∃ (d : ∀ q, Fr A n (x q)) (P : Prop), Good A n x d ∧
      (∀ q, Positive (A.orientation n) (x q) (d q) ↔ P) ∧
      ∀ y z, p y = p z → HEq (d (0,y)) (d (0,z)) := by
  let D := A.bundle.part n
  let u : Fr A n (c 0) :=
    (VectorBundle.continuousLinearEquivAt ℝ D.F D.E (c 0)).symm.toLinearEquiv
  obtain ⟨w,cw,_,hw⟩ := extend A n (Y := Unit) (fun q => c q.1)
    (cc.comp continuous_fst) (fun _ => u) (fun v => continuous_const (y := (⟨c 0,u v⟩ : D.Total)))
  have eq : (fun y => x (0,y)) = c ∘ p := funext h
  have initial : ∃ e : ∀ y, Fr A n (x (0,y)), Good A n (fun y => x (0,y)) e ∧
      (∀ y, Positive (A.orientation n) (x (0,y)) (e y) ↔ Positive (A.orientation n) (c 0) u) ∧
      ∀ y z, p y = p z → HEq (e y) (e z) := by
    suffices aux : ∀ a : Y → Level A.bundle.rank n, a = c ∘ p →
        ∃ e : ∀ y, Fr A n (a y), Good A n a e ∧
          (∀ y, Positive (A.orientation n) (a y) (e y) ↔ Positive (A.orientation n) (c 0) u) ∧
          ∀ y z, p y = p z → HEq (e y) (e z) from aux _ eq
    rintro _ rfl
    refine ⟨fun y => w (p y,()), fun v => (cw v).comp (cp.prodMk continuous_const),
      fun y => hw (p y) (), ?_⟩
    intro y z hy
    dsimp only
    dsimp only [Function.comp_apply]
    rw [hy]
  obtain ⟨e,ce,pe,he⟩ := initial
  obtain ⟨d,cd,h0,pd⟩ := extend A n x cx e ce
  refine ⟨d,_,cd,fun q => (pd q.1 q.2).trans (pe q.2),?_⟩
  intro y z hy
  rw [h0,h0]
  exact he y z hy


variable {k : ℕ} {Z : TopCat.{0}} {C : Oriented Z} (R : Representative (2*k) C)
    (F : Family R Y)

lemma finish {r : ℕ} {same : Y → Y → Prop}
    (size : 2*k+r = R.b.ambient)
    (b : ∀ q, Module.Basis (Fin r) ℝ ((stabilized C R.b.extra).Fiber (F.disk q)))
    (cb : ∀ i, Continuous fun q => (stabilized C R.b.extra).point (F.disk q) (b q i))
    (l : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient)
    (hl : 0 < r → ∀ v, l v = v)
    (pos : ∀ q, ∃ h : (C.bundle.part (C.bundle.rank (F.disk q))).rank + R.b.extra = r,
      let a := (blockFrame C R.b.extra (F.disk q)).reindex (finSumFinEquiv.trans (finCongr h))
      polarity (a.toMatrix (b q)).det * polarity (LinearMap.det l.toLinearMap) = chartSign C (F.disk q))
    (h0 : ∀ y z, same y z → ∀ i, HEq (b (0,y) i) (b (0,z) i)) :
    ∃ r, Nonempty (Triv R F r same) := by
  let E := (stabilized C R.b.extra).Fiber
  have hv (y : Y) (i : Fin r) : ∃ v : E (R.f (F.u y)), HEq v (b (1,y) i) := by
    rw [← F.rim]
    exact ⟨_,HEq.rfl⟩
  choose v he using hv
  let w := fun y i => ((R.b.iso (F.u y)).symm (v y i)).val
  refine ⟨r,⟨⟨size,b,cb,l,hl,pos,h0,fun y => (Pi.basisFun ℝ (Fin r)).constr ℝ (w y),
    fun y i => ⟨v y i, he y i,?_⟩⟩⟩⟩
  simpa only [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin r)).constr_basis ℝ (w y) i


lemma sign_level (m : ℕ) (z : Level C.bundle.rank m) : chartSign C z.val =
    if (C.orientation m).sign z ⟨z,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩ then 1 else -1 := by
  obtain ⟨z,h⟩ := z
  subst m
  rfl

lemma construct [CompactSpace Y] [T2Space Y] (hk : 3 ≤ k)
    (c : C(I,Z)) (p : C(Y,I)) (h : ∀ y, F.disk (0,y) = c (p y))
    (same : Y → Y → Prop) (hs : ∀ y z, same y z → p y = p z) :
    ∃ r, Nonempty (Triv R F r same) := by
  let m := C.bundle.rank (c 0)
  have rank (z : Z) : C.bundle.rank z = m := by
    have a := R.size z
    have b := R.size (c 0)
    unfold m
    omega
  let x : I × Y → Level C.bundle.rank m := fun q => ⟨F.disk q,rank _⟩
  let g : I → Level C.bundle.rank m := fun t => ⟨c t,rank _⟩
  obtain ⟨d,P,cd,pd,hd⟩ := sections C m x (F.disk.continuous.subtype_mk _) g
    (c.continuous.subtype_mk _) p p.continuous (fun y => Subtype.ext (h y))
  let j := R.b.extra
  have size : 2*k+((C.bundle.part m).rank+j) = R.b.ambient := by
    rw [C.bundle.dimension]
    exact (R.size (c 0)).symm
  obtain ⟨b,l,hl,pl⟩ := correct (show 0 < R.b.ambient by omega) (modelBasis C m j) P
  let B := fun q => b.map (combine C m j (x q) (d q))
  refine finish R F size B (fun i => combine_cont C m j x (F.disk.continuous.subtype_mk _)
    d cd (b i)) l hl ?_ ?_
  · intro q
    obtain ⟨a,ha⟩ := block_det C m j (x q) (d q) b
    refine ⟨a,?_⟩
    dsimp only at ha ⊢
    erw [ha]
    have aux (z : Level C.bundle.rank m) (e : Fr C m z)
        (hp : Positive (C.orientation m) z e ↔ P) :
        polarity (localDet C m z e * (modelBasis C m j).det b) *
          polarity (LinearMap.det l.toLinearMap) = chartSign C z.val := by
      rw [sign_level m z]
      exact pl _ (det_nonzero _) _ hp
    exact aux _ _ (pd q)
  · intro y z hy i
    have eq : x (0,y) = x (0,z) := Subtype.ext ((h y).trans
      ((congrArg c (hs y z hy)).trans (h z).symm))
    have aux (a a' : Level C.bundle.rank m) (u : Fr C m a) (u' : Fr C m a')
        (ha : a = a') (hu : HEq u u') :
        HEq (combine C m j a u (b i)) (combine C m j a' u' (b i)) := by
      subst a'
      cases eq_of_heq hu
      rfl
    exact aux _ _ _ _ eq (hd y z (hs y z hy))


lemma basepoint (S : Sphere k) : Nonempty S.P := by
  have h : Pi.single (0 : Fin (k+1)) (1 : ℝ) ∈ Set.range S.e := by
    rw [S.image]
    simp [Pi.single_apply]
  exact ⟨h.choose⟩

theorem diskFrames : MiddleDiskFramesSpec.diskFrames := by
  intro k hk Z C R S F h
  let : CompactSpace S.P := S.closed.1
  obtain ⟨a⟩ := basepoint S
  exact construct R F hk (ContinuousMap.const _ (F.disk (0,a))) (ContinuousMap.const _ 0)
    (fun y => h y a) _ (fun _ _ _ => rfl)

theorem familyFrames : MiddleDiskFramesSpec.familyFrames := by
  intro k hk Z C R S F h
  let : CompactSpace S.P := S.closed.1
  obtain ⟨a⟩ := basepoint S
  let c : C(I,Z) := ⟨fun t => F.disk (0,t,a),
    F.disk.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩
  exact construct R F hk c ContinuousMap.fst (fun y => h y.1 y.2 a) _ (fun _ _ e => e)

end IndexGeometry.TOP08.MiddleDiskFrames

