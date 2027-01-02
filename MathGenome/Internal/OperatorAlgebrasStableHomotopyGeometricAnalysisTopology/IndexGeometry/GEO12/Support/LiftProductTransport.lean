import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftLocalizationTools
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftProductTransport

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.ProductTransport
open Psi LiftApproximation LiftBundleGeometry
variable {M N X Y : Manifold} {G H : SmoothBundle X ℂ} {S T : SmoothBundle Y ℂ}
  {B R : SmoothBundle N ℂ} {r s : ℕ}

def transfer (e : M ≃ₜ N) (he : Smooth M N e) (hi : Smooth N M e.symm)
    (r s : ℕ) : Transport (trivialBundle M r) (trivialBundle M s)
      (trivialBundle N r) (trivialBundle N s) where
  e := e
  smooth := he
  inverse := hi
  left _ := LinearMap.id
  right _ := LinearMap.id
  leftSmooth _ _ _ _ := contMDiffOn_const
  rightSmooth _ _ _ _ := contMDiffOn_const
  before := {
    toFun := fun u => ⟨fun y => u.val (e.symm y), fun a j =>
      (u.property (e.symm a) j).comp hi.contMDiffOn (fun _ _ => ⟨trivial,trivial⟩)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  after := {
    toFun := fun u => ⟨fun x => u.val (e x), fun a j =>
      (u.property (e a) j).comp he.contMDiffOn (fun _ _ => ⟨trivial,trivial⟩)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  input u x := congrArg (fun z => (u.val z : Fin r → ℂ)) (e.symm_apply_apply x)
  output _ _ := rfl

lemma rectangle_open (C : Presentation G H) (D : Presentation S T)
    {U : Set (X × Y)} (ho : IsOpen U) (i : C.atlas.Index) (b : D.atlas.Index) :
    IsOpen (rectangle C D U i b) :=
  ho.inter (((C.atlas.chart i).open_source.preimage C.base.continuous).prod
    ((D.atlas.chart b).open_source.preimage D.base.continuous))

lemma support_in_patch (C : Presentation G H) (D : Presentation S T)
    (U : Set (X × Y)) (j : C.atlas.Index) (b : D.atlas.Index)
    (A : ProductChart N.dim X.dim Y.dim) (L : Presentation B R) (l : L.atlas.Index)
    (g : X × Y → N)
    (h : ∀ p ∈ rectangle C D U j b,
      L.base (g p) ∈ (L.atlas.chart l).source ∧
      L.atlas.chart l (L.base (g p)) = A.coord.symm (pairCoord C D j b p))
    (u : TestSpace (patch C.atlas j)) (v : TestSpace (patch D.atlas b))
    (hs : tsupport u ×ˢ tsupport v ⊆ pairCoord C D j b '' rectangle C D U j b) :
    A.coord.symm '' (tsupport u ×ˢ tsupport v) ⊆ patch L.atlas l := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hs hz
  rw [← (h p hp).2]
  exact (L.atlas.chart l).map_source (h p hp).1

section Linear
variable {n p q : ℕ} (A : ProductChart n p q)

lemma active_dot (x : E p) (z : E n) :
    dot x (A.active z) = dot (A.coord.symm (x,0)) z := by
  have h := (A.components (A.coord.symm (x,0))).symm.trans (A.coord.apply_symm_apply _)
  rw [A.inner,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  simp [dot]

lemma active_dual (L : E n →ₗ[ℝ] ℝ) :
    A.active (WithLp.toLp 2 fun j => L (EuclideanSpace.single j 1)) =
      WithLp.toLp 2 (fun i => L (A.coord.symm (EuclideanSpace.single i 1,0))) := by
  ext i
  let y : E n := WithLp.toLp 2 fun j => L (EuclideanSpace.single j 1)
  have he := active_dot A (EuclideanSpace.single i 1) y
  unfold dot at he
  rw [EuclideanSpace.inner_single_left,map_one,one_mul] at he
  refine he.trans ?_
  let z := A.coord.symm (EuclideanSpace.single i 1,0)
  have hz : z = ∑ j, z j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z).symm
  change inner ℝ z y = L z
  conv_rhs => rw [hz,map_sum]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.inner_apply,map_smul,smul_eq_mul,mul_comm]

def insert (y : E q) (x : E p) := A.coord.symm (x,y)

lemma insert_deriv (x : E p) (y : E q) :
    HasFDerivAt (insert A y)
      (A.coord.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (E p) (E q))) x := by
  exact A.coord.symm.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) (x := x)).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))

end Linear

open LocalCalculus

abbrev ProductMap (X Y M : Manifold) :=
  PartialDiffeomorph (X.model.prod Y.model) M.model (X × Y) M ∞
abbrev Patch (M : Manifold) :=
  PartialDiffeomorph M.model 𝓘(ℝ, E M.dim) M (E M.dim) ∞

def flatten (v : View G H) (w : View S T) (A : ProductChart M.dim X.dim Y.dim) :
    PartialDiffeomorph (X.model.prod Y.model) 𝓘(ℝ, E M.dim)
      (X × Y) (E M.dim) ∞ where
  toPartialEquiv := ((v.chart.prod w.chart).trans A.coord.symm.toHomeomorph.toOpenPartialHomeomorph).toPartialEquiv
  open_source := ((v.chart.prod w.chart).trans A.coord.symm.toHomeomorph.toOpenPartialHomeomorph).open_source
  open_target := ((v.chart.prod w.chart).trans A.coord.symm.toHomeomorph.toOpenPartialHomeomorph).open_target
  contMDiffOn_toFun := by
    intro p hp
    have hx : p.1 ∈ v.chart.source := hp.1.1
    have hy : p.2 ∈ w.chart.source := hp.1.2
    have h : ContMDiffAt (X.model.prod Y.model) 𝓘(ℝ, E X.dim × E Y.dim) ∞
        (Prod.map v.chart w.chart) p :=
      (contMDiffAt_prod_module_iff _).mpr
        ⟨(v.forward hx).comp p contMDiffAt_fst,(w.forward hy).comp p contMDiffAt_snd⟩
    exact (A.coord.symm.contDiff.contMDiff.contMDiffAt.comp p h).contMDiffWithinAt
  contMDiffOn_invFun := by
    intro p hp
    have hx : (A.coord p).1 ∈ v.chart.target := hp.2.1
    have hy : (A.coord p).2 ∈ w.chart.target := hp.2.2
    have h := (contMDiffAt_prod_module_iff A.coord).mp
      (A.coord.contDiff.contMDiff.contMDiffAt (x := p) (n := ∞))
    exact (((v.inverse _ hx).comp p h.1).prodMk ((w.inverse _ hy).comp p h.2)).contMDiffWithinAt

variable (C : Presentation G H) (D : Presentation S T) (hX : Closed X) (hY : Closed Y)
  (e : ProductMap X Y M) (A : ProductChart M.dim X.dim Y.dim)

def ordered (i : C.atlas.Index) (b : D.atlas.Index) : Patch M :=
  e.symm.trans (flatten (view C hX i) (view D hY b) A)

lemma ordered_source (i : C.atlas.Index) (b : D.atlas.Index) :
    (ordered C D hX hY e A i b).source = e '' rectangle C D e.source i b := by
  ext x
  constructor
  · intro h
    exact ⟨e.symm x,⟨e.toPartialEquiv.map_target h.1,h.2.1⟩,e.toPartialEquiv.right_inv h.1⟩
  rintro ⟨p,hp,rfl⟩
  refine ⟨e.toPartialEquiv.map_source hp.1,?_⟩
  change e.symm (e p) ∈ (flatten (view C hX i) (view D hY b) A).source
  rw [show e.symm (e p) = p from e.toPartialEquiv.left_inv hp.1]
  exact ⟨hp.2,trivial⟩

lemma ordered_eq (i : C.atlas.Index) (b : D.atlas.Index) (p : X × Y)
    (hp : p ∈ rectangle C D e.source i b) :
    ordered C D hX hY e A i b (e p) = A.coord.symm (pairCoord C D i b p) := by
  change A.coord.symm (pairCoord C D i b (e.symm (e p))) = _
  rw [show e.symm (e p) = p from e.toPartialEquiv.left_inv hp.1]

open BundleCalculus
lemma output_slots (hN : Closed N) (L : Presentation B R)
    (l : L.atlas.Index) (K : Set N) (hc : IsCompact K)
    (hs : K ⊆ L.base ⁻¹' (L.atlas.chart l).source) :
    ∃ (W : Cutoffs L.atlas) (n : ℕ) (slot : Fin n → W.I),
      (∀ k, W.idx (slot k) = l) ∧ ∀ x ∈ K,
        ∑ k, liftCut L.atlas (W.idx (slot k)) (W.outCut (slot k)) (L.base x) = 1 := by
  classical
  let U := fun i => (L.base ⁻¹' (L.atlas.chart i).source) ∩
    (if i = l then univ else Kᶜ)
  have ho (i) : IsOpen (U i) := by
    refine ((L.atlas.chart i).open_source.preimage L.base.continuous).inter ?_
    split
    · exact isOpen_univ
    · exact hc.isClosed.isOpen_compl
  have cover : univ ⊆ ⋃ i, U i := by
    intro x _
    apply mem_iUnion.mpr
    by_cases hx : x ∈ K
    · exact ⟨l,hs hx,by simp⟩
    obtain ⟨i,hi⟩ := L.atlas.cover (L.base x)
    exact ⟨i,hi,by split <;> simp [hx]⟩
  obtain ⟨J⟩ := LiftBundleGeometry.Results.refinement hN U ho cover
  choose χ _ hn he using fun k => Results.Active.output_cut hN L (J.idx k)
    (patch L.atlas (J.idx k)) (J.cut k) (J.smooth k) (J.nonneg k)
    (fun _ hx => ⟨(J.sub k hx).1,(L.atlas.chart _).map_source (J.sub k hx).1⟩)
  choose β hb using fun k => ProperAction.compact_cutoff
    (U := patch L.atlas (J.idx k)) (χ k).hasCompactSupport (χ k).tsupport_subset
  let g := fun x k => liftCut L.atlas (J.idx k) (χ k) (L.base x)
  have total (x) : ∑ k, g x k = 1 := by
    simp only [g,he,← Complex.ofReal_sum,J.unity,Complex.ofReal_one]
  let W : Cutoffs L.atlas := {
    I := Fin J.n
    idx := J.idx
    outCut := χ
    inCut := β
    nonneg := hn
    unity := by
      intro z
      obtain ⟨x,rfl⟩ := L.base.surjective z
      exact (total x) ▸ hasSum_fintype (g x)
    around := hb
    finite := locallyFinite_of_finite _ }
  let p := fun k => J.idx k = l
  let d := (Fintype.equivFin {k // p k}).symm
  refine ⟨W,_,fun k => (d k).val,fun k => (d k).property,?_⟩
  intro x hx
  change ∑ k, g x (d k).val = 1
  rw [Equiv.sum_comp d (fun k => g x k.val)]
  have hz : ∑ k : {k // ¬ p k}, g x k.val = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have h : x ∉ tsupport (J.cut k.val) := by
      intro h
      have ht := (J.sub _ h).2
      rw [ite_eq_right (show J.idx k.val ≠ l from k.property)] at ht
      exact ht hx
    simp [g,he,image_eq_zero_of_notMem_tsupport h]
  exact (add_zero _).symm.trans (by
    rw [← hz,Fintype.sum_subtype_add_sum_subtype p (g x),total])

open Results.Equivariance
set_option backward.isDefEq.respectTransparency false in
lemma slice_frequency (v : View G H) (w : View B R)
    (hX : Closed X) (hN : Closed N) {q : ℕ} (P : ProductChart N.dim X.dim q)
    (g : M ≃ₜ N) (hg : Smooth M N g) (hi : Smooth N M g.symm)
    (f : X → M) (x : X) (hx : x ∈ v.chart.source)
    (hf : MDifferentiableAt X.model M.model f x) (y : E q)
    (hw : ∀ᶠ t in 𝓝 x, g (f t) ∈ w.chart.source ∧
      w.chart (g (f t)) = insert P y (v.chart t))
    (ξ : Cotangent M (f x)) :
    P.active (WithLp.toLp 2 fun j => ξ ((mfderiv M.model N.model g (f x)).inverse
      (chartBasis w.center (g (f x)) j))) =
      WithLp.toLp 2 (fun j => ξ (mfderiv X.model M.model f x (chartBasis v.center x j))) := by
  let a := v.chart x
  have ha : a ∈ v.chart.target := v.chart.map_source hx
  have hwa := hw.self_of_nhds
  have eq : w.chart.symm ∘ insert P y =ᶠ[𝓝 a] (g ∘ f) ∘ v.chart.symm := by
    have ht : Filter.Tendsto v.chart.symm (𝓝 a) (𝓝 x) := by
      simpa only [a,v.chart.left_inv hx] using (v.chart.continuousAt_symm ha).tendsto
    filter_upwards [ht.eventually hw,v.chart.open_target.mem_nhds ha] with z hz hz'
    rw [v.chart.right_inv hz'] at hz
    exact (congrArg w.chart.symm hz.2.symm).trans (w.chart.left_inv hz.1)
  let L := (mfderiv 𝓘(ℝ, E N.dim) N.model w.chart.symm (w.chart (g (f x))) :
    E N.dim →L[ℝ] Model N)
  let J := (mfderiv M.model N.model g (f x)).inverse
  let F : E N.dim →ₗ[ℝ] ℝ := ξ.comp (J.toLinearMap.comp L.toLinearMap)
  have hj (j) : ξ (J (chartBasis w.center (g (f x)) j)) =
      F (EuclideanSpace.single j 1) := by
    rw [← inverse_basis w hN hwa.1 j]
    rfl
  simp only [show (mfderiv M.model N.model g (f x)).inverse = J from rfl,hj]
  refine (active_dual P F).trans ?_
  ext j
  let z : E X.dim := EuclideanSpace.single j (1 : ℝ)
  have hd := congrArg (fun Q : E X.dim →L[ℝ] Model N => Q z)
    (eq.mfderiv_eq (I := 𝓘(ℝ, E X.dim)) (I' := N.model))
  change mfderiv 𝓘(ℝ, E X.dim) N.model (w.chart.symm ∘ insert P y) a z =
    mfderiv 𝓘(ℝ, E X.dim) N.model ((g ∘ f) ∘ v.chart.symm) a z at hd
  have hder := insert_deriv P a y
  have hgd := hg.mdifferentiable (by simp) (f x)
  rw [mfderiv_comp_apply_of_eq a
    ((w.inverse _ (w.chart.map_source hwa.1)).mdifferentiableAt (by simp))
    hder.differentiableAt.mdifferentiableAt hwa.2.symm,
    mfderiv_eq_fderiv,hder.fderiv,
    mfderiv_comp_apply_of_eq a (hgd.comp x hf)
      ((v.inverse a ha).mdifferentiableAt (by simp)) (v.chart.left_inv hx),
    mfderiv_comp x hgd hf,ContinuousLinearMap.comp_apply] at hd
  change L (P.coord.symm (z,0)) =
    mfderiv M.model N.model g (f x) (mfderiv X.model M.model f x
      (mfderiv 𝓘(ℝ, E X.dim) X.model v.chart.symm (v.chart x) z)) at hd
  rw [inverse_basis v hX hx j] at hd
  change ξ (J (L (P.coord.symm (z,0)))) = ξ _
  rw [hd]
  let d : M ≃ₘ^∞⟮M.model,N.model⟯ N := ⟨g.toEquiv,hg,hi⟩
  let m := d.mfderivToContinuousLinearEquiv (by simp) (f x)
  change ξ ((m : Tangent M (f x) →L[ℝ] Tangent N (g (f x))).inverse (m _)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact congrArg ξ (m.symm_apply_apply _)

/-- Replacing the preferred coordinates at up to two centers. -/
structure Installation (M : Manifold) where
  N : Manifold
  dim : N.dim = M.dim
  closed : Closed N
  g : M ≃ₜ N
  smooth : Smooth M N g
  inverse : Smooth N M g.symm
  compat : ∀ r s, (transfer g smooth inverse r s).Compatible

def Installation.Installs (I : Installation M) (u : Patch M) :=
  ∃ a : I.N, ∀ x ∈ u.source, I.g x ∈ chartDomain a ∧
    ∀ j : Fin I.N.dim, extChartAt I.N.model a (I.g x) j = u x (Fin.cast I.dim j)

def RechartLaw (M : Manifold) :=
  ∀ u v : Patch M, u.source.Nonempty → v.source.Nonempty →
    ∃ I : Installation M, I.Installs u ∧ I.Installs v

def Installation.axes (I : Installation M) (A : ProductChart M.dim X.dim Y.dim) :
    ProductChart I.N.dim X.dim Y.dim :=
  I.dim.symm ▸ A

lemma Installation.axes_eq (I : Installation M) (A : ProductChart M.dim X.dim Y.dim) :
    HEq (I.axes (X := X) (Y := Y) A) A := by
  unfold axes
  exact eqRec_heq (φ := fun n => ProductChart n X.dim Y.dim) I.dim.symm A

lemma coord_cast {n m p q} (A : ProductChart n p q) (B : ProductChart m p q)
    (h : HEq B A) (hd : m = n) (z : E p × E q) (j : Fin m) :
    A.coord.symm z (Fin.cast hd j) = B.coord.symm z j := by
  subst m
  cases eq_of_heq h
  rfl

lemma Installation.makeView (I : Installation M) (u : Patch M) (h : I.Installs u)
    (r s : ℕ) :
    ∃ v : View (trivialBundle I.N r) (trivialBundle I.N s),
      (∀ x, I.g x ∈ v.chart.source ↔ x ∈ u.source) ∧
      ∀ x ∈ u.source, ∀ j : Fin I.N.dim, v.chart (I.g x) j = u x (Fin.cast I.dim j) := by
  obtain ⟨a,ha⟩ := h
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr I.dim.symm)
  let w := (I.g.symm.toOpenPartialHomeomorph.trans u.toOpenPartialHomeomorph).trans
    L.toHomeomorph.toOpenPartialHomeomorph
  have hs (x : I.N) : x ∈ w.source ↔ I.g.symm x ∈ u.source :=
    ⟨fun h => h.1.2,fun h => ⟨⟨trivial,h⟩,trivial⟩⟩
  have ht (x : I.N) (hx : x ∈ w.source) : x ∈ chartDomain a ∧
      ∀ j, extChartAt I.N.model a x j = w x j := by
    have hh := ha (I.g.symm x) ((hs x).mp hx)
    rw [I.g.apply_symm_apply] at hh
    exact hh
  refine ⟨⟨a,w,fun x hx => ⟨⟨(ht x hx).1,trivial⟩,trivial⟩,
    fun x hx j => ((ht x hx).2 j).symm,?_⟩,fun x => by rw [hs,I.g.symm_apply_apply],?_⟩
  · intro t ht'
    have hb : L.symm t ∈ u.target := ht'.2.1
    exact I.smooth.contMDiffAt.comp t
      ((u.symm.contMDiffOn.contMDiffAt (u.open_target.mem_nhds hb)).comp t
        L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt)
  intro x hx j
  have hm : I.g x ∈ w.source := (hs _).mpr (by rwa [I.g.symm_apply_apply])
  exact ((ht _ hm).2 j).symm.trans ((ha x hx).2 j)

set_option maxHeartbeats 1400000 in
theorem available_of_rechart (h : RechartLaw M) (hX : Closed X) (hY : Closed Y)
    (C : Presentation G H) (D : Presentation S T) (e : ProductMap X Y M)
    (A : ProductChart M.dim X.dim Y.dim) : Available C D e.source e A := by
  classical
  intro i j b hi hj K hc hk r s
  let u := fun a => ordered C D hX hY e A a b
  have hu (a) : (u a).source = e '' rectangle C D e.source a b :=
    ordered_source C D hX hY e A a b
  obtain ⟨I,hi',hj'⟩ := h (u i) (u j) (by rw [hu]; exact hi.image _)
    (by rw [hu]; exact hj.image _)
  let Z := {a : C.atlas.Index // a = i ∨ a = j}
  have good (a : Z) : I.Installs (u a.val) := by
    rcases a.property with h | h
    · rw [h]; exact hi'
    · rw [h]; exact hj'
  choose V hv hV using fun a : Z => I.makeView _ (good a) r s
  obtain ⟨L,_⟩ := triple I.closed (trivialBundle I.N r) (trivialBundle I.N s)
    (trivialBundle I.N s)
  let views := Sum.elim V (view L I.closed)
  have cover (x : I.N) : ∃ k, x ∈ (views k).chart.source := by
    obtain ⟨k,hk⟩ := L.atlas.cover (L.base x)
    exact ⟨Sum.inr k,hk⟩
  let P := grid I.closed views cover
  let oi : Z := ⟨i,Or.inl rfl⟩
  let ij : Z := ⟨j,Or.inr rfl⟩
  let idx : Z → P.atlas.Index := Sum.inl
  have source (a : Z) (m : M) : P.base (I.g m) ∈ (P.atlas.chart (idx a)).source ↔
      m ∈ e '' rectangle C D e.source a.val b := by
    rw [← hu]
    exact hv a m
  let Paxes := I.axes (X := X) (Y := Y) A
  have same : HEq Paxes A := I.axes_eq (X := X) (Y := Y) A
  have point (a : Z) (p : X × Y) (hp : p ∈ rectangle C D e.source a.val b) :
      P.base (I.g (e p)) ∈ (P.atlas.chart (idx a)).source ∧
      P.atlas.chart (idx a) (P.base (I.g (e p))) =
        Paxes.coord.symm (pairCoord C D a.val b p) := by
    have hm : e p ∈ e '' rectangle C D e.source a.val b := ⟨p,hp,rfl⟩
    refine ⟨(source a _).mpr hm,?_⟩
    ext k
    rw [← hu] at hm
    refine (hV a _ hm k).trans ?_
    rw [show u a.val (e p) = _ from ordered_eq C D hX hY e A a.val b p hp]
    exact coord_cast A Paxes same I.dim _ k
  obtain ⟨W,n,slot,hs,ht⟩ := output_slots I.closed P (idx oi) (I.g '' K)
    (hc.image I.g.continuous) (image_subset_iff.mpr fun x hx => (source oi x).mpr (hk hx))
  refine ⟨⟨I.N,I.closed,Paxes,same,transfer I.g I.smooth I.inverse r s,
    fun _ _ => rfl,fun _ _ => rfl,I.compat r s,P,idx oi,idx ij,
    fun h => congrArg idx (Subtype.ext h),?_,support_in_patch C D e.source j b Paxes P
      (idx ij) (I.g ∘ e) (point ij),W,n,slot,hs,fun x hx => ht _ ⟨x,hx,rfl⟩⟩⟩
  intro a l hl
  obtain ⟨z,rfl,rfl⟩ : ∃ z : Z, a = z.val ∧ l = idx z := by
    rcases hl with ⟨ha,hl⟩|⟨ha,hl⟩
    · exact ⟨oi,ha,hl⟩
    · exact ⟨ij,ha,hl⟩
  refine ⟨source z,fun p hp => ⟨(point z p hp).2,?_⟩⟩
  let f := fun t : X => e (t,p.2)
  have hf : MDifferentiableAt X.model M.model f p.1 :=
    (e.mdifferentiableAt (by simp) hp.1).comp p.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  apply slice_frequency (view C hX z.val) (V z) hX I.closed Paxes I.g I.smooth I.inverse
    f p.1 hp.2.1 hf (D.atlas.chart b (D.base p.2))
  have hc' : Continuous (fun t : X => (t,p.2)) := continuous_id.prodMk continuous_const
  filter_upwards [hc'.continuousAt ((rectangle_open C D e.open_source z.val b).mem_nhds hp)]
    with t ht'
  exact point z (t,p.2) ht'

theorem horizontal_of_rechart (h : ∀ M, Closed M → RechartLaw M) : horizontal := by
  intro d g a G H S T C D
  obtain ⟨e,hs,_,he,_⟩ := g.chart a
  have ht := available_of_rechart (h d.M g.closed) d.hX d.hF C D e g.horizontal
  change Available C D e.source e.toFun g.horizontal at ht
  rwa [hs,he] at ht

theorem vertical_of_rechart (h : ∀ M, Closed M → RechartLaw M) : vertical := by
  intro d g a G H S T C D
  obtain ⟨e,hs,_,he,_⟩ := g.chart a
  let f := (Diffeomorph.prodComm d.F.model d.X.model d.F d.X ∞).toPartialDiffeomorph.trans e
  have ht := available_of_rechart (h d.M g.closed) d.hF d.hX C D f g.vertical
  change Available C D (univ ∩ Prod.swap ⁻¹' e.source) (e.toFun ∘ Prod.swap) g.vertical at ht
  rw [hs,he,univ_inter] at ht
  have eq : Prod.swap ⁻¹' (d.P.U a ×ˢ (univ : Set d.F)) = univ ×ˢ d.P.U a := by
    ext p
    exact and_comm
  rwa [eq] at ht

open SmoothManifolds
/-- A second choice of preferred charts, with the same underlying topological space. -/
structure AtlasChoice (M : Manifold) where
  kind : ModelKind
  presentation : SmoothManifolds.SmoothManifold M.dim kind M
  model : ModelWithCorners ℝ (ModelData.Euclidean M.dim) (ModelData.ModelSpace M.dim kind)
  inclusion : ∀ x, model x = x.val
  charts : ChartedSpace (ModelData.ModelSpace M.dim kind) M
  compatible : charts.atlas ⊆ presentation.smoothStructure.val
  regular : @IsManifold ℝ _ _ _ _ _ _ model ∞ M _ charts

def AtlasChoice.space (c : AtlasChoice M) : Manifold :=
  @Manifold.mk M.dim c.kind M M.top c.presentation c.model c.inclusion c.charts c.compatible c.regular

structure Common (M : Manifold) extends AtlasChoice M where
  closed : Closed toAtlasChoice.space
  fw : Smooth M toAtlasChoice.space id
  bw : Smooth toAtlasChoice.space M id
  kept : Set M
  cover : ∀ x : M, ∃ a ∈ kept, x ∈ chartDomain a
  domain : ∀ a ∈ kept, chartDomain a = chartDomain (M := toAtlasChoice.space) a
  same : ∀ a ∈ kept, ∀ x ∈ chartDomain a,
    extChartAt M.model a x = extChartAt toAtlasChoice.space.model (M := toAtlasChoice.space) a x

namespace Common
variable (c : Common M) (hM : Closed M)

def action (r s : ℕ) := transfer (M := M) (N := c.space) (Homeomorph.refl M)
  c.fw c.bw r s

open private localChart source invSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus

def oldView (r s : ℕ) (a : c.kept) : View (trivialBundle M r) (trivialBundle M s) where
  center := a.val
  chart := localChart _ _ hM a.val
  domain x hx := and_assoc.mpr ((source _ _ hM a.val x).mp hx)
  eq _ _ _ := rfl
  inverse := invSmooth _ _ hM a.val

lemma covers (r s : ℕ) (x : M) : ∃ a, x ∈ (c.oldView hM r s a).chart.source := by
  obtain ⟨a,ha,hx⟩ := c.cover x
  exact ⟨⟨a,ha⟩,(source _ _ hM a x).mpr ⟨hx,trivial,trivial⟩⟩

def old (r s : ℕ) := grid hM (c.oldView hM r s) (c.covers hM r s)

def newView (r s : ℕ) (a : c.kept) :
    View (trivialBundle c.space r) (trivialBundle c.space s) where
  center := a.val
  chart := (c.oldView hM r s a).chart
  domain x hx := ⟨⟨(c.domain a a.property) ▸ ((c.oldView hM r s a).domain x hx).1.1,trivial⟩,trivial⟩
  eq x hx j := congrFun (c.same _ a.property x ((c.oldView hM r s a).domain x hx).1.1) j
  inverse t ht := c.fw.contMDiffAt.comp t ((c.oldView hM r s a).inverse t ht)

def fresh (r s : ℕ) : Presentation (trivialBundle c.space r) (trivialBundle c.space s) :=
  grid c.closed (c.newView hM r s) (c.covers hM r s)
include hM in

set_option backward.isDefEq.respectTransparency false in
lemma basis (a : c.kept) (x : M) (hx : x ∈ chartDomain a.val) (j : Fin M.dim) :
    (mfderiv M.model c.space.model (c.action 0 0).e x).inverse
      (chartBasis (M := c.space) a.val x j) = chartBasis (M := M) a.val x j := by
  let v := c.oldView hM 0 0 a
  let w := c.newView hM 0 0 a
  have hv : x ∈ v.chart.source := (source _ _ hM _ _).mpr ⟨hx,trivial,trivial⟩
  have hw : x ∈ w.chart.source := hv
  let d : M ≃ₘ^∞⟮M.model,c.space.model⟯ c.space := ⟨Equiv.refl M,c.fw,c.bw⟩
  let m := d.mfderivToContinuousLinearEquiv (by simp) x
  change m.toContinuousLinearMap.inverse _ = _
  rw [ContinuousLinearMap.inverse_equiv]
  apply m.symm_apply_eq.mpr
  have eq := mfderiv_comp_apply_of_eq (v.chart x) (c.fw.mdifferentiable (by simp) x)
    ((v.inverse _ (v.chart.map_source hv)).mdifferentiableAt (by simp))
    (v.chart.left_inv hv) (EuclideanSpace.single j 1)
  rw [inverse_basis v hM hv j] at eq
  exact (inverse_basis w c.closed hw j).symm.trans eq

include hM in
set_option maxHeartbeats 1200000 in
theorem principal {m : ℝ}
    {P : Action (trivialBundle c.space r) (trivialBundle c.space s)} {σ}
    (hp : PrincipalSymbol m P σ) :
    PrincipalSymbol m ((c.action r s).act P) ((c.action r s).sym σ) := by
  obtain ⟨K,a,ha,hk,hl,hs⟩ := presentSymbol (c.fresh hM r s) LocalCalculus.transport c.closed hp
  refine ⟨c.old hM r s,K,a,?_,hk,hl,?_⟩
  · intro i j f hf u hu v
    exact ha i j ((c.action r s).before f) hf u hu v
  intro i x hx ξ hξ v
  let L := mfderiv M.model c.space.model (c.action r s).e x
  let η := ξ.comp L.inverse.toLinearMap
  have hn : η ≠ 0 := by
    intro hz
    apply hξ
    ext z
    let d : M ≃ₘ^∞⟮M.model,c.space.model⟯ c.space := ⟨Equiv.refl M,c.fw,c.bw⟩
    let e := d.mfderivToContinuousLinearEquiv (by simp) x
    have eq := LinearMap.congr_fun hz (e z)
    change ξ (e.toContinuousLinearMap.inverse (e z)) = 0 at eq
    rw [ContinuousLinearMap.inverse_equiv] at eq
    exact (congrArg ξ (e.symm_apply_apply z)).symm.trans eq
  have he : (fun j => η (chartBasis (M := c.space) i.val x j)) =
      fun j => ξ (chartBasis (M := M) i.val x j) := by
    exact funext fun j => congrArg ξ (c.basis hM i x ((c.old hM r s).domain i x hx).1.1 j)
  have h := hs i x hx η hn v
  change σ x η v = Matrix.toLin' (a i (_,WithLp.toLp 2
      (fun j => η (chartBasis (M := c.space) i.val x j)))) v at h
  rw [he] at h
  exact h

include hM in
theorem smoothing {P : Action (trivialBundle c.space r) (trivialBundle c.space s)}
    (hp : Psi.Smoothing P) : Psi.Smoothing ((c.action r s).act P) := by
  apply (Results.Spatial.smoothing_iff hM _).mpr
  intro m
  obtain ⟨σ,hσ⟩ := principal_exists c.closed ((Results.Spatial.smoothing_iff c.closed P).mp hp m)
  obtain ⟨C,K,_,ha,hk,_⟩ := c.principal hM hσ
  exact ⟨C,K,ha,hk⟩

open Sobolev.Scale ClosedDuality Fredholm SobolevCore
open P102.U4 (testToSchwartz)
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity

variable {δ : PositiveDensity M} {t : ℝ}

lemma localized_norm {E' : SmoothBundle M ℂ} (hM : Closed M)
    (ν : Sobolev.DensityMeasure δ) (P : Sobolev.Partition E' univ) (X : Sobolev.Scale.Model δ P t)
    (f : E'.sections) (x : X.V) (hx : Regular ν f.val (X.e.symm x).val)
    (k : Fin P.count) (j : Fin E'.rank) :
    mc hM P X x (k,j) = factor M.dim • J t (testToSchwartz M.dim ℂ
      (ambientTest (cutSection (smooth_fieldSection hM (E := E') f) (localCut hM P k) j))) := by
  let : CompactSpace (bundleAtlas E' hM).Base := hM.1
  apply congrArg (fun w : Hilbert M.dim => factor M.dim • w)
  apply raw_regular (regular_repr hM P ν _ f hx)
  · intro z
    change localCut hM P k z * chartValue (fieldSection hM f.val) _ z j = _
    have hh : z.val ∈ patch (bundleAtlas E' hM) (P.center k) := z.property
    simp only [chartValue,hh,dite_eq_left]
    rfl
  intro z hz
  change localCut hM P k z * chartValue (fieldSection hM f.val) _ z j = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((localCut hM P k).tsupport_subset h)),zero_mul]

abbrev Cover := Refinement M (fun a : c.kept => chartDomain a.val)

include hM in
lemma cover_exists : Nonempty c.Cover := by
  apply LiftBundleGeometry.Results.refinement hM _ (fun _ => isOpen_extChartAt_source _)
  intro x _
  obtain ⟨a,ha,hx⟩ := c.cover x
  exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx⟩

variable (U : c.Cover)

def first (r : ℕ) : Sobolev.Partition (trivialBundle M r) univ where
  count := U.n
  center k := (U.idx k).val
  cut := U.cut
  smooth := U.smooth
  nonneg k x _ := U.nonneg k x
  subordinate k _ h := ⟨U.sub k h,trivial⟩
  unity x _ := U.unity x

def second (r : ℕ) : Sobolev.Partition (trivialBundle c.space r) univ where
  count := U.n
  center k := (U.idx k).val
  cut := U.cut
  smooth k := (U.smooth k).comp c.bw.contMDiffOn (fun _ _ => trivial)
  nonneg k x _ := U.nonneg k x
  subordinate k _ h := ⟨(Set.ext_iff.mp (c.domain _ (U.idx k).property) _).mp (U.sub k h),trivial⟩
  unity x _ := U.unity x

set_option maxHeartbeats 1200000 in
include hM in
lemma norm_eq {γ : PositiveDensity c.space} (ν : Sobolev.DensityMeasure δ)
    (μ : Sobolev.DensityMeasure γ) (X : Sobolev.Scale.Model δ (c.first U r) t)
    (Y : Sobolev.Scale.Model γ (c.second U r) t)
    (f : (trivialBundle M r).sections) (g : (trivialBundle c.space r).sections)
    (he : ∀ a : M, f.val a = g.val a)
    (x : X.V) (y : Y.V) (hx : Regular ν f.val (X.e.symm x).val)
    (hy : Regular μ g.val (Y.e.symm y).val) : ‖x‖ = ‖y‖ := by
  apply (mul_right_inj' (factor_pos M.dim).ne').mp
  rw [← mc_norm hM _ X,show factor M.dim * ‖y‖ = _ from (mc_norm c.closed _ Y y).symm]
  apply congrArg Norm.norm
  ext ⟨k,j⟩ : 1
  refine (localized_norm hM ν _ X f x hx k j).trans (Eq.trans ?_
    (localized_norm c.closed μ _ Y g y hy k j).symm)
  apply congrArg (fun u => factor M.dim • J t (testToSchwartz M.dim ℂ u))
  apply TestFunction.ext
  intro z
  let a := U.idx k
  let v := bundleChart (trivialBundle M r) hM a.val
  let w := bundleChart (trivialBundle c.space r) c.closed a.val
  have hm (x : M) : x ∈ v.source ↔ x ∈ w.source := by
    exact (bundleSource (trivialBundle M r) hM a.val x).trans
      ((and_congr (Set.ext_iff.mp (c.domain _ a.property) x) Iff.rfl).trans
        (bundleSource (trivialBundle c.space r) c.closed a.val x).symm)
  have hv (x : M) (h : x ∈ v.source) : v x = w x :=
    congrArg (WithLp.toLp 2) (c.same _ a.property x h.1.1)
  have ht : z ∈ v.target ↔ z ∈ w.target := by
    constructor
    · intro h
      rw [← v.right_inv h,hv _ (v.map_target h)]
      exact w.map_source ((hm _).mp (v.map_target h))
    intro h
    rw [← w.right_inv h,← hv _ ((hm _).mpr (w.map_target h))]
    exact v.map_source ((hm _).mpr (w.map_target h))
  change localCut hM (c.first U r) k z * chartValue (fieldSection hM f.val) a.val z j =
    localCut c.closed (c.second U r) k z * chartValue (fieldSection c.closed g.val) a.val z j
  by_cases hz : z ∈ v.target
  · have hz' := ht.mp hz
    have hinv : v.symm z = w.symm z := by
      have eq := hv _ (v.map_target hz)
      rw [v.right_inv hz] at eq
      exact (w.left_inv ((hm _).mp (v.map_target hz))).symm.trans (congrArg w.symm eq.symm)
    have h1 : z ∈ patch (bundleAtlas (trivialBundle M r) hM) a.val := hz
    have h2 : z ∈ patch (bundleAtlas (trivialBundle c.space r) c.closed) a.val := hz'
    unfold chartValue
    erw [dite_eq_left h1,dite_eq_left h2]
    change v.target.indicator (fun z => (U.cut k (v.symm z) : ℂ)) z * f.val (v.symm z) j =
      w.target.indicator (fun z => (U.cut k (w.symm z) : ℂ)) z * g.val (w.symm z) j
    erw [indicator_of_mem hz,indicator_of_mem hz',hinv,he]
  have hn : z ∉ w.target := mt ht.mpr hz
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((localCut hM (c.first U r) k).tsupport_subset h)),
    image_eq_zero_of_notMem_tsupport (fun h => hn ((localCut c.closed (c.second U r) k).tsupport_subset h)),
    zero_mul,zero_mul]

lemma extend_isometry {G : SmoothBundle M ℂ} {H : SmoothBundle N ℂ}
    {γ : PositiveDensity N} (hM : Closed M) (hN : Closed N)
    (ν : Sobolev.DensityMeasure δ) (μ : Sobolev.DensityMeasure γ)
    {P : Sobolev.Partition G univ} {Q : Sobolev.Partition H univ}
    (X : Sobolev.Scale.Model δ P t) (Y : Sobolev.Scale.Model γ Q t)
    (A : G.sections →ₗ[ℂ] H.sections)
    (h : ∀ f x y, Regular ν f.val (X.e.symm x).val →
      Regular μ (A f).val (Y.e.symm y).val → ‖x‖ = ‖y‖) :
    ∃ L : X.V →L[ℂ] Y.V, ∀ f x, Regular ν f.val (X.e.symm x).val →
      Regular μ (A f).val (Y.e.symm (L x)).val := by
  obtain ⟨e,hd,he⟩ := Quantize.smoothMap hM ν X
  obtain ⟨g,_,hg⟩ := Quantize.smoothMap hN μ Y
  have hb (f : G.sections) : ‖(g.comp A) f‖ ≤ 1 * ‖e f‖ := by
    rw [one_mul]
    exact (h f (e f) (g (A f)) ((he f _).mpr rfl) ((hg _ _).mpr rfl)).symm.le
  refine ⟨(g.comp A).extendOfNorm e,?_⟩
  intro f x hx
  rw [← (he f x).mp hx,LinearMap.extendOfNorm_eq hd ⟨1,hb⟩]
  exact (hg _ _).mpr rfl

include hM in
theorem transport_compatible (density : ∀ {d : PositiveDensity M}, Sobolev.DensityMeasure d →
    ∃ γ : PositiveDensity c.space, Nonempty (Sobolev.DensityMeasure γ))
    (r s : ℕ) : (c.action r s).Compatible := by
  refine ⟨fun _ _ => c.principal hM,fun _ => c.smoothing hM,?_⟩
  intro δ ν P Q t u X Y
  obtain ⟨γ,μ⟩ := density ν
  obtain ⟨μ⟩ := μ
  obtain ⟨W⟩ := c.cover_exists hM
  obtain ⟨X'⟩ := model_exists (d := δ) hM (c.first W r) t
  obtain ⟨Y'⟩ := model_exists (d := δ) hM (c.first W s) u
  obtain ⟨U⟩ := model_exists (d := γ) c.closed (c.second W r) t
  obtain ⟨V⟩ := model_exists (d := γ) c.closed (c.second W s) u
  obtain ⟨L,hL⟩ := Quantize.changePartition hM X X'
  obtain ⟨H,hH⟩ := Quantize.changePartition hM Y' Y
  obtain ⟨B,hB⟩ := extend_isometry hM c.closed ν μ X' U (c.action r s).before
    (fun f => c.norm_eq hM W ν μ X' U f _ (fun _ => rfl))
  obtain ⟨R,hR⟩ := extend_isometry c.closed hM μ ν V Y' (c.action r s).after
    (fun f x y hx hy => (c.norm_eq hM W ν μ Y' V _ f (fun _ => rfl) y x hy hx).symm)
  refine ⟨γ,μ,_,_,U,V,B.comp L,H.comp R,?_,?_⟩
  · intro f x hx
    exact hB f (L x) (by rw [hL]; exact hx)
  intro f y hy
  rw [ContinuousLinearMap.comp_apply,hH]
  exact hR f y hy
end Common
namespace Common
open private localChart source invSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
open Sobolev.Scale MeasureTheory
variable (c : Common M) (hM : Closed M) (δ : PositiveDensity M)

def backwardDiff : c.space ≃ₘ^∞⟮c.space.model,M.model⟯ M :=
  ⟨Equiv.refl M,c.bw,c.fw⟩

def pullFrame (x : c.space) (b : Frame c.space x) : Frame M (c.backwardDiff x) :=
  b.map (c.backwardDiff.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

lemma matrix_map {ι V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (b d : Module.Basis ι ℝ V) (e : V ≃ₗ[ℝ] W) :
    (b.map e).toMatrix (d.map e) = b.toMatrix d := by
  rw [Module.Basis.toMatrix_map]
  congr 1
  funext i
  simp

def density : PositiveDensity c.space where
  value x b := δ.value x (c.pullFrame x b)
  positive x b := δ.positive _ _
  change x b d := by
    refine (δ.change x (c.pullFrame x b) (c.pullFrame x d)).trans ?_
    exact congrArg (fun A => |A.det| * δ.value x (c.pullFrame x b))
      (matrix_map b d (c.backwardDiff.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv)
  smooth U ho b hb := by
    have hf : FrameOn M U (fun x => c.pullFrame x (b x)) := by
      intro i
      have h := (c.backwardDiff.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
        ((hb i).comp c.fw.contMDiffOn (s := (show Set M from U)) (fun _ h => h))
      exact h
    exact (δ.smooth U ho _ hf).comp c.bw.contMDiffOn (fun _ h => h)

include hM in
lemma density_eq (a : c.kept) (x : M) (hx : x ∈ chartDomain a.val) :
    Sobolev.rho (c.density δ) a.val x = Sobolev.rho δ a.val x := by
  have hx' := (Set.ext_iff.mp (c.domain _ a.property) x).mp hx
  rw [rho_adapted _ _ hx',rho_adapted _ _ hx]
  apply congrArg (δ.value x)
  ext j
  let v := c.oldView hM 0 0 a
  let w := c.newView hM 0 0 a
  have hv : x ∈ v.chart.source := (source _ _ hM _ _).mpr ⟨hx,trivial,trivial⟩
  have hw : x ∈ w.chart.source := hv
  have eq := mfderiv_comp_apply_of_eq (w.chart x)
    (c.backwardDiff.contMDiff.mdifferentiable (by simp) x)
    ((w.inverse _ (w.chart.map_source hw)).mdifferentiableAt (by simp))
    (w.chart.left_inv hw) (EuclideanSpace.single j 1)
  rw [Results.Equivariance.inverse_basis w c.closed hw j] at eq
  exact eq.symm.trans (Results.Equivariance.inverse_basis v hM hv j)


local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance baseBorel (M : Manifold) : BorelSpace M := ⟨rfl⟩

def Formula (μ : Measure M) (a : M) :=
  Measure.map (openChart hM a) (μ.restrict (chartDomain a)) =
    (volume.restrict (openChart hM a).target).withDensity
      (fun y => ENNReal.ofReal (Sobolev.rho δ a ((openChart hM a).symm y)))

lemma formula_apply (μ : Measure M) (a : M) (ha : Formula hM δ μ a)
    {S : Set (Model M)} (hs : MeasurableSet S) (ht : S ⊆ (openChart hM a).target) :
    μ ((openChart hM a) ⁻¹' S ∩ chartDomain a) =
      ∫⁻ y in S, ENNReal.ofReal (Sobolev.rho δ a ((openChart hM a).symm y)) := by
  have hh := congrArg (fun m : Measure (Model M) => m S) ha
  let v := openChart hM a
  have hm : AEMeasurable v (μ.restrict v.source) :=
    v.continuousOn.aemeasurable v.open_source.measurableSet
  change (Measure.map v (μ.restrict v.source)) S =
    ((volume.restrict v.target).withDensity _ : Measure (Model M)) S at hh
  rw [Measure.map_apply_of_aemeasurable hm hs,Measure.restrict_apply' v.open_source.measurableSet,
    withDensity_apply _ hs,Measure.restrict_restrict hs,inter_eq_self_of_subset_left ht] at hh
  exact hh

lemma compare (μ : Measure M) (a b : M) (hb : Formula hM δ μ b)
    {S : Set (Model M)} (hs : MeasurableSet S)
    (ht : S ⊆ (openChart hM a).target ∩ (openChart hM a).symm ⁻¹' chartDomain b) :
    μ ((openChart hM a) ⁻¹' S ∩ chartDomain a) =
      ∫⁻ y in S, ENNReal.ofReal (Sobolev.rho δ a ((openChart hM a).symm y)) := by
  let v := openChart hM a
  let w := openChart hM b
  let f := w ∘ v.symm
  let L := fun y => tangentCoordChange M.model a b (v.symm y)
  have hd (y) (hy : y ∈ S) : HasFDerivWithinAt f (L y) S y := by
    have hv := v.map_target (ht hy).1
    have hw : v.symm y ∈ w.source := (ht hy).2
    have hr := Filter.mem_of_superset (v.open_target.mem_nhds (ht hy).1)
      (extChartAt_target_subset_range (I := M.model) a)
    have h := hasFDerivWithinAt_tangentCoordChange (I := M.model)
      (x := a) (y := b) (z := v.symm y) ⟨hv,hw⟩
    change HasFDerivWithinAt f (L y) _ (v (v.symm y)) at h
    rw [v.right_inv (ht hy).1] at h
    exact (h.hasFDerivAt hr).hasFDerivWithinAt
  have inj : InjOn f S := by
    intro x hx y hy h
    exact v.symm.injOn (ht hx).1 (ht hy).1 (w.injOn (ht hx).2 (ht hy).2 h)
  have him := measurable_image_of_fderivWithin hs hd inj
  have eq : v ⁻¹' S ∩ v.source = w ⁻¹' (f '' S) ∩ w.source := by
    ext x
    constructor
    · rintro ⟨hm,hx⟩
      have hh : v.symm (v x) ∈ w.source := (ht hm).2
      rw [v.left_inv hx] at hh
      exact ⟨⟨v x,hm,by rw [show f (v x) = w (v.symm (v x)) from rfl,v.left_inv hx]⟩,hh⟩
    rintro ⟨⟨y,hy,h⟩,hx⟩
    have hh : v.symm y = x := w.injOn (ht hy).2 hx h
    subst x
    exact ⟨show v (v.symm y) ∈ S by rwa [v.right_inv (ht hy).1],v.map_target (ht hy).1⟩
  change μ (v ⁻¹' S ∩ v.source) = _
  erw [eq,formula_apply hM δ μ b hb him (image_subset_iff.mpr fun y hy => w.map_source (ht hy).2),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd inj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with y hy
  have hh := rho_change δ (a := b) (b := a) (x := v.symm y) (ht hy).2 (v.map_target (ht hy).1)
  change ENNReal.ofReal |(L y).toLinearMap.det| *
    ENNReal.ofReal (Sobolev.rho δ b (w.symm (w (v.symm y)))) =
      ENNReal.ofReal (Sobolev.rho δ a (v.symm y))
  rw [w.left_inv (ht hy).2,hh,mul_comm,ENNReal.ofReal_mul (rho_pos δ b (ht hy).2).le]

lemma formula_of_cover (μ : Measure M) (K : Set M) (cover : ∀ x : M, ∃ a ∈ K, x ∈ chartDomain a)
    (kept : ∀ b ∈ K, Formula hM δ μ b) (a : M) : Formula hM δ μ a := by
  let v := openChart hM a
  let U := fun b : K => v.target ∩ v.symm ⁻¹' chartDomain b.val
  have ho (b : K) : IsOpen (U b) :=
    v.symm.isOpen_inter_preimage (isOpen_extChartAt_source _)
  have := hM.1
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun b : K => chartDomain b.val) (fun _ => isOpen_extChartAt_source _) (by
      intro x _
      obtain ⟨b,hb,hx⟩ := cover x
      exact mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩)
  have hU : ⋃ b ∈ F, U b = v.target := by
    apply Subset.antisymm (iUnion_subset fun b => iUnion_subset fun _ => inter_subset_left)
    intro y hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp (hF (mem_univ (v.symm y)))
    obtain ⟨h,hb⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨h,hy,hb⟩⟩
  let m := Measure.map v (μ.restrict v.source)
  let n := (volume.restrict v.target).withDensity
    (fun y => ENNReal.ofReal (Sobolev.rho δ a (v.symm y)))
  have hm : AEMeasurable v (μ.restrict v.source) :=
    v.continuousOn.aemeasurable v.open_source.measurableSet
  have aux (S : Set (Model M)) (hs : MeasurableSet S) :
      m S = μ (v ⁻¹' S ∩ v.source) ∧ n S =
      ∫⁻ y in S ∩ v.target, ENNReal.ofReal (Sobolev.rho δ a (v.symm y)) := by
    constructor
    · exact (Measure.map_apply_of_aemeasurable hm hs).trans (Measure.restrict_apply'
        v.open_source.measurableSet)
    · unfold n
      rw [withDensity_apply _ hs,Measure.restrict_restrict hs]
  have hr : m.restrict v.target = n.restrict v.target := by
    rw [← hU,Measure.restrict_biUnion_finset_congr]
    intro b _
    ext S hs
    have h := hs.inter (ho b).measurableSet
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs,(aux _ h).1,(aux _ h).2,
      inter_eq_self_of_subset_left (show S ∩ U b ⊆ v.target from fun _ h => h.2.1)]
    exact compare hM δ μ a b.val (kept _ b.property) h inter_subset_right
  change m = n
  ext S hs
  have hh := congrArg (fun u : Measure (Model M) => u S) hr
  change m.restrict v.target S = n.restrict v.target S at hh
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
    (aux _ (hs.inter v.open_target.measurableSet)).1,
    (aux _ (hs.inter v.open_target.measurableSet)).2,inter_assoc,inter_self] at hh
  rw [(aux _ hs).1,(aux _ hs).2,← hh]
  exact congrArg μ (Set.ext fun x => ⟨fun h => ⟨⟨h.1,v.map_source h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩)

include hM in
lemma kept_formula (ν : Sobolev.DensityMeasure δ) (a : c.kept) :
    Formula c.closed (c.density δ) ν.μ a.val := by
  let v := openChart hM a.val
  let w := openChart c.closed (M := c.space) a.val
  have hd : v.source = w.source := c.domain _ a.property
  have he (x : M) (hx : x ∈ v.source) : v x = w x := c.same _ a.property x hx
  have ht : v.target = w.target := by
    rw [← v.image_source_eq_target,← w.image_source_eq_target]
    exact (Set.EqOn.image_eq he).trans (congrArg (Set.image w) hd)
  have hm : Measure.map v (ν.μ.restrict v.source) = Measure.map w (ν.μ.restrict w.source) := by
    refine (Measure.map_congr (μ := ν.μ.restrict v.source) (g := w) ?_).trans ?_
    · filter_upwards [ae_restrict_mem v.open_source.measurableSet] with x hx
      exact he x hx
    · rw [hd]
      rfl
  refine hm.symm.trans ((ν.formula a.val).trans ?_)
  change (volume.restrict v.target).withDensity _ =
    (volume.restrict w.target).withDensity _
  erw [← ht]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem v.open_target.measurableSet] with y hy
  have hx := v.map_target hy
  have eq : w.symm y = v.symm y := by
    have hh := he _ hx
    rw [v.right_inv hy] at hh
    exact (congrArg w.symm hh).trans (w.left_inv (hd ▸ hx))
  change ENNReal.ofReal (Sobolev.rho δ a.val (v.symm y)) =
    ENNReal.ofReal (Sobolev.rho (c.density δ) a.val (w.symm y))
  exact congrArg ENNReal.ofReal ((c.density_eq hM δ a _ hx).symm.trans
    (congrArg (Sobolev.rho (c.density δ) a.val) eq.symm))

include hM in
def measure (ν : Sobolev.DensityMeasure δ) : Sobolev.DensityMeasure (c.density δ) where
  μ := ν.μ
  formula := formula_of_cover c.closed _ ν.μ c.kept (by
    intro x
    obtain ⟨a,ha,hx⟩ := c.cover x
    exact ⟨a,ha,(Set.ext_iff.mp (c.domain a ha) x).mp hx⟩)
    (fun b hb => c.kept_formula hM δ ν ⟨b,hb⟩)

def install : Installation M where
  N := c.space
  dim := rfl
  closed := c.closed
  g := Homeomorph.refl M
  smooth := c.fw
  inverse := c.bw
  compat := c.transport_compatible hM fun ν => ⟨_,⟨c.measure hM _ ν⟩⟩
end Common
end IndexGeometry.GEO12.LiftLocalization.ProductTransport
namespace IndexGeometry.GEO12.LiftLocalization.ProductTransport
open Psi LiftApproximation LiftBundleGeometry
variable {M N X Y : Manifold} {G H : SmoothBundle X ℂ} {S T : SmoothBundle Y ℂ}
  {B R : SmoothBundle N ℂ} {r s : ℕ}

namespace Rechart
open SmoothManifolds ModelData

abbrev HSpace (n : ℕ) := ModelData.ModelSpace n .euclidean

def plain (n : ℕ) : HSpace n ≃ₜ ModelData.Euclidean n :=
  Homeomorph.Set.univ _

def ambient (n : ℕ) : ModelWithCorners ℝ (ModelData.Euclidean n) (HSpace n) :=
  ModelWithCorners.ofTargetUniv ℝ (plain n).toEquiv.toPartialEquiv rfl rfl
    (plain n).continuous (plain n).symm.continuous

def flat (M : Manifold) : E M.dim ≃L[ℝ] Model M :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)

def encoded (v : Patch M) : OpenPartialHomeomorph M (HSpace M.dim) :=
  v.toOpenPartialHomeomorph.transHomeomorph
    ((flat M).toHomeomorph.trans (plain M.dim).symm)

def transition (v w : Patch M) : Model M → Model M :=
  (flat M) ∘ w ∘ v.symm ∘ (flat M).symm

lemma smooth_change (v w : Patch M) (x : Model M)
    (hx : (plain M.dim).symm x ∈ ((encoded v).symm.trans (encoded w)).source) :
    ContDiffAt ℝ ∞ (transition v w) x := by
  have hv : (flat M).symm x ∈ v.target := hx.1
  have hw : v.symm ((flat M).symm x) ∈ w.source := hx.2
  have hi := v.symm.contMDiffOn.contMDiffAt (v.open_target.mem_nhds hv)
  have ho := w.contMDiffOn.contMDiffAt (w.open_source.mem_nhds hw)
  exact (flat M).contDiff.contDiffAt.comp x
    ((ho.comp _ hi).contDiffAt.comp x (flat M).symm.contDiff.contDiffAt)

lemma genome_change (v w : Patch M) :
    SmoothManifolds.ContDiffOnModel ⊤ ((encoded v).symm.trans (encoded w))
      ((encoded v).symm.trans (encoded w)).source := by
  intro x hx
  let e := (encoded v).symm.trans (encoded w)
  exact ⟨(plain M.dim).symm ⁻¹' e.source,e.open_source.preimage (plain M.dim).symm.continuous,
    hx,transition v w,fun y hy => (smooth_change v w y hy).contDiffWithinAt,fun _ _ _ => rfl⟩

structure Family (M : Manifold) where
  p : M → Patch M
  mem : ∀ x, x ∈ (p x).source

namespace Family
variable (f : Family M)

@[instance_reducible] def charts : ChartedSpace (HSpace M.dim) M where
  atlas := range (encoded ∘ f.p)
  chartAt := encoded ∘ f.p
  mem_chart_source := f.mem
  chart_mem_atlas x := mem_range_self x

lemma atlas_ok : SmoothManifolds.IsContDiffAtlas ⊤ f.charts.atlas := by
  refine ⟨fun x => ⟨_,mem_range_self x,f.mem x⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨genome_change (f.p x) (f.p y),genome_change (f.p y) (f.p x)⟩

def choice : AtlasChoice M where
  kind := .euclidean
  presentation := ⟨⟨inferInstance,inferInstance,f.charts.atlas,f.atlas_ok.1⟩,
    ⟨_,maximalExtension_isMaximal f.atlas_ok⟩⟩
  model := ambient M.dim
  inclusion _ := rfl
  charts := f.charts
  compatible := subset_maximalExtension f.atlas_ok
  regular := by
    let := f.charts
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
    exact (smooth_change (f.p x) (f.p y) z hz.1).contDiffWithinAt

lemma domain_eq (a : M) : chartDomain (M := f.choice.space) a = (f.p a).source := by
  exact extChartAt_source (M := f.choice.space) (I := f.choice.space.model) a

lemma closed (hM : Closed M) : Closed f.choice.space := by
  have : f.choice.space.model.Boundaryless :=
    ⟨(plain M.dim).surjective.range_eq⟩
  exact ⟨hM.1,ModelWithCorners.Boundaryless.boundary_eq_empty⟩

lemma fw : Smooth M f.choice.space id := by
  intro x
  apply contMDiffAt_iff_target.mpr
  refine ⟨continuousAt_id,?_⟩
  exact (flat M).contDiff.contMDiff.contMDiffAt.comp x
    ((f.p x).contMDiffOn.contMDiffAt ((f.p x).open_source.mem_nhds (f.mem x)))

lemma bw : Smooth f.choice.space M id := by
  intro x
  apply contMDiffAt_iff_source.mpr
  have hx := (f.p x).toPartialEquiv.map_source (f.mem x)
  have ht : (flat M).symm ((flat M) (f.p x x)) ∈ (f.p x).target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hx
  exact (((f.p x).symm.contMDiffOn.contMDiffAt ((f.p x).open_target.mem_nhds ht)).comp
    _ (flat M).symm.contDiff.contMDiff.contMDiffAt).contMDiffWithinAt
end Family

open Sobolev.Scale
variable (hM : Closed M)

def ordinary (a : M) : Patch M where
  toPartialEquiv := (bundleChart (trivialBundle M 0) hM a).toPartialEquiv
  open_source := (bundleChart (trivialBundle M 0) hM a).open_source
  open_target := (bundleChart (trivialBundle M 0) hM a).open_target
  contMDiffOn_toFun := chartSmooth _ hM a
  contMDiffOn_invFun := invSmooth _ hM a

lemma ordinary_mem (a x : M) : x ∈ (ordinary hM a).source ↔ x ∈ chartDomain a :=
  (bundleSource (trivialBundle M 0) hM a x).trans ⟨And.left,fun h => ⟨h,trivial⟩⟩

structure Plan (hM : Closed M) extends Family M where
  kept : Set M
  cover : ∀ x, ∃ a ∈ kept, x ∈ chartDomain a
  same : ∀ a ∈ kept, p a = ordinary hM a

namespace Plan
variable {hM} (f : Plan hM)

def common : Common M where
  toAtlasChoice := f.choice
  closed := f.closed hM
  fw := f.fw
  bw := f.bw
  kept := f.kept
  cover := f.cover
  domain a ha := by
    ext x
    rw [f.domain_eq a]
    rw [f.same a ha,ordinary_mem]
  same a ha x _ := by
    change extChartAt M.model a x = flat M (f.p a x)
    rw [f.same a ha]
    rfl

lemma installs (a : M) : (f.common.install hM).Installs (f.p a) := by
  refine ⟨a,fun x hx => ⟨(Set.ext_iff.mp (f.domain_eq a) x).mpr hx,fun j => ?_⟩⟩
  rfl

lemma small [Subsingleton (E M.dim)] (u : Patch M) (hu : u.source.Nonempty) :
    (f.common.install hM).Installs u := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨a,fun x hx => ?_⟩
  have he : x = a := u.toPartialEquiv.injOn hx ha (Subsingleton.elim _ _)
  subst x
  refine ⟨(Set.ext_iff.mp (f.domain_eq a) a).mpr (f.mem a),fun j => ?_⟩
  exact congrArg (fun z : E M.dim => z j) (show f.p a a = u a from Subsingleton.elim _ _)
end Plan

lemma fresh [Nontrivial (E M.dim)] (u : Patch M) (hu : u.source.Nonempty) (F : Finset M) :
    ∃ x ∈ u.source, x ∉ F := by
  obtain ⟨x,hx⟩ := hu
  have hi := infinite_of_mem_nhds (u x) (u.open_target.mem_nhds (u.toPartialEquiv.map_source hx))
  by_contra! h
  apply hi
  apply ((F.finite_toSet).image u).subset
  intro y hy
  exact ⟨u.symm y,h _ (u.toPartialEquiv.map_target hy),u.toPartialEquiv.right_inv hy⟩

theorem law (M : Manifold) (hM : Closed M) : RechartLaw M := by
  classical
  intro u v hu hv
  have := hM.1
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun a : M => chartDomain a)
    (fun a => isOpen_extChartAt_source _) (fun x _ =>
      mem_iUnion.mpr ⟨x,mem_extChartAt_source _⟩)
  have cov (x : M) : ∃ a ∈ (F : Set M), x ∈ chartDomain a := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hF (mem_univ x))
    obtain ⟨h,hx⟩ := mem_iUnion.mp ha
    exact ⟨a,h,hx⟩
  have mem (a : M) : a ∈ (ordinary hM a).source :=
    (ordinary_mem hM _ _).mpr (mem_extChartAt_source _)
  cases subsingleton_or_nontrivial (E M.dim) with
  | inl hs =>
    let f : Plan hM := ⟨⟨ordinary hM,mem⟩,F,cov,fun _ _ => rfl⟩
    exact ⟨f.common.install hM,f.small u hu,f.small v hv⟩
  | inr ht =>
    obtain ⟨a,ha,haF⟩ := fresh u hu F
    obtain ⟨b,hb,hbF⟩ := fresh v hv (Insert.insert a F)
    have hba : b ≠ a := fun h => hbF (by simp [h])
    let p := fun x : M => if x = a then u else if x = b then v else ordinary hM x
    have hm (x : M) : x ∈ (p x).source := by
      unfold p
      split
      · subst x; exact ha
      split
      · subst x; exact hb
      exact mem x
    have hk (x : M) (h : x ∈ (F : Set M)) : p x = ordinary hM x := by
      have h1 : x ≠ a := fun e => haF (e ▸ h)
      have h2 : x ≠ b := fun e => hbF (Finset.mem_insert_of_mem (e ▸ h))
      simp [p,h1,h2]
    let f : Plan hM := ⟨⟨p,hm⟩,F,cov,hk⟩
    have h1 : f.p a = u := by simp [f,p]
    have h2 : f.p b = v := by simp [f,p,hba]
    exact ⟨f.common.install hM,h1 ▸ f.installs a,h2 ▸ f.installs b⟩
end Rechart

namespace Results
theorem horizontal : ProductTransport.horizontal := horizontal_of_rechart Rechart.law
theorem vertical : ProductTransport.vertical := vertical_of_rechart Rechart.law
end Results
end IndexGeometry.GEO12.LiftLocalization.ProductTransport
