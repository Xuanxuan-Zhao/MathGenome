import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiBoundaryVanishing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiSupports

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open GeoVolumeTwo.Analytification GeoVolumeTwo.BettiTriangulation
namespace GeoVolumeTwo.BettiBoundaryVanishing
open GeoVolumeTwo.Betti
open Supports
open P202.Cellular P202Specs.RelativeParametrizations.Simplicial
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulation
open Geometry Classical

/-- Transfer a finite geometric triangulation to the finite abstract pair. -/
lemma transfer {n : ℕ} {P : Pair.{0}} (K : ComplexOf n) (hk : K.faces.Finite)
    (g : K.space ≃ₜ P.space) (hs : subcomplexSpace K (g ⁻¹' P.subspace)) :
    Polyhedral P := by
  obtain ⟨L,hL,he⟩ := hs
  have hf : K.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hk.biUnion fun _ _ => Finset.finite_toSet _
  let := hf.fintype
  let a := (Fintype.equivFin K.vertices).symm
  let v := a.toEmbedding.trans (Function.Embedding.subtype (· ∈ K.vertices))
  have hv : K.vertices ⊆ range v := fun x hx =>
    ⟨a.symm ⟨x,hx⟩,congrArg Subtype.val (a.apply_symm_apply ⟨x,hx⟩)⟩
  let C := facesOf K v
  let D : Subcomplex C := ⟨facesOf L v,fun _ h => hL h⟩
  let e := (realize K v hv).trans g
  refine ⟨_,C,D,e.symm,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_preimage,e.symm_apply_apply]
  change realize K v hv x ∈ g ⁻¹' P.subspace ↔ face K v x ∈ L.faces
  rw [he]
  change value K v x ∈ L.space ↔ _
  constructor
  · intro hx
    obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hx
    apply L.down_closed hs _ (K.nonempty_of_mem_faces x.property)
    exact contained K x.property (hL hs) (inside K v x) hy
  · exact fun h => SimplicialComplex.convexHull_subset_space h
      (intrinsicInterior_subset (inside K v x))

lemma polyhedral_of_sign {n : ℕ} {P : Pair.{0}} [CompactSpace P.space]
    (hc : IsClosed P.subspace) (f : P.space → Ambient n) (hf : IsEmbedding f)
    (R : Finset (MvPolynomial (Index n) ℝ))
    (hr : IsUnionOfSignCells R (range f)) (hs : IsUnionOfSignCells R (f '' P.subspace)) :
    Polyhedral P := by
  obtain ⟨K,e,hk,h⟩ := compactSignTriangulation _ R _ (isCompact_range hf.continuous) hr
  let g := e.trans hf.toHomeomorph.symm
  apply transfer K hk g
  apply closed_subcomplex hk _ (hc.preimage g.continuous)
  have eq : g ⁻¹' P.subspace = (fun x => (e x).val) ⁻¹' (f '' P.subspace) := by
    ext x
    have hx : f (g x) = (e x).val :=
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (e x))
    simp only [mem_preimage, ← hx, hf.injective.mem_set_image]
  rw [eq]
  exact h _ hs

variable {m n : ℕ} {K : P202.Cellular.AbstractSimplicialComplex (Fin m)}

def totalTest (i : Fin m → Index n) : MvPolynomial (Index n) ℝ :=
  ∑ j, MvPolynomial.X (i j) - 1

lemma rebuild (x : K.Realization) (i : Fin m → Index n) (y : Ambient n)
    (hz : ∀ j, x.val.weights j = 0 ↔ y (i j) = 0)
    (hn : ∀ j, 0 ≤ y (i j)) (ht : MvPolynomial.eval y (totalTest i) = 0) :
    ∃ z : K.Realization, (∀ j, z.val.weights j = y (i j)) ∧
      z.val.weights.support = x.val.weights.support := by
  have hy : ∑ j, y (i j) = 1 := by
    simpa [totalTest, MvPolynomial.eval_sum,sub_eq_zero] using ht
  let p : Convexity.StdSimplex ℝ (Fin m) :=
    { weights := Finsupp.equivFunOnFinite.symm (y ∘ i)
      nonneg := hn
      total := by rw [Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)]; exact hy }
  have he : p.weights.support = x.val.weights.support := by
    ext j
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff]
    exact not_congr (hz j).symm
  exact ⟨⟨p,by rw [he]; exact x.property⟩,fun _ => rfl,he⟩

lemma closed {P : Pair.{0}} (hp : Polyhedral P) : IsClosed P.subspace := by
  rcases P.subspace.eq_empty_or_nonempty with h|h
  · rw [h]; exact isClosed_empty
  obtain ⟨D,rfl⟩ := Supports.good P hp h
  exact D.closed

def test (R : Finset (MvPolynomial (Index n) ℝ)) (x y : Ambient n) :=
  ∀ p ∈ R, (0 ≤ MvPolynomial.eval x p ↔ 0 ≤ MvPolynomial.eval y p) ∧
    (MvPolynomial.eval x p ≤ 0 ↔ MvPolynomial.eval y p ≤ 0)

lemma test.zero {R : Finset (MvPolynomial (Index n) ℝ)} {x y : Ambient n}
    (h : test R x y) (p) (hp : p ∈ R) :
    MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval y p = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff]
  exact and_congr (h p hp).2 (h p hp).1

lemma sign_of_forward {R : Finset (MvPolynomial (Index n) ℝ)} {S : Set (Ambient n)}
    (h : ∀ x y, test R x y → x ∈ S → y ∈ S) : IsUnionOfSignCells R S :=
  fun x y he => ⟨h x y he,h y x fun p hp => ⟨(he p hp).1.symm,(he p hp).2.symm⟩⟩

lemma change_weights {R : Finset (MvPolynomial (Index n) ℝ)} {x y : Ambient n}
    (h : test R x y) (hx : ∀ j, MvPolynomial.X j ∈ R)
    (i : Fin m → Index n) (hi : totalTest i ∈ R)
    (a : K.Realization) (he : ∀ j, x (i j) = a.val.weights j) :
    ∃ z : K.Realization, (∀ j, z.val.weights j = y (i j)) ∧
      z.val.weights.support = a.val.weights.support := by
  apply rebuild a i y
  · intro j
    simpa [he] using h.zero _ (hx (i j))
  · intro j
    have ht := (h _ (hx (i j))).1
    simp only [MvPolynomial.eval_X,he] at ht
    exact ht.mp (a.val.nonneg _)
  · apply (h.zero _ hi).mp
    have ht : ∑ j, a.val.weights j = 1 :=
      (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans a.val.total
    simp [totalTest,he,ht]
variable {T : Type} [TopologicalSpace T]
def ballTests (x : Ambient n) (r : ℝ) : Finset (MvPolynomial (Index n) ℝ) :=
  Finset.univ.image (fun i => (MvPolynomial.X i - MvPolynomial.C (x i - r))) ∪
  Finset.univ.image (fun i => (MvPolynomial.X i - MvPolynomial.C (x i + r)))

lemma ball_preserved (x y z : Ambient n) (r : ℝ) (hr : 0 < r)
    (h : test (ballTests x r) y z) (hy : y ∈ Metric.closedBall x r) :
    z ∈ Metric.closedBall x r := by
  rw [closedBall_pi _ hr.le] at hy ⊢
  intro i hi
  have h₁ := (h (MvPolynomial.X i - MvPolynomial.C (x i - r))
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1
  have h₂ := (h (MvPolynomial.X i - MvPolynomial.C (x i + r))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).2
  have ha := hy i hi
  simp only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_nonneg,sub_nonpos] at h₁ h₂
  change y i ∈ Metric.closedBall (x i) r at ha
  change z i ∈ Metric.closedBall (x i) r
  rw [Real.closedBall_eq_Icc] at ha ⊢
  exact ⟨h₁.mp ha.1,h₂.mp ha.2⟩

lemma sandwich [CompactSpace T] {f : T → Ambient n} (hf : IsEmbedding f)
    (R : Finset (MvPolynomial (Index n) ℝ)) (hr : IsUnionOfSignCells R (range f))
    {S W : Set T} (hs : IsClosed S) (hw : IsOpen W) (h : S ⊆ W) :
    ∃ V : Set T, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair T V) := by
  have ho := (hw.isClosed_compl.isCompact.image hf.continuous).isClosed.isOpen_compl
  have hex (x : S) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (f x.val) r ⊆ (f '' Wᶜ)ᶜ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (by
      rw [mem_compl_iff,hf.injective.mem_set_image]
      exact not_not.mpr (h x.property)))
  choose r hp hu using hex
  obtain ⟨I,hI⟩ := hs.isCompact.elim_finite_subcover
    (fun x : S => f ⁻¹' Metric.ball (f x.val) (r x))
    (fun _ => Metric.isOpen_ball.preimage hf.continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hp _)⟩)
  let V := ⋃ x ∈ I, f ⁻¹' Metric.closedBall (f x.val) (r x)
  have hv : IsClosed V := I.finite_toSet.isClosed_biUnion fun x _ =>
    Metric.isClosed_closedBall.preimage hf.continuous
  refine ⟨V,hI.trans (iUnion₂_mono fun _ _ => preimage_mono Metric.ball_subset_closedBall),?_,?_⟩
  · intro y hy
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hy
    exact by_contra fun hn => hu x hx ⟨y,hn,rfl⟩
  let D := R ∪ I.biUnion (fun x => ballTests (f x.val) (r x))
  have sub (x y : Ambient n) (ht : test D x y) : test R x y :=
    fun p h' => ht p (Finset.mem_union_left _ h')
  have : CompactSpace (boundaryPair T V).space := inferInstanceAs (CompactSpace T)
  apply polyhedral_of_sign hv f hf D
  · exact fun x y ht => hr (sub x y ht)
  apply sign_of_forward
  rintro _ y ht ⟨x,hx,rfl⟩
  obtain ⟨z,rfl⟩ := (hr (sub _ _ ht)).mp (mem_range_self x)
  obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp hx
  exact ⟨z,mem_iUnion₂.mpr ⟨a,ha,ball_preserved _ _ _ _ (hp a)
    (fun p h' => ht p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,h'⟩))) hm⟩,rfl⟩


/-- Padding by zeros leaves the coordinate hyperplanes and one affine equation
as sufficient tests for the image of any union of open simplices. -/
lemma sandwich_weights [CompactSpace T] (g : T → K.Realization) (hg : IsEmbedding g)
    (stable : ∀ x (u : K.Realization), u.val.weights.support = (g x).val.weights.support →
      u ∈ range g)
    {S W : Set T} (hs : IsClosed S) (hw : IsOpen W) (h : S ⊆ W) :
    ∃ V : Set T, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair T V) := by
  let i : Fin m ↪ Index m := ⟨fun j => (j.castSucc,0,false),
    fun _ _ e => Fin.castSucc_injective _ (congrArg Prod.fst e)⟩
  let f := fun x : T => Function.extend i (fun j => (g x).val.weights j) (fun _ => (0 : ℝ))
  have fi (x : T) (j) : f x (i j) = (g x).val.weights j :=
    i.injective.extend_apply _ _ _
  have hf : IsEmbedding f := by
    apply IsClosedEmbedding.isEmbedding
    apply Continuous.isClosedEmbedding
    · apply continuous_pi
      intro j
      by_cases hj : j ∈ range i
      · obtain ⟨k,rfl⟩ := hj
        simp only [fi]
        exact (P202.Topology.continuous_realization_weight K k).comp hg.continuous
      · simp only [f,Function.extend_apply' _ _ _ hj]
        exact continuous_const
    · intro x y e
      apply hg.injective
      apply Subtype.ext
      ext j
      simpa only [fi] using congrFun e (i j)
  let R : Finset (MvPolynomial (Index m) ℝ) :=
    insert (totalTest i) (Finset.univ.image MvPolynomial.X)
  apply sandwich hf R _ hs hw h
  apply sign_of_forward
  rintro _ y ht ⟨x,rfl⟩
  have hx (j) : MvPolynomial.X j ∈ R :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨u,hu,he⟩ := change_weights ht hx i (Finset.mem_insert_self ..) (g x) (fi x)
  obtain ⟨z,rfl⟩ := stable x u he
  refine ⟨z,funext fun j => ?_⟩
  by_cases hj : j ∈ range i
  · obtain ⟨k,rfl⟩ := hj
    exact (fi z k).trans (hu k)
  · have hz := ht.zero _ (hx j)
    simp only [MvPolynomial.eval_X,f,Function.extend_apply' _ _ _ hj] at hz ⊢
    exact (hz.mp trivial).symm

theorem polyhedralSandwich [CompactSpace T] [T2Space T] {B : Set T}
    (hb : Polyhedral (boundaryPair T B))
    {S W : Set T} (hs : IsClosed S) (hw : IsOpen W) (h : S ⊆ W) :
    ∃ V : Set T, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair T V) := by
  obtain ⟨_,_,_,e,_⟩ := hb
  exact sandwich_weights (T := T) e e.isEmbedding (fun _ u _ => e.surjective u) hs hw h

theorem sandwich_subspace [CompactSpace T] [T2Space T] {B : Set T}
    (hb : Polyhedral (boundaryPair T B))
    {S W : Set B} (hs : IsClosed S) (hw : IsOpen W) (h : S ⊆ W) :
    ∃ V : Set B, S ⊆ V ∧ V ⊆ W ∧ Polyhedral (boundaryPair B V) := by
  have hc : IsClosed B := closed hb
  have : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨m,K,A,e,he⟩ := hb
  change B = e ⁻¹' A.carrier K at he
  let g : B → K.Realization := fun x => e x.val
  have hg : IsEmbedding g := e.isEmbedding.comp IsEmbedding.subtypeVal
  apply sandwich_weights g hg _ hs hw h
  intro x u hu
  have hm : e.symm u ∈ B := by
    apply (Set.ext_iff.mp he _).mpr
    change e (e.symm u) ∈ A.carrier K
    rw [e.apply_symm_apply]
    change u.val.weights.support ∈ A.complex.simplices
    rw [hu]
    have hx := x.property
    exact (Set.ext_iff.mp he _).mp hx
  exact ⟨⟨_,hm⟩,e.apply_symm_apply u⟩

end GeoVolumeTwo.BettiBoundaryVanishing

namespace GeoVolumeTwo.Betti.Boundary
open GeoVolumeTwo.BettiBoundaryVanishing
open P202Specs.PrismHomotopy CategoryTheory.Limits HomologicalComplex
open P202Specs.SpheresDisks

section
abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
variable {n : ℕ}
open P202Specs.RelativeParametrizations.Simplicial P202Specs.OrientedSimplicialAlgebra
open P202.RelativeParametrizations.Simplicial
attribute [local instance] vertexOrder
variable {V : Type} (K : P202.Cellular.AbstractSimplicialComplex V)
    (A : Subcomplex K)
lemma param_inj (s : OrientedSimplicialAlgebra.Simplex K n) :
    Function.Injective (parametrization K n s) := by
  intro x y h
  have he := congrArg Subtype.val h
  rw [parametrization_value,parametrization_value] at he
  have hw := congrArg Convexity.StdSimplex.weights he
  rw [Convexity.StdSimplex.weights_map,Convexity.StdSimplex.weights_map] at hw
  have hxy := Finsupp.mapDomain_injective s.val.injective hw
  ext i
  exact DFunLike.congr_fun hxy i

lemma param_support (s : OrientedSimplicialAlgebra.Simplex K n)
    (x : Δ n) (hx : ∀ i, 0 < x.weights i) :
    (parametrization K n s x).val.weights.support = Finset.univ.image s.val := by
  rw [parametrization_value,Convexity.StdSimplex.weights_map,
    Finsupp.support_mapDomain_of_nonneg x.nonneg,
    show x.weights.support = Finset.univ from Finset.eq_univ_of_forall
      fun i => Finsupp.mem_support_iff.mpr (hx i).ne']

lemma finite_vanish (P : Pair.{0}) (hp : Polyhedral P) (j : ℕ)
    (hd : ∀ U : Set (EuclideanSpace ℝ (Fin j)), IsOpen U → U.Nonempty →
      ∀ f : U → P.space, Continuous f → Function.Injective f → (∀ x, f x ∉ P.subspace) → False) :
    Subsingleton (H P j) := by
  obtain ⟨m,C,D,e,he⟩ := hp
  let Q : Pair := ⟨TopCat.of C.Realization,D.carrier C⟩
  have hq : Subsingleton ((relativeHomologyFunctor ℚ ℚ (j : ℤ)).obj Q) := by
    apply Supports.vanish C D j
    intro s hs hn
    by_contra h
    obtain ⟨r,hr⟩ := (OrientedSimplicialAlgebra.simplexEquiv C j).surjective ⟨s,hs,hn⟩
    obtain ⟨a,ha⟩ := P202.Topology.diskSimplexParametrization j
    let U := Metric.ball (0 : EuclideanSpace ℝ (Fin j)) 1
    have ho : IsOpen U := Metric.isOpen_ball
    have hsub : U ⊆ P202.Cellular.Disk j := Metric.ball_subset_closedBall
    let b := a ∘ Set.inclusion hsub
    have hb : IsOpenEmbedding b := a.isOpenEmbedding.comp
      (.inclusion hsub (ho.preimage continuous_subtype_val))
    apply hd U ho ⟨0,Metric.mem_ball_self one_pos⟩ (e.symm ∘ parametrization C j r ∘ b)
      (e.symm.continuous.comp ((parametrization C j r).continuous.comp hb.continuous))
      (e.symm.injective.comp ((param_inj C r).comp hb.injective))
    intro x
    have hpos : ∀ i, 0 < (b x).weights i :=
      (ha (Set.inclusion hsub x)).mpr (by simpa only [U,Metric.mem_ball,dist_zero_right] using x.property)
    rw [he,mem_preimage,Function.comp_apply,e.apply_symm_apply]
    change (parametrization C j r (b x)).val.weights.support ∉ D.complex.simplices
    rw [param_support C r _ hpos]
    change (OrientedSimplicialAlgebra.simplexEquiv C j r).val ∉ D.complex.simplices
    rw [hr]
    exact h
  exact ((relativeHomologyFunctor ℚ ℚ j).mapIso
    (Duality.pairIso P Q e (fun x => by rw [he]; rfl))).toLinearEquiv.injective.subsingleton

end

lemma deformation (P : Pair.{0}) (hp : Polyhedral P) (hn : P.subspace.Nonempty) :
    ∃ U : Set P.space, IsOpen U ∧ P.subspace ⊆ U ∧
      ∃ f : unitInterval × U → P.space, Continuous f ∧ (∀ x, f (0,x) = x.val) ∧
      (∀ x, f (1,x) ∈ P.subspace) ∧
      (∀ t x, x.val ∈ P.subspace → f (t,x) = x.val) := by
  obtain ⟨D,rfl⟩ := Supports.good P hp hn
  exact ⟨D.neighborhood,D.open_neighborhood,D.subset_neighborhood,
    fun z => (D.deformation z).val,continuous_subtype_val.comp D.deformation.continuous,
    fun x => congrArg Subtype.val (D.at_zero x),D.at_one,
    fun t x hx => congrArg Subtype.val (D.fixes t x hx)⟩

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {A B : Set T}

/-- The two neighborhood deformations need not respect one another.
Discard every starting point whose track leaves the second neighborhood. -/
lemma shrink_inside (hab : A ⊆ B) (ha : Polyhedral (boundaryPair T A))
    (hb : Polyhedral (boundaryPair T B)) (hn : A.Nonempty) :
    let S : Set B := Subtype.val ⁻¹' A
    ∃ V : Set B, S ⊆ V ∧ Polyhedral (boundaryPair B V) ∧
      ∃ q : Triple.subspacePair S V ⟶ boundaryPair B S,
      Nonempty (PairHomotopy (Triple.tripleInclusion S V) q) ∧
      ∀ x, q.map x ∈ S := by
  obtain ⟨U,hu,hau,f,hf,hz,ho,hfix⟩ := deformation _ ha hn
  obtain ⟨R,hr,hbr,g,hg,_,go,gfix⟩ := deformation _ hb (hn.mono hab)
  change Set T at U R
  change unitInterval × U → T at f
  change unitInterval × R → T at g
  let D : Set U := (Prod.snd '' (f ⁻¹' Rᶜ))ᶜ
  have hd : IsOpen D := (isClosedMap_snd_of_compactSpace _
    (hr.isClosed_compl.preimage hf)).isOpen_compl
  let W : Set B := Subtype.val ⁻¹' (Subtype.val '' D : Set T)
  let S : Set B := Subtype.val ⁻¹' A
  have hw : IsOpen W :=
    (hu.isOpenMap_subtype_val _ hd).preimage continuous_subtype_val
  have hsw : S ⊆ W := by
    intro x hx
    refine ⟨⟨x.val,hau hx⟩,?_,rfl⟩
    rintro ⟨⟨t,y⟩,hy,he⟩
    change y = _ at he
    subst y
    apply hy
    rw [hfix t ⟨x.val,hau hx⟩ hx]
    exact hbr x.property
  have hc : IsClosed S := (show IsClosed A from closed ha).preimage continuous_subtype_val
  obtain ⟨V,hsv,hvw,hv⟩ := sandwich_subspace hb hc hw hsw
  let i : V → U := fun x => ⟨x.val.val,by
    obtain ⟨y,_,e⟩ := hvw x.property
    exact e ▸ y.property⟩
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hid (x : V) : i x ∈ D := by
    obtain ⟨y,hy,e⟩ := hvw x.property
    exact (show y = i x from Subtype.ext e) ▸ hy
  let k : unitInterval × V → R := fun z => ⟨f (z.1,i z.2),by
    by_contra h
    exact hid z.2 ⟨(z.1,i z.2),h,rfl⟩⟩
  have hk : Continuous k :=
    (hf.comp (continuous_fst.prodMk (hi.comp continuous_snd))).subtype_mk _
  let l : unitInterval × V → B := fun z => ⟨g (1,k z),go _⟩
  have hl : Continuous l := (hg.comp (continuous_const.prodMk hk)).subtype_mk _
  have eq (z : unitInterval × V) (h : f (z.1,i z.2) ∈ B) :
      (l z).val = f (z.1,i z.2) := gfix 1 (k z) h
  have h1 (x : V) : l (1,x) ∈ S := by
    change (l (1,x)).val ∈ A
    rw [eq (1,x) (hab (ho (i x)))]
    exact ho _
  let q : Triple.subspacePair S V ⟶ boundaryPair B S :=
    ⟨TopCat.ofHom ⟨fun x => l (1,x),hl.comp (continuous_const.prodMk continuous_id)⟩,
      fun x _ => h1 x⟩
  refine ⟨V,hsv,hv,q,⟨⟨⟨⟨l,hl⟩,?_,fun _ => rfl⟩,?_⟩⟩,h1⟩
  · intro x
    apply Subtype.ext
    have h0 : f (0,i x) = x.val.val := hz _
    exact (eq (0,x) (h0.symm ▸ x.val.property)).trans h0
  · intro t x
    change (l (t,x.val)).val ∈ A
    have ht : f (t,i x.val) = x.val.val.val := hfix _ _ x.property
    exact ((eq (t,x.val) (ht.symm ▸ x.val.val.property)).trans ht).symm ▸
      (show x.val.val.val ∈ A from x.property)

lemma of_neighborhood {X : Type} [TopologicalSpace X] {S V : Set X}
    (h : S ⊆ V) (n : ℕ) (hv : Subsingleton (H (boundaryPair X V) n))
    (q : Triple.subspacePair S V ⟶ boundaryPair X S)
    (l : PairHomotopy (Triple.tripleInclusion S V) q) (hq : ∀ x, q.map x ∈ S) :
    Subsingleton (H (boundaryPair X S) n) := by
  let C := Triple.tripleSequence (ordinaryFunctor ℚ ℚ) h
  have hs : C.ShortExact := P202.RelativeFundamentalClass.Triple.triple_shortExact
    (ordinaryFunctor ℚ ℚ) h
  have hz : IsZero (C.X₃.homology (n : ℤ)) := ModuleCat.isZero_iff_subsingleton.mpr hv
  have he : Epi (homologyMap C.f (n : ℤ)) :=
    (hs.homology_exact₂ (n : ℤ)).epi_f (hz.eq_of_tgt _ _)
  have heq : homologyMap C.f (n : ℤ) = 0 :=
    (P202.PrismHomotopy.relativeHomology ℚ ℚ l n).1.trans
      (P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℚ ℚ q hq n)
  have hzero : IsZero (C.X₂.homology (n : ℤ)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (homologyMap C.f (n : ℤ))).mp
    rw [heq,zero_comp,zero_comp]
  exact ModuleCat.subsingleton_of_isZero hzero

theorem boundaryVanishing (hab : A ⊆ B) (ha : Polyhedral (boundaryPair T A))
    (hb : Polyhedral (boundaryPair T B)) (n : ℕ)
    (hd : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
      ∀ f : U → T, Continuous f → Function.Injective f → (∀ x, f x ∈ B \ A) → False) :
    Subsingleton (H (Triple.subspacePair A B) n) := by
  let S : Set B := Subtype.val ⁻¹' A
  have small (V : Set B) (h : S ⊆ V) (hv : Polyhedral (boundaryPair B V)) :
      Subsingleton (H (boundaryPair B V) n) := by
    apply finite_vanish _ hv n
    intro U ho hn f hc hi hm
    exact hd U ho hn (Subtype.val ∘ f) (continuous_subtype_val.comp hc)
      (Subtype.val_injective.comp hi) (fun x => ⟨(f x).property,fun hx => hm x (h hx)⟩)
  rcases A.eq_empty_or_nonempty with h|hn
  · have he : S = ∅ := by simp [S,h]
    obtain ⟨V,hv,hv',hp⟩ := sandwich_subspace hb (S := S) (W := S)
      (he.symm ▸ isClosed_empty) (he.symm ▸ isOpen_empty) Subset.rfl
    exact small S Subset.rfl ((Subset.antisymm hv' hv) ▸ hp)
  · obtain ⟨V,hsv,hv,q,⟨l⟩,hq⟩ := shrink_inside hab ha hb hn
    exact of_neighborhood hsv n (small V hsv hv) q l hq

end GeoVolumeTwo.Betti.Boundary
