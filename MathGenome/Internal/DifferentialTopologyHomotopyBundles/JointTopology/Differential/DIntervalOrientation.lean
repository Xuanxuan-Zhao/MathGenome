import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DIntervalOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.BoundaryClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

noncomputable section
namespace JointTopology.IntervalOrientation
open SmoothManifolds DetData OrientationData Filter Topology
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
  P202Specs.LocalOrientation P202Specs.ChainLES P202Specs.RelativeFundamentalClass.PrismLift
open P202.RelativeFundamentalClass P202.RelativeFundamentalClass.PrismLift
open P202.SingularChains
local notation "C₁" => P202Specs.SingularChains.Chains ℤ
local notation "H₁" => relativeHomologyFunctor ℤ ℤ 1
local notation "∂₁" => P202Specs.SingularChains.boundary ℤ ℤ
variable {W : Type u} [TopologicalSpace W]
lemma repOfCycle (P : Pair.{u}) (z : C₁ P.space 1) (j : ℤ)
    (hj : (ComplexShape.down ℤ).next 1 = j)
    (h : (ordinary ℤ ℤ P).d 1 j (quotientChain ℤ P 1 z) = 0) :
    Rep P z (cycleClass (ordinary ℤ ℤ P) j hj (quotientChain ℤ P 1 z) h) := by
  let K := ordinary ℤ ℤ P
  let x := K.cyclesMk (quotientChain ℤ P 1 z) j hj h
  have he : K.iCycles 1 x = quotientChain ℤ P 1 z := by
    change (forget₂ (ModuleCat ℤ) Ab).map (K.iCycles 1) (K.cyclesMk _ j hj h) = _
    rw [i_cyclesMk]
  exact (congrArg (fun f => f x) (K.homology_π_ι 1)).trans (congrArg (K.pOpcycles 1) he)

lemma repExists (P : Pair.{u}) (g : relativeHomology ℤ ℤ P 1) : ∃ z, Rep P z g := by
  obtain ⟨z,hz,he⟩ := exists_chain_representative P 1 g
  exact ⟨z,he ▸ repOfCycle P z _ rfl hz⟩

lemma Rep.map {P Q : Pair.{u}} {z : C₁ P.space 1} {g : relativeHomology ℤ ℤ P 1}
    (h : Rep P z g) (f : P ⟶ Q) :
    Rep Q (((chainMap ℤ ℤ f.map).f 1).hom z) (((H₁).map f) g) := by
  let L := relativeMap (ordinaryFunctor ℤ ℤ) f
  refine (congrArg (fun a => a g) (homologyι_naturality L 1)).trans ?_
  refine (congrArg (opcyclesMap L 1) h).trans ?_
  refine (congrArg (fun a => a (quotientChain ℤ P 1 z)) (p_opcyclesMap L 1)).trans ?_
  exact congrArg ((ordinary ℤ ℤ Q).pOpcycles 1) (quotientChain_naturality f 1 z)

lemma Rep.scale {P : Pair.{u}} {z : C₁ P.space 1} {g : relativeHomology ℤ ℤ P 1}
    (h : Rep P z g) (a : ℤ) : Rep P (a • z) (a • g) := by
  unfold Rep quotientChain at *
  simp only [map_zsmul,h]

def value (X : TopCat.{u}) (f : X → ℤ) : C₁ X 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun σ => (f (simplexEquiv X 0 σ (Convexity.StdSimplex.single 0))) •
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

lemma value_edge (X : TopCat.{u}) (f : X → ℤ) (s : Simplex X 1) (a : ℤ) :
    value X f (∂₁ X 0 (Finsupp.single s a)) =
      f (simplexEquiv X 1 s (Convexity.StdSimplex.single 1)) * a -
      f (simplexEquiv X 1 s (Convexity.StdSimplex.single 0)) * a := by
  rw [boundary_single,Fin.sum_univ_two,map_add,map_zsmul,map_zsmul]
  simp [value,simplexEquiv_face,faceInclusion_vertex,sub_eq_add_neg]

lemma vanish (P : Pair.{u}) (f : P.space → ℤ)
    (hf : IsLocallyConstant (fun y : P.subspace => f y.val))
    (z : C₁ P.space 1) (hz : quotientChain ℤ P 1 z = 0) :
    value P.space f (∂₁ P.space 0 z) = 0 := by
  have hq := congrArg (ordinaryDegreeIso ℤ ℤ P 1).hom hz
  rw [quotientChain_coordinates, map_zero] at hq
  have hs := (projection_eq_zero_iff_support P 1 z).mp hq
  have he : z = ∑ s ∈ z.support, Finsupp.single s (z s) := by exact (Finsupp.sum_single z).symm
  rw [he,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro s h
  rw [value_edge,sub_eq_zero]
  let g : Convexity.StdSimplex ℝ (Fin 2) → P.subspace :=
    fun t => ⟨simplexEquiv P.space 1 s t,hs s h t⟩
  have hg : Continuous g := (simplexEquiv P.space 1 s).continuous.subtype_mk _
  exact congrArg (· * z s) ((hf.comp_continuous hg).apply_eq_of_preconnectedSpace
    (Convexity.StdSimplex.single 1) (Convexity.StdSimplex.single 0))

lemma Rep.compare {P : Pair.{u}} {z z' : C₁ P.space 1} {g : relativeHomology ℤ ℤ P 1}
    (h : Rep P z g) (h' : Rep P z' g)
    (f : P.space → ℤ) (hf : IsLocallyConstant (fun y : P.subspace => f y.val)) :
    value P.space f (∂₁ P.space 0 z) = value P.space f (∂₁ P.space 0 z') := by
  let K := ordinary ℤ ℤ P
  have he : K.pOpcycles 1 (quotientChain ℤ P 1 (z-z')) = 0 := by
    have h0 := h.symm.trans h'
    unfold quotientChain at *
    simpa only [map_sub,sub_eq_zero] using h0
  have hb : ∃ c : K.X 2, K.d 2 1 c = quotientChain ℤ P 1 (z-z') := by
    obtain ⟨c,hc⟩ := ((K.sc 1).moduleCat_pOpcycles_eq_zero_iff _).mp he
    have ex : ∃ c : K.X ((ComplexShape.down ℤ).prev 1),
        K.d ((ComplexShape.down ℤ).prev 1) 1 c = quotientChain ℤ P 1 (z-z') := ⟨c,hc⟩
    rwa [show (ComplexShape.down ℤ).prev 1 = 2 from
      (ComplexShape.down ℤ).prev_eq' (by decide)] at ex
  obtain ⟨c,hc⟩ := hb
  obtain ⟨d,hd⟩ := (ModuleCat.epi_iff_surjective ((projection (chainFunctor ℤ ℤ) P).f 2)).mp
    inferInstance ((ordinaryDegreeIso ℤ ℤ P 2).hom c)
  have heq : quotientChain ℤ P 2 d = c := by
    apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ P 2).hom).mp inferInstance
    rw [quotientChain_coordinates]; exact hd
  have hh : quotientChain ℤ P 1 (∂₁ P.space 1 d) = quotientChain ℤ P 1 (z-z') :=
    (quotientChain_boundary P 1 d).symm.trans ((congrArg (K.d 2 1) heq).trans hc)
  have hzero : quotientChain ℤ P 1 ((z-z') - (show C₁ P.space 1 from ∂₁ P.space 1 d)) = 0 := by
    unfold quotientChain at hh ⊢
    rw [map_sub,map_sub,← hh,sub_self]
  have e := vanish P f hf _ hzero
  have ed : ∂₁ P.space 0 (∂₁ P.space 1 d) = 0 := LinearMap.congr_fun (boundary_squared ℤ ℤ P.space 0) d
  simpa only [map_sub,ed,sub_zero,sub_eq_zero] using e
lemma generator_iff {V : Type u} [AddCommGroup V] [m : Module ℤ V] (v : V) :
    IsGenerator ℤ v ↔ Function.Bijective (fun r : ℤ => r • v) := by
  have he : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst m
  rfl


lemma Rep.generator_unique {P : Pair.{u}} {z : C₁ P.space 1} {g : relativeHomology ℤ ℤ P 1}
    (h : Rep P z g) (e : relativeHomology ℤ ℤ P 1 ≃ₗ[ℤ] ℤ)
    (f : P.space → ℤ) (hf : IsLocallyConstant (fun y : P.subspace => f y.val))
    (hv : value P.space f (∂₁ P.space 0 z) = 1) :
    IsGenerator ℤ g ∧ ∀ (a : relativeHomology ℤ ℤ P 1) (y : C₁ P.space 1),
      Rep P y a → value P.space f (∂₁ P.space 0 y) = 1 → a = g := by
  obtain ⟨u,hu⟩ := repExists P (e.symm 1)
  have he : e g • e.symm 1 = g := by
    apply e.injective
    simp
  have hu' := hu.scale (e g)
  rw [he] at hu'
  have hm := hu'.compare h f hf
  rw [map_zsmul,map_zsmul,hv,smul_eq_mul] at hm
  have sur : ∀ a, ∃ t : ℤ, t • g = a := by
    intro a
    refine ⟨e a * value P.space f (∂₁ P.space 0 u),e.injective ?_⟩
    rw [map_zsmul,smul_eq_mul,mul_assoc,mul_comm _ (e g),hm,mul_one]
  rw [generator_iff]
  refine ⟨⟨?_,sur⟩,?_⟩
  · intro r s hrs
    have hr := h.scale r
    change r • g = s • g at hrs
    rw [hrs] at hr
    simpa only [map_zsmul,hv,smul_eq_mul,mul_one] using hr.compare (h.scale s) f hf
  · intro a y hy hyv
    obtain ⟨t,rfl⟩ := sur a
    have ht := (h.scale t).compare hy f hf
    rw [map_zsmul,map_zsmul,hv,hyv,smul_eq_mul,mul_one] at ht
    rw [ht,one_smul]

lemma edgeCycle (D : Pair.{u}) (γ : C(unitInterval,D.space)) (a : ℤ)
    (h0 : γ 0 ∈ D.subspace) (h1 : γ 1 ∈ D.subspace) :
    ∃ g, Rep D (Finsupp.single (edge γ) a) g := by
  suffices h : (ordinary ℤ ℤ D).d 1 0
      (quotientChain ℤ D 1 (Finsupp.single (edge γ) a)) = 0 from
    ⟨_,repOfCycle D _ 0 (by simp) h⟩
  refine (quotientChain_boundary (R := ℤ) D 0 (Finsupp.single (edge γ) a)).trans ?_
  apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ D 0).hom).mp inferInstance
  rw [quotientChain_coordinates,map_zero,boundary_single,Fin.sum_univ_two,map_add,
    map_zsmul,map_zsmul]
  have hz (i : Fin 2) :
      (projection (chainFunctor ℤ ℤ) D).f 0 (Finsupp.single (face i (edge γ)) a) = 0 := by
    apply (projection_eq_zero_iff_support D 0 _).mpr
    intro s hs t
    have he : s = face i (edge γ) := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
    subst s
    have ht : t = .single 0 := Subsingleton.elim _ _
    subst t
    rw [simplexEquiv_face]
    fin_cases i
    · simpa [edge,faceInclusion_vertex] using h1
    · simpa [edge,faceInclusion_vertex] using h0
  rw [hz,hz]; simp

lemma Rep.unique {D : Pair.{u}} {y : C₁ D.space 1} {g g' : relativeHomology ℤ ℤ D 1}
    (h : Rep D y g) (h' : Rep D y g') : g = g' :=
  (ModuleCat.mono_iff_injective ((ordinary ℤ ℤ D).homologyι 1)).mp inferInstance
    (h.trans h'.symm)

lemma Rep.push {D E : Pair.{u}} {γ : C(unitInterval,D.space)} {a : ℤ}
    {g : relativeHomology ℤ ℤ D 1} (h : Rep D (Finsupp.single (edge γ) a) g)
    (f : D ⟶ E) (δ : C(unitInterval,E.space)) (he : ∀ t, f.map (γ t) = δ t) :
    Rep E (Finsupp.single (edge δ) a) ((H₁).map f g) := by
  have hm := h.map f
  rw [chainMap_single] at hm
  convert hm using 2
  apply (simplexEquiv E.space 1).injective
  rw [simplexEquiv_postcomp]
  ext t
  simp [edge,he]

local notation "Ch" => ModelChart 1 ModelKind.halfSpace
def coord (c : Ch W) (x : W) := (c x).val 0
def coeff (b : Bool) : ℤ := if b then 1 else -1

def Cross (c : Ch W) (x : W) (b : Bool) (γ : C(unitInterval,W)) (a : ℤ) : Prop :=
  (∀ t, γ t ∈ c.source) ∧
  ((coord c (γ 0) < coord c x ∧ coord c x < coord c (γ 1) ∧ a = coeff b) ∨
   (coord c (γ 1) < coord c x ∧ coord c x < coord c (γ 0) ∧ a = -coeff b))

def step (c : Ch W) (x : W) (b : Bool) (y : c.source) : ℤ :=
  if coord c x < coord c y.val then coeff b else 0

lemma contCoord (c : Ch W) (x : W) (hx : x ∈ c.source) : ContinuousAt (coord c) x :=
  (continuous_apply 0).continuousAt.comp
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hx))

lemma stepConst (c : Ch W) (x : c.source) (b : Bool) :
    IsLocallyConstant (fun y : (localPair c.source x).subspace => step c x.val b y.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  have h : coord c y.val.val ≠ coord c x.val := by
    intro e
    apply y.property
    apply Subtype.ext
    apply c.injOn y.val.property x.property
    apply Subtype.ext
    funext i
    exact Subsingleton.elim (0 : Fin 1) i ▸ e
  have ht : ContinuousAt (fun z : (localPair c.source x).subspace => coord c z.val.val) y :=
    (contCoord c _ y.val.property).comp (f := fun z : (localPair c.source x).subspace => z.val.val) (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  rcases lt_or_gt_of_ne h with hl|hl
  · filter_upwards [ht.eventually (gt_mem_nhds hl)] with z hz
    exact (ite_eq_right (not_lt.mpr (le_of_lt hz))).trans (ite_eq_right hl.not_gt).symm
  · filter_upwards [ht.eventually (lt_mem_nhds hl)] with z hz
    exact (ite_eq_left hz).trans (ite_eq_left hl).symm

lemma liftCross (c : Ch W) (x : c.source) (b : Bool) (γ : C(unitInterval,W)) (a : ℤ)
    (h : Cross c x.val b γ a) :
    let D := localPair c.source x
    ∃ (g : relativeHomology ℤ ℤ D 1) (z : C₁ D.space 1), Rep D z g ∧
      value D.space (step c x.val b) (∂₁ D.space 0 z) = 1 ∧
      Rep (localPair W x.val) (Finsupp.single (edge γ) a)
        ((H₁).map (openLocalInclusion c.source x) g) := by
  intro D
  let δ : C(unitInterval,c.source) := ⟨fun t => ⟨γ t,h.1 t⟩,γ.continuous.subtype_mk _⟩
  have hn (t : unitInterval) (ht : coord c (γ t) ≠ coord c x.val) : δ t ∈ D.subspace :=
    fun he => ht (congrArg (fun y : c.source => coord c y.val) he)
  obtain ⟨g,hg⟩ := edgeCycle D δ a (hn 0 (by rcases h.2 with h|h
                                             · exact h.1.ne
                                             · exact h.2.1.ne'))
    (hn 1 (by rcases h.2 with h|h
              · exact h.2.1.ne'
              · exact h.1.ne))
  refine ⟨g,_,hg,?_,hg.push (openLocalInclusion c.source x) γ (fun _ => rfl)⟩
  rw [value_edge]
  simp [edge]
  change (if coord c x.val < coord c (γ 1) then coeff b else 0) * a -
    (if coord c x.val < coord c (γ 0) then coeff b else 0) * a = 1
  rcases h.2 with ⟨hl,hr,rfl⟩|⟨hl,hr,rfl⟩ <;>
    cases b <;> simp [hr,hl.not_gt,coeff]

def Fits (c : Ch W) (x : W) (b : Bool) (g : relativeHomology ℤ ℤ (localPair W x) 1) : Prop :=
  ∀ γ a, Cross c x b γ a → Rep (localPair W x) (Finsupp.single (edge γ) a) g

lemma chartGen [T2Space W] (c : Ch W) (x : c.source) (b : Bool)
    (e : relativeHomology ℤ ℤ (localPair W x.val) 1 ≃ₗ[ℤ] ℤ)
    (γ : C(unitInterval,W)) (a : ℤ) (h : Cross c x.val b γ a) :
    ∃ g, IsGenerator ℤ g ∧ Fits c x.val b g := by
  let f := (H₁).map (openLocalInclusion c.source x)
  let : IsIso f := P202.LocalOrientation.openLocalInclusion_isIso ℤ _ c.open_source x 1
  let i := (asIso f).toLinearEquiv
  obtain ⟨g,z,hg,hv,_⟩ := liftCross c x b γ a h
  obtain ⟨gen,uniq⟩ := hg.generator_unique (i.trans e) _ (stepConst c x b) hv
  refine ⟨i g,(P202.LocalOrientation.generator_map_iff ℤ i g).mpr gen,?_⟩
  intro δ k hd
  obtain ⟨u,y,hu,hv,hr⟩ := liftCross c x b δ k hd
  rw [uniq u y hu hv] at hr
  exact hr

lemma shortPath (c : Ch W) (x : W) (hx : x ∈ c.source) (hp : 0 < coord c x)
    {U : Set W} (hu : U ∈ 𝓝 x) :
    ∃ γ : C(unitInterval,W), (∀ t, γ t ∈ U) ∧
      coord c (γ 0) < coord c x ∧ coord c x < coord c (γ 1) := by
  let r := coord c x
  let j : ℝ → ModelSpace 1 .halfSpace := fun t => ⟨fun _ => max t 0, show (0 : ℝ) ≤ max t 0 from le_max_right _ _⟩
  have hj : Continuous j := (continuous_pi fun _ => continuous_id.max continuous_const).subtype_mk _
  have ej : j r = c x := by
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    exact max_eq_left hp.le
  have hm : j r ∈ c.target := ej.symm ▸ c.map_source hx
  have he : c.symm (j r) = x := by rw [ej,c.left_inv hx]
  have hn : ∀ᶠ t in 𝓝 r, 0 < t ∧ j t ∈ c.target ∧ c.symm (j t) ∈ U := by
    have hu1 : U ∈ 𝓝 (c.symm (j r)) := he.symm ▸ hu
    filter_upwards [lt_mem_nhds hp, hj.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hm),
      ((c.symm.continuousAt hm).comp hj.continuousAt).preimage_mem_nhds hu1] with t a b d
    exact ⟨a,b,d⟩
  obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  rw [Real.closedBall_eq_Icc] at hs
  let l := r - ε
  let u := r + ε
  have hl : l < r := sub_lt_self _ hε
  have hu' : r < u := lt_add_of_pos_right _ hε
  let p := Path.segment l u
  have hi (t : unitInterval) : p t ∈ Set.Icc l u := by
    rw [← segment_eq_Icc (hl.trans hu').le,← Path.range_segment]
    exact ⟨t,rfl⟩
  have ht (t : unitInterval) := hs (hi t)
  have hc : Continuous (fun t => c.symm (j (p t))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (c.symm.continuousAt (ht t).2.1).comp (f := j ∘ p) (hj.comp p.continuous).continuousAt
  refine ⟨⟨_,hc⟩,fun t => (ht t).2.2,?_⟩
  have eq (t : unitInterval) : coord c (c.symm (j (p t))) = p t := by
    unfold coord
    rw [c.right_inv (ht t).2.1]
    exact max_eq_left (ht t).1.le
  change coord c (c.symm (j (p 0))) < r ∧ r < coord c (c.symm (j (p 1)))
  rw [eq,eq,p.source,p.target]
  exact ⟨hl,hu'⟩

lemma scalarDet (L : Euclidean 1 →ₗ[ℝ] Euclidean 1) :
    LinearMap.det L = L (fun _ => 1) 0 := by
  have he : L = L (fun _ => 1) 0 • (LinearMap.id : Euclidean 1 →ₗ[ℝ] Euclidean 1) := by
    apply LinearMap.ext
    intro x
    funext i
    have hx : x 0 • (fun _ : Fin 1 => (1 : ℝ)) = x := by
      funext j
      simp [Subsingleton.elim j 0]
    have e := congrArg (fun y => y 0) (L.map_smul (x 0) (fun _ => 1))
    rw [hx] at e
    rw [Subsingleton.elim i 0]
    simpa [mul_comm] using e
  conv_lhs => rw [he,LinearMap.det_smul]
  simp [Euclidean,ModelData.Euclidean]

variable {P : JointTopology.Manifold 1 .halfSpace W}
lemma transition (s : SignedCharts P) (c d : Ch W)
    (hc : c ∈ P.smoothStructure.val) (hd : d ∈ P.smoothStructure.val)
    (x : W) (hx : x ∈ c.source) (hy : x ∈ d.source) :
    ∃ (f : ℝ → ℝ) (v : ℝ), HasDerivAt f v (coord c x) ∧ v ≠ 0 ∧
      signValue (s.sign d hd ⟨x,hy⟩) = signValue (s.sign c hc ⟨x,hx⟩) * SignType.sign v ∧
      ∀ᶠ y in 𝓝 x, f (coord c y) = coord d y := by
  let p : ↥(c.source ∩ d.source) := ⟨x,hx,hy⟩
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists P
  have nz : transitionDeterminant K c d hc hd p ≠ 0 := by
    unfold transitionDeterminant
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hm : c x ∈ (c.symm.trans d).source :=
    ⟨c.map_source hx, by simpa [c.left_inv hx] using hy⟩
  obtain ⟨U,hU,hu,F,hF,agree⟩ := (P.smoothStructure.property.1.2 c hc d hd).1 _ hm
  have eq : (fun q => F (c q).val) =ᶠ[𝓝 x] (fun q => (d q).val) := by
    have ht := c.continuousAt hx
    filter_upwards [c.open_source.mem_nhds hx,
      ht.preimage_mem_nhds ((c.symm.trans d).open_source.mem_nhds hm),
      ht.preimage_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU.mem_nhds hu))] with y hys hyt hyU
    exact (agree (c y) hyt hyU).trans (by simp [c.left_inv hys])
  have hj := DetOrientation.transition_jacobian P K c d hc hd p U F hU hu hF eq
  rw [hj] at nz
  let j : ℝ → Euclidean 1 := fun t _ => t
  have ej (y : W) : j (coord c y) = (c y).val := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have dj : HasDerivAt j (fun _ => 1) (coord c x) :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id' _
  have df := ((hF.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun t => F (j t) 0, (fderiv ℝ F (c x).val).toLinearMap.det,?_,nz,?_,?_⟩
  · rw [scalarDet]
    rw [← ej x] at df
    have hs := hasDerivAt_pi.mp (df.comp_hasDerivAt _ dj) 0
    rw [ej] at hs
    exact hs
  · have hs := s.compatible K c d hc hd p
    rw [hj] at hs
    exact hs
  · filter_upwards [eq] with y h
    rw [ej]
    exact congrFun h 0

lemma commonCross (s : SignedCharts P) (c d : Ch W)
    (hc : c ∈ P.smoothStructure.val) (hd : d ∈ P.smoothStructure.val)
    (x : W) (hx : x ∈ c.source) (hy : x ∈ d.source) (hp : 0 < coord c x) :
    ∃ γ a, Cross c x (s.sign c hc ⟨x,hx⟩) γ a ∧ Cross d x (s.sign d hd ⟨x,hy⟩) γ a := by
  obtain ⟨f,v,hf,hv,hsg,he⟩ := transition s c d hc hd x hx hy
  have aux (T : Set ℝ) (ht : T ∈ 𝓝 v) :
      ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ y ∈ d.source ∧
        (coord c y ≠ coord c x → (coord d y - coord d x) / (coord c y - coord c x) ∈ T) := by
    have hs := eventually_nhdsWithin_iff.mp (hf.tendsto_slope.eventually ht)
    filter_upwards [c.open_source.mem_nhds hx,d.open_source.mem_nhds hy,he,
      (contCoord c x hx).eventually hs] with y h1 h2 e h
    refine ⟨h1,h2,fun hn => ?_⟩
    have hu := h hn
    rwa [slope_def_field,e,he.self_of_nhds] at hu
  rcases lt_or_gt_of_ne hv with hn|hn
  · obtain ⟨γ,hγ,hl,hr⟩ := shortPath c x hx hp (aux (Set.Iio 0) (Iio_mem_nhds hn))
    refine ⟨γ,_,⟨fun t => (hγ t).1,Or.inl ⟨hl,hr,rfl⟩⟩,fun t => (hγ t).2.1,Or.inr ⟨?_,?_,?_⟩⟩
    · exact sub_neg.mp ((div_neg_iff.mp ((hγ 1).2.2 hr.ne')).resolve_left
        (fun h => hr.not_gt (sub_neg.mp h.2))).1
    · exact sub_pos.mp ((div_neg_iff.mp ((hγ 0).2.2 hl.ne)).resolve_right
        (fun h => hl.not_gt (sub_pos.mp h.2))).1
    · generalize s.sign c hc ⟨x,hx⟩ = b at *
      generalize s.sign d hd ⟨x,hy⟩ = a at *
      cases a <;> cases b <;> simp [signValue,coeff,sign_neg hn] at hsg ⊢ <;> linarith
  · obtain ⟨γ,hγ,hl,hr⟩ := shortPath c x hx hp (aux (Set.Ioi 0) (Ioi_mem_nhds hn))
    refine ⟨γ,_,⟨fun t => (hγ t).1,Or.inl ⟨hl,hr,rfl⟩⟩,fun t => (hγ t).2.1,Or.inl ⟨?_,?_,?_⟩⟩
    · exact sub_neg.mp ((div_pos_iff.mp ((hγ 0).2.2 hl.ne)).resolve_left
        (fun h => hl.not_gt (sub_pos.mp h.2))).1
    · exact sub_pos.mp ((div_pos_iff.mp ((hγ 1).2.2 hr.ne')).resolve_right
        (fun h => hr.not_gt (sub_neg.mp h.2))).1
    · generalize s.sign c hc ⟨x,hx⟩ = b at *
      generalize s.sign d hd ⟨x,hy⟩ = a at *
      cases a <;> cases b <;> simp [signValue,coeff,sign_pos hn] at hsg ⊢ <;> linarith

local notation "Bdy" => JointTopology.boundary

lemma posCoord (c : Ch W) (hc : c ∈ P.smoothStructure.val)
    (x : Interior (Bdy P)) (hx : x.val ∈ c.source) : 0 < coord c x.val := by
  have hn : 0 ≤ coord c x.val := (c x.val).property
  exact hn.lt_of_ne fun h => x.property ⟨c,hc,hx,h.symm⟩

def AllCharts (s : SignedCharts P) (x : Interior (Bdy P))
    (g : LocalGroup ℤ (Interior (Bdy P)) x 1) : Prop :=
  ∀ c (hc : c ∈ P.smoothStructure.val) (hx : x.val ∈ c.source),
    Fits c x.val (s.sign c hc ⟨x.val,hx⟩) ((H₁).map (interiorLocalInclusion (Bdy P) x) g)

lemma atPoint (s : SignedCharts P)
    (A : P202Specs.LocalOrientation.Manifold 1 (Interior (Bdy P))) (x : Interior (Bdy P)) :
    ∃ g, IsGenerator ℤ g ∧ AllCharts s x g := by
  let : T2Space W := P.topologicalManifold.hausdorff
  obtain ⟨c,hc,hx⟩ := P.smoothStructure.property.1.1 x.val
  have hp := posCoord c hc x hx
  obtain ⟨γ,hγ,hl,hr⟩ := shortPath c x.val hx hp (c.open_source.mem_nhds hx)
  let f := (H₁).map (interiorLocalInclusion (Bdy P) x)
  let : IsIso f := interiorLocalInclusion_isIso ℤ _ (BoundaryClass.geometry 1 W P).1 x 1
  let i := (asIso f).toLinearEquiv
  obtain ⟨e⟩ := (P202.LocalOrientation.localHomology ℤ 1 _ A x 1).1 rfl
  let E := i.symm.trans e
  obtain ⟨g,hg,ag⟩ := chartGen c ⟨x.val,hx⟩ (s.sign c hc ⟨x.val,hx⟩) E γ _
    ⟨hγ,Or.inl ⟨hl,hr,rfl⟩⟩
  refine ⟨i.symm g,(P202.LocalOrientation.generator_map_iff ℤ i.symm g).mpr hg,?_⟩
  intro d hd hy
  change Fits _ _ _ (i (i.symm g))
  rw [i.apply_symm_apply]
  obtain ⟨δ,a,hc',hd'⟩ := commonCross s c d hc hd x.val hx hy hp
  obtain ⟨k,_,ak⟩ := chartGen d ⟨x.val,hy⟩ _ E δ a hd'
  rw [(ag δ a hc').unique (ak δ a hd')]
  exact ak

lemma assemble (s : SignedCharts P)
    (A : P202Specs.LocalOrientation.Manifold 1 (Interior (Bdy P)))
    (o : LocalChoice ℤ 1 (Interior (Bdy P))) (hg : ∀ x, IsGenerator ℤ (o x))
    (ho : ∀ x, AllCharts s x (o x)) : IsOrientation ℤ A o := by
  let : T2Space W := P.topologicalManifold.hausdorff
  refine ⟨hg,?_⟩
  intro x
  obtain ⟨c,hc,hx⟩ := P.smoothStructure.property.1.1 x.val
  have hB := (BoundaryClass.geometry 1 W P).1
  obtain ⟨γ,hγ,hl,hr⟩ := shortPath c x.val hx (posCoord c hc x hx)
    (inter_mem (c.open_source.mem_nhds hx) (hB.isOpen_compl.mem_nhds x.property))
  let δ : C(unitInterval,Interior (Bdy P)) :=
    ⟨fun t => ⟨γ t,(hγ t).2⟩,γ.continuous.subtype_mk _⟩
  let b := s.sign c hc ⟨x.val,hx⟩
  obtain ⟨V,hV,hsub⟩ := (mem_nhds_subtype c.source ⟨x.val,hx⟩
    {t | s.sign c hc t = b}).mp ((s.locallyConstant c hc).eventually_eq ⟨x.val,hx⟩)
  let U : Set (Interior (Bdy P)) := {y | y.val ∈ c.source ∧ y.val ∈ V ∧
    coord c (γ 0) < coord c y.val ∧ coord c y.val < coord c (γ 1)}
  have hu : U ∈ 𝓝 x := by
    have ht : ContinuousAt (fun y : Interior (Bdy P) => coord c y.val) x :=
      (contCoord c x.val hx).comp continuous_subtype_val.continuousAt
    exact inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx))
      (inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
        (inter_mem (ht.eventually (lt_mem_nhds hl)) (ht.eventually (gt_mem_nhds hr))))
  obtain ⟨O,hOU,hO,hxO⟩ := mem_nhds_iff.mp hu
  obtain ⟨D,hD,hd⟩ := P202.LocalOrientation.coordinateBall_basis A x hO hxO
  have hs := hd.trans hOU
  have h0 : δ 0 ∉ D.closed := fun h => (lt_irrefl _ (hs h).2.2.1)
  have h1 : δ 1 ∉ D.closed := fun h => (lt_irrefl _ (hs h).2.2.2)
  obtain ⟨g,rep⟩ := edgeCycle (supportedPair _ D.closed) δ (coeff b) h0 h1
  have he (y : Interior (Bdy P)) (hy : y ∈ D.interior) :
      restrictPoint ℤ (D.interior_subset_closed hy) 1 g = o y := by
    have h := D.interior_subset_closed hy
    obtain ⟨hyc,hyV,hyl,hyr⟩ := hs h
    have es : s.sign c hc ⟨y.val,hyc⟩ = b := hsub (a := ⟨y.val,hyc⟩) hyV
    have hr' := ho y c hc hyc
    rw [es] at hr'
    have hrep := hr' γ (coeff b) ⟨fun t => (hγ t).1,Or.inl ⟨hyl,hyr,rfl⟩⟩
    let f := (H₁).map (interiorLocalInclusion (Bdy P) y)
    let : IsIso f := interiorLocalInclusion_isIso ℤ _ hB y 1
    apply (ModuleCat.mono_iff_injective f).mp inferInstance
    exact ((rep.push (pointMap h) δ (fun _ => rfl)).push
      (interiorLocalInclusion (Bdy P) y) γ (fun _ => rfl)).unique hrep
  refine ⟨D,hD,g,?_,he⟩
  let e := LinearEquiv.ofBijective (restrictPoint ℤ (D.interior_subset_closed hD) 1)
    ((P202.LocalOrientation.ballRestriction ℤ 1 _ A D).2 x hD)
  apply (P202.LocalOrientation.generator_map_iff ℤ e g).mp
  change IsGenerator ℤ (restrictPoint ℤ (D.interior_subset_closed hD) 1 g)
  rw [he x hD]
  exact hg x

theorem orientation : orientationType.{u} := by
  intro W _ P z A
  obtain ⟨s,hs,_⟩ := (DetOrientation.signed_charts P z.val).mp z.property
  choose o hg ho using atPoint s A
  refine ⟨s,hs,⟨o,assemble s A o hg ho⟩,?_⟩
  intro c hc x hx γ hγ hl hr
  exact ho x c hc hx γ _ ⟨hγ,Or.inl ⟨hl,hr,rfl⟩⟩

end JointTopology.IntervalOrientation
