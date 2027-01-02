import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluingFixed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TensorForms

noncomputable section
namespace IndexGeometry.TOP05.RealGluing
open RealSpec RealGluingSpec Filter Topology Set
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X]
  {V W : PlaneBundle ℝ X} {E F : RealBundle (fixed X)}

namespace Forms
set_option maxHeartbeats 800000

def coord (a : Form V E) (x : X) : V.Fiber x ≃ₗ[ℝ] invariant E x :=
  LinearEquiv.ofBijective
    ((a.j x).codRestrict (invariant E x) (fun v => (a.fixed_iff x _).mpr ⟨v,rfl⟩))
    ⟨by
      intro v w h
      have e : a.j x v = a.j x w := congrArg Subtype.val h
      have hpair : (v,(0 : V.Fiber x)) = (w,0) := (a.decomp x).1 (by simp only [e])
      exact congrArg Prod.fst hpair,
    by
      intro v
      obtain ⟨w,hw⟩ := (a.fixed_iff x v.val).mp v.property
      exact ⟨w,Subtype.ext hw⟩⟩

lemma back (a : Form V E) (x : X) (v : invariant E x) :
    a.j x ((coord a x).symm v) = v.val :=
  congrArg Subtype.val ((coord a x).apply_symm_apply v)

lemma dimension (a : Form V E) (x : X) : V.rank x = Module.finrank ℂ (E.F x) :=
  (V.dimension _).symm.trans
    (((VectorBundle.continuousLinearEquivAt ℝ (V.part (V.rank x)).F
      (V.part (V.rank x)).E ⟨x,rfl⟩).symm.toLinearEquiv.trans
        (coord a x)).finrank_eq.trans (invariant_rank E x))

def restrictLin (a : Form V E) (b : Form W F) (g : Iso E F) (x : X) :
    V.Fiber x →ₗ[ℝ] W.Fiber x :=
  (coord b x).symm.toLinearMap.comp
    ((((g.e x).toLinearMap.restrictScalars ℝ).comp (a.j x)).codRestrict
      (invariant F x) (by
        intro v
        change tau F x (g.e x (a.j x v)) = g.e x (a.j x v)
        have h : g.e x (tau E x (a.j x v)) = tau F x (g.e x (a.j x v)) :=
          g.intertwine x _
        rw [← h,show tau E x (a.j x v) = a.j x v from (coord a x v).property]))

lemma restrict_eq (a : Form V E) (b : Form W F) (g : Iso E F) (x : X) (v : V.Fiber x) :
    b.j x (restrictLin a b g x v) = g.e x (a.j x v) :=
  back b x ⟨_, (b.fixed_iff x _).mpr ⟨restrictLin a b g x v, by
    exact congrArg Subtype.val ((coord b x).apply_symm_apply _)⟩⟩

def restrictHom (a : Form V E) (b : Form W F) (g : Iso E F) : V.Hom W where
  linear := restrictLin a b g
  continuous := by
    let f : C(V.Total,X) := ⟨V.proj,Transport.proj_cont V⟩
    apply (b.topology f (fun p => restrictLin a b g (f p) (V.vector p))).mpr
    intro j p hp
    simp_rw [restrict_eq]
    let i := f p
    have hi : f p ∈ E.U i := E.mem _
    have hv := ((a.topology f V.vector).mp (Transport.taut V) i).continuousAt
      (((E.isOpen i).preimage f.continuous).mem_nhds hi)
    have h := evalAt (D := E.F i) (H := F.F j)
      (fun q => (F.get j (f q)).comp ((g.e (f q)).toLinearMap.comp (E.put i (f q))))
      (fun v => ((g.continuous i j v).continuousAt
        (((E.isOpen i).inter (F.isOpen j)).mem_nhds ⟨hi,hp⟩)).comp f.continuous.continuousAt) hv
    apply ContinuousAt.continuousWithinAt
    apply h.congr
    filter_upwards [((E.isOpen i).preimage f.continuous).mem_nhds hi] with q hq
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,E.right i (f q) hq _]

def restrictIso (a : Form V E) (b : Form W F) (g : Iso E F) : V.Iso W where
  hom := restrictHom a b g
  inv := restrictHom b a (isoSymm g)
  left x v := by
    apply (coord a x).injective
    apply Subtype.ext
    change a.j x (restrictLin b a (isoSymm g) x (restrictLin a b g x v)) = a.j x v
    rw [restrict_eq,restrict_eq]
    exact (g.e x).symm_apply_apply _
  right x v := by
    apply (coord b x).injective
    apply Subtype.ext
    change b.j x (restrictLin a b g x (restrictLin b a (isoSymm g) x v)) = b.j x v
    rw [restrict_eq,restrict_eq]
    exact (g.e x).apply_symm_apply _

def transport (a : Form V E) (b : Form W F) (g : V.Iso W) (x : X) :
    invariant E x ≃ₗ[ℝ] invariant F x :=
  (coord a x).symm.trans ((show V.Fiber x ≃ₗ[ℝ] W.Fiber x from
    { g.hom.linear x with invFun := g.inv.linear x, left_inv := g.left x, right_inv := g.right x }).trans (coord b x))

def extendR (x : X) (l : invariant E x ≃ₗ[ℝ] invariant F x) :
    E.F x ≃ₗ[ℝ] F.F x :=
  (decompose E x).symm.trans ((l.prodCongr l).trans (decompose F x))

lemma extend_apply (x : X) (l : invariant E x ≃ₗ[ℝ] invariant F x)
    (v w : invariant E x) :
    extendR x l (v.val + Complex.I • w.val) = (l v).val + Complex.I • (l w).val := by
  change decompose F x ((l.prodCongr l) ((decompose E x).symm (decompose E x (v,w)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma extend_I (x : X) (l : invariant E x ≃ₗ[ℝ] invariant F x) (z : E.F x) :
    extendR x l (Complex.I • z) = Complex.I • extendR x l z := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (decompose E x).surjective z
  change extendR x l (Complex.I • (v.val + Complex.I • w.val)) =
    Complex.I • extendR x l (v.val + Complex.I • w.val)
  rw [extend_apply,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,add_comm,
    ← Submodule.coe_neg,extend_apply,map_neg,Submodule.coe_neg,smul_add,smul_smul,
    Complex.I_mul_I,neg_one_smul,add_comm]

def extendC (x : X) (l : invariant E x ≃ₗ[ℝ] invariant F x) :
    E.F x →ₗ[ℂ] F.F x where
  toFun := extendR x l
  map_add' := map_add _
  map_smul' c z := by
    change extendR x l (c • z) = c • extendR x l z
    nth_rw 1 [← Complex.re_add_im c]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,
      extend_I,← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,Complex.re_add_im]

lemma extend_tau (x : X) (l : invariant E x ≃ₗ[ℝ] invariant F x) (z : E.F x) :
    extendC x l (tau E x z) = tau F x (extendC x l z) := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (decompose E x).surjective z
  have aux {D : RealBundle (fixed X)} (v w : invariant D x) :
      tau D x (v.val + Complex.I • w.val) = v.val + Complex.I • (-w).val := by
    rw [map_add,map_smulₛₗ,Complex.conj_I,show tau D x v.val = v.val from v.property,
      show tau D x w.val = w.val from w.property,Submodule.coe_neg,neg_smul,smul_neg]
  change extendR x l (tau E x (v.val + Complex.I • w.val)) =
    tau F x (extendR x l (v.val + Complex.I • w.val))
  rw [aux,extend_apply,extend_apply,map_neg,aux]

lemma transport_cont (a : Form V E) (b : Form W F) (g : V.Iso W)
    (i j : X) (v : E.F i) :
    ContinuousOn (fun x => F.get j x (transport a b g x (realPart E x (E.put i x v))).val)
      (E.U i ∩ F.U j) := by
  let f : C(↥(E.U i),X) := ⟨Subtype.val,continuous_subtype_val⟩
  let w := fun x : ↥(E.U i) => (coord a (f x)).symm (realPart E (f x) (E.put i (f x) v))
  have cw : Continuous (fun x => V.point (f x) (w x)) := by
    apply (a.topology f w).mpr
    intro k
    simp only [w,back]
    exact (realPart_cont E i k v).comp f.continuous.continuousOn (fun x hx => ⟨x.property,hx⟩)
  have ct := (b.topology f (fun x => g.hom.linear (f x) (w x))).mp
    (Transport.hom_cont g.hom f w cw) j
  rw [continuousOn_iff_continuous_domRestrict]
  exact ct.comp_continuous (show Continuous (fun y : ↥(E.U i ∩ F.U j) =>
    (⟨y.val,y.property.1⟩ : ↥(E.U i))) from continuous_subtype_val.subtype_mk _)
    (fun y => y.property.2)

def extendMorph (a : Form V E) (b : Form W F) (g : V.Iso W) : Morph E F where
  m x := extendC x (transport a b g x)
  real x v := extend_tau x _ v
  cont i j v := by
    refine ((transport_cont a b g i j v).add
      ((continuousOn_const (c := Complex.I)).smul (transport_cont a b g i j (-Complex.I • v)))).congr ?_
    intro x _
    change F.get j x ((_ : invariant F x).val + Complex.I • (_ : invariant F x).val) = _
    simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul]
    rfl

lemma iso_iff (a : Form V E) (b : Form W F) :
    Nonempty (V.Iso W) ↔ Nonempty (Iso E F) := by
  constructor
  · rintro ⟨g⟩
    exact ⟨isoOfBijective (extendMorph a b g)
      (fun x => (extendR x (transport a b g x)).bijective)⟩
  · exact Nonempty.map (restrictIso a b)

def zeroIso (V W : PlaneBundle ℝ X) (hv : ∀ x, V.rank x = 0) (hw : ∀ x, W.rank x = 0) :
    V.Iso W := by
  have sub (D : PlaneBundle ℝ X) (h : ∀ x, D.rank x = 0) (x : X) : Subsingleton (D.Fiber x) := by
    let e := VectorBundle.continuousLinearEquivAt ℝ (D.part (D.rank x)).F
      (D.part (D.rank x)).E ⟨x,rfl⟩
    have : Subsingleton (D.part (D.rank x)).F :=
      Module.finrank_zero_iff.mp ((D.dimension _).trans (h x))
    exact e.injective.subsingleton
  have z (D : PlaneBundle ℝ X) : Continuous (fun x => D.point x 0) := by
    apply Transport.local_rank D.rank
    intro n
    apply (Transport.level_cont D n id (fun _ => 0)).mpr
    simp only [map_zero]
    exact Bundle.Trivialization.continuous_zeroSection ℝ
  exact ⟨⟨fun _ => 0,(z W).comp (Transport.proj_cont V)⟩,
    ⟨fun _ => 0,(z V).comp (Transport.proj_cont W)⟩,
    fun x _ => (sub V hv x).elim _ _,fun x _ => (sub W hw x).elim _ _⟩

lemma comparison [T2Space X] [CompactSpace X]
    (r : ∀ E : RealBundle (fixed X), ∃ V, Nonempty (Form V E))
    (c : ∀ V : PlaneBundle ℝ X, ∃ E, Nonempty (Form V E))
    (s : ∀ {V W : PlaneBundle ℝ X} {E F : RealBundle (fixed X)},
      Form V E → Form W F → Nonempty (Form (V.sum W) (directSum E F))) :
    ∃ h : BundleKSpec.KO0 X ≃+ KR0 (fixed X),
      (∀ V E, Form V E → h (BundleKSpec.ofBundle V) = ofBundle _ E) ∧
      (∀ x z, rankAt _ x (h z) = BundleKSpec.rankAt ℝ x z) := by
  classical
  choose R hr using r
  choose C hc using c
  let A := fun V => (hc V).some
  let B := fun E => (hr E).some
  let f := fun V => ofBundle _ (C V)
  have hi {V W} (i : PlaneBundle.Iso V W) : f V = f W :=
    of_iso (((iso_iff (A V) (A W)).mp ⟨i⟩).some)
  have refl (V : PlaneBundle ℝ X) : V.Iso V :=
    restrictIso (A V) (A V) (isoRefl _)
  have hf {V E} (a : Form V E) : f V = ofBundle _ E :=
    of_iso (((iso_iff (A V) a).mp ⟨refl V⟩).some)
  have hs (V W) : f (PlaneBundle.sum V W) = f V + f W :=
    (hf (s (A V) (A W)).some).trans (of_sum _ _)
  let Z := PlaneBundle.trivial ℝ X 0
  have hz : f Z = 0 := by
    have h := hi (zeroIso (Z.sum Z) Z (fun x => (BundleKSpec.rank_sum Z Z x).trans rfl)
      (fun _ => rfl))
    rw [hs] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  obtain ⟨l,hl,_⟩ := BundleK.universal f hi hs hz
  let k := fun E => BundleKSpec.ofBundle (R E)
  have hk {V E} (a : Form V E) : k E = BundleKSpec.ofBundle V :=
    BundleK.ofBundle_iso (restrictIso (B E) a (isoRefl _))
  have ki {E F} (i : Iso E F) : k E = k F :=
    BundleK.ofBundle_iso (restrictIso (B E) (B F) i)
  have ks (E F) : k (directSum E F) = k E + k F :=
    (hk (s (B E) (B F)).some).trans (BundleK.ofBundle_sum _ _)
  let m := liftKR k ki ks
  have hm (E) : m (ofBundle _ E) = k E := liftKR_of k ki ks E
  have ml (V) : m (l (BundleKSpec.ofBundle V)) = BundleKSpec.ofBundle V := by
    rw [hl, hf (A V),hm,hk (A V)]
  have lm (E) : l (m (ofBundle _ E)) = ofBundle _ E := by
    rw [hm,hk (B E),hl,hf (B E)]
  refine ⟨{ l with invFun := m, left_inv := ?_, right_inv := ?_ },
    fun V E a => (hl V).trans (hf a),?_⟩
  · intro z
    obtain ⟨V,W,rfl⟩ := BundleK.exists_difference z
    change m (l (_ - _)) = _
    rw [map_sub,map_sub,ml,ml]
  · intro z
    obtain ⟨E,n,rfl⟩ := normal z
    change l (m (_ - _)) = _
    rw [map_sub,map_sub,lm,lm]
  · intro x z
    have h (V) : rankAt _ x (l (BundleKSpec.ofBundle V)) =
        BundleKSpec.rankAt ℝ x (BundleKSpec.ofBundle V) := by
      rw [hl,hf (A V),rank_of,← dimension (A V)]
      change (V.rank x : ℤ) = V.rank x - ((0 : ℕ) : ℤ)
      simp
    obtain ⟨V,W,rfl⟩ := BundleK.exists_difference z
    change rankAt _ x (l (_ - _)) = _
    rw [map_sub,map_sub,map_sub,h,h]

open PlaneBundle PlaneBundle.Assembly JointTopology Bundle Transport
open scoped Bundle
variable {T : Type u} [TopologicalSpace T]

def pair (V W : PlaneBundle ℝ X) (x : X) : (V.Fiber x × W.Fiber x) ≃ₗ[ℝ] (V.sum W).Fiber x :=
  (fiberEquiv (V.rank.prodMk W.rank) (fun j => (jointLeft V W j).sum (jointRight V W j)) x).toLinearEquiv

lemma pair_cont (V W : PlaneBundle ℝ X) (x : C(T,X)) (v : ∀ t, V.Fiber (x t))
    (w : ∀ t, W.Fiber (x t)) :
    Continuous (fun t => (V.sum W).point (x t) (pair V W (x t) (v t,w t))) ↔
      Continuous (fun t => V.point (x t) (v t)) ∧ Continuous (fun t => W.point (x t) (w t)) := by
  let f := V.rank.prodMk W.rank
  let r := f.comp x
  let D := fun j => (jointLeft V W j).sum (jointRight V W j)
  have loc {A : Type u} [TopologicalSpace A] (g : T → A) :
      Continuous g ↔ ∀ i, Continuous (fun t : Level r i => g t.val) :=
    ⟨fun h _ => h.comp continuous_subtype_val,BundleGroup.discreteLocal r g⟩
  rw [loc,loc (fun t => V.point (x t) (v t)),loc (fun t => W.point (x t) (w t)),← forall_and]
  refine forall_congr' fun i => ?_
  let y : Level r i → Level f i := fun t => ⟨x t.val,t.property⟩
  have cy : Continuous y := (x.continuous.comp continuous_subtype_val).subtype_mk _
  let l : Level f i → Level V.rank i.1 := fun q => ⟨q.val,congrArg Prod.fst q.property⟩
  let k : Level f i → Level W.rank i.2 := fun q => ⟨q.val,congrArg Prod.snd q.property⟩
  let p (q : Level f i) (a : V.Fiber q.val) (b : W.Fiber q.val) : (D i).Total :=
    ⟨q,(atLevel V _ (l q) a,atLevel W _ (k q) b)⟩
  have eq (q : Level f i) (a : V.Fiber q.val) (b : W.Fiber q.val) :
      (V.sum W).point q.val (pair V W q.val (a,b)) =
        ⟨(D i).rank,pack f D i (p q a b)⟩ := by
    obtain ⟨q,h⟩ := q
    subst i
    rfl
  let u := fun t : Level r i => p (y t) (v t.val) (w t.val)
  have e : (fun t : Level r i => (V.sum W).point (x t.val)
      (pair V W (x t.val) (v t.val,w t.val))) =
      fun t => Sigma.mk (β := fun j => ((V.sum W).part j).Total) (D i).rank
        (pack f D i (u t)) := funext fun t => eq (y t) _ _
  rw [e]
  refine ((Topology.IsEmbedding.sigmaMk («σ» := fun j => ((V.sum W).part j).Total)
    (i := (D i).rank)).isInducing.continuous_iff (f := fun t => pack f D i (u t))).symm.trans
    ((pack_iff f D i u cy).trans ?_)
  refine (FiberBundle.Prod.isInducing_diag (jointLeft V W i).F (jointLeft V W i).E
    (jointRight V W i).F (jointRight V W i).E).continuous_iff.trans ?_
  rw [continuous_prodMk]
  have factor (A : PlaneBundle ℝ X) (n : ℕ) (g : Level f i → Level A.rank n)
      (b : ∀ t : Level r i, A.Fiber (g (y t)).val) :
      Continuous (fun t => (⟨y t,atLevel A n (g (y t)) (b t)⟩ :
        TotalSpace (A.part n).F (g *ᵖ (A.part n).E))) ↔
      Continuous (fun t => A.point (g (y t)).val (b t)) := by
    refine Iff.trans ?_ (level_cont A n (g ∘ y) b).symm
    exact ⟨fun h => (Pullback.continuous_lift (A.part n).F (A.part n).E g).comp h,
      fun h => (inducing_pullbackTotalSpaceEmbedding (A.part n).F (A.part n).E g
        ).continuous_iff.mpr (cy.prodMk h)⟩
  exact and_congr (factor V _ l (fun t => v t.val)) (factor W _ k (fun t => w t.val))

def combine (a : Form V E) (b : Form W F) : Form (V.sum W) (directSum E F) where
  j x := ((a.j x).prodMap (b.j x)).comp (pair V W x).symm.toLinearMap
  fixed_iff x z := by
    change (E.lift x z.1,F.lift x z.2) = (z.1,z.2) ↔
      ∃ p, (a.j x ((pair V W x).symm p).1,b.j x ((pair V W x).symm p).2) = (z.1,z.2)
    erw [Prod.mk.injEq,a.fixed_iff,b.fixed_iff]
    constructor
    · rintro ⟨⟨v,h⟩,⟨w,k⟩⟩
      exact ⟨pair V W x (v,w),by rw [LinearEquiv.symm_apply_apply]; exact Prod.ext h k⟩
    · rintro ⟨p,h⟩
      exact ⟨⟨_,congrArg Prod.fst h⟩,⟨_,congrArg Prod.snd h⟩⟩
  decomp x := by
    let e := ((pair V W x).symm.toEquiv.prodCongr (pair V W x).symm.toEquiv).trans
      (Equiv.prodProdProdComm _ _ _ _)
    exact (Function.Bijective.prodMap (a.decomp x) (b.decomp x)).comp e.bijective
  topology := by
    intro T _ f u
    let v := fun t => ((pair V W (f t)).symm (u t)).1
    let w := fun t => ((pair V W (f t)).symm (u t)).2
    have h := pair_cont V W f v w
    simp only [v,w,Prod.mk.eta,LinearEquiv.apply_symm_apply] at h
    refine h.trans (((a.topology f v).and (b.topology f w)).trans ?_)
    change _ ↔ ∀ i, ContinuousOn (fun t =>
      (E.get i (f t) (a.j (f t) (v t)), F.get i (f t) (b.j (f t) (w t))))
        (f ⁻¹' (E.U i ∩ F.U i))
    constructor
    · rintro ⟨p,q⟩ i
      exact ((p i).mono (fun _ h => h.1)).prodMk ((q i).mono (fun _ h => h.2))
    · intro c
      have aux (t : T) := (c (f t)).continuousAt
        ((((E.isOpen _).inter (F.isOpen _)).preimage f.continuous).mem_nhds
          (show f t ∈ E.U (f t) ∩ F.U (f t) from ⟨E.mem _,F.mem _⟩))
      have localize (D : RealBundle (fixed X)) (z : ∀ t, D.F (f t))
          (hz : ∀ t, ContinuousAt (fun y => D.get (f t) (f y) (z y)) t) (i : X) :
          ContinuousOn (fun y => D.get i (f y) (z y)) (f ⁻¹' D.U i) := by
        intro t ht
        apply ContinuousAt.continuousWithinAt
        apply (evalAt (D := D.F (f t)) (H := D.F i)
          (fun y => (D.get i (f y)).comp (D.put (f t) (f y)))
          (fun v => ((D.changeChart (f t) i v).continuousAt
            (((D.isOpen _).inter (D.isOpen _)).mem_nhds ⟨D.mem _,ht⟩)).comp
              f.continuous.continuousAt) (hz t)).congr
        filter_upwards [((D.isOpen (f t)).preimage f.continuous).mem_nhds (D.mem (f t))] with y hy
        exact congrArg (D.get i (f y)) (D.right _ _ hy _)
      exact ⟨localize E (fun t => a.j (f t) (v t)) (fun t => (aux t).fst),
        localize F (fun t => b.j (f t) (w t)) (fun t => (aux t).snd)⟩

end Forms

/-- For the identity action, fixed vectors and complexification induce inverse
correspondences on bundles and on the Grothendieck groups. -/
theorem fixedCore : RealGluingSpec.fixedType.{u} := by
  intro X _ _ _
  have r : ∀ E : RealBundle (fixed X), ∃ V, Nonempty (Form V E) :=
    fun E => Forms.realForms E
  have c : ∀ V : PlaneBundle ℝ X, ∃ E, Nonempty (Form V E) :=
    fun V => Forms.complexForms V
  obtain ⟨h, generators, ranks⟩ := Forms.comparison r c (fun a b => ⟨Forms.combine a b⟩)
  exact ⟨r, c, fun _ _ _ _ a b => Forms.iso_iff a b,
    h, generators, ranks, fun V W E F => Forms.tensorForms V W E F⟩

end IndexGeometry.TOP05.RealGluing
