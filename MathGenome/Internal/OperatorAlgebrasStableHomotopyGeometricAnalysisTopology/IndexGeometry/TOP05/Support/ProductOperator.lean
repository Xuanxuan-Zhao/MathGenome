import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Analysis.Normed.Ring.Units
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Gluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductOperator
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open ProductSpec RelativeKSpec
open scoped TensorProduct InnerProductSpace
universe u
section Algebra
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [InnerProductSpace ℂ G] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] [FiniteDimensional ℂ H]
open TensorProduct LinearMap

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma cancel (x : E) (y : F) (h : ⟪x,x⟫_ℂ = ⟪y,-y⟫_ℂ) : x = 0 ∧ y = 0 := by
  rw [inner_neg_right] at h
  have t := congrArg RCLike.re h
  rw [map_neg, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at t
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

set_option maxHeartbeats 800000 in
lemma algebra (f : E →ₗ[ℂ] F) (l : F →ₗ[ℂ] E) (g : G →ₗ[ℂ] H) (k : H →ₗ[ℂ] G)
    (hf : f = adjoint l) (hg : g = adjoint k)
    (h : (Function.Bijective f ∧ Function.Bijective l) ∨
         (Function.Bijective g ∧ Function.Bijective k)) :
    Function.Bijective (fun v : (E ⊗[ℂ] G) × (F ⊗[ℂ] H) =>
      (TensorProduct.map f LinearMap.id v.1 - TensorProduct.map LinearMap.id k v.2,
       TensorProduct.map LinearMap.id g v.1 + TensorProduct.map l LinearMap.id v.2)) := by
  let a : E ⊗[ℂ] G →ₗ[ℂ] F ⊗[ℂ] G := TensorProduct.map f LinearMap.id
  let b : F ⊗[ℂ] H →ₗ[ℂ] F ⊗[ℂ] G := TensorProduct.map LinearMap.id k
  let c : E ⊗[ℂ] G →ₗ[ℂ] E ⊗[ℂ] H := TensorProduct.map LinearMap.id g
  let d : F ⊗[ℂ] H →ₗ[ℂ] E ⊗[ℂ] H := TensorProduct.map l LinearMap.id
  let L := (a.coprod (-b)).prod (c.coprod d)
  have cross : (adjoint a).comp b = (adjoint c).comp d := by
    simp only [a,b,c,d,hf,hg,adjoint_map,adjoint_id,adjoint_adjoint,
      ← TensorProduct.map_comp, comp_id, id_comp]
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨x,y⟩ e
    change (a x + -(b y), c x + d y) = (0,0) at e
    have p : a x = b y := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact congrArg Prod.fst e)
    have q : d y = -c x := eq_neg_of_add_eq_zero_right (congrArg Prod.snd e)
    have t : ⟪a x,b y⟫_ℂ = ⟪c x,d y⟫_ℂ := by
      rw [← adjoint_inner_right, ← adjoint_inner_right c]
      exact congrArg (inner ℂ x) (DFunLike.congr_fun cross y)
    rw [← p,q] at t
    obtain ⟨u,v⟩ := cancel (a x) (c x) t
    have w : b y = 0 := p.symm.trans u
    have z : d y = 0 := by rw [q,v,neg_zero]
    rcases h with ⟨i,j⟩|⟨i,j⟩
    · have ia : Function.Injective a :=
        (TensorProduct.congr (LinearEquiv.ofBijective f i) (LinearEquiv.refl ℂ G)).injective
      have id' : Function.Injective d :=
        (TensorProduct.congr (LinearEquiv.ofBijective l j) (LinearEquiv.refl ℂ H)).injective
      exact Prod.ext (ia (u.trans (map_zero a).symm)) (id' (z.trans (map_zero d).symm))
    · have ic : Function.Injective c :=
        (TensorProduct.congr (LinearEquiv.refl ℂ E) (LinearEquiv.ofBijective g i)).injective
      have ib : Function.Injective b :=
        (TensorProduct.congr (LinearEquiv.refl ℂ F) (LinearEquiv.ofBijective k j)).injective
      exact Prod.ext (ic (v.trans (map_zero c).symm)) (ib (w.trans (map_zero b).symm))
  have dim : Module.finrank ℂ ((E ⊗[ℂ] G) × (F ⊗[ℂ] H)) =
      Module.finrank ℂ ((F ⊗[ℂ] G) × (E ⊗[ℂ] H)) := by
    simp only [Module.finrank_prod, Module.finrank_tensorProduct]
    rcases h with i|i
    · rw [(LinearEquiv.ofBijective f i.1).finrank_eq]
    · rw [(LinearEquiv.ofBijective g i.1).finrank_eq, add_comm]
  have bij : Function.Bijective L :=
    ⟨inj, (injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  simp only [sub_eq_add_neg]
  exact bij
end Algebra

variable {X : Type u} [TopologicalSpace X] {E F : PlaneBundle ℂ X}
@[instance_reducible] def metricCore (E : PlaneBundle ℂ X) (g : E.Metric) (x : X) :
    InnerProductSpace.Core ℂ (E.Fiber x) :=
  let m := g (E.rank x)
  let p : Level E.rank (E.rank x) := ⟨x,rfl⟩
  { inner := m.inner p
    conj_inner_symm := fun x y => m.symm p y x
    add_left := by
      intro a b c
      rw [← m.symm p c (a+b), m.add, star_add, m.symm, m.symm]
    smul_left := by
      intro a b r
      rw [← m.symm p b (r • a), m.smul, star_mul', m.symm]
      rfl
    re_inner_nonneg := by
      intro a
      by_cases h : a = 0
      · subst a
        have e := m.add p 0 0 0
        rw [add_zero] at e
        rw [show m.inner p 0 0 = 0 from (left_eq_add.mp e), map_zero]
      · exact (m.pos p a h).le
    definite := by
      intro a ha
      by_contra h
      have t := m.pos p a h
      rw [ha,map_zero] at t
      exact lt_irrefl _ t }

lemma split (d : OddFamily E F) (x : X) (h : Function.Bijective (operator d x)) :
    Function.Bijective (d.up.linear x) ∧ Function.Bijective (d.down.linear x) := by
  refine ⟨⟨fun a b e => ?_,fun w => ?_⟩,⟨fun a b e => ?_,fun v => ?_⟩⟩
  · exact congrArg Prod.fst (h.1 (a₁ := (a,0)) (a₂ := (b,0)) (Prod.ext rfl e))
  · obtain ⟨v,hv⟩ := h.2 (0,w)
    exact ⟨v.1,congrArg Prod.snd hv⟩
  · exact congrArg Prod.snd (h.1 (a₁ := (0,a)) (a₂ := (0,b)) (Prod.ext e rfl))
  · obtain ⟨w,hw⟩ := h.2 (v,0)
    exact ⟨w.2,congrArg Prod.fst hw⟩

lemma fromCore {E F G H : Type}
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
    [Module ℂ E] [Module ℂ F] [Module ℂ G] [Module ℂ H]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] [FiniteDimensional ℂ H]
    (ce : InnerProductSpace.Core ℂ E) (cf : InnerProductSpace.Core ℂ F)
    (cg : InnerProductSpace.Core ℂ G) (ch : InnerProductSpace.Core ℂ H)
    (f : E →ₗ[ℂ] F) (l : F →ₗ[ℂ] E) (g : G →ₗ[ℂ] H) (j : H →ₗ[ℂ] G)
    (h₁ : ∀ v w, cf.inner w (f v) = ce.inner (l w) v)
    (h₂ : ∀ v w, ch.inner w (g v) = cg.inner (j w) v)
    (h : (Function.Bijective f ∧ Function.Bijective l) ∨
         (Function.Bijective g ∧ Function.Bijective j)) :
    Function.Bijective (fun v : (E ⊗[ℂ] G) × (F ⊗[ℂ] H) =>
      (TensorProduct.map f LinearMap.id v.1 - TensorProduct.map LinearMap.id j v.2,
       TensorProduct.map LinearMap.id g v.1 + TensorProduct.map l LinearMap.id v.2)) := by
  let := ce.toNormedAddCommGroup
  let := cf.toNormedAddCommGroup
  let := cg.toNormedAddCommGroup
  let := ch.toNormedAddCommGroup
  let : InnerProductSpace ℂ E := .ofCore ce.toCore
  let : InnerProductSpace ℂ F := .ofCore cf.toCore
  let : InnerProductSpace ℂ G := .ofCore cg.toCore
  let : InnerProductSpace ℂ H := .ofCore ch.toCore
  have hf : f = LinearMap.adjoint l := by
    have t : l = LinearMap.adjoint f :=
      (LinearMap.eq_adjoint_iff l f).mpr (fun w v => (h₁ v w).symm)
    rw [t, LinearMap.adjoint_adjoint]
  have hg : g = LinearMap.adjoint j := by
    have t : j = LinearMap.adjoint g :=
      (LinearMap.eq_adjoint_iff j g).mpr (fun w v => (h₂ v w).symm)
    rw [t, LinearMap.adjoint_adjoint]
  exact algebra f l g j hf hg h

theorem invertible : invertibleType.{u} := by
  intro X Y _ _ E F G H d k p h
  let ce := metricCore E d.g p.1
  let cf := metricCore F d.k p.1
  let cg := metricCore G k.g p.2
  let ch := metricCore H k.k p.2
  let f : E.Fiber p.1 →ₗ[ℂ] F.Fiber p.1 := d.up.linear p.1
  let l : F.Fiber p.1 →ₗ[ℂ] E.Fiber p.1 := d.down.linear p.1
  let g : G.Fiber p.2 →ₗ[ℂ] H.Fiber p.2 := k.up.linear p.2
  let j : H.Fiber p.2 →ₗ[ℂ] G.Fiber p.2 := k.down.linear p.2
  have t := fromCore ce cf cg ch f l g j (d.adjoint p.1) (k.adjoint p.2)
    (h.imp (split d p.1) (split k p.2))
  have aux := ((coord F G p).prodCongr (coord E H p)).bijective.comp
    (t.comp ((coord E G p).symm.prodCongr (coord F H p).symm).bijective)
  unfold up
  unfold Function.comp at aux
  simp only [LinearEquiv.prodCongr_apply] at aux
  exact aux

variable {Y : Type u} [TopologicalSpace Y] {A : Set X} {B : Set Y}
  {G H : PlaneBundle ℂ Y}

lemma operator_bijective (d : OddFamily E F) (x : X)
    (h : Function.Bijective (d.up.linear x)) : Function.Bijective (operator d x) := by
  let f : E.Fiber x →ₗ[ℂ] F.Fiber x := d.up.linear x
  let l : F.Fiber x →ₗ[ℂ] E.Fiber x := d.down.linear x
  have j : Function.Injective l := by
    apply (injective_iff_map_eq_zero l).mpr
    intro w hw
    obtain ⟨v,hv⟩ := (show Function.Surjective f from h.2) w
    apply (metricCore F d.k x).definite
    have t : (metricCore F d.k x).inner w (f v) =
        (metricCore E d.g x).inner (l w) v := d.adjoint x v w
    rw [hv,hw] at t
    exact t.trans (by
      have e := (metricCore E d.g x).add_left 0 0 v
      rw [add_zero] at e
      exact left_eq_add.mp e)
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective f h).finrank_eq.symm).mp j
  constructor
  · intro a b e
    exact Prod.ext (h.1 (congrArg Prod.snd e)) (j (congrArg Prod.fst e))
  · rintro ⟨v,w⟩
    obtain ⟨a,ha⟩ := s v
    obtain ⟨b,hb⟩ := h.2 w
    exact ⟨(b,a),Prod.ext ha hb⟩

lemma onSub {a : Triple A} {d : OddFamily E F} (h : Extends a d) (x : A) :
    Function.Bijective (operator d x.val) := by
  obtain ⟨l,r,e⟩ := h
  apply operator_bijective
  let i := (l.e x.val).symm.trans ((a.seam.e x).trans (r.e x.val))
  have t : ⇑(d.up.linear x.val) = ⇑i := by
    funext v
    obtain ⟨w,rfl⟩ := (l.e x.val).surjective v
    exact (e x w).trans (congrArg (fun u => r.e x.val (a.seam.e x u))
      ((l.e x.val).symm_apply_apply w).symm)
  rw [t]
  exact i.bijective

lemma onBoundary {a : Triple A} {b : Triple B} {d : OddFamily E F} {k : OddFamily G H}
    (h : Extends a d) (l : Extends b k) (p : boundary A B) :
    Function.Bijective (up d k p.val) :=
  invertible d k p.val (p.property.imp (fun i => onSub h ⟨_,i⟩) (fun i => onSub l ⟨_,i⟩))

lemma seam_unique {d : OddFamily E F} {k : OddFamily G H} (s t : Seam A B d k) : s = t := by
  apply Subtype.ext
  have he : s.val.e = t.val.e := by
    funext p
    exact LinearEquiv.ext (fun v => (s.property p v).trans (t.property p v).symm)
  obtain ⟨⟨_,_,_⟩,_⟩ := s
  obtain ⟨⟨_,_,_⟩,_⟩ := t
  cases he
  rfl

open Gluing Gluing.Classification GluingSpec
open BundleKSpec (ofBundle pairSpace)

def pullId {D : Family Y} {V : PlaneBundle ℂ Y}
    (i : Identification D (single V) (ContinuousMap.id Y) (ContinuousMap.id Y))
    (f : C(X,Y)) : Identification (single (V.pullback f)) D (ContinuousMap.id X) f where
  e x := (i.e (f x)).symm
  cont := by
    intro T _ b v hv
    exact i.back (f.comp b) v ((BundleGroup.pulled V f b b.continuous v).mp hv)
  back := by
    intro T _ b v hv
    exact (BundleGroup.pulled V f b b.continuous _).mpr (i.cont (f.comp b) v hv)

lemma restrict_exists (b : Triple B) (f : C(X,Y)) (h : Set.MapsTo f A B) :
    ∃ a : Triple A, IsRestriction a b f h := by
  obtain ⟨V,⟨i⟩⟩ := represent b.even
  obtain ⟨W,⟨j⟩⟩ := represent b.odd
  let l := pullId i f
  let r := pullId j f
  let g : C(A,B) := ⟨fun x => ⟨f x.val,h x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let s : Identification (single (V.pullback f)) (single (W.pullback f)) (inc A) (inc A) := {
    e := fun x => (l.e x.val).trans ((b.seam.e (g x)).trans (r.e x.val).symm)
    cont := by
      intro T _ x v hv
      let p := (inc A).comp x
      exact r.back p _ (b.seam.cont (g.comp x) _ (l.cont p v hv))
    back := by
      intro T _ x v hv
      let p := (inc A).comp x
      exact l.back p _ (b.seam.back (g.comp x) _ (r.cont p v hv)) }
  exact ⟨ofBundles _ _ s,l,r,fun x v => (r.e x.val).apply_symm_apply _⟩

section
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

lemma restrict_eq (ha : IsClosed A) (hb : IsClosed B) {a a' : Triple A} {b b' : Triple B}
    {f : C(X,Y)} {h : Set.MapsTo f A B}
    (i : IsRestriction a b f h) (j : IsRestriction a' b' f h) (e : Rel b b') :
    mk a = mk a' := by
  obtain ⟨p,hp,hy⟩ := Descent.liftPair ha ((collapse B hb).comp f) (pairSpace B hb).point
    (fun x => collapse_on hb ⟨_,h x.property⟩)
  let := compactPair ha
  let := hausdorffPair ha
  let := compactPair hb
  let := hausdorffPair hb
  obtain ⟨q,hq,_⟩ := BundleGroup.pull p
  obtain ⟨_,hi,_⟩ := @BundleGroup.completion.{u,u} (pairSpace A ha) _ _ _
  have key {c : Triple A} {d : Triple B} (r : IsRestriction c d f h)
      {z w} (s : Graph ha c z) (t : Graph hb d w) : z.val = q w.val := by
    obtain ⟨U,n,k,hw⟩ := t
    have hd := restrictDesc (h := ha) r p (fun x => (hp x).symm) hy.symm k
    rw [value s hd,hw,map_sub,hq,hq,hi (pullTrivial p n)]
  obtain ⟨z,hz⟩ := total ha a
  obtain ⟨w,hw⟩ := total ha a'
  obtain ⟨t,ht⟩ := total hb b
  obtain ⟨v,hv⟩ := total hb b'
  have he : z = w := Subtype.ext (by rw [key i hz ht,key j hw hv,invariant e ht hv])
  exact Quotient.sound (injective (detects ha) hz (he.symm ▸ hw))
end

def pullback : Pull.{u} := fun P Q f h =>
  Quotient.lift (fun b => mk (restrict_exists b f h).choose)
    (fun b c e => restrict_eq P.closed Q.closed (restrict_exists b f h).choose_spec
      (restrict_exists c f h).choose_spec e)

theorem pullback_iff (P Q : Pair.{u}) (f : C(P.space,Q.space)) (h : Set.MapsTo f P.sub Q.sub)
    (b : Triple Q.sub) (z : K P) :
    pullback P Q f h (mk b) = z ↔ ∃ a, IsRestriction a b f h ∧ mk a = z := by
  constructor
  · exact fun e => ⟨_,(restrict_exists b f h).choose_spec,e⟩
  · rintro ⟨a,i,rfl⟩
    exact restrict_eq P.closed Q.closed (restrict_exists b f h).choose_spec i (.refl _)

theorem forget_exists (P : Pair.{u}) :
    ∃ t : K P → BundleKSpec.K0 P.space, ∀ (a : Triple P.sub) E F,
      Represents a.E E → Represents a.F F → t (mk a) = ofBundle E - ofBundle F := by
  obtain ⟨e,p,hp,_,_,g⟩ := gluing P.sub P.closed
  refine ⟨fun z => p (e z).val,?_⟩
  intro a E F i j
  obtain ⟨U,n,d,h⟩ := (g a _).mp rfl
  change p (e (mk a)).val = _
  rw [h]
  exact Gluing.forget d p hp i j

theorem forget_seam [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (t : Classes (boundary A B) → BundleKSpec.K0 (X × Y))
    (ht : ∀ (a : Triple (boundary A B)) V W,
      Represents a.E V → Represents a.F W → t (mk a) = ofBundle V - ofBundle W)
    {d : OddFamily E F} {k : OddFamily G H} (s : Seam A B d k) :
    t (mk (triple d k s)) =
      (ofBundle (box E G) + ofBundle (box F H)) - (ofBundle (box F G) + ofBundle (box E H)) := by
  have sumRep (V W : PlaneBundle ℂ (X × Y)) :
      Represents (whitney (single V) (single W)) (V.sum W) :=
    ⟨joinRep (atomRep V).some (atomRep W).some⟩
  obtain ⟨hs,_,_⟩ := @BundleGroup.completion.{u,u} (X × Y) _ _ _
  rw [ht _ _ _ (sumRep (box E G) (box F H)) (sumRep (box F G) (box E H)),hs,hs]


open Transport JointTopology.Bundles.Frames
open BundleGroup (Vec Good)
open scoped Matrix

structure Embedding (E : PlaneBundle ℂ X) (n : ℕ) extends Descent.Ambient E n where
  g : E.Metric
  dual : ∀ x v w, E.inner g x (p x v) w = pairing (i x w) v

lemma embedding [CompactSpace X] [T2Space X] (E : PlaneBundle ℂ X) :
    ∃ n, Nonempty (Embedding E n) := by
  obtain ⟨_,g,N,P,_,d⟩ := Complement.compact E
  unfold Complement.Realizes at d
  choose i r ci cr li metric proj orth using d
  let j := fun x => i (E.rank x) ⟨x,rfl⟩
  let q := fun x => r (E.rank x) ⟨x,rfl⟩
  refine ⟨N,⟨⟨⟨j,q,fun x => li _ _,?_,?_⟩,g,?_⟩⟩⟩
  · intro T _ x hx v hv
    let a : E.Total → Vec N := fun p => i p.1 p.2.1 p.2.2
    have ca : Continuous a := continuous_sigma_iff.mpr ci
    exact ca.comp (show Continuous (fun z => E.point (x z) (v z)) from hv)
  · intro T _ x hx v hv
    have c : Continuous (fun z : X × Vec N => E.point z.1 (q z.1 z.2)) := by
      apply local_rank (E.rank.comp ⟨Prod.fst,continuous_fst⟩)
      intro n
      let b : Level (E.rank.comp (⟨Prod.fst,continuous_fst⟩ : C(X × Vec N,X))) n →
          Level E.rank n × Vec N := fun z => (⟨z.val.1,z.property⟩,z.val.2)
      have cb : Continuous b := (continuous_subtype_val.fst.subtype_mk _).prodMk
        continuous_subtype_val.snd
      have cs : Continuous (fun t : (E.part n).Total => (⟨n,t⟩ : E.Total)) :=
        @continuous_sigmaMk ℕ (fun a => (E.part a).Total) _ n
      apply (cs.comp ((cr n).comp cb)).congr
      rintro ⟨⟨y,w⟩,h⟩
      change E.rank y = n at h
      subst n
      rfl
    exact c.comp (hx.prodMk hv)
  · intro x v w
    let a : Level E.rank (E.rank x) := ⟨x,rfl⟩
    have ker : v - j x (q x v) ∈ LinearMap.ker (P x).mulVecLin := by
      rw [LinearMap.mem_ker,map_sub,proj _ a,proj _ a]
      exact sub_eq_zero.mpr (congrArg (j x) (li _ a (q x v)).symm)
    have z := ((orth _ a).2.2 _).mp ker (j x w) ⟨w,rfl⟩
    change star (j x w) ⬝ᵥ (v - j x (q x v)) = 0 at z
    rw [dotProduct_sub,sub_eq_zero] at z
    exact (metric _ a w (q x v)).symm.trans z.symm

variable {n m : ℕ}

def compress (R : Embedding E n) (S : Embedding F m)
    (a : C(X,Matrix (Fin m) (Fin n) ℂ)) : E.Hom F where
  linear x := (S.p x).comp ((a x).mulVecLin.comp (R.i x))
  continuous := S.cp E.proj (proj_cont E) _
    ((a.continuous.comp (proj_cont E)).matrix_mulVec
      (R.ci E.proj (proj_cont E) E.vector (taut E)))

def hermitian (R : Embedding E n) (S : Embedding F m)
    (a : C(X,Matrix (Fin m) (Fin n) ℂ)) : OddFamily E F where
  g := R.g
  k := S.g
  up := compress R S a
  down := compress S R ⟨fun x => (a x)ᴴ,a.continuous.matrix_conjTranspose⟩
  adjoint := by
    intro x v w
    change F.inner S.g x (S.p x (a x *ᵥ R.i x v)) w =
      E.inner R.g x v (R.p x ((a x)ᴴ *ᵥ S.i x w))
    have e (u : E.Fiber x) : E.inner R.g x v u = star (E.inner R.g x u v) :=
      ((R.g (E.rank x)).symm ⟨x,rfl⟩ v u).symm
    rw [e,R.dual,S.dual]
    change star (S.i x w) ⬝ᵥ (a x *ᵥ R.i x v) =
      star (star (R.i x v) ⬝ᵥ ((a x)ᴴ *ᵥ S.i x w))
    rw [← Matrix.star_dotProduct,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec]

lemma extend_seam [CompactSpace X] [T2Space X] (h : IsClosed A)
    (α : Identification (single E) (single F) (inc A) (inc A)) :
    ∃ d : OddFamily E F, ∀ x : A, ∀ v, d.up.linear x.val v = α.e x v := by
  obtain ⟨N,⟨R⟩⟩ := embedding E
  obtain ⟨M,⟨S⟩⟩ := embedding F
  let L : A → Vec N →ₗ[ℂ] Vec M := fun x =>
    (S.i x.val).comp ((α.e x).toLinearMap.comp (R.p x.val))
  let a := fun x => LinearMap.toMatrix' (L x)
  have ca : Continuous a := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (S.ci (inc A) continuous_subtype_val _
      (α.cont (ContinuousMap.id A) _ (R.cp (inc A) continuous_subtype_val
        (fun _ => Pi.single j 1) continuous_const)))
  let : TietzeExtension.{u,0} (Matrix (Fin M) (Fin N) ℂ) := TietzeExtension.of_tvs ℂ
  obtain ⟨b,hb⟩ := ContinuousMap.exists_restrict_eq h ⟨a,ca⟩
  refine ⟨hermitian R S b,?_⟩
  intro x v
  have e : b x.val = LinearMap.toMatrix' (L x) := DFunLike.congr_fun hb x
  change S.p x.val (b x.val *ᵥ R.i x.val v) = _
  rw [e,LinearMap.toMatrix'_mulVec]
  change S.p x.val (S.i x.val (α.e x (R.p x.val (R.i x.val v)))) = _
  rw [R.left]
  exact S.left x.val _ 

theorem extension (P : Pair.{u}) (a : Triple P.sub) :
    ∃ (E F : PlaneBundle ℂ P.space) (d : OddFamily E F), Extends a d := by
  obtain ⟨E,⟨l⟩⟩ := represent a.even
  obtain ⟨F,⟨r⟩⟩ := represent a.odd
  obtain ⟨d,e⟩ := extend_seam P.closed (transferSeam a l r)
  refine ⟨E,F,d,l,r,?_⟩
  intro x v
  refine (e x (l.e x.val v)).trans ?_
  exact congrArg (fun w => r.e x.val (a.seam.e x w)) ((l.e x.val).symm_apply_apply v)


/-- A continuous family of vectors is detected by a varying injective matrix
if the vectors belong to a continuously complemented subspace. -/
lemma detect {T : Type u} [TopologicalSpace T]
    (P : T → Vec n →ₗ[ℂ] Vec n) (J : T → Vec n →ₗ[ℂ] Vec m)
    (hP : ∀ v, Continuous (fun t => P t v)) (hJ : ∀ v, Continuous (fun t => J t v))
    (lift : ∀ t, ∃ L : Vec m →ₗ[ℂ] Vec n, ∀ v, L (J t v) = P t v)
    (v : T → Vec n) (hv : ∀ t, P t (v t) = v t)
    (h : Continuous (fun t => J t (v t))) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨L,e⟩ := lift x
  let U := Vec n →L[ℂ] Vec n
  let a : T → U := fun t => (LinearMap.id - P t + L.comp (J t)).toContinuousLinearMap
  have ca : Continuous a := by
    rw [continuous_clm_apply]
    intro w
    exact (continuous_const.sub (hP w)).add (L.toContinuousLinearMap.continuous.comp (hJ w))
  have ax : a x = 1 := by
    ext w : 1
    change w - P x w + L (J x w) = w
    rw [e,sub_add_cancel]
  have hu : IsUnit (a x) := ax.symm ▸ isUnit_one
  have ci : ContinuousAt Ring.inverse (a x) := by
    rw [ax]
    exact NormedRing.inverse_continuousAt (1 : Uˣ)
  apply ((ci.comp ca.continuousAt).clm_apply
    (L.toContinuousLinearMap.continuous.comp h).continuousAt).congr_of_eventuallyEq
  filter_upwards [ca.continuousAt (Units.isOpen.mem_nhds hu)] with t ht
  have eq : a t (v t) = L (J t (v t)) := by
    change v t - P t (v t) + L (J t (v t)) = _
    rw [hv,sub_self,zero_add]
  change v t = Ring.inverse (a t) (L (J t (v t)))
  rw [← eq]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel (a t) ht) (v t)).symm

lemma inverse_along [CompactSpace X] [T2Space X]
    (s : ∀ a : A, E.Fiber a.val ≃ₗ[ℂ] F.Fiber a.val)
    (c : Along (single E) (single F) (inc A) (inc A) (fun a => s a)) :
    Along (single F) (single E) (inc A) (inc A) (fun a => (s a).symm) := by
  obtain ⟨N,⟨R⟩⟩ := embedding E
  obtain ⟨M,⟨S⟩⟩ := embedding F
  intro T _ b v hv
  let x := (inc A).comp b
  let P := fun t => (R.i (x t)).comp (R.p (x t))
  let J := fun t => (S.i (x t)).comp ((s (b t)).toLinearMap.comp (R.p (x t)))
  let w := fun t => (s (b t)).symm (v t)
  let u := fun t => R.i (x t) (w t)
  have cu : Continuous u := by
    apply detect P J
    · intro z
      exact R.ci x x.continuous _ (R.cp x x.continuous (fun _ => z) continuous_const)
    · intro z
      exact S.ci x x.continuous _ (c b _ (R.cp x x.continuous (fun _ => z) continuous_const))
    · intro t
      refine ⟨(R.i (x t)).comp ((s (b t)).symm.toLinearMap.comp (S.p (x t))),?_⟩
      intro z
      apply congrArg (R.i (x t))
      exact (congrArg (s (b t)).symm (S.left (x t) (s (b t) (R.p (x t) z)))).trans
        ((s (b t)).symm_apply_apply _)
    · intro t
      exact congrArg (R.i (x t)) (R.left _ _)
    · apply (S.ci x x.continuous v hv).congr
      intro t
      apply congrArg (S.i (x t))
      exact ((congrArg (s (b t)) (R.left (x t) (w t))).trans
        ((s (b t)).apply_symm_apply (v t))).symm
  have eq : (fun t => R.p (x t) (u t)) = w := funext fun t => R.left _ _
  change Good E x w
  rw [← eq]
  exact R.cp x x.continuous u cu

lemma inverse_family [CompactSpace X] [T2Space X] {D V : Family X}
    (h : Presented D) (k : Presented V)
    (s : ∀ a : A, D.V a.val ≃ₗ[ℂ] V.V a.val)
    (c : Along D V (inc A) (inc A) (fun a => s a)) :
    Along V D (inc A) (inc A) (fun a => (s a).symm) := by
  obtain ⟨L,⟨i⟩⟩ := represent h
  obtain ⟨M,⟨j⟩⟩ := represent k
  let e := fun a : A => (i.e a.val).symm.trans ((s a).trans (j.e a.val))
  have ce : Along (single L) (single M) (inc A) (inc A) (fun a => e a) := by
    intro T _ b v hv
    let x := (inc A).comp b
    exact j.cont x _ (c b _ (i.back x v hv))
  intro T _ b v hv
  let x := (inc A).comp b
  have p := inverse_along (E := L) (F := M) e ce b _ (j.cont x v hv)
  have q := i.back x _ p
  change D.test x (fun t => (i.e (x t)).symm (i.e (x t)
    ((s (b t)).symm ((j.e (x t)).symm (j.e (x t) (v t)))))) at q
  have eq : (fun t => (i.e (x t)).symm (i.e (x t)
    ((s (b t)).symm ((j.e (x t)).symm (j.e (x t) (v t)))))) =
      (fun t => (s (b t)).symm (v t)) := by
    funext t
    exact ((i.e (x t)).symm_apply_apply _).trans
      (congrArg (s (b t)).symm ((j.e (x t)).symm_apply_apply _))
  rw [eq] at q
  exact q

def blockMap {U V W Z : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup Z] [Module ℂ U] [Module ℂ V] [Module ℂ W] [Module ℂ Z]
    (f : U →ₗ[ℂ] W) (g : V →ₗ[ℂ] W) (l : U →ₗ[ℂ] Z) (j : V →ₗ[ℂ] Z) :
    U × V →ₗ[ℂ] W × Z where
  toFun v := (f v.1 - g v.2,l v.1 + j v.2)
  map_add' := by intro a b; ext <;> simp <;> abel
  map_smul' := by intro r a; ext <;> simp [smul_sub,smul_add]

def upLinear (d : OddFamily E F) (k : OddFamily G H) (p : X × Y) :
    (even E F G H).V p →ₗ[ℂ] (odd E F G H).V p :=
  let f : E.Fiber p.1 →ₗ[ℂ] F.Fiber p.1 := d.up.linear p.1
  let l : F.Fiber p.1 →ₗ[ℂ] E.Fiber p.1 := d.down.linear p.1
  let g : G.Fiber p.2 →ₗ[ℂ] H.Fiber p.2 := k.up.linear p.2
  let j : H.Fiber p.2 →ₗ[ℂ] G.Fiber p.2 := k.down.linear p.2
  let L := blockMap (TensorProduct.map f LinearMap.id) (TensorProduct.map LinearMap.id j)
    (TensorProduct.map LinearMap.id g) (TensorProduct.map l LinearMap.id)
  ((coord F G p).prodCongr (coord E H p)).toLinearMap.comp
    (L.comp ((coord E G p).symm.prodCongr (coord F H p).symm).toLinearMap)

def seamOfContinuous [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {a : Triple A} {b : Triple B} {d : OddFamily E F} {k : OddFamily G H}
    (h : Extends a d) (l : Extends b k)
    (c : Along (even E F G H) (odd E F G H) (inc (boundary A B)) (inc (boundary A B))
      (fun p => up d k p.val)) : Seam A B d k :=
  let s := fun p : boundary A B =>
    LinearEquiv.ofBijective (upLinear d k p.val) (onBoundary h l p)
  ⟨⟨s,c,inverse_family (D := even E F G H) (V := odd E F G H)
    (.sum (.atom _) (.atom _)) (.sum (.atom _) (.atom _)) s c⟩, fun _ _ => rfl⟩

end IndexGeometry.TOP05.ProductOperator
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open JointTopology Bundle PlaneBundle
open scoped TensorProduct Topology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
set_option maxHeartbeats 600000

lemma pure_cont (V W : VBundle ℂ X) (x : Z → X) (hx : Continuous x)
    (v : ∀ z, V.E (x z)) (w : ∀ z, W.E (x z))
    (hv : Continuous (fun z => (⟨x z,v z⟩ : V.Total)))
    (hw : Continuous (fun z => (⟨x z,w z⟩ : W.Total))) :
    Continuous (fun z => (⟨x z,V.tensorEquiv W (x z) (v z ⊗ₜ[ℂ] w z)⟩ : (V.tensor W).Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hx.continuousAt,?_⟩
  let e := chart V.dual (x z)
  let d := chart W (x z)
  change ContinuousAt (fun t => (show V.dual.F →L[ℂ] W.F from
    (chart (V.tensor W) (x z) ⟨x t,V.tensorEquiv W (x t) (v t ⊗ₜ[ℂ] w t)⟩).2)) z
  rw [continuousAt_clm_apply]
  intro u
  let l : ∀ t, V.E (x t) →L[ℂ] ℂ := fun t => e.symmL ℂ (x t) u
  have hl : ContinuousAt (fun t => (⟨x t,l t⟩ : V.dual.Total)) z := by
    have h : x z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    apply ((e.continuousAt_symm_prodMk_left (v := u) h).comp hx.continuousAt).congr
    filter_upwards [hx.continuousAt (e.open_baseSet.mem_nhds h)] with t ht
    exact (e.mk_symm ht u).symm.trans (congrArg (fun a => (⟨x t,a⟩ : V.dual.Total)) (e.symmL_apply (R := ℂ) ht u).symm)
  have h := ContinuousAt.clm_bundle_apply (𝕜 := ℂ) (F₁ := V.F) (F₂ := ℂ)
    (E₁ := V.E) (E₂ := Bundle.Trivial X ℂ) (b := x) (ϕ := l) (v := v) hl hv.continuousAt
  have hc : ContinuousAt (fun t => (l t : V.E (x t) →L[ℂ] ℂ) (v t)) z :=
    ((Trivial.homeomorphProd X ℂ).continuous.continuousAt.comp h).snd
  have hd : ContinuousAt (fun t => (d ⟨x t,w t⟩).2) z :=
    ((FiberBundle.continuousAt_totalSpace W.F _).mp (hw.continuousAt (x := z))).2
  apply (hc.smul hd).congr
  filter_upwards [hx.continuousAt (d.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt W.F W.E (x z)))] with t ht
  change (l t : V.E (x t) →L[ℂ] ℂ) (v t) • (d ⟨x t,w t⟩).2 =
    d.continuousLinearMapAt ℂ (x t) ((l t : V.E (x t) →L[ℂ] ℂ) (v t) • w t)
  rw [map_smul,d.continuousLinearMapAt_apply_of_mem ℂ (b := x t) ht]

open Transport BundleGroup Assembly RelativeKSpec ProductSpec
lemma tensor_cont (E F : PlaneBundle ℂ X) (x : Z → X) (hx : Continuous x)
    (a : ∀ z, E.Fiber (x z)) (b : ∀ z, F.Fiber (x z))
    (ha : Good E x a) (hb : Good F x b) :
    Good (E.tensor F) x (fun z => E.tensorEquiv F (x z) (a z ⊗ₜ[ℂ] b z)) := by
  let f := E.rank.prodMk F.rank
  let D := fun j => (jointLeft E F j).tensor (jointRight E F j)
  let r := f.comp ⟨x,hx⟩
  apply discreteLocal r
  intro i
  let y : Level r i → Level f i := fun z => ⟨x z.val,z.property⟩
  have cy : Continuous y := (hx.comp continuous_subtype_val).subtype_mk _
  let l : Level f i → Level E.rank i.1 := fun p => ⟨p.val,congrArg Prod.fst p.property⟩
  let k : Level f i → Level F.rank i.2 := fun p => ⟨p.val,congrArg Prod.snd p.property⟩
  let v := fun (p : Level f i) (s : E.Fiber p.val) (t : F.Fiber p.val) =>
    (jointLeft E F i).tensorEquiv (jointRight E F i) p
      (atLevel E _ (l p) s ⊗ₜ[ℂ] atLevel F _ (k p) t)
  have h := pure_cont (jointLeft E F i) (jointRight E F i) y cy
    (fun z => atLevel E _ (l (y z)) (a z.val)) (fun z => atLevel F _ (k (y z)) (b z.val))
    ((inducing_pullbackTotalSpaceEmbedding (E.part i.1).F (E.part i.1).E l).continuous_iff.mpr
      (cy.prodMk ((level_cont E _ (l ∘ y) (fun z => a z.val)).mp
        (ha.comp continuous_subtype_val))))
    ((inducing_pullbackTotalSpaceEmbedding (F.part i.2).F (F.part i.2).E k).continuous_iff.mpr
      (cy.prodMk ((level_cont F _ (k ∘ y) (fun z => b z.val)).mp
        (hb.comp continuous_subtype_val))))
  have hc := (assemblyCont f D i y cy (fun z => v (y z) (a z.val) (b z.val))).mp h
  have cs : Continuous (fun t : ((E.tensor F).part (D i).rank).Total =>
      (⟨(D i).rank,t⟩ : (E.tensor F).Total)) :=
    @continuous_sigmaMk ℕ (fun j => ((E.tensor F).part j).Total) _ _
  apply (cs.comp hc).congr
  have eq (p : Level f i) (s : E.Fiber p.val) (t : F.Fiber p.val) :
      (⟨(D i).rank,⟨⟨p.val,congrArg (fun j => (D j).rank) p.property⟩,
        coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℂ (D i).F
           (D i).E p (v p s t))⟩⟩ : (E.tensor F).Total) =
      (E.tensor F).point p.val (E.tensorEquiv F p.val (s ⊗ₜ[ℂ] t)) := by
    obtain ⟨p,hp⟩ := p
    subst i
    rfl
  exact fun z => eq (y z) (a z.val) (b z.val)

variable {T : Type u} [TopologicalSpace T] {E : PlaneBundle ℂ X} {F : PlaneBundle ℂ Y}
  {x : T → X} {y : T → Y}

section
variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
open scoped Matrix

omit [T2Space X] [CompactSpace X] in
lemma good_iff {n : ℕ} (R : Embedding E n) (hx : Continuous x) (v : ∀ t, E.Fiber (x t)) :
    Good E x v ↔ Continuous (fun t => R.i (x t) (v t)) := by
  refine ⟨R.ci x hx v, fun h => ?_⟩
  have e : (fun t => R.p (x t) (R.i (x t) (v t))) = v := funext fun _ => R.left _ _
  rw [← e]
  exact R.cp x hx _ h

lemma good_add (hx : Continuous x) {v w : ∀ t, E.Fiber (x t)} (h : Good E x v) (k : Good E x w) :
    Good E x (fun t => v t + w t) := by
  obtain ⟨_,⟨R⟩⟩ := embedding E
  apply (good_iff R hx _).mpr
  simp only [map_add]
  exact (R.ci x hx v h).add (R.ci x hx w k)

lemma good_sub (hx : Continuous x) {v w : ∀ t, E.Fiber (x t)} (h : Good E x v) (k : Good E x w) :
    Good E x (fun t => v t - w t) := by
  obtain ⟨_,⟨R⟩⟩ := embedding E
  apply (good_iff R hx _).mpr
  simp only [map_sub]
  exact (R.ci x hx v h).sub (R.ci x hx w k)

lemma good_through (hx : Continuous x) (z : T) (v : E.Fiber (x z)) :
    ∃ a, Good E x a ∧ a z = v := by
  obtain ⟨_,⟨R⟩⟩ := embedding E
  exact ⟨_,R.cp x hx (fun _ => R.i (x z) v) continuous_const,R.left _ _⟩

/-- To test a linear family, it suffices to find enough sections whose
images are continuous to pass through each vector at each point. -/
lemma good_test (hx : Continuous x) (hy : Continuous y)
    (f : ∀ t, E.Fiber (x t) →ₗ[ℂ] F.Fiber (y t))
    (pass : ∀ z (v : E.Fiber (x z)), ∃ a, Good E x a ∧ a z = v ∧
      Good F y (fun t => f t (a t))) (w : ∀ t, E.Fiber (x t)) (hw : Good E x w) :
    Good F y (fun t => f t (w t)) := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  obtain ⟨m,⟨S⟩⟩ := embedding F
  apply (good_iff S hy _).mpr
  apply continuous_iff_continuousAt.mpr
  intro z
  let b := Pi.basisFun ℂ (Fin n)
  choose a ha ea ca using fun j => pass z (R.p (x z) (b j))
  let U := fun t => b.constr ℂ (fun j => a j t)
  have uj (t j) : U t (b j) = a j t := b.constr_basis _ _ _
  have uz : U z = R.p (x z) := b.ext fun j => (uj z j).trans (ea j)
  let P := fun t => (R.i (x t)).comp (R.p (x t))
  let J := fun t => (R.i (x t)).comp (U t)
  let K := fun t => (S.i (y t)).comp ((f t).comp (U t))
  have cj : Continuous (fun t => LinearMap.toMatrix' (J t)) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply]
    rw [← Pi.basisFun_apply (R := ℂ) (η := Fin n) j]
    change Continuous (fun t => R.i (x t) (U t (b j)) i)
    simp only [uj]
    exact (continuous_apply i).comp (R.ci x hx _ (ha j))
  have ck : Continuous (fun t => LinearMap.toMatrix' (K t)) := by
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply]
    rw [← Pi.basisFun_apply (R := ℂ) (η := Fin n) j]
    change Continuous (fun t => S.i (y t) (f t (U t (b j))) i)
    simp only [uj]
    exact (continuous_apply i).comp (S.ci y hy _ (ca j))
  let C := fun t => (LinearMap.id - P t + J t).toContinuousLinearMap
  have cc : Continuous C := by
    rw [continuous_clm_apply]
    intro v
    have j : Continuous (fun t => J t v) := by
      simpa only [LinearMap.toMatrix'_mulVec] using cj.matrix_mulVec (continuous_const (y := v))
    exact (continuous_const.sub (R.ci x hx _ (R.cp x hx (fun _ => v) continuous_const))).add j
  have cz : C z = 1 := by
    ext v : 1
    change v - P z v + R.i (x z) (U z v) = v
    rw [uz]
    exact sub_add_cancel _ _
  have hu : IsUnit (C z) := cz.symm ▸ isUnit_one
  have ci : ContinuousAt Ring.inverse (C z) := by
    rw [cz]
    exact NormedRing.inverse_continuousAt (1 : (Vec n →L[ℂ] Vec n)ˣ)
  have cv := (ci.comp (cc.continuousAt (x := z))).clm_apply
    ((R.ci x hx _ hw).continuousAt (x := z))
  have ck' : Continuous (fun t => (K t).toContinuousLinearMap) := by
    rw [continuous_clm_apply]
    intro v
    change Continuous (fun t => K t v)
    simpa only [LinearMap.toMatrix'_mulVec] using ck.matrix_mulVec (continuous_const (y := v))
  apply (ck'.continuousAt.clm_apply cv).congr_of_eventuallyEq
  filter_upwards [cc.continuousAt (Units.isOpen.mem_nhds hu)] with t ht
  let v := Ring.inverse (C t) (R.i (x t) (w t))
  have e : C t v = R.i (x t) (w t) :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (C t) ht) _
  have eq := congrArg (R.p (x t)) e
  change R.p (x t) (v - R.i (x t) (R.p (x t) v) + R.i (x t) (U t v)) = _ at eq
  rw [map_add,map_sub,R.left,R.left,R.left,sub_self,zero_add] at eq
  exact congrArg (fun a => S.i (y t) (f t a)) eq.symm

end

variable {G : PlaneBundle ℂ Y} {H : PlaneBundle ℂ Z}
def pureBox (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y)
    (a : E.Fiber p.1) (b : G.Fiber p.2) := coord E G p (a ⊗ₜ[ℂ] b)

lemma good_box {p : T → X × Y} (hp : Continuous p)
    {a : ∀ t, E.Fiber (p t).1} {b : ∀ t, G.Fiber (p t).2}
    (ha : Good E (fun t => (p t).1) a) (hb : Good G (fun t => (p t).2) b) :
    Good (box E G) p (fun t => pureBox E G (p t) (a t) (b t)) :=
  tensor_cont (E.pullback ⟨Prod.fst,continuous_fst⟩) (G.pullback ⟨Prod.snd,continuous_snd⟩)
    p hp a b ((pulled E ⟨Prod.fst,continuous_fst⟩ p hp a).mpr ha)
      ((pulled G ⟨Prod.snd,continuous_snd⟩ p hp b).mpr hb)

section
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]

lemma box_test {p : T → X × Y} {z : T → Z} (hp : Continuous p) (hz : Continuous z)
    (f : ∀ t, (box E G).Fiber (p t) →ₗ[ℂ] H.Fiber (z t))
    (pass : ∀ a b, Good E (fun t => (p t).1) a → Good G (fun t => (p t).2) b →
      Good H z (fun t => f t (pureBox E G (p t) (a t) (b t))))
    (w : ∀ t, (box E G).Fiber (p t)) (hw : Good (box E G) p w) :
    Good H z (fun t => f t (w t)) := by
  refine good_test hp hz f ?_ w hw
  intro t v
  obtain ⟨u,rfl⟩ := (coord E G (p t)).surjective v
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨r,hr,er⟩ := good_through (E := E) hp.fst t a
    obtain ⟨s,hs,es⟩ := good_through (E := G) hp.snd t b
    refine ⟨_,good_box hp hr hs,?_,pass r s hr hs⟩
    rw [er,es]
    rfl
  | add u v i j =>
    obtain ⟨a,ha,ea,ca⟩ := i
    obtain ⟨b,hb,eb,cb⟩ := j
    refine ⟨_,good_add hp ha hb,?_,?_⟩
    · rw [ea,eb,map_add]
    · simp only [map_add]
      exact good_add hz ca cb
end

section Maps
variable {W : Type u} [TopologicalSpace W] {J : PlaneBundle ℂ W}
def boxMap {p : X × Y} {q : Z × W}
    (f : E.Fiber p.1 →ₗ[ℂ] H.Fiber q.1) (g : G.Fiber p.2 →ₗ[ℂ] J.Fiber q.2) :
    (box E G).Fiber p →ₗ[ℂ] (box H J).Fiber q :=
  (coord H J q).toLinearMap.comp
    ((TensorProduct.map f g).comp (coord E G p).symm.toLinearMap)

lemma boxMap_pure {p : X × Y} {q : Z × W}
    (f : E.Fiber p.1 →ₗ[ℂ] H.Fiber q.1) (g : G.Fiber p.2 →ₗ[ℂ] J.Fiber q.2)
    (a : E.Fiber p.1) (b : G.Fiber p.2) :
    boxMap (p := p) (q := q) f g (pureBox E G p a b) = pureBox H J q (f a) (g b) := by
  change coord H J q (TensorProduct.map f g ((coord E G p).symm (coord E G p _))) = _
  rw [LinearEquiv.symm_apply_apply,TensorProduct.map_tmul]
  rfl

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [CompactSpace W]
  [T2Space X] [T2Space Y] [T2Space Z] [T2Space W]

lemma good_map {p : T → X × Y} {q : T → Z × W} (hp : Continuous p) (hq : Continuous q)
    (f : ∀ t, E.Fiber (p t).1 →ₗ[ℂ] H.Fiber (q t).1)
    (g : ∀ t, G.Fiber (p t).2 →ₗ[ℂ] J.Fiber (q t).2)
    (hf : ∀ a, Good E (fun t => (p t).1) a → Good H (fun t => (q t).1) (fun t => f t (a t)))
    (hg : ∀ b, Good G (fun t => (p t).2) b → Good J (fun t => (q t).2) (fun t => g t (b t)))
    {w : ∀ t, (box E G).Fiber (p t)} (hw : Good (box E G) p w) :
    Good (box H J) q (fun t => boxMap (p := p t) (q := q t) (f t) (g t) (w t)) := by
  refine box_test hp hq _ ?_ w hw
  intro a b ha hb
  simp only [boxMap_pure]
  exact good_box hq (hf _ ha) (hg _ hb)
end Maps

section SeamConstruction
variable {L : PlaneBundle ℂ X} {M : PlaneBundle ℂ Y} {A : Set X} {B : Set Y}
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

omit [CompactSpace X] [T2Space X] in
lemma good_hom (d : E.Hom L) (x : T → X) (a : ∀ t, E.Fiber (x t))
    (ha : Good E x a) : Good L x (fun t => d.linear (x t) (a t)) :=
  d.continuous.comp ha

lemma up_continuous (d : OddFamily E L) (k : OddFamily G M) (S : Set (X × Y)) :
    Along (even E L G M) (odd E L G M) (inc S) (inc S)
      (fun p => up d k p.val) := by
  intro T _ b v hv
  let p := (inc S).comp b
  let f : ∀ t, E.Fiber (p t).1 →ₗ[ℂ] L.Fiber (p t).1 := fun t => d.up.linear (p t).1
  let l : ∀ t, L.Fiber (p t).1 →ₗ[ℂ] E.Fiber (p t).1 := fun t => d.down.linear (p t).1
  let g : ∀ t, G.Fiber (p t).2 →ₗ[ℂ] M.Fiber (p t).2 := fun t => k.up.linear (p t).2
  let j : ∀ t, M.Fiber (p t).2 →ₗ[ℂ] G.Fiber (p t).2 := fun t => k.down.linear (p t).2
  have ha : Good (box E G) p (fun t => (v t).1) := hv.1
  have hb : Good (box L M) p (fun t => (v t).2) := hv.2
  have c₁ := good_map (J := G) p.continuous p.continuous f (fun _ => LinearMap.id)
    (good_hom d.up _) (fun _ h => h) ha
  have c₂ := good_map (H := L) p.continuous p.continuous (fun _ => LinearMap.id) j
    (fun _ h => h) (good_hom k.down _) hb
  have c₃ := good_map (H := E) p.continuous p.continuous (fun _ => LinearMap.id) g
    (fun _ h => h) (good_hom k.up _) ha
  have c₄ := good_map (J := M) p.continuous p.continuous l (fun _ => LinearMap.id)
    (good_hom d.down _) (fun _ h => h) hb
  constructor
  · change Good (box L G) p (fun t => (up d k (p t) (v t)).1)
    simp only [up,map_sub]
    exact good_sub p.continuous c₁ c₂
  · change Good (box E M) p (fun t => (up d k (p t) (v t)).2)
    simp only [up,map_add]
    exact good_add p.continuous c₃ c₄

def productSeam {a : Triple A} {b : Triple B} {d : OddFamily E L} {k : OddFamily G M}
    (h : Extends a d) (l : Extends b k) : Seam A B d k :=
  seamOfContinuous h l (up_continuous d k _)
end SeamConstruction

section Identifications
variable {W : Type u} [TopologicalSpace W] {J : PlaneBundle ℂ W}
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [CompactSpace W]
  [T2Space X] [T2Space Y] [T2Space Z] [T2Space W]

def boxCongr {p : X × Y} {q : Z × W}
    (f : E.Fiber p.1 ≃ₗ[ℂ] H.Fiber q.1) (g : G.Fiber p.2 ≃ₗ[ℂ] J.Fiber q.2) :
    (box E G).Fiber p ≃ₗ[ℂ] (box H J).Fiber q :=
  (coord E G p).symm.trans ((TensorProduct.congr f g).trans (coord H J q))

def boxId {f : C(X,Z)} {g : C(Y,W)}
    (i : Identification (single E) (single H) (ContinuousMap.id X) f)
    (j : Identification (single G) (single J) (ContinuousMap.id Y) g) :
    Identification (single (box E G)) (single (box H J)) (ContinuousMap.id _) (f.prodMap g) where
  e p := boxCongr (p := p) (q := (f p.1,g p.2)) (E := E) (G := G) (H := H) (J := J)
    (i.e p.1) (j.e p.2)
  cont := by
    intro T _ b v hv
    exact good_map (E := E) (G := G) (H := H) (J := J)
      b.continuous (((f.prodMap g).comp b).continuous)
      (fun t => (i.e (b t).1).toLinearMap) (fun t => (j.e (b t).2).toLinearMap)
      (i.cont ⟨_,b.continuous.fst⟩) (j.cont ⟨_,b.continuous.snd⟩) hv
  back := by
    intro T _ b v hv
    exact good_map (E := H) (G := J) (H := E) (J := G)
      (((f.prodMap g).comp b).continuous) b.continuous
      (fun t => (i.e (b t).1).symm.toLinearMap) (fun t => (j.e (b t).2).symm.toLinearMap)
      (i.back ⟨_,b.continuous.fst⟩) (j.back ⟨_,b.continuous.snd⟩) hv
end Identifications

open GluingSpec Gluing
open BundleKSpec (ofBundle)

def isoId {L : PlaneBundle ℂ X} (i : E.Iso L) :
    Identification (single E) (single L) (ContinuousMap.id _) (ContinuousMap.id _) where
  e := fiberIso i
  cont := by intro T _ b v hv; exact i.hom.continuous.comp hv
  back := by intro T _ b v hv; exact i.inv.continuous.comp hv

section
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

lemma box_eq {D : Family X} {V : Family Y} {L : PlaneBundle ℂ X} {M : PlaneBundle ℂ Y}
    (i : Represents D E) (j : Represents D L) (k : Represents V G) (l : Represents V M) :
    ofBundle (box E G) = ofBundle (box L M) := by
  obtain ⟨a⟩ := uniqueRep i j
  obtain ⟨b⟩ := uniqueRep k l
  have e : Represents (single (box E G)) (box L M) := ⟨boxId (isoId a) (isoId b)⟩
  obtain ⟨c⟩ := uniqueRep (atomRep _) e
  exact BundleK.ofBundle_iso c

variable {L : PlaneBundle ℂ X} {M : PlaneBundle ℂ Y} {A : Set X} {B : Set Y}
theorem forget_all (t : RelativeKSpec.Classes (boundary A B) → BundleKSpec.K0 (X × Y))
    (ht : ∀ (a : Triple (boundary A B)) V W,
      Represents a.E V → Represents a.F W → t (mk a) = ofBundle V - ofBundle W)
    {a : Triple A} {b : Triple B} {d : OddFamily E L} {k : OddFamily G M}
    (h : Extends a d) (l : Extends b k) (s : Seam A B d k)
    {U V : PlaneBundle ℂ X} {R S : PlaneBundle ℂ Y}
    (u : Represents a.E U) (v : Represents a.F V) (r : Represents b.E R) (w : Represents b.F S) :
    t (mk (triple d k s)) =
      (ofBundle (box U R) + ofBundle (box V S)) - (ofBundle (box V R) + ofBundle (box U S)) := by
  obtain ⟨i,j,_⟩ := h
  obtain ⟨m,n,_⟩ := l
  rw [forget_seam t ht s,box_eq (E := E) (G := G) ⟨i⟩ u ⟨m⟩ r,
    box_eq (E := L) (G := M) ⟨j⟩ v ⟨n⟩ w,box_eq (E := L) (G := G) ⟨j⟩ v ⟨m⟩ r,
    box_eq (E := E) (G := M) ⟨i⟩ u ⟨n⟩ w]
end

section Pull
def metricPull (V : VBundle ℂ Y) (g : V.Metric) (f : C(X,Y)) :
    (V.pullback f).Metric where
  inner x := g.inner (f x)
  symm x := g.symm (f x)
  add x := g.add (f x)
  smul x := g.smul (f x)
  pos x := g.pos (f x)
  continuous := by
    let U := V.pullback f
    have c := (FiberBundle.Prod.isInducing_diag U.F U.E U.F U.E).continuous
    have l := Pullback.continuous_lift V.F V.E f
    have h : Continuous (fun p : (U.sum U).Total => (⟨f p.1,p.2⟩ : (V.sum V).Total)) :=
      (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
        ((l.comp c.fst).prodMk (l.comp c.snd))
    exact g.continuous.comp h

variable {M : PlaneBundle ℂ Y}
def homPull (d : G.Hom M) (f : C(X,Y)) : (G.pullback f).Hom (M.pullback f) where
  linear x := d.linear (f x)
  continuous := by
    let V := G.pullback f
    exact (pulled M f V.proj (proj_cont V) _).mpr (good_hom d _ _
      ((pulled G f V.proj (proj_cont V) _).mp (taut V)))

def oddPull (d : OddFamily G M) (f : C(X,Y)) :
    OddFamily (G.pullback f) (M.pullback f) where
  up := homPull d.up f
  down := homPull d.down f
  g n := metricPull _ (d.g n) _
  k n := metricPull _ (d.k n) _
  adjoint x := d.adjoint (f x)

def pullLink (G : PlaneBundle ℂ Y) (f : C(X,Y)) :
    Identification (single (G.pullback f)) (single G) (ContinuousMap.id X) f where
  e _ := LinearEquiv.refl ℂ _
  cont := by intro T _ b v hv; exact (pulled G f b b.continuous v).mp hv
  back := by intro T _ b v hv; exact (pulled G f b b.continuous v).mpr hv

lemma restrict_extends {A : Set X} {B : Set Y} {a : Triple A} {b : Triple B}
    {f : C(X,Y)} {h : Set.MapsTo f A B} {d : OddFamily G M}
    (i : IsRestriction a b f h) (j : Extends b d) : Extends a (oddPull d f) := by
  obtain ⟨l,r,e⟩ := i
  obtain ⟨u,v,k⟩ := j
  let c := Gluing.Classification.chain l u
  let t := Gluing.Classification.chain r v
  refine ⟨⟨c.e,?_,?_⟩,⟨t.e,?_,?_⟩,?_⟩
  · intro T _ b w hw; exact (pulled G f b b.continuous _).mpr (c.cont b w hw)
  · intro T _ b w hw; exact c.back b w ((pulled G f b b.continuous w).mp hw)
  · intro T _ b w hw; exact (pulled M f b b.continuous _).mpr (t.cont b w hw)
  · intro T _ b w hw; exact t.back b w ((pulled M f b b.continuous w).mp hw)
  · intro x w
    exact (k ⟨_,h x.property⟩ (l.e x.val w)).trans (congrArg (v.e (f x.val)) (e x w).symm)
end Pull

def sumLink {D V : Family X} {L M : Family Y} {f : C(X,Y)}
    (i : Identification D L (ContinuousMap.id X) f)
    (j : Identification V M (ContinuousMap.id X) f) :
    Identification (whitney D V) (whitney L M) (ContinuousMap.id X) f where
  e x := (i.e x).prodCongr (j.e x)
  cont := by intro T _ b v h; exact ⟨i.cont b (fun t => (v t).1) h.1,j.cont b (fun t => (v t).2) h.2⟩
  back := by intro T _ b v h; exact ⟨i.back b (fun t => (v t).1) h.1,j.back b (fun t => (v t).2) h.2⟩

section
variable {W : Type u} [TopologicalSpace W] [CompactSpace X] [CompactSpace Y]
  [CompactSpace Z] [CompactSpace W] [T2Space X] [T2Space Y] [T2Space Z] [T2Space W]

def boxPull (H : PlaneBundle ℂ Z) (J : PlaneBundle ℂ W) (f : C(X,Z)) (g : C(Y,W)) :
    Identification (single (box (H.pullback f) (J.pullback g))) (single (box H J))
      (ContinuousMap.id _) (f.prodMap g) := boxId (pullLink H f) (pullLink J g)

lemma boxPull_eq (H : PlaneBundle ℂ Z) (J : PlaneBundle ℂ W) (f : C(X,Z)) (g : C(Y,W))
    (p : X × Y) v :
    (boxPull H J f g).e p v = coord H J (f p.1,g p.2)
      ((coord (H.pullback f) (J.pullback g) p).symm v) := by
  change coord H J (f p.1,g p.2) (TensorProduct.map LinearMap.id LinearMap.id
    ((coord (H.pullback f) (J.pullback g) p).symm v)) = _
  rw [TensorProduct.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma restrict_product {A : Set X} {B : Set Y} {C : Set Z} {D : Set W}
    {L : PlaneBundle ℂ Z} {J M : PlaneBundle ℂ W}
    {d : OddFamily H L} {k : OddFamily J M}
    (f : C(X,Z)) (g : C(Y,W)) (h : Set.MapsTo (f.prodMap g) (boundary A B) (boundary C D))
    (s : Seam A B (oddPull d f) (oddPull k g)) (t : Seam C D d k) :
    IsRestriction (triple _ _ s) (triple _ _ t) (f.prodMap g) h := by
  let i := sumLink (boxPull H J f g) (boxPull L M f g)
  let j := sumLink (boxPull L J f g) (boxPull H M f g)
  refine ⟨i,j,?_⟩
  intro p v
  let q : boundary C D := ⟨_,h p.property⟩
  change j.e p.val (s.val.e p v) = t.val.e q (i.e p.val v)
  refine (congrArg (j.e p.val) (s.property p v)).trans (Eq.trans ?_ (t.property q (i.e p.val v)).symm)
  have ei : i.e p.val v = (coord H J q.val ((coord (H.pullback f) (J.pullback g) p.val).symm v.1),
      coord L M q.val ((coord (L.pullback f) (M.pullback g) p.val).symm v.2)) :=
    Prod.ext (boxPull_eq H J f g p.val v.1) (boxPull_eq L M f g p.val v.2)
  have ej (w : (odd (H.pullback f) (L.pullback f) (J.pullback g) (M.pullback g)).V p.val) :
      j.e p.val w = (coord L J q.val ((coord (L.pullback f) (J.pullback g) p.val).symm w.1),
        coord H M q.val ((coord (H.pullback f) (M.pullback g) p.val).symm w.2)) :=
    Prod.ext (boxPull_eq L J f g p.val w.1) (boxPull_eq H M f g p.val w.2)
  erw [ei,ej]
  simp only [up,LinearEquiv.symm_apply_apply]
  rfl
end
end IndexGeometry.TOP05.ProductOperator
end
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open ProductSpec RelativeKSpec GluingSpec
open BundleGroup (Good)
open scoped TensorProduct
universe u
variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y}
  {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
set_option maxHeartbeats 700000

def flipBox (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y) :
    (box E G).Fiber p ≃ₗ[ℂ] (box G E).Fiber p.swap :=
  (coord E G p).symm.trans ((TensorProduct.comm ℂ _ _).trans (coord G E p.swap))

section
variable [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]

lemma good_flip {T : Type u} [TopologicalSpace T] (p : T → X × Y) (hp : Continuous p)
    (v : ∀ t, (box E G).Fiber (p t)) (h : Good (box E G) p v) :
    Good (box G E) (fun t => (p t).swap) (fun t => flipBox E G (p t) (v t)) := by
  refine box_test hp (continuous_swap.comp hp) (fun t => (flipBox E G (p t)).toLinearMap)
    ?_ v h
  intro a b i j
  simp only [LinearEquiv.coe_coe,flipBox,pureBox,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,TensorProduct.comm_tmul]
  exact good_box (continuous_swap.comp hp) j i

def swapMap (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y,Y × X) := ⟨Prod.swap,continuous_swap⟩

def flipId (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) :
    Identification (single (box E G)) (single (box G E)) (ContinuousMap.id _) (swapMap X Y) where
  e := flipBox E G
  cont := by intro T _ b v hv; exact good_flip b b.continuous v hv
  back := by
    intro T _ b v hv
    exact good_flip (E := G) (G := E) _ (continuous_swap.comp b.continuous) v hv

lemma good_neg {T : Type u} [TopologicalSpace T] {p : T → X} (hp : Continuous p)
    (v : ∀ t, E.Fiber (p t)) (h : Good E p v) : Good E p (fun t => -v t) := by
  obtain ⟨_,⟨R⟩⟩ := embedding E
  apply (good_iff R hp _).mpr
  simp only [map_neg]
  exact (R.ci p hp v h).neg

def minusFlip (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) :
    Identification (single (box E G)) (single (box G E)) (ContinuousMap.id _) (swapMap X Y) where
  e p := (flipBox E G p).trans (LinearEquiv.neg ℂ)
  cont := by
    intro T _ b v hv
    exact good_neg (continuous_swap.comp b.continuous) _ (good_flip b b.continuous v hv)
  back := by
    intro T _ b v hv
    exact (flipId E G).back b _ (good_neg (E := box G E) (continuous_swap.comp b.continuous) v hv)

def swapEven (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :
    Identification (even E F G H) (even G H E F) (ContinuousMap.id _) (swapMap X Y) :=
  sumLink (flipId E G) (minusFlip F H)

def swapOdd (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :
    Identification (odd E F G H) (odd G H E F) (ContinuousMap.id _) (swapMap X Y) :=
  Gluing.Classification.chain (Gluing.Classification.swap _ _)
    (sumLink (flipId E H) (flipId F G))

omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] in
lemma flipBox_apply (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y) v :
    flipBox E G p v = coord G E p.swap (TensorProduct.comm ℂ _ _ ((coord E G p).symm v)) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma swap_up (d : OddFamily E F) (k : OddFamily G H) (p : X × Y) (v : (even E F G H).V p) :
    (swapOdd E F G H).e p (up d k p v) = up k d p.swap ((swapEven E F G H).e p v) := by
  change (flipBox E H p (up d k p v).2,flipBox F G p (up d k p v).1) =
    up k d p.swap (flipBox E G p v.1,-flipBox F H p v.2)
  simp only [up,flipBox_apply,map_neg,LinearEquiv.symm_apply_apply,
    TensorProduct.map_comm,neg_neg,sub_eq_add_neg,map_add]
  rfl

lemma swap_product {d : OddFamily E F} {k : OddFamily G H} (s : Seam A B d k) (t : Seam B A k d) :
    IsRestriction (triple d k s) (triple k d t) (swapMap X Y) (fun _ i => Or.symm i) := by
  refine ⟨swapEven _ _ _ _,swapOdd _ _ _ _,?_⟩
  intro p v
  exact (congrArg ((swapOdd E F G H).e p.val) (s.property p v)).trans
    ((swap_up d k p.val v).trans (t.property ⟨p.val.swap,Or.symm p.property⟩ _).symm)

lemma extensible_product {d : OddFamily E F} {k : OddFamily G H} (s : Seam A B d k)
    (h : ∀ p : X × Y, Function.Bijective (operator d p.1) ∨ Function.Bijective (operator k p.2)) :
    Gluing.Classification.Extensible (triple d k s) := by
  let L := fun p => LinearEquiv.ofBijective (upLinear d k p) (invertible d k p (h p))
  let V := even E F G H
  let U := odd E F G H
  have c : Along V U (ContinuousMap.id _) (ContinuousMap.id _) (fun p => L p) := by
    intro T _ b v hv
    let t : C(T, (Set.univ : Set (X × Y))) :=
      ⟨fun z => ⟨b z,Set.mem_univ _⟩,b.continuous.subtype_mk _⟩
    exact up_continuous d k Set.univ t v hv
  refine ⟨⟨L,c,?_⟩, fun p v => (s.property p v).symm⟩
  intro T _ b v hv
  let t : C(T, (Set.univ : Set (X × Y))) :=
    ⟨fun z => ⟨b z,Set.mem_univ _⟩,b.continuous.subtype_mk _⟩
  exact inverse_family (D := V) (V := U) (A := Set.univ)
    (.sum (.atom _) (.atom _)) (.sum (.atom _) (.atom _))
    (fun x => L x.val) (up_continuous d k Set.univ) t v hv
end

def Computes (m : Product.{u}) : Prop :=
  ∀ (P Q : Pair.{u}) (a : Triple P.sub) (b : Triple Q.sub)
    {E F : PlaneBundle ℂ P.space} {G H : PlaneBundle ℂ Q.space}
    (d : OddFamily E F) (k : OddFamily G H), Extends a d → Extends b k →
    ∀ s : Seam P.sub Q.sub d k, m P Q (mk a) (mk b) = mk (triple d k s)

lemma natural {m : Product.{u}} (c : Computes m) (P Q R S : Pair.{u})
    (f : C(P.space,R.space)) (h : Set.MapsTo f P.sub R.sub)
    (g : C(Q.space,S.space)) (l : Set.MapsTo g Q.sub S.sub) (a : K R) (b : K S) :
    m P Q (pullback P R f h a) (pullback Q S g l b) =
    pullback (prod P Q) (prod R S) (f.prodMap g)
      (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (m R S a b) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨u,i⟩ := restrict_exists a f h
  obtain ⟨v,j⟩ := restrict_exists b g l
  obtain ⟨E,F,d,hd⟩ := extension R a
  obtain ⟨G,H,k,hk⟩ := extension S b
  have r := restrict_extends i hd
  have t := restrict_extends j hk
  change m P Q (pullback P R f h (mk a)) (pullback Q S g l (mk b)) = pullback (prod P Q) (prod R S) (f.prodMap g) (fun _ i => Or.imp (fun j => h j) (fun j => l j) i) (m R S (mk a) (mk b))
  rw [(pullback_iff P R f h a _).mpr ⟨u,i,rfl⟩,(pullback_iff Q S g l b _).mpr ⟨v,j,rfl⟩,
    c P Q u v _ _ r t (productSeam r t),c R S a b d k hd hk (productSeam hd hk)]
  symm
  apply (pullback_iff _ _ _ _ _ _).mpr
  exact ⟨_,restrict_product f g _ (productSeam r t) (productSeam hd hk),rfl⟩

lemma symmetry {m : Product.{u}} (c : Computes m) (P Q : Pair.{u}) (a : K P) (b : K Q) :
    m P Q a b = pullback (prod P Q) (prod Q P) ⟨Prod.swap,continuous_swap⟩
      (fun _ i => Or.symm i) (m Q P b a) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨E,F,d,hd⟩ := extension P a
  obtain ⟨G,H,k,hk⟩ := extension Q b
  change m P Q (mk a) (mk b) = pullback (prod P Q) (prod Q P) (swapMap _ _) (fun _ i => Or.symm i) (m Q P (mk b) (mk a))
  rw [c P Q a b d k hd hk (productSeam hd hk),c Q P b a k d hk hd (productSeam hk hd)]
  symm
  apply (pullback_iff _ _ _ _ _ _).mpr
  exact ⟨_,swap_product (productSeam hd hk) (productSeam hk hd),rfl⟩

open Gluing Gluing.Classification

structure Generator (P : Pair.{u}) where
  a : Triple P.sub
  pos : PlaneBundle ℂ P.space
  neg : PlaneBundle ℂ P.space
  d : OddFamily pos neg
  ext : Extends a d

variable {P Q : Pair.{u}}

lemma gen_exists (P : Pair.{u}) (a : Triple P.sub) : ∃ g : Generator P, g.a = a := by
  obtain ⟨E,F,d,h⟩ := extension P a
  exact ⟨⟨a,E,F,d,h⟩,rfl⟩

def raw (a : Generator P) (b : Generator Q) : Triple (prod P Q).sub :=
  triple a.d b.d (productSeam a.ext b.ext)

def idx (P : Pair.{u}) : K P ≃ relative P.sub P.closed := (gluing P.sub P.closed).choose

lemma idx_add (P : Pair.{u}) (a b : K P) : idx P (add a b) = idx P a + idx P b :=
  (gluing P.sub P.closed).choose_spec.choose_spec.2.1 a b

lemma idx_graph (P : Pair.{u}) (a : Triple P.sub) : Graph P.closed a (idx P (mk a)) :=
  ((gluing P.sub P.closed).choose_spec.choose_spec.2.2.2 a _).mp rfl

lemma idx_zero (P : Pair.{u}) {a : Triple P.sub} (e : Extensible a) : idx P (mk a) = 0 :=
  vanishes P.closed (idx_graph P a) e

/-- Two local tasks suffice for descent via the stable extension
criterion. The sum witness has to represent the exact direct sum triple. -/
def Distributes : Prop :=
  ∀ {P Q : Pair.{u}} (a a' : Generator P) (b : Generator Q), ∃ c : Generator P,
    c.a = directSum a.a a'.a ∧
    mk (raw c b) = add (mk (raw a b)) (mk (raw a' b))

def KillsExtensions : Prop :=
  ∀ {P Q : Pair.{u}} (a : Generator P) (b : Generator Q),
    Extensible a.a → idx (prod P Q) (mk (raw a b)) = 0

lemma stable_zero (d : Distributes.{u}) (k : KillsExtensions.{u})
    (a : Generator P) (b : Generator Q) (h : StableExt a.a) :
    idx (prod P Q) (mk (raw a b)) = 0 := by
  obtain ⟨D,i,e⟩ := h
  obtain ⟨g,hg⟩ := gen_exists P (neutral P.sub D i)
  obtain ⟨c,hc,s⟩ := d a g b
  have z := k c b (by rw [hc,hg]; exact e)
  rw [s,idx_add,k g b (by rw [hg]; exact neutralExt D i),add_zero] at z
  exact z

lemma independent_left (d : Distributes.{u}) (k : KillsExtensions.{u})
    (a a' : Generator P) (b : Generator Q) (h : mk a.a = mk a'.a) :
    mk (raw a b) = mk (raw a' b) := by
  let w := (idx P).symm (-(idx P (mk a.a)))
  obtain ⟨t,ht⟩ : ∃ t : Triple P.sub, mk t = w := Quotient.exists_rep w
  obtain ⟨g,hg⟩ := gen_exists P t
  have key (x : Generator P) (hx : mk x.a = mk a.a) :
      idx (prod P Q) (mk (raw x b)) + idx (prod P Q) (mk (raw g b)) = 0 := by
    obtain ⟨c,hc,s⟩ := d x g b
    have z : idx P (mk c.a) = 0 := by
      rw [hc,hg]
      change idx P (add (mk x.a) (mk t)) = 0
      rw [idx_add,hx,ht,show idx P w = _ from (idx P).apply_symm_apply _,add_neg_cancel]
    have hg' := idx_graph P c.a
    rw [z] at hg'
    rw [← idx_add,← s]
    exact stable_zero d k c b (detects P.closed hg')
  exact (idx _).injective (add_right_cancel ((key a rfl).trans (key a' h.symm).symm))

def twist (P Q : Pair.{u}) :=
  pullback (prod P Q) (prod Q P) (swapMap _ _) (fun _ i => Or.symm i)

lemma raw_swap (a : Generator P) (b : Generator Q) :
    mk (raw a b) = twist P Q (mk (raw b a)) := by
  symm
  apply (pullback_iff _ _ _ _ _ _).mpr
  exact ⟨_,swap_product (productSeam a.ext b.ext) (productSeam b.ext a.ext),rfl⟩

lemma independent (d : Distributes.{u}) (k : KillsExtensions.{u})
    (a a' : Generator P) (b b' : Generator Q) (h : mk a.a = mk a'.a) (i : mk b.a = mk b'.a) :
    mk (raw a b) = mk (raw a' b') := by
  rw [independent_left d k a a' b h,raw_swap a' b,raw_swap a' b',
    independent_left d k b b' a' i]

def representative (P : Pair.{u}) (a : K P) : Generator P :=
  (gen_exists P (Quotient.out a)).choose

lemma repr_class (P : Pair.{u}) (a : K P) : mk (representative P a).a = a :=
  (congrArg mk (gen_exists P (Quotient.out a)).choose_spec).trans (Quotient.out_eq _)

def multiply : Product.{u} := fun P Q a b =>
  mk (raw (representative P a) (representative Q b))

lemma computes (d : Distributes.{u}) (k : KillsExtensions.{u}) : Computes multiply.{u} := by
  intro P Q a b E F G H l r i j s
  let u : Generator P := ⟨a,E,F,l,i⟩
  let v : Generator Q := ⟨b,G,H,r,j⟩
  rw [seam_unique s (productSeam i j)]
  exact independent d k (representative P (mk a)) u (representative Q (mk b)) v
    (repr_class _ _) (repr_class _ _)

lemma pullback_add (P Q : Pair.{u}) (f : C(P.space,Q.space)) (h : Set.MapsTo f P.sub Q.sub)
    (a b : K Q) :
    pullback P Q f h (add a b) = add (pullback P Q f h a) (pullback P Q f h b) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨v,i⟩ := restrict_exists a f h
  obtain ⟨w,j⟩ := restrict_exists b f h
  change pullback P Q f h (mk (directSum a b)) =
    add (pullback P Q f h (mk a)) (pullback P Q f h (mk b))
  rw [(pullback_iff P Q f h a _).mpr ⟨v,i,rfl⟩,(pullback_iff P Q f h b _).mpr ⟨w,j,rfl⟩]
  obtain ⟨l,r,e⟩ := i
  obtain ⟨s,t,g⟩ := j
  apply (pullback_iff _ _ _ _ _ _).mpr
  exact ⟨directSum v w,⟨sumLink l s,sumLink r t,fun x z => Prod.ext (e x z.1) (g x z.2)⟩,rfl⟩

lemma computes_raw {m : Product.{u}} (c : Computes m) (a : Generator P) (b : Generator Q) :
    m P Q (mk a.a) (mk b.a) = mk (raw a b) :=
  c P Q a.a b.a a.d b.d a.ext b.ext (productSeam a.ext b.ext)

lemma bilinear_left {m : Product.{u}} (c : Computes m) (d : Distributes.{u})
    (P Q : Pair.{u}) (a b : K P) (l : K Q) :
    m P Q (add a b) l = add (m P Q a l) (m P Q b l) := by
  let x := representative P a
  let y := representative P b
  let z := representative Q l
  obtain ⟨g,h,s⟩ := d x y z
  have e : mk g.a = add a b := by
    rw [h]
    exact congrArg₂ add (repr_class P a) (repr_class P b)
  rw [← e,← repr_class Q l,computes_raw c g z,s,← computes_raw c x z,← computes_raw c y z]
  exact congrArg₂ add (congrArg (fun u => m P Q u (mk z.a)) (repr_class P a))
    (congrArg (fun u => m P Q u (mk z.a)) (repr_class P b))

def Associates (m : Product.{u}) : Prop :=
  ∀ P Q R a b c, m (prod P Q) R (m P Q a b) c =
    pullback (prod (prod P Q) R) (prod P (prod Q R))
      ⟨fun p => (p.1.1,p.1.2,p.2), by fun_prop⟩
      (fun _ i => or_assoc.mp i) (m P (prod Q R) a (m Q R b c))

theorem assembleLaws (d : Distributes.{u}) (k : KillsExtensions.{u}) (a : Associates multiply.{u}) :
    productType.{u} := by
  have c := computes d k
  refine ⟨multiply,pullback,extension,?_,pullback_iff,bilinear_left c d,?_,natural c,symmetry c,a,?_⟩
  · intro P Q u v E F G H r s i j
    exact ⟨⟨productSeam i j⟩,c _ _ u v r s i j⟩
  · intro P Q u v w
    erw [symmetry c P Q u (add v w),bilinear_left c d,pullback_add,symmetry c P Q u v,
      symmetry c P Q u w]
  · choose t ht using forget_exists.{u}
    refine ⟨t,ht,?_⟩
    intro P Q u v E F G H i j l r
    obtain ⟨_,_,f,h⟩ := extension P u
    obtain ⟨_,_,g,q⟩ := extension Q v
    rw [c P Q u v f g h q (productSeam h q)]
    exact forget_all _ (ht (prod P Q)) h q _ i j l r
end IndexGeometry.TOP05.ProductOperator
end
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open ProductSpec RelativeKSpec GluingSpec
open BundleGroup (Good)
open scoped TensorProduct
universe u
variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y}
  {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
set_option maxHeartbeats 700000
open Transport
open BundleGroup (Vec)
variable {T : Type u} [TopologicalSpace T]
lemma metric_cont (g : E.Metric) (x : T → X) (hx : Continuous x)
    (v w : ∀ t, E.Fiber (x t)) (hv : Good E x v) (hw : Good E x w) :
    Continuous (fun t => E.inner g (x t) (v t) (w t)) := by
  let r := E.rank.comp ⟨x,hx⟩
  apply local_rank r
  intro n
  let y : Level r n → Level E.rank n := fun z => ⟨x z.val,z.property⟩
  let V := E.part n
  have h : Continuous (fun z : Level r n =>
      (⟨y z,atLevel E n (y z) (w z.val),atLevel E n (y z) (v z.val)⟩ : (V.sum V).Total)) :=
    (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
      (((level_cont E n y (fun z => w z.val)).mp (hw.comp continuous_subtype_val)).prodMk
        ((level_cont E n y (fun z => v z.val)).mp (hv.comp continuous_subtype_val)))
  apply ((g n).continuous.comp h).congr
  have eq (p : Level E.rank n) (u v : E.Fiber p.val) :
      (g n).inner p (atLevel E n p v) (atLevel E n p u) = E.inner g p.val u v := by
    obtain ⟨p,hp⟩ := p
    subst n
    rfl
  exact fun z => eq (y z) _ _

def probes {n : ℕ} (R : Embedding E n) (g : E.Metric) (x : X) :
    E.Fiber x →ₗ[ℂ] Vec n where
  toFun v j := E.inner g x v (R.p x (Pi.single j 1))
  map_add' := by intro v w; funext j; exact (g _).add _ _ _ _
  map_smul' := by intro r v; funext j; exact (g _).smul _ _ _ _


lemma probe_inj {n : ℕ} (R : Embedding E n) (g : E.Metric) (x : X) :
    Function.Injective (probes R g x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  let l : E.Fiber x →ₗ[ℂ] ℂ := {
    toFun := fun w => E.inner g x w v
    map_add' := fun _ _ => (g _).add _ _ _ _
    map_smul' := fun _ _ => (g _).smul _ _ _ _ }
  have z : l.comp (R.p x) = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    have e : E.inner g x v (R.p x (Pi.single j 1)) = 0 := congrFun h j
    exact ((g _).symm ⟨x,rfl⟩ _ _).symm.trans
      ((congrArg star e).trans (star_zero ℂ))
  have t : l (R.p x (R.i x v)) = 0 := DFunLike.congr_fun z _
  rw [R.left] at t
  exact (metricCore E g x).definite v t

lemma adjoint_exists {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (c : InnerProductSpace.Core ℂ U) (d : InnerProductSpace.Core ℂ V)
    (f : U →ₗ[ℂ] V) :
    ∃ l : V →ₗ[ℂ] U, (∀ v w, d.inner w (f v) = c.inner (l w) v) ∧
      ∀ v w, d.inner (f v) w = c.inner v (l w) := by
  let := c.toNormedAddCommGroup
  let := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ U := .ofCore c.toCore
  let : InnerProductSpace ℂ V := .ofCore d.toCore
  exact ⟨LinearMap.adjoint f,fun v w => (LinearMap.adjoint_inner_left f v w).symm,
    fun v w => (LinearMap.adjoint_inner_right f v w).symm⟩

lemma good_pairings [CompactSpace X] [T2Space X] (g : E.Metric) (x : T → X) (hx : Continuous x)
    (w : ∀ t, E.Fiber (x t))
    (h : ∀ a, Good E x a → Continuous (fun t => E.inner g (x t) (w t) (a t))) :
    Good E x w := by
  obtain ⟨n,⟨R⟩⟩ := embedding E
  let P := fun t => (R.i (x t)).comp (R.p (x t))
  let J := fun t => (probes R g (x t)).comp (R.p (x t))
  apply (good_iff R hx _).mpr
  apply detect P J
  · intro v
    exact R.ci x hx _ (R.cp x hx (fun _ => v) continuous_const)
  · intro v
    apply continuous_pi
    intro j
    exact metric_cont g x hx _ _ (R.cp x hx (fun _ => v) continuous_const)
      (R.cp x hx (fun _ => Pi.single j 1) continuous_const)
  · intro t
    obtain ⟨l,hl⟩ := (probes R g (x t)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (probe_inj R g _))
    exact ⟨(R.i (x t)).comp l,fun v =>
      congrArg (R.i (x t)) (DFunLike.congr_fun hl (R.p (x t) v))⟩
  · intro t
    exact congrArg (R.i (x t)) (R.left _ _)
  · have eq : (fun t => J t (R.i (x t) (w t))) = fun t => probes R g (x t) (w t) :=
      funext fun t => congrArg (probes R g (x t)) (R.left _ _)
    rw [eq]
    exact continuous_pi fun j => h _ (R.cp x hx (fun _ => Pi.single j 1) continuous_const)

theorem pair_with_adjoint [CompactSpace X] [T2Space X]
    (g : E.Metric) (k : F.Metric) (f : E.Hom F) :
    ∃ l : F.Hom E, ∀ x v w, F.inner k x (f.linear x v) w = E.inner g x v (l.linear x w) := by
  choose l hl el using fun x => adjoint_exists (metricCore E g x) (metricCore F k x)
    (show E.Fiber x →ₗ[ℂ] F.Fiber x from f.linear x)
  refine ⟨⟨l,?_⟩,hl⟩
  apply good_pairings g F.proj (proj_cont F) (fun p => l (F.proj p) (F.vector p))
  intro a ha
  exact (metric_cont k F.proj (proj_cont F) F.vector _ (taut F)
    (good_hom f _ _ ha)).congr fun p => el _ _ _

open scoped unitInterval
open Gluing Gluing.Classification
def cyl (X : Type u) [TopologicalSpace X] : C(X × I,X) := ⟨Prod.fst,continuous_fst⟩

def endId {D : Family X} {V : Family (X × I)}
    (l : Identification V D (ContinuousMap.id _) (cyl X)) (t : I) :
    Identification D V (ContinuousMap.id _) (endpoint X t) where
  e x := (l.e (x,t)).symm
  cont := by intro T _ b v h; exact l.back ((endpoint X t).comp b) v h
  back := by intro T _ b v h; exact l.cont ((endpoint X t).comp b) v h

lemma path_seam [T2Space X] [CompactSpace X] {D V : Family X}
    (d : Presented D) (v : Presented V)
    (s : I → Identification D V (inc A) (inc A))
    (c : ∀ {T : Type u} [TopologicalSpace T] (b : C(T,A)) (r : C(T,I))
      (w : ∀ t, D.V (b t).val), D.test ((inc A).comp b) w →
      V.test ((inc A).comp b) (fun t => (s (r t)).e (b t) (w t))) :
    mk (⟨D,V,d,v,s 0⟩ : Triple A) = mk (⟨D,V,d,v,s 1⟩ : Triple A) := by
  let S := (cyl X) ⁻¹' A
  obtain ⟨a,i,j,_⟩ := restrict_exists (A := S) (⟨D,V,d,v,s 0⟩ : Triple A)
    (cyl X) (fun _ h => h)
  let e := fun x : S => (i.e x.val).trans (((s x.val.2).e ⟨x.val.1,x.property⟩).trans
    (j.e x.val).symm)
  have he : Along a.E a.F (inc S) (inc S) (fun x => e x) := by
    intro T _ b w hw
    let q := (inc S).comp b
    let p : C(T,A) := ⟨fun t => ⟨(b t).val.1,(b t).property⟩,q.continuous.fst.subtype_mk _⟩
    exact j.back q _ (c p ⟨_,q.continuous.snd⟩ _ (i.cont q w hw))
  let a' : Triple S := ⟨a.E,a.F,a.even,a.odd,⟨e,he,inverse_family a.even a.odd e he⟩⟩
  have h (t : I) : IsRestriction (⟨D,V,d,v,s t⟩ : Triple A) a' (endpoint X t) (fun _ h => h) := by
    refine ⟨endId i t,endId j t,?_⟩
    intro x w
    exact congrArg (fun u => (j.e (x.val,t)).symm ((s t).e x u))
      ((i.e (x.val,t)).apply_symm_apply w).symm
  exact Quotient.sound (Rel.path ⟨a',h 0,h 1⟩)

def mix {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (f g : U →ₗ[ℂ] V) (t : I) : U →ₗ[ℂ] V :=
  (1 - (t.val : ℂ)) • f + (t.val : ℂ) • g

section
variable [T2Space X] [CompactSpace X]

lemma good_mix (f g : E.Hom F) (x : T → X) (hx : Continuous x) (r : C(T,I))
    (w : ∀ t, E.Fiber (x t)) (h : Good E x w) :
    Good F x (fun t => mix (f.linear (x t)) (g.linear (x t)) (r t) (w t)) := by
  obtain ⟨_,⟨R⟩⟩ := embedding F
  have cr : Continuous (fun t => ((r t).val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp r.continuous)
  apply (good_iff R hx _).mpr
  let l : ∀ t, F.Fiber (x t) := fun t => f.linear (x t) (w t)
  let k : ∀ t, F.Fiber (x t) := fun t => g.linear (x t) (w t)
  change Continuous (fun t => R.i (x t)
    ((1 - ((r t).val : ℂ)) • l t + ((r t).val : ℂ) • k t))
  simp only [map_add,map_smul]
  exact ((continuous_const.sub cr).smul (R.ci x hx l (good_hom f x _ h))).add
    (cr.smul (R.ci x hx k (good_hom g x _ h)))

def mixHom (f g : E.Hom F) (t : I) : E.Hom F where
  linear x := mix (f.linear x) (g.linear x) t
  continuous := good_mix f g E.proj (proj_cont E) (ContinuousMap.const _ t) _ (taut E)

omit [T2Space X] [CompactSpace X] in
lemma inner_mix (g : E.Metric) (x : X) (u v w : E.Fiber x) (t : I) :
    E.inner g x ((1 - (t.val : ℂ)) • u + (t.val : ℂ) • v) w =
      (1 - (t.val : ℂ)) * E.inner g x u w + (t.val : ℂ) * E.inner g x v w := by
  unfold PlaneBundle.inner
  rw [(g _).add,(g _).smul,(g _).smul]

omit [T2Space X] [CompactSpace X] in
lemma inner_mix_right (g : E.Metric) (x : X) (u v w : E.Fiber x) (t : I) :
    E.inner g x w ((1 - (t.val : ℂ)) • u + (t.val : ℂ) • v) =
      (1 - (t.val : ℂ)) * E.inner g x w u + (t.val : ℂ) * E.inner g x w v := by
  have e (a : E.Fiber x) : E.inner g x w a = star (E.inner g x a w) :=
    ((g _).symm ⟨x,rfl⟩ w a).symm
  rw [e,inner_mix,e u,e v,star_add,star_mul',star_mul',star_sub,star_one]
  simp

def deform (d : OddFamily E F) (f : E.Hom F) (l : F.Hom E)
    (h : ∀ x v w, F.inner d.k x (f.linear x v) w = E.inner d.g x v (l.linear x w))
    (t : I) : OddFamily E F where
  g := d.g
  k := d.k
  up := mixHom d.up f t
  down := mixHom d.down l t
  adjoint x v w := by
    exact (inner_mix d.k x (d.up.linear x v) (f.linear x v) w t).trans
      ((congrArg₂ (· + ·) (congrArg ((1 - (t.val : ℂ)) * ·) (d.adjoint x v w))
        (congrArg ((t.val : ℂ) * ·) (h x v w))).trans
        (inner_mix_right d.g x (d.down.linear x w) (l.linear x w) v t).symm)

lemma mix_zero {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (f g : U →ₗ[ℂ] V) : mix f g 0 = f := by simp [mix]

lemma mix_one {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (f g : U →ₗ[ℂ] V) : mix f g 1 = g := by simp [mix]

lemma deform_zero (d : OddFamily E F) (f : E.Hom F) (l : F.Hom E) (h) :
    deform d f l h 0 = d := by
  have e {V W : PlaneBundle ℂ X} (u v : V.Hom W) : mixHom u v 0 = u := by
    cases u
    simp only [mixHom,mix_zero]
    rfl
  simp only [deform,e]

omit [CompactSpace X] [T2Space X] in
lemma global_extension {a : Triple A} {d : OddFamily E F} (h : Extends a d)
    (e : Extensible a) : ∃ f : E.Hom F, (∀ x, Function.Bijective (f.linear x)) ∧
      ∀ x : A, ∀ v, f.linear x.val v = d.up.linear x.val v := by
  obtain ⟨i,j,c⟩ := h
  obtain ⟨u,k⟩ := e
  let g := fun x => (i.e x).symm.trans ((u.e x).trans (j.e x))
  have cg : Along (single E) (single F) (ContinuousMap.id _) (ContinuousMap.id _) (fun x => g x) :=
    by intro T _ b v hv; exact j.cont b _ (u.cont b _ (i.back b v hv))
  refine ⟨⟨fun x => (g x).toLinearMap,?_⟩,fun x => (g x).bijective,?_⟩
  · exact cg ⟨E.proj,proj_cont E⟩ E.vector (taut E)
  · intro x v
    obtain ⟨w,rfl⟩ := (i.e x.val).surjective v
    exact (congrArg (fun z => j.e x.val (u.e x.val z)) ((i.e x.val).symm_apply_apply w)).trans
      ((congrArg (j.e x.val) (k x w)).trans (c x w).symm)

lemma deform_extends {a : Triple A} {d : OddFamily E F} (e : Extends a d)
    (f : E.Hom F) (l : F.Hom E) (h) (k : ∀ x : A, ∀ v, f.linear x.val v = d.up.linear x.val v)
    (t : I) : Extends a (deform d f l h t) := by
  obtain ⟨i,j,r⟩ := e
  refine ⟨i,j,?_⟩
  intro x v
  let w : E.Fiber x.val := i.e x.val v
  change (1 - (t.val : ℂ)) • d.up.linear x.val w + (t.val : ℂ) • f.linear x.val w = _
  rw [k x w,← add_smul,sub_add_cancel,one_smul]
  exact r x v

variable [T2Space Y] [CompactSpace Y]
lemma deform_cont (d : OddFamily E F) (f' : E.Hom F) (l' : F.Hom E) (h)
    (k : OddFamily G H) (S : Set (X × Y)) (b : C(T,S)) (r : C(T,I))
    (v : ∀ t, (even E F G H).V (b t).val)
    (hv : (even E F G H).test ((inc S).comp b) v) :
    (odd E F G H).test ((inc S).comp b)
      (fun t => up (deform d f' l' h (r t)) k (b t).val (v t)) := by
  let p := (inc S).comp b
  let f : ∀ t, E.Fiber (p t).1 →ₗ[ℂ] F.Fiber (p t).1 := fun t => (deform d f' l' h (r t)).up.linear (p t).1
  let l : ∀ t, F.Fiber (p t).1 →ₗ[ℂ] E.Fiber (p t).1 := fun t => (deform d f' l' h (r t)).down.linear (p t).1
  let g : ∀ t, G.Fiber (p t).2 →ₗ[ℂ] H.Fiber (p t).2 := fun t => k.up.linear (p t).2
  let j : ∀ t, H.Fiber (p t).2 →ₗ[ℂ] G.Fiber (p t).2 := fun t => k.down.linear (p t).2
  have ha : Good (box E G) p (fun t => (v t).1) := hv.1
  have hb : Good (box F H) p (fun t => (v t).2) := hv.2
  have c₁ := good_map (J := G) p.continuous p.continuous f (fun _ => LinearMap.id)
    (good_mix d.up f' _ p.continuous.fst r) (fun _ h => h) ha
  have c₂ := good_map (H := F) p.continuous p.continuous (fun _ => LinearMap.id) j
    (fun _ h => h) (good_hom k.down _) hb
  have c₃ := good_map (H := E) p.continuous p.continuous (fun _ => LinearMap.id) g
    (fun _ h => h) (good_hom k.up _) ha
  have c₄ := good_map (J := H) p.continuous p.continuous l (fun _ => LinearMap.id)
    (good_mix d.down l' _ p.continuous.fst r) (fun _ h => h) hb
  constructor
  · change Good (box F G) p (fun t => (up (deform d f' l' h (r t)) k (p t) (v t)).1)
    simp only [up,map_sub]
    exact good_sub p.continuous c₁ c₂
  · change Good (box E H) p (fun t => (up (deform d f' l' h (r t)) k (p t) (v t)).2)
    simp only [up,map_add]
    exact good_add p.continuous c₃ c₄

lemma zero_product {a : Triple A} {b : Triple B} {d : OddFamily E F} {k : OddFamily G H}
    (hd : Extends a d) (hk : Extends b k) (e : Extensible a) :
    ∃ c : Triple (boundary A B), Extensible c ∧
      mk (triple d k (productSeam hd hk)) = mk c := by
  obtain ⟨f,hf,same⟩ := global_extension hd e
  obtain ⟨l,h⟩ := pair_with_adjoint d.g d.k f
  let s := fun t => productSeam (deform_extends hd f l h same t) hk
  let c := fun t => triple (deform d f l h t) k (s t)
  refine ⟨c 1,extensible_product (s 1) ?_,?_⟩
  · intro p
    left
    apply operator_bijective
    change Function.Bijective (mix (d.up.linear p.1) (f.linear p.1) 1)
    rw [mix_one]
    exact hf _
  · have path : mk (c 0) = mk (c 1) :=
      path_seam (D := even E F G H) (V := odd E F G H) (A := boundary A B)
        (.sum (.atom _) (.atom _)) (.sum (.atom _) (.atom _)) (fun t => (s t).val)
        (by intro T _ b r v hv; exact deform_cont d f l h k _ b r v hv)
    refine Eq.trans ?_ path
    have eq {u : OddFamily E F} (hu : u = d) (s : Seam A B u k) :
        triple d k (productSeam hd hk) = triple u k s := by
      subst u
      rw [seam_unique s (productSeam hd hk)]
    exact congrArg mk (eq (deform_zero d f l h) (s 0))
end

theorem killsExtensions : KillsExtensions.{u} := by
  intro P Q a b e
  obtain ⟨c,hc,eq⟩ := zero_product a.ext b.ext e
  change idx (prod P Q) (mk (triple a.d b.d (productSeam a.ext b.ext))) = 0
  erw [eq]
  exact idx_zero _ hc
end IndexGeometry.TOP05.ProductOperator
end
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open ProductSpec RelativeKSpec GluingSpec
open BundleGroup (Good)
open scoped TensorProduct
universe u
variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y}
  {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
set_option maxHeartbeats 700000
open Transport JointTopology
open BundleGroup (join parts joinCont)

/-- Package a continuous family of forms (conjugate-linear first convention)
as a metric on the rank strata. -/
def formMetric (E : PlaneBundle ℂ X) (h : ∀ x, E.Fiber x → E.Fiber x → ℂ)
    (s : ∀ x v w, star (h x v w) = h x w v)
    (a : ∀ x v w z, h x v (w + z) = h x v w + h x v z)
    (m : ∀ x v r w, h x v (r • w) = r * h x v w)
    (p : ∀ x v, v ≠ 0 → 0 < RCLike.re (h x v v))
    (c : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
      ∀ v w, Good E x v → Good E x w → Continuous (fun t => h (x t) (v t) (w t))) :
    E.Metric := fun n => {
  inner := fun x v w => h x.val ((atLevel E n x).symm v) ((atLevel E n x).symm w)
  symm := fun x v w => s _ _ _
  add := by intro x v w z; rw [map_add,a]
  smul := by intro x v r w; rw [map_smul,m]
  pos := fun x v hv => p _ _ ((map_ne_zero_iff _ (atLevel E n x).symm.injective).mpr hv)
  continuous := by
    let V := E.part n
    let x := fun t : (V.sum V).Total => t.1
    have hx : Continuous x := FiberBundle.continuous_proj _ _
    have y := (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
    apply c (fun t => (x t).val) (continuous_subtype_val.comp hx)
    · apply (level_cont E n x _).mpr
      exact y.fst.congr fun t => congrArg (fun a => (⟨x t,a⟩ : V.Total)) ((atLevel E n (x t)).apply_symm_apply t.2.1).symm
    · apply (level_cont E n x _).mpr
      exact y.snd.congr fun t => congrArg (fun a => (⟨x t,a⟩ : V.Total)) ((atLevel E n (x t)).apply_symm_apply t.2.2).symm }

def sumMetric (g : E.Metric) (k : F.Metric) : (E.sum F).Metric :=
  let h := fun x (u v : (E.sum F).Fiber x) =>
    (metricCore E g x).inner ((join E F x).symm u).1 ((join E F x).symm v).1 +
    (metricCore F k x).inner ((join E F x).symm u).2 ((join E F x).symm v).2
  formMetric _ h (by
    intro x v w
    unfold h
    rw [star_add]
    exact congrArg₂ (· + ·) ((g _).symm ⟨x,rfl⟩ _ _) ((k _).symm ⟨x,rfl⟩ _ _))
    (by
      intro x v w z
      unfold h
      rw [map_add]
      simp only [Prod.fst_add,Prod.snd_add]
      rw [add_add_add_comm]
      exact congrArg₂ (· + ·) ((g _).add ⟨x,rfl⟩ _ _ _) ((k _).add ⟨x,rfl⟩ _ _ _)
      ) (by
      intro x v r w
      unfold h
      rw [map_smul,mul_add]
      exact congrArg₂ (· + ·) ((g _).smul ⟨x,rfl⟩ _ r _) ((k _).smul ⟨x,rfl⟩ _ r _))
    (by
      intro x v hv
      unfold h
      rw [map_add]
      let u := (join E F x).symm v
      by_cases e : u.1 = 0
      · have t : u.2 ≠ 0 := fun z =>
          hv ((map_eq_zero_iff _ (join E F x).symm.injective).mp (Prod.ext e z))
        exact add_pos_of_nonneg_of_pos ((metricCore E g x).re_inner_nonneg _)
          ((k _).pos ⟨x,rfl⟩ _ t)
      · exact add_pos_of_pos_of_nonneg ((g _).pos ⟨x,rfl⟩ _ e)
          ((metricCore F k x).re_inner_nonneg _))
    (by
      intro T _ x hx v w hv hw
      obtain ⟨i,j⟩ := (parts E F x hx v).mp hv
      obtain ⟨l,r⟩ := (parts E F x hx w).mp hw
      exact (metric_cont g x hx _ _ l i).add (metric_cont k x hx _ _ r j))


lemma sum_inner (g : E.Metric) (k : F.Metric) (x : X) (v w : (E.sum F).Fiber x) :
    (E.sum F).inner (sumMetric g k) x v w =
      E.inner g x ((join E F x).symm v).1 ((join E F x).symm w).1 +
      F.inner k x ((join E F x).symm v).2 ((join E F x).symm w).2 := rfl

variable {L M : PlaneBundle ℂ X}

def sumHom (f : E.Hom F) (g : L.Hom M) : (E.sum L).Hom (F.sum M) where
  linear x := (join F M x).toLinearMap.comp
    (((show E.Fiber x →ₗ[ℂ] F.Fiber x from f.linear x).prodMap
      (show L.Fiber x →ₗ[ℂ] M.Fiber x from g.linear x)).comp
      (join E L x).symm.toLinearMap)
  continuous := by
    let V := E.sum L
    have c := (parts E L V.proj (proj_cont V) V.vector).mp (taut V)
    exact (joinCont F M V.proj (proj_cont V) _ _).mpr
      ⟨good_hom f _ _ c.1,good_hom g _ _ c.2⟩

lemma sum_eval (f : E.Hom F) (g : L.Hom M) (x : X) (v : (E.sum L).Fiber x) :
    (join F M x).symm ((sumHom f g).linear x v) =
      (f.linear x ((join E L x).symm v).1,g.linear x ((join E L x).symm v).2) :=
  (join F M x).symm_apply_apply _

def sumOdd (d : OddFamily E F) (e : OddFamily L M) : OddFamily (E.sum L) (F.sum M) where
  g := sumMetric d.g e.g
  k := sumMetric d.k e.k
  up := sumHom d.up e.up
  down := sumHom d.down e.down
  adjoint x v w := by
    erw [sum_inner d.k e.k x _ w, sum_inner d.g e.g x v _, sum_eval d.up e.up x v, sum_eval d.down e.down x w]
    exact congrArg₂ (· + ·) (d.adjoint x _ _) (e.adjoint x _ _)

lemma extends_sum {a a' : Triple A} {d : OddFamily E F} {e : OddFamily L M}
    (h : Extends a d) (i : Extends a' e) : Extends (directSum a a') (sumOdd d e) := by
  obtain ⟨p,q,r⟩ := h
  obtain ⟨l,m,n⟩ := i
  refine ⟨Gluing.joinRep p l,Gluing.joinRep q m,?_⟩
  intro x v
  apply (join F M x.val).symm.injective
  change (join F M x.val).symm ((sumHom d.up e.up).linear x.val
    (join E L x.val (p.e x.val v.1,l.e x.val v.2))) =
    (join F M x.val).symm (join F M x.val (q.e x.val (a.seam.e x v.1),m.e x.val (a'.seam.e x v.2)))
  rw [sum_eval d.up e.up x.val,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact Prod.ext (r x _) (n x _)

def first (E L : PlaneBundle ℂ X) (x : X) : (E.sum L).Fiber x →ₗ[ℂ] E.Fiber x :=
  (LinearMap.fst ℂ _ _).comp (join E L x).symm.toLinearMap

def second (E L : PlaneBundle ℂ X) (x : X) : (E.sum L).Fiber x →ₗ[ℂ] L.Fiber x :=
  (LinearMap.snd ℂ _ _).comp (join E L x).symm.toLinearMap

def liftBox (G : PlaneBundle ℂ Y) (p : X × Y) (f : E.Fiber p.1 →ₗ[ℂ] F.Fiber p.1) :=
  boxMap (G := G) (J := G) (p := p) (q := p) f LinearMap.id

def distribute (E L : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y) :
    (box (E.sum L) G).Fiber p ≃ₗ[ℂ] (box E G).Fiber p × (box L G).Fiber p :=
  (coord (E.sum L) G p).symm.trans
    ((TensorProduct.congr (join E L p.1).symm (LinearEquiv.refl ℂ _)).trans
      ((TensorProduct.prodLeft ℂ ℂ _ _ _).trans ((coord E G p).prodCongr (coord L G p))))

lemma distribute_apply (E L : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (p : X × Y) v :
    distribute E L G p v = (liftBox G p (first E L p.1) v,liftBox G p (second E L p.1) v) := by
  obtain ⟨u,rfl⟩ := (coord (E.sum L) G p).surjective v
  induction u using TensorProduct.inductionOn with
  | add a b h k =>
    rw [map_add,map_add,map_add,map_add,h,k]
    rfl
  | tmul a b =>
    let c := (join E L p.1).symm a
    unfold distribute liftBox boxMap
    simp only [LinearEquiv.trans_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,TensorProduct.congr_tmul,TensorProduct.map_tmul]
    change ((coord E G p).prodCongr (coord L G p))
      ((TensorProduct.prodLeft ℂ ℂ _ _ _) ((c.1,c.2) ⊗ₜ[ℂ] b)) = _
    rw [TensorProduct.prodLeft_tmul]
    rfl

section
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

lemma good_dist {T : Type u} [TopologicalSpace T] (p : C(T,X × Y)) (v : ∀ t, (box (E.sum L) G).Fiber (p t))
    (h : Good (box (E.sum L) G) p v) :
    (whitney (single (box E G)) (single (box L G))).test p (fun t => distribute E L G (p t) (v t)) := by
  simp only [distribute_apply]
  exact ⟨good_map (J := G) p.continuous p.continuous (fun t => first E L (p t).1)
      (fun _ => LinearMap.id) (fun a ha => ((parts E L _ p.continuous.fst a).mp ha).1)
      (fun _ h => h) h,
    good_map (J := G) p.continuous p.continuous (fun t => second E L (p t).1)
      (fun _ => LinearMap.id) (fun a ha => ((parts E L _ p.continuous.fst a).mp ha).2)
      (fun _ h => h) h⟩

def identify {D V : Family X} (h : Presented D) (k : Presented V)
    (e : ∀ x, D.V x ≃ₗ[ℂ] V.V x)
    (c : Along D V (ContinuousMap.id X) (ContinuousMap.id X) (fun x => e x)) :
    Identification D V (ContinuousMap.id X) (ContinuousMap.id X) where
  e := e
  cont := c
  back := by
    intro T _ b w hw
    let t : C(T, (Set.univ : Set X)) :=
      ⟨fun z => ⟨b z,Set.mem_univ _⟩,b.continuous.subtype_mk _⟩
    refine inverse_family h k (A := Set.univ) (fun p => e p.val) ?_ t w hw
    intro U _ a v hv
    exact c ((inc _).comp a) v hv
end

lemma tensor_comp {U V W D C : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup D] [AddCommGroup C] [Module ℂ U] [Module ℂ V] [Module ℂ W]
    [Module ℂ D] [Module ℂ C] (f : V →ₗ[ℂ] W) (g : U →ₗ[ℂ] V) (h : D →ₗ[ℂ] C)
    (v : U ⊗[ℂ] D) :
    TensorProduct.map f LinearMap.id (TensorProduct.map g h v) = TensorProduct.map (f.comp g) h v := by
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,LinearMap.id_comp]

lemma tensor_left_right {U V D C : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup D] [AddCommGroup C] [Module ℂ U] [Module ℂ V]
    [Module ℂ D] [Module ℂ C] (f : U →ₗ[ℂ] V) (h : D →ₗ[ℂ] C) (v : U ⊗[ℂ] D) :
    TensorProduct.map LinearMap.id h (TensorProduct.map f LinearMap.id v) = TensorProduct.map f h v := by
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id]

def forward (d : OddFamily E F) (x : X) : E.Fiber x →ₗ[ℂ] F.Fiber x := d.up.linear x
def backward (d : OddFamily E F) (x : X) : F.Fiber x →ₗ[ℂ] E.Fiber x := d.down.linear x

lemma project_up (d : OddFamily E F) (e : OddFamily L M) (k : OddFamily G H)
    (p : X × Y) (i : E.Fiber p.1 →ₗ[ℂ] L.Fiber p.1) (j : F.Fiber p.1 →ₗ[ℂ] M.Fiber p.1)
    (hf : j.comp (forward d p.1) = (forward e p.1).comp i)
    (hb : i.comp (backward d p.1) = (backward e p.1).comp j)
    (v : (even E F G H).V p) :
    (liftBox G p j (up d k p v).1, liftBox H p i (up d k p v).2) =
      up e k p (liftBox G p i v.1,liftBox H p j v.2) := by
  let a := (coord E G p).symm v.1
  let b := (coord F H p).symm v.2
  have step (V W : PlaneBundle ℂ X) (D : PlaneBundle ℂ Y)
      (f : V.Fiber p.1 →ₗ[ℂ] W.Fiber p.1) (u : (box V D).Fiber p) :
      liftBox D p f u = coord W D p (TensorProduct.map f LinearMap.id ((coord V D p).symm u)) := rfl
  erw [step E L G i v.1,step F M H j v.2]
  simp only [up,step,LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · apply congrArg (coord M G p)
    change TensorProduct.map j LinearMap.id
      (TensorProduct.map (forward d p.1) LinearMap.id a -
        TensorProduct.map LinearMap.id (backward k p.2) b) =
      TensorProduct.map (forward e p.1) LinearMap.id (TensorProduct.map i LinearMap.id a) -
        TensorProduct.map LinearMap.id (backward k p.2) (TensorProduct.map j LinearMap.id b)
    rw [map_sub,tensor_comp,tensor_comp,tensor_comp,tensor_left_right,hf,LinearMap.comp_id]
  · apply congrArg (coord L H p)
    change TensorProduct.map i LinearMap.id
      (TensorProduct.map LinearMap.id (forward k p.2) a +
        TensorProduct.map (backward d p.1) LinearMap.id b) =
      TensorProduct.map LinearMap.id (forward k p.2) (TensorProduct.map i LinearMap.id a) +
        TensorProduct.map (backward e p.1) LinearMap.id (TensorProduct.map j LinearMap.id b)
    rw [map_add,tensor_comp,tensor_comp,tensor_comp,tensor_left_right,hb,LinearMap.comp_id]

section Distribution
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

def shuffle (E L F M : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :
    Identification (even (E.sum L) (F.sum M) G H)
      (whitney (even E F G H) (even L M G H)) (ContinuousMap.id _) (ContinuousMap.id _) :=
  identify (.sum (.atom _) (.atom _)) (.sum (.sum (.atom _) (.atom _)) (.sum (.atom _) (.atom _)))
    (fun p => ((distribute E L G p).prodCongr (distribute F M H p)).trans
      (LinearEquiv.prodProdProdComm ℂ _ _ _ _))
    (by
      intro T _ b v hv
      have c := good_dist (E := E) (L := L) (G := G) b (fun t => (v t).1) hv.1
      have k := good_dist (E := F) (L := M) (G := H) b (fun t => (v t).2) hv.2
      exact ⟨⟨c.1,k.1⟩,⟨c.2,k.2⟩⟩)

lemma shuffle_apply (E L F M : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y)
    (p : X × Y) (v : (even (E.sum L) (F.sum M) G H).V p) :
    (shuffle E L F M G H).e p v =
      ((liftBox G p (first E L p.1) v.1,liftBox H p (first F M p.1) v.2),
       (liftBox G p (second E L p.1) v.1,liftBox H p (second F M p.1) v.2)) := by
  change (((distribute E L G p v.1).1,(distribute F M H p v.2).1),
    ((distribute E L G p v.1).2,(distribute F M H p v.2).2)) = _
  erw [distribute_apply,distribute_apply]

lemma distributed {d : OddFamily E F} {e : OddFamily L M} {k : OddFamily G H}
    (s : Seam A B (sumOdd d e) k) (t : Seam A B d k) (r : Seam A B e k) :
    mk (triple _ _ s) = add (mk (triple _ _ t)) (mk (triple _ _ r)) := by
  apply Quotient.sound
  change Rel (triple _ _ s) (directSum (triple _ _ t) (triple _ _ r))
  refine .iso ⟨shuffle E L F M G H,shuffle F M E L G H,?_⟩
  intro p v
  let x := p.val
  let i := shuffle E L F M G H
  let j := shuffle F M E L G H
  let u := fun w : (whitney (even E F G H) (even L M G H)).V x =>
    (t.val.e p w.1,r.val.e p w.2)
  change j.e x (s.val.e p v) = u (i.e x v)
  refine (congrArg (j.e x) (s.property p v)).trans ?_
  refine (shuffle_apply F M E L G H x _).trans (Eq.trans ?_
    (congrArg u (shuffle_apply E L F M G H x v)).symm)
  apply Prod.ext
  · refine Eq.trans ?_ (t.property p _).symm
    exact project_up (sumOdd d e) d k x (first E L x.1) (first F M x.1)
      (LinearMap.ext fun z => congrArg Prod.fst (sum_eval d.up e.up _ z))
      (LinearMap.ext fun z => congrArg Prod.fst (sum_eval d.down e.down _ z)) v
  · refine Eq.trans ?_ (r.property p _).symm
    exact project_up (sumOdd d e) e k x (second E L x.1) (second F M x.1)
      (LinearMap.ext fun z => congrArg Prod.snd (sum_eval d.up e.up _ z))
      (LinearMap.ext fun z => congrArg Prod.snd (sum_eval d.down e.down _ z)) v
end Distribution

theorem distributes : Distributes.{u} := by
  intro P Q a b c
  let g : Generator P := ⟨directSum a.a b.a,_,_,_,extends_sum a.ext b.ext⟩
  exact ⟨g,rfl,distributed (productSeam (extends_sum a.ext b.ext) c.ext)
    (productSeam a.ext c.ext) (productSeam b.ext c.ext)⟩

theorem multiply_computes : Computes multiply.{u} := computes distributes killsExtensions
end IndexGeometry.TOP05.ProductOperator
end
noncomputable section
namespace IndexGeometry.TOP05.ProductOperator
open ProductSpec RelativeKSpec GluingSpec
open BundleGroup (Good)
open scoped TensorProduct
universe u
variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y}
  {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
set_option maxHeartbeats 120000

open BundleGroup (Vec trivialGood isoTrans)
open BundleKSpec (ofBundle K0 pairSpace)
open Gluing Gluing.Classification

/-- Extend maps into a group one coordinate face at a time. -/
def extendFace {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (f : C(A,U)) (g : C(X,U)) (r : C(X,A)) : C(X,U) :=
  ⟨fun x => f (r x) * (g (r x).val)⁻¹ * g x, by fun_prop⟩

def ExtensionProperty (A : Set X) : Prop :=
  ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (f : C(A,U)), ∃ g : C(X,U), ∀ a : A, g a.val = f a

lemma faces (x : X) (y : Y) (z : Z) :
    ExtensionProperty (boundary (boundary {x} {y}) {z}) := by
  intro U _ _ _ f
  let S := boundary (boundary {x} {y}) {z}
  let r : C((X × Y) × Z,S) := ⟨fun p => ⟨((x,p.1.2),p.2),Or.inl (Or.inl rfl)⟩, by fun_prop⟩
  let s : C((X × Y) × Z,S) := ⟨fun p => ⟨((p.1.1,y),p.2),Or.inl (Or.inr rfl)⟩, by fun_prop⟩
  let t : C((X × Y) × Z,S) := ⟨fun p => ⟨(p.1,z),Or.inr rfl⟩, by fun_prop⟩
  let a := f.comp r
  let b := extendFace f a s
  have ha (p : S) (h : p.val.1.1 = x) : a p.val = f p :=
    congrArg f (Subtype.ext (Prod.ext (Prod.ext h.symm rfl) rfl))
  have hb (p : S) (h : p.val.1.1 = x ∨ p.val.1.2 = y) : b p.val = f p := by
    change f (s p.val) * (a (s p.val).val)⁻¹ * a p.val = f p
    rcases h with h|h
    · rw [ha (s p.val) h,ha p h,mul_inv_cancel,one_mul]
    · have e : s p.val = p := Subtype.ext (Prod.ext (Prod.ext rfl h.symm) rfl)
      rw [e,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨extendFace f b t,?_⟩
  intro p
  change f (t p.val) * (b (t p.val).val)⁻¹ * b p.val = f p
  rcases p.property with h|h
  · rw [hb (t p.val) h,hb p h,mul_inv_cancel,one_mul]
  · have e : t p.val = p := Subtype.ext (Prod.ext rfl (Eq.symm h))
    rw [e,mul_assoc,inv_mul_cancel,mul_one]

local notation "τ" => PlaneBundle.trivial ℂ
local notation "ι" => ContinuousMap.id

lemma trivial_extend (h : ExtensionProperty A) (a : Triple A) {n : ℕ}
    (l : Identification a.E (single (τ X n)) (ι X) (ι X))
    (r : Identification a.F (single (τ X n)) (ι X) (ι X)) : Extensible a := by
  let α := transferSeam a l r
  let U := (Vec n →L[ℂ] Vec n)ˣ
  let f : A → U := fun x =>
    (LinearEquiv.toContinuousLinearEquiv (show Vec n ≃ₗ[ℂ] Vec n from α.e x)).toUnit
  have cf : Continuous f := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    rw [continuous_clm_apply]
    intro v
    exact (trivialGood n (inc A) continuous_subtype_val _).mp
      (α.cont (ι A) (fun _ => v) ((trivialGood n (inc A) continuous_subtype_val _).mpr continuous_const))
  obtain ⟨g,hg⟩ := h U ⟨f,cf⟩
  let e := fun x => (ContinuousLinearEquiv.unitsEquiv ℂ (Vec n) (g x)).toLinearEquiv
  refine ⟨⟨fun x => (l.e x).trans ((e x).trans (r.e x).symm),?_,?_⟩,?_⟩
  · intro T _ b v hv
    exact r.back b _ ((trivialGood n b b.continuous _).mpr
      ((Units.continuous_val.comp (g.continuous.comp b.continuous)).clm_apply
        ((trivialGood n b b.continuous _).mp (l.cont b v hv))))
  · intro T _ b v hv
    exact l.back b _ ((trivialGood n b b.continuous _).mpr
      ((Units.continuous_val.comp (g.continuous.comp b.continuous).inv).clm_apply
        ((trivialGood n b b.continuous _).mp (r.cont b v hv))))
  · intro x v
    have q : e x.val (l.e x.val v) = α.e x (l.e x.val v) :=
      congrArg (fun u : U => u.val (l.e x.val v)) (hg x)
    refine (congrArg (r.e x.val).symm q).trans ?_
    exact ((r.e x.val).symm_apply_apply _).trans
      (congrArg (a.seam.e x) ((l.e x.val).symm_apply_apply _))

def forgetMap (P : Pair.{u}) := (gluing P.sub P.closed).choose_spec.choose
def forgetK (P : Pair.{u}) (a : K P) : K0 P.space := forgetMap P (idx P a).val

lemma forgetK_mk (P : Pair.{u}) (a : Triple P.sub) (E F : PlaneBundle ℂ P.space)
    (l : Represents a.E E) (r : Represents a.F F) :
    forgetK P (mk a) = ofBundle E - ofBundle F := by
  obtain ⟨G,n,d,e⟩ := idx_graph P a
  unfold forgetK
  rw [e]
  exact Gluing.forget d _ (gluing P.sub P.closed).choose_spec.choose_spec.1 l r

lemma forgetK_kernel (P : Pair.{u}) (h : ExtensionProperty P.sub) (a : K P)
    (z : forgetK P a = 0) : idx P a = 0 := by
  obtain ⟨a⟩ := a
  change forgetK P (mk a) = 0 at z
  change idx P (mk a) = 0
  obtain ⟨G,r,⟨D,l,k,_⟩,e⟩ := idx_graph P a
  let f := collapse P.sub P.closed
  have hp : ∀ V, forgetMap P (ofBundle V) = ofBundle (V.pullback f) :=
    (gluing P.sub P.closed).choose_spec.choose_spec.1
  unfold forgetK at z
  erw [e,map_sub,hp,hp,(@BundleGroup.completion.{u,u} P.space _ _ _).2.1 (pullTrivial f r)] at z
  obtain ⟨n,⟨i⟩⟩ := stableTriv z
  obtain ⟨j⟩ := pullRep l
  let b := directSum a (neutral P.sub (single D) (.atom D))
  let c := directSum b (neutral P.sub (single (τ P.space n)) (.atom _))
  have hc : Extensible c := trivial_extend h c
    (post (augment j n) (isoTrans i (trivialSum _ _ _))) (post (augment k n) (trivialSum _ _ _))
  exact (invariant ((Rel.stabilize a (single D) (.atom _)).trans
    (.stabilize b (single (τ P.space n)) (.atom _))) (idx_graph P a) (idx_graph P c)).trans
    (idx_zero P hc)

lemma forgetK_injective (P : Pair.{u}) (h : ExtensionProperty P.sub) :
    Function.Injective (forgetK P) := by
  intro a b e
  let t := (idx P).symm (idx P a - idx P b)
  have ht : idx P t = _ := (idx P).apply_symm_apply (idx P a - idx P b)
  have z : forgetK P t = 0 := by
    unfold forgetK
    rw [ht,AddSubgroup.coe_sub,map_sub,sub_eq_zero]
    exact e
  exact (idx P).injective (sub_eq_zero.mp (ht.symm.trans (forgetK_kernel P h t z)))

def pointed (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] (x : X) :
    Pair.{u} := ⟨X,{x},isClosed_singleton⟩

def pointTriple (E : PlaneBundle ℂ X) (x : X) : Triple ({x} : Set X) :=
  ofBundles E (τ X (E.rank x)) {
    e := fun a => (move E (show a.val = x from a.property)).trans (frame E x).symm.toLinearEquiv
    cont := by
      intro T _ b v hv
      let w := fun t => move E (show (b t).val = x from (b t).property) (v t)
      have cw : Continuous w := (fixedGood E x w).mp
        ((show Continuous (fun t => E.point (b t).val (v t)) from hv).congr
          fun t => (move_point E _ _).symm)
      exact (trivialGood _ ((inc _).comp b) ((inc _).comp b).continuous _).mpr
        ((frame E x).symm.continuous.comp cw)
    back := by
      intro T _ b v hv
      let p := (inc _).comp b
      have c := (trivialGood (E.rank x) p p.continuous v).mp hv
      have h := (fixedGood E x _).mpr ((frame E x).continuous.comp c)
      apply h.congr
      intro t
      let q := move E (show (b t).val = x from (b t).property)
      let w := frame E x (v t)
      exact (congrArg (E.point x) (q.apply_symm_apply w).symm).trans
        (move_point E (show (b t).val = x from (b t).property) (q.symm w)) }

def basedPair (P : Pair.{u}) : Pair.{u} :=
  let := compactPair P.closed
  let := hausdorffPair P.closed
  pointed (pairSpace P.sub P.closed) (pairSpace P.sub P.closed).point

def quotientMap (P : Pair.{u}) : C(P.space,(basedPair P).space) := collapse P.sub P.closed
lemma quotientMaps (P : Pair.{u}) : Set.MapsTo (quotientMap P) P.sub (basedPair P).sub :=
  fun x hx => collapse_on P.closed ⟨x,hx⟩

lemma quotient_onto (P : Pair.{u}) :
    Function.Surjective (pullback P (basedPair P) (quotientMap P) (quotientMaps P)) := by
  intro a
  obtain ⟨V,h⟩ := reducedNormal P.closed (idx P a)
  let y := (pairSpace P.sub P.closed).point
  let b := fromQuotient P.closed V
  have hb : mk b = a := by
    apply (idx P).injective
    exact Gluing.Classification.unique (vanishes P.closed) (detects P.closed)
      (idx_graph P b) ⟨V,_,descendsFrom P.closed V,h⟩
  refine ⟨mk (pointTriple V y),?_⟩
  apply (pullback_iff _ _ _ _ _ _).mpr
  refine ⟨b,⟨pullLink V (quotientMap P),⟨fun _ => LinearEquiv.refl ℂ _,?_,?_⟩,fun _ _ => rfl⟩,hb⟩
  · intro T _ c v hv
    let f := (quotientMap P).comp c
    exact (trivialGood (V.rank y) f f.continuous _).mpr ((trivialGood _ c c.continuous v).mp hv)
  · intro T _ c v hv
    let f := (quotientMap P).comp c
    exact (trivialGood _ c c.continuous _).mpr ((trivialGood (V.rank y) f f.continuous v).mp hv)

lemma pull_comp (P Q R : Pair.{u}) (f : C(P.space,Q.space)) (g : C(Q.space,R.space))
    (h : Set.MapsTo f P.sub Q.sub) (k : Set.MapsTo g Q.sub R.sub) (a : K R) :
    pullback P Q f h (pullback Q R g k a) =
      pullback P R (g.comp f) (k.comp h) a := by
  obtain ⟨a⟩ := a
  obtain ⟨b,i⟩ := restrict_exists a g k
  obtain ⟨c,j⟩ := restrict_exists b f h
  change pullback P Q f h (pullback Q R g k (mk a)) = pullback P R _ _ (mk a)
  rw [(pullback_iff Q R g k a _).mpr ⟨b,i,rfl⟩,(pullback_iff P Q f h b _).mpr ⟨c,j,rfl⟩]
  obtain ⟨l,r,e⟩ := i
  obtain ⟨s,t,u⟩ := j
  symm
  apply (pullback_iff _ _ _ _ _ _).mpr
  exact ⟨c,⟨chain s l,chain t r,fun x v =>
    (congrArg (r.e (f x.val)) (u x v)).trans (e ⟨_,h x.property⟩ _)⟩,rfl⟩

def reassociate (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z,X × (Y × Z)) := ⟨fun p => (p.1.1,p.1.2,p.2),by fun_prop⟩

def boxAssoc (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (J : PlaneBundle ℂ Z)
    (p : (X × Y) × Z) :
    (box (box E G) J).Fiber p ≃ₗ[ℂ] (box E (box G J)).Fiber (reassociate X Y Z p) :=
  (coord (box E G) J p).symm.trans
    ((TensorProduct.congr (coord E G p.1).symm (LinearEquiv.refl ℂ _)).trans
      ((TensorProduct.assoc ℂ _ _ _).trans
        ((TensorProduct.congr (LinearEquiv.refl ℂ _) (coord G J (p.1.2,p.2))).trans
          (coord E (box G J) (p.1.1,p.1.2,p.2)))))

lemma boxAssoc_pure (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (J : PlaneBundle ℂ Z)
    (p : (X × Y) × Z) (a : E.Fiber p.1.1) (b : G.Fiber p.1.2) (c : J.Fiber p.2) :
    boxAssoc E G J p (pureBox (box E G) J p (pureBox E G p.1 a b) c) =
    pureBox E (box G J) (p.1.1,p.1.2,p.2) a (pureBox G J (p.1.2,p.2) b c) := by
  simp only [boxAssoc,pureBox,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    TensorProduct.congr_tmul,TensorProduct.assoc_tmul,LinearEquiv.refl_apply]
  rfl

section
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]

lemma good_assoc (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (J : PlaneBundle ℂ Z)
    {T : Type u} [TopologicalSpace T] (p : T → (X × Y) × Z) (hp : Continuous p)
    (v : ∀ t, (box (box E G) J).Fiber (p t)) (hv : Good (box (box E G) J) p v) :
    Good (box E (box G J)) (fun t => reassociate X Y Z (p t)) (fun t => boxAssoc E G J (p t) (v t)) := by
  have h := (reassociate X Y Z).continuous.comp hp
  refine box_test (E := box E G) (G := J) (H := box E (box G J)) hp h (fun t => (boxAssoc E G J (p t)).toLinearMap) ?_ v hv
  intro a c ha hc
  let f := fun t => ((boxAssoc E G J (p t)).toLinearMap.comp
    (coord (box E G) J (p t)).toLinearMap).comp
      ((TensorProduct.mk ℂ ((box E G).Fiber (p t).1) (J.Fiber (p t).2)).flip (c t))
  change Good (box E (box G J)) (fun t => reassociate X Y Z (p t)) (fun t => f t (a t))
  refine box_test (E := E) (G := G) (H := box E (box G J)) hp.fst h f ?_ a ha
  intro u w hu hw
  have e (t : T) : f t (pureBox E G (p t).1 (u t) (w t)) =
      pureBox E (box G J) (reassociate X Y Z (p t)) (u t)
        (pureBox G J ((p t).1.2,(p t).2) (w t) (c t)) := boxAssoc_pure E G J (p t) (u t) (w t) (c t)
  simp only [e]
  exact good_box (E := E) (G := box G J) h hu (good_box (E := G) (G := J) (hp.fst.snd.prodMk hp.snd) hw hc)

lemma value_of_continuous {V : PlaneBundle ℂ X} (f : ∀ x, E.Fiber x ≃ₗ[ℂ] V.Fiber x)
    (c : ∀ {T : Type u} [TopologicalSpace T] (x : T → X), Continuous x →
      ∀ v, Good E x v → Good V x (fun t => f (x t) (v t))) : ofBundle E = ofBundle V := by
  have r : Represents (single E) V :=
    ⟨identify (.atom E) (.atom V) f (by intro T _ b; exact c b b.continuous)⟩
  exact BundleK.ofBundle_iso (uniqueRep (atomRep _) r).some

lemma assoc_value (E : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) (J : PlaneBundle ℂ Z) :
    ofBundle ((box E (box G J)).pullback (reassociate X Y Z)) = ofBundle (box (box E G) J) := by
  symm
  apply value_of_continuous (boxAssoc E G J)
  intro T _ p hp v hv
  exact (BundleGroup.pulled _ _ p hp _).mpr (good_assoc E G J p hp v hv)

lemma left_value (E F : PlaneBundle ℂ X) (G : PlaneBundle ℂ Y) :
    ofBundle (box (E.sum F) G) = ofBundle (box E G) + ofBundle (box F G) := by
  rw [← (@BundleGroup.completion.{u,u} (X × Y) _ _ _).1]
  apply value_of_continuous (fun p => (distribute E F G p).trans (BundleGroup.join _ _ p))
  intro T _ p hp v hv
  exact (BundleGroup.parts _ _ p hp _).mpr (by
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact good_dist (E := E) (L := F) (G := G) ⟨p,hp⟩ v hv)

lemma right_value (E : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :
    ofBundle (box E (G.sum H)) = ofBundle (box E G) + ofBundle (box E H) := by
  obtain ⟨q,hq,_⟩ := BundleGroup.pull (swapMap X Y)
  have flip (V : PlaneBundle ℂ Y) : ofBundle (box E V) = q (ofBundle (box V E)) := by
    rw [hq]
    exact BundleK.ofBundle_iso (uniqueRep (atomRep _) (pullRep (flipId E V))).some
  rw [flip,flip G,flip H,left_value,map_add]
end

def PresentedBy (P : Pair.{u}) (a : K P) (E F : PlaneBundle ℂ P.space) : Prop :=
  ∃ t : Triple P.sub, mk t = a ∧ Represents t.E E ∧ Represents t.F F

variable {P Q R : Pair.{u}}
lemma presentation (P : Pair.{u}) (a : K P) : ∃ E F, PresentedBy P a E F := by
  obtain ⟨t⟩ := a
  obtain ⟨E,i⟩ := represent t.even
  obtain ⟨F,j⟩ := represent t.odd
  exact ⟨E,F,t,rfl,i,j⟩

lemma presented_value {a : K P} {E F : PlaneBundle ℂ P.space} (h : PresentedBy P a E F) :
    forgetK P a = ofBundle E - ofBundle F := by
  obtain ⟨t,rfl,i,j⟩ := h
  exact forgetK_mk P t E F i j

lemma present_pull {a : K Q} {E F : PlaneBundle ℂ Q.space}
    (f : C(P.space,Q.space)) (hf : Set.MapsTo f P.sub Q.sub) (h : PresentedBy Q a E F) :
    PresentedBy P (pullback P Q f hf a) (E.pullback f) (F.pullback f) := by
  obtain ⟨t,rfl,⟨i⟩,⟨j⟩⟩ := h
  obtain ⟨b,p⟩ := restrict_exists t f hf
  refine ⟨b,((pullback_iff _ _ _ _ _ _).mpr ⟨b,p,rfl⟩).symm,?_⟩
  obtain ⟨l,r,_⟩ := p
  exact ⟨pullRep (chain l i),pullRep (chain r j)⟩

lemma present_odd (a : Triple P.sub) {E F : PlaneBundle ℂ P.space}
    (i : Represents a.E E) (j : Represents a.F F) :
    ∃ d : OddFamily E F, Extends a d := by
  obtain ⟨l⟩ := i
  obtain ⟨r⟩ := j
  obtain ⟨d,e⟩ := extend_seam P.closed (transferSeam a l r)
  refine ⟨d,l,r,fun x v => (e x (l.e x.val v)).trans ?_⟩
  exact congrArg (fun w => r.e x.val (a.seam.e x w)) ((l.e x.val).symm_apply_apply v)

lemma present_mul {a : K P} {b : K Q} {E F : PlaneBundle ℂ P.space} {G H : PlaneBundle ℂ Q.space}
    (i : PresentedBy P a E F) (j : PresentedBy Q b G H) :
    PresentedBy (prod P Q) (multiply P Q a b)
      ((box E G).sum (box F H)) ((box F G).sum (box E H)) := by
  obtain ⟨t,rfl,l,r⟩ := i
  obtain ⟨s,rfl,u,v⟩ := j
  obtain ⟨d,h⟩ := present_odd (P := P) t l r
  obtain ⟨k,g⟩ := present_odd (P := Q) s u v
  exact ⟨_,(multiply_computes P Q t s d k h g (productSeam h g)).symm,
    ⟨joinRep (atomRep _).some (atomRep _).some⟩,⟨joinRep (atomRep _).some (atomRep _).some⟩⟩

section Formula
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]

def plusBox (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :=
  (box E G).sum (box F H)

lemma plus_value (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) :
    ofBundle (plusBox E F G H) = ofBundle (box E G) + ofBundle (box F H) :=
  (@BundleGroup.completion.{u,u} (X × Y) _ _ _).1 _ _

lemma assoc_formula (E F : PlaneBundle ℂ X) (G H : PlaneBundle ℂ Y) (J L : PlaneBundle ℂ Z) :
    ofBundle (plusBox (plusBox E F G H) (plusBox F E G H) J L) -
      ofBundle (plusBox (plusBox F E G H) (plusBox E F G H) J L) =
    ofBundle ((plusBox E F (plusBox G H J L) (plusBox H G J L)).pullback (reassociate X Y Z)) -
      ofBundle ((plusBox F E (plusBox G H J L) (plusBox H G J L)).pullback (reassociate X Y Z)) := by
  obtain ⟨q,hq,_⟩ := BundleGroup.pull (reassociate X Y Z)
  unfold BundleGroup.Pulls at hq
  rw [← hq,← hq,← map_sub]
  have t (V : PlaneBundle ℂ X) (U : PlaneBundle ℂ Y) (W : PlaneBundle ℂ Z) :
      q (ofBundle (box V (box U W))) = ofBundle (box (box V U) W) :=
    (hq _).trans (assoc_value V U W)
  simp only [plus_value]
  unfold plusBox
  simp only [left_value,right_value,map_add,map_sub,t]
  abel
end Formula

def assocMap (P Q R : Pair.{u}) :
    C((prod (prod P Q) R).space,(prod P (prod Q R)).space) :=
  reassociate P.space Q.space R.space

lemma assocMaps (P Q R : Pair.{u}) :
    Set.MapsTo (assocMap P Q R) (prod (prod P Q) R).sub (prod P (prod Q R)).sub :=
  fun _ i => or_assoc.mp i

def leftK (P Q R : Pair.{u}) (a : K P) (b : K Q) (c : K R) :=
  multiply (prod P Q) R (multiply P Q a b) c

def rightK (P Q R : Pair.{u}) (a : K P) (b : K Q) (c : K R) :=
  pullback (prod (prod P Q) R) (prod P (prod Q R)) (assocMap P Q R) (assocMaps P Q R)
    (multiply P (prod Q R) a (multiply Q R b c))

lemma assoc_forget (P Q R : Pair.{u}) (a : K P) (b : K Q) (c : K R) :
    forgetK (prod (prod P Q) R) (leftK P Q R a b c) =
    forgetK (prod (prod P Q) R) (rightK P Q R a b c) := by
  obtain ⟨E,F,i⟩ := presentation P a
  obtain ⟨G,H,j⟩ := presentation Q b
  obtain ⟨J,L,k⟩ := presentation R c
  exact (presented_value (present_mul (present_mul i j) k)).trans
    ((assoc_formula E F G H J L).trans (presented_value
      (present_pull (P := prod (prod P Q) R) (assocMap P Q R) (assocMaps P Q R)
        (present_mul i (present_mul j k)))).symm)

lemma assoc_based (P Q R : Pair.{u}) (a : K (basedPair P)) (b : K (basedPair Q))
    (c : K (basedPair R)) :
    leftK (basedPair P) (basedPair Q) (basedPair R) a b c =
    rightK (basedPair P) (basedPair Q) (basedPair R) a b c := by
  apply forgetK_injective _ (faces (pairSpace P.sub P.closed).point
    (pairSpace Q.sub Q.closed).point (pairSpace R.sub R.closed).point)
  exact assoc_forget _ _ _ _ _ _

theorem associative : Associates multiply.{u} := by
  intro P Q R a b c
  obtain ⟨v,rfl⟩ := quotient_onto P a
  obtain ⟨w,rfl⟩ := quotient_onto Q b
  obtain ⟨u,rfl⟩ := quotient_onto R c
  have e := assoc_based P Q R v w u
  unfold leftK rightK at e
  erw [natural multiply_computes P Q,natural multiply_computes (prod P Q) R,
    natural multiply_computes Q R,natural multiply_computes P (prod Q R),e,
    pull_comp,pull_comp]
  rfl

theorem product : productType.{u} := assembleLaws distributes killsExtensions associative
end IndexGeometry.TOP05.ProductOperator
end
