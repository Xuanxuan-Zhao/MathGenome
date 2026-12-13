import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopHorizontalFields

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Topology Filter
namespace GeoVolumeTwo.Spencer.Regular
open Analytification GeoVolumeTwo.Differential AnalyticD Coordinates ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {O : Functions (An X)}
  {U W : X.left.Opens} {V T : Opens (An X)} {n : ℕ}

lemma regularMap (ho : Holomorphic X B O) : Nonempty (RegularMap X B O) := by
  have aux (U : X.left.Opens) (V : Opens (An X)) (h : Above X V U) (f : Γ(X.left,U)) :
      (fun x : V => (B.O X).ev x.val ((B.O X).reg x.val
        (X.left.presheaf.germ U _ (h x) f))) ∈ Set.range (O.ev V) := by
    apply (ho.2.2.2.2.2 V _).mpr
    intro x
    obtain ⟨s,hs,e⟩ := (B.O X).regular x.val U (h x) f
    refine ⟨s,hs,?_⟩
    filter_upwards [e] with y hy
    intro k
    rw [hy.choose_spec]
  exact ⟨⟨fun h f => (aux _ _ h f).choose,fun h f x => congrFun (aux _ _ h f).choose_spec x⟩⟩

variable (r : RegularMap X B O)
open DOP01 DopParts
lemma pullRes (h : Above X V U) (k : Above X T W) (i : W ≤ U) (j : T ≤ V)
    (f : R X U) : restrict O.F j (r.pull h f) = r.pull k (rs i f) := by
  apply O.faithful
  funext z
  rw [O.natural,r.value,r.value]
  change _ = (B.O X).ev _ ((B.O X).reg _
    (X.left.presheaf.germ W _ _ (X.left.presheaf.map (homOfLE i).op f)))
  rw [X.left.presheaf.germ_res_apply]

lemma pullMul (h : Above X V U) (f g : R X U) :
    r.pull h (f*g) = O.mul (r.pull h f) (r.pull h g) := by
  apply O.faithful
  funext z
  rw [O.product,Pi.mul_apply,r.value,r.value,r.value,map_mul,map_mul,map_mul]

lemma evalC (h : Above X V U) (c : ℂ) (z : V) :
    O.ev V (r.pull h (constant X U c)) z = c := by
  rw [r.value,constant,X.left.presheaf.germ_res_apply,(B.O X).evaluates]
  let t := (z.val : origin ⟶ X)
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((t.left ≫ X.hom).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = _
  rw [Over.w]
  have e : origin.hom = 𝟙 base := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    exact Spec.map_id _
  rw [e,Scheme.Hom.id_appTop]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) c

def atPoint (h : Above X V U) (z : V) : R X U →+* ℂ :=
  ((B.O X).ev z.val).comp (((B.O X).reg z.val).comp
    (X.left.presheaf.germ U _ (h z)).hom)

lemma evalAt (h : Above X V U) (z : V) (f : R X U) :
    O.ev V (r.pull h f) z = atPoint (B := B) h z f := r.value h f z

lemma pullAdd (h : Above X V U) (f g : R X U) :
    r.pull h (f+g) = r.pull h f + r.pull h g := by
  apply O.faithful
  funext z
  rw [map_add,Pi.add_apply,evalAt,evalAt,evalAt,map_add]

lemma pullScale (h : Above X V U) (c : ℂ) (f : R X U) :
    r.pull h (constant X U c * f) = c • r.pull h f := by
  apply O.faithful
  funext z
  rw [pullMul,O.product,Pi.mul_apply,evalC,map_smul,Pi.smul_apply,smul_eq_mul]

open Specs.GeoVolumeTwo.DopParts
attribute [local instance] DOP01.alg

lemma compare {g : Poly n →+* R X U} (hg : DOP01.chart X U n g)
    (h : Above X V U) (P : Op X U) (p : AlgebraicField P) (Q : Operator O V)
    (q : VectorField Q)
    (e : ∀ i, Hol.ev O Q (r.pull h (xs g i)) = r.pull h (topEv U P (xs g i)))
    (f : R X U) : Hol.ev O Q (r.pull h f) = r.pull h (topEv U P f) := by
  apply O.faithful
  funext z
  let φ := atPoint (B := B) h z
  let := φ.toAlgebra
  have : IsScalarTower ℂ (R X U) ℂ :=
    IsScalarTower.of_algebraMap_eq fun c => ((evalAt r h z (constant X U c)).symm.trans
      (evalC r h c z)).symm
  let d : R X U →ₗ[ℂ] ℂ := {
    toFun := fun a => O.ev V (Hol.ev O Q (r.pull h a)) z
    map_add' := by
      intro a b
      simp only [pullAdd,Hol.ev,map_add,Pi.add_apply]
    map_smul' := by
      intro c a
      change O.ev V (Hol.ev O Q (r.pull h (constant X U c * a))) z = c • _
      simp only [pullScale,Hol.ev,map_smul,Pi.smul_apply] }
  have hd : ∀ a b, d (a*b) = a • d b + b • d a := by
    intro a b
    change O.ev V (Q ⟨V,show V ≤ V from le_rfl⟩ (r.pull h (a*b))) z =
      φ a * O.ev V (Q ⟨V,show V ≤ V from le_rfl⟩ (r.pull h b)) z +
      φ b * O.ev V (Q ⟨V,show V ≤ V from le_rfl⟩ (r.pull h a)) z
    rw [pullMul,q.2,map_add,Pi.add_apply,O.product,O.product,Pi.mul_apply,Pi.mul_apply,
      evalAt,evalAt,add_comm,mul_comm _ (φ b)]
  let D := Derivation.mk' d hd
  let E := (Algebra.linearMap (R X U) ℂ).compDer (topDer (tanAlg p))
  let := g.toAlgebra
  obtain ⟨ht,he⟩ := chartTower hg
  have l : D.liftKaehlerDifferential = E.liftKaehlerDifferential := by
    apply (dxBasis (R X U) n).ext
    intro i
    rw [dxBasis_apply,Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    change O.ev V (Hol.ev O Q (r.pull h (xs g i))) z = φ (topEv U P (xs g i))
    rw [e,evalAt]
  have de : D = E := by rw [← D.liftKaehlerDifferential_comp,l,E.liftKaehlerDifferential_comp]
  rw [evalAt]
  exact DFunLike.congr_fun de f

abbrev piece (X : Space) (U : X.left.Opens) : Space := Over.mk (U.ι ≫ X.hom)
abbrev incl (U : X.left.Opens) : piece X U ⟶ X := Over.homMk U.ι rfl

omit [Fact (good X)] in
lemma etaleData (hd : SmoothOfRelativeDimension n X.hom) (x : Points X) :
    ∃ (U : X.left.Opens) (g : Poly n →+* R X U), DOP01.chart X U n g ∧
    underlying x ∈ U ∧ ∃ p : piece X U ⟶ A n, Etale p.left ∧
      ∀ i, p.left.appTop (AffineSpace.coord base i) = U.topIso.inv (xs g i) := by
  obtain ⟨V,_,U,hU,hx,k,s⟩ := hd.exists_isStandardSmoothOfRelativeDimension (underlying x)
  have hv : V = ⊤ := top_unique fun z _ => by
    rw [show z = X.hom (underlying x) from @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _]
    exact k hx
  subst V
  obtain ⟨a,ha,het⟩ := s.exists_etale_mvPolynomial
  let t := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  let b := MvPolynomial.mapEquiv (Fin n) t
  let g := a.comp b.toRingHom
  have hg : DOP01.chart X U n g := by
    refine ⟨hU,RingHom.Etale.respectsIso.2 a b het,fun c => ?_⟩
    change a (MvPolynomial.map t.toRingHom (MvPolynomial.C c)) = _
    rw [MvPolynomial.map_C]
    exact DFunLike.congr_fun ha (t c)
  let f := hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom a) ≫
    (AffineSpace.isoOfIsAffine (Fin n) base).inv
  have hOver : f ≫ (A n).hom = (piece X U).hom := by
    change f ≫ AffineSpace (Fin n) base ↘ base = U.ι ≫ X.hom
    unfold f
    rw [Category.assoc,Category.assoc,AffineSpace.isoOfIsAffine_inv_over,
      ← Spec.map_comp_assoc,← CommRingCat.ofHom_comp,ha,CommRingCat.ofHom_hom,
      hU.isoSpec_hom,Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,Scheme.Opens.toSpecΓ_top,
      ← Category.assoc,← Category.assoc,Scheme.Hom.resLE_comp_ι]
    simp [Scheme.isoSpec]
  have ht : Etale (Spec.map (CommRingCat.ofHom a)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact het
  refine ⟨U,g,hg,hx,Over.homMk f hOver,show Etale f by unfold f; infer_instance,?_⟩
  intro i
  change f.appTop (AffineSpace.coord base i) = _
  rw [show xs g i = a (MvPolynomial.X i) by
        change a (MvPolynomial.map t.toRingHom (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X]]
  unfold f
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
    CommRingCat.comp_apply,AffineSpace.isoOfIsAffine_inv_appTop_coord,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv,← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply,
    hU.isoSpec_hom_appTop,CommRingCat.comp_apply,Iso.inv_hom_id_apply]
  rfl

lemma inclEval [Fact (good (piece X U))] (v : Points (piece X U))
    (hv : underlying (push (incl U) v) ∈ U) (f : R X U) :
    (B.O X).ev (push (incl U) v) ((B.O X).reg _
      (X.left.presheaf.germ U _ hv f)) = value (X := piece X U) (U.topIso.inv f) v := by
  rw [← B.eval_pull (incl U) v,B.regular_pull,← (B.O (piece X U)).evaluates]
  have a : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]; congr 1
  rw [← a,Scheme.Hom.appLE,CommRingCat.comp_apply]
  change _ = (B.O (piece X U)).ev v ((B.O (piece X U)).reg v
    (U.toScheme.presheaf.germ ⊤ _ trivial (U.toScheme.presheaf.map _ _)))
  rw [U.toScheme.presheaf.germ_res_apply]
  exact congrArg (fun t => (B.O (piece X U)).ev v ((B.O (piece X U)).reg v t))
    (U.ι.germ_stalkMap_apply U (underlying v) hv f)

open ComplexPoints.Analytic

lemma pairedChart (hd : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B O)
    (x : Points X) :
    ∃ (U : X.left.Opens) (g : Poly n →+* R X U), DOP01.chart X U n g ∧
    ∃ (V : Opens (An X)) (_ : x ∈ V) (k : Above X V U) (b : Fin n → Operator O V),
      Chart (fun i => r.pull k (xs g i)) b := by
  obtain ⟨U,g,hg,hx,p,hp,ec⟩ := etaleData hd x
  let j := incl (X := X) U
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsAffine (piece X U).left := hg.1
  let : Fact (good (piece X U)) := ⟨good_open_affine j (Fact.out : good X)⟩
  have mem : x ∈ Set.range (push j) := by
    rw [mem_range]
    change underlying x ∈ U.ι.opensRange
    rwa [Scheme.Opens.opensRange_ι]
  obtain ⟨u,rfl⟩ := mem
  obtain ⟨lj,bj⟩ := ho.2.2.1 j inferInstance
  obtain ⟨lp,bp⟩ := ho.2.2.1 p hp
  obtain ⟨J,hJ,ej⟩ := lj u
  obtain ⟨D,hD,ed⟩ := ((affineHomeomorph n).isLocalHomeomorph.comp lp) u
  let e := J.symm.trans D
  have lift (y : Points X) (hy : y ∈ e.source) : push j (J.symm y) = y :=
    (congrFun ej _).trans (J.right_inv hy.1)
  have pos (y : Points X) : coords n (push p (J.symm y)) = e y := congrFun ed _
  have a : adapted B e := by
    intro y hy f
    rw [← pos, (ho.1 n _).2]
    change represented B (push p (J.symm y)) ((f ∘ e.symm) ∘ coords n) ↔ _
    rw [represented_pull B p _ lp (bp _).surjective]
    have t := represented_pull B j (J.symm y) lj (bj _).surjective f
    rw [lift y hy] at t
    rw [t]
    apply represented_congr
    have hs : push j (J.symm y) ∈ e.source := by rwa [lift y hy]
    filter_upwards [J.open_source.eventually_mem (J.map_target hy.1),
      (ComplexPoints.continuousMaps j).continuousAt.eventually (e.eventually_left_inverse hs)]
      with w hw h
    change f (e.symm (coords n (push p w))) = _
    have eq := pos (J w)
    rw [J.left_inv hw] at eq
    rw [eq,← ej,h]
    rfl
  have k : Above X (domain (T := An X) e) U := by
    intro y
    have m := (mem_range j y.val).mp ⟨_,lift y.val y.property⟩
    change underlying y.val ∈ U.ι.opensRange at m
    rwa [Scheme.Opens.opensRange_ι] at m
  have s := suitableOfAdapted ho e a
  refine ⟨U,g,hg,domain e,?_,k,field s,?_⟩
  · change push j u ∈ J.target ∧ J.symm (push j u) ∈ D.source
    rw [ej,J.left_inv hJ]
    exact ⟨J.map_source hJ,hD⟩
  have eq : (fun i => r.pull k (xs g i)) = coordinate s := by
    funext i
    apply O.faithful
    funext y
    rw [r.value,show O.ev _ (coordinate s i) y = e y.val i from (coordExists s i).choose_spec y,
      ← pos]
    have z := fun h => inclEval (B := B) (U := U) (J.symm y.val) h (xs g i)
    unfold coords
    rw [value_push,ec]
    unfold j at lift
    rw [lift _ y.property] at z
    exact z (k y)
  rw [eq]
  exact Coordinates.chart s

def pre (X : Space) (U : X.left.Opens) : Opens (An X) :=
  ⟨underlying (X := X) ⁻¹' (U : Set X.left),
    U.isOpen.preimage (ComplexPoints.Holomorphic.underlying_continuous X)⟩

omit [Fact (good X)] in
lemma vecCut {Q : Operator O V} (q : VectorField Q) (j : T ≤ V) :
    VectorField (cut j Q) :=
  ⟨fun A i => q.1 A (i.trans j),fun A i => q.2 A (i.trans j)⟩

variable {P : Op X U}

def Works (P : Op X U) (Q : Operator O V) : Prop :=
  VectorField Q ∧ ∀ W T (i : W ≤ U) (j : T ≤ V) (k : Above X T W) (f : R X W),
    Q ⟨T,j⟩ (r.pull k f) = r.pull k (P ⟨W,i⟩ f)

lemma restrictWorks {Q : Operator O V} (a : Works r P Q) (j : T ≤ V) :
    Works r P (cut j Q) :=
  ⟨vecCut a.1 j,fun W S i l => a.2 W S i (l.trans j)⟩

lemma refineChart (hd : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B O)
    (h : Above X V U) (z : V) :
    ∃ (W : X.left.Opens) (_ : W ≤ U) (g : Poly n →+* R X W), DOP01.chart X W n g ∧
    ∃ (T : Opens (An X)) (_ : T ≤ V) (_ : z.val ∈ T) (k : Above X T W)
      (b : Fin n → Operator O T), Chart (fun i => r.pull k (xs g i)) b := by
  obtain ⟨A,g,hg,S,hz,l,b,c⟩ := pairedChart r hd ho z.val
  have m : underlying z.val ∈ A ⊓ U := ⟨l ⟨z.val,hz⟩,h z⟩
  obtain ⟨W,hw,hm,i⟩ := Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens m
  have i₁ : W ≤ A := i.trans inf_le_left
  let T := (S ⊓ V) ⊓ pre X W
  have j : T ≤ S := inf_le_left.trans inf_le_left
  have k : Above X T W := fun y => y.property.2
  refine ⟨W,i.trans inf_le_right,_,subChart hg i₁ hw,T,inf_le_left.trans inf_le_right,
    ⟨⟨hz,z.property⟩,hm⟩,k,fun a => cut j (b a),?_⟩
  have d := c.sub j
  simp only [pullRes r l k i₁ j] at d
  exact d

lemma agrees {A : X.left.Opens} (i : A ≤ U) {g : Poly n →+* R X A}
    (hg : DOP01.chart X A n g) (h : Above X V A)
    (p : AlgebraicField P) {Q : Operator O V} (q : VectorField Q)
    (e : ∀ a, Hol.ev O Q (r.pull h (xs g a)) = r.pull h (P ⟨A,i⟩ (xs g a))) :
    Works r P Q := by
  refine ⟨q,?_⟩
  intro W T l j k f
  apply O.faithful
  funext z
  have m : underlying z.val ∈ A ⊓ W := ⟨h ⟨z.val,j z.property⟩,k z⟩
  obtain ⟨C,hc,hm,t⟩ := Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens m
  have u : C ≤ A := t.trans inf_le_left
  have w : C ≤ W := t.trans inf_le_right
  let S := T ⊓ pre X C
  have s : S ≤ T := inf_le_left
  have v := s.trans j
  have a : Above X S C := fun y => y.property.2
  have pc : AlgebraicField (res (u.trans i) P) :=
    ⟨seRes _ p.1,fun D d => p.2 D (d.trans (u.trans i))⟩
  have ec (b : Fin n) :
      Hol.ev O (cut v Q) (r.pull a (xs ((rs u).comp g) b)) =
        r.pull a (P ⟨C,u.trans i⟩ (xs ((rs u).comp g) b)) := by
    have d := congrArg (restrict O.F v) (e b)
    unfold Hol.ev at d
    rw [q.1,pullRes r h a u v,pullRes r h a u v] at d
    exact d.trans (congrArg (r.pull a) ((p.1 A i _).2 C u))
  have d := compare r (subChart hg u hc) a _ pc _ (vecCut q v) ec (rs w f)
  have eq : restrict O.F s (Q ⟨T,j⟩ (r.pull k f)) =
      restrict O.F s (r.pull k (P ⟨W,l⟩ f)) := by
    rw [q.1,pullRes r k a w s,pullRes r k a w s]
    exact d.trans (congrArg (r.pull a) ((p.1 W l _).2 C w).symm)
  let y : S := ⟨z.val,z.property,hm⟩
  exact (O.natural s _ y).symm.trans ((congrArg (fun t => O.ev S t y) eq).trans (O.natural s _ y))

open HolExtension

omit [Fact (good X)] in
lemma prescribe {x : Fin n → Sec O.F V} {b : Fin n → Operator O V} (c : Chart x b)
    (f : Fin n → Sec O.F V) :
    ∃ Q : Operator O V, VectorField Q ∧ ∀ i, Hol.ev O Q (x i) = f i := by
  let Q := ∑ i, times O (f i) * b i
  have q : VectorField Q := (vecSum (inducedAn (structureSheaf O)) Finset.univ
    (fun i => times O (f i) * b i) (fun i => vectorScale (c.field i) _)).1
  refine ⟨Q,q,fun j => ?_⟩
  apply timesInj
  have t : Coordinates.commutator Q (x j) = times O (Hol.ev O Q (x j)) :=
    vectorComm q (le_refl V) _
  rw [← t]
  have eq (i : Fin n) : Coordinates.commutator (times O (f i) * b i) (x j) =
      times O (f i) * (if i = j then 1 else 0) := by
    rw [← c.dual]
    unfold Coordinates.commutator
    rw [mul_sub,← mul_assoc,← mul_assoc,← (commuteTimes (f i) (x j)).eq,
      mul_assoc _ (times O (x j))]
  have d : Coordinates.commutator Q (x j) =
      ∑ i, Coordinates.commutator (times O (f i) * b i) (x j) := by
    unfold Coordinates.commutator Q
    rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [d]
  simp [eq,mul_ite]

variable (hd : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B O)

include hd ho in
lemma unique (h : Above X V U) {Q L : Operator O V}
    (q : Works r P Q) (l : Works r P L) : Q = L := by
  funext S
  apply LinearMap.ext
  intro f
  apply O.faithful
  funext z
  have hs : Above X S.val U := fun y => h ⟨y.val,S.property y.property⟩
  obtain ⟨W,i,g,_,T,j,hz,k,b,c⟩ := refineChart r hd ho hs z
  have t := j.trans S.property
  have e : cut t Q = cut t L := by
    apply vecEqual c (vecCut q.1 t) (vecCut l.1 t)
    intro a
    exact (vectorComm q.1 t _).trans ((congrArg (times O)
      ((q.2 W T i t k (xs g a)).trans (l.2 W T i t k (xs g a)).symm)).trans
        (vectorComm l.1 t _).symm)
  have d : restrict O.F j (Q S f) = restrict O.F j (L S f) := by
    rw [q.1.1 S.val S.property T j,l.1.1 S.val S.property T j]
    exact congrArg (fun A => Hol.ev O A (restrict O.F j f)) e
  let y : T := ⟨z.val,hz⟩
  exact (O.natural j _ y).symm.trans ((congrArg (fun t => O.ev T t y) d).trans (O.natural j _ y))

structure Piece (P : Op X U) (V : Opens (An X)) where
  S : Opens (An X)
  le : S ≤ V
  Q : Operator O S
  ok : Works r P Q

variable (p : AlgebraicField P)
include hd ho p

lemma covers (h : Above X V U) : V ≤ ⨆ w : Piece r P V, w.S := by
  intro z hz
  obtain ⟨W,i,g,hg,T,j,ht,k,b,c⟩ := refineChart r hd ho h ⟨z,hz⟩
  obtain ⟨Q,q,e⟩ := prescribe c (fun a => r.pull k (P ⟨W,i⟩ (xs g a)))
  exact Opens.mem_iSup.mpr ⟨⟨T,j,Q,agrees r i hg k p q e⟩,ht⟩

lemma localEq (h : Above X V U) {f g : Sec O.F V}
    (e : ∀ w : Piece r P V, restrict O.F w.le f = restrict O.F w.le g) : f = g :=
  O.F.eq_of_locally_eq' (fun w : Piece r P V => w.S) V (fun w => homOfLE w.le)
    (covers r hd ho p h) f g e

lemma glueField (h : Above X V U) (f : Sec O.F V) :
    ∃ g : Sec O.F V, ∀ w : Piece r P V,
      restrict O.F w.le g = Hol.ev O w.Q (restrict O.F w.le f) := by
  let s (w : Piece r P V) := Hol.ev O w.Q (restrict O.F w.le f)
  have compat : TopCat.Presheaf.IsCompatible O.F.obj (fun w : Piece r P V => w.S) s := by
    intro a b
    have i : a.S ⊓ b.S ≤ a.S := inf_le_left
    have j : a.S ⊓ b.S ≤ b.S := inf_le_right
    have k : Above X (a.S ⊓ b.S) U := fun z => h ⟨z.val,a.le (i z.property)⟩
    have e := unique r hd ho k (restrictWorks r a.ok i) (restrictWorks r b.ok j)
    change restrict O.F i (s a) = restrict O.F j (s b)
    unfold s Hol.ev
    rw [a.ok.1.1,b.ok.1.1,Internal.res_res,Internal.res_res]
    exact congrArg (fun A => Hol.ev O A (restrict O.F (i.trans a.le) f)) e
  exact (O.F.existsUnique_gluing' (fun w : Piece r P V => w.S) V
    (fun w => homOfLE w.le) (covers r hd ho p h) s compat).exists

def act (hd : SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B O)
    (p : AlgebraicField P) (h : Above X V U) : Module.End ℂ (Sec O.F V) where
  toFun f := (glueField r hd ho p h f).choose
  map_add' f g := by
    apply localEq r hd ho p h
    intro w
    rw [map_add,(glueField r hd ho p h _).choose_spec w,
      (glueField r hd ho p h _).choose_spec w,(glueField r hd ho p h _).choose_spec w]
    simp only [Hol.ev,map_add]
  map_smul' c f := by
    apply localEq r hd ho p h
    intro w
    rw [map_smul,(glueField r hd ho p h _).choose_spec w,
      (glueField r hd ho p h _).choose_spec w]
    simp only [Hol.ev,map_smul,RingHom.id_apply]

lemma actRes (h : Above X V U) (f : Sec O.F V) (j : T ≤ V)
    {Q : Operator O T} (q : Works r P Q) :
    restrict O.F j (act r hd ho p h f) = Hol.ev O Q (restrict O.F j f) :=
  (glueField r hd ho p h f).choose_spec ⟨T,j,Q,q⟩

lemma extension (h : Above X V U) :
    ∃ Q : Operator O V, ExtendsField r h P Q := by
  have a (T : Opens (An X)) (j : T ≤ V) : Above X T U :=
    fun z => h ⟨z.val,j z.property⟩
  let Q : Operator O V := fun S => act r hd ho p (a S.val S.property)
  refine ⟨Q,p,⟨?_,?_⟩,?_⟩
  · intro S i T j f
    apply localEq r hd ho p (a T (j.trans i))
    intro w
    unfold Q
    rw [Internal.res_res,actRes r hd ho p _ _ _ w.ok,actRes r hd ho p _ _ _ w.ok,
      Internal.res_res]
  · intro S i f g
    apply localEq r hd ho p (a S i)
    intro w
    unfold Q
    rw [actRes r hd ho p _ _ _ w.ok,map_add,mulRes,mulRes,mulRes,
      actRes r hd ho p _ _ _ w.ok,actRes r hd ho p _ _ _ w.ok]
    exact w.ok.1.2 _ le_rfl _ _
  · intro W T i j k f
    apply localEq r hd ho p (a T j)
    intro w
    have l : Above X w.S W := fun z => k ⟨z.val,w.le z.property⟩
    unfold Q
    rw [actRes r hd ho p _ _ _ w.ok,pullRes r k l le_rfl w.le,
      pullRes r k l le_rfl w.le,rsId,rsId]
    exact w.ok.2 W w.S i le_rfl l f

end GeoVolumeTwo.Spencer.Regular

namespace GeoVolumeTwo.Spencer
open Analytification GeoVolumeTwo.Differential AnalyticD

theorem regularFields (X : Space) [Fact (good X)] (n : ℕ) (hs : SmoothVariety X)
    (hd : SmoothOfRelativeDimension n X.hom) :
    ∃ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O ∧
      ∃ r : RegularMap X B O, ∀ U V (h : Above X V U) (P : Op X U),
        AlgebraicField P → ∃ Q : Operator O V, ExtendsField r h P Q := by
  obtain ⟨B,O,ho⟩ := holomorphicExists X n hs hd
  obtain ⟨r⟩ := Regular.regularMap ho
  exact ⟨B,O,ho,r,fun _ _ h _ p => Regular.extension r hd ho p h⟩

end GeoVolumeTwo.Spencer
