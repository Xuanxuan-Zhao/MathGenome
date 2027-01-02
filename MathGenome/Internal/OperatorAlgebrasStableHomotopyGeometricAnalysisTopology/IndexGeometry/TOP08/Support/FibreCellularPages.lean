import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import Mathlib.LinearAlgebra.TensorProduct.Basis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreStableCone
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreCellularPages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSphereDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreDiskShifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomIncidence

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples FibreEvaluationSpec
universe u

def initialIso (C : Couple.{u}) (S : Sequence C) (p n : ℤ) :
    C.E p n ≃+ (S.page 0 p n).G := by
  let f : C.E p n →+ (S.page 0 p n).G := AddMonoidHom.mk'
    (fun x => (S.page 0 p n).cls x (S.initial p n x).1) (by
      intro x y
      exact ((S.page 0 p n).plus x y (S.initial p n x).1 (S.initial p n y).1).choose_spec)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact sub_eq_zero.mp ((S.initial p n _).2.mp
      (((S.page 0 p n).eq x y (S.initial p n x).1 (S.initial p n y).1).mp h))
  · intro z
    obtain ⟨x,_,hx⟩ := (S.page 0 p n).onto z
    exact ⟨x,hx⟩

lemma initial_d (C : Couple.{u}) (S : Sequence C) (p n : ℤ) (x : C.E p n) :
    S.d 0 p (p+1) n (by simp) (initialIso C S p n x) =
      initialIso C S (p+1) (n+1) (j C (p+1) (n+1) (k C p n x)) :=
  S.formula 0 p (p+1) n (by simp) x (S.initial p n x).1 _ (S.initial _ _ _).1
    ⟨_,Down.refl _ _,rfl⟩

theorem prove_firstMap : firstMap.{u} := by
  intro T C R S h
  obtain ⟨d,e,_,_,hj,hk,_⟩ := h
  refine ⟨fun p n => (initialIso C S p n).symm.trans (e p n), ?_⟩
  intro p n x
  obtain ⟨y,rfl⟩ := (initialIso C S p n).surjective x
  rw [initial_d]
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply, hj, hk]

theorem prove_pageCalculation : pageCalculation.{u} := by
  intro C S p n A G D f g e hz hb
  let R := S.page 1 p n
  have cyc (x : g.ker) : Z C 1 p n (e.symm x.val) :=
    (hz _).mpr (by rw [e.apply_symm_apply]; exact x.property)
  let π : g.ker →+ R.G := AddMonoidHom.mk' (fun x => R.cls _ (cyc x)) (by
    intro x y
    obtain ⟨h,he⟩ := R.plus _ _ (cyc x) (cyc y)
    simpa only [AddSubgroup.coe_add, map_add] using he)
  have rep (x : C.E p n) (hx : Z C 1 p n x) (h : g (e x) = 0) :
      π ⟨e x,h⟩ = R.cls x hx := by
    change R.cls (e.symm (e x)) _ = _
    congr 1
    exact e.symm_apply_apply x
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨x,hx,rfl⟩ := R.onto y
    exact ⟨_,rep x hx ((hz x).mp hx)⟩
  have ker : f.range.comap g.ker.subtype = π.ker := by
    ext x
    change x.val ∈ f.range ↔ R.cls _ (cyc x) = 0
    rw [R.zero, hb, e.apply_symm_apply]
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective π surj), ?_⟩
  intro x hx h
  exact rep x hx h

lemma cyclesFirst (C : Couple.{u}) (S : Sequence C) (r i s m : ℤ)
    (hr : r+1=s) (hi : i+1=m) (x : C.E r i) :
    Z C 1 r i x ↔ dOne C r i s m hr hi x = 0 := by
  subst s m
  rw [← S.cycles 0 r (r+1) i (by simp) x (S.initial r i x).1]
  change S.d 0 r (r+1) i _ (initialIso C S r i x) = 0 ↔ _
  rw [initial_d, map_eq_zero_iff _ (initialIso _ _ _ _).injective]
  rfl

lemma boundariesFirst (C : Couple.{u}) (S : Sequence C) (r i s m : ℤ)
    (hr : r+1=s) (hi : i+1=m) (x : C.E s m) :
    B C 1 s m x ↔ x ∈ (dOne C r i s m hr hi).range := by
  subst s m
  rw [← S.boundaries 0 r (r+1) i (by simp) x (S.initial _ _ x).1]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (initialIso C S r i).surjective y
    rw [initial_d] at hy
    exact ⟨z,(initialIso C S _ _).injective hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,initial_d C S r i y⟩

lemma emptyColumn {T : Diagram.{u}} {C : Couple.{u}} {R : Target C}
    (h : T.Presents C R) (r n : ℤ) (ij : Function.Exact (T.i r n) (T.j r n))
    (jk : Function.Exact (T.j r n) (T.k r n))
    (ki : Function.Exact (T.k r n) (T.i r (n+1)))
    (hs : Function.Surjective (T.i r n)) (hi : Function.Injective (T.i r (n+1))) :
    Subsingleton (C.E r n) := by
  obtain ⟨_,e,_⟩ := h
  have allzero (x : T.E r n) : x = 0 := by
    have hk : T.k r n x = 0 := hi (( (ki _).mpr ⟨x,rfl⟩).trans (map_zero _).symm)
    obtain ⟨y,rfl⟩ := (jk x).mp hk
    exact (ij y).mpr (hs y)
  exact ⟨fun x y => (e r n).injective ((allzero _).trans (allzero _).symm)⟩

lemma emptyPage {C : Couple.{u}} (S : Sequence C) (r n : ℤ)
    (h : Subsingleton (C.E r n)) (t : ℕ) : Subsingleton (S.page t r n).G := by
  constructor
  intro x y
  obtain ⟨a,ha,rfl⟩ := (S.page t r n).onto x
  obtain ⟨b,hb,rfl⟩ := (S.page t r n).onto y
  cases h.elim a b
  rfl

open P202.Cellular JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
variable {X U V : TopCat.{u}} [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}

lemma coEmpty (T : SectionTower O P L p q k l unitParam) (r n : ℤ) (hr : r < 0) :
    Subsingleton (T.C.E r n) := by
  apply emptyColumn T.presents r n (T.laws.ij r n) (T.laws.jk r n) (T.laws.ki r n)
  · intro y
    obtain ⟨x,hx⟩ := (T.laws.low (r+1) (by omega) n).2
      ((sectionDiagram O P L (SectionModel.source p l unitParam) (SectionModel.target q k)).forget r n y)
    exact ⟨x,(T.laws.low r hr.le n).1 ((T.laws.compat r n x).trans hx)⟩
  · intro x y h
    apply (T.laws.low (r+1) (by omega) (n+1)).1
    rw [← T.laws.compat, ← T.laws.compat, h]

lemma chEmpty (T : FibreThomTower.ThomTower O L q l) (r n : ℤ) (hr : 0 < r) :
    Subsingleton (T.couple.E r n) := by
  apply emptyColumn T.presents r n (T.laws.ij r n) (T.laws.jk r n) (T.laws.ki r n)
  · exact fun y => ⟨0,(map_zero _).trans (T.laws.empty r hr n y).symm⟩
  · exact fun x y _ => (T.laws.empty (r+1) (by omega) _ x).trans
      (T.laws.empty (r+1) (by omega) _ y).symm

lemma rangeChange {A B D E : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [AddCommGroup E] (f : A →+ B) (g : D →+ E)
    (d : A ≃+ D) (e : B ≃+ E) (comm : ∀ x, e (f x) = g (d x)) (x : B) :
    x ∈ f.range ↔ e x ∈ g.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(comm y).symm⟩
  · rintro ⟨y,h⟩
    obtain ⟨z,rfl⟩ := d.surjective y
    exact ⟨z,e.injective ((comm z).trans h)⟩

lemma coZero (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) :
    coD K G 0 0 = 0 := by
  ext f x
  change f ((K.d 0 0).hom x) = 0
  rw [K.shape 0 0 (by simp)]
  exact map_zero f

lemma chZero (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) :
    chD K G 0 0 = 0 := by
  unfold chD
  rw [K.shape 0 0 (by simp)]
  simp
  rfl

variable {ω : ∀ n, DiskOrientation.{u} n}

theorem coPage {T : SectionTower O P L p q k l unitParam}
    {M : Coordinates (mapsAt O p q k l b)}
    (H : CoLayers O P p q k l b L T M ω) (n : ℕ) :
    Nonempty ((T.S.page 1 n (n-b)).G ≃+ coH (CCell (emptyPair X)) M.constant n) := by
  let K := CCell (emptyPair X)
  have z (x : coIndex T.C b n) : Z T.C 1 n (n-b) x ↔
      coD K M.constant n (n+1) (H.coords n x) = 0 := by
    rw [cyclesFirst _ T.S _ _ (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-b) (by omega) (by omega)]
    change coFirst T.C b n x = 0 ↔ _
    rw [← H.differential, map_eq_zero_iff _ (H.coords _).injective]
  have bd (x : coIndex T.C b n) : B T.C 1 n (n-b) x ↔
      H.coords n x ∈ (coD K M.constant (n-1) n).range := by
    cases n with
    | succ i =>
      rw [boundariesFirst _ T.S (↑i) (↑i-b) _ _ (by omega) (by omega)]
      exact rangeChange _ _ _ _ (H.differential i) x
    | zero =>
      rw [boundariesFirst _ T.S (-1) (-1-b) _ _ (by omega) (by omega)]
      have := coEmpty T (-1) (-1-b) (by decide)
      rw [Nat.zero_sub,coZero]
      constructor
      · rintro ⟨y,rfl⟩
        rw [Subsingleton.elim y 0,map_zero,map_zero]
        exact zero_mem _
      · rintro ⟨y,hy⟩
        refine ⟨0, (H.coords 0).injective ?_⟩
        rw [map_zero,map_zero]
        exact hy
  obtain ⟨h,_⟩ := prove_pageCalculation T.C T.S n (n-b)
    (AddCommGrpCat.of _) (AddCommGrpCat.of _) (AddCommGrpCat.of _)
    (coD K M.constant (n-1) n) (coD K M.constant n (n+1)) (H.coords n) z bd
  exact ⟨h.symm⟩

set_option maxHeartbeats 800000 in
theorem chPage {T : FibreThomTower.ThomTower O L q l}
    {M : Coordinates (thomAt O q l b)}
    (H : ChLayers O q l b L T M ω) (n : ℕ) :
    Nonempty ((T.pages.page 1 (-↑n) (-↑n-b)).G ≃+ chH (CCell (emptyPair X)) M.constant n) := by
  let K := CCell (emptyPair X)
  have bd (x : chIndex T.couple b n) : B T.couple 1 (-↑n) (-↑n-b) x ↔
      H.coords n x ∈ (chD K M.constant (n+1) n).range := by
    rw [boundariesFirst _ T.pages (-↑(n+1 : ℕ)) (-↑(n+1 : ℕ)-b) _ _ (by omega) (by omega)]
    exact rangeChange _ _ _ _ (H.differential n) x
  have z (x : chIndex T.couple b n) : Z T.couple 1 (-↑n) (-↑n-b) x ↔
      chD K M.constant n (n-1) (H.coords n x) = 0 := by
    cases n with
    | succ i =>
      rw [cyclesFirst _ T.pages _ _ (-↑i) (-↑i-b) (by omega) (by omega)]
      change chFirst T.couple b i x = 0 ↔ chD (CCell (emptyPair X)) M.constant (i+1) i _ = 0
      rw [← H.differential, map_eq_zero_iff _ (H.coords _).injective]
    | zero =>
      rw [cyclesFirst _ T.pages _ _ 1 (1-b) (by omega) (by omega)]
      have := chEmpty T 1 (1-b) (by decide)
      rw [Nat.zero_sub,chZero]
      exact iff_of_true (Subsingleton.elim _ _) rfl
  obtain ⟨h,_⟩ := prove_pageCalculation T.couple T.pages (-↑n) (-↑n-b)
    (AddCommGrpCat.of (M.constant ⊗[ℤ] K.X (n+1))) (AddCommGrpCat.of (M.constant ⊗[ℤ] K.X n))
    (AddCommGrpCat.of (M.constant ⊗[ℤ] K.X (n-1)))
    (chD K M.constant (n+1) n) (chD K M.constant n (n-1)) (H.coords n) z bd
  exact ⟨h.symm⟩
section Compare
variable {A B D A' B' D' : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup D']
  {f : A →+ B} {g : B →+ D} {f' : A' →+ B'} {g' : B' →+ D'}

structure Morphism (f : A →+ B) (g : B →+ D) (f' : A' →+ B') (g' : B' →+ D') where
  m : B →+ B'
  cycles : ∀ x, g x = 0 → g' (m x) = 0
  boundaries : ∀ x, m (f x) ∈ f'.range

def Morphism.induced (v : Morphism f g f' g') : homology f g →+ homology f' g' :=
  QuotientAddGroup.map _ _
    ((v.m.comp g.ker.subtype).codRestrict g'.ker (fun x => v.cycles x.val x.property)) (by
      intro x hx
      change x.val ∈ f.range at hx
      obtain ⟨a,ha⟩ := hx
      change v.m x.val ∈ f'.range
      rw [← ha]
      exact v.boundaries a)

lemma Morphism.retract (v : Morphism f g f' g') (w : Morphism f' g' f g)
    (h : ∀ x, g x = 0 → w.m (v.m x) - x ∈ f.range) :
    Function.LeftInverse w.induced v.induced := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    unfold induced
    rw [QuotientAddGroup.map_mk,QuotientAddGroup.map_mk,QuotientAddGroup.eq]
    change -w.m (v.m x.val) + x.val ∈ f.range
    simpa only [neg_sub, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using f.range.neg_mem (h x.val x.property)
end Compare

abbrev Complex := ChainComplex (ModuleCat.{u} ℤ) ℕ
variable {K J : Complex.{u}} (G : Ab.{u}) (n : ℕ)

def pre {A B : ModuleCat.{u} ℤ} (f : A ⟶ B) : (B →+ G) →+ (A →+ G) :=
  AddMonoidHom.mk' (fun x => x.comp f.hom.toAddMonoidHom) (fun _ _ => rfl)
def tens {A B : ModuleCat.{u} ℤ} (f : A ⟶ B) : (G ⊗[ℤ] A) →+ (G ⊗[ℤ] B) :=
  (TensorProduct.map (LinearMap.id (M := G) (R := ℤ)) f.hom).toAddMonoidHom

lemma pre_comp {A B D : ModuleCat.{u} ℤ} (a : A ⟶ B) (d : B ⟶ D) (x : D →+ G) :
    pre G a (pre G d x) = pre G (a ≫ d) x := rfl
lemma tens_comp {A B D : ModuleCat.{u} ℤ} (a : A ⟶ B) (d : B ⟶ D) (x : G ⊗[ℤ] A) :
    tens G d (tens G a x) = tens G (a ≫ d) x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

def pullComplex (a : K ⟶ J) : Morphism (coD J G (n-1) n) (coD J G n (n+1))
    (coD K G (n-1) n) (coD K G n (n+1)) where
  m := pre G (a.f n)
  cycles x h := by
    change pre G (K.d (n+1) n) (pre G (a.f n) x) = 0
    rw [pre_comp,← a.comm,← pre_comp,show pre G (J.d (n+1) n) x = 0 from h,map_zero]
  boundaries x := by
    refine ⟨pre G (a.f (n-1)) x,?_⟩
    change pre G (K.d n (n-1)) (pre G (a.f (n-1)) x) = pre G (a.f n) (pre G (J.d n (n-1)) x)
    rw [pre_comp,pre_comp,a.comm]

def pushComplex (a : K ⟶ J) : Morphism (chD K G (n+1) n) (chD K G n (n-1))
    (chD J G (n+1) n) (chD J G n (n-1)) where
  m := tens G (a.f n)
  cycles x h := by
    change tens G (J.d n (n-1)) (tens G (a.f n) x) = 0
    rw [tens_comp,a.comm,← tens_comp,show tens G (K.d n (n-1)) x = 0 from h,map_zero]
  boundaries x := by
    refine ⟨tens G (a.f (n+1)) x,?_⟩
    change tens G (J.d (n+1) n) (tens G (a.f (n+1)) x) = tens G (a.f n) (tens G (K.d (n+1) n) x)
    rw [tens_comp,tens_comp,a.comm]

lemma homotopyAt (a : K ⟶ J) (d : J ⟶ K) (h : Homotopy (a ≫ d) (𝟙 K)) :
    a.f n ≫ d.f n = K.d n (n-1) ≫ h.hom (n-1) n +
      h.hom n (n+1) ≫ K.d (n+1) n + 𝟙 _ := by
  have e := h.comm n
  rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp)] at e
  exact e

lemma pre_sum {A B : ModuleCat.{u} ℤ} (a d : A ⟶ B) (x : B →+ G) :
    pre G (a+d) x = pre G a x + pre G d x := by
  ext y
  exact map_add x (a.hom y) (d.hom y)

lemma tens_sum {A B : ModuleCat.{u} ℤ} (a d : A ⟶ B) (x : G ⊗[ℤ] A) :
    tens G (a+d) x = tens G a x + tens G d x := by
  induction x using TensorProduct.inductionOn with
  | tmul z y => exact TensorProduct.tmul_add z (a.hom y) (d.hom y)
  | add x y hx hy => simp only [map_add,hx,hy]; abel

lemma tens_id {A : ModuleCat.{u} ℤ} (x : G ⊗[ℤ] A) :
    tens G (𝟙 A) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [map_add,hx,hy]

lemma pullInverse (a : K ⟶ J) (d : J ⟶ K) (h : Homotopy (a ≫ d) (𝟙 K)) :
    Function.LeftInverse (pullComplex G n a).induced (pullComplex G n d).induced := by
  apply Morphism.retract
  intro x hx
  refine ⟨pre G (h.hom (n-1) n) x,?_⟩
  change pre G (K.d n (n-1)) (pre G (h.hom (n-1) n) x) =
    pre G (a.f n) (pre G (d.f n) x) - x
  rw [pre_comp, pre_comp, homotopyAt n a d h,pre_sum,pre_sum,
    ← pre_comp G (h.hom n (n+1)),show pre G (K.d (n+1) n) x = 0 from hx,
    map_zero,add_zero,show pre G (𝟙 (K.X n)) x = x from rfl,add_sub_cancel_right]

lemma pushInverse (a : K ⟶ J) (d : J ⟶ K) (h : Homotopy (a ≫ d) (𝟙 K)) :
    Function.LeftInverse (pushComplex G n d).induced (pushComplex G n a).induced := by
  apply Morphism.retract
  intro x hx
  refine ⟨tens G (h.hom n (n+1)) x,?_⟩
  change tens G (K.d (n+1) n) (tens G (h.hom n (n+1)) x) =
    tens G (d.f n) (tens G (a.f n) x) - x
  rw [tens_comp,tens_comp,homotopyAt n a d h,tens_sum,tens_sum,
    ← tens_comp G (K.d n (n-1)),show tens G (K.d n (n-1)) x = 0 from hx,
    map_zero,zero_add,tens_id,add_sub_cancel_right]

def comparison (A : Subcomplex X) : HomotopyEquiv (CCell A) (Sing A) := by
  let act : Action Unit A :=
    { act := fun _ => CellularMap.id X
      one := fun _ => rfl
      mul := fun _ _ _ => rfl
      stable := fun _ _ h => h
      perm := fun _ _ => Equiv.refl _
      transport := fun _ _ _ _ => rfl
      free := fun _ _ _ _ => Subsingleton.elim _ _ }
  exact (existsComparison act).1.some.e

def coComparison (A : Subcomplex X) : coH (CCell A) G n ≃+ coH (Sing A) G n :=
  let e := comparison A
  AddEquiv.ofBijective (pullComplex G n e.inv).induced
    ⟨(pullInverse G n e.hom e.inv e.homotopyHomInvId).injective,
     (pullInverse G n e.inv e.hom e.homotopyInvHomId).surjective⟩

def chComparison (A : Subcomplex X) : chH (CCell A) G n ≃+ chH (Sing A) G n :=
  let e := comparison A
  AddEquiv.ofBijective (pushComplex G n e.hom).induced
    ⟨(pushInverse G n e.hom e.inv e.homotopyHomInvId).injective,
     (pushInverse G n e.inv e.hom e.homotopyInvHomId).surjective⟩

open ThomFamily LocalSpec
open scoped unitInterval

omit [CWStructure X] in
theorem alongExists (p : C(U,X)) (hp : Fibration p) {x y : X} (γ : Path x y) :
    ∃ v, Along p γ v := by
  let f : C(fibre p x,U) := ⟨Subtype.val,continuous_subtype_val⟩
  let h : C(I × fibre p x,X) := ⟨fun z => γ z.1,γ.continuous.comp continuous_fst⟩
  obtain ⟨H,h₀,hpH⟩ := hp (fibre p x) h f (fun a => a.property.trans γ.source.symm)
  let v : Square (atPoint p x) (atPoint p y) :=
    ⟨⟨fun a => ⟨H (1,a),(hpH 1 a).trans γ.target⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      .id _,fun _ => rfl⟩
  exact ⟨v,H,h₀,hpH,fun _ => rfl⟩

def coordinatesOfFrame (D : X → Ab.{u}) (A : Ab.{u}) (e : ∀ x, D x ≃+ A) :
    Coordinates D where
  sys :=
    { F := fun x => D x
      ab := fun _ => inferInstance
      transport := fun {x y} _ => (e x).trans (e y).symm
      refl := fun x a => (e x).symm_apply_apply a
      comp := by
        intro x y z v w a
        simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply] }
  atSite := fun _ => AddEquiv.refl _
  constant := A
  frame := e
  parallel := fun {_ y} _ z => (e y).apply_symm_apply _

/-- Geometric part of the calculation, before passing to homology. -/
def geometricLayers : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (T : SectionTower O P L p q k l unitParam) (R : FibreThomTower.ThomTower O L q l),
    ∃ ω : ∀ n, DiskOrientation.{u} n, ∀ b : ℤ,
    ∃ (M : Coordinates (mapsAt O p q k l b)) (N : Coordinates (thomAt O q l b)),
      mapTransport O P p q k l b M ∧ thomTransport O q l b N ∧
      Nonempty (CoLayers O P p q k l b L T M ω) ∧
      Nonempty (ChLayers O q l b L R N ω)

theorem assemble (geom : geometricLayers.{u}) : computation.{u} := by
  intro O P L X U V inst fin p q k l hp hq op oq T R
  obtain ⟨w,hw⟩ := geom O P L p q k l hp hq op oq T R
  refine ⟨w,fun b => ?_⟩
  obtain ⟨M,N,hm,hn,⟨c⟩,⟨d⟩⟩ := hw b
  refine ⟨M,N,hm,hn,⟨c⟩,⟨d⟩,fun i => ?_,fun r hr => ?_⟩
  · exact ⟨coPage c i,⟨coComparison M.constant i (emptyPair X)⟩,
      chPage d i,⟨chComparison N.constant i (emptyPair X)⟩⟩
  · exact ⟨emptyPage T.S _ _ (coEmpty T r _ hr) 1,
      emptyPage R.pages _ _ (chEmpty R (-r) _ (by omega)) 1⟩

end IndexGeometry.TOP08.CellPages

namespace IndexGeometry.TOP08.CellPages.Incidence
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct DirectSum Classical
noncomputable section
universe u
variable {X : TopCat.{u}} [CWStructure X]
abbrev C (X : TopCat.{u}) [CWStructure X] := CCell (emptyPair X)

def orientations (X : TopCat.{u}) [CWStructure X] (n : ℕ) : DiskOrientation.{u} n :=
  (JointTopology.CellChains.columns ℤ ℤ (emptyPair X) n).2.1.some

variable (ω : ∀ n, DiskOrientation.{u} n)
def basis (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    Module.Basis (CellAt X n) ℤ ((C X).X n) :=
  Module.Basis.ofRepr ((Finsupp.mapRange.linearEquiv (ω n)).trans
    (JointTopology.CellQuotients.diskSum ℤ ℤ (emptyPair X) n n).choose).symm

set_option backward.isDefEq.respectTransparency false in
lemma basis_disk (n : ℕ) (i : CellAt X n) :
    basis ω X n i = DeckSpec.diskClass (emptyPair X) n i (ω n) := by
  let e := (JointTopology.CellQuotients.diskSum ℤ ℤ (emptyPair X) n n).choose
  change e ((Finsupp.mapRange.linearEquiv (ω n)) (Finsupp.single i 1)) = _
  refine (congrArg e ?_).trans ((JointTopology.CellQuotients.diskSum ℤ ℤ (emptyPair X) n n).choose_spec i (ω n 1))
  rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single]

def incidence (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) : ℤ :=
  (basis ω X n).repr (((C X).d (n+1) n).hom (basis ω X (n+1) j)) i

section
variable {I : Type u} {D G H : Type u}
  [AddCommGroup D] [AddCommGroup G]
  [AddCommGroup H] [hm : Module ℤ H]
  (d : Module.Basis I ℤ H)

def coRead (G : Type u) [AddCommGroup G] : (H →+ G) ≃+ (I → G) where
  toFun f i := f (d i)
  invFun x := (d.constr ℤ x).toAddMonoidHom
  left_inv f := by
    have eq : hm = AddCommGroup.toIntModule H := Subsingleton.elim _ _
    subst hm
    have h : d.constr ℤ (fun i => f (d i)) = f.toIntLinearMap :=
      d.ext fun i => d.constr_basis ℤ (fun j => f (d j)) i
    exact congrArg LinearMap.toAddMonoidHom h
  right_inv x := funext fun i => d.constr_basis ℤ x i
  map_add' _ _ := rfl

variable [Finite I] [DecidableEq I]
def chRead (G : Type u) [AddCommGroup G] : (G ⊗[ℤ] H) ≃+ (I → G) :=
  ((TensorProduct.equivFinsuppOfBasisRight d).trans
    (Finsupp.linearEquivFunOnFinite ℤ G I)).toAddEquiv

lemma chRead_tmul (z : G) (h : H) (i : I) :
    chRead d G (z ⊗ₜ[ℤ] h) i = d.repr h i • z :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply d z h i

lemma chRead_basis (z : G) (i : I) :
    chRead d G (z ⊗ₜ[ℤ] d i) = Pi.single i z := by
  ext j
  rw [chRead_tmul,Module.Basis.repr_self]
  by_cases h : i = j
  · subst j; simp
  · simp [Ne.symm h]

lemma single_ext {L : Type u} [AddCommGroup L] (a : D ≃+ (I → G)) (f g : D →+ L)
    (h : ∀ i z, f (a.symm (Pi.single i z)) = g (a.symm (Pi.single i z))) (x : D) :
    f x = g x := by
  let := Fintype.ofFinite I
  have hx : ∑ i, a.symm (Pi.single i (a x i)) = x := by
    apply a.injective
    rw [map_sum]
    simp only [AddEquiv.apply_symm_apply]
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hx,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

lemma onSingle (i : I) (z : G) (x : H) :
    (coRead d G).symm (Pi.single i z) x = d.repr x i • z := by
  let := Fintype.ofFinite I
  have eq : hm = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  subst hm
  let f := (coRead d G).symm (Pi.single i z)
  have h (j : I) : f (d j) = (Pi.single i z : I → G) j :=
    congrFun ((coRead d G).apply_symm_apply (Pi.single i z)) j
  change f x = _
  conv_lhs => rw [← d.sum_repr x]
  rw [map_sum]
  simp [map_zsmul,h,Pi.single_apply]

def piSum (L : I → Type u) [∀ i, AddCommGroup (L i)] (e : ∀ i, L i ≃+ G) :
    (⨁ i, L i) ≃+ (I → G) := by
  let := Fintype.ofFinite I
  exact (DirectSum.addEquivProd L).trans (AddEquiv.piCongrRight e)

lemma piSum_of (L : I → Type u) [∀ i, AddCommGroup (L i)] (e : ∀ i, L i ≃+ G)
    (i : I) (z : L i) : piSum L e (DirectSum.of L i z) = Pi.single i (e i z) := by
  ext j
  change e j ((DirectSum.of L i z) j) = _
  by_cases h : i = j
  · subst j; simp
  · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),Ne.symm h]
end

section
variable [Finite (Σ n, Cell X n)]
instance finiteCells (n : ℕ) : Finite (CellAt X n) :=
  Finite.of_injective (fun i => (⟨n,i.val⟩ : Σ n, Cell X n))
    (fun _ _ h => Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

variable {G D E : Type u} [AddCommGroup G] [AddCommGroup D] [AddCommGroup E]
    (n : ℕ) (a : D ≃+ (CellAt X n → G)) (b : E ≃+ (CellAt X (n+1) → G))

def coCoords : D ≃+ ((C X).X n →+ G) := a.trans (coRead (basis ω X n) G).symm

def chCoords : D ≃+ (G ⊗[ℤ] (C X).X n) := a.trans (chRead (basis ω X n) G).symm

omit [Finite (Σ n, Cell X n)] in
lemma co_eval (x : D) (i : CellAt X n) :
    coCoords ω n a x (DeckSpec.diskClass (emptyPair X) n i (ω n)) = a x i := by
  rw [← basis_disk]
  exact congrFun ((coRead (basis ω X n) G).apply_symm_apply (a x)) i

lemma ch_insert (i : CellAt X n) (z : G) :
    chCoords ω n a (a.symm (Pi.single i z)) =
      z ⊗ₜ[ℤ] DeckSpec.diskClass (emptyPair X) n i (ω n) := by
  rw [← basis_disk]
  apply (chRead (basis ω X n) G).injective
  simp only [chCoords, AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact (chRead_basis (basis ω X n) z i).symm

lemma co_diff (f : D →+ E)
    (h : ∀ i j z, b (f (a.symm (Pi.single i z))) j = incidence ω n i j • z) (x : D) :
    coCoords ω (n+1) b (f x) = coD (C X) (AddCommGrpCat.of G) n (n+1) (coCoords ω n a x) := by
  refine single_ext a ((coCoords ω (n+1) b).toAddMonoidHom.comp f)
    ((coD (C X) (AddCommGrpCat.of G) n (n+1)).comp (coCoords ω n a).toAddMonoidHom) ?_ x
  intro i z
  apply (coRead (basis ω X (n+1)) G).injective
  ext j
  change coRead (basis ω X (n+1)) G (coCoords ω (n+1) b (f (a.symm (Pi.single i z)))) j =
    coCoords ω n a (a.symm (Pi.single i z)) (((C X).d (n+1) n).hom (basis ω X (n+1) j))
  simp only [coCoords, AddEquiv.trans_apply,AddEquiv.apply_symm_apply,h,onSingle]
  rfl

lemma ch_diff (f : E →+ D)
    (h : ∀ i j z, a (f (b.symm (Pi.single j z))) i = incidence ω n i j • z) (x : E) :
    chCoords ω n a (f x) = chD (C X) (AddCommGrpCat.of G) (n+1) n (chCoords ω (n+1) b x) := by
  refine single_ext b ((chCoords ω n a).toAddMonoidHom.comp f)
    ((chD (C X) (AddCommGrpCat.of G) (n+1) n).comp (chCoords ω (n+1) b).toAddMonoidHom) ?_ x
  intro j z
  change chCoords ω n a (f (b.symm (Pi.single j z))) =
    chD (C X) (AddCommGrpCat.of G) (n+1) n (chCoords ω (n+1) b (b.symm (Pi.single j z)))
  rw [ch_insert,← basis_disk]
  apply (chRead (basis ω X n) G).injective
  ext i
  change chRead (basis ω X n) G (chCoords ω n a (f (b.symm (Pi.single j z)))) i =
    chRead (basis ω X n) G (z ⊗ₜ[ℤ] ((C X).d (n+1) n).hom (basis ω X (n+1) j)) i
  simp only [chCoords,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,h,chRead_tmul]
  rfl

open JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec
variable {U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {r : ℤ}

lemma coLayers (hp : Fibration p) (hq : Fibration q)
    (T : SectionTower O P L p q k l unitParam) (M : Coordinates (mapsAt O p q k l r))
    (a : ∀ n, coIndex T.C r n ≃+ (CellAt X n → M.constant))
    (h : ∀ n i j z, a (n+1) (coFirst T.C r n ((a n).symm (Pi.single i z))) j =
      incidence ω n i j • z) : Nonempty (CoLayers O P p q k l r L T M ω) := by
  let shift := fun n c => (DiskModel.diskSectionShift O P L p q hp hq k l r n c).some.trans
    (M.atSite (point n c))
  let e := fun n c => (shift n c).trans (M.frame (point n c))
  let read (n) : (∀ c, diskCo O p q k l r n c) ≃+ (CellAt X n → M.constant) :=
    AddEquiv.piCongrRight (e n)
  refine ⟨⟨fun n => (a n).trans (read n).symm,shift,fun n => coCoords ω n (a n),?_,?_⟩⟩
  · intro n x c
    exact (co_eval ω n (a n) x c).trans (congrFun ((read n).apply_symm_apply (a n x)) c).symm
  · exact fun n => co_diff ω n (a n) (a (n+1)) (coFirst T.C r n) (h n)

lemma chLayers (hq : Fibration q)
    (R : FibreThomTower.ThomTower O L q l) (N : Coordinates (thomAt O q l r))
    (a : ∀ n, chIndex R.couple r n ≃+ (CellAt X n → N.constant))
    (h : ∀ n i j z, a n (chFirst R.couple r n ((a (n+1)).symm (Pi.single j z))) i =
      incidence ω n i j • z) : Nonempty (ChLayers O q l r L R N ω) := by
  let shift := fun n c => (DiskModel.diskThomShift O L q hq l r n c).some.trans
    (N.atSite (point n c))
  let e := fun n c => (shift n c).trans (N.frame (point n c))
  let read (n) := piSum (fun i => ↥(diskCh O q l r n i)) (e n)
  refine ⟨⟨fun n => (a n).trans (read n).symm,shift,fun n => chCoords ω n (a n),?_,?_⟩⟩
  · intro n c z
    change chCoords ω n (a n) ((a n).symm (piSum (fun i => ↥(diskCh O q l r n i)) (e n) (DirectSum.of (fun i => ↥(diskCh O q l r n i)) c z))) = _
    rw [piSum_of]
    exact ch_insert ω n (a n) c (e n c z)
  · exact fun n => ch_diff ω n (a n) (a (n+1)) (chFirst R.couple r n) (h n)
end
end
end IndexGeometry.TOP08.CellPages.Incidence

namespace IndexGeometry.TOP08.CellPages
open CategoryTheory JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec SectionModel
open FibreSectionModel.Layer SectionDegree
noncomputable section
universe u
variable {X U V : TopCat.{u}} {D E A B : Sectioned X}
  (O : Operations.{u}) (P : Precomposition O)

lemma pull_post (v : Maps A D) (w : Maps E B) (x : Stable D E ∅) :
    pull O P B v (FibreStableCone.post O D w x) =
    FibreStableCone.post O A w (pull O P E v x) := by
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨n,a⟩ := x
    obtain ⟨b,hb,b'⟩ := P.formula E v n a
    obtain ⟨c,hc,c'⟩ := P.formula B v n (FibreStableCone.comp (O.liftMap w n) a)
    change P.pre B v (FibreStableCone.post O D w (cls (D := D) (E := E) n a)) =
      FibreStableCone.post O A w (P.pre E v (cls (D := D) (E := E) n a))
    rw [hb,FibreStableCone.post_cls,FibreStableCone.post_cls,hc]
    apply congrArg (cls (D := A) (E := B) n)
    have eq : c.map = (FibreStableCone.comp (O.liftMap w n) b).map :=
      ContinuousMap.ext fun z => (c' z).trans (congrArg (O.liftMap w n).map (b' z).symm)
    cases c
    simp only at eq
    congr

structure FibreFrame (p : C(U,X)) (n : ℕ) where
  model : Sectioned pt.{u}
  out : ∀ x, Maps (stage (F p x) n) model
  back : ∀ x, Maps model (stage (F p x) n)
  left : ∀ x, Track (FibreSectionModel.Layer.comp (back x) (out x)) (ident _)
  right : ∀ x, Track (FibreSectionModel.Layer.comp (out x) (back x)) (ident _)
  forward : ∀ {x y : X} (γ : Path x y) (v : Square (atPoint p x) (atPoint p y)),
    Along p γ v → Track (FibreSectionModel.Layer.comp (out y) (O.liftMap (ptMap v.map) n)) (out x)

namespace FibreFrame
variable {O} {p : C(U,X)} {q : C(V,X)} {n : ℕ}
open FibreStableCone

def fromSource (e : FibreFrame O p n) (x : X) (T : Sectioned pt.{u}) :
    ab O (stage (F p x) n) T ≃+ ab O e.model T where
  toFun := pull O P T (e.back x)
  invFun := pull O P T (e.out x)
  map_add' := map_add _
  left_inv z := (FibreSectionModel.Layer.pre_comp O P T (e.back x) (e.out x) z).symm.trans
    ((pre_track O P T (e.left x) z).trans (pre_id O P T z))
  right_inv z := (FibreSectionModel.Layer.pre_comp O P T (e.out x) (e.back x) z).symm.trans
    ((pre_track O P T (e.right x) z).trans (pre_id O P T z))

def toTarget (e : FibreFrame O p n) (x : X) (T : Sectioned pt.{u}) :
    ab O T (stage (F p x) n) ≃+ ab O T e.model where
  toFun := post O T (e.out x)
  invFun := post O T (e.back x)
  map_add' := map_add _
  left_inv z := (post_comp O T (e.back x) (e.out x) z).trans
    ((post_track O T (e.left x) z).trans (post_ident O T z))
  right_inv z := (post_comp O T (e.out x) (e.back x) z).trans
    ((post_track O T (e.right x) z).trans (post_ident O T z))

variable {k l : ℕ} {b : ℤ}

lemma thom (e : FibreFrame O q (-((b:ℤ)+l)).toNat) :
    ∃ N, thomTransport O q l b N := by
  let T := FibreThomTower.src.{u} ((b:ℤ)+l).toNat
  let h := fun x => e.toTarget x T
  refine ⟨coordinatesOfFrame _ (ab O T e.model) h,?_⟩
  intro x y γ w hw z
  change (h y).symm (h x z) = post O T (O.liftMap (ptMap w.map) _) z
  apply (h y).symm_apply_eq.mpr
  exact ((post_comp O T (e.out y) _ z).trans (post_track O T (e.forward γ w hw) z)).symm

lemma sections (e : FibreFrame O p (l+b.toNat)) (d : FibreFrame O q (k+(-b).toNat)) :
    ∃ M, mapTransport O P p q k l b M := by
  let S := fun x => stage (F p x) (l+b.toNat)
  let T := fun x => stage (F q x) (k+(-b).toNat)
  let h := fun x => (e.fromSource P x (T x)).trans (d.toTarget x e.model)
  refine ⟨coordinatesOfFrame _ (ab O e.model d.model) h,?_⟩
  intro x y γ v w hv hw z
  let a := O.liftMap (ptMap v.map) (l+b.toNat)
  let c := O.liftMap (ptMap w.map) (k+(-b).toNat)
  change (h y).symm (h x z) = post O (S y) c (pull O P (T x) a z)
  apply (h y).symm_apply_eq.mpr
  change post O e.model (d.out x) (pull O P (T x) (e.back x) z) =
    post O e.model (d.out y) (pull O P (T y) (e.back y) (post O (S y) c (pull O P (T x) a z)))
  have H : pull O P (T x) (e.back y) (pull O P (T x) a z) = pull O P (T x) (e.back x) z :=
    by
      obtain ⟨u,hu⟩ := (e.fromSource P x (T x)).symm.surjective z
      change pull O P (T x) (e.out x) u = z at hu
      have eq : pull O P (T x) a z = pull O P (T x) (e.out y) u :=
        (congrArg (pull O P (T x) a) hu.symm).trans
          ((FibreSectionModel.Layer.pre_comp O P (T x) (e.out x) a u).symm.trans
            (pre_track O P (T x) (e.forward γ.symm v hv) u))
      exact (congrArg (pull O P (T x) (e.back y)) eq).trans
        (((e.fromSource P y (T x)).apply_symm_apply u).trans
          ((congrArg (e.fromSource P x (T x)) hu.symm).trans
            ((e.fromSource P x (T x)).apply_symm_apply u)).symm)
  symm
  refine (congrArg (post O e.model (d.out y))
    (pull_post O P (e.back y) c (pull O P (T x) a z))).trans ?_
  exact (post_comp O e.model (d.out y) c _).trans
    ((post_track O e.model (d.forward γ w hw) _).trans (congrArg (post O e.model (d.out x)) H))
end FibreFrame
end
end IndexGeometry.TOP08.CellPages
namespace IndexGeometry.TOP08.CellPages.FibreFrame
open CategoryTheory JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec SectionModel
open FibreSectionModel.Layer TOP05 HomologicalComplex
noncomputable section
universe u
variable {X U : TopCat.{u}} {p : C(U,X)} {k : ℕ} {O : Operations.{u}}

def suspend {n : ℕ} (e : FibreFrame O p n) : FibreFrame O p (n+1) where
  model := e.model.suspend
  out x := up O (e.out x)
  back x := up O (e.back x)
  left x := by
    have h := upTr O (e.left x)
    rw [upComp,upId] at h
    exact h
  right x := by
    have h := upTr O (e.right x)
    rw [upComp,upId] at h
    exact h
  forward γ v hv := by
    have h := upTr O (e.forward γ v hv)
    rw [upComp] at h
    rw [FibreStableCone.step_eq,← FibreStableCone.one_eq O]
    exact h

def iterate (e : FibreFrame O p 0) : ∀ n, FibreFrame O p n
  | 0 => e
  | n+1 => (e.iterate n).suspend

def Positive (o : Orientation p k) {x y : X} (v : Square (atPoint p x) (atPoint p y)) :=
  push v.map k ≫ (o.localIso y).hom = (o.localIso x).hom

lemma Positive.comp {o : Orientation p k} {x y z : X}
    {v : Square (atPoint p x) (atPoint p y)} {w : Square (atPoint p y) (atPoint p z)}
    (hw : Positive o w) (hv : Positive o v) : Positive o (w.comp v) := by
  unfold Positive
  rw [ThomFamilies.functorial.2]
  unfold push
  rw [← Ordinary.push_comp,homologyMap_comp,Category.assoc]
  exact (congrArg (fun a => push v.map k ≫ a) hw).trans hv

lemma positiveAlong (o : Orientation p k) {x y : X} {γ : Path x y}
    {v : Square (atPoint p x) (atPoint p y)} (h : Along p γ v) : Positive o v := by
  obtain ⟨L,a,b,c⟩ := h
  exact o.invariant x y γ v L a b c

lemma positiveId (o : Orientation p k) (x : X) : Positive o (identity (atPoint p x)) :=
  positiveAlong o (γ := Path.refl x)
    ⟨⟨fun a => a.2.val,continuous_snd.subtype_val⟩,fun _ => rfl,fun _ a => a.property,fun _ => rfl⟩

lemma modelInverse {A B : TopCat.{u}} (f : C(A,B)) (g : C(B,A))
    (h : (g.comp f).Homotopic (.id _)) :
    let s : Square (show C(A,pt.{u}) from .const _ PUnit.unit) (.const B PUnit.unit) :=
      ⟨f,.id _,fun _ => rfl⟩
    let t : Square (.const B PUnit.unit) (show C(A,pt.{u}) from .const _ PUnit.unit) :=
      ⟨g,.id _,fun _ => rfl⟩
    Track (FibreStableCone.comp (ptMap t.map) (ptMap s.map)) (ident _) := by
  intro s t
  obtain ⟨H⟩ := h
  have e := ThomFamilies.homotopy (t.comp s) (identity _) H
    (ContinuousMap.Homotopy.refl (.id _)) (fun _ _ => rfl)
  rw [ThomFamilies.functorial.2,ThomFamilies.functorial.1] at e
  obtain ⟨G⟩ := e
  exact ⟨G.toHomotopy.toContinuousMap,G.map_zero_left,G.map_one_left,fun _ _ => rfl,
    fun i _ => G.prop i _ (Set.mem_singleton _),fun _ _ h => h.elim⟩

lemma common (hp : Spherical p k) : ∃ D, ∀ x, ConeEquiv (F p x) D := by
  let A := TopCat.of (ULift.{u} ↥(P202.Cellular.Sphere k))
  refine ⟨atPt (space (show C(A,pt.{u}) from .const _ PUnit.unit)),fun x => ?_⟩
  let e := (hp.2 x).some.trans (Homeomorph.ulift.symm.toHomotopyEquiv (X := ↥(P202.Cellular.Sphere k)))
  exact ⟨_,_,modelInverse (A := fibre p x) (B := A) e.toFun e.invFun e.left_inv,
    modelInverse (A := A) (B := fibre p x) e.invFun e.toFun e.right_inv⟩

def Rigidity (o : Orientation p k) : Prop :=
  ∀ {x y : X} (v w : Square (atPoint p x) (atPoint p y)),
    Positive o v → Positive o w → Track (ptMap v.map) (ptMap w.map)

lemma fixed {o : Orientation p k} (hr : Rigidity o) {x : X}
    (v : Square (atPoint p x) (atPoint p x)) (hv : Positive o v) :
    Track (ptMap v.map) (ident _) := by
  have h := hr v _ hv (positiveId o x)
  rw [ThomFamilies.functorial.1] at h
  exact h

lemma existsFrame (O : Operations.{u}) (hp : Spherical p k) (o : Orientation p k)
    (hr : Rigidity o) : Nonempty (FibreFrame O p 0) := by
  obtain ⟨D,hD⟩ := common hp
  choose f g h₁ h₂ using hD
  let r := fun x : X => Quotient.out (Quotient.mk (pathSetoid X) x)
  have jr (x : X) : Joined x (r x) := Quotient.exact (Quotient.out_eq (Quotient.mk (pathSetoid X) x)).symm
  have eq {x y : X} (γ : Path x y) : r x = r y :=
    congrArg Quotient.out (Quotient.sound (s := pathSetoid X) (show Joined x y from ⟨γ⟩))
  have aux (x y : X) (j : Joined x y) : ∃ v : Square (atPoint p x) (atPoint p y), Positive o v := by
    obtain ⟨v,hv⟩ := alongExists p hp.1 j.somePath
    exact ⟨v,positiveAlong o hv⟩
  choose a ha using fun x => aux x (r x) (jr x)
  choose b hb using fun x => aux (r x) x (jr x).symm
  have l (x : X) := fixed hr _ ((hb x).comp (ha x))
  have t (x : X) := fixed hr _ ((ha x).comp (hb x))
  simp only [ThomFamilies.functorial.2] at l t
  refine ⟨⟨D,fun x => comp (f (r x)) (ptMap (a x).map),
    fun x => comp (ptMap (b x).map) (g (r x)),?_,?_,?_⟩⟩
  · intro x
    exact trJoin (trComp (h₁ (r x)) (ptMap (b x).map) (ptMap (a x).map)) (l x)
  · intro x
    exact trJoin (trComp (t x) (f (r x)) (g (r x))) (h₂ (r x))
  · intro x y γ v hv
    rw [O.start]
    have compare (i j : X) (e : i = j) (s : Square (atPoint p x) (atPoint p i))
        (u : Square (atPoint p y) (atPoint p j)) (hs : Positive o s) (hu : Positive o u) :
        Track (comp (comp (f j) (ptMap u.map)) (ptMap v.map)) (comp (f i) (ptMap s.map)) := by
      subst j
      have h := hr _ s (hu.comp (positiveAlong o hv)) hs
      rw [ThomFamilies.functorial.2] at h
      exact trComp h (f i) (ident _)
    exact compare _ _ (eq γ) _ _ (ha x) (ha y)
end
end IndexGeometry.TOP08.CellPages.FibreFrame

namespace IndexGeometry.TOP08.CellPages.FibreFrame
open CategoryTheory JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec SectionModel
open FibreSectionModel.Layer TOP05 HomologicalComplex P202.Cellular
open scoped unitInterval
noncomputable section
universe u
variable {X U : TopCat.{u}} {p : C(U,X)} {k : ℕ}

abbrev ballBoundary (k : ℕ) := TopCat.of (ULift.{u} ↥(Sphere k))
abbrev projection (k : ℕ) : C(ballBoundary.{u} k,pt.{u}) := .const _ PUnit.unit

def degreeInjective (k : ℕ) : Prop :=
  ∀ s t : Square (projection.{u} k) (projection k),
    push s.map k = push t.map k → Track (ptMap s.map) (ptMap t.map)

lemma degreeZero : degreeInjective.{u} 0 := by
  have : IsEmpty (ballBoundary.{u} 0) := by
    refine ⟨fun x => ?_⟩
    have hx : ‖x.down.val‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using x.down.property
    rw [Subsingleton.elim x.down.val 0,norm_zero] at hx
    exact zero_ne_one hx
  intro s t _
  have eq : s = t := by
    cases s
    cases t
    congr 1
    · exact ContinuousMap.ext fun x => isEmptyElim x
    · exact Subsingleton.elim _ _
  subst t
  exact ⟨⟨fun z => s.map.hom z.2,s.map.hom.continuous.comp continuous_snd⟩,
    fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => s.map.point_eq,fun _ _ h => h.elim⟩

lemma flipTrack {A B : Sectioned X} {f g : Maps A B} (h : Track f g) : Track g f := by
  obtain ⟨H,a,b,c,d,e⟩ := h
  exact ⟨⟨fun z => H (unitInterval.symm z.1,z.2),by fun_prop⟩,
    fun z => by simpa using b z,fun z => by simpa using a z,
    fun t => c (unitInterval.symm t),fun t => d (unitInterval.symm t),fun _ _ h => h.elim⟩

lemma cancelTrack {A B C D : Sectioned X} (a : Maps C A) (a' : Maps A C)
    (b : Maps B D) (b' : Maps D B) (ha : Track (comp a a') (ident _))
    (hb : Track (comp b' b) (ident _)) {f g : Maps A B}
    (h : Track (comp b (comp f a)) (comp b (comp g a))) : Track f g := by
  have t (v : Maps A B) :
      Track (comp b' (comp (comp b (comp v a)) a')) v :=
    trJoin (trComp hb (ident _) (comp v (comp a a'))) (trComp ha v (ident _))
  exact trJoin (flipTrack (t f)) (trJoin (trComp h b' a') (t g))

lemma rigidityOfDegree (hp : Spherical p k) (o : Orientation p k)
    (hd : degreeInjective.{u} k) : Rigidity o := by
  intro x y v w hv hw
  have eq : push v.map k = push w.map k := (cancel_mono (o.localIso y).hom).mp (hv.trans hw.symm)
  let e := (hp.2 x).some.trans (Homeomorph.ulift.symm.toHomotopyEquiv (X := ↥(Sphere k)))
  let d := (hp.2 y).some.trans (Homeomorph.ulift.symm.toHomotopyEquiv (X := ↥(Sphere k)))
  let a : Square (projection k) (atPoint p x) := ⟨e.invFun,.id _,fun _ => rfl⟩
  let b : Square (atPoint p y) (projection k) := ⟨d.toFun,.id _,fun _ => rfl⟩
  have h := hd (b.comp (v.comp a)) (b.comp (w.comp a)) (by
    simp only [ThomFamilies.functorial.2]
    unfold push at *
    simp only [← Ordinary.push_comp,homologyMap_comp,eq])
  simp only [ThomFamilies.functorial.2] at h
  exact cancelTrack (ptMap a.map) _ (ptMap b.map) _
    (modelInverse (A := fibre p x) (B := ballBoundary k) e.toFun e.invFun e.left_inv)
    (modelInverse (A := fibre p y) (B := ballBoundary k) d.toFun d.invFun d.left_inv) h
end
end IndexGeometry.TOP08.CellPages.FibreFrame

namespace IndexGeometry.TOP08.CellPages
open CategoryTheory JointGeometry.Spectra.Specs ThomFamily FibreEvaluationSpec P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
noncomputable section
universe u

/-- The matrix calculation with one input cell and one output cell at a time.
The two maps use opposite orders of the cell dimensions. -/
def attachingMatrices : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (T : SectionTower O P L p q k l unitParam) (R : FibreThomTower.ThomTower O L q l),
    ∃ ω : ∀ n, DiskOrientation.{u} n, ∀ (b : ℤ)
      (M : Coordinates (mapsAt O p q k l b)) (N : Coordinates (thomAt O q l b)),
      mapTransport O P p q k l b M → thomTransport O q l b N →
      ∃ (a : ∀ n, coIndex T.C b n ≃+ (CellAt X n → M.constant))
        (d : ∀ n, chIndex R.couple b n ≃+ (CellAt X n → N.constant)),
        (∀ n i j z, a (n+1) (coFirst T.C b n ((a n).symm (Pi.single i z))) j =
          Incidence.incidence ω n i j • z) ∧
        (∀ n i j z, d n (chFirst R.couple b n ((d (n+1)).symm (Pi.single j z))) i =
          Incidence.incidence ω n i j • z)

theorem computationOfMatrices
    (degree : ∀ n, FibreFrame.degreeInjective.{u} (n+1))
    (matrices : attachingMatrices.{u}) : computation.{u} := by
  have hd : ∀ n, FibreFrame.degreeInjective.{u} n
    | 0 => FibreFrame.degreeZero
    | n+1 => degree n
  apply assemble
  intro O P L X U V inst fin p q k l hp hq op oq T R
  obtain ⟨e⟩ := FibreFrame.existsFrame O hp op (FibreFrame.rigidityOfDegree hp op (hd k))
  obtain ⟨d⟩ := FibreFrame.existsFrame O hq oq (FibreFrame.rigidityOfDegree hq oq (hd l))
  obtain ⟨ω,hω⟩ := matrices O P L p q k l hp hq op oq T R
  refine ⟨ω,fun b => ?_⟩
  obtain ⟨M,hm⟩ := FibreFrame.sections (k := k) (l := l) (b := b) P (e.iterate _) (d.iterate _)
  obtain ⟨N,hn⟩ := FibreFrame.thom (l := l) (b := b) (d.iterate _)
  obtain ⟨a,c,ha,hc⟩ := hω b M N hm hn
  exact ⟨M,N,hm,hn,Incidence.coLayers ω hp.1 hq.1 T M a ha,
    Incidence.chLayers ω hq.1 R N c hc⟩

/-- Both cellular differentials use the disk generators of the same integral
cellular complex, with orientations fixed before choosing a coefficient row. -/
theorem orientedMatrices : attachingMatrices.{u} := by
  intro O P L X U V _ _ p q k l hp hq op oq T R
  let ω := Incidence.orientations X
  let B := Incidence.basis ω X
  have hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n) :=
    Incidence.basis_disk ω
  refine ⟨ω, ?_⟩
  intro b M N hm hn
  obtain ⟨a,ha⟩ := SectionIncidence.prove_matrix O P L p q k l hp hq op oq ω B hB b T M hm
  obtain ⟨d,hd⟩ := prove_thomIncidence O P L p q k l hp hq op oq ω B hB b R N hn
  exact ⟨a,d,ha,hd⟩

/-- The second pages of the section and Thom towers in parallel coordinates
for the two oriented coefficient systems. -/
theorem prove_computation : computation.{u} :=
  computationOfMatrices Degree.degree orientedMatrices

end
end IndexGeometry.TOP08.CellPages

namespace IndexGeometry.TOP08.CellPages.LocalComparison
open P202.Cellular JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular hiding homology
open scoped DirectSum Classical Simplicial
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}}

/-- The path-class action of the coefficient system as an integral local system. -/
def system (A : LocalSpec.System.{u,u} X) : Top03Specs.LocalSystem.{u,u} X where
  obj x := ModuleCat.of ℤ (A.F x.as)
  map p := ModuleCat.ofHom (A.transport p).toAddMonoidHom.toIntLinearMap
  map_id x := ModuleCat.hom_ext (LinearMap.ext (A.refl x.as))
  map_comp p q := ModuleCat.hom_ext (LinearMap.ext (A.comp p q))

variable {G : X → Ab.{u}} (M : Coordinates G)

lemma parallel {x y : X} (p : Path.Homotopic.Quotient x y) (z : M.sys.F x) :
    M.frame y (M.sys.transport p z) = M.frame x z := by
  induction p using Quotient.inductionOn with
  | _ p => exact M.parallel p z

def frame {n : ℕ} (s : Simplex X n) : Fiber (system M.sys) s ≃+ M.constant :=
  M.frame (vertex s 0)

lemma frame_face {n : ℕ} (s : Simplex X (n+1)) (i : Fin (n+2)) (x : Fiber (system M.sys) s) :
    frame M (face i s) (faceTransport (system M.sys) i s x) = frame M s x :=
  parallel M (x := vertex s 0) (y := vertex (face i s) 0)
    (simplexArrow (SimplexCategory.δ i).op s) x

lemma frame_face_symm {n : ℕ} (s : Simplex X (n+1)) (i : Fin (n+2))
    (x : Fiber (system M.sys) (face i s)) :
    frame M s ((faceTransport (system M.sys) i s).symm x) = frame M (face i s) x := by
  rw [← frame_face M s i, LinearEquiv.apply_symm_apply]

variable [CWStructure X]

abbrev pair (X : TopCat.{u}) [CWStructure X] : Pair.{u} := ⟨X,(emptyPair X).carrier⟩

/-- No simplex lies in the empty subcomplex, even in degree zero. -/
def allSimplices (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    Outside (pair X) n ≃ Simplex X n where
  toFun s := s.val
  invFun s := ⟨s,fun h => by
    have e : vertex s 0 ∈ (emptyPair X).carrier := h _
    simp [Subcomplex.carrier,emptyPair] at e⟩
  left_inv _ := rfl
  right_inv _ := rfl

def basis (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    Module.Basis (Simplex X n) ℤ ((Sing (emptyPair X)).X n) :=
  (P202.RelativeSingularChains.quotient_basis ℤ (pair X) n).choose.reindex (allSimplices X n)

lemma basis_eq {n : ℕ} (s : Simplex X n) :
    basis X n s = (projection (chainFunctor ℤ ℤ) (pair X)).f n (Finsupp.single s 1) := by
  let q := P202.RelativeSingularChains.quotient_basis ℤ (pair X) n
  exact (q.choose.reindex_apply (allSimplices X n) s).trans
    (q.choose_spec ((allSimplices X n).symm s))

lemma basis_d {n : ℕ} (s : Simplex X (n+1)) :
    (Sing (emptyPair X)).d (n+1) n (basis X (n+1) s) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • basis X n (face i s) := by
  let π := projection (chainFunctor ℤ ℤ) (pair X)
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (π.comm (n+1) n).symm) (Finsupp.single s 1)
  change π.f n (boundary ℤ ℤ X n (Finsupp.single s 1)) =
    (Sing (emptyPair X)).d (n+1) n (π.f (n+1) (Finsupp.single s 1)) at h
  rw [basis_eq, ← h, P202.SingularChains.boundary_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,basis_eq]

def coRead (n : ℕ) :
    (cochains (system M.sys)).X n ≃+ ((Sing (emptyPair X)).X n →+ M.constant) :=
  (cochainDegree (system M.sys) n).toLinearEquiv.toAddEquiv.trans
    ((AddEquiv.piCongrRight (fun s : Simplex X n => frame M s)).trans
      (Incidence.coRead (basis X n) M.constant).symm)

lemma co_eval (n : ℕ) (x) (s : Simplex X n) :
    coRead M n x (basis X n s) = frame M s ((cochainDegree (system M.sys) n).hom x s) :=
  congrFun ((Incidence.coRead (basis X n) M.constant).apply_symm_apply
    (fun t => frame M t ((cochainDegree (system M.sys) n).hom x t))) s

lemma co_diff (n : ℕ) (x) :
    coRead M (n+1) ((cochains (system M.sys)).d n (↑(n+1 : ℕ)) x) =
      coD (Sing (emptyPair X)) M.constant n (n+1) (coRead M n x) := by
  apply (Incidence.coRead (basis X (n+1)) M.constant).injective
  funext s
  change coRead M (n+1) _ (basis X (n+1) s) =
    coRead M n x ((Sing (emptyPair X)).d (n+1) n (basis X (n+1) s))
  have h := (Top03.LocalSingular.differential X (system M.sys) n s 0
    ((cochainDegree (system M.sys) n).hom x)).2
  rw [Iso.hom_inv_id_apply] at h
  rw [co_eval, h, basis_d, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, frame_face_symm, co_eval]

def chRead (n : ℕ) :
    (chains (system M.sys)).X n ≃+ (M.constant ⊗[ℤ] (Sing (emptyPair X)).X n) :=
  (chainDegree (system M.sys) n).toLinearEquiv.toAddEquiv.trans
    ((DirectSum.congrAddEquiv (fun s : Simplex X n => frame M s)).trans
      (((finsuppLEquivDirectSum ℤ M.constant (Simplex X n)).symm.toAddEquiv).trans
        (TensorProduct.equivFinsuppOfBasisRight (basis X n)).symm.toAddEquiv))

lemma ch_gen {n : ℕ} (s : Simplex X n) (z : Fiber (system M.sys) s) :
    chRead M n ((chainDegree (system M.sys) n).inv (generator (system M.sys) s z)) =
      frame M s z ⊗ₜ[ℤ] basis X n s := by
  let f := fun t : Simplex X n => (frame M t).toAddMonoidHom
  have h : DirectSum.map f (generator (system M.sys) s z) =
      DirectSum.lof ℤ (Simplex X n) (fun _ => ↥M.constant) s (frame M s z) :=
    DirectSum.map_of f s z
  change (TensorProduct.equivFinsuppOfBasisRight (basis X n)).symm
    ((finsuppLEquivDirectSum ℤ M.constant (Simplex X n)).symm
      (DirectSum.map f ((chainDegree _ n).hom ((chainDegree _ n).inv _)))) = _
  rw [Iso.inv_hom_id_apply,h,finsuppLEquivDirectSum_symm_lof,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  simp

lemma ch_diff (n : ℕ) (x) :
    chRead M n ((chains (system M.sys)).d (↑(n+1 : ℕ)) n x) =
      chD (Sing (emptyPair X)) M.constant (n+1) n (chRead M (n+1) x) := by
  let L := system M.sys
  obtain ⟨c,rfl⟩ := (chainDegree L (n+1)).symm.toLinearEquiv.surjective x
  change chRead M n ((chains L).d (↑(n+1 : ℕ)) n ((chainDegree L (n+1)).inv c)) =
    chD _ _ _ _ (chRead M (n+1) ((chainDegree L (n+1)).inv c))
  induction c using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of s z =>
    have h := congrArg (chainDegree L n).inv
      (Top03.LocalSingular.differential X L n s z 0).1
    rw [Iso.hom_inv_id_apply] at h
    change chRead M n ((chains L).d (↑(n+1 : ℕ)) n
      ((chainDegree L (n+1)).inv (generator L s z))) =
        chD _ _ _ _ (chRead M (n+1) ((chainDegree L (n+1)).inv (generator L s z)))
    rw [h, ch_gen]
    change _ = frame M s z ⊗ₜ[ℤ] (Sing (emptyPair X)).d (n+1) n (basis X (n+1) s)
    rw [basis_d, TensorProduct.tmul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, map_zsmul, ch_gen, frame_face]
    exact (map_zsmul (TensorProduct.mk ℤ M.constant ((Sing (emptyPair X)).X n) (frame M s z))
      ((-1:ℤ)^i.val) (basis X n (face i s))).symm

section
variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Transfer the categorical homology quotient along coordinates on the middle group. -/
def shortComplexEquiv (S : ShortComplex (ModuleCat.{u} ℤ)) (f : A →+ B) (g : B →+ C)
    (e : S.X₂ ≃+ B) (hz : ∀ x, S.g x = 0 ↔ g (e x) = 0)
    (hb : ∀ x, x ∈ S.f.hom.toAddMonoidHom.range ↔ e x ∈ f.range) :
    S.homology ≃+ homology f g := by
  let d := S.f.hom.toAddMonoidHom
  let t := S.g.hom.toAddMonoidHom
  letI : Module ℤ ↥S.g.hom.ker := S.g.hom.ker.module
  have he : S.moduleCatToCycles.range.toAddSubgroup = d.range.comap t.ker.subtype := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,Subtype.ext hy⟩
  let h : S.homology ≃+ homology d t := S.moduleCatHomologyIso.toLinearEquiv.toAddEquiv.trans
    (QuotientAddGroup.quotientAddEquivOfEq he)
  let a : Morphism d t f g :=
    ⟨e.toAddMonoidHom, fun x hx => (hz x).mp hx, fun x => (hb _).mp ⟨x,rfl⟩⟩
  let b : Morphism f g d t :=
    ⟨e.symm.toAddMonoidHom, fun x hx => (hz (e.symm x)).mpr (by rw [e.apply_symm_apply]; exact hx),
      fun x => (hb (e.symm (f x))).mpr (by rw [e.apply_symm_apply]; exact ⟨x,rfl⟩)⟩
  have ha : Function.LeftInverse b.induced a.induced := a.retract b fun x _ => by
    change e.symm (e x) - x ∈ _
    rw [e.symm_apply_apply, sub_self]
    exact zero_mem _
  have hb' : Function.LeftInverse a.induced b.induced := b.retract a fun x _ => by
    change e (e.symm x) - x ∈ _
    rw [e.apply_symm_apply, sub_self]
    exact zero_mem _
  exact h.trans (AddEquiv.ofBijective a.induced ⟨ha.injective,hb'.surjective⟩)

end

/-- Comparison with all singular cochains carrying their coefficient at vertex zero. -/
def cohomologyEquiv (n : ℕ) :
    Top03Specs.LocalSingular.cohomology (system M.sys) n ≃+
      coH (Sing (emptyPair X)) M.constant n := by
  let L := system M.sys
  let K := cochains L
  let a := K.homologyIsoSc' (↑n-1) n (↑(n+1 : ℕ))
    (ComplexShape.prev_eq' _ (by simp)) (ComplexShape.next_eq' _ (by simp))
  refine a.toLinearEquiv.toAddEquiv.trans
    (shortComplexEquiv _ _ _ (coRead M n) ?_ ?_)
  · intro x
    change K.d n (↑(n+1 : ℕ)) x = 0 ↔
      coD (Sing (emptyPair X)) M.constant n (n+1) (coRead M n x) = 0
    rw [← co_diff, map_eq_zero_iff _ (coRead _ _).injective]
  · intro x
    change x ∈ (K.d (↑n-1) n).hom.toAddMonoidHom.range ↔
      coRead M n x ∈ (coD (Sing (emptyPair X)) M.constant (n-1) n).range
    cases n with
    | succ m =>
      rw [show ((↑(m+1 : ℕ):ℤ)-1) = ↑m by omega]
      exact rangeChange _ _ _ _ (co_diff M m) x
    | zero =>
      have h : K.d (↑(0:ℕ)-1) (↑(0:ℕ)) = 0 :=
        ((Top03.LocalSingular.zero_terms X L).2 _ (by omega)).2.eq_of_src _ _
      rw [h, Nat.zero_sub, coZero]
      change x ∈ (0 : _ →+ _).range ↔ _
      simp

/-- Comparison with finite singular chains carrying their coefficient at vertex zero. -/
def homologyEquiv (n : ℕ) :
    Top03Specs.LocalSingular.homology (system M.sys) n ≃+
      chH (Sing (emptyPair X)) M.constant n := by
  let L := system M.sys
  let K := chains L
  let a := K.homologyIsoSc' (↑(n+1 : ℕ)) n (↑n-1)
    (ComplexShape.prev_eq' _ (by simp)) (ComplexShape.next_eq' _ (by simp))
  refine a.toLinearEquiv.toAddEquiv.trans
    (shortComplexEquiv _ _ _ (chRead M n) ?_ ?_)
  · intro x
    change K.d n (↑n-1) x = 0 ↔
      chD (Sing (emptyPair X)) M.constant n (n-1) (chRead M n x) = 0
    cases n with
    | succ m =>
      rw [show ((↑(m+1 : ℕ):ℤ)-1) = ↑m by omega, Nat.add_sub_cancel, ← ch_diff,
        map_eq_zero_iff _ (chRead _ _).injective]
    | zero =>
      have h : K.d (↑(0:ℕ)) (↑(0:ℕ)-1) = 0 :=
        (Top03.LocalSingular.zero_terms X L).1 _
      rw [h, Nat.zero_sub, chZero]
      exact iff_of_true rfl rfl
  · exact rangeChange _ _ _ _ (ch_diff M n)

end IndexGeometry.TOP08.CellPages.LocalComparison

namespace IndexGeometry.TOP08.CellPages
open ThomFamily FibreEvaluationSpec P202.Cellular LocalComparison
universe u

/-- The same second pages expressed directly in the TOP-03 singular complexes
with path transport. The rows have total degrees b − n and n + b respectively. -/
theorem localPages (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (T : SectionTower O P L p q k l unitParam) (R : FibreThomTower.ThomTower O L q l) (b : ℤ) :
    ∃ (M : Coordinates (mapsAt O p q k l b)) (N : Coordinates (thomAt O q l b)),
      mapTransport O P p q k l b M ∧ thomTransport O q l b N ∧
      ∀ n : ℕ,
        Nonempty ((T.S.page 1 n (n-b)).G ≃+
          Top03Specs.LocalSingular.cohomology (system M.sys) n) ∧
        Nonempty ((R.pages.page 1 (-↑n) (-↑n-b)).G ≃+
          Top03Specs.LocalSingular.homology (system N.sys) n) := by
  obtain ⟨_,rows⟩ := prove_computation O P L p q k l hp hq op oq T R
  obtain ⟨M,N,hm,hn,_,_,pages,_⟩ := rows b
  refine ⟨M,N,hm,hn,fun n => ?_⟩
  obtain ⟨⟨a⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := pages n
  exact ⟨⟨(a.trans c).trans (cohomologyEquiv M n).symm⟩,
    ⟨(d.trans e).trans (homologyEquiv N n).symm⟩⟩

end IndexGeometry.TOP08.CellPages
