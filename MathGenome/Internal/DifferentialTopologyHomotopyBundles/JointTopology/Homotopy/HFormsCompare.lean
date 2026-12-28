import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFormsLayers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HIntegrate
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Limits Opposite SSet
open scoped Simplicial
namespace JointTopology.Homotopy.Compare
open PL PL.Integration Layers SimpCochain
open private modelF encodeF bijF natF modelC encodeC bijC natC from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFormsLayers
universe u
set_option backward.isDefEq.respectTransparency false

structure Space where
  V : SSet.{u} → Type u
  [grp : ∀ K, AddCommGroup (V K)]
  [modQ : ∀ K, Module ℚ (V K)]
  p : ∀ {L K : SSet.{u}}, (L ⟶ K) → V K →ₗ[ℚ] V L
  T : SSet.{u}
  e : ∀ K, V K → (K ⟶ T)
  bij : ∀ K, Function.Bijective (e K)
  nat : ∀ {L K : SSet.{u}} (i : L ⟶ K) a, e L (p i a) = i ≫ e K a
  onto : ∀ {L K : SSet.{u}} (i : L ⟶ K) [Mono i], Function.Surjective (p i)

attribute [instance] Space.grp Space.modQ

abbrev product (A B : Space.{u}) : Space.{u} where
  V K := A.V K × B.V K
  p i := (A.p i).prodMap (B.p i)
  T := Limits.prod A.T B.T
  e K a := prod.lift (A.e K a.1) (B.e K a.2)
  bij K := by
    constructor
    · intro a b h
      exact Prod.ext ((A.bij K).1 (by simpa using congrArg (· ≫ prod.fst) h))
        ((B.bij K).1 (by simpa using congrArg (· ≫ prod.snd) h))
    · intro g
      obtain ⟨a,ha⟩ := (A.bij K).2 (g ≫ prod.fst)
      obtain ⟨b,hb⟩ := (B.bij K).2 (g ≫ prod.snd)
      exact ⟨(a,b), by apply prod.hom_ext <;> simp [ha,hb]⟩
  nat := by
    intro L K i a
    apply prod.hom_ext <;> simp [A.nat,B.nat]
  onto := by
    intro L K i hi a
    obtain ⟨x,hx⟩ := A.onto i a.1
    obtain ⟨y,hy⟩ := B.onto i a.2
    exact ⟨(x,y),Prod.ext hx hy⟩

variable {S : SimplexSystem} (P : PolynomialForms.{u} S)
abbrev formsV (q : ℕ) : Space.{u} where
  V := Forms P q
  p := fp P q
  T := modelF S q
  e := encodeF P q
  bij := bijF P q
  nat := natF P q
  onto i := (forms P q i).1

abbrev cochainsV (q : ℕ) : Space.{u} where
  V := NC q
  p := cp q
  T := modelC q
  e := encodeC q
  bij := bijC q
  nat := natC q
  onto i := (cochains.1 q i).1

structure Arrow (A B : Space.{u}) where
  f : ∀ K, A.V K →ₗ[ℚ] B.V K
  nat : ∀ {L K : SSet.{u}} (i : L ⟶ K) a, f L (A.p i a) = B.p i (f K a)

variable {A B C : Space.{u}}
def Extends (D : Arrow A B) : Prop :=
  ∀ {L K : SSet.{u}} (i : L ⟶ K) [Mono i] (a : A.V L), D.f L a = 0 →
    ∃ b, D.f K b = 0 ∧ A.p i b = a

def Solves (D : Arrow A B) (E : Arrow B C) : Prop :=
  ∀ {L K : SSet.{u}} (i : L ⟶ K) [Mono i] (x : B.V K), E.f K x = 0 →
    B.p i x = 0 → ∃ a, D.f K a = x ∧ A.p i a = 0

lemma emptyZero (A : Space.{u}) (K : SSet.{u}) (x : A.V K) :
    A.p (absSub K).ι x = 0 := by
  apply (A.bij _).1
  ext j y
  exact False.elim y.property

lemma extendNext {D : Arrow A B} {E : Arrow B C} (h : Solves D E)
    (sq : ∀ K a, E.f K (D.f K a) = 0) : Extends E := by
  intro L K i hi x hx
  obtain ⟨a,ha,_⟩ := h (absSub L).ι x hx (emptyZero B L x)
  obtain ⟨b,hb⟩ := A.onto i a
  exact ⟨D.f K b,sq K b, by rw [← D.nat,hb,ha]⟩

lemma solve {D : Arrow A B} {E : Arrow B C} (h : Extends D)
    (simplex : ∀ n (x : B.V Δ[n]), E.f _ x = 0 → ∃ a, D.f _ a = x) :
    Solves D E := by
  obtain ⟨v,hv⟩ := (A.bij A.T).2 (𝟙 _)
  let g := B.e A.T (D.f _ v)
  have nat (Y : SSet.{u}) (a : A.V Y) : A.e Y a ≫ g = B.e Y (D.f Y a) := by
    have e : A.p (A.e Y a) v = a := (A.bij _).1 (by rw [A.nat,hv,Category.comp_id])
    unfold g
    rw [← B.nat,← D.nat,e]
  intro L K i hi x hx hz
  let k := B.e K x
  have hp : ∀ n, HasLiftingProperty (boundary n).ι (pullback.snd g k) := by
    intro n
    constructor
    intro t s sq
    let j := (boundary.{u} n).ι
    obtain ⟨a,ha⟩ := (A.bij _).2 (t ≫ pullback.fst g k)
    have da : D.f _ a = B.p j (B.p s x) := by
      apply (B.bij _).1
      rw [← nat,ha,Category.assoc,pullback.condition,← Category.assoc,sq.w,
        Category.assoc,B.nat,B.nat]
    obtain ⟨b,hb⟩ := simplex n (B.p s x) (by rw [E.nat,hx,map_zero])
    obtain ⟨c,hc,ec⟩ := h j (a - A.p j b) (by rw [map_sub,D.nat,hb,da,sub_self])
    have w : A.e _ (c+b) ≫ g = s ≫ k := by
      rw [nat,map_add,hc,zero_add,hb,B.nat]
    refine ⟨⟨⟨pullback.lift _ _ w, ?_, pullback.lift_snd _ _ _⟩⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,← A.nat,map_add,ec,sub_add_cancel,ha]
    · rw [Category.assoc,pullback.lift_snd,sq.w]
  have := liftAgainstMonos _ hp i
  have w : A.e L 0 ≫ g = i ≫ k := by rw [nat,map_zero,← hz,B.nat]
  have sq : CommSq (pullback.lift _ _ w) i (pullback.snd g k) (𝟙 K) :=
    ⟨by rw [pullback.lift_snd,Category.comp_id]⟩
  obtain ⟨a,ha⟩ := (A.bij _).2 (sq.lift ≫ pullback.fst g k)
  refine ⟨a,(B.bij _).1 ?_,(A.bij _).1 ?_⟩
  · rw [← nat,ha,Category.assoc,pullback.condition,← Category.assoc,sq.fac_right,Category.id_comp]
  · rw [A.nat,ha,← Category.assoc,sq.fac_left,pullback.lift_fst]

variable {n q : ℕ}
def prepend (x : (Δ[n] : SSet.{u}) _⦋q⦌) : (Δ[n] : SSet.{u}) _⦋q+1⦌ :=
  stdSimplex.objMk ⟨Fin.cons (0 : Fin (n+1)) (fun i => x i), by
    intro i j h
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        simp only [Fin.cons_succ]
        exact x.down.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

lemma prepS (x : (Δ[n] : SSet.{u}) _⦋q⦌) (i : Fin (q+1)) :
    prepend x i.succ = x i := by simp [prepend]

lemma first (x : (Δ[n] : SSet.{u}) _⦋q⦌) : Δ[n].δ 0 (prepend x) = x := by
  apply stdSimplex.ext
  intro i
  simp [stdSimplex.δ_apply,prepS]

lemma later (x : (Δ[n] : SSet.{u}) _⦋q+1⦌) (i : Fin (q+2)) :
    Δ[n].δ i.succ (prepend x) = prepend (Δ[n].δ i x) := by
  apply stdSimplex.ext
  intro j
  cases j using Fin.cases with
  | zero => rw [stdSimplex.δ_apply,Fin.succ_succAbove_zero]; rfl
  | succ j => rw [stdSimplex.δ_apply,Fin.succ_succAbove_succ,prepS,prepS,stdSimplex.δ_apply]

lemma prepDeg (x : (Δ[n] : SSet.{u}) _⦋q⦌) (hx : x ∈ Δ[n].degenerate q) :
    prepend x ∈ Δ[n].degenerate (q+1) := by
  by_contra h
  have h' := (stdSimplex.mem_nonDegenerate_iff_strictMono _).mp
    ((mem_nonDegenerate_iff_notMem_degenerate Δ[n] _).mpr h)
  apply ((mem_nonDegenerate_iff_notMem_degenerate Δ[n] x).mp
    ((stdSimplex.mem_nonDegenerate_iff_strictMono x).mpr ?_)) hx
  intro i j hij
  simpa only [prepS] using h' (Fin.succ_lt_succ_iff.mpr hij)

structure Data (I : Integral S) where
  F : Transform P
  d : Differential.{u}
  ev : ∀ q K a x, (F q K a).val.val x = I q (((P.obj K).ev ⦋q⦌ x).toAlgHom a.val)
  delta : ∀ q K a, (d q K a).val = (complex (absSub K)).d q (q+1) a.val
  chain : ∀ q K a, F (q+1) K (df P q K a) = d q K (F q K a)
  nat : ∀ {L K} (i : L ⟶ K) q a, F q L (fp P q i a) = cp q i (F q K a)

variable {P} {I : Integral S} (M : Data P I)
lemma cocycle {q : ℕ} (a : NC q (Δ[n] : SSet.{u})) (h : M.d q _ a = 0)
    (x : (Δ[n] : SSet.{u}) _⦋q⦌) :
    a.val.val x = ∑ i : Fin (q+1), (-1 : ℤ)^i.val • a.val.val (Δ[n].δ i.succ (prepend x)) := by
  have e := faces (absSub Δ[n]) q a.val (prepend x)
  rw [← M.delta,h,Fin.sum_univ_succ,first] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib] at e
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e.symm)

lemma primitiveC (a : NC (q+1) (Δ[n] : SSet.{u})) (h : M.d _ _ a = 0) :
    ∃ b, M.d q _ b = a := by
  refine ⟨⟨⟨fun x => a.val.val (prepend x), fun _ h => False.elim h⟩,
    fun x hx => a.property _ (prepDeg x hx)⟩,?_⟩
  apply Subtype.ext
  rw [M.delta]
  apply Subtype.ext
  funext x
  rw [faces (absSub Δ[n]) q _ x,cocycle M a h x]
  simp only [later]

def top (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.yonedaEquiv (𝟙 _)

lemma primitiveF (x : Forms P (q+1) (Δ[n] : SSet.{u})) (hx : df P _ _ x = 0) :
    ∃ a, df P q _ a = x := by
  let e := (P.obj Δ[n]).ev ⦋n⦌ (top n)
  obtain ⟨ε,h,_,ep,_,hp,_,eq⟩ := C5_12.contraction _ (S.form ⦋n⦌)
  have gx := e.graded x.property
  have dx : (S.form ⦋n⦌).A.d (e.toAlgHom x.val) = 0 := by
    rw [← e.chain,show (P.obj Δ[n]).A.d x.val = 0 from congrArg Subtype.val hx,map_zero]
  have ex := eq (e.toAlgHom x.val)
  rw [dx,map_zero,add_zero,ep q _ gx,map_zero,sub_zero] at ex
  let y : (modelF.{u} S q) _⦋n⦌ := ⟨⟨_,hp q _ gx⟩⟩
  obtain ⟨a,ha⟩ := (bijF P q Δ[n]).2 (SSet.yonedaEquiv.symm y)
  have ea : e.toAlgHom a.val = h (e.toAlgHom x.val) :=
    congrArg (fun z : ULift.{u} ↥((S.form ⦋n⦌).A.grade q) => z.down.val)
      ((congrArg SSet.yonedaEquiv ha).trans (Equiv.apply_symm_apply _ _))
  refine ⟨a,(bijF P _ _).1 (SSet.yonedaEquiv.injective ?_)⟩
  apply ULift.ext
  apply Subtype.ext
  change e.toAlgHom ((P.obj Δ[n]).A.d a.val) = e.toAlgHom x.val
  rw [e.chain,ea,ex]

lemma unitI (hI : Laws S I) (r : ℚ) : I 0 (algebraMap ℚ (Integration.A S 0) r) = r := by
  have h : I 0 1 = 1 := by
    simpa [term,volume,iterate] using hI.1 0 0 (fun _ => 0)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h,smul_eq_mul,mul_one]

lemma injectZero (hI : Laws S I) (K : SSet.{u}) (a : Forms P 0 K)
    (ha : df P 0 K a = 0) (hf : M.F 0 K a = 0) : a = 0 := by
  apply Subtype.ext
  apply (P.obj K).separate
  intro m x
  let e := (P.obj K).ev m x
  obtain ⟨ε,h,_,_,_,_,hz,eq⟩ := C5_12.contraction _ (S.form m)
  have dx : (S.form m).A.d (e.toAlgHom a.val) = 0 := by
    rw [← e.chain,show (P.obj K).A.d a.val = 0 from congrArg Subtype.val ha,map_zero]
  have ex := eq (e.toAlgHom a.val)
  rw [dx,map_zero,hz _ (e.graded a.property),map_zero,add_zero] at ex
  have ec := sub_eq_zero.mp ex.symm
  let f : ⦋0⦌ ⟶ m := SimplexCategory.Hom.mk (OrderHom.const _ 0)
  have r := M.ev 0 K a (K.map f.op x)
  have hc := (P.obj K).compatible a.val f x
  change (S.pull f).toAlgHom (e.toAlgHom a.val) = ((P.obj K).ev ⦋0⦌ (K.map f.op x)).toAlgHom a.val at hc
  rw [hf,← hc,ec,AlgHom.commutes,unitI hI] at r
  change (0 : ℚ) = _ at r
  change e.toAlgHom a.val = e.toAlgHom 0
  rw [ec,← r,map_zero]
  exact (map_zero e.toAlgHom).symm

def constF (P : PolynomialForms.{u} S) (K : SSet.{u}) (r : ℚ) : Forms P 0 K :=
  ⟨_,SetLike.algebraMap_mem_graded (P.obj K).A.grade r⟩

lemma constantC (hI : Laws S I) (a : NC 0 (Δ[n] : SSet.{u})) (ha : M.d 0 _ a = 0) :
    ∃ b, df P 0 _ b = 0 ∧ M.F 0 _ b = a := by
  let z : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.const n 0 _
  refine ⟨constF P _ (a.val.val z),?_,?_⟩
  · apply Subtype.ext
    change (P.obj Δ[n]).A.d (algebraMap ℚ _ _) = 0
    rw [Algebra.algebraMap_eq_smul_one,map_smul,CDGA.d_one,smul_zero]
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [M.ev,constF,AlgHom.commutes,unitI hI,cocycle M a ha x]
    rw [Fin.sum_univ_succ]
    simp
    apply congrArg a.val.val
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl

lemma dnat {L K : SSet.{u}} (i : L ⟶ K) (q : ℕ) (a : NC q K) :
    M.d q L (cp q i a) = cp (q+1) i (M.d q K a) := by
  obtain ⟨g,hg⟩ := cochains.2.2 i
  apply Subtype.ext
  rw [M.delta,← hg,← hg,M.delta]
  exact ConcreteCategory.congr_hom (g.comm q (q+1)) a.val

lemma dd (K : SSet.{u}) (q : ℕ) (a : NC q K) : M.d (q+1) K (M.d q K a) = 0 := by
  apply Subtype.ext
  rw [M.delta,M.delta]
  exact ConcreteCategory.congr_hom ((complex (absSub K)).d_comp_d q (q+1) (q+2)) a.val

abbrev pairV (P : PolynomialForms.{u} S) (q : ℕ) := product (formsV P (q+1)) (cochainsV q)

def start (M : Data P I) : Arrow (formsV P 0) (pairV P 0) where
  f K := (df P 0 K).prod (M.F 0 K)
  nat := by
    intro L K i a
    exact Prod.ext (Subtype.ext ((P.pull i).chain a.val).symm) (M.nat i 0 a)

def step (M : Data P I) (q : ℕ) : Arrow (pairV P q) (pairV P (q+1)) where
  f K := {
    toFun := fun a => (df P (q+1) K a.1, M.F (q+1) K a.1 - M.d q K a.2)
    map_add' := by
      intro a b
      apply Prod.ext
      · exact map_add (df P (q+1) K) a.1 b.1
      · change M.F _ K (a.1+b.1) - M.d q K (a.2+b.2) =
          (M.F _ K a.1 - M.d q K a.2) + (M.F _ K b.1 - M.d q K b.2)
        rw [map_add,map_add]
        exact add_sub_add_comm (M.F _ K a.1) (M.F _ K b.1) (M.d q K a.2) (M.d q K b.2)
    map_smul' := by
      intro r a
      apply Prod.ext
      · exact map_smul (df P (q+1) K) r a.1
      · change M.F _ K (r • a.1) - M.d q K (r • a.2) = r • (M.F _ K a.1 - M.d q K a.2)
        rw [map_smul,map_smul]
        exact (smul_sub r (M.F _ K a.1) (M.d q K a.2)).symm }
  nat := by
    intro L K i a
    refine Prod.ext (Subtype.ext ((P.pull i).chain a.1.val).symm) ?_
    change M.F _ _ (fp P _ i a.1) - M.d _ _ (cp _ i a.2) =
      cp _ i (M.F _ _ a.1 - M.d _ _ a.2)
    rw [M.nat,dnat]
    exact (map_sub (cp (q+1) i) (M.F _ K a.1) (M.d q K a.2)).symm

lemma closed (K : SSet.{u}) (q : ℕ) (a : (pairV P q).V K) :
    (step M q).f K a = 0 ↔ df P (q+1) K a.1 = 0 ∧ M.F (q+1) K a.1 = M.d q K a.2 := by
  rw [Prod.ext_iff]
  exact and_congr Iff.rfl (sub_eq_zero (a := M.F (q+1) K a.1) (b := M.d q K a.2))

lemma squareStart (K : SSet.{u}) (a : (formsV P 0).V K) :
    (step M 0).f K ((start M).f K a) = 0 :=
  (closed M _ _ _).2 ⟨Subtype.ext ((P.obj K).A.square a.val),M.chain 0 K a⟩

lemma squareStep (q : ℕ) (K : SSet.{u}) (a : (pairV P q).V K) :
    (step M (q+1)).f K ((step M q).f K a) = 0 := by
  refine (closed M _ _ _).2 ⟨Subtype.ext ((P.obj K).A.square a.1.val),?_⟩
  change M.F _ K (df P (q+1) K a.1) = M.d _ K (M.F _ K a.1 - M.d q K a.2)
  rw [M.chain]
  symm
  refine (map_sub (M.d (q+1) K) (M.F _ K a.1) (M.d q K a.2)).trans ?_
  rw [dd]
  exact sub_zero (M.d (q+1) K (M.F (q+1) K a.1))

lemma initial (hI : Laws S I) : Solves (start M) (step M 0) := by
  apply solve
  · intro L K i hi a ha
    have e := injectZero M hI L a (congrArg Prod.fst ha) (congrArg Prod.snd ha)
    exact ⟨0,map_zero _,(map_zero _).trans e.symm⟩
  intro n x hx
  obtain ⟨h1,h2⟩ := (closed M _ _ _).1 hx
  obtain ⟨a,ha⟩ := primitiveF x.1 h1
  obtain ⟨b,hb,eb⟩ := constantC M hI (x.2 - M.F 0 _ a)
    (by refine (map_sub (M.d 0 _) x.2 (M.F 0 _ a)).trans ?_
        rw [← M.chain,ha,h2]
        exact sub_self _)
  refine ⟨b+a,Prod.ext ?_ ?_⟩
  · change df P 0 _ (b+a) = x.1
    erw [map_add,hb,zero_add (df P 0 _ a),ha]
  · change M.F 0 _ (b+a) = x.2
    rw [map_add,eb]
    exact sub_add_cancel x.2 (M.F 0 _ a)

lemma higher (q : ℕ) (h : Extends (step M q)) : Solves (step M q) (step M (q+1)) := by
  apply solve h
  intro n x hx
  obtain ⟨h1,h2⟩ := (closed M _ _ _).1 hx
  obtain ⟨a,ha⟩ := primitiveF x.1 h1
  obtain ⟨b,hb⟩ := primitiveC M (M.F (q+1) _ a - x.2) (by
    refine (map_sub (M.d (q+1) _) (M.F (q+1) _ a) x.2).trans ?_
    rw [← M.chain,ha,h2]
    exact sub_self _)
  refine ⟨(a,b),Prod.ext ha ?_⟩
  change M.F (q+1) _ a - M.d q _ b = x.2
  rw [hb]
  exact sub_sub_cancel (M.F (q+1) _ a) x.2

lemma allSteps (hI : Laws S I) (q : ℕ) : Solves (step M q) (step M (q+1)) := by
  induction q with
  | zero => exact higher M 0 (extendNext (initial M hI) (squareStart M))
  | succ q ih => exact higher M _ (extendNext ih (squareStep M q))

lemma relative (hI : Laws S I) {L K : SSet.{u}} (i : L ⟶ K) [Mono i] :
    ExactCone P M.F M.d K (fun q a => fp P q i a = 0) (fun q a => cp q i a = 0) := by
  refine ⟨fun a _ => injectZero M hI K a, ?_, ?_⟩
  · intro x y hx hy h e
    obtain ⟨a,ha,ra⟩ := initial M hI i (x,y) ((closed M _ _ _).2 ⟨h,e⟩) (Prod.ext hx hy)
    exact ⟨a,ra,congrArg Prod.fst ha,congrArg Prod.snd ha⟩
  · intro q x y hx hy h e
    obtain ⟨a,ha,ra⟩ := allSteps M hI q i (x,y) ((closed M _ _ _).2 ⟨h,e⟩) (Prod.ext hx hy)
    exact ⟨a.1,a.2,congrArg Prod.fst ra,congrArg Prod.snd ra,congrArg Prod.fst ha,
      congrArg Prod.snd ha⟩

lemma absolute (hI : Laws S I) (K : SSet.{u}) :
    ExactCone P M.F M.d K (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨_,lo,hi⟩ := relative M hI (absSub K).ι
  refine ⟨fun a _ => injectZero M hI K a, ?_, ?_⟩
  · intro x y _ _ h e
    obtain ⟨a,_,ha⟩ := lo x y (emptyZero (formsV P 1) K x) (emptyZero (cochainsV 0) K y) h e
    exact ⟨a,trivial,ha⟩
  · intro q x y _ _ h e
    obtain ⟨a,b,_,_,ha⟩ := hi q x y (emptyZero (formsV P (q+2)) K x)
      (emptyZero (cochainsV (q+1)) K y) h e
    exact ⟨a,b,trivial,trivial,ha⟩

theorem deRham : comparison.{u} := by
  intro S P I hI
  obtain ⟨G,ev,norm,ch,nat⟩ := Integration.cochain P I hI
  let F : Transform P := fun q K => (G K q).codRestrict (normalized q K) (norm K q)
  let d : Differential.{u} := fun q K =>
    (((complex (absSub K)).d q (q+1)).hom.comp (normalized q K).subtype).codRestrict
      (normalized (q+1) K) (cochains.2.1 K q)
  let B : Data P I := ⟨F,d,fun q K => ev K q,fun _ _ _ => rfl,
    fun q K a => Subtype.ext (ch K q a), fun i q a =>
      Subtype.ext (Subtype.ext (funext (nat i q a)))⟩
  exact ⟨B.F,B.d,B.ev,B.delta,B.chain,B.nat,absolute B hI,
    fun i => ⟨liftForm P i,relative B hI i⟩⟩

end JointTopology.Homotopy.Compare
