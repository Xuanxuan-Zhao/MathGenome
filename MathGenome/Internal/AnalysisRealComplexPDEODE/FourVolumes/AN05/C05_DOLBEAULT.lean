import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_DOLBEAULT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_LOCAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Resolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FineAcyclic

noncomputable section
open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf ContinuousAlternatingMap
open scoped ContDiff Topology
universe u
namespace FourVolumes.AN05.DolbeaultComparison
open ManifoldForms Godement ExactResolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{u}} {A : ComplexAtlas X} {p q : ℕ} {b : Bool}

def Regular (A : ComplexAtlas X) (b : Bool) (a : X → ℂ) : Prop :=
  ∀ x : X, ∀ n, ∀ e ∈ A.charts n, x ∈ e.source →
    ∃ g : Cn n → ℂ, ContDiffAt ℝ ∞ g (e x) ∧
      (b = true → DifferentiableAt ℂ g (e x)) ∧
      ∃ V : Opens X, x ∈ V ∧ ∀ y : X, y ∈ V → a y = g (e y)

variable (P : Presentation A p q b) {a : X → ℂ}

lemma multiply (h : Regular A b a) (U : Opens X) (s : Fine.Sec P.sheaf U) :
    ∃ t, P.ev U t = fun x n e => a x.val • P.ev U s x n e := by
  apply (P.image U _).mpr
  have hs := (P.image U _).mp ⟨s,rfl⟩
  intro x n e he hx
  obtain ⟨hp,hd,hh,hc⟩ := hs x n e he hx
  obtain ⟨g,hg,hg',V,hv,eq⟩ := h x.val n e he hx
  have hr : rep A (U := U) (k := p+q) (fun y m d => a y.val • P.ev U s y m d) e he
      =ᶠ[𝓝 (e x.val)] fun z => g z • rep A (P.ev U s) e he z := by
    apply nearby he (⟨x.val,x.property,hv⟩ : ↥(U ⊓ V)) hx
    intro y hy
    let z : U := ⟨y.val,y.property.1⟩
    dsimp only
    rw [rep_at _ he z hy, rep_at _ he z hy]
    exact congrArg (· • P.ev U s z n ⟨e,he,hy⟩) (eq y.val y.property.2)
  refine ⟨?_, (hg.smul hd).congr_of_eventuallyEq hr, fun hb =>
    ((hg' hb).smul (hh hb)).congr_of_eventuallyEq hr, ?_⟩
  · intro c v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hp c v]
    ring
  · intro m d hd' hy
    dsimp only
    rw [hc m d hd' hy]
    rfl

def scale (h : Regular A b a) : P.sheaf ⟶ P.sheaf :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom {
       toFun := fun s => (multiply P h U.unop s).choose
       map_zero' := by
         apply P.inj
         rw [(multiply P h _ _).choose_spec, _root_.map_zero]
         funext x n e
         ext v; simp
       map_add' := by
         intro s t
         apply P.inj
         rw [(multiply P h _ _).choose_spec, map_add, map_add,
           (multiply P h _ _).choose_spec, (multiply P h _ _).choose_spec]
         funext x n e
         simp [smul_add] }
     naturality := by
       intro U V i
       apply AddCommGrpCat.ext
       intro s
       apply P.inj
       funext x n e
       change P.ev V.unop (multiply P h V.unop (P.sheaf.obj.map i s)).choose x n e =
         P.ev V.unop (P.sheaf.obj.map i (multiply P h U.unop s).choose) x n e
       rw [(multiply P h _ _).choose_spec]
       dsimp only
       erw [P.res i.unop s x, P.res i.unop _ x, (multiply P h _ _).choose_spec]
       rfl }⟩

lemma scale_ev (h : Regular A b a) (U : Opens X) (s : Fine.Sec P.sheaf U) (x : U) n e :
    P.ev U ((scale P h).hom.app (op U) s) x n e = a x.val • P.ev U s x n e :=
  congrFun (congrFun (congrFun (multiply P h U s).choose_spec x) n) e

variable (S : SmoothRingSheaf A) (B : Presentation A p q false)
def val (r : Scalars S.ring ⊤) (x : X) := S.eval ⊤ r ⟨x,trivial⟩

lemma regular (r : Scalars S.ring ⊤) : Regular A false (val S r) := by
  intro x n e he hx
  obtain ⟨g,hg,V,hv,eq⟩ := (S.image ⊤ _).mp ⟨r,rfl⟩ ⟨x,trivial⟩ n e he hx
  exact ⟨g,hg,by simp,V,hv,fun y hy => eq ⟨y,trivial⟩ hy⟩

def action : Fine.Rep S.ring B.sheaf where
  toFun r := CategoryTheory.End.of (scale B (regular S r))
  map_one' := by
    apply CategoryTheory.End.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    change (scale B (regular S (1))).hom.app U s = s
    apply B.inj
    funext x n e
    rw [scale_ev]; simp [val]
  map_zero' := by
    apply CategoryTheory.End.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    change (scale B (regular S (0))).hom.app U s = 0
    apply B.inj
    funext x n e
    rw [scale_ev]; ext v; simp [val]
  map_mul' r t := by
    apply CategoryTheory.End.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    change (scale B (regular S (r*t))).hom.app U s = (scale B (regular S r)).hom.app U ((scale B (regular S t)).hom.app U s)
    apply B.inj
    funext x n e
    rw [scale_ev,scale_ev,scale_ev]; simp [val,mul_smul]
  map_add' r t := by
    apply CategoryTheory.End.ext
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    change (scale B (regular S (r+t))).hom.app U s = (scale B (regular S r)).hom.app U s + (scale B (regular S t)).hom.app U s
    apply B.inj
    funext x n e
    rw [scale_ev,map_add]; simp only [Pi.add_apply]; rw [scale_ev,scale_ev]; ext v; simp [val,add_mul]

lemma localAction : Fine.Local (action S B) := by
  intro x a b hab
  apply AddMonoidHom.ext
  intro t
  obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq B.sheaf.obj t
  rw [Fine.op_gm, Fine.op_gm]
  obtain ⟨W,hw,he⟩ := Fine.localRes x hab
  let i : U ⊓ W ⟶ U := homOfLE inf_le_left
  apply germ_ext B.sheaf.obj (U ⊓ W) ⟨hx,hw⟩ i i
  apply B.inj
  funext y n e
  rw [B.res, B.res]
  change B.ev U ((scale B (regular S a)).hom.app (op U) s) (i y) n e =
    B.ev U ((scale B (regular S b)).hom.app (op U) s) (i y) n e
  rw [scale_ev, scale_ev]
  let z : W := ⟨y.val,y.property.2⟩
  let j : W ⟶ ⊤ := homOfLE le_top
  exact congrArg (· • B.ev U s (i y) n e)
    ((S.res j a z).symm.trans ((congrArg (fun r => S.eval W r z) he).trans (S.res j b z)))

lemma acyclic [SecondCountableTopology X] : Acyclic B.sheaf := by
  obtain ⟨T⟩ := Manifold.smoothRingExists A
  exact Fine.vanishes (Fine.manifold A T).1 (localAction T B)

lemma localExact (L : ShortComplex (AbSheaf X))
    (h : ∀ (U : Opens X) (x : U) (s : Fine.Sec L.X₂ U), L.g.hom.app (op U) s = 0 →
      ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ⟶ U) (t : Fine.Sec L.X₁ V),
        L.f.hom.app (op V) t = L.X₂.obj.map i.op s) : L.Exact := by
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact L).mpr
  intro x
  apply (ShortComplex.ab_exact_iff _).mpr
  change ∀ b : ↥(stalk L.X₂.obj x), (stalkFunctor AddCommGrpCat x).map L.g.hom b = 0 →
      ∃ a, (stalkFunctor AddCommGrpCat x).map L.f.hom a = b
  intro b hb
  obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq L.X₂.obj b
  rw [stalkFunctor_map_germ_apply] at hb
  obtain ⟨W,hw,i,j,eq⟩ := germ_eq L.X₃.obj x hx hx _ 0
    (hb.trans (map_zero (germ L.X₃.obj U x hx).hom).symm)
  rw [← ConcreteCategory.comp_apply, ← L.g.hom.naturality, ConcreteCategory.comp_apply] at eq
  obtain ⟨V,hv,k,t,ht⟩ := h W ⟨x,hw⟩ (L.X₂.obj.map i.op s)
    (eq.trans (map_zero (L.X₃.obj.map j.op).hom))
  refine ⟨germ L.X₁.obj V x hv t, ?_⟩
  rw [stalkFunctor_map_germ_apply, ht, germ_res_apply, germ_res_apply]

variable (C : Dolbeault A p)

lemma injectiveInc : Mono C.inc := by
  apply (mono_iff_stalk_mono _).mpr
  intro x
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  refine stalkFunctor_map_injective_of_app_injective ?_ x
  intro U s t h
  apply C.omega.inj
  rw [← C.inc_ev, ← C.inc_ev, h]

def resolved : ExactResolution X := by
  have := injectiveInc C
  refine ofAugmented (forms C) C.inc (by simp [forms,CochainComplex.of.d,C.closed]) ?_ ?_
  · apply localExact
    intro U x s hs
    have h : (C.D 0).hom.app (op U) s = 0 := by simpa [forms,CochainComplex.of.d] using hs
    obtain ⟨t,ht⟩ := (LocalDolbeault.kernel C U s).mp h
    refine ⟨U,x.property,𝟙 _,t,?_⟩
    apply (C.smooth 0).inj U
    funext y
    change (C.smooth 0).ev U (C.inc.hom.app (op U) t) y =
      (C.smooth 0).ev U ((C.smooth 0).sheaf.obj.map (𝟙 U).op s) y
    rw [ht, (C.smooth 0).res]
    rfl
  · intro n
    apply localExact
    simpa [forms, Fine.Sec, CochainComplex.of.d] using LocalDolbeault.exactLocal C n

lemma constant (A : ComplexAtlas X) (b : Bool) (c : ℂ) : Regular A b (fun _ => c) := by
  intro x n e he hx
  exact ⟨fun _ => c, contDiffAt_const, fun _ => differentiableAt_const _, ⊤, trivial,
    fun _ _ => rfl⟩

def scalar (c : ℂ) := scale P (constant A b c)

lemma scalar_rep (c : ℂ) (U : Opens X) (s : Fine.Sec P.sheaf U) {n : ℕ}
    {e : OpenPartialHomeomorph X (Cn n)} (he : e ∈ A.charts n) :
    rep A (P.ev U ((scalar P c).hom.app (op U) s)) e he =
    c • rep A (P.ev U s) e he := by
  funext z
  simp only [rep, Pi.smul_apply]
  split
  · exact scale_ev P (constant A b c) U s _ _ _
  · ext v; simp

lemma scalar_dbar {n k : ℕ} {f : Cn n → Alt n k} {z : Cn n}
    (hf : ContDiffAt ℝ ∞ f z) (c : ℂ) : dbar (c • f) z = c • dbar f z := by
  unfold dbar
  rw [fderiv_const_smul (hf.differentiableAt (by simp)), ← alternatizeUncurryFin_smul]
  congr 1
  ext v : 1
  simp only [anti_apply, _root_.smul_apply]
  ext w
  simp [smul_smul]
  ring

lemma scalar_comm (j : ℕ) (c : ℂ) :
    scalar (C.smooth j) c ≫ C.D j = C.D j ≫ scalar (C.smooth (j+1)) c := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply (C.smooth (j+1)).inj
  funext x n e
  obtain ⟨e,he,hx⟩ := e
  change (C.smooth (j+1)).ev U.unop ((C.D j).hom.app U
    ((scalar (C.smooth j) c).hom.app U s)) x n ⟨e,he,hx⟩ =
    (C.smooth (j+1)).ev U.unop ((scalar (C.smooth (j+1)) c).hom.app U
    ((C.D j).hom.app U s)) x n ⟨e,he,hx⟩
  rw [C.formula j U.unop _ x n e he hx, scalar_rep, scalar, scale_ev, C.formula j U.unop _ x n e he hx]
  exact scalar_dbar ((((C.smooth j).image U.unop _).mp ⟨s,rfl⟩ x n e he hx).2.1) c

def scalarChain (c : ℂ) : forms C ⟶ forms C :=
  CochainComplex.ofHom (fun j => scalar (C.smooth j) c) (by
    intro j
    simpa [forms] using scalar_comm C j c)

lemma scalar_inc (c : ℂ) :
    C.inc ≫ (scalarChain C c).f 0 = scalar C.omega c ≫ C.inc := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro s
  apply (C.smooth 0).inj
  funext x n e
  change (C.smooth 0).ev U.unop ((scalar (C.smooth 0) c).hom.app U
    (C.inc.hom.app U s)) x n e =
    (C.smooth 0).ev U.unop (C.inc.hom.app U ((scalar C.omega c).hom.app U s)) x n e
  rw [C.inc_ev, scalar, scalar, scale_ev, scale_ev, C.inc_ev]

theorem dolbeault : expected.{u} := by
  intro X inst A q
  obtain ⟨e,he⟩ := resolutionRule X q
  have good {p} (C : Dolbeault A p) : (resolved C).Good :=
    fun n => acyclic (C.smooth n)
  have nat {p r} (C : Dolbeault A p) (T : Dolbeault A r)
      (g : C.omega.sheaf ⟶ T.omega.sheaf) (f : forms C ⟶ forms T)
      (h : C.inc ≫ f.f 0 = g ≫ T.inc) :
      (H X q).map g ≫ (e (resolved T) (good T)).hom =
        (e (resolved C) (good C)).hom ≫ HomologicalComplex.homologyMap ((Γ X).map f) q := by
    obtain ⟨a,rfl,rfl⟩ := mapOfChain (R := resolved C) (T := resolved T) f g h
    exact he _ _ (good C) (good T) a
  refine ⟨fun C => e (resolved C) (good C), @nat, ?_⟩
  intro p C c
  refine ⟨scalar C.omega c, scalarChain C c, ⟨?_,?_⟩, nat C C _ _ (scalar_inc C c)⟩
  · exact fun U s x n e => scale_ev C.omega (constant A true c) U s x n e
  · exact fun j U s x n e => scale_ev (C.smooth j) (constant A false c) U s x n e

end FourVolumes.AN05.DolbeaultComparison
