import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.LinearMap.Rat
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HUniversal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HUniversalPrimitive
import Mathlib.Algebra.Category.Grp.Injective
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps

noncomputable section
universe u
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.SingularChains Opposite
open scoped Simplicial TensorProduct unitInterval
namespace JointTopology.Homotopy.HUniversalPrimitive
open Spec PL PL.Integration HCG HCG.Spec HReplacements.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
  {X Y B Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace Z] {n : ℕ}

lemma integrate_single (a : Form P X n) (s : Simplex (TopCat.of X) n) (m : ℤ) :
    integrate P J a (Finsupp.single s m) =
    m • J n (((P.obj (TopCat.toSSet.obj (TopCat.of X))).ev ⦋n⦌ s).toAlgHom a.val) := by
  simp [integrate]

lemma integrate_pull (f : C(X,Y)) (a : Form P Y n) (c : Cn X n) :
    integrate P J (res P f n a) c = integrate P J a (push f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single s m =>
    change _ = integrate P J a (Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) (Finsupp.single s m))
    rw [Finsupp.mapDomain_single, integrate_single, integrate_single]
    simp only [res, Layers.fp, LinearMap.coe_mk, AddHom.coe_mk, P.eval_pull]

lemma stokes_chain (hJ : Laws S J) (a : Form P X n) (d : Form P X (n+1))
    (hd : (Alg P X).d a.val = d.val) (c : Cn X (n+1)) :
    integrate P J d c = integrate P J a (boundary ℤ ℤ (TopCat.of X) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single s m =>
    let K := P.obj (TopCat.toSSet.obj (TopCat.of X))
    rw [Singular.boundary_single, map_sum, integrate_single, ← hd,
      (K.ev ⦋n+1⦌ s).chain, hJ.2.1 n _ ((K.ev ⦋n+1⦌ s).graded a.property), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, integrate_single, smul_comm, K.compatible a.val (SimplexCategory.δ i) s]
    rfl

lemma pull_comp (f : C(X,Y)) (g : C(Y,Z)) (a : Alg P Z) :
    (pull P f).toAlgHom ((pull P g).toAlgHom a) =
      (pull P (g.comp f)).toAlgHom a :=
  ((C5_11.spaceLaws P).2 (TopCat.ofHom f) (TopCat.ofHom g) a).symm

lemma point_zero [Subsingleton X] (a : Form P X (n+1)) : a.val = 0 := by
  let K := TopCat.toSSet.obj (TopCat.of X)
  apply (P.obj K).separate
  intro m x
  let f : m ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let g : ⦋0⦌ ⟶ m := SimplexCategory.const _ _ 0
  have hx : K.map f.op (K.map g.op x) = x := by
    apply (simplexEquiv (TopCat.of X) m.len).injective
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rw [map_zero]
  have e := (P.obj K).compatible a.val f (K.map g.op x)
  dsimp only at e
  rw [hx] at e
  exact e.symm.trans ((congrArg (S.pull f).toAlgHom (high S 0 (n+1) (by omega) _
    (((P.obj K).ev ⦋0⦌ (K.map g.op x)).graded a.property))).trans (map_zero _))

lemma constant_zero (y : Y) (a : Form P Y (n+1)) :
    (pull P (ContinuousMap.const X y)).toAlgHom a.val = 0 := by
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{u+1})
  let g := ContinuousMap.const PUnit.{u+1} y
  change (pull P (g.comp f)).toAlgHom a.val = 0
  rw [← pull_comp]
  have e : (pull P g).toAlgHom a.val = 0 := point_zero P (res P g _ a)
  rw [e, map_zero]


lemma integrate_zero (c : Cn X n) : integrate P J (0 : Form P X n) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single s m => simp [integrate_single]

lemma integrate_const (y : Y) (a : Form P Y (n+1)) (c : Cn X (n+1)) :
    integrate P J a (push (ContinuousMap.const X y) (n+1) c) = 0 := by
  rw [← integrate_pull, show res P (ContinuousMap.const X y) _ a = 0 from
    Subtype.ext (constant_zero P y a), integrate_zero]

lemma cap_evaluation (hJ : Laws S J) (s : C(X,Y)) (g : C(Z,X)) (y : Y)
    (η : Form P X (n+1)) (α : Form P Y (n+2))
    (hη : (Alg P X).d η.val = (pull P s).toAlgHom α.val)
    (c : Cn Z (n+1)) (D : Cn X (n+2))
    (hD : boundary ℤ ℤ (TopCat.of X) (n+1) D = push g (n+1) c) :
    integrate P J (res P g _ η) c =
      integrate P J α (push s _ D - push (ContinuousMap.const X y) _ D) := by
  rw [map_sub, integrate_const, sub_zero, ← integrate_pull, stokes_chain P J hJ η _ hη,
    hD, integrate_pull]

lemma correction (k : C(B,Y)) (p : C(X,B)) (q : C(X,Z)) (s : C(Z,Y))
    (comm : s.comp q = k.comp p)
    (η : Form P Z (n+1)) (α : Form P Y (n+2))
    (hη : (Alg P Z).d η.val = (pull P s).toAlgHom α.val)
    (ω : Form P B (n+2)) (β : Form P B (n+1))
    (hβ : ω.val = (pull P k).toAlgHom α.val + (Alg P B).d β.val) :
    (Alg P X).d (res P q _ η + res P p _ β).val = (pull P p).toAlgHom ω.val := by
  change (Alg P X).d ((pull P q).toAlgHom η.val + (pull P p).toAlgHom β.val) = _
  rw [map_add, ← (pull P q).chain, ← (pull P p).chain, hη, hβ, map_add,
    pull_comp, comm, pull_comp]

lemma correction_restrict {U : Type u} [TopologicalSpace U]
    (p : C(X,B)) (q : C(X,Z)) (g : C(U,X)) (x : B)
    (hg : ∀ z, p (g z) = x) (η : Form P Z (n+1)) (β : Form P B (n+1)) :
    res P g _ (res P q _ η + res P p _ β) = res P (q.comp g) _ η := by
  apply Subtype.ext
  change (pull P g).toAlgHom ((pull P q).toAlgHom η.val + (pull P p).toAlgHom β.val) =
    (pull P (q.comp g)).toAlgHom η.val
  rw [map_add, pull_comp, pull_comp, show p.comp g = ContinuousMap.const U x from
    ContinuousMap.ext hg, constant_zero, add_zero]

lemma res_closed (s : C(X,Y)) (g : C(Z,X)) (y : Y) (hg : ∀ z, s (g z) = y)
    (η : Form P X (n+1)) (α : Form P Y (n+2))
    (hη : (Alg P X).d η.val = (pull P s).toAlgHom α.val) :
    (Alg P Z).d (res P g _ η).val = 0 := by
  change (Alg P Z).d ((pull P g).toAlgHom η.val) = 0
  rw [← (pull P g).chain, hη, pull_comp, show s.comp g = ContinuousMap.const Z y from
    ContinuousMap.ext hg, constant_zero]

open HUniversal.Spec
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass in
lemma project_injective (r : ℕ) (x : X) : Function.Injective (project r x) := by
  let P := boundaryPair X {x}
  let hs := shortExact_of_degreewise_shortExact (sequence HDiskClass.Spec.K P)
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  have : Subsingleton P.sub := ⟨fun a b => Subtype.ext
    ((show a.val = x from a.property).trans (show b.val = x from b.property).symm)⟩
  have hz := P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ P.sub
  exact (ModuleCat.mono_iff_injective _).mp
    ((hs.homology_exact₂ ((r+1 : ℕ) : ℤ)).mono_g
      ((hz ((r+1 : ℕ) : ℤ) (by omega)).eq_of_src _ _))
abbrev cyclesAt (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  LinearMap.ker (boundary ℤ ℤ (TopCat.of X) n)

def redClass (x : X) (r : ℕ) :
    cyclesAt X r →ₗ[ℤ] (red x).homology ((r+1 : ℕ) : ℤ) :=
  let K := complex ℤ ℤ (TopCat.of X)
  let L := K.sc' (r+2) (r+1) r
  let e := K.extendHomologyIso (degreeEmbedding 0) (j := r+1)
    (j' := ((r+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
    ShortComplex.homologyMapIso (K.isoSc' (r+2) (r+1) r (by simp) (by simp))
  (L.moduleCatLeftHomologyData.π ≫ L.moduleCatHomologyIso.inv ≫
    e.inv ≫ project r x).hom

lemma redClass_zero (x : X) (c : cyclesAt X n) :
    redClass x n c = 0 ↔ ∃ D : Cn X (n+2), boundary ℤ ℤ _ (n+1) D = c.val := by
  let K := complex ℤ ℤ (TopCat.of X)
  let L := K.sc' (n+2) (n+1) n
  let e := K.extendHomologyIso (degreeEmbedding 0) (j := n+1)
    (j' := ((n+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
    ShortComplex.homologyMapIso (K.isoSc' (n+2) (n+1) n (by simp) (by simp))
  have inj := (project_injective n x).comp
    ((ConcreteCategory.bijective_of_isIso e.inv).injective.comp
      (ConcreteCategory.bijective_of_isIso L.moduleCatHomologyIso.inv).injective)
  change project n x (e.inv (L.moduleCatHomologyIso.inv
    (L.moduleCatLeftHomologyData.π c))) = 0 ↔ _
  rw [← show project n x (e.inv (L.moduleCatHomologyIso.inv 0)) = 0 by exact map_zero ((project n x).hom.comp (e.inv.hom.comp L.moduleCatHomologyIso.inv.hom))]
  rw [show ∀ a b, project n x (e.inv (L.moduleCatHomologyIso.inv a)) =
    project n x (e.inv (L.moduleCatHomologyIso.inv b)) ↔ a = b from fun _ _ => inj.eq_iff]
  change (LinearMap.range L.moduleCatToCycles).mkQ c = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun ⟨d,hd⟩ => ⟨d, congrArg Subtype.val hd⟩,
    fun ⟨d,hd⟩ => ⟨d, Subtype.ext hd⟩⟩

lemma cycles_equal (x : X) (c d : Cn X (n+1))
    (v : (red x).homology ((n+1 : ℕ) : ℤ))
    (hc : representsCycle x c v) (hd : representsCycle x d v) :
    ∃ D : Cn X (n+2), boundary ℤ ℤ _ (n+1) D = c - d := by
  obtain ⟨hc,ec⟩ := hc
  obtain ⟨hd,ed⟩ := hd
  refine (redClass_zero (n := n) x ((⟨c,hc⟩ : cyclesAt X n) - ⟨d,hd⟩)).mp ?_
  rw [map_sub, sub_eq_zero]
  exact ec.trans ed.symm

lemma eval_cycles (hJ : Laws S J) (x : X) (a : Form P X (n+1))
    (ha : (Alg P X).d a.val = 0) (c d : Cn X (n+1))
    (v : (red x).homology ((n+1 : ℕ) : ℤ))
    (hc : representsCycle x c v) (hd : representsCycle x d v) :
    integrate P J a c = integrate P J a d := by
  obtain ⟨D,hD⟩ := cycles_equal x c d v hc hd
  rw [← sub_eq_zero, ← map_sub, ← hD, ← stokes_chain P J hJ a 0 ha, integrate_zero]

open DeRham Layers Compare
abbrev sing (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
def co (l : Cn X n →ₗ[ℤ] ℚ) : SimpCochain.C (absSub (sing X)) n :=
  ⟨fun x => l (Finsupp.single x 1), fun _ h => False.elim h⟩

lemma co_boundary (l : Cn X n →ₗ[ℤ] ℚ) :
    δc (absSub (sing X)) n (co l) =
      co (X := X) (n := n+1) (l.comp (boundary ℤ ℤ (TopCat.of X) n)) := by
  apply Subtype.ext
  funext s
  refine (SimpCochain.faces (absSub (sing X)) n (co l) s).trans ?_
  change _ = l (boundary ℤ ℤ (TopCat.of X) n (Finsupp.single s 1))
  rw [Singular.boundary_single, map_sum]
  simp only [map_zsmul]
  rfl

lemma co_ext {l k : Cn X n →ₗ[ℤ] ℚ} (h : (co l).val = (co k).val) : l = k := by
  apply Finsupp.lhom_ext
  intro s m
  have e : l (Finsupp.single s 1) = k (Finsupp.single s 1) := congrFun h s
  rw [show Finsupp.single s m = m • Finsupp.single s (1 : ℤ) by
    rw [Finsupp.smul_single]; simp, map_zsmul, map_zsmul, e]

lemma co_int (a : Form P X n) (F : Transform P)
    (hF : ∀ x, values P F n a x =
      J n (((P.obj (sing X)).ev ⦋n⦌ x).toAlgHom a.val)) :
    (co (integrate P J a)).val = values P F n a := by
  funext x
  change integrate P J a (Finsupp.single x 1) = _
  rw [integrate_single, one_smul, hF]

lemma realize_cochain (hJ : Laws S J) (l : Cn X (n+1) →ₗ[ℤ] ℚ)
    (hl : ∀ D, l (boundary ℤ ℤ (TopCat.of X) (n+1) D) = 0) :
    ∃ a : Form P X (n+1), (Alg P X).d a.val = 0 ∧
      ∀ c : cyclesAt X n, integrate P J a c.val = l c.val := by
  obtain ⟨F,_,hF,_,_,_,_,_,_,h⟩ := (comparisonTheorem P).2 J hJ
  have he : δc (absSub (sing X)) (n+1) (co l) = 0 := by
    rw [co_boundary]
    exact Subtype.ext (funext fun s => hl (Finsupp.single s 1))
  obtain ⟨a,b,_,ha,hb⟩ := (h _ (absSub (sing X))).1.2.2.2 n (co l) he
  let k : Cn X n →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ b.val
  have ek : co k = b := by
    apply Subtype.ext
    funext s
    simp [k, co]
  rw [← ek, co_boundary, ← co_int P J a F (hF _ _ a)] at hb
  have e : integrate P J a - l = k.comp (boundary ℤ ℤ (TopCat.of X) n) :=
    co_ext (X := X) (n := n+1) hb
  refine ⟨a,congrArg Subtype.val ha,fun c => ?_⟩
  have eq := LinearMap.congr_fun e c.val
  rw [LinearMap.sub_apply, LinearMap.comp_apply] at eq
  exact sub_eq_zero.mp (eq.trans ((congrArg k (show boundary ℤ ℤ _ _ c.val = 0 from
    c.property)).trans (map_zero k)))

lemma exact_cochain (hJ : Laws S J) (a : Form P X (n+1)) (ha : (Alg P X).d a.val = 0)
    (l : Cn X n →ₗ[ℤ] ℚ) (hl : ∀ c, integrate P J a c =
      l (boundary ℤ ℤ (TopCat.of X) n c)) :
    ∃ η : Form P X n, (Alg P X).d η.val = a.val := by
  obtain ⟨F,_,hF,_,_,_,_,_,_,h⟩ := (comparisonTheorem P).2 J hJ
  have e : values P F (n+1) a = (δc (absSub (sing X)) n (co l)).val := by
    rw [co_boundary, ← co_int P J a F (hF _ _ a)]
    exact funext fun s => hl (Finsupp.single s 1)
  obtain ⟨η,_,hη⟩ := (h _ (absSub (sing X))).1.2.2.1 n a
    (restrictEmpty P _ a) (Subtype.ext ha) (co l) e
  exact ⟨η, congrArg Subtype.val hη⟩

lemma null_primitive (hJ : Laws S J) (s : C(X,Y)) (y : Y)
    (H : ContinuousMap.Homotopy s (ContinuousMap.const X y))
    (a : Form P Y (n+1)) (ha : (Alg P Y).d a.val = 0) :
    ∃ η : Form P X n, (Alg P X).d η.val = (pull P s).toAlgHom a.val := by
  let T := P202.PrismHomotopy.chainPrism ℤ ℤ
    (X := TopCat.of X) (Y := TopCat.of Y) (g := TopCat.ofHom s)
    (f := TopCat.ofHom (ContinuousMap.const X y)) H.symm
  let l : Cn X n →ₗ[ℤ] ℚ := (integrate P J a).comp (T.hom n (n+1)).hom
  have closed : (Alg P X).d (res P s _ a).val = 0 := by
    change (Alg P X).d ((pull P s).toAlgHom a.val) = 0
    rw [← (pull P s).chain,ha,map_zero]
  refine exact_cochain P J hJ (res P s _ a) closed l ?_
  intro c
  have e := T.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) by simp)] at e
  have hc : push s (n+1) c =
      (T.hom n (n+1)) (boundary ℤ ℤ (TopCat.of X) n c) +
      boundary ℤ ℤ (TopCat.of Y) (n+1) (T.hom (n+1) (n+2) c) +
      push (ContinuousMap.const X y) (n+1) c :=
    ConcreteCategory.congr_hom e c
  rw [integrate_pull,hc,map_add,map_add,integrate_const,add_zero,
    ← stokes_chain P J hJ a 0 ha, integrate_zero,add_zero]
  rfl

def startMap (y : Y) : C(Paths y,Y) :=
  ⟨start y, (HCGMaps.eval Y).comp
    ((continuous_subtype_val.comp HCGMaps.forgetContinuous).prodMk continuous_const)⟩

def startHomotopy (y : Y) :
    ContinuousMap.Homotopy (startMap y) (ContinuousMap.const _ y) where
  toFun z := forgetK (forgetK z.2).val z.1
  continuous_toFun := (HCGMaps.eval Y).comp
    ((continuous_subtype_val.comp (HCGMaps.forgetContinuous.comp continuous_snd)).prodMk
      continuous_fst)
  map_zero_left _ := rfl
  map_one_left z := (forgetK z).property

lemma path_primitive (hJ : Laws S J) (y : Y) (a : Form P Y (n+1))
    (ha : (Alg P Y).d a.val = 0) :
    ∃ η : Form P (Paths y) n, (Alg P _).d η.val = (pull P (startMap y)).toAlgHom a.val :=
  null_primitive P J hJ _ y (startHomotopy y) a ha

def baseMap (k : C(B,Y)) (y : Y) : C(hofib k y,B) :=
  ⟨base k y, continuous_fst.comp (continuous_subtype_val.comp (HCGMaps.forgetContinuous.comp
    (continuous_subtype_val.comp HCGMaps.forgetContinuous)))⟩

def pathMap (k : C(B,Y)) (y : Y) : C(hofib k y,Paths y) :=
  ⟨forgetBase k y, (HCGMaps.liftMap _).mpr
    ((continuous_snd.comp (continuous_subtype_val.comp (HCGMaps.forgetContinuous.comp
      (continuous_subtype_val.comp HCGMaps.forgetContinuous)))).subtype_mk _)⟩

lemma path_square (k : C(B,Y)) (y : Y) :
    (startMap y).comp (pathMap k y) = k.comp (baseMap k y) :=
  ContinuousMap.ext fun z => (forgetK (forgetK z).val).property

variable {W : Type u} [AddCommGroup W] [Module ℚ W]
  {ι : Type} (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
  (h : Hure.{u})

lemma dual_exists (hJ : Laws S J) [CWStructure X] [PathConnectedSpace X]
    (M : HUniversal.Spec.Model W n X)
    (a : cohom W n M.point) (hreal : realizes h M a) :
    ∃ α, dual P J b h M α := by
  let L := P202Specs.UniversalCoefficientsCohomology.evaluation ℤ W (red M.point) ((n+1 : ℕ) : ℤ) a
  have one (i : ι) : ∃ a : Form P X (n+1), (Alg P X).d a.val = 0 ∧
      ∀ t c, representsCycle M.point c (h n X M.point t) →
        integrate P J a c = b i (M.label t).toAdd := by
    let v := ((b i).restrictScalars ℤ).comp (L.comp (redClass M.point n))
    obtain ⟨l,hl⟩ := (Module.Baer.of_divisible ℚ).extension_property
      (cyclesAt X n).subtype (Submodule.subtype_injective _) v
    have value (c : cyclesAt X n) : l c.val = b i (L (redClass M.point n c)) :=
      LinearMap.congr_fun hl c
    have van (D : Cn X (n+2)) : l (boundary ℤ ℤ (TopCat.of X) (n+1) D) = 0 := by
      let K := complex ℤ ℤ (TopCat.of X)
      let c : cyclesAt X n := ((K.sc' (n+2) (n+1) n).moduleCatToCycles D)
      change l c.val = 0
      rw [value, (redClass_zero (n := n) M.point c).mpr ⟨D,rfl⟩]
      change b i (L 0) = 0
      rw [map_zero,map_zero]
    obtain ⟨a,ha,ea⟩ := realize_cochain P J hJ (X := X) (n := n) l van
    refine ⟨a,ha,?_⟩
    rintro t c ⟨hc,ec⟩
    let z : cyclesAt X n := ⟨c,hc⟩
    change redClass M.point n z = _ at ec
    exact (ea z).trans ((value z).trans (by rw [ec]; exact congrArg (b i) (hreal t)))
  choose α hα using one
  exact ⟨α,hα⟩
section Algebra
open HFreeAlgebra hiding Extension
variable {A R : CDGA.{u}} {m : ℕ} {κ : Type}

def byLetters (m : ℕ) (a : κ → R) (j : ℕ) : V κ m j →ₗ[ℚ] R :=
  Finsupp.linearCombination ℚ (fun i => a i.val)

lemma letter_grade (a : κ → R) (d : ℕ) (ha : ∀ i, a i ∈ R.grade (m+d))
    (j) (x : V κ m j) : byLetters (R := R) m a j x ∈ R.grade (j+d) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add]; exact add_mem h k
  | single i q =>
    obtain ⟨i,rfl⟩ := i
    simpa [byLetters] using Submodule.smul_mem _ q (ha i)

lemma grade_free (j : Lambda (V κ m) →ₐ[ℚ] R)
    (hj : ∀ i x, j (generator (V κ m) i x) ∈ R.grade i) :
    ∀ i v, v ∈ lambdaGrade (V κ m) i → j v ∈ R.grade i := by
  intro i v hv
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem v hv =>
    change Monomial _ _ _ at hv
    induction hv with
    | unit => rw [map_one]; exact SetLike.one_mem_graded _
    | cons k x _ ih => rw [map_mul]; exact SetLike.mul_mem_graded (hj k x) ih

lemma extension_exists (ω : κ → ↥(A.grade (m+1))) (hω : ∀ i, A.d (ω i).val = 0) :
    Nonempty (Spec.Extension A m ω) := by
  obtain ⟨T,l,j,e,hl,hj,he,_⟩ := relativeModel (V κ m) A
  let a := fun i => l (ω i).val
  let δ := byLetters (R := T) m a
  obtain ⟨D,⟨hD,hL,hR,hs⟩,_⟩ := relativeExtension (V κ m) A T l j hl hj e he δ
    (letter_grade (R := T) a 1 (fun i => hl _ _ (ω i).property))
  have sq : ∀ z, D (D z) = 0 := by
    apply hs
    intro i x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
    | single i q => simp [δ,byLetters,a,hL,hω]
  have leib (x y : T) : D (x*y) = D x*y + parity T.grade x * D y := by
    induction x using DirectSum.Decomposition.inductionOn T.grade with
    | zero => simp
    | add _ _ h k => rw [add_mul,map_add,h,k,map_add,map_add,add_mul,add_mul,add_add_add_comm]
    | @homogeneous i x =>
      rw [hD.2 _ _ x.property,T.parity_mem x.property,smul_mul_assoc]
  let U : CDGA := { T with d := D, degree := hD.1 _ _, square := sq, leibniz := leib }
  let L : CDGA.Hom A U := { toAlgHom := l, graded := hl _ _, chain := fun x => (hL x).symm }
  refine ⟨U,L,j,grade_free (R := T) j hj,e,he,?_⟩
  intro i
  change D (j (generator _ m _)) = l (ω i).val
  rw [hR]
  simp [δ,byLetters,a]

lemma eval_algebra {ω : κ → ↥(A.grade (m+1))} (D : Spec.Extension A m ω)
    (f : CDGA.Hom A R) (g : Lambda (V κ m) →ₐ[ℚ] R)
    (hg : ∀ j v, v ∈ lambdaGrade (V κ m) j → g v ∈ R.grade j) :
    ∃ F : D.T →ₐ[ℚ] R, (∀ a v, F (D.l.toAlgHom a * D.j v) = f.toAlgHom a * g v) ∧
      ∀ i x, x ∈ D.T.grade i → F x ∈ R.grade i := by
  let L := D.l.toAlgHom
  let F : D.T →ₗ[ℚ] R := ((LinearMap.mul' ℚ R).comp
    (TensorProduct.map f.toAlgHom.toLinearMap g.toLinearMap)).comp D.e.symm.toLinearMap
  have pure (a v) : F (L a * D.j v) = f.toAlgHom a * g v := by
    unfold L
    rw [← D.pure]
    simp [F]
  have mul : ∀ x y, F (x*y) = F x * F y := by
    refine tensor_ind _ D.T D.j A L D.e D.pure _ (by simp) ?_ ?_
    · intro x y hx hy z
      rw [add_mul,map_add,hx,hy,map_add,add_mul]
    intro i a ha j v hv
    refine tensor_ind _ D.T D.j A L D.e D.pure _ (by simp) ?_ ?_
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,mul_add]
    intro k c hc r d hd
    rw [cross _ _ _ _ _ (D.T.comm (D.graded _ _ hv) (D.l.graded hc)),map_smul,
      ← map_mul L, ← map_mul D.j, pure,pure,pure,map_mul,map_mul,
      cross _ _ _ _ _ (R.comm (hg _ _ hv) (f.graded hc))]
  have one : F 1 = 1 := by simpa using pure 1 1
  refine ⟨AlgHom.ofLinearMap F one mul,pure,?_⟩
  intro n
  refine tensor_hom_ind _ D.T D.j A L (fun _ _ h => D.l.graded h) D.e D.pure n
    (fun x => F x ∈ R.grade n) (by simp) ?_ D.graded ?_
  · intro x y hx hy
    rw [map_add]; exact add_mem hx hy
  rintro i a ha j v hv rfl
  rw [pure]
  exact SetLike.mul_mem_graded (f.graded ha) (hg _ _ hv)

lemma extension_map {ω : κ → ↥(A.grade (m+1))} (D : Spec.Extension A m ω)
    (f : CDGA.Hom A R) (a : κ → ↥(R.grade m))
    (ha : ∀ i, R.d (a i).val = f.toAlgHom (ω i).val) :
    ∃ F : CDGA.Hom D.T R, (∀ x, F.toAlgHom (D.l.toAlgHom x) = f.toAlgHom x) ∧
      ∀ i, F.toAlgHom (D.j (letterAt m i)) = (a i).val := by
  let v := byLetters (R := R) m (fun i => (a i).val)
  have vg (i x) : v i x ∈ R.grade i :=
    letter_grade (R := R) (m := m) (fun i => (a i).val) 0 (fun i => (a i).property) i x
  obtain ⟨g,hg,_⟩ := universal (V κ m) R v (fun i j x y => R.comm (vg i x) (vg j y))
  obtain ⟨F,hF,hgr⟩ := eval_algebra D f g
    (grade_free (R := R) g (fun i x => by rw [hg]; exact vg i x))
  have baseEq (x) : F (D.l.toAlgHom x) = f.toAlgHom x := by simpa using hF x 1
  have genEq (i) : F (D.j (letterAt m i)) = (a i).val := by
    simpa [letterAt,hg,v,byLetters] using hF 1 (letterAt m i)
  let Good := fun x : D.T => F (D.T.d x) = R.d (F x)
  have prod {i x} (hx : x ∈ D.T.grade i) (u : Good x) {y} (w : Good y) :
      Good (x*y) := by
    unfold Good at *
    rw [D.T.leibniz,D.T.parity_mem hx,map_add,map_mul,map_mul,map_mul,map_smul,
      u,w,R.leibniz,R.parity_mem (hgr _ _ hx)]
  have zero : Good 0 := by simp [Good]
  have add (x y) (hx : Good x) (hy : Good y) : Good (x+y) := by
    simp only [Good,map_add] at *
    rw [hx,hy]
  have smul (q : ℚ) (x) (hx : Good x) : Good (q • x) := by
    simp only [Good,map_smul] at *
    rw [hx]
  have gen (j x) : Good (D.j (generator (V κ m) j x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using zero
    | add _ _ u w => rw [map_add,map_add]; exact add _ _ u w
    | single i q =>
      obtain ⟨i,rfl⟩ := i
      rw [show Finsupp.single (⟨i,rfl⟩ : {_i : κ // j = j}) q =
          q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by rw [Finsupp.smul_single]; simp,
        map_smul,map_smul]
      apply smul
      change F (D.T.d (D.j (letterAt j i))) = R.d (F (D.j (letterAt j i)))
      rw [D.twist,baseEq,genEq,ha]
  refine ⟨{ toAlgHom := F, graded := hgr _ _, chain := ?_ },baseEq,genEq⟩
  refine tensor_ind _ D.T D.j A D.l.toAlgHom D.e D.pure Good zero add ?_
  intro i x hx j b hb
  apply prod (D.l.graded hx) (show Good (D.l.toAlgHom x) by
    unfold Good; rw [← D.l.chain,baseEq,baseEq,f.chain])
  induction hb using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero
  | add _ _ _ _ u w => rw [map_add]; exact add _ _ u w
  | smul _ _ _ u => rw [map_smul]; exact smul _ _ u
  | mem b hb =>
    change Monomial _ _ _ at hb
    induction hb with
    | unit => simp [Good,CDGA.d_one]
    | cons k x _ ih =>
      rw [map_mul]
      exact prod (D.graded _ _ (gen_mem _ _ _)) (gen k x) ih
end Algebra

def includeFiber (p : C(X,B)) (x : B) : C(Fiber p x,X) :=
  ⟨fun z => (forgetK z).val, continuous_subtype_val.comp HCGMaps.forgetContinuous⟩

def addBase (k : C(B,Y)) (y : Y) (x : B)
    (z : Fiber (startMap y) (k x)) : hofib k y :=
  forgetK.symm ⟨forgetK.symm ⟨(x, (forgetK (forgetK z).val).val),
    (forgetK z).property⟩, (forgetK (forgetK z).val).property⟩

def fiberEquiv (k : C(B,Y)) (y : Y) (x : B) :
    Fiber (startMap y) (k x) ≃ₜ Fiber (baseMap k y) x where
  toFun z := forgetK.symm ⟨addBase k y x z,rfl⟩
  invFun z := forgetK.symm ⟨pathMap k y (forgetK z).val, by
    change (startMap y).comp (pathMap k y) (forgetK z).val = _
    rw [path_square, ContinuousMap.comp_apply, (forgetK z).property]⟩
  left_inv _ := rfl
  right_inv z := by
    apply forgetK.injective
    apply Subtype.ext
    apply forgetK.injective
    apply Subtype.ext
    apply forgetK.injective
    apply Subtype.ext
    exact Prod.ext (forgetK z).property.symm rfl
  continuous_toFun := by
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    apply (HCGMaps.liftMap _).mpr
    apply Continuous.subtype_mk
    exact continuous_const.prodMk (continuous_subtype_val.comp
      (HCGMaps.forgetContinuous.comp (includeFiber (startMap y) (k x)).continuous))
  continuous_invFun := by
    apply (HCGMaps.liftMap _).mpr
    exact ((pathMap k y).continuous.comp (includeFiber (baseMap k y) x).continuous).subtype_mk _

open P202.Topology

lemma transfer_fiber [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y) (k : C(B,Y)) (x : B)
    (η : ι → Form P (Paths M.point) (n+1)) (β : ι → Form P B (n+1))
    (hy : labelledFiber P J b h M (startMap M.point) (k x) (ContinuousMap.id _)
      (startMap M.point) η) :
    labelledFiber P J b h M (baseMap k M.point) x (pathMap k M.point) (startMap M.point)
      (fun i => res P (pathMap k M.point) _ (η i) + res P (baseMap k M.point) _ (β i)) := by
  obtain ⟨Z,t,c,d,N,f,g,hf,hg,hd,hcap⟩ := hy
  let e := fiberEquiv k M.point x
  let F := (e : C(Fiber (startMap M.point) (k x),Fiber (baseMap k M.point) x)).comp f
  let G := (includeFiber (baseMap k M.point) x).comp F
  have hp (z) : baseMap k M.point (G z) = x := (forgetK (F z)).property
  have hq : (pathMap k M.point).comp G = g :=
    ContinuousMap.ext fun z => (hg z).symm
  refine ⟨Z,t,c,d,N,F,G,weakHomotopyEquivalence_comp f _ hf
    (homeomorph_weakHomotopyEquivalence e),fun _ => rfl,?_,?_⟩
  · intro i
    dsimp only
    rw [correction_restrict P _ _ _ _ hp (η i) (β i), hq]
    exact hd i
  · intro a
    obtain ⟨z,D,hz,hD,hv⟩ := hcap a
    refine ⟨z,D,hz,?_,?_⟩
    · rw [hq]; exact hD
    · rw [show pathMap k M.point (G N.point) = g N.point from DFunLike.congr_fun hq _]
      exact hv

lemma corrected_of_fibers [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y)
    (α : ι → Form P Y (n+2)) (η : ι → Form P (Paths M.point) (n+1))
    (hα : dual P J b h M α)
    (hη : ∀ i, (Alg P _).d (η i).val = (pull P (startMap M.point)).toAlgHom (α i).val)
    (hy : ∀ y, labelledFiber P J b h M (startMap M.point) y (ContinuousMap.id _)
      (startMap M.point) η) :
    corrected P J b h M (startMap M.point) α η := by
  intro B _ _ k ω β hβ
  let p := baseMap k M.point
  let q := pathMap k M.point
  let a := fun i => res P q _ (η i) + res P p _ (β i)
  have hω (i) : (Alg P B).d (ω i).val = 0 := by
    rw [hβ,map_add,← (pull P k).chain,(hα i).1,map_zero,CDGA.square,add_zero]
  obtain ⟨D⟩ := extension_exists (A := Alg P B) (m := n+1) ω hω
  obtain ⟨F,hF,hv⟩ := extension_map D (pull P p) a (fun i =>
    correction P k p q (startMap M.point) (path_square _ _) (η i) (α i)
      (hη i) (ω i) (β i) (hβ i))
  exact ⟨p,q,D,F,a,fun _ => rfl,fun _ => rfl,hF,fun i => ⟨hv i,rfl⟩,
    fun x => transfer_fiber P J b h M k x η β (hy (k x))⟩


def reversePath (p : HCG.Spec.pathSpace Y) : HCG.Spec.pathSpace Y :=
  forgetK.symm ((forgetK p).comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩)

lemma reverse_continuous : Continuous (reversePath (Y := Y)) := by
  apply (HCGMaps.paths _).mpr
  exact (HCGMaps.eval Y).comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))

lemma start_lifting [HCG.Spec.Generated X] (y : Y) :
    C1_5.Spec.HasHomotopyLiftingProperty (startMap y) X := by
  intro h f seam
  let a : C(X,HCG.Spec.pathSpace Y) := ⟨fun x => reversePath (forgetK (f x)).val,
    reverse_continuous.comp (continuous_subtype_val.comp
      (HCGMaps.forgetContinuous.comp f.continuous))⟩
  let b : C(X × I,Y) := ⟨_,h.continuous.comp (HCGMaps.product X I)⟩
  have endA (x : X) : forgetK (a x) 1 = b (x,0) := by
    change forgetK (forgetK (f x)).val (unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact seam x
  obtain ⟨F,hF,r⟩ := HCGMaps.append a b endA
  have ends (z : X × I) : forgetK (reversePath (F z)) 1 = y := by
    change forgetK (F z) (unitInterval.symm 1) = _
    rw [unitInterval.symm_one,(r z.1 z.2 0).1 0 (by simp)]
    change forgetK (forgetK (f z.1)).val (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact (forgetK (f z.1)).property
  let := HCGMaps.generatedProduct X I
  let L : C(X × I,Paths y) :=
    ⟨fun z => forgetK.symm ⟨reversePath (F z),ends z⟩, HCGMaps.liftContinuous
      ((reverse_continuous.comp F.continuous).subtype_mk ends)⟩
  refine ⟨⟨_,L.continuous.comp HCGMaps.forgetContinuous⟩,?_,?_⟩
  · intro x
    apply forgetK.injective
    apply Subtype.ext
    change reversePath (F (x,0)) = (forgetK (f x)).val
    rw [hF]
    apply forgetK.injective
    apply ContinuousMap.ext
    intro t
    change forgetK (forgetK (f x)).val (unitInterval.symm (unitInterval.symm t)) = _
    rw [unitInterval.symm_symm]
  · intro x t
    change forgetK (F (x,t)) (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact (r x t 1).2 t (by simp)

lemma start_serre [HCG.Spec.Generated Y] (y : Y) :
    C1_5.Spec.IsSerreFibration (startMap y) := by
  intro n h f seam
  let A := Fin n → I
  let U := ULift.{u} A
  let down : C(HCG.Spec.kProd U I,HCG.Spec.kProd A I) :=
    ⟨fun z => forgetK.symm ((forgetK z).1.down,(forgetK z).2),
      (HCGMaps.product A I).comp
        ((continuous_uliftDown.comp HCGMaps.forgetContinuous.fst).prodMk
          HCGMaps.forgetContinuous.snd)⟩
  let up : C(HCG.Spec.kProd A I,HCG.Spec.kProd U I) :=
    ⟨fun z => forgetK.symm (ULift.up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product U I).comp
        ((continuous_uliftUp.comp HCGMaps.forgetContinuous.fst).prodMk
          HCGMaps.forgetContinuous.snd)⟩
  obtain ⟨L,h0,hL⟩ := start_lifting (X := U) y (h.comp down)
    (f.comp ⟨ULift.down,continuous_uliftDown⟩) (fun z => seam z.down)
  exact ⟨L.comp up,fun z => h0 (ULift.up z),fun z t => hL (ULift.up z) t⟩

def shorten (y : Y) (z : Paths y × I) : Paths y :=
  forgetK.symm ⟨forgetK.symm (⟨fun t => forgetK (forgetK z.1).val (max z.2 t),
    (forgetK (forgetK z.1).val).continuous.comp (continuous_const.max continuous_id)⟩ : C(I,Y)),
    by
      change forgetK (forgetK z.1).val (max z.2 1) = y
      rw [max_eq_right unitInterval.le_one']
      exact (forgetK z.1).property⟩

lemma continuous_shorten (y : Y) : Continuous (shorten y) := by
  let := HCGMaps.generatedProduct (Paths y) I
  apply (HCGMaps.liftMap _).mpr
  apply Continuous.subtype_mk
  apply (HCGMaps.paths _).mpr
  exact (HCGMaps.eval Y).comp
    ((continuous_subtype_val.comp (HCGMaps.forgetContinuous.comp
      (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).max continuous_snd))

def fixedPath (y : Y) : Paths y :=
  forgetK.symm ⟨forgetK.symm (ContinuousMap.const I y),rfl⟩

def contraction (y : Y) :
    ContinuousMap.Homotopy (ContinuousMap.id (Paths y)) (ContinuousMap.const _ (fixedPath y)) where
  toFun z := shorten y (z.2,z.1)
  continuous_toFun := (continuous_shorten y).comp continuous_swap
  map_zero_left z := by
    apply forgetK.injective
    apply Subtype.ext
    apply forgetK.injective
    apply ContinuousMap.ext
    intro t
    change forgetK (forgetK z).val (max 0 t) = forgetK (forgetK z).val t
    rw [max_eq_right unitInterval.nonneg']
  map_one_left z := by
    apply forgetK.injective
    apply Subtype.ext
    apply forgetK.injective
    apply ContinuousMap.ext
    intro t
    change forgetK (forgetK z).val (max 1 t) = y
    rw [max_eq_left unitInterval.le_one']
    exact (forgetK z).property

lemma path_homology_zero (y : Y) (n : ℕ) :
    CategoryTheory.Limits.IsZero (homology ℤ ℤ (TopCat.of (Paths y)) ((n+1 : ℕ) : ℤ)) := by
  let X := TopCat.of (Paths y)
  let U := TopCat.of PUnit.{u+1}
  let p : X ⟶ U := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let q : U ⟶ X := TopCat.ofHom (ContinuousMap.const _ (fixedPath y))
  have hpq : TopCat.Homotopy (p ≫ q) (𝟙 X) := (contraction y).symm
  have hqp : TopCat.Homotopy (q ≫ p) (𝟙 U) := ContinuousMap.Homotopy.refl _
  let j := ((n+1 : ℕ) : ℤ)
  have := (P202.PrismHomotopy.homologyIso ℤ ℤ p q hpq hqp j).1
  exact (asIso ((P202Specs.SingularChains.homologyFunctor ℤ ℤ j).map p)).isZero_iff.mpr
    (P202.SingularDegreeZero.totallyDisconnectedHomology ℤ ℤ U j (by unfold j; omega))

lemma fill_path_cycle (y : Y) (c : cyclesAt (Paths y) n) :
    ∃ D : Cn (Paths y) (n+2), boundary ℤ ℤ _ (n+1) D = c.val := by
  refine (redClass_zero (n := n) (fixedPath y) c).mp ?_
  let K := complex ℤ ℤ (TopCat.of (Paths y))
  let L := K.sc' (n+2) (n+1) n
  let e := K.extendHomologyIso (degreeEmbedding 0) (j := n+1)
    (j' := ((n+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
    ShortComplex.homologyMapIso (K.isoSc' (n+2) (n+1) n (by simp) (by simp))
  let z := e.inv (L.moduleCatHomologyIso.inv (L.moduleCatLeftHomologyData.π c))
  have hs := ModuleCat.subsingleton_of_isZero (path_homology_zero y n)
  change project n (fixedPath y) z = 0
  exact (congrArg (project n (fixedPath y)) (@Subsingleton.elim _ hs z 0)).trans (map_zero _)

lemma cap_chain (y : Y) (g : C(Z,Paths y)) (c : Cn Z (n+1))
    (hc : boundary ℤ ℤ _ n c = 0) :
    ∃ D : Cn (Paths y) (n+2), boundary ℤ ℤ _ (n+1) D = push g (n+1) c := by
  refine fill_path_cycle (n := n) y ⟨push g (n+1) c,?_⟩
  have e := ConcreteCategory.congr_hom ((chainMap ℤ ℤ (TopCat.ofHom g)).comm (n+1) n) c
  exact e.trans ((congrArg (push g n) hc).trans (map_zero _))

lemma hure_cycle (h : Hure.{u}) (hn : HUniversal.Spec.normalized h)
    [PathConnectedSpace X] (x : X) (a : HPi.Spec.positivePi n X x) :
    ∃ c, representsCycle x c (h n X x a) := by
  have hx : ∃ z, project n x z = h n X x a := by
    cases n with
    | zero =>
      obtain ⟨v,hv⟩ := Quotient.exists_rep a.unop
      have he : P202Specs.Topology.cubeClass v = a := congrArg MulOpposite.op hv
      rw [← he]
      obtain ⟨_,hc⟩ := hn.2.1 X x v
      exact ⟨_,hc.symm⟩
    | succ k =>
      obtain ⟨_,_,f,_,_,_,_,hf⟩ := hn.2.2
      exact ⟨_,(hf k X x a).symm⟩
  obtain ⟨z,hz⟩ := hx
  let K := complex ℤ ℤ (TopCat.of X)
  let L := K.sc' (n+2) (n+1) n
  let e := K.extendHomologyIso (degreeEmbedding 0) (j := n+1)
    (j' := ((n+1 : ℕ) : ℤ)) (by simp [degreeEmbedding]) ≪≫
    ShortComplex.homologyMapIso (K.isoSc' (n+2) (n+1) n (by simp) (by simp))
  obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).surjective z
  obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso L.moduleCatHomologyIso.inv).surjective v
  obtain ⟨c,hc⟩ := (LinearMap.range L.moduleCatToCycles).mkQ_surjective w
  subst w
  exact ⟨c.val,c.property,hz⟩

lemma hure_cap (h : Hure.{u}) (hn : HUniversal.Spec.normalized h)
    [PathConnectedSpace Z] (z : Z) (a : HPi.Spec.positivePi n Z z)
    (y : Y) (g : C(Z,Paths y)) :
    ∃ (c : Cn Z (n+1)) (D : Cn (Paths y) (n+2)),
      representsCycle z c (h n Z z a) ∧
      boundary ℤ ℤ _ (n+1) D = push g (n+1) c := by
  obtain ⟨c,hc⟩ := hure_cycle h hn z a
  obtain ⟨D,hD⟩ := cap_chain y g c hc.choose
  exact ⟨c,D,hc,hD⟩

lemma push_boundary (f : C(X,Y)) (a : Cn X (n+1)) :
    boundary ℤ ℤ _ n (push f (n+1) a) = push f n (boundary ℤ ℤ _ n a) :=
  ConcreteCategory.congr_hom ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (n+1) n) a

lemma push_comp (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) (a : Cn X n) :
    push g n (push f n a) = push (g.comp f) n a := by
  have e := (chainFunctor ℤ ℤ).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  have eq := congrArg (fun F : complex ℤ ℤ (TopCat.of X) ⟶ complex ℤ ℤ (TopCat.of Z) => F.f n) e.symm
  exact ConcreteCategory.congr_hom eq a

def projectionDiff (y x : Y) (n : ℕ) : Cn (Paths y) n →ₗ[ℤ] Cn Y n :=
  (push (startMap y) n).hom - (push (ContinuousMap.const (Paths y) x) n).hom

lemma diff_boundary (y x : Y) (D : Cn (Paths y) (n+1)) :
    boundary ℤ ℤ _ n (projectionDiff y x (n+1) D) =
      projectionDiff y x n (boundary ℤ ℤ _ n D) := by
  change boundary ℤ ℤ _ n (push (startMap y) _ D - push (ContinuousMap.const _ x) _ D) = _
  rw [map_sub,push_boundary,push_boundary]
  rfl

lemma diff_fiber (y x : Y) (g : C(Z,Paths y)) (hg : ∀ z, startMap y (g z) = x)
    (c : Cn Z n) : projectionDiff y x n (push g n c) = 0 := by
  change push (startMap y) n (push g n c) - push (ContinuousMap.const _ x) n (push g n c) = 0
  rw [push_comp,push_comp, show (startMap y).comp g =
    (ContinuousMap.const (Paths y) x).comp g from ContinuousMap.ext hg, sub_self]

lemma projected_cycle (y x : Y) (g : C(Z,Paths y)) (hg : ∀ z, startMap y (g z) = x)
    (c : Cn Z (n+1)) (D : Cn (Paths y) (n+2))
    (hD : boundary ℤ ℤ _ (n+1) D = push g (n+1) c) :
    boundary ℤ ℤ _ (n+1) (projectionDiff y x (n+2) D) = 0 := by
  rw [diff_boundary,hD,diff_fiber y x g hg]

/-- Changing the filling or the representative of the fiber class does
not change the projected homology class. -/
lemma cap_independent (y x : Y) (g : C(Z,Paths y)) (hg : ∀ z, startMap y (g z) = x)
    (z : Z) (v : (red z).homology ((n+1 : ℕ) : ℤ))
    (c d : Cn Z (n+1)) (hc : representsCycle z c v) (hd : representsCycle z d v)
    (D E : Cn (Paths y) (n+2))
    (hD : boundary ℤ ℤ _ (n+1) D = push g (n+1) c)
    (hE : boundary ℤ ℤ _ (n+1) E = push g (n+1) d) :
    redClass y (n+1) ⟨_,projected_cycle y x g hg c D hD⟩ =
      redClass y (n+1) ⟨_,projected_cycle y x g hg d E hE⟩ := by
  obtain ⟨a,ha⟩ := cycles_equal z c d v hc hd
  have he : boundary ℤ ℤ _ (n+1) (D - E - (show Cn (Paths y) (n+2) from push g (n+2) a)) = 0 := by
    rw [map_sub,map_sub,hD,hE,push_boundary,ha,map_sub,sub_self]
  obtain ⟨b,hb⟩ := fill_path_cycle (n := n+1) y ⟨_,he⟩
  rw [← sub_eq_zero, ← map_sub,redClass_zero]
  refine ⟨projectionDiff y x _ b,?_⟩
  change boundary ℤ ℤ _ (n+2) (projectionDiff y x (n+3) b) =
    projectionDiff y x _ D - projectionDiff y x _ E
  change boundary ℤ ℤ _ (n+2) b = D - E - (show Cn (Paths y) (n+2) from push g (n+2) a) at hb
  rw [diff_boundary,hb,map_sub,map_sub,diff_fiber y x g hg,sub_zero]

/-- The topological comparison, independent of forms.
The positive boundary fixes the sign of the label, also in degree one. -/
def CapModel [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y) (y : Y) : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z) (_ : PathConnectedSpace Z)
    (N : HUniversal.Spec.Model W n Z) (f : C(Z,Fiber (startMap M.point) y)),
    HPi.Spec.weakEquivalence f ∧
    let g := (includeFiber (startMap M.point) y).comp f
    ∀ t, ∃ (c : Cn Z (n+1)) (D : Cn (Paths M.point) (n+2)),
      representsCycle N.point c (h n Z N.point t) ∧
      boundary ℤ ℤ _ (n+1) D = push g (n+1) c ∧
      representsCycle M.point
        (push (startMap M.point) (n+2) D - push (ContinuousMap.const _ y) (n+2) D)
        (h (n+1) Y M.point (M.label.symm (N.label t)))

lemma fiber_of_cap (hJ : Laws S J) [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y) (y : Y)
    (α : ι → Form P Y (n+2)) (η : ι → Form P (Paths M.point) (n+1))
    (hα : dual P J b h M α)
    (hη : ∀ i, (Alg P _).d (η i).val = (pull P (startMap M.point)).toAlgHom (α i).val)
    (hy : CapModel h M y) :
    labelledFiber P J b h M (startMap M.point) y (ContinuousMap.id _)
      (startMap M.point) η := by
  obtain ⟨Z,t,c,d,N,f,hf,hcap⟩ := hy
  let g := (includeFiber (startMap M.point) y).comp f
  have hg (z) : startMap M.point (g z) = y := (forgetK (f z)).property
  refine ⟨Z,t,c,d,N,f,g,hf,fun _ => rfl,?_,?_⟩
  · intro i
    have closed := res_closed P _ g y hg (η i) (α i) (hη i)
    refine ⟨closed,?_⟩
    intro u z hz
    obtain ⟨w,D,hw,hD,hv⟩ := hcap u
    refine (eval_cycles P J hJ N.point (res P g _ (η i)) closed z w _ hz hw).trans ?_
    rw [cap_evaluation P J hJ (startMap M.point) g y (η i) (α i) (hη i) w D hD,
      (hα i).2 _ _ hv, M.label.apply_symm_apply]
  · intro u
    obtain ⟨w,D,hw,hD,hv⟩ := hcap u
    refine ⟨w,D,hw,hD,?_⟩
    rw [show startMap M.point ((ContinuousMap.id _) (g N.point)) = y from hg _]
    exact hv

open P202Specs.Topology HPi.Spec
open private chainWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
set_option maxHeartbeats 1200000
open C1_8.Spec

lemma paths_trivial (y : Y) :
    Subsingleton (PathComponents (Paths y)) ∧
    ∀ (j : ℕ) (e : Paths y), Subsingleton (positivePi j _ e) := by
  let r := ContinuousMap.const (Paths y) (PUnit.unit : PUnit.{u+1})
  let i := ContinuousMap.const PUnit.{u+1} (fixedPath y)
  have hw := weakHomotopyEquivalence_of_deformation r i (fun _ => rfl) (contraction y)
  constructor
  · exact hw.1.1.subsingleton
  intro j e
  constructor
  intro a b
  apply (hw.2 j e).1
  obtain ⟨a,rfl⟩ := cubeClass_surjective a
  obtain ⟨b,rfl⟩ := cubeClass_surjective b
  rfl

lemma boundary_equiv [CompactlyGeneratedSpace Y] (y : Y) (e : Paths y)
    (hs : Subsingleton (positivePi 0 Y (startMap y e))) :
    Subsingleton (PathComponents (F (startMap y) e)) ∧
    ∃ L : Comparison (startMap y) e, lifts (startMap y) e L ∧
      ∀ j, ∃ E : positivePi (j+1) Y (startMap y e) ≃*
          positivePi j _ (pt (startMap y) e), ∀ a, E a = delta (startMap y) e L j a := by
  let p := startMap y
  obtain ⟨L,hl,_,_,_,hm,hsur,_,hin,_,hc,_⟩ := C1_8.sequence p (start_serre y) e
  obtain ⟨h0,ht⟩ := paths_trivial y
  constructor
  · constructor
    intro a b
    obtain ⟨u,rfl⟩ := (hc a).mpr (Subsingleton.elim _ _)
    obtain ⟨v,rfl⟩ := (hc b).mpr (Subsingleton.elim _ _)
    exact congrArg _ (hs.elim u v)
  refine ⟨L,hl,fun j => ?_⟩
  let f : positivePi (j+1) Y (p e) →* positivePi j _ (pt p e) :=
    MonoidHom.mk' (delta p e L j) (hm j)
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨w,rfl⟩ := (hin j a).mpr ha
      rw [(ht (j+1) e).elim w 1,map_one]
    · exact fun a => (hsur j a).mpr ((ht j e).elim _ _)
  exact ⟨MulEquiv.ofBijective f hf,fun _ => rfl⟩

lemma cw_vertex [CompactlyGeneratedSpace X] (x : X) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z) (z : Z)
      (f : C(Z,X)), z ∈ skeleton Z 0 ∧ weakEquivalence f := by
  obtain ⟨A,t,c,k,hk,hc,Z,t',c',i,f,hi,_,_,hf⟩ :=
    C2_2.absolute X 1 (Or.inl rfl)
  obtain ⟨a,_⟩ := hc.2 (componentPoint x)
  obtain ⟨_,B,_,l,_⟩ := hi
  have ha : a ∈ skeleton A 0 := by rw [hk]; trivial
  simp only [skeleton,Set.mem_iUnion] at ha
  obtain ⟨j,hj,d,w,_⟩ := ha
  let b := (l j d).val
  refine ⟨Z,t',c',interiorMap Z j b w,f,?_,hf⟩
  simp only [skeleton,Set.mem_iUnion]
  exact ⟨j,hj,b,w,rfl⟩

/-- First construct the model with the homotopy boundary label. The label
can subsequently be adjusted to the orientation of the homology generators. -/
lemma fiber_model [CWStructure Y] [PathConnectedSpace Y] [CompactlyGeneratedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y) (x : Y) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z) (_ : PathConnectedSpace Z)
      (_ : HUniversal.Spec.Model W n Z) (f : C(Z,Spec.Fiber (startMap M.point) x)),
      weakEquivalence f := by
  let p := startMap M.point
  let d := PathConnectedSpace.somePath x M.point
  let e : Paths M.point := forgetK.symm ⟨forgetK.symm d.toContinuousMap,d.target⟩
  have he : p e = x := d.source
  rw [← he]
  let t (j : ℕ) : positivePi j Y (p e) ≃* positivePi j Y M.point :=
    CubeCollar.equiv (PathConnectedSpace.somePath (p e) M.point)
  have hs : Subsingleton (positivePi 0 Y (p e)) := by
    let := M.vanishes 0 (by omega)
    exact (t 0).injective.subsingleton
  obtain ⟨hc,L,_,hL⟩ := boundary_equiv M.point e hs
  obtain ⟨Z,tz,cz,z,f,hz,hf⟩ := cw_vertex (forgetK.symm (pt p e))
  obtain ⟨hforget,hw⟩ := HCGMaps.weak (F p e)
  let g : C(Z,F p e) := (ContinuousMap.mk forgetK hforget).comp f
  have hg : weakEquivalence g := weakHomotopyEquivalence_comp _ _ hf hw
  let : PathConnectedSpace Z :=
    ⟨⟨z⟩,fun a b => Quotient.exact (hg.1.1 (hc.elim _ _))⟩
  have hj : Joined (g z) (pt p e) := Quotient.exact
    (hc.elim (componentPoint (g z)) (componentPoint (pt p e)))
  let l (j : ℕ) : positivePi j Z z ≃* positivePi (j+1) Y M.point :=
    let k : PointedMap Z (F p e) z (g z) := ⟨g,rfl⟩
    (((MulEquiv.ofBijective (higherInduced j k) (hg.2 j z)).trans
      (CubeCollar.equiv hj.somePath)).trans (hL j).choose.symm).trans (t (j+1))
  have hv (j : ℕ) (h : j ≠ n) : Subsingleton (positivePi j Z z) := by
    let := M.vanishes (j+1) (by omega)
    exact (l j).injective.subsingleton
  exact ⟨Z,tz,cz,inferInstance,⟨z,hz,inferInstance,(l n).trans M.label,hv⟩,f,hf⟩

section Relative
open HDiskClass.Spec P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass

def projectPair (p : C(X,Y)) (e : X) :
    boundaryPair X (F p e) ⟶ boundaryPair Y {p e} :=
  ⟨TopCat.ofHom p,fun _ ha => ha⟩

/-- Surjectivity on relative homology follows by lifting representatives of
the first nonzero homotopy group. No connectivity of the fiber is needed. -/
lemma relative_onto [HCG.Spec.Generated X] [HCG.Spec.Generated Y]
    (p : C(X,Y)) (hp : C1_5.Spec.IsSerreFibration p) (e : X)
    (z : ∀ j, Volume.{u} (j+1)) (g : Family.{u}) (f : Absolute.{u})
    (hg : formula z g) (hs : specializes g f)
    (hf : Function.Surjective (f n Y (p e))) :
    Function.Surjective ((HDiskClass.Spec.R (n+2)).map (projectPair p e)) := by
  obtain ⟨L,hl,_⟩ := C1_8.sequence p hp e
  obtain ⟨hi,_,he⟩ := hs n Y (p e)
  intro v
  obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMap (projection HDiskClass.Spec.K (boundaryPair Y {p e})) ((n+2 : ℕ) : ℤ))).2 v
  obtain ⟨a,rfl⟩ := hf u
  obtain ⟨a,rfl⟩ := cubeClass_surjective a
  obtain ⟨t,ht,heq⟩ := he a
  obtain ⟨b,hb,_⟩ := hl (n+1) a
  refine ⟨(HDiskClass.Spec.R (n+2)).map (rep b) (z n),?_⟩
  have eq : rep b ≫ projectPair p e = rep t := by
    apply PairMap.ext
    ext w
    exact (hb w.down).trans (ht w.down).symm
  rw [heq,hg]
  exact ConcreteCategory.congr_hom
    (((HDiskClass.Spec.R (n+2)).map_comp (rep b) (projectPair p e)).symm.trans
      (congrArg (HDiskClass.Spec.R (n+2)).map eq)) _
end Relative
section Chains
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
abbrev oc (X : Type u) [TopologicalSpace X] := ordinaryComplex ℤ ℤ (TopCat.of X)
abbrev raw (a : Cn X n) := (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).inv a

lemma cycle_bridge (x : X) (a : cyclesAt X n) :
    ∃ w : (oc X).cycles ((n+1 : ℕ) : ℤ),
      (oc X).iCycles _ w = raw (X := X) (n := n+1) a.val ∧
      project n x ((oc X).homologyπ _ w) = redClass x n a := by
  let C := complex ℤ ℤ (TopCat.of X)
  let L := C.sc' (n+2) (n+1) n
  let e := C.isoSc' (n+2) (n+1) n (by simp) (by simp)
  let i := degreeEmbedding 0
  have hi : i.f (n+1) = ((n+1 : ℕ) : ℤ) := by simp [i,degreeEmbedding]
  let w := L.moduleCatCyclesIso.inv a
  let v := ShortComplex.cyclesMap e.inv w
  refine ⟨(C.extendCyclesIso i hi).inv v,?_,?_⟩
  · change (C.extend i).iCycles _ ((C.extendCyclesIso i hi).inv v) = _
    rw [← ModuleCat.comp_apply,extendCyclesIso_inv_iCycles,ModuleCat.comp_apply]
    apply congrArg (C.extendXIso i hi).inv
    change (C.sc (n+1)).iCycles (ShortComplex.cyclesMap e.inv w) = _
    rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,ModuleCat.comp_apply]
    change L.iCycles (L.moduleCatCyclesIso.inv a) = _
    rw [← ModuleCat.comp_apply,L.moduleCatCyclesIso_inv_iCycles]
    rfl
  · change project n x ((C.extend i).homologyπ _ ((C.extendCyclesIso i hi).inv v)) = _
    rw [← ModuleCat.comp_apply,← homologyπ_extendHomologyIso_inv, ModuleCat.comp_apply]
    change project n x ((C.extendHomologyIso i hi).inv
      ((C.sc (n+1)).homologyπ (ShortComplex.cyclesMap e.inv w))) = _
    rw [← ModuleCat.comp_apply,← ShortComplex.homologyπ_naturality,ModuleCat.comp_apply L.homologyπ]
    unfold w
    erw [← ModuleCat.comp_apply L.moduleCatCyclesIso.inv L.homologyπ,L.moduleCatCyclesIso_inv_π,ModuleCat.comp_apply]

lemma raw_push (k : C(X,Y)) (a : Cn X n) :
    ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom k)).f n (raw a) =
      raw (X := Y) (n := n) (push k n a) := by
  let i := degreeEmbedding 0
  have hi : i.f n = (n : ℤ) := by simp [i,degreeEmbedding]
  change (extendMap (chainMap ℤ ℤ (TopCat.ofHom k)) i).f n
    (((complex ℤ ℤ (TopCat.of X)).extendXIso i hi).inv a) = _
  rw [extendMap_f _ _ hi,← ModuleCat.comp_apply,Iso.inv_hom_id_assoc]
  rfl

lemma raw_boundary (a : Cn X (n+1)) :
    (oc X).d ((n+1 : ℕ) : ℤ) n (raw a) =
      raw (X := X) (n := n) (boundary ℤ ℤ _ n a) := by
  have h := P202.SingularChains.ordinary_boundary ℤ ℤ (TopCat.of X) n
  have he := congrArg (fun f => f ≫ (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at he
  exact ConcreteCategory.congr_hom he a

abbrev CC := ChainComplex (ModuleCat.{u} ℤ) ℤ

lemma map_cycle {U V : CC.{u}} (k : U ⟶ V) (i : ℤ)
    (w : U.cycles i) (v : V.cycles i)
    (h : k.f i (U.iCycles i w) = V.iCycles i v) :
    homologyMap k i (U.homologyπ i w) = V.homologyπ i v := by
  have eq : cyclesMap k i w = v := by
    apply (ModuleCat.mono_iff_injective (V.iCycles i)).mp inferInstance
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
    exact h
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq]

lemma connecting_cycle {S : ShortComplex CC.{u}} (hs : S.ShortExact)
    {V : CC.{u}} (p : S.X₃ ⟶ V)
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (a : S.X₂.X i) (w : S.X₁.cycles j) (v : V.cycles i)
    (hb : S.f.f j (S.X₁.iCycles j w) = S.X₂.d i j a)
    (hv : p.f i (S.g.f i a) = V.iCycles i v) :
    ∃ z, hs.δ i j hij z = S.X₁.homologyπ j w ∧
      homologyMap p i z = V.homologyπ i v := by
  have ha : S.X₃.d i j (S.g.f i a) = 0 := by
    rw [← ModuleCat.comp_apply,S.g.comm,ModuleCat.comp_apply,← hb,← ModuleCat.comp_apply,
      ← HomologicalComplex.comp_f,S.zero]
    rfl
  let t := S.X₃.cyclesMk (i := i) (S.g.f i a) j ((ComplexShape.down ℤ).next_eq' hij) ha
  refine ⟨S.X₃.homologyπ i t,?_,map_cycle p i t v ?_⟩
  · refine (hs.δ_apply i j hij _ ha a rfl _ hb _ rfl).trans ?_
    apply congrArg (S.X₁.homologyπ j)
    apply (ModuleCat.mono_iff_injective (S.X₁.iCycles j)).mp inferInstance
    exact S.X₁.i_cyclesMk _ _ _ _
  · have ht : S.X₃.iCycles i t = S.g.f i a := S.X₃.i_cyclesMk _ _ _ _
    rw [ht,hv]

abbrev OK := ordinaryFunctor.{0,0,u} ℤ ℤ
abbrev seqExact (P : Pair.{u}) := shortExact_of_degreewise_shortExact (sequence OK P)
  (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
abbrev conn (P : Pair.{u}) (n : ℕ) :=
  (seqExact P).δ ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (by simp; omega)

lemma projection_const (y : Y) (a : Cn X n) :
    (projection OK (boundaryPair Y {y})).f n
      (raw (X := Y) (n := n) (push (ContinuousMap.const X y) n a)) = 0 := by
  let P := boundaryPair Y {y}
  let k := ContinuousMap.const X (⟨y,rfl⟩ : ({y} : Set Y))
  rw [← raw_push]
  change (sequence OK P).g.f n ((OK.map (TopCat.ofHom k ≫ P.inclusion)).f n (raw a)) = 0
  rw [Functor.map_comp,HomologicalComplex.comp_f,ModuleCat.comp_apply]
  change (sequence OK P).g.f n ((sequence OK P).f.f n _) = _
  rw [← ModuleCat.comp_apply,← HomologicalComplex.comp_f,(sequence OK P).zero]
  rfl

lemma proj_on_chain {P Q : Pair.{u}} (k : P ⟶ Q) (i : ℤ) (a : (OK.obj P.space).X i) :
    (relativeMap OK k).f i ((projection OK P).f i a) =
      (projection OK Q).f i ((OK.map k.map).f i a) := by
  have he := congrArg (fun f => f.f i) (projection_map OK k)
  exact ConcreteCategory.congr_hom he a

lemma by_cycles {U V : CC.{u}} (q : U ⟶ V) (i : ℤ) (v : U.cycles i) :
    V.iCycles i (cyclesMap q i v) = q.f i (U.iCycles i v) ∧
    V.homologyπ i (cyclesMap q i v) = homologyMap q i (U.homologyπ i v) := by
  constructor
  · rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
  · rw [← ModuleCat.comp_apply,← homologyπ_naturality,ModuleCat.comp_apply]

variable {Z : Type u} [TopologicalSpace Z]
abbrev actH (f : C(X,Y)) (n : ℕ) :=
  homologyMap (OK.map (TopCat.ofHom f)) ((n+1 : ℕ) : ℤ)

lemma cap_square (p : C(X,Y)) (e : X) (k : C(Z,F p e))
    (a : cyclesAt Z n) (D : Cn X (n+2)) (b : cyclesAt Y (n+1))
    (ha : boundary ℤ ℤ _ (n+1) D = push (C1_4.Spec.incl (pt p e)).map (n+1)
      (push k (n+1) a.val))
    (hb : b.val = push p (n+2) D - push (ContinuousMap.const X (p e)) (n+2) D)
    (w : (oc Z).cycles ((n+1 : ℕ) : ℤ))
    (v : (oc Y).cycles ((n+2 : ℕ) : ℤ))
    (hw : (oc Z).iCycles _ w = raw (X := Z) (n := n+1) a.val)
    (hv : (oc Y).iCycles _ v = raw (X := Y) (n := n+2) b.val) :
    ∃ z, conn (boundaryPair X (F p e)) n z = actH k n ((oc Z).homologyπ _ w) ∧
      (HDiskClass.Spec.R (n+2)).map (projectPair p e) z =
        project (n+1) (p e) ((oc Y).homologyπ _ v) := by
  let P := boundaryPair X (F p e)
  let Q := boundaryPair Y {p e}
  let i := ((n+2 : ℕ) : ℤ)
  let j := ((n+1 : ℕ) : ℤ)
  let l := OK.map (TopCat.ofHom k)
  let q := projection OK Q
  obtain ⟨hw₁,hw₂⟩ := by_cycles l j w
  obtain ⟨hv₁,hv₂⟩ := by_cycles q i v
  have h₁ : (sequence OK P).f.f j ((oc (F p e)).iCycles j (cyclesMap l j w)) =
      (oc X).d i j (raw D) := by
    rw [show (oc (F p e)).iCycles j (cyclesMap l j w) = l.f j ((oc Z).iCycles j w) from hw₁,
      hw,raw_boundary,ha]
    change (OK.map (TopCat.ofHom (C1_4.Spec.incl (pt p e)).map)).f j
      ((OK.map (TopCat.ofHom k)).f j _) = _
    rw [raw_push,raw_push]
  have h₂ : (relativeMap OK (projectPair p e)).f i ((projection OK P).f i (raw D)) =
      (ordinary ℤ ℤ Q).iCycles i (cyclesMap q i v) := by
    rw [proj_on_chain,show (ordinary ℤ ℤ Q).iCycles i (cyclesMap q i v) =
      q.f i ((oc Y).iCycles i v) from hv₁,hv,hb]
    change q.f i ((OK.map (TopCat.ofHom p)).f i (raw D)) = _
    rw [raw_push]
    have hz := projection_const (p e) D
    unfold raw at hz ⊢
    erw [map_sub,map_sub,hz,sub_zero]
  obtain ⟨z,hz,hz'⟩ := connecting_cycle (seqExact P) (relativeMap OK (projectPair p e))
    i j (by simp [i,j]; omega) (raw D) (cyclesMap l j w) (cyclesMap q i v) h₁ h₂
  exact ⟨z,hz.trans hw₂,hz'.trans hv₂⟩
end Chains
section Labels
open Function

lemma rational_label [FiniteDimensional ℚ W]
    {G : Type u} [Group G] (l : G ≃* Multiplicative W)
    {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (a : G → A) (ha : Bijective a) (ma : ∀ x y, a (x*y) = a x + a y)
    (b : Multiplicative W → B) (hb : Bijective b) (mb : ∀ x y, b (x*y) = b x + b y)
    (T : A →ₗ[ℤ] B) (ht : Surjective T) :
    ∃ e : G ≃* Multiplicative W, ∀ x, b (e x) = T (a x) := by
  let f := (Equiv.ofBijective b hb).symm
  have h (y) : b (f y) = y := (Equiv.ofBijective b hb).apply_symm_apply _
  let k : G →* Multiplicative W := MonoidHom.mk' (fun x => f (T (a x))) (by
    intro x y
    apply hb.1
    rw [h,ma,map_add,mb,h,h])
  have sk : Surjective k := f.surjective.comp (ht.comp ha.2)
  let d : W →+ W := AddMonoidHom.mk'
    (fun x => (k (l.symm (Multiplicative.ofAdd x))).toAdd) (by
      intro x y
      change (k (l.symm (Multiplicative.ofAdd x * Multiplicative.ofAdd y))).toAdd = _
      rw [map_mul,map_mul]; rfl)
  have sd : Surjective d.toRatLinearMap := by
    intro y
    obtain ⟨x,hx⟩ := sk (Multiplicative.ofAdd y)
    refine ⟨(l x).toAdd,?_⟩
    change (k (l.symm (l x))).toAdd = _
    rw [l.symm_apply_apply,hx]; rfl
  have inj := (LinearMap.injective_iff_surjective (f := d.toRatLinearMap)).mpr sd
  have ik : Injective k := by
    intro x y hxy
    apply l.injective
    apply Multiplicative.toAdd.injective
    apply inj
    change (k (l.symm (l x))).toAdd = (k (l.symm (l y))).toAdd
    rw [l.symm_apply_apply,l.symm_apply_apply,hxy]
  exact ⟨MulEquiv.ofBijective k ⟨ik,sk⟩,fun x => h _⟩
end Labels

section Cap
open Function P202Specs.RelativeFundamentalClass

lemma onto_path [CWStructure Y] [PathConnectedSpace Y] [CompactlyGeneratedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y) (e : Paths M.point) :
    Surjective ((HDiskClass.Spec.R (n+2)).map (projectPair (startMap M.point) e)) := by
  obtain ⟨z,g,f,_,hg,_,_,_,hs,_,_,hf,_⟩ := C2_8.hurewicz.{u}
  apply relative_onto _ (start_serre _) e z g f hg hs
  refine (hf n Y _ (fun y => PathConnectedSpace.joined _ _) ?_).1.2
  intro r hr y
  let := M.vanishes r (by omega)
  exact (CubeCollar.equiv (n := r) (PathConnectedSpace.somePath y M.point)).injective.subsingleton

lemma transgression [CWStructure Y] [PathConnectedSpace Y] [CompactlyGeneratedSpace Y]
    [CWStructure Z] (M : HUniversal.Spec.Model W (n+1) Y)
    (e : Paths M.point) (k : C(Z,F (startMap M.point) e))
    (hk : weakEquivalence k) (z : Z) :
    ∃ T : (red z).homology ((n+1 : ℕ) : ℤ) →ₗ[ℤ]
        (red M.point).homology ((n+2 : ℕ) : ℤ), Surjective T ∧
      ∀ (a : cyclesAt Z n) (D : Cn (Paths M.point) (n+2)) (b : cyclesAt Y (n+1)),
      boundary ℤ ℤ _ (n+1) D =
        push (C1_4.Spec.incl (pt (startMap M.point) e)).map (n+1) (push k (n+1) a.val) →
      b.val = projectionDiff M.point (startMap M.point e) (n+2) D →
      T (redClass z n a) = redClass M.point (n+1) b := by
  let p := startMap M.point
  let P := boundaryPair (Paths M.point) (F p e)
  let A := LinearEquiv.ofBijective (project n z).hom (HUniversal.projectBij n z)
  let B := LinearEquiv.ofBijective (project (n+1) (p e)).hom (HUniversal.projectBij (n+1) (p e))
  have hc : IsIso (conn P n) := (seqExact P).isIso_δ _ _ _
    (path_homology_zero M.point (n+1)) (path_homology_zero M.point n)
  let C := LinearEquiv.ofBijective (conn P n).hom (ConcreteCategory.bijective_of_isIso _)
  let R := (HDiskClass.Spec.R (n+2)).map (projectPair p e)
  have hw : IsIso (actH k n) := by
    let := C1_6.cwGenerated Z
    have q := chainWeak C2_4.weakHomology.{u,0} k hk
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (q.quasiIsoAt ((n+1 : ℕ) : ℤ))
  let T := (project (n+1) M.point).hom.comp (B.symm.toLinearMap.comp
    (R.hom.comp (C.symm.toLinearMap.comp ((actH k n).hom.comp A.symm.toLinearMap))))
  refine ⟨T,(HUniversal.projectBij (n+1) M.point).2.comp (B.symm.surjective.comp
    ((onto_path M e).comp (C.symm.surjective.comp
      ((ConcreteCategory.bijective_of_isIso (actH k n)).2.comp A.symm.surjective)))),?_⟩
  intro a D b ha hb
  obtain ⟨w,hw₁,hw₂⟩ := cycle_bridge z a
  obtain ⟨v,hv₁,hv₂⟩ := cycle_bridge M.point b
  obtain ⟨t,ht,ht'⟩ := cap_square p e k a D b ha hb w v hw₁ hv₁
  rw [← hw₂,← hv₂]
  change project (n+1) M.point (B.symm (R (C.symm (actH k n
    (A.symm (A ((oc Z).homologyπ _ w))))))) = _
  rw [A.symm_apply_apply,← ht,show C.symm (conn P n t) = t from C.symm_apply_apply _]
  exact congrArg (project (n+1) M.point) (B.symm_apply_eq.mpr ht')

lemma build_cap [FiniteDimensional ℚ W] [CWStructure Y] [PathConnectedSpace Y]
    (M : HUniversal.Spec.Model W (n+1) Y)
    (hn : HUniversal.Spec.normalized h)
    (hf : ∀ (r : ℕ) (X : Type u) [TopologicalSpace X] [CWStructure X] [PathConnectedSpace X]
      (N : HUniversal.Spec.Model W r X), HUniversal.first h N)
    (x : Y) : CapModel h M x := by
  let := C1_6.cwGenerated Y
  let d := PathConnectedSpace.somePath x M.point
  let e : Paths M.point := forgetK.symm ⟨forgetK.symm d.toContinuousMap,d.target⟩
  let p := startMap M.point
  have he : p e = x := d.source
  rw [← he]
  obtain ⟨Z,t,c,pc,N,f,hf'⟩ := fiber_model M (p e)
  obtain ⟨hc,hw⟩ := HCGMaps.weak (F p e)
  let k : C(Z,F p e) := (ContinuousMap.mk forgetK hc).comp f
  have hk : weakEquivalence k := weakHomotopyEquivalence_comp _ _ hf' hw
  obtain ⟨T,hT,ht⟩ := transgression M e k hk N.point
  obtain ⟨_,ha,ma⟩ := hf n Z N
  obtain ⟨_,hb,mb⟩ := hf (n+1) Y M
  obtain ⟨l,hl⟩ := rational_label N.label _ ha ma
    (fun u => h (n+1) Y M.point (M.label.symm u)) (hb.comp M.label.symm.bijective)
    (by intro u v; rw [map_mul,mb]) T hT
  refine ⟨Z,t,c,pc,{N with label := l},f,hf',?_⟩
  intro g u
  obtain ⟨a,D,ha,hD⟩ := hure_cap h hn N.point u M.point g
  have hg (z : Z) : p (g z) = p e := (k z).property
  have hcycle := projected_cycle M.point (p e) g hg a D hD
  refine ⟨a,D,ha,hD,hcycle,?_⟩
  obtain ⟨ca,ea⟩ := ha
  have hbound : boundary ℤ ℤ _ (n+1) D =
      push (C1_4.Spec.incl (pt p e)).map (n+1) (push k (n+1) a) := by
    rw [push_comp]
    exact hD
  have hcap := ht ⟨a,ca⟩ D ⟨_,hcycle⟩ hbound rfl
  have hclass : redClass N.point n ⟨a,ca⟩ = h n Z N.point u := ea
  rw [hclass] at hcap
  exact hcap.symm.trans (hl u).symm
end Cap

theorem primitives : Spec.primitives.{u} := by
  intro S P J hJ
  obtain ⟨h,hn,hf⟩ := HUniversal.comparison.{u,u}
  refine ⟨h,hn,?_⟩
  intro W _ _ _ ι _ b n Y _ _ M
  have pc := HUniversal.paths M
  obtain ⟨a,ha,_⟩ := HUniversal.uniqueClass M (hf W (n+1) Y M)
  refine ⟨pc,dual_exists P J b h hJ M a ha,?_⟩
  intro α hα
  choose η hη using fun i => path_primitive P J hJ M.point (α i) (hα i).1
  have fibers := fun y => fiber_of_cap P J b h hJ M y α η hα hη
    (build_cap h M hn (hf W) y)
  exact ⟨startMap M.point,η,fun _ => rfl,hη,fibers _,
    corrected_of_fibers P J b h M α η hα hη fibers⟩

end JointTopology.Homotopy.HUniversalPrimitive
