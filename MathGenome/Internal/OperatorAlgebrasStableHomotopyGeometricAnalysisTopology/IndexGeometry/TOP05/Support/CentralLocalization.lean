import Mathlib.Algebra.Category.Grp.FilteredColimits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CentralLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DiagonalRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectiveK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Symmetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalCocone

noncomputable section
open CategoryTheory Convexity JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped Simplicial unitInterval OnePoint
open IndexGeometry.TOP05.BottDiagonalMap (unloop unloopMany unloop_cube)
namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec ConnectiveSpec
open CentralSpec PermutationRestriction
set_option maxHeartbeats 800000

def sampleCube (b : Rep 2) : ClassMap (U.obj Configuration.ku) where
  val q s := pack (A := level 1) ⟨fun t => b (fun j => time (s j) t),
    b.val.continuous.comp (continuous_pi fun j => (time (s j)).continuous)⟩
  base := by
    rintro q s ⟨j,i,h⟩
    apply (TopCat.toSSetObjEquiv (TopCat.of (level 1)) q).injective
    ext t
    change b (fun l => time (s l) t) = (level 1).point
    apply GenLoop.boundary
    refine ⟨j,?_⟩
    change time (s j) t = 0 ∨ time (s j) t = 1
    rw [h,time_eq]
    change edgeHomeo (t.map (fun _ => i)) = 0 ∨ edgeHomeo (t.map (fun _ => i)) = 1
    rw [StdSimplex.map_const]
    fin_cases i
    · exact .inl edge_zero
    · exact .inr edge_one
  nat := by
    intro p q f s
    apply (TopCat.toSSetObjEquiv (TopCat.of (level 1)) q).injective
    ext t
    change b (fun j => time (s j) (t.map f.unop)) = b (fun j => time (res f s j) t)
    apply congrArg b
    funext j
    rw [time_eq,time_eq,StdSimplex.map_map]
    rfl

abbrev ringKu := PermutationModels.restrictRing Symmetric.kuRing

open CategoryTheory.Limits TelescopeSpec TriangleSpec
open Triangles (P πfac)

theorem comparisonCriterion : CentralSpec.comparisonCriterion := by
  intro p
  refine ⟨P,fun j => ⟨πfac j⟩,?_⟩
  intro F c d hc hd
  exact Telescope.compare hc hd

theorem fractions : CentralSpec.fractions := by
  intro ε h
  have sq : ε * ε = 1 := by rcases h with rfl|rfl <;> norm_num
  have inv (i : ℕ) (x : ℤ) : ε^i * (ε^i * x) = x := by
    rw [← mul_assoc,← mul_pow,sq,one_pow,one_mul]
  have up (i k : ℕ) (hik : i ≤ k) (x : ℤ) :
      ε^k * (ε^(k-i)*x) = ε^i*x := by
    conv => lhs; lhs; rw [← Nat.add_sub_of_le hik, pow_add]
    rw [mul_assoc,inv]
  refine ⟨by simp,fun i x => by simpa using up i (i+1) (Nat.le_succ _) x,?_,?_,?_,?_,?_⟩
  · intro i j x y
    dsimp
    rw [pow_add]
    ring
  · intro d z
    constructor
    · rintro ⟨i,x,⟨_,e⟩|rfl,rfl⟩
      · exact .inl e
      · exact .inr (mul_zero _)
    · rintro (e|rfl)
      · exact ⟨d.natAbs,_,.inl ⟨by omega,e⟩,inv _ z⟩
      · exact ⟨0,0,.inr rfl,mul_zero _⟩
  · intro i j x y
    constructor
    · intro eq
      let k := i+j
      have a : i ≤ k := by unfold k; omega
      have b : j ≤ k := by unfold k; omega
      refine ⟨k,a,b,?_⟩
      have e := (up i k a x).trans (eq.trans (up j k b y).symm)
      simpa only [inv] using congrArg (ε^k * ·) e
    · rintro ⟨k,a,b,e⟩
      exact (up i k a x).symm.trans ((congrArg (ε^k * ·) e).trans (up j k b y))
  · rintro d e i j x y (⟨a,b⟩|rfl) (⟨c,f⟩|rfl)
    · exact .inl ⟨by omega,b.add f⟩
    all_goals exact .inr (by simp)
  · exact ⟨.inl ⟨by decide,⟨-1,rfl⟩⟩,by simpa using sq⟩
set_option backward.isDefEq.respectTransparency false in
theorem signedColimit : CentralSpec.signedColimit := by
  intro d ε h F c a b ha hb rangeB formula
  obtain ⟨_,_,_,cover,_,_,_⟩ := fractions ε h
  let r := colimit.desc F c
  have fac (i) (x : F.obj i) : r (colimit.ι F i x) = c.ι.app i x :=
    ConcreteCategory.congr_hom (colimit.ι_desc c i) x
  have hi : IsIso r := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y eq
      obtain ⟨i,z,hz⟩ := Concrete.colimit_exists_rep F (x-y)
      have zero : c.ι.app i z = 0 := by
        rw [← fac,hz,map_sub,eq,sub_self]
      have scaled := formula i z
      rw [zero,map_zero] at scaled
      have hn : ε ≠ 0 := by rcases h with rfl|rfl <;> decide
      have az := (mul_eq_zero.mp scaled.symm).resolve_left (pow_ne_zero _ hn)
      have ez := (ha i).1 (az.trans (map_zero (a i)).symm)
      rw [ez,map_zero] at hz
      exact sub_eq_zero.mp hz.symm
    · intro y
      obtain ⟨k,x,hx,ex⟩ := (cover d (b y)).mpr ((rangeB _).mp ⟨y,rfl⟩)
      let i : TelescopeSpec.J.{0} := ⟨k⟩
      obtain ⟨z,hz⟩ := ((ha i).2 x).mpr hx
      refine ⟨colimit.ι F i z,hb ?_⟩
      rw [fac,formula,hz]
      exact ex
  have : IsIso ((colimit.isColimit F).desc c) := hi
  exact ⟨IsColimit.ofPointIso (t := c) (colimit.isColimit F)⟩

theorem signedComparison : CentralSpec.signedComparison := by
  intro p
  obtain ⟨Q,hQ,criterion⟩ := comparisonCriterion
  refine ⟨Q,hQ,?_⟩
  intro F c hc Y w ε sign compat coords
  let s : Cocone F := ⟨Y,⟨w,fun _ _ j => Telescope.natural (G := (Functor.const _).obj Y)
    w (fun i => (compat i).trans (Category.comp_id _).symm) j⟩⟩
  apply criterion F c s hc
  intro d
  obtain ⟨a,b,ha,hb,rangeB,form⟩ := coords d
  exact signedColimit d ε sign (F ⋙ Q d) ((Q d).mapCocone s) a b ha hb rangeB form

end IndexGeometry.TOP05.CentralLocalization
namespace IndexGeometry.TOP05.CentralLocalization
open scoped Simplicial
open PermutationRestriction
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
set_option maxHeartbeats 800000
variable {Y : BasedSpace.{0}} {n k : ℕ} {p q : Deg}

lemma run_point (n : ℕ) (Y : BasedSpace.{0}) (s : Fin n → I) :
    run n Y (iter n Y).point s = Y.point := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => exact congrArg (fun v : loops Y => asPath v (s 0)) (ih (loops Y) (fun i => s i.succ))

lemma run_boundary (n : ℕ) (Y : BasedSpace.{0}) (x : iter n Y) (s : Fin n → I)
    (h : ∃ i, s i = 0 ∨ s i = 1) : run n Y x s = Y.point := by
  induction n generalizing Y with
  | zero => exact Fin.elim0 h.choose
  | succ n ih =>
    rw [run]
    obtain ⟨i,hi⟩ := h
    cases i using Fin.cases with
    | zero => rcases hi with hi|hi <;> simp [hi]
    | succ j =>
      erw [ih (loops Y) x (fun i => s i.succ) ⟨j,hi⟩]
      rfl

lemma continuous_run {X : Type} [TopologicalSpace X] (n : ℕ) (Y : BasedSpace.{0})
    (x : C(X,iter n Y)) (s : Fin n → C(X,I)) :
    Continuous (fun z => run n Y (x z) (fun i => s i z)) := by
  induction n generalizing Y with
  | zero => exact x.continuous
  | succ n ih =>
    let g : C(X,loops Y) := ⟨_,ih (loops Y) x (fun i => s i.succ)⟩
    have h := Path.continuous_uncurry_iff.mpr
      (show Continuous (fun z => asPath (g z)) from g.continuous)
    exact h.comp (continuous_id.prodMk (s 0).continuous)

abbrev Edges (n : ℕ) (p : Deg) := Fin n → Edge p
def pullEdges (f : p ⟶ q) (s : Edges n p) : Edges n q :=
  fun i => (Δ[1] : SSet.{0}).map f (s i)

structure Box (Y : BasedSpace.{0}) (n : ℕ) (p : Deg) where
  val : ∀ q, (p ⟶ q) → Edges n q → (sing Y).obj q
  base : ∀ q f s, (∃ j i, s j = endpt q i) → val q f s = (singularLevel Y).pt q
  nat : ∀ {q r} (f : p ⟶ q) (g : q ⟶ r) s,
    (sing Y).map g (val q f s) = val r (f ≫ g) (pullEdges g s)

def slice (x : Box Y (n+1) p) (f : p ⟶ q) (s : Edges n q) :
    LoopSimplex (singularLevel Y) q where
  eval r g u := x.val r (f ≫ g) (Fin.cons u (pullEdges g s))
  ends r g i := x.base _ _ _ ⟨0,i,Fin.cons_zero ..⟩
  nat := by
    intro r t h g u
    refine (x.nat (f ≫ g) h (Fin.cons u (pullEdges g s))).trans ?_
    rw [Category.assoc]
    congr 1
    funext i
    cases i using Fin.cases <;> simp [pullEdges]

def Reads (x : Box Y n p) (y : (sing (iter n Y)).obj p) : Prop :=
  ∀ q (f : p ⟶ q) (s : Edges n q) t, ev (A := Y) (x.val q f s) t =
    run n Y (ev (A := iter n Y) y (t.map f.unop)) (fun i => time (s i) t)

def flatten (A : Sp.{0}) (k : ℕ) (x : DiagonalSpec.Level (U.obj A) k p) :
    Box (A.val.level (k+k)) (k*3) p where
  val q f s := x.ev q f (fun i j => s (finProdFinEquiv (i,j)))
  base := by
    rintro q f s ⟨l,i,h⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective l
    exact x.base _ _ _ ⟨a,b,i,h⟩
  nat f g s := x.nat f g (fun i j => s (finProdFinEquiv (i,j)))

lemma run_ext (n : ℕ) (Y : BasedSpace.{0}) (x y : iter n Y)
    (h : ∀ s, run n Y x s = run n Y y s) : x = y := by
  induction n generalizing Y with
  | zero => exact h Fin.elim0
  | succ n ih =>
    apply ih (loops Y) x y
    intro s
    apply loop_ext
    intro t
    have eq := h (Fin.cons t s)
    simp only [run,Fin.cons_succ,Fin.cons_zero] at eq
    exact eq

lemma singular_ext {a b : (sing Y).obj p}
    (h : ∀ t, ev (A := Y) a t = ev (A := Y) b t) : a = b := by
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) p).injective
  ext t
  exact h t

lemma edge_end {q : Deg} (i : Fin 2) (f : q ⟶ p) :
    (Δ[1] : SSet.{0}).map f (endpt q i) = endpt p i := by
  apply SSet.stdSimplex.objEquiv.injective
  ext
  rfl

lemma time_pull (g : p ⟶ q) (s : Edge p) (t : PermutationSpec.D q) :
    time ((Δ[1] : SSet.{0}).map g s) t = time s (t.map g.unop) := by
  rw [time_eq,time_eq,StdSimplex.map_map]
  rfl

lemma cubeCover (n : ℕ) (t : PermutationSpec.D p) (s : Fin n → I) :
    ∃ q : Deg, ∃ f : p ⟶ q, ∃ e : Edges n q, ∃ u : PermutationSpec.D q,
      u.map f.unop = t ∧ ∀ i, time (e i) u = s i := by
  induction n with
  | zero => exact ⟨p,𝟙 _,Fin.elim0,t,StdSimplex.map_id t,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,f,e,u,h,k⟩ := ih (fun i => s i.succ)
    obtain ⟨r,g,a,v,b⟩ := prismCover (p := q) (u,s 0)
    have hv : v.map g.unop = u := congrArg Prod.fst b
    refine ⟨r,f ≫ g,Fin.cons a (pullEdges g e),v,?_,?_⟩
    · rw [← h,← hv,StdSimplex.map_map]; rfl
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact congrArg Prod.snd b
      | succ i => rw [Fin.cons_succ,pullEdges,time_pull,hv,k]

lemma loop_test {a b : (sing (loops Y)).obj p}
    (h : ∀ q (f : p ⟶ q) s,
      ((loopEquiv Y p) a).eval q f s = ((loopEquiv Y p) b).eval q f s) : a = b := by
  apply (loopEquiv Y p).injective
  suffices ∀ u v : LoopSimplex (singularLevel Y) p, u.eval = v.eval → u = v from
    this _ _ (funext fun q => funext fun f => funext fun s => h q f s)
  rintro ⟨u,_,_⟩ ⟨v,_,_⟩ e
  cases e
  rfl

def peel (x : Box Y (n+1) p) : Box (loops Y) n p where
  val q f s := (loopEquiv Y q).symm (slice x f s)
  base := by
    rintro q f s ⟨j,i,h⟩
    apply loop_test (Y := Y)
    intro r g u
    rw [Equiv.apply_symm_apply]
    refine x.base r (f ≫ g) (Fin.cons u (pullEdges g s)) ⟨j.succ,i,?_⟩
    rw [Fin.cons_succ,pullEdges,h,edge_end]
  nat := by
    intro q r f g s
    apply loop_test (Y := Y)
    intro t h u
    rw [Equiv.apply_symm_apply]
    let z := (loopEquiv Y q).symm (slice x f s)
    have e : ((loopEquiv Y r) ((sing (loops Y)).map g z)).eval t h u =
        ((loopEquiv Y q) z).eval t (g ≫ h) u := by
      apply singular_ext (Y := Y)
      intro v
      change asPath (ev (A := loops Y) z ((v.map h.unop).map g.unop)) (time u v) = _
      rw [StdSimplex.map_map]
      rfl
    refine e.trans ?_
    unfold z
    rw [Equiv.apply_symm_apply]
    dsimp only [slice]
    rw [Category.assoc]
    congr 2

lemma sliced_eval (x : Box Y (n+1) p) (f : p ⟶ q) (s : Edges (n+1) q) (t : PermutationSpec.D q) :
    ev (A := Y) (x.val q f s) t =
      asPath (ev (A := loops Y) ((peel x).val q f (fun i => s i.succ)) t) (time (s 0) t) := by
  let a := fun i : Fin n => s i.succ
  have h := congrArg (fun l : LoopSimplex (singularLevel Y) q => l.eval q (𝟙 q) (s 0))
    ((loopEquiv Y q).apply_symm_apply (slice x f a))
  have e := congrArg (fun v => ev (A := Y) v t) h
  change asPath (ev (A := loops Y) ((peel x).val q f a) (t.map (𝟙 q).unop)) (time (s 0) t) =
    ev (A := Y) (x.val q (f ≫ 𝟙 q) (Fin.cons (s 0) (pullEdges (𝟙 q) a))) t at e
  have eq : (Fin.cons (s 0) (pullEdges (𝟙 q) a) : Edges (n+1) q) = s := by
    funext i
    cases i using Fin.cases <;> simp [pullEdges,a]
  rw [eq,Category.comp_id, show t.map (𝟙 q).unop = t from StdSimplex.map_id t] at e
  exact e.symm

lemma descent (x : Box Y n p) : ∃ y, Reads x y := by
  induction n generalizing Y with
  | zero =>
    refine ⟨x.val p (𝟙 p) Fin.elim0,?_⟩
    intro q f s t
    have h := x.nat (𝟙 p) f Fin.elim0
    rw [Category.id_comp,Subsingleton.elim (pullEdges f (Fin.elim0 : Edges 0 p)) s] at h
    exact congrArg (fun v => ev (A := Y) v t) h.symm
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (peel x)
    refine ⟨y,?_⟩
    intro q f s t
    rw [sliced_eval,hy]
    rfl

lemma read_unique {x : Box Y n p} {y z : (sing (iter n Y)).obj p}
    (h : Reads x y) (k : Reads x z) : y = z := by
  apply singular_ext (Y := iter n Y)
  intro t
  apply run_ext
  intro s
  obtain ⟨q,f,e,u,ht,hs⟩ := cubeCover n t s
  rw [← ht,← funext hs]
  exact (h q f e u).symm.trans (k q f e u)

lemma endpoint_time {q : Deg} (i : Fin 2) (t : PermutationSpec.D q) :
    time (endpt q i) t = 0 ∨ time (endpt q i) t = 1 := by
  rw [time_eq]
  change edgeHomeo (t.map (fun _ => i)) = 0 ∨ edgeHomeo (t.map (fun _ => i)) = 1
  rw [StdSimplex.map_const]
  fin_cases i
  · exact .inl edge_zero
  · exact .inr edge_one

def encode (A : Sp.{0}) (k : ℕ) (y : (sing (space A k)).obj p) :
    DiagonalSpec.Level (U.obj A) k p where
  ev q f s := pack (A := A.val.level (k+k))
    ⟨fun t => run _ _ (ev (A := space A k) y (t.map f.unop)) (times s t),
      continuous_run (k*3) (A.val.level (k+k))
        ((ev (A := space A k) y).comp ⟨_,show Continuous (fun t : PermutationSpec.D q =>
          t.map f.unop) by fun_prop⟩)
        (fun i => time (s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))⟩
  base := by
    rintro q f s ⟨i,j,l,h⟩
    apply singular_ext (Y := A.val.level (k+k))
    intro t
    apply run_boundary (k*3) (A.val.level (k+k)) (ev (A := space A k) y (t.map f.unop)) (times s t)
    refine ⟨finProdFinEquiv (i,j),?_⟩
    simpa only [times,Equiv.symm_apply_apply,h] using endpoint_time l t
  nat := by
    intro q r f g s
    apply singular_ext (Y := A.val.level (k+k))
    intro t
    change run (k*3) (A.val.level (k+k)) (ev (A := space A k) y ((t.map g.unop).map f.unop))
      (times s (t.map g.unop)) =
      run (k*3) (A.val.level (k+k)) (ev (A := space A k) y (t.map (f ≫ g).unop))
      (times (res g ∘ s) t)
    rw [StdSimplex.map_map]
    exact congrArg (run _ _ _) (funext fun i => (time_pull g _ t).symm)

lemma reads_encode (A : Sp.{0}) (k : ℕ) (y : (sing (space A k)).obj p) :
    Reads (flatten A k (encode A k y)) y := by
  intro q f s t
  change run (k*3) (A.val.level (k+k)) (ev (A := space A k) y (t.map f.unop))
    (times (fun i j => s (finProdFinEquiv (i,j))) t) = _
  congr 1
  funext i
  simp only [times,Prod.mk.eta,Equiv.apply_symm_apply]

lemma encode_bijective (A : Sp.{0}) (k : ℕ) (p : Deg) :
    Function.Bijective (encode (p := p) A k) := by
  constructor
  · intro x y eq
    apply read_unique (reads_encode A k x)
    rw [eq]
    exact reads_encode A k y
  · intro x
    obtain ⟨y,h⟩ := descent (flatten A k x)
    refine ⟨y,?_⟩
    apply DiagonalSpec.Level.ext
    funext q f s
    apply singular_ext (Y := A.val.level (k+k))
    intro t
    let a : Edges (k*3) q := fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have e := h q f a t
    have back : (fun (i : Fin k) (j : Fin 3) => a (finProdFinEquiv (i,j))) = s := by
      funext i j
      simp only [a,Equiv.symm_apply_apply]
    dsimp only [flatten] at e
    rw [back] at e
    exact e.symm

def levelEquiv (A : Sp.{0}) (k : ℕ) (p : Deg) :=
  Equiv.ofBijective _ (encode_bijective A k p)

lemma encode_pt (A : Sp.{0}) (k : ℕ) (p : Deg) :
    levelEquiv A k p ((singularLevel (space A k)).pt p) = pt (U.obj A) k p := by
  apply DiagonalSpec.Level.ext
  funext q f s
  apply singular_ext (Y := A.val.level (k+k))
  intro t
  exact run_point (k*3) (A.val.level (k+k)) (times s t)

lemma encode_nat (A : Sp.{0}) (k : ℕ) (p q : Deg) (f : p ⟶ q) (x : (sing (space A k)).obj p) :
    rest f (levelEquiv A k p x) = levelEquiv A k q ((sing (space A k)).map f x) := by
  apply DiagonalSpec.Level.ext
  funext r g s
  apply singular_ext (Y := A.val.level (k+k))
  intro t
  change run (k*3) (A.val.level (k+k)) (ev (A := space A k) x (t.map (f ≫ g).unop))
    (times s t) = run (k*3) (A.val.level (k+k))
      (ev (A := space A k) x ((t.map g.unop).map f.unop)) (times s t)
  rw [StdSimplex.map_map]
  rfl
end IndexGeometry.TOP05.CentralLocalization
namespace IndexGeometry.TOP05.CentralLocalization
open Opposite KTheoryFoundations.Topology PermutationRestriction
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
open scoped Simplicial
open private realizationChart realizationChart_naturality from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

section
variable {R : Sim} {r : SymRing R} {x : ClassMap R} {L : DiagonalSpec.Data R}
variable (h : Laws r x L) (k : ℕ)
include h

def labelLoop {p : Deg} (y : DiagonalSpec.Level R k p) :
    LoopSimplex (singularLevel (Realize.space (diagonalLevel R (k+1)))) p where
  eval q f s := Realize.liftSimplex (diagonalLevel R (k+1)) (advance L (rest f y) s)
  ends := by
    intro q f i
    change Realize.liftSimplex (diagonalLevel R (k+1))
      (advance L (rest f y) (endpt q i)) = _
    rw [advance,h.ends,h.right,h.actPt]
    apply singular_ext (Y := Realize.space (diagonalLevel R (k+1)))
    intro t
    exact Realize.chart_pt (diagonalLevel R (k+1)) q t
  nat := by
    intro q t g f s
    refine (Realize.lift_nat (diagonalLevel R (k+1)) g (advance L (rest f y) s)).trans ?_
    change Realize.liftSimplex (diagonalLevel R (k+1)) (rest g (advance L (rest f y) s)) = _
    rw [advance,h.actNat,h.mulNat,h.unitNat,h.restComp]
    rfl

abbrev stageSpace (R : Sim) (k : ℕ) := Realize.space (diagonalLevel R k)

def adjointLabel : (diagonalLevel R k).obj ⟶ sing (loops (stageSpace R (k+1))) where
  app p := TypeCat.ofHom fun y => unsample (labelLoop h k y)
  naturality := by
    intro p q f
    apply ConcreteCategory.hom_ext
    intro y
    apply loop_test (Y := stageSpace R (k+1))
    intro t g s
    let z := unsample (labelLoop h k y)
    change ((loopEquiv _ q) ((loopEquiv _ q).symm
      (labelLoop h k (rest f y)))).eval t g s =
      ((loopEquiv _ q) ((sing (loops (stageSpace R (k+1)))).map f z)).eval t g s
    rw [Equiv.apply_symm_apply]
    have e : ((loopEquiv (stageSpace R (k+1)) q)
        ((sing (loops (stageSpace R (k+1)))).map f z)).eval t g s =
        ((loopEquiv _ p) z).eval t (f ≫ g) s := by
      apply singular_ext (Y := stageSpace R (k+1))
      intro v
      change asPath (ev (A := loops (stageSpace R (k+1))) z
        ((v.map g.unop).map f.unop)) (time s v) = _
      rw [StdSimplex.map_map]
      rfl
    rw [e,show (loopEquiv _ p) z = labelLoop h k y from
      (loopEquiv (stageSpace R (k+1)) p).apply_symm_apply _]
    dsimp only [labelLoop]
    erw [h.restComp]

def adjointSpace : C(stageSpace R k,loops (stageSpace R (k+1))) :=
  (Realize.counitLevel (loops (stageSpace R (k+1)))).hom.comp
    (SSet.toTop.map (adjointLabel h k)).hom

lemma adjoint_eval {q : Deg} (y : (diagonalLevel R k).obj.obj q)
    (t : PermutationSpec.D q) (s : Edge q) :
    asPath (adjointSpace h k (realizationChart y t)) (time s t) =
      realizationChart (X := (diagonalLevel R (k+1)).obj) (advance L y s) t := by
  have eq : adjointSpace h k (realizationChart y t) =
      ev (A := loops (stageSpace R (k+1))) (unsample (labelLoop h k y)) t := by
    exact (congrArg (Realize.counitLevel (loops (stageSpace R (k+1))))
      (realizationChart_naturality (adjointLabel h k) y t)).trans
        (Realize.counit_chart _ _ t)
  rw [eq]
  have a := interpolate_eval (labelLoop h k y) (𝟙 q) s t
  rw [show t.map (𝟙 q).unop = t from StdSimplex.map_id t] at a
  dsimp only [labelLoop] at a
  erw [h.restId] at a
  exact a

def locComponent : (R.level k).obj ⟶ (diagonalLevel R k).obj where
  app p := TypeCat.ofHom fun y => L.loc y
  naturality := by
    intro p q f
    apply ConcreteCategory.hom_ext
    intro y
    exact (h.locNat f y).symm

def locBased : BasedMap (Realize.space (R.level k)) (stageSpace R k) where
  hom := (SSet.toTop.map (locComponent h k)).hom
  point_eq := by
    change realization.map _ (vertex _) = vertex _
    rw [vertexNaturality]
    exact congrArg (fun y => vertex (X := (diagonalLevel R k).obj) y) (h.locPt k _)

lemma loc_chart {q : Deg} (y : (R.level k).obj.obj q) (t : PermutationSpec.D q) :
    locBased h k (realizationChart y t) =
      realizationChart (X := (diagonalLevel R k).obj) (L.loc y) t :=
  realizationChart_naturality (locComponent h k) y t

lemma square_step (y : Realize.space (R.level k)) (s : I) :
    locBased h (k+1) (asPath (Realize.loopStructure R k y) s) =
      asPath (adjointSpace h k (locBased h k y)) s := by
  obtain ⟨q,a,t,e,rfl,rfl⟩ := Realize.cover R k y s
  erw [Realize.structure_eval,loc_chart,loc_chart,adjoint_eval,h.stepMap]
  rfl

lemma adjoint_base (t : I) :
    asPath (adjointSpace h k (stageSpace R k).point) t = (stageSpace R (k+1)).point := by
  have e := square_step h k (Realize.space (R.level k)).point t
  rw [Realize.loop_point,BasedMap.point_eq,BasedMap.point_eq] at e
  exact e.symm

def bonding : BasedMap (suspension (stageSpace R k)) (stageSpace R (k+1)) := by
  refine suspDesc ⟨fun p => asPath (adjointSpace h k p.2) p.1,?_⟩ ?_
  · exact (Path.continuous_uncurry_iff.mpr
      (show Continuous (fun z => asPath (adjointSpace h k z)) from
        (adjointSpace h k).continuous)).comp continuous_swap
  · rintro ⟨t,y⟩ (a|a|a)
    · exact (congrArg (asPath (adjointSpace h k y)) a).trans (Path.source _)
    · exact (congrArg (asPath (adjointSpace h k y)) a).trans (Path.target _)
    · change y = _ at a
      subst y
      exact adjoint_base h k t

open P202.Cellular JointTopology JointTopology.Homotopy in
def sequential : Seq.{0} where
  obj := {stage := stageSpace R, structureMap := bonding h}
  property := by
    intro i
    let B := SSet.toTop.obj (diagonalLevel R i).obj
    let : CWStructure B := realizationCWStructure _
    let : T2Space B := CWStructure.hausdorff
    exact ⟨C1_6.cwGenerated B,(weakHausdorff_of_t2 : WeakHausdorff.{0} B)⟩

def localization : Realize.R.obj R ⟶ sequential h := ObjectProperty.homMk {
  level := locBased h
  commute := fun k s y => square_step h k y s }
end

lemma bridge (hR : realizesLevels Realize.R.{0}) : CentralSpec.sequentialModel := by
  refine ⟨Realize.R,fun _ _ => Homeomorph.refl _,hR,by intros; rfl,?_,?_⟩
  · exact fun R k _ y t s => Realize.structure_eval R k y t s
  · intro R r x L h
    refine ⟨sequential h,localization h,fun _ => Homeomorph.refl _,by intros; rfl,?_,?_⟩
    · exact fun k _ y t s => adjoint_eval h k y t s
    · exact fun k _ y t => loc_chart h k y t

def levelIso (A : Sp.{0}) (k : ℕ) :
    sing (space A k) ≅ (diagonalLevel (U.obj A) k).obj := by
  refine NatIso.ofComponents (fun p => (levelEquiv A k p).toIso) ?_
  intro p q f
  apply ConcreteCategory.hom_ext
  intro y
  exact (encode_nat A k p q f y).symm

open SSet.modelCategoryQuillen in
lemma diagonalKan (A : Sp.{0}) (k : ℕ) (h : SSet.KanComplex (sing (space A k))) :
    SSet.KanComplex (diagonalLevel (U.obj A) k).obj :=
  HomotopicalAlgebra.isFibrant_of_fibration (levelIso A k).inv

theorem levelComparison : CentralSpec.levelComparison :=
  fun A k => ⟨PermutationModels.HornFiller.kan (space A k),levelEquiv A k,
    encode_pt A k,encode_nat A k,by intros; rfl⟩

theorem diagonalFibrant : CentralSpec.diagonalFibrant :=
  fun A k => diagonalKan A k (levelComparison A k).1

theorem sequentialModel : CentralSpec.sequentialModel := bridge Symmetric.realization

open JointGeometry.CWReplacement JointGeometry.StableModels
open private basedPiMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

def evaluateLevel (A : Sp.{0}) (k : ℕ) :
    BasedMap (stageSpace (U.obj A) k) (space A k) where
  hom := (Realize.counitLevel (space A k)).hom.comp
    (SSet.toTop.map (levelIso A k).inv).hom
  point_eq := by
    have h : (levelIso A k).inv.app (op ⦋0⦌) ((diagonalLevel (U.obj A) k).pt (op ⦋0⦌)) =
        (singularLevel (space A k)).pt (op ⦋0⦌) :=
      (levelEquiv A k _).symm_apply_eq.mpr (encode_pt A k _).symm
    change Realize.counitLevel _ (realization.map _ (vertex _)) = _
    erw [vertexNaturality,h]
    exact (Realize.counitLevel (space A k)).point_eq

lemma evaluateWeak (A : Sp.{0}) (k : ℕ) :
    P202Specs.Topology.IsWeakHomotopyEquivalence (evaluateLevel A k).hom := by
  apply P202.Topology.weakHomotopyEquivalence_comp
  · exact P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (SSet.toTop.mapIso (levelIso A k).symm))
  · exact (Cellular.singularCounit.1 (space A k).space).2

def stagePi (A : Sp.{0}) (k d : ℕ) :
    Spaces.pi (d+2) (stageSpace (U.obj A) k) ≃*
      Spaces.pi (d+k*3+2) (A.val.level (k+k)) :=
  (MulEquiv.ofBijective (piMap (evaluateLevel A k) d)
    (basedPiMap_bijective_of_weakEquivalence _ (evaluateWeak A k) (d+2))).trans
      (unloopMany (k*3) _ d)

lemma evaluate_formula (A : Sp.{0}) (k : ℕ) {p : Deg}
    (y : (diagonalLevel (U.obj A) k).obj.obj p) (t : PermutationSpec.D p) (s : Args k p) :
    run (k*3) (A.val.level (k+k))
      (evaluateLevel A k (realizationChart y t)) (times s t) =
    ev (A := A.val.level (k+k)) ((show DiagonalSpec.Level _ _ _ from y).ev p (𝟙 p) s) t := by
  obtain ⟨z,rfl⟩ := (levelEquiv A k p).surjective y
  have eq : evaluateLevel A k (realizationChart (X := (diagonalLevel (U.obj A) k).obj)
      (levelEquiv A k p z) t) = ev (A := space A k) z t := by
    refine (congrArg (Realize.counitLevel (space A k))
      (realizationChart_naturality (levelIso A k).inv _ t)).trans ?_
    change Realize.counitLevel _ (realizationChart (X := sing (space A k))
      ((levelEquiv A k p).symm (levelEquiv A k p z)) t) = _
    rw [Equiv.symm_apply_apply]
    exact Realize.counit_chart _ _ t
  erw [eq]
  change _ = run _ _ (ev (A := space A k) z (t.map (𝟙 p).unop)) (times s t)
  rw [show t.map (𝟙 p).unop = t from StdSimplex.map_id t]

end IndexGeometry.TOP05.CentralLocalization
namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
open CategoryTheory.Limits

lemma reindex (A : Sp.{0}) (k d : ℕ) (j : ℤ) (hj : j = (d+k+2 : ℕ)) :
    ∃ e : Additive (Spaces.pi (d+k*3+2) (A.val.level (k+k))) ≃+
        ↥((stablePiDiagram (restrict A).obj j).obj (k+k)), ∀ x, HEq x (e x) := by
  change ∃ e : Additive (Spaces.pi (d+k*3+2) (A.val.level (k+k))) ≃+
      Additive (Spaces.pi (excessDegree j + (k+k) + 2) (A.val.level (tailStart j + (k+k)))),
      ∀ x, HEq x (e x)
  have a : excessDegree j + (k+k) = d+k*3 := by unfold excessDegree; omega
  have b : tailStart j + (k+k) = k+k := by unfold tailStart; omega
  rw [a,b]
  exact ⟨AddEquiv.refl _,fun _ => HEq.rfl⟩

lemma computes (A : Sp.{0}) (ha : ∀ i, 0 < i →
    P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint ((restrict A).obj.structureMap i)).hom)
    (k : ℕ) (hk : 0 < k) : Computes A k (evaluateLevel A k) := by
  refine ⟨evaluateWeak A k,fun _ y t s => evaluate_formula A k y t s,?_⟩
  intro d j B
  obtain ⟨e,he⟩ := reindex A k d j rfl
  have : IsIso (colimit.ι B (k+k)) := ConnectiveK.stable_ι _ ha j (k+k) (by omega)
  let u := (asIso (colimit.ι B (k+k))).addCommGroupIsoToAddEquiv
  refine ⟨(MulEquiv.toAdditive (stagePi A k d)).trans (e.trans u),fun a => ?_⟩
  let z := Additive.ofMul (stagePi A k d (Quotient.mk' a))
  refine ⟨e z,?_,rfl⟩
  have eq : z = Additive.ofMul (Quotient.mk' (expandCube d (k*3) (A.val.level (k+k))
      (mapLoop (evaluateLevel A k) a))) :=
    congrArg Additive.ofMul (unloop_cube (k*3) d _ (mapLoop (evaluateLevel A k) a))
  exact (heq_of_eq eq.symm).trans (he z)

theorem stageGroups : CentralSpec.stageGroups :=
  fun A ha k hk => ⟨_,computes A ha k hk⟩

end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
open KTheoryFoundations.Topology Opposite
open private realizationChart realizationChart_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {k a c : ℕ} {p q : Deg} {A : Sp.{0}}

def values (s : Args k q) (u : PermutationSpec.D q) : Blocks k :=
  fun i j => time (s i j) u

lemma coverBlocks (t : PermutationSpec.D p) (z : Blocks k) :
    ∃ q : Deg, ∃ f : p ⟶ q, ∃ s : Args k q, ∃ u : PermutationSpec.D q,
      u.map f.unop = t ∧ values s u = z := by
  obtain ⟨q,f,s,u,h,e⟩ := cubeCover (k*3) t
    (fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  refine ⟨q,f,(fun i j => s (finProdFinEquiv (i,j))),u,h,?_⟩
  funext i j
  simpa only [values, Equiv.symm_apply_apply] using e (finProdFinEquiv (i,j))

lemma view_eval (y : DiagonalSpec.Level (U.obj A) k p) (f : p ⟶ q)
    (s : Args k q) (u : PermutationSpec.D q) :
    view (evaluateLevel A k) y (u.map f.unop) (values s u) =
      ev (A := A.val.level (k+k)) (y.ev q f s) u := by
  have e := evaluate_formula A k (p := q) (rest f y) u s
  have z : realizationChart (X := (diagonalLevel (U.obj A) k).obj) (rest f y) u =
      realizationChart (X := (diagonalLevel (U.obj A) k).obj) y (u.map f.unop) :=
    realizationChart_map (X := (diagonalLevel (U.obj A) k).obj) f.unop y u
  erw [z] at e
  refine e.trans ?_
  change ev (A := A.val.level (k+k)) (y.ev q (f ≫ 𝟙 q) s) u = _
  rw [Category.comp_id]

variable {m : OrthRing A} {r : SymRing (U.obj A)} {b : CubeClass A} {x : ClassMap (U.obj A)}
  {L : DiagonalSpec.Data (U.obj A)}

lemma power_eval (h : agrees m r b x) (k : ℕ) (s : Args k q) (u : PermutationSpec.D q) :
    ev (A := A.val.level k) (power r x q k s) u = ringPower m b k (values s u) := by
  induction k with
  | zero => exact h.1 q u
  | succ k ih =>
    refine (h.2.1 q k 1 _ _ u).trans ?_
    exact congrArg₂ (m.pair k 1) (ih (s ∘ Fin.castSucc)) (h.2.2 q (s (Fin.last k)) u)

lemma view_mul (h : agrees m r b x) (hl : Laws r x L)
    (y : DiagonalSpec.Level (U.obj A) a p) (z : DiagonalSpec.Level (U.obj A) c p)
    (t : PermutationSpec.D p) :
    view (evaluateLevel A (a+c)) (L.mul y z) t =
      combine m (view (evaluateLevel A a) y t) (view (evaluateLevel A c) z t) := by
  funext v
  obtain ⟨q,f,s,u,rfl,rfl⟩ := coverBlocks t v
  rw [view_eval,hl.product]
  unfold combine
  change _ = A.val.act _ (m.pair _ _
    (view (evaluateLevel A a) y _ (values (s ∘ Fin.castAdd c) u))
    (view (evaluateLevel A c) z _ (values (s ∘ Fin.natAdd a) u)))
  rw [view_eval,view_eval]
  exact congrArg (A.val.act (permutation (shuffle a a c c))) (h.2.1 q _ _ _ _ u)

lemma view_act (hl : Laws r x L) (e : E a c) (y : DiagonalSpec.Level (U.obj A) a p)
    (t : PermutationSpec.D p) :
    view (evaluateLevel A c) (L.act e y) t =
      rotatePoint e (view (evaluateLevel A a) y t) := by
  funext v
  obtain ⟨q,f,s,u,rfl,rfl⟩ := coverBlocks t v
  rw [view_eval,hl.action]
  exact congrArg (A.val.act (permutation (block e e))) (view_eval y f (s ∘ e) u).symm

lemma view_loc (h : agrees m r b x) (hl : Laws r x L) (y : ((U.obj A).level k).obj.obj p)
    (t : PermutationSpec.D p) :
    view (evaluateLevel A k) (L.loc y) t = insertPoint m b (ev (A := A.val.level k) y t) := by
  funext v
  obtain ⟨q,f,s,u,rfl,rfl⟩ := coverBlocks t v
  rw [view_eval,hl.formula,h.2.1,power_eval h]
  rfl

lemma formula_eval (h : agrees m r b x) (hl : Laws r x L) :
    CentralSpec.Formula m b L (evaluateLevel A) := by
  refine ⟨fun _ _ _ => view_mul h hl,fun _ _ => view_loc h hl,
    fun _ _ _ => view_act hl,?_⟩
  intro k p y s t
  rw [advance,view_act hl,view_mul h hl,← hl.locUnit,view_loc h hl]
  change _ = rotatePoint _ (combine _ _ (insertPoint _ b (A.val.act (circle 0 (time s t)) m.one)))
  rw [← h.1 p t]
  rfl

lemma step_eval (h : agrees m r b x) (hl : Laws r x L) (k : ℕ)
    (y : topLevel (U.obj A) k) (s : I) :
    interpret (evaluateLevel A (k+1)) (bonding hl k (suspMk _ s y)) =
      rotatePoint (finRotate (k+1)) (combine m (interpret (evaluateLevel A k) y)
        (insertPoint m b (A.val.act (circle 0 s) m.one))) := by
  obtain ⟨i,z,⟨t⟩,hz⟩ := exists_simplexMap_eq (diagonalLevel (U.obj A) k).obj y
  obtain ⟨q,f,e,u,he⟩ := PermutationRestriction.prismCover (p := op i) (t,s)
  let a := (diagonalLevel (U.obj A) k).obj.map f z
  have eq : realizationChart a u = y := (realizationChart_map f.unop z u).trans
    ((congrArg (realizationChart z) (congrArg Prod.fst he)).trans hz)
  have et : time e u = s := congrArg Prod.snd he
  rw [← eq,← et]
  have hs : bonding hl k (suspMk _ (time e u) (realizationChart a u)) =
      realizationChart (X := (diagonalLevel (U.obj A) (k+1)).obj) (advance L a e) u :=
    adjoint_eval hl k a u e
  erw [hs]
  exact (formula_eval h hl).2.2.2 k q a e u

theorem pointwise : CentralSpec.pointwise := by
  intro A
  refine ⟨evaluateLevel A,evaluateWeak A,?_⟩
  intro m r b x h L hl
  exact ⟨formula_eval h hl,fun k =>
    ⟨bonding hl k,fun _ y t s => adjoint_eval hl k y t s,step_eval h hl k⟩⟩

end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec
open CentralSpec ConnectiveSpec

set_option maxHeartbeats 1000000 in
lemma kuStagesOf (hr : CentralSpec.representatives) : CentralSpec.kuStages := by
  obtain ⟨a,v,p,r,B,models,hB,poly,prod,hm,_,pos,⟨m,rfl,one⟩,
    g,u,b,d,x,y,hg,h0,form,hx,hy⟩ := hr
  let A : Sp.{0} := ⟨diagram a,v⟩
  refine ⟨a,v,B,m,r,u,evaluateLevel A,models,hB,poly,prod,⟨g,hg,h0,b,hx.1,form⟩,?_,?_⟩
  · intro z hz
    obtain ⟨f,l,hl⟩ : ∃ (f : Rep 2) (l : ClassMap (U.obj A)), Represents r z f l := by
      rcases hz with rfl|rfl
      · exact ⟨b,x,hx⟩
      · exact ⟨d,y,hy⟩
    obtain ⟨L,hL⟩ := hl.2.2.2
    have h : agrees m r (fun t => f t) l := ⟨one,hm,hl.2.1⟩
    exact ⟨f,l,L,hl,hL,h,formula_eval h hL,fun k =>
      ⟨bonding hL k,fun _ z t s => adjoint_eval hL k z t s,step_eval h hL k⟩⟩
  · intro k hk
    have hc := computes A pos k hk
    refine ⟨hc,?_⟩
    intro n
    obtain ⟨e,_⟩ := hc.2.2 n
    obtain ⟨_,c,rangeC,_⟩ := poly
    let j := n+k+2
    refine ⟨(c j).comp e.toAddMonoidHom,(rangeC j).1.comp e.injective,?_⟩
    intro z
    rw [← (rangeC j).2 z]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨e w,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨w,rfl⟩ := e.surjective w
      exact ⟨w,rfl⟩


end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec


open BottDiagonalMap (indexedCube blockTimes expand_apply)
lemma cube_step {A : Sp.{0}} {m : OrthRing A} {b : CubeClass A} {k d : ℕ}
    {w : ∀ i, BasedMap (topLevel (U.obj A) i) (space A i)}
    (g : BasedMap (suspension (topLevel (U.obj A) k)) (topLevel (U.obj A) (k+1)))
    (h : ∀ y s, interpret (w (k+1)) (g (suspMk _ s y)) =
      rotatePoint (finRotate (k+1)) (combine m (interpret (w k) y)
        (insertPoint m b (A.val.act (circle 0 s) m.one))))
    (a : CubicalLoop (d+2) (topLevel (U.obj A) k)) (z : Fin (d+2) → I) (t : I)
    (s : Blocks (k+1)) :
    indexedCube (d := d+1) (w (k+1)) (mapLoop g (suspendLoop a))
      (blockTimes (d := d+1) (Fin.snoc z t) s) =
    rotatePoint (finRotate (k+1))
      (combine m (fun u : Blocks k => indexedCube (w k) a (blockTimes z u))
        (insertPoint m b (A.val.act (circle 0 t) m.one))) s := by
  have e : (fun u : Blocks k => indexedCube (w k) a (blockTimes z u)) = interpret (w k) (a z) := by
    funext u
    exact expand_apply d (k*3) _ (mapLoop (w k) a) z _
  rw [e,indexedCube,blockTimes,expand_apply]
  change interpret (w (k+1)) (g (suspMk _
    ((Fin.snoc z t : Fin (d+2+1) → I) (Fin.last (d+2))) (a (Fin.init (Fin.snoc z t : Fin (d+2+1) → I))))) s = _
  rw [Fin.snoc_last,Fin.init_snoc,h]
end IndexGeometry.TOP05.CentralLocalization

open IndexGeometry.TOP05.BottDiagonalMap (Cb rim Chart endTime blockRim blockTimes block_cont
  sn sn_cont block_inj sn_inj blockTimes_surjective block_rim sn_rim Split joinRim Change
  permute Perfect prodClass crossChart splitCut at_split raise_perfect indexedCube reparam
  reparam_between transport)

namespace IndexGeometry.TOP05.CentralLocalization.Transport
open CategoryTheory.Limits
open CentralSpec
variable {d n k : ℕ}

abbrev Param (d k : ℕ) := Cb (d+2) × I × Blocks (k+1)
def side (z : Param d k) : Prop := z.1 ∈ rim _ ∨ endTime z.2.1 ∨ blockRim z.2.2

def newChart (d k : ℕ) : Chart (Param d k) side (d+1+(k+1)*3+2) where
  f z := blockTimes (d := d+1) (sn z.1 z.2.1) z.2.2
  cont := (block_cont (d+1) (k+1)).comp
    ((sn_cont continuous_fst (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  bij := by
    constructor
    · rintro ⟨z,t,s⟩ ⟨z',t',s'⟩ h
      obtain ⟨e,rfl⟩ := block_inj h
      obtain ⟨rfl,rfl⟩ := sn_inj e
      rfl
    · intro v
      obtain ⟨z,s,rfl⟩ := blockTimes_surjective (d+1) (k+1) v
      cases z using Fin.snocCases with | _ w u => exact ⟨(w,u,s),rfl⟩
  edge z := by rw [block_rim,sn_rim,or_assoc]; rfl

def oldChart (c : Split (d+k*3+2) 3 n) : Chart (Param d k) side (n+1) where
  f z := sn (c.f (blockTimes z.1 (fun i : Fin k => z.2.2 i.succ),z.2.2 0)) z.2.1
  cont := by
    apply sn_cont _ (by fun_prop)
    refine c.cont.comp (Continuous.prodMk ?_ (by fun_prop))
    exact (block_cont d k).comp (show Continuous (fun z : Param d k =>
      (z.1,fun i : Fin k => z.2.2 i.succ)) by fun_prop)
  bij := by
    constructor
    · rintro ⟨z,t,s⟩ ⟨z',t',s'⟩ h
      obtain ⟨h,rfl⟩ := sn_inj h
      obtain ⟨h,b⟩ := Prod.mk.inj (c.bij.1 h)
      obtain ⟨rfl,e⟩ := block_inj h
      have eq : s = s' := by
        funext i
        cases i using Fin.cases with
        | zero => exact b
        | succ j => exact congrFun e j
      rw [eq]
    · intro v
      cases v using Fin.snocCases with | _ w t =>
      obtain ⟨⟨a,b⟩,rfl⟩ := c.bij.2 w
      obtain ⟨x,s,rfl⟩ := blockTimes_surjective d k a
      exact ⟨(x,t,Fin.cons b s),by simp⟩
  edge := by
    intro z
    have e : blockRim z.2.2 ↔ blockRim (fun i : Fin k => z.2.2 i.succ) ∨ z.2.2 0 ∈ rim 3 := by
      constructor
      · rintro ⟨i,h⟩
        cases i using Fin.cases with
        | zero => exact .inr h
        | succ i => exact .inl ⟨i,h⟩
      · rintro (⟨i,h⟩|h)
        · exact ⟨i.succ,h⟩
        · exact ⟨0,h⟩
    simp only [sn_rim,c.edge,joinRim,block_rim,side,e]
    tauto
end IndexGeometry.TOP05.CentralLocalization.Transport

namespace IndexGeometry.TOP05.CentralLocalization.Transport
open CategoryTheory.Limits
open ConvolutionSpec OrthogonalSpec PermutationSpec DiagonalSpec CentralSpec

variable {A : Sp.{0}} {l k : ℕ}

def composeChange {X Y Z : BasedSpace.{0}} (c : Change X Y) (b : Change Y Z) : Change X Z :=
  ⟨c.e.trans b.e, by simp [c.pt,b.pt]⟩

def post (A : Sp.{0}) (k : ℕ) :
    Change (A.val.level (k+k+1+1)) (A.val.level (k+1+(k+1))) :=
  composeChange (composeChange (permute A (finRotate (k+k+1+1))).symm (permute A (shuffle k k 1 1)))
    (permute A (block (finRotate (k+1)) (finRotate (k+1))))

lemma undo (A : Sp.{0}) (t : I) (y : A.val.level l) (m : OrthRing A) :
    (permute A (finRotate (l+1))).symm.e (A.val.act (circle l t) y) =
    m.pair l 1 y (A.val.act (circle 0 t) m.one) := by
  apply (permute A (finRotate (l+1))).e.injective
  rw [show (permute A (finRotate (l+1))).e ((permute A (finRotate (l+1))).symm.e
      (A.val.act (circle l t) y)) = _ from Homeomorph.apply_symm_apply _ _]
  have h := m.nat (unit l) (circle 0 t) y m.one
  rw [A.property.identity,m.rightUnit] at h
  rw [h,Diagonal.rotateStep,A.property.composition]
  rfl

lemma post_eq (m : OrthRing A) (b : CubeClass A) (F : DiagramPoint A k) (t : I) (s : Blocks (k+1)) :
    rotatePoint (finRotate (k+1)) (combine m F
      (insertPoint m b (A.val.act (circle 0 t) m.one))) s =
    (post A k).e (A.val.act (circle (k+k+1) t)
      (m.pair (k+k) 1 (F (fun i => s i.succ)) (b (s 0)))) := by
  have left : (s ∘ finRotate (k+1)) ∘ Fin.castAdd 1 = fun i : Fin k => s i.succ := by
    funext i
    exact congrArg s (finRotate_of_lt i.isLt)
  have pow : ringPower m b 1 ((s ∘ finRotate (k+1)) ∘ Fin.natAdd k) = b (s 0) := by
    change m.pair 0 1 m.one (b (s (finRotate (k+1) (Fin.last k)))) = _
    rw [finRotate_last,m.comm,m.rightUnit,
      show swapBlocks 0 1 = Equiv.refl _ by apply Equiv.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _,
      Diagonal.permId,A.property.identity]
  unfold rotatePoint combine insertPoint
  rw [left,pow]
  have h := m.assoc (k+k) 1 1 (F (fun i => s i.succ)) (b (s 0))
    (A.val.act (circle 0 t) m.one)
  rw [show finCongr (Nat.add_assoc (k+k) 1 1).symm = Equiv.refl _ by ext; rfl,
    Diagonal.permId,A.property.identity] at h
  dsimp only [post,composeChange,Homeomorph.trans_apply]
  rw [undo A t _ m,h]
  rfl
end IndexGeometry.TOP05.CentralLocalization.Transport

namespace IndexGeometry.TOP05.CentralLocalization.Transport
open CategoryTheory.Limits
open ConvolutionSpec OrthogonalSpec PermutationSpec DiagonalSpec CentralSpec ConfigurationSpec ConnectiveSpec
open KuStableProduct (B P Cut paired paired_congr stepEquiv up up_apply Positive)
set_option maxHeartbeats 800000
variable {a : Action} {v : IsSpectrum (diagram a)} {p n l : ℕ}

open CentralSpec.Periodic (Connective)

/-- This is needed *before* a Model exists. Its transition field depends
on bijectivity of the right pairing, so we start at the connective level. -/
lemma perfect_lift (K : Connective) (f : Rep 2) (w : PiK K.a K.v 2)
    (hw : Lift K.a K.v 2 f w) (sign : K.c 2 w = 1 ∨ K.c 2 w = -1) :
    ∀ l p, 0 < l → l ≤ p → Perfect K.m.toPairing f l p := by
  let a : Action := K.a
  let v := K.v
  let m := K.m.toPairing
  let c := K.c
  have hc := K.coeff
  have hp := K.product
  have pos := K.pos
  have base (i : ℕ) : Perfect m f 1 (i+1) := by
    obtain ⟨e,_,he⟩ := ConnectiveK.representative_equiv a v pos i
    obtain ⟨t,_,ht⟩ := ConnectiveK.stage_equiv a v pos (i+2)
    let M := prodClass m f 1 (crossChart i 2)
    have H (x : P (i+1) 1) : c (i+2) (t (M x)) = c i (e x) * c 2 w := by
      refine Quotient.inductionOn x fun y => ?_
      obtain ⟨h,z,hz,eq,E⟩ := hp i 2 y f _ _ (he y) hw
      have hpair : h = paired m (splitCut (crossChart i 2)) y f := by
        apply GenLoop.ext
        intro r
        obtain ⟨⟨s,q⟩,rfl⟩ := (crossChart i 2).bij.2 r
        rw [at_split]
        cases s using Fin.snocCases
        cases q using Fin.snocCases
        simp only [crossChart,sn,Fin.init_snoc,Fin.snoc_last,E,Fin.append_left,Fin.append_right]
        rfl
      subst h
      exact (congrArg (c (i+2)) ((ConnectiveK.stage_unique a v (i+2) _).unique (ht _) hz)).trans eq
    refine ⟨_,rfl,crossChart i 2,?_⟩
    change Function.Bijective M
    constructor
    · intro x y h
      apply e.injective
      apply (hc i).1
      have E := (H x).symm.trans ((congrArg (fun r => c (i+2) (t r)) h).trans (H y))
      rcases sign with h|h <;> simpa [c,h] using E
    · intro y
      have h := ((hc (i+2)).2 (c (i+2) (t y))).mp ⟨_,rfl⟩
      have mem : c (i+2) (t y) * c 2 w ∈ Set.range (c i) := by
        rw [(hc i).2]
        rcases h with hi | h
        · exact .inl (by simpa [Nat.even_add] using hi)
        · exact .inr (by rw [h,zero_mul])
      obtain ⟨x,hx⟩ := mem
      refine ⟨e.symm x,t.injective ((hc (i+2)).1 ?_)⟩
      rw [H,e.apply_symm_apply,hx]
      rcases sign with h|h <;> simp [c,h]
  intro l
  induction l with
  | zero => intro p h; omega
  | succ l ih =>
    intro p hl h
    cases p with
    | zero => omega
    | succ p =>
      by_cases h0 : l = 0
      · subst l; exact base p
      exact raise_perfect m f pos (by omega) (ih p (by omega) (by omega))
end IndexGeometry.TOP05.CentralLocalization.Transport

namespace IndexGeometry.TOP05.CentralLocalization.Transport
open CategoryTheory.Limits
open ConvolutionSpec OrthogonalSpec PermutationSpec DiagonalSpec CentralSpec ConfigurationSpec ConnectiveSpec
open KuStableProduct (B P Cut paired paired_congr stepEquiv up up_apply Positive)
set_option maxHeartbeats 800000
variable {a : Action} {v : IsSpectrum (diagram a)} {p n l : ℕ}
open SymmetricSpec

variable (m : OrthRing (⟨diagram a,v⟩ : Sp.{0})) (b : Rep 2)
  (w : ∀ i, BasedMap (topLevel (model a v) i) (space ⟨diagram a,v⟩ i))
  {k d : ℕ} (g : BasedMap (suspension (topLevel (model a v) k)) (topLevel (model a v) (k+1)))
  (h : ∀ y s, interpret (w (k+1)) (g (suspMk _ s y)) =
      rotatePoint (finRotate (k+1)) (combine m (interpret (w k) y)
        (insertPoint m (fun t => b t) (a (circle 0 s) m.one))))

include h in
lemma step_rep (c : Split (d+k*3+2) 3 n) (y : CubicalLoop (d+2) (topLevel (model a v) k)) :
    indexedCube (d := d+1) (w (k+1)) (mapLoop g (suspendLoop y)) =
    reparam ((oldChart c).between (newChart d k)) (post ⟨diagram a,v⟩ k)
      (up a v (paired m.toPairing (splitCut c) (indexedCube (w k) y) b)) := by
  apply GenLoop.ext
  intro r
  obtain ⟨⟨z,t,s⟩,rfl⟩ := (newChart d k).bij.2 r
  refine (cube_step (b := fun t => b t) (m := m) (w := w) g h y z t s).trans ?_
  refine (post_eq m (fun t => b t) _ t s).trans ?_
  refine Eq.trans ?_ (reparam_between (oldChart c) (newChart d k) _ _ (z,t,s)).symm
  apply congrArg (post ⟨diagram a,v⟩ k).e
  dsimp only [oldChart,sn]
  symm
  refine (up_apply a v (paired m.toPairing (splitCut c) (indexedCube (w k) y) b) _ t).trans ?_
  exact congrArg (a (circle (k+k+1) t)) (at_split m.toPairing b c (indexedCube (w k) y) _ _)

include h in
lemma step_bijective (pos : Positive (spectrum a v).obj)
    (E : ∀ i j, Spaces.pi (j+2) (topLevel (model a v) i) ≃* P (j+i*3+2) (i+i))
    (evE : ∀ i j (y : CubicalLoop (j+2) (topLevel (model a v) i)),
      E i j (Quotient.mk' y) = Quotient.mk' (indexedCube (w i) y))
    (perf : Perfect m.toPairing b (k+k) (d+k*3+2)) :
    Function.Bijective ((piMap g (d+1)).comp (suspendPi (topLevel (model a v) k) d)) := by
  obtain ⟨n,_,c,hc⟩ := perf
  let e := stepEquiv _ pos (k+k+1) n (by omega)
  let f := transport ((oldChart c).between (newChart d k)) (post ⟨diagram a,v⟩ k)
  let F := (piMap g (d+1)).comp (suspendPi (topLevel (model a v) k) d)
  let M := prodClass m.toPairing b (k+k) c
  have eq : (fun x => F x) = (E (k+1) (d+1)).symm ∘ f ∘ e ∘ M ∘ (E k d) := by
    funext x
    apply (E (k+1) (d+1)).injective
    refine Eq.trans ?_ ((E (k+1) (d+1)).apply_symm_apply _).symm
    refine Quotient.inductionOn x fun y => ?_
    refine (evE _ _ (mapLoop g (suspendLoop y))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => f (e (M z))) (evE k d y)).symm
    let u := paired m.toPairing (splitCut c) (indexedCube (w k) y) b
    have he : e (Quotient.mk' u) = Quotient.mk' (up a v u) :=
      congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
    exact (congrArg Quotient.mk' (step_rep m b w g h c y)).trans (congrArg f he).symm
  change Function.Bijective (fun x => F x)
  rw [eq]
  exact (E _ _).symm.bijective.comp (f.bijective.comp (e.bijective.comp (hc.comp (E k d).bijective)))
end IndexGeometry.TOP05.CentralLocalization.Transport

namespace IndexGeometry.TOP05.CentralLocalization.Transport
open CategoryTheory.Limits
open ConvolutionSpec OrthogonalSpec PermutationSpec DiagonalSpec CentralSpec ConfigurationSpec ConnectiveSpec
variable (E : Spectrum.{0})
  (bij : ∀ k d : ℕ, 0 < k → Function.Bijective
    ((piMap (E.structureMap k) (d+1)).comp (suspendPi (E.stage k) d)))

include bij in
lemma stable_step (j : ℤ) (i : ℕ) (hi : 0 < tailStart j + i) :
    IsIso ((stablePiDiagram E j).map (homOfLE (Nat.le_succ i))) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  simp only [stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
  exact bij _ (excessDegree j + i) hi

include bij in
lemma stable_ι (j : ℤ) (r : ℕ) (hr : 0 < tailStart j + r) :
    IsIso (colimit.ι (stablePiDiagram E j) r) := by
  have H : (stablePiDiagram E j).IsEventuallyConstantFrom r := by
    intro k f
    have hk := leOfHom f
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim f (𝟙 r), CategoryTheory.Functor.map_id]
      infer_instance
    | succ k hk ih =>
      let g : r ⟶ k := homOfLE hk
      let l : k ⟶ k+1 := homOfLE (Nat.le_succ k)
      have := ih g
      have : IsIso ((stablePiDiagram E j).map l) := stable_step E bij j k (by omega)
      rw [Subsingleton.elim f (g ≫ l), Functor.map_comp]
      infer_instance
  exact H.isIso_ι_of_isColimit (colimit.isColimit _)

lemma stable_coeff {a : Action} {v : IsSpectrum (diagram a)}
    {m : Mult a v} {R : Test} (poly : Polynomial a v m R)
    (Z : Seq.{0})
    (calcPi : ∀ k d : ℕ, 0 < k →
      Nonempty (Additive (Spaces.pi (d+2) (Z.obj.stage k)) ≃+ PiK a v (d+k+2 : ℕ)))
    (j : ℤ) (iso : IsIso (colimit.ι (stablePiDiagram Z.obj j) 1)) :
    ∃ c : ↥(Sequential.stableGroup Z j) →+ ℤ, Function.Injective c ∧
      ∀ z, z ∈ Set.range c ↔ Even j ∨ z = 0 := by
  let k := tailStart j + 1
  let d := excessDegree j + 1
  let n := d+k+2
  obtain ⟨_,c,hc,_⟩ := poly
  obtain ⟨e⟩ := calcPi k d (by unfold k; omega)
  let u := (asIso (colimit.ι (stablePiDiagram Z.obj j) 1)).addCommGroupIsoToAddEquiv
  let f : ↥(Sequential.stableGroup Z j) ≃+ PiK a v n := u.symm.trans e
  refine ⟨(c n).comp f.toAddMonoidHom,(hc n).1.comp f.injective,?_⟩
  intro z
  have even : Even j ↔ Even n := by
    rw [Int.even_iff,Nat.even_iff]
    unfold n d k excessDegree tailStart
    omega
  rw [even,← (hc n).2 z]
  constructor
  · rintro ⟨w,rfl⟩; exact ⟨f w,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨w,rfl⟩ := f.surjective w
    exact ⟨w,rfl⟩
end IndexGeometry.TOP05.CentralLocalization.Transport
namespace IndexGeometry.TOP05.CentralLocalization
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec
open CentralSpec ConnectiveSpec IndexGeometry.TOP05.CentralLocalization.Transport
set_option maxHeartbeats 1200000

open CentralSpec.Periodic (Connective Inversion)
open BottDiagonalMapSpec (Model)
open PermutationRestriction KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

lemma polynomial (K : Connective) : Polynomial K.a K.v K.m.toPairing K.B :=
  ⟨K.negative,K.c,K.coeff,K.sur,K.unique,
   ⟨K.g,K.beta,K.based,K.u,K.b,K.lift,K.norm,K.form⟩,K.product⟩

/-- The diagonal is built from the actual singular realization. We keep the
choice of charts on the connective side definitionally fixed as well. -/
structure Choice (K : Connective) where
  ε : ℤ
  sign : ε = 1 ∨ ε = -1
  f : Rep 2
  lift : Lift K.a K.v 2 f (ε • K.u)
  x : ClassMap K.R
  ag : agrees K.m K.r (fun t => f t) x
  D : DiagonalSpec.Data K.R
  law : Laws K.r x D
  j : K.Y ⟶ sequential law
  loc : ∀ k q (y : (K.R.level k).obj.obj q) (t : PermutationSpec.D q),
    j.hom.level k (K.e k (realizationChart y t)) =
      realizationChart (X := (diagonalLevel K.R k).obj) (D.loc y) t

variable {K : Connective}

lemma transitions (u : Choice K) (k d : ℕ) (hk : 0 < k) :
    Function.Bijective ((piMap (bonding u.law k) (d+1)).comp (suspendPi (stageSpace K.R k) d)) := by
  have sign : K.c 2 (u.ε • K.u) = 1 ∨ K.c 2 (u.ε • K.u) = -1 := by
    rw [map_zsmul,K.norm,smul_eq_mul,mul_one]
    exact u.sign
  have perf := perfect_lift K u.f _ u.lift sign
  refine step_bijective K.m u.f (evaluateLevel K.A) (bonding u.law k) (step_eval u.ag u.law k)
    K.pos (stagePi K.A) ?_ (perf (k+k) (d+k*3+2) (by omega) (by omega))
  intro i j y
  exact unloop_cube (i*3) j _ (mapLoop (evaluateLevel K.A i) y)

def Choice.M (u : Choice K) : Model where
  a := K.a
  v := K.v
  B := K.B
  assembly := K.assembly
  comparison := K.comparison
  pos := K.pos
  positiveSim := K.positiveSim
  m := K.m
  labels := K.labels
  r := K.r
  negative := K.negative
  c := K.c
  coeff := K.coeff
  sur := K.sur
  unique := K.unique
  g := K.g
  beta := K.beta
  based := K.based
  u := K.u
  b := K.b
  lift := K.lift
  norm := K.norm
  form := K.form
  product := K.product
  ε := u.ε
  sign := u.sign
  f := u.f
  signed := u.lift
  x := u.x
  L := u.D
  laws := u.law
  agree := u.ag
  w := evaluateLevel K.A
  formula := formula_eval u.ag u.law
  computes := computes K.A K.pos
  F := K.F
  realizes := K.realizes
  e := K.e
  ept := K.ept
  estep := K.estep
  Z := sequential u.law
  j := u.j
  chart := fun _ => Homeomorph.refl _
  pt := by intros; rfl
  step := fun k _ y t s => adjoint_eval u.law k y t s
  loc := u.loc
  transitions := transitions u
  inclusions := Transport.stable_ι _ (transitions u)
  ranges := by
    intro j
    refine stable_coeff (polynomial K) (sequential u.law) ?_ j
      (Transport.stable_ι _ (transitions u) j 1 (by omega))
    intro k d hk
    obtain ⟨e,_⟩ := (computes K.A K.pos k hk).2.2 d
    exact ⟨e⟩

lemma choices : ∃ (K : Connective) (u v : Choice K),
    u.ε = 1 ∧ u.f = K.b ∧ v.ε = -1 := by
  obtain ⟨B,hB⟩ := ConnectiveK.comparison
  obtain ⟨t,ht⟩ := Products.ring.{0}
  have hm : AssemblySpec.Models Configuration.act := fun _ _ => Configuration.act_formula
  have hp : ∀ i j x y, atLabel (ConnectiveK.Pair.pair i j x y) = productAt x y :=
    fun _ _ => Configuration.mul_formula
  have he := KuRelativeTensor.external Configuration.act Configuration.valid ConnectiveK.Pair hm hp
    Assembly.ku_positive B t hB ht
  obtain ⟨neg,c,hc,sur,uniq,⟨g,hg,h0,u,b,hb,hu,form⟩,prod⟩ := ConnectiveK.polynomial hB ht he
  let K : Connective := ⟨Configuration.act, Configuration.valid, Symmetric.kuRing, ringKu, B,
    hm,hB,⟨t,ht,he⟩,hp,
    Symmetric.positiveSingular _ (PermutationModels.singularKan _) Assembly.ku_positive,
    Assembly.ku_positive,neg,c,hc,sur,uniq,g,hg,h0,u,b,hb,hu,form,prod,
    Realize.R,Symmetric.realization,fun _ => Homeomorph.refl _,by intros; rfl,
    fun k _ y t s => Realize.structure_eval _ k y t s⟩
  obtain ⟨d,hd⟩ := sur 2 (-u)
  let make (ε : ℤ) (sign : ε = 1 ∨ ε = -1) (f : Rep 2)
      (hf : Lift K.a K.v 2 f (ε • K.u)) : Choice K :=
    let h := Diagonal.laws ringKu (sampleCube f)
    ⟨ε,sign,f,hf,sampleCube f,⟨by intros; rfl,by intros; rfl,by intros; rfl⟩,
      _,h,localization h,fun k _ y t => loc_chart h k y t⟩
  exact ⟨K,make 1 (.inl rfl) b (by rw [one_smul]; exact hb),
    make (-1) (.inr rfl) d (by rw [neg_one_smul]; exact hd),rfl,rfl,rfl⟩

lemma Choice.represents (u : Choice K) : Represents K.r (u.ε • K.u) u.f u.x :=
  ⟨u.lift,u.ag.2.2,fun q n s z => K.r.comm q 1 n _ z,u.D,u.law⟩

theorem representatives : CentralSpec.representatives := by
  obtain ⟨K,u,v,hp,hb,hn⟩ := choices
  refine ⟨K.a,K.v,K.m.toPairing,K.r,K.B,K.assembly,K.comparison,polynomial K,K.labels,
    u.ag.2.1,K.positiveSim,K.pos,⟨K.m,rfl,u.ag.1⟩,
    K.g,K.u,u.f,v.f,u.x,v.x,K.beta,K.based,?_,?_,?_⟩
  · rw [hb]
    exact K.form
  · simpa only [hp,one_smul] using u.represents
  · simpa only [hn,neg_one_smul] using v.represents

theorem kuStages : CentralSpec.kuStages := kuStagesOf representatives

theorem stableDiagonal : CentralSpec.stableDiagonal := by
  obtain ⟨K,u,v,hp,hb,hn⟩ := choices
  have hd : Lift K.a K.v 2 v.f (-K.u) := by simpa [hn] using v.lift
  refine ⟨K.a,K.v,K.B,K.m,K.r,K.u,K.g,K.b,v.f,K.assembly,K.comparison,polynomial K,K.labels,
    K.beta,K.based,K.form,K.lift,hd,?_⟩
  intro f hf
  obtain ⟨c,rfl⟩ : ∃ c : Choice K, f = c.f := by
    rcases hf with h|h
    · exact ⟨u,h.trans hb.symm⟩
    · exact ⟨v,h⟩
  exact ⟨c.x,c.D,c.ag,c.law,c.M.Z,c.M.chart,c.M.pt,c.M.step,c.M.transitions,c.M.inclusions,c.M.ranges⟩
end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open Opposite KTheoryFoundations.Topology PermutationRestriction
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
open private realizationChart realizationChart_naturality realizationChart_map from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {R : Sim} {r : SymRing R} {x : ClassMap R} {L : DiagonalSpec.Data R}
variable (h : Laws r x L) {k : ℕ}
include h

def actSimplex (e : E k k) : (diagonalLevel R k).obj ⟶ (diagonalLevel R k).obj where
  app p := TypeCat.ofHom fun y => L.act e y
  naturality := by
    intro p q f
    apply ConcreteCategory.hom_ext
    intro y
    exact (h.actNat f e y).symm

def actBased (e : E k k) : BasedMap (stageSpace R k) (stageSpace R k) where
  hom := (SSet.toTop.map (actSimplex h e)).hom
  point_eq := by
    change realization.map _ (vertex _) = vertex _
    rw [vertexNaturality]
    exact congrArg (fun y => vertex (X := (diagonalLevel R k).obj) y) (h.actPt e)

lemma act_chart (e : E k k) {q : Deg} (y : (diagonalLevel R k).obj.obj q) (t : PermutationSpec.D q) :
    actBased h e (realizationChart y t) =
      realizationChart (X := (diagonalLevel R k).obj) (L.act e y) t :=
  realizationChart_naturality (actSimplex h e) y t

lemma act_cancel (e : E k k) (z : stageSpace R k) : actBased h e.symm (actBased h e z) = z := by
  obtain ⟨i,y,⟨t⟩,hz⟩ := exists_simplexMap_eq (diagonalLevel R k).obj z
  change realizationChart y t = z at hz
  erw [← hz,act_chart,act_chart,h.comp,Equiv.self_trans_symm,h.id]

def appendMap (k : ℕ) := (actBased h (finRotate (k+1)).symm).comp (bonding h k)

lemma append_chart {q : Deg} (y : (diagonalLevel R k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q) :
    appendMap h k (suspMk _ (time s t) (realizationChart y t)) =
      realizationChart (X := (diagonalLevel R (k+1)).obj) (L.mul y (L.unit q s)) t := by
  change actBased h _ (asPath (adjointSpace h k (realizationChart y t)) (time s t)) = _
  erw [adjoint_eval,act_chart,advance,h.comp,Equiv.self_trans_symm,h.id]

omit h in
lemma cycle_eq (k : ℕ) :
    (block (finRotate (k+1)) (Equiv.refl (Fin 1))) =
    (block (Equiv.refl (Fin k)) (swapBlocks 1 1)).trans (finRotate (k+1+1)) := by
  apply Equiv.ext; intro i
  cases i using Fin.lastCases with
  | last =>
    change block (finRotate (k+1)) (Equiv.refl (Fin 1)) (Fin.natAdd (k+1) (0 : Fin 1)) =
      finRotate (k+1+1) (block (Equiv.refl (Fin k)) (swapBlocks 1 1) (Fin.natAdd k (Fin.natAdd 1 (0 : Fin 1))))
    rw [Diagonal.br,Diagonal.br,Diagonal.sr,finRotate_of_lt (by simp)]
    rfl
  | cast i =>
    cases i using Fin.lastCases with
    | last =>
      change block (finRotate (k+1)) (Equiv.refl (Fin 1)) (Fin.castAdd 1 (Fin.last k)) =
        finRotate (k+1+1) (block (Equiv.refl (Fin k)) (swapBlocks 1 1) (Fin.natAdd k (Fin.castAdd 1 (0 : Fin 1))))
      rw [Diagonal.bl,finRotate_last,Diagonal.br,Diagonal.sl]
      exact (finRotate_last (n := k+1)).symm
    | cast i =>
      change block (finRotate (k+1)) (Equiv.refl (Fin 1)) (Fin.castAdd 1 i.castSucc) =
        finRotate (k+1+1) (block (Equiv.refl (Fin k)) (swapBlocks 1 1) (Fin.castAdd 2 i))
      erw [Diagonal.bl,finRotate_of_lt i.isLt,Diagonal.bl,finRotate_of_lt (show i.val < k+1 by omega)]
      rfl

lemma step_append {q : Deg} (y : DiagonalSpec.Level R k q) (s t : Edge q) :
    L.mul (advance L y s) (L.unit q t) = advance L (L.mul y (L.unit q t)) s := by
  unfold advance
  have eq := h.equiv (finRotate (k+1)) (Equiv.refl (Fin 1)) (L.mul y (L.unit q s)) (L.unit q t)
  rw [h.id] at eq
  rw [eq,h.assoc,h.assoc,show finCongr (Nat.add_assoc k 1 1).symm = Equiv.refl _ by ext; rfl,
    h.id,h.id,h.switch (L.unit q t) (L.unit q s)]
  have aux := h.equiv (Equiv.refl (Fin k)) (swapBlocks 1 1) y (L.mul (L.unit q s) (L.unit q t))
  rw [h.id] at aux
  rw [aux,h.comp,cycle_eq]

lemma shift_square (z : stageSpace R k) (s t : I) :
    appendMap h (k+1) (suspMk _ t (bonding h k (suspMk _ s z))) =
    bonding h (k+1) (suspMk _ s (appendMap h k (suspMk _ t z))) := by
  obtain ⟨i,y,⟨w⟩,hz⟩ := exists_simplexMap_eq (diagonalLevel R k).obj z
  obtain ⟨q,f,e,u,he,ht⟩ := cubeCover 2 (p := op i) w ![s,t]
  let a := (diagonalLevel R k).obj.map f y
  have eq : realizationChart a u = z := (realizationChart_map f.unop y u).trans
    ((congrArg (realizationChart y) he).trans hz)
  have hs : time (e 0) u = s := ht 0
  have ht' : time (e 1) u = t := ht 1
  rw [← eq,← hs,← ht']
  have H {n : ℕ} (z : (diagonalLevel R n).obj.obj q) :
      bonding h n (suspMk _ (time (e 0) u) (realizationChart z u)) =
      realizationChart (X := (diagonalLevel R (n+1)).obj) (advance L z (e 0)) u :=
    adjoint_eval h n z u _
  erw [H,append_chart,append_chart,H,step_append h]

omit h in
def loopBond {X Y : BasedSpace.{0}} (f : BasedMap (suspension X) Y) :
    BasedMap (suspension (loops X)) (loops Y) := by
  let F (z : I × loops X) : Path Y.point Y.point := {
    toFun := fun t => f (suspMk X z.1 (asPath z.2 t))
    continuous_toFun := f.hom.continuous.comp ((continuous_suspMk X).comp
      (continuous_const.prodMk (asPath z.2).continuous))
    source' := by simp [BasedMap.point_eq]
    target' := by simp [BasedMap.point_eq] }
  have c : Continuous F := by
    apply Path.continuous_uncurry_iff.mp
    exact f.hom.continuous.comp ((continuous_suspMk X).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((show Continuous (fun p : Path X.point X.point × I => p.1 p.2) from continuous_eval).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  refine suspDesc ⟨F,c⟩ ?_
  rintro ⟨s,z⟩ H
  apply loop_ext
  intro t
  refine (congrArg f (suspMk_eq_point (X := X) (x := asPath z t) (t := s) ?_)).trans f.point_eq
  rcases H with a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (congrArg (fun w : loops X => asPath w t) a))

omit h in
def omegaShift (Z : Spectrum.{0}) : Spectrum.{0} where
  stage k := loops (Z.stage (k+1))
  structureMap k := loopBond (Z.structureMap (k+1))

def lambdaMap : (sequential h).obj ⟶ omegaShift (sequential h).obj where
  level k := adjoint (appendMap h k)
  commute _ s y := loop_ext fun t => shift_square h y s t

def undoRotate (e : E k k) (d : ℕ) :
    Spaces.pi (d+2) (stageSpace R k) ≃ Spaces.pi (d+2) (stageSpace R k) where
  toFun := piMap (actBased h e) d
  invFun := piMap (actBased h e.symm) d
  left_inv z := Quotient.inductionOn z fun _ =>
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => act_cancel h e _)
  right_inv z := Quotient.inductionOn z fun _ =>
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => act_cancel h e.symm _)

lemma lambda_bij (d : ℕ)
    (bij : Function.Bijective ((piMap (bonding h k) (d+1)).comp (suspendPi (stageSpace R k) d))) :
    Function.Bijective (piMap ((lambdaMap h).level k) d) := by
  let u := unloop (stageSpace R (k+1)) d
  let v := undoRotate h (finRotate (k+1)).symm (d+1)
  let f := (piMap (bonding h k) (d+1)).comp (suspendPi (stageSpace R k) d)
  have eq : (fun z => piMap ((lambdaMap h).level k) d z) = u.symm ∘ v ∘ f := by
    funext z
    apply u.injective
    refine Eq.trans ?_ (u.apply_symm_apply _).symm
    refine Quotient.inductionOn z fun _ => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  change Function.Bijective (fun z => piMap ((lambdaMap h).level k) d z)
  rw [eq]
  exact u.symm.bijective.comp (v.bijective.comp bij)

end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open CategoryTheory.Limits OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec
open JointGeometry.StableExcision.Specs
open CentralSpec.Periodic (S T π GroupAt StageCube Connective Inversion)
open BottDiagonalProductSpec (cls)
open private at_tail from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {R : Sim} {r : SymRing R} {x : ClassMap R} {D : DiagonalSpec.Data R}
variable (h : Laws r x D)

/-- The symmetric shift leaves the last coordinate free, so the bond
in the shifted spectrum still inserts its coordinate at the front. -/
def shiftMap : S.obj (sequential h) ⟶ T.obj (sequential h) :=
  ObjectProperty.homMk {
    level := appendMap h
    commute := fun _ s z => Quot.inductionOn z fun p => shift_square h p.2 s p.1 }

def TailBijective (Z : OrthogonalSpec.Seq.{0}) : Prop :=
  ∀ k d : ℕ, 0 < k → Function.Bijective
    ((piMap (Z.obj.structureMap k) (d+1)).comp (suspendPi (Z.obj.stage k) d))

lemma stageEquiv (Z : Seq.{0}) (bij : TailBijective Z) (d : ℤ)
    {k n : ℕ} (hd : d + k = n + (2 : ℤ)) (hk : 0 < k) :
    ∃ e : Spaces.pi (n+2) (Z.obj.stage k) ≃ GroupAt Z d, ∀ x : StageCube Z k n,
      e (Quotient.mk' x) = cls Z d hd x := by
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨k-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  have hi := Transport.stable_ι Z.obj bij d i hk
  let e := (asIso (colimit.ι (stablePiDiagram Z.obj d) i)).addCommGroupIsoToAddEquiv
  exact ⟨e.toEquiv,fun x => (at_tail Z d i x).symm⟩

/-- On homotopy the external suspension places its time first. Moving it
to the end gives the ordinary transition, up to the inverse level action.
Both changes are invertible. -/
lemma shiftAt (bij : TailBijective (sequential h)) (k n : ℕ) (hk : 0 < k) :
    ∃ e : Spaces.pi (n+2) (stageSpace R k) ≃ Spaces.pi (n+1+2) (stageSpace R (k+1)),
      ∀ a : CubicalLoop (n+2) (stageSpace R k), e (Quotient.mk' a) =
        Quotient.mk' (mapLoop (appendMap h k) (suspendFirstLoop a)) := by
  let u := Equiv.ofBijective _ (lambda_bij h (k := k) n (bij k n hk))
  let v := u.trans (unloop (stageSpace R (k+1)) n).toEquiv
  let rotation := finRotate (n+2+1)
  let w : Equiv.Perm (Spaces.pi (n+1+2) (stageSpace R (k+1))) :=
    if rotation.sign = 1 then Equiv.refl _ else Equiv.inv _
  refine ⟨v.trans w,?_⟩
  intro a
  let b := mapLoop (appendMap h k) (suspendLoop a)
  let c := mapLoop (appendMap h k) (suspendFirstLoop a)
  have he (t : Fin (n+2+1) → I) : c t = b (t ∘ rotation) := by
    have ini : Fin.init (t ∘ rotation) = Fin.tail t := by
      funext i
      exact congrArg t (finRotate_of_lt i.isLt)
    change appendMap h k (suspMk _ (t 0) (a (Fin.tail t))) =
      appendMap h k (suspMk _ (t (rotation (Fin.last _))) (a (Fin.init (t ∘ rotation))))
    rw [ini,show rotation (Fin.last (n+2)) = 0 from finRotate_last]
  have ho := KuCubeSigns.orientation _ _ rotation b c he
  have hv : v (Quotient.mk' a) = Quotient.mk' b :=
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  change w (v (Quotient.mk' a)) = Quotient.mk' c
  rw [hv]
  unfold w
  split
  · rename_i hh; rw [ite_eq_left hh] at ho; exact ho.symm
  · rename_i hh; rw [ite_eq_right hh] at ho; exact ho.symm

lemma shiftIso (bij : TailBijective (sequential h)) (j : ℤ) : IsIso ((π j).map (shiftMap h)) := by
  obtain ⟨d,rfl⟩ : ∃ d, j = d + 1 := ⟨j-1,by omega⟩
  let Z := sequential h
  have bt : TailBijective (T.obj Z) := fun k n _ => bij (k+1) n (by omega)
  let k := tailStart d + 1
  let n := excessDegree d + 1
  have hk : 0 < k := Nat.succ_pos _
  have hd : d + k = n + (2 : ℤ) := by unfold k n tailStart excessDegree; omega
  obtain ⟨u,hu⟩ := stageEquiv Z bij d hd hk
  obtain ⟨v,hv⟩ := stageEquiv (T.obj Z) bt (d+1) (k := k) (n := n+1) (by omega) hk
  obtain ⟨w,hw⟩ := shiftAt h bij k n hk
  obtain ⟨s,hs⟩ := BottDiagonalCocone.suspension_data JointGeometry.StableExact.homotopyCofiberExact.1
  let f := (s d).hom.app Z ≫ (π (d+1)).map (shiftMap h)
  have eq : (fun z => f z) = (u.symm.trans (w.trans v) : GroupAt Z d ≃ _) := by
    funext z
    obtain ⟨a,rfl⟩ := u.surjective z
    induction a using Quotient.inductionOn with
    | _ a =>
      change (π (d+1)).map (shiftMap h) ((s d).hom.app Z (u (Quotient.mk' a))) =
        v (w (u.symm (u (Quotient.mk' a))))
      rw [u.symm_apply_apply,hw,hu,hs,BottDiagonalProduct.cls_natural,hv]
      rfl
  have hi : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr (by
    change Function.Bijective (fun z => f z)
    rw [eq]
    exact Equiv.bijective _)
  exact IsIso.of_isIso_comp_left ((s d).hom.app Z) _

end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open CategoryTheory.Limits OrthogonalSpec TriangleSpec
open CentralSpec.Periodic (Connective Inversion Period Laurent Geometry Semistable coeff)
open BottDiagonalMapSpec BottDiagonalProductSpec BottDiagonalCoconeSpec
open TelescopeSpec (Tel step next)
open BottDiagonalCocone (coord)
open private at_tail from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma canonical : CentralSpec.Periodic.Canonical cls := fun X d i x => at_tail X d i x

def period (s : Shifts) (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d) : Period :=
  ⟨Q,e,s.A,s.R,s.α,s.β,s.desusp,power s.R.functor,rfl,fun _ => rfl⟩

variable {K : Connective}

def inversion (u : Choice K) (c : Coordinates u.M) (m : Product u.M) : Inversion K :=
  ⟨u.f,u.x,u.D,u.M.w,u.M.Z,u.j,u.M.chart,u.M.pt,c,m⟩

lemma laurent (u : Choice K) (c : Coordinates u.M) (m : Product u.M)
    (hm : MapCalculation u.M) (hc : Normalized u.M c) (hr : Fractions u.M c)
    (hi : Induced u.M m) (hl : Laws u.M c m) :
    Laurent (inversion u c m) cls u.ε := by
  have hs : Semistable (inversion u c m) := by
    refine ⟨diagonalFibrant K.A,shiftMap u.law,?_,shiftIso u.law (transitions u)⟩
    exact fun _ _ y t s => append_chart u.law y t s
  have hg : Geometry (inversion u c m) u.ε :=
    ⟨u.represents,
      u.law,u.ag,u.M.formula,u.M.computes,u.M.step,u.loc,hs⟩
  obtain ⟨_,_,_,neg,pos⟩ := hm
  exact ⟨hg,⟨neg,fun n => (pos n).1,hc.2⟩,hi,hr,hc.1,hl⟩

variable [Preadditive C]
variable {s : Shifts} {Q : PiFamily} {e : ∀ d, L ⋙ Q d ≅ P d}
  {y : CubeAt K.Y 2 2} {f : S4.obj K.Y ⟶ T2.obj K.Y} {u v : Choice K}

/-- Keep the actual strict multiplication, its signed isomorphism and the
coefficient computation together throughout the comparison. -/
structure Solution (u : Choice K) (s : Shifts) (Q : PiFamily) (e : ∀ d, L ⋙ Q d ≅ P d)
    (y : CubeAt K.Y 2 2) (f : S4.obj K.Y ⟶ T2.obj K.Y) where
  g : S4.obj u.M.Z ⟶ T2.obj u.M.Z
  c : Coordinates u.M
  m : Product u.M
  b : L.obj u.M.Z ≅ s.R.functor.obj (L.obj u.M.Z)
  zact : ZAction u.M y g
  square : f ≫ T2.map u.j = S4.map u.j ≫ g
  norm : Normalized u.M c
  fractions : Fractions u.M c
  induced : Induced u.M m
  laws : Laws u.M c m
  signed : b.hom = u.ε • action s g
  data : Data u.M s Q e c (u.ε • action s f) b

namespace Solution
variable (p : Solution u s Q e y f)

abbrev out := inversion u p.c p.m
abbrev seq := diagram s.R.functor (u.ε • action s f)
abbrev maps := family s.R.functor (u.ε • action s f) (L.map u.j) p.b

def Compares : Prop :=
  ∀ c, Tel (seq (u := u) (s := s) (f := f)) c →
    ∃ l : c.pt ≅ L.obj u.M.Z, ∀ i, c.ι.app i ≫ l.hom = p.maps i

lemma actionFormula (hy : Positive u.M y) :
    CentralSpec.Periodic.PeriodicAction (period s Q e) p.out cls u.ε y
      (action s f) p.b (inversePower s.R.functor p.b) := by
  let z := (P 2).map u.j (u.ε • cls K.Y 2 (by decide) y)
  have hu : p.c 2 z = u.ε := by
    have h := BottDiagonalCocone.positive_coeff p.norm hy
    rw [← BottDiagonalProduct.cls_natural] at h
    change p.c 2 (((P 2).map u.j).hom (u.ε • cls K.Y 2 (by decide) y)) = u.ε
    rw [map_zsmul,map_zsmul,smul_eq_mul]
    exact (congrArg (u.ε * ·) h).trans (mul_one _)
  obtain ⟨sq,_,ht,_⟩ := p.data
  choose t ht using ht
  refine ⟨hu,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,_,one,w,v,h1,hw,hv,_,hwv,hvw,hbij⟩ := p.laws
    have eq : z = w := (p.norm.1 2).1 (hu.trans hw.symm)
    subst w
    exact ⟨one,v,h1,hv,hwv,hvw,hbij⟩
  · intro d
    refine ⟨t d,ht d,?_,?_⟩
    · intro x
      apply (p.norm.1 (d+2)).1
      refine (ht d x).trans ?_
      change u.ε * p.c d ((e d).hom.app u.M.Z x) =
        p.c (d+2) (p.m d 2 ((e d).hom.app u.M.Z x) z)
      rw [p.laws.1,hu,mul_comm]
    · intro x
      refine Eq.trans ?_ (ht d ((Q d).map (L.map u.j) x))
      apply congrArg (coord e p.c (d+2))
      have nat : (t d).hom.app _ ((Q d).map (s.R.functor.map (L.map u.j))
          ((Q d).map (u.ε • action s f) x)) =
          (Q (d+2)).map (L.map u.j) ((t d).hom.app _ ((Q d).map (u.ε • action s f) x)) :=
        ConcreteCategory.congr_hom ((t d).hom.naturality (L.map u.j)) _
      refine nat.symm.trans ?_
      apply congrArg ((t d).hom.app _)
      exact ConcreteCategory.congr_hom (by erw [← Functor.map_comp,← Functor.map_comp,sq]; rfl :
        (Q d).map (u.ε • action s f) ≫ (Q d).map (s.R.functor.map (L.map u.j)) =
        (Q d).map (L.map u.j) ≫ (Q d).map p.b.hom) x
  · intro d i
    obtain ⟨l,hl⟩ := BottDiagonalCocone.coefficients t p.b (coord e p.c) u.ε u.sign ht d i
    refine ⟨l,hl,?_⟩
    intro x
    change coord e p.c d ((Q d).map ((power s.R.functor i).map (L.map u.j) ≫
      inversePower s.R.functor p.b i) x) = _
    erw [Functor.map_comp,ConcreteCategory.comp_apply,hl]
    exact congrArg (fun z => u.ε^i * coord e p.c (d+2*i) z)
      (ConcreteCategory.congr_hom (l.hom.naturality (L.map u.j)) x)

lemma comparison (hy : Positive u.M y) (hp : p.Compares) :
    CentralSpec.Periodic.Comparison (period s Q e) p.out cls u.ε y f (action s f)
      (seq (u := u) (s := s) (f := f)) p.maps := by
  obtain ⟨h,hw,_,hn⟩ := p.data
  refine ⟨p.g,action s p.g,p.b,inversePower s.R.functor p.b,p.zact,p.square,
    s.A.functor.map_preimage _,p.signed,h,p.actionFormula hy,HEq.rfl,fun _ => HEq.rfl,fun _ => rfl,
    fun i => heq_of_eq (BottDiagonalCocone.step_eq (u.ε • action s f) i),
    fun _ => HEq.rfl,hw,?_,Telescope.existence _,hp⟩
  intro d
  obtain ⟨a,ha,_,_,form⟩ := hn d
  exact ⟨a,ha,form⟩

/-- The numerator description supplies a representative at some stage
for every stable class, even when the connective term in that degree vanishes. -/
lemma covers (d : ℤ) (z : (Q d).obj (L.obj u.M.Z)) :
    ∃ i, ∃ x : (Q d).obj ((seq (u := u) (s := s) (f := f)).obj i),
      (Q d).map (p.maps i) x = z := by
  obtain ⟨a,ha,hc,hr,form⟩ := p.data.2.2.2 d
  obtain ⟨_,_,_,cover,_⟩ := CentralLocalization.fractions u.ε u.sign
  obtain ⟨k,n,hn,hz⟩ := (cover d (coord e p.c d z)).mpr ((hr _).mp ⟨z,rfl⟩)
  let i : Idx := ⟨k⟩
  obtain ⟨x,hx⟩ := ((ha i).2 n).mpr hn
  refine ⟨i,x,hc ?_⟩
  exact (form i x).trans ((congrArg (u.ε ^ k * ·) hx).trans hz)

end Solution
end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open CategoryTheory.Limits OrthogonalSpec TriangleSpec
open CentralSpec.Periodic (Connective Inversion Period Laurent Geometry Semistable coeff)
open BottDiagonalMapSpec BottDiagonalProductSpec BottDiagonalCoconeSpec
open TelescopeSpec (Tel step next)
open BottDiagonalCocone (coord SC Suspends four forwardIso)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section
variable {Q : PiFamily} {R : C ⥤ C}

/-- Use a single sequence of natural shift identifications, simultaneously
for both targets. This prevents a sign choice in the identification itself. -/
lemma raisePowers (t : ∀ d, R ⋙ Q d ≅ Q (d+2)) (d : ℤ) (i : ℕ) :
    ∃ k, ∃ l : power R i ⋙ Q d ≅ Q k,
    ∀ (Z : C) (b : Z ≅ R.obj Z) (z : ∀ j, (Q j).obj Z →+ ℤ) (ε : ℤ),
      (∀ j x, z j ((Q j).map b.inv x) = ε * z (j+2) ((t j).hom.app Z x)) →
      ∀ x, z d ((Q d).map (inversePower R b i) x) = ε^i * z k (l.hom.app Z x) := by
  induction i with
  | zero =>
    refine ⟨d,Iso.refl _,?_⟩
    intro Z b z ε hb x
    erw [inversePower,CategoryTheory.Functor.map_id,pow_zero,one_mul]
    rfl
  | succ i ih =>
    obtain ⟨k,l,hl⟩ := ih
    refine ⟨k+2,Functor.isoWhiskerLeft R l ≪≫ t k,?_⟩
    intro Z b z ε hb x
    have hn : l.hom.app Z ((Q d).map ((power R i).map b.inv) x) =
        (Q k).map b.inv (l.hom.app (R.obj Z) x) :=
      ConcreteCategory.congr_hom (l.hom.naturality b.inv) x
    erw [inversePower,Functor.map_comp,ConcreteCategory.comp_apply,hl Z b z ε hb,hn,hb,pow_succ,mul_assoc]
    rfl

lemma lower {Z : C} {b : Z ≅ R.obj Z} {z : ∀ j, (Q j).obj Z →+ ℤ}
    {ε : ℤ} (sign : ε = 1 ∨ ε = -1) {d : ℤ} {t : R ⋙ Q d ≅ Q (d+2)}
    (h : ∀ x, z (d+2) (t.hom.app Z ((Q d).map b.hom x)) = ε * z d x)
    (x : (Q d).obj (R.obj Z)) :
    z d ((Q d).map b.inv x) = ε * z (d+2) (t.hom.app Z x) := by
  have l := h ((Q d).map b.inv x)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,b.inv_hom_id,
      CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at l
  rw [l,← mul_assoc,show ε * ε = 1 by rcases sign with rfl|rfl <;> decide,one_mul]

end

variable {K : Connective} [Preadditive C]
variable {s : Shifts} {Q : PiFamily} {e : ∀ d, L ⋙ Q d ≅ P d}
  {y : CubeAt K.Y 2 2} {f : S4.obj K.Y ⟶ T2.obj K.Y} {u v : Choice K}

namespace Solution
variable (p : Solution u s Q e y f) (n : Solution v s Q e y f)

lemma inverseCoord (hy : Positive u.M y) {a : SC} (ha : Suspends a)
    (d : ℤ) (t : s.R.functor ⋙ Q d ≅ Q (d+2))
    (ht : ∀ (X : Seq.{0}) (g : S4.obj X ⟶ T2.obj X),
      (Q d).map (action s g) ≫ t.hom.app (L.obj X) ≫ (e _).hom.app X =
        (e d).hom.app X ≫ (four a d).hom.app X ≫ (P (d+4)).map g ≫ (forwardIso d).hom.app X)
    (x : (Q d).obj (s.R.functor.obj (L.obj u.M.Z))) :
    coord e p.c d ((Q d).map p.b.inv x) =
      u.ε * coord e p.c (d+2) (t.hom.app _ x) := by
  apply lower (z := coord e p.c) u.sign (t := t) (b := p.b) _ x
  intro z
  have add := BottDiagonalCocone.qadd Q e d
  have eq : coord e p.c (d+2) (t.hom.app _ ((Q d).map (action s p.g) z)) =
      coord e p.c d z :=
    (congrArg (p.c (d+2)) (ConcreteCategory.congr_hom (ht u.M.Z p.g) z)).trans
      (BottDiagonalCocone.acts ha p.norm p.induced p.laws hy p.zact d ((e d).hom.app u.M.Z z))
  rw [p.signed,Functor.map_zsmul]
  change coord e p.c (d+2) ((t.hom.app _).hom (u.ε • ((Q d).map (action s p.g) z))) = _
  rw [map_zsmul,map_zsmul,smul_eq_mul]
  exact congrArg (u.ε * ·) eq

lemma sameNumerator (d : ℤ) (x : (Q d).obj (L.obj K.Y)) :
    coord e n.c d ((Q d).map (L.map v.j) x) = coord e p.c d ((Q d).map (L.map u.j) x) := by
  have nat (w : Choice K) : (e d).hom.app w.M.Z ((Q d).map (L.map w.j) x) =
      (P d).map w.j ((e d).hom.app K.Y x) :=
    ConcreteCategory.congr_hom ((e d).hom.naturality w.j) x
  change n.c d ((e d).hom.app v.M.Z _) = p.c d ((e d).hom.app u.M.Z _)
  rw [nat v,nat u]
  rcases lt_or_ge d 0 with hd|hd
  · obtain ⟨_,_,_,neg,_⟩ := BottDiagonalMap.calculation u.M
    have hz : Subsingleton ((P d).obj K.Y) := (neg d hd).1
    rw [Subsingleton.elim ((e d).hom.app K.Y x) 0]
    change n.c d (((P d).map v.j).hom 0) = p.c d (((P d).map u.j).hom 0)
    rw [map_zero,map_zero,map_zero,map_zero]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hd
  obtain ⟨h,hh,_,he⟩ := p.norm.2
  obtain ⟨g,hg,_,ge⟩ := n.norm.2
  have eq : g = h := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro l z
    obtain ⟨q,b,t,_,rfl,_⟩ := BottDiagonalMap.cover u.M l z 0
    exact (hg l q b t).trans (hh l q b t).symm
  exact (ge k _).trans ((congrArg (fun a : K.Y ⟶ ConnectiveSpec.spectrum K.a K.v =>
    K.c k ((P k).map a ((e k).hom.app K.Y x))) eq).trans (he k _).symm)

lemma stageSigns (hp : u.ε = 1) (hn : v.ε = -1) (hy : Positive u.M y)
    (d : ℤ) (i : Idx) (x : (Q d).obj ((power s.R.functor i.down).obj (L.obj K.Y))) :
    coord e n.c d ((Q d).map (n.maps i) x) =
      (-1 : ℤ)^i.down * coord e p.c d ((Q d).map (p.maps i) x) := by
  obtain ⟨a,ha⟩ := BottDiagonalCocone.suspension_data JointGeometry.StableExact.homotopyCofiberExact.1
  choose t ht using BottDiagonalCocone.transport s Q e a
  obtain ⟨k,l,hl⟩ := raisePowers t d i.down
  have H {w : Choice K} (r : Solution w s Q e y f) :
      coord e r.c d ((Q d).map (r.maps i) x) =
      w.ε^i.down * coord e r.c k ((Q k).map (L.map w.j) (l.hom.app _ x)) := by
    change coord e r.c d ((Q d).map ((power s.R.functor i.down).map (L.map w.j) ≫
      inversePower s.R.functor r.b i.down) x) = _
    have h := hl _ r.b (coord e r.c) w.ε (fun j => r.inverseCoord hy ha j (t j) (ht j))
    erw [Functor.map_comp,ConcreteCategory.comp_apply,h]
    exact congrArg (fun z => w.ε^i.down * coord e r.c k z)
      (ConcreteCategory.congr_hom (l.hom.naturality (L.map w.j)) x)
  rw [H p,H n,hp,hn,one_pow,one_mul,p.sameNumerator n]

end Solution
end IndexGeometry.TOP05.CentralLocalization

namespace IndexGeometry.TOP05.CentralLocalization
open CategoryTheory.Limits OrthogonalSpec TriangleSpec
open CentralSpec.Periodic (Connective Inversion Period Laurent Geometry Semistable coeff)
open BottDiagonalMapSpec BottDiagonalProductSpec BottDiagonalCoconeSpec
open TelescopeSpec (Tel step next)
open BottDiagonalCocone (coord)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

section
variable [Preadditive C]

lemma changeDiagram {D E : Idx ⥤ C} {Y Z : C}
    (w : ∀ i, D.obj i ⟶ Y) (v : ∀ i, E.obj i ⟶ Z)
    (hw : ∀ c, Tel D c → ∃ l : c.pt ≅ Y, ∀ i, c.ι.app i ≫ l.hom = w i)
    (hv : ∀ c, Tel E c → ∃ l : c.pt ≅ Z, ∀ i, c.ι.app i ≫ l.hom = v i)
    (t : D ≅ E) :
    ∃ q : Y ≅ Z, ∀ i, w i ≫ q.hom = t.hom.app i ≫ v i := by
  obtain ⟨d,hd⟩ := Telescope.existence E
  let c := (Cocone.precompose t.hom).obj d
  have hc : Tel D c := Telescope.transfer hd t (Iso.refl _) (fun i => by simp [c])
  obtain ⟨a,ha⟩ := hw c hc
  obtain ⟨b,hb⟩ := hv d hd
  refine ⟨a.symm ≪≫ b,fun i => ?_⟩
  change w i ≫ a.inv ≫ b.hom = _
  rw [← ha i,Category.assoc,Iso.hom_inv_id_assoc,← hb i,← Category.assoc]
  rfl

lemma changeSign {R : C ⥤ C} {X : C} (a : X ⟶ R.obj X) {p n : ℤ}
    (hp : p = 1) (hn : n = -1) (h : signs R a) :
    ∃ t : diagram R (p • a) ≅ diagram R (n • a), ∀ i : Idx,
      t.hom.app i = ((-1 : ℤ)^i.down) • 𝟙 ((power R i.down).obj X) := by
  rw [hp,hn,one_smul,neg_one_smul]
  exact h

variable {K : Connective} {s : Shifts} {Q : PiFamily} {e : ∀ d, L ⋙ Q d ≅ P d}
  {y : CubeAt K.Y 2 2} {f : S4.obj K.Y ⟶ T2.obj K.Y} {u v : Choice K}

namespace Solution

lemma opposite (p : Solution u s Q e y f) (n : Solution v s Q e y f)
    (hp : u.ε = 1) (hn : v.ε = -1) (hy : Positive u.M y)
    (hs : signs s.R.functor (action s f)) (cp : p.Compares) (cn : n.Compares) :
    ∃ (t : seq (u := u) (s := s) (f := f) ≅ seq (u := v) (s := s) (f := f))
      (q : L.obj p.out.Z ≅ L.obj n.out.Z),
      (∀ i, HEq (t.hom.app i) (((-1 : ℤ)^i.down) •
        𝟙 ((power s.R.functor i.down).obj (L.obj K.Y)))) ∧
      (∀ i, p.maps i ≫ q.hom = t.hom.app i ≫ n.maps i) ∧
      L.map u.j ≫ q.hom = L.map v.j ∧
      ∀ d x, coord e n.c d ((Q d).map q.hom x) = coord e p.c d x := by
  obtain ⟨t,ht⟩ := changeSign _ hp hn hs
  obtain ⟨q,hq⟩ := changeDiagram p.maps n.maps cp cn t
  refine ⟨t,q,fun i => heq_of_eq (ht i),hq,?_,?_⟩
  · have h := hq ⟨0⟩
    rw [ht] at h
    change (L.map u.j ≫ 𝟙 _) ≫ q.hom = ((-1 : ℤ)^0 • 𝟙 _) ≫ (L.map v.j ≫ 𝟙 _) at h
    erw [pow_zero,one_smul,Category.comp_id,Category.comp_id,Category.id_comp] at h
    exact h
  intro d z
  obtain ⟨i,x,rfl⟩ := p.covers d z
  have add := BottDiagonalCocone.qadd Q e d
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,hq,ht,
    Functor.map_comp,ConcreteCategory.comp_apply,Functor.map_zsmul,CategoryTheory.Functor.map_id]
  change coord e n.c d (((Q d).map (n.maps i)).hom (((-1 : ℤ)^i.down) • x)) = _
  rw [map_zsmul,map_zsmul,smul_eq_mul]
  erw [p.stageSigns n hp hn hy d i x,← mul_assoc,← mul_pow]
  simp

end Solution
end

/-- The two diagonal models are built together so the polynomial
normalization and the strict four-suspension action are identical. -/
theorem result : CentralSpec.Periodic.result := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,_⟩ := Triangles.additive.{0}
    exact ⟨p⟩
  intro add
  obtain ⟨K,u,v,hp,hb,hn⟩ := choices
  obtain ⟨Q,hQ,compare⟩ := signedComparison
  let e := fun d => Classical.choice (hQ d)
  obtain ⟨s,hs⟩ := BottDiagonalCocone.comparisonData
  have mapCalc (w : Choice K) := BottDiagonalMap.calculation w.M
  have ring (w : Choice K) := BottDiagonalProduct.calculation w.M (mapCalc w)
  obtain ⟨⟨y,hy⟩,pos⟩ := hs Q e u.M (mapCalc u) (ring u)
  obtain ⟨⟨f,hf⟩,go⟩ := pos y hy
  have signs := (go f hf).1
  have sol (w : Choice K) : Nonempty (Solution w s Q e y f) := by
    obtain ⟨g,c,m,b,hg,sq,hc,fr,ind,hl,he,data⟩ :=
      (((hs Q e w.M (mapCalc w) (ring w)).2 y hy).2 f hf).2
    exact ⟨⟨g,c,m,b,hg,sq,hc,fr,ind,hl,he,data⟩⟩
  obtain ⟨p⟩ := sol u
  obtain ⟨n⟩ := sol v
  have applies {w : Choice K} (r : Solution w s Q e y f) : r.Compares := by
    intro c hc
    apply compare _ c hc _ r.maps w.ε w.sign r.data.2.1
    intro d
    obtain ⟨a,ha,hz,hr,hm⟩ := r.data.2.2.2 d
    exact ⟨a,coord e r.c d,ha,hz,hr,hm⟩
  have ringAt {w : Choice K} (r : Solution w s Q e y f) :
      Laurent r.out cls w.ε :=
    laurent w _ _ (mapCalc w) r.norm r.fractions r.induced r.laws
  refine ⟨K,cls,period s Q e,y,f,action s f,p.out,n.out,_,_,p.maps,n.maps,canonical,
    ⟨hy,s.A.functor.map_preimage _,hf⟩,hb,?_,?_,?_,?_,?_⟩
  · exact hp ▸ ringAt p
  · exact hn ▸ ringAt n
  · have h := p.comparison hy (applies p)
    rw [hp] at h
    exact h
  · have h := n.comparison hy (applies n)
    rw [hn] at h
    exact h
  exact p.opposite n hp hn hy signs (applies p) (applies n)

end IndexGeometry.TOP05.CentralLocalization
