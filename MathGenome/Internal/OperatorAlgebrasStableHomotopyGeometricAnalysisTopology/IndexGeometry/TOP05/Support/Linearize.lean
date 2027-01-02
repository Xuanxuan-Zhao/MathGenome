import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SingularMoore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedSphereModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SphereMoore
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Topology TopologicalSpace Filter
open scoped OnePoint
open IndexGeometry.TOP05.OrientedSphereModel (Δ simplex_map simplex_star)
namespace IndexGeometry.TOP05.Linearize
open OrthogonalSpec LinearizeSpec
universe u

abbrev linear := @LinearizeSpec.linear.{u}
abbrev HB := @LinearizeSpec.HB.{u}

variable (B : Type u) [AddCommGroup B]
variable {X Y : Type u}

@[simp] theorem symbol_base (x : X) : symbol B x x = 0 := by simp [symbol]

theorem symbol_ne (x y : X) (h : y ≠ x) (b : B) :
    symbol B x y b = Finsupp.single ⟨y,h⟩ b := by
  rw [symbol, dite_eq_right h]; rfl

theorem push_symbol (x : X) (y : Y) (f : X → Y) (hf : f x = y) (z : X) (b : B) :
    push B x y f (symbol B x z b) = symbol B y (f z) b := by
  by_cases h : z = x
  · subst z; simp [hf]
  rw [symbol_ne B _ _ h, push, Finsupp.liftAddHom_apply_single]

theorem push_eval (x : X) (y : Y) (f : X → Y) (hf : f x = y) (w : Words B X) :
    push B x y f (evaluate B x w) = evaluate B y ⟨w.1, f ∘ w.2⟩ := by
  simp [evaluate, map_sum, push_symbol B x y f hf]

theorem eval_surjective (x : X) : Function.Surjective (evaluate B x) := by
  intro a
  induction a using Finsupp.induction with
  | zero =>
    exact ⟨⟨⟨0,Fin.elim0⟩,Fin.elim0⟩, by simp [evaluate]⟩
  | single_add z b a _ _ ih =>
    obtain ⟨⟨⟨n,c⟩,w⟩,rfl⟩ := ih
    refine ⟨⟨⟨n+1,Fin.cons b c⟩,Fin.cons z.val w⟩, ?_⟩
    simp [evaluate, Fin.sum_univ_succ, symbol_ne B x z.val z.property]

abbrev T (n : ℕ) := ULift.{u} (J 0 n)
def base (n : ℕ) : T.{u} n := ⟨∞⟩
def q (n : ℕ) : Words B (T n) → (HB B).level n := evaluate B (base n)

theorem quotient (n : ℕ) : IsQuotientMap (q B n) := by
  refine ⟨⟨?_⟩, eval_surjective B (base n)⟩
  change coinduced (evaluate B (base n)) (compactlyGenerated.{u} (Words B (T n))) = _
  exact congrArg (coinduced (evaluate B (base n)))
    (eq_compactlyGenerated.{u} (X := Words B (T n))).symm

theorem close_fixed [TopologicalSpace X] [T2Space X] (x : X) (s t : Shape B) :
    IsClosed {p : (Fin s.1 → X) × (Fin t.1 → X) |
      evaluate B x ⟨s,p.1⟩ = evaluate B x ⟨t,p.2⟩} := by
  let D := (Fin s.1 → X) × (Fin t.1 → X)
  let L := Option (Fin s.1 ⊕ Fin t.1)
  let f : D → L → X := fun p i => Option.elim i x (Sum.elim p.1 p.2)
  have hc (i : L) : Continuous (fun p => f p i) := by
    rcases i with _| (i|i)
    · exact continuous_const
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  apply isClosed_iff_frequently.mpr
  intro p hp
  have he : ∀ᶠ r in 𝓝 p, ∀ i j, f r i = f r j → f p i = f p j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : f p i = f p j
    · exact Eventually.of_forall fun _ _ => h
    exact ((isClosed_eq (hc i) (hc j)).isOpen_compl.eventually_mem h).mono
      fun _ hn h' => (hn h').elim
  obtain ⟨r,hr,h⟩ := (hp.and_eventually he).exists
  let g := Function.extend (f r) (f p) (fun _ => x)
  have hg (i : L) : g (f r i) = f p i :=
    Function.FactorsThrough.extend_apply (g := f p) (f := f r) (fun i j => h i j) _ i
  have hg₀ : g x = x := hg none
  have h₁ : g ∘ r.1 = p.1 := funext fun i => hg (some (.inl i))
  have h₂ : g ∘ r.2 = p.2 := funext fun i => hg (some (.inr i))
  change evaluate B x ⟨s,r.1⟩ = evaluate B x ⟨t,r.2⟩ at hr
  have hh := congrArg (push B x x g) hr
  rw [push_eval B x x g hg₀, push_eval B x x g hg₀] at hh
  dsimp only at hh
  rw [h₁,h₂] at hh
  exact hh

theorem close_words [TopologicalSpace X] [T2Space X] (x : X) :
    IsClosed {p : Words B X × Words B X | evaluate B x p.1 = evaluate B x p.2} := by
  apply Homeomorph.sigmaProdDistrib.symm.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro s
  apply (Homeomorph.prodComm _ _).isClosed_preimage.mp
  apply Homeomorph.sigmaProdDistrib.symm.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro t
  convert close_fixed B x t s using 1
  ext p
  exact eq_comm

open private weakHausdorff_quotient from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem convenient (n : ℕ) : IsCGWH ((HB B).level n) := by
  refine ⟨uCompactlyGeneratedSpace_of_coinduced (quotient B n).continuous
    (quotient B n).eq_coinduced, weakHausdorff_quotient (quotient B n) ?_⟩
  intro K a b
  exact (close_words B (base n)).preimage (a.continuous.prodMk b.continuous)

variable {l m n : ℕ}

def move (j : J m n) (v : T.{u} m) : T.{u} n := ⟨compose j v.down⟩

theorem move_base (j : J m n) : move j (base.{u} m) = base n := by
  simp [move,base]

theorem act_eval (j : J m n) (w : Words B (T m)) :
    (HB B).act j (q B m w) = q B n ⟨w.1, move j ∘ w.2⟩ :=
  push_eval B _ _ _ (move_base j) w

theorem action_cont (m n : ℕ) :
    Continuous (fun p : J m n × (HB B).level m => (HB B).act p.1 p.2) := by
  apply (quotient B m).continuous_lift_prod_right
  simp only [act_eval]
  apply (quotient B n).continuous.comp (f := fun p : J m n × Words B (T m) =>
    ⟨p.2.1, move p.1 ∘ p.2.2⟩)
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro s
  change Continuous (fun p : (Fin s.1 → T.{u} m) × J m n =>
    (⟨s, move p.2 ∘ p.1⟩ : Words B (T n)))
  apply continuous_sigmaMk.comp (f := fun p : (Fin s.1 → T.{u} m) × J m n => move p.2 ∘ p.1)
  apply continuous_pi
  intro i
  exact continuous_uliftUp.comp (Enriched.compC.comp
    (continuous_snd.prodMk (continuous_uliftDown.comp ((continuous_apply i).comp continuous_fst))))

theorem spectrum : LinearizeSpec.spectrum.{u} := by
  intro B inst
  refine ⟨convenient B, action_cont B, ?_, ?_, ?_, ?_⟩
  · intro m n a
    obtain ⟨w,rfl⟩ := (quotient B m).surjective a
    rw [act_eval]
    change evaluate B (base n) _ = 0
    simp [evaluate, move, base]
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  · intro m n j
    exact map_zero (push B (base m) (base n) (move j))
  · intro n a
    obtain ⟨w,rfl⟩ := (quotient B n).surjective a
    rw [act_eval]
    have hh : move.{u} (unit n) ∘ w.2 = w.2 := by
      funext i; simp [move]
    rw [hh]
  · intro l m n j i a
    obtain ⟨w,rfl⟩ := (quotient B l).surjective a
    rw [act_eval, act_eval, act_eval]
    have hh : move.{u} (compose j i) ∘ w.2 = move j ∘ (move i ∘ w.2) := by
      funext k; simp [move, compose_assoc]
    rw [hh]

open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

theorem levelZero : LinearizeSpec.levelZero.{u} := by
  intro B inst
  have : Finite (J 0 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
    intro j _
    exact jzero j)
  constructor
  · apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply (quotient B 0).isOpen_preimage.mp
    apply isOpen_sigma_iff.mpr
    intro s
    exact isOpen_discrete _
  · let v : T.{u} 0 := ⟨unit 0⟩
    have hv : v ≠ base 0 := by simp [v,base,unit]
    let i : {x : T.{u} 0 // x ≠ base 0} := ⟨v,hv⟩
    change Function.Bijective (symbol B (base 0) v)
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun a => a i, ?_, ?_⟩
    · intro b
      rw [symbol_ne B _ _ hv]
      exact Finsupp.single_eq_same
    · intro a
      rw [symbol_ne B _ _ hv]
      ext j
      have hj : j = i := by
        apply Subtype.ext
        apply ULift.ext
        exact (jzero j.val.down).resolve_left (fun h => j.property (ULift.ext h))
      subst j
      exact Finsupp.single_eq_same

/-- The simplicial set underlying the reduced simplicial abelian group. -/
def simplicialSums {K : SSet.{u}} (p : pt ⟶ K) : SSet.{u} where
  obj n := SumAt B (star p n)
  map {m n} f := ↾(push B (star p m) (star p n) (K.map f))
  map_id m := by
    apply ConcreteCategory.hom_ext; intro a
    change push B (star p m) (star p m) (K.map (𝟙 m)) a = a
    rw [K.map_id]
    induction a using Finsupp.induction with
    | zero => exact map_zero _
    | single_add i b a _ _ ih =>
      rw [map_add, ih, push, Finsupp.liftAddHom_apply_single]
      exact congrArg (· + a) (symbol_ne B _ _ i.property b)
  map_comp {l m n} f g := by
    have hg : K.map g (star p m) = star p n := by
      unfold LinearizeSpec.star
      rw [← ConcreteCategory.comp_apply, ← p.naturality, ConcreteCategory.comp_apply]
      apply congrArg (p.app n)
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3; exact @Subsingleton.elim (Fin 1) _ _ _
    apply ConcreteCategory.hom_ext; intro a
    change push B (star p l) (star p n) (K.map (f ≫ g)) a =
      push B (star p m) (star p n) (K.map g) (push B (star p l) (star p m) (K.map f) a)
    rw [K.map_comp]
    induction a using Finsupp.induction with
    | zero => simp
    | single_add i b a _ _ ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      unfold push
      rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
      exact (push_symbol B _ _ _ hg _ _).symm

open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem push_family {A : Type*} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    (x : X) (Y : BasedSpace.{u}) (f : A → X → Y) (hf : ∀ a, f a x = Y.point)
    (hc : ∀ z, Continuous (fun a => f a z)) (v : SumAt B x) :
    Continuous (Y := linear B Y) (fun a => push B x Y.point (f a) v) := by
  obtain ⟨w,rfl⟩ := eval_surjective B x v
  let g : A → Words B Y := fun a => ⟨w.1,f a ∘ w.2⟩
  have hg : Continuous g := continuous_sigmaMk.comp
    (f := fun a => f a ∘ w.2) (continuous_pi fun i => hc (w.2 i))
  have he : Continuous[compactlyGenerated.{u} (Words B Y),inferInstance]
      (show Words B Y → linear B Y from evaluate B Y.point) :=
    @continuous_coinduced_rng _ _ (evaluate B Y.point) _
  have hg' : Continuous[inferInstance, compactlyGenerated.{u} (Words B Y)] g := by
    refine @continuous_from_uCompactlyGeneratedSpace.{u} A _ _ (compactlyGenerated.{u} (Words B Y)) _ g ?_
    intro K z
    exact continuous_to_kification (K := K) ⟨_,hg.comp z.continuous⟩
  have hcomp := @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Words B Y)) _ _ _ he hg'
  exact hcomp.congr (fun a => (push_eval B x Y.point (f a) (hf a) w).symm)

open Convexity
variable {K : SSet.{u}} {a b : SimplexCategoryᵒᵖ}
theorem star_map (p : pt ⟶ K) (f : a ⟶ b) : K.map f (star p a) = star p b := by
  unfold LinearizeSpec.star
  rw [← ConcreteCategory.comp_apply, ← p.naturality, ConcreteCategory.comp_apply]
  apply congrArg (p.app b)
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3; exact @Subsingleton.elim (Fin 1) _ _ _

local instance (n : SimplexCategoryᵒᵖ) : T2Space (Δ n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.unop.len+1))).t2Space

def evalSimplex (p : pt ⟶ K) (n : SimplexCategoryᵒᵖ) (v : SumAt B (star p n)) :
    C(Δ n, linear B (realization K p)) :=
  ⟨fun t => push B (star p n) (realization K p).point (fun x => atSimplex K n x t) v,
    (push_family B (A := ULift.{u} (Δ n)) (star p n) (realization K p)
      (fun t x => atSimplex K n x t.down) (fun t => simplex_star p n t.down)
      (fun x => (atSimplex K n x).continuous.comp continuous_uliftDown) v).comp continuous_uliftUp⟩
theorem evalSimplex_map (p : pt ⟶ K) (f : a ⟶ b) (v : SumAt B (star p a)) (t : Δ b) :
    evalSimplex B p b (push B _ (star p b) (K.map f) v) t =
    evalSimplex B p a v (StdSimplex.map f.unop t) := by
  obtain ⟨w,rfl⟩ := eval_surjective B _ v
  change push B (star p b) (realization K p).point (fun x => atSimplex K b x t) _ =
    push B (star p a) (realization K p).point (fun x => atSimplex K a x (StdSimplex.map f.unop t)) _
  rw [push_eval B _ _ _ (star_map p f),
    push_eval B (star p b) (realization K p).point (fun x => atSimplex K b x t) (simplex_star p b t),
    push_eval B (star p a) (realization K p).point (fun x => atSimplex K a x (StdSimplex.map f.unop t)) (simplex_star p a _)]
  apply congrArg (fun z : Fin w.1.1 → realization K p => evaluate B (realization K p).point ⟨w.1,z⟩)
  funext i
  exact simplex_map f (w.2 i) t

def comparisonSingular (p : pt ⟶ K) :
    simplicialSums B p ⟶ TopCat.toSSet.obj (linear B (realization K p)).space where
  app n := ↾fun v => (TopCat.toSSetObjEquiv _ n).symm (evalSimplex B p n v)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    ext t
    simp only [ConcreteCategory.comp_apply]
    exact evalSimplex_map B p f v t

def comparison (p : pt ⟶ K) :
    SSet.toTop.obj (simplicialSums B p) ⟶ (linear B (realization K p)).space :=
  (sSetTopAdj.homEquiv _ _).symm (comparisonSingular B p)

theorem comparison_apply (p : pt ⟶ K) (n : SimplexCategoryᵒᵖ)
    (v : (simplicialSums B p).obj n) (t : Δ n) :
    comparison B p (atSimplex (simplicialSums B p) n v t) = evalSimplex B p n v t := by
  have h : sSetTopAdj.homEquiv _ _ (comparison B p) = comparisonSingular B p :=
    Equiv.apply_symm_apply _ _
  have hh := congrArg (fun f => TopCat.toSSetObjEquiv (linear B (realization K p)).space n
    (f.app n v) t) h
  exact hh

open CategoryTheory.Limits

theorem initial_bijective (F : ℕ ⥤ AddCommGrpCat.{u})
    (step : ∀ n, Function.Bijective (F.map (homOfLE (Nat.le_succ n)))) :
    Function.Bijective (colimit.ι F 0) := by
  have h (n : ℕ) (f : 0 ⟶ n) : Function.Bijective (F.map f) := by
    induction n with
    | zero =>
      rw [Subsingleton.elim f (𝟙 0), F.map_id]
      exact Function.bijective_id
    | succ n ih =>
      let g := homOfLE (Nat.zero_le n)
      rw [Subsingleton.elim f (g ≫ homOfLE (Nat.le_succ n)), F.map_comp]
      exact (step n).comp (ih g)
  have hi (k : ℕ) (f : 0 ⟶ k) : IsIso (F.map f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (h k f)
  let v (k : ℕ) := F.map (homOfLE (Nat.zero_le k))
  have hv (k : ℕ) : IsIso (v k) := hi k _
  let c : Cocone F := {
    pt := F.obj 0
    ι := { app := fun k => inv (v k)
           naturality := by
             intro i j f
             change F.map f ≫ inv (v j) = inv (v i) ≫ 𝟙 _
             rw [Category.comp_id, ← cancel_epi (v i), IsIso.hom_inv_id, ← Category.assoc]
             have hh : v i ≫ F.map f = v j := (F.map_comp _ _).symm.trans (F.congr_map (Subsingleton.elim _ _))
             rw [hh, IsIso.hom_inv_id] } }
  have il : colimit.ι F 0 ≫ colimit.desc F c = 𝟙 _ := by
    rw [colimit.ι_desc]
    change inv (v 0) = _
    have h0 : v 0 = 𝟙 _ := F.map_id 0
    rw [← cancel_epi (v 0), IsIso.hom_inv_id, Category.comp_id, h0]
  have ir : colimit.desc F c ≫ colimit.ι F 0 = 𝟙 _ := by
    apply colimit.hom_ext
    intro k
    rw [← Category.assoc, colimit.ι_desc, Category.comp_id]
    change inv (v k) ≫ _ = _
    rw [← cancel_epi (v k), ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact (colimit.w F (homOfLE (Nat.zero_le k))).symm
  exact Function.bijective_iff_has_inverse.mpr ⟨colimit.desc F c,
    fun x => ConcreteCategory.congr_hom il x, fun y => ConcreteCategory.congr_hom ir y⟩

theorem stable_away (E : Spectrum.{u})
    (hv : ∀ n i : ℕ, i ≠ n → Subsingleton (Spaces.pi i (E.stage n)))
    (j : ℤ) (hj : j ≠ 0) : Subsingleton (stablePi E j) := by
  let F := stablePiDiagram E j
  have hz : 𝟙 (colimit F) = 0 := by
    apply colimit.hom_ext
    intro n
    have : Subsingleton (F.obj n) :=
      hv (tailStart j + n) (excessDegree j + n + 2) (by have := tail_degree j n; omega)
    rw [Category.comp_id, comp_zero]
    apply ConcreteCategory.hom_ext
    intro x
    rw [Subsingleton.elim x 0]
    exact map_zero (colimit.ι F n).hom
  have hzero (x : stablePi E j) : x = 0 := ConcreteCategory.congr_hom hz x
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

theorem stable_degree_zero (E : Spectrum.{u}) (e : ∀ n, Spaces.pi n (E.stage n) ≃ B)
    (mul : ∀ n, PiComparison _ _ _ (e n))
    (step : ∀ n (a : CubicalLoop n (E.stage n)),
      e (n+1) ⟦mapLoop (E.structureMap n) (suspendLoop a)⟧ = e n ⟦a⟧) :
    Nonempty (stablePi E 0 ≃+ B) := by
  have hb (k n : ℕ) (hn : k+2 = n) :
      Function.Bijective (((piMap (E.structureMap n) (k+1)).comp
        (suspendPi (E.stage n) k)).toAdditive) := by
    subst n
    let g := (piMap (E.structureMap (k+2)) (k+1)).comp (suspendPi (E.stage (k+2)) k)
    change Function.Bijective (⇑g)
    have hg : (⇑g) = (e (k+3)).symm ∘ (e (k+2)) := by
      funext x
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
      exact (e (k+3)).eq_symm_apply.mpr (step _ a)
    rw [hg]
    exact (e _).symm.bijective.comp (e _).bijective
  let F := stablePiDiagram E 0
  have hi : Function.Bijective (colimit.ι F 0) := by
    apply initial_bijective
    intro n
    simp only [F, stablePiDiagram, Functor.ofSequence_map_homOfLE_succ]
    exact hb (excessDegree 0 + n) (tailStart 0 + n)
      (by have := tail_degree 0 n; omega)
  let g : Additive (Spaces.pi 2 (E.stage 2)) ≃+ B :=
    { toFun := fun a => e 2 a.toMul
      invFun := fun b => Additive.ofMul ((e 2).symm b)
      left_inv := fun a => congrArg Additive.ofMul ((e 2).symm_apply_apply a.toMul)
      right_inv := fun b => (e 2).apply_symm_apply b
      map_add' := by
        intro a b
        change e 2 (a.toMul * b.toMul) = e 2 a.toMul + e 2 b.toMul
        generalize a.toMul = x
        generalize b.toMul = y
        obtain ⟨x,rfl⟩ := Quotient.mk_surjective x
        obtain ⟨y,rfl⟩ := Quotient.mk_surjective y
        exact (congrArg (e 2) (HomotopyGroup.mul_spec (i := (0 : Fin 2)) (p := x) (q := y))).trans
          ((mul 2 0 y x).trans (add_comm _ _)) }
  exact ⟨(AddEquiv.ofBijective (colimit.ι F 0).hom hi).symm.trans g⟩

open scoped unitInterval
open private attach attachSurj attachFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

def sphereStep (n : ℕ) : BasedMap (suspension (S.{u} n)) (S (n+1)) :=
  suspDesc ⟨fun p => move (circle n p.1) p.2, continuous_uliftUp.comp
    (Enriched.compC.comp (((continuous_circle n).comp continuous_fst).prodMk
      (continuous_uliftDown.comp continuous_snd)))⟩ (by
        rintro ⟨t,x⟩ (ht|ht|hx)
        · change t = 0 at ht
          subst t
          have h : circle n 0 = ∞ := by simp [circle]
          change move (circle n 0) x = base _
          simp [h,move,base]
        · change t = 1 at ht
          subst t
          have h : circle n 1 = ∞ := by norm_num [circle]
          change move (circle n 1) x = base _
          simp [h,move,base]
        · change x = base n at hx
          subst x
          exact move_base _)

theorem collapse_infty (n : ℕ) (t : I) (x : T.{u} n)
    (h : attach n (t,x.down) = ∞) :
    suspMk (S n) t x = (suspension (S n)).point := by
  apply suspMk_eq_point
  obtain ⟨x⟩ := x
  cases x using OnePoint.rec with
  | infty => exact .inr (.inr rfl)
  | coe x =>
    dsimp only [attach,circle] at h
    split at h
    · contradiction
    next ht =>
      have ht' := t.property
      by_cases h0 : t.val = 0
      · exact .inl (Subtype.ext h0)
      right; left; apply Subtype.ext
      change t.val = 1
      simp only [Set.mem_Ioo] at ht
      rcases ht' with ⟨h1,h2⟩
      change 0 ≤ t.val at h1
      change t.val ≤ 1 at h2
      push Not at ht
      grind

theorem sphereStep_bijective (n : ℕ) : Function.Bijective (sphereStep.{u} n) := by
  constructor
  · rintro ⟨t,x⟩ ⟨r,y⟩ h
    have he : attach n (t,x.down) = attach n (r,y.down) :=
      congrArg (fun z : T.{u} (n+1) => z.down) h
    by_cases hz : attach n (t,x.down) = ∞
    · exact (collapse_infty n t x hz).trans (collapse_infty n r y (he.symm.trans hz)).symm
    have hp := attachFiber _ _ he hz
    exact congrArg (fun p : I × J 0 n => suspMk (S.{u} n) p.1 (ULift.up p.2)) hp
  · intro y
    obtain ⟨⟨t,x⟩,h⟩ := attachSurj n y.down
    exact ⟨suspMk (S n) t (ULift.up x), ULift.ext h⟩

def sphereHomeo (n : ℕ) : suspension (S.{u} n) ≃ₜ S (n+1) := by
  have : CompactSpace (S.{u} n) := inferInstanceAs (CompactSpace (T.{u} n))
  have : CompactSpace (suspension (S.{u} n)) :=
    ⟨by
      have hs : Function.Surjective (fun p : I × S.{u} n => suspMk (S n) p.1 p.2) := by
        rintro ⟨p⟩; exact ⟨p,rfl⟩
      have hc := isCompact_univ.image (continuous_suspMk (S.{u} n))
      rwa [Set.image_univ, hs.range_eq] at hc⟩
  have : T2Space (S.{u} (n+1)) := inferInstanceAs (T2Space (T.{u} (n+1)))
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (sphereStep n) (sphereStep_bijective n)) (sphereStep n).hom.continuous

theorem assembly_symbol (h : IsSpectrum (HB B)) (n : ℕ) (t : I) (x : S.{u} n) (b : B) :
    (restrict ⟨HB B,h⟩).obj.structureMap n
      (suspMk _ t (symbol B (S n).point x b)) =
    symbol B (S (n+1)).point (sphereStep n (suspMk (S n) t x)) b :=
  push_symbol B _ _ (move (circle n t)) (move_base _) x b


open JointGeometry.CWReplacement JointGeometry.CWReplacement.Specs

abbrev L (B : Type u) [AddCommGroup B] (n : ℕ) := (HB B).level n
abbrev Vals (B : Type u) [AddCommGroup B] (n : ℕ) := SumAt B (base.{u} n)

def addAt (n : ℕ) (x y : L B n) : L B n :=
  (show Vals B n from x) + (show Vals B n from y)

theorem addSymbol_cont (n : ℕ) (b : B) :
    Continuous (fun p : T.{u} n × L B n =>
      addAt B n (symbol B (base n) p.1 b) p.2) := by
  apply (quotient B n).continuous_lift_prod_right
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  rintro ⟨k,c⟩
  let g : (Fin k → T.{u} n) × T.{u} n → Words B (T n) :=
    fun p => ⟨⟨k+1,Fin.cons b c⟩, Fin.cons p.2 p.1⟩
  have hg : Continuous g := by
    let v : (Fin k → T.{u} n) × T.{u} n → Fin (k+1) → T.{u} n := fun p => Fin.cons p.2 p.1
    have hv : Continuous v := by
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => simp only [v,Fin.cons_zero]; exact continuous_snd
      | succ i => simp only [v,Fin.cons_succ]; exact (continuous_apply i).comp continuous_fst
    exact continuous_sigmaMk.comp hv
  apply ((quotient B n).continuous.comp hg).congr
  rintro ⟨w,x⟩
  change evaluate B (base n) (g (w,x)) =
    symbol B (base n) x b + evaluate B (base n) ⟨⟨k,c⟩,w⟩
  simp [g,evaluate,Fin.sum_univ_succ]

theorem addWord_cont (n : ℕ) (k : ℕ) (c : Fin k → B) :
    Continuous (fun p : (Fin k → T.{u} n) × L B n =>
      addAt B n (q B n ⟨⟨k,c⟩,p.1⟩) p.2) := by
  induction k with
  | zero =>
    apply continuous_snd.congr
    intro p
    change (show Vals B n from p.2) = evaluate B (base n) _ + _
    simp [evaluate]
    exact (zero_add (show Vals B n from p.2)).symm
  | succ k ih =>
    let g : (Fin (k+1) → T.{u} n) × L B n → (Fin k → T.{u} n) × L B n :=
      fun p => (fun i => p.1 i.succ,p.2)
    have hg : Continuous g := (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
    apply ((addSymbol_cont B n (c 0)).comp
      (((continuous_apply 0).comp continuous_fst).prodMk
      ((ih (fun i => c i.succ)).comp hg))).congr
    intro p
    simp [Function.comp_apply,addAt,g,q,evaluate,Fin.sum_univ_succ]
    exact (add_assoc _ _ (show Vals B n from p.2)).symm

theorem addFamily_cont (n : ℕ) {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    (f : A → L B n) (hf : Continuous f) :
    Continuous (fun p : A × L B n => addAt B n (f p.1) p.2) := by
  apply (quotient B n).continuous_lift_prod_right
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  rintro ⟨k,c⟩
  apply ((addWord_cont B n k c).comp (continuous_fst.prodMk (hf.comp continuous_snd))).congr
  intro p
  exact add_comm (show Vals B n from q B n ⟨⟨k,c⟩,p.1⟩) (show Vals B n from f p.2)


def shiftLevel (n : ℕ) (x : Vals B n) : L B n ≃ₜ L B n where
  toFun := addAt B n x
  invFun := addAt B n (-x)
  left_inv y := neg_add_cancel_left x (show Vals B n from y)
  right_inv y := add_neg_cancel_left x (show Vals B n from y)
  continuous_toFun := (addFamily_cont B n (fun _ : I => x) continuous_const).comp
    ((continuous_const (y := (0 : I))).prodMk continuous_id)
  continuous_invFun := (addFamily_cont B n (fun _ : I => -x) continuous_const).comp
    ((continuous_const (y := (0 : I))).prodMk continuous_id)

def addLoop (n : ℕ) (x : loops (L B n)) : C(loops (L B n), loops (L B n)) := by
  let a : C(loops (L B n) × I, L B n) :=
    ⟨fun p => addAt B n (asPath x p.2) (asPath p.1 p.2),
     (addFamily_cont B n (asPath x) (asPath x).continuous).comp
       (continuous_snd.prodMk (show Continuous (fun p : loops (L B n) × I =>
         asPath p.1 p.2) from (show Continuous (fun p : Path (L B n).point (L B n).point × I => p.1 p.2) from continuous_eval)))⟩
  refine ⟨fun y => ⟨a.curry y, ?_, ?_⟩, continuous_induced_rng.mpr a.curry.continuous⟩
  · change addAt B n (asPath x 0) (asPath y 0) = _
    rw [Path.source, Path.source]
    exact zero_add (0 : Vals B n)
  · change addAt B n (asPath x 1) (asPath y 1) = _
    rw [Path.target, Path.target]
    exact zero_add (0 : Vals B n)

abbrev E (B : Type u) [AddCommGroup B] := (restrict ⟨HB B,spectrum B⟩).obj

def adj (n : ℕ) : BasedMap (L B n) (loops (L B (n+1))) :=
  adjoint ((E B).structureMap n)

theorem adj_add (n : ℕ) (x y : Vals B n) :
    adj B n (x + y) = addLoop B (n+1) (adj B n x) (adj B n y) := by
  apply loop_ext
  intro t
  exact map_add (push B (base n) (base (n+1)) (move (circle n t))) x y

def shiftTarget (n : ℕ) (x : Vals B n) :
    loops (L B (n+1)) ≃ₜ loops (L B (n+1)) where
  toFun := addLoop B (n+1) (adj B n x)
  invFun := addLoop B (n+1) (adj B n (-x))
  continuous_toFun := (addLoop B (n+1) _).continuous
  continuous_invFun := (addLoop B (n+1) _).continuous
  left_inv y := by
    apply loop_ext
    intro t
    let f := push B (base n) (base (n+1)) (move (circle n t))
    change f (-x) + (f x + (show Vals B (n+1) from asPath y t)) = _
    rw [map_neg,neg_add_cancel_left]
  right_inv y := by
    apply loop_ext
    intro t
    let f := push B (base n) (base (n+1)) (move (circle n t))
    change f x + (f (-x) + (show Vals B (n+1) from asPath y t)) = _
    rw [map_neg,add_neg_cancel_left]

section Weak
open P202Specs.Topology P202.Topology

def onPi {U W : BasedSpace.{u}} (f : BasedMap U W) (i : ℕ) :
    Spaces.pi i U → Spaces.pi i W :=
  Quotient.map (mapLoop f) (fun _ _ => mapLoop_homotopic f)

theorem higher_homeo {A D : Type u} [TopologicalSpace A] [TopologicalSpace D]
    (g : A ≃ₜ D) {x : A} {y : D} (h : g x = y) (i : ℕ) :
    Function.Bijective (higherInduced i (⟨g,h⟩ : PointedMap A D x y)) := by
  subst y
  exact (homeomorph_weakHomotopyEquivalence g).2 i x

theorem weak_of_translations {U W : BasedSpace.{u}} (f : BasedMap U W)
    (hf : ∀ i, Function.Bijective (onPi f i))
    (trans : ∀ x : U, ∃ (e : U ≃ₜ U) (d : W ≃ₜ W), e U.point = x ∧
      ∀ y, f (e y) = d (f y)) : IsWeakHomotopyEquivalence f.hom := by
  constructor
  · let eU := HomotopyGroup.pi0EquivZerothHomotopy (X := U) (x := U.point)
    let eW := HomotopyGroup.pi0EquivZerothHomotopy (X := W) (x := W.point)
    have h : componentMap f.hom ∘ eU = eW ∘ onPi f 0 := by
      funext x
      exact Quotient.inductionOn x fun _ => rfl
    apply (Function.Bijective.of_comp_iff _ eU.bijective).mp
    rw [h]; exact eW.bijective.comp (hf 0)
  · intro i x
    obtain ⟨e,d,he,hd⟩ := trans x
    have hd0 : d W.point = f x := by
      rw [← f.point_eq, ← hd, he]
    let f₀ : PointedMap U W U.point W.point := ⟨f.hom, f.point_eq⟩
    let f₁ : PointedMap U W x (f x) := ⟨f.hom, rfl⟩
    let e₀ : PointedMap U U U.point x := ⟨e,he⟩
    let d₀ : PointedMap W W W.point (f x) := ⟨d,hd0⟩
    have eq : f₁.comp e₀ = d₀.comp f₀ := by
      have heq : f.hom.comp (e : C(U,U)) = (d : C(W,W)).comp f.hom :=
        ContinuousMap.ext hd
      exact PointedMap.mk.injEq .. |>.mpr heq
    have hbase : Function.Bijective (higherInduced i f₀) := by
      have h : higherInduced i f₀ ∘ MulOpposite.op =
          MulOpposite.op ∘ onPi f (i+1) := by
        funext z
        exact Quotient.inductionOn z fun _ => rfl
      have hb : Function.Bijective (higherInduced i f₀ ∘ MulOpposite.op) := by
        rw [h]; exact MulOpposite.opEquiv.bijective.comp (hf _)
      exact (Function.Bijective.of_comp_iff _ MulOpposite.opEquiv.bijective).mp hb
    have hs : Function.Bijective (higherInduced i (f₁.comp e₀)) := by
      rw [eq,higherInduced_comp]
      exact (higher_homeo d hd0 i).comp hbase
    rw [higherInduced_comp] at hs
    exact (Function.Bijective.of_comp_iff (higherInduced i f₁) (higher_homeo e he i)).mp hs

end Weak

theorem adj_bijective (hv : ∀ n i : ℕ, i ≠ n → Subsingleton (Spaces.pi i ((E B).stage n)))
    (e : ∀ n, Spaces.pi n ((E B).stage n) ≃ B)
    (step : ∀ n (a : CubicalLoop n ((E B).stage n)),
      e (n+1) ⟦mapLoop ((E B).structureMap n) (suspendLoop a)⟧ = e n ⟦a⟧)
    (n i : ℕ) : Function.Bijective (onPi (adj B n) i) := by
  let u := loopPiEquiv (L B (n+1)) i
  apply (u.bijective.of_comp_iff' _).mp
  by_cases h : i = n
  · subst i
    have he : u ∘ onPi (adj B n) n = (e (n+1)).symm ∘ e n := by
      funext z
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
      exact (e (n+1)).eq_symm_apply.mpr (step n a)
    rw [he]
    exact (e _).symm.bijective.comp (e _).bijective
  · have h₁ := hv n i h
    have h₂ := hv (n+1) (i+1) (by omega)
    exact ⟨fun x y _ => h₁.elim x y, fun y =>
      ⟨⟦GenLoop.const⟧,h₂.elim _ y⟩⟩

theorem stable_of_levels (hl : LinearizeSpec.levels.{u}) : LinearizeSpec.stable.{u} := by
  intro B inst h
  obtain ⟨hv,e,hm,_,hs⟩ := hl B h
  refine ⟨?_, stable_degree_zero B (E B) e hm hs, stable_away (E B) hv⟩
  intro n
  apply weak_of_translations (adj B n) (adj_bijective B hv e hs n)
  intro x
  exact ⟨shiftLevel B n x,shiftTarget B n x, add_zero (show Vals B n from x),
    fun y => adj_add B n x y⟩

theorem pi_discrete {U : BasedSpace.{u}} [DiscreteTopology U] (i : ℕ) :
    Subsingleton (Spaces.pi (i+1) U) := by
  have hc (a : CubicalLoop (i+1) U) : a = GenLoop.const := by
    apply GenLoop.ext
    intro t
    exact (PreconnectedSpace.constant (inferInstance) a.val.continuous
      (x := t) (y := 0)).trans (GenLoop.boundary a 0 ⟨0,Or.inl rfl⟩)
  constructor
  rintro ⟨a⟩ ⟨b⟩
  exact congrArg Quotient.mk' ((hc a).trans (hc b).symm)

def seed (b : B) : CubicalLoop 0 (L B 0) :=
  ⟨ContinuousMap.const _ (symbol B (S 0).point (ULift.up (unit 0)) b),
    fun _ ⟨j,_⟩ => Fin.elim0 j⟩

theorem seed_bijective :
    Function.Bijective (fun b => (⟦seed B b⟧ : Spaces.pi 0 (L B 0))) := by
  have hd : DiscreteTopology (L B 0) := (levelZero B).1
  constructor
  · intro x y h
    obtain ⟨H⟩ := (show GenLoop.Homotopic (seed B x) (seed B y) from Quotient.exact h)
    have he : H (0,default) = H (1,default) :=
      PreconnectedSpace.constant (inferInstance) H.continuous
    apply (levelZero B).2.injective
    exact (H.map_zero_left default).symm.trans (he.trans (H.map_one_left default))
  · rintro ⟨a⟩
    obtain ⟨b,hb⟩ := (levelZero B).2.surjective (a default)
    refine ⟨b, congrArg Quotient.mk' ?_⟩
    apply GenLoop.ext
    intro t
    rw [Subsingleton.elim t default]
    exact hb

theorem sphere_join (n : ℕ) (x : T.{u} (n+1)) :
    Joined (base (n+1)) x := by
  obtain ⟨z,hz⟩ := (sphereStep_bijective.{u} n).surjective x
  obtain ⟨t,y⟩ := z
  have h : Joined (0 : I) t := ⟨⟨⟨fun s => s * t, by fun_prop⟩,zero_mul t,one_mul t⟩⟩
  let f : I → T.{u} (n+1) := fun s => sphereStep n (suspMk (S n) s y)
  have hf : Continuous f := (sphereStep n).hom.continuous.comp
    ((continuous_suspMk _).comp (continuous_id.prodMk continuous_const))
  have h₀ : f 0 = base (n+1) := by
    unfold f
    rw [suspMk_eq_point (.inl rfl)]
    exact (sphereStep n).point_eq
  rw [← h₀, ← hz]
  exact h.map hf

theorem level_join (n : ℕ) (x : L B (n+1)) :
    Joined (L B (n+1)).point x := by
  obtain ⟨⟨s,w⟩,rfl⟩ := (quotient B (n+1)).surjective x
  let p (i : Fin s.1) := (sphere_join n (w i)).somePath
  have h : Joined (fun _ : Fin s.1 => base.{u} (n+1)) w :=
    ⟨⟨⟨fun t i => p i t,continuous_pi fun i => (p i).continuous⟩,
      funext fun i => (p i).source,funext fun i => (p i).target⟩⟩
  have hq : Continuous (fun v : Fin s.1 → T.{u} (n+1) => q B (n+1) ⟨s,v⟩) :=
    (quotient B _).continuous.comp continuous_sigmaMk
  have h₀ : q B (n+1) ⟨s,fun _ => base (n+1)⟩ = (L B (n+1)).point := by
    change evaluate B (base (n+1)) _ = 0
    simp [evaluate]
  rw [← h₀]
  exact h.map hq

theorem positive_components (n : ℕ) : Subsingleton (Spaces.pi 0 (L B (n+1))) := by
  let U := L B (n+1)
  have : PathConnectedSpace U := ⟨⟨U.point⟩,fun x y =>
    (level_join B n x).symm.trans (level_join B n y)⟩
  exact (HomotopyGroup.pi0EquivZerothHomotopy (X := U) (x := U.point)).injective.subsingleton

variable {B} {i : ℕ}

def cubeSum (a b : CubicalLoop i (L B n)) : CubicalLoop i (L B n) :=
  ⟨⟨fun t => addAt B n (a t) (b t),
    (addFamily_cont B n a a.val.continuous).comp
      (continuous_id.prodMk b.val.continuous)⟩,by
    intro t ht
    change addAt B n (a t) (b t) = _
    rw [GenLoop.boundary a t ht,GenLoop.boundary b t ht]
    exact zero_add (0 : Vals B n)⟩

theorem cubeSum_congr {a b c d : CubicalLoop i (L B n)}
    (h : GenLoop.Homotopic a c) (k : GenLoop.Homotopic b d) :
    GenLoop.Homotopic (cubeSum a b) (cubeSum c d) := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  refine ⟨{
    toFun := fun t => addAt B n (H t) (K t)
    continuous_toFun := (addFamily_cont B n H H.continuous).comp
      (continuous_id.prodMk K.continuous)
    map_zero_left := fun t => congrArg₂ (addAt B n) (H.map_zero_left t) (K.map_zero_left t)
    map_one_left := fun t => congrArg₂ (addAt B n) (H.map_one_left t) (K.map_one_left t)
    prop' := fun s t ht => congrArg₂ (addAt B n) (H.eq_fst s ht) (K.eq_fst s ht) }⟩

theorem cubeSum_trans (j : Fin i) (a b : CubicalLoop i (L B n)) :
    GenLoop.Homotopic (GenLoop.transAt j a b) (cubeSum a b) := by
  have : Nonempty (Fin i) := ⟨j⟩
  have h₁ : GenLoop.Homotopic (GenLoop.transAt j a GenLoop.const) a :=
    Quotient.exact ((HomotopyGroup.mul_spec (i := j) (p := GenLoop.const) (q := a)).symm.trans
      (one_mul _))
  have h₂ : GenLoop.Homotopic (GenLoop.transAt j GenLoop.const b) b :=
    Quotient.exact ((HomotopyGroup.mul_spec (i := j) (p := b) (q := GenLoop.const)).symm.trans
      (mul_one _))
  have eq : GenLoop.transAt j a b =
      cubeSum (GenLoop.transAt j a GenLoop.const) (GenLoop.transAt j GenLoop.const b) := by
    apply GenLoop.ext
    intro t
    change _ = addAt B n _ _
    simp only [GenLoop.transAt,GenLoop.copy,GenLoop.mk_apply,GenLoop.const_apply,ContinuousMap.coe_mk]
    split
    · exact (add_zero (show Vals B n from a _)).symm
    · exact (zero_add (show Vals B n from b _)).symm
  rw [eq]
  exact cubeSum_congr h₁ h₂

theorem sum_of_piComparison {G : Type u} [AddCommGroup G] (e : Spaces.pi i (L B n) ≃ G)
    (he : PiComparison _ _ _ e) (j : Fin i) :
    AdditiveOnLoops B (S n) i _ e := by
  intro a b c hc
  have eq : c = cubeSum a b := GenLoop.ext _ _ hc
  subst c
  exact (congrArg e (Quotient.sound (cubeSum_trans j a b)).symm).trans (he j a b)

def orientedCube : ∀ n, CubicalLoop n (S.{u} n)
  | 0 => ⟨ContinuousMap.const _ (ULift.up (unit 0)),fun _ ⟨j,_⟩ => Fin.elim0 j⟩
  | n+1 => mapLoop (sphereStep n) (suspendLoop (orientedCube n))

def characteristic (b : B) : ∀ n, CubicalLoop n (L B n)
  | 0 => seed B b
  | n+1 => mapLoop ((E B).structureMap n) (suspendLoop (characteristic b n))

theorem characteristic_apply (b : B) (n : ℕ) (v : Fin n → I) :
    characteristic b n v = symbol B (S n).point (orientedCube n v) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (E B).structureMap n
      (suspMk _ (v (Fin.last n)) (characteristic b n (Fin.init v))) = _
    rw [ih]
    exact assembly_symbol B (spectrum B) n _ _ _

theorem characteristic_add (x y : B) (n : ℕ) :
    characteristic (x+y) n = cubeSum (characteristic x n) (characteristic y n) := by
  apply GenLoop.ext
  intro v
  change _ = addAt B n (characteristic x n v) (characteristic y n v)
  rw [characteristic_apply,characteristic_apply,characteristic_apply]
  exact map_add (symbol B (S n).point (orientedCube n v)) x y

def fundamental (n : ℕ) (b : B) : Spaces.pi n (L B n) := ⟦characteristic b n⟧

theorem fundamental_step (b : B) {a : CubicalLoop n (L B n)}
    (h : fundamental n b = ⟦a⟧) :
    fundamental (n+1) b = ⟦mapLoop ((E B).structureMap n) (suspendLoop a)⟧ :=
  Quotient.sound (mapLoop_homotopic _ (suspendLoop_homotopic (Quotient.exact h)))

theorem fundamental_trans (j : Fin n) (x y : B) :
    fundamental n (x+y) =
      ⟦GenLoop.transAt j (characteristic x n) (characteristic y n)⟧ := by
  unfold fundamental
  rw [characteristic_add]
  exact Quotient.sound (cubeSum_trans j _ _).symm

def detecting (h : Function.Bijective (fundamental (B := B) n)) :
    Spaces.pi n (L B n) ≃ B := (Equiv.ofBijective _ h).symm

theorem detecting_pi (h : Function.Bijective (fundamental (B := B) n)) :
    PiComparison _ _ _ (detecting h) := by
  intro j a b
  apply (detecting h).symm.injective
  refine ((detecting h).symm_apply_apply _).trans ?_
  let x := detecting h ⟦a⟧
  let y := detecting h ⟦b⟧
  have ha : fundamental n x = ⟦a⟧ := (detecting h).symm_apply_apply _
  have hb : fundamental n y = ⟦b⟧ := (detecting h).symm_apply_apply _
  change _ = fundamental n (x+y)
  rw [fundamental_trans j]
  have : Nonempty (Fin n) := ⟨j⟩
  exact (HomotopyGroup.mul_spec (i := j) (p := b) (q := a)).symm.trans
    ((congrArg₂ (· * ·) hb.symm ha.symm).trans (HomotopyGroup.mul_spec (i := j)))

theorem detecting_add (h : Function.Bijective (fundamental (B := B) n)) :
    AdditiveOnLoops B (S n) n _ (detecting h) := by
  intro a b c hc
  have eq : c = cubeSum a b := GenLoop.ext _ _ hc
  subst c
  let x := detecting h ⟦a⟧
  let y := detecting h ⟦b⟧
  have ha : fundamental n x = ⟦a⟧ := (detecting h).symm_apply_apply _
  have hb : fundamental n y = ⟦b⟧ := (detecting h).symm_apply_apply _
  apply (detecting h).symm.injective
  refine ((detecting h).symm_apply_apply _).trans ?_
  change _ = fundamental n (x+y)
  unfold fundamental
  rw [characteristic_add]
  exact Quotient.sound (cubeSum_congr (Quotient.exact ha) (Quotient.exact hb)).symm

theorem detecting_step (h : ∀ n, Function.Bijective (fundamental (B := B) n))
    (n : ℕ) (a : CubicalLoop n (L B n)) :
    detecting (h (n+1)) ⟦mapLoop ((E B).structureMap n) (suspendLoop a)⟧ =
      detecting (h n) ⟦a⟧ :=
  (detecting (h (n+1))).eq_symm_apply.mp
    (fundamental_step _ ((detecting (h n)).symm_apply_apply ⟦a⟧)).symm

theorem levels_of_positive
    (diag : ∀ (B : Type u) [AddCommGroup B] n,
      Function.Bijective (fundamental (B := B) (n+1)))
    (off : ∀ (B : Type u) [AddCommGroup B] (n i : ℕ), i ≠ n →
      Subsingleton (Spaces.pi (i+1) (L B (n+1)))) :
    LinearizeSpec.levels.{u} := by
  intro B inst h
  have hd : ∀ n, Function.Bijective (fundamental (B := B) n) := by
    rintro (_|n)
    · exact seed_bijective B
    · exact diag B n
  constructor
  · rintro (_|n) (_|i) hi
    · exact (hi rfl).elim
    · have : DiscreteTopology (L B 0) := (levelZero B).1
      exact pi_discrete (U := L B 0) i
    · exact positive_components B n
    · exact off B n i (fun h => hi (congrArg Nat.succ h))
  · refine ⟨fun n => detecting (hd n),fun n => detecting_pi (hd n),?_,detecting_step hd⟩
    intro a
    have ha : fundamental 0 (detecting (hd 0) ⟦a⟧) = ⟦a⟧ :=
      (detecting (hd 0)).symm_apply_apply _
    obtain ⟨H⟩ := (show GenLoop.Homotopic (seed B (detecting (hd 0) ⟦a⟧)) a from
      Quotient.exact ha)
    have : DiscreteTopology (L B 0) := (levelZero B).1
    have he : H (1,default) = H (0,default) := PreconnectedSpace.constant inferInstance H.continuous
    exact (H.map_one_left default).symm.trans (he.trans (H.map_zero_left default))

section Cells
open Set Metric JointGeometry.RelativeExcision.SuspensionPairs
open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

@[instance_reducible] def transportCW {A D : Type u} [TopologicalSpace A] [TopologicalSpace D]
    (c : CWComplex (univ : Set A)) (e : A ≃ₜ D) :
    CWComplex (univ : Set D) where
  cell := c.cell
  map n j := (c.map n j).transEquiv e.toEquiv
  source_eq := c.source_eq
  continuousOn n j := e.continuous.comp_continuousOn (c.continuousOn n j)
  continuousOn_symm n j :=
    (c.continuousOn_symm n j).comp e.symm.continuous.continuousOn (fun _ h => h)
  pairwiseDisjoint' := by
    intro x hx y hy h
    change Disjoint ((e ∘ c.map x.1 x.2) '' ball 0 1) ((e ∘ c.map y.1 y.2) '' ball 0 1)
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective e.injective (c.pairwiseDisjoint' hx hy h)
  mapsTo' n j := by
    obtain ⟨F,hF⟩ := c.mapsTo' n j
    refine ⟨F,fun x hx => ?_⟩
    have hmem := hF hx
    simp only [mem_iUnion, exists_prop, mem_image] at hmem
    obtain ⟨m,hm,k,hk,y,hy,he⟩ := hmem
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr
      ⟨k, mem_iUnion.mpr ⟨hk,y,hy,congrArg e he⟩⟩⟩⟩
  closed' A _ h := by
    apply e.isClosed_preimage.mp
    apply c.closed' _ (subset_univ _)
    intro n j
    have hh := (h n j).preimage e.continuous
    change IsClosed (e ⁻¹' (A ∩ (e ∘ c.map n j) '' closedBall 0 1)) at hh
    rwa [preimage_inter, image_comp, preimage_image_eq _ e.injective] at hh
  union' := by
    change (⋃ n, ⋃ j, (e ∘ c.map n j) '' closedBall 0 1) = univ
    simp_rw [image_comp, ← image_iUnion]
    rw [c.union', image_univ, e.surjective.range_eq]

def Vertex (A : BasedSpace.{u}) : Prop :=
  ∃ c : CWComplex (univ : Set A), ∃ j : c.cell 0, A.point ∈ c.map 0 j '' ball 0 1

theorem sphere_vertex (n : ℕ) : Vertex (S.{u} n) := by
  induction n with
  | zero =>
    have : Finite (J 0 0) := Set.finite_univ_iff.mp (by
      apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
      intro j _
      exact jzero j)
    have : DiscreteTopology (S.{u} 0) := inferInstanceAs (DiscreteTopology (T.{u} 0))
    exact ⟨CWComplex.ofDiscreteTopology,⟨(S 0).point,mem_univ _⟩,
      0,mem_ball_self zero_lt_one,rfl⟩
  | succ n ih =>
    obtain ⟨c,j,hj⟩ := ih
    let X : BasedCW.{u} := ⟨S n, inferInstanceAs (T2Space (T.{u} n)), c, ⟨j,hj⟩⟩
    let Y := suspensionCW X
    let e : Y.toBasedSpace ≃ₜ S (n+1) := sphereHomeo n
    obtain ⟨k,x,hx,he⟩ := Y.pointCell
    refine ⟨transportCW Y.cells e,k,x,hx,?_⟩
    exact (congrArg e he).trans (sphereStep n).point_eq

theorem sphere_cells (n : ℕ) : Nonempty (Spaces.basedCells (S.{u} n)) := by
  obtain ⟨c,j,hj⟩ := sphere_vertex.{u} n
  let X : BasedCW.{u} := ⟨S n, inferInstanceAs (T2Space (T.{u} n)), c, ⟨j,hj⟩⟩
  refine ⟨JointGeometry.SpaceCofibers.cwStructure X, j, ?_⟩
  exact (openCell_eq X 0 j).symm ▸ hj
end Cells

section Suspension
open P202Specs.ChainLES HomologicalComplex
open OrdinarySpec (cov red coneSeq)
open P202Specs.RelativeSingularChains
set_option backward.isDefEq.respectTransparency false

theorem push_id (U : BasedSpace.{u}) :
    OrdinarySpec.push (BasedMap.id U) = 𝟙 (red U) :=
  (relativeFunctor OrdinarySpec.sing).map_id ⟨U.space,{U.point}⟩

def unstep (n : ℕ) : BasedMap (S.{u} (n+1)) (suspension (S n)) :=
  ⟨⟨(sphereHomeo n).symm,(sphereHomeo n).symm.continuous⟩,
    (sphereHomeo n).symm_apply_eq.mpr (sphereStep n).point_eq.symm⟩

theorem step_iso (n : ℕ) : IsIso (OrdinarySpec.push (sphereStep.{u} n)) := by
  refine ⟨OrdinarySpec.push (unstep n), ?_, ?_⟩
  · rw [Ordinary.push_comp, ← push_id]
    apply congrArg OrdinarySpec.push
    exact BasedMap.ext fun x => (sphereHomeo n).symm_apply_apply x
  · rw [Ordinary.push_comp, ← push_id]
    apply congrArg OrdinarySpec.push
    exact BasedMap.ext fun x => (sphereHomeo n).apply_symm_apply x

variable (B)
abbrev Cn (n : ℕ) := coneSeq (BasedMap.id (S.{u} n))

structure SuspensionData (n : ℕ) where
  p : BasedMap (mappingCone (BasedMap.id (S.{u} n))) (suspension (S n))
  q : (Cn.{u} n).X₃ ⟶ red (suspension (S n))
  k : DegreewiseShortExact ((Cn.{u} n).map (cov B))
  boundary : CofiberSpec.Boundary (BasedMap.id (S n)) p
  commutes : (Cn n).g ≫ q = OrdinarySpec.push p
  delta : IsIso (connecting k ((n : ℤ)+1) n (by simp))
  collapse : QuasiIso ((cov B).map q)

theorem suspension_data (n : ℕ) : Nonempty (SuspensionData B n) := by
  obtain ⟨p,q,hp,hq,h⟩ := Ordinary.cones.{u,u} (BasedMap.id (S.{u} n))
    (sphere_cells n) (sphere_cells n)
  obtain ⟨k,_,hδ⟩ := Ordinary.suspensionIso (S.{u} n) (sphere_cells n) B
  exact ⟨⟨p,q,k,hp,hq,(hδ n).1,(h B).2.1⟩⟩

variable {B}

def deltaIso (d : SuspensionData B n) :
    ((cov B).obj (Cn.{u} n).X₃).homology (n.succ : ℤ) ≅ H B n := by
  have : IsIso (connecting d.k (n.succ : ℤ) n (by simp)) := by
    simpa only [Int.natCast_succ] using d.delta
  exact asIso (connecting d.k (n.succ : ℤ) n (show (ComplexShape.down ℤ).Rel (n.succ : ℤ) n from by simp))

def collapseIso (d : SuspensionData B n) :
    ((cov B).obj (Cn.{u} n).X₃).homology (n.succ : ℤ) ≅ H B (n+1) := by
  have : QuasiIso ((cov B).map d.q) := d.collapse
  have : IsIso (OrdinarySpec.push (sphereStep.{u} n)) := step_iso n
  have : IsIso (homologyMap ((cov B).map (d.q ≫ OrdinarySpec.push (sphereStep n)))
      (n.succ : ℤ)) := by
    rw [CategoryTheory.Functor.map_comp,homologyMap_comp]
    infer_instance
  exact asIso (homologyMap ((cov B).map (d.q ≫ OrdinarySpec.push (sphereStep n))) (n.succ : ℤ))

def suspendCoeff (d : SuspensionData B n) : H B n ≃+ H B (n+1) :=
  ((deltaIso d).symm ≪≫ collapseIso d).toLinearEquiv.toAddEquiv

theorem suspendCoeff_delta (d : SuspensionData B n)
    (z : ((cov B).obj (Cn.{u} n).X₃).homology (n.succ : ℤ)) :
    suspendCoeff d (connecting d.k (n.succ : ℤ) n (by simp) z) =
      homologyMap ((cov B).map (d.q ≫ OrdinarySpec.push (sphereStep n))) (n.succ : ℤ) z := by
  change (collapseIso d).hom ((deltaIso d).inv ((deltaIso d).hom z)) = (collapseIso d).hom z
  exact congrArg (collapseIso d).hom (ConcreteCategory.congr_hom (deltaIso d).hom_inv_id z)

def identifyH (d : ∀ n, SuspensionData B n) (e : B ≃+ H B 0) : ∀ n, B ≃+ H B n
  | 0 => e
  | n+1 => (identifyH d e n).trans (suspendCoeff (d n))


open P202Specs.SingularChains

abbrev basePair : Pair.{u} := ⟨(S 0).space,{(S 0).point}⟩

theorem outside_single : Subsingleton (Outside basePair.{u} 0) := by
  have only (x : Outside basePair.{u} 0) (t : StdSimplex ℝ (Fin 1)) :
      simplexEquiv basePair.space 0 x.val t = (ULift.up (unit 0) : T.{u} 0) := by
    apply ULift.ext
    apply (jzero _).resolve_left
    intro h
    apply x.property
    intro s
    rw [Subsingleton.elim s t]
    exact ULift.ext h
  constructor
  intro x y
  apply Subtype.ext
  apply (simplexEquiv _ _).injective
  ext t : 1
  exact (only x t).trans (only y t).symm

def outsidePoint : Outside basePair.{u} 0 :=
  ⟨(simplexEquiv _ _).symm (ContinuousMap.const _ (ULift.up (unit 0) : T.{u} 0)),by
    intro h
    have h₀ := h Classical.ofNonempty
    rw [Equiv.apply_symm_apply] at h₀
    exact OnePoint.coe_ne_infty _ (congrArg (fun v : T.{u} 0 => v.down)
      (show (ULift.up (unit 0) : T.{u} 0) = base 0 from h₀))⟩

def zeroChains : ((red (S.{u} 0)).X 0) ≃ₗ[ℤ] ℤ := by
  have := outside_single.{u}
  let e := (P202.RelativeSingularChains.quotient_coordinates ℤ ℤ basePair.{u} 0).choose
  exact (ordinaryDegreeIso ℤ ℤ basePair.{u} 0).toLinearEquiv.trans
    (e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ outsidePoint))

theorem bottom_boundary :
    (complex ℤ ℤ basePair.{u}.space).d 1 0 = 0 := by
  have : Finite (J 0 0) := Set.finite_univ_iff.mp (by
    apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
    intro j _
    exact jzero j)
  have : DiscreteTopology basePair.{u}.space := inferInstanceAs (DiscreteTopology (T.{u} 0))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change boundary ℤ ℤ basePair.space 0 x = 0
  induction x using Finsupp.induction with
  | zero => exact map_zero _
  | single_add s m x _ _ h =>
    have hs : face (0 : Fin 2) s = face (1 : Fin 2) s := by
      apply (simplexEquiv _ _).injective
      rw [P202.SingularChains.simplexEquiv_face,P202.SingularChains.simplexEquiv_face]
      ext t : 1
      exact PreconnectedSpace.constant inferInstance (simplexEquiv _ _ s).continuous
    rw [map_add,h,P202.SingularChains.boundary_single]
    rw [add_zero]
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • Finsupp.single (face j s) m) = (0 : Simplex basePair.space 0 →₀ ℤ)
    simp only [Fin.sum_univ_two,hs,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,add_neg_cancel]

theorem bottom_relative :
    (red (S.{u} 0)).d 1 0 = 0 := by
  let P := basePair.{u}
  have h : (nonnegative ℤ ℤ P).d 1 0 = 0 := by
    let p := projection (chainFunctor ℤ ℤ) P
    rw [← cancel_epi (p.f 1), p.comm, bottom_boundary,zero_comp,comp_zero]
  have e := P202.RelativeSingularChains.ordinary_boundary ℤ ℤ P 0
  rw [h] at e
  exact (cancel_epi (ordinaryDegreeIso ℤ ℤ P 1).inv).mp
    ((cancel_mono (ordinaryDegreeIso ℤ ℤ P 0).hom).mp (by
      rw [Category.assoc,comp_zero,zero_comp]
      exact e))

def baseCoeff (B : Type u) [AddCommGroup B] : B ≃+ H B 0 := by
  let K := (cov B).obj (red (S.{u} 0))
  let T := P202Specs.UniversalCoefficientsHomology.tensorFunctor.{0,u,u} ℤ B
  have h₁ : K.d 1 0 = 0 := by
    change T.map ((red (S.{u} 0)).d 1 0) = 0
    rw [bottom_relative,CategoryTheory.Functor.map_zero]
  have h₀ : K.d 0 (-1) = 0 := by
    change T.map ((red (S.{u} 0)).d 0 (-1)) = 0
    have hz := (P202.RelativeSingularChains.ordinary_negative ℤ ℤ basePair.{u} (-1)
      (by decide)).1
    rw [hz.eq_of_tgt ((red (S.{u} 0)).d 0 (-1)) 0,CategoryTheory.Functor.map_zero]
  let ec : K.X 0 ≅ K.homology 0 :=
    (K.iCyclesIso 0 (-1) (by simp) h₀).symm ≪≫ K.isoHomologyπ 1 0 (by simp) h₁
  let et : (K.X 0) ≃ₗ[ℤ] B := (zeroChains.{u}.rTensor B).trans (TensorProduct.lid ℤ B)
  exact (et.symm.trans ec.toLinearEquiv).toAddEquiv

theorem assembly_of_positive
    (diag : ∀ (B : Type u) [AddCommGroup B] n,
      Function.Bijective (fundamental (B := B) (n+1))) :
    LinearizeSpec.assembly.{u} := by
  intro B inst h
  have hd : ∀ n, Function.Bijective (fundamental (B := B) n) := by
    rintro (_|n)
    · exact seed_bijective B
    · exact diag B n
  let d := fun n => (suspension_data B n).some
  let c := identifyH d (baseCoeff B)
  let e := fun n => (detecting (hd n)).trans (c n).toEquiv
  refine ⟨e,?_,?_⟩
  · intro n
    constructor
    · intro j a b
      exact (congrArg (c n) (detecting_pi (hd n) j a b)).trans (map_add _ _ _)
    · intro a b z hz
      exact (congrArg (c n) (detecting_add (hd n) a b z hz)).trans (map_add _ _ _)
  · intro n
    refine ⟨(d n).p,(d n).q,sphereStep n,(d n).k,(d n).boundary,
      (d n).commutes,fun _ _ => rfl,(d n).delta,?_⟩
    intro a z hz
    refine (suspendCoeff_delta (d n) z).symm.trans ?_
    exact (congrArg (suspendCoeff (d n)) hz).trans (congrArg (c (n+1))
      (detecting_step hd n a).symm)
end Suspension

namespace Real
open CartesianMonoidalCategory MonoidalCategory Opposite
open KTheoryFoundations.Topology (realizationProduct exists_simplexMap_eq simplexMapNaturality)
open KTheoryFoundations.TopologyModelSpec (simplexMap compactlyGeneratedProduct)
set_option backward.isDefEq.respectTransparency false
abbrev R (X : SSet.{u}) := SSet.toTop.obj X

theorem chart_eq {X : SSet.{u}} (n : SimplexCategoryᵒᵖ) (x : X.obj n) (t : Δ n) :
    atSimplex X n x t = simplexMap x (ULift.up t) := by
  rfl

theorem chart_map {X Y : SSet.{u}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (x : X.obj n)
    (t : Δ n) :
    SSet.toTop.map f (atSimplex X n x t) = atSimplex Y n (f.app n x) t := by
  rw [chart_eq,chart_eq]
  exact CategoryTheory.congr_fun (simplexMapNaturality f x) (ULift.up t)

theorem chart_surj (X : SSet.{u}) (z : R X) :
    ∃ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (t : Δ n), atSimplex X n x t = z := by
  obtain ⟨n,x,⟨t⟩,h⟩ := exists_simplexMap_eq X z
  exact ⟨op n,x,t,(chart_eq _ _ _).trans h⟩

def pairIso (X Y : SSet.{u}) : R (X ⊗ Y) ≅ compactlyGeneratedProduct (R X) (R Y) :=
  (realizationProduct X Y).choose

def pair {X Y : SSet.{u}} (x : R X) (y : R Y) : R (X ⊗ Y) :=
  (pairIso X Y).inv (x,y)

theorem pair_chart {X Y : SSet.{u}} (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) (y : Y.obj n) (t : Δ n) :
    pair (atSimplex X n x t) (atSimplex Y n y t) =
    atSimplex (X ⊗ Y) n (x,y) t := by
  apply (TopCat.homeoOfIso (pairIso X Y)).injective
  change (pairIso X Y).hom ((pairIso X Y).inv _) = (pairIso X Y).hom _
  rw [Iso.inv_hom_id_apply]
  exact ((realizationProduct X Y).choose_spec _).trans
    (congrArg₂ Prod.mk (chart_map (fst X Y) n (x,y) t) (chart_map (snd X Y) n (x,y) t)) |>.symm

variable (B) (p : pt ⟶ K)
abbrev A := simplicialSums B p

def plus : A B p ⊗ A B p ⟶ A B p where
  app n := ↾fun v => (show SumAt B (star p n) from v.1) + (show SumAt B (star p n) from v.2)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro v
    exact (map_add (push B (star p m) (star p n) (K.map f)) (show SumAt B (star p m) from v.1) (show SumAt B (star p m) from v.2)).symm

def letter (b : B) : K ⟶ A B p where
  app n := ↾fun x => symbol B (star p n) x b
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (push_symbol B _ _ _ (star_map p f) x b).symm

def zeroMap : pt ⟶ A B p where
  app n := ↾fun _ => (0 : SumAt B (star p n))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro v
    exact (map_zero (push B (star p m) (star p n) (K.map f))).symm

theorem simultaneous {X Y : SSet.{u}} (x : R X) (y : R Y) :
    ∃ (n : SimplexCategoryᵒᵖ) (v : X.obj n) (w : Y.obj n) (t : Δ n),
      atSimplex X n v t = x ∧ atSimplex Y n w t = y := by
  obtain ⟨n,⟨v,w⟩,t,h⟩ := chart_surj _ (pair x y)
  have he := (realizationProduct X Y).choose_spec (atSimplex (X ⊗ Y) n (v,w) t)
  rw [chart_map,chart_map] at he
  have hz : (pairIso X Y).hom (atSimplex (X ⊗ Y) n (v,w) t) = (x,y) := by
    rw [h]
    exact Iso.inv_hom_id_apply _ _
  exact ⟨n,v,w,t,congrArg Prod.fst (he.symm.trans hz),congrArg Prod.snd (he.symm.trans hz)⟩

def Carrier : Type u := R (A B p)
instance : TopologicalSpace (Carrier B p) := (R (A B p)).str
instance : Zero (Carrier B p) := ⟨(realization _ (zeroMap B p)).point⟩
instance : Add (Carrier B p) :=
  ⟨fun x y => SSet.toTop.map (plus B p) (pair (X := A B p) (Y := A B p) x y)⟩

def sheet (n : SimplexCategoryᵒᵖ) (t : Δ n) (v : SumAt B (star p n)) : Carrier B p :=
  atSimplex (A B p) n v t

@[simp] theorem sheet_zero (n : SimplexCategoryᵒᵖ) (t : Δ n) : sheet B p n t 0 = 0 :=
  simplex_star (zeroMap B p) n t

theorem sheet_add (n : SimplexCategoryᵒᵖ) (t : Δ n) (v w : SumAt B (star p n)) :
    sheet B p n t (v+w) = sheet B p n t v + sheet B p n t w := by
  change _ = SSet.toTop.map (plus B p)
    (pair (atSimplex (A B p) n v t) (atSimplex (A B p) n w t))
  rw [pair_chart,chart_map]
  rfl

theorem three (x y z : Carrier B p) :
    ∃ (n : SimplexCategoryᵒᵖ) (t : Δ n) (a b c : SumAt B (star p n)),
      sheet B p n t a = x ∧ sheet B p n t b = y ∧ sheet B p n t c = z := by
  let U := A B p
  obtain ⟨n,⟨a,b⟩,c,t,h,k⟩ := simultaneous (X := U ⊗ U) (Y := U)
    (pair (X := U) (Y := U) x y) z
  have he := (realizationProduct U U).choose_spec (atSimplex (U ⊗ U) n (a,b) t)
  rw [chart_map,chart_map] at he
  have hz : (pairIso U U).hom (atSimplex (U ⊗ U) n (a,b) t) = (x,y) := by
    rw [h]
    exact Iso.inv_hom_id_apply _ _
  exact ⟨n,t,a,b,c,congrArg Prod.fst (he.symm.trans hz),congrArg Prod.snd (he.symm.trans hz),k⟩

instance : AddCommMonoid (Carrier B p) where
  add_assoc x y z := by
    obtain ⟨n,t,a,b,c,rfl,rfl,rfl⟩ := three B p x y z
    simp only [← sheet_add,add_assoc]
  add_comm x y := by
    obtain ⟨n,t,a,b,_,rfl,rfl,_⟩ := three B p x y 0
    rw [← sheet_add, ← sheet_add, add_comm]
  zero_add x := by
    obtain ⟨n,t,a,_,_,rfl,_⟩ := three B p x 0 0
    exact (congrArg (· + sheet B p n t a) (sheet_zero B p n t).symm).trans
      ((sheet_add B p n t 0 a).symm.trans (congrArg _ (zero_add a)))
  add_zero x := by
    obtain ⟨n,t,a,_,_,rfl,_⟩ := three B p x 0 0
    exact (congrArg (sheet B p n t a + ·) (sheet_zero B p n t).symm).trans
      ((sheet_add B p n t a 0).symm.trans (congrArg _ (add_zero a)))
  nsmul := nsmulRec

def gen (x : R K) : B →+ Carrier B p where
  toFun b := SSet.toTop.map (letter B p b) x
  map_zero' := by
    obtain ⟨n,a,t,rfl⟩ := chart_surj K x
    rw [chart_map]
    change sheet B p n t (symbol B (star p n) a 0) = 0
    rw [map_zero,sheet_zero]
  map_add' b c := by
    obtain ⟨n,a,t,rfl⟩ := chart_surj K x
    rw [chart_map,chart_map,chart_map]
    change sheet B p n t (symbol B (star p n) a (b+c)) =
      sheet B p n t (symbol B (star p n) a b) + sheet B p n t (symbol B (star p n) a c)
    rw [map_add,sheet_add]

theorem gen_chart (n : SimplexCategoryᵒᵖ) (a : K.obj n) (t : Δ n) (b : B) :
    gen B p (atSimplex K n a t) b = sheet B p n t (symbol B (star p n) a b) :=
  chart_map (letter B p b) n a t

theorem gen_base (b : B) : gen B p (realization K p).point b = 0 := by
  let n := op (SimplexCategory.mk 0)
  let t : Δ n := Classical.ofNonempty
  rw [← simplex_star p n t,gen_chart,symbol_base]
  exact sheet_zero B p n t

def lift : SumAt B (realization K p).point →+ Carrier B p :=
  Finsupp.liftAddHom fun x => gen B p x.val

theorem lift_symbol (x : realization K p) (b : B) :
    lift B p (symbol B (realization K p).point x b) = gen B p x b := by
  by_cases hx : x = (realization K p).point
  · subst x
    rw [gen_base,symbol_base]
    exact map_zero _
  rw [symbol_ne B _ _ hx,lift,Finsupp.liftAddHom_apply_single]

theorem lift_chart (n : SimplexCategoryᵒᵖ) (v : SumAt B (star p n)) (t : Δ n) :
    lift B p (evalSimplex B p n v t) = sheet B p n t v := by
  let f : K.obj n → realization K p := fun a => atSimplex K n a t
  change lift B p (push B (star p n) (realization K p).point f v) = _
  induction v using Finsupp.induction with
  | zero => rw [map_zero,map_zero,sheet_zero]
  | single_add i b v _ _ ih =>
    rw [map_add,map_add,ih,sheet_add,← symbol_ne B (star p n) i.val i.property]
    rw [push_symbol B (star p n) (realization K p).point f (simplex_star p n t),lift_symbol]
    exact congrArg (· + sheet B p n t v) (gen_chart B p n i.val t b)

theorem lift_left : Function.LeftInverse
    (show linear B (realization K p) → R (A B p) from lift B p) (comparison B p) := by
  intro x
  obtain ⟨n,v,t,rfl⟩ := chart_surj _ x
  rw [comparison_apply]
  exact lift_chart B p n v t

theorem lift_right : Function.RightInverse
    (show linear B (realization K p) → R (A B p) from lift B p) (comparison B p) := by
  intro v
  change comparison B p (lift B p v) = v
  induction (show SumAt B (realization K p).point from v) using Finsupp.induction with
  | zero =>
    rw [map_zero]
    let n := op (SimplexCategory.mk 0)
    let t : Δ n := Classical.ofNonempty
    rw [← sheet_zero B p n t]
    exact (comparison_apply B p n _ t).trans (map_zero (push B (star p n) (realization K p).point (fun x => atSimplex K n x t)))
  | single_add i b v _ _ ih =>
    rw [map_add,← symbol_ne B _ i.val i.property,lift_symbol]
    obtain ⟨n,t,x,y,_,hx,hy,_⟩ := three B p (gen B p i.val b) (lift B p v) 0
    have hx' : comparison B p (gen B p i.val b) = symbol B (realization K p).point i.val b := by
      obtain ⟨m,a,u,ha⟩ := chart_surj K i.val
      rw [← ha,gen_chart]
      exact (comparison_apply B p m _ u).trans
        (push_symbol B (star p m) (realization K p).point (fun z => atSimplex K m z u)
          (simplex_star p m u) a b)
    rw [← hx,← hy,← sheet_add]
    have he : ∀ z, comparison B p (sheet B p n t z) =
        push B (star p n) (realization K p).point (fun a => atSimplex K n a t) z :=
      fun z => comparison_apply B p n z t
    rw [he,map_add,← he,← he,hx,hy,hx',ih]

theorem add_cont (D : CompHaus.{u}) (f g : D → Carrier B p)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => f z + g z) := by
  let Z := R (A B p)
  let a : D → compactlyGeneratedProduct Z Z := fun z => (f z,g z)
  have ha : Continuous a :=
    @continuous_to_kification (Z × Z) _ D ⟨fun z => (f z,g z),hf.prodMk hg⟩
  exact (SSet.toTop.map (plus B p)).hom.continuous.comp
    ((pairIso _ _).inv.hom.continuous.comp ha)

theorem word_cont (D : CompHaus.{u}) (s : Shape B) (w : D → Fin s.1 → R K)
    (hw : Continuous w) :
    Continuous (fun z => lift B p (evaluate B (realization K p).point ⟨s,w z⟩)) := by
  have cont (T : Finset (Fin s.1)) :
      Continuous (fun z => ∑ i ∈ T, gen B p (w z i) (s.2 i)) := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert j T hj ih =>
      simp only [Finset.sum_insert hj]
      exact add_cont B p D _ _
        ((SSet.toTop.map (letter B p (s.2 j))).hom.continuous.comp
          ((continuous_apply j).comp hw)) ih
  apply (cont Finset.univ).congr
  intro z
  simp only [evaluate,map_sum,lift_symbol]

theorem lift_cont : Continuous (X := linear B (realization K p)) (Y := Carrier B p) (lift B p) := by
  classical
  change Continuous[coinduced (evaluate B (realization K p).point)
    (compactlyGenerated.{u} (Words B (R K))), inferInstance] (lift B p)
  apply continuous_coinduced_dom.mpr
  refine @continuous_from_compactlyGenerated.{u} (Words B (R K)) (Carrier B p) _ _
    (lift B p ∘ evaluate B (realization K p).point) ?_
  intro D f
  apply continuous_iff_continuousAt.mpr
  intro z
  let s := (f z).1
  let proj : Words B (R K) → Fin s.1 → R K :=
    fun ⟨i,w⟩ => if h : i = s then h ▸ w else fun _ => (realization K p).point
  have hc : Continuous proj := by
    apply continuous_sigma
    intro j
    by_cases h : j = s
    · subst j
      simp only [proj,dite_eq_left rfl]
      exact continuous_id
    · simp only [proj,dite_eq_right h]
      exact continuous_const
  apply (word_cont B p D s _ (hc.comp f.continuous)).continuousAt.congr
  have hne : ∀ᶠ y in 𝓝 z, f y ∈ Set.range (Sigma.mk s) :=
    (isOpen_range_sigmaMk.preimage f.continuous).eventually_mem ⟨(f z).2,rfl⟩
  filter_upwards [hne] with y hy
  obtain ⟨w,hw⟩ := hy
  have hp : proj ⟨s,w⟩ = w := by simp [proj]
  change lift B p (evaluate B (realization K p).point ⟨s,proj (f y)⟩) =
    lift B p (evaluate B (realization K p).point (f y))
  rw [← hw,hp]

def homeo : R (A B p) ≃ₜ linear B (realization K p) where
  toFun := comparison B p
  invFun := lift B p
  left_inv := lift_left B p
  right_inv := lift_right B p
  continuous_toFun := (comparison B p).hom.continuous
  continuous_invFun := lift_cont B p
end Real

theorem realization_comparison (B : Type u) [AddCommGroup B] (X : SSet.{u}) (p : pt ⟶ X) :
    let Y := realization X p
    ∃ (U : SSet.{u}) (d : ∀ n, U.obj n ≃ SumAt B (star p n))
        (h : SSet.toTop.obj U ≃ₜ linear B Y),
      (∀ {m n} (f : m ⟶ n) (a : U.obj m),
        d n (U.map f a) = push B _ _ (X.map f) (d m a)) ∧
      ∀ n (a : U.obj n) t, h (atSimplex U n a t) =
        push B (star p n) Y.point (fun x => atSimplex X n x t) (d n a) :=
  ⟨simplicialSums B p,fun _ => Equiv.refl _,Real.homeo B p,fun _ _ => rfl,
    comparison_apply B p⟩


namespace Real

set_option backward.isDefEq.respectTransparency false
variable (B) (p : pt ⟶ K)

/-- Degreewise reduced sums as a simplicial module. Forgetting to sets
recovers the simplicial object used in the realization comparison. -/
def moduleSums : SimplicialObject (ModuleCat.{u} ℤ) where
  obj n := ModuleCat.of ℤ (SumAt B (star p n))
  map {m n} f := ModuleCat.ofHom (push B (star p m) (star p n) (K.map f)).toIntLinearMap
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((A B p).map_id m) x
  map_comp {l m n} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom ((A B p).map_comp f g) x

theorem forget_module :
    moduleSums B p ⋙ forget (ModuleCat.{u} ℤ) = A B p := by
  rfl

def addEquiv : SumAt B (realization K p).point ≃+ Carrier B p :=
  { lift B p with
    invFun := comparison B p
    left_inv := lift_right B p
    right_inv := lift_left B p }

def linearSpace := linear B (realization K p)
def realizedSpace := based (Carrier B p) 0

def toReal : BasedMap (linearSpace B p) (realizedSpace B p) :=
  ⟨⟨lift B p,lift_cont B p⟩,map_zero (lift B p)⟩

def fromReal : BasedMap (realizedSpace B p) (linearSpace B p) :=
  ⟨⟨comparison B p,(homeo B p).continuous⟩,map_zero (addEquiv B p).symm⟩

def piReal (i : ℕ) :
    Spaces.pi i (linearSpace B p) ≃ Spaces.pi i (realizedSpace B p) where
  toFun := onPi (toReal B p) i
  invFun := onPi (fromReal B p) i
  left_inv := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => lift_right B p (a t)
  right_inv := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => lift_left B p (a t)

def realizedSum (a b : CubicalLoop i (realizedSpace B p)) :
    CubicalLoop i (realizedSpace B p) := by
  let D := CompHaus.of (ULift.{u} (Fin i → I))
  have h := add_cont B p D (fun t => a t.down) (fun t => b t.down)
    (a.val.continuous.comp continuous_uliftDown) (b.val.continuous.comp continuous_uliftDown)
  refine ⟨⟨_,h.comp continuous_uliftUp⟩,?_⟩
  intro t ht
  change (show Carrier B p from a t) + (show Carrier B p from b t) = _
  rw [GenLoop.boundary a t ht,GenLoop.boundary b t ht]
  exact zero_add (0 : Carrier B p)

theorem realizedSum_trans (j : Fin i) (a b : CubicalLoop i (realizedSpace B p)) :
    GenLoop.Homotopic (GenLoop.transAt j a b) (realizedSum B p a b) := by
  have : Nonempty (Fin i) := ⟨j⟩
  have h₁ : GenLoop.Homotopic (GenLoop.transAt j a GenLoop.const) a :=
    Quotient.exact ((HomotopyGroup.mul_spec (i := j) (p := GenLoop.const) (q := a)).symm.trans
      (one_mul _))
  have h₂ : GenLoop.Homotopic (GenLoop.transAt j GenLoop.const b) b :=
    Quotient.exact ((HomotopyGroup.mul_spec (i := j) (p := b) (q := GenLoop.const)).symm.trans
      (mul_one _))
  obtain ⟨H⟩ := h₁
  obtain ⟨J⟩ := h₂
  let D := CompHaus.of (ULift.{u} (I × (Fin i → I)))
  have h := add_cont B p D (fun t => H t.down) (fun t => J t.down)
    (H.continuous.comp continuous_uliftDown) (J.continuous.comp continuous_uliftDown)
  have h₀ (t : Fin i → I) :
      (show Carrier B p from H (0,t)) + (show Carrier B p from J (0,t)) =
        GenLoop.transAt j a b t := by
    refine (congrArg₂ (fun x y : Carrier B p => x + y) (H.map_zero_left t) (J.map_zero_left t)).trans ?_
    simp only [GenLoop.transAt,GenLoop.copy,GenLoop.mk_apply,GenLoop.const_apply,
      ContinuousMap.coe_mk]
    split
    · exact add_zero (show Carrier B p from a _)
    · exact zero_add (show Carrier B p from b _)
  refine ⟨{
    toFun := fun t => (show Carrier B p from H t) + (show Carrier B p from J t)
    continuous_toFun := h.comp continuous_uliftUp
    map_zero_left := h₀
    map_one_left := fun t => congrArg₂ (fun x y : Carrier B p => x + y)
      (H.map_one_left t) (J.map_one_left t)
    prop' := fun s t ht => ?_ }⟩
  exact (congrArg₂ (fun x y : Carrier B p => x + y)
    ((H.eq_fst s ht).trans (H.map_zero_left t).symm)
    ((J.eq_fst s ht).trans (J.map_zero_left t).symm)).trans (h₀ t)
end Real

/-- The remaining homology comparison may be made on the realized
simplicial group with its pointwise sum, including degree zero. -/
theorem simplicial_of_realized_homology
    (hom : ∀ (B : Type u) [AddCommGroup B] (X : SSet.{u}) (p : pt ⟶ X) (i : ℕ),
      ∃ e : Spaces.pi i (Real.realizedSpace B p) ≃
          ((reducedNorm B p).homology i : ModuleCat ℤ),
        ∀ a b : CubicalLoop i (Real.realizedSpace B p),
          e ⟦Real.realizedSum B p a b⟧ = e ⟦a⟧ + e ⟦b⟧) :
    LinearizeSpec.simplicial.{u} := by
  intro B inst X p
  refine ⟨realization_comparison B X p,?_⟩
  intro i
  obtain ⟨e,he⟩ := hom B X p i
  let f := Real.toReal B p
  refine ⟨(Real.piReal B p i).trans e,?_,?_⟩
  · intro j a b
    change e ⟦mapLoop f (GenLoop.transAt j a b)⟧ = _
    exact (congrArg e (Quotient.sound
      (show GenLoop.Homotopic (mapLoop f (GenLoop.transAt j a b))
        (Real.realizedSum B p (mapLoop f a) (mapLoop f b)) by
          erw [mapLoop_transAt f j a b]
          exact Real.realizedSum_trans B p j _ _))).trans (he _ _)
  · intro a b c hc
    have h : mapLoop f c = Real.realizedSum B p (mapLoop f a) (mapLoop f b) := by
      apply GenLoop.ext
      intro t
      exact (congrArg (Real.lift B p) (hc t)).trans (map_add _ _ _)
    exact (congrArg (fun d : CubicalLoop i (Real.realizedSpace B p) => e ⟦d⟧) h).trans (he _ _)

end IndexGeometry.TOP05.Linearize
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains
open P202Specs.UniversalCoefficientsHomology (tensorFunctor)
open AlgebraicTopology
namespace IndexGeometry.TOP05.Linearize.Chains
open LinearizeSpec
open OrdinarySpec (cov normChains)
universe u
set_option backward.isDefEq.respectTransparency false
variable (B : Type u) [AddCommGroup B] {K : SSet.{u}} (p : pt ⟶ K)

/- Removing the basepoint splits off the complement of the constant simplicial map. -/
abbrev fullSums (X : SSet.{u}) := X ⋙ finsuppFunctor ℤ B
def proj {X : Type u} (x : X) : (X →₀ B) →+ SumAt B x :=
  Finsupp.liftAddHom (symbol B x)

def incl {X : Type u} (x : X) : SumAt B x →+ (X →₀ B) :=
  Finsupp.liftAddHom (fun z => Finsupp.singleAddHom z.val - Finsupp.singleAddHom x)

lemma incl_symbol {X : Type u} (x y : X) (b : B) :
    incl B x (symbol B x y b) = Finsupp.single y b - Finsupp.single x b := by
  by_cases h : y = x
  · subst y; simp
  rw [symbol_ne B _ _ h, incl, Finsupp.liftAddHom_apply_single]; rfl

def project : fullSums B K ⟶ Real.moduleSums B p where
  app n := ModuleCat.ofHom (proj B (star p n)).toIntLinearMap
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro z
    change proj B (star p n) (Finsupp.mapDomain (K.map f) (show K.obj m →₀ B from z)) =
      push B _ _ (K.map f) (proj B (star p m) z)
    induction (show K.obj m →₀ B from z) using Finsupp.induction with
    | zero => simp
    | single_add i b a _ _ ih =>
      rw [Finsupp.mapDomain_add,map_add,map_add,map_add,ih,Finsupp.mapDomain_single,
        proj, Finsupp.liftAddHom_apply_single,proj,Finsupp.liftAddHom_apply_single,
        push_symbol B _ _ _ (star_map p f)]

def sectionMap : Real.moduleSums B p ⟶ fullSums B K where
  app n := ModuleCat.ofHom (incl B (star p n)).toIntLinearMap
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro z
    change incl B (star p n) (push B _ _ (K.map f) (show SumAt B (star p m) from z)) =
      Finsupp.mapDomain (K.map f) (incl B (star p m) z)
    induction (show SumAt B (star p m) from z) using Finsupp.induction with
    | zero => simp
    | single_add i b a _ _ ih =>
      rw [map_add,map_add,map_add,Finsupp.mapDomain_add,ih,
        ← symbol_ne B _ _ i.property,push_symbol B _ _ _ (star_map p f),
        incl_symbol,incl_symbol,Finsupp.mapDomain_sub,Finsupp.mapDomain_single,
        Finsupp.mapDomain_single,star_map]

lemma section_project : sectionMap B p ≫ project B p = 𝟙 _ := by
  ext n z
  change proj B (star p n) (incl B (star p n) (show SumAt B (star p n) from z)) = z
  induction (show SumAt B (star p n) from z) using Finsupp.induction with
  | zero => simp
  | single_add i b a _ _ ih =>
    rw [map_add,map_add, ih, ← symbol_ne B _ _ i.property,incl_symbol,map_sub]
    simp [proj]

def collapse (X : SSet.{u}) : X ⟶ pt where
  app n := ↾fun _ => Classical.ofNonempty
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3; exact @Subsingleton.elim (Fin 1) _ _ _

lemma split_point : p ≫ collapse K = 𝟙 _ := by
  ext

abbrev fullFunctor := (SimplicialObject.whiskering _ _).obj (finsuppFunctor.{0,u,u} ℤ B)

lemma project_section : project B p ≫ sectionMap B p =
    𝟙 _ - (fullFunctor B).map (collapse K ≫ p) := by
  ext n z
  change incl B (star p n) (proj B (star p n) (show K.obj n →₀ B from z)) =
    (show K.obj n →₀ B from z) - Finsupp.mapDomain (fun _ => star p n) (show K.obj n →₀ B from z)
  induction (show K.obj n →₀ B from z) using Finsupp.induction with
  | zero => simp
  | single_add i b a _ _ ih =>
    rw [map_add,map_add, ih,Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      proj, Finsupp.liftAddHom_apply_single,incl_symbol]
    abel

open scoped TensorProduct
open Classical
abbrev T := tensorFunctor.{0,u,u} ℤ B
lemma tensor_single {X : Type u} (x : X) (r : ℤ) (b : B) :
    TensorProduct.finsuppScalarLeft ℤ B X (Finsupp.single x r ⊗ₜ[ℤ] b) =
      Finsupp.single x (r • b) := by
  classical
  ext i
  by_cases h : x = i <;> simp [h]

def tensorIso : finsuppFunctor.{0,0,u} ℤ ℤ ⋙ T B ≅ finsuppFunctor.{0,u,u} ℤ B :=
  NatIso.ofComponents (fun X => (TensorProduct.finsuppScalarLeft ℤ B X).toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change TensorProduct.finsuppScalarLeft ℤ B Y
      ((Finsupp.lmapDomain ℤ ℤ f).rTensor B z) =
      Finsupp.lmapDomain B ℤ f (TensorProduct.finsuppScalarLeft ℤ B X z)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x b =>
      induction x using Finsupp.induction with
      | zero => simp
      | single_add i r x _ _ ih =>
        rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,ih,
          LinearMap.rTensor_tmul, Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
          tensor_single,tensor_single,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single])

abbrev Mod := ModuleCat.{u} ℤ
abbrev Alt := alternatingFaceMapComplex Mod.{u}
abbrev extZ := (degreeEmbedding 0).extendFunctor Mod.{u}
abbrev TN := (T B).mapHomologicalComplex (ComplexShape.down ℕ)

def tensorSimp : Ordinary.L.{u} ⋙ (SimplicialObject.whiskering _ _).obj (T B) ≅
    fullFunctor B :=
  NatIso.ofComponents (fun X => Functor.isoWhiskerLeft X (tensorIso B)) (by
    intro X Y f
    ext n : 1
    exact (tensorIso B).hom.naturality (f.app n))

def tensorAlt : Ordinary.R.{u} ⋙ TN B ≅ fullFunctor B ⋙ Alt :=
  Functor.isoWhiskerLeft Ordinary.L (alternatingFaceMapComplexCompMapHomologicalComplexIso (T B))
    ≪≫ Functor.isoWhiskerRight (tensorSimp B) Alt

abbrev NatCh := ChainComplex Mod.{u} ℕ
lemma emb_eq (i : ℕ) : (degreeEmbedding 0).f i = (i : ℤ) := by
  change (0 : ℤ) + i = i; omega

lemma neg_zero (C : NatCh.{u}) (i : ℤ) (hi : i < 0) :
    IsZero ((extZ.obj C).X i) :=
  isZero_extend_X C (degreeEmbedding 0) i (by intro n; rw [emb_eq]; omega)

/- Coefficient change commutes with extension by zero. -/
def switchAt (C : NatCh.{u}) (i : ℤ) :
    ((cov B).obj (extZ.obj C)).X i ≅ (extZ.obj ((TN B).obj C)).X i :=
  if h : 0 ≤ i then
    let e : (degreeEmbedding 0).f i.toNat = i := (emb_eq _).trans (Int.toNat_of_nonneg h)
    (T B).mapIso (C.extendXIso _ e) ≪≫ (((TN B).obj C).extendXIso _ e).symm
  else ((T B).map_isZero (neg_zero C i (by omega))).iso (neg_zero _ i (by omega))

lemma switch_nat (C : NatCh.{u}) (i : ℕ) :
    switchAt B C i = (T B).mapIso (C.extendXIso _ (emb_eq i)) ≪≫
      (((TN B).obj C).extendXIso _ (emb_eq i)).symm := by
  simp [switchAt]

def switchIso : extZ.{u} ⋙ cov B ≅ TN B ⋙ extZ :=
  NatIso.ofComponents (fun C => Hom.isoOfComponents (switchAt B C) (by
    intro i j _
    by_cases hi : 0 ≤ i
    · by_cases hj : 0 ≤ j
      · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hi
        obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
        rw [switch_nat,switch_nat]
        change _ ≫ (((TN B).obj C).extend (degreeEmbedding 0)).d i j =
          (T B).map ((C.extend (degreeEmbedding 0)).d i j) ≫ _
        rw [extend_d_eq _ _ (emb_eq i) (emb_eq j), extend_d_eq _ _ (emb_eq i) (emb_eq j)]
        simp [TN]
      · exact (neg_zero ((TN B).obj C) j (by omega)).eq_of_tgt _ _
    · exact ((T B).map_isZero (neg_zero C i (by omega))).eq_of_src _ _)) (by
    intro C D f
    ext i : 1
    by_cases hi : 0 ≤ i
    · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change (T B).map ((extendMap f (degreeEmbedding 0)).f i) ≫ (switchAt B D i).hom =
        (switchAt B C i).hom ≫ (extendMap ((TN B).map f) (degreeEmbedding 0)).f i
      rw [switch_nat,switch_nat,extendMap_f _ _ (emb_eq i),extendMap_f _ _ (emb_eq i)]
      simp [TN]
    · exact ((T B).map_isZero (neg_zero C i (by omega))).eq_of_src _ _)

abbrev HZ (i : ℕ) := HomologicalComplex.homologyFunctor Mod.{u} (ComplexShape.down ℤ) (i : ℤ)
abbrev HN (i : ℕ) := HomologicalComplex.homologyFunctor Mod.{u} (ComplexShape.down ℕ) i

def homologyExt (i : ℕ) : extZ.{u} ⋙ HZ i ≅ HN i :=
  NatIso.ofComponents (fun C => C.extendHomologyIso _ (emb_eq i))
    (fun f => extendHomologyIso_hom_naturality f _ (emb_eq i))

lemma inclQuasi (X : SSet.{u}) :
    QuasiIso ((cov B).map (extZ.map (Ordinary.includeN.app X))) := by
  have := Ordinary.normProjective X
  have := Ordinary.rawProjective X
  have hx : QuasiIso (Ordinary.fromN.app X) :=
    (X.homotopyEquivNormalizedChainComplex Ordinary.coeff.{u}).quasiIso_inv
  have h : QuasiIso (Ordinary.includeN.app X) := by
    change QuasiIso (Ordinary.fromN.app X ≫ Ordinary.rawIso.hom.app X)
    infer_instance
  have he := (ChainComplex.quasiIso_iff_of_projective _).mp h
  obtain ⟨e,heq⟩ := (homotopyEquivalences_extendMap_iff _ (degreeEmbedding 0)).mpr he
  change QuasiIso ((cov B).map (extendMap (Ordinary.includeN.app X) (degreeEmbedding 0)))
  rw [← heq]
  exact (Ordinary.isoOfEquiv e B).1

def inclIso (i : ℕ) : normChains.{u} ⋙ cov B ⋙ HZ i ≅ Ordinary.R ⋙ extZ ⋙ cov B ⋙ HZ i := by
  let f := Functor.whiskerRight Ordinary.includeN (extZ ⋙ cov B ⋙ HZ i)
  have (X : SSet.{u}) : IsIso (f.app X) := by
    have := inclQuasi B X
    change IsIso (homologyMap ((cov B).map (extZ.map (Ordinary.includeN.app X))) (i : ℤ))
    infer_instance
  exact NatIso.ofComponents (fun X => asIso (f.app X)) (fun g => f.naturality g)

abbrev coeffH (i : ℕ) := cov.{u,u} B ⋙ HZ i
abbrev simpH (i : ℕ) := Alt.{u} ⋙ HN i

def fullIso (i : ℕ) : normChains.{u} ⋙ coeffH B i ≅ fullFunctor B ⋙ simpH i :=
  inclIso B i ≪≫
  Functor.isoWhiskerLeft Ordinary.R (Functor.isoWhiskerRight (switchIso B) (HZ i)) ≪≫
  Functor.isoWhiskerLeft (Ordinary.R ⋙ TN B) (homologyExt i) ≪≫
  Functor.isoWhiskerRight (tensorAlt B) (HN i)

def normSection : cokernel (normChains.map p) ⟶ normChains.obj K :=
  cokernel.desc _ (𝟙 _ - normChains.map (collapse K ≫ p)) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp,
      ← Category.assoc, split_point, Category.id_comp,sub_self])

lemma proj_normSection : cokernel.π (normChains.map p) ≫ normSection p =
    𝟙 _ - normChains.map (collapse K ≫ p) := by
  exact cokernel.π_desc _ _ _

lemma normSection_proj : normSection p ≫ cokernel.π (normChains.map p) = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π (normChains.map p)),← Category.assoc,proj_normSection,
    Preadditive.sub_comp,Category.id_comp,Functor.map_comp,Category.assoc,
    cokernel.condition,comp_zero,sub_zero, Category.comp_id]

def isoOnSplittings {A C D E : Mod.{u}} (e : A ≅ C)
    (s : D ⟶ A) (q : A ⟶ D) (t : E ⟶ C) (r : C ⟶ E)
    (hs : s ≫ q = 𝟙 _) (ht : t ≫ r = 𝟙 _)
    (h : (q ≫ s) ≫ e.hom = e.hom ≫ (r ≫ t)) : D ≅ E where
  hom := s ≫ e.hom ≫ r
  inv := t ≫ e.inv ≫ q
  hom_inv_id := by
    simp only [Category.assoc]
    rw [← Category.assoc r, ← Category.assoc e.hom, ← h]
    simp [hs]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← Category.assoc q, ← Category.assoc (q ≫ s), h]
    simp [ht]

def reducedIso (i : ℕ) :
    (reducedNorm B p).homology i ≅ (simpH i).obj (Real.moduleSums B p) := by
  refine isoOnSplittings ((fullIso B i).app K)
    ((coeffH B i).map (normSection p))
    ((coeffH B i).map (cokernel.π (normChains.map p)))
    ((simpH i).map (sectionMap B p)) ((simpH i).map (project B p)) ?_ ?_ ?_
  · rw [← Functor.map_comp,normSection_proj,CategoryTheory.Functor.map_id]
    rfl
  · rw [← Functor.map_comp,section_project,CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp,← Functor.map_comp,proj_normSection,project_section,
      Functor.map_sub,Functor.map_sub,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
      Preadditive.sub_comp,Preadditive.comp_sub]
    erw [Category.id_comp]
    exact congrArg (_ - ·) ((fullIso B i).hom.naturality (collapse K ≫ p))

abbrev moore := (normalizedMooreComplex Mod.{u}).obj (Real.moduleSums B p)

/-- Normalization of reduced sums computes the specified reduced chains with coefficients. -/
def mooreIso (i : ℕ) : (moore B p).homology i ≅ (reducedNorm B p).homology i := by
  let e := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Real.moduleSums B p)
  have := e.quasiIso_hom
  exact asIso (homologyMap e.hom i) ≪≫ (reducedIso B p i).symm

open JointGeometry.Spectra.Specs
theorem simplicial_of_moore
    (h : ∀ (B : Type u) [AddCommGroup B] (X : SSet.{u}) (p : pt ⟶ X) (i : ℕ),
      ∃ e : Spaces.pi i (Real.realizedSpace B p) ≃ ((moore B p).homology i : Mod),
        ∀ a b : CubicalLoop i (Real.realizedSpace B p),
          e ⟦Real.realizedSum B p a b⟧ = e ⟦a⟧ + e ⟦b⟧) :
    LinearizeSpec.simplicial.{u} := by
  apply simplicial_of_realized_homology
  intro B inst X p i
  obtain ⟨e,he⟩ := h B X p i
  let f := (mooreIso B p i).toLinearEquiv
  refine ⟨e.trans f.toEquiv, fun a b => ?_⟩
  exact (congrArg f (he a b)).trans (map_add f _ _)

end IndexGeometry.TOP05.Linearize.Chains
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex
open scoped Simplicial
open IndexGeometry.TOP05.SingularMoore (SM M)
namespace IndexGeometry.TOP05.Linearize.Chains
universe u
set_option backward.isDefEq.respectTransparency false
open SingularMoore (forgetN forgetN_inj face_zero forgetN_d normalized_preimage boundary_iff cycle_exists)
variable (X : SM.{u})
abbrev underlying := X ⋙ forget Mod
abbrev free := Ordinary.L.obj (underlying X)

lemma forgetN_map {Y : SM.{u}} (f : X ⟶ Y) (n : ℕ) (z : (M.obj X).X n) :
    forgetN Y n ((M.map f).f n z) = f.app _ (forgetN X n z) := by
  suffices h : (M.map f).f n ≫ forgetN Y n = forgetN X n ≫ f.app _ from
    ConcreteCategory.congr_hom h z
  simp [M, forgetN]

/- This pointed lift need not be additive. It commutes with every face and sends zero to zero. -/
def liftPoint (n : SimplexCategoryᵒᵖ) (x : X.obj n) : (free X).obj n :=
  (Finsupp.single x (1 : ℤ) - Finsupp.single 0 1 : X.obj n →₀ ℤ)

lemma liftPoint_zero (n : SimplexCategoryᵒᵖ) : liftPoint X n 0 = 0 :=
  sub_self (Finsupp.single (0 : X.obj n) (1 : ℤ))

lemma liftPoint_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : X.obj m) :
    (free X).map f (liftPoint X m x) = liftPoint X n (X.map f x) := by
  change Finsupp.mapDomain (X.map f) (_ - _) = _
  rw [Finsupp.mapDomain_sub,Finsupp.mapDomain_single,Finsupp.mapDomain_single,map_zero]
  rfl

lemma exists_lift (n : ℕ) (z : (M.obj X).X n) :
    ∃ w, forgetN (free X) n w = liftPoint X _ (forgetN X n z) := by
  apply normalized_preimage
  cases n with
  | zero => apply Subobject.top_factors
  | succ n =>
    rw [objX_add_one]
    refine (Subobject.finset_inf_factors _).mpr fun i _ => kernelSubobject_factors _ _ ?_
    apply ConcreteCategory.hom_ext
    intro a
    change (free X).δ i.succ (a.down • liftPoint X _ (forgetN X _ z)) = 0
    rw [map_zsmul, SimplicialObject.δ,liftPoint_map,← SimplicialObject.δ_def,
      face_zero,liftPoint_zero,smul_zero]

def liftN (n : ℕ) (z : (M.obj X).X n) := (exists_lift X n z).choose

lemma forget_lift (n : ℕ) (z : (M.obj X).X n) :
    forgetN (free X) n (liftN X n z) = liftPoint X _ (forgetN X n z) :=
  (exists_lift X n z).choose_spec

lemma liftN_zero (n : ℕ) : liftN X n 0 = 0 := by
  apply forgetN_inj
  rw [forget_lift,map_zero,liftPoint_zero,map_zero]

lemma liftN_d (n : ℕ) (z : (M.obj X).X (n+1)) :
    (M.obj (free X)).d (n+1) n (liftN X (n+1) z) = liftN X n ((M.obj X).d (n+1) n z) := by
  apply forgetN_inj
  rw [forgetN_d, forget_lift,forget_lift,forgetN_d,SimplicialObject.δ,liftPoint_map]
  rfl

def eval : free X ⟶ X where
  app n := ModuleCat.ofHom (Finsupp.linearCombination ℤ (id : X.obj n → X.obj n))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro z
    change Finsupp.linearCombination ℤ id (Finsupp.mapDomain (X.map f)
      (show X.obj m →₀ ℤ from z)) = X.map f (Finsupp.linearCombination ℤ id z)
    induction (show X.obj m →₀ ℤ from z) using Finsupp.induction with
    | zero => simp
    | single_add i b a _ _ ih =>
      rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,map_add,map_add,map_add,ih]
      simp

lemma eval_point (n : SimplexCategoryᵒᵖ) (z : X.obj n) :
    (eval X).app n (liftPoint X n z) = z := by
  change Finsupp.linearCombination ℤ id (Finsupp.single z 1 - Finsupp.single 0 1) = z
  simp

lemma eval_lift (n : ℕ) (z : (M.obj X).X n) :
    (M.map (eval X)).f n (liftN X n z) = z := by
  apply forgetN_inj
  rw [forgetN_map,forget_lift,eval_point]

variable {X} {Y : SM.{u}} (f : X ⟶ Y)
abbrev freeMap := Ordinary.L.map (Functor.whiskerRight f (forget Mod))

lemma liftN_map (n : ℕ) (z : (M.obj X).X n) :
    (M.map (freeMap f)).f n (liftN X n z) = liftN Y n ((M.map f).f n z) := by
  apply forgetN_inj
  rw [forgetN_map,forget_lift,forget_lift,forgetN_map]
  change Finsupp.mapDomain (f.app _) (Finsupp.single _ (1 : ℤ) - Finsupp.single 0 1) = _
  rw [Finsupp.mapDomain_sub,Finsupp.mapDomain_single,Finsupp.mapDomain_single,map_zero]
  rfl

lemma eval_natural : freeMap f ≫ eval Y = eval X ≫ f := by
  ext n z
  change Finsupp.linearCombination ℤ id (Finsupp.mapDomain (f.app n)
    (show X.obj n →₀ ℤ from z)) = f.app n (Finsupp.linearCombination ℤ id z)
  induction (show X.obj n →₀ ℤ from z) using Finsupp.induction with
  | zero => simp
  | single_add i b a _ _ ih =>
    rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,map_add,map_add,map_add,ih]
    simp

lemma cycle_lift (X : SM.{u}) (n : ℕ) (z : (M.obj X).cycles n) :
    ∃ w, (M.obj (free X)).iCycles n w = liftN X n ((M.obj X).iCycles n z) := by
  apply cycle_exists
  intro j h
  change j+1 = n at h
  subst n
  have hz : (M.obj X).d (j+1) j ((M.obj X).iCycles (j+1) z) = 0 :=
    ConcreteCategory.congr_hom ((M.obj X).iCycles_d _ _) z
  rw [liftN_d,hz,liftN_zero]

lemma eval_cycle (X : SM.{u}) (n : ℕ) (z : (M.obj X).cycles n)
    (w : (M.obj (free X)).cycles n)
    (hw : (M.obj (free X)).iCycles n w = liftN X n ((M.obj X).iCycles n z)) :
    homologyMap (M.map (eval X)) n ((M.obj (free X)).homologyπ n w) =
      (M.obj X).homologyπ n z := by
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  apply congrArg ((M.obj X).homologyπ n)
  apply (ModuleCat.mono_iff_injective ((M.obj X).iCycles n)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, cyclesMap_i,ConcreteCategory.comp_apply,hw,eval_lift]

lemma eval_surj (X : SM.{u}) (n : ℕ) :
    Function.Surjective (homologyMap (M.map (eval X)) n) := by
  intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((M.obj X).homologyπ n)).mp inferInstance x
  obtain ⟨w,hw⟩ := cycle_lift X n z
  exact ⟨_,eval_cycle X n z w hw⟩

lemma map_inj (n : ℕ) (h : Function.Injective (homologyMap (M.map (freeMap f)) n)) :
    Function.Injective (homologyMap (M.map f) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((M.obj X).homologyπ n)).mp inferInstance x
  obtain ⟨w,hw⟩ := cycle_lift X n z
  rw [← ConcreteCategory.comp_apply,homologyπ_naturality,ConcreteCategory.comp_apply] at hx
  obtain ⟨c,hc⟩ := (boundary_iff _ _ _).mp hx
  rw [← eval_cycle X n z w hw]
  suffices he : (M.obj (free X)).homologyπ n w = 0 by rw [he,map_zero]
  apply h
  rw [map_zero,← ConcreteCategory.comp_apply,homologyπ_naturality,ConcreteCategory.comp_apply,
    boundary_iff]
  refine ⟨liftN Y (n+1) c,?_⟩
  rw [liftN_d,hc,← ConcreteCategory.comp_apply, cyclesMap_i,ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (cyclesMap _ _) _ _,cyclesMap_i,ConcreteCategory.comp_apply,
    hw,liftN_map]

lemma map_surj (n : ℕ) (h : Function.Surjective (homologyMap (M.map (freeMap f)) n)) :
    Function.Surjective (homologyMap (M.map f) n) := by
  intro x
  obtain ⟨y,rfl⟩ := eval_surj Y n x
  obtain ⟨z,rfl⟩ := h y
  refine ⟨homologyMap (M.map (eval X)) n z,?_⟩
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← homologyMap_comp,
    ← homologyMap_comp,← Functor.map_comp,← Functor.map_comp,eval_natural]

/-- A homology isomorphism after taking free integral chains gives one on the simplicial modules themselves. -/
theorem quasiIso_of_free [QuasiIso (M.map (freeMap f))] : QuasiIso (M.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  have h := (ConcreteCategory.isIso_iff_bijective (homologyMap (M.map (freeMap f)) n)).mp inferInstance
  exact ⟨map_inj f n h.1,map_surj f n h.2⟩

end IndexGeometry.TOP05.Linearize.Chains

namespace IndexGeometry.TOP05.Linearize.Real
open LinearizeSpec IndexGeometry.TOP05.Linearize.Chains
universe u
set_option backward.isDefEq.respectTransparency false
variable (B : Type u) [AddCommGroup B] {K : SSet.{u}} (p : pt ⟶ K)

def oppositeMap : A B p ⟶ A B p where
  app n := ↾fun x => -(show SumAt B (star p n) from x)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (map_neg (push B (star p m) (star p n) (K.map f)) (show SumAt B (star p m) from x)).symm

instance : Neg (Carrier B p) := ⟨fun x => SSet.toTop.map (oppositeMap B p) x⟩
instance : AddCommGroup (Carrier B p) where
  neg_add_cancel x := by
    obtain ⟨n,t,a,_,_,rfl,_⟩ := three B p x 0 0
    have h : (SSet.toTop.map (oppositeMap B p) (sheet B p n t a) : Carrier B p) =
        sheet B p n t (-a) := chart_map (oppositeMap B p) n a t
    change (show Carrier B p from SSet.toTop.map (oppositeMap B p) (sheet B p n t a)) + sheet B p n t a = 0
    rw [h,← sheet_add,neg_add_cancel,sheet_zero]
  zsmul := zsmulRec

instance : ContinuousNeg (Carrier B p) :=
  ⟨(SSet.toTop.map (oppositeMap B p)).hom.continuous⟩

def singSub (n : SimplexCategoryᵒᵖ) : AddSubgroup (Δ n → Carrier B p) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' {x y} hx hy := by
    let D := CompHaus.of (ULift.{u} (Δ n))
    exact (add_cont B p D (fun t => x t.down) (fun t => y t.down)
      ((show Continuous x from hx).comp continuous_uliftDown)
      ((show Continuous y from hy).comp continuous_uliftDown)).comp continuous_uliftUp
  neg_mem' {x} hx := (show Continuous x from hx).neg

abbrev singSet := TopCat.toSSet.obj (R (A B p))
abbrev singEval (n : SimplexCategoryᵒᵖ) := TopCat.toSSetObjEquiv (R (A B p)) n

def singEquiv (n : SimplexCategoryᵒᵖ) : (singSet B p).obj n ≃ singSub B p n :=
  (singEval B p n).trans {
    toFun := fun f => ⟨f,f.continuous⟩
    invFun := fun f => ⟨f.val,f.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

abbrev singGroup (n : SimplexCategoryᵒᵖ) : AddCommGroup ((singSet B p).obj n) :=
  (singEquiv B p n).addCommGroup
attribute [local instance] singGroup

lemma sing_add (n : SimplexCategoryᵒᵖ) (x y : (singSet B p).obj n) (t : Δ n) :
    (show Carrier B p from singEval B p n (x+y) t) =
      (show Carrier B p from singEval B p n x t) + (show Carrier B p from singEval B p n y t) := by
  exact congrArg (fun f : singSub B p n => f.val t)
    ((singEquiv B p n).apply_symm_apply (singEquiv B p n x + singEquiv B p n y))

lemma sing_zero (n : SimplexCategoryᵒᵖ) (t : Δ n) :
    (show Carrier B p from singEval B p n 0 t) = 0 := by
  exact congrArg (fun f : singSub B p n => f.val t)
    ((singEquiv B p n).apply_symm_apply 0)

open Convexity
def singularMap {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (singSet B p).obj m →+ (singSet B p).obj n where
  toFun := (singSet B p).map f
  map_zero' := by
    apply (singEval B p n).injective
    apply ContinuousMap.ext; intro t
    exact (sing_zero B p m (StdSimplex.map f.unop t)).trans (sing_zero B p n t).symm
  map_add' x y := by
    apply (singEval B p n).injective
    apply ContinuousMap.ext
    intro t
    exact (sing_add B p m x y (StdSimplex.map f.unop t)).trans
      (sing_add B p n ((singSet B p).map f x) ((singSet B p).map f y) t).symm

def singular : SM.{u} where
  obj n := ModuleCat.of ℤ ((singSet B p).obj n)
  map f := ModuleCat.ofHom (singularMap B p f).toIntLinearMap
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom ((singSet B p).map_id n) z
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom ((singSet B p).map_comp f g) z

def unitAt (n : SimplexCategoryᵒᵖ) : SumAt B (star p n) →+ (singSet B p).obj n where
  toFun := (sSetTopAdj.unit.app (A B p)).app n
  map_zero' := by
    apply (singEval B p n).injective
    apply ContinuousMap.ext
    exact fun t => (sheet_zero B p n t).trans (sing_zero B p n t).symm
  map_add' x y := by
    apply (singEval B p n).injective
    apply ContinuousMap.ext
    exact fun t => (sheet_add B p n t x y).trans (sing_add B p n ((sSetTopAdj.unit.app (A B p)).app n x) ((sSetTopAdj.unit.app (A B p)).app n y) t).symm

def promote {X Y : SM.{u}} (a : underlying X ⟶ underlying Y)
    (b : ∀ n, X.obj n ⟶ Y.obj n) (e : ∀ n x, b n x = a.app n x) : X ⟶ Y where
  app := b
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro z
    change b n (X.map f z) = Y.map f (b m z)
    rw [e,e]
    exact ConcreteCategory.congr_hom (a.naturality f) z

def unitMap : moduleSums B p ⟶ singular B p :=
  promote (X := moduleSums B p) (Y := singular B p) (sSetTopAdj.unit.app (A B p))
    (fun n => ModuleCat.ofHom (unitAt B p n).toIntLinearMap) (fun _ _ => rfl)

/-- The unit into singular simplices is an isomorphism on Moore homology. -/
theorem unitQuasi : QuasiIso (M.map (unitMap B p)) := by
  have : QuasiIso (M.map (freeMap (unitMap B p))) :=
    KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral (A B p)
  exact quasiIso_of_free _

def unitIso (i : ℕ) :
    (moore B p).homology i ≅ (M.obj (singular B p)).homology i := by
  have := unitQuasi B p
  exact asIso (homologyMap (M.map (unitMap B p)) i)

end IndexGeometry.TOP05.Linearize.Real
noncomputable section
namespace IndexGeometry.TOP05.Linearize.Simplex
open P202.Cellular P202Specs.SingularChains Convexity
open KTheoryFoundations.Topology.RelativeSimplexBoundary
open scoped unitInterval
open private cubeSimplex cubeSimplex_boundary from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeSimplexBoundary
variable {n : ℕ}

def chart (n : ℕ) := cubeSimplex n

lemma chart_boundary (x : Fin n → I) :
    chart n x ∉ standardSimplexInterior n ↔ x ∈ Cube.boundary (Fin n) :=
  cubeSimplex_boundary x

end IndexGeometry.TOP05.Linearize.Simplex

noncomputable section
open CategoryTheory HomologicalComplex Opposite JointGeometry.Spectra.Specs
open Topology TopologicalSpace
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.Linearize
open LinearizeSpec
open IndexGeometry.TOP05.Linearize.Chains (moore forgetN_map)
open SingularMoore (forgetN)
universe u

namespace Real
set_option backward.isDefEq.respectTransparency false
variable (B : Type u) [AddCommGroup B] {K : SSet.{u}} (p : pt ⟶ K)

def singularModel : SingularMoore.Model (Carrier B p) (singular B p) where
  add_cont := add_cont B p
  ev n := singEval B p (op ⦋n⦌)
  zero n t := sing_zero B p (op ⦋n⦌) t
  add n x y t := sing_add B p (op ⦋n⦌) x y t
  face _ _ _ _ := rfl

lemma eval_unit (n : ℕ) (z : (moore B p).cycles n) (t : P202.Cellular.StandardSimplex n) :
    (singularModel B p).ev n (forgetN (singular B p) n
      ((M.obj (singular B p)).iCycles n (cyclesMap (M.map (unitMap B p)) n z))) t =
      sheet B p (op ⦋n⦌) t
        (forgetN (moduleSums B p) n ((moore B p).iCycles n z)) := by
  rw [← ConcreteCategory.comp_apply (cyclesMap (M.map (unitMap B p)) n) _ z,
    cyclesMap_i, ConcreteCategory.comp_apply, forgetN_map]
  rfl

lemma unit_class (n : ℕ) (z : (moore B p).cycles n) :
    (unitIso B p n).symm.toLinearEquiv
      ((M.obj (singular B p)).homologyπ n (cyclesMap (M.map (unitMap B p)) n z)) =
      (moore B p).homologyπ n z := by
  rw [← ConcreteCategory.comp_apply, ← homologyπ_naturality, ConcreteCategory.comp_apply]
  exact (unitIso B p n).toLinearEquiv.symm_apply_apply _

/-- The comparison keeps track of the cubical representative of every normalized cycle. -/
theorem comparison_cycles (n : ℕ) :
    ∃ e : Spaces.pi n (realizedSpace B p) ≃ ((moore B p).homology n : ModuleCat ℤ),
      (∀ a b : CubicalLoop n (realizedSpace B p),
        e ⟦realizedSum B p a b⟧ = e ⟦a⟧ + e ⟦b⟧) ∧
      ∀ (z : (moore B p).cycles n) (a : CubicalLoop n (realizedSpace B p)),
        (∀ t, a t = sheet B p (op ⦋n⦌) (Simplex.chart n t)
          (forgetN (moduleSums B p) n ((moore B p).iCycles n z))) →
        e ⟦a⟧ = (moore B p).homologyπ n z := by
  obtain ⟨e,ha,hc⟩ := SingularMoore.comparison (Carrier B p) (singular B p)
    (singularModel B p) n (Simplex.chart n) Simplex.chart_boundary
  let j := (unitIso B p n).symm.toLinearEquiv
  refine ⟨e.trans j.toEquiv,?_,?_⟩
  · intro a b
    exact (congrArg j (ha a b (realizedSum B p a b) (fun _ => rfl))).trans (map_add j _ _)
  · intro z a h
    refine (congrArg j (hc (cyclesMap (M.map (unitMap B p)) n z) a ?_)).trans
      (unit_class B p n z)
    exact fun t => (h t).trans (eval_unit B p n z _).symm
end Real

theorem simplicial : LinearizeSpec.simplicial.{u} := by
  apply Chains.simplicial_of_moore
  intro B inst K p n
  obtain ⟨e,ha,_⟩ := Real.comparison_cycles B p n
  exact ⟨e,ha⟩

section Transport
open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable (B : Type u) [AddCommGroup B] {X Y : BasedSpace.{u}}
set_option backward.isDefEq.respectTransparency false

/-- A pointed continuous map acts on reduced sums by acting on each letter. -/
def linearMap (f : X → Y) (hc : Continuous f) (hf : f X.point = Y.point) :
    BasedMap (linear B X) (linear B Y) := by
  refine ⟨⟨push B X.point Y.point f,?_⟩, map_zero (push B X.point Y.point f)⟩
  let g : Words B X → Words B Y := fun w => ⟨w.1,f ∘ w.2⟩
  have hg : Continuous g := by
    apply continuous_sigma
    intro s
    change Continuous (fun w : Fin s.1 → X => (⟨s,f ∘ w⟩ : Words B Y))
    exact continuous_sigmaMk.comp (f := fun w : Fin s.1 → X => f ∘ w)
      (continuous_pi fun i => hc.comp (continuous_apply i))
  have he : Continuous[compactlyGenerated.{u} (Words B Y),inferInstance]
      (show Words B Y → linear B Y from evaluate B Y.point) :=
    @continuous_coinduced_rng _ _ (evaluate B Y.point) _
  change Continuous[coinduced (evaluate B X.point) (compactlyGenerated.{u} (Words B X)),_]
    (show SumAt B X.point → linear B Y from push B X.point Y.point f)
  apply continuous_coinduced_dom.mpr
  refine @continuous_from_compactlyGenerated.{u} (Words B X) (linear B Y) _ _ _ ?_
  intro D w
  have h := continuous_to_kification (K := D) (⟨g ∘ w,hg.comp w.continuous⟩ : C(D, Words B Y))
  exact (@Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Words B Y)) _ _ _ he h).congr
    (fun t => (push_eval B _ _ f hf (w t)).symm)

lemma push_cancel (e : X ≃ₜ Y) (he : e X.point = Y.point) (v : SumAt B X.point) :
    push B Y.point X.point e.symm (push B X.point Y.point e v) = v := by
  obtain ⟨⟨s,w⟩,rfl⟩ := eval_surjective B X.point v
  rw [push_eval B _ _ _ he,push_eval B _ _ _ (e.symm_apply_eq.mpr he.symm)]
  exact congrArg (fun g => evaluate B X.point ⟨s,g⟩) (funext fun i => e.symm_apply_apply (w i))

def piPush (e : X ≃ₜ Y) (he : e X.point = Y.point) (i : ℕ) :
    Spaces.pi i (linear B X) ≃ Spaces.pi i (linear B Y) where
  toFun := onPi (linearMap B e e.continuous he) i
  invFun := onPi (linearMap B e.symm e.symm.continuous (e.symm_apply_eq.mpr he.symm)) i
  left_inv := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => push_cancel B e he (a t)
  right_inv := by
    rintro ⟨a⟩
    apply congrArg Quotient.mk'
    exact GenLoop.ext _ _ fun t => push_cancel B e.symm (e.symm_apply_eq.mpr he.symm) (a t)
end Transport

section Spheres
set_option backward.isDefEq.respectTransparency false
variable (B : Type u) [AddCommGroup B] {n : ℕ} {K : SSet.{u}} (p : pt ⟶ K)
  (h : realization K p ≃ₜ S n) (hp : h (realization K p).point = (S n).point)

def toModel (hp : h (realization K p).point = (S n).point) :
    BasedMap (L B n) (Real.realizedSpace B p) :=
  (Real.toReal B p).comp (linearMap B h.symm h.symm.continuous (h.symm_apply_eq.mpr hp.symm))

def piModel (hp : h (realization K p).point = (S n).point) (i : ℕ) :
    Spaces.pi i (L B n) ≃ Spaces.pi i (Real.realizedSpace B p) :=
  (piPush B h.symm (h.symm_apply_eq.mpr hp.symm) i).trans (Real.piReal B p i)

lemma piModel_apply (a : CubicalLoop n (L B n)) :
    piModel B p h hp n ⟦a⟧ = ⟦mapLoop (toModel B p h hp) a⟧ := by
  apply congrArg Quotient.mk'
  exact GenLoop.ext _ _ (fun _ => rfl)

lemma characteristic_model (x : K.obj (op ⦋n⦌))
    (hx : ∀ t, h (atSimplex K _ x (Simplex.chart n t)) = orientedCube n t)
    (b : B) (t : Fin n → I) :
    mapLoop (toModel B p h hp) (characteristic b n) t =
      Real.sheet B p (op ⦋n⦌) (Simplex.chart n t) (symbol B (star p _) x b) := by
  change Real.lift B p (push B (S n).point (realization K p).point h.symm
    (characteristic b n t)) = _
  rw [characteristic_apply, push_symbol B _ _ _ (h.symm_apply_eq.mpr hp.symm),
    Real.lift_symbol, ← hx, h.symm_apply_apply]
  exact Real.gen_chart B p _ x _ b

/-- On the oriented simplicial sphere, a multiple of its only nonbasepoint
nondegenerate simplex represents exactly the characteristic cube. -/
theorem sphere_groups (k : ℕ) :
    Function.Bijective (fundamental (B := B) (k+1)) ∧
    ∀ i : ℕ, i ≠ k+1 → Subsingleton (Spaces.pi i (L B (k+1))) := by
  obtain ⟨X,p,x,hx,hf,hlo,hmid,hhi,h,hp,hc⟩ :=
    OrientedSphereModel.model sphereHomeo.{u} (fun j => (sphereStep j).point_eq)
      orientedCube (fun _ => rfl) (fun _ _ => rfl)
      k (Simplex.chart (k+1)) Simplex.chart_boundary
  obtain ⟨off,z,hz,bij⟩ :=
    SphereMoore.computation k X p x hx hf hlo hmid hhi B (Real.moduleSums B p)
      (fun m => AddEquiv.refl (SumAt B (star p m))) (fun _ _ => rfl)
  constructor
  · obtain ⟨e,_,he⟩ := Real.comparison_cycles B p (k+1)
    let d := (piModel B p h hp (k+1)).trans e
    have eq (b : B) : d (fundamental (k+1) b) = (moore B p).homologyπ (k+1) (z b) := by
      change e (piModel B p h hp (k+1) ⟦characteristic b (k+1)⟧) = _
      rw [piModel_apply]
      apply he
      intro t
      refine (characteristic_model B p h hp x hc b t).trans ?_
      exact congrArg (Real.sheet B p _ _) (hz b).symm
    have eq' : d ∘ fundamental (B := B) (k+1) =
        fun b => (moore B p).homologyπ (k+1) (z b) := funext eq
    apply (Function.Bijective.of_comp_iff' d.bijective _).mp
    rw [eq']
    exact bij
  · intro i hi
    obtain ⟨e,_,_⟩ := Real.comparison_cycles B p i
    have := off i hi
    exact ((piModel B p h hp i).trans e).injective.subsingleton

end Spheres

theorem levels : LinearizeSpec.levels.{u} :=
  levels_of_positive (fun B _ n => (sphere_groups B n).1)
    (fun B _ n i hi => (sphere_groups B n).2 (i+1) (fun e => hi (Nat.succ.inj e)))

theorem assembly : LinearizeSpec.assembly.{u} :=
  assembly_of_positive (fun B _ n => (sphere_groups B n).1)

theorem stable : LinearizeSpec.stable.{u} := stable_of_levels levels
end IndexGeometry.TOP05.Linearize
