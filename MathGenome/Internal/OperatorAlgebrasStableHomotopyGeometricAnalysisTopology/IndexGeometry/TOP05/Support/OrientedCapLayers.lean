import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RankOne
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result4_3
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles Projective
namespace IndexGeometry.TOP05.OrientedCapLayers
open ThomSpectra OrientedBasisSpec OrientedCapLayersSpec OrthogonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section Construction
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  {T : Charts B G W} (S : StageSystem T) {E : H} (r : MonObj E)
  (x : Q.obj (W.g 1).F.obj ⟶ E)

abbrev Y (j : ℕ) := Q.obj (S.U j).F.obj
abbrev u (j : ℕ) : Y S j ⟶ X T := Q.map (S.u j)

lemma factors (R : StageSystem T) {i j : ℕ} (h : i ≤ j) :
    ∃ v : Y S i ⟶ Y R j, v ≫ u R j = u S i := by
  let f : BasedMap (OrientedCapLayersSpec.finite i) (OrientedCapLayersSpec.finite j) :=
    TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ i)) (X := TopCat.of (Lines ℂ j))
      (ComplexProjective.inc h)
  obtain ⟨v,hv⟩ := ((S.U i).universal _ ((R.U j).gen.comp f)).exists
  refine ⟨Q.map v, ?_⟩
  unfold u
  rw [← Q.map_comp]
  apply congrArg Q.map
  apply ((S.U i).universal _ (T.P.gen.comp (OrientedCapLayersSpec.inclusion i))).unique _ (S.gen i)
  intro p
  change (show Map _ _ from R.u j).level 0
    ((show Map _ _ from v).level 0 ((S.U i).gen p)) = _
  rw [hv]
  change (show Map _ _ from R.u j).level 0 ((R.U j).gen (f p)) = _
  rw [R.gen]
  cases p <;> rfl

lemma filtration_le (R : StageSystem T) (E : H) (n : ℤ) {i j : ℕ} (h : i ≤ j) :
    filtration S E n i ≤ filtration R E n j := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨v,hv⟩ := factors S R (Nat.le_of_succ_le_succ h)
      rintro _ ⟨a,rfl⟩
      refine ⟨(G.pi n).map (E ◁ v) a,?_⟩
      change (G.pi n).map (E ◁ u R j) ((G.pi n).map (E ◁ v) a) =
        (G.pi n).map (E ◁ u S i) a
      rw [← hv,MonoidalCategory.whiskerLeft_comp,Functor.map_comp]
      rfl

lemma filtration_eq (R : StageSystem T) (E : H) (n : ℤ) :
    filtration S E n = filtration R E n :=
  funext fun _ => le_antisymm (filtration_le S R E n le_rfl) (filtration_le R S E n le_rfl)

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
lemma diagonal (j : ℕ) :
    ∃ g : Y S j ⟶ Y S j ⊗ X T, u S j ≫ delta T = g ≫ u S j ▷ X T := by
  obtain ⟨M⟩ := ComplexProjective.calculation.2.1
  obtain ⟨_,_,_,_,w,_⟩ := M.stages (j+1)
  have cg := (@Incidence.plusObj _ _ w).1.1
  let A := (S.U j).F
  let a := (S.U j).gen
  let b := T.P.gen.comp (OrientedCapLayersSpec.inclusion j)
  let q := Convolution.pairing (B.day A.obj T.P.F.obj)
  have hc := intoK.{0} (a.hom.continuous.prodMk b.hom.continuous)
  let t : BasedMap (OrientedCapLayersSpec.finite j) ((A.obj ⊗ T.P.F.obj).val.level 0) :=
    ⟨⟨fun p => q.pair 0 0 (a p) (b p), (q.cont 0 0).comp hc⟩,
      by change q.pair _ _ (a (OrientedCapLayersSpec.finite j).point) _ = _
         rw [a.point_eq,q.left]⟩
  obtain ⟨l,hl⟩ := ((S.U j).universal _ t).exists
  have e : S.u j ≫ T.diag = l ≫ S.u j ▷ T.P.F.obj := by
    apply ((S.U j).universal _ ((show Map _ _ from T.diag).level 0 |>.comp b)).unique
    · intro p
      change (show Map _ _ from T.diag).level 0 ((show Map _ _ from S.u j).level 0
        ((S.U j).gen p)) = _
      rw [S.gen]
      rfl
    · intro p
      change (show Map _ _ from S.u j ▷ T.P.F.obj).level 0
        ((show Map _ _ from l).level 0 ((S.U j).gen p)) =
          (show Map _ _ from T.diag).level 0 (T.P.gen (OrientedCapLayersSpec.inclusion j p))
      rw [hl,T.diagonal,← tensorHom_id]
      exact (B.induced (S.u j) (𝟙 T.P.F.obj) 0 0 (a p) (b p)).trans
        (congrArg (fun z => (B.day T.P.F.obj T.P.F.obj).p 0 0 z (b p)) (S.gen j p))
  let v : A ⟶ T.P.F := ObjectProperty.homMk (S.u j)
  refine ⟨Q.map l ≫ Functor.OplaxMonoidal.δ D A T.P.F,?_⟩
  change Q.map (S.u j) ≫ Q.map T.diag ≫ _ = _ ≫ D.map v ▷ D.obj T.P.F
  rw [Category.assoc,Functor.OplaxMonoidal.δ_natural_left,← Category.assoc,← Q.map_comp,e,
    Q.map_comp,Category.assoc]
  rfl

/-- The cap operation obtained from a map into a smash with the infinite space. -/
def act {A Z : H} (g : A ⟶ Z ⊗ X T) : (E ⊗ A) ⊗ G.S (-2) ⟶ E ⊗ Z :=
  (α_ _ _ _).hom ≫ E ◁ (g ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
    Z ◁ (reduce T ≫ x) ≫ (β_ _ _).hom) ≫ (α_ _ _ _).inv ≫ r.mul ▷ Z

lemma capFactor {A Z : H} (v : A ⟶ X T) (w : Z ⟶ X T)
    (g : A ⟶ Z ⊗ X T) (h : v ≫ delta T = g ≫ w ▷ X T) :
    (E ◁ v) ▷ G.S (-2) ≫ capMap T r x = act r x g ≫ E ◁ w := by
  have key : v ▷ G.S (-2) ≫ delta T ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
      X T ◁ (reduce T ≫ x) ≫ (β_ _ _).hom =
      (g ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ Z ◁ (reduce T ≫ x) ≫ (β_ _ _).hom) ≫ E ◁ w := by
    rw [← comp_whiskerRight_assoc,h,comp_whiskerRight,Category.assoc,
      associator_naturality_left_assoc,← whisker_exchange_assoc,
      BraidedCategory.braiding_naturality_left]
    simp only [Category.assoc]
  rw [capMap,associator_naturality_middle_assoc,← MonoidalCategory.whiskerLeft_comp_assoc,key,
    MonoidalCategory.whiskerLeft_comp,Category.assoc _ (E ◁ E ◁ w),
    associator_inv_naturality_right_assoc,whisker_exchange]
  simp only [act,Category.assoc]

lemma cap_mem (j : ℕ) (n : ℤ) (y : OrientedBasisSpec.pi G (E ⊗ X T) n)
    (hy : y ∈ filtration S E n (j+1)) :
    cap T r x n y ∈ filtration S E (n + -2) (j+1) := by
  obtain ⟨g,hg⟩ := diagonal S j
  obtain ⟨a,rfl⟩ := hy
  refine ⟨(G.rep _ _).symm ((G.add n (-2)).hom ≫ G.rep n _ a ▷ G.S (-2) ≫ act r x g),?_⟩
  apply (G.rep (n + -2) _).injective
  change G.rep _ _ ((G.pi _).map (E ◁ u S j) _) =
    G.rep _ _ (cap T r x n ((G.pi n).map (E ◁ u S j) a))
  rw [G.natural,Equiv.apply_symm_apply,cap,Equiv.apply_symm_apply,G.natural,
    comp_whiskerRight,Category.assoc _ ((E ◁ u S j) ▷ _),capFactor r x _ _ g hg]
  simp only [Category.assoc]

/-- Degree after i contractions, with the recursion arranged so that
the tail of the tuple requires no transport. -/
def deg : ℕ → ℤ → ℤ
  | 0, n => n
  | i+1, n => deg i (n + -2)

lemma deg_eq (i : ℕ) (n : ℤ) : deg i n = n - d i := by
  induction i generalizing n with
  | zero => simp [deg,OrientedBasisSpec.d]
  | succ i ih => rw [deg,ih]; unfold OrientedBasisSpec.d; omega

abbrev A (T : Charts B G W) (E : H) (n : ℤ) := OrientedBasisSpec.pi G (E ⊗ X T) n
abbrev V (G : Grading) (E : H) (n : ℤ) (i : ℕ) := OrientedBasisSpec.pi G E (deg i n)

def coordinate : ∀ i n, A T E n → V G E n i
  | 0, n, y => (G.pi n).map (E ◁ epsilon T ≫ (ρ_ E).hom) y
  | i+1, n, y => coordinate i (n + -2) (cap T r x n y)

/-- The finite tuple restricted to the actual homotopy group of a stage. -/
def tuple (j : ℕ) (n : ℤ) (a : OrientedBasisSpec.pi G (E ⊗ Y S j) n) :
    (i : Fin (j+1)) → V G E n i :=
  fun i => coordinate r x i n ((G.pi n).map (E ◁ u S j) a)

/-- The two finite-stage assertions used by the tuple argument in TOP-05. -/
structure FiniteCalculation : Prop where
  bijective : ∀ j n, Function.Bijective (tuple S r x j n)
  truncate : ∀ j n a,
    coordinate r x (j+1) n ((G.pi n).map (E ◁ u S j) a) = 0

namespace FiniteCalculation
variable {S r x} (p : FiniteCalculation S r x)
include p

theorem realize (n : ℤ) (k : ℕ) (v : ∀ i, V G E n i) :
    ∃ y ∈ filtration S E n k, ∀ i < k, coordinate r x i n y = v i := by
  cases k with
  | zero => exact ⟨0,zero_mem _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j =>
    obtain ⟨a,ha⟩ := (p.bijective j n).2 (fun i => v i)
    exact ⟨_,⟨a,rfl⟩,fun i h => congrFun ha ⟨i,h⟩⟩

theorem detect {n : ℤ} {j : ℕ} {y z : A T E n}
    (hy : y ∈ filtration S E n (j+1)) (hz : z ∈ filtration S E n (j+1))
    (h : ∀ i < j+1, coordinate r x i n y = coordinate r x i n z) : y = z := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hz
  have e : a = b := (p.bijective j n).1 (funext fun i => h i i.isLt)
  rw [e]

theorem vanishes {n : ℤ} {j : ℕ} {y : A T E n} (hy : y ∈ filtration S E n j) :
    coordinate r x j n y = 0 := by
  cases j with
  | zero =>
    have e : y = 0 := AddSubgroup.mem_bot.mp hy
    subst y
    exact map_zero ((G.pi n).map (E ◁ epsilon T ≫ (ρ_ E).hom)).hom
  | succ j =>
    obtain ⟨a,rfl⟩ := hy
    exact p.truncate j n a

theorem descend {n : ℤ} {j : ℕ} {y : A T E n}
    (hy : y ∈ filtration S E n (j+1)) (h : coordinate r x j n y = 0) :
    y ∈ filtration S E n j := by
  obtain ⟨z,hz,e⟩ := p.realize n j (fun i => coordinate r x i n y)
  have eq : z = y := by
    apply p.detect (filtration_le S S E n (Nat.le_succ j) hz) hy
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact e i hl
    · exact (p.vanishes hz).trans h.symm
  exact eq ▸ hz

theorem drops {n : ℤ} {k : ℕ} {y : A T E n} (hy : y ∈ filtration S E n (k+2)) :
    cap T r x n y ∈ filtration S E (n + -2) (k+1) :=
  p.descend (cap_mem S r x (k+1) n y hy) (by have e := p.vanishes hy; exact e)

theorem reflects {n : ℤ} {k : ℕ} {y : A T E n} (hy : y ∈ filtration S E n (k+2))
    (h : cap T r x n y ∈ filtration S E (n + -2) k) : y ∈ filtration S E n (k+1) :=
  p.descend hy (by have e := p.vanishes h; exact e)

theorem onto (n : ℤ) {k : ℕ} {z : A T E (n + -2)}
    (hz : z ∈ filtration S E (n + -2) (k+1)) :
    ∃ y ∈ filtration S E n (k+2), cap T r x n y = z := by
  let v : ∀ i, V G E n i
    | 0 => 0
    | i+1 => coordinate r x i (n + -2) z
  obtain ⟨y,hy,h⟩ := p.realize n (k+2) v
  exact ⟨y,hy,p.detect (p.drops hy) hz fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

end FiniteCalculation

lemma cap_add (n : ℤ) (y z : A T E n) :
    cap T r x n (y+z) = cap T r x n y + cap T r x n z := by
  obtain ⟨pre,bip,_⟩ := additiveCategory
  let F := tensorRight (G.S (-2))
  have : (tensorLeft (G.S (-2))).IsEquivalence :=
    tensorEquivalence ((G.add (-2) 2).symm ≪≫ eqToIso (congrArg G.S (by decide : (-2 : ℤ)+2 = 0)) ≪≫ G.zero)
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight (G.S (-2)))
  have : F.Additive := additiveLeft F
  have h (a b : G.S n ⟶ E ⊗ X T) : (a+b) ▷ G.S (-2) = a ▷ G.S (-2) + b ▷ G.S (-2) :=
    F.map_add
  apply (G.rep _ _).injective
  simp only [cap,rep_add,Equiv.apply_symm_apply,h,Preadditive.add_comp,Preadditive.comp_add]

lemma coordinate_add (i : ℕ) (n : ℤ) (y z : A T E n) :
    coordinate r x i n (y+z) = coordinate r x i n y + coordinate r x i n z := by
  induction i generalizing n with
  | zero => exact map_add ((G.pi n).map (E ◁ epsilon T ≫ (ρ_ E).hom)).hom y z
  | succ i ih => simp only [coordinate,cap_add,ih]

def value (j i : ℕ) (n : ℤ) :
    OrientedBasisSpec.pi G (E ⊗ Y S j) n →+ V G E n i where
  toFun a := coordinate r x i n ((G.pi n).map (E ◁ u S j) a)
  map_zero' := by
    have h := coordinate_add (T := T) r x i n 0 0
    rw [zero_add] at h
    rw [map_zero]
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' a b := by rw [map_add,coordinate_add]

lemma zeroIso : IsIso (S.u 0 ≫ T.aug) := by
  letI : Unique (Lines ℂ 0) := ((Grass.Schubert.start ℂ).2 1).some
  let p : Lines ℂ 0 := default
  let g := (S.U 0).gen
  let f := S.u 0 ≫ T.aug
  have hf : (show Map _ _ from f).level 0 (g (.inl p)) = B.sphere 0 ⟨unit 0⟩ := by
    change (show Map _ _ from T.aug).level 0
      ((show Map _ _ from S.u 0).level 0 ((S.U 0).gen (.inl p))) = _
    rw [S.gen]
    exact T.collapse (ComplexProjectiveSpec.stage 0 p)
  obtain ⟨v,hv⟩ := sphereMap B (S.U 0).F.obj (g (.inl p))
  refine ⟨v,?_,?_⟩
  · apply ((S.U 0).universal _ g).unique _ (fun _ => rfl)
    rintro (q|⟨⟩)
    · have e : q = p := Subsingleton.elim (α := Lines ℂ 0) _ _
      subst q
      exact (congrArg ((show Map _ _ from v).level 0) hf).trans hv
    · exact (((show Map _ _ from f ≫ v).level 0).comp g).point_eq.trans g.point_eq.symm
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨i⟩,rfl⟩ := (B.sphere n).surjective z
    have h := B.action 0 n i (unit 0)
    rw [compose_unit] at h
    change (show Map _ _ from f).level n ((show Map _ _ from v).level n _) = B.sphere n ⟨i⟩
    rw [← h,Map.natural,Map.natural,hv,hf]

lemma zeroBijective (n : ℤ) : Function.Bijective (tuple S r x 0 n) := by
  have hi : IsIso (u S 0 ≫ epsilon T) := by
    unfold u epsilon
    rw [← Category.assoc,← Q.map_comp]
    have := zeroIso S
    infer_instance
  let f := E ◁ (u S 0 ≫ epsilon T) ≫ (ρ_ E).hom
  have b := ConcreteCategory.bijective_of_isIso ((G.pi n).map f)
  have e (a) : tuple S r x 0 n a 0 = (G.pi n).map f a := by
    unfold f
    rw [MonoidalCategory.whiskerLeft_comp,Category.assoc,Functor.map_comp]
    rfl
  constructor
  · intro a c h
    apply b.1
    exact (e a).symm.trans ((congrFun h 0).trans (e c))
  · intro v
    obtain ⟨a,ha⟩ := b.2 (v 0)
    refine ⟨a,?_⟩
    funext i
    rw [show i = 0 by omega]
    exact (e a).trans ha

abbrev stageGroup (E : H) (j : ℕ) (n : ℤ) := OrientedBasisSpec.pi G (E ⊗ Y S j) n
def push {j : ℕ} (v : Y S j ⟶ Y S (j+1)) (E : H) (n : ℤ) :
    stageGroup S E j n →+ stageGroup S E (j+1) n :=
  ((G.pi n).map (E ◁ v)).hom

lemma value_push {j : ℕ} (v : Y S j ⟶ Y S (j+1)) (hv : v ≫ u S (j+1) = u S j)
    (i : ℕ) (n : ℤ) (a : stageGroup S E j n) :
    value S r x (j+1) i n (push S v E n a) = value S r x j i n a := by
  change coordinate r x i n ((G.pi n).map (E ◁ u S (j+1)) ((G.pi n).map (E ◁ v) a)) =
    coordinate r x i n ((G.pi n).map (E ◁ u S j) a)
  rw [← hv,MonoidalCategory.whiskerLeft_comp,Functor.map_comp]
  rfl

/-- The cofiber sequence after identifying its sphere term by the top power. -/
def Relative : Prop :=
  ∀ j, ∃ v : Y S j ⟶ Y S (j+1), v ≫ u S (j+1) = u S j ∧
    ∀ n : ℤ, ∃ b : V G E n (j+1) →+ stageGroup S E j (n-1),
      Function.Exact (push S v E n) (value S r x (j+1) (j+1) n) ∧
      Function.Exact (value S r x (j+1) (j+1) n) b ∧
      Function.Exact b (push S v E (n-1))

lemma finite_of_relative (p : Relative S r x) : FiniteCalculation S r x := by
  constructor
  · intro j
    induction j with
    | zero => exact zeroBijective S r x
    | succ j ih =>
      obtain ⟨v,hv,h⟩ := p j
      have inj (n : ℤ) : Function.Injective (push S v E n) := by
        intro a b e
        apply (ih n).1
        funext i
        exact (value_push S r x v hv i n a).symm.trans
          ((congrArg (value S r x (j+1) i n) e).trans (value_push S r x v hv i n b))
      intro n
      obtain ⟨b,h₁,h₂,h₃⟩ := h n
      have onto : Function.Surjective (value S r x (j+1) (j+1) n) := by
        intro y
        apply (h₂ y).mp
        apply inj (n-1)
        rw [map_zero]
        exact (h₃ _).mpr ⟨y,rfl⟩
      constructor
      · intro a c e
        have top : value S r x (j+1) (j+1) n (a-c) = 0 := by
          rw [map_sub,sub_eq_zero]
          exact congrFun e (Fin.last (j+1))
        obtain ⟨d,hd⟩ := (h₁ _).mp top
        have dz : d = 0 := by
          apply (ih n).1
          funext i
          change value S r x j i n d = value S r x j i n 0
          rw [← value_push S r x v hv _ _ d,hd,map_zero,map_sub,sub_eq_zero]
          exact congrFun e i.castSucc
        rw [dz,map_zero] at hd
        exact sub_eq_zero.mp hd.symm
      · intro y
        obtain ⟨a,ha⟩ := onto (y (Fin.last (j+1)))
        obtain ⟨c,hc⟩ := (ih n).2 (fun i => (show V G E n i from y i.castSucc) - value S r x (j+1) i n a)
        refine ⟨push S v E n c + a,?_⟩
        funext i
        refine Fin.lastCases ?_ (fun l => ?_) i
        · change value S r x (j+1) (j+1) n _ = _
          rw [map_add,(h₁ _).mpr ⟨c,rfl⟩,zero_add,ha]
        · change value S r x (j+1) l n _ = _
          have he : value S r x j l n c = (show V G E n l from y l.castSucc) - value S r x (j+1) l n a := congrFun hc l
          rw [map_add,value_push S r x v hv,he,sub_add_cancel]
  · intro j n a
    obtain ⟨v,hv,h⟩ := p j
    obtain ⟨_,h₁,_⟩ := h n
    exact (value_push S r x v hv (j+1) n a).symm.trans ((h₁ _).mpr ⟨a,rfl⟩)

/-- The operation on the orientation sphere, after extension of scalars,
is the sphere chart tensored with E, followed by the unitor. -/
lemma bottom_extension (hx : Normalized T r x) :
    E ◁ (Q.map T.bottom ≫ x) ≫ r.mul =
      E ◁ (Q.map T.eval ≫ Functor.OplaxMonoidal.η D) ≫ (ρ_ E).hom := by
  letI : MonObj E := r
  rw [show Q.map T.bottom ≫ x = _ from hx, ← Category.assoc,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,MonObj.mul_one]

lemma bottom_iso (hx : Normalized T r x) :
    IsIso (E ◁ (Q.map T.bottom ≫ x) ≫ r.mul) := by
  rw [bottom_extension r x hx]
  have := T.stable
  infer_instance

section Theory
open Cohomology ExactSpec CategoryTheory.Functor
variable (B) (G) (E : H)

def presentation (h : B.coherent) : TheoriesSpec.Presentation.{0} :=
  @TheoriesSpec.Presentation.mk _ B.weak B.cof _ _ B.day B.sphere B.base B.action
    B.induced h.1 h.2.1 h.2.2 _ _ _ _ B.res.symm ⟨B.iso⟩

def grades (n : ℤ) : TheoriesSpec.homotopy n ≅ G.pi n :=
  Localization.liftNatIso Q OrthogonalComparison.orthWeak (Q ⋙ TheoriesSpec.homotopy n)
    (Q ⋙ G.pi n) _ _
    (Theories.homotopyOnRepresentative n ≪≫ (G.computes n).symm)

abbrev repGroup (n : ℤ) := B.res.inverse ⋙ tensorLeft E ⋙ G.pi n

def compareGroup {F : U} (e : B.res.inverse.obj (L.obj F) ≅ E) (n : ℤ) :
    B.res.inverse ⋙ tensorLeft (B.res.inverse.obj (L.obj F)) ⋙ TheoriesSpec.homotopy n ≅
      repGroup B G E n :=
  isoWhiskerLeft B.res.inverse
    (isoWhiskerLeft (tensorLeft _) (grades G n) ≪≫
      isoWhiskerRight (NatIso.ofComponents (fun Z => e ▷ᵢ Z)
        (fun g => whisker_exchange e.hom g) : tensorLeft _ ≅ tensorLeft E) (G.pi n))

abbrev susp (K : CW.{0}) := L.obj (Exactness.free K)

/-- Realization of the homology theory for the given coefficient object and grading. -/
theorem represented (h : B.coherent) :
    ∃ M : Homology.Theory.{0},
    ∃ t : ∀ n K, M.H n K ≃+ (repGroup B G E n).obj (susp K),
      ∀ n {K J : CW.{0}} (f : BasedMap K.val J.val) a,
      t n J (M.push n f a) = (repGroup B G E n).map (induced f) (t n K a) := by
  letI : L.IsLocalization Sequential.stableEquivalences :=
    inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)
  let := Localization.essSurj L Sequential.stableEquivalences
  let F := L.objPreimage (B.res.functor.obj E)
  let e : B.res.inverse.obj (L.obj F) ≅ E :=
    B.res.inverse.mapIso (L.objObjPreimageIso _) ≪≫ B.res.unitIso.symm.app E
  obtain ⟨M,t,ht⟩ := Exactness.homological.2 (presentation B h) F
  refine ⟨M,fun n K => (t n K).trans
    (((compareGroup B G E e n).app (susp K)).addCommGroupIsoToAddEquiv),?_⟩
  intro n K J f a
  rw [AddEquiv.trans_apply,ht,AddEquiv.trans_apply]
  exact ConcreteCategory.congr_hom ((compareGroup B G E e n).hom.naturality (induced f)) (t n K a)

end Theory
section Comparison
open Cohomology ExactSpec

lemma strictComparison (K : CW.{0}) (P : Free 0 K.val) :
    ∃ e : Exactness.free K ≅ restriction.obj P.F.obj,
      ∀ a : K.val, e.hom.hom.level 0 a = P.gen a := by
  let Z := space K
  let R := Enriched.F Z 0
  let g := Enriched.generator Z 0
  obtain ⟨v,hv⟩ := (P.universal R g).exists
  let w := Enriched.freeLift (X := P.F.obj) (K := Z) (a := 0) P.gen
  have hw (a : K.val) : w.level 0 (g a) = P.gen a := P.F.obj.property.identity _ _
  let i : R ≅ P.F.obj := ⟨w,v,by
    apply (Enriched.freeEquiv (K := Z) (a := 0) (X := R)).injective
    exact BasedMap.ext fun a => (congrArg ((show Map _ _ from v).level 0) (hw a)).trans (hv a),by
    apply (P.universal P.F.obj P.gen).unique
    · exact fun a => (congrArg (w.level 0) (hv a)).trans (hw a)
    · exact fun _ => rfl⟩
  obtain ⟨a,ha⟩ := (Enriched.seqZero Z (Enriched.R Z)).2 g
  obtain ⟨b,hb⟩ := (Enriched.restrictedFree Z (Enriched.S Z)).2 (BasedMap.id _)
  let t : Enriched.S Z ≅ Enriched.R Z := ⟨a,b,
    (Enriched.seqZero Z _).1 ((congrArg (b.hom.level 0).comp ha).trans hb),
    (Enriched.restrictedFree Z _).1 ((congrArg (a.hom.level 0).comp hb).trans ha)⟩
  refine ⟨t ≪≫ restriction.mapIso i,fun z => ?_⟩
  exact (congrArg (w.level 0) (congrArg (fun f : BasedMap Z.val ((Enriched.R Z).obj.stage 0) =>
    f z) ha)).trans (hw z)

def comparison (K : CW.{0}) (P : Free 0 K.val) :=
  (strictComparison K P).choose

lemma comparison_nat {K J : CW.{0}} (P : Free 0 K.val) (R : Free 0 J.val)
    (f : BasedMap K.val J.val) (v : P.F.obj ⟶ R.F.obj)
    (hv : ∀ z, (show Map _ _ from v).level 0 (P.gen z) = R.gen (f z)) :
    TriangleSpec.freeMap (X := space K) (Y := space J) f ≫ (comparison J R).hom =
    (comparison K P).hom ≫ restriction.map v := by
  apply (Enriched.seqZero (space K) _).1
  apply BasedMap.ext
  intro z
  exact ((strictComparison J R).choose_spec (f z)).trans
    ((congrArg ((show Map _ _ from v).level 0)
      ((strictComparison K P).choose_spec z)).trans (hv z)).symm

variable (B)
def freeComparison (K : CW.{0}) (P : Free 0 K.val) :
    B.res.inverse.obj (susp K) ≅ Q.obj P.F.obj :=
  B.res.inverse.mapIso (L.mapIso (comparison K P) ≪≫ (B.iso.app P.F.obj).symm) ≪≫
    B.res.unitIso.symm.app _

lemma freeComparison_nat {K J : CW.{0}} (P : Free 0 K.val) (R : Free 0 J.val)
    (f : BasedMap K.val J.val) (v : P.F.obj ⟶ R.F.obj)
    (hv : ∀ z, (show Map _ _ from v).level 0 (P.gen z) = R.gen (f z)) :
    B.res.inverse.map (induced f) ≫ (freeComparison B J R).hom =
    (freeComparison B K P).hom ≫ Q.map v := by
  have h : L.map (TriangleSpec.freeMap (X := space K) (Y := space J) f) ≫
      L.map (comparison J R).hom ≫ (B.iso.app R.F.obj).inv =
      (L.map (comparison K P).hom ≫ (B.iso.app P.F.obj).inv) ≫ B.res.functor.map (Q.map v) := by
    rw [← Category.assoc,← L.map_comp,comparison_nat P R f v hv,L.map_comp,Category.assoc,
      Category.assoc]
    exact congrArg (L.map (comparison K P).hom ≫ ·) (B.iso.inv.naturality v)
  unfold freeComparison
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
  rw [← Category.assoc,← Functor.map_comp]
  change B.res.inverse.map (L.map _ ≫ _ ≫ _) ≫ _ = _
  rw [h,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) (B.res.unitIso.inv.naturality (Q.map v))

variable (G) (E : H)
theorem freeTheory (h : B.coherent) :
    ∃ M : Homology.Theory.{0},
    ∃ t : ∀ n (K : CW.{0}) (P : Free 0 K.val),
      M.H n K ≃+ OrientedBasisSpec.pi G (E ⊗ Q.obj P.F.obj) n,
      ∀ n {K J : CW.{0}} (P : Free 0 K.val) (R : Free 0 J.val)
      (f : BasedMap K.val J.val) (v : P.F.obj ⟶ R.F.obj),
      (∀ z, (show Map _ _ from v).level 0 (P.gen z) = R.gen (f z)) →
      ∀ a, t n J R (M.push n f a) = (G.pi n).map (E ◁ Q.map v) (t n K P a) := by
  obtain ⟨M,t,ht⟩ := represented B G E h
  refine ⟨M,fun n K P => (t n K).trans
    (((tensorLeft E ⋙ G.pi n).mapIso (freeComparison B K P)).addCommGroupIsoToAddEquiv),?_⟩
  intro n K J P R f v hv a
  rw [AddEquiv.trans_apply,ht,AddEquiv.trans_apply]
  let F := tensorLeft E ⋙ G.pi n
  have eq := congrArg F.map (freeComparison_nat B P R f v hv)
  rw [F.map_comp,F.map_comp] at eq
  exact ConcreteCategory.congr_hom eq (t n K a)

end Comparison
section Transport
open Cohomology

lemma transfer {A B C A' B' C' : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →+ B} {g : B →+ C} {f' : A' →+ B'} {g' : B' →+ C'}
    (a : A ≃+ A') (b : B ≃+ B') (c : C ≃+ C')
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ x, c (g x) = g' (b x))
    (h : ExactAt f g) : Function.Exact f' g' := by
  intro y
  obtain ⟨x,rfl⟩ := b.surjective y
  rw [← hg,map_eq_zero_iff _ c.injective,h]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨a z,(hf z).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := a.surjective z
    exact ⟨w,b.injective ((hf w).trans hz)⟩

lemma cw_mem (j : ℕ) : IsObject (OrientedCapLayersSpec.finite j) := by
  obtain ⟨M⟩ := ComplexProjective.calculation.2.1
  obtain ⟨_,_,_,_,w,_⟩ := M.stages (j+1)
  exact @Incidence.plusObj _ _ w

def cw (j : ℕ) : CW.{0} := ⟨_,cw_mem j⟩
def inc (j : ℕ) : BasedMap (cw j).val (cw (j+1)).val :=
  TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ j)) (X := TopCat.of (Lines ℂ (j+1)))
    (ComplexProjective.inc (Nat.le_succ j))

structure Model (E : H) where
  M : Homology.Theory.{0}
  t : ∀ (j : ℕ) (n : ℤ), M.H n (cw j) ≃+ stageGroup S E j n
  v : ∀ j, Y S j ⟶ Y S (j+1)
  triangle : ∀ j, v j ≫ u S (j+1) = u S j
  natural : ∀ j n a, t (j+1) n (M.push n (X := cw j) (Y := cw (j+1)) (inc j) a) =
    push S (v j) E n (t j n a)
  compare : ∀ j (K : CW.{0}) (R : Free 0 K.val) (f : BasedMap (cw j).val K.val)
    (w : (S.U j).F.obj ⟶ R.F.obj),
    (∀ z, (show Map _ _ from w).level 0 ((S.U j).gen z) = R.gen (f z)) →
    ∀ n, ∃ e : M.H n K ≃+ OrientedBasisSpec.pi G (E ⊗ Q.obj R.F.obj) n,
      ∀ a, e (M.push n (X := cw j) (Y := K) f a) = (G.pi n).map (E ◁ Q.map w) (t j n a)

lemma model (h : B.coherent) (E : H) : Nonempty (Model S E) := by
  obtain ⟨M,t,ht⟩ := freeTheory B G E h
  choose v hv using fun j => ((S.U j).universal _ ((S.U (j+1)).gen.comp (inc j))).exists
  refine ⟨⟨M,fun j n => t n (cw j) (S.U j),fun j => Q.map (v j),?_,?_,?_⟩⟩
  · intro j
    unfold u
    rw [← Q.map_comp]
    apply congrArg Q.map
    apply ((S.U j).universal _ (T.P.gen.comp (OrientedCapLayersSpec.inclusion j))).unique _ (S.gen j)
    intro p
    change (show Map _ _ from S.u (j+1)).level 0
      ((show Map _ _ from v j).level 0 ((S.U j).gen p)) = _
    rw [hv]
    change (show Map _ _ from S.u (j+1)).level 0 ((S.U (j+1)).gen (inc j p)) = _
    rw [S.gen]
    cases p <;> rfl
  · exact fun j n a => ht n (K := cw j) (J := cw (j+1)) (S.U j) (S.U (j+1))
      (inc j) (v j) (hv j) a
  · exact fun j K R f w hw n => ⟨t n K R,ht n (K := cw j) (J := K) (S.U j) R f w hw⟩

/-- The geometric comparison needed on each quotient. -/
def TopPower (P : Model S E) : Prop :=
  ∀ j, ∃ (K : CW.{0}) (D : ConeModel (A := cw j) (X := cw (j+1)) (inc j) K),
    ∀ n, ∃ e : P.M.H n K ≃+ V G E n (j+1), ∀ a,
      e (P.M.push n (X := cw (j+1)) (Y := K) (D.fromCone.comp (coneInclusion (inc j))) a) =
        value S r x (j+1) (j+1) n (P.t (j+1) n a)

lemma relative_of_top (P : Model S E) (h : TopPower S r x P) : Relative S r x := by
  intro j
  obtain ⟨K,D,hd⟩ := h j
  refine ⟨P.v j,P.triangle j,?_⟩
  intro n
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
  rw [add_sub_cancel_right]
  obtain ⟨e,he⟩ := hd (m+1)
  let s := Incidence.suspObj (cw j)
  let b := Homology.boundary P.M.toGradedFunctor m D s
  let b' := (P.t j m).toAddMonoidHom.comp (b.comp e.symm.toAddMonoidHom)
  have hb (z) : P.t j m (b z) = b' (e z) := by simp [b']
  obtain ⟨_,h₂,h₃⟩ := P.M.cofiber m (inc j) D s
  exact ⟨b',transfer (P.t j _) (P.t (j+1) _) e (P.natural j _) he
    (P.M.cofiber (m+1) (inc j) D s).1,
    transfer (P.t (j+1) _) e (P.t j m) he hb h₂,
    transfer e (P.t j m) (P.t (j+1) m) hb (P.natural j m) h₃⟩

end Transport
def twist (G : Grading) : ℕ → H ⥤ H
  | 0 => 𝟭 H
  | i+1 => tensorRight (G.S (-2)) ⋙ twist G i

def power : ∀ i : ℕ, (twist G i).obj (E ⊗ X T) ⟶ E
  | 0 => E ◁ epsilon T ≫ (ρ_ E).hom
  | i+1 => (twist G i).map (capMap T r x) ≫ power i

lemma shiftOnce (G : Grading) (n : ℤ) :
    ∃ e : ∀ Z : H, OrientedBasisSpec.pi G Z n ≃+ OrientedBasisSpec.pi G (Z ⊗ G.S (-2)) (n + -2),
    ∀ Z a, G.rep _ _ (e Z a) = (G.add n (-2)).hom ≫ G.rep n Z a ▷ G.S (-2) := by
  obtain ⟨pre,bip,_⟩ := additiveCategory
  let F := tensorRight (G.S (-2))
  have : (tensorLeft (G.S (-2))).IsEquivalence :=
    tensorEquivalence ((G.add (-2) 2).symm ≪≫ eqToIso (congrArg G.S (by decide : (-2 : ℤ)+2 = 0)) ≪≫ G.zero)
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight (G.S (-2)))
  have : F.Additive := additiveLeft F
  let e (Z : H) := (((G.rep n Z).trans (Functor.FullyFaithful.ofFullyFaithful F).homEquiv).trans
    (Iso.homCongr (G.add n (-2)).symm (Iso.refl (F.obj Z)))).trans (G.rep (n + -2) (F.obj Z)).symm
  have he (Z : H) (a) : G.rep _ (F.obj Z) (e Z a) =
      (G.add n (-2)).hom ≫ F.map (G.rep n Z a) := by
    refine ((G.rep _ _).apply_symm_apply _).trans ?_
    exact congrArg ((G.add n (-2)).hom ≫ ·) (Category.comp_id (F.map (G.rep n Z a)))
  refine ⟨fun Z => ⟨e Z,?_⟩,he⟩
  intro a b
  change e Z (a+b) = e Z a + e Z b
  apply (G.rep _ (F.obj Z)).injective
  rw [rep_add,he,he,he,rep_add,F.map_add,Preadditive.comp_add]

lemma shiftedPower (i : ℕ) (n : ℤ) :
    ∃ e : ∀ Z : H, OrientedBasisSpec.pi G Z n ≃+
      OrientedBasisSpec.pi G ((twist G i).obj Z) (deg i n),
    (∀ {U Z : H} (f : U ⟶ Z) a, e Z ((G.pi n).map f a) =
      (G.pi (deg i n)).map ((twist G i).map f) (e U a)) ∧
    ∀ (Z : H) (v : Z ⟶ E ⊗ X T) (a : OrientedBasisSpec.pi G Z n),
      coordinate r x i n ((G.pi n).map v a) =
        (G.pi (deg i n)).map ((twist G i).map v ≫ power r x i) (e Z a) := by
  induction i generalizing n with
  | zero =>
    refine ⟨fun _ => AddEquiv.refl _,fun _ _ => rfl,?_⟩
    intro Z v a
    rw [Functor.map_comp]
    rfl
  | succ i ih =>
    obtain ⟨e,en,he⟩ := ih (n + -2)
    obtain ⟨t,ht⟩ := shiftOnce G n
    refine ⟨fun Z => (t Z).trans (e _),?_,?_⟩
    · intro U Z f a
      have ht' : t Z ((G.pi n).map f a) =
          (G.pi (n + -2)).map (f ▷ G.S (-2)) (t U a) := by
        apply (G.rep _ _).injective
        rw [ht,G.natural,G.natural,ht,comp_whiskerRight,Category.assoc]
      rw [AddEquiv.trans_apply,ht']
      exact en (f ▷ G.S (-2)) (t U a)
    intro Z v a
    have h : cap T r x n ((G.pi n).map v a) =
        (G.pi (n + -2)).map (v ▷ G.S (-2) ≫ capMap T r x) (t Z a) := by
      apply (G.rep _ _).injective
      rw [cap,Equiv.apply_symm_apply,G.natural,G.natural,ht,comp_whiskerRight]
      simp only [Category.assoc]
    rw [coordinate,h,he,(twist G i).map_comp,Category.assoc,power]
    rfl
open Cohomology
/-- Stable form of the relative top-power assertion, without grading
or exactness assumptions on the coefficients. -/
def SphereComparison : Prop :=
  ∀ j, ∃ (K : CW.{0}) (D : ConeModel (A := cw j) (X := cw (j+1)) (inc j) K)
    (R : Free 0 K.val) (q : (S.U (j+1)).F.obj ⟶ R.F.obj)
    (e : (twist G (j+1)).obj (E ⊗ Q.obj R.F.obj) ≅ E),
    (∀ z, (show Map _ _ from q).level 0 ((S.U (j+1)).gen z) =
      R.gen (D.fromCone (coneInclusion (inc j) z))) ∧
    (twist G (j+1)).map (E ◁ u S (j+1)) ≫ power (T := T) r x (j+1) =
      (twist G (j+1)).map (E ◁ Q.map q) ≫ e.hom

lemma top_of_sphere (P : Model S E) (h : SphereComparison S r x) : TopPower S r x P := by
  intro j
  obtain ⟨K,D,R,q,e,hq,he⟩ := h j
  refine ⟨K,D,?_⟩
  intro n
  obtain ⟨c,hc⟩ := P.compare (j+1) K R (D.fromCone.comp (coneInclusion (inc j))) q hq n
  obtain ⟨s,sn,hs⟩ := shiftedPower (T := T) r x (j+1) n
  let F := G.pi (deg (j+1) n)
  refine ⟨(c.trans (s _)).trans ((F.mapIso e).addCommGroupIsoToAddEquiv),?_⟩
  intro a
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,hc,sn]
  change F.map e.hom (F.map _ _) = coordinate r x (j+1) n
    ((G.pi n).map (E ◁ u S (j+1)) (P.t (j+1) n a))
  rw [hs,he,Functor.map_comp]
  rfl

lemma finite_of_sphere (hB : B.coherent) (h : SphereComparison S r x) : FiniteCalculation S r x := by
  obtain ⟨P⟩ := model S hB E
  exact finite_of_relative S r x (relative_of_top S r x P (top_of_sphere S r x P h))


namespace Collapse
open scoped unitInterval
open RankOne
variable {m : ℕ}

abbrev Vec (m : ℕ) := Fin (m+1) → ℂ
def deform (i : Fin m) (t : I) (z : Vec m) : ℕ → ℂ :=
  cons (((t.val * ‖z‖ : ℝ) : ℂ) * z i.castSucc)
    (cons (((t.val * max 0 (‖z (Fin.last m)‖ - ‖z i.castSucc‖) : ℝ) : ℂ) * z (Fin.last m))
      (((‖z‖ - t.val * max ‖z i.castSucc‖ ‖z (Fin.last m)‖ : ℝ) : ℂ) • pad z))

lemma pad_nonzero (z : NZ ℂ m) : pad z.val ≠ 0 := by
  intro e
  apply z.property
  funext i
  simpa only [pad_apply,Pi.zero_apply] using congrFun e i.val

lemma deform_bdd (i : Fin m) (t : I) (z : Vec m) : Bdd (m+3) (deform i t z) := by
  apply cons_bdd
  apply cons_bdd
  intro j hj
  simp [pad,not_lt.mpr hj]

lemma deform_ne (i : Fin m) (t : I) (z : NZ ℂ m) : deform i t z.val ≠ 0 := by
  intro h
  have hz := norm_pos_iff.mpr z.property
  have e : ‖z.val‖ - t.val * max ‖z.val i.castSucc‖ ‖z.val (Fin.last m)‖ = 0 := by
    by_contra ne
    exact cons_ne (cons_ne (smul_ne_zero (Complex.ofReal_ne_zero.mpr ne) (pad_nonzero z)) _) _ h
  have ht : t.val ≠ 0 := by intro a; rw [a,zero_mul,sub_zero] at e; exact hz.ne' e
  have hi : z.val i.castSucc = 0 := by
    simpa [deform,cons,ht,hz.ne'] using congrFun h 0
  have hl : z.val (Fin.last m) ≠ 0 := by
    intro a
    simp [a,hi,hz.ne'] at e
  have hp := norm_pos_iff.mpr hl
  simpa [deform,cons,hi,max_eq_right hp.le,ht,hl] using congrFun h 1

lemma pad_cont : Continuous (pad (n := m) (K := ℂ)) := by
  apply continuous_pi
  intro j
  by_cases h : j < m+1
  · simp only [pad,h,dif_pos]
    exact continuous_apply _
  · simp only [pad,dif_neg h]; exact continuous_const

lemma deform_cont (i : Fin m) : Continuous fun p : I × NZ ℂ m => deform i p.1 p.2.val := by
  have a : Continuous (fun p : I × NZ ℂ m => p.1.val) := continuous_subtype_val.comp continuous_fst
  have b : Continuous (fun p : I × NZ ℂ m => p.2.val) := continuous_subtype_val.comp continuous_snd
  have c := (continuous_apply i.castSucc).comp b
  have d := (continuous_apply (Fin.last m)).comp b
  exact cons_cont ((Complex.continuous_ofReal.comp (a.mul b.norm)).mul c) (cons_cont
    ((Complex.continuous_ofReal.comp (a.mul (continuous_const.max (d.norm.sub c.norm)))).mul d)
    ((Complex.continuous_ofReal.comp (b.norm.sub (a.mul (c.norm.max d.norm)))).smul (pad_cont.comp b)))

lemma deform_smul (i : Fin m) (t : I) (a : ℂ) (z : Vec m) :
    deform i t (a • z) = ((‖a‖ : ℂ) * a) • deform i t z := by
  have h (b c : ℝ) : max (‖a‖ * b) (‖a‖ * c) = ‖a‖ * max b c :=
    (mul_max_of_nonneg _ _ (norm_nonneg a)).symm
  have k (b : ℝ) : max 0 (‖a‖ * b) = ‖a‖ * max 0 b := by simpa using h 0 b
  funext j
  rcases j with _|(_|j) <;>
    simp only [deform,cons,Pi.smul_apply,norm_smul,smul_eq_mul,norm_mul,← mul_sub,
      h,k,pad_smul,Complex.ofReal_mul,Complex.ofReal_sub] <;> ring


lemma peq {p q : RankOneSpec.P} (h : p.space = q.space) : p = q := by
  cases p; cases q; congr

lemma descend (k : ℕ) (f : I → Vec m → ℕ → ℂ)
    (hc : Continuous fun p : I × NZ ℂ m => f p.1 p.2.val)
    (hn : ∀ t (z : NZ ℂ m), f t z.val ≠ 0)
    (hb : ∀ t z, Bdd k (f t z))
    (hs : ∀ t (a : ℂˣ) z, ∃ b : ℂ, b ≠ 0 ∧ f t (a.val • z) = b • f t z) :
    ∃ H : C(I × Lines ℂ m,RankOneSpec.P), ∀ t z, H (t,Projective.line z) = ray (f t z.val) := by
  choose g hg using (line_quotient (K := ℂ) (n := m)).surjective
  let H := fun p : I × Lines ℂ m => ray (f p.1 (g p.2).val)
  have he (t : I) (z : NZ ℂ m) : H (t,Projective.line z) = ray (f t z.val) := by
    let y := g (Projective.line z)
    have h : Projective.line y = Projective.line z := hg _
    have e : (Projective.line y).space = (Projective.line z).space := by rw [h]
    rw [line_span,line_span,pad_span_eq] at e
    obtain ⟨a,ha⟩ := e
    apply peq
    change (ray (f t y.val)).space = _
    rw [ray_space (hn t y) (hb _ _),ray_space (hn t z) (hb _ _)]
    obtain ⟨b,nb,eb⟩ := hs t a z.val
    rw [← ha,show a • z.val = a.val • z.val from rfl,eb,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr nb)]
  refine ⟨⟨H,?_⟩,he⟩
  apply line_quotient.continuous_lift_prod_right
  exact (ray_cont hc (fun p => hn _ _) k (fun _ => hb _ _)).congr fun p => (he _ _).symm
lemma pad_bound (z : Vec m) : Bdd (m+1) (pad z) := fun j h => by simp [pad,not_lt.mpr h]

lemma mix_smul (t : I) (a : ℂ) (v : ℕ → ℂ) : mix t (a • v) = a • mix t v := by
  funext j
  cases j <;> simp [mix,cons] <;> ring

lemma slide :
    ∃ H : C(I × Lines ℂ m,RankOneSpec.P),
      (∀ z : NZ ℂ m, H (0,Projective.line z) = ray (cons 0 (cons 0 (pad z.val)))) ∧
      ∀ z, H (1,z) = ComplexProjectiveSpec.stage m z := by
  let f (t : I) (z : Vec m) := mix t (mix t (pad z))
  have hc : Continuous fun p : I × NZ ℂ m => f p.1 p.2.val := by
    have t := Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_fst : Continuous (@Prod.fst I (NZ ℂ m))))
    have h := pad_cont.comp (continuous_subtype_val.comp (continuous_snd (X := I) (Y := NZ ℂ m)))
    have v : Continuous (fun p : I × NZ ℂ m => mix p.1 (pad p.2.val)) := (t.smul h).add ((continuous_const.sub t).smul (cons_cont continuous_const h))
    exact (t.smul v).add ((continuous_const.sub t).smul (cons_cont continuous_const v))
  obtain ⟨H,hH⟩ := descend (m+3) f hc (fun _ z => mix_ne _ (mix_ne _ (pad_nonzero z)))
    (fun t z => mix_bdd (mix_bdd (pad_bound z) t) t)
    (fun t a z => ⟨a.val,a.ne_zero,by simp only [f,pad_smul,mix_smul]⟩)
  refine ⟨H,fun z => by simp [hH,f,mix],?_⟩
  intro p
  obtain ⟨z,rfl⟩ := line_quotient.surjective p
  simp only [hH,f,mix,(show (1 : I).val = 1 by rfl),Complex.ofReal_one,one_smul,sub_self,zero_smul,add_zero]
  apply peq
  rw [ray_space (pad_nonzero z) (pad_bound _)]
  exact (line_span z).symm

lemma deformMap (i : Fin m) :
    ∃ f : C(Lines ℂ m,RankOneSpec.P), (ComplexProjectiveSpec.stage m).Homotopic f ∧
      ∀ z : NZ ℂ m, f (Projective.line z) = ray (deform i 1 z.val) := by
  obtain ⟨H,hH⟩ := descend (m+3) (deform i) (deform_cont i) (deform_ne i) (deform_bdd i)
    (fun t a z => ⟨_,mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero))
      a.ne_zero,deform_smul i t a.val z⟩)
  obtain ⟨L,hL,h1⟩ := slide (m := m)
  let g : C(Lines ℂ m,RankOneSpec.P) := ⟨fun p => L (0,p),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨⟨fun p => H (1,p),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    (ContinuousMap.Homotopic.symm (f := g) ⟨⟨L,fun _ => rfl,h1⟩⟩).trans
      ⟨⟨H,?_,fun _ => rfl⟩⟩,hH 1⟩
  intro p
  obtain ⟨z,rfl⟩ := line_quotient.surjective p
  change H _ = L _
  rw [hH,hL]
  apply peq
  rw [ray_space (deform_ne i 0 z) (deform_bdd i _ _),
    ray_space (cons_ne (cons_ne (pad_nonzero z) _) _) (cons_bdd (cons_bdd (pad_bound _) _) _)]
  have e : deform i 0 z.val = (‖z.val‖ : ℂ) • cons 0 (cons 0 (pad z.val)) := by
    funext j
    rcases j with _|(_|j) <;> simp [deform,cons]
  rw [e,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)))]

def Inside (z : Vec m) := ∀ i : Fin m, ‖z i.castSucc‖ < ‖z (Fin.last m)‖

lemma norm_inside {z : Vec m} (h : Inside z) : ‖z‖ = ‖z (Fin.last m)‖ := by
  apply le_antisymm _ (norm_le_pi_norm z _)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact Fin.lastCases le_rfl (fun j => (h j).le) i

lemma norm_outside {z : Vec m} (h : ¬Inside z) : ∃ i : Fin m, ‖z i.castSucc‖ = ‖z‖ := by
  unfold Inside at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => ‖z i.castSucc‖)
    ⟨j,Finset.mem_univ _⟩
  refine ⟨i,le_antisymm (norm_le_pi_norm z _) ?_⟩
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  exact Fin.lastCases (hj.trans (hi j (Finset.mem_univ _))) (fun l => hi l (Finset.mem_univ _)) k

lemma outside (z : NZ ℂ m) (h : ¬Inside z.val) :
    ∃ i : Fin m, (ray (deform i 1 z.val)).space = RankOneSpec.infinity := by
  obtain ⟨i,hi⟩ := norm_outside h
  have le := norm_le_pi_norm z.val (Fin.last m)
  have hp := norm_pos_iff.mpr z.property
  have hz : z.val i.castSucc ≠ 0 := norm_ne_zero_iff.mp (hi.trans_ne hp.ne')
  have e : deform i 1 z.val = ((‖z.val‖ : ℂ) * z.val i.castSucc) • cons 1 0 := by
    funext j
    rcases j with _|(_|j) <;>
      simp [deform,hi,max_eq_left le,max_eq_left (sub_nonpos.mpr le),cons]
  refine ⟨i,?_⟩
  rw [ray_space (deform_ne i 1 z) (deform_bdd i _ _),e,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hz)),RankOneSpec.infinity,pad_two]
  have zero : cons 0 0 = 0 := by funext j; cases j <;> rfl
  rw [zero]

def radial (w : ℂ) := w / ((1 - ‖w‖ : ℝ) : ℂ)

lemma inside (z : NZ ℂ m) (h : Inside z.val) (i : Fin m) :
    (ray (deform i 1 z.val)).space =
      RankOneSpec.affine (radial (z.val i.castSucc / z.val (Fin.last m))) := by
  have le := h i
  have hn := norm_inside h
  have hp := (norm_pos_iff.mpr z.property).trans_eq hn
  have hu := norm_ne_zero_iff.mp hp.ne'
  let a := ((‖z.val (Fin.last m)‖ - ‖z.val i.castSucc‖ : ℝ) : ℂ) * z.val (Fin.last m)
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr le).ne') hu
  have e : deform i 1 z.val = a • cons (radial (z.val i.castSucc / z.val (Fin.last m))) (cons 1 0) := by
    funext j
    rcases j with _|(_|j)
    · simp only [deform,cons,(show (1 : I).val = 1 by rfl),one_mul,hn,Pi.smul_apply,smul_eq_mul,
        radial,norm_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
      have hb := Complex.ofReal_ne_zero.mpr hp.ne'
      have hc := Complex.ofReal_ne_zero.mpr (sub_pos.mpr le).ne'
      rw [Complex.ofReal_sub] at hc
      unfold a
      rw [Complex.ofReal_sub,← div_self hb,← sub_div]
      field_simp <;> ring
    · simp [deform,cons,max_eq_right (sub_pos.mpr le).le,a]
    · simp [deform,cons,hn,max_eq_right le.le]
  rw [ray_space (deform_ne i 1 z) (deform_bdd i _ _),e,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha),RankOneSpec.affine,pad_two]

def projected (T : Charts B G W) (p : RankOneSpec.P) : (W.g 1).F.obj.val.level 2 :=
  (show Map _ _ from T.proj).level 2 ((B.day _ _).p 0 2 (T.P.gen (.inl p))
    (T.N.gen (.inl PUnit.unit)))

/-- Deform each copy of the stage map independently. After projection
one factor is trivial off the polydisc, and on it each factor is given
by the specified positive bottom chart. -/
theorem factors (T : Charts B G W) (m : ℕ) :
    ∃ f : Fin m → C(Lines ℂ m,RankOneSpec.P),
      (∀ i, (ComplexProjectiveSpec.stage m).Homotopic (f i)) ∧
      (∀ z : NZ ℂ m, ¬Inside z.val → ∃ i,
        projected T (f i (Projective.line z)) = ((W.g 1).F.obj.val.level 2).point) ∧
      ∀ z : NZ ℂ m, Inside z.val → ∀ i,
        projected T (f i (Projective.line z)) =
          (show Map _ _ from T.bottom).level 2
            (T.cell.gen (OnePoint.some (fun _ => radial (z.val i.castSucc / z.val (Fin.last m))))) := by
  choose f hf he using fun i : Fin m => deformMap i
  refine ⟨f,hf,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := outside z hz
    have e : f i (Projective.line z) = W.coord.p :=
      peq (by rw [he,hi,W.coord.base])
    refine ⟨i,?_⟩
    rw [e,projected,T.project,← T.infinity]
    exact (((show Map _ _ from T.bottom).level 2).comp T.cell.gen).point_eq
  · intro z hz i
    rw [projected,T.project]
    exact (T.affine _ _ (by rw [he]; exact inside z hz i)).symm

end Collapse

namespace QuotientCell
open scoped unitInterval OnePoint
open Cohomology ThomLevels
abbrev Plane (m : ℕ) := Fin m → ℂ

def split (m : ℕ) : Plane (m+1) ≃ₜ ℂ × Plane m where
  toFun z := (z 0, fun i => z i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by funext i; cases i using Fin.cases <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j =>
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd

lemma cellObj (m : ℕ) : IsObject (compactify (Plane m)) := by
  induction m with
  | zero =>
    let f : ULift.{0} Bool → OnePoint (Plane 0) :=
      fun x => if x.down then OnePoint.some 0 else ∞
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [f]
      · intro x
        induction x using OnePoint.rec with
        | infty => exact ⟨⟨false⟩,rfl⟩
        | coe x => exact ⟨⟨true⟩,congrArg OnePoint.some (Subsingleton.elim _ x)⟩
    letI : CompactSpace (Incidence.sphere.{0} 0) := inferInstanceAs (CompactSpace (ULift.{0} Bool))
    letI : DiscreteTopology (Incidence.sphere.{0} 0) := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
    letI : T2Space (compactify (Plane 0)) := inferInstanceAs (T2Space (OnePoint (Plane 0)))
    let e : Incidence.sphere.{0} 0 ≃ₜ compactify (Plane 0) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) continuous_of_discreteTopology
    exact Incidence.transferObj (X := Incidence.sphere 0) e rfl (Incidence.sphereObj 0)
  | succ m ih =>
    obtain ⟨e,he,_⟩ := complexLineFormula (Plane m)
    apply Incidence.transferObj (X := suspension (suspension (compactify (Plane m))))
      (e.trans (split m).symm.onePointCongr)
    · exact congrArg (split m).symm.onePointCongr he
    · exact Incidence.suspObj ⟨_,Incidence.suspObj ⟨_,ih⟩⟩

abbrev cell (m : ℕ) : CW.{0} := ⟨_,cellObj m⟩

lemma free (B : Presentation) (K : CW.{0}) : Nonempty (Free 0 K.val) := by
  obtain ⟨w,c,z,hz⟩ := K.property.2.some
  let F : U := ⟨⟨fun _ => K.val,fun _ => ⟨ContinuousMap.const _ K.val.point,rfl⟩⟩,
    fun _ => K.property.1⟩
  have hv : HasVertex K.val := by
    refine ⟨w,c,?_⟩
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      rw [Subsingleton.elim y z]
      exact hz
    · rintro rfl
      exact ⟨z,hz⟩
  obtain ⟨g⟩ := generatorExists (E := F) (n := 0) hv B.cof
  exact ⟨⟨g.F,(g.compare.hom.level 0).comp g.gen,g.orthFree⟩⟩

open P202.Cellular P202Specs.CellularChains Grass ComplexProjectiveSpec
open Topology
set_option backward.defeqAttrib.useBackward true
lemma extension (j : ℕ) : Incidence.ExtendsAlong (Set.range (stage j)) (Set.range (stage (j+1)))
    (fun _ h => by obtain ⟨a,rfl⟩ := h; exact ⟨ComplexProjective.inc (Nat.le_succ j) a,rfl⟩) := by
  obtain ⟨M,_⟩ := LineSpaces.complexCells
  let _ := M.cw
  have stage_eq (n : ℕ) : Set.range (stage n) = skeletonLT RankOneSpec.P (2*(n+1)) := by
    obtain ⟨A,ha,hc,_⟩ := M.stages (n+1)
    change Set.range (extendPlane (𝕜 := ℂ) (r := 1) (s := ↑(n+1 : ℕ)) le_top) = _
    rw [← ha]
    ext p
    simp only [Subcomplex.carrier,skeletonLT,Set.mem_iUnion,Subtype.exists]
    have cells (k) (c : Cell RankOneSpec.P k) : c ∈ A.cells k ↔ k < 2*(n+1) := by
      rw [hc]
      have d := M.dimension k c
      simp [Schubert.dim] at d
      conv_rhs => lhs; rw [← d]
      simp [Schubert.bounded,Fin.forall_fin_one]
    constructor
    · rintro ⟨k,c,h,hp⟩
      exact ⟨k,(cells k c).mp h,c,hp⟩
    · rintro ⟨k,h,c,hp⟩
      exact ⟨k,c,(cells k c).mpr h,hp⟩
  suffices ∀ h, Incidence.ExtendsAlong (Set.range (stage j)) (Set.range (stage (j+1))) h from this _
  rw [stage_eq,stage_eq]
  exact Incidence.extendsSkeleton _ _
lemma stage_emb (j : ℕ) : IsEmbedding (stage j) := by
  obtain ⟨M,_⟩ := LineSpaces.complexCells
  obtain ⟨_,_,_,h,_⟩ := M.stages (j+1)
  exact h

lemma coneHEP (j : ℕ) :
    ∃ F : C(I × (cw (j+1)).val,mappingCone (inc j)),
    (∀ x, F (0,x) = coneInclusion (inc j) x) ∧
    ∀ t a, F (t,inc j a) = coneCylinder (inc j) (t,a) := by
  let i := inc j
  let e := (stage_emb j).toHomeomorph
  let d := (stage_emb (j+1)).toHomeomorph
  let Z := mappingCone i
  let f : C(Set.range (stage (j+1)),Z) := ⟨fun y => coneInclusion i (.inl (d.symm y)),
    (coneInclusion i).hom.continuous.comp (continuous_inl.comp d.symm.continuous)⟩
  let g : C(I × Set.range (stage j),Z) :=
    ⟨fun p => coneCylinder i (p.1,.inl (e.symm p.2)),
      (coneCylinder i).continuous.comp (continuous_fst.prodMk
        (continuous_inl.comp (e.symm.continuous.comp continuous_snd)))⟩
  obtain ⟨L,h0,ht⟩ := extension j Z f g (by
    intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    change coneCylinder i (0,.inl (e.symm (e b))) =
      coneInclusion i (.inl (d.symm (d (ComplexProjective.inc (Nat.le_succ j) b))))
    rw [e.symm_apply_apply,d.symm_apply_apply,coneCylinder_zero]
    rfl)
  let h : C(I × Lines ℂ (j+1),Z) := ⟨fun p => L (p.1,d p.2),
    L.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))⟩
  let F : C(I × (cw (j+1)).val,Z) :=
    ⟨Sum.elim h (fun _ : I × (PUnit : Type) => Z.point) ∘ Homeomorph.prodSumDistrib,
      (h.continuous.sumElim continuous_const).comp Homeomorph.prodSumDistrib.continuous⟩
  refine ⟨F,?_,?_⟩
  · rintro (y|⟨⟩)
    · refine (h0 (d y)).trans ?_
      change coneInclusion i (.inl (d.symm (d y))) = _
      rw [d.symm_apply_apply]
    · exact (coneInclusion i).point_eq.symm
  · intro t
    rintro (a|⟨⟩)
    · refine (ht t (e a)).trans ?_
      change coneCylinder i (t,.inl (e.symm (e a))) = _
      rw [e.symm_apply_apply]
    · exact (coneCylinder_point i t).symm

lemma lower_zero (j : ℕ) (p : Lines ℂ j) :
    ComplexProjective.inc (Nat.le_succ j) p ∉ domain (Fin.last (j+1)) := by
  rintro ⟨v,hv,ne⟩
  obtain ⟨a,ha⟩ := p.represented
  change v ∈ p.space at hv
  rw [← ha] at hv
  obtain ⟨y,rfl⟩ := hv
  obtain ⟨N,hN,hz,_⟩ := a.orth
  exact ne (hz y (j+1) (WithTop.coe_le_coe.mp hN))

lemma lower_of_zero {j : ℕ} (p : Lines ℂ (j+1))
    (hp : p ∉ domain (Fin.last (j+1))) :
    ∃ y, ComplexProjective.inc (Nat.le_succ j) y = p := by
  obtain ⟨z,rfl⟩ := line_quotient.surjective p
  have hz : z.val (Fin.last (j+1)) = 0 := not_not.mp (mt (line_domain _ z).mpr hp)
  let y : NZ ℂ j := ⟨fun i => z.val i.castSucc,by
    intro h
    apply z.property
    funext i
    exact Fin.lastCases hz (fun a => congrFun h a) i⟩
  refine ⟨Projective.line y,Projective.line_ext ?_⟩
  change (Projective.line y).space = _
  rw [line_span,line_span]
  have e : pad y.val = pad z.val := by
    funext k
    by_cases h : k < j+1
    · simp only [pad,dif_pos h,dif_pos (show k < j+1+1 by omega)]
      rfl
    by_cases g : k = j+1
    · subst k
      rw [show pad z.val (j+1) = z.val (Fin.last (j+1)) from pad_apply z.val (Fin.last (j+1)),hz]
      simp [pad]
    simp [pad,h,show ¬k < j+1+1 by omega]
  rw [e]

variable {m : ℕ}
def shrink (t : I) (w : ℂ) := w / ((1 + t.val * ‖w‖ : ℝ) : ℂ)
def expand (t : I) (z : ℂ) := z / ((1 - t.val * ‖z‖ : ℝ) : ℂ)

lemma denom (t : I) (w : ℂ) : 0 < 1 + t.val * ‖w‖ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg t.property.1 (norm_nonneg w))

lemma shrink_properties (t : I) (w : ℂ) :
    t.val * ‖shrink t w‖ < 1 ∧ expand t (shrink t w) = w := by
  have h := denom t w
  have e : 1 - t.val * ‖shrink t w‖ = (1 + t.val * ‖w‖)⁻¹ := by
    rw [shrink,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    field_simp
    ring
  refine ⟨sub_pos.mp (e.symm ▸ inv_pos.mpr h),?_⟩
  rw [expand,e,Complex.ofReal_inv,div_inv_eq_mul,shrink,div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr h.ne')]

lemma shrink_expand (t : I) (w : ℂ) (h : t.val * ‖w‖ < 1) :
    shrink t (expand t w) = w := by
  have p := sub_pos.mpr h
  have e : 1 + t.val * ‖expand t w‖ = (1 - t.val * ‖w‖)⁻¹ := by
    rw [expand,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    field_simp
    ring
  rw [shrink,e,Complex.ofReal_inv,div_inv_eq_mul,expand,div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr p.ne')]

def chart (m : ℕ) := domain (K := ℂ) (Fin.last m)
def coord (p : Lines ℂ m) := Projective.affine (Fin.last m) p

def region (m : ℕ) : Set (I × Lines ℂ m) :=
  {p | p.2 ∈ chart m ∧ ∀ i, p.1.val * ‖coord p.2 i‖ < 1}

def output (p : I × Lines ℂ m) : Plane m := fun i => expand p.1 (coord p.2 i)
def source (p : I × Plane m) : I × Lines ℂ m :=
  (p.1,Projective.line (Projective.insert (Fin.last m) (fun i => shrink p.1 (p.2 i))))

lemma coord_source (p : I × Plane m) (i : Fin m) :
    coord (source p).2 i = shrink p.1 (p.2 i) := by
  unfold coord Projective.affine source
  simp only [ratio_line,insert_i,insert_other,div_one]

lemma source_mem (p : I × Plane m) : source p ∈ region m := by
  refine ⟨(line_domain _ _).mpr (by simp),fun i => ?_⟩
  rw [coord_source]
  exact (shrink_properties _ _).1

lemma output_source (p : I × Plane m) : output (source p) = p.2 := by
  funext i
  rw [output,coord_source]
  exact (shrink_properties _ _).2

lemma source_output (p : I × Lines ℂ m) (h : p ∈ region m) :
    source (p.1,output p) = p := by
  refine Prod.ext rfl ?_
  have e : (fun i => shrink p.1 (output p i)) = coord p.2 :=
    funext fun i => shrink_expand _ _ (h.2 i)
  change Projective.line (Projective.insert (Fin.last m) (fun i => shrink p.1 (output p i))) = _
  rw [e]
  exact insert_affine _ _ h.1

lemma source_cont : Continuous (source (m := m)) := by
  apply continuous_fst.prodMk
  apply line_quotient.continuous.comp
  apply (insert_cont _).comp
  apply continuous_pi
  intro i
  have w := (continuous_apply i).comp (continuous_snd (X := I) (Y := Plane m))
  exact w.div (Complex.continuous_ofReal.comp (continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).mul w.norm))) fun _ =>
      Complex.ofReal_ne_zero.mpr (denom _ _).ne'
lemma coord_cont (i : Fin m) :
    ContinuousOn (fun p : I × Lines ℂ m => coord p.2 i) (Prod.snd ⁻¹' chart m) :=
  (ratio_cont _ _).comp continuous_snd.continuousOn (fun _ h => h)

lemma region_open : IsOpen (region m) := by
  have ho : IsOpen (Prod.snd ⁻¹' chart m : Set (I × Lines ℂ m)) :=
    (domain_open _).preimage continuous_snd
  let f : I × Lines ℂ m → Fin m → ℝ := fun p i => p.1.val * ‖coord p.2 i‖
  have hf : ContinuousOn f (Prod.snd ⁻¹' chart m) :=
    continuousOn_pi.mpr fun i =>
      (continuous_subtype_val.comp continuous_fst).continuousOn.mul (coord_cont i).norm
  apply hf.isOpen_inter_preimage ho (t := {x | ∀ i, x i < 1})
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply _) continuous_const

lemma output_cont : ContinuousOn (output (m := m)) (region m) := by
  apply continuousOn_pi.mpr
  intro i
  have w := (coord_cont i).mono (show region m ⊆ Prod.snd ⁻¹' chart m from fun _ h => h.1)
  exact w.div (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub
    ((continuous_subtype_val.comp continuous_fst).continuousOn.mul w.norm))) fun p hp =>
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hp.2 i)).ne'

open scoped Classical in
def project (p : I × Lines ℂ m) : OnePoint (Plane m) :=
  if p ∈ region m then OnePoint.some (output p) else ∞

lemma project_source (p : I × Plane m) : project (source p) = OnePoint.some p.2 := by
  rw [project,if_pos (source_mem p),output_source]

lemma project_cont : Continuous (project (m := m)) := by
  letI : T2Space (Lines ℂ m) := lines_t2
  apply continuous_def.mpr
  intro U hu
  by_cases h : ∞ ∈ U
  · let V := (OnePoint.some ⁻¹' U : Set (Plane m))ᶜ
    have hv : IsCompact V := ((OnePoint.isOpen_iff_of_mem h).mp hu).2
    have e : (project ⁻¹' U)ᶜ = source '' (Set.univ ×ˢ V) := by
      ext p
      constructor
      · intro hp
        change project p ∉ U at hp
        have hr : p ∈ region m := by
          by_contra hn
          rw [project,if_neg hn] at hp
          contradiction
        rw [project,if_pos hr] at hp
        exact ⟨(p.1,output p),⟨trivial,hp⟩,source_output p hr⟩
      · rintro ⟨q,hq,rfl⟩
        change project (source q) ∉ U
        rw [project_source]
        exact hq.2
    rw [← isClosed_compl_iff,e]
    exact ((isCompact_univ.prod hv).image source_cont).isClosed
  · have e : project ⁻¹' U = region m ∩ output ⁻¹' (OnePoint.some ⁻¹' U) := by
      ext p
      by_cases hp : p ∈ region m <;> simp [project,hp,h]
    rw [e]
    exact output_cont.isOpen_inter_preimage region_open (OnePoint.continuous_coe.isOpen_preimage _ hu)

def collapse (m : ℕ) (t : I) : BasedMap (cw m).val (cell m).val :=
  ⟨⟨Sum.elim (fun z : Lines ℂ m => project (t,z)) (fun _ => ∞),
    (project_cont.comp (continuous_const.prodMk continuous_id)).sumElim continuous_const⟩,rfl⟩

lemma collapse_cont (m : ℕ) :
    Continuous fun a : I × (cw m).val => collapse m a.1 a.2 :=
  ((project_cont.sumElim (continuous_const (y := (∞ : OnePoint (Plane m))) (X := I × (PUnit : Type)))).comp
    Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨_,_|_⟩ <;> rfl)

lemma collapse_quot (m : ℕ) : IsQuotientMap (collapse m 0) := by
  have : CompactSpace (Lines ℂ m) := lines_compact
  have : CompactSpace (cw m).val := inferInstanceAs (CompactSpace (Lines ℂ m ⊕ (PUnit : Type)))
  have : T2Space (cell m).val := inferInstanceAs (T2Space (OnePoint (Plane m)))
  apply (collapse m 0).hom.continuous.isClosedMap.isQuotientMap (collapse m 0).hom.continuous
  intro z
  change OnePoint (Plane m) at z
  induction z using OnePoint.rec with
  | infty => exact ⟨.inr .unit,rfl⟩
  | coe z => exact ⟨.inl (source (0,z)).2,project_source (0,z)⟩

lemma collapse_zero (j : ℕ) (t : I) (a : (cw j).val) :
    collapse (j+1) t (inc j a) = (cell (j+1)).val.point := by
  rcases a with a|_
  · change project (t,ComplexProjective.inc (Nat.le_succ j) a) = ∞
    exact if_neg fun h => lower_zero j a h.1
  · rfl

lemma outside_range (j : ℕ) (y : (cw (j+1)).val) (h : y ∉ Set.range (inc j)) :
    ∃ w : Plane (j+1), y = Sum.inl (source (0,w)).2 := by
  rcases y with p|⟨⟩
  · have hp : p ∈ domain (Fin.last (j+1)) := by
      by_contra hn
      obtain ⟨a,rfl⟩ := lower_of_zero p hn
      exact h ⟨.inl a,rfl⟩
    have hr : ((0 : I),p) ∈ region (j+1) := ⟨hp,fun i => by simp⟩
    exact ⟨_,congrArg Sum.inl (congrArg Prod.snd (source_output _ hr)).symm⟩
  · exact (h ⟨.inr .unit,rfl⟩).elim

lemma collapse_ker (j : ℕ) (y z : (cw (j+1)).val) (h : collapse (j+1) 0 y = collapse (j+1) 0 z) :
    y = z ∨ y ∈ Set.range (inc j) ∧ z ∈ Set.range (inc j) := by
  have eq (w : Plane (j+1)) :
      collapse (j+1) 0 (.inl (source (0,w)).2) = OnePoint.some w := project_source (0,w)
  by_cases hy : y ∈ Set.range (inc j)
  · refine Or.inr ⟨hy,?_⟩
    obtain ⟨a,rfl⟩ := hy
    by_contra hz
    obtain ⟨w,rfl⟩ := outside_range j z hz
    rw [collapse_zero,eq] at h
    exact OnePoint.coe_ne_infty _ h.symm
  obtain ⟨u,rfl⟩ := outside_range j y hy
  rw [eq] at h
  by_cases hz : z ∈ Set.range (inc j)
  · obtain ⟨a,rfl⟩ := hz
    rw [collapse_zero] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  obtain ⟨v,rfl⟩ := outside_range j z hz
  rw [eq] at h
  cases OnePoint.coe_injective h
  exact .inl rfl
lemma cone (j : ℕ) :
    ∃ D : ConeModel (A := cw j) (X := cw (j+1)) (inc j) (cell (j+1)),
      ∀ z, D.fromCone (coneInclusion (inc j) z) = collapse (j+1) 1 z := by
  obtain ⟨F,h0,ht⟩ := coneHEP j
  obtain ⟨D,hd,_⟩ := Incidence.quotientCone (A := cw j) (X := cw (j+1)) (Y := cell (j+1))
    (inc j) (collapse (j+1) 0) (collapse_quot _) (collapse_ker j) (collapse_zero j 0) F h0 ht
  let K := (cell (j+1)).val
  choose g hg using (collapse_quot (j+1)).surjective
  let H := fun p : I × K => collapse (j+1) p.1 (g p.2)
  have he (t : I) (z : (cw (j+1)).val) : H (t,collapse (j+1) 0 z) = collapse (j+1) t z := by
    unfold H
    dsimp only
    generalize hu : g _ = u
    have e : collapse (j+1) 0 u = collapse (j+1) 0 z := hu ▸ hg _
    rcases collapse_ker j u z e with rfl|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    · rfl
    rw [collapse_zero,collapse_zero]
  have hc : Continuous H := (collapse_quot (j+1)).continuous_lift_prod_right
    ((collapse_cont _).congr fun p => (he _ _).symm)
  have hb (t : I) : H (t,K.point) = K.point := he t (.inr .unit)
  let b : BasedMap K K := ⟨⟨fun z => H (1,z),hc.comp (continuous_const.prodMk continuous_id)⟩,hb 1⟩
  have hom (Z : BasedSpace.{0}) (v : BasedMap Z K) :
      v.hom.HomotopicRel (b.comp v).hom {Z.point} := by
    refine ⟨⟨⟨⟨fun p => H (p.1,v p.2),hc.comp (continuous_fst.prodMk
      (v.hom.continuous.comp continuous_snd))⟩,fun z => hg (v z),fun _ => rfl⟩,?_⟩⟩
    rintro t z (rfl : z = Z.point)
    change H (_,v _) = v _
    rw [v.point_eq,hb]
  refine ⟨⟨D.toCone,b.comp D.fromCone,?_,?_⟩,?_⟩
  · exact (hom K (D.fromCone.comp D.toCone)).symm.trans D.left
  · exact ((hom _ D.fromCone).symm.comp_continuousMap D.toCone.hom).trans D.right
  · intro z
    change H (1,D.fromCone _) = _
    rw [hd,he]
lemma region_iff (z : NZ ℂ m) :
    ((1 : I),Projective.line z) ∈ region m ↔ Collapse.Inside z.val := by
  constructor
  · rintro ⟨hp,h⟩ i
    have h0 := (line_domain _ _).mp hp
    have hi := h i
    simp only [coord,Projective.affine,ratio_line,Fin.succAbove_last_apply,norm_div,
      show (1 : I).val = 1 from rfl,one_mul] at hi
    exact (div_lt_one (norm_pos_iff.mpr h0)).mp hi
  · intro h
    have hp := (norm_pos_iff.mpr z.property).trans_eq (Collapse.norm_inside h)
    refine ⟨(line_domain _ _).mpr (norm_ne_zero_iff.mp hp.ne'),fun i => ?_⟩
    simp only [coord,Projective.affine,ratio_line,Fin.succAbove_last_apply,norm_div,
      show (1 : I).val = 1 from rfl,one_mul]
    exact (div_lt_one hp).mpr (h i)

theorem comparison (T : Charts B G W) (j : ℕ) :
    ∃ (D : ConeModel (A := cw j) (X := cw (j+1)) (inc j) (cell (j+1)))
      (f : Fin (j+1) → C(Lines ℂ (j+1),RankOneSpec.P)),
    (∀ i, (ComplexProjectiveSpec.stage (j+1)).Homotopic (f i)) ∧
    ∀ p : Lines ℂ (j+1),
      (D.fromCone (coneInclusion (inc j) (.inl p)) = (cell (j+1)).val.point ∧
        ∃ i, Collapse.projected T (f i p) = ((W.g 1).F.obj.val.level 2).point) ∨
      ∃ w : Plane (j+1), D.fromCone (coneInclusion (inc j) (.inl p)) = OnePoint.some w ∧
        ∀ i, Collapse.projected T (f i p) =
          (show Map _ _ from T.bottom).level 2 (T.cell.gen (OnePoint.some (fun _ => w i))) := by
  obtain ⟨D,hD⟩ := cone j
  obtain ⟨f,hf,ho,hi⟩ := Collapse.factors T (j+1)
  refine ⟨D,f,hf,?_⟩
  intro p
  obtain ⟨z,rfl⟩ := line_quotient.surjective p
  rw [hD]
  by_cases h : Collapse.Inside z.val
  · refine Or.inr ⟨output (1,Projective.line z),?_,?_⟩
    · change project _ = _
      rw [project,if_pos ((region_iff z).mpr h)]
    · intro i
      simp only [output,expand,coord,Projective.affine,ratio_line,Fin.succAbove_last_apply,
        show (1 : I).val = 1 from rfl,one_mul]
      exact hi z h i
  · refine Or.inl ⟨?_,ho z h⟩
    change project _ = ∞
    rw [project,if_neg (mt (region_iff z).mp h)]
end QuotientCell
namespace Words
open ConvolutionSpec Enriched
abbrev Co := CofibrantObject C
abbrev lev (A : Co) (n : ℕ) := A.obj.val.level n
abbrev eval {A Z : Co} (v : A ⟶ Z) (n : ℕ) := (show Map _ _ from v.hom).level n
abbrev pair (B : Presentation) (A Z : Co) (a b : ℕ) := (B.day A.obj Z.obj).p a b

lemma induced {A Z A' Z' : Co} (B : Presentation) (f : A ⟶ A') (g : Z ⟶ Z')
    {a b : ℕ} (y : lev A a) (z : lev Z b) :
    eval (f ⊗ₘ g) _ (pair B A Z a b y z) = pair B A' Z' a b (eval f a y) (eval g b z) :=
  B.induced f.hom g.hom a b y z

lemma comp {A Z R : Co} (f : A ⟶ Z) (g : Z ⟶ R) (n) (y : lev A n) :
    eval (f ≫ g) n y = eval g n (eval f n y) := rfl

def Spans {A : Co} {a : ℕ} {I : Type} (v : I → lev A a) : Prop :=
  ∀ n (x : lev A n), x = (lev A n).point ∨ ∃ i, ∃ j : J a n, A.obj.val.act j (v i) = x

lemma free_spans {K : BasedSpace.{0}} (hk : IsCGWH K) {a : ℕ} (P : Free a K) :
    Spans (A := P.F) (a := a) P.gen := by
  let L : Spaces.Objects.{0} := ⟨K,hk⟩
  obtain ⟨f,hf⟩ := (P.universal (F L a) (generator L a)).exists
  let g := freeLift (X := P.F.obj) (K := L) (a := a) P.gen
  have hg (z) : g.level a (generator L a z) = P.gen z := P.F.obj.property.identity _ _
  have he : f ≫ (show F L a ⟶ P.F.obj from g) = 𝟙 _ :=
    (P.universal _ P.gen).unique (fun z => (congrArg (g.level a) (hf z)).trans (hg z))
      (fun _ => rfl)
  intro n y
  obtain ⟨⟨j,z⟩,hj⟩ := (cellQ L).surjective ((show Map _ _ from f).level n y)
  change Enriched.cell L j z = _ at hj
  refine Or.inr ⟨z,j,?_⟩
  have e := cell_formula (K := L) g j z
  change g.level _ _ = P.F.obj.val.act j (g.level a (generator L a z)) at e
  rw [hg,hj] at e
  exact e.symm.trans (congrArg (fun h : P.F.obj ⟶ P.F.obj => (show Map _ _ from h).level n y) he)

lemma tensor_spans (B : Presentation) {A Z : Co} {a b : ℕ} {I : Type}
    {v : I → lev A a} {w : lev Z b} (hv : Spans (A := A) (a := a) v)
    (hw : Spans (A := Z) (a := b) (fun _ : Unit => w)) :
    Spans (A := A ⊗ Z) (a := a+b) (fun i => pair B A Z a b (v i) w) := by
  intro n y
  let d := B.day A.obj Z.obj
  obtain ⟨k,l,j,p,q,rfl⟩ := Convolution.onto d y
  rw [← Convolution.actP]
  let t := Convolution.pairing d
  change _ = _ ∨ _
  rcases hv k p with rfl|⟨i,u,rfl⟩
  · left
    rw [show d.p k l _ q = _ from t.left k l q]
    exact (A.obj ⊗ Z.obj).property.based j
  rcases hw l q with rfl|⟨_,s,rfl⟩
  · left
    rw [show d.p k l _ _ = _ from t.right k l _]
    exact (A.obj ⊗ Z.obj).property.based j
  right
  refine ⟨i,compose j (directSum u s),?_⟩
  exact ((A.obj ⊗ Z.obj).property.composition j (directSum u s) _).trans
    (congrArg ((A.obj ⊗ Z.obj).val.act j) (t.nat u s (v i) w).symm)

lemma spans_ext {A Z : Co} {a : ℕ} {I : Type} {v : I → lev A a}
    (hv : Spans (A := A) (a := a) v) (f g : A ⟶ Z) (h : ∀ i, eval f a (v i) = eval g a (v i)) :
    f = g := by
  apply ObjectProperty.hom_ext
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro y
  rcases hv n y with rfl|⟨i,j,rfl⟩
  · exact (eval f n).point_eq.trans (eval g n).point_eq.symm
  · rw [Map.natural,Map.natural]
    exact congrArg (Z.obj.val.act j) (h i)

def susp (N : Co) : ℕ → Co ⥤ Co
  | 0 => 𝟭 Co
  | n+1 => tensorRight N ⋙ susp N n

def peel (N : Co) : ∀ (n : ℕ) (Y A : Co),
    (susp N n).obj (Y ⊗ A) ≅ Y ⊗ (susp N n).obj A
  | 0, _, _ => Iso.refl _
  | n+1,Y,A => (susp N n).mapIso (α_ Y A N) ≪≫ peel N n Y (A ⊗ N)

def len : ℕ → ℕ → ℕ
  | 0,a => a
  | n+1,a => len n (a+2)

variable (B) {N : Co} (w : lev N 2)

def vec : ∀ (n : ℕ) (A : Co) (a : ℕ), lev A a → lev ((susp N n).obj A) (len n a)
  | 0,_,_,y => y
  | n+1,A,a,y => vec n (A ⊗ N) (a+2) (pair B A N a 2 y w)

lemma vec_natural (n : ℕ) {A Z : Co} (f : A ⟶ Z) (a : ℕ) (y : lev A a) :
    eval ((susp N n).map f) _ (vec B w n A a y) = vec B w n Z a (eval f a y) := by
  induction n generalizing A Z a with
  | zero => rfl
  | succ n ih =>
    rw [vec,vec]
    change eval ((susp N n).map (f ▷ N)) _ _ = _
    erw [ih,← tensorHom_id,induced]
    rfl

lemma vec_spans (hw : Spans (A := N) (a := 2) (fun _ : Unit => w)) (n : ℕ)
    {A : Co} {a : ℕ} {I : Type} {v : I → lev A a} (h : Spans (A := A) (a := a) v) :
    Spans (A := (susp N n).obj A) (a := len n a) (fun i => vec B w n A a (v i)) := by
  induction n generalizing A a with
  | zero => exact h
  | succ n ih => exact ih (tensor_spans B h hw)

def widen : ∀ (n : ℕ) {a b : ℕ}, J a b → J (len n a) (len n b)
  | 0,_,_,j => j
  | n+1,_,_,j => widen n (directSum j (unit 2))

abbrev action (A : Co) {a b : ℕ} (j : J a b) (z : lev A a) := A.obj.val.act j z

lemma natural {A Z : Co} (f : A ⟶ Z) {a b : ℕ} (j : J a b) (z : lev A a) :
    eval f _ (action A j z) = action Z j (eval f _ z) :=
  (show Map _ _ from f.hom).natural j z

lemma vec_action (n : ℕ) (A : Co) {a b : ℕ} (j : J a b) (z : lev A a) :
    vec B w n A b (action A j z) =
      action ((susp N n).obj A) (widen n j) (vec B w n A a z) := by
  induction n generalizing A a b with
  | zero => rfl
  | succ n ih =>
    have e := (Convolution.pairing (B.day A.obj N.obj)).nat j (unit 2) z w
    rw [N.obj.property.identity] at e
    rw [vec,vec]
    exact (congrArg (vec B w n (A ⊗ N) (b+2)) e).trans
      (ih (A ⊗ N) (directSum j (unit 2)) _)

lemma peel_vec (h : B.coherent) (n a b : ℕ) :
    ∃ k : J (a + len n b) (len n (a+b)), ∀ (Y A : Co) (p : lev Y a) (q : lev A b),
      eval (peel N n Y A).hom _ (vec B w n (Y ⊗ A) _ (pair B Y A a b p q)) =
      action (Y ⊗ (susp N n).obj A) k
        (pair B Y ((susp N n).obj A) a _ p (vec B w n A b q)) := by
  induction n generalizing b with
  | zero =>
    refine ⟨unit _,fun Y A p q => ?_⟩
    exact ((Y ⊗ A).obj.property.identity _ _).symm
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (b+2)
    obtain ⟨j,_,hj⟩ := h.1 a b 2
    refine ⟨compose (widen n j) k,fun Y A p q => ?_⟩
    have e : eval (α_ Y A N).hom _ (pair B (Y ⊗ A) N _ 2 (pair B Y A _ _ p q) w) =
        action (Y ⊗ A ⊗ N) j (pair B Y (A ⊗ N) _ _ p (pair B A N _ _ q w)) :=
      hj _ _ _ p q w
    erw [peel,Iso.trans_hom,Functor.mapIso_hom,comp,vec.eq_2 B w,vec_natural B w,e,vec_action B w,natural,hk]
    exact ((Y ⊗ (susp N n).obj (A ⊗ N)).obj.property.composition _ _ _).symm

variable {B}

def turn {A P Y Z : Co} (g : A ⟶ Z ⊗ P) (v : P ⊗ N ⟶ Y) : A ⊗ N ⟶ Y ⊗ Z :=
  g ▷ N ≫ (α_ Z P N).hom ≫ Z ◁ v ≫ (β_ Z Y).hom

lemma turn_eval (h : B.coherent) :
    ∃ j : J (2+0) (0+2), ∀ {A P Y Z : Co} (g : A ⟶ Z ⊗ P) (v : P ⊗ N ⟶ Y)
      (a : lev A 0) (z : lev Z 0) (p : lev P 0),
      eval g 0 a = pair B Z P 0 0 z p →
      eval (turn g v) 2 (pair B A N 0 2 a w) =
        action (Y ⊗ Z) j (pair B Y Z 2 0 (eval v 2 (pair B P N 0 2 p w)) z) := by
  obtain ⟨k,_,hk⟩ := h.1 0 0 2
  obtain ⟨l,_,hl⟩ := h.2.1 0 2
  refine ⟨compose k l,?_⟩
  intro A P Y Z g v a z p e
  have u : eval (α_ Z P N).hom _ (pair B (Z ⊗ P) N _ _ (pair B Z P 0 0 z p) w) =
      action (Z ⊗ P ⊗ N) k (pair B Z (P ⊗ N) _ _ z (pair B P N _ _ p w)) := hk _ _ _ z p w
  have t (y : lev Y 2) : eval (β_ Z Y).hom _ (pair B Z Y 0 2 z y) =
      action (Y ⊗ Z) l (pair B Y Z 2 0 y z) := hl _ _ z y
  unfold turn
  simp only [comp]
  erw [← tensorHom_id,induced B g (𝟙 N) a w,e,u,natural,natural,← id_tensorHom,
    induced B (𝟙 Z) v z (pair B P N 0 2 p w),t]
  exact ((Y ⊗ Z).obj.property.composition _ _ _).symm

def combine {A Z Y R : Co} {n : ℕ} (g : A ⊗ N ⟶ Y ⊗ Z)
    (v : (susp N n).obj Z ⟶ R) : (susp N (n+1)).obj A ⟶ Y ⊗ R :=
  (susp N n).map g ≫ (peel N n Y Z).hom ≫ Y ◁ v
lemma combine_eval (h : B.coherent) (n : ℕ) :
    ∃ k : J (2 + len n 0) (len (n+1) 0), ∀ {A P Y Z R : Co} (g : A ⟶ Z ⊗ P)
      (v : P ⊗ N ⟶ Y) (l : (susp N n).obj Z ⟶ R) (a : lev A 0) (z : lev Z 0) (p : lev P 0),
      eval g 0 a = pair B Z P 0 0 z p →
      eval (combine (turn g v) l) _ (vec B w (n+1) A 0 a) =
        action (Y ⊗ R) k (pair B Y R 2 _ (eval v 2 (pair B P N 0 2 p w))
          (eval l _ (vec B w n Z 0 z))) := by
  obtain ⟨j,hj⟩ := turn_eval w h
  obtain ⟨k,hk⟩ := peel_vec B w h n 2 0
  refine ⟨compose (widen n j) k,?_⟩
  intro A P Y Z R g v l a z p e
  unfold combine
  erw [comp,comp,vec.eq_2 B w,vec_natural B w,hj g v a z p e,vec_action B w,natural,hk,natural,
    natural,← id_tensorHom,induced]
  exact ((Y ⊗ R).obj.property.composition _ _ _).symm
section Stable
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (T : Charts B G W)
def attach (A : Co) : D.obj A ⊗ G.S (-2) ≅ D.obj (A ⊗ T.N.F) :=
  (D.obj A ◁ᵢ T.neg) ≪≫ μIso D A T.N.F

def shift (U : H) (A : Co) : (U ⊗ D.obj A) ⊗ G.S (-2) ≅ U ⊗ D.obj (A ⊗ T.N.F) :=
  (α_ _ _ _) ≪≫ U ◁ᵢ attach T A

def bring : ∀ (n : ℕ) (U : H) (A : Co),
    (twist G n).obj (U ⊗ D.obj A) ≅ U ⊗ D.obj ((susp T.N.F n).obj A)
  | 0,_,_ => Iso.refl _
  | n+1,U,A => (twist G n).mapIso (shift T U A) ≪≫ bring n U (A ⊗ T.N.F)

lemma attach_nat {A Z : Co} (f : A ⟶ Z) :
    D.map f ▷ G.S (-2) ≫ (attach T Z).hom =
    (attach T A).hom ≫ D.map (f ▷ T.N.F) := by
  simp only [attach,Iso.trans_hom,whiskerLeftIso_hom,μIso_hom]
  erw [← whisker_exchange_assoc,μ_natural_left D f T.N.F,Category.assoc]

lemma shift_nat (U : H) {A Z : Co} (f : A ⟶ Z) :
    (U ◁ D.map f) ▷ G.S (-2) ≫ (shift T U Z).hom =
      (shift T U A).hom ≫ U ◁ D.map (f ▷ T.N.F) := by
  simp only [shift,Iso.trans_hom,whiskerLeftIso_hom,Category.assoc]
  rw [associator_naturality_middle_assoc,← MonoidalCategory.whiskerLeft_comp,
    attach_nat,MonoidalCategory.whiskerLeft_comp]

lemma bring_nat (n : ℕ) (U : H) {A Z : Co} (f : A ⟶ Z) :
    (twist G n).map (U ◁ D.map f) ≫ (bring T n U Z).hom =
      (bring T n U A).hom ≫ U ◁ D.map ((susp T.N.F n).map f) := by
  induction n generalizing A Z with
  | zero => simp [twist,susp,bring]
  | succ n ih =>
    change (twist G n).map ((U ◁ D.map f) ▷ G.S (-2)) ≫ _ = _
    rw [bring,bring,Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
      ← Category.assoc,← Functor.map_comp,shift_nat,Functor.map_comp,Category.assoc,ih]
    simp only [Category.assoc]
    rfl
end Stable
section Steps
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (T : Charts B G W)

def unpack (U : H) (Y A : Co) : U ⊗ D.obj (Y ⊗ A) ⟶ (U ⊗ D.obj Y) ⊗ D.obj A :=
  U ◁ δ D Y A ≫ (α_ _ _ _).inv

lemma attach_assoc (Y A : Co) :
    (attach T (Y ⊗ A)).hom ≫ D.map (α_ Y A T.N.F).hom ≫ δ D Y (A ⊗ T.N.F) =
      δ D Y A ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫ D.obj Y ◁ (attach T A).hom := by
  simp only [attach,Iso.trans_hom,whiskerLeftIso_hom,μIso_hom,Category.assoc]
  erw [map_associator_assoc,μ_δ_assoc,μ_δ,Category.comp_id,whisker_exchange_assoc,
    associator_naturality_right_assoc,MonoidalCategory.whiskerLeft_comp]

lemma shift_assoc (U : H) (Y A : Co) :
    (shift T U (Y ⊗ A)).hom ≫ U ◁ D.map (α_ Y A T.N.F).hom ≫ unpack U Y (A ⊗ T.N.F) =
      unpack U Y A ▷ G.S (-2) ≫ (shift T (U ⊗ D.obj Y) A).hom := by
  simp only [shift,unpack,Iso.trans_hom,whiskerLeftIso_hom,Category.assoc,comp_whiskerRight]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc _ (D.map _) _,attach_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp,Category.assoc]
  rw [associator_inv_naturality_right,← associator_naturality_middle_assoc,
    pentagon_hom_hom_inv_inv_hom_assoc]

lemma bring_left (n : ℕ) {U V : H} (f : U ⟶ V) (A : Co) :
    (twist G n).map (f ▷ D.obj A) ≫ (bring T n V A).hom =
      (bring T n U A).hom ≫ f ▷ D.obj ((susp T.N.F n).obj A) := by
  induction n generalizing A with
  | zero => simp [twist,susp,bring]
  | succ n ih =>
    have e : (f ▷ D.obj A) ▷ G.S (-2) ≫ (shift T V A).hom =
        (shift T U A).hom ≫ f ▷ D.obj (A ⊗ T.N.F) := by
      simp only [shift,Iso.trans_hom,whiskerLeftIso_hom,Category.assoc]
      rw [associator_naturality_left_assoc,whisker_exchange]
    change (twist G n).map ((f ▷ D.obj A) ▷ G.S (-2)) ≫ _ = _
    rw [bring,bring,Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
      ← Category.assoc,← Functor.map_comp,e,Functor.map_comp,Category.assoc,ih]
    simp only [Category.assoc]
    rfl
lemma bring_peel (n : ℕ) (U : H) (Y A : Co) :
    (bring T n U (Y ⊗ A)).hom ≫ U ◁ D.map (peel T.N.F n Y A).hom ≫
      unpack U Y ((susp T.N.F n).obj A) =
    (twist G n).map (unpack U Y A) ≫ (bring T n (U ⊗ D.obj Y) A).hom := by
  induction n generalizing A with
  | zero => simp [bring,twist,peel,susp]
  | succ n ih =>
    change _ = (twist G n).map (unpack U Y A ▷ G.S (-2)) ≫ _
    rw [bring,bring,peel,Iso.trans_hom,Iso.trans_hom,Iso.trans_hom,
      Functor.mapIso_hom,Functor.mapIso_hom,Functor.mapIso_hom,D.map_comp,
      MonoidalCategory.whiskerLeft_comp,Category.assoc,Category.assoc,
      ← Category.assoc _ (U ◁ D.map ((susp T.N.F n).map _)),← bring_nat,Category.assoc]
    erw [ih,← Functor.map_comp_assoc,← Functor.map_comp_assoc,Category.assoc (shift T U (Y ⊗ A)).hom,shift_assoc,
      Functor.map_comp,Category.assoc]
end Steps
section Interpret
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (T : Charts B G W)
variable {A Z Y R : Co}

def interpret (n : ℕ) (f : (susp T.N.F n).obj A ⟶ R) (b : E ⊗ D.obj R ⟶ E) :
    (twist G n).obj (E ⊗ D.obj A) ⟶ E :=
  (bring T n E A).hom ≫ E ◁ D.map f ≫ b

def fold (y : E ⊗ D.obj Y ⟶ E) (b : E ⊗ D.obj R ⟶ E) :
    E ⊗ D.obj (Y ⊗ R) ⟶ E :=
  unpack E Y R ≫ y ▷ D.obj R ≫ b

def step (g : A ⊗ T.N.F ⟶ Y ⊗ Z) (y : E ⊗ D.obj Y ⟶ E) :
    (E ⊗ D.obj A) ⊗ G.S (-2) ⟶ E ⊗ D.obj Z :=
  (shift T E A).hom ≫ E ◁ D.map g ≫ unpack E Y Z ≫ y ▷ D.obj Z

lemma unpack_nat (U : H) (Y : Co) (v : Z ⟶ R) :
    U ◁ D.map (Y ◁ v) ≫ unpack U Y R =
      unpack U Y Z ≫ (U ⊗ D.obj Y) ◁ D.map v := by
  unfold unpack
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,← δ_natural_right,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,associator_inv_naturality_right,Category.assoc]

lemma fold_nat (v : Z ⟶ R) (y : E ⊗ D.obj Y ⟶ E) (b : E ⊗ D.obj R ⟶ E) :
    E ◁ D.map (Y ◁ v) ≫ fold y b = unpack E Y Z ≫ y ▷ D.obj Z ≫ E ◁ D.map v ≫ b := by
  unfold fold
  rw [← Category.assoc,unpack_nat,Category.assoc,whisker_exchange_assoc]

lemma interpret_combine (n : ℕ) (g : A ⊗ T.N.F ⟶ Y ⊗ Z)
    (l : (susp T.N.F n).obj Z ⟶ R) (y : E ⊗ D.obj Y ⟶ E) (b : E ⊗ D.obj R ⟶ E) :
    interpret T (n+1) (combine g l) (fold y b) =
      (twist G n).map (step T g y) ≫ interpret T n l b := by
  unfold interpret combine step
  simp only [bring,D.map_comp,MonoidalCategory.whiskerLeft_comp,
    Iso.trans_hom,Functor.mapIso_hom,Category.assoc,fold_nat]
  rw [← Category.assoc (bring T n E _).hom,← bring_nat,Category.assoc,
    ← Category.assoc _ (unpack E Y _),← Category.assoc (bring T n E (Y ⊗ Z)).hom,
    bring_peel,Category.assoc,← Category.assoc _ (y ▷ _),← bring_left T n y Z]
  simp only [Functor.map_comp,Category.assoc]
end Interpret

section Actions
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable (T : Charts B G W) {A Y Z P : Co}

lemma mapped_turn (g : A ⟶ Z ⊗ P) (v : P ⊗ T.N.F ⟶ Y) :
    (attach T A).hom ≫ D.map (turn g v) ≫ δ D Y Z =
    (D.map g ≫ δ D Z P) ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
      D.obj Z ◁ ((attach T P).hom ≫ D.map v) ≫ (β_ _ _).hom := by
  simp only [turn,D.map_comp,D.map_braiding,Category.assoc,μ_δ,Category.comp_id]
  rw [← δ_natural_right_assoc,← Category.assoc,← attach_nat,Category.assoc,
    ← Category.assoc _ (δ D Z _),← Category.assoc (attach T _).hom,attach_assoc]
  simp only [comp_whiskerRight,MonoidalCategory.whiskerLeft_comp,Category.assoc]

def projection : T.P.F ⊗ T.N.F ⟶ (W.g 1).F := ObjectProperty.homMk T.proj
def bottom : T.cell.F ⟶ (W.g 1).F := ObjectProperty.homMk T.bottom

lemma step_projection (g : A ⟶ Z ⊗ T.P.F) :
    step T (turn g (projection T)) (E ◁ x ≫ r.mul) =
    act (T := T) r x (D.map g ≫ δ D Z T.P.F) := by
  simp only [step,shift,Iso.trans_hom,whiskerLeftIso_hom,unpack,comp_whiskerRight,Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc (attach T A).hom,mapped_turn,← associator_inv_naturality_middle_assoc]
  simp only [act,reduce,attach,Iso.trans_hom,μIso_hom,whiskerLeftIso_hom,MonoidalCategory.whiskerLeft_comp,Category.assoc,BraidedCategory.braiding_naturality_right,BraidedCategory.braiding_naturality_right_assoc]
  rfl

lemma step_after (g : A ⊗ T.N.F ⟶ P ⊗ Z) (f : P ⟶ Y) (y : E ⊗ D.obj Y ⟶ E) :
    step T (g ≫ f ▷ Z) y = step T g (E ◁ D.map f ≫ y) := by
  simp only [step,unpack,D.map_comp,MonoidalCategory.whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (E) (D.map (f ▷ Z)),← δ_natural_left,
    MonoidalCategory.whiskerLeft_comp,Category.assoc,associator_inv_naturality_middle_assoc]

lemma step_iso (g : A ⟶ Z ⊗ P) (v : P ⊗ T.N.F ⟶ T.cell.F)
    [IsIso g] [IsIso v] (hx : Normalized T r x) :
    IsIso (step T (turn g (v ≫ bottom T)) (E ◁ x ≫ r.mul)) := by
  have eq : turn g (v ≫ bottom T) = turn g v ≫ bottom T ▷ Z := by
    simp only [turn,MonoidalCategory.whiskerLeft_comp,Category.assoc,
      BraidedCategory.braiding_naturality_right,BraidedCategory.braiding_naturality_right_assoc]
  rw [eq,step_after,← MonoidalCategory.whiskerLeft_comp_assoc]
  have : IsIso (E ◁ (D.map (bottom T) ≫ x) ≫ r.mul) := bottom_iso r x hx
  unfold step turn unpack
  infer_instance

end Actions

section Tensor
open Convolution SpaceBridge
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

lemma chart_iso {a : ℕ} (K : Spaces.Objects.{0}) {X : BasedSpace.{0}} (P : Free a X)
    (e : K.val ≃ₜ X) (he : e K.val.point = X.point) :
    ∃ i : F K a ≅ P.F.obj, ∀ z, (show Map _ _ from i.hom).level a (generator K a z) = P.gen (e z) := by
  let f := freeLift (X := P.F.obj) (K := K) (a := a) (P.gen.comp ⟨⟨e,e.continuous⟩,he⟩)
  have hf z : f.level a (generator K a z) = P.gen (e z) := P.F.obj.property.identity _ _
  obtain ⟨g,hg⟩ := (P.universal (F K a)
    ((generator K a).comp ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩)).exists
  have h (z) : (show Map _ _ from g).level a (P.gen z) = generator K a (e.symm z) := hg z
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply (freeEquiv (K := K) (a := a) (X := F K a)).injective
    exact BasedMap.ext fun z => (congrArg ((show Map _ _ from g).level a) (hf z)).trans
      ((h _).trans (congrArg (generator K a) (e.symm_apply_apply z)))
  · apply (P.universal _ P.gen).unique _ (fun _ => rfl)
    exact fun z => (congrArg (f.level a) (h z)).trans
      ((hf _).trans (congrArg P.gen (e.apply_symm_apply z)))

lemma tensor_iso (B : Presentation) {a b : ℕ} {X Y Z : BasedSpace.{0}}
    (hx : IsCGWH X) (hy : IsCGWH Y) (P : Free a X) (R : Free b Y) (L : Free (a+b) Z)
    (e : smash X Y ≃ₜ Z) (he : e (smash X Y).point = Z.point) :
    ∃ i : P.F ⊗ R.F ≅ L.F, ∀ p q, eval i.hom _ (pair B P.F R.F a b (P.gen p) (R.gen q)) =
      L.gen (e (smashPoint X Y p q)) := by
  let K : Spaces.Objects.{0} := ⟨X,hx⟩
  let J : Spaces.Objects.{0} := ⟨Y,hy⟩
  obtain ⟨f,hf⟩ := chart_iso K P (Homeomorph.refl _) rfl
  obtain ⟨g,hg⟩ := chart_iso J R (Homeomorph.refl _) rfl
  obtain ⟨l,hl⟩ := chart_iso (spaceSmash K J) L e he
  let t := B.day (F K a) (F J b)
  let i := (freeIso t).symm ≪≫ (f ⊗ᵢ g)
  let u := i.symm ≪≫ l
  let v : P.F ⊗ R.F ≅ L.F := ⟨ObjectProperty.homMk u.hom,ObjectProperty.homMk u.inv,
    by apply ObjectProperty.hom_ext; exact u.hom_inv_id,by apply ObjectProperty.hom_ext; exact u.inv_hom_id⟩
  refine ⟨v,fun p q => ?_⟩
  let z := smashPoint X Y p q
  have hi : (show Map _ _ from i.hom).level _ (generator (spaceSmash K J) (a+b) z) =
      pair B P.F R.F a b (P.gen p) (R.gen q) := by
    change (show Map _ _ from f.hom ⊗ₘ g.hom).level _ ((freeBack t).level _
      (Enriched.cell (spaceSmash K J) (unit (a+b)) (smashPoint _ _ p q))) = _
    rw [freeBackCell,(F K a ⊗ F J b).property.identity,B.induced,hf,hg]
    rfl
  rw [← hi]
  have eq : i.hom ≫ u.hom = l.hom := by simp [u]
  exact (congrArg (fun r : F (spaceSmash K J) (a+b) ⟶ L.F.obj =>
    (show Map _ _ from r).level (a+b) (generator (spaceSmash K J) (a+b) z)) eq).trans (hl z)
end Tensor

section Cells
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open SpaceBridge Convolution ThomLevels QuotientCell
open scoped OnePoint
open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma smash_unit (X : BasedSpace.{0}) (hX : IsCGWH X) :
    ∃ e : smash X OrientationSpec.S0 ≃ₜ X, e (smash X OrientationSpec.S0).point = X.point ∧
      ∀ z, e (smashPoint X OrientationSpec.S0 z (.inl .unit)) = z := by
  let f (x : X) : OrientationSpec.S0 → X := Sum.elim (fun _ => x) (fun _ => X.point)
  have hf : Continuous (fun p : X × OrientationSpec.S0 => f p.1 p.2) := by
    let g : (X × (PUnit : Type)) ⊕ (X × (PUnit : Type)) → X :=
      Sum.elim Prod.fst (fun _ => X.point)
    have hg : Continuous g := continuous_fst.sumElim continuous_const
    exact (hg.comp Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨_,_|_⟩ <;> rfl)
  let g : BasedMap (smash X OrientationSpec.S0) X :=
    smashDesc f (hf.comp (@continuous_from_kification_id.{0} (X × OrientationSpec.S0) _))
      (by rintro (_|_) <;> rfl) (fun _ => rfl)
  let h (x : X) := smashPoint X OrientationSpec.S0 x (.inl .unit)
  have := hX.1
  have hh : Continuous h := (smashQ X OrientationSpec.S0).continuous.comp
    (@intoK.{0} X (X × OrientationSpec.S0) _ instTopologicalSpaceProd _ (fun x => (x,Sum.inl PUnit.unit)) (continuous_id.prodMk (continuous_const (y := (Sum.inl PUnit.unit : OrientationSpec.S0))))) 
  have hi (p) : h (g p) = p := by
    obtain ⟨⟨a,(_|_)⟩,rfl⟩ := (smashQ X OrientationSpec.S0).surjective p
    · rfl
    · exact (smashBase (.inl rfl)).trans (smashBase (.inr rfl)).symm
  exact ⟨⟨⟨g,h,hi,fun _ => rfl⟩,g.hom.continuous,hh⟩,g.point_eq,fun _ => rfl⟩

def joinCell (m : ℕ) : QuotientCell.Plane m × QuotientCell.Plane 1 ≃ₜ QuotientCell.Plane (m+1) :=
  (Homeomorph.prodComm _ _).trans ((Homeomorph.prodCongr
    (show QuotientCell.Plane 1 ≃ₜ ℂ from
      { toFun := fun v => v 0, invFun := fun z _ => z
        left_inv := fun v => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_apply _
        continuous_invFun := continuous_pi fun _ => continuous_id })
    (Homeomorph.refl _)).trans (QuotientCell.split m).symm)

abbrev Piece (n : ℕ) := Free 0 (QuotientCell.cell n).val
def pt {n : ℕ} (R : Piece n) (z : QuotientCell.Plane n) := R.gen (OnePoint.some z)

lemma split_cell (B : Presentation) {m : ℕ} (R : Piece (m+1)) (Z : Piece m) (P : Piece 1) :
    ∃ g : R.F ≅ Z.F ⊗ P.F, ∀ z, eval g.hom 0 (pt R z) =
      pair B Z.F P.F 0 0 (pt Z (fun i => z i.succ)) (pt P (fun _ => z 0)) := by
  obtain ⟨h,hb,hh⟩ := exteriorOfHausdorff (QuotientCell.Plane m) (QuotientCell.Plane 1)
  let e := h.trans (joinCell m).onePointCongr
  obtain ⟨i,hi⟩ := tensor_iso B (cellObj m).1 (cellObj 1).1 Z P R e
    (congrArg (joinCell m).onePointCongr hb)
  refine ⟨i.symm,fun z => ?_⟩
  let a := fun j : Fin m => z j.succ
  let b : QuotientCell.Plane 1 := fun _ => z 0
  have he : e (pairClass (X := (QuotientCell.cell m).val) (Y := (QuotientCell.cell 1).val)
      (OnePoint.some a) (OnePoint.some b)) = OnePoint.some z :=
    (congrArg (joinCell m).onePointCongr (hh a b)).trans
      (congrArg OnePoint.some ((QuotientCell.split m).symm_apply_apply z))
  have hpt : eval i.hom 0 (pair B Z.F P.F 0 0 (pt Z a) (pt P b)) = pt R z :=
    (hi (OnePoint.some a) (OnePoint.some b)).trans (congrArg R.gen he)
  rw [← hpt]
  exact congrArg (fun f : Z.F ⊗ P.F ⟶ Z.F ⊗ P.F =>
    eval f 0 (pair B Z.F P.F 0 0 (pt Z a) (pt P b))) i.hom_inv_id
end Cells

section Stage
open scoped unitInterval
open Functor.OplaxMonoidal
abbrev stageF (m : ℕ) := (S.U m).F
abbrev incl (m : ℕ) : stageF S m ⟶ T.P.F := ObjectProperty.homMk (S.u m)
abbrev datum {m : ℕ} (z : Lines ℂ m) := (S.U m).gen (.inl z)

lemma deform_stage {m : ℕ} (f : C(Lines ℂ m, RankOneSpec.P))
    (h : (ComplexProjectiveSpec.stage m).Homotopic f) :
    ∃ v : stageF S m ⟶ T.P.F, D.map v = u S m ∧
      ∀ p, eval v 0 (datum S p) = T.P.gen (.inl (f p)) := by
  let b := TheoriesSpec.plusMap (A := TopCat.of (Lines ℂ m)) (X := ComplexProjectiveSpec.limitSpace) f
  obtain ⟨v,hv⟩ := ((S.U m).universal _ (T.P.gen.comp b)).exists
  refine ⟨ObjectProperty.homMk v,?_,fun p => hv (.inl p)⟩
  let K : Spaces.Objects.{0} := ⟨_,(cw_mem m).1⟩
  obtain ⟨i,hi⟩ := chart_iso K (S.U m) (Homeomorph.refl _) rfl
  change Q.map v = Q.map (S.u m)
  rw [← cancel_epi (Q.map i.hom),← Q.map_comp,← Q.map_comp]
  symm
  apply freeHomotopy (K := K) (a := 0)
  obtain ⟨L⟩ := h
  let k : C(I × K.val,CP) :=
    ⟨Sum.elim (fun a : I × Lines ℂ m => Sum.inl (L a))
      (fun _ : I × (PUnit : Type) => Sum.inr PUnit.unit) ∘ Homeomorph.prodSumDistrib,
     ((continuous_inl.comp L.continuous).sumElim continuous_const).comp Homeomorph.prodSumDistrib.continuous⟩
  refine ⟨⟨⟨T.P.gen.hom.comp k,?_,?_⟩,?_⟩⟩
  · intro p
    change T.P.gen (k (0,p)) = (show Map _ _ from S.u m).level 0
      ((show Map _ _ from i.hom).level 0 (generator K 0 p))
    rw [hi,Homeomorph.refl_apply,S.gen]
    rcases p with p|_
    · exact congrArg (fun y => T.P.gen (.inl y)) (L.apply_zero p)
    · rfl
  · intro p
    change T.P.gen (k (1,p)) = (show Map _ _ from v).level 0
      ((show Map _ _ from i.hom).level 0 (generator K 0 p))
    rw [hi,Homeomorph.refl_apply,hv]
    rcases p with p|_
    · exact congrArg (fun y => T.P.gen (.inl y)) (L.apply_one p)
    · rfl
  · rintro t p (rfl : p = K.val.point)
    exact T.P.gen.point_eq.trans (freeEquiv (K := K) (X := T.P.F.obj) (a := 0)
      (i.hom ≫ S.u m)).point_eq.symm
lemma copy_stage (m : ℕ) :
    ∃ g : stageF S m ⟶ stageF S m ⊗ stageF S m,
      (∀ p, eval g 0 ((S.U m).gen p) =
        pair B (stageF S m) (stageF S m) 0 0 ((S.U m).gen p) ((S.U m).gen p)) ∧
      g ≫ (incl S m ⊗ₘ incl S m) =
        incl S m ≫ (show T.P.F ⟶ T.P.F ⊗ T.P.F from ObjectProperty.homMk T.diag) := by
  let A := stageF S m
  let a := (S.U m).gen
  have cg := (cw_mem m).1.1
  let q := Convolution.pairing (B.day A.obj A.obj)
  have hc := intoK.{0} (a.hom.continuous.prodMk a.hom.continuous)
  let t : BasedMap (cw m).val (lev (A ⊗ A) 0) :=
    ⟨⟨fun p => q.pair 0 0 (a p) (a p), (q.cont 0 0).comp hc⟩,
      by change q.pair _ _ (a (OrientedCapLayersSpec.finite m).point) _ = _
         rw [a.point_eq,q.left]; rfl⟩
  obtain ⟨l,hl⟩ := ((S.U m).universal _ t).exists
  let g : A ⟶ A ⊗ A := ObjectProperty.homMk l
  refine ⟨g,hl,?_⟩
  apply spans_ext (free_spans (cw_mem m).1 (S.U m))
  intro p
  have e : eval g 0 (a p) = pair B A A 0 0 (a p) (a p) := hl p
  have b : eval (incl S m) 0 (a p) = T.P.gen (OrientedCapLayersSpec.inclusion m p) := S.gen m p
  erw [comp,comp,e,induced B _ _ (a p) (a p),b]
  erw [comp (incl S m),b]
  exact (T.diagonal _).symm

lemma stage_step {m : ℕ} (f : C(Lines ℂ m,RankOneSpec.P))
    (h : (ComplexProjectiveSpec.stage m).Homotopic f) :
    ∃ g : stageF S m ⟶ stageF S m ⊗ T.P.F,
    (∀ p, eval g 0 (datum S p) =
      pair B (stageF S m) T.P.F 0 0 (datum S p) (T.P.gen (.inl (f p)))) ∧
    (E ◁ u S m) ▷ G.S (-2) ≫ capMap T r x =
      step T (turn g (projection T)) (E ◁ x ≫ r.mul) ≫ E ◁ u S m := by
  obtain ⟨v,hv,hp⟩ := deform_stage S f h
  obtain ⟨a,ha,he⟩ := copy_stage S m
  let g := a ≫ stageF S m ◁ v
  refine ⟨g,?_,?_⟩
  · intro p
    unfold g
    erw [comp,← id_tensorHom,ha (.inl p),induced B _ v (datum S p) (datum S p),hp]
    rfl
  rw [step_projection]
  apply capFactor
  let i := incl S m
  let d : T.P.F ⟶ T.P.F ⊗ T.P.F := ObjectProperty.homMk T.diag
  change D.map i ≫ D.map d ≫ _ = _ ≫ D.map i ▷ D.obj T.P.F
  have hi : D.map v = D.map i := hv
  unfold g
  rw [← Category.assoc,← D.map_comp,show i ≫ d = _ from he.symm,tensorHom_def',
    D.map_comp,D.map_comp,D.map_comp,Category.assoc,Category.assoc,
    ← δ_natural_left,← δ_natural_right_assoc,Category.assoc,Category.assoc,← δ_natural_right_assoc,hi]
end Stage
section Induction
open QuotientCell
open scoped OnePoint
def mark (T : Charts B G W) : lev T.N.F 2 := T.N.gen (.inl PUnit.unit)

lemma mark_spans : Spans (A := T.N.F) (a := 2) (fun _ : Unit => mark T) := by
  intro n z
  rcases free_spans Incidence.pointObj.1 T.N n z with e|⟨(a|a),j,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨(),j,rfl⟩
  · left
    change T.N.F.obj.val.act j (T.N.gen OrientationSpec.S0.point) = _
    rw [T.N.gen.point_eq,T.N.F.obj.property.based]

lemma cell_turn (T : Charts B G W) (P : Piece 1) :
    ∃ v : P.F ⊗ T.N.F ≅ T.cell.F, ∀ z,
      eval v.hom 2 (pair B P.F T.N.F 0 2 (pt P z) (mark T)) = T.cell.gen (OnePoint.some z) := by
  obtain ⟨h,h0,he⟩ := smash_unit _ (cellObj 1).1
  obtain ⟨v,hv⟩ := tensor_iso B (cellObj 1).1 Incidence.pointObj.1 P T.N T.cell h h0
  exact ⟨v,fun z => (hv (OnePoint.some z) (.inl PUnit.unit)).trans (congrArg T.cell.gen (he _))⟩

lemma empty_iso (B : Presentation) (R : Piece 0) :
    ∃ g : R.F ≅ 𝟙_ Co, ∀ w, eval g.hom 0 (pt R w) = B.sphere 0 ⟨unit 0⟩ := by
  classical
  let a := pt R 0
  obtain ⟨v,hv⟩ := sphereMap B R.F.obj a
  let b : BasedMap (QuotientCell.cell 0).val ((𝟙_ C).val.level 0) :=
    ⟨⟨fun p => if p = (QuotientCell.cell 0).val.point then ((𝟙_ C).val.level 0).point
      else B.sphere 0 ⟨unit 0⟩,by
        letI : DiscreteTopology (OnePoint (QuotientCell.Plane 0)) := inferInstance
        exact continuous_of_discreteTopology (α := OnePoint (QuotientCell.Plane 0))⟩,by simp⟩
  obtain ⟨f,hf⟩ := (R.universal _ b).exists
  have h (z) : (show Map _ _ from f).level 0 (pt R z) = B.sphere 0 ⟨unit 0⟩ :=
    (hf _).trans (if_neg (OnePoint.coe_ne_infty z))
  refine ⟨⟨ObjectProperty.homMk f,ObjectProperty.homMk v,?_,?_⟩,h⟩
  · apply ObjectProperty.hom_ext
    apply (R.universal R.F.obj R.gen).unique _ (fun _ => rfl)
    intro z
    change OnePoint (QuotientCell.Plane 0) at z
    induction z using OnePoint.rec with
    | infty => exact (((show Map _ _ from f ≫ v).level 0).comp R.gen).point_eq.trans R.gen.point_eq.symm
    | coe z =>
      rw [Subsingleton.elim z 0]
      exact (congrArg ((show Map _ _ from v).level 0) (h 0)).trans hv
  · apply ObjectProperty.hom_ext
    apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨i⟩,rfl⟩ := (B.sphere n).surjective z
    have e := B.action 0 n i (unit 0)
    rw [compose_unit] at e
    change (show Map _ _ from f).level n ((show Map _ _ from v).level n _) = B.sphere n ⟨i⟩
    rw [← e,Map.natural,Map.natural,hv]
    exact congrArg ((𝟙_ C).val.act i) (h 0)

lemma pair_left (B : Presentation) (A Z : Co) (a b : ℕ) (z : lev Z b) :
    pair B A Z a b (lev A a).point z = (lev (A ⊗ Z) (a+b)).point :=
  (Convolution.pairing (B.day A.obj Z.obj)).left a b z
lemma pair_right (B : Presentation) (A Z : Co) (a b : ℕ) (z : lev A a) :
    pair B A Z a b z (lev Z b).point = (lev (A ⊗ Z) (a+b)).point :=
  (Convolution.pairing (B.day A.obj Z.obj)).right a b z

lemma projected_eval (T : Charts B G W) (p : RankOneSpec.P) :
    eval (projection T) 2 (pair B T.P.F T.N.F 0 2 (T.P.gen (.inl p)) (mark T)) =
      Collapse.projected T p := rfl

lemma vec_point (B : Presentation) (n : ℕ) (A : Co) (a : ℕ) :
    vec B w n A a (lev A a).point = (lev ((susp N n).obj A) (len n a)).point := by
  induction n generalizing A a with
  | zero => rfl
  | succ n ih => rw [vec,pair_left,ih]; rfl


lemma words (hB : B.coherent) (hx : Normalized T r x) (m n : ℕ) (R : Piece n)
    (f : Fin n → C(Lines ℂ m,RankOneSpec.P)) (hf : ∀ i, (ComplexProjectiveSpec.stage m).Homotopic (f i)) :
    ∃ (Z : Co) (l : (susp T.N.F n).obj (stageF S m) ⟶ Z)
      (b : (susp T.N.F n).obj R.F ⟶ Z) (t : E ⊗ D.obj Z ⟶ E),
    interpret T n l t = (twist G n).map (E ◁ u S m) ≫ power (T:=T) r x n ∧
    IsIso (interpret T n b t) ∧
    (∀ p : Lines ℂ m, (∃ i, Collapse.projected T (f i p) = (lev (W.g 1).F 2).point) →
        eval l _ (vec B (mark T) n (stageF S m) 0 (datum S p)) = (lev Z (len n 0)).point) ∧
    ∀ (p : Lines ℂ m) (w : QuotientCell.Plane n),
      (∀ i, Collapse.projected T (f i p) = eval (bottom T) 2 (T.cell.gen (OnePoint.some (fun _ => w i)))) →
      eval l _ (vec B (mark T) n (stageF S m) 0 (datum S p)) =
        eval b _ (vec B (mark T) n R.F 0 (pt R w)) := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := empty_iso B R
    let l : stageF S m ⟶ 𝟙_ Co := ObjectProperty.homMk (S.u m ≫ T.aug)
    refine ⟨𝟙_ Co,l,b.hom,E ◁ Functor.OplaxMonoidal.η D ≫ (ρ_ E).hom,?_,?_,?_,?_⟩
    · change (𝟙 _) ≫ E ◁ Q.map (S.u m ≫ T.aug) ≫ _ = E ◁ u S m ≫ E ◁ epsilon T ≫ _
      simp only [Category.id_comp,u,epsilon,Q.map_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc]
    · unfold interpret
      infer_instance
    · rintro p ⟨i,_⟩
      exact Fin.elim0 i
    · intro p w _
      refine Eq.trans ?_ (hb w).symm
      change (show Map _ _ from T.aug).level 0
        ((show Map _ _ from S.u m).level 0 ((S.U m).gen (.inl p))) = _
      rw [S.gen]
      exact T.collapse (ComplexProjectiveSpec.stage m p)
  | succ n ih =>
    obtain ⟨R'⟩ := QuotientCell.free B (QuotientCell.cell n)
    obtain ⟨P⟩ := QuotientCell.free B (QuotientCell.cell 1)
    obtain ⟨Z,l,b,t,hl,hb,hkill,heq⟩ := ih R' (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨g,hg,hs⟩ := stage_step S r x (f 0) (hf 0)
    obtain ⟨d,hd⟩ := split_cell B R R' P
    obtain ⟨v,hv⟩ := cell_turn T P
    obtain ⟨k,hk⟩ := combine_eval (mark T) hB n
    refine ⟨(W.g 1).F ⊗ Z,combine (turn g (projection T)) l,
      combine (turn d.hom (v.hom ≫ bottom T)) b, fold (E ◁ x ≫ r.mul) t,?_,?_,?_,?_⟩
    · rw [interpret_combine,hl,power,← Functor.map_comp_assoc,← hs,Functor.map_comp,Category.assoc]
      rfl
    · rw [interpret_combine]
      have := step_iso r x T d.hom v.hom hx
      infer_instance
    · rintro p ⟨i,hi⟩
      rw [hk g (projection T) l _ _ _ (hg p),projected_eval]
      cases i using Fin.cases with
      | zero =>
        rw [hi,pair_left]
        exact ((W.g 1).F ⊗ Z).obj.property.based k
      | succ i =>
        rw [hkill p ⟨i,hi⟩,pair_right]
        exact ((W.g 1).F ⊗ Z).obj.property.based k
    · intro p w hw
      rw [hk g (projection T) l _ _ _ (hg p),hk d.hom _ b _ _ _ (hd w),projected_eval,
        hw 0,comp,hv,heq p (fun i => w i.succ) (fun i => hw i.succ)]


lemma interpret_natural (T : Charts B G W) (n : ℕ) {A R Z : Co} (q : A ⟶ R)
    (b : (susp T.N.F n).obj R ⟶ Z) (t : E ⊗ D.obj Z ⟶ E) :
    interpret T n ((susp T.N.F n).map q ≫ b) t =
      (twist G n).map (E ◁ D.map q) ≫ interpret T n b t := by
  unfold interpret
  rw [D.map_comp,MonoidalCategory.whiskerLeft_comp,← Category.assoc ((twist G n).map _),bring_nat]
  simp only [Category.assoc]

lemma sphere_comparison (hB : B.coherent) (hx : Normalized T r x) : SphereComparison S r x := by
  intro j
  obtain ⟨D',f,hf,hd⟩ := QuotientCell.comparison T j
  obtain ⟨R⟩ := QuotientCell.free B (QuotientCell.cell (j+1))
  obtain ⟨q,hq⟩ := ((S.U (j+1)).universal R.F.obj
    (R.gen.comp (D'.fromCone.comp (coneInclusion (inc j))))).exists
  let q' : stageF S (j+1) ⟶ R.F := ObjectProperty.homMk q
  obtain ⟨Z,l,b,t,hl,hb,hkill,heq⟩ := words S r x hB hx (j+1) (j+1) R f hf
  have eq : l = (susp T.N.F (j+1)).map q' ≫ b := by
    apply spans_ext (vec_spans B (mark T) mark_spans _ (free_spans (cw_mem (j+1)).1 (S.U (j+1))))
    rintro (p|⟨⟩)
    · have e : eval q' 0 (datum S p) = R.gen (D'.fromCone (coneInclusion (inc j) (.inl p))) :=
        hq (.inl p)
      erw [comp,vec_natural B (mark T) _ q',e]
      rcases hd p with ⟨h,hi⟩|⟨w,h,hi⟩
      · erw [h,R.gen.point_eq,vec_point,hkill p hi]
        exact (eval b _).point_eq.symm
      · rw [h]
        exact heq p w hi
    · have e := (S.U (j+1)).gen.point_eq
      change (S.U (j+1)).gen (.inr PUnit.unit) = _ at e
      erw [e,vec_point]
      exact (eval l _).point_eq.trans (eval (_ ≫ b) _).point_eq.symm
  refine ⟨QuotientCell.cell _,D',R,q,asIso (interpret T (j+1) b t),hq,?_⟩
  rw [← hl,eq,interpret_natural]
  rfl

end Induction
end Words

end Construction

theorem ofFinite (h : ∀ [i : ModelCategory C] [j : MonoidalCategory C] [s : SymmetricCategory C]
    [a : (cofibrantObjects C).IsMonoidal] [b : MonoidalCategory H] [c : SymmetricCategory H]
    [e : D.Braided] {B : Presentation} {G : Grading} {W : MU B}
    (T : Charts B G W), B.coherent → ∀ (S : StageSystem T) (E : H) (r : MonObj E),
    (β_ E E).hom ≫ r.mul = r.mul → ∀ x, Normalized T r x → FiniteCalculation S r x) :
    OrientedCapLayersSpec.calculation := by
  intro i j s a b c e B G W T hB S E r hr x hx n k
  have p := h T hB S E r hr x hx
  refine ⟨fun _ hy => p.drops hy,fun _ hy => p.reflects hy,?_⟩
  intro z hz
  obtain ⟨y,hy,ey⟩ := p.onto n hz
  exact ⟨y,hy,by rw [ey,sub_self]; exact zero_mem _⟩

theorem calculation : OrientedCapLayersSpec.calculation := by
  apply ofFinite
  intro i j s a b c e B G W T hB S E r hr x hx
  exact finite_of_sphere S r x hB (Words.sphere_comparison S r x hB hx)

end IndexGeometry.TOP05.OrientedCapLayers
